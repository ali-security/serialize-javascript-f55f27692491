/*
Copyright (c) 2014, Yahoo! Inc. All rights reserved.
Copyrights licensed under the New BSD License.
See the accompanying LICENSE file for terms.
*/

'use strict';

var randomBytes = require('randombytes');

// Generate an internal UID to make the regexp pattern harder to guess.
var UID_LENGTH          = 16;
var UID                 = generateUID();
var PLACE_HOLDER_REGEXP = new RegExp('(\\\\)?"@__(F|R|D|M|S|A|U|I|B)-' + UID + '-(\\d+)__@"', 'g');

var IS_NATIVE_CODE_REGEXP = /\{\s*\[native code\]\s*\}/g;
var IS_PURE_FUNCTION = /function.*?\(/;
var IS_ARROW_FUNCTION = /.*?=>.*?/;
var WHITESPACE_REGEXP = /\s/;
var UNSAFE_CHARS_REGEXP   = /[<>\/\u2028\u2029]/g;
// Matches a script end tag (case-insensitive) for XSS protection: either a
// literal `</script>`, or a bare `</script` followed by one of the other
// characters (TAB, LF, FF, CR, SPACE, `/`) that the HTML tokenizer treats as
// ending the tag name (see the WHATWG "script data end tag name state"). Any
// other following character means the tokenizer emits `</script` as text and
// stays in script data, so only these need neutralizing. The bare-prefix form
// matters because the matching `>` could be supplied by a different
// serialized value later in the output, so escaping stops there without
// waiting for a closing `>`. For the same reason the bare form also matches
// at the very end of the string: each function body is escaped on its own, so
// a body ending in `</script` can't see the delimiter (e.g. the newline added
// by the `space` option) that the surrounding output supplies next
// (PSECBUGS-118415). A trailing backslash is not a delimiter here
// (that's a JS-level concern, not an HTML one), so this doesn't affect tagged
// template literals like `String.raw`.
//
// The `[^<>]*` in the first alternative excludes `<`, which is load-bearing:
// it was previously `[^>]*`, letting a single match run from one `</script`
// to the next `>` anywhere in the source and swallow a complete `</script>`
// in between. Only one replacement is emitted per match, so the swallowed tag
// survived verbatim in the output (PSECBUGS-117112). Because a match can no
// longer contain a second `<`, every `</script` in the source is either the
// start of its own match or is followed by a non-delimiter -- and the latter
// the tokenizer never treats as an end tag.
//
// `<!--` is matched too: followed by `<script` it puts the tokenizer in the
// "script data double escaped" state, where `</script>` no longer ends the
// element.
var SCRIPT_CLOSE_REGEXP = /<\/script[^<>]*>|<\/script(?=$|[\t\n\f\r \/>])|<!--/gi;

var RESERVED_SYMBOLS = ['*', 'async'];

// Mapping of unsafe HTML and invalid JavaScript line terminator chars to their
// Unicode char counterparts which are safe to use in JavaScript strings.
var ESCAPED_CHARS = {
    '<'     : '\\u003C',
    '>'     : '\\u003E',
    '/'     : '\\u002F',
    '\u2028': '\\u2028',
    '\u2029': '\\u2029'
};

function escapeUnsafeChars(unsafeChar) {
    return ESCAPED_CHARS[unsafeChar];
}

// Keywords after which `/` starts a regex. A switch avoids matching inherited
// names like `constructor`.
function keywordPrecedesRegex(word) {
    switch (word) {
        case 'return': case 'typeof': case 'instanceof': case 'in': case 'of':
        case 'new': case 'delete': case 'void': case 'throw': case 'case':
        case 'do': case 'else': case 'yield': case 'await':
            return true;
        default:
            return false;
    }
}

function isIdentifierCode(code) {
    return (code >= 48 && code <= 57) || (code >= 65 && code <= 90) ||
        (code >= 97 && code <= 122) || code === 95 || code === 36 || code > 127;
}

// An unescaped line break ends the string, so an unterminated quote can't
// swallow the rest.
function scanString(str, start, quote) {
    var length = str.length;
    var i = start + 1;
    while (i < length) {
        var code = str.charCodeAt(i);
        if (code === 92) {
            i += (str.charCodeAt(i + 1) === 13 && str.charCodeAt(i + 2) === 10) ? 3 : 2;
        } else if (code === quote) {
            return i + 1;
        } else if (code === 10 || code === 13) {
            return i;
        } else {
            i++;
        }
    }
    return length;
}

// Returns -1 if the text at `start` can't be a regex literal.
function scanRegex(str, start) {
    var length = str.length;
    var inClass = false;
    var i = start + 1;
    while (i < length) {
        var code = str.charCodeAt(i);
        if (code === 92) {
            i += 2;
            continue;
        }
        if (code === 10 || code === 13) {
            return -1;
        }
        if (code === 91) {
            inClass = true;
        } else if (code === 93) {
            inClass = false;
        } else if (code === 47 && !inClass) {
            return i + 1;
        }
        i++;
    }
    return -1;
}

function lineEnd(str, start) {
    var length = str.length;
    for (var i = start; i < length; i++) {
        var code = str.charCodeAt(i);
        if (code === 10 || code === 13) {
            return i;
        }
    }
    return length;
}

// Returns the [start, end) spans of strings, template text, regexes and
// comments. Single linear pass, so hostile source can't cause ReDoS. It is a
// heuristic, not a parser: a wrong regex-vs-division guess only changes how
// `</script` is neutralized, never whether it is.
function findLiteralSpans(str) {
    var spans = [];
    var length = str.length;
    // Per open `{`: true if it opened a template `${`.
    var braces = [];
    // Per open `(`: true if it follows `if`/`for`/`while`/`with`.
    var parens = [];
    var regexAllowed = true;
    var lastWord = '';
    var afterDot = false;
    var templateStart = -1;
    var regexRetryAt = 0;
    var i = 0;

    while (i < length) {
        var code = str.charCodeAt(i);

        if (templateStart >= 0) {
            if (code === 92) {
                i += 2;
            } else if (code === 96) {
                i++;
                spans.push([templateStart, i]);
                templateStart = -1;
                regexAllowed = false;
                lastWord = '';
            } else if (code === 36 && str.charCodeAt(i + 1) === 123) {
                i += 2;
                spans.push([templateStart, i]);
                templateStart = -1;
                braces.push(true);
                regexAllowed = true;
                lastWord = '';
            } else {
                i++;
            }
            continue;
        }

        if (code <= 32 || (code >= 0xA0 && WHITESPACE_REGEXP.test(str.charAt(i)))) {
            i++;
            continue;
        }

        var end;
        if (code === 39 || code === 34) {
            end = scanString(str, i, code);
            spans.push([i, end]);
            i = end;
            regexAllowed = false;
            lastWord = '';
            afterDot = false;
        } else if (code === 96) {
            templateStart = i;
            i++;
        } else if (code === 47) {
            var next = str.charCodeAt(i + 1);
            if (next === 47) {
                end = lineEnd(str, i + 2);
                spans.push([i, end]);
                i = end;
            } else if (next === 42) {
                end = str.indexOf('*/', i + 2);
                end = end === -1 ? length : end + 2;
                spans.push([i, end]);
                i = end;
            } else {
                end = regexAllowed && i >= regexRetryAt ? scanRegex(str, i) : -1;
                if (end === -1) {
                    // Avoid rescanning the same line from every later `/`.
                    if (regexAllowed && i >= regexRetryAt) {
                        regexRetryAt = lineEnd(str, i);
                    }
                    i++;
                    regexAllowed = true;
                } else {
                    spans.push([i, end]);
                    i = end;
                    regexAllowed = false;
                }
                lastWord = '';
                afterDot = false;
            }
        } else if (isIdentifierCode(code)) {
            var wordStart = i;
            while (i < length && isIdentifierCode(str.charCodeAt(i))) {
                i++;
            }
            lastWord = str.slice(wordStart, i);
            regexAllowed = !afterDot && keywordPrecedesRegex(lastWord);
            afterDot = false;
        } else {
            if (code === 123) {
                braces.push(false);
                regexAllowed = true;
            } else if (code === 125) {
                if (braces.length > 0 && braces.pop()) {
                    templateStart = i;
                } else {
                    regexAllowed = true;
                }
            } else if (code === 40) {
                parens.push(lastWord === 'if' || lastWord === 'for' || lastWord === 'while' || lastWord === 'with');
                regexAllowed = true;
            } else if (code === 41) {
                regexAllowed = parens.length > 0 ? parens.pop() : false;
            } else if (code === 93) {
                regexAllowed = false;
            } else if ((code === 43 || code === 45) && str.charCodeAt(i + 1) === code) {
                // `++` / `--`: assume postfix, so a following `/` divides.
                i++;
                regexAllowed = false;
            } else {
                regexAllowed = true;
            }
            afterDot = code === 46;
            lastWord = '';
            i++;
        }
    }

    if (templateStart >= 0) {
        spans.push([templateStart, length]);
    }
    return spans;
}

// Escape function body for XSS protection while preserving arrow function
// syntax (=>), comparison operators, and regex literals: only script end
// tags, HTML comment openers, and line terminators are escaped.
function escapeFunctionBody(str) {
    var spans = findLiteralSpans(str);

    // Matches and spans are both ordered, so one forward cursor suffices.
    var spanCursor = 0;

    str = str.replace(SCRIPT_CLOSE_REGEXP, function(match, offset) {
        while (spanCursor < spans.length && spans[spanCursor][1] <= offset) {
            spanCursor++;
        }
        var span = spans[spanCursor];
        var inLiteral = !!span && offset >= span[0] && offset < span[1];

        if (match.charAt(1) === '!') {
            if (!inLiteral) {
                // Can't be rewritten safely in code position.
                throw new TypeError('Function source contains `<!--` outside of a string, template, regular expression, or comment');
            }
            return '\\u003C!--';
        }

        if (!inLiteral) {
            // In plain code, `<` and `/` may be real tokens (comparison,
            // regex delimiter, division, ...), so they can't be rewritten
            // as unicode escapes without breaking syntax. A space is a
            // no-op here but still breaks up the `</script` sequence.
            return '< ' + match.slice(1);
        }
        // Inside a literal the text must be preserved, so unicode-escape.
        // A match can run past the literal's end into code; keep that part.
        var escapedLength = Math.min(match.length, span[1] - offset);
        return match.slice(0, escapedLength).replace(/</g, '\\u003C').replace(/\//g, '\\u002F').replace(/>/g, '\\u003E') +
            match.slice(escapedLength);
    });
    str = str.replace(/\u2028/g, '\\u2028');
    str = str.replace(/\u2029/g, '\\u2029');
    return str;
}

function generateUID() {
    var bytes = randomBytes(UID_LENGTH);
    var result = '';
    for(var i=0; i<UID_LENGTH; ++i) {
        result += bytes[i].toString(16);
    }
    return result;
}

function deleteFunctions(obj){
    var functionKeys = [];
    for (var key in obj) {
        if (typeof obj[key] === "function") {
            functionKeys.push(key);
        }
    }
    for (var i = 0; i < functionKeys.length; i++) {
        delete obj[functionKeys[i]];
    }
}

module.exports = function serialize(obj, options) {
    options || (options = {});

    // Backwards-compatibility for `space` as the second argument.
    if (typeof options === 'number' || typeof options === 'string') {
        options = {space: options};
    }

    var functions = [];
    var regexps   = [];
    var dates     = [];
    var maps      = [];
    var sets      = [];
    var arrays    = [];
    var undefs    = [];
    var infinities= [];
    var bigInts = [];

    // Returns placeholders for functions and regexps (identified by index)
    // which are later replaced by their string representation.
    function replacer(key, value) {

        // For nested function
        if(options.ignoreFunction){
            deleteFunctions(value);
        }

        if (!value && value !== undefined) {
            return value;
        }

        // If the value is an object w/ a toJSON method, toJSON is called before
        // the replacer runs, so we use this[key] to get the non-toJSONed value.
        var origValue = this[key];
        var type = typeof origValue;

        if (type === 'object') {
            if(origValue instanceof RegExp) {
                return '@__R-' + UID + '-' + (regexps.push(origValue) - 1) + '__@';
            }

            if(origValue instanceof Date) {
                return '@__D-' + UID + '-' + (dates.push(origValue) - 1) + '__@';
            }

            if(origValue instanceof Map) {
                return '@__M-' + UID + '-' + (maps.push(origValue) - 1) + '__@';
            }

            if(origValue instanceof Set) {
                return '@__S-' + UID + '-' + (sets.push(origValue) - 1) + '__@';
            }

            if(Array.isArray(origValue)) {
                var isSparse = Object.keys(origValue).length !== origValue.length;
                if (isSparse) {
                    return '@__A-' + UID + '-' + (arrays.push(origValue) - 1) + '__@';
                }
            }
        }

        if (type === 'function') {
            return '@__F-' + UID + '-' + (functions.push(origValue) - 1) + '__@';
        }

        if (type === 'undefined') {
            return '@__U-' + UID + '-' + (undefs.push(origValue) - 1) + '__@';
        }

        if (type === 'number' && !isNaN(origValue) && !isFinite(origValue)) {
            return '@__I-' + UID + '-' + (infinities.push(origValue) - 1) + '__@';
        }

        if (type === 'bigint') {
            return '@__B-' + UID + '-' + (bigInts.push(origValue) - 1) + '__@';
        }

        return value;
    }

    function serializeFunc(fn) {
      var serializedFn = fn.toString();

      // A spoofed `toString()` can return a non-string whose `replace()` is
      // attacker-controlled, which would let it pass through
      // `escapeFunctionBody()` unescaped and inject markup into the output.
      if (typeof serializedFn !== 'string') {
          throw new TypeError('Function.toString() must return a string');
      }

      if (IS_NATIVE_CODE_REGEXP.test(serializedFn)) {
          throw new TypeError('Serializing native function: ' + fn.name);
      }

      // Escape unsafe HTML characters in function body for XSS protection
      if (options.unsafe !== true) {
          serializedFn = escapeFunctionBody(serializedFn);
      }

      // pure functions, example: {key: function() {}}
      if(IS_PURE_FUNCTION.test(serializedFn)) {
          return serializedFn;
      }

      // arrow functions, example: arg1 => arg1+5
      if(IS_ARROW_FUNCTION.test(serializedFn)) {
          return serializedFn;
      }

      var argsStartsAt = serializedFn.indexOf('(');
      var def = serializedFn.substr(0, argsStartsAt)
        .trim()
        .split(' ')
        .filter(function(val) { return val.length > 0 });

      var nonReservedSymbols = def.filter(function(val) {
        return RESERVED_SYMBOLS.indexOf(val) === -1
      });

      // enhanced literal objects, example: {key() {}}
      if(nonReservedSymbols.length > 0) {
          return (def.indexOf('async') > -1 ? 'async ' : '') + 'function'
            + (def.join('').indexOf('*') > -1 ? '*' : '')
            + serializedFn.substr(argsStartsAt);
      }

      // arrow functions
      return serializedFn;
    }

    // Check if the parameter is function
    if (options.ignoreFunction && typeof obj === "function") {
        obj = undefined;
    }
    // Protects against `JSON.stringify()` returning `undefined`, by serializing
    // to the literal string: "undefined".
    if (obj === undefined) {
        return String(obj);
    }

    var str;

    // Creates a JSON string representation of the value.
    // NOTE: Node 0.12 goes into slow mode with extra JSON.stringify() args.
    if (options.isJSON && !options.space) {
        str = JSON.stringify(obj);
    } else {
        str = JSON.stringify(obj, options.isJSON ? null : replacer, options.space);
    }

    // Protects against `JSON.stringify()` returning `undefined`, by serializing
    // to the literal string: "undefined".
    if (typeof str !== 'string') {
        return String(str);
    }

    // Replace unsafe HTML and invalid JavaScript line terminator chars with
    // their safe Unicode char counterpart. This _must_ happen before the
    // regexps and functions are serialized and added back to the string.
    if (options.unsafe !== true) {
        str = str.replace(UNSAFE_CHARS_REGEXP, escapeUnsafeChars);
    }

    if (functions.length === 0 && regexps.length === 0 && dates.length === 0 && maps.length === 0 && sets.length === 0 && arrays.length === 0 && undefs.length === 0 && infinities.length === 0 && bigInts.length === 0) {
        return str;
    }

    // Replaces all occurrences of function, regexp, date, map and set placeholders in the
    // JSON string with their string representations. If the original value can
    // not be found, then `undefined` is used.
    return str.replace(PLACE_HOLDER_REGEXP, function (match, backSlash, type, valueIndex) {
        // The placeholder may not be preceded by a backslash. This is to prevent
        // replacing things like `"a\"@__R-<UID>-0__@"` and thus outputting
        // invalid JS.
        if (backSlash) {
            return match;
        }

        if (type === 'D') {
            // Validate ISO string format to prevent code injection via spoofed toISOString()
            var isoStr = String(dates[valueIndex].toISOString());
            if (!/^(?:\d{4}|[+-]\d{6})-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d{3})?Z$/.test(isoStr)) {
                throw new TypeError('Invalid Date ISO string');
            }
            return "new Date(\"" + isoStr + "\")";
        }

        if (type === 'R') {
            // Reject flags entirely if any non-flag char is present (signals tampering),
            // then verify the combination is a constructible RegExp in the current runtime.
            var rawFlags = String(regexps[valueIndex].flags);
            var flags = '';
            if (/^[gimsuydv]*$/.test(rawFlags)) {
                try { new RegExp('', rawFlags); flags = rawFlags; } catch (e) {}
            }
            var regexpSource = regexps[valueIndex].source;
            if (typeof regexpSource !== 'string') {
                throw new TypeError('RegExp.source must be a string');
            }
            return "new RegExp(" + serialize(regexpSource) + ", \"" + flags + "\")";
        }

        if (type === 'M') {
            return "new Map(" + serialize(Array.from(maps[valueIndex].entries()), options) + ")";
        }

        if (type === 'S') {
            return "new Set(" + serialize(Array.from(sets[valueIndex].values()), options) + ")";
        }

        if (type === 'A') {
            return "Array.prototype.slice.call(" + serialize(Object.assign({ length: arrays[valueIndex].length }, arrays[valueIndex]), options) + ")";
        }

        if (type === 'U') {
            return 'undefined'
        }

        if (type === 'I') {
            return infinities[valueIndex];
        }

        if (type === 'B') {
            return "BigInt(\"" + bigInts[valueIndex] + "\")";
        }

        var fn = functions[valueIndex];

        return serializeFunc(fn);
    });
}

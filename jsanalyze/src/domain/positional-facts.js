// domain/positional-facts.js — HTML/URL tokenizer automata and untainted
// positional summary lattice (`mergePositional`, `leqPositional`).
//
// Lives below `domain/product.js` so the abstract domain consumes positional
// summaries directly with zero circular requires and zero load-order
// registration hooks. Strictly iterative; zero catch clauses.

"use strict";

const { V } = require("./kinds.js");
const { freezeSet } = require("../immutable.js");
const RX = require("../regex.js");
const { extractConcatPiecesForRefutation } = require("./dom-html.js");

function freeze(set) {
  return set && set.size > 0 ? freezeSet(set) : null;
}

function isLabelled(v) {
  return !!(v && v.labels && v.labels.size > 0);
}

// --- Tokens ---------------------------------------------------------------

const CHAR_TOKENS = Object.freeze(['<', '>', '"', "'", '&', '`', '=', ':', '/', '\\']);
const WS_CHARS = '\t\n\f\r ';
const T_WS = '!ws';
const T_NUM = 'num';
const T_IDENT_WS = 'ident-ws';
const T_PATH_SEG = 'path-seg';
const T_PATH_CANON = 'path-canon';
const T_PATH_ROOT_CLAMPED = 'path-root-clamped';
const T_PATH_REL_SAFE = 'path-rel-safe';
const T_SHELL_SAFE = 'shell-safe';
// POSIX /bin/sh (§2.2) word-quoting & escaping facts:
//   * `sh-dquot-esc`: every `"`, `\`, `$`, and `` ` `` is backslash-escaped
//     with even preceding backslashes (safe inside `"..."`).
//   * `sh-word`: a single complete POSIX shell word with zero unquoted
//     operators, redirections, whitespace/IFS, expansions, or open quotes
//     (safe in argument position after a trusted command word + whitespace).
//   * `S:sq` / `S:dq` / `S:csq` / `S:cdq` / `S:arg` / `S:arg-sp`:
//     intermediate lexical states across concatenation (`+`, `Array.join`).
const T_SH_DQUOT_ESC = 'sh-dquot-esc';
const T_SH_WORD = 'sh-word';
const SH_SQUOT_OPEN = 'S:sq';
const SH_DQUOT_OPEN = 'S:dq';
const SH_CMD_SQUOT_OPEN = 'S:csq';
const SH_CMD_DQUOT_OPEN = 'S:cdq';
const SH_ARG_END = 'S:arg';
const SH_ARG_SPACE = 'S:arg-sp';
// Strict W3C CSS Syntax Level 3 token-safe value alphabet: ASCII letters,
// digits, `_`, `#`, `.`, `,`, `%`, `+`, `-`, and ASCII space (U+0020).
// Forbids `(`, `)`, `:`, `;`, `{`, `}`, `@`, `\`, `/`, `*`, `"`, `'`,
// `[`, `]`, `<`, `>`, `&`, `!`, `=`, and all C0 controls/newlines, so no
// CSS function (`url(`, `image-set(`, `expression(`), at-rule (`@import`),
// declaration/block breakout, escape sequence, or HTML tag breakout can
// ever be formed.
const T_CSS_SAFE = 'css-safe';
const CSS_SAFE_VALUE_RE = /^[A-Za-z0-9_#.,%+\- ]*$/;
// Strict ECMA-262 ASCII IdentifierName alphabet (`[A-Za-z0-9_$]`, zero whitespace
// or Unicode line terminators). In binding declaration position (`var <id> =`),
// every string over this alphabet is either a single BindingIdentifier or a
// SyntaxError, never executable injected code.
const T_JS_IDENT = 'js-ident';
const JS_IDENT_RE = /^[A-Za-z0-9_$]*$/;
const J_BIND = 'J:bind';
// ECMA-262 §12.9.4 JS string-literal backslash/quote-escaping monoids and
// lexical quote-state prefix (`J:st:<0|1|2>`):
//   * `js-bs-even`: every maximal run of `\` has even length (closed under concat).
//   * `js-squot-esc`: string tokenizes over `((Σ \ {\, '}) | \c)*` — safe inside `'...'`.
//   * `js-dquot-esc`: symmetric fact for `"..."`.
const T_JS_BS_EVEN = 'js-bs-even';
const T_JS_SQUOT_ESC = 'js-squot-esc';
const T_JS_DQUOT_ESC = 'js-dquot-esc';
const J_PREFIX = 'J:st:';
const T_ENT = '&ent';
const T_ATOM = 'atom';
const T_MARKUP = 'markup';
const U_PREFIX = 'U:st:';
const U_ASCII = 'U:ascii';
const H_PREFIX = 'H:end:';
const H_NO_DOC_NAMED = 'H:no-doc-named';
const H_NO_ON_ATTR = 'H:no-on-attr';
// WHATWG HTML §3.1.5 (Document named properties: embed, form, iframe, img,
// object) plus HTML5 tree-builder alias/quirk/foreign-content tags that can
// produce one of those elements or switch into opaque parsing states.
const DOC_NAMED_OR_FORM_TAGS = freezeSet([
  'embed', 'form', 'iframe', 'img', 'image', 'object', 'isindex', 'noscript', 'plaintext', 'svg', 'math',
]);

const C_HTML = 'html';
const C_URL = 'url';
const C_NAV = 'navigation';
const C_ORIGIN = 'url-origin';
const C_CODE = 'code';
const C_CODE_PARAM = 'code-param';
const C_CSS = 'css';
const C_CSS_SAFE_HOLES = 'C:safe-holes';
const C_NO_CSS_RES = 'C:no-res';
const CSS_NO_RES_CHAR_RE = /[(@\\]/;
const WHOLE_HTML_DELIMS = Object.freeze(['<', '>', '/']);
function wholeCharToken(c) { return 'W:!' + c; }
const C_PATH = 'path';
const C_COMMAND = 'command';

function charToken(c) { return '!' + c; }

// Text-context threshold. Markup needs a '<' to start a tag, so "no '<'"
// alone already makes text inert. The engine nevertheless DROPS a flow
// in element text only for a value that also lacks '>' and '"': a
// function that escapes less than that is a partial escaper — inert
// here, exploitable the moment its result is reused in an attribute —
// and stays a reported flow, which the taint-report consumer's
// HTML-context oracle then classifies ("unsolvable" in text context)
// instead of the engine silently discarding it. The single quote is
// checked exactly where it matters (a single-quoted attribute value).
function inertAsText(facts) {
  return !!(facts && facts.has('!<') && facts.has('!>') && facts.has('!"'));
}

function isContentToken(t) {
  return t === T_WS || t === T_NUM || t === T_IDENT_WS || t === T_PATH_SEG ||
    t === T_SHELL_SAFE || t === T_CSS_SAFE || t === T_JS_IDENT || t === T_ENT ||
    (t.length === 2 && t[0] === '!' && CHAR_TOKENS.indexOf(t[1]) !== -1);
}

function findPrefixed(set, prefix) {
  if (!set) return null;
  for (const t of set) {
    if (t.length > prefix.length && t.startsWith(prefix)) return t.slice(prefix.length);
  }
  return null;
}

// --- URL-prefix automaton --------------------------------------------------
//
// Decides, from the START of a URL string, whether its scheme (and
// origin) can still be chosen by an attacker. It follows the WHATWG URL
// parser where that matters: leading C0-control/space is stripped, TAB
// / LF / CR are removed everywhere, schemes are ASCII case-insensitive,
// `\` is `/` for special schemes, extra slashes before the host are
// skipped.
//
// States (strings):
//   '0'      nothing yet
//   'x:<p>'  fixed text <p> so far is a proper prefix-or-whole of a
//            safe scheme name (may still become "<scheme>:")
//   'X'      fixed alpha-led scheme-character text that is not a safe
//            scheme prefix (e.g. "java")
//   'T'      attacker-derived text with no ':' and no '/' '\' so far
//            (possibly empty)
//   'Ts'     attacker-derived text with no ':' (may contain slashes)
//   '/'      exactly one leading slash
//   'a0' 'a1' after "http:" / "http:/"
//   'hE'     in the authority, host still empty
//   'h1'     in the authority, host so far fixed by trusted text
//   'h0'     in the authority, host influenced by the attacker
//   'O'      decided: scheme safe AND origin not attacker-chosen
//   'S'      decided: scheme safe, origin may be attacker-chosen
//   'J'      trusted text selected a script / unknown scheme
//            (`javascript:` …): what follows is code
//   'W' 'Wo' the value AS A WHOLE resolves to a safe-scheme URL ('Wo':
//            with a non-attacker origin), proven by parsing it; nothing
//            is known once more text is appended
//   'B'      attacker-influenced scheme: unsafe
const SPECIAL_SAFE_SCHEMES = Object.freeze(['http', 'https', 'ws', 'wss', 'ftp']);
const OTHER_SAFE_SCHEMES = Object.freeze(['mailto', 'tel', 'sms']);
const ALL_SAFE_SCHEMES = Object.freeze(SPECIAL_SAFE_SCHEMES.concat(OTHER_SAFE_SCHEMES));

function isSafeSchemePrefix(p) {
  for (let i = 0; i < ALL_SAFE_SCHEMES.length; i++) {
    if (ALL_SAFE_SCHEMES[i].startsWith(p)) return true;
  }
  return false;
}

function isAlphaCode(c) { return (c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A); }
function isSchemeCode(c) {
  return isAlphaCode(c) || (c >= 0x30 && c <= 0x39) || c === 0x2B || c === 0x2D || c === 0x2E;
}

// One character. `chosen` = the character at this position is not fixed
// by trusted text (an attacker picks it from a set).
function urlStep(st, c, chosen) {
  if (c === 0x09 || c === 0x0A || c === 0x0D) return st;
  if (st === 'O' || st === 'S' || st === 'J' || st === 'B') return st;
  if (st === 'W' || st === 'Wo') return 'B';
  const isSlash = c === 0x2F || c === 0x5C;
  if (st === '0') {
    if (c <= 0x20) return '0';
    if (isAlphaCode(c)) {
      if (chosen) return 'T';
      const p = String.fromCharCode(c).toLowerCase();
      return isSafeSchemePrefix(p) ? 'x:' + p : 'X';
    }
    if (isSlash) return '/';
    return 'O';
  }
  if (st === 'X' || st.charCodeAt(0) === 0x78 /* x:<p> */) {
    const p = st === 'X' ? null : st.slice(2);
    if (isSchemeCode(c)) {
      if (chosen) return 'T';
      if (p === null) return 'X';
      const np = p + String.fromCharCode(c).toLowerCase();
      return isSafeSchemePrefix(np) ? 'x:' + np : 'X';
    }
    if (c === 0x3A) {
      if (p !== null && SPECIAL_SAFE_SCHEMES.indexOf(p) !== -1) return 'a0';
      if (p !== null && OTHER_SAFE_SCHEMES.indexOf(p) !== -1) return 'S';
      return chosen ? 'B' : 'J';
    }
    return 'O';
  }
  if (st === 'T') {
    if (c <= 0x20) return 'T';
    if (isSchemeCode(c)) return 'T';
    if (c === 0x3A) return 'B';
    if (isSlash) return '/';
    return 'O';
  }
  if (st === 'Ts') {
    if (c <= 0x20) return 'Ts';
    if (isSchemeCode(c)) return 'Ts';
    if (c === 0x3A) return 'B';
    return 'S';
  }
  if (st === '/') {
    return isSlash ? 'hE' : 'O';
  }
  if (st === 'a0') return isSlash ? 'a1' : 'S';
  if (st === 'a1') return isSlash ? 'hE' : 'S';
  if (st === 'hE') {
    if (isSlash) return 'hE';
    if (c === 0x3F || c === 0x23) return 'S';
    return chosen ? 'h0' : 'h1';
  }
  if (st === 'h1') {
    if (isSlash || c === 0x3F || c === 0x23) return 'O';
    if (c === 0x40) return chosen ? 'h0' : 'hE';
    return chosen ? 'h0' : 'h1';
  }
  if (st === 'h0') {
    if (isSlash || c === 0x3F || c === 0x23) return 'S';
    return 'h0';
  }
  return 'B';
}

function urlRun(st, text) {
  for (let i = 0; i < text.length; i++) {
    st = urlStep(st, text.charCodeAt(i), false);
    if (st === 'O' || st === 'S' || st === 'J' || st === 'B') return st;
  }
  return st;
}

// Run the URL automaton over trusted `text` while tracking whether any
// decision into `'O'` / `'S'` relied only on ASCII characters (`<= 0x7E`)
// and was not triggered by a strippable whitespace character (`<= 0x20`).
function urlRunAscii(st, asciiSoFar, text) {
  let u = st;
  let ascii = !!asciiSoFar;
  for (let i = 0; i < text.length; i++) {
    if (u === 'O' || u === 'S' || u === 'J' || u === 'B') break;
    const c = text.charCodeAt(i);
    if (c > 0x7E) ascii = false;
    const next = urlStep(u, c, false);
    if ((next === 'O' || next === 'S') && c <= 0x20) ascii = false;
    u = next;
  }
  return { u, ascii: ascii && u !== 'J' && u !== 'B' };
}

// True iff `text` drives the URL automaton from `'0'` into a prefix state
// (with `urlAfterArbitrary(st) !== 'B'`) using only ASCII (`<= 0x7E`),
// and the transition is not undone by `trim*()` or case folding.
function urlPrefixIsAscii(text) {
  if (typeof text !== 'string' || text.length === 0) return false;
  let st = '0';
  let lastNonWsSt = '0';
  for (let i = 0; i < text.length; i++) {
    const c = text.charCodeAt(i);
    if (c > 0x7E) return false;
    st = urlStep(st, c, false);
    if (c > 0x20) lastNonWsSt = st;
    if (st === 'O' || st === 'S') return c > 0x20;
    if (st === 'J' || st === 'B') return false;
  }
  const after = urlAfterArbitrary(st);
  return after !== 'B' && urlAfterArbitrary(lastNonWsSt) === after;
}

const PRINTABLE_ASCII_SET = Object.freeze([[0x21, 0x7E]]);

// Representative characters of the automaton's character categories.
const URL_CATEGORY_REPS = Object.freeze([
  0x20,       // leading-strippable control / space
  0x09,       // removed everywhere
  0x61,       // alpha
  0x31,       // other scheme characters
  0x3A, 0x2F, 0x5C, 0x3F, 0x23, 0x40,
  0x5F,       // everything else
]);
const URL_CATEGORY_SETS = Object.freeze([
  RX.csNormalize([[0x00, 0x08], [0x0B, 0x0C], [0x0E, 0x20]]),
  RX.csNormalize([[0x09, 0x0A], [0x0D, 0x0D]]),
  RX.csNormalize([[0x41, 0x5A], [0x61, 0x7A]]),
  RX.csNormalize([[0x30, 0x39], [0x2B, 0x2B], [0x2D, 0x2E]]),
  [[0x3A, 0x3A]], [[0x2F, 0x2F]], [[0x5C, 0x5C]], [[0x3F, 0x3F]], [[0x23, 0x23]], [[0x40, 0x40]],
  null,
]);
const URL_OTHER_SET = (() => {
  let acc = [];
  for (let i = 0; i < URL_CATEGORY_SETS.length; i++) {
    if (URL_CATEGORY_SETS[i]) acc = RX.csUnion(acc, URL_CATEGORY_SETS[i]);
  }
  return RX.csNegate(acc);
})();

// If `set` denotes one fixed character up to ASCII case (a literal in a
// regex, possibly closed under /i), return its lower-case code; else -1.
function fixedCharOf(set) {
  if (set === null) return -1;
  const n = RX.csSize(set);
  if (n === 1) return set[0][0];
  if (n > 4) return -1;
  let lower = -1;
  for (let i = 0; i < set.length; i++) {
    for (let cp = set[i][0]; cp <= set[i][1]; cp++) {
      let canon = cp;
      if (cp >= 0x41 && cp <= 0x5A) canon = cp + 32;
      else if (cp === 0x17F) canon = 0x73;
      else if (cp === 0x212A) canon = 0x6B;
      if (lower === -1) lower = canon;
      else if (lower !== canon) return -1;
    }
  }
  return isAlphaCode(lower) ? lower : -1;
}

// Step over a regex edge consuming one character from `set`.
function urlStepSet(st, set) {
  const out = new Set();
  const fixed = fixedCharOf(set);
  if (fixed !== -1) {
    out.add(urlStep(st, fixed, false));
    return out;
  }
  for (let i = 0; i < URL_CATEGORY_REPS.length; i++) {
    const catSet = URL_CATEGORY_SETS[i] || URL_OTHER_SET;
    if (set === null || RX.csIntersects(set, catSet)) {
      out.add(urlStep(st, URL_CATEGORY_REPS[i], true));
    }
  }
  return out;
}

// A string that ENDS in state `st`: is it inert as a navigation URL /
// does it have a non-attacker origin?
function urlFinalSchemeSafe(st) { return st !== 'J' && st !== 'B'; }
function urlFinalOriginSafe(st) {
  return st === '0' || st === 'X' || st === 'T' || st === '/' || st === 'h1' || st === 'O' ||
    st === 'Wo' || st.charCodeAt(0) === 0x78;
}
// A string with a prefix reaching `st`, followed by ARBITRARY attacker
// text: which decided state does it collapse to ('O', 'S' or 'B')?
function urlAfterArbitrary(st) {
  if (st === 'O') return 'O';
  if (st === 'S' || st === '/' || st === 'a0' || st === 'a1' || st === 'hE' || st === 'h1' || st === 'h0') return 'S';
  return 'B';
}

// A tainted atom with facts `facts` placed at state `st`. `decoded`:
// the atom sits in an HTML attribute value, i.e. character references
// are decoded before the URL is parsed.
function urlHole(st, facts, decoded) {
  if (st === 'O' || st === 'S' || st === 'B') return st;
  if (st === 'J') return facts && facts.has(T_NUM) ? 'J' : 'B';
  if (st === 'W' || st === 'Wo') return 'B';
  const has = (t) => !!(facts && facts.has(t));
  // Character-absence facts survive entity decoding only when no
  // reference can decode to the character.
  const stable = !decoded || has(charToken('&')) || has(T_ENT);
  const noColon = stable && has(charToken(':'));
  const noSlash = stable && has(charToken('\\')) && has(charToken('/')) && !(decoded && has(T_ENT) && !has(charToken('&')));
  if (st === '0') {
    const own = findPrefixed(facts, U_PREFIX);
    if (own !== null && stable) return own;
    if (noColon) return noSlash ? 'T' : 'Ts';
    return 'B';
  }
  if (st === 'X' || st.charCodeAt(0) === 0x78) return noColon ? 'T' : 'B';
  if (st === 'T') return noColon ? (noSlash ? 'T' : 'Ts') : 'B';
  if (st === 'Ts') return noColon ? 'Ts' : 'B';
  if (st === '/') return noSlash ? '/' : 'S';
  return 'S';
}

// A trusted, non-concrete string at state `st`: assumed empty or benign.
function urlTrusted(st) {
  return st === 'hE' ? 'h1' : st;
}

// --- HTML tokenizer state --------------------------------------------------
//
// A faithful-enough subset of the WHATWG tokenizer to know, at any
// offset of trusted markup, what kind of place a tainted atom would land
// in. State object:
//   k     'data' | 'tagopen' | 'endtagopen' | 'tagname' | 'battr' |
//         'attrname' | 'aattrname' | 'battrval' | 'val' | 'aval' |
//         'selfclose' | 'bogus' | 'decl' | 'comment' | 'raw' |
//         'plaintext' | 'unknown'
//   tag   current tag name / raw-text element name (lower case)
//   end   the current tag is an end tag
//   attr  current attribute name (lower case)
//   q     'd' | 's' | 'u' quoting of the current value
//   ac    attribute class: 'p' plain, 'u' URL (scheme), 'o' URL (origin),
//         'c' code-like (event handler, style, srcdoc, refresh)
//   u     URL automaton state of the current URL attribute value
//   m     partial match buffer (end tag in raw text, `<!-` …)
//   c     comment sub-state
//   rk    raw-text kind: 'rcdata' | 'rawtext' | 'script' | 'style'
//   fo    foreign content (svg / math) has been opened
const HTML_DATA = Object.freeze({ k: 'data' });
const HTML_UNKNOWN = Object.freeze({ k: 'unknown' });

function htmlSer(s) {
  if (s.k === 'data' && !s.fo) return 'data';
  return [s.k, s.tag || '', s.end ? '1' : '', s.attr || '', s.q || '', s.ac || '', s.u || '',
    s.m || '', s.c || '', s.rk || '', s.fo ? '1' : ''].join('\u0001');
}

function htmlDe(str) {
  if (str === 'data') return HTML_DATA;
  const f = str.split('\u0001');
  if (f.length !== 11) return HTML_UNKNOWN;
  const s = { k: f[0] };
  if (f[1]) s.tag = f[1];
  if (f[2]) s.end = true;
  if (f[3]) s.attr = f[3];
  if (f[4]) s.q = f[4];
  if (f[5]) s.ac = f[5];
  if (f[6]) s.u = f[6];
  if (f[7]) s.m = f[7];
  if (f[8]) s.c = f[8];
  if (f[9]) s.rk = f[9];
  if (f[10]) s.fo = true;
  return s;
}

const RAW_KINDS = Object.freeze({
  script: 'script', style: 'style',
  textarea: 'rcdata', title: 'rcdata',
  xmp: 'rawtext', iframe: 'rawtext', noembed: 'rawtext', noframes: 'rawtext',
});

function isWsCode(c) { return c === 0x09 || c === 0x0A || c === 0x0C || c === 0x0D || c === 0x20; }
function lowerChar(c) {
  return (c >= 0x41 && c <= 0x5A) ? String.fromCharCode(c + 32) : String.fromCharCode(c);
}

// Classify an attribute from the TypeDB: the element type's property
// sink for the attribute, then the element-independent attribute sinks.
// When no TypeDB is provided, non-event attributes stay unclassified ('?')
// until a TypeDB resolves them via `valueClassFor`, preserving soundness
// without coupling the domain layer to any default browser TypeDB.
function attrClass(db, tag, attr) {
  if (attr.startsWith('on')) return 'c';
  if (!db) return '?';
  const typeName = db.tagMap && Object.prototype.hasOwnProperty.call(db.tagMap, tag) ? db.tagMap[tag] : null;
  if (typeName) {
    const idx = attrSinkIndex(db);
    const byAttr = idx[typeName];
    if (byAttr && Object.prototype.hasOwnProperty.call(byAttr, attr)) return byAttr[attr];
  }
  const generic = db.attrSinks && Object.prototype.hasOwnProperty.call(db.attrSinks, attr) ? db.attrSinks[attr] : null;
  if (generic === 'css') return 's';
  if (generic === 'code' || generic === 'html') return 'c';
  if (generic === 'url' && (!typeName || attr.indexOf(':') !== -1)) return 'u';
  return 'p';
}

// typeName -> { lower-case attribute name -> class }, built once per
// TypeDB from the property sinks of every tag-mapped element type
// (walking `extends`).
const _attrSinkIndexMemo = new WeakMap();
function attrSinkIndex(db) {
  const cached = _attrSinkIndexMemo.get(db);
  if (cached) return cached;
  const out = Object.create(null);
  const types = db.types || {};
  for (const tag in db.tagMap) {
    if (!Object.prototype.hasOwnProperty.call(db.tagMap, tag)) continue;
    const typeName = db.tagMap[tag];
    if (out[typeName]) continue;
    const byAttr = Object.create(null);
    const seen = new Set();
    let cur = typeName;
    while (cur && !seen.has(cur)) {
      seen.add(cur);
      const td = types[cur];
      if (!td) break;
      if (td.props) {
        for (const p in td.props) {
          if (!Object.prototype.hasOwnProperty.call(td.props, p)) continue;
          const desc = td.props[p];
          if (!desc || !desc.sink) continue;
          const a = p.toLowerCase();
          if (Object.prototype.hasOwnProperty.call(byAttr, a)) continue;
          let cls = 'c';
          if (desc.sink === 'url' || desc.sink === 'navigation') {
            cls = (desc.exploit === 'url-script' || desc.exploit === 'ssrf') ? 'o'
              : (desc.exploit === 'url-javascript-scheme' ? 'u' : 'c');
          } else if (desc.sink === 'css') {
            cls = 's';
          } else if (desc.sink === 'text') {
            cls = 'p';
          }
          byAttr[a] = cls;
        }
      }
      cur = td.extends || null;
    }
    out[typeName] = byAttr;
  }
  _attrSinkIndexMemo.set(db, out);
  return out;
}

// Advance the tokenizer over trusted text. Returns the new state object;
// `sink.bad` is set when a URL attribute value turns into an
// attacker-influenced unsafe URL while reading trusted text (the
// attacker supplied the scheme name, the trusted text the colon).
function htmlRun(db, state, text, sink) {
  if (state.k === 'unknown' || state.k === 'plaintext') {
    if (sink) {
      sink.hasDocNamed = true;
      sink.hasOnAttr = true;
    }
    return state;
  }
  if (text.length === 0) return state;
  let s = Object.assign({}, state);
  const flushPendingNamed = () => {
    if (s._pendingNamed && sink && sink.namedEntries) {
      sink.namedEntries.push({ exact: '', prefix: '', hasHole: false, hasAmp: false, attr: s._pendingNamed });
    }
    delete s._pendingNamed;
  };
  const flushNamedVal = () => {
    if (s._nv !== undefined && sink && sink.namedEntries) {
      sink.namedEntries.push({
        exact: (!s._nvHasHole && !s._nvHasAmp) ? s._nv : null,
        prefix: (!s._nvHasAmp && s._nv.length > 0) ? s._nv : null,
        hasHole: !!s._nvHasHole,
        hasAmp: !!s._nvHasAmp,
        attr: s._nvAttr || 'id',
      });
    }
    delete s._nv;
    delete s._nvHasHole;
    delete s._nvHasAmp;
    delete s._nvAttr;
    if (s._cv !== undefined && sink && sink.classEntries) {
      sink.classEntries.push({
        exact: (!s._cvHasHole && !s._cvHasAmp) ? s._cv : null,
      });
    }
    delete s._cv;
    delete s._cvHasHole;
    delete s._cvHasAmp;
  };
  const checkAttr = () => {
    if (sink && !s.end) {
      if (s.attr === 'form') sink.hasDocNamed = true;
      if (s.attr === 'id' || s.attr === 'name') {
        sink.hasIdOrName = true;
        if (sink.namedEntries) s._pendingNamed = s.attr;
      }
      if (typeof s.attr === 'string' && s.attr.startsWith('on')) {
        sink.hasOnAttr = true;
        if (sink.onAttrs) sink.onAttrs.add(s.attr);
      }
      if (sink.attrs && s.attr) sink.attrs.add(s.attr);
    }
  };
  const emitTag = () => {
    flushPendingNamed();
    flushNamedVal();
    const tag = s.tag || '';
    const fo = !!s.fo;
    if (s.end) {
      if (sink && sink.tags && (tag === 'p' || tag === 'br')) sink.tags.add(tag);
      s = fo ? { k: 'data', fo: true } : { k: 'data' };
      return;
    }
    if (sink && sink.tags && tag) {
      sink.tags.add(tag);
      if (tag === 'image') sink.tags.add('img');
      if (tag === 'table') { sink.tags.add('tbody'); sink.tags.add('colgroup'); }
      if (tag === 'tr' || tag === 'td' || tag === 'th') sink.tags.add('tbody');
      if (tag === 'col') sink.tags.add('colgroup');
    }
    if (sink && DOC_NAMED_OR_FORM_TAGS.has(tag)) sink.hasDocNamed = true;
    if (sink && (tag === 'isindex' || tag === 'noscript' || tag === 'plaintext' || tag === 'svg' || tag === 'math')) {
      sink.hasIdOrName = true;
      sink.hasOnAttr = true;
      sink.unsupported = true;
    }
    if (sink && (tag === 'script' || tag === 'iframe' || tag === 'template')) {
      sink.unsupported = true;
    }
    if (tag === 'svg' || tag === 'math') { s = { k: 'data', fo: true }; return; }
    if (tag === 'plaintext') { s = { k: 'plaintext' }; return; }
    if (tag === 'noscript') { s = { k: 'unknown' }; return; }
    if (Object.prototype.hasOwnProperty.call(RAW_KINDS, tag)) {
      // Inside foreign content these elements are ordinary elements,
      // unless an HTML integration point intervened: undecidable here.
      if (fo && tag !== 'script') { s = { k: 'unknown' }; return; }
      s = { k: 'raw', tag, rk: RAW_KINDS[tag], m: '' };
      if (fo) s.fo = true;
      return;
    }
    s = fo ? { k: 'data', fo: true } : { k: 'data' };
  };
  const startValue = (q) => {
    delete s._pendingNamed;
    s.k = 'val';
    s.q = q;
    s.ac = attrClass(db, s.tag || '', s.attr || '');
    s.u = (s.ac === 'u' || s.ac === 'o') ? '0' : '';
    if (sink && sink.namedEntries && !s.end && (s.attr === 'id' || s.attr === 'name')) {
      s._nv = '';
      s._nvHasHole = false;
      s._nvHasAmp = false;
      s._nvAttr = s.attr;
    }
    if (sink && sink.classEntries && !s.end && s.attr === 'class') {
      s._cv = '';
      s._cvHasHole = false;
      s._cvHasAmp = false;
    }
  };
  const valueChar = (c) => {
    if (s._nv !== undefined) {
      if (c === 0x26 || c === 0x00) s._nvHasAmp = true;
      else if (!s._nvHasHole) s._nv += String.fromCharCode(c);
    }
    if (s._cv !== undefined) {
      if (c === 0x26 || c === 0x00) s._cvHasAmp = true;
      else if (!s._cvHasHole) s._cv += String.fromCharCode(c);
    }
    if (s.ac !== 'u' && s.ac !== 'o') return;
    // A character reference in trusted URL text: its decoded value is
    // not modelled, so the URL prefix becomes undecided-for-good unless
    // already decided.
    if (c === 0x26) {
      if (s.u !== 'O' && s.u !== 'S' && s.u !== 'J' && s.u !== 'B') {
        s.u = (s.u === 'T' || s.u === 'Ts') ? 'B' : 'J';
        if (s.u === 'B' && sink) sink.bad = true;
      }
      return;
    }
    const before = s.u;
    s.u = urlStep(s.u, c, false);
    if (s.u === 'B' && before !== 'B' && sink) sink.bad = true;
  };
  let i = 0;
  const n = text.length;
  while (i < n) {
    const c = text.charCodeAt(i);
    switch (s.k) {
      case 'data':
        if (c === 0x3C) s.k = 'tagopen';
        i++;
        break;
      case 'tagopen':
        if (isAlphaCode(c)) { s.k = 'tagname'; s.tag = lowerChar(c); s.end = false; i++; }
        else if (c === 0x21) { s.k = 'decl'; s.m = ''; i++; }
        else if (c === 0x2F) { s.k = 'endtagopen'; i++; }
        else if (c === 0x3F) { s.k = 'bogus'; i++; }
        else { s.k = 'data'; }                       // reprocess in data
        break;
      case 'endtagopen':
        if (isAlphaCode(c)) { s.k = 'tagname'; s.tag = lowerChar(c); s.end = true; i++; }
        else if (c === 0x3E) { s.k = 'data'; i++; }
        else { s.k = 'bogus'; i++; }
        break;
      case 'tagname':
        if (isWsCode(c)) s.k = 'battr';
        else if (c === 0x2F) s.k = 'selfclose';
        else if (c === 0x3E) emitTag();
        else s.tag += lowerChar(c);
        i++;
        break;
      case 'battr':
        if (isWsCode(c)) { i++; }
        else if (c === 0x2F) { s.k = 'selfclose'; i++; }
        else if (c === 0x3E) { emitTag(); i++; }
        else { s.k = 'attrname'; s.attr = lowerChar(c); i++; }
        break;
      case 'attrname':
        if (isWsCode(c)) { checkAttr(); s.k = 'aattrname'; }
        else if (c === 0x2F) { checkAttr(); flushPendingNamed(); s.k = 'selfclose'; }
        else if (c === 0x3E) { checkAttr(); emitTag(); }
        else if (c === 0x3D) { checkAttr(); s.k = 'battrval'; }
        else s.attr += lowerChar(c);
        i++;
        break;
      case 'aattrname':
        if (isWsCode(c)) { i++; }
        else if (c === 0x2F) { flushPendingNamed(); s.k = 'selfclose'; i++; }
        else if (c === 0x3D) { s.k = 'battrval'; i++; }
        else if (c === 0x3E) { emitTag(); i++; }
        else { flushPendingNamed(); s.k = 'attrname'; s.attr = lowerChar(c); i++; }
        break;
      case 'battrval':
        if (isWsCode(c)) { i++; }
        else if (c === 0x22) { startValue('d'); i++; }
        else if (c === 0x27) { startValue('s'); i++; }
        else if (c === 0x3E) { emitTag(); i++; }
        else { startValue('u'); }                    // reprocess as value
        break;
      case 'val':
        if (s.q === 'd' && c === 0x22) { flushNamedVal(); s.k = 'aval'; }
        else if (s.q === 's' && c === 0x27) { flushNamedVal(); s.k = 'aval'; }
        else if (s.q === 'u' && isWsCode(c)) { flushNamedVal(); s.k = 'battr'; }
        else if (s.q === 'u' && c === 0x3E) { emitTag(); }
        else valueChar(c);
        i++;
        break;
      case 'aval':
        if (isWsCode(c)) { s.k = 'battr'; i++; }
        else if (c === 0x2F) { s.k = 'selfclose'; i++; }
        else if (c === 0x3E) { emitTag(); i++; }
        else { s.k = 'battr'; }                      // reprocess
        break;
      case 'selfclose':
        if (c === 0x3E) { emitTag(); i++; }
        else { s.k = 'battr'; }                      // reprocess
        break;
      case 'bogus':
        if (c === 0x3E) s = s.fo ? { k: 'data', fo: true } : { k: 'data' };
        i++;
        break;
      case 'endtagwait':
        // After `</` + untainted delimiter-free piece (`has(!>, !", !', !ws)`):
        // immediate `>` closes the end tag or bogus comment directly to `data`;
        // any other character (e.g. attribute text) could diverge between
        // end-tag and bogus-comment states, so degrade soundly to `unknown`.
        if (c === 0x3E) { s = s.fo ? { k: 'data', fo: true } : { k: 'data' }; i++; }
        else { s = { k: 'unknown' }; i = n; }
        break;
      case 'decl':
        if (s.m === '' && c === 0x2D) { s.m = '-'; i++; }
        else if (s.m === '-' && c === 0x2D) { s.k = 'comment'; s.c = 'start'; s.m = ''; i++; }
        else if (s.fo && c === 0x5B) { s = { k: 'unknown' }; i = n; }   // CDATA in foreign content
        else { s.k = 'bogus'; s.m = ''; }            // reprocess
        break;
      case 'comment': {
        const cs = s.c;
        if (cs === 'start') {
          if (c === 0x2D) s.c = 'startdash';
          else if (c === 0x3E) s = s.fo ? { k: 'data', fo: true } : { k: 'data' };
          else s.c = 'body';
        } else if (cs === 'startdash') {
          if (c === 0x2D) s.c = 'end';
          else if (c === 0x3E) s = s.fo ? { k: 'data', fo: true } : { k: 'data' };
          else s.c = 'body';
        } else if (cs === 'body') {
          if (c === 0x2D) s.c = 'enddash';
        } else if (cs === 'enddash') {
          s.c = c === 0x2D ? 'end' : 'body';
        } else if (cs === 'end') {
          if (c === 0x3E) s = s.fo ? { k: 'data', fo: true } : { k: 'data' };
          else if (c === 0x21) s.c = 'endbang';
          else if (c !== 0x2D) s.c = 'body';
        } else {
          if (c === 0x2D) s.c = 'enddash';
          else if (c === 0x3E) s = s.fo ? { k: 'data', fo: true } : { k: 'data' };
          else s.c = 'body';
        }
        i++;
        break;
      }
      case 'raw': {
        // Looking for `</tag` followed by whitespace, `/` or `>`.
        const m = s.m || '';
        const want = '</' + s.tag;
        if (m === '<?') {
          // A preceding tainted hole lacked `/` (so it could not form `</`
          // itself) but MAY have ended with `<`. If the next literal char is
          // `/`, the attacker could form `</` across the boundary; otherwise
          // HTML5 §13.2.5.13/15 resets or starts a fresh `<`.
          if (c === 0x2F) { if (sink) sink.bad = true; s = { k: 'unknown' }; i = n; break; }
          if (c === 0x3C) { s.m = '<'; i++; break; }
          s.m = '';
          i++;
          break;
        }
        if (m.length === want.length) {
          if (isWsCode(c)) { s = { k: 'battr', tag: s.tag, end: true, fo: s.fo }; if (!s.fo) delete s.fo; i++; }
          else if (c === 0x2F) { s = { k: 'selfclose', tag: s.tag, end: true, fo: s.fo }; if (!s.fo) delete s.fo; i++; }
          else if (c === 0x3E) { s = s.fo ? { k: 'data', fo: true } : { k: 'data' }; i++; }
          else { s.m = ''; }                         // not an end tag: reprocess
          break;
        }
        const ch = lowerChar(c);
        if (ch === want[m.length]) {
          s.m = m + ch;
          i++;
        } else if (m.length > 0) {
          // A script containing `<!--` can enter the "double escaped"
          // tokenizer states where `</script>` no longer closes it.
          if (s.rk === 'script' && m === '<' && c === 0x21) { s = { k: 'unknown' }; i = n; break; }
          s.m = '';                                  // reprocess from scratch
        } else {
          i++;
        }
        break;
      }
      default:
        i = n;
        break;
    }
  }
  if (sink && (s.k === 'unknown' || s.k === 'plaintext')) {
    sink.hasDocNamed = true;
    sink.hasOnAttr = true;
  }
  return s;
}

// Place a tainted atom carrying `facts` at tokenizer state `st`.
// Returns { ok, state }.
function htmlHole(db, st, facts) {
  const has = (t) => !!(facts && facts.has(t));
  // An atom right after `attr=` starts an unquoted value.
  const s = valueClassFor(db, resolveValueStart(db, st));
  if (has(T_NUM)) {
    // In `tagopen` / `endtagopen` (`<` or `</`), `NaN` / `Infinity` /
    // `true` / `false` begin with ASCII letters and enter `tagname`, NOT
    // `data` — transition conservatively to `HTML_UNKNOWN`.
    if (s.k === 'tagopen' || s.k === 'endtagopen') {
      return { ok: false, state: HTML_UNKNOWN };
    }
    if (s.k === 'unknown') return { ok: false, state: s };
    if (s.k === 'val' && (s.ac === 'u' || s.ac === 'o')) {
      const u = urlHole(s.u, facts, true);
      const next = Object.assign({}, s, { u });
      if (u === 'B') return { ok: false, state: next };
      // Numeric values can be decimal IPv4 addresses (`https://2130706433/pwn.js`),
      // so T_NUM is NOT safe in host/origin position (`s.ac === 'o'`).
      if (s.ac === 'o' && (u === 'S' || u === 'Ts')) return { ok: false, state: next };
      return { ok: true, state: next };
    }
    return { ok: true, state: s };
  }
  switch (s.k) {
    case 'data':
      if (inertAsText(facts)) return { ok: true, state: s };
      if (has(T_MARKUP) && has(T_ATOM) && !s.fo) return { ok: true, state: s };
      return { ok: false, state: s };
    case 'plaintext':
      return { ok: true, state: s };
    case 'raw':
      if (s.rk === 'rcdata' || s.rk === 'rawtext') {
        if (!s.m && inertAsText(facts)) {
          return { ok: true, state: s };
        }
        // HTML5 §13.2.5.12–15: exiting RCDATA (`<textarea>`, `<title>`) or
        // RAWTEXT (`<xmp>`, `<iframe>`, `<noembed>`, `<noframes>`) requires
        // `</tag`. A tainted hole lacking `/` (`!/`) can never emit `</` or
        // combine with a preceding `<` to start `</`, though if empty or
        // ending with `<` it can leave a trailing `<` (`m: '<?'`).
        if ((!s.m || s.m === '<' || s.m === '<?') && has(charToken('/'))) {
          const nextM = (!s.m && has(charToken('<'))) ? '' : '<?';
          return { ok: true, state: Object.assign({}, s, { m: nextM }) };
        }
      }
      return { ok: false, state: s };
    case 'val': {
      const cur = s;
      const q = cur.q;
      let quoteOk;
      if (q === 'd') quoteOk = has(charToken('"'));
      else if (q === 's') quoteOk = has(charToken("'"));
      else {
        quoteOk = has(T_WS) && has(charToken('>')) && has(charToken('"')) && has(charToken("'")) &&
          has(charToken('=')) && has(charToken('<')) && has(charToken('`'));
      }
      if (!quoteOk) return { ok: false, state: cur };
      if (cur.ac === 'p') return { ok: true, state: cur };
      if (cur.ac === 's') {
        return { ok: !!(facts && facts.has(C_CSS) && facts.has('!&')), state: cur };
      }
      if (cur.ac === 'c' || cur.ac === '?') return { ok: false, state: cur };
      const u = urlHole(cur.u, facts, true);
      const next = Object.assign({}, cur, { u });
      if (u === 'B') return { ok: false, state: next };
      // An origin-class attribute must not let the attacker pick the
      // host: 'Ts' / 'S' already concede that.
      if (cur.ac === 'o' && (u === 'S' || u === 'Ts')) return { ok: false, state: next };
      return { ok: true, state: next };
    }
    default:
      return { ok: false, state: s };
  }
}

// A stored 'val' state names its attribute class as the TypeDB in use
// when it was computed saw it. If the TypeDB at hand classifies the
// attribute differently, the class is corrected and a URL prefix that
// was not tracked is undecided-for-good.
function valueClassFor(db, s) {
  if (s.k !== 'val') return s;
  const ac = attrClass(db, s.tag || '', s.attr || '');
  if (ac === s.ac) return s;
  return Object.assign({}, s, { ac, u: (ac === 'u' || ac === 'o') ? 'B' : '' });
}

// Content facts tracked for untainted built strings: the characters that
// can change the tokenizer state inside element text or an attribute
// value.
const TRUSTED_CONTENT = Object.freeze(['!<', '!>', '!"', "!'", T_WS]);
const TRUSTED_CONTENT_ALL = freezeSet(TRUSTED_CONTENT);

// Place an untainted, non-concrete piece `d` (see `describeOperand`) at
// tokenizer state `st`. Returns the state after it.
function htmlTrusted(db, st, d) {
  if (st.k === 'unknown' || st.k === 'plaintext') return st;
  // Number / boolean text: digits, letters (`NaN`/`Infinity`/`true`/`false`), '.', '+', '-'.
  // In `tagopen`/`endtagopen`, leading ASCII letters enter `tagname`, NOT `data`.
  if (d.num) {
    if (st.k === 'tagopen' || st.k === 'endtagopen') return HTML_UNKNOWN;
    return htmlRun(db, st, '0', null);
  }
  const s = valueClassFor(db, resolveValueStart(db, st));
  const has = (t) => !d.built || d.content.has(t);
  switch (s.k) {
    case 'data':
      if (has('!<')) return s;
      // Built text with markup of its own: known only from the plain
      // data state, where its summary was computed.
      return (d.built && !s.fo) ? d.h : HTML_UNKNOWN;
    case 'val': {
      let stays;
      if (s.q === 'd') stays = has('!"');
      else if (s.q === 's') stays = has("!'");
      else stays = has(T_WS) && has('!>') && has('!"') && has("!'");
      if (!stays) return HTML_UNKNOWN;
      if (s.ac !== 'u' && s.ac !== 'o') return s;
      return Object.assign({}, s, { u: d.built ? urlBuilt(s.u, d.u) : urlTrusted(s.u) });
    }
    case 'raw':
      return (!s.m && has('!<')) ? s : HTML_UNKNOWN;
    case 'comment':
      return (!d.built && s.c === 'body') ? s : HTML_UNKNOWN;
    case 'endtagopen':
      return (has('!>') && has('!"') && has("!'") && has(T_WS))
        ? (s.fo ? { k: 'endtagwait', fo: true } : { k: 'endtagwait' })
        : HTML_UNKNOWN;
    default:
      // Tag open, tag name, attribute name, between attributes, after a
      // closing quote, declaration: the piece could continue anything.
      return HTML_UNKNOWN;
  }
}

// A built untainted string whose own URL state (from the start of a URL)
// is `bu`, appended at URL state `u`.
function urlBuilt(u, bu) {
  if (u === '0') return bu;
  if (u === 'O' || u === 'S' || u === 'J' || u === 'B') return u;
  return 'B';
}

// --- Summaries of untainted strings ----------------------------------------
//
//   { built: false }                          empty text, or an unknown
//                                             value assumed well-formed
//   { built: true, h, u, uAscii, content, simple }
//                                             h: tokenizer state after it
//                                             (from data), u: URL state
//                                             after it (from '0'),
//                                             uAscii: URL prefix decision
//                                             used only ASCII (<= 0x7E) and
//                                             no deciding whitespace,
//                                             content: Set ⊆ TRUSTED_CONTENT
const TRUSTED_ATOM = Object.freeze({ built: false });
const HTML_UNKNOWN_SER = htmlSer(HTML_UNKNOWN);

const NO_DB_KEY = Object.freeze({});
const MAX_LIT_MEMO = 4096;
const _litMemo = new WeakMap();   // db (or NO_DB_KEY) -> bounded Map(text -> summary)
function litSummary(db, text) {
  if (text.length === 0) return TRUSTED_ATOM;
  const key = db || NO_DB_KEY;
  let memo = _litMemo.get(key);
  if (!memo) { memo = new Map(); _litMemo.set(key, memo); }
  let s = memo.get(text);
  if (s) return s;
  const content = new Set(TRUSTED_CONTENT);
  dropTokensViolatedBy(content, text);
  const sink = { bad: false, hasDocNamed: false, hasOnAttr: false };
  const h = htmlRun(db || null, HTML_DATA, text, sink);
  // Text an unknown well-formed value may equally stand for: no markup,
  // no quote, no scheme delimiter.
  const simple = h.k === 'data' && !h.fo && content.has('!<') && content.has('!>') &&
    content.has('!"') && content.has("!'") && text.indexOf(':') === -1;
  const noDocNamed = !sink.hasDocNamed && h.k !== 'unknown' && h.k !== 'plaintext';
  const noOnAttr = !sink.hasOnAttr && h.k !== 'unknown' && h.k !== 'plaintext';
  const noCssRes = !CSS_NO_RES_CHAR_RE.test(text);
  let wholeMask = 0;
  for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
    if (text.indexOf(WHOLE_HTML_DELIMS[wi]) === -1) wholeMask |= (1 << wi);
  }
  const ur = urlRunAscii('0', true, text);
  const js = scanJsCodeLiteral(text, 0);
  const jsEscMask = (strHasJsBsEven(text) ? 1 : 0) |
    (strHasJsQuoteEsc(text, "'") ? 2 : 0) |
    (strHasJsQuoteEsc(text, '"') ? 4 : 0);
  s = Object.freeze({ built: true, h, u: ur.u, uAscii: ur.ascii, js, jsEscMask, content: freezeSet(content), simple, noDocNamed, noOnAttr, cssSafeHoles: true, noCssRes, wholeMask });
  if (memo.size >= MAX_LIT_MEMO) memo.clear();
  memo.set(text, s);
  return s;
}

function summaryFromTokens(set) {
  const hTok = findPrefixed(set, H_PREFIX);
  const jsEscMask = (set.has(T_JS_BS_EVEN) ? 1 : 0) |
    (set.has(T_JS_SQUOT_ESC) ? 2 : 0) |
    (set.has(T_JS_DQUOT_ESC) ? 4 : 0);
  if (hTok === null && jsEscMask === 0) return null;
  const uTok = findPrefixed(set, U_PREFIX);
  const jTok = findPrefixed(set, J_PREFIX);
  const js = (jTok === '0' || jTok === '1' || jTok === '2') ? (jTok.charCodeAt(0) - 48) : -1;
  const content = new Set();
  for (let i = 0; i < TRUSTED_CONTENT.length; i++) if (set.has(TRUSTED_CONTENT[i])) content.add(TRUSTED_CONTENT[i]);
  let wholeMask = 0;
  for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
    if (set.has(wholeCharToken(WHOLE_HTML_DELIMS[wi]))) wholeMask |= (1 << wi);
  }
  return {
    built: true,
    h: hTok !== null ? htmlDe(hTok) : HTML_UNKNOWN,
    u: uTok !== null ? uTok : 'B',
    uAscii: set.has(U_ASCII),
    js,
    jsEscMask,
    content,
    simple: false,
    noDocNamed: set.has(H_NO_DOC_NAMED),
    noOnAttr: set.has(H_NO_ON_ATTR),
    cssSafeHoles: set.has(C_CSS_SAFE_HOLES),
    noCssRes: set.has(C_NO_CSS_RES),
    wholeMask,
  };
}

function sameValContext(a, b) {
  return a && b && a.k === 'val' && b.k === 'val' &&
    a.tag === b.tag && a.attr === b.attr && a.q === b.q &&
    !!a.fo === !!b.fo && !!a.end === !!b.end;
}

function htmlStateLeq(aSer, bSer) {
  if (bSer === HTML_UNKNOWN_SER || bSer === aSer) return true;
  const bh = htmlDe(bSer);
  if (bh.k !== 'val' || bh.ac !== '?') return false;
  return sameValContext(htmlDe(aSer), bh);
}

function mergeSummaries(x, y) {
  const xa = !x.built || x.simple;
  const ya = !y.built || y.simple;
  if (xa && ya) return TRUSTED_ATOM;
  const xh = x.built ? htmlSer(x.h) : 'data';
  const yh = y.built ? htmlSer(y.h) : 'data';
  const xu = x.built ? x.u : '0';
  const yu = y.built ? y.u : '0';
  const xj = (x.built && x.js != null) ? x.js : -1;
  const yj = (y.built && y.js != null) ? y.js : -1;
  const jsEscMask = (x.built && y.built) ? ((x.jsEscMask || 0) & (y.jsEscMask || 0)) : 0;
  const content = new Set();
  for (let i = 0; i < TRUSTED_CONTENT.length; i++) {
    const t = TRUSTED_CONTENT[i];
    if ((!x.built || x.content.has(t)) && (!y.built || y.content.has(t))) content.add(t);
  }
  let mergedH;
  if (xh === yh) {
    mergedH = x.built ? x.h : y.h;
  } else if (x.built && y.built && sameValContext(x.h, y.h) && (x.h.ac === '?' || y.h.ac === '?')) {
    mergedH = { k: 'val', tag: x.h.tag, attr: x.h.attr, q: x.h.q, ac: '?', u: '' };
    if (x.h.fo) mergedH.fo = true;
    if (x.h.end) mergedH.end = true;
  } else {
    mergedH = HTML_UNKNOWN;
  }
  return {
    built: true,
    h: mergedH,
    u: xu === yu ? xu : 'B',
    uAscii: xu === yu && !!(x.built && x.uAscii) && !!(y.built && y.uAscii),
    js: (xj >= 0 && xj === yj) ? xj : -1,
    jsEscMask,
    content,
    simple: false,
    noDocNamed: !!(x.built && x.noDocNamed && y.built && y.noDocNamed &&
      mergedH.k !== 'unknown' && mergedH.k !== 'plaintext'),
    noOnAttr: !!(x.built && x.noOnAttr && y.built && y.noOnAttr &&
      mergedH.k !== 'unknown' && mergedH.k !== 'plaintext'),
    cssSafeHoles: !!(x.built && x.cssSafeHoles && y.built && y.cssSafeHoles),
    noCssRes: !!(x.built && x.noCssRes && y.built && y.noCssRes),
    wholeMask: (x.built && y.built) ? ((x.wholeMask || 0) & (y.wholeMask || 0)) : 0,
  };
}

const _trustedSummaryMemo = new WeakMap(); // db (or NO_DB_KEY) -> WeakMap(value -> summary)

function isTopSummary(s) {
  return !!(s && s.built && !s.simple && !s.noDocNamed && !s.noOnAttr && !s.cssSafeHoles && !s.noCssRes && !(s.wholeMask) && !(s.jsEscMask) && (s.js == null || s.js < 0) && s.h === HTML_UNKNOWN && s.u === 'B' && s.content.size === 0);
}

// Summary of an untainted Value (iterative over Disjunct variants).
function trustedSummary(db, v) {
  if (!v || v.kind === V.BOTTOM) return TRUSTED_ATOM;
  const dbKey = db || NO_DB_KEY;
  let vm = _trustedSummaryMemo.get(dbKey);
  if (vm) {
    const hit = vm.get(v);
    if (hit !== undefined) return hit;
  }
  const vs = v.kind === V.DISJUNCT && Array.isArray(v.variants) ? v.variants : [v];
  let acc = null;
  const add = (s) => { acc = acc === null ? s : mergeSummaries(acc, s); };
  for (let i = 0; i < vs.length; i++) {
    const x = vs[i];
    if (!x || x.kind === V.BOTTOM) continue;
    if (x.kind === V.CONCRETE) {
      add(typeof x.value === 'string' ? litSummary(db, x.value) : TRUSTED_ATOM);
    } else if (x.kind === V.ONE_OF && Array.isArray(x.values)) {
      const vals = x.values;
      for (let j = 0; j < vals.length; j++) {
        add(typeof vals[j] === 'string' ? litSummary(db, vals[j]) : TRUSTED_ATOM);
        if (isTopSummary(acc)) break;
      }
    } else {
      add((x.sanitizedFor && summaryFromTokens(x.sanitizedFor)) || TRUSTED_ATOM);
    }
    if (isTopSummary(acc)) break;
  }
  const res = acc === null ? TRUSTED_ATOM : acc;
  if (!vm) { vm = new WeakMap(); _trustedSummaryMemo.set(dbKey, vm); }
  vm.set(v, res);
  return res;
}

function summaryTokens(s) {
  if (!s.built) return null;
  const out = new Set(s.content);
  out.add(H_PREFIX + htmlSer(s.h));
  if (s.noDocNamed) out.add(H_NO_DOC_NAMED);
  if (s.noOnAttr) out.add(H_NO_ON_ATTR);
  if (s.cssSafeHoles) out.add(C_CSS_SAFE_HOLES);
  if (s.noCssRes) out.add(C_NO_CSS_RES);
  if (s.wholeMask) {
    for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
      if (s.wholeMask & (1 << wi)) out.add(wholeCharToken(WHOLE_HTML_DELIMS[wi]));
    }
  }
  if (s.u !== 'B') {
    out.add(U_PREFIX + s.u);
    if (s.uAscii) out.add(U_ASCII);
  }
  if (s.js === 0 || s.js === 1 || s.js === 2) {
    out.add(J_PREFIX + s.js);
  }
  if (s.jsEscMask) {
    if (s.jsEscMask & 1) out.add(T_JS_BS_EVEN);
    if (s.jsEscMask & 2) out.add(T_JS_SQUOT_ESC);
    if (s.jsEscMask & 4) out.add(T_JS_DQUOT_ESC);
  }
  return freezeSet(out);
}

function carriesText(v) {
  if (!v) return false;
  if (v.kind === V.CONCRETE) return typeof v.value === 'string' && v.value.length > 0;
  if (v.kind === V.ONE_OF) {
    if (v.typeName && v.typeName !== 'string') return false;
    const vs = v.values;
    if (!vs) return false;
    for (let i = 0; i < vs.length; i++) {
      if (typeof vs[i] === 'string' && vs[i].length > 0) return true;
    }
    return false;
  }
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
    const vs = v.variants;
    for (let i = 0; i < vs.length; i++) {
      const x = vs[i];
      if (!x) continue;
      if (x.sanitizedFor && x.sanitizedFor.size > 0) return true;
      if (x.kind === V.CONCRETE && typeof x.value === 'string' && x.value.length > 0) return true;
      if (x.kind === V.ONE_OF && carriesText(x)) return true;
    }
    return false;
  }
  return false;
}

function isUntaintedScalarVal(v) {
  if (!v || v.kind === V.BOTTOM) return false;
  if (v.kind === V.INTERVAL) return true;
  if (v.kind === V.CONCRETE) return v.value === null || typeof v.value !== 'object';
  if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
    for (let i = 0; i < v.values.length; i++) {
      if (v.values[i] !== null && typeof v.values[i] === 'object') return false;
    }
    return true;
  }
  if (v.kind === V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'Boolean' ||
      v.typeName === 'BigInt' || v.typeName === 'Null' || v.typeName === 'Undefined')) {
    return true;
  }
  return false;
}

function untaintedJsState(val, summary) {
  if (summary && summary.built) {
    return (summary.js === 0 || summary.js === 1 || summary.js === 2) ? String(summary.js) : null;
  }
  if (!val) return null;
  if (val.kind === V.CONCRETE && val.value === '') return '0';
  if (isUntaintedScalarVal(val) && !(val.kind === V.CONCRETE && typeof val.value === 'string') &&
      !(val.kind === V.ONE_OF && Array.isArray(val.values) && val.values.some(x => typeof x === 'string'))) {
    return '0';
  }
  return null;
}

function untaintedJsEscMask(val, summary) {
  if (summary && summary.built) return summary.jsEscMask || 0;
  if (!val) return 0;
  if (val.kind === V.CONCRETE && val.value === '') return 7;
  if (isUntaintedScalarVal(val) && !(val.kind === V.CONCRETE && typeof val.value === 'string') &&
      !(val.kind === V.ONE_OF && Array.isArray(val.values) && val.values.some(x => typeof x === 'string'))) {
    return 7;
  }
  if (val.sanitizedFor) {
    return (val.sanitizedFor.has(T_JS_BS_EVEN) ? 1 : 0) |
      (val.sanitizedFor.has(T_JS_SQUOT_ESC) ? 2 : 0) |
      (val.sanitizedFor.has(T_JS_DQUOT_ESC) ? 4 : 0);
  }
  return 0;
}

// Imported directly by `domain/product.js`: computes the
// `sanitizedFor` of the merge of `a` and `b`, given `base`, the
// domain's own merge of the taint facts.
//
//   both tainted      `base` (an intersection: a positional token
//                     survives only when both sides agree);
//   neither tainted   the merged summary of the two untainted strings;
//   one tainted       its facts, minus an end state the untainted side
//                     does not share (for a tainted value a missing end
//                     state means "unknown").
function mergePositional(a, b, base, dbArg) {
  const la = isLabelled(a);
  const lb = isLabelled(b);
  if (la && lb) return base;
  const db = dbArg || null;
  if (!la && !lb) {
    if (!(a && a.sanitizedFor) && !(b && b.sanitizedFor) && !carriesText(a) && !carriesText(b)) return base || null;
    const posToks = summaryTokens(mergeSummaries(trustedSummary(db, a), trustedSummary(db, b)));
    if (!base || base.size === 0) return posToks;
    if (!posToks || posToks.size === 0) return base;
    const merged = new Set(posToks);
    for (const x of base) merged.add(x);
    return freeze(merged);
  }
  if (!base) return base;
  const hTok = findPrefixed(base, H_PREFIX);
  const uTok = findPrefixed(base, U_PREFIX);
  const jTok = findPrefixed(base, J_PREFIX);
  const baseJsEscMask = (base.has(T_JS_BS_EVEN) ? 1 : 0) |
    (base.has(T_JS_SQUOT_ESC) ? 2 : 0) |
    (base.has(T_JS_DQUOT_ESC) ? 4 : 0);
  const hasUAscii = base.has(U_ASCII);
  const hasCssSafeHoles = base.has(C_CSS_SAFE_HOLES);
  const hasNoCssRes = base.has(C_NO_CSS_RES);
  let baseWholeMask = 0;
  for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
    if (base.has(wholeCharToken(WHOLE_HTML_DELIMS[wi]))) baseWholeMask |= (1 << wi);
  }
  if (hTok === null && uTok === null && jTok === null && baseJsEscMask === 0 && !hasUAscii && !hasCssSafeHoles && !hasNoCssRes && baseWholeMask === 0) return base;
  const untaintedVal = la ? b : a;
  const s = trustedSummary(db, untaintedVal);
  const sh = s.built ? htmlSer(s.h) : 'data';
  const su = s.built ? s.u : '0';
  const sj = jTok !== null ? untaintedJsState(untaintedVal, s) : null;
  const sJsEscMask = baseJsEscMask !== 0 ? untaintedJsEscMask(untaintedVal, s) : 0;
  const dropJsEscMask = baseJsEscMask & ~sJsEscMask;
  const dropH = hTok !== null && hTok !== sh;
  const dropU = uTok !== null && uTok !== su;
  const dropJ = jTok !== null && jTok !== sj;
  const dropUAscii = hasUAscii && (dropU || !s.built || !s.uAscii);
  const untaintedScalar = !s.built && isUntaintedScalarVal(untaintedVal);
  const dropCssSafeHoles = hasCssSafeHoles && !((s.built && s.cssSafeHoles) || untaintedScalar);
  const dropNoCssRes = hasNoCssRes && !((s.built && s.noCssRes) || (untaintedScalar &&
    !(untaintedVal.kind === V.CONCRETE && typeof untaintedVal.value === 'string' && CSS_NO_RES_CHAR_RE.test(untaintedVal.value))));
  let dropWholeMask = 0;
  if (baseWholeMask !== 0) {
    const sWhole = s.built ? (s.wholeMask || 0) : 0;
    for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
      const bit = 1 << wi;
      if (!(baseWholeMask & bit)) continue;
      const ok = !!(sWhole & bit) || (untaintedScalar &&
        !(untaintedVal.kind === V.CONCRETE && typeof untaintedVal.value === 'string' &&
          untaintedVal.value.indexOf(WHOLE_HTML_DELIMS[wi]) !== -1));
      if (!ok) dropWholeMask |= bit;
    }
  }
  if (!dropH && !dropU && !dropJ && dropJsEscMask === 0 && !dropUAscii && !dropCssSafeHoles && !dropNoCssRes && dropWholeMask === 0) return base;
  const out = new Set(base);
  if (dropH) out.delete(H_PREFIX + hTok);
  if (dropU) out.delete(U_PREFIX + uTok);
  if (dropJ) out.delete(J_PREFIX + jTok);
  if (dropJsEscMask & 1) out.delete(T_JS_BS_EVEN);
  if (dropJsEscMask & 2) out.delete(T_JS_SQUOT_ESC);
  if (dropJsEscMask & 4) out.delete(T_JS_DQUOT_ESC);
  if (dropUAscii) out.delete(U_ASCII);
  if (dropCssSafeHoles) out.delete(C_CSS_SAFE_HOLES);
  if (dropNoCssRes) out.delete(C_NO_CSS_RES);
  if (dropWholeMask !== 0) {
    for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
      if (dropWholeMask & (1 << wi)) out.delete(wholeCharToken(WHOLE_HTML_DELIMS[wi]));
    }
  }
  return freeze(out);
}

// Lattice order on the positional part: is everything `b` states about
// a string prefix true of the untainted value `a`? (For a tainted `a`
// the domain's subset rule already covers it.)
function leqPositional(a, b, dbArg) {
  if (!a || !b || isLabelled(a)) return true;
  // Disjuncts are compared variant by variant by the domain.
  if (a.kind === V.DISJUNCT || b.kind === V.DISJUNCT) return true;
  const bs = b.sanitizedFor || null;
  const bH = bs ? findPrefixed(bs, H_PREFIX) : null;
  const bU = bs ? findPrefixed(bs, U_PREFIX) : null;
  const bJ = bs ? findPrefixed(bs, J_PREFIX) : null;
  const bJsEscMask = bs
    ? ((bs.has(T_JS_BS_EVEN) ? 1 : 0) | (bs.has(T_JS_SQUOT_ESC) ? 2 : 0) | (bs.has(T_JS_DQUOT_ESC) ? 4 : 0))
    : 0;
  let bWholeMask = 0;
  if (bs) {
    for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
      if (bs.has(wholeCharToken(WHOLE_HTML_DELIMS[wi]))) bWholeMask |= (1 << wi);
    }
  }
  const bUnknownValue = !isLabelled(b) && bH === null && bJsEscMask === 0 && (b.kind === V.OPAQUE || b.kind === V.TOP);
  if (bH === null && bU === null && bJ === null && bJsEscMask === 0 && bWholeMask === 0 && !bUnknownValue) return true;
  if (!a.sanitizedFor && !carriesText(a)) {
    if (bUnknownValue) return true;
  }
  const s = trustedSummary(dbArg || null, a);
  if (bUnknownValue) return !s.built || s.simple;
  const sh = s.built ? htmlSer(s.h) : 'data';
  const su = s.built ? s.u : '0';
  if (bH !== null && !htmlStateLeq(sh, bH)) return false;
  if (bU !== null && bU !== su) return false;
  if (bJ !== null && bJ !== untaintedJsState(a, s)) return false;
  if (bJsEscMask !== 0 && (bJsEscMask & ~untaintedJsEscMask(a, s)) !== 0) return false;
  if (bWholeMask !== 0) {
    const sWhole = s.built ? (s.wholeMask || 0) : 0;
    const untaintedScalar = !s.built && isUntaintedScalarVal(a);
    for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
      const bit = 1 << wi;
      if (!(bWholeMask & bit)) continue;
      const ok = !!(sWhole & bit) || (untaintedScalar &&
        !(a.kind === V.CONCRETE && typeof a.value === 'string' && a.value.indexOf(WHOLE_HTML_DELIMS[wi]) !== -1));
      if (!ok) return false;
    }
  }
  if (!isLabelled(b)) {
    if (bs && bs.has(H_NO_DOC_NAMED) && !(s.built && s.noDocNamed)) return false;
    if (bs && bs.has(H_NO_ON_ATTR) && !(s.built && s.noOnAttr)) return false;
    if (bs && bs.has(C_CSS_SAFE_HOLES) && !(s.built && s.cssSafeHoles)) return false;
    if (bs && bs.has(C_NO_CSS_RES) && !(s.built && s.noCssRes)) return false;
    if (s.built) {
      for (let i = 0; i < TRUSTED_CONTENT.length; i++) {
        if (bs.has(TRUSTED_CONTENT[i]) && !s.content.has(TRUSTED_CONTENT[i])) return false;
      }
    }
  }
  return true;
}

// True iff every concrete/abstract string represented by `val` is proven by
// the HTML5 tokenizer (`htmlRun`) to produce ZERO Document-named elements
// (WHATWG HTML §3.1.5: embed, form, iframe, img, object) and ZERO `form`
// attributes (WHATWG HTML §4.10.18.3).
function htmlValueHasNoDocNamed(val, db) {
  if (!val || val.kind === V.BOTTOM) return true;
  const checkStr = (str) => {
    const sink = { bad: false, hasDocNamed: false };
    const endSt = htmlRun(db || null, HTML_DATA, str, sink);
    if (sink.hasDocNamed || endSt.k === 'unknown' || endSt.k === 'plaintext') return false;
    if (endSt.tag && !endSt.end && DOC_NAMED_OR_FORM_TAGS.has(endSt.tag)) return false;
    if (endSt.attr && !endSt.end && endSt.attr === 'form') return false;
    return true;
  };
  const vars = (val.kind === V.DISJUNCT && Array.isArray(val.variants)) ? val.variants : [val];
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.CONCRETE) {
      if (v.value === null || v.value === undefined ||
          typeof v.value === 'number' || typeof v.value === 'boolean' || typeof v.value === 'bigint') {
        continue;
      }
      if (typeof v.value === 'string') {
        if (!checkStr(v.value)) return false;
        continue;
      }
      return false;
    }
    if (v.kind === V.INTERVAL) continue;
    if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      for (let oi = 0; oi < v.values.length; oi++) {
        const x = v.values[oi];
        if (x === null || x === undefined ||
            typeof x === 'number' || typeof x === 'boolean' || typeof x === 'bigint') continue;
        if (typeof x === 'string') {
          if (!checkStr(x)) return false;
          continue;
        }
        return false;
      }
      continue;
    }
    if (v.kind === V.OPAQUE) {
      if (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt' ||
          v.typeName === 'Null' || v.typeName === 'Undefined') {
        continue;
      }
      if (!isLabelled(v) && v.sanitizedFor && v.sanitizedFor.has(H_NO_DOC_NAMED)) {
        const hTok = findPrefixed(v.sanitizedFor, H_PREFIX);
        if (hTok !== null) {
          const endSt = htmlDe(hTok);
          if (endSt.k === 'unknown' || endSt.k === 'plaintext') return false;
          if (endSt.tag && !endSt.end && DOC_NAMED_OR_FORM_TAGS.has(endSt.tag)) return false;
          if (endSt.attr && !endSt.end && endSt.attr === 'form') return false;
          continue;
        }
      }
      return false;
    }
    return false;
  }
  return true;
}

// True iff every concrete/primitive string represented by `val` is proven by
// the HTML5 tokenizer (`htmlRun`) to contain ZERO `id` or `name` attributes
// (and zero opaque parsing states), so assigning it to `innerHTML` / `outerHTML`
// / `insertAdjacentHTML` cannot introduce any named DOM property (WHATWG HTML
// §3.1.5 / §4.10.3 / §7.3.3).
function htmlValueHasNoIdOrName(val, db) {
  if (!val || val.kind === V.BOTTOM) return true;
  const checkStr = (str) => {
    const sink = { bad: false, hasDocNamed: false, hasIdOrName: false };
    const endSt = htmlRun(db || null, HTML_DATA, str, sink);
    if (sink.hasIdOrName || endSt.k === 'unknown' || endSt.k === 'plaintext') return false;
    if (endSt.attr && !endSt.end && (endSt.attr === 'id' || endSt.attr === 'name')) return false;
    return true;
  };
  const vars = (val.kind === V.DISJUNCT && Array.isArray(val.variants)) ? val.variants : [val];
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.CONCRETE) {
      if (v.value === null || v.value === undefined ||
          typeof v.value === 'number' || typeof v.value === 'boolean' || typeof v.value === 'bigint') {
        continue;
      }
      if (typeof v.value === 'string') {
        if (!checkStr(v.value)) return false;
        continue;
      }
      return false;
    }
    if (v.kind === V.INTERVAL) continue;
    if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      for (let oi = 0; oi < v.values.length; oi++) {
        const x = v.values[oi];
        if (x === null || x === undefined ||
            typeof x === 'number' || typeof x === 'boolean' || typeof x === 'bigint') continue;
        if (typeof x === 'string') {
          if (!checkStr(x)) return false;
          continue;
        }
        return false;
      }
      continue;
    }
    if (v.kind === V.OPAQUE) {
      if (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt' ||
          v.typeName === 'Null' || v.typeName === 'Undefined') {
        continue;
      }
      if (!isLabelled(v) && v.sanitizedFor && v.sanitizedFor.has('!<')) {
        continue;
      }
      return false;
    }
    return false;
  }
  return true;
}

// True iff every concrete/primitive string represented by `val` is proven by
// the HTML5 tokenizer (`htmlRun`) to produce ZERO inline `on*` event handler
// attributes (WHATWG HTML §8.1.7.2).
function htmlValueHasNoOnAttrs(val, db) {
  if (!val || val.kind === V.BOTTOM) return true;
  const checkStr = (str) => {
    const sink = { bad: false, hasDocNamed: false, hasOnAttr: false };
    const endSt = htmlRun(db || null, HTML_DATA, str, sink);
    if (sink.hasOnAttr || endSt.k === 'unknown' || endSt.k === 'plaintext') return false;
    if (endSt.attr && !endSt.end && typeof endSt.attr === 'string' && endSt.attr.startsWith('on')) return false;
    return true;
  };
  const vars = (val.kind === V.DISJUNCT && Array.isArray(val.variants)) ? val.variants : [val];
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.CONCRETE) {
      if (v.value === null || v.value === undefined ||
          typeof v.value === 'number' || typeof v.value === 'boolean' || typeof v.value === 'bigint') {
        continue;
      }
      if (typeof v.value === 'string') {
        if (!checkStr(v.value)) return false;
        continue;
      }
      return false;
    }
    if (v.kind === V.INTERVAL) continue;
    if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      for (let oi = 0; oi < v.values.length; oi++) {
        const x = v.values[oi];
        if (x === null || x === undefined ||
            typeof x === 'number' || typeof x === 'boolean' || typeof x === 'bigint') continue;
        if (typeof x === 'string') {
          if (!checkStr(x)) return false;
          continue;
        }
        return false;
      }
      continue;
    }
    if (v.kind === V.OPAQUE) {
      if (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt' ||
          v.typeName === 'Null' || v.typeName === 'Undefined') {
        continue;
      }
      if (!isLabelled(v) && v.sanitizedFor && (v.sanitizedFor.has('!<') || v.sanitizedFor.has(H_NO_ON_ATTR))) {
        if (v.sanitizedFor.has('!<')) continue;
        const hTok = findPrefixed(v.sanitizedFor, H_PREFIX);
        if (hTok !== null) {
          const endSt = htmlDe(hTok);
          if (endSt.k === 'unknown' || endSt.k === 'plaintext') return false;
          if (endSt.attr && !endSt.end && typeof endSt.attr === 'string' && endSt.attr.startsWith('on')) return false;
          continue;
        }
      }
      return false;
    }
    return false;
  }
  return true;
}

// WHATWG HTML5 §13.2.5 exact inserted-DOM-effect analyzer for `innerHTML` /
// `outerHTML` / `insertAdjacentHTML` / `setHTMLUnsafe`. Returns a finite
// `{ tags, attrs, onAttrs, hasIdOrName, hasDocNamedTag, namedExact, namedPrefixes, namedAll }`
// summary whenever every disjunct variant is either a concrete/finite HTML
// string or a concatenation whose dynamic holes occur strictly in data text
// (excluding `<`) or inside quoted attribute values (excluding the closing
// quote); returns `null` for arbitrary, foreign, rawtext, or unclosed HTML.
function analyzeInsertedHtmlDomEffects(val, db) {
  if (!val || val.kind === V.BOTTOM) {
    return {
      tags: new Set(),
      attrs: new Set(),
      onAttrs: new Set(),
      classes: new Set(),
      classesAll: false,
      hasIdOrName: false,
      hasDocNamedTag: false,
      namedExact: new Set(),
      namedPrefixes: new Set(),
      namedAll: false,
    };
  }
  const tags = new Set();
  const attrs = new Set();
  const onAttrs = new Set();
  const classes = new Set();
  const namedExact = new Set();
  const namedPrefixes = new Set();
  let classesAll = false;
  let hasIdOrName = false;
  let hasDocNamedTag = false;
  let namedAll = false;

  const consumeSink = (sink) => {
    if (sink.unsupported) return false;
    if (sink.hasIdOrName) hasIdOrName = true;
    if (sink.hasDocNamed) hasDocNamedTag = true;
    for (let i = 0; i < sink.namedEntries.length; i++) {
      const ne = sink.namedEntries[i];
      hasIdOrName = true;
      if (ne.exact !== null) {
        namedExact.add(ne.exact);
      } else if (ne.prefix !== null && ne.prefix.length > 0) {
        namedPrefixes.add(ne.prefix);
      } else {
        namedAll = true;
      }
    }
    if (sink.classEntries) {
      for (let i = 0; i < sink.classEntries.length; i++) {
        const ce = sink.classEntries[i];
        if (ce.exact === null) {
          classesAll = true;
        } else if (ce.exact.length > 0) {
          const toks = ce.exact.split(/[ \t\n\f\r]+/);
          for (let ti = 0; ti < toks.length; ti++) {
            if (toks[ti]) classes.add(toks[ti].toLowerCase());
          }
        }
      }
    }
    return true;
  };

  const runLiteralStr = (str) => {
    const sink = {
      bad: false,
      hasDocNamed: false,
      hasIdOrName: false,
      hasOnAttr: false,
      unsupported: false,
      tags,
      attrs,
      onAttrs,
      namedEntries: [],
      classEntries: [],
    };
    const endSt = htmlRun(db || null, HTML_DATA, str, sink);
    if (sink.unsupported || endSt.k !== 'data') return false;
    return consumeSink(sink);
  };

  const runPieces = (pieces) => {
    const sink = {
      bad: false,
      hasDocNamed: false,
      hasIdOrName: false,
      hasOnAttr: false,
      unsupported: false,
      tags,
      attrs,
      onAttrs,
      namedEntries: [],
      classEntries: [],
    };
    let st = HTML_DATA;
    for (let pi = 0; pi < pieces.length; pi++) {
      const p = pieces[pi];
      if (p.kind === 'lit') {
        st = htmlRun(db || null, st, p.value, sink);
        if (sink.unsupported || st.k === 'unknown' || st.k === 'plaintext') return false;
      } else {
        if (st.k === 'data') {
          if (!p.digitOnly && !(p.excluded && p.excluded.has(0x3C))) return false;
        } else if (st.k === 'val' && (st.q === 'd' || st.q === 's')) {
          const closeCp = st.q === 'd' ? 0x22 : 0x27;
          if (!p.digitOnly && !(p.excluded && p.excluded.has(closeCp))) return false;
          if (st._nv !== undefined || st._cv !== undefined) {
            const patch = {};
            if (st._nv !== undefined) patch._nvHasHole = true;
            if (st._cv !== undefined) patch._cvHasHole = true;
            st = Object.assign({}, st, patch);
          }
        } else {
          return false;
        }
      }
    }
    if (sink.unsupported || st.k !== 'data') return false;
    return consumeSink(sink);
  };

  const vars = (val.kind === V.DISJUNCT && Array.isArray(val.variants)) ? val.variants : [val];
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.CONCRETE) {
      if (v.value === null || v.value === undefined ||
          typeof v.value === 'number' || typeof v.value === 'boolean' || typeof v.value === 'bigint') {
        continue;
      }
      if (typeof v.value === 'string') {
        if (!runLiteralStr(v.value)) return null;
        continue;
      }
      return null;
    }
    if (v.kind === V.INTERVAL) continue;
    if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      for (let oi = 0; oi < v.values.length; oi++) {
        const x = v.values[oi];
        if (x === null || x === undefined ||
            typeof x === 'number' || typeof x === 'boolean' || typeof x === 'bigint') continue;
        if (typeof x === 'string') {
          if (!runLiteralStr(x)) return null;
          continue;
        }
        return null;
      }
      continue;
    }
    if (v.kind === V.OPAQUE) {
      if (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt' ||
          v.typeName === 'Null' || v.typeName === 'Undefined') {
        continue;
      }
      if (!isLabelled(v) && v.sanitizedFor && v.sanitizedFor.has('!<')) {
        continue;
      }
      if (v.strPattern && Array.isArray(v.strPattern.exactParts) &&
          Array.isArray(v.strPattern.exactHoleSyms) &&
          v.strPattern.exactParts.length === v.strPattern.exactHoleSyms.length) {
        const exactP = [];
        let okExact = true;
        for (let pi = 0; pi < v.strPattern.exactParts.length; pi++) {
          const part = v.strPattern.exactParts[pi];
          if (typeof part === 'string') {
            exactP.push({ kind: 'lit', value: part });
          } else if (part === null && typeof v.strPattern.exactHoleSyms[pi] === 'string' &&
              /^d\d+$/.test(v.strPattern.exactHoleSyms[pi])) {
            exactP.push({ kind: 'hole', digitOnly: true, excluded: null });
          } else {
            okExact = false;
            break;
          }
        }
        if (okExact) {
          if (!runPieces(exactP)) return null;
          continue;
        }
      }
      const pieces = extractConcatPiecesForRefutation(v);
      if (!pieces || pieces.length === 0) return null;
      const normPieces = [];
      for (let pi = 0; pi < pieces.length; pi++) {
        const p = pieces[pi];
        if (p.kind === 'lit') normPieces.push({ kind: 'lit', value: p.value });
        else normPieces.push({ kind: 'hole', digitOnly: false, excluded: p.excluded || null });
      }
      if (!runPieces(normPieces)) return null;
      continue;
    }
    return null;
  }
  return {
    tags,
    attrs,
    onAttrs,
    classes,
    classesAll,
    hasIdOrName,
    hasDocNamedTag,
    namedExact,
    namedPrefixes,
    namedAll,
  };
}

// A hole at `battrval` (`<img alt=` + x) starts an unquoted value: enter
// the value state so the attribute class is resolved from the TypeDB.
function resolveValueStart(db, s) {
  if (s.k !== 'battrval') return s;
  const ns = Object.assign({}, s, { k: 'val', q: 'u' });
  ns.ac = attrClass(db, ns.tag || '', ns.attr || '');
  ns.u = (ns.ac === 'u' || ns.ac === 'o') ? '0' : '';
  return ns;
}

// Remove from `content` every content token that trusted `text` violates.
function dropTokensViolatedBy(content, text) {
  if (!content || text.length === 0) return;
  for (let i = 0; i < CHAR_TOKENS.length; i++) {
    if (text.indexOf(CHAR_TOKENS[i]) !== -1) content.delete(charToken(CHAR_TOKENS[i]));
  }
  for (let i = 0; i < WS_CHARS.length; i++) {
    if (text.indexOf(WS_CHARS[i]) !== -1) { content.delete(T_WS); break; }
  }
  if (!/^[0-9]*$/.test(text)) content.delete(T_NUM);
  if (!/^[\w$\s]*$/.test(text)) content.delete(T_IDENT_WS);
  if (/[\/\\:\0]|\.\./.test(text) || text[0] === '.' || text[text.length - 1] === '.') content.delete(T_PATH_SEG);
  if (!/^[A-Za-z0-9_]*$/.test(text)) content.delete(T_SHELL_SAFE);
  if (!CSS_SAFE_VALUE_RE.test(text)) content.delete(T_CSS_SAFE);
  if (!JS_IDENT_RE.test(text)) content.delete(T_JS_IDENT);
  if (text.indexOf('&') !== -1) content.delete(T_ENT);
}

// True iff trusted JS prefix `text` ends in normal lexical state (outside any
// string literal, template literal, or comment) right after a statement-level
// variable declaration keyword (`var `, `let `, `const `).
const JS_BIND_LEAD_RE = /(?:^|[;\n\r{}])[ \t]*(?:var|let|const)[ \t]+$/;
const JS_BIND_TAIL_RE = /^[ \t]*(?:=|;|,|\r|\n)/;
function endsWithJsBindingDeclKeyword(text) {
  if (typeof text !== 'string' || !JS_BIND_LEAD_RE.test(text)) return false;
  let state = 0; // 0=normal, 1=single, 2=double, 3=template, 4=lineComment, 5=blockComment
  const n = text.length;
  for (let i = 0; i < n; i++) {
    const ch = text[i];
    if (state === 0) {
      if (ch === "'") state = 1;
      else if (ch === '"') state = 2;
      else if (ch === '`') state = 3;
      else if (ch === '/' && i + 1 < n && text[i + 1] === '/') { state = 4; i++; }
      else if (ch === '/' && i + 1 < n && text[i + 1] === '*') { state = 5; i++; }
    } else if (state === 1) {
      if (ch === '\\') i++;
      else if (ch === "'") state = 0;
    } else if (state === 2) {
      if (ch === '\\') i++;
      else if (ch === '"') state = 0;
    } else if (state === 3) {
      if (ch === '\\') i++;
      else if (ch === '`') state = 0;
    } else if (state === 4) {
      if (ch === '\n' || ch === '\r') state = 0;
    } else if (state === 5) {
      if (ch === '*' && i + 1 < n && text[i + 1] === '/') { state = 0; i++; }
    }
  }
  return state === 0;
}

function startsWithJsBindingDeclTail(text) {
  return typeof text === 'string' && JS_BIND_TAIL_RE.test(text);
}

// True iff every maximal run of `\` in `s` has even length (`((Σ \ {\}) | \\)*`).
function strHasJsBsEven(s) {
  if (typeof s !== 'string') return false;
  let run = 0;
  for (let i = 0; i < s.length; i++) {
    if (s[i] === '\\') run++;
    else { if (run & 1) return false; run = 0; }
  }
  return (run & 1) === 0;
}

// True iff `s` tokenizes over `((Σ \ {\, q}) | \c)*`, so every quote `q` is
// preceded by an odd run of `\` and any trailing `\` run is even (safe inside
// a JS string literal delimited by `q`).
function strHasJsQuoteEsc(s, q) {
  if (typeof s !== 'string') return false;
  for (let i = 0; i < s.length; i++) {
    const ch = s[i];
    if (ch === '\\') {
      if (i + 1 >= s.length) return false;
      i++;
    } else if (ch === q) {
      return false;
    }
  }
  return true;
}

// ECMA-262 §12.9.4 conservative JS lexical scanner over trusted literal text.
// `startMode`: 0=normal code, 1=inside `'...'`, 2=inside `"..."`.
// Returns the resulting mode (`0`, `1`, or `2`), or `-1` conservatively on any
// ambiguous or open construct (template literal `` ` ``, standalone `/` that
// could start a RegExp literal, unescaped `\` in normal mode, trailing unpaired
// `\` or unescaped LF/CR inside a string literal, or unterminated comment).
function scanJsCodeLiteral(text, startMode) {
  if (typeof text !== 'string' || (startMode !== 0 && startMode !== 1 && startMode !== 2)) return -1;
  let mode = startMode; // 0=normal, 1=squot, 2=dquot, 4=lineComment, 5=blockComment
  const n = text.length;
  for (let i = 0; i < n; i++) {
    const ch = text[i];
    if (mode === 0) {
      if (ch === "'") mode = 1;
      else if (ch === '"') mode = 2;
      else if (ch === '`' || ch === '\\') return -1;
      else if (ch === '/') {
        if (i + 1 < n && text[i + 1] === '/') { mode = 4; i++; }
        else if (i + 1 < n && text[i + 1] === '*') { mode = 5; i++; }
        else return -1;
      }
    } else if (mode === 1) {
      if (ch === '\\') {
        if (i + 1 >= n) return -1;
        i++;
      } else if (ch === '\n' || ch === '\r') {
        return -1;
      } else if (ch === "'") {
        mode = 0;
      }
    } else if (mode === 2) {
      if (ch === '\\') {
        if (i + 1 >= n) return -1;
        i++;
      } else if (ch === '\n' || ch === '\r') {
        return -1;
      } else if (ch === '"') {
        mode = 0;
      }
    } else if (mode === 4) {
      if (ch === '\n' || ch === '\r' || ch === '\u2028' || ch === '\u2029') mode = 0;
    } else if (mode === 5) {
      if (ch === '*' && i + 1 < n && text[i + 1] === '/') { mode = 0; i++; }
    }
  }
  return (mode === 0 || mode === 1 || mode === 2) ? mode : -1;
}

// POSIX /bin/sh (§2.2, §2.3) lexical scanner over a trusted concrete command
// fragment. Returns `{ mode, sawWord, endedInSpace }` (mode 0=unquoted,
// 1=single-quoted, 2=double-quoted), or `null` if the fragment contains
// unquoted/double-quoted command substitution (`` ` ``, `$(`, `${`), an
// unquoted `#` comment introducer, or a trailing unescaped backslash.
function scanPosixShellLiteral(text, startSawWord) {
  if (typeof text !== 'string') return null;
  const n = text.length;
  let mode = 0;
  let sawWord = !!startSawWord;
  let endedInSpace = false;
  let atWordStart = !startSawWord;
  for (let i = 0; i < n; i++) {
    const ch = text[i];
    if (mode === 0) {
      if (ch === ' ' || ch === '\t') {
        endedInSpace = true;
        atWordStart = true;
      } else if (ch === ';' || ch === '|' || ch === '&' || ch === '(' || ch === ')' ||
                 ch === '<' || ch === '>' || ch === '\n' || ch === '\r') {
        sawWord = false;
        endedInSpace = false;
        atWordStart = true;
      } else if (ch === '#') {
        if (atWordStart) return null;
        sawWord = true;
        endedInSpace = false;
      } else if (ch === '`') {
        return null;
      } else if (ch === '$' && i + 1 < n && (text[i + 1] === '(' || text[i + 1] === '{')) {
        return null;
      } else if (ch === '\\') {
        if (i + 1 >= n) return null;
        i++;
        sawWord = true;
        endedInSpace = false;
        atWordStart = false;
      } else if (ch === "'") {
        mode = 1;
        sawWord = true;
        endedInSpace = false;
        atWordStart = false;
      } else if (ch === '"') {
        mode = 2;
        sawWord = true;
        endedInSpace = false;
        atWordStart = false;
      } else {
        sawWord = true;
        endedInSpace = false;
        atWordStart = false;
      }
    } else if (mode === 1) {
      if (ch === "'") mode = 0;
    } else {
      if (ch === '\\') {
        if (i + 1 >= n) return null;
        i++;
      } else if (ch === '`') {
        return null;
      } else if (ch === '$' && i + 1 < n && (text[i + 1] === '(' || text[i + 1] === '{')) {
        return null;
      } else if (ch === '"') {
        mode = 0;
      }
    }
  }
  return { mode, sawWord, endedInSpace };
}

function isTrustedShellCmdPrefix(text) {
  const r = scanPosixShellLiteral(text, false);
  return !!(r && r.mode === 0 && r.sawWord && r.endedInSpace);
}

function splitShellCmdOpenQuote(text) {
  if (typeof text !== 'string' || text.length < 2) return null;
  const last = text[text.length - 1];
  if (last === "'" && isTrustedShellCmdPrefix(text.slice(0, -1))) return 'squot';
  if (last === '"' && isTrustedShellCmdPrefix(text.slice(0, -1))) return 'dquot';
  return null;
}

function classifyShellTailLiteral(text, afterSpace) {
  if (typeof text !== 'string') return null;
  if (text.length === 0) return afterSpace ? 'space' : 'end';
  if (!afterSpace && text[0] !== ' ' && text[0] !== '\t') return null;
  const r = scanPosixShellLiteral(text, true);
  if (!r || r.mode !== 0) return null;
  if (r.sawWord && r.endedInSpace) return 'space';
  if (r.sawWord) return 'end';
  return 'closed';
}

module.exports = Object.freeze({
  CHAR_TOKENS, WS_CHARS, PRINTABLE_ASCII_SET, charToken, inertAsText, isContentToken, findPrefixed,
  T_WS, T_NUM, T_IDENT_WS, T_PATH_SEG, T_PATH_CANON, T_PATH_ROOT_CLAMPED, T_PATH_REL_SAFE, T_SHELL_SAFE,
  T_SH_DQUOT_ESC, T_SH_WORD, SH_SQUOT_OPEN, SH_DQUOT_OPEN,
  SH_CMD_SQUOT_OPEN, SH_CMD_DQUOT_OPEN, SH_ARG_END, SH_ARG_SPACE,
  T_CSS_SAFE, CSS_SAFE_VALUE_RE,
  T_JS_IDENT, JS_IDENT_RE, J_BIND, T_JS_BS_EVEN, T_JS_SQUOT_ESC, T_JS_DQUOT_ESC, J_PREFIX,
  T_ENT, T_ATOM, T_MARKUP, U_PREFIX, U_ASCII, H_PREFIX,
  C_HTML, C_URL, C_NAV, C_ORIGIN, C_CODE, C_CODE_PARAM, C_CSS, C_CSS_SAFE_HOLES, C_NO_CSS_RES, CSS_NO_RES_CHAR_RE, WHOLE_HTML_DELIMS, wholeCharToken, C_PATH, C_COMMAND,
  freeze, isLabelled,
  urlStep, urlRun, urlRunAscii, urlPrefixIsAscii, urlStepSet, urlHole, urlTrusted,
  urlFinalSchemeSafe, urlFinalOriginSafe, urlAfterArbitrary, urlBuilt,
  HTML_DATA, HTML_UNKNOWN, htmlRun, htmlHole, htmlSer, htmlDe, htmlValueHasNoDocNamed, htmlValueHasNoIdOrName, htmlValueHasNoOnAttrs, analyzeInsertedHtmlDomEffects,
  attrClass, valueClassFor, dropTokensViolatedBy,
  endsWithJsBindingDeclKeyword, startsWithJsBindingDeclTail,
  strHasJsBsEven, strHasJsQuoteEsc, scanJsCodeLiteral,
  isTrustedShellCmdPrefix, splitShellCmdOpenQuote, classifyShellTailLiteral,
  TRUSTED_CONTENT, TRUSTED_ATOM,
  litSummary, summaryFromTokens, mergeSummaries, trustedSummary, summaryTokens,
  mergePositional, leqPositional, htmlTrusted,
});

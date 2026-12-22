// regex.js — the engine's single ECMAScript regular-expression front end.
//
// Every piece of the engine that reasons about a regex taken from the
// analysed program goes through this module:
//
//   * `parseRegex(pattern, flags)` — a real parser for ECMAScript regex
//     syntax producing an AST (alternation, sequences, capturing / named /
//     non-capturing groups, lookaround, character classes with ranges,
//     negation and escapes, `\d \w \s`, `\xHH`, `\uHHHH`, `\u{…}`, `\cX`,
//     legacy octal, quantifiers incl. lazy, anchors, `\b`, backreferences,
//     dot, flags `d g i m s u v y`).
//   * semantic queries over the AST: which top-level alternatives are
//     anchored, the alphabet of a (sub)pattern, exact finite languages,
//     abstract runs of a character transducer over the pattern, capture
//     group summaries, and a structural linear/polynomial-time check that
//     gates native evaluation of program regexes.
//
// Design rule: the parser FAILS CLOSED. Anything it does not understand
// (`v`-mode class set operations, inline modifiers, Unicode property
// escapes it cannot enumerate, malformed input) yields `{ ok: false }`
// or an "unknown" character set, and every caller treats that as "no
// fact / do not evaluate". A wrong guess here turns into a silently
// dropped vulnerability, so there are no heuristics.
//
// Strictly iterative (explicit stacks), catch-free, zero dependencies.

'use strict';

const MAX_CP = 0x10FFFF;

// --- Character sets ------------------------------------------------------
//
// A CharSet is a sorted array of disjoint, non-adjacent inclusive
// [lo, hi] code point ranges. `null` denotes "unknown set" (treated as
// "may contain anything" by every consumer).

function csNormalize(ranges) {
  if (ranges.length <= 1) return ranges.slice();
  const sorted = ranges.slice().sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  const out = [sorted[0].slice()];
  for (let i = 1; i < sorted.length; i++) {
    const last = out[out.length - 1];
    const r = sorted[i];
    if (r[0] <= last[1] + 1) {
      if (r[1] > last[1]) last[1] = r[1];
    } else {
      out.push(r.slice());
    }
  }
  return out;
}

function csFromChars(str) {
  const ranges = [];
  for (let i = 0; i < str.length; i++) {
    const c = str.charCodeAt(i);
    ranges.push([c, c]);
  }
  return csNormalize(ranges);
}

function csUnion(a, b) {
  if (a === null || b === null) return null;
  if (a.length === 0) return b;
  if (b.length === 0) return a;
  return csNormalize(a.concat(b));
}

function csNegate(a) {
  if (a === null) return null;
  const out = [];
  let next = 0;
  for (let i = 0; i < a.length; i++) {
    if (a[i][0] > next) out.push([next, a[i][0] - 1]);
    next = a[i][1] + 1;
  }
  if (next <= MAX_CP) out.push([next, MAX_CP]);
  return out;
}

function csHas(a, cp) {
  if (a === null) return true;
  let lo = 0, hi = a.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (cp < a[mid][0]) hi = mid - 1;
    else if (cp > a[mid][1]) lo = mid + 1;
    else return true;
  }
  return false;
}

function csIsEmpty(a) {
  return a !== null && a.length === 0;
}

// Number of code points in the set (Infinity for unknown).
function csSize(a) {
  if (a === null) return Infinity;
  let n = 0;
  for (let i = 0; i < a.length; i++) n += a[i][1] - a[i][0] + 1;
  return n;
}

function csIntersects(a, b) {
  if (a === null || b === null) return !(csIsEmpty(a) || csIsEmpty(b));
  let i = 0, j = 0;
  while (i < a.length && j < b.length) {
    if (a[i][1] < b[j][0]) i++;
    else if (b[j][1] < a[i][0]) j++;
    else return true;
  }
  return false;
}

// True iff every member of `a` is in `b`.
function csSubset(a, b) {
  if (b === null) return true;
  if (a === null) return false;
  let j = 0;
  for (let i = 0; i < a.length; i++) {
    while (j < b.length && b[j][1] < a[i][0]) j++;
    if (j >= b.length || b[j][0] > a[i][0] || b[j][1] < a[i][1]) return false;
  }
  return true;
}

const CS_DIGIT = Object.freeze([[0x30, 0x39]]);
const CS_WORD = Object.freeze(csNormalize([[0x30, 0x39], [0x41, 0x5A], [0x5F, 0x5F], [0x61, 0x7A]]));
const CS_SPACE = Object.freeze(csNormalize([
  [0x09, 0x0D], [0x20, 0x20], [0xA0, 0xA0], [0x1680, 0x1680], [0x2000, 0x200A],
  [0x2028, 0x2029], [0x202F, 0x202F], [0x205F, 0x205F], [0x3000, 0x3000], [0xFEFF, 0xFEFF],
]));
const CS_LINE_TERMINATORS = Object.freeze(csNormalize([[0x0A, 0x0A], [0x0D, 0x0D], [0x2028, 0x2029]]));
const CS_ALL = Object.freeze([[0, MAX_CP]]);

// Binary search for the first index in sorted `keys` with `keys[i] >= target`.
function _lowerBound(keys, target) {
  let lo = 0, hi = keys.length;
  while (lo < hi) {
    const mid = (lo + hi) >>> 1;
    if (keys[mid] < target) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

// Lazy exact non-Unicode `/i` case-equivalence table over non-ASCII BMP
// code units (0x80..0xFFFF) per ECMA-262 Canonicalize(ch).
let _nonUniCaseTable = null;
function _getNonUnicodeCaseTable() {
  if (_nonUniCaseTable) return _nonUniCaseTable;
  const buckets = new Map();
  for (let cp = 0x80; cp <= 0xFFFF; cp++) {
    const u = String.fromCharCode(cp).toUpperCase();
    if (u.length !== 1) continue;
    const cu = u.charCodeAt(0);
    if (cu < 0x80 || cu === cp) continue;
    let b = buckets.get(cu);
    if (!b) { b = [cu]; buckets.set(cu, b); }
    b.push(cp);
  }
  const map = new Map();
  const keys = [];
  for (const b of buckets.values()) {
    for (let i = 0; i < b.length; i++) {
      map.set(b[i], b);
      keys.push(b[i]);
    }
  }
  keys.sort((x, y) => x - y);
  _nonUniCaseTable = { map, keys };
  return _nonUniCaseTable;
}

// Lazy exact Unicode `/iu` simple case-folding equivalence table over
// 0x00..0x10FFFF, verified against the host RegExp `/iu` matcher.
let _uniCaseTable = null;
function _getUnicodeCaseTable() {
  if (_uniCaseTable) return _uniCaseTable;
  const cased = [];
  const re = /[\p{Changes_When_Casefolded}\p{Cased}]/gu;
  for (let base = 0; base <= 0x100000; base += 0x10000) {
    let buf = '';
    const end = Math.min(base + 0x10000, 0x110000);
    if (base === 0) {
      for (let cp = 0; cp < 0xD800; cp++) buf += String.fromCharCode(cp);
      for (let cp = 0xE000; cp < 0x10000; cp++) buf += String.fromCharCode(cp);
    } else {
      for (let cp = base; cp < end; cp++) buf += String.fromCodePoint(cp);
    }
    if (!re.test(buf)) continue;
    re.lastIndex = 0;
    let m;
    while ((m = re.exec(buf)) !== null) cased.push(m[0].codePointAt(0));
  }
  const parent = new Map();
  const find = (x) => {
    let r = x;
    while (parent.has(r) && parent.get(r) !== r) r = parent.get(r);
    while (x !== r) { const nx = parent.get(x); parent.set(x, r); x = nx; }
    return r;
  };
  const tryUnion = (a, b) => {
    if (a === b) return;
    const ra = find(a), rb = find(b);
    if (ra === rb) return;
    const testRe = new RegExp('^\\u{' + a.toString(16) + '}$', 'iu');
    if (testRe.test(String.fromCodePoint(b))) parent.set(ra, rb);
  };
  const byFoldKey = new Map();
  const addFold = (k, cp) => {
    let list = byFoldKey.get(k);
    if (!list) { list = []; byFoldKey.set(k, list); }
    list.push(cp);
  };
  for (let i = 0; i < cased.length; i++) {
    const cp = cased[i];
    const s = String.fromCodePoint(cp);
    addFold('L:' + s.toLowerCase(), cp);
    addFold('U:' + s.toUpperCase(), cp);
  }
  for (const list of byFoldKey.values()) {
    if (list.length < 2) continue;
    for (let i = 0; i < list.length; i++) {
      for (let j = i + 1; j < list.length; j++) tryUnion(list[i], list[j]);
    }
  }
  const buckets = new Map();
  for (let i = 0; i < cased.length; i++) {
    const cp = cased[i];
    const r = find(cp);
    let b = buckets.get(r);
    if (!b) { b = []; buckets.set(r, b); }
    b.push(cp);
  }
  const map = new Map();
  const keys = [];
  for (const b of buckets.values()) {
    if (b.length < 2) continue;
    for (let i = 0; i < b.length; i++) {
      map.set(b[i], b);
      keys.push(b[i]);
    }
  }
  keys.sort((x, y) => x - y);
  _uniCaseTable = { map, keys };
  return _uniCaseTable;
}

// Close a set under the ECMAScript case-insensitive matching relation
// (exact on ASCII and non-ASCII in both `/i` and `/iu` modes).
function csCaseClose(a, unicode) {
  if (a === null) return null;
  if (a === CS_DIGIT || a === CS_SPACE || a === CS_LINE_TERMINATORS || a === CS_ALL) return a;
  const extra = [];
  let hasNonAscii = false;
  for (let i = 0; i < a.length; i++) {
    const lo = a[i][0], hi = a[i][1];
    if (hi >= 0x80) hasNonAscii = true;
    // Upper-case ASCII overlap -> add lower-case.
    const ulo = Math.max(lo, 0x41), uhi = Math.min(hi, 0x5A);
    if (ulo <= uhi) extra.push([ulo + 32, uhi + 32]);
    const llo = Math.max(lo, 0x61), lhi = Math.min(hi, 0x7A);
    if (llo <= lhi) extra.push([llo - 32, lhi - 32]);
  }
  if (unicode) {
    if (csHas(a, 0x73) || csHas(a, 0x53)) extra.push([0x17F, 0x17F]);
    if (csHas(a, 0x6B) || csHas(a, 0x4B)) extra.push([0x212A, 0x212A]);
    if (csHas(a, 0x17F)) { extra.push([0x73, 0x73]); extra.push([0x53, 0x53]); }
    if (csHas(a, 0x212A)) { extra.push([0x6B, 0x6B]); extra.push([0x4B, 0x4B]); }
  }
  if (hasNonAscii) {
    const tbl = unicode ? _getUnicodeCaseTable() : _getNonUnicodeCaseTable();
    const keys = tbl.keys;
    const map = tbl.map;
    const maxCp = unicode ? MAX_CP : 0xFFFF;
    for (let i = 0; i < a.length; i++) {
      const lo = Math.max(a[i][0], 0x80);
      const hi = Math.min(a[i][1], maxCp);
      if (lo > hi) continue;
      let idx = _lowerBound(keys, lo);
      while (idx < keys.length && keys[idx] <= hi) {
        const partners = map.get(keys[idx]);
        for (let p = 0; p < partners.length; p++) {
          extra.push([partners[p], partners[p]]);
        }
        idx++;
      }
    }
  }
  return extra.length === 0 ? a : csNormalize(a.concat(extra));
}

// --- Parser --------------------------------------------------------------
//
// AST node kinds:
//   { type: 'empty' }
//   { type: 'char', cp }
//   { type: 'class', set: CharSet|null }          (null = unknown, e.g. \p{…})
//   { type: 'assert', kind: 'start'|'end'|'wordb'|'nwordb' }
//   { type: 'backref', index }                    (resolved numeric index)
//   { type: 'group', capture, index, name, body }
//   { type: 'look', ahead, negate, body }
//   { type: 'quant', min, max, lazy, body }       (max may be Infinity)
//   { type: 'seq', items: Node[] }
//   { type: 'alt', alts: Node[] }

const VALID_FLAGS = 'dgimsuvy';
const SYNTAX_CHARS = '^$\\.*+?()[]{}|/';

function parseFlags(flags) {
  const out = { d: false, g: false, i: false, m: false, s: false, u: false, v: false, y: false };
  const f = typeof flags === 'string' ? flags : '';
  for (let i = 0; i < f.length; i++) {
    const c = f[i];
    if (VALID_FLAGS.indexOf(c) === -1 || out[c]) return null;
    out[c] = true;
  }
  if (out.u && out.v) return null;
  return out;
}

function isHex(c) {
  return (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x46) || (c >= 0x61 && c <= 0x66);
}

function hexVal(c) {
  if (c >= 0x30 && c <= 0x39) return c - 0x30;
  if (c >= 0x41 && c <= 0x46) return c - 0x41 + 10;
  return c - 0x61 + 10;
}

function isDigit(c) { return c >= 0x30 && c <= 0x39; }
function isOctal(c) { return c >= 0x30 && c <= 0x37; }
function isAsciiLetter(c) { return (c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A); }
function isIdStart(c) { return isAsciiLetter(c) || c === 0x5F || c === 0x24; }
function isIdPart(c) { return isIdStart(c) || isDigit(c); }

function fail(error) {
  return { ok: false, error };
}

function mkSeq(items) {
  if (items.length === 0) return { type: 'empty' };
  if (items.length === 1) return items[0];
  return { type: 'seq', items };
}

function mkAlt(alts) {
  if (alts.length === 1) return alts[0];
  return { type: 'alt', alts };
}

// Parse `pattern` under `flags`. Returns
//   { ok: true, ast, flags, groupCount, groupNames }
// or { ok: false, error }.
function parseRegex(pattern, flags) {
  if (typeof pattern !== 'string') return fail('pattern is not a string');
  const fl = parseFlags(flags);
  if (!fl) return fail('invalid flags');
  const unicode = fl.u || fl.v;
  const src = pattern;
  const n = src.length;

  // `v` mode has its own class grammar (set operations, nested classes,
  // string literals). Only class-free `v` patterns are accepted.
  if (fl.v && src.indexOf('[') !== -1) return fail('unsupported: v-mode character class');

  // Pre-scan: count capturing groups and collect group names so `\N`
  // and `\k<name>` can be classified (Annex B: `\N` is a backreference
  // only when N <= number of capturing groups in the whole pattern).
  let groupCount = 0;
  const groupNames = [];
  {
    let inClass = false;
    for (let i = 0; i < n; i++) {
      const c = src.charCodeAt(i);
      if (c === 0x5C) { i++; continue; }
      if (inClass) { if (c === 0x5D) inClass = false; continue; }
      if (c === 0x5B) { inClass = true; continue; }
      if (c !== 0x28) continue;
      if (src.charCodeAt(i + 1) !== 0x3F) { groupCount++; continue; }
      if (src.charCodeAt(i + 2) === 0x3C && src.charCodeAt(i + 3) !== 0x3D && src.charCodeAt(i + 3) !== 0x21) {
        let j = i + 3;
        if (j >= n || !isIdStart(src.charCodeAt(j))) {
          const ch = j < n ? src.charCodeAt(j) : -1;
          return fail((ch >= 128 || ch === 0x5C) ? 'unsupported group name' : 'invalid group name');
        }
        while (j < n && isIdPart(src.charCodeAt(j))) j++;
        if (src.charCodeAt(j) !== 0x3E) {
          const ch = j < n ? src.charCodeAt(j) : -1;
          return fail((ch >= 128 || ch === 0x5C) ? 'unsupported group name' : 'invalid group name');
        }
        const name = src.slice(i + 3, j);
        if (groupNames.indexOf(name) !== -1) return fail('unsupported: duplicate group name');
        groupNames.push(name);
        groupCount++;
      }
    }
  }
  const hasNamed = groupNames.length > 0;
  const nameToIndex = Object.create(null);

  // Read one pattern character at `i` (code point in Unicode mode).
  const cpAt = (i) => {
    const c = src.charCodeAt(i);
    if (unicode && c >= 0xD800 && c <= 0xDBFF && i + 1 < n) {
      const d = src.charCodeAt(i + 1);
      if (d >= 0xDC00 && d <= 0xDFFF) return { cp: ((c - 0xD800) << 10) + (d - 0xDC00) + 0x10000, len: 2 };
    }
    return { cp: c, len: 1 };
  };

  // Parse the escape whose backslash sits at `i`. `inClass` selects the
  // ClassEscape grammar. Returns { node | set | cp, next } or { error }.
  //   kind 'cp'    -> single code point
  //   kind 'set'   -> character set (class escape)
  //   kind 'node'  -> assertion / backreference (outside classes only)
  const parseEscape = (i, inClass) => {
    if (i + 1 >= n) return { error: 'trailing backslash' };
    const c = src.charCodeAt(i + 1);
    const ch = src[i + 1];
    let j = i + 2;
    switch (ch) {
      case 'd': return { kind: 'set', set: CS_DIGIT, negated: false, next: j };
      case 'D': return { kind: 'set', set: CS_DIGIT, negated: true, next: j };
      case 'w': return { kind: 'set', set: CS_WORD, negated: false, word: true, next: j };
      case 'W': return { kind: 'set', set: CS_WORD, negated: true, nword: true, next: j };
      case 's': return { kind: 'set', set: CS_SPACE, negated: false, next: j };
      case 'S': return { kind: 'set', set: CS_SPACE, negated: true, next: j };
      case 't': return { kind: 'cp', cp: 0x09, next: j };
      case 'n': return { kind: 'cp', cp: 0x0A, next: j };
      case 'v': return { kind: 'cp', cp: 0x0B, next: j };
      case 'f': return { kind: 'cp', cp: 0x0C, next: j };
      case 'r': return { kind: 'cp', cp: 0x0D, next: j };
      case 'b':
        if (inClass) return { kind: 'cp', cp: 0x08, next: j };
        return { kind: 'node', node: { type: 'assert', kind: 'wordb' }, next: j };
      case 'B':
        if (inClass) return unicode ? { error: 'invalid class escape' } : { kind: 'cp', cp: 0x42, next: j };
        return { kind: 'node', node: { type: 'assert', kind: 'nwordb' }, next: j };
      case 'c': {
        const l = src.charCodeAt(j);
        if (j < n && isAsciiLetter(l)) return { kind: 'cp', cp: l % 32, next: j + 1 };
        return { error: 'unsupported: \\c without control letter' };
      }
      case 'x': {
        if (j + 1 < n && isHex(src.charCodeAt(j)) && isHex(src.charCodeAt(j + 1))) {
          return { kind: 'cp', cp: (hexVal(src.charCodeAt(j)) << 4) | hexVal(src.charCodeAt(j + 1)), next: j + 2 };
        }
        if (unicode) return { error: 'invalid \\x escape' };
        return { kind: 'cp', cp: 0x78, next: j };
      }
      case 'u': {
        if (j + 3 < n && isHex(src.charCodeAt(j)) && isHex(src.charCodeAt(j + 1)) &&
            isHex(src.charCodeAt(j + 2)) && isHex(src.charCodeAt(j + 3))) {
          let cp = 0;
          for (let k = 0; k < 4; k++) cp = (cp << 4) | hexVal(src.charCodeAt(j + k));
          j += 4;
          if (unicode && cp >= 0xD800 && cp <= 0xDBFF && src[j] === '\\' && src[j + 1] === 'u' &&
              j + 5 < n && isHex(src.charCodeAt(j + 2)) && isHex(src.charCodeAt(j + 3)) &&
              isHex(src.charCodeAt(j + 4)) && isHex(src.charCodeAt(j + 5))) {
            let lo = 0;
            for (let k = 2; k < 6; k++) lo = (lo << 4) | hexVal(src.charCodeAt(j + k));
            if (lo >= 0xDC00 && lo <= 0xDFFF) {
              cp = ((cp - 0xD800) << 10) + (lo - 0xDC00) + 0x10000;
              j += 6;
            }
          }
          return { kind: 'cp', cp, next: j };
        }
        if (unicode) {
          if (src[j] !== '{') return { error: 'invalid \\u escape' };
          let k = j + 1;
          let cp = 0;
          let digits = 0;
          while (k < n && isHex(src.charCodeAt(k))) {
            cp = cp * 16 + hexVal(src.charCodeAt(k));
            if (cp > MAX_CP) return { error: 'code point out of range' };
            k++;
            digits++;
          }
          if (digits === 0 || src[k] !== '}') return { error: 'invalid \\u{} escape' };
          return { kind: 'cp', cp, next: k + 1 };
        }
        return { kind: 'cp', cp: 0x75, next: j };
      }
      case 'p':
      case 'P': {
        if (!unicode) return { kind: 'cp', cp: c, next: j };
        if (src[j] !== '{') return { error: 'invalid property escape' };
        const close = src.indexOf('}', j);
        if (close < 0) return { error: 'invalid property escape' };
        const body = src.slice(j + 1, close);
        if (!/^[A-Za-z0-9_]+(=[A-Za-z0-9_]+)?$/.test(body)) return { error: 'invalid property escape' };
        // The property's membership is not enumerated here: unknown set.
        return { kind: 'set', set: null, negated: false, next: close + 1 };
      }
      case 'k': {
        if (inClass) return unicode ? { error: 'invalid class escape' } : { kind: 'cp', cp: 0x6B, next: j };
        if (!unicode && !hasNamed) return { kind: 'cp', cp: 0x6B, next: j };
        if (src[j] !== '<') return { error: 'invalid named reference' };
        const close = src.indexOf('>', j);
        if (close < 0) return { error: 'invalid named reference' };
        const name = src.slice(j + 1, close);
        if (groupNames.indexOf(name) === -1) return { error: 'unknown group name' };
        return { kind: 'node', node: { type: 'backref', name }, next: close + 1 };
      }
      case '-':
        if (inClass) return { kind: 'cp', cp: 0x2D, next: j };
        if (unicode) return { error: 'invalid escape' };
        return { kind: 'cp', cp: 0x2D, next: j };
      default:
        break;
    }
    if (isDigit(c)) {
      if (c === 0x30 && !(j < n && isDigit(src.charCodeAt(j)))) {
        return { kind: 'cp', cp: 0, next: j };
      }
      if (!inClass && c !== 0x30) {
        // DecimalEscape: the WHOLE digit run is the group number. It is
        // a backreference iff that number is <= the pattern's group
        // count; otherwise Annex B re-reads it as a legacy octal escape.
        let all = 0;
        let kk = i + 1;
        while (kk < n && isDigit(src.charCodeAt(kk))) {
          all = all * 10 + (src.charCodeAt(kk) - 0x30);
          if (all > groupCount) { all = Infinity; break; }
          kk++;
        }
        if (all <= groupCount) return { kind: 'node', node: { type: 'backref', index: all }, next: kk };
        if (unicode) return { error: 'invalid backreference' };
      } else if (unicode) {
        return { error: 'invalid decimal escape' };
      }
      // Annex B legacy octal escape (non-Unicode mode only).
      if (!isOctal(c)) return { kind: 'cp', cp: c, next: j };
      let val = c - 0x30;
      let k = j;
      if (k < n && isOctal(src.charCodeAt(k))) {
        val = val * 8 + (src.charCodeAt(k) - 0x30);
        k++;
        if (c <= 0x33 && k < n && isOctal(src.charCodeAt(k))) {
          val = val * 8 + (src.charCodeAt(k) - 0x30);
          k++;
        }
      }
      return { kind: 'cp', cp: val, next: k };
    }
    // Identity escape.
    if (unicode) {
      if (SYNTAX_CHARS.indexOf(ch) === -1) return { error: 'invalid identity escape' };
      return { kind: 'cp', cp: c, next: j };
    }
    const r = cpAt(i + 1);
    return { kind: 'cp', cp: r.cp, next: i + 1 + r.len };
  };

  // Parse the class whose `[` sits at `i`.
  const parseClass = (i) => {
    let j = i + 1;
    let negate = false;
    if (src[j] === '^') { negate = true; j++; }
    let ranges = [];
    const negBases = [];
    let unknown = false;
    let hasRange = false;
    const addSetAtom = (set, isNeg) => {
      if (set === null) { unknown = true; return; }
      hasRange = true;
      if (isNeg) negBases.push(set);
      else ranges = ranges.concat(set);
    };
    // Pending single-code-point atom that may start a range.
    let first = true;
    while (true) {
      if (j >= n) return { error: 'unterminated character class' };
      if (src[j] === ']' ) { j++; break; }
      // Read one class atom.
      let atomCp = -1;
      let atomSet = null;
      let atomSetNeg = false;
      let atomIsSet = false;
      if (src[j] === '\\') {
        const e = parseEscape(j, true);
        if (e.error) return e;
        if (e.kind === 'cp') atomCp = e.cp;
        else if (e.kind === 'set') { atomIsSet = true; atomSet = e.set; atomSetNeg = !!e.negated; }
        else return { error: 'invalid class escape' };
        j = e.next;
      } else {
        const r = cpAt(j);
        atomCp = r.cp;
        j += r.len;
      }
      first = false;
      // Range?
      if (src[j] === '-' && j + 1 < n && src[j + 1] !== ']') {
        let hiCp = -1;
        let hiIsSet = false;
        let hiSet = null;
        let hiSetNeg = false;
        let k = j + 1;
        if (src[k] === '\\') {
          const e = parseEscape(k, true);
          if (e.error) return e;
          if (e.kind === 'cp') hiCp = e.cp;
          else if (e.kind === 'set') { hiIsSet = true; hiSet = e.set; hiSetNeg = !!e.negated; }
          else return { error: 'invalid class escape' };
          k = e.next;
        } else {
          const r = cpAt(k);
          hiCp = r.cp;
          k += r.len;
        }
        if (atomIsSet || hiIsSet) {
          // `[\d-x]`: a SyntaxError in Unicode mode; in Annex B the three
          // atoms are members on their own.
          if (unicode) return { error: 'invalid class range' };
          if (atomIsSet) addSetAtom(atomSet, atomSetNeg);
          else ranges.push([atomCp, atomCp]);
          ranges.push([0x2D, 0x2D]);
          if (hiIsSet) addSetAtom(hiSet, hiSetNeg);
          else ranges.push([hiCp, hiCp]);
          j = k;
          continue;
        }
        if (hiCp < atomCp) return { error: 'class range out of order' };
        if (hiCp > atomCp) hasRange = true;
        ranges.push([atomCp, hiCp]);
        j = k;
        continue;
      }
      if (atomIsSet) {
        addSetAtom(atomSet, atomSetNeg);
      } else {
        ranges.push([atomCp, atomCp]);
      }
    }
    void first;
    if (unknown) return { node: { type: 'class', set: null, negated: negate, hasRange: true }, next: j };
    const posSet = csNormalize(ranges);
    if (negBases.length === 0) {
      return { node: { type: 'class', set: posSet, negated: negate, hasRange }, next: j };
    }
    let rawSet = posSet;
    for (let k = 0; k < negBases.length; k++) rawSet = csUnion(rawSet, csNegate(negBases[k]));
    return { node: { type: 'class', set: rawSet, posSet, negBases, negated: negate, hasRange }, next: j };
  };

  // Try to read a quantifier at `i`. Returns null when there is none,
  // { error } on a malformed one, or { min, max, lazy, next }.
  const readQuantifier = (i) => {
    if (i >= n) return null;
    const ch = src[i];
    let min, max, j;
    if (ch === '*') { min = 0; max = Infinity; j = i + 1; }
    else if (ch === '+') { min = 1; max = Infinity; j = i + 1; }
    else if (ch === '?') { min = 0; max = 1; j = i + 1; }
    else if (ch === '{') {
      let k = i + 1;
      let a = 0;
      let ad = 0;
      while (k < n && isDigit(src.charCodeAt(k))) { a = a * 10 + (src.charCodeAt(k) - 0x30); k++; ad++; }
      if (ad === 0) return unicode ? { error: 'incomplete quantifier' } : null;
      let b = a;
      if (src[k] === ',') {
        k++;
        let bd = 0;
        let bv = 0;
        while (k < n && isDigit(src.charCodeAt(k))) { bv = bv * 10 + (src.charCodeAt(k) - 0x30); k++; bd++; }
        b = bd === 0 ? Infinity : bv;
      }
      if (src[k] !== '}') return unicode ? { error: 'incomplete quantifier' } : null;
      if (b < a) return { error: 'quantifier range out of order' };
      if (!Number.isSafeInteger(a) || (b !== Infinity && !Number.isSafeInteger(b))) return { error: 'quantifier too large' };
      min = a; max = b; j = k + 1;
    } else {
      return null;
    }
    let lazy = false;
    if (src[j] === '?') { lazy = true; j++; }
    return { min, max, lazy, next: j };
  };

  const frames = [{ kind: 'root', alts: [], seq: [] }];
  let nextGroupIndex = 0;
  let i = 0;

  // Append an atom to the current frame, consuming a following quantifier.
  // Returns an error string or null.
  const pushAtom = (node, quantifiable) => {
    const q = readQuantifier(i);
    if (q && q.error) return q.error;
    if (q) {
      if (!quantifiable) return 'nothing to repeat';
      i = q.next;
      node = { type: 'quant', min: q.min, max: q.max, lazy: q.lazy, body: node };
      const q2 = readQuantifier(i);
      if (q2 && !q2.error) return 'nothing to repeat';
    }
    frames[frames.length - 1].seq.push(node);
    return null;
  };

  while (i < n) {
    const ch = src[i];
    const frame = frames[frames.length - 1];
    if (ch === '|') {
      frame.alts.push(mkSeq(frame.seq));
      frame.seq = [];
      i++;
      continue;
    }
    if (ch === '(') {
      const f = { kind: 'group', alts: [], seq: [], capture: false, index: 0, name: null, look: null };
      if (src[i + 1] === '?') {
        const c2 = src[i + 2];
        if (c2 === ':') { i += 3; }
        else if (c2 === '=') { f.look = { ahead: true, negate: false }; i += 3; }
        else if (c2 === '!') { f.look = { ahead: true, negate: true }; i += 3; }
        else if (c2 === '<' && src[i + 3] === '=') { f.look = { ahead: false, negate: false }; i += 4; }
        else if (c2 === '<' && src[i + 3] === '!') { f.look = { ahead: false, negate: true }; i += 4; }
        else if (c2 === '<') {
          const close = src.indexOf('>', i + 3);
          if (close < 0) return fail('invalid group name');
          f.capture = true;
          f.name = src.slice(i + 3, close);
          f.index = ++nextGroupIndex;
          nameToIndex[f.name] = f.index;
          i = close + 1;
        } else {
          return fail('unsupported group syntax');
        }
      } else {
        f.capture = true;
        f.index = ++nextGroupIndex;
        i++;
      }
      frames.push(f);
      continue;
    }
    if (ch === ')') {
      if (frames.length === 1) return fail('unmatched )');
      frame.alts.push(mkSeq(frame.seq));
      const body = mkAlt(frame.alts);
      frames.pop();
      i++;
      let node;
      let quantifiable = true;
      if (frame.look) {
        node = { type: 'look', ahead: frame.look.ahead, negate: frame.look.negate, body };
        quantifiable = false;
      } else {
        node = { type: 'group', capture: frame.capture, index: frame.index, name: frame.name, body };
      }
      const err = pushAtom(node, quantifiable);
      if (err) return fail(err);
      continue;
    }
    if (ch === '^' || ch === '$') {
      i++;
      const err = pushAtom({ type: 'assert', kind: ch === '^' ? 'start' : 'end' }, false);
      if (err) return fail(err);
      continue;
    }
    if (ch === '.') {
      i++;
      const err = pushAtom({ type: 'class', set: fl.s ? CS_ALL : CS_LINE_TERMINATORS, negated: !fl.s, dot: true, hasRange: true }, true);
      if (err) return fail(err);
      continue;
    }
    if (ch === '[') {
      const r = parseClass(i);
      if (r.error) return fail(r.error);
      i = r.next;
      const err = pushAtom(r.node, true);
      if (err) return fail(err);
      continue;
    }
    if (ch === '\\') {
      const e = parseEscape(i, false);
      if (e.error) return fail(e.error);
      i = e.next;
      let node;
      let quantifiable = true;
      if (e.kind === 'cp') node = { type: 'char', cp: e.cp };
      else if (e.kind === 'set') node = { type: 'class', set: e.set, negated: !!e.negated, hasRange: true };
      else { node = e.node; quantifiable = node.type !== 'assert'; }
      const err = pushAtom(node, quantifiable);
      if (err) return fail(err);
      continue;
    }
    if (ch === '*' || ch === '+' || ch === '?') return fail('nothing to repeat');
    if (ch === '{') {
      const q = readQuantifier(i);
      if (q && q.error) return fail(q.error);
      if (q) return fail('nothing to repeat');
      if (unicode) return fail('lone quantifier bracket');
    } else if ((ch === '}' || ch === ']') && unicode) {
      return fail('lone quantifier bracket');
    }
    const r = cpAt(i);
    i += r.len;
    const err = pushAtom({ type: 'char', cp: r.cp }, true);
    if (err) return fail(err);
  }
  if (frames.length !== 1) return fail('unterminated group');
  const root = frames[0];
  root.alts.push(mkSeq(root.seq));
  const ast = mkAlt(root.alts);

  // Resolve named backreferences to indices.
  {
    const stack = [ast];
    while (stack.length > 0) {
      const node = stack.pop();
      if (node.type === 'backref' && node.name !== undefined) {
        const idx = nameToIndex[node.name];
        if (!idx) return fail('unknown group name');
        node.index = idx;
      }
      pushChildren(node, stack);
    }
  }
  return { ok: true, ast, flags: fl, groupCount: nextGroupIndex, groupNames, pattern: src };
}

function pushChildren(node, stack) {
  switch (node.type) {
    case 'seq': for (let k = node.items.length - 1; k >= 0; k--) stack.push(node.items[k]); break;
    case 'alt': for (let k = node.alts.length - 1; k >= 0; k--) stack.push(node.alts[k]); break;
    case 'group':
    case 'look':
    case 'quant': stack.push(node.body); break;
    default: break;
  }
}

// Effective set of code points a `char` / `class` node can match under
// the given flags (case-insensitivity closed before negation).
function atomSet(node, flags) {
  const unicode = !!(flags && (flags.u || flags.v));
  const ignoreCase = !!(flags && flags.i);
  if (node.type === 'char') {
    let set = [[node.cp, node.cp]];
    if (ignoreCase) set = csCaseClose(set, unicode);
    return set;
  }
  if (node.type !== 'class') return null;
  if (node.set === null) return null;
  let set;
  if (node.negBases && node.negBases.length > 0) {
    // Character class containing negated escapes (`\W`, `\D`, `\S`): close
    // positive items and each negated escape's base BEFORE applying inner
    // negation, then apply outer class negation last.
    set = ignoreCase ? csCaseClose(node.posSet, unicode) : node.posSet;
    for (let k = 0; k < node.negBases.length; k++) {
      const base = ignoreCase ? csCaseClose(node.negBases[k], unicode) : node.negBases[k];
      set = csUnion(set, csNegate(base));
    }
  } else {
    set = node.set;
    if (ignoreCase && !node.dot) set = csCaseClose(set, unicode);
  }
  if (node.negated) set = csNegate(set);
  return set;
}

// --- Structural queries --------------------------------------------------

// Strip the leading `^` of a sequence-like node when the node is
// guaranteed to begin with a start-of-input assertion; likewise the
// trailing `$`. Returns { start, end, body } where `body` is the node
// with those assertions removed, or reports start/end = false.
//
// With the `m` flag `^` / `$` also match at line breaks, so they never
// anchor the whole input and are reported as not anchored.
function splitAnchors(node, flags) {
  const multiline = !!(flags && flags.m);
  let items = node.type === 'seq' ? node.items.slice() : (node.type === 'empty' ? [] : [node]);
  let start = false;
  let end = false;
  if (!multiline) {
    while (items.length > 0 && items[0].type === 'assert' && items[0].kind === 'start') {
      start = true;
      items.shift();
    }
    while (items.length > 0 && items[items.length - 1].type === 'assert' &&
           items[items.length - 1].kind === 'end') {
      end = true;
      items.pop();
    }
  }
  return { start, end, body: mkSeq(items) };
}

// Decompose a pattern into its top-level alternatives, looking through
// groups that span an entire alternative (`^(?:a|b)$`, `(^a$)`), and
// report for each whether it is anchored at the start / end of input.
// A group whose alternatives disagree on anchoring is split into one
// entry per alternative only when the group is the whole alternative.
function topAlternatives(ast, flags) {
  const out = [];
  const stack = [{ node: ast, start: false, end: false }];
  while (stack.length > 0) {
    const cur = stack.pop();
    const node = cur.node;
    if (node.type === 'alt') {
      for (let k = node.alts.length - 1; k >= 0; k--) {
        stack.push({ node: node.alts[k], start: cur.start, end: cur.end });
      }
      continue;
    }
    const sp = splitAnchors(node, flags);
    const start = cur.start || sp.start;
    const end = cur.end || sp.end;
    const body = sp.body;
    // A group that is the entire remaining body: look inside it.
    if (body.type === 'group' && (sp.start || sp.end || containsAnchor(body.body))) {
      stack.push({ node: body.body, start, end });
      continue;
    }
    out.push({ start, end, body });
  }
  return out;
}

function containsAnchor(node) {
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur.type === 'assert' && (cur.kind === 'start' || cur.kind === 'end')) return true;
    pushChildren(cur, stack);
  }
  return false;
}

// True iff the subtree contains any node kind in `kinds` (object map).
function containsKind(node, kinds) {
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (kinds[cur.type]) return true;
    pushChildren(cur, stack);
  }
  return false;
}

// Alphabet: a superset of the code points that can occur in ANY string
// matched by `node` (the consumed text). Lookarounds and word-boundary
// assertions consume nothing and are ignored; a backreference repeats
// text matched by its group, which is inside the same alphabet as long
// as the group is inside `node` — when it is not, the alphabet is
// unknown. Returns a CharSet or null (unknown).
function alphabet(node, flags) {
  let acc = [];
  const groupsInside = new Set();
  const backrefs = [];
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur.type === 'char' || cur.type === 'class') {
      const s = atomSet(cur, flags);
      if (s === null) return null;
      acc = csUnion(acc, s);
      continue;
    }
    if (cur.type === 'look') continue;
    if (cur.type === 'backref') { backrefs.push(cur.index); continue; }
    if (cur.type === 'group' && cur.capture) groupsInside.add(cur.index);
    pushChildren(cur, stack);
  }
  for (let k = 0; k < backrefs.length; k++) {
    if (!groupsInside.has(backrefs[k])) return null;
  }
  return acc;
}

// Minimum / maximum match length in code points ({min, max}, max may be
// Infinity). Backreferences are [0, Infinity]; lookarounds are [0, 0].
function lengthRange(node) {
  // Post-order evaluation with an explicit stack.
  const results = new Map();
  const stack = [{ node, visited: false }];
  while (stack.length > 0) {
    const top = stack[stack.length - 1];
    const cur = top.node;
    if (!top.visited) {
      top.visited = true;
      if (cur.type !== 'look') {
        const kids = [];
        pushChildren(cur, kids);
        for (let k = 0; k < kids.length; k++) stack.push({ node: kids[k], visited: false });
      }
      continue;
    }
    stack.pop();
    let r;
    switch (cur.type) {
      case 'char':
      case 'class': r = { min: 1, max: 1 }; break;
      case 'empty':
      case 'assert':
      case 'look': r = { min: 0, max: 0 }; break;
      case 'backref': r = { min: 0, max: Infinity }; break;
      case 'group': r = results.get(cur.body); break;
      case 'quant': {
        const b = results.get(cur.body);
        r = {
          min: b.min * cur.min,
          max: (b.max === 0 || cur.max === 0) ? 0 : b.max * cur.max,
        };
        break;
      }
      case 'seq': {
        let mn = 0, mx = 0;
        for (let k = 0; k < cur.items.length; k++) {
          const b = results.get(cur.items[k]);
          mn += b.min; mx += b.max;
        }
        r = { min: mn, max: mx };
        break;
      }
      case 'alt': {
        let mn = Infinity, mx = 0;
        for (let k = 0; k < cur.alts.length; k++) {
          const b = results.get(cur.alts[k]);
          if (b.min < mn) mn = b.min;
          if (b.max > mx) mx = b.max;
        }
        r = { min: mn, max: mx };
        break;
      }
      default: r = { min: 0, max: Infinity }; break;
    }
    results.set(cur, r);
  }
  return results.get(node);
}

// Sound under-approximation of the code points guaranteed to be replaced by
// ECMA-262 §22.2.5.8 `RegExp.prototype[Symbol.replace]` when executed with
// the global (`g`) flag and WITHOUT sticky (`y`):
//
//   1. Every match of the entire regex must consume at least 1 character
//      (`lengthRange(ast).min >= 1`), so `AdvanceStringIndex` can never jump
//      past a character via a zero-width match (e.g. `'<x'.replace(/^|</g, '')`
//      matches `""` at index 0 and skips `'<'`, leaving `'<x'`).
//   2. Any unanchored top-level alternative that is a single `char` / `class`
//      (or a quantifier with `min === 1` over one, through `group` / `alt`)
//      must match at any index `i` not already consumed by an earlier match,
//      so every code point in its `atomSet` is guaranteed to be consumed and
//      replaced.
//   3. Under `/u` or `/v`, UTF-16 surrogates (`0xD800..0xDFFF`) inside a
//      surrogate pair are matched as a single astral code point rather than
//      individually, so surrogates are excluded from the guaranteed set.
function globalRemovedCharSet(ast, flags) {
  if (!ast || (flags && flags.y)) return null;
  const lr = lengthRange(ast);
  if (!lr || lr.min < 1) return null;
  let acc = [];
  const stack = [ast];
  while (stack.length > 0) {
    let cur = stack.pop();
    while (cur && (cur.type === 'group' || (cur.type === 'seq' && cur.items.length === 1))) {
      cur = cur.type === 'group' ? cur.body : cur.items[0];
    }
    if (!cur) continue;
    if (cur.type === 'alt') {
      for (let k = cur.alts.length - 1; k >= 0; k--) stack.push(cur.alts[k]);
      continue;
    }
    if (cur.type === 'quant') {
      if (cur.min === 1 && cur.body) stack.push(cur.body);
      continue;
    }
    if (cur.type === 'char' || cur.type === 'class') {
      const s = atomSet(cur, flags);
      if (s !== null) acc = csUnion(acc, s);
    }
  }
  if (acc.length === 0) return null;
  if (flags && (flags.u || flags.v)) {
    const nonSurr = [];
    for (let k = 0; k < acc.length; k++) {
      const lo = acc[k][0], hi = acc[k][1];
      if (hi < 0xD800 || lo > 0xDFFF) {
        nonSurr.push([lo, hi]);
      } else {
        if (lo < 0xD800) nonSurr.push([lo, 0xD7FF]);
        if (hi > 0xDFFF) nonSurr.push([0xE000, hi]);
      }
    }
    if (nonSurr.length === 0) return null;
    acc = nonSurr;
  }
  return acc;
}

// Number of distinct strings in the language of `node` when it is a
// finite language built only from characters, single-member classes,
// sequences, alternation, groups and bounded quantifiers — an upper
// bound computed arithmetically WITHOUT enumerating. Returns Infinity
// when the language is infinite or uses constructs whose language this
// module does not enumerate (multi-member classes are counted by size).
function finiteLanguageBound(node, flags) {
  const fl = flags || null;
  const results = new Map();
  const stack = [{ node, visited: false }];
  while (stack.length > 0) {
    const top = stack[stack.length - 1];
    const cur = top.node;
    if (!top.visited) {
      top.visited = true;
      const kids = [];
      if (cur.type !== 'look') pushChildren(cur, kids);
      for (let k = 0; k < kids.length; k++) stack.push({ node: kids[k], visited: false });
      continue;
    }
    stack.pop();
    let r;
    switch (cur.type) {
      case 'empty': r = 1; break;
      case 'char':
      case 'class': {
        r = csSize(atomSet(cur, fl));
        break;
      }
      case 'group': r = results.get(cur.body); break;
      case 'seq': {
        r = 1;
        for (let k = 0; k < cur.items.length; k++) r *= results.get(cur.items[k]);
        break;
      }
      case 'alt': {
        r = 0;
        for (let k = 0; k < cur.alts.length; k++) r += results.get(cur.alts[k]);
        break;
      }
      case 'quant': {
        const b = results.get(cur.body);
        if (cur.max === Infinity) { r = (b === 1 && lengthRange(cur.body).max === 0) ? 1 : Infinity; break; }
        // Sum of b^k for k in [min, max].
        r = 0;
        for (let k = cur.min; k <= cur.max; k++) {
          r += Math.pow(b, k);
          if (!Number.isFinite(r)) break;
        }
        break;
      }
      default: r = Infinity; break;      // assert / look / backref
    }
    if (Number.isNaN(r)) r = Infinity;
    results.set(cur, r);
  }
  return results.get(node);
}

// Enumerate the exact finite language of `node` under optional `flags`
// (defaulting to null for raw pattern text). The caller must have checked
// `finiteLanguageBound(node, flags) <= limit` first; this function re-checks
// while building and returns null if `limit` is exceeded or the pattern is
// not enumerable.
function enumerateLanguage(node, limit, flags) {
  const fl = flags || null;
  if (finiteLanguageBound(node, fl) > limit) return null;
  const results = new Map();
  const stack = [{ node, visited: false }];
  while (stack.length > 0) {
    const top = stack[stack.length - 1];
    const cur = top.node;
    if (!top.visited) {
      top.visited = true;
      const kids = [];
      pushChildren(cur, kids);
      for (let k = 0; k < kids.length; k++) stack.push({ node: kids[k], visited: false });
      continue;
    }
    stack.pop();
    let r;
    switch (cur.type) {
      case 'empty': r = ['']; break;
      case 'char':
      case 'class': {
        const set = atomSet(cur, fl);
        if (set === null || csSize(set) > limit) return null;
        r = [];
        for (let a = 0; a < set.length; a++) {
          for (let cp = set[a][0]; cp <= set[a][1]; cp++) r.push(String.fromCodePoint(cp));
        }
        break;
      }
      case 'group': r = results.get(cur.body); break;
      case 'seq': {
        r = [''];
        for (let k = 0; k < cur.items.length; k++) {
          const b = results.get(cur.items[k]);
          const next = [];
          for (let x = 0; x < r.length; x++) for (let y = 0; y < b.length; y++) next.push(r[x] + b[y]);
          if (next.length > limit) return null;
          r = next;
        }
        break;
      }
      case 'alt': {
        r = [];
        for (let k = 0; k < cur.alts.length; k++) {
          const b = results.get(cur.alts[k]);
          for (let y = 0; y < b.length; y++) r.push(b[y]);
          if (r.length > limit) return null;
        }
        break;
      }
      case 'quant': {
        const b = results.get(cur.body);
        if (cur.max === Infinity) {
          if (b.length === 1 && b[0] === '') { r = ['']; break; }
          return null;
        }
        r = [];
        let pow = [''];
        for (let k = 0; k <= cur.max; k++) {
          if (k >= cur.min) {
            for (let y = 0; y < pow.length; y++) r.push(pow[y]);
            if (r.length > limit) return null;
          }
          if (k === cur.max) break;
          const next = [];
          for (let x = 0; x < pow.length; x++) for (let y = 0; y < b.length; y++) next.push(pow[x] + b[y]);
          if (next.length > limit) return null;
          pow = next;
        }
        break;
      }
      default: return null;
    }
    results.set(cur, r);
  }
  const res = results.get(node);
  if (!res) return null;
  // Deduplicate, preserving order.
  const seen = new Set();
  const out = [];
  for (let k = 0; k < res.length; k++) {
    if (!seen.has(res[k])) { seen.add(res[k]); out.push(res[k]); }
  }
  return out;
}

// --- Thompson NFA + abstract transducer runs -----------------------------
//
// The NFA over-approximates the pattern's language: assertions and
// lookarounds are epsilon moves, a backreference is "any text", and a
// counted quantifier {n,m} with m > 1 is a loop (body+ when n >= 1,
// body* when n = 0). Every analysis built on it must therefore be an
// OVER-approximation analysis ("which abstract states can a match end
// in"), which is the sound direction for guard facts.
function buildNfa(node, flags) {
  const eps = [];        // state -> number[]
  const trans = [];      // state -> Array<{ set, to }>
  const newState = () => { eps.push([]); trans.push([]); return eps.length - 1; };
  // Iterative construction: each work item builds `node` between
  // `from` and `to`.
  const start = newState();
  const accept = newState();
  const work = [{ node, from: start, to: accept }];
  while (work.length > 0) {
    const w = work.pop();
    const cur = w.node;
    switch (cur.type) {
      case 'empty':
      case 'assert':
      case 'look':
        eps[w.from].push(w.to);
        break;
      case 'char':
      case 'class':
        trans[w.from].push({ set: atomSet(cur, flags), to: w.to });
        break;
      case 'backref': {
        const mid = newState();
        eps[w.from].push(mid);
        trans[mid].push({ set: null, to: mid });
        eps[mid].push(w.to);
        break;
      }
      case 'group':
        work.push({ node: cur.body, from: w.from, to: w.to });
        break;
      case 'seq': {
        let prev = w.from;
        for (let k = 0; k < cur.items.length; k++) {
          const next = k === cur.items.length - 1 ? w.to : newState();
          work.push({ node: cur.items[k], from: prev, to: next });
          prev = next;
        }
        break;
      }
      case 'alt':
        for (let k = 0; k < cur.alts.length; k++) {
          work.push({ node: cur.alts[k], from: w.from, to: w.to });
        }
        break;
      case 'quant': {
        if (cur.max === 0) { eps[w.from].push(w.to); break; }
        const a = newState();
        const b = newState();
        eps[w.from].push(a);
        eps[b].push(w.to);
        work.push({ node: cur.body, from: a, to: b });
        if (cur.min === 0) eps[w.from].push(w.to);
        if (cur.max > 1) eps[b].push(a);
        break;
      }
      default:
        eps[w.from].push(w.to);
        break;
    }
  }
  return { start, accept, eps, trans };
}

// Run an abstract character transducer over the NFA.
//
//   step(absState, charSet) -> Iterable<absState>
//
// `charSet` is the set of code points one NFA edge can consume (null =
// unknown / any). Abstract states must be strings (or otherwise usable
// as Set members by value). Returns the Set of abstract states reachable
// at the NFA accept state, starting from each of `initial` at the NFA
// start state. Terminates because the product NFA-state x abstract-state
// space is finite for a finite-state `step`.
function runTransducer(nfa, initial, step) {
  const seen = new Set();
  const out = new Set();
  const work = [];
  const push = (q, s) => {
    const key = q + '\u0000' + s;
    if (seen.has(key)) return;
    seen.add(key);
    work.push([q, s]);
  };
  for (const s of initial) push(nfa.start, s);
  while (work.length > 0) {
    const item = work.pop();
    const q = item[0];
    const s = item[1];
    if (q === nfa.accept) out.add(s);
    const e = nfa.eps[q];
    for (let k = 0; k < e.length; k++) push(e[k], s);
    const t = nfa.trans[q];
    for (let k = 0; k < t.length; k++) {
      const nexts = step(s, t[k].set);
      for (const ns of nexts) push(t[k].to, ns);
    }
  }
  return out;
}

// Sound over-approximation: returns true iff `str` is accepted by the
// assertion-relaxed Thompson NFA `nfa = buildNfa(node, flags)`.
// Because `buildNfa` replaces assertions/lookarounds with epsilon moves,
// backreferences with wildcard loops, and `{n,m}` with loops, returning
// `false` proves no match of `node` in any subject string can equal `str`.
// Runs in O(|str| * |NFA|) worst-case time (zero ReDoS risk).
function nfaMayAccept(nfa, str, flags) {
  if (!nfa || typeof str !== 'string') return true;
  const n = nfa.eps.length;
  const epsClose = (seed) => {
    const vis = new Uint8Array(n);
    const stack = [];
    for (let i = 0; i < seed.length; i++) {
      const q = seed[i];
      if (!vis[q]) { vis[q] = 1; stack.push(q); }
    }
    const out = [];
    while (stack.length > 0) {
      const q = stack.pop();
      out.push(q);
      const e = nfa.eps[q];
      for (let k = 0; k < e.length; k++) {
        const nxt = e[k];
        if (!vis[nxt]) { vis[nxt] = 1; stack.push(nxt); }
      }
    }
    return out;
  };
  const unicode = !!(flags && (flags.u || flags.v));
  let cur = epsClose([nfa.start]);
  if (unicode) {
    for (const ch of str) {
      if (cur.length === 0) return false;
      const cp = ch.codePointAt(0);
      const nextSeed = [];
      for (let i = 0; i < cur.length; i++) {
        const t = nfa.trans[cur[i]];
        for (let k = 0; k < t.length; k++) {
          if (t[k].set === null || csHas(t[k].set, cp)) nextSeed.push(t[k].to);
        }
      }
      cur = epsClose(nextSeed);
    }
  } else {
    for (let pos = 0; pos < str.length; pos++) {
      if (cur.length === 0) return false;
      const cp = str.charCodeAt(pos);
      const nextSeed = [];
      for (let i = 0; i < cur.length; i++) {
        const t = nfa.trans[cur[i]];
        for (let k = 0; k < t.length; k++) {
          if (t[k].set === null || csHas(t[k].set, cp)) nextSeed.push(t[k].to);
        }
      }
      cur = epsClose(nextSeed);
    }
  }
  for (let i = 0; i < cur.length; i++) {
    if (cur[i] === nfa.accept) return true;
  }
  return false;
}

// --- Guard summary -------------------------------------------------------
//
// What does a successful `re.test(s)` / `s.match(re)` / `re.exec(s)` /
// `s.search(re) !== -1` say about the WHOLE subject string?
//
//   wholeString  every top-level alternative is anchored at both ends
//                (and the regex is not multiline), so the subject as a
//                whole is in the pattern's language. `alphabet` is then a
//                superset of the subject's characters.
//   startAnchored every alternative is anchored at the start: the
//                subject has a prefix in the language of `prefixBody`.
//
// A sticky or global regex resumes at `lastIndex`; the caller must only
// use this summary when lastIndex is known to be 0 (see `isStateful`).
function guardSummary(parsed) {
  const alts = topAlternatives(parsed.ast, parsed.flags);
  let whole = alts.length > 0;
  let startAnchored = alts.length > 0;
  for (let k = 0; k < alts.length; k++) {
    if (!alts[k].start) { whole = false; startAnchored = false; }
    if (!alts[k].end) whole = false;
  }
  const bodies = alts.map(a => a.body);
  const body = bodies.length === 1 ? bodies[0] : { type: 'alt', alts: bodies };
  // Anchors that remain inside a body (`^a$|b`, `a^b`) are assertions
  // that can only restrict the language further; the body's alphabet and
  // NFA over-approximate it, which is the sound direction.
  return {
    alternatives: alts,
    wholeString: whole,
    startAnchored,
    body,
    alphabet: whole ? alphabet(body, parsed.flags) : null,
  };
}

function isStateful(flags) {
  return !!(flags && (flags.g || flags.y));
}

// --- Capture groups ------------------------------------------------------

// Collect every capturing group node, indexed by group number.
function captureGroups(ast) {
  const out = [];
  const stack = [ast];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur.type === 'group' && cur.capture) out[cur.index] = cur;
    pushChildren(cur, stack);
  }
  return out;
}

// --- Native-evaluation safety (ReDoS gate) --------------------------------
//
// A backtracking matcher is only run on a program-supplied regex when the
// pattern is structurally free of super-linear blowup sources:
//
//   * no backreferences (NP-hard matching);
//   * every repetition that can iterate more than once (`*`, `+`, `{n,}`,
//     `{n,m}` with m > 1) has a body with NO inner repetition and NO
//     optional part, and its alternatives — if any — start with pairwise
//     disjoint character sets and have fixed length. Such a body is
//     deterministic: one way to match each iteration, so `(a+)+`,
//     `(a|aa)+`, `(.*a){20}`, `(\w+\s?)*`, `(x+x+)+` are all rejected;
//   * lookarounds contain no repetition and no nested lookaround.
//
// What remains is polynomial. A backtracking search explores at most
//
//     branchFactor * n^costDegree
//
// alternatives, where
//   * `branchFactor` multiplies the arity of every alternation and 2 for
//     every optional (`x?`) — the written-out choice points (this is what
//     bounds `a?a?a?…aaa`);
//   * `costDegree` counts the repetitions that can be backtracked INTO
//     (a repetition with something after it that may fail), plus one for
//     an unanchored, non-sticky search (one attempt per start offset). A
//     repetition at the very end of the pattern (`\s+`, `[^a-z]*`) never
//     re-tries and does not count.
// Callers compare `estimatedSteps(profile, subjectLength)` against
// NATIVE_REGEX_STEP_BUDGET.
function executionProfile(parsed) {
  const ast = parsed.ast;
  const flags = parsed.flags;
  let loops = 0;
  let branchFactor = 1;
  // Explicit-stack walk carrying "inside a repeating body" / "inside a
  // lookaround" / "nothing follows this node" context.
  const stack = [{ node: ast, inLoop: false, inLook: false, tail: true }];
  while (stack.length > 0) {
    const w = stack.pop();
    const cur = w.node;
    switch (cur.type) {
      case 'backref':
        return { safe: false, reason: 'backreference' };
      case 'quant': {
        if (w.inLook) return { safe: false, reason: 'repetition inside lookaround' };
        if (w.inLoop) return { safe: false, reason: 'nested repetition' };
        const repeating = cur.max > 1;
        if (repeating) {
          if (!w.tail) loops++;
          if (!isDeterministicLoopBody(cur.body, flags)) {
            return { safe: false, reason: 'ambiguous repetition body' };
          }
        } else if (cur.min === 0 && cur.max === 1) {
          branchFactor *= 2;
        }
        stack.push({ node: cur.body, inLoop: w.inLoop || repeating, inLook: w.inLook, tail: w.tail && !repeating });
        break;
      }
      case 'look':
        if (w.inLook) return { safe: false, reason: 'nested lookaround' };
        if (w.inLoop) return { safe: false, reason: 'lookaround inside repetition' };
        stack.push({ node: cur.body, inLoop: false, inLook: true, tail: false });
        break;
      case 'group':
        stack.push({ node: cur.body, inLoop: w.inLoop, inLook: w.inLook, tail: w.tail });
        break;
      case 'seq':
        for (let k = 0; k < cur.items.length; k++) {
          stack.push({
            node: cur.items[k], inLoop: w.inLoop, inLook: w.inLook,
            tail: w.tail && k === cur.items.length - 1,
          });
        }
        break;
      case 'alt':
        if (!w.inLoop) branchFactor *= cur.alts.length;
        for (let k = 0; k < cur.alts.length; k++) {
          stack.push({ node: cur.alts[k], inLoop: w.inLoop, inLook: w.inLook, tail: w.tail });
        }
        break;
      default:
        break;
    }
  }
  const alts = topAlternatives(ast, flags);
  let anchored = alts.length > 0;
  for (let k = 0; k < alts.length; k++) if (!alts[k].start) anchored = false;
  return {
    safe: true,
    loops,
    branchFactor,
    costDegree: loops + (anchored || flags.y ? 0 : 1),
  };
}

// A repetition body is deterministic when it is a fixed-length sequence
// of characters / known classes, or an alternation of such sequences
// whose first positions are pairwise disjoint (so the first character
// decides the alternative). Unknown character sets are rejected.
function isDeterministicLoopBody(body, flags) {
  let node = body;
  while (node.type === 'group') node = node.body;
  const alts = node.type === 'alt' ? node.alts : [node];
  const firsts = [];
  for (let k = 0; k < alts.length; k++) {
    let a = alts[k];
    while (a.type === 'group') a = a.body;
    const items = a.type === 'seq' ? a.items : [a];
    if (items.length === 0) return false;
    for (let j = 0; j < items.length; j++) {
      let it = items[j];
      while (it.type === 'group') it = it.body;
      if (it.type !== 'char' && it.type !== 'class') return false;
      const s = atomSet(it, flags);
      if (s === null || csIsEmpty(s)) return false;
      if (j === 0) firsts.push(s);
    }
  }
  for (let a = 0; a < firsts.length; a++) {
    for (let b = a + 1; b < firsts.length; b++) {
      if (csIntersects(firsts[a], firsts[b])) return false;
    }
  }
  return true;
}

// Upper bound on backtracking steps for a profile on a subject of
// `length` code units (Infinity when unsafe).
function estimatedSteps(profile, length) {
  if (!profile || !profile.safe) return Infinity;
  return profile.branchFactor * Math.pow(Math.max(length, 1), Math.max(profile.costDegree, 1));
}

// Named bounds (documented in src/bounds.js): a program regex is run
// natively only below NATIVE_REGEX_STEP_BUDGET estimated steps; a finite
// regex language is expanded into at most REGEX_FINITE_LANGUAGE_LIMIT
// strings. Exceeding either falls back to the conservative result and
// the caller raises an assumption naming the constant.
const { NATIVE_REGEX_STEP_BUDGET, REGEX_VM_STEP_BUDGET, REGEX_FINITE_LANGUAGE_LIMIT } = require('./bounds.js');

// --- Pattern/flags extraction from abstract regex values ------------------

// A concrete regex value is either a host RegExp (regex literal lexed by
// src/lex.js), or `{ pattern, flags }` (folded `new RegExp(...)`),
// optionally wrapping a host object under `.value`.
function regexSourceOf(v) {
  if (!v || typeof v !== 'object') return null;
  if (v instanceof RegExp) return { pattern: v.source, flags: v.flags, host: v };
  if (typeof v.pattern === 'string') {
    return {
      pattern: v.pattern,
      flags: typeof v.flags === 'string' ? v.flags : '',
      host: v.value instanceof RegExp ? v.value : null,
    };
  }
  if (v.value instanceof RegExp) return { pattern: v.value.source, flags: v.value.flags, host: v.value };
  return null;
}

// Parse the regex denoted by a concrete regex value object, memoised on
// the (immutable) value object itself. Returns the `parseRegex` result
// (possibly `{ ok: false }`), or null when `v` is not a regex value.
const _parseMemo = new WeakMap();
function parseValue(v) {
  const srcInfo = regexSourceOf(v);
  if (!srcInfo) return null;
  let r = _parseMemo.get(v);
  if (!r) {
    r = parseRegex(srcInfo.pattern, srcInfo.flags);
    r.source = srcInfo;
    _parseMemo.set(v, r);
  }
  return r;
}

// --- Prefix-aware RegExp analysis over `strPattern` ----------------------
//
// Sound static analysis of `re.test(P + u)` and `re.exec(P + u)` /
// `(P + u).match(re)` where `P` is a known concrete prefix (`strPattern.prefix`)
// and `u` is an arbitrary unknown suffix.

// True when `ast` contains no end-anchor (`$`), word-boundary (`\b`/`\B`),
// or lookaround assertion — i.e., appending characters after a match strictly
// inside `P` can never invalidate that match.
function isSuffixInsensitive(ast) {
  const stack = [ast];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.type === 'look') return false;
    if (cur.type === 'assert' && (cur.kind === 'end' || cur.kind === 'word' || cur.kind === 'notWord')) {
      return false;
    }
    pushChildren(cur, stack);
  }
  return true;
}

// True when `parsed` (start-anchored, non-multiline, stateless) is PROVEN
// never to match any string starting with `prefix`. Uses the over-approximating
// Thompson NFA (`buildNfa`): if the NFA state set becomes empty without ever
// accepting while consuming `prefix`, no suffix can ever produce a match.
function prefixTestRefuted(parsed, prefix) {
  if (!parsed || !parsed.ok || !prefix || parsed.flags.m || isStateful(parsed.flags)) return false;
  const gs = guardSummary(parsed);
  if (!gs || !gs.startAnchored || !gs.body) return false;
  const nfa = buildNfa(gs.body, parsed.flags);
  const epsClose = (seeds) => {
    const set = new Set();
    const q = [];
    for (let i = 0; i < seeds.length; i++) {
      if (!set.has(seeds[i])) { set.add(seeds[i]); q.push(seeds[i]); }
    }
    while (q.length > 0) {
      const s = q.pop();
      const es = nfa.eps[s];
      for (let i = 0; i < es.length; i++) {
        if (!set.has(es[i])) { set.add(es[i]); q.push(es[i]); }
      }
    }
    return set;
  };
  let cur = epsClose([nfa.start]);
  if (cur.has(nfa.accept)) return false;
  const unicode = !!(parsed.flags.u || parsed.flags.v);
  let pos = 0;
  while (pos < prefix.length && cur.size > 0) {
    const cp = unicode ? prefix.codePointAt(pos) : prefix.charCodeAt(pos);
    pos += (unicode && cp > 0xffff) ? 2 : 1;
    const nextSeeds = [];
    for (const s of cur) {
      const trs = nfa.trans[s];
      for (let i = 0; i < trs.length; i++) {
        const t = trs[i];
        if (t.set === null || csHas(t.set, cp)) nextSeeds.push(t.to);
      }
    }
    cur = epsClose(nextSeeds);
    if (cur.has(nfa.accept)) return false;
  }
  return cur.size === 0;
}

// Sound regular-language intersection emptiness check: given a parsed regex and
// a sequence of concatenation pieces `P_0 ... P_{k-1}` where each piece is
// either `{ kind: 'lit', value: string }` or `{ kind: 'sym', excluded: Set<number> }`
// (meaning `(Sigma \ excluded)*`), returns `true` ONLY when `L(re) ∩ L(P_0 ... P_{k-1}) = ∅`
// — proving `re.test(s)` is mathematically guaranteed `false` for every runtime
// string `s` matching the piece pattern.
//
// `buildNfa` strictly over-approximates lookarounds, backreferences, interior
// assertions, and bounded quantifiers, so if the NFA simulation never reaches
// `accept`, no real match can exist. Runs in O(|pieces| * (|V| + |E|)).
function concatPiecesTestRefuted(parsed, pieces) {
  if (!parsed || !parsed.ok || !Array.isArray(pieces) || pieces.length === 0) return false;
  if (parsed.flags.y) return false;
  const sp = splitAnchors(parsed.ast, parsed.flags);
  if (!sp || !sp.body) return false;
  const startAnc = !parsed.flags.m && !!sp.start;
  const endAnc = !parsed.flags.m && !!sp.end;
  const unicode = !!(parsed.flags.u || parsed.flags.v);
  const nfa = buildNfa(sp.body, parsed.flags);
  const epsClose = (seeds) => {
    const set = new Set();
    const q = [];
    for (let i = 0; i < seeds.length; i++) {
      if (!set.has(seeds[i])) { set.add(seeds[i]); q.push(seeds[i]); }
    }
    while (q.length > 0) {
      const s = q.pop();
      const es = nfa.eps[s];
      for (let i = 0; i < es.length; i++) {
        if (!set.has(es[i])) { set.add(es[i]); q.push(es[i]); }
      }
    }
    return set;
  };
  const startClosure = epsClose([nfa.start]);
  const csHasCharOutside = (set, excl) => {
    if (set === null) return true;
    if (!excl || excl.size === 0) return set.length > 0;
    for (let i = 0; i < set.length; i++) {
      const lo = set[i][0];
      const hi = set[i][1];
      if (hi - lo + 1 > excl.size) return true;
      for (let cp = lo; cp <= hi; cp++) {
        if (!excl.has(cp)) return true;
      }
    }
    return false;
  };
  let cur = new Set(startClosure);
  if (!endAnc && cur.has(nfa.accept)) return false;
  for (let pi = 0; pi < pieces.length; pi++) {
    const piece = pieces[pi];
    if (piece.kind === 'lit') {
      const str = piece.value;
      let pos = 0;
      while (pos < str.length) {
        if (!startAnc) {
          for (const sc of startClosure) cur.add(sc);
        }
        const cp = unicode ? str.codePointAt(pos) : str.charCodeAt(pos);
        pos += (unicode && cp > 0xffff) ? 2 : 1;
        const nextSeeds = [];
        for (const s of cur) {
          const trs = nfa.trans[s];
          for (let i = 0; i < trs.length; i++) {
            const t = trs[i];
            if (t.set === null || csHas(t.set, cp)) nextSeeds.push(t.to);
          }
        }
        cur = epsClose(nextSeeds);
        if (!endAnc && cur.has(nfa.accept)) return false;
        if (startAnc && cur.size === 0) return true;
      }
    } else {
      const excl = piece.excluded;
      if (!startAnc) {
        for (const sc of startClosure) cur.add(sc);
      }
      const q = Array.from(cur);
      while (q.length > 0) {
        const s = q.pop();
        const es = nfa.eps[s];
        for (let i = 0; i < es.length; i++) {
          if (!cur.has(es[i])) { cur.add(es[i]); q.push(es[i]); }
        }
        const trs = nfa.trans[s];
        for (let i = 0; i < trs.length; i++) {
          const t = trs[i];
          if (!cur.has(t.to) && csHasCharOutside(t.set, excl)) {
            cur.add(t.to);
            q.push(t.to);
          }
        }
      }
      if (!endAnc && cur.has(nfa.accept)) return false;
    }
  }
  if (!startAnc) {
    for (const sc of startClosure) cur.add(sc);
  }
  return !cur.has(nfa.accept);
}

// Sound prefix-locked capture-group analysis for non-global, non-sticky,
// non-multiline, lookaround/backref/suffix-assert-free RegExps evaluated on
// any string `P + u` starting with concrete `prefix`.
//
// Returns `null` when the match cannot be proven to succeed at index 0 with
// deterministic prefix-locked capture groups, or:
//   {
//     matched: true,
//     groupCount: number,
//     groups: Array<{ kind: 'exact', value: string } |
//                   { kind: 'undefined' } |
//                   { kind: 'prefix', prefix: string } |
//                   { kind: 'opaqueString' } |
//                   { kind: 'maybeString' }>,
//     namedGroups: Array<{ name: string, index: number }>,
//   }
function analyzePrefixLockedExec(parsed, prefix) {
  if (!parsed || !parsed.ok || !prefix) return null;
  const flags = parsed.flags;
  if (flags.g || flags.y || flags.m) return null;
  if (!isSuffixInsensitive(parsed.ast)) return null;
  if (containsKind(parsed.ast, new Set(['look', 'backref']))) return null;
  const sp = splitAnchors(parsed.ast, flags);
  if (sp.end || containsAnchor(sp.body)) return null;
  const unicode = !!(flags.u || flags.v);

  // Check if a sub-AST is guaranteed to succeed on ANY string (empty match
  // always allowed, e.g. `x?`, `x*`, `(?:x?y*)`).
  const alwaysSucceeds = (node) => {
    if (!node || node.type === 'empty') return true;
    if (node.type === 'quant') return node.min === 0 || alwaysSucceeds(node.body);
    if (node.type === 'group') return alwaysSucceeds(node.body);
    if (node.type === 'seq') return node.items.every(alwaysSucceeds);
    if (node.type === 'alt') return node.alts.some(alwaysSucceeds);
    return false;
  };

  // Over-approximate the set of first code points a node can match; returns
  // `{ set, nullable }` where `set === null` means any character.
  const firstSetOf = (node) => {
    if (!node || node.type === 'empty') return { set: [], nullable: true };
    if (node.type === 'char' || node.type === 'class') {
      const s = atomSet(node, flags);
      return { set: s, nullable: false };
    }
    if (node.type === 'group') return firstSetOf(node.body);
    if (node.type === 'quant') {
      if (node.max === 0) return { set: [], nullable: true };
      const inner = firstSetOf(node.body);
      return { set: inner.set, nullable: node.min === 0 || inner.nullable };
    }
    if (node.type === 'seq') {
      let acc = [];
      let allNull = true;
      for (let i = 0; i < node.items.length; i++) {
        const fs = firstSetOf(node.items[i]);
        if (acc !== null) acc = fs.set === null ? null : csUnion(acc, fs.set);
        if (!fs.nullable) { allNull = false; break; }
      }
      return { set: acc, nullable: allNull };
    }
    if (node.type === 'alt') {
      let acc = [];
      let anyNull = false;
      for (let i = 0; i < node.alts.length; i++) {
        const fs = firstSetOf(node.alts[i]);
        if (acc !== null) acc = fs.set === null ? null : csUnion(acc, fs.set);
        if (fs.nullable) anyNull = true;
      }
      return { set: acc, nullable: anyNull };
    }
    return { set: null, nullable: true };
  };

  const firstSetOfSeqTail = (items, fromIdx) => {
    let acc = [];
    let allNull = true;
    for (let i = fromIdx; i < items.length; i++) {
      const fs = firstSetOf(items[i]);
      if (acc !== null) acc = fs.set === null ? null : csUnion(acc, fs.set);
      if (!fs.nullable) { allNull = false; break; }
    }
    return { set: acc, nullable: allNull };
  };

  const collectGroupIndices = (node, out) => {
    const st = [node];
    while (st.length > 0) {
      const cur = st.pop();
      if (!cur) continue;
      if (cur.type === 'group' && cur.capture) out.push(cur.index);
      pushChildren(cur, st);
    }
  };

  const capNodes = captureGroups(parsed.ast);
  let groupCount = 0;
  const namedGroups = [];
  for (let gi = 1; gi < capNodes.length; gi++) {
    if (capNodes[gi]) {
      groupCount = gi;
      if (capNodes[gi].name) namedGroups.push({ name: capNodes[gi].name, index: gi });
    }
  }

  const L = prefix.length;
  const stepChar = (pos) => {
    const cp = unicode ? prefix.codePointAt(pos) : prefix.charCodeAt(pos);
    return { cp, nextPos: pos + (unicode && cp > 0xffff ? 2 : 1) };
  };

  // Match a sequence `items` starting at `pos`, where `tailOk` indicates whether
  // everything following `items` in the enclosing sequence is guaranteed to succeed
  // on any suffix without backtracking, and `afterFirst` is the first-char set of
  // what immediately follows `items`.
  // Returns:
  //   { status: 'exact', pos, captures }     — matched strictly/completely inside prefix
  //   { status: 'open', captures }           — matched through end of prefix (`L`) with
  //                                            guaranteed-succeeding suffix
  //   { status: 'fail' }                     — proven definite mismatch strictly before `L`
  //   { status: 'unknown' }                  — cannot decide without knowing suffix `u`
  const matchSeq = (items, startPos, outerTailOk, outerAfterFirst) => {
    const n = items.length;
    const sufOk = new Array(n + 1);
    sufOk[n] = outerTailOk;
    for (let i = n - 1; i >= 0; i--) {
      sufOk[i] = alwaysSucceeds(items[i]) && sufOk[i + 1];
    }
    let pos = startPos;
    const captures = new Map();

    const markTailGroupsAfter = (fromIdx) => {
      for (let j = fromIdx; j < n; j++) {
        const idxs = [];
        collectGroupIndices(items[j], idxs);
        for (let k = 0; k < idxs.length; k++) {
          if (!captures.has(idxs[k])) captures.set(idxs[k], { kind: 'maybeString' });
        }
      }
    };

    for (let i = 0; i < n; i++) {
      const item = items[i];
      const nextTailOk = sufOk[i + 1];
      const tailFs = firstSetOfSeqTail(items, i + 1);
      let nextFirst;
      if (tailFs.nullable) {
        if (tailFs.set === null || outerAfterFirst.set === null) nextFirst = { set: null, nullable: outerAfterFirst.nullable };
        else nextFirst = { set: csUnion(tailFs.set, outerAfterFirst.set), nullable: outerAfterFirst.nullable };
      } else {
        nextFirst = tailFs;
      }

      const r = matchItem(item, pos, nextTailOk, nextFirst);
      if (r.status === 'fail') return { status: 'fail' };
      if (r.status === 'unknown') return { status: 'unknown' };
      for (const [gi, gv] of r.captures) captures.set(gi, gv);
      if (r.status === 'open') {
        if (!nextTailOk) return { status: 'unknown' };
        markTailGroupsAfter(i + 1);
        return { status: 'open', captures };
      }
      pos = r.pos;
    }
    return { status: 'exact', pos, captures };
  };

  const matchItem = (item, pos, nextTailOk, nextFirst) => {
    if (!item || item.type === 'empty') {
      return { status: 'exact', pos, captures: new Map() };
    }
    if (item.type === 'char' || item.type === 'class') {
      const cs = atomSet(item, flags);
      if (cs === null) return { status: 'unknown' };
      if (pos >= L) return { status: 'unknown' };
      const { cp, nextPos } = stepChar(pos);
      if (csHas(cs, cp)) return { status: 'exact', pos: nextPos, captures: new Map() };
      return { status: 'fail' };
    }
    if (item.type === 'group') {
      const subItems = item.body.type === 'seq' ? item.body.items : [item.body];
      const r = matchSeq(subItems, pos, nextTailOk, nextFirst);
      if (r.status === 'fail' || r.status === 'unknown') return r;
      if (item.capture) {
        if (r.status === 'exact') {
          r.captures.set(item.index, { kind: 'exact', value: prefix.slice(pos, r.pos) });
        } else {
          r.captures.set(item.index, { kind: 'prefix', prefix: prefix.slice(pos, L) });
        }
      }
      return r;
    }
    if (item.type === 'seq') {
      return matchSeq(item.items, pos, nextTailOk, nextFirst);
    }
    if (item.type === 'quant' && !item.lazy) {
      if (item.max === 0) return { status: 'exact', pos, captures: new Map() };
      // Greedy single-atom repetition (`*`, `+`, `{n,m}`, `{n,}`).
      if (item.body.type === 'char' || item.body.type === 'class') {
        const bodyCs = atomSet(item.body, flags);
        if (bodyCs === null) return { status: 'unknown' };
        let cur = pos;
        let count = 0;
        while (cur < L && count < item.max) {
          const { cp, nextPos } = stepChar(cur);
          if (!csHas(bodyCs, cp)) break;
          cur = nextPos;
          count++;
        }
        if (cur < L || count === item.max) {
          // Stopped strictly inside `prefix` (or hit fixed max repetitions).
          if (count < item.min) return { status: 'fail' };
          const canBacktrack = count > item.min && !nextTailOk &&
            (nextFirst.set === null || csIntersects(bodyCs, nextFirst.set));
          if (canBacktrack) return { status: 'unknown' };
          return { status: 'exact', pos: cur, captures: new Map() };
        }
        // Reached end of `prefix` (`cur === L`) with `count < item.max`.
        if (count >= item.min && nextTailOk) {
          return { status: 'open', captures: new Map() };
        }
        return { status: 'unknown' };
      }
      // Greedy optional (`item.body?`, e.g. `([\w+.-]{2,}:)?`, `([^/@]+@)?`, `(\?[^#]*)?`, `(.*)?`).
      if (item.min === 0 && item.max === 1) {
        const subItems = item.body.type === 'seq' ? item.body.items : [item.body];
        const bodyRes = matchSeq(subItems, pos, nextTailOk, nextFirst);
        if (bodyRes.status === 'fail') {
          // Proven definite mismatch inside `prefix`: greedy `?` takes 0 repetitions.
          const caps = new Map();
          const idxs = [];
          collectGroupIndices(item.body, idxs);
          for (let k = 0; k < idxs.length; k++) caps.set(idxs[k], { kind: 'undefined' });
          return { status: 'exact', pos, captures: caps };
        }
        if (bodyRes.status === 'exact') {
          // Only commit the optional match when either everything after it always
          // succeeds OR the immediately following match cannot fail by skipping it.
          // If the caller's remaining sequence later fails, `matchSeq` returns
          // 'fail' / 'unknown' — wait: if taking the optional causes a later
          // required item to fail when skipping the optional would have succeeded,
          // returning 'fail' would falsely claim mismatch. So require either
          // `nextTailOk` OR the body's first-set is disjoint from `nextFirst`.
          const bodyFs = firstSetOf(item.body);
          const disjointFromNext = !bodyFs.nullable && bodyFs.set !== null && nextFirst.set !== null &&
            !csIntersects(bodyFs.set, nextFirst.set);
          if (nextTailOk || disjointFromNext) {
            return bodyRes;
          }
          return { status: 'unknown' };
        }
        if (bodyRes.status === 'open') {
          if (nextTailOk) return bodyRes;
          return { status: 'unknown' };
        }
        return { status: 'unknown' };
      }
    }
    return { status: 'unknown' };
  };

  const topItems = sp.body.type === 'seq' ? sp.body.items : [sp.body];
  const res = matchSeq(topItems, 0, true, { set: [], nullable: true });
  if (res.status !== 'exact' && res.status !== 'open') return null;

  const groups = new Array(groupCount + 1);
  groups[0] = res.status === 'exact'
    ? { kind: 'exact', value: prefix.slice(0, res.pos) }
    : { kind: 'prefix', prefix };
  for (let gi = 1; gi <= groupCount; gi++) {
    groups[gi] = res.captures.has(gi) ? res.captures.get(gi) : { kind: 'undefined' };
  }
  return { matched: true, groupCount, groups, namedGroups };
}

// True iff `node` contains a character class originating from a range (`a-z`),
// shorthand escape (`\d`/`\w`/`\s`/`.`), or negated class. Used structurally
// so small explicit literal classes (`[<>&"']`) stay compact `str.contains`
// disjunctions while range classes (`[a-z]`, `\d`, `\w`) lower directly to
// SMT-LIB 2.6 `(str.in_re ...)` without exploding into dozens of `str.prefixof`s.
function hasRangeClass(node) {
  if (!node) return false;
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.type === 'class' && (cur.hasRange || cur.negated)) return true;
    pushChildren(cur, stack);
  }
  return false;
}

// Compile a pure regular ECMAScript regex (no `/g`, `/y`, `/m`, lookarounds,
// backreferences, or interior assertions) into an SMT-LIB 2.6 regular-expression
// AST (`re.++`, `re.union`, `re.range`, `re.diff`, `str.to_re`, `re.*`, `re.+`,
// `re.opt`, `(_ re.loop m n)`, `re.all`, `re.allchar`, `re.none`).
// Fails closed (returns null) for any construct outside the exact sound fragment.
function regexToSmtReAst(parsed) {
  if (!parsed || !parsed.ok || !parsed.ast || !parsed.flags) return null;
  const fl = parsed.flags;
  if (fl.g || fl.y || fl.m) return null;

  const RE_ALL = Object.freeze({ sym: 're.all' });
  const RE_ALLCHAR = Object.freeze({ sym: 're.allchar' });
  const RE_NONE = Object.freeze({ sym: 're.none' });
  const RE_EMPTY = Object.freeze({ op: 'str.to_re', args: Object.freeze([Object.freeze({ lit: '' })]) });

  const isSafeBmpRange = (lo, hi) =>
    lo >= 0 && hi <= 0xFFFF && (hi < 0xD800 || lo > 0xDFFF);

  const positiveRangesToRe = (ranges) => {
    if (ranges.length === 0) return RE_NONE;
    const pieces = [];
    for (let i = 0; i < ranges.length; i++) {
      const lo = ranges[i][0];
      const hi = ranges[i][1];
      if (!isSafeBmpRange(lo, hi)) return null;
      if (lo === hi) {
        pieces.push({ op: 'str.to_re', args: [{ lit: String.fromCharCode(lo) }] });
      } else {
        pieces.push({ op: 're.range', args: [{ lit: String.fromCharCode(lo) }, { lit: String.fromCharCode(hi) }] });
      }
    }
    return pieces.length === 1 ? pieces[0] : { op: 're.union', args: pieces };
  };

  const charSetToRe = (set) => {
    if (set === null) return null;
    if (set.length === 0) return RE_NONE;
    if (set.length === 1 && set[0][0] === 0 && set[0][1] === MAX_CP) {
      if (fl.u || fl.v) return null;
      return RE_ALLCHAR;
    }
    if (set[set.length - 1][1] === MAX_CP) {
      if (fl.u || fl.v) return null;
      const excl = csNegate(set);
      const exclRe = positiveRangesToRe(excl);
      if (!exclRe) return null;
      return { op: 're.diff', args: [RE_ALLCHAR, exclRe] };
    }
    return positiveRangesToRe(set);
  };

  const compileBody = (root) => {
    const results = new Map();
    const stack = [{ node: root, visited: false }];
    while (stack.length > 0) {
      const top = stack[stack.length - 1];
      const cur = top.node;
      if (!top.visited) {
        top.visited = true;
        if (cur.type === 'assert' || cur.type === 'look' || cur.type === 'backref') return null;
        const kids = [];
        pushChildren(cur, kids);
        for (let k = 0; k < kids.length; k++) stack.push({ node: kids[k], visited: false });
        continue;
      }
      stack.pop();
      let re = null;
      switch (cur.type) {
        case 'empty':
          re = RE_EMPTY;
          break;
        case 'char':
        case 'class': {
          const set = atomSet(cur, fl);
          re = charSetToRe(set);
          break;
        }
        case 'group':
          re = results.get(cur.body);
          break;
        case 'seq': {
          const items = [];
          for (let k = 0; k < cur.items.length; k++) {
            const sub = results.get(cur.items[k]);
            if (!sub) return null;
            if (sub === RE_NONE) { items.length = 0; items.push(RE_NONE); break; }
            if (sub === RE_EMPTY) continue;
            // Coalesce adjacent concrete `str.to_re` literals.
            const prev = items.length > 0 ? items[items.length - 1] : null;
            if (prev && prev.op === 'str.to_re' && sub.op === 'str.to_re' &&
                prev.args[0] && prev.args[0].lit !== undefined &&
                sub.args[0] && sub.args[0].lit !== undefined) {
              items[items.length - 1] = { op: 'str.to_re', args: [{ lit: prev.args[0].lit + sub.args[0].lit }] };
            } else {
              items.push(sub);
            }
          }
          re = items.length === 0 ? RE_EMPTY : (items.length === 1 ? items[0] : { op: 're.++', args: items });
          break;
        }
        case 'alt': {
          const alts = [];
          for (let k = 0; k < cur.alts.length; k++) {
            const sub = results.get(cur.alts[k]);
            if (!sub) return null;
            if (sub === RE_NONE) continue;
            alts.push(sub);
          }
          re = alts.length === 0 ? RE_NONE : (alts.length === 1 ? alts[0] : { op: 're.union', args: alts });
          break;
        }
        case 'quant': {
          const body = results.get(cur.body);
          if (!body) return null;
          if (cur.min === 0 && cur.max === 0) re = RE_EMPTY;
          else if (cur.min === 1 && cur.max === 1) re = body;
          else if (cur.min === 0 && cur.max === 1) re = { op: 're.opt', args: [body] };
          else if (cur.min === 0 && cur.max === Infinity) re = { op: 're.*', args: [body] };
          else if (cur.min === 1 && cur.max === Infinity) re = { op: 're.+', args: [body] };
          else if (cur.max === Infinity) {
            re = {
              op: 're.++',
              args: [
                { op: '(_ re.loop ' + cur.min + ' ' + cur.min + ')', args: [body] },
                { op: 're.*', args: [body] },
              ],
            };
          } else {
            re = { op: '(_ re.loop ' + cur.min + ' ' + cur.max + ')', args: [body] };
          }
          break;
        }
        default:
          return null;
      }
      if (!re) return null;
      results.set(cur, re);
    }
    return results.get(root) || null;
  };

  const alts = topAlternatives(parsed.ast, fl);
  if (!alts || alts.length === 0) return null;
  const altRes = [];
  for (let i = 0; i < alts.length; i++) {
    const alt = alts[i];
    if ((!alt.start || !alt.end) && (fl.u || fl.v)) return null;
    const bodyRe = compileBody(alt.body);
    if (!bodyRe) return null;
    const parts = [];
    if (!alt.start) parts.push(RE_ALL);
    if (bodyRe !== RE_EMPTY || parts.length === 0) parts.push(bodyRe);
    if (!alt.end) parts.push(RE_ALL);
    if (parts.length === 1) altRes.push(parts[0]);
    else altRes.push({ op: 're.++', args: parts });
  }
  return altRes.length === 1 ? altRes[0] : { op: 're.union', args: altRes };
}

// --- Step-bounded ECMA-262 §22.2.2 backtracking VM -------------------------
//
// Evaluates concrete subjects against parsed patterns that the structural
// ReDoS gate cannot run on V8's unbounded engine (e.g. backreferences such as
// quote-matching `(["'])...\1` or lookaheads inside repetitions). Every VM
// instruction increments a shared step counter bounded by `stepBudget`, so
// adversarial patterns abort in O(stepBudget) and fail closed.
//
// Strictly iterative (explicit compiler stack and explicit VM frame/backtrack
// stacks), catch-free, zero recursion.

const VM_OP = Object.freeze({
  CLASS: 1,
  ASSERT: 2,
  BACKREF: 3,
  SAVE: 4,
  CLEAR_CAPS: 5,
  SPLIT: 6,
  JMP: 7,
  ZERO_MARK: 8,
  ZERO_CHECK: 9,
  LOOK: 10,
  MATCH: 11,
});

function canonicalizeNonUnicode(ch) {
  if (ch >= 0x61 && ch <= 0x7A) return ch - 32;
  if (ch < 0x80) return ch;
  const u = String.fromCharCode(ch).toUpperCase();
  if (u.length !== 1) return ch;
  const cu = u.charCodeAt(0);
  return cu < 0x80 ? ch : cu;
}

function isLineTermCodeUnit(c) {
  return c === 0x0A || c === 0x0D || c === 0x2028 || c === 0x2029;
}

function isAsciiWordCodeUnit(c) {
  return (c >= 0x30 && c <= 0x39) || (c >= 0x41 && c <= 0x5A) ||
    (c >= 0x61 && c <= 0x7A) || c === 0x5F;
}

// Precompute [minCap, maxCap] capture group range inside every AST node
// iteratively (post-order).
function computeCaptureBounds(root) {
  const bounds = new WeakMap();
  const stack = [{ node: root, visited: false }];
  while (stack.length > 0) {
    const item = stack.pop();
    const node = item.node;
    if (!node) continue;
    if (!item.visited) {
      stack.push({ node, visited: true });
      pushChildren(node, {
        push(child) { stack.push({ node: child, visited: false }); },
      });
      continue;
    }
    let lo = Infinity;
    let hi = -1;
    const mergeChild = (c) => {
      const cb = c ? bounds.get(c) : null;
      if (!cb) return;
      if (cb.lo < lo) lo = cb.lo;
      if (cb.hi > hi) hi = cb.hi;
    };
    if (node.type === 'group') {
      if (node.capture && node.index > 0) {
        if (node.index < lo) lo = node.index;
        if (node.index > hi) hi = node.index;
      }
      mergeChild(node.body);
    } else if (node.type === 'seq') {
      for (let i = 0; i < node.items.length; i++) mergeChild(node.items[i]);
    } else if (node.type === 'alt') {
      for (let i = 0; i < node.alts.length; i++) mergeChild(node.alts[i]);
    } else if (node.type === 'quant' || node.type === 'look') {
      mergeChild(node.body);
    }
    bounds.set(node, { lo, hi });
  }
  return bounds;
}

function compileVmProgram(rootNode, flags, capBounds) {
  const rootProg = { code: [], numMarks: 0 };
  const compileQueue = [{ prog: rootProg, node: rootNode }];
  let failed = false;

  while (compileQueue.length > 0 && !failed) {
    const job = compileQueue.pop();
    const code = job.prog.code;
    let numMarks = 0;
    const tasks = [{ kind: 'node', node: job.node }];

    while (tasks.length > 0 && !failed) {
      const task = tasks.pop();
      if (task.kind === 'emit') {
        code.push(task.instr);
        continue;
      }
      if (task.kind === 'alt_chain') {
        const { alts, idx, endJmps } = task;
        if (idx === alts.length - 1) {
          tasks.push({ kind: 'node', node: alts[idx] });
        } else {
          const splitIdx = code.length;
          code.push({ op: VM_OP.SPLIT, pc1: code.length + 1, pc2: -1 });
          tasks.push({ kind: 'alt_chain', alts, idx: idx + 1, endJmps });
          tasks.push({ kind: 'alt_next', splitIdx, endJmps });
          tasks.push({ kind: 'node', node: alts[idx] });
        }
        continue;
      }
      if (task.kind === 'alt_next') {
        const jmpIdx = code.length;
        code.push({ op: VM_OP.JMP, target: -1 });
        task.endJmps.push(jmpIdx);
        code[task.splitIdx].pc2 = code.length;
        continue;
      }
      if (task.kind === 'alt_end') {
        for (let i = 0; i < task.endJmps.length; i++) {
          code[task.endJmps[i]].target = code.length;
        }
        continue;
      }
      if (task.kind === 'quant_opt_head') {
        const splitIdx = code.length;
        if (task.lazy) {
          code.push({ op: VM_OP.SPLIT, pc1: -1, pc2: code.length + 1 });
          task.exitSplits.push({ idx: splitIdx, field: 'pc1' });
        } else {
          code.push({ op: VM_OP.SPLIT, pc1: code.length + 1, pc2: -1 });
          task.exitSplits.push({ idx: splitIdx, field: 'pc2' });
        }
        continue;
      }
      if (task.kind === 'quant_opt_end') {
        for (let i = 0; i < task.exitSplits.length; i++) {
          const s = task.exitSplits[i];
          code[s.idx][s.field] = code.length;
        }
        continue;
      }
      if (task.kind === 'quant_inf_head') {
        const loopTop = code.length;
        const splitIdx = code.length;
        if (task.lazy) {
          code.push({ op: VM_OP.SPLIT, pc1: -1, pc2: code.length + 1 });
          task.patchExit.idx = splitIdx;
          task.patchExit.field = 'pc1';
        } else {
          code.push({ op: VM_OP.SPLIT, pc1: code.length + 1, pc2: -1 });
          task.patchExit.idx = splitIdx;
          task.patchExit.field = 'pc2';
        }
        task.backJmp.target = loopTop;
        continue;
      }
      if (task.kind === 'quant_inf_end') {
        code.push({ op: VM_OP.JMP, target: task.backJmp.target });
        code[task.patchExit.idx][task.patchExit.field] = code.length;
        continue;
      }

      const node = task.node;
      if (!node || node.type === 'empty') continue;

      if (node.type === 'char' || node.type === 'class') {
        const set = atomSet(node, flags);
        if (set === null) { failed = true; break; }
        code.push({ op: VM_OP.CLASS, set });
        continue;
      }
      if (node.type === 'assert') {
        code.push({ op: VM_OP.ASSERT, kind: node.kind });
        continue;
      }
      if (node.type === 'backref') {
        if (!Number.isInteger(node.index) || node.index < 1) { failed = true; break; }
        code.push({ op: VM_OP.BACKREF, index: node.index });
        continue;
      }
      if (node.type === 'seq') {
        for (let i = node.items.length - 1; i >= 0; i--) {
          tasks.push({ kind: 'node', node: node.items[i] });
        }
        continue;
      }
      if (node.type === 'group') {
        if (node.capture && node.index > 0) {
          tasks.push({ kind: 'emit', instr: { op: VM_OP.SAVE, slot: node.index * 2 + 1 } });
          tasks.push({ kind: 'node', node: node.body });
          code.push({ op: VM_OP.SAVE, slot: node.index * 2 });
        } else {
          tasks.push({ kind: 'node', node: node.body });
        }
        continue;
      }
      if (node.type === 'alt') {
        const alts = node.alts;
        if (alts.length === 0) continue;
        if (alts.length === 1) { tasks.push({ kind: 'node', node: alts[0] }); continue; }
        const endJmps = [];
        tasks.push({ kind: 'alt_end', endJmps });
        tasks.push({ kind: 'alt_chain', alts, idx: 0, endJmps });
        continue;
      }
      if (node.type === 'look') {
        if (!node.ahead) { failed = true; break; }
        const subProg = { code: [], numMarks: 0 };
        compileQueue.push({ prog: subProg, node: node.body });
        code.push({ op: VM_OP.LOOK, negate: !!node.negate, subProg });
        continue;
      }
      if (node.type === 'quant') {
        const min = node.min;
        const max = node.max;
        if (min > 64 || (max !== Infinity && (max - min) > 64)) { failed = true; break; }
        const cb = capBounds.get(node.body);
        const hasCaps = !!(cb && cb.lo <= cb.hi);
        const clearInstr = hasCaps ? { op: VM_OP.CLEAR_CAPS, lo: cb.lo, hi: cb.hi } : null;
        if (max === Infinity) {
          const markSlot = numMarks++;
          const patchExit = { idx: -1, field: 'pc2' };
          const backJmp = { target: -1 };
          tasks.push({ kind: 'quant_inf_end', patchExit, backJmp });
          tasks.push({ kind: 'emit', instr: { op: VM_OP.ZERO_CHECK, slot: markSlot } });
          tasks.push({ kind: 'node', node: node.body });
          if (clearInstr) tasks.push({ kind: 'emit', instr: clearInstr });
          tasks.push({ kind: 'emit', instr: { op: VM_OP.ZERO_MARK, slot: markSlot } });
          tasks.push({ kind: 'quant_inf_head', lazy: !!node.lazy, patchExit, backJmp });
        } else if (max > min) {
          const optCount = max - min;
          const markSlot = numMarks++;
          const exitSplits = [];
          tasks.push({ kind: 'quant_opt_end', exitSplits });
          for (let oi = optCount - 1; oi >= 0; oi--) {
            tasks.push({ kind: 'emit', instr: { op: VM_OP.ZERO_CHECK, slot: markSlot } });
            tasks.push({ kind: 'node', node: node.body });
            if (clearInstr) tasks.push({ kind: 'emit', instr: clearInstr });
            tasks.push({ kind: 'emit', instr: { op: VM_OP.ZERO_MARK, slot: markSlot } });
            tasks.push({ kind: 'quant_opt_head', lazy: !!node.lazy, exitSplits });
          }
        }
        for (let ri = min - 1; ri >= 0; ri--) {
          tasks.push({ kind: 'node', node: node.body });
          if (clearInstr) tasks.push({ kind: 'emit', instr: clearInstr });
        }
        continue;
      }
      failed = true;
    }

    if (failed) return null;
    code.push({ op: VM_OP.MATCH });
    job.prog.numMarks = numMarks;
  }

  if (failed) return null;
  return rootProg;
}

function compileBoundedVm(parsed) {
  if (!parsed || !parsed.ok || !parsed.ast || !parsed.flags) return null;
  if (parsed._boundedVm !== undefined) return parsed._boundedVm;
  const fl = parsed.flags;
  if (fl.u || fl.v || fl.d) {
    parsed._boundedVm = null;
    return null;
  }
  const capBounds = computeCaptureBounds(parsed.ast);
  const prog = compileVmProgram(parsed.ast, fl, capBounds);
  if (!prog) {
    parsed._boundedVm = null;
    return null;
  }
  // Map named groups (index -> name) when present.
  let namedGroups = null;
  if (parsed.groupNames && parsed.groupNames.length > 0) {
    namedGroups = [];
    const stack = [parsed.ast];
    while (stack.length > 0) {
      const cur = stack.pop();
      if (cur.type === 'group' && cur.capture && cur.name && cur.index > 0) {
        namedGroups.push({ name: cur.name, index: cur.index });
      }
      pushChildren(cur, stack);
    }
  }
  const vm = {
    code: prog.code,
    numMarks: prog.numMarks,
    groupCount: parsed.groupCount || 0,
    namedGroups,
    flags: fl,
    pattern: parsed.pattern,
  };
  parsed._boundedVm = vm;
  return vm;
}

// Run `vm` anchored at `startPos` on `subject` using an explicit frame stack
// for nested lookaheads. Returns `{ endPos, caps }` or `null` (setting
// `budget.exceeded = true` on step limit).
function execBoundedAt(vm, subject, startPos, budget) {
  const len = subject.length;
  const flags = vm.flags;
  const multiline = !!flags.m;
  const ignoreCase = !!flags.i;
  const initCaps = new Int32Array((vm.groupCount + 1) * 2);
  initCaps.fill(-1);
  initCaps[0] = startPos;
  const initMarks = new Int32Array(vm.numMarks);
  initMarks.fill(-1);

  const frames = [{
    code: vm.code,
    pc: 0,
    pos: startPos,
    caps: initCaps,
    marks: initMarks,
    bt: [],
    isLook: false,
    negate: false,
    parentPc: 0,
    parentPos: 0,
    parentCaps: null,
    parentMarks: null,
  }];

  const backtrack = () => {
    while (frames.length > 0) {
      const f = frames[frames.length - 1];
      if (f.bt.length > 0) {
        const saved = f.bt.pop();
        f.pc = saved.pc;
        f.pos = saved.pos;
        f.caps = saved.caps;
        f.marks = saved.marks;
        return true;
      }
      if (!f.isLook) return false;
      frames.pop();
      const parent = frames[frames.length - 1];
      if (f.negate) {
        // Negative lookahead failed to match -> assertion SUCCEEDED!
        parent.pc = f.parentPc;
        parent.pos = f.parentPos;
        parent.caps = f.parentCaps;
        parent.marks = f.parentMarks;
        return true;
      }
      // Positive lookahead failed -> keep backtracking in parent.
    }
    return false;
  };

  while (frames.length > 0) {
    if (++budget.steps > budget.maxSteps) {
      budget.exceeded = true;
      return null;
    }
    const f = frames[frames.length - 1];
    const ins = f.code[f.pc];
    switch (ins.op) {
      case VM_OP.CLASS: {
        if (f.pos < len && csHas(ins.set, subject.charCodeAt(f.pos))) {
          f.pos++;
          f.pc++;
        } else if (!backtrack()) {
          return null;
        }
        break;
      }
      case VM_OP.ASSERT: {
        let ok = false;
        const p = f.pos;
        if (ins.kind === 'start') {
          ok = p === 0 || (multiline && isLineTermCodeUnit(subject.charCodeAt(p - 1)));
        } else if (ins.kind === 'end') {
          ok = p === len || (multiline && isLineTermCodeUnit(subject.charCodeAt(p)));
        } else {
          const prevW = p > 0 && isAsciiWordCodeUnit(subject.charCodeAt(p - 1));
          const curW = p < len && isAsciiWordCodeUnit(subject.charCodeAt(p));
          ok = ins.kind === 'wordb' ? (prevW !== curW) : (prevW === curW);
        }
        if (ok) f.pc++;
        else if (!backtrack()) return null;
        break;
      }
      case VM_OP.BACKREF: {
        const s = f.caps[ins.index * 2];
        const e = f.caps[ins.index * 2 + 1];
        if (s < 0 || e < 0) {
          f.pc++;
          break;
        }
        const n = e - s;
        if (f.pos + n > len) {
          if (!backtrack()) return null;
          break;
        }
        let eq = true;
        if (ignoreCase) {
          for (let k = 0; k < n; k++) {
            if (canonicalizeNonUnicode(subject.charCodeAt(f.pos + k)) !==
                canonicalizeNonUnicode(subject.charCodeAt(s + k))) {
              eq = false;
              break;
            }
          }
        } else {
          for (let k = 0; k < n; k++) {
            if (subject.charCodeAt(f.pos + k) !== subject.charCodeAt(s + k)) {
              eq = false;
              break;
            }
          }
        }
        if (eq) {
          f.pos += n;
          f.pc++;
        } else if (!backtrack()) {
          return null;
        }
        break;
      }
      case VM_OP.SAVE: {
        f.caps[ins.slot] = f.pos;
        f.pc++;
        break;
      }
      case VM_OP.CLEAR_CAPS: {
        for (let g = ins.lo; g <= ins.hi; g++) {
          f.caps[g * 2] = -1;
          f.caps[g * 2 + 1] = -1;
        }
        f.pc++;
        break;
      }
      case VM_OP.SPLIT: {
        f.bt.push({
          pc: ins.pc2,
          pos: f.pos,
          caps: f.caps.slice(),
          marks: f.marks.slice(),
        });
        f.pc = ins.pc1;
        break;
      }
      case VM_OP.JMP: {
        f.pc = ins.target;
        break;
      }
      case VM_OP.ZERO_MARK: {
        f.marks[ins.slot] = f.pos;
        f.pc++;
        break;
      }
      case VM_OP.ZERO_CHECK: {
        if (f.marks[ins.slot] === f.pos) {
          if (!backtrack()) return null;
        } else {
          f.pc++;
        }
        break;
      }
      case VM_OP.LOOK: {
        const subMarks = new Int32Array(ins.subProg.numMarks);
        subMarks.fill(-1);
        frames.push({
          code: ins.subProg.code,
          pc: 0,
          pos: f.pos,
          caps: f.caps.slice(),
          marks: subMarks,
          bt: [],
          isLook: true,
          negate: ins.negate,
          parentPc: f.pc + 1,
          parentPos: f.pos,
          parentCaps: f.caps,
          parentMarks: f.marks,
        });
        break;
      }
      case VM_OP.MATCH: {
        if (!f.isLook) {
          f.caps[1] = f.pos;
          return { endPos: f.pos, caps: f.caps };
        }
        frames.pop();
        const parent = frames[frames.length - 1];
        if (f.negate) {
          // Negative lookahead matched -> assertion FAILED!
          if (!backtrack()) return null;
        } else {
          // Positive lookahead matched -> propagate captures, keep parent pos.
          parent.pc = f.parentPc;
          parent.pos = f.parentPos;
          parent.caps = f.caps;
          parent.marks = f.parentMarks;
        }
        break;
      }
      default:
        return null;
    }
  }
  return null;
}

function buildMatchArray(vm, subject, startPos, res) {
  const arr = [];
  for (let g = 0; g <= vm.groupCount; g++) {
    const s = res.caps[g * 2];
    const e = res.caps[g * 2 + 1];
    arr.push(s >= 0 && e >= 0 ? subject.slice(s, e) : undefined);
  }
  arr.index = startPos;
  arr.input = subject;
  if (vm.namedGroups && vm.namedGroups.length > 0) {
    const groups = Object.create(null);
    for (let i = 0; i < vm.namedGroups.length; i++) {
      const ng = vm.namedGroups[i];
      groups[ng.name] = arr[ng.index];
    }
    arr.groups = groups;
  } else {
    arr.groups = undefined;
  }
  return arr;
}

function findNextBoundedMatch(vm, subject, fromPos, sticky, budget) {
  const len = subject.length;
  const maxStart = sticky ? fromPos : len;
  for (let p = fromPos; p <= maxStart; p++) {
    if (++budget.steps > budget.maxSteps) {
      budget.exceeded = true;
      return null;
    }
    const r = execBoundedAt(vm, subject, p, budget);
    if (budget.exceeded) return null;
    if (r) return buildMatchArray(vm, subject, p, r);
  }
  return null;
}

function applyReplacementTemplate(subject, match, replStr) {
  let out = '';
  const m0 = match[0];
  const idx = match.index;
  const tailPos = idx + m0.length;
  for (let i = 0; i < replStr.length; i++) {
    if (replStr.charCodeAt(i) !== 0x24 || i + 1 >= replStr.length) {
      out += replStr[i];
      continue;
    }
    const nxt = replStr[i + 1];
    if (nxt === '$') { out += '$'; i++; continue; }
    if (nxt === '&') { out += m0; i++; continue; }
    if (nxt === '`') { out += subject.slice(0, idx); i++; continue; }
    if (nxt === "'") { out += subject.slice(tailPos); i++; continue; }
    if (nxt >= '0' && nxt <= '9') {
      const c2 = i + 2 < replStr.length ? replStr[i + 2] : '';
      let num = Number(nxt);
      let adv = 1;
      if (c2 >= '0' && c2 <= '9') {
        const two = num * 10 + Number(c2);
        if (two > 0 && two < match.length) { num = two; adv = 2; }
      }
      if (num > 0 && num < match.length) {
        out += match[num] !== undefined ? match[num] : '';
        i += adv;
        continue;
      }
    }
    if (nxt === '<' && match.groups) {
      const close = replStr.indexOf('>', i + 2);
      if (close > i + 2) {
        const gName = replStr.slice(i + 2, close);
        const gv = match.groups[gName];
        out += gv !== undefined ? gv : '';
        i = close;
        continue;
      }
    }
    out += '$';
  }
  return out;
}

// Pre-evaluate `parsed` on concrete `subject` within `stepBudget` VM steps.
// Returns `{ ok: true, matcher }` (RegExp-compatible duck object supporting
// `.test`, `.exec`, `[Symbol.search]`, `[Symbol.match]`, `[Symbol.replace]`),
// `{ ok: false, exceeded: true }` if the step budget was exceeded, or `null`
// if the pattern is outside the VM's exact fragment.
function createBoundedMatcher(parsed, subject, stepBudget) {
  if (typeof subject !== 'string') return null;
  const vm = compileBoundedVm(parsed);
  if (!vm) return null;
  const budget = { steps: 0, maxSteps: stepBudget || REGEX_VM_STEP_BUDGET, exceeded: false };
  const isGlobal = !!vm.flags.g;
  const isSticky = !!vm.flags.y;
  const matches = [];

  if (isGlobal) {
    let pos = 0;
    while (pos <= subject.length) {
      const mt = findNextBoundedMatch(vm, subject, pos, isSticky, budget);
      if (budget.exceeded) return { ok: false, exceeded: true };
      if (!mt) break;
      matches.push(mt);
      if (mt[0].length === 0) {
        pos = mt.index + 1;
      } else {
        pos = mt.index + mt[0].length;
      }
    }
  } else {
    const mt = findNextBoundedMatch(vm, subject, 0, isSticky, budget);
    if (budget.exceeded) return { ok: false, exceeded: true };
    if (mt) matches.push(mt);
  }

  const flagsStr = (vm.flags.g ? 'g' : '') + (vm.flags.i ? 'i' : '') +
    (vm.flags.m ? 'm' : '') + (vm.flags.s ? 's' : '') + (vm.flags.y ? 'y' : '');

  const matcher = {
    _isBoundedVm: true,
    source: vm.pattern,
    flags: flagsStr,
    global: isGlobal,
    ignoreCase: !!vm.flags.i,
    multiline: !!vm.flags.m,
    dotAll: !!vm.flags.s,
    unicode: false,
    unicodeSets: false,
    sticky: isSticky,
    lastIndex: 0,
    exec(s) {
      const str = String(s);
      if (str !== subject) {
        const b2 = { steps: 0, maxSteps: budget.maxSteps, exceeded: false };
        const from = (isGlobal || isSticky) ? Math.max(0, matcher.lastIndex | 0) : 0;
        const m = from <= str.length ? findNextBoundedMatch(vm, str, from, isSticky, b2) : null;
        if (isGlobal || isSticky) matcher.lastIndex = m ? m.index + m[0].length : 0;
        return m;
      }
      if (!isGlobal && !isSticky) {
        return matches.length > 0 ? matches[0] : null;
      }
      const from = matcher.lastIndex | 0;
      if (from < 0 || from > subject.length) {
        matcher.lastIndex = 0;
        return null;
      }
      for (let i = 0; i < matches.length; i++) {
        const mt = matches[i];
        if (isSticky) {
          if (mt.index === from) {
            matcher.lastIndex = mt.index + mt[0].length;
            return mt;
          }
          if (mt.index > from) break;
        } else if (mt.index >= from) {
          matcher.lastIndex = mt.index + mt[0].length;
          return mt;
        }
      }
      matcher.lastIndex = 0;
      return null;
    },
    test(s) {
      return matcher.exec(s) !== null;
    },
    [Symbol.search](s) {
      if (String(s) === subject && !isSticky) {
        return matches.length > 0 ? matches[0].index : -1;
      }
      const prev = matcher.lastIndex;
      matcher.lastIndex = 0;
      const m = matcher.exec(s);
      matcher.lastIndex = prev;
      return m ? m.index : -1;
    },
    [Symbol.match](s) {
      if (String(s) === subject && !isSticky) {
        if (!isGlobal) return matches.length > 0 ? matches[0] : null;
        return matches.length > 0 ? matches.map(m => m[0]) : null;
      }
      if (!isGlobal) return matcher.exec(s);
      matcher.lastIndex = 0;
      const out = [];
      let m;
      while ((m = matcher.exec(s)) !== null) {
        out.push(m[0]);
        if (m[0].length === 0) matcher.lastIndex++;
      }
      return out.length > 0 ? out : null;
    },
    [Symbol.replace](s, repl) {
      const str = String(s);
      if (str !== subject || typeof repl !== 'string') return str;
      if (matches.length === 0) return str;
      let out = '';
      let lastEnd = 0;
      for (let i = 0; i < matches.length; i++) {
        const mt = matches[i];
        out += str.slice(lastEnd, mt.index) + applyReplacementTemplate(str, mt, repl);
        lastEnd = mt.index + mt[0].length;
      }
      return out + str.slice(lastEnd);
    },
  };
  return { ok: true, matcher };
}

// Iterative post-order computation of mandatory literal prefix and suffix
// matched by a regex AST node (ECMA-262 §22.2.2). Respects `/i` by only
// treating case-invariant characters (`ch.toLowerCase() === ch.toUpperCase()`)
// as literal affixes under ignoreCase. Capped at 16 chars per affix to keep
// repeated quantifiers bounded.
function nodeLiteralAffixes(root, flags) {
  if (!root) return { prefix: '', suffix: '', exact: false };
  const ignoreCase = !!(flags && (typeof flags === 'string'
    ? flags.indexOf('i') !== -1
    : (flags.i || flags.ignoreCase)));
  const MAX_AFFIX = 16;
  const results = new WeakMap();
  const stack = [{ node: root, visited: false }];
  const lcp = (a, b) => {
    const n = Math.min(a.length, b.length);
    let i = 0;
    while (i < n && a.charCodeAt(i) === b.charCodeAt(i)) i++;
    return a.slice(0, i);
  };
  const lcs = (a, b) => {
    const n = Math.min(a.length, b.length);
    let i = 0;
    while (i < n && a.charCodeAt(a.length - 1 - i) === b.charCodeAt(b.length - 1 - i)) i++;
    return i === 0 ? '' : a.slice(a.length - i);
  };
  const literalChar = (cp) => {
    if (typeof cp !== 'number' || cp < 0 || cp > 0xFFFF) return null;
    if (ignoreCase) {
      if (cp >= 0x80 || (cp >= 0x41 && cp <= 0x5A) || (cp >= 0x61 && cp <= 0x7A)) return null;
    }
    return String.fromCharCode(cp);
  };
  const EMPTY = { prefix: '', suffix: '', exact: false };
  while (stack.length > 0) {
    const item = stack.pop();
    const node = item.node;
    if (!node) continue;
    if (!item.visited) {
      stack.push({ node, visited: true });
      if (node.type === 'seq' && Array.isArray(node.items)) {
        for (let i = node.items.length - 1; i >= 0; i--) stack.push({ node: node.items[i], visited: false });
      } else if (node.type === 'alt' && Array.isArray(node.alts)) {
        for (let i = node.alts.length - 1; i >= 0; i--) stack.push({ node: node.alts[i], visited: false });
      } else if ((node.type === 'group' || node.type === 'quant') && node.body) {
        stack.push({ node: node.body, visited: false });
      }
      continue;
    }
    let res = EMPTY;
    if (node.type === 'char') {
      const ch = literalChar(node.cp);
      res = ch !== null ? { prefix: ch, suffix: ch, exact: true } : EMPTY;
    } else if (node.type === 'class' && !node.negated && Array.isArray(node.set) &&
        node.set.length === 1 && node.set[0][0] === node.set[0][1]) {
      const ch = literalChar(node.set[0][0]);
      res = ch !== null ? { prefix: ch, suffix: ch, exact: true } : EMPTY;
    } else if (node.type === 'assert' || node.type === 'look') {
      res = { prefix: '', suffix: '', exact: true };
    } else if (node.type === 'group') {
      res = (node.body && results.get(node.body)) || EMPTY;
    } else if (node.type === 'seq') {
      const items = node.items || [];
      let prefix = '';
      let exact = true;
      for (let i = 0; i < items.length; i++) {
        const r = results.get(items[i]) || EMPTY;
        if (prefix.length < MAX_AFFIX && r.prefix) {
          prefix = (prefix + r.prefix).slice(0, MAX_AFFIX);
        }
        if (!r.exact) { exact = false; break; }
      }
      let suffix = '';
      if (exact) {
        suffix = prefix;
      } else {
        for (let i = items.length - 1; i >= 0; i--) {
          const r = results.get(items[i]) || EMPTY;
          if (suffix.length < MAX_AFFIX && r.suffix) {
            const combined = r.suffix + suffix;
            suffix = combined.length > MAX_AFFIX ? combined.slice(combined.length - MAX_AFFIX) : combined;
          }
          if (!r.exact) break;
        }
      }
      res = { prefix, suffix, exact };
    } else if (node.type === 'alt') {
      const alts = node.alts || [];
      if (alts.length > 0) {
        const r0 = results.get(alts[0]) || EMPTY;
        let prefix = r0.prefix;
        let suffix = r0.suffix;
        let allExactSame = r0.exact;
        for (let i = 1; i < alts.length; i++) {
          const ri = results.get(alts[i]) || EMPTY;
          prefix = lcp(prefix, ri.prefix);
          suffix = lcs(suffix, ri.suffix);
          if (!ri.exact || ri.prefix !== r0.prefix) allExactSame = false;
        }
        res = { prefix, suffix, exact: allExactSame };
      }
    } else if (node.type === 'quant') {
      const body = (node.body && results.get(node.body)) || EMPTY;
      const min = typeof node.min === 'number' ? node.min : 0;
      const max = typeof node.max === 'number' ? node.max : Infinity;
      if (min === 0 && max === 0) {
        res = { prefix: '', suffix: '', exact: true };
      } else if (min >= 1) {
        if (body.exact && body.prefix.length > 0) {
          const repCount = Math.min(min, Math.ceil(MAX_AFFIX / body.prefix.length));
          const rep = body.prefix.repeat(repCount);
          const pre = rep.slice(0, MAX_AFFIX);
          const suf = rep.length > MAX_AFFIX ? rep.slice(rep.length - MAX_AFFIX) : rep;
          res = { prefix: pre, suffix: suf, exact: min === max && rep.length <= MAX_AFFIX };
        } else if (body.exact && body.prefix === '') {
          res = { prefix: '', suffix: '', exact: true };
        } else {
          res = { prefix: body.prefix, suffix: body.suffix, exact: false };
        }
      }
    }
    results.set(node, res);
  }
  return results.get(root) || EMPTY;
}

function flagsToString(flags) {
  if (typeof flags === 'string') return flags;
  if (!flags || typeof flags !== 'object') return '';
  let out = '';
  if (flags.d) out += 'd';
  if (flags.g) out += 'g';
  if (flags.i) out += 'i';
  if (flags.m) out += 'm';
  if (flags.s) out += 's';
  if (flags.u) out += 'u';
  if (flags.v) out += 'v';
  if (flags.y) out += 'y';
  return out;
}

module.exports = {
  parseRegex,
  parseValue,
  parseFlags,
  flagsToString,
  regexSourceOf,
  // character sets
  csNormalize, csFromChars, csUnion, csNegate, csHas, csSize, csIntersects, csSubset,
  CS_DIGIT, CS_WORD, CS_SPACE,
  // queries
  atomSet,
  globalRemovedCharSet,
  topAlternatives,
  containsKind,
  alphabet,
  lengthRange,
  finiteLanguageBound,
  enumerateLanguage,
  hasRangeClass,
  regexToSmtReAst,
  buildNfa,
  runTransducer,
  nfaMayAccept,
  guardSummary,
  isStateful,
  captureGroups,
  nodeLiteralAffixes,
  executionProfile,
  estimatedSteps,
  isSuffixInsensitive,
  prefixTestRefuted,
  concatPiecesTestRefuted,
  analyzePrefixLockedExec,
  createBoundedMatcher,
  NATIVE_REGEX_STEP_BUDGET,
  REGEX_VM_STEP_BUDGET,
  REGEX_FINITE_LANGUAGE_LIMIT,
};

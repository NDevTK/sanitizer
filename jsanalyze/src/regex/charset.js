// regex/charset.js — ECMAScript RegExp code-point character sets and case folding.
//
// Strictly iterative, catch-free, zero dependencies.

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

module.exports = {
  MAX_CP,
  csNormalize,
  csFromChars,
  csUnion,
  csNegate,
  csHas,
  csIsEmpty,
  csSize,
  csIntersects,
  csSubset,
  CS_DIGIT,
  CS_WORD,
  CS_SPACE,
  CS_LINE_TERMINATORS,
  CS_ALL,
  csCaseClose,
};

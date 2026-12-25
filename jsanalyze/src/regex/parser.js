// regex/parser.js — Iterative fail-closed ECMAScript RegExp parser and value extraction.
//
// Strictly iterative (explicit stacks), catch-free.

'use strict';

const {
  MAX_CP,
  csNormalize,
  csUnion,
  csNegate,
  CS_DIGIT,
  CS_WORD,
  CS_SPACE,
  CS_LINE_TERMINATORS,
  CS_ALL,
} = require('./charset.js');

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
  parseFlags,
  flagsToString,
  mkSeq,
  parseRegex,
  pushChildren,
  regexSourceOf,
  parseValue,
};

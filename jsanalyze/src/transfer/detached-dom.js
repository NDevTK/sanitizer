// transfer/detached-dom.js — WHATWG HTML5 + Selectors Level 4 static evaluator
// for tracked freshly-created DOM element subtrees (`cel:`).
//
// Evaluates concrete (and safe-digit symbolic-congruent) CSS selectors over
// detached/tracked `createElement(...)` subtrees populated by `innerHTML`,
// `textContent`, `setAttribute`, reflected IDL attributes, and `appendChild`.
//
// Design invariants:
//   - Pure functions over immutable state/values; zero dependency on transfer.js.
//   - Strictly iterative (explicit work stacks); zero try/catch clauses.
//   - Strictly conservative: any unmodeled selector construct, dynamic write,
//     foreign child, summary cell, or ambiguous symbolic comparison returns
//     `null`, falling back to the standard opaque `NodeList` / `Element`.

'use strict';

const D = require('../domain.js');
const { parse: parseHtml } = require('../html/tree-builder.js');

// HTML Living Standard §4.16.2: attributes whose values are matched ASCII
// case-insensitively in HTML documents when no `s`/`i` flag is specified.
const HTML_CI_ATTRS = D.freezeSet([
  'accept', 'accept-charset', 'align', 'alink', 'axis', 'bgcolor', 'charset',
  'checked', 'clear', 'codetype', 'color', 'compact', 'declare', 'defer',
  'dir', 'direction', 'disabled', 'enctype', 'face', 'frame', 'hreflang',
  'http-equiv', 'lang', 'language', 'link', 'media', 'method', 'multiple',
  'nohref', 'noresize', 'noshade', 'nowrap', 'readonly', 'rel', 'rev',
  'rules', 'scope', 'scrolling', 'selected', 'shape', 'target', 'text',
  'type', 'valign', 'valuetype', 'vlink',
]);

// HTML Living Standard §4.16.3: elements that can match `:enabled`/`:disabled`.
const DISABLEABLE_TAGS = D.freezeSet([
  'button', 'input', 'select', 'textarea', 'optgroup', 'option', 'fieldset',
]);

// HTML Living Standard §4.10.16: form-associated elements disabled by an
// ancestor `<fieldset disabled>` (excluding descendants of its first `<legend>`).
const FIELDSET_DISABLEABLE_TAGS = D.freezeSet([
  'button', 'input', 'select', 'textarea',
]);

// HTML Living Standard §2.6.1: reflected boolean IDL attributes.
const BOOLEAN_IDL_ATTRS = D.freezeSet([
  'disabled', 'checked', 'selected', 'multiple', 'readonly', 'required',
  'hidden', 'open',
]);

// HTML Living Standard §2.6.1: reflected string IDL properties -> content attrs.
const STRING_IDL_TO_ATTR = Object.freeze(Object.assign(Object.create(null), {
  id: 'id',
  name: 'name',
  type: 'type',
  className: 'class',
  href: 'href',
  src: 'src',
  value: 'value',
  title: 'title',
  lang: 'lang',
  dir: 'dir',
}));

const SYM_TOKEN_PREFIX = 'jsaD';
const SYM_TOKEN_TEST_RE = /jsaD\d+z/;
const SYM_TOKEN_RE = /jsaD\d+z/g;
const ASCII_WS_RE = /[ \t\n\r\f]/;
const ASCII_WS_SPLIT_RE = /[ \t\n\r\f]+/;

function asciiLower(s) {
  let out = '';
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    out += (c >= 65 && c <= 90) ? String.fromCharCode(c + 32) : s[i];
  }
  return out;
}

function isCssWs(ch) {
  return ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r' || ch === '\f';
}

function isHexCode(code) {
  return (code >= 48 && code <= 57) || (code >= 65 && code <= 70) || (code >= 97 && code <= 102);
}

function isIdentStartCode(code) {
  return (code >= 65 && code <= 90) || (code >= 97 && code <= 122) || code === 95 || code >= 128;
}

function isIdentCode(code) {
  return isIdentStartCode(code) || (code >= 48 && code <= 57) || code === 45;
}

function skipWs(s, pos) {
  let sawWs = false;
  while (pos < s.length) {
    if (isCssWs(s[pos])) { sawWs = true; pos++; continue; }
    if (s[pos] === '/' && s[pos + 1] === '*') {
      const end = s.indexOf('*/', pos + 2);
      pos = end === -1 ? s.length : end + 2;
      continue;
    }
    break;
  }
  return { pos, sawWs };
}

function readEscape(s, pos) {
  if (pos + 1 >= s.length) return null;
  const next = s[pos + 1];
  if (next === '\n' || next === '\r' || next === '\f') return null;
  if (isHexCode(s.charCodeAt(pos + 1))) {
    let j = pos + 1;
    while (j < s.length && j < pos + 7 && isHexCode(s.charCodeAt(j))) j++;
    const cp = parseInt(s.slice(pos + 1, j), 16);
    if (j < s.length && isCssWs(s[j])) {
      if (s[j] === '\r' && s[j + 1] === '\n') j += 2;
      else j++;
    }
    const ch = (cp === 0 || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF))
      ? '\uFFFD' : String.fromCodePoint(cp);
    return { ch, end: j };
  }
  return { ch: next, end: pos + 2 };
}

function readIdent(s, pos) {
  if (pos >= s.length) return null;
  let out = '';
  let j = pos;
  if (s[j] === '-') {
    out += '-';
    j++;
    if (j >= s.length) return null;
    if (s[j] === '-') {
      out += '-';
      j++;
    } else if (s[j] === '\\') {
      const esc = readEscape(s, j);
      if (!esc) return null;
      out += esc.ch;
      j = esc.end;
    } else if (isIdentStartCode(s.charCodeAt(j))) {
      out += s[j++];
    } else {
      return null;
    }
  } else if (s[j] === '\\') {
    const esc = readEscape(s, j);
    if (!esc) return null;
    out += esc.ch;
    j = esc.end;
  } else if (isIdentStartCode(s.charCodeAt(j))) {
    out += s[j++];
  } else {
    return null;
  }
  while (j < s.length) {
    if (s[j] === '\\') {
      const esc = readEscape(s, j);
      if (!esc) return null;
      out += esc.ch;
      j = esc.end;
    } else if (isIdentCode(s.charCodeAt(j))) {
      out += s[j++];
    } else {
      break;
    }
  }
  return { value: out, end: j };
}

function readString(s, pos) {
  const q = s[pos];
  if (q !== '"' && q !== '\'') return null;
  let out = '';
  let j = pos + 1;
  while (j < s.length) {
    const ch = s[j];
    if (ch === q) return { value: out, end: j + 1 };
    if (ch === '\n' || ch === '\r' || ch === '\f') return null;
    if (ch === '\\') {
      if (j + 1 >= s.length) return null;
      const n = s[j + 1];
      if (n === '\r' && s[j + 2] === '\n') { j += 3; continue; }
      if (n === '\n' || n === '\r' || n === '\f') { j += 2; continue; }
      const esc = readEscape(s, j);
      if (!esc) return null;
      out += esc.ch;
      j = esc.end;
      continue;
    }
    out += ch;
    j++;
  }
  return null;
}

function findMatchingParen(s, openPos) {
  let depth = 1;
  let j = openPos + 1;
  while (j < s.length && depth > 0) {
    const ch = s[j];
    if (ch === '"' || ch === '\'') {
      const st = readString(s, j);
      if (!st) return -1;
      j = st.end;
      continue;
    }
    if (ch === '\\') {
      const esc = readEscape(s, j);
      if (!esc) return -1;
      j = esc.end;
      continue;
    }
    if (ch === '/' && s[j + 1] === '*') {
      const end = s.indexOf('*/', j + 2);
      j = end === -1 ? s.length : end + 2;
      continue;
    }
    if (ch === '(') depth++;
    else if (ch === ')') {
      depth--;
      if (depth === 0) return j;
    }
    j++;
  }
  return -1;
}

const SUPPORTED_SIMPLE_PSEUDOS = D.freezeSet([
  'checked', 'disabled', 'enabled', 'empty', 'first-child', 'last-child', 'only-child', 'root',
]);

// Parse a CSS selector list into an AST iteratively (explicit work stack for
// `:not(...)`, `:is(...)`, `:where(...)`). Returns `null` on any syntax error
// or unsupported selector construct (conservative fallback).
function parseSelectorList(selectorStr) {
  if (typeof selectorStr !== 'string') return null;
  const rootHolder = { list: null };
  const work = [{ src: selectorStr, assign: (list) => { rootHolder.list = list; } }];

  while (work.length > 0) {
    const job = work.pop();
    const s = job.src;
    let pos = skipWs(s, 0).pos;
    if (pos >= s.length) return null;
    const complexList = [];

    while (true) {
      pos = skipWs(s, pos).pos;
      if (pos >= s.length || s[pos] === ',') return null;
      const compounds = [];
      const combinators = [];

      while (true) {
        const simples = [];
        // Optional type selector (`*` or ident). Reject namespace prefixes (`|`).
        if (s[pos] === '*') {
          if (s[pos + 1] === '|') return null;
          simples.push({ kind: 'universal' });
          pos++;
        } else if (s[pos] === '|') {
          return null;
        } else {
          const ti = readIdent(s, pos);
          if (ti) {
            if (s[ti.end] === '|') return null;
            simples.push({ kind: 'tag', tag: asciiLower(ti.value) });
            pos = ti.end;
          }
        }

        while (pos < s.length) {
          const ch = s[pos];
          if (ch === '#') {
            const id = readIdent(s, pos + 1);
            if (!id) return null;
            simples.push({ kind: 'id', value: id.value });
            pos = id.end;
            continue;
          }
          if (ch === '.') {
            const cls = readIdent(s, pos + 1);
            if (!cls) return null;
            simples.push({ kind: 'class', value: cls.value });
            pos = cls.end;
            continue;
          }
          if (ch === '[') {
            pos = skipWs(s, pos + 1).pos;
            const an = readIdent(s, pos);
            if (!an) return null;
            if (s[an.end] === '|' && s[an.end + 1] !== '=') return null;
            const attrName = asciiLower(an.value);
            pos = skipWs(s, an.end).pos;
            if (pos >= s.length) return null;
            if (s[pos] === ']') {
              simples.push({ kind: 'attr', name: attrName, op: null, value: null, flag: null });
              pos++;
              continue;
            }
            let op = null;
            if (s[pos] === '=') { op = '='; pos++; }
            else if ((s[pos] === '~' || s[pos] === '|' || s[pos] === '^' || s[pos] === '$' || s[pos] === '*') && s[pos + 1] === '=') {
              op = s.slice(pos, pos + 2);
              pos += 2;
            } else {
              return null;
            }
            pos = skipWs(s, pos).pos;
            if (pos >= s.length) return null;
            let val = null;
            if (s[pos] === '"' || s[pos] === '\'') {
              const st = readString(s, pos);
              if (!st) return null;
              val = st.value;
              pos = st.end;
            } else {
              const iv = readIdent(s, pos);
              if (!iv) return null;
              val = iv.value;
              pos = iv.end;
            }
            pos = skipWs(s, pos).pos;
            let flag = null;
            if (pos < s.length && (s[pos] === 'i' || s[pos] === 'I' || s[pos] === 's' || s[pos] === 'S')) {
              const nextCh = s[pos + 1];
              if (nextCh === ']' || isCssWs(nextCh) || (nextCh === '/' && s[pos + 2] === '*')) {
                flag = (s[pos] === 'i' || s[pos] === 'I') ? 'i' : 's';
                pos = skipWs(s, pos + 1).pos;
              }
            }
            if (pos >= s.length || s[pos] !== ']') return null;
            pos++;
            simples.push({ kind: 'attr', name: attrName, op, value: val, flag });
            continue;
          }
          if (ch === ':') {
            if (s[pos + 1] === ':') return null; // pseudo-elements never match elements
            const pn = readIdent(s, pos + 1);
            if (!pn) return null;
            const pName = asciiLower(pn.value);
            pos = pn.end;
            if (s[pos] === '(') {
              const closeP = findMatchingParen(s, pos);
              if (closeP === -1) return null;
              const innerSrc = s.slice(pos + 1, closeP);
              pos = closeP + 1;
              if (pName === 'not' || pName === 'is' || pName === 'where') {
                const node = { kind: 'funcPseudo', name: pName, list: null };
                simples.push(node);
                work.push({ src: innerSrc, assign: (list) => { node.list = list; } });
              } else {
                return null;
              }
            } else {
              if (!SUPPORTED_SIMPLE_PSEUDOS.has(pName)) return null;
              simples.push({ kind: 'pseudo', name: pName });
            }
            continue;
          }
          break;
        }

        if (simples.length === 0) return null;
        compounds.push(simples);

        const ws = skipWs(s, pos);
        pos = ws.pos;
        if (pos >= s.length || s[pos] === ',') break;
        if (s[pos] === '>' || s[pos] === '+' || s[pos] === '~') {
          combinators.push(s[pos]);
          pos = skipWs(s, pos + 1).pos;
          if (pos >= s.length || s[pos] === ',') return null;
          continue;
        }
        if (ws.sawWs) {
          combinators.push(' ');
          continue;
        }
        return null;
      }

      complexList.push({ compounds, combinators });
      if (pos >= s.length) break;
      if (s[pos] === ',') { pos++; continue; }
      return null;
    }

    job.assign(complexList);
  }
  return rootHolder.list;
}

// Selectors Level 4 §6.3: `[attr^=""]`, `[attr$=""]`, `[attr*=""]`, `[attr~=""]`,
// and `[attr~="a b"]` (value containing ASCII whitespace) NEVER match any element
// in any DOM tree. Returns `true` iff every top-level complex selector contains
// such an unsatisfiable attribute matcher (ignoring negated `:not(...)`).
function isEmptyAttrSelectorList(selectorStr) {
  const list = parseSelectorList(selectorStr);
  if (!list || list.length === 0) return false;
  for (let i = 0; i < list.length; i++) {
    const cx = list[i];
    let unsat = false;
    for (let ci = 0; ci < cx.compounds.length && !unsat; ci++) {
      const simples = cx.compounds[ci];
      for (let si = 0; si < simples.length; si++) {
        const sm = simples[si];
        if (sm.kind !== 'attr' || !sm.op) continue;
        if ((sm.op === '^=' || sm.op === '$=' || sm.op === '*=') && sm.value === '') {
          unsat = true;
          break;
        }
        if (sm.op === '~=' && (sm.value === '' || ASCII_WS_RE.test(sm.value))) {
          unsat = true;
          break;
        }
      }
    }
    if (!unsat) return false;
  }
  return true;
}

// Materialize a concrete string or a safe-digit symbolic template (`strPattern`
// with `exactParts` + `exactHoleSyms` where every non-literal hole is a single
// untainted safe-digit integer token `d<N>`) into a canonical string with
// ASCII identifier placeholders `jsaD<N>z`.
function materializeSafeTemplateString(val) {
  if (!val || val.kind === D.V.BOTTOM) return null;
  if (val.kind === D.V.CONCRETE && typeof val.value === 'string') {
    return { text: val.value, syms: null };
  }
  if (val.kind === D.V.OPAQUE && val.typeName === 'String' &&
      !(val.labels && val.labels.size > 0) &&
      val.strPattern && Array.isArray(val.strPattern.exactParts) &&
      Array.isArray(val.strPattern.exactHoleSyms) &&
      val.strPattern.exactParts.length === val.strPattern.exactHoleSyms.length) {
    const parts = val.strPattern.exactParts;
    const hSyms = val.strPattern.exactHoleSyms;
    let out = '';
    const syms = new Set();
    for (let i = 0; i < parts.length; i++) {
      const p = parts[i];
      if (typeof p === 'string') {
        if (p.indexOf(SYM_TOKEN_PREFIX) !== -1) return null;
        out += p;
      } else {
        const tok = hSyms[i];
        if (typeof tok !== 'string' || !/^d\d+$/.test(tok)) return null;
        const placeholder = SYM_TOKEN_PREFIX + tok.slice(1) + 'z';
        out += placeholder;
        syms.add(placeholder);
      }
    }
    return { text: out, syms: syms.size > 0 ? syms : null };
  }
  return null;
}

function hasSymToken(s) {
  return typeof s === 'string' && s.indexOf(SYM_TOKEN_PREFIX) !== -1 && SYM_TOKEN_TEST_RE.test(s);
}

// Strip all symbolic-digit placeholders (`jsaD<N>z`) and ASCII digit runs `[0-9]+`
// to obtain the invariant non-digit skeleton. Two strings with different non-digit
// skeletons can NEVER be equal for any instantiation of `jsaD<N>z ∈ [0-9]+`.
function nonDigitSkeleton(s) {
  return s.replace(SYM_TOKEN_RE, '').replace(/[0-9]+/g, '');
}

// Tri-state comparison (`true`, `false`, or `null` = unknown) for `a === b`
// where `a` and/or `b` may contain symbolic ASCII-digit placeholders `jsaD<N>z`.
function compareSymEq(a, b) {
  if (a === b) return true;
  const aHas = hasSymToken(a);
  const bHas = hasSymToken(b);
  if (!aHas && !bHas) return false;
  if (nonDigitSkeleton(a) !== nonDigitSkeleton(b)) return false;
  // Literal prefix before first symbolic token/digit must also match.
  const firstSymOrDigit = (s) => {
    const m = /jsaD\d+z|[0-9]/.exec(s);
    return m ? m.index : s.length;
  };
  const ai = firstSymOrDigit(a);
  const bi = firstSymOrDigit(b);
  if (a.slice(0, ai) !== b.slice(0, bi)) return false;
  return null;
}

// Tri-state attribute matcher per Selectors Level 4 §6.3 with sound symbolic-digit handling.
function matchAttrValue(attrVal, op, selVal, caseInsensitive) {
  if (op === null) return true;
  const a = caseInsensitive ? asciiLower(attrVal) : attrVal;
  const b = caseInsensitive ? asciiLower(selVal) : selVal;
  if (op === '^=' || op === '$=' || op === '*=') {
    if (b === '') return false;
    if (op === '^=') {
      if (a.startsWith(b)) return true;
      if (!hasSymToken(a) && !hasSymToken(b)) return false;
      return null;
    }
    if (op === '$=') {
      if (a.endsWith(b)) return true;
      if (!hasSymToken(a) && !hasSymToken(b)) return false;
      return null;
    }
    if (a.indexOf(b) !== -1) return true;
    if (!hasSymToken(a) && !hasSymToken(b)) return false;
    return null;
  }
  if (op === '~=') {
    if (b === '' || ASCII_WS_RE.test(b)) return false;
    const trimmed = a.replace(/^[ \t\n\r\f]+|[ \t\n\r\f]+$/g, '');
    if (trimmed === '') return false;
    const toks = trimmed.split(ASCII_WS_SPLIT_RE);
    let anyUnknown = false;
    for (let i = 0; i < toks.length; i++) {
      const cmp = compareSymEq(toks[i], b);
      if (cmp === true) return true;
      if (cmp === null) anyUnknown = true;
    }
    return anyUnknown ? null : false;
  }
  if (op === '=') {
    return compareSymEq(a, b);
  }
  if (op === '|=') {
    const eq = compareSymEq(a, b);
    if (eq === true) return true;
    if (a.startsWith(b + '-')) return true;
    if (!hasSymToken(a) && !hasSymToken(b)) return false;
    return null;
  }
  return null;
}

function isElementDisabled(el) {
  if (!el || !DISABLEABLE_TAGS.has(el.tag)) return false;
  if (Object.prototype.hasOwnProperty.call(el.attrs, 'disabled')) return true;
  if (el.tag === 'option') {
    let p = el.parent;
    while (p) {
      if (p.tag === 'optgroup' && Object.prototype.hasOwnProperty.call(p.attrs, 'disabled')) {
        return true;
      }
      p = p.parent;
    }
    return false;
  }
  if (FIELDSET_DISABLEABLE_TAGS.has(el.tag)) {
    let cur = el;
    let p = el.parent;
    while (p) {
      if (p.tag === 'fieldset' && Object.prototype.hasOwnProperty.call(p.attrs, 'disabled')) {
        // HTML §4.10.16: descendants of the fieldset's FIRST `<legend>` child
        // are exempt from being disabled by that fieldset.
        let firstLegend = null;
        for (let i = 0; i < p.children.length; i++) {
          if (p.children[i].type === 'element' && p.children[i].tag === 'legend') {
            firstLegend = p.children[i];
            break;
          }
        }
        if (firstLegend !== cur) {
          let insideFirstLegend = false;
          if (firstLegend) {
            let up = cur;
            while (up && up !== p) {
              if (up === firstLegend) { insideFirstLegend = true; break; }
              up = up.parent;
            }
          }
          if (!insideFirstLegend) return true;
        }
      }
      cur = p;
      p = p.parent;
    }
    if (cur && cur.mayBeUnderDisabledFieldset) return null;
  }
  return false;
}

function isElementChecked(el) {
  if (!el) return false;
  if (el.tag === 'option') {
    return Object.prototype.hasOwnProperty.call(el.attrs, 'selected');
  }
  if (el.tag === 'input') {
    const t = Object.prototype.hasOwnProperty.call(el.attrs, 'type')
      ? asciiLower(el.attrs.type) : 'text';
    if (t === 'checkbox' || t === 'radio') {
      return Object.prototype.hasOwnProperty.call(el.attrs, 'checked');
    }
  }
  return false;
}

function isElementEmpty(el) {
  for (let i = 0; i < el.children.length; i++) {
    const c = el.children[i];
    if (c.type === 'element') return false;
    if (c.type === 'text' && c.data && c.data.length > 0) return false;
  }
  return true;
}

function elementSiblingInfo(el) {
  const p = el.parent;
  if (!p) return { prevEl: null, isFirst: true, isLast: true };
  let firstEl = null;
  let lastEl = null;
  let prevEl = null;
  for (let i = 0; i < p.children.length; i++) {
    const c = p.children[i];
    if (c.type !== 'element') continue;
    if (!firstEl) firstEl = c;
    if (c === el) prevEl = lastEl;
    lastEl = c;
  }
  return { prevEl, isFirst: firstEl === el, isLast: lastEl === el };
}

// Iterative tri-state selector-list matcher (`true` / `false` / `null`).
function matchesSelectorList(el, rootNode, selectorList) {
  const evalSimple = (target, sm) => {
    switch (sm.kind) {
      case 'universal': return true;
      case 'tag': return target.tag === sm.tag;
      case 'id':
        if (!Object.prototype.hasOwnProperty.call(target.attrs, 'id')) return false;
        return compareSymEq(target.attrs.id, sm.value);
      case 'class':
        if (!Object.prototype.hasOwnProperty.call(target.attrs, 'class')) return false;
        return matchAttrValue(target.attrs.class, '~=', sm.value, false);
      case 'attr': {
        if (!Object.prototype.hasOwnProperty.call(target.attrs, sm.name)) return false;
        if (sm.op === null) return true;
        const ci = sm.flag === 'i' ? true : (sm.flag === 's' ? false : HTML_CI_ATTRS.has(sm.name));
        return matchAttrValue(target.attrs[sm.name], sm.op, sm.value, ci);
      }
      case 'pseudo': {
        switch (sm.name) {
          case 'checked': return isElementChecked(target);
          case 'disabled': return isElementDisabled(target);
          case 'enabled': {
            if (!DISABLEABLE_TAGS.has(target.tag)) return false;
            const dis = isElementDisabled(target);
            return dis === null ? null : !dis;
          }
          case 'empty': return isElementEmpty(target);
          case 'root': return target === rootNode ? (rootNode.mayHaveParent ? null : true) : false;
          case 'first-child': return target === rootNode && rootNode.mayHaveParent ? null : elementSiblingInfo(target).isFirst;
          case 'last-child': return target === rootNode && rootNode.mayHaveParent ? null : elementSiblingInfo(target).isLast;
          case 'only-child': {
            if (target === rootNode && rootNode.mayHaveParent) return null;
            const info = elementSiblingInfo(target);
            return info.isFirst && info.isLast;
          }
          default: return null;
        }
      }
      case 'funcPseudo': {
        const inner = evalList(target, sm.list);
        if (inner === null) return null;
        return sm.name === 'not' ? !inner : inner;
      }
      default:
        return null;
    }
  };

  const evalCompound = (target, simples) => {
    let anyUnknown = false;
    for (let i = 0; i < simples.length; i++) {
      const r = evalSimple(target, simples[i]);
      if (r === false) return false;
      if (r === null) anyUnknown = true;
    }
    return anyUnknown ? null : true;
  };

  const evalComplex = (target, cx) => {
    const lastIdx = cx.compounds.length - 1;
    const head = evalCompound(target, cx.compounds[lastIdx]);
    if (head === false) return false;
    if (lastIdx === 0) return head;
    // Iterative backtracking over combinator chain (right-to-left).
    // Per WHATWG DOM §4.2.6, selector matching walks ancestors up to and
    // including `rootNode` (and beyond into any outer parent if attached).
    const frames = [{ node: target, ci: lastIdx - 1, comb: cx.combinators[lastIdx - 1], hadUnknown: head === null }];
    let anyUnknown = false;
    while (frames.length > 0) {
      const fr = frames.pop();
      const comb = fr.comb;
      const nextCi = fr.ci;
      const candidates = [];
      if (comb === '>') {
        if (fr.node.parent) {
          candidates.push(fr.node.parent);
        } else if (fr.node === rootNode && rootNode.mayHaveParent) {
          anyUnknown = true;
        }
      } else if (comb === ' ') {
        let p = fr.node.parent;
        while (p) {
          candidates.push(p);
          p = p.parent;
        }
        if (rootNode.mayHaveParent) anyUnknown = true;
      } else if (comb === '+') {
        if (fr.node === rootNode && rootNode.mayHaveParent) {
          anyUnknown = true;
        } else {
          const prev = elementSiblingInfo(fr.node).prevEl;
          if (prev) candidates.push(prev);
        }
      } else if (comb === '~') {
        if (fr.node === rootNode && rootNode.mayHaveParent) {
          anyUnknown = true;
        } else {
          const p = fr.node.parent;
          if (p) {
            for (let i = 0; i < p.children.length; i++) {
              const c = p.children[i];
              if (c === fr.node) break;
              if (c.type === 'element') candidates.push(c);
            }
          }
        }
      }
      for (let i = 0; i < candidates.length; i++) {
        const cand = candidates[i];
        const m = evalCompound(cand, cx.compounds[nextCi]);
        if (m === false) continue;
        const unk = fr.hadUnknown || m === null;
        if (nextCi === 0) {
          if (!unk) return true;
          anyUnknown = true;
        } else {
          frames.push({ node: cand, ci: nextCi - 1, comb: cx.combinators[nextCi - 1], hadUnknown: unk });
        }
      }
    }
    return anyUnknown ? null : false;
  };

  const evalList = (target, list) => {
    if (!list || list.length === 0) return null;
    let anyUnknown = false;
    for (let i = 0; i < list.length; i++) {
      const r = evalComplex(target, list[i]);
      if (r === true) return true;
      if (r === null) anyUnknown = true;
    }
    return anyUnknown ? null : false;
  };

  return evalList(el, selectorList);
}

// Build an exact DOM element tree for a tracked non-summary `cel:` cell from
// `state.heap`. Returns `{ root }` or `null` if any child/attribute is dynamic,
// summary-widened, foreign, or cyclic.
function buildExactDetachedTree(state, rootCellId, fallbackTag) {
  if (!state || !state.heap || typeof rootCellId !== 'string') return null;

  const readCellAttrs = (cell) => {
    const attrs = Object.create(null);
    if (!cell || !cell.fields) return attrs;
    if (cell.maybeAbsentFields && cell.maybeAbsentFields.size > 0) {
      for (const maf of cell.maybeAbsentFields) {
        if (maf.startsWith('attr:') || maf === 'innerHTML' || maf === 'textContent' || maf === 'innerText' ||
            BOOLEAN_IDL_ATTRS.has(maf) || Object.prototype.hasOwnProperty.call(STRING_IDL_TO_ATTR, maf)) {
          return null;
        }
      }
    }
    const seenAttrKeys = new Set();
    for (const fk in cell.fields) {
      if (!fk.startsWith('attr:')) continue;
      const fv = cell.fields[fk];
      if (!fv || fv.kind === D.V.BOTTOM) continue;
      const attrName = asciiLower(fk.slice(5));
      seenAttrKeys.add(attrName);
      if (fv.kind === D.V.CONCRETE && (fv.value === null || fv.value === undefined)) {
        delete attrs[attrName];
        continue;
      }
      const mat = materializeSafeTemplateString(fv);
      if (!mat) return null;
      attrs[attrName] = mat.text;
    }
    for (const fk in cell.fields) {
      if (fk.startsWith('attr:') || fk === 'innerHTML' || fk === 'textContent' || fk === 'innerText' || fk === 'outerHTML') continue;
      const fv = cell.fields[fk];
      if (!fv || fv.kind === D.V.BOTTOM) continue;
      if (BOOLEAN_IDL_ATTRS.has(fk)) {
        const tr = D.truthiness(fv);
        if (tr === null) return null;
        if (seenAttrKeys.has(fk)) {
          if (Object.prototype.hasOwnProperty.call(attrs, fk) !== tr) return null;
        } else if (tr) {
          attrs[fk] = '';
        }
      } else if (Object.prototype.hasOwnProperty.call(STRING_IDL_TO_ATTR, fk)) {
        const mapped = STRING_IDL_TO_ATTR[fk];
        const mat = materializeSafeTemplateString(fv);
        if (!mat) return null;
        if (seenAttrKeys.has(mapped)) {
          if (!Object.prototype.hasOwnProperty.call(attrs, mapped) || attrs[mapped] !== mat.text) return null;
        } else {
          attrs[mapped] = mat.text;
        }
      }
    }
    return attrs;
  };

  const convertParsedChildren = (parsedNodes, parentEl) => {
    const out = [];
    const stack = [{ srcList: parsedNodes, dstList: out, parent: parentEl, idx: 0 }];
    while (stack.length > 0) {
      const fr = stack[stack.length - 1];
      if (fr.idx >= fr.srcList.length) { stack.pop(); continue; }
      const n = fr.srcList[fr.idx++];
      if (!n) continue;
      if (n.type === 'text') {
        fr.dstList.push({ type: 'text', data: n.data || '', parent: fr.parent });
      } else if (n.type === 'element') {
        const attrs = Object.create(null);
        if (n.attrs) {
          for (const k in n.attrs) attrs[asciiLower(k)] = String(n.attrs[k]);
        }
        const el = {
          type: 'element',
          tag: asciiLower(n.tag || ''),
          attrs,
          children: [],
          parent: fr.parent,
        };
        fr.dstList.push(el);
        if (Array.isArray(n.children) && n.children.length > 0) {
          stack.push({ srcList: n.children, dstList: el.children, parent: el, idx: 0 });
        }
      }
    }
    return out;
  };

  const visitedCells = new Set();
  const rootEl = {
    type: 'element',
    tag: asciiLower(fallbackTag || 'div'),
    attrs: Object.create(null),
    children: [],
    parent: null,
    mayHaveParent: false,
    mayBeUnderDisabledFieldset: false,
  };
  const cellStack = [{ cellId: rootCellId, el: rootEl, isRoot: true }];

  while (cellStack.length > 0) {
    const cur = cellStack.pop();
    if (visitedCells.has(cur.cellId)) return null;
    visitedCells.add(cur.cellId);
    D.noteAuxMetaRead(state.heap, cur.cellId, D.AUX_META_DOM_SUBTREE);
    const cell = D.overlayGet(state.heap, cur.cellId);
    if (!cell || cell.isSummary) return null;
    const meta = cell.meta;
    if (!meta || meta.hasForeignChild || meta.domChildCleared || meta.any || meta.widened || meta.computedWrite) {
      return null;
    }
    const exactChildrenVal = meta.domExactChildren;
    if (!exactChildrenVal || exactChildrenVal.kind !== D.V.CONCRETE || typeof exactChildrenVal.value !== 'string') {
      return null;
    }
    if (cur.isRoot) {
      if (meta.attachedToDoc || meta.domParentCell) cur.el.mayHaveParent = true;
      if ((meta.attachedToDoc && !meta.attachedDirectToDocRoot) || meta.domParentCell) {
        cur.el.mayBeUnderDisabledFieldset = true;
      }
    }
    const tagMeta = meta.domExactTag;
    if (tagMeta && tagMeta.kind === D.V.CONCRETE && typeof tagMeta.value === 'string') {
      cur.el.tag = asciiLower(tagMeta.value);
    } else if (!cur.isRoot) {
      return null;
    }
    const attrs = readCellAttrs(cell);
    if (!attrs) return null;
    cur.el.attrs = attrs;

    const rawList = exactChildrenVal.value;
    if (rawList === '') continue;
    const entries = rawList.split('\n');
    for (let i = 0; i < entries.length; i++) {
      const ent = entries[i];
      if (!ent) continue;
      if (ent === 'H') {
        const htmlField = cell.fields && cell.fields.innerHTML;
        const mat = materializeSafeTemplateString(htmlField);
        if (!mat) return null;
        const parsed = parseHtml(mat.text, { context: cur.el.tag || 'div' });
        if (!parsed || !Array.isArray(parsed.children)) return null;
        const kids = convertParsedChildren(parsed.children, cur.el);
        for (let ki = 0; ki < kids.length; ki++) cur.el.children.push(kids[ki]);
      } else if (ent.startsWith('C:')) {
        const cid = ent.slice(2);
        const childEl = { type: 'element', tag: 'div', attrs: Object.create(null), children: [], parent: cur.el };
        cur.el.children.push(childEl);
        cellStack.push({ cellId: cid, el: childEl, isRoot: false });
      } else {
        return null;
      }
    }
  }
  return rootEl;
}

// Evaluate a selector string (possibly containing `jsaD<N>z` symbolic-digit
// tokens) against an exact detached DOM tree rooted at `rootEl`.
// Returns `{ count, tags }` or `null` (conservative fallback).
function evaluateSelectorOnDetachedTree(rootEl, selectorStr) {
  if (!rootEl) return null;
  const list = parseSelectorList(selectorStr);
  if (!list) return null;

  // Iterative pre-order walk over strict descendants of `rootEl`.
  const matchedTags = [];
  const stack = [];
  for (let i = rootEl.children.length - 1; i >= 0; i--) {
    if (rootEl.children[i].type === 'element') stack.push(rootEl.children[i]);
  }
  while (stack.length > 0) {
    const el = stack.pop();
    const res = matchesSelectorList(el, rootEl, list);
    if (res === null) return null;
    if (res === true) matchedTags.push(el.tag);
    for (let i = el.children.length - 1; i >= 0; i--) {
      if (el.children[i].type === 'element') stack.push(el.children[i]);
    }
  }
  return { count: matchedTags.length, tags: matchedTags };
}

function stripLiveChildColSuffix(dc) {
  if (typeof dc !== 'string') return dc;
  if (dc.endsWith('.childNodes')) return dc.slice(0, -'.childNodes'.length);
  if (dc.endsWith('.children')) return dc.slice(0, -'.children'.length);
  return dc;
}

// WHATWG DOM §4.4 / HTML5 §13.4: compute the LIVE exact length and element
// interface for a `childNodes` (`NodeList`) or `children` (`HTMLCollection`)
// view of a tracked freshly-created detached `cel:` node from `state.heap`.
// Reads `state.heap` on demand so subsequent mutations to the parent node
// (`appendChild`, `innerHTML`, `textContent`, etc.) are always reflected live.
function liveDomCollectionInfo(state, v, db) {
  if (!v || v.kind !== D.V.OPAQUE || typeof v.domCell !== 'string' || !state || !state.heap) {
    return null;
  }
  const dc = v.domCell;
  let kind = null;
  let baseDc = null;
  if (dc.endsWith('.childNodes') && v.typeName === 'NodeList') {
    kind = 'childNodes';
    baseDc = dc.slice(0, -'.childNodes'.length);
  } else if (dc.endsWith('.children') && v.typeName === 'HTMLCollection') {
    kind = 'children';
    baseDc = dc.slice(0, -'.children'.length);
  } else {
    return null;
  }
  if (!baseDc.startsWith('celchild:cel:')) return null;
  const parentCid = baseDc.slice('celchild:'.length);
  D.noteAuxMetaRead(state.heap, parentCid, D.AUX_META_DOM_SUBTREE | D.AUX_META_IS_SUMMARY);
  const tc = D.overlayGet(state.heap, parentCid);
  if (!tc || tc.isSummary || !tc.meta || tc.meta.hasForeignChild || tc.meta.domChildCleared) {
    return null;
  }
  const dec = tc.meta.domExactChildren;
  if (!dec || dec.kind !== D.V.CONCRETE || typeof dec.value !== 'string') return null;
  if (dec.value === '') {
    return { length: 0, elemType: null };
  }
  const entries = dec.value.split('\n');
  let nodeCount = 0;
  let elemCount = 0;
  let allElems = true;
  let elemCountKnown = true;
  let singleTag = undefined;
  const recordElemTag = (tagStr) => {
    if (tagStr == null) { singleTag = null; return; }
    const tl = asciiLower(tagStr);
    if (singleTag === undefined) singleTag = tl;
    else if (singleTag !== tl) singleTag = null;
  };
  for (let i = 0; i < entries.length; i++) {
    const ent = entries[i];
    if (!ent) continue;
    if (ent === 'E') {
      nodeCount++;
      elemCount++;
      recordElemTag(null);
    } else if (ent === 'N') {
      nodeCount++;
      allElems = false;
      elemCountKnown = false;
    } else if (ent.startsWith('C:')) {
      const cid = ent.slice(2);
      D.noteAuxMetaRead(state.heap, cid, D.AUX_META_DOM_SUBTREE);
      const cc = D.overlayGet(state.heap, cid);
      const cTag = cc && cc.meta && cc.meta.domExactTag;
      if (!cTag || cTag.kind !== D.V.CONCRETE || typeof cTag.value !== 'string') return null;
      const tl = asciiLower(cTag.value);
      nodeCount++;
      if (tl === '#text' || tl === '#comment') {
        allElems = false;
      } else {
        elemCount++;
        recordElemTag(tl);
      }
    } else if (ent === 'H') {
      const htmlField = tc.fields && tc.fields.innerHTML;
      const mat = materializeSafeTemplateString(htmlField);
      if (!mat) return null;
      const pTagMeta = tc.meta.domExactTag;
      const ctxTag = (pTagMeta && pTagMeta.kind === D.V.CONCRETE && typeof pTagMeta.value === 'string')
        ? asciiLower(pTagMeta.value) : 'div';
      const parsed = parseHtml(mat.text, { context: ctxTag });
      if (!parsed || !Array.isArray(parsed.children)) return null;
      for (let ki = 0; ki < parsed.children.length; ki++) {
        const ch = parsed.children[ki];
        if (!ch) continue;
        nodeCount++;
        if (ch.type === 'element') {
          elemCount++;
          recordElemTag(ch.tag || null);
        } else {
          allElems = false;
        }
      }
    } else {
      return null;
    }
  }
  if (kind === 'children') {
    if (!elemCountKnown) return null;
    const elemType = elemCount > 0
      ? ((singleTag && db && db.tagMap && db.tagMap[singleTag]) || 'HTMLElement')
      : null;
    return { length: elemCount, elemType };
  }
  const elemType = (nodeCount > 0 && allElems)
    ? ((singleTag && db && db.tagMap && db.tagMap[singleTag]) || 'HTMLElement')
    : null;
  return { length: nodeCount, elemType };
}

module.exports = Object.freeze({
  HTML_CI_ATTRS,
  matchAttrValue,
  isEmptyAttrSelectorList,
  materializeSafeTemplateString,
  buildExactDetachedTree,
  evaluateSelectorOnDetachedTree,
  stripLiveChildColSuffix,
  liveDomCollectionInfo,
});

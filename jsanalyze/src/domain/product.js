// domain/product.js — Declarative Reduced Product Domain & Covariant Type Sets
//
// Centralizes EVERY auxiliary semantic facet carried by an abstract `Value`
// into a single declarative registry (`SEMANTIC_FACETS`) and provides uniform
// product-domain combinators (`mergeProductFacets`, `productFacetsLeq`,
// `attachProductFacets`) plus covariant nominal type-set helpers
// (`allTypeNames`, `withTypeNames`, `mergeTypeNames`).
//
// Pure data + pure functions; strictly iterative; zero catch clauses.

'use strict';

const { canonicalTypeName, typeLUB } = require('../typedb.js');
const { freezeSet } = require('../immutable.js');
const { V } = require('./kinds.js');
const { mergePositional, leqPositional } = require('./positional-facts.js');

// --- Shared empty frozen sentinels ----------------------------------------

const EMPTY_LABELS = freezeSet();
const EMPTY_IDS = Object.freeze([]);
const EMPTY_PROVENANCE = Object.freeze([]);
const EMPTY_TYPE_NAMES = freezeSet();

const UNDEFINED_CONCRETE = Object.freeze({
  kind: V.CONCRETE,
  value: undefined,
  typeName: 'undefined',
  provenance: EMPTY_PROVENANCE,
  labels: EMPTY_LABELS,
});

// --- Taint labels facet helpers -------------------------------------------

function freezeLabels(labels) {
  if (!labels) return EMPTY_LABELS;
  if (labels === EMPTY_LABELS) return labels;
  if (labels instanceof Set) {
    if (labels.size === 0) return EMPTY_LABELS;
    return freezeSet(labels);
  }
  if (Array.isArray(labels)) {
    if (labels.length === 0) return EMPTY_LABELS;
    return freezeSet(labels);
  }
  return EMPTY_LABELS;
}

function unionLabels(a, b) {
  const la = (a && a.labels) || EMPTY_LABELS;
  const lb = (b && b.labels) || EMPTY_LABELS;
  if (la.size === 0) return lb;
  if (lb.size === 0) return la;
  if (la === lb) return la;
  if (lb.size <= la.size) {
    let sub = true;
    for (const x of lb) if (!la.has(x)) { sub = false; break; }
    if (sub) return la;
  }
  if (la.size <= lb.size) {
    let sub = true;
    for (const x of la) if (!lb.has(x)) { sub = false; break; }
    if (sub) return lb;
  }
  const out = new Set(la);
  for (const x of lb) out.add(x);
  return freezeSet(out);
}

function labelsLeq(a, b) {
  const la = a && a.labels;
  if (!la || la.size === 0) return true;
  const lb = b && b.labels;
  if (!lb || lb.size === 0) return false;
  if (la === lb) return true;
  if (la.size > lb.size) return false;
  for (const l of la) {
    if (!lb.has(l)) return false;
  }
  return true;
}

function labelsEqual(a, b) {
  const la = a && a.labels;
  const lb = b && b.labels;
  const sa = la ? la.size : 0;
  const sb = lb ? lb.size : 0;
  if (sa !== sb) return false;
  if (sa === 0) return true;
  if (la === lb) return true;
  for (const x of la) if (!lb.has(x)) return false;
  return true;
}

// --- Assumption IDs facet helpers -----------------------------------------

function cmpIds(a, b) {
  if (a === b) return 0;
  if (typeof a === 'number' && typeof b === 'number') return a - b;
  return String(a) < String(b) ? -1 : 1;
}

function isSortedIds(arr) {
  for (let i = 1; i < arr.length; i++) {
    if (cmpIds(arr[i - 1], arr[i]) > 0) return false;
  }
  return true;
}

function unionAssumptionIds(a, b) {
  const ia = (a && a.assumptionIds) || null;
  const ib = (b && b.assumptionIds) || null;
  if (!ia || ia.length === 0) return ib || null;
  if (!ib || ib.length === 0) return ia || null;
  if (ia === ib) return ia;
  const al = ia.length;
  const bl = ib.length;
  if (al === 1 && bl === 1) {
    if (ia[0] === ib[0]) return ia;
    return cmpIds(ia[0], ib[0]) <= 0 ? [ia[0], ib[0]] : [ib[0], ia[0]];
  }
  if (isSortedIds(ia) && isSortedIds(ib)) {
    // Fast subset checks without allocation.
    let i = 0;
    let j = 0;
    let aHasExtra = false;
    let bHasExtra = false;
    while (i < al && j < bl) {
      const c = cmpIds(ia[i], ib[j]);
      if (c === 0) { i++; j++; }
      else if (c < 0) { aHasExtra = true; i++; }
      else { bHasExtra = true; j++; }
    }
    if (i < al) aHasExtra = true;
    if (j < bl) bHasExtra = true;
    if (!bHasExtra) return ia;
    if (!aHasExtra) return ib;
    const out = [];
    i = 0;
    j = 0;
    while (i < al && j < bl) {
      const c = cmpIds(ia[i], ib[j]);
      if (c === 0) {
        if (out.length === 0 || out[out.length - 1] !== ia[i]) out.push(ia[i]);
        i++;
        j++;
      } else if (c < 0) {
        if (out.length === 0 || out[out.length - 1] !== ia[i]) out.push(ia[i]);
        i++;
      } else {
        if (out.length === 0 || out[out.length - 1] !== ib[j]) out.push(ib[j]);
        j++;
      }
    }
    while (i < al) {
      if (out.length === 0 || out[out.length - 1] !== ia[i]) out.push(ia[i]);
      i++;
    }
    while (j < bl) {
      if (out.length === 0 || out[out.length - 1] !== ib[j]) out.push(ib[j]);
      j++;
    }
    return out;
  }
  const seen = new Set(ia);
  const out = ia.slice();
  for (let i = 0; i < bl; i++) {
    const id = ib[i];
    if (!seen.has(id)) { seen.add(id); out.push(id); }
  }
  out.sort(cmpIds);
  return out;
}

function idsSubsetSorted(aIds, bIds) {
  if (!aIds || aIds.length === 0) return true;
  if (aIds === bIds) return true;
  if (!bIds || aIds.length > bIds.length) return false;
  if (aIds.length === 1) return bIds.indexOf(aIds[0]) >= 0;
  let i = 0;
  let j = 0;
  const al = aIds.length;
  const bl = bIds.length;
  while (i < al && j < bl) {
    const c = cmpIds(aIds[i], bIds[j]);
    if (c === 0) { i++; j++; }
    else if (c > 0) { j++; }
    else break;
  }
  if (i === al) return true;
  for (; i < al; i++) {
    if (bIds.indexOf(aIds[i]) < 0) return false;
  }
  return true;
}

function arraysShallowEqual(a, b) {
  if (a === b) return true;
  if (!a || !b || a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

// --- Provenance facet helpers ---------------------------------------------

function freezeProvenance(p) {
  if (!p) return EMPTY_PROVENANCE;
  if (Array.isArray(p)) {
    if (p.length === 0) return EMPTY_PROVENANCE;
    if (Object.isFrozen(p)) return p;
    return Object.freeze(p.slice());
  }
  return Object.freeze([p]);
}

function mergeProvenance(a, b) {
  const pa = (a && a.provenance) || EMPTY_PROVENANCE;
  const pb = (b && b.provenance) || EMPTY_PROVENANCE;
  if (pa.length === 0) return pb;
  if (pb.length === 0) return pa;
  if (pa === pb) return pa;
  if (pb.length === 1) {
    const p1 = pb[0];
    for (let i = 0; i < pa.length; i++) {
      const p0 = pa[i];
      if (p0 === p1 || (p0 && p1 && p0.pos === p1.pos && p0.file === p1.file)) return pa;
    }
    const out = pa.slice();
    out.push(p1);
    return Object.freeze(out);
  }
  if (pa.length === 1) {
    const p0 = pa[0];
    let found = false;
    for (let i = 0; i < pb.length; i++) {
      const p1 = pb[i];
      if (p0 === p1 || (p0 && p1 && p0.pos === p1.pos && p0.file === p1.file)) { found = true; break; }
    }
    if (found) return pb;
    return Object.freeze([p0].concat(pb));
  }
  const seen = new Set();
  const out = [];
  for (let i = 0; i < pa.length; i++) {
    const p = pa[i];
    const k = p.pos + ':' + p.file;
    if (!seen.has(k)) { seen.add(k); out.push(p); }
  }
  let added = false;
  for (let i = 0; i < pb.length; i++) {
    const p = pb[i];
    const k = p.pos + ':' + p.file;
    if (!seen.has(k)) { seen.add(k); out.push(p); added = true; }
  }
  if (!added && out.length === pa.length && Object.isFrozen(pa)) return pa;
  return Object.freeze(out);
}

function mergeProvenanceMany(values) {
  const seen = new Set();
  const out = [];
  for (let vi = 0; vi < values.length; vi++) {
    const pv = values[vi] && values[vi].provenance;
    if (!pv || pv.length === 0) continue;
    for (let i = 0; i < pv.length; i++) {
      const p = pv[i];
      const k = p.pos + ':' + p.file;
      if (!seen.has(k)) { seen.add(k); out.push(p); }
    }
  }
  return out.length === 0 ? EMPTY_PROVENANCE : Object.freeze(out);
}

// Which values keep a `sanitizedFor` set: tainted ones, and untainted
// strings the lattice no longer knows the text of.
function carriesFacts(value, labels) {
  if (labels && labels.size > 0) return true;
  return !!(value && (value.kind === V.OPAQUE || value.kind === V.TOP));
}

function freezeSanitizedFor(s) {
  if (!s) return null;
  if (s instanceof Set) {
    if (s.size === 0) return null;
    return freezeSet(s);
  }
  if (Array.isArray(s)) {
    if (s.length === 0) return null;
    return freezeSet(s);
  }
  return null;
}

function mergeTaintFacts(a, b) {
  const hasLA = !!(a && a.labels && a.labels.size > 0);
  const hasLB = !!(b && b.labels && b.labels.size > 0);
  if (!hasLA && !hasLB) return null;
  if (hasLA && !hasLB) {
    return (a.sanitizedFor && a.sanitizedFor.size > 0) ? a.sanitizedFor : null;
  }
  if (!hasLA && hasLB) {
    return (b.sanitizedFor && b.sanitizedFor.size > 0) ? b.sanitizedFor : null;
  }
  const sa = a.sanitizedFor;
  const sb = b.sanitizedFor;
  if (!sa || sa.size === 0 || !sb || sb.size === 0) return null;
  if (sa === sb) return sa;
  const out = new Set();
  for (const x of sa) {
    if (sb.has(x)) out.add(x);
  }
  return out.size > 0 ? freezeSet(out) : null;
}

function mergeSanitizedFor(a, b, db) {
  const base = mergeTaintFacts(a, b);
  return mergePositional(a, b, base, db);
}

function sanitizedForEqual(sa, sb) {
  const aEmpty = !sa || sa.size === 0;
  const bEmpty = !sb || sb.size === 0;
  if (aEmpty && bEmpty) return true;
  if (aEmpty !== bEmpty) return false;
  if (sa === sb) return true;
  if (sa.size !== sb.size) return false;
  for (const x of sa) if (!sb.has(x)) return false;
  return true;
}

function sanitizedForLeq(a, b, db) {
  if (!leqPositional(a, b, db)) return false;
  // If `a` carries no taint labels, `a` can fire on zero sinks,
  // so it is below `b` regardless of `b.sanitizedFor`.
  if (!a || !a.labels || a.labels.size === 0) return true;
  const sb = b && b.sanitizedFor;
  if (!sb || sb.size === 0) return true;
  const sa = a.sanitizedFor;
  if (!sa || sa.size === 0) return false;
  if (sa === sb) return true;
  if (sb.size > sa.size) return false;
  for (const x of sb) {
    if (!sa.has(x)) return false;
  }
  return true;
}

// --- Covariant nominal type sets ------------------------------------------
//
// `v.typeName` remains the primary nominal TypeDB type for full backwards
// compatibility. `v.typeNames` is an optional frozen Set<string> preserving
// ALL nominal types merged into `v` (e.g. widening `HTMLScriptElement` +
// `HTMLElement` keeps `typeName: 'HTMLElement'` AND `typeNames:
// Set{'HTMLElement', 'HTMLScriptElement'}` so subtype sinks are never lost).

function typeChainIncludes(db, typeName, ctorName) {
  if (!typeName || !ctorName) return false;
  if (typeName === ctorName) return true;
  if (!db || !db.types) return false;
  const seen = new Set();
  let cur = typeName;
  while (cur && !seen.has(cur)) {
    seen.add(cur);
    if (cur === ctorName) return true;
    if (!Object.prototype.hasOwnProperty.call(db.types, cur)) return false;
    const desc = db.types[cur];
    if (!desc) return false;
    if (desc.interfaces) {
      for (let i = 0; i < desc.interfaces.length; i++) {
        if (desc.interfaces[i] === ctorName) return true;
      }
    }
    cur = desc.extends || null;
  }
  return false;
}

function typeNameToTypeof(typeName, db) {
  if (!typeName || typeof typeName !== 'string') return null;
  const cn = canonicalTypeName(typeName);
  if (cn === 'String')    return 'string';
  if (cn === 'Number')    return 'number';
  if (cn === 'Boolean')   return 'boolean';
  if (cn === 'undefined') return 'undefined';
  if (cn === 'Function')  return 'function';
  if (cn === 'BigInt' || cn === 'bigint') return 'bigint';
  if (cn === 'Symbol' || cn === 'symbol') return 'symbol';
  if (cn === 'null')      return 'object';
  if (cn === 'unknown' || cn === 'any') return null;
  if (cn.startsWith('class:')) return 'function';
  if (db && db.types) {
    if (Object.prototype.hasOwnProperty.call(db.types, cn)) {
      const td = db.types[cn];
      if (td && (td.call || td.construct)) return 'function';
      return 'object';
    }
    if (cn.startsWith('Global')) {
      return (cn === 'GlobalMath' || cn === 'GlobalJSON' || cn === 'GlobalReflect' || cn === 'GlobalIntl') ? 'object' : 'function';
    }
    if (cn === 'Object' || cn === 'Array' || cn === 'RegExp' ||
        cn === 'Date' || cn === 'Map' || cn === 'Set' ||
        cn === 'Error' || cn === 'Promise') {
      return 'object';
    }
    return null;
  }
  if (cn.startsWith('Global')) {
    return (cn === 'GlobalMath' || cn === 'GlobalJSON' || cn === 'GlobalReflect') ? 'object' : 'function';
  }
  return 'object';
}

function isPrimitiveTypeName(tn) {
  const cn = canonicalTypeName(tn);
  return cn === 'String' || cn === 'Number' || cn === 'Boolean' ||
         cn === 'undefined' || cn === 'null' ||
         cn === 'BigInt' || cn === 'bigint' ||
         cn === 'Symbol' || cn === 'symbol';
}

function hasTypeInDB(db, name) {
  return !!(db && db.types && typeof name === 'string' &&
    Object.prototype.hasOwnProperty.call(db.types, name));
}

function normalizeTypeNamesInput(names) {
  if (!names) return null;
  const out = new Set();
  if (typeof names === 'string') {
    const cn = canonicalTypeName(names);
    if (cn) out.add(cn);
  } else if (names instanceof Set || Array.isArray(names)) {
    for (const n of names) {
      if (typeof n === 'string' && n.length > 0) {
        const cn = canonicalTypeName(n) || n;
        out.add(cn);
      }
    }
  }
  return out.size > 0 ? out : null;
}

const SINGLETON_TYPE_SETS = new Map();
function singletonTypeSet(name) {
  let s = SINGLETON_TYPE_SETS.get(name);
  if (!s) {
    s = freezeSet([name]);
    SINGLETON_TYPE_SETS.set(name, s);
  }
  return s;
}

// Return a frozen ReadonlySet<string> of EVERY nominal type carried by `v`.
// Strictly iterative across Disjuncts.
function allTypeNames(v) {
  if (!v || v.kind === V.BOTTOM || v.kind === V.TOP) return EMPTY_TYPE_NAMES;
  if (v.kind === V.DISJUNCT) {
    if (v.typeNames && v.typeNames.size > 0) return v.typeNames;
    const acc = new Set();
    const stack = [v];
    while (stack.length > 0) {
      const cur = stack.pop();
      if (!cur || cur.kind === V.BOTTOM || cur.kind === V.TOP) continue;
      if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
        continue;
      }
      if (cur.typeName) acc.add(cur.typeName);
      if (cur.typeNames && cur.typeNames.size > 0) {
        for (const t of cur.typeNames) acc.add(t);
      }
    }
    if (acc.size === 0) return EMPTY_TYPE_NAMES;
    if (acc.size === 1) { for (const t of acc) return singletonTypeSet(t); }
    return freezeSet(acc);
  }
  if (v.typeNames && v.typeNames.size > 0) {
    if (!v.typeName || v.typeNames.has(v.typeName)) return v.typeNames;
    const combined = new Set(v.typeNames);
    combined.add(v.typeName);
    return freezeSet(combined);
  }
  if (v.typeName) {
    return singletonTypeSet(v.typeName);
  }
  return EMPTY_TYPE_NAMES;
}

function setEquals(sa, sb) {
  if (sa === sb) return true;
  if (!sa || !sb || sa.size !== sb.size) return false;
  for (const x of sa) if (!sb.has(x)) return false;
  return true;
}

function withTypeNames(v, names) {
  if (!v || v.kind === V.BOTTOM || v.kind === V.TOP) return v;
  const norm = normalizeTypeNamesInput(names);
  if (v.typeName) {
    const primary = canonicalTypeName(v.typeName) || v.typeName;
    if (!norm) {
      if (!v.typeNames) return v;
      const copy = Object.assign({}, v);
      delete copy.typeNames;
      return Object.freeze(copy);
    }
    norm.add(primary);
    if (norm.size === 1 && norm.has(primary)) {
      if (!v.typeNames) return v;
      const copy = Object.assign({}, v);
      delete copy.typeNames;
      return Object.freeze(copy);
    }
  }
  if (!norm || norm.size === 0) {
    if (!v.typeNames) return v;
    const copy = Object.assign({}, v);
    delete copy.typeNames;
    return Object.freeze(copy);
  }
  if (v.typeNames && setEquals(v.typeNames, norm)) return v;
  const copy = Object.assign({}, v);
  copy.typeNames = norm.size === 1 ? singletonTypeSet(norm.values().next().value) : freezeSet(norm);
  return Object.freeze(copy);
}

// Compute the covariant nominal type set merging `a` and `b`.
// When `db` is supplied and both carry distinct `typeName`s with a common
// TypeDB ancestor, the LUB supertype is also included so both the common
// supertype and every concrete subtype are preserved.
function mergeTypeNames(a, b, db) {
  if (a && b && a.kind !== V.DISJUNCT && b.kind !== V.DISJUNCT &&
      !a.typeNames && !b.typeNames && a.typeName === b.typeName) {
    return a.typeName ? singletonTypeSet(a.typeName) : EMPTY_TYPE_NAMES;
  }
  const ta = allTypeNames(a);
  const tb = allTypeNames(b);
  const typeDB = (db && db.types) ? db : ((db && db.typeDB) ? db.typeDB : null);
  let lub = null;
  if (typeDB && a && b && a.typeName && b.typeName && a.typeName !== b.typeName) {
    lub = typeLUB(typeDB, a.typeName, b.typeName);
  }
  if (ta.size === 0 && tb.size === 0 && !lub) return EMPTY_TYPE_NAMES;
  if (ta.size === 0 && !lub) return tb;
  if (tb.size === 0 && !lub) return ta;
  if (ta === tb && (!lub || ta.has(lub))) return ta;
  if ((!lub || ta.has(lub)) && tb.size <= ta.size) {
    let sub = true;
    for (const t of tb) if (!ta.has(t)) { sub = false; break; }
    if (sub) return ta;
  }
  if ((!lub || tb.has(lub)) && ta.size <= tb.size) {
    let sub = true;
    for (const t of ta) if (!tb.has(t)) { sub = false; break; }
    if (sub) return tb;
  }
  const out = new Set(ta);
  for (const t of tb) out.add(t);
  if (lub) out.add(lub);
  return freezeSet(out);
}

// Product-lattice ordering on (primary typeName, covariant typeNames):
//   a ⊑ b iff:
//     1. Primary type: on OPAQUE, untyped never subsumes typed, and
//        a.typeName === b.typeName or typeChainIncludes(db, a.typeName, b.typeName).
//     2. Covariant set: if `a.typeNames` is present, `a.typeNames ⊆ b.typeNames`.
function typeNamesLeq(a, b, db) {
  if (a.kind === V.OPAQUE && b.kind === V.OPAQUE) {
    if (a.typeName && !b.typeName) return false;
    if (b.typeName && a.typeName !== b.typeName) {
      if (!(db && a.typeName && typeChainIncludes(db, a.typeName, b.typeName))) return false;
    }
  }
  const sa = a.typeNames;
  if (!sa || sa.size === 0) return true;
  const sb = b.typeNames;
  if (!sb || sa.size > sb.size) return false;
  if (sa === sb) return true;
  for (const t of sa) {
    if (!sb.has(t)) return false;
  }
  return true;
}

// --- Formula & strPattern facet helpers -----------------------------------

function formulaHasSym(f) {
  if (!f || !f.sorts) return false;
  for (const _ in f.sorts) return true;
  return false;
}

function valueFormula(value) {
  if (!value) return null;
  if (value.formula) return value.formula;
  return null;
}

function mergeStrPattern(a, b, mode) {
  const spa = a && a.strPattern;
  const spb = b && b.strPattern;
  if (!spa || !spb) return null;
  if (spa === spb) return spa;

  const pa = spa.prefix || '';
  const pb = spb.prefix || '';
  let preLen = 0;
  const maxPre = Math.min(pa.length, pb.length);
  while (preLen < maxPre && pa.charCodeAt(preLen) === pb.charCodeAt(preLen)) preLen++;
  const prefix = pa.slice(0, preLen);

  const sa = spa.suffix || '';
  const sb = spb.suffix || '';
  let sufLen = 0;
  const maxSuf = Math.min(sa.length, sb.length);
  while (sufLen < maxSuf &&
         sa.charCodeAt(sa.length - 1 - sufLen) === sb.charCodeAt(sb.length - 1 - sufLen)) {
    sufLen++;
  }
  const suffix = sufLen > 0 ? sa.slice(sa.length - sufLen) : '';

  // Optional `contains` substring intersection.
  let contains = null;
  if (spa.contains && spb.contains) {
    const bList = Array.isArray(spb.contains) ? spb.contains : Array.from(spb.contains);
    const bSet = new Set(bList);
    const inter = [];
    const aList = Array.isArray(spa.contains) ? spa.contains : Array.from(spa.contains);
    for (let i = 0; i < aList.length; i++) {
      if (bSet.has(aList[i])) inter.push(aList[i]);
    }
    if (inter.length > 0) contains = Object.freeze(inter);
  }

  // Optional length interval lattice (`exactLength`, `minLength`, `maxLength`).
  const aHasLen = spa.exactLength !== undefined || spa.minLength !== undefined || spa.maxLength !== undefined;
  const bHasLen = spb.exactLength !== undefined || spb.minLength !== undefined || spb.maxLength !== undefined;
  let exactLength;
  let minLength;
  let maxLength;
  if (aHasLen && bHasLen) {
    const aMin = spa.exactLength !== undefined ? spa.exactLength : (spa.minLength !== undefined ? spa.minLength : 0);
    const bMin = spb.exactLength !== undefined ? spb.exactLength : (spb.minLength !== undefined ? spb.minLength : 0);
    const aMax = spa.exactLength !== undefined ? spa.exactLength : (spa.maxLength !== undefined ? spa.maxLength : Number.POSITIVE_INFINITY);
    const bMax = spb.exactLength !== undefined ? spb.exactLength : (spb.maxLength !== undefined ? spb.maxLength : Number.POSITIVE_INFINITY);
    let mLo;
    let mHi;
    if (mode === 'widen') {
      mLo = bMin < aMin ? 0 : aMin;
      mHi = bMax > aMax ? Number.POSITIVE_INFINITY : aMax;
    } else {
      mLo = Math.min(aMin, bMin);
      mHi = Math.max(aMax, bMax);
    }
    if (mLo === mHi && Number.isFinite(mLo)) {
      exactLength = mLo;
    } else {
      if (mLo > 0) minLength = mLo;
      if (Number.isFinite(mHi)) maxLength = mHi;
    }
  }

  const exactWrap = !!(spa.exactWrap && spb.exactWrap && pa === pb && sa === sb && (prefix || suffix));
  if (!prefix && !suffix && !contains && exactLength === undefined && minLength === undefined && maxLength === undefined) {
    return null;
  }
  const out = { prefix, suffix };
  if (exactWrap) out.exactWrap = true;
  if (contains) out.contains = contains;
  if (exactLength !== undefined) out.exactLength = exactLength;
  if (minLength !== undefined) out.minLength = minLength;
  if (maxLength !== undefined) out.maxLength = maxLength;
  return Object.freeze(out);
}

function stringSatisfiesStrPattern(s, spb) {
  const bp = spb.prefix || '';
  const bs = spb.suffix || '';
  if (bp && !s.startsWith(bp)) return false;
  if (bs && !s.endsWith(bs)) return false;
  if (spb.exactWrap && s.length < bp.length + bs.length) return false;
  if (spb.contains) {
    for (const sub of spb.contains) {
      if (s.indexOf(sub) < 0) return false;
    }
  }
  if (spb.exactLength !== undefined && s.length !== spb.exactLength) return false;
  if (spb.minLength !== undefined && s.length < spb.minLength) return false;
  if (spb.maxLength !== undefined && s.length > spb.maxLength) return false;
  return true;
}

function strPatternLeq(a, b) {
  const spb = b && b.strPattern;
  if (!spb) return true;
  const bp = spb.prefix || '';
  const bs = spb.suffix || '';
  const hasBContains = !!(spb.contains && (Array.isArray(spb.contains) ? spb.contains.length > 0 : spb.contains.size > 0));
  const hasBLen = spb.exactLength !== undefined || spb.minLength !== undefined || spb.maxLength !== undefined;
  if (!bp && !bs && !hasBContains && !hasBLen) return true;

  const spa = a && a.strPattern;
  if (!spa) {
    if (a && a.kind === V.CONCRETE && typeof a.value === 'string') {
      return stringSatisfiesStrPattern(a.value, spb);
    }
    if (a && a.kind === V.ONE_OF && a.typeName === 'string' && Array.isArray(a.values) && a.values.length > 0) {
      for (let i = 0; i < a.values.length; i++) {
        if (typeof a.values[i] !== 'string' || !stringSatisfiesStrPattern(a.values[i], spb)) return false;
      }
      return true;
    }
    return false;
  }
  if (spa === spb) return true;
  const ap = spa.prefix || '';
  const as = spa.suffix || '';
  if (spb.exactWrap && (!spa.exactWrap || ap !== bp || as !== bs)) return false;
  if (bp && !ap.startsWith(bp)) return false;
  if (bs && !as.endsWith(bs)) return false;
  if (hasBContains) {
    const aContains = spa.contains ? new Set(spa.contains) : null;
    for (const sub of spb.contains) {
      if (!(aContains && aContains.has(sub)) && ap.indexOf(sub) < 0 && as.indexOf(sub) < 0) {
        return false;
      }
    }
  }
  if (hasBLen) {
    const bMin = spb.exactLength !== undefined ? spb.exactLength : (spb.minLength !== undefined ? spb.minLength : 0);
    const bMax = spb.exactLength !== undefined ? spb.exactLength : (spb.maxLength !== undefined ? spb.maxLength : Number.POSITIVE_INFINITY);
    const aMin = spa.exactLength !== undefined ? spa.exactLength : (spa.minLength !== undefined ? spa.minLength : Math.max(ap.length, as.length));
    const aMax = spa.exactLength !== undefined ? spa.exactLength : (spa.maxLength !== undefined ? spa.maxLength : Number.POSITIVE_INFINITY);
    if (aMin < bMin || aMax > bMax) return false;
  }
  return true;
}

// --- BlobInfo, BoundCall, RefinedProps facet helpers ----------------------

function mergeBlobInfo(a, b) {
  const ba = a && a.blobInfo;
  const bb = b && b.blobInfo;
  if (!ba && !bb) return null;
  if (ba && bb) {
    if (ba === bb) return ba;
    if (ba.kind === bb.kind) {
      const cf = (ba.contentFormula && bb.contentFormula &&
          ba.contentFormula.expr === bb.contentFormula.expr)
        ? ba.contentFormula
        : null;
      return Object.freeze({ kind: ba.kind, contentFormula: cf });
    }
    return Object.freeze({ kind: 'unknown', contentFormula: null });
  }
  if (ba && a.labels && a.labels.size > 0 && !(b && b.labels && b.labels.size > 0)) {
    return ba;
  }
  if (bb && b.labels && b.labels.size > 0 && !(a && a.labels && a.labels.size > 0)) {
    return bb;
  }
  return null;
}

function mergeBoundCall(a, b, combineVal) {
  const ba = a && a.boundCall;
  const bb = b && b.boundCall;
  if (!ba && !bb) return null;
  if (!ba) return bb;
  if (!bb) return ba;
  if (ba === bb) return ba;
  const comb = combineVal || ((x) => x);
  const aArgs = ba.args || EMPTY_IDS;
  const bArgs = bb.args || EMPTY_IDS;
  const maxArgs = Math.max(aArgs.length, bArgs.length);
  const argsJ = new Array(maxArgs);
  for (let i = 0; i < maxArgs; i++) {
    const xa = i < aArgs.length ? aArgs[i] : UNDEFINED_CONCRETE;
    const xb = i < bArgs.length ? bArgs[i] : UNDEFINED_CONCRETE;
    argsJ[i] = xa === xb ? xa : comb(xa, xb);
  }
  return Object.freeze({
    target: ba.target === bb.target ? ba.target : comb(ba.target, bb.target),
    thisArg: (ba.thisArg && bb.thisArg)
      ? (ba.thisArg === bb.thisArg ? ba.thisArg : comb(ba.thisArg, bb.thisArg))
      : (ba.thisArg || bb.thisArg || null),
    args: Object.freeze(argsJ),
  });
}

function mergeRefinedProps(a, b, combineVal) {
  const ra = a && a.refinedProps;
  const rb = b && b.refinedProps;
  if (!ra || !rb) return null;
  if (ra === rb) return ra;
  const comb = combineVal || ((x) => x);
  const out = Object.create(null);
  let count = 0;
  for (const k in ra) {
    if (!Object.prototype.hasOwnProperty.call(rb, k)) continue;
    const va = ra[k];
    const vb = rb[k];
    out[k] = va === vb ? va : comb(va, vb);
    count++;
  }
  return count > 0 ? Object.freeze(out) : null;
}

// --- Declarative SEMANTIC_FACETS registry ---------------------------------
//
// Every auxiliary semantic facet attached to a Value is declared here once.
// `mergeProductFacets`, `productFacetsLeq`, and `attachProductFacets` are
// strictly driven by this registry so join, widen, disjunct, dedup, and leq
// can never drift out of sync or drop a facet.

function makeIdentityFacet(name, scope, checkLeqOnOpaque) {
  return Object.freeze({
    name,
    kind: 'identity',
    scope,
    merge(a, b) {
      const va = a && a[name];
      const vb = b && b[name];
      return (va && vb && va === vb) ? va : null;
    },
    leq(a, b) {
      if (!checkLeqOnOpaque) return true;
      const vb = b && b[name];
      if (!vb) return true;
      return (a && a[name]) === vb;
    },
    attach(out, val) {
      if (val) {
        if (out[name] === val) return false;
        out[name] = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, name)) {
        delete out[name];
        return true;
      }
      return false;
    },
  });
}

function makeMustFlagFacet(name) {
  return Object.freeze({
    name,
    kind: 'must-flag',
    scope: 'meta-only',
    merge(a, b) {
      return !!(a && a[name] && b && b[name]);
    },
    leq() {
      return true;
    },
    attach(out, val) {
      if (val) {
        if (out[name] === true) return false;
        out[name] = true;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, name)) {
        delete out[name];
        return true;
      }
      return false;
    },
  });
}

function makeRecursiveValueFacet(name) {
  return Object.freeze({
    name,
    kind: 'recursive-val',
    scope: 'opaque',
    merge(a, b, _mode, _db, combineVal) {
      const va = a && a[name];
      const vb = b && b[name];
      if (!va && !vb) return null;
      if (va && vb) {
        if (va === vb) return va;
        return combineVal ? combineVal(va, vb) : va;
      }
      return va || vb;
    },
    leq(a, b, db, leqVal) {
      const va = a && a[name];
      if (!va) return true;
      const vb = b && b[name];
      if (!vb) return false;
      if (va === vb) return true;
      return leqVal ? !!leqVal(va, vb, db) : false;
    },
    attach(out, val) {
      if (val) {
        if (out[name] === val) return false;
        out[name] = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, name)) {
        delete out[name];
        return true;
      }
      return false;
    },
  });
}

const SEMANTIC_FACETS = Object.freeze({
  // Order note: `labels` precedes `sanitizedFor` so `attachProductFacets`
  // evaluates `carriesFacts(out, out.labels)` against the merged label set.
  labels: Object.freeze({
    name: 'labels',
    kind: 'join-set',
    scope: 'all',
    merge(a, b) { return unionLabels(a, b); },
    leq(a, b) { return labelsLeq(a, b); },
    attach(out, val) {
      const next = freezeLabels(val);
      if (out.labels === next) return false;
      out.labels = next;
      return true;
    },
  }),

  sanitizedFor: Object.freeze({
    name: 'sanitizedFor',
    kind: 'meet-set',
    scope: 'all',
    merge(a, b, _mode, db) { return mergeSanitizedFor(a, b, db); },
    leq(a, b, db) { return sanitizedForLeq(a, b, db); },
    attach(out, val) {
      const san = freezeSanitizedFor(val);
      if (san && carriesFacts(out, out.labels)) {
        if (out.sanitizedFor === san) return false;
        out.sanitizedFor = san;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'sanitizedFor')) {
        delete out.sanitizedFor;
        return true;
      }
      return false;
    },
  }),

  typeNames: Object.freeze({
    name: 'typeNames',
    kind: 'covariant-types',
    scope: 'opaque-or-object',
    merge(a, b, _mode, db) { return mergeTypeNames(a, b, db); },
    leq(a, b, db) { return typeNamesLeq(a, b, db); },
    attach(out, val) {
      if (out.kind === V.TOP || out.kind === V.BOTTOM) {
        if (Object.prototype.hasOwnProperty.call(out, 'typeNames')) {
          delete out.typeNames;
          return true;
        }
        return false;
      }
      if (!val || (val instanceof Set && val.size === 0) || (Array.isArray(val) && val.length === 0)) {
        if (Object.prototype.hasOwnProperty.call(out, 'typeNames')) {
          delete out.typeNames;
          return true;
        }
        return false;
      }
      // Fast path for already-canonical singleton Set (avoids `new Set()` allocation
      // on the common case where `a` and `b` share the same primary `typeName`).
      if (val instanceof Set && val.size === 1 && out.typeName) {
        let only = null;
        for (const t of val) { only = t; break; }
        if (only === out.typeName ||
            (canonicalTypeName(only) || only) === (canonicalTypeName(out.typeName) || out.typeName)) {
          if (Object.prototype.hasOwnProperty.call(out, 'typeNames')) {
            delete out.typeNames;
            return true;
          }
          return false;
        }
      }
      if (val instanceof Set && out.typeNames === val) return false;
      const norm = normalizeTypeNamesInput(val);
      if (!norm || norm.size === 0) {
        if (Object.prototype.hasOwnProperty.call(out, 'typeNames')) {
          delete out.typeNames;
          return true;
        }
        return false;
      }
      // Canonical normal form: omit `typeNames` when it carries only the
      // value's own single `typeName`.
      if (norm.size === 1 && out.typeName) {
        const primary = canonicalTypeName(out.typeName) || out.typeName;
        if (norm.has(out.typeName) || norm.has(primary)) {
          if (Object.prototype.hasOwnProperty.call(out, 'typeNames')) {
            delete out.typeNames;
            return true;
          }
          return false;
        }
      }
      if (out.typeNames && setEquals(out.typeNames, norm)) return false;
      out.typeNames = norm.size === 1 ? singletonTypeSet(norm.values().next().value) : freezeSet(norm);
      return true;
    },
  }),

  assumptionIds: Object.freeze({
    name: 'assumptionIds',
    kind: 'join-set',
    scope: 'id-bearing',
    merge(a, b) { return unionAssumptionIds(a, b); },
    leq(a, b) { return idsSubsetSorted(a && a.assumptionIds, b && b.assumptionIds); },
    attach(out, val) {
      if (!val || val.length === 0) {
        if (out.kind === V.OPAQUE || out.kind === V.TOP || out.kind === V.BOUND_METHOD ||
            out.kind === V.KEY_LIST || out.kind === V.DISJUNCT) {
          if (out.assumptionIds && out.assumptionIds.length === 0) return false;
          out.assumptionIds = EMPTY_IDS;
          return true;
        }
        return false;
      }
      const existing = out.assumptionIds;
      if (existing && arraysShallowEqual(existing, val)) return false;
      out.assumptionIds = Object.isFrozen(val) ? val : Object.freeze(val.slice());
      return true;
    },
  }),

  provenance: Object.freeze({
    name: 'provenance',
    kind: 'join-set',
    scope: 'meta-only',
    merge(a, b) { return mergeProvenance(a, b); },
    leq() { return true; },
    attach(out, val) {
      const next = freezeProvenance(val);
      if (out.provenance === next) return false;
      out.provenance = next;
      return true;
    },
  }),

  formula: Object.freeze({
    name: 'formula',
    kind: 'identity',
    scope: 'meta-only',
    merge(a, b) {
      if (a && a.formula && b && b.formula && a.formula.expr === b.formula.expr) {
        return (a.formula.witnessOnly || b.formula.witnessOnly)
          ? (a.formula.witnessOnly ? a.formula : b.formula)
          : a.formula;
      }
      return null;
    },
    leq() { return true; },
    attach(out, val) {
      if (val) {
        if (out.formula === val) return false;
        out.formula = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'formula')) {
        delete out.formula;
        return true;
      }
      return false;
    },
  }),

  strPattern: Object.freeze({
    name: 'strPattern',
    kind: 'lcp-lcs',
    scope: 'opaque',
    merge(a, b, mode) { return mergeStrPattern(a, b, mode); },
    leq(a, b) { return strPatternLeq(a, b); },
    attach(out, val) {
      if (val) {
        if (out.strPattern === val) return false;
        out.strPattern = Object.isFrozen(val) ? val : Object.freeze(Object.assign({}, val));
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'strPattern')) {
        delete out.strPattern;
        return true;
      }
      return false;
    },
  }),

  entityId: Object.freeze({
    name: 'entityId',
    kind: 'identity',
    scope: 'opaque',
    merge(a, b) {
      return (a && a.entityId && b && b.entityId && a.entityId === b.entityId) ? a.entityId : null;
    },
    leq(a, b) {
      return ((a && a.entityId) || null) === ((b && b.entityId) || null);
    },
    attach(out, val) {
      if (val) {
        if (out.entityId === val) return false;
        out.entityId = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'entityId')) {
        delete out.entityId;
        return true;
      }
      return false;
    },
  }),

  domCell:        makeIdentityFacet('domCell', 'opaque', true),
  globalName:     makeIdentityFacet('globalName', 'opaque', true),
  innerType:      makeIdentityFacet('innerType', 'opaque', true),
  elemTypes:      makeIdentityFacet('elemTypes', 'opaque', true),
  prototypeTag:   makeIdentityFacet('prototypeTag', 'opaque', true),
  symbolName:     makeIdentityFacet('symbolName', 'opaque', true),
  singletonKeyId: makeIdentityFacet('singletonKeyId', 'opaque', true),
  freshRandom:    makeMustFlagFacet('freshRandom'),
  freshExpando:   makeMustFlagFacet('freshExpando'),

  boundCall: Object.freeze({
    name: 'boundCall',
    kind: 'custom',
    scope: 'meta-only',
    merge(a, b, _mode, _db, combineVal) { return mergeBoundCall(a, b, combineVal); },
    leq() { return true; },
    attach(out, val) {
      if (val) {
        if (out.boundCall === val) return false;
        out.boundCall = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'boundCall')) {
        delete out.boundCall;
        return true;
      }
      return false;
    },
  }),

  jsonDecoded: Object.freeze({
    name: 'jsonDecoded',
    kind: 'must-flag',
    scope: 'opaque',
    merge(a, b) {
      return !!(a && a.jsonDecoded && b && b.jsonDecoded);
    },
    leq(a, b) {
      if (!b || !b.jsonDecoded) return true;
      return !!(a && a.jsonDecoded);
    },
    attach(out, val) {
      if (val) {
        if (out.jsonDecoded === true) return false;
        out.jsonDecoded = true;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'jsonDecoded')) {
        delete out.jsonDecoded;
        return true;
      }
      return false;
    },
  }),
  // Closed under non-Symbol property access on JSON-decoded Object/Array/Function
  // values when Object/Array/Function prototypes hold no exotic non-JSON values:
  // `{ undefined, null, boolean, number, string, plain Object, Array, Function }`.
  jsonOrProto: Object.freeze({
    name: 'jsonOrProto',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      if (!((a && (a.jsonDecoded || a.jsonOrProto)) || (b && (b.jsonDecoded || b.jsonOrProto)))) return false;
      const ok = (v) => {
        if (!v || v.kind === 'bottom') return true;
        if (v.jsonDecoded || v.jsonOrProto) return true;
        if (v.kind === 'concrete') return v.value === null || (typeof v.value !== 'object' && typeof v.value !== 'function');
        if (v.kind === 'interval' || v.kind === 'strPattern') return true;
        if (v.kind === 'oneOf' && Array.isArray(v.values)) {
          return v.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
        }
        if (v.kind === 'opaque' && (
            v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
            v.typeName === 'Function' || v.typeName === 'GlobalObjectCtor' || v.typeName === 'GlobalArrayCtor')) {
          return true;
        }
        return false;
      };
      return ok(a) && ok(b);
    },
    leq(a, b) {
      if (!b || !b.jsonOrProto) return true;
      if (!a || a.kind === 'bottom') return true;
      if (a.jsonDecoded || a.jsonOrProto) return true;
      if (a.kind === 'concrete') return a.value === null || (typeof a.value !== 'object' && typeof a.value !== 'function');
      if (a.kind === 'interval' || a.kind === 'strPattern') return true;
      if (a.kind === 'oneOf' && Array.isArray(a.values)) {
        return a.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
      }
      if (a.kind === 'opaque' && (
          a.typeName === 'String' || a.typeName === 'Number' || a.typeName === 'Boolean' ||
          a.typeName === 'Function' || a.typeName === 'GlobalObjectCtor' || a.typeName === 'GlobalArrayCtor')) {
        return true;
      }
      return false;
    },
    attach(out, val) {
      if (val) {
        if (out.jsonOrProto === true) return false;
        out.jsonOrProto = true;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'jsonOrProto')) {
        delete out.jsonOrProto;
        return true;
      }
      return false;
    },
  }),
  // Non-null proof for untyped Opaque values (e.g. from `x !== null`,
  // `x != null`, `if (x)`, or `typeof x !== "object"`). Canonicalized to
  // `V.OPAQUE && !out.typeName` since typed Opaque and other kinds are already
  // known non-null or track null concretely.
  notNull: Object.freeze({
    name: 'notNull',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const ok = (v) => {
        if (!v || v.kind === V.BOTTOM) return true;
        if (v.kind === V.TOP) return false;
        if (v.kind === V.CONCRETE) return v.value !== null;
        if (v.kind === V.ONE_OF) return Array.isArray(v.values) && v.values.every(x => x !== null);
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === V.OPAQUE) return !!(v.notNull || v.typeName || v.boundCall || v.domCell || v.strPattern);
        return true;
      };
      return ok(a) && ok(b);
    },
    leq(a, b) {
      if (!b || !b.notNull) return true;
      const ok = (v) => {
        if (!v || v.kind === V.BOTTOM) return true;
        if (v.kind === V.TOP) return false;
        if (v.kind === V.CONCRETE) return v.value !== null;
        if (v.kind === V.ONE_OF) return Array.isArray(v.values) && v.values.every(x => x !== null);
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === V.OPAQUE) return !!(v.notNull || v.typeName || v.boundCall || v.domCell || v.strPattern);
        return true;
      };
      return ok(a);
    },
    attach(out, val) {
      if (val && out.kind === V.OPAQUE && !out.typeName) {
        if (out.notNull === true) return false;
        out.notNull = true;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'notNull')) {
        delete out.notNull;
        return true;
      }
      return false;
    },
  }),
  // Non-Array proof for untyped or Object-typed Opaque values (ECMA-262 §23.1.2.2
  // `Array.isArray(x) === false`). Canonicalized to `V.OPAQUE && (!typeName || typeName === 'Object')`.
  notArray: Object.freeze({
    name: 'notArray',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const ok = (v) => {
        if (!v || v.kind === V.BOTTOM) return true;
        if (v.kind === V.TOP || v.kind === V.KEY_LIST) return false;
        if (v.kind === V.CONCRETE || v.kind === V.ONE_OF || v.kind === V.INTERVAL ||
            v.kind === V.STR_PATTERN || v.kind === V.CLOSURE || v.kind === V.BOUND_METHOD) {
          return true;
        }
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === V.OPAQUE) {
          return !!(v.notArray || (v.typeName && v.typeName !== 'Object' && v.typeName !== 'Array' && v.typeName !== 'Proxy'));
        }
        return false;
      };
      return ok(a) && ok(b);
    },
    leq(a, b) {
      if (!b || !b.notArray) return true;
      const ok = (v) => {
        if (!v || v.kind === V.BOTTOM) return true;
        if (v.kind === V.TOP || v.kind === V.KEY_LIST) return false;
        if (v.kind === V.CONCRETE || v.kind === V.ONE_OF || v.kind === V.INTERVAL ||
            v.kind === V.STR_PATTERN || v.kind === V.CLOSURE || v.kind === V.BOUND_METHOD) {
          return true;
        }
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === V.OPAQUE) {
          return !!(v.notArray || (v.typeName && v.typeName !== 'Object' && v.typeName !== 'Array' && v.typeName !== 'Proxy'));
        }
        return false;
      };
      return ok(a);
    },
    attach(out, val) {
      if (val && out.kind === V.OPAQUE && (!out.typeName || out.typeName === 'Object')) {
        if (out.notArray === true) return false;
        out.notArray = true;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'notArray')) {
        delete out.notArray;
        return true;
      }
      return false;
    },
  }),
  staticDataUrl: makeMustFlagFacet('staticDataUrl'),

  blobInfo: Object.freeze({
    name: 'blobInfo',
    kind: 'custom',
    scope: 'meta-only',
    merge(a, b) { return mergeBlobInfo(a, b); },
    leq() { return true; },
    attach(out, val) {
      if (val) {
        if (out.blobInfo === val) return false;
        out.blobInfo = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'blobInfo')) {
        delete out.blobInfo;
        return true;
      }
      return false;
    },
  }),

  resolutionValue: makeRecursiveValueFacet('resolutionValue'),
  rejectionValue:  makeRecursiveValueFacet('rejectionValue'),

  refinedProps: Object.freeze({
    name: 'refinedProps',
    kind: 'custom',
    scope: 'meta-only',
    merge(a, b, _mode, _db, combineVal) { return mergeRefinedProps(a, b, combineVal); },
    leq() { return true; },
    attach(out, val) {
      if (val) {
        if (out.refinedProps === val) return false;
        out.refinedProps = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'refinedProps')) {
        delete out.refinedProps;
        return true;
      }
      return false;
    },
  }),

  fnCell: Object.freeze({
    name: 'fnCell',
    kind: 'custom',
    scope: 'meta-only',
    merge(a, b) {
      const fa = a && a.fnCell;
      const fb = b && b.fnCell;
      return (fa && fa === fb) ? fa : (fa || fb || null);
    },
    leq() { return true; },
    attach(out, val) {
      if (val) {
        if (out.fnCell === val) return false;
        out.fnCell = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'fnCell')) {
        delete out.fnCell;
        return true;
      }
      return false;
    },
  }),

  // Set of heap `objId`s for which this string key is known to be an own
  // property key (ECMA-262 §20.1.2.17 `Object.keys` / `getOwnPropertyNames`).
  ownKeyOf: Object.freeze({
    name: 'ownKeyOf',
    kind: 'custom',
    scope: 'meta-only',
    merge(a, b) {
      const sa = a && a.ownKeyOf;
      const sb = b && b.ownKeyOf;
      if (!sa || !sb || sa.size === 0 || sb.size === 0) return null;
      if (sa === sb) return sa;
      const inter = [];
      for (const id of sa) {
        if (sb.has(id)) inter.push(id);
      }
      return inter.length > 0 ? freezeSet(inter) : null;
    },
    leq(a, b) {
      const sb = b && b.ownKeyOf;
      if (!sb || sb.size === 0) return true;
      const sa = a && a.ownKeyOf;
      if (!sa || sa.size < sb.size) return false;
      for (const id of sb) {
        if (!sa.has(id)) return false;
      }
      return true;
    },
    attach(out, val) {
      if (val && val.size > 0) {
        if (out.ownKeyOf === val) return false;
        out.ownKeyOf = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'ownKeyOf')) {
        delete out.ownKeyOf;
        return true;
      }
      return false;
    },
  }),

  // Set of heap `objId`s / ref tokens for which this string key is known to
  // have been enumerated by `for..in` (ECMA-262 §14.7.5.6 EnumerateObjectProperties):
  // the key is either an own enumerable property of the receiver or an
  // enumerable property on its prototype chain (never a non-enumerable built-in
  // `Object.prototype`/`Array.prototype` property like `__proto__`/`constructor`).
  forInOf: Object.freeze({
    name: 'forInOf',
    kind: 'custom',
    scope: 'meta-only',
    merge(a, b) {
      const sa = a && a.forInOf;
      const sb = b && b.forInOf;
      if (!sa || !sb || sa.size === 0 || sb.size === 0) return null;
      if (sa === sb) return sa;
      const inter = [];
      for (const id of sa) {
        if (sb.has(id)) inter.push(id);
      }
      return inter.length > 0 ? freezeSet(inter) : null;
    },
    leq(a, b) {
      const sb = b && b.forInOf;
      if (!sb || sb.size === 0) return true;
      const sa = a && a.forInOf;
      if (!sa || sa.size < sb.size) return false;
      for (const id of sb) {
        if (!sa.has(id)) return false;
      }
      return true;
    },
    attach(out, val) {
      if (val && val.size > 0) {
        if (out.forInOf === val) return false;
        out.forInOf = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'forInOf')) {
        delete out.forInOf;
        return true;
      }
      return false;
    },
  }),

  // Contravariant provenance facet: set to `'__proto__'`, `'constructor'`, or
  // `'prototype'` on an implicit prototype-chain value produced by dynamic
  // `obj[key]` ONLY when no own/prototype field or computed write already
  // produced that value (so the value arises iff `ToPropertyKey(key)` equals
  // that special property name). Joined by agreement; `a ⊑ b` requires
  // `!b.implicitProtoKey || a.implicitProtoKey === b.implicitProtoKey`.
  implicitProtoKey: Object.freeze({
    name: 'implicitProtoKey',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const ka = a && a.implicitProtoKey;
      const kb = b && b.implicitProtoKey;
      return (ka && ka === kb) ? ka : null;
    },
    leq(a, b) {
      const kb = b && b.implicitProtoKey;
      if (!kb) return true;
      return !!(a && a.implicitProtoKey === kb);
    },
    attach(out, val) {
      if (val) {
        if (out.implicitProtoKey === val) return false;
        out.implicitProtoKey = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'implicitProtoKey')) {
        delete out.implicitProtoKey;
        return true;
      }
      return false;
    },
  }),

  _promiseBox:          makeIdentityFacet('_promiseBox', 'meta-only', false),
  _promiseResolveToken: makeIdentityFacet('_promiseResolveToken', 'meta-only', false),
  _promiseRejectToken:  makeIdentityFacet('_promiseRejectToken', 'meta-only', false),
  _proxyRevokeTarget:   makeIdentityFacet('_proxyRevokeTarget', 'meta-only', false),

  // Meta-only prototype-pollution & indirect-channel provenance steps.
  // Merged by deduplicated union across joins/disjuncts; never affects `leq`
  // or summary fingerprints; stripped from projected ValueViews by value-view.js
  // and projected onto `TaintFlow.via` by sinks.js.
  _via: Object.freeze({
    name: '_via',
    kind: 'custom',
    scope: 'meta-only',
    merge(a, b) {
      return mergeVia(a && a._via, b && b._via);
    },
    leq() { return true; },
    attach(out, val) {
      if (val && val.length > 0) {
        if (out._via === val) return false;
        out._via = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, '_via')) {
        delete out._via;
        return true;
      }
      return false;
    },
  }),

  // Meta-only prototype-access path tag (`'__proto__'`, `'constructor'`,
  // `'constructor.prototype'`, `'Object.prototype'`, etc.) carried on built-in
  // prototype / constructor references to report exact `keyPath` in `flow.via`.
  _protoPath: Object.freeze({
    name: '_protoPath',
    kind: 'custom',
    scope: 'meta-only',
    merge(a, b) {
      return mergeProtoPath(a && a._protoPath, b && b._protoPath);
    },
    leq() { return true; },
    attach(out, val) {
      if (val && val.length > 0) {
        if (out._protoPath === val) return false;
        out._protoPath = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, '_protoPath')) {
        delete out._protoPath;
        return true;
      }
      return false;
    },
  }),

  // Meta-only originating object/collection symbol for enumerated keys
  // (`for..in`, `Object.keys`, recursive opaque indexing) so prototype-
  // pollution `flow.via[].writeKeySymbol` resolves back to the exact input
  // symbol (e.g. `MessageEvent.data_0.data_2` or `URLSearchParams.get:cfg_2`).
  _keySourceSym: Object.freeze({
    name: '_keySourceSym',
    kind: 'custom',
    scope: 'meta-only',
    merge(a, b) {
      const sa = a && a._keySourceSym;
      const sb = b && b._keySourceSym;
      if (sa && sb) return sa === sb ? sa : null;
      return sa || sb || null;
    },
    leq() { return true; },
    attach(out, val) {
      if (typeof val === 'string' && val.length > 0) {
        if (out._keySourceSym === val) return false;
        out._keySourceSym = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, '_keySourceSym')) {
        delete out._keySourceSym;
        return true;
      }
      return false;
    },
  }),
});

function viaStepKey(step) {
  if (!step) return '';
  const wl = step.writeLoc ? (step.writeLoc.file + ':' + step.writeLoc.pos) : '';
  const rl = step.readLoc ? (step.readLoc.file + ':' + step.readLoc.pos) : '';
  const kp = Array.isArray(step.keyPath) ? step.keyPath.join('.') : '';
  return (step.kind || '') + '|' + (step.target || '') + '|' + (step.property || '') +
    '|' + kp + '|' + wl + '|' + rl + '|' + (step.writeKeySymbol || '');
}

function mergeVia(va, vb) {
  const hasA = Array.isArray(va) && va.length > 0;
  const hasB = Array.isArray(vb) && vb.length > 0;
  if (!hasA && !hasB) return null;
  if (hasA && !hasB) return Object.isFrozen(va) ? va : Object.freeze(va.slice());
  if (!hasA && hasB) return Object.isFrozen(vb) ? vb : Object.freeze(vb.slice());
  if (va === vb) return va;
  const seen = new Set();
  const out = [];
  for (let i = 0; i < va.length; i++) {
    const k = viaStepKey(va[i]);
    if (!seen.has(k)) { seen.add(k); out.push(va[i]); }
  }
  let added = false;
  for (let i = 0; i < vb.length; i++) {
    const k = viaStepKey(vb[i]);
    if (!seen.has(k)) { seen.add(k); out.push(vb[i]); added = true; }
  }
  if (!added && out.length === va.length && Object.isFrozen(va)) return va;
  return Object.freeze(out);
}

function mergeProtoPath(pa, pb) {
  const hasA = Array.isArray(pa) && pa.length > 0;
  const hasB = Array.isArray(pb) && pb.length > 0;
  if (!hasA && !hasB) return null;
  if (hasA && !hasB) return Object.isFrozen(pa) ? pa : Object.freeze(pa.slice());
  if (!hasA && hasB) return Object.isFrozen(pb) ? pb : Object.freeze(pb.slice());
  if (pa === pb) return pa;
  const seen = new Set(pa);
  const out = pa.slice();
  let added = false;
  for (let i = 0; i < pb.length; i++) {
    if (!seen.has(pb[i])) { seen.add(pb[i]); out.push(pb[i]); added = true; }
  }
  if (!added && Object.isFrozen(pa)) return pa;
  return Object.freeze(out);
}

const TRUTHY_OPAQUE_TYPES = new Set([
  'Function', 'Symbol', 'Promise', 'Object', 'Array', 'Map', 'Set', 'WeakMap', 'WeakSet',
  'RegExp', 'Date', 'Error', 'TypeError', 'RangeError', 'SyntaxError', 'ReferenceError', 'URIError', 'EvalError',
  'Window', 'Document', 'Location', 'Navigator', 'History', 'Console', 'Performance', 'Crypto', 'Storage',
  'XMLHttpRequest', 'WebSocket', 'EventSource', 'URL', 'URLSearchParams', 'Headers', 'Request', 'Response',
  'FormData', 'Blob', 'File', 'DOMStringMap', 'CSSStyleDeclaration', 'DOMTokenList',
  'HTMLCollection', 'NodeList', 'FileList', 'DOMImplementation', 'StyleSheetList',
  'Event', 'EventTarget',
]);

function isTruthyOpaqueType(typeName) {
  if (!typeName) return false;
  if (TRUTHY_OPAQUE_TYPES.has(typeName)) return true;
  if (typeName.startsWith('Global')) return true;
  if (typeName.endsWith('Event') && typeName.length > 5) return true;
  return false;
}

function isTruthyOpaqueValue(v) {
  if (!v) return false;
  if (v.kind === V.OBJECT || v.kind === V.CLOSURE || v.kind === V.BOUND_METHOD || v.kind === V.KEY_LIST) {
    return true;
  }
  if (v.kind === V.OPAQUE) {
    return !!(v.boundCall || isTruthyOpaqueType(v.typeName) ||
      (v.strPattern && (v.strPattern.prefix || v.strPattern.suffix)));
  }
  return false;
}

// Precomputed flat arrays from `SEMANTIC_FACETS` for zero-overhead iteration.
const FACET_LIST = Object.freeze(Object.values(SEMANTIC_FACETS));
const FACET_BY_NAME = Object.freeze(Object.assign(Object.create(null), SEMANTIC_FACETS));
const CORE_FACET_NAMES = new Set(['labels', 'sanitizedFor', 'typeNames', 'assumptionIds', 'provenance']);
const CORE_FACETS = Object.freeze(FACET_LIST.filter(f => CORE_FACET_NAMES.has(f.name)));
const OPT_FACETS = Object.freeze(FACET_LIST.filter(f => !CORE_FACET_NAMES.has(f.name)));
const UNIVERSAL_LEQ_FACETS = Object.freeze(FACET_LIST.filter(f => f.scope === 'all'));
const OPAQUE_LEQ_FACETS = Object.freeze(FACET_LIST.filter(f =>
  f.scope === 'opaque' || f.scope === 'opaque-or-object' || f.scope === 'id-bearing'
));
const OPAQUE_LEQ_FACETS_NO_ASM = Object.freeze(OPAQUE_LEQ_FACETS.filter(f => f.name !== 'assumptionIds'));

// --- Uniform Reduced Product combinators ----------------------------------

function resolveTypeDB(ctxOrDb) {
  if (!ctxOrDb) return null;
  if (ctxOrDb.types) return ctxOrDb;
  if (ctxOrDb.typeDB && ctxOrDb.typeDB.types) return ctxOrDb.typeDB;
  return null;
}

// Single source of truth for merging all auxiliary semantic facets across
// `join`, `widen`, `disjunct`, and `mergeDuplicateVariant`.
function mergeProductFacets(a, b, mode, ctxOrDb, joinValFn) {
  const m = mode || 'join';
  const db = resolveTypeDB(ctxOrDb);
  const out = {};
  for (let i = 0; i < CORE_FACETS.length; i++) {
    const f = CORE_FACETS[i];
    out[f.name] = f.merge(a, b, m, db, joinValFn);
  }
  for (let i = 0; i < OPT_FACETS.length; i++) {
    const f = OPT_FACETS[i];
    const name = f.name;
    if ((a && a[name] != null) || (b && b[name] != null)) {
      out[name] = f.merge(a, b, m, db, joinValFn);
    }
  }
  return out;
}

// Single source of truth for checking all auxiliary semantic facets in `leq`.
function productFacetsLeq(a, b, db, leqValFn, ignoreAssumptions, skipUniversal) {
  if (!a || a.kind === V.BOTTOM) return true;
  if (!b || b.kind === V.BOTTOM) return false;
  if (!skipUniversal) {
    for (let i = 0; i < UNIVERSAL_LEQ_FACETS.length; i++) {
      if (!UNIVERSAL_LEQ_FACETS[i].leq(a, b, db, leqValFn)) return false;
    }
  }
  if (b.kind === V.TOP) return true;
  if (a.kind === V.OPAQUE && b.kind === V.OPAQUE) {
    const facets = ignoreAssumptions ? OPAQUE_LEQ_FACETS_NO_ASM : OPAQUE_LEQ_FACETS;
    for (let i = 0; i < facets.length; i++) {
      const f = facets[i];
      const name = f.name;
      if (name !== 'typeNames' && name !== 'assumptionIds' &&
          a[name] == null && b[name] == null) {
        continue;
      }
      if (!f.leq(a, b, db, leqValFn)) return false;
    }
    return true;
  }
  if (a.kind === V.OBJECT && b.kind === V.OBJECT) {
    return SEMANTIC_FACETS.typeNames.leq(a, b, db, leqValFn) &&
      SEMANTIC_FACETS.implicitProtoKey.leq(a, b, db, leqValFn);
  }
  if (a.kind === V.BOUND_METHOD && b.kind === V.BOUND_METHOD) {
    return ignoreAssumptions ? true : SEMANTIC_FACETS.assumptionIds.leq(a, b, db, leqValFn);
  }
  if ((a.kind === V.CONCRETE || a.kind === V.ONE_OF || a.kind === V.INTERVAL) &&
      b.kind === V.OPAQUE && (b.typeName === 'BigInt' || b.typeName === 'String' || b.typeName === 'Boolean' || b.typeName === 'Number')) {
    if (b.strPattern && !strPatternLeq(a, b)) return false;
    return ignoreAssumptions ? true : SEMANTIC_FACETS.assumptionIds.leq(a, b, db, leqValFn);
  }
  return true;
}

// Clean frozen immutable builder applying all facets specified in `facets`
// onto `baseVal`. Returns `baseVal` unchanged if no facet differs.
function attachProductFacets(baseVal, facets) {
  if (!baseVal || baseVal.kind === V.BOTTOM || !facets) return baseVal;
  const out = Object.assign({}, baseVal);
  let changed = false;
  if (Object.prototype.hasOwnProperty.call(facets, 'labels')) {
    if (SEMANTIC_FACETS.labels.attach(out, facets.labels)) changed = true;
  }
  for (const k in facets) {
    if (k === 'labels') continue;
    const f = FACET_BY_NAME[k];
    if (!f) continue;
    if (f.attach(out, facets[k])) changed = true;
  }
  return changed ? Object.freeze(out) : baseVal;
}

module.exports = {
  V,
  freezeSet,
  EMPTY_LABELS,
  EMPTY_IDS,
  EMPTY_TYPE_NAMES,
  // Labels
  freezeLabels,
  unionLabels,
  labelsLeq,
  labelsEqual,
  // Assumption IDs
  cmpIds,
  unionAssumptionIds,
  // Provenance
  freezeProvenance,
  mergeProvenance,
  mergeProvenanceMany,
  // Sanitizer / positional facts
  carriesFacts,
  freezeSanitizedFor,
  mergeSanitizedFor,
  sanitizedForEqual,
  sanitizedForLeq,
  // Covariant nominal type sets & TypeDB type helpers
  typeChainIncludes,
  typeNameToTypeof,
  isPrimitiveTypeName,
  hasTypeInDB,
  allTypeNames,
  withTypeNames,
  mergeTypeNames,
  // Formula
  formulaHasSym,
  valueFormula,
  // Truthy opaque helper
  isTruthyOpaqueValue,
  // Reduced product registry & combinators
  SEMANTIC_FACETS,
  viaStepKey,
  mergeVia,
  mergeProtoPath,
  mergeProductFacets,
  productFacetsLeq,
  attachProductFacets,
};

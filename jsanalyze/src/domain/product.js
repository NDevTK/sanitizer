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
const { JSON_DEPTH_MAX } = require('../bounds.js');
const RX = require('../regex.js');
const { V } = require('./kinds.js');
const { mergePositional, leqPositional } = require('./positional-facts.js');
const {
  EMPTY_DOM_HTML,
  domHtmlFromLiteralTag,
  mergeDomHtml,
  domHtmlLeq,
  domHtmlCannotContainTag,
  domTokensFromString,
  mergeDomTokens,
  domTokensLeq,
} = require('./dom-html.js');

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
    if (cmpIds(arr[i - 1], arr[i]) >= 0) return false;
  }
  return true;
}

function normalizeAssumptionIds(ids) {
  if (!ids || ids.length === 0) return EMPTY_IDS;
  if (ids.length === 1) return Object.isFrozen(ids) ? ids : Object.freeze([ids[0]]);
  if (isSortedIds(ids)) return Object.isFrozen(ids) ? ids : Object.freeze(ids.slice());
  const seen = new Set();
  const out = [];
  for (let i = 0; i < ids.length; i++) {
    const id = ids[i];
    if (!seen.has(id)) { seen.add(id); out.push(id); }
  }
  out.sort(cmpIds);
  return Object.freeze(out);
}

const IDS_UNION_CACHE = new WeakMap();

function unionAssumptionIdArrays(ia, ib) {
  if (!ia || ia.length === 0) return (!ib || ib.length === 0) ? null : normalizeAssumptionIds(ib);
  if (!ib || ib.length === 0) return normalizeAssumptionIds(ia);
  if (ia === ib) return normalizeAssumptionIds(ia);
  const al = ia.length;
  const bl = ib.length;
  if (al === 1 && bl === 1) {
    if (ia[0] === ib[0]) return Object.isFrozen(ia) ? ia : Object.freeze([ia[0]]);
    return Object.freeze(cmpIds(ia[0], ib[0]) < 0 ? [ia[0], ib[0]] : [ib[0], ia[0]]);
  }
  const cacheable = (al > 2 || bl > 2) && Object.isFrozen(ia) && Object.isFrozen(ib);
  if (cacheable) {
    const byB = IDS_UNION_CACHE.get(ia);
    if (byB) {
      const hit = byB.get(ib);
      if (hit !== undefined) return hit;
    }
  }
  let res;
  if (isSortedIds(ia) && isSortedIds(ib)) {
    if (bl === 1) {
      const id0 = ib[0];
      let lo = 0;
      let hi = al;
      let found = false;
      if (al <= 8) {
        while (lo < al) {
          const c = cmpIds(ia[lo], id0);
          if (c === 0) { found = true; break; }
          if (c > 0) break;
          lo++;
        }
      } else {
        while (lo < hi) {
          const mid = (lo + hi) >>> 1;
          const c = cmpIds(ia[mid], id0);
          if (c === 0) { found = true; break; }
          if (c < 0) lo = mid + 1;
          else hi = mid;
        }
      }
      if (found) {
        res = Object.isFrozen(ia) ? ia : Object.freeze(ia.slice());
      } else {
        const out = new Array(al + 1);
        for (let i = 0; i < lo; i++) out[i] = ia[i];
        out[lo] = id0;
        for (let i = lo; i < al; i++) out[i + 1] = ia[i];
        res = Object.freeze(out);
      }
    } else if (al === 1) {
      const id0 = ia[0];
      let lo = 0;
      let hi = bl;
      let found = false;
      if (bl <= 8) {
        while (lo < bl) {
          const c = cmpIds(ib[lo], id0);
          if (c === 0) { found = true; break; }
          if (c > 0) break;
          lo++;
        }
      } else {
        while (lo < hi) {
          const mid = (lo + hi) >>> 1;
          const c = cmpIds(ib[mid], id0);
          if (c === 0) { found = true; break; }
          if (c < 0) lo = mid + 1;
          else hi = mid;
        }
      }
      if (found) {
        res = Object.isFrozen(ib) ? ib : Object.freeze(ib.slice());
      } else {
        const out = new Array(bl + 1);
        for (let j = 0; j < lo; j++) out[j] = ib[j];
        out[lo] = id0;
        for (let j = lo; j < bl; j++) out[j + 1] = ib[j];
        res = Object.freeze(out);
      }
    } else {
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
      if (!bHasExtra) res = Object.isFrozen(ia) ? ia : Object.freeze(ia.slice());
      else if (!aHasExtra) res = Object.isFrozen(ib) ? ib : Object.freeze(ib.slice());
      else {
        const out = [];
        i = 0;
        j = 0;
        while (i < al && j < bl) {
          const c = cmpIds(ia[i], ib[j]);
          if (c === 0) { out.push(ia[i]); i++; j++; }
          else if (c < 0) { out.push(ia[i]); i++; }
          else { out.push(ib[j]); j++; }
        }
        while (i < al) { out.push(ia[i]); i++; }
        while (j < bl) { out.push(ib[j]); j++; }
        res = Object.freeze(out);
      }
    }
  } else {
    const seen = new Set();
    const out = [];
    for (let i = 0; i < al; i++) {
      const id = ia[i];
      if (!seen.has(id)) { seen.add(id); out.push(id); }
    }
    for (let i = 0; i < bl; i++) {
      const id = ib[i];
      if (!seen.has(id)) { seen.add(id); out.push(id); }
    }
    out.sort(cmpIds);
    res = Object.freeze(out);
  }
  if (cacheable) {
    let byB = IDS_UNION_CACHE.get(ia);
    if (!byB) { byB = new WeakMap(); IDS_UNION_CACHE.set(ia, byB); }
    byB.set(ib, res);
  }
  return res;
}

function unionAssumptionIds(a, b) {
  return unionAssumptionIdArrays((a && a.assumptionIds) || null, (b && b.assumptionIds) || null);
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

const SINGLE_PROV_CACHE = new WeakMap();

function freezeProvenance(p) {
  if (!p) return EMPTY_PROVENANCE;
  if (Array.isArray(p)) {
    if (p.length === 0) return EMPTY_PROVENANCE;
    if (Object.isFrozen(p)) return p;
    if (p.length === 1 && p[0] && typeof p[0] === 'object') {
      let c = SINGLE_PROV_CACHE.get(p[0]);
      if (!c) { c = Object.freeze([p[0]]); SINGLE_PROV_CACHE.set(p[0], c); }
      return c;
    }
    return Object.freeze(p.slice());
  }
  if (typeof p === 'object') {
    let c = SINGLE_PROV_CACHE.get(p);
    if (!c) { c = Object.freeze([p]); SINGLE_PROV_CACHE.set(p, c); }
    return c;
  }
  return Object.freeze([p]);
}

const PROV_MERGE_CACHE = new WeakMap();

function mergeProvenance(a, b) {
  const pa = (a && a.provenance) || EMPTY_PROVENANCE;
  const pb = (b && b.provenance) || EMPTY_PROVENANCE;
  if (pa.length === 0) return pb;
  if (pb.length === 0) return pa;
  if (pa === pb) return pa;
  if (pa.length === 1 && pb.length === 1) {
    const p0 = pa[0];
    const p1 = pb[0];
    if (p0 === p1 || (p0 && p1 && p0.pos === p1.pos && p0.file === p1.file)) return pa;
    const byB1 = PROV_MERGE_CACHE.get(pa);
    if (byB1) {
      const hit1 = byB1.get(pb);
      if (hit1 !== undefined) return hit1;
    }
    const pair = Object.freeze([p0, p1]);
    let mapB1 = byB1;
    if (!mapB1) { mapB1 = new WeakMap(); PROV_MERGE_CACHE.set(pa, mapB1); }
    mapB1.set(pb, pair);
    return pair;
  }
  const byB = PROV_MERGE_CACHE.get(pa);
  if (byB) {
    const hit = byB.get(pb);
    if (hit !== undefined) return hit;
  }
  let res;
  if (pb.length === 1) {
    const p1 = pb[0];
    let found = false;
    for (let i = 0; i < pa.length; i++) {
      const p0 = pa[i];
      if (p0 === p1 || (p0 && p1 && p0.pos === p1.pos && p0.file === p1.file)) { found = true; break; }
    }
    if (found) {
      res = pa;
    } else {
      const out = pa.slice();
      out.push(p1);
      res = Object.freeze(out);
    }
  } else if (pa.length === 1) {
    const p0 = pa[0];
    let found = false;
    for (let i = 0; i < pb.length; i++) {
      const p1 = pb[i];
      if (p0 === p1 || (p0 && p1 && p0.pos === p1.pos && p0.file === p1.file)) { found = true; break; }
    }
    res = found ? pb : Object.freeze([p0].concat(pb));
  } else {
    const seenRef = new Set();
    const seen = new Set();
    const out = [];
    for (let i = 0; i < pa.length; i++) {
      const p = pa[i];
      if (seenRef.has(p)) continue;
      seenRef.add(p);
      const k = p.pos + ':' + p.file;
      if (!seen.has(k)) { seen.add(k); out.push(p); }
    }
    let added = false;
    for (let i = 0; i < pb.length; i++) {
      const p = pb[i];
      if (seenRef.has(p)) continue;
      seenRef.add(p);
      const k = p.pos + ':' + p.file;
      if (!seen.has(k)) { seen.add(k); out.push(p); added = true; }
    }
    res = (!added && out.length === pa.length) ? pa : Object.freeze(out);
  }
  let mapB = byB;
  if (!mapB) { mapB = new WeakMap(); PROV_MERGE_CACHE.set(pa, mapB); }
  mapB.set(pb, res);
  return res;
}

function mergeProvenanceMany(values) {
  const n = values.length;
  if (n === 0) return EMPTY_PROVENANCE;
  if (n === 2) return mergeProvenance(values[0], values[1]);
  let first = null;
  let allSame = true;
  for (let vi = 0; vi < n; vi++) {
    const pv = values[vi] && values[vi].provenance;
    if (!pv || pv.length === 0) continue;
    if (first === null) {
      first = pv;
    } else if (pv !== first) {
      if (first.length === 1 && pv.length === 1 &&
          first[0] && pv[0] && (first[0] === pv[0] || (first[0].pos === pv[0].pos && first[0].file === pv[0].file))) {
        continue;
      }
      allSame = false;
      break;
    }
  }
  if (first === null) return EMPTY_PROVENANCE;
  if (allSame) return first;
  const seen = new Set();
  const out = [];
  for (let vi = 0; vi < n; vi++) {
    const pv = values[vi] && values[vi].provenance;
    if (!pv || pv.length === 0) continue;
    if (seen.has(pv)) continue;
    seen.add(pv);
    for (let i = 0; i < pv.length; i++) {
      const p = pv[i];
      if (seen.has(p)) continue;
      seen.add(p);
      const k = p.pos + ':' + p.file;
      if (!seen.has(k)) { seen.add(k); out.push(p); }
    }
  }
  return out.length === 0 ? EMPTY_PROVENANCE : Object.freeze(out);
}

// Which values keep a `sanitizedFor` set: tainted ones, and untainted
// strings/tops the lattice no longer knows the exact text of.
function carriesFacts(value, labels) {
  if (labels && labels.size > 0) return true;
  return !!(value && (value.kind === V.OPAQUE || value.kind === V.TOP || value.kind === V.STR_PATTERN));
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

const KEY_EXCL_TOKS = Object.freeze([
  '!__proto__', '!constructor', '!prototype',
  '!str:__proto__', '!str:constructor', '!str:prototype',
  '!sub:__proto__', '!sub:constructor', '!sub:prototype',
]);
const KEY_EXCL_SET = new Set(KEY_EXCL_TOKS);

function isKeyExclTok(tok) {
  return KEY_EXCL_SET.has(tok) ||
    (typeof tok === 'string' && (tok.startsWith('!str:') || tok.startsWith('!sub:')));
}

function valueExcludesKey(v, tok) {
  if (!v || v.kind === V.BOTTOM) return true;
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
    for (let i = 0; i < v.variants.length; i++) {
      if (!valueExcludesKey(v.variants[i], tok)) return false;
    }
    return true;
  }
  if (v.sanitizedFor && v.sanitizedFor.has(tok)) return true;
  const isStrOnly = tok.startsWith('!str:');
  const isSub = tok.startsWith('!sub:');
  const keyName = (isStrOnly || isSub) ? tok.slice(5) : tok.slice(1);
  if (!isSub && v.sanitizedFor && v.sanitizedFor.has('!sub:' + keyName)) return true;
  if (isStrOnly && v.sanitizedFor && v.sanitizedFor.has('!' + keyName)) return true;
  if (v.kind === V.CONCRETE) {
    if (isSub) {
      if (v.value !== null && (typeof v.value === 'object' || typeof v.value === 'function')) return false;
      return String(v.value).indexOf(keyName) === -1;
    }
    if (isStrOnly) return typeof v.value !== 'string' || v.value !== keyName;
    if (v.value !== null && (typeof v.value === 'object' || typeof v.value === 'function')) return false;
    return String(v.value) !== keyName;
  }
  if (v.kind === V.INTERVAL) return true;
  if (isStrOnly && (v.kind === V.OBJECT || v.kind === V.CLOSURE ||
      v.kind === V.BOUND_METHOD || v.kind === V.KEY_LIST)) {
    return true;
  }
  if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
    for (let i = 0; i < v.values.length; i++) {
      const x = v.values[i];
      if (isSub) {
        if (x !== null && (typeof x === 'object' || typeof x === 'function')) return false;
        if (String(x).indexOf(keyName) !== -1) return false;
        continue;
      }
      if (isStrOnly) {
        if (typeof x === 'string' && x === keyName) return false;
        continue;
      }
      if (x !== null && (typeof x === 'object' || typeof x === 'function')) return false;
      if (String(x) === keyName) return false;
    }
    return true;
  }
  if (v.kind === V.STR_PATTERN && !isSub && v.pattern) {
    const p = v.pattern.prefix || '';
    if (p.length > 0 && !keyName.startsWith(p)) return true;
    const s = v.pattern.suffix || '';
    if (s.length > 0 && !keyName.endsWith(s)) return true;
    if (p.length + s.length > keyName.length) return true;
  }
  if (v.kind === V.OPAQUE) {
    const tn = v.typeName;
    const hasMultiTypes = !!(v.typeNames && v.typeNames.size > 1);
    if (!hasMultiTypes) {
      if (isStrOnly && tn && tn !== 'String' && tn !== 'string') return true;
      if (tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol') return true;
    } else if (isStrOnly && !v.typeNames.has('String') && !v.typeNames.has('string')) {
      return true;
    }
    if (isStrOnly && v.notMatchRe && notMatchReExcludesLiteral(v.notMatchRe, keyName)) {
      return true;
    }
    if (v.strPattern) {
      if (typeof v.strPattern.exactLength === 'number') {
        if (isSub) {
          if (v.strPattern.exactLength < keyName.length) return true;
        } else if (v.strPattern.exactLength !== keyName.length) {
          return true;
        }
      }
      if (!isSub) {
        const p = v.strPattern.prefix || '';
        if (p.length > 0 && !keyName.startsWith(p)) return true;
        const s = v.strPattern.suffix || '';
        if (s.length > 0 && !keyName.endsWith(s)) return true;
      }
    }
  }
  return false;
}

function mergeTaintFacts(a, b) {
  const hasLA = !!(a && a.labels && a.labels.size > 0);
  const hasLB = !!(b && b.labels && b.labels.size > 0);
  const sa = a && a.sanitizedFor && a.sanitizedFor.size > 0 ? a.sanitizedFor : null;
  const sb = b && b.sanitizedFor && b.sanitizedFor.size > 0 ? b.sanitizedFor : null;
  if (!sa && !sb) return null;
  // Fast path: identical set and both sides carry labels.
  if (hasLA && hasLB && sa === sb) return sa;
  const out = new Set();
  if (hasLA && !hasLB && sa) {
    for (const x of sa) {
      if (!isKeyExclTok(x)) out.add(x);
    }
  } else if (!hasLA && hasLB && sb) {
    for (const x of sb) {
      if (!isKeyExclTok(x)) out.add(x);
    }
  } else if (hasLA && hasLB && sa && sb) {
    for (const x of sa) {
      if (!isKeyExclTok(x) && sb.has(x)) out.add(x);
    }
  }
  if (sa) {
    for (const tok of sa) {
      if (isKeyExclTok(tok) && valueExcludesKey(a, tok) && valueExcludesKey(b, tok)) {
        out.add(tok);
      }
    }
  }
  if (sb) {
    for (const tok of sb) {
      if (!out.has(tok) && isKeyExclTok(tok) && valueExcludesKey(a, tok) && valueExcludesKey(b, tok)) {
        out.add(tok);
      }
    }
  }
  if (out.size === 0) return null;
  if (sa && out.size === sa.size && sanitizedForEqual(out, sa)) return sa;
  if (sb && out.size === sb.size && sanitizedForEqual(out, sb)) return sb;
  return freezeSet(out);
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

const AUTO_NONSPECIAL_SET = new Set([
  '~nonspecial', '!__proto__', '!constructor', '!prototype',
]);
const NON_SECURITY_DERIVED_FACT_SET = new Set([
  'atom',
  '!toString', '!valueOf', '!hasOwnProperty',
  '!isPrototypeOf', '!propertyIsEnumerable', '!toLocaleString',
]);

// True iff `sa` and `sb` agree on every sink sanitizer and every explicit
// prototype-pollution key-exclusion fact, differing only on auto-derived
// `~nonspecial` facts (where the side carrying those tokens carries
// `'~nonspecial'`) or non-security inherited Object.prototype method exclusions
// / positional `'atom'` flags.
function sanitizedForEqualModuloAutoNonSpecial(sa, sb) {
  if (sanitizedForEqual(sa, sb)) return true;
  const aHas = !!(sa && sa.size > 0);
  const bHas = !!(sb && sb.size > 0);
  const aAuto = aHas && sa.has('~nonspecial');
  const bAuto = bHas && sb.has('~nonspecial');
  if (aHas) {
    for (const x of sa) {
      if (bHas && sb.has(x)) continue;
      if (NON_SECURITY_DERIVED_FACT_SET.has(x)) continue;
      if (aAuto && AUTO_NONSPECIAL_SET.has(x)) continue;
      return false;
    }
  }
  if (bHas) {
    for (const x of sb) {
      if (aHas && sa.has(x)) continue;
      if (NON_SECURITY_DERIVED_FACT_SET.has(x)) continue;
      if (bAuto && AUTO_NONSPECIAL_SET.has(x)) continue;
      return false;
    }
  }
  return true;
}

function sanitizedForLeq(a, b, db) {
  const sb = b && b.sanitizedFor;
  if (!sb || sb.size === 0) {
    if (!a || !b || (b.kind !== V.OPAQUE && b.kind !== V.TOP)) return true;
    if (a.kind === V.DISJUNCT || (a.labels && a.labels.size > 0) || (b.labels && b.labels.size > 0)) return true;
    if (!a.sanitizedFor) {
      const ak = a.kind;
      if (ak !== V.CONCRETE && ak !== V.ONE_OF) return true;
      if (ak === V.CONCRETE && (typeof a.value !== 'string' || a.value.length === 0)) return true;
    }
    return leqPositional(a, b, db);
  }
  if (!leqPositional(a, b, db)) return false;
  const sa = a && a.sanitizedFor;
  if (sa === sb) return true;
  const hasLA = !!(a && a.labels && a.labels.size > 0);
  for (const x of sb) {
    if (isKeyExclTok(x)) {
      if (!valueExcludesKey(a, x)) return false;
    } else if (hasLA) {
      if (!sa || !sa.has(x)) return false;
    }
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
  let seen = null;
  let s0 = null;
  let s1 = null;
  let s2 = null;
  let hops = 0;
  let cur = typeName;
  while (cur) {
    if (seen) {
      if (seen.has(cur)) return false;
      seen.add(cur);
    } else if (cur === s0 || cur === s1 || cur === s2) {
      return false;
    } else if (hops === 0) {
      s0 = cur;
    } else if (hops === 1) {
      s1 = cur;
    } else if (hops === 2) {
      s2 = cur;
    } else {
      seen = new Set([s0, s1, s2, cur]);
    }
    hops++;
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

// Plain ECMAScript built-in value types that carry no DOM/WebIDL sink/source
// descriptors of their own. Untyped `Opaque(null)` soundly subsumes plain-JS
// Opaques (never DOM/WebIDL host types, `Global*` ctors, or `class:*` types).
const PLAIN_JS_OPAQUE_TYPES = freezeSet([
  'String', 'Number', 'Boolean', 'BigInt', 'Symbol', 'Object', 'Array', 'Function',
  'null', 'Null', 'undefined', 'Undefined',
]);

// ECMA-262 §25.5.1: every untyped `jsonDecoded` opaque value belongs strictly
// to `{ Object, Array, String, Number, Boolean, null }` — never `Function`,
// `undefined`, `Symbol`, `BigInt`, or exotic host types.
const JSON_DECODED_TYPE_NAMES = freezeSet([
  'Object', 'Array', 'String', 'Number', 'Boolean', 'null',
]);

// Bitmask of built-in callable value kinds that may have been written to an
// own property inside the `jsonOrProto` closure.
const JSON_CALLABLE_KIND = Object.freeze({
  Object: 1,
  Array: 2,
  Function: 4,
  String: 8,
  Number: 16,
  Boolean: 32,
  Method: 64,
  Other: 128,
  ALL: 255,
});

function isPlainJsTypeName(tn) {
  return typeof tn === 'string' && PLAIN_JS_OPAQUE_TYPES.has(tn);
}

function isPlainJsOpaque(v) {
  if (!v || v.kind !== V.OPAQUE) return false;
  if (v.symbolName) return false;
  if (v.typeName) {
    if (!PLAIN_JS_OPAQUE_TYPES.has(v.typeName)) return false;
    if (v.typeNames && v.typeNames.size > 0) {
      for (const t of v.typeNames) if (!PLAIN_JS_OPAQUE_TYPES.has(t)) return false;
    }
    return true;
  }
  if (!v.typeNames || v.typeNames.size === 0) return false;
  for (const t of v.typeNames) if (!PLAIN_JS_OPAQUE_TYPES.has(t)) return false;
  return true;
}

function isUntypedOpaque(v) {
  return !!(v && v.kind === V.OPAQUE && !v.typeName && (!v.typeNames || v.typeNames.size === 0));
}

// Compute the covariant nominal type set merging `a` and `b`.
// When `db` is supplied and both carry distinct `typeName`s with a common
// TypeDB ancestor, the LUB supertype is also included so both the common
// supertype and every concrete subtype are preserved.
function mergeTypeNames(a, b, db) {
  const plainAbsorbable = (x) => !!(isPlainJsOpaque(x) &&
    !x.domCell && !x.globalName && !x.entityId && !x.boundCall && !x.innerType);
  if ((isUntypedOpaque(a) && plainAbsorbable(b)) ||
      (isUntypedOpaque(b) && plainAbsorbable(a))) {
    const unt = isUntypedOpaque(a) ? a : b;
    const pln = isUntypedOpaque(a) ? b : a;
    if (unt.jsonDecoded && !SEMANTIC_FACETS.jsonDecoded.merge(a, b)) {
      const tbP = allTypeNames(pln);
      let allIn = true;
      for (const t of tbP) if (!JSON_DECODED_TYPE_NAMES.has(t)) { allIn = false; break; }
      if (allIn) return JSON_DECODED_TYPE_NAMES;
      const outJ = new Set(JSON_DECODED_TYPE_NAMES);
      for (const t of tbP) outJ.add(t);
      return freezeSet(outJ);
    }
    return EMPTY_TYPE_NAMES;
  }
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
//     1. Primary type: on OPAQUE, untyped subsumes plain-JS opaques (never
//        host/DOM types, `Global*`, `class:*`, or named Symbols), untyped is
//        never subsumed by typed/typeNames-restricted opaques (except untyped
//        `jsonDecoded` whose implicit set is `JSON_DECODED_TYPE_NAMES`), and
//        a.typeName === b.typeName or typeChainIncludes(db, a.typeName, b.typeName).
//     2. Covariant set: if `a.typeNames` is present, `a.typeNames ⊆ b.typeNames`.
function typeNamesLeq(a, b, db) {
  if (a.kind === V.OPAQUE && b.kind === V.OPAQUE) {
    const aUntyped = isUntypedOpaque(a);
    const bUntyped = isUntypedOpaque(b);
    if (aUntyped) {
      if (bUntyped) return true;
      if (a.jsonDecoded && !b.typeName && b.typeNames && b.typeNames.size >= JSON_DECODED_TYPE_NAMES.size &&
          !a.domCell && !a.globalName && !a.entityId && !a.boundCall && !a.innerType &&
          !b.domCell && !b.globalName && !b.entityId && !b.boundCall && !b.innerType) {
        for (const t of JSON_DECODED_TYPE_NAMES) {
          if (!b.typeNames.has(t)) return false;
        }
        return true;
      }
      return false;
    }
    if (bUntyped) {
      return !!(isPlainJsOpaque(a) &&
        !a.domCell && !a.globalName && !a.entityId && !a.boundCall && !a.innerType &&
        !b.domCell && !b.globalName && !b.entityId && !b.boundCall && !b.innerType);
    }
    if (a.typeName && !b.typeName) {
      if (!(isPlainJsTypeName(a.typeName) && b.typeNames && b.typeNames.has(a.typeName) &&
            !a.domCell && !a.globalName && !a.entityId && !a.boundCall && !a.innerType &&
            !b.domCell && !b.globalName && !b.entityId && !b.boundCall && !b.innerType)) {
        return false;
      }
    }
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

  // Optional `contains` ordered substring intersection.
  // In join mode, an exact `contains` segment from either side is preserved
  // when it appears in the other side's `contains`, prefix remainder, or
  // non-overlapping `exactWrap` suffix in monotone left-to-right order. In
  // widen mode, only elements of `spa.contains` are retained so ascending
  // chains remain finite. Emitting only exact elements of `spa.contains` or
  // `spb.contains` keeps `strPatternLeq` exact so disjuncts with specific
  // markers (e.g. `&cap=`) are never absorbed by weaker markers (e.g. `&`).
  let contains = null;
  const aList = spa.contains ? (Array.isArray(spa.contains) ? spa.contains : Array.from(spa.contains)) : null;
  const bList = spb.contains ? (Array.isArray(spb.contains) ? spb.contains : Array.from(spb.contains)) : null;
  if ((aList && aList.length > 0) || (mode !== 'widen' && bList && bList.length > 0)) {
    const buildExactMatchers = (p, s, list, exactW) => {
      const segs = [];
      if (p.length > preLen) segs.push({ kind: 'affix', text: p.slice(preLen) });
      if (list) {
        for (let i = 0; i < list.length; i++) {
          if (list[i]) segs.push({ kind: 'exact', text: list[i] });
        }
      }
      if (s.length > sufLen && (segs.length === 0 || exactW)) {
        segs.push({ kind: 'affix', text: sufLen > 0 ? s.slice(0, s.length - sufLen) : s });
      }
      return segs;
    };
    const matchInSide = (sub, segs, startI, startO) => {
      for (let j = startI; j < segs.length; j++) {
        const seg = segs[j];
        if (seg.kind === 'exact') {
          if ((j > startI || startO === 0) && seg.text === sub) {
            return { i: j + 1, o: 0 };
          }
        } else {
          const idx = seg.text.indexOf(sub, j === startI ? startO : 0);
          if (idx >= 0) return { i: j, o: idx + sub.length };
        }
      }
      return null;
    };
    const collectOrdered = (srcList, dstSegs) => {
      const out = [];
      let di = 0;
      let doff = 0;
      for (let i = 0; i < srcList.length && di < dstSegs.length; i++) {
        const sub = srcList[i];
        if (!sub) continue;
        const m = matchInSide(sub, dstSegs, di, doff);
        if (m) {
          out.push(sub);
          di = m.i;
          doff = m.o;
        }
      }
      return out;
    };
    const bSegs = buildExactMatchers(pb, sb, bList, spb.exactWrap);
    let inter = (aList && aList.length > 0 && bSegs.length > 0)
      ? collectOrdered(aList, bSegs)
      : [];
    if (mode !== 'widen' && bList && bList.length > 0) {
      const aSegs = buildExactMatchers(pa, sa, aList, spa.exactWrap);
      if (aSegs.length > 0) {
        const fromB = collectOrdered(bList, aSegs);
        if (fromB.length > inter.length) inter = fromB;
      }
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
  let exactParts = null;
  let exactHoleSyms = null;
  if (mode !== 'widen' && Array.isArray(spa.exactParts) && Array.isArray(spb.exactParts) &&
      Array.isArray(spa.exactHoleSyms) && Array.isArray(spb.exactHoleSyms) &&
      spa.exactParts.length === spb.exactParts.length &&
      spa.exactHoleSyms.length === spb.exactHoleSyms.length) {
    let sameExact = true;
    for (let i = 0; i < spa.exactParts.length; i++) {
      if (spa.exactParts[i] !== spb.exactParts[i] || spa.exactHoleSyms[i] !== spb.exactHoleSyms[i]) {
        sameExact = false;
        break;
      }
    }
    if (sameExact) {
      exactParts = spa.exactParts;
      exactHoleSyms = spa.exactHoleSyms;
    }
  }
  if (!prefix && !suffix && !contains && exactLength === undefined && minLength === undefined && maxLength === undefined && !exactHoleSyms) {
    return null;
  }
  const out = { prefix, suffix };
  if (exactWrap) out.exactWrap = true;
  if (contains) out.contains = contains;
  if (exactLength !== undefined) out.exactLength = exactLength;
  if (minLength !== undefined) out.minLength = minLength;
  if (maxLength !== undefined) out.maxLength = maxLength;
  if (exactParts && exactHoleSyms) {
    out.exactParts = exactParts;
    out.exactHoleSyms = exactHoleSyms;
  }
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
  const hasBExactSyms = !!(Array.isArray(spb.exactHoleSyms) && spb.exactHoleSyms.length > 0);
  if (!bp && !bs && !hasBContains && !hasBLen && !hasBExactSyms) return true;

  const spa = a && a.strPattern;
  if (!spa) {
    if (hasBExactSyms) return false;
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
  if (hasBExactSyms) {
    if (!Array.isArray(spa.exactParts) || !Array.isArray(spb.exactParts) ||
        !Array.isArray(spa.exactHoleSyms) ||
        spa.exactParts.length !== spb.exactParts.length ||
        spa.exactHoleSyms.length !== spb.exactHoleSyms.length) {
      return false;
    }
    for (let i = 0; i < spb.exactParts.length; i++) {
      if (spa.exactParts[i] !== spb.exactParts[i] || spa.exactHoleSyms[i] !== spb.exactHoleSyms[i]) {
        return false;
      }
    }
  }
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
    scope: 'opaque',
    merge(a, b) {
      return !!(a && a[name] && b && b[name]);
    },
    leq(a, b) {
      if (!b || !b[name]) return true;
      return !!(a && a[name]);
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

const JSON_DEPTH_TABLE = (() => {
  const tbl = [];
  for (let lo = 0; lo <= JSON_DEPTH_MAX; lo++) {
    const row = [];
    for (let hi = 0; hi <= JSON_DEPTH_MAX; hi++) {
      row.push(hi >= lo ? Object.freeze({ lo, hi }) : null);
    }
    row.push(Object.freeze({ lo, hi: Infinity }));
    tbl.push(Object.freeze(row));
  }
  return Object.freeze(tbl);
})();

function mkJsonDepth(lo, hi) {
  if (typeof lo !== 'number' || typeof hi !== 'number') return null;
  if (lo < 0 || lo > JSON_DEPTH_MAX || lo > hi) return null;
  if (hi === Infinity) return JSON_DEPTH_TABLE[lo][JSON_DEPTH_MAX + 1];
  if (hi > JSON_DEPTH_MAX) return JSON_DEPTH_TABLE[lo][JSON_DEPTH_MAX + 1];
  return JSON_DEPTH_TABLE[lo][hi];
}

const _statelessReCache = new Map();
function parseStatelessRe(source, flags) {
  const fl = flags || '';
  if (fl.indexOf('g') !== -1 || fl.indexOf('y') !== -1) return null;
  const ck = source + '\0' + fl;
  if (_statelessReCache.has(ck)) return _statelessReCache.get(ck);
  const parsed = RX.parseRegex(source, fl);
  const res = (parsed && parsed.ok && parsed.ast) ? parsed : null;
  if (_statelessReCache.size > 256) _statelessReCache.clear();
  _statelessReCache.set(ck, res);
  return res;
}

function evalStatelessReLiteral(nmRe, literal) {
  if (!nmRe || typeof nmRe.source !== 'string' || typeof literal !== 'string') return -1;
  const parsed = parseStatelessRe(nmRe.source, nmRe.flags || '');
  if (!parsed) return -1;
  const bm = RX.createBoundedMatcher(parsed, literal, 2000);
  if (!bm || !bm.ok || !bm.matcher) return -1;
  return bm.matcher.exec(literal) !== null ? 1 : 0;
}

function notMatchReExcludesLiteral(nmRe, literal) {
  return evalStatelessReLiteral(nmRe, literal) === 1;
}

function notMatchReAllowsLiteral(nmRe, literal) {
  return evalStatelessReLiteral(nmRe, literal) === 0;
}

function valueSatisfiesNotMatchRe(v, nmRe) {
  if (!v || v.kind === V.BOTTOM) return true;
  if (v.notMatchRe) {
    return v.notMatchRe === nmRe ||
      (v.notMatchRe.source === nmRe.source && (v.notMatchRe.flags || '') === (nmRe.flags || ''));
  }
  if (v.kind === V.CONCRETE && typeof v.value === 'string') {
    return notMatchReAllowsLiteral(nmRe, v.value);
  }
  if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
    for (let i = 0; i < v.values.length; i++) {
      if (typeof v.values[i] !== 'string' || !notMatchReAllowsLiteral(nmRe, v.values[i])) return false;
    }
    return true;
  }
  return false;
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
      const norm = normalizeAssumptionIds(val);
      const existing = out.assumptionIds;
      if (existing && arraysShallowEqual(existing, norm)) return false;
      out.assumptionIds = norm;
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
  keyDerive: Object.freeze({
    name: 'keyDerive',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b, mode) {
      if (!(a && a.keyDerive) && !(b && b.keyDerive)) return null;
      const eff = (v) => {
        if (!v || v.kind !== V.OPAQUE) return null;
        if (v.keyDerive) return v.keyDerive;
        if (v.singletonKeyId) {
          return { baseId: v.singletonKeyId, extraMin: 0, exactLen: true, pre: '', suf: '' };
        }
        return null;
      };
      const da = eff(a);
      const db = eff(b);
      if (!da || !db || da.baseId !== db.baseId) return null;
      if (da.extraMin === db.extraMin && da.exactLen === db.exactLen &&
          da.pre === db.pre && da.suf === db.suf) {
        return (a && a.keyDerive === da) ? da : (b && b.keyDerive === db ? db : Object.freeze({
          baseId: da.baseId,
          extraMin: da.extraMin,
          exactLen: da.exactLen,
          pre: da.pre,
          suf: da.suf,
        }));
      }
      const extraMin = Math.min(da.extraMin, db.extraMin);
      const exactLen = mode !== 'widen' && !!(da.exactLen && db.exactLen && da.extraMin === db.extraMin);
      const pre = da.pre !== null && da.pre === db.pre ? da.pre : null;
      const suf = da.suf !== null && da.suf === db.suf ? da.suf : null;
      return Object.freeze({ baseId: da.baseId, extraMin, exactLen, pre, suf });
    },
    leq(a, b) {
      const db = b && b.keyDerive;
      if (!db) return true;
      if (!a || a.kind !== V.OPAQUE) return false;
      const da = a.keyDerive || (a.singletonKeyId
        ? { baseId: a.singletonKeyId, extraMin: 0, exactLen: true, pre: '', suf: '' }
        : null);
      if (!da || da.baseId !== db.baseId) return false;
      if (da.extraMin < db.extraMin) return false;
      if (db.exactLen && (!da.exactLen || da.extraMin !== db.extraMin)) return false;
      if (db.pre !== null && da.pre !== db.pre) return false;
      if (db.suf !== null && da.suf !== db.suf) return false;
      return true;
    },
    attach(out, val) {
      if (val) {
        if (out.keyDerive === val) return false;
        out.keyDerive = Object.isFrozen(val) ? val : Object.freeze(Object.assign({}, val));
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'keyDerive')) {
        delete out.keyDerive;
        return true;
      }
      return false;
    },
  }),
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

  // Closed under pure ECMA-262 §25.5.1 JSON values: `{ null, boolean, number,
  // string, plain JSON Object, plain JSON Array }`. Excludes `undefined`,
  // `Symbol`, `BigInt`, `Function`, `boundMethod`, and non-JSON Objects.
  jsonDecoded: Object.freeze({
    name: 'jsonDecoded',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const hasJd = (v) => !!(v && (v.jsonDecoded || (v.kind === V.DISJUNCT && Array.isArray(v.variants) && v.variants.some(hasJd))));
      if (!(hasJd(a) || hasJd(b))) return false;
      const isJsonPrimTypeName = (tn) => tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'null' || tn === 'Null';
      const ok = (v) => {
        if (!v || v.kind === 'bottom') return true;
        if (v.jsonDecoded) return true;
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === 'concrete') {
          return v.value === null || typeof v.value === 'string' ||
            typeof v.value === 'boolean' || typeof v.value === 'number';
        }
        if (v.kind === 'interval' || v.kind === 'strPattern') return true;
        if (v.kind === 'oneOf' && Array.isArray(v.values)) {
          return v.values.every(x => x === null || typeof x === 'string' ||
            typeof x === 'boolean' || typeof x === 'number');
        }
        if (v.kind === 'opaque' && (v.typeName || (v.typeNames && v.typeNames.size > 0))) {
          const tns = allTypeNames(v);
          if (tns && tns.size > 0) {
            for (const tn of tns) if (!isJsonPrimTypeName(tn)) return false;
            return true;
          }
        }
        return false;
      };
      return ok(a) && ok(b);
    },
    leq(a, b) {
      if (!b || !b.jsonDecoded) return true;
      const ok = (v) => {
        if (!v || v.kind === 'bottom') return true;
        if (v.jsonDecoded) return true;
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === 'concrete') {
          return v.value === null || typeof v.value === 'string' ||
            typeof v.value === 'boolean' || typeof v.value === 'number';
        }
        if (v.kind === 'interval' || v.kind === 'strPattern') return true;
        if (v.kind === 'oneOf' && Array.isArray(v.values)) {
          return v.values.every(x => x === null || typeof x === 'string' ||
            typeof x === 'boolean' || typeof x === 'number');
        }
        if (v.kind === 'opaque' && (v.typeName || (v.typeNames && v.typeNames.size > 0))) {
          const tns = allTypeNames(v);
          if (tns && tns.size > 0) {
            for (const tn of tns) {
              if (tn !== 'String' && tn !== 'Number' && tn !== 'Boolean' && tn !== 'null' && tn !== 'Null') return false;
            }
            return true;
          }
        }
        return false;
      };
      return ok(a);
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
      const hasJp = (v) => !!(v && (v.jsonDecoded || v.jsonOrProto || (v.kind === V.DISJUNCT && Array.isArray(v.variants) && v.variants.some(hasJp))));
      if (!(hasJp(a) || hasJp(b))) return false;
      const isClosedTypeName = (tn) =>
        tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
        tn === 'null' || tn === 'Null' || tn === 'undefined' || tn === 'Undefined' ||
        tn === 'Function' || tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
        tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
        tn === 'GlobalNumber' || tn === 'GlobalBoolean';
      const isClosedBuiltinProtoObj = (v) => !!(v && v.kind === 'object' && (
        v.objId === 'builtin:Object.prototype' ||
        v.objId === 'builtin:Array.prototype' ||
        v.objId === 'builtin:Function.prototype' ||
        v.objId === 'builtin:String.prototype' ||
        v.objId === 'builtin:Number.prototype' ||
        v.objId === 'builtin:Boolean.prototype'
      ));
      const isPrimOk = (x) => x === null || x === undefined ||
        typeof x === 'string' || typeof x === 'boolean' || typeof x === 'number';
      const ok = (v) => {
        if (!v || v.kind === 'bottom') return true;
        if (v.jsonDecoded || v.jsonOrProto) return true;
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === 'boundMethod') return true;
        if (isClosedBuiltinProtoObj(v)) return true;
        if (v.kind === 'concrete') return isPrimOk(v.value);
        if (v.kind === 'interval' || v.kind === 'strPattern') return true;
        if (v.kind === 'oneOf' && Array.isArray(v.values)) {
          return v.values.every(isPrimOk);
        }
        if (v.kind === 'opaque' && (v.typeName || (v.typeNames && v.typeNames.size > 0))) {
          const tns = allTypeNames(v);
          if (tns && tns.size > 0) {
            for (const tn of tns) if (!isClosedTypeName(tn)) return false;
            return true;
          }
        }
        return false;
      };
      return ok(a) && ok(b);
    },
    leq(a, b) {
      if (!b || !b.jsonOrProto) return true;
      const isPrimOk = (x) => x === null || x === undefined ||
        typeof x === 'string' || typeof x === 'boolean' || typeof x === 'number';
      const ok = (v) => {
        if (!v || v.kind === 'bottom') return true;
        if (v.jsonDecoded || v.jsonOrProto) return true;
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === 'boundMethod') return true;
        if (v.kind === 'object' && (
          v.objId === 'builtin:Object.prototype' ||
          v.objId === 'builtin:Array.prototype' ||
          v.objId === 'builtin:Function.prototype' ||
          v.objId === 'builtin:String.prototype' ||
          v.objId === 'builtin:Number.prototype' ||
          v.objId === 'builtin:Boolean.prototype'
        )) return true;
        if (v.kind === 'concrete') return isPrimOk(v.value);
        if (v.kind === 'interval' || v.kind === 'strPattern') return true;
        if (v.kind === 'oneOf' && Array.isArray(v.values)) {
          return v.values.every(isPrimOk);
        }
        if (v.kind === 'opaque' && (v.typeName || (v.typeNames && v.typeNames.size > 0))) {
          const tns = allTypeNames(v);
          if (tns && tns.size > 0) {
            for (const tn of tns) {
              if (!(tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
                  tn === 'null' || tn === 'Null' || tn === 'undefined' || tn === 'Undefined' ||
                  tn === 'Function' || tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
                  tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
                  tn === 'GlobalNumber' || tn === 'GlobalBoolean')) {
                return false;
              }
            }
            return true;
          }
        }
        return false;
      };
      return ok(a);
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
  // Proves a `jsonOrProto` (non-`jsonDecoded`) Opaque value cannot be
  // `%String.prototype%`, `%Function.prototype%`, a boxed `String` exotic
  // object, or an object inheriting from them (ECMA-262 §10.4.3 / §10.1.9.1).
  noStringProto: Object.freeze({
    name: 'noStringProto',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const hasJp = (v) => !!(v && (v.jsonDecoded || v.jsonOrProto || (v.kind === V.DISJUNCT && Array.isArray(v.variants) && v.variants.some(hasJp))));
      if (!(hasJp(a) || hasJp(b))) return false;
      const isNonExoticType = (tn) =>
        tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
        tn === 'BigInt' || tn === 'Symbol' || tn === 'Array' ||
        tn === 'Function' || tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
        tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
        tn === 'GlobalNumber' || tn === 'GlobalBoolean' ||
        tn === 'null' || tn === 'Null' || tn === 'undefined' || tn === 'Undefined' ||
        tn === 'RegExp' || tn === 'Date' || tn === 'Map' || tn === 'Set' ||
        tn === 'WeakMap' || tn === 'WeakSet' || tn === 'Promise' || tn === 'Error';
      const isPrimOk = (x) => x === null || x === undefined ||
        typeof x === 'string' || typeof x === 'boolean' || typeof x === 'number';
      const ok = (v) => {
        if (!v || v.kind === V.BOTTOM) return true;
        if (v.kind === V.TOP || v.kind === V.KEY_LIST) return false;
        if (v.kind === V.CONCRETE) return isPrimOk(v.value);
        if (v.kind === V.ONE_OF) return Array.isArray(v.values) && v.values.every(isPrimOk);
        if (v.kind === V.INTERVAL || v.kind === V.STR_PATTERN ||
            v.kind === V.CLOSURE || v.kind === V.BOUND_METHOD) return true;
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === V.OBJECT) {
          return v.objId === 'builtin:Object.prototype' ||
            v.objId === 'builtin:Array.prototype' ||
            v.objId === 'builtin:Number.prototype' ||
            v.objId === 'builtin:Boolean.prototype';
        }
        if (v.kind === V.OPAQUE) {
          if (v.jsonDecoded || v.noStringProto) return true;
          if (v.typeName || (v.typeNames && v.typeNames.size > 0)) {
            const tns = allTypeNames(v);
            if (tns && tns.size > 0) {
              for (const tn of tns) if (!isNonExoticType(tn)) return false;
              return true;
            }
          }
        }
        return false;
      };
      return ok(a) && ok(b);
    },
    leq(a, b) {
      if (!b || !b.noStringProto) return true;
      const isNonExoticType = (tn) =>
        tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
        tn === 'BigInt' || tn === 'Symbol' || tn === 'Array' ||
        tn === 'Function' || tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
        tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
        tn === 'GlobalNumber' || tn === 'GlobalBoolean' ||
        tn === 'null' || tn === 'Null' || tn === 'undefined' || tn === 'Undefined' ||
        tn === 'RegExp' || tn === 'Date' || tn === 'Map' || tn === 'Set' ||
        tn === 'WeakMap' || tn === 'WeakSet' || tn === 'Promise' || tn === 'Error';
      const isPrimOk = (x) => x === null || x === undefined ||
        typeof x === 'string' || typeof x === 'boolean' || typeof x === 'number';
      const ok = (v) => {
        if (!v || v.kind === V.BOTTOM) return true;
        if (v.kind === V.TOP || v.kind === V.KEY_LIST) return false;
        if (v.kind === V.CONCRETE) return isPrimOk(v.value);
        if (v.kind === V.ONE_OF) return Array.isArray(v.values) && v.values.every(isPrimOk);
        if (v.kind === V.INTERVAL || v.kind === V.STR_PATTERN ||
            v.kind === V.CLOSURE || v.kind === V.BOUND_METHOD) return true;
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === V.OBJECT) {
          return v.objId === 'builtin:Object.prototype' ||
            v.objId === 'builtin:Array.prototype' ||
            v.objId === 'builtin:Number.prototype' ||
            v.objId === 'builtin:Boolean.prototype';
        }
        if (v.kind === V.OPAQUE) {
          if (v.jsonDecoded || v.noStringProto) return true;
          if (v.typeName || (v.typeNames && v.typeNames.size > 0)) {
            const tns = allTypeNames(v);
            if (tns && tns.size > 0) {
              for (const tn of tns) if (!isNonExoticType(tn)) return false;
              return true;
            }
          }
        }
        return false;
      };
      return ok(a);
    },
    attach(out, val) {
      if (val && out.kind === V.OPAQUE && !out.jsonDecoded &&
          (!out.typeName || out.typeName === 'Object' || out.typeName === 'Array' ||
           (out.typeNames && (out.typeNames.has('Object') || out.typeNames.has('Array'))))) {
        if (out.noStringProto === true) return false;
        out.noStringProto = true;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'noStringProto')) {
        delete out.noStringProto;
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
        if (v.kind === V.OPAQUE) return !!(v.notNull || v.typeName || (v.typeNames && v.typeNames.size > 0) || v.boundCall || v.domCell || v.strPattern);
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
        if (v.kind === V.OPAQUE) return !!(v.notNull || v.typeName || (v.typeNames && v.typeNames.size > 0) || v.boundCall || v.domCell || v.strPattern);
        return true;
      };
      return ok(a);
    },
    attach(out, val) {
      if (val && out.kind === V.OPAQUE && !out.typeName && !(out.typeNames && out.typeNames.size > 0)) {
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
  // `typeof x === "object"` proof for untyped Opaque values (ECMA-262 §13.5.3:
  // either `null` or a non-callable Object; never a non-null primitive, function,
  // or `[[IsHTMLDDA]]` object). Combines with `notNull` / `x !== null` / `if (x)`
  // to narrow directly to `typeName: 'Object'`.
  objectOrNull: Object.freeze({
    name: 'objectOrNull',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const isObjTypeName = (tn) => !!(
        tn && tn !== 'String' && tn !== 'Number' && tn !== 'Boolean' &&
        tn !== 'BigInt' && tn !== 'Symbol' && tn !== 'Function' &&
        tn !== 'HTMLAllCollection' && !tn.startsWith('Global') && !tn.startsWith('class:')
      );
      const ok = (v) => {
        if (!v || v.kind === V.BOTTOM) return true;
        if (v.kind === V.TOP || v.kind === V.INTERVAL || v.kind === V.STR_PATTERN ||
            v.kind === V.CLOSURE || v.kind === V.BOUND_METHOD) {
          return false;
        }
        if (v.kind === V.CONCRETE) return v.value === null;
        if (v.kind === V.ONE_OF) return Array.isArray(v.values) && v.values.every(x => x === null);
        if (v.kind === V.KEY_LIST) return true;
        if (v.kind === V.OBJECT) {
          return !(typeof v.typeName === 'string' && v.typeName.startsWith('class:')) &&
            v.objId !== 'builtin:Function.prototype';
        }
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === V.OPAQUE) {
          if (v.boundCall) return false;
          if (v.objectOrNull) return true;
          if (v.typeNames && v.typeNames.size > 0) {
            for (const tn of v.typeNames) {
              if (!isObjTypeName(tn)) return false;
            }
            return true;
          }
          return isObjTypeName(v.typeName);
        }
        return false;
      };
      return ok(a) && ok(b);
    },
    leq(a, b) {
      if (!b || !b.objectOrNull) return true;
      const isObjTypeName = (tn) => !!(
        tn && tn !== 'String' && tn !== 'Number' && tn !== 'Boolean' &&
        tn !== 'BigInt' && tn !== 'Symbol' && tn !== 'Function' &&
        tn !== 'HTMLAllCollection' && !tn.startsWith('Global') && !tn.startsWith('class:')
      );
      const ok = (v) => {
        if (!v || v.kind === V.BOTTOM) return true;
        if (v.kind === V.TOP || v.kind === V.INTERVAL || v.kind === V.STR_PATTERN ||
            v.kind === V.CLOSURE || v.kind === V.BOUND_METHOD) {
          return false;
        }
        if (v.kind === V.CONCRETE) return v.value === null;
        if (v.kind === V.ONE_OF) return Array.isArray(v.values) && v.values.every(x => x === null);
        if (v.kind === V.KEY_LIST) return true;
        if (v.kind === V.OBJECT) {
          return !(typeof v.typeName === 'string' && v.typeName.startsWith('class:')) &&
            v.objId !== 'builtin:Function.prototype';
        }
        if (v.kind === V.DISJUNCT) return Array.isArray(v.variants) && v.variants.every(ok);
        if (v.kind === V.OPAQUE) {
          if (v.boundCall) return false;
          if (v.objectOrNull) return true;
          if (v.typeNames && v.typeNames.size > 0) {
            for (const tn of v.typeNames) {
              if (!isObjTypeName(tn)) return false;
            }
            return true;
          }
          return isObjTypeName(v.typeName);
        }
        return false;
      };
      return ok(a);
    },
    attach(out, val) {
      if (val && out.kind === V.OPAQUE && !out.typeName && !(out.typeNames && out.typeNames.size > 0)) {
        if (out.objectOrNull === true) return false;
        out.objectOrNull = true;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'objectOrNull')) {
        delete out.objectOrNull;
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
          if (v.notArray) return true;
          if (v.typeNames && v.typeNames.size > 0) {
            for (const tn of v.typeNames) {
              if (tn === 'Object' || tn === 'Array' || tn === 'Proxy') return false;
            }
            return true;
          }
          return !!(v.typeName && v.typeName !== 'Object' && v.typeName !== 'Array' && v.typeName !== 'Proxy');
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
          if (v.notArray) return true;
          if (v.typeNames && v.typeNames.size > 0) {
            for (const tn of v.typeNames) {
              if (tn === 'Object' || tn === 'Array' || tn === 'Proxy') return false;
            }
            return true;
          }
          return !!(v.typeName && v.typeName !== 'Object' && v.typeName !== 'Array' && v.typeName !== 'Proxy');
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
    scope: 'opaque',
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
    scope: 'opaque',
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

  // Freshness of an enumerated key (`ownKeyOf` / `forInOf`) relative to opaque
  // JSON deletes along the current execution path. Height-2 boolean lattice
  // (`true` = fresh snapshot; `undefined` = Top / possibly invalidated by delete).
  keyFresh: Object.freeze({
    name: 'keyFresh',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      return (a && a.keyFresh && b && b.keyFresh) ? true : undefined;
    },
    leq(a, b) {
      if (!b || !b.keyFresh) return true;
      return !!(a && a.keyFresh);
    },
    attach(out, val) {
      if (val === true) {
        if (out.keyFresh === true) return false;
        out.keyFresh = true;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'keyFresh')) {
        delete out.keyFresh;
        return true;
      }
      return false;
    },
  }),

  // Relational bounds facet: set of dense Array heap `objId`s for which this
  // non-negative integer value is proven strictly `< arr.length` on the current
  // branch (invalidated at read time if the cell has `hasDeletedProp`,
  // `lengthShrunk`, or `hasHoles`). Intersection under join/widen.
  inBoundsOf: Object.freeze({
    name: 'inBoundsOf',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const sa = a && a.inBoundsOf;
      const sb = b && b.inBoundsOf;
      if (!sa || !sb || sa.size === 0 || sb.size === 0) return null;
      if (sa === sb) return sa;
      const inter = [];
      for (const id of sa) {
        if (sb.has(id)) inter.push(id);
      }
      return inter.length > 0 ? freezeSet(inter) : null;
    },
    leq(a, b) {
      const sb = b && b.inBoundsOf;
      if (!sb || sb.size === 0) return true;
      const sa = a && a.inBoundsOf;
      if (!sa || sa.size < sb.size) return false;
      for (const id of sb) {
        if (!sa.has(id)) return false;
      }
      return true;
    },
    attach(out, val) {
      if (val && val.size > 0) {
        if (out.inBoundsOf === val) return false;
        out.inBoundsOf = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'inBoundsOf')) {
        delete out.inBoundsOf;
        return true;
      }
      return false;
    },
  }),

  // Companion relational facet for paired up-counters (`for (a = -1, i = arr.length; i--; ) arr[++a]`):
  // set of dense Array `objId`s for which `this + 1` is proven `0 <= this + 1 < arr.length`.
  inBoundsNextOf: Object.freeze({
    name: 'inBoundsNextOf',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const sa = a && a.inBoundsNextOf;
      const sb = b && b.inBoundsNextOf;
      if (!sa || !sb || sa.size === 0 || sb.size === 0) return null;
      if (sa === sb) return sa;
      const inter = [];
      for (const id of sa) {
        if (sb.has(id)) inter.push(id);
      }
      return inter.length > 0 ? freezeSet(inter) : null;
    },
    leq(a, b) {
      const sb = b && b.inBoundsNextOf;
      if (!sb || sb.size === 0) return true;
      const sa = a && a.inBoundsNextOf;
      if (!sa || sa.size < sb.size) return false;
      for (const id of sb) {
        if (!sa.has(id)) return false;
      }
      return true;
    },
    attach(out, val) {
      if (val && val.size > 0) {
        if (out.inBoundsNextOf === val) return false;
        out.inBoundsNextOf = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'inBoundsNextOf')) {
        delete out.inBoundsNextOf;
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

  // Must-equality runtime value identity token (`valId`): attached to
  // non-NaN object/opaque parameter values for the lifetime of a single call
  // activation (alpha-canonicalized at callee boundaries, stripped on exit).
  // Two values whose variants all carry the same `valId` (and cannot be NaN)
  // are guaranteed `===` at runtime. Must-facet: preserved on join only when
  // identical, dropped otherwise (`valId: X ⊑ null`).
  valId: Object.freeze({
    name: 'valId',
    kind: 'identity',
    scope: 'opaque',
    merge(a, b) {
      const va = a && a.valId;
      const vb = b && b.valId;
      return (va && va === vb) ? va : null;
    },
    leq(a, b) {
      const vb = b && b.valId;
      if (!vb) return true;
      return !!(a && a.valId === vb);
    },
    attach(out, val) {
      if (val) {
        if (out.valId === val) return false;
        out.valId = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'valId')) {
        delete out.valId;
        return true;
      }
      return false;
    },
  }),

  // Contravariant tree-depth interval facet (ECMA-262 §25.5.1): bounded
  // depth range `{ lo, hi }` (`0 <= lo <= hi <= 5`) of a reviver-free
  // `JSON.parse()` object/array from its parsed root while no `jsonDecoded`
  // object property or metadata has been mutated. Finite height (<= 11) with
  // pre-frozen interned objects (zero allocation on join/widen).
  jsonDepth: Object.freeze({
    name: 'jsonDepth',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const da = a && a.jsonDepth;
      const db = b && b.jsonDepth;
      if (!da || !db) return null;
      if (da === db) return da;
      const lo = da.lo < db.lo ? da.lo : db.lo;
      const hi = da.hi > db.hi ? da.hi : db.hi;
      return mkJsonDepth(lo, hi);
    },
    leq(a, b) {
      const db = b && b.jsonDepth;
      if (!db) return true;
      const da = a && a.jsonDepth;
      if (!da) return false;
      return da.lo >= db.lo && da.hi <= db.hi;
    },
    attach(out, val) {
      if (val && typeof val.lo === 'number' && typeof val.hi === 'number' && out.jsonDecoded) {
        if (out.jsonDepth === val) return false;
        out.jsonDepth = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'jsonDepth')) {
        delete out.jsonDepth;
        return true;
      }
      return false;
    },
  }),

  // Contravariant string-slice exclusion facet (ECMA-262 §22.1.3.23):
  // `{ p: number, q: number, keys: FrozenSet<'__proto__'|'constructor'|'prototype'> }`
  // records that for every concrete string `x` in this value, `x.slice(p, -q)`
  // is provably none of `keys` (finite height ≤ 3 keys).
  sliceExcl: (() => {
    const SPECIAL = ['__proto__', 'constructor', 'prototype'];
    const maxOverlap = (pre, suf) => {
      const lim = Math.min(pre.length, suf.length);
      for (let k = lim; k > 0; k--) {
        if (pre.endsWith(suf.slice(0, k))) return k;
      }
      return 0;
    };
    const implied = (v, p, q) => {
      if (!v || v.kind === 'bottom') return new Set(SPECIAL);
      if (v.sliceExcl && v.sliceExcl.p === p && v.sliceExcl.q === q && v.sliceExcl.keys) {
        return v.sliceExcl.keys;
      }
      if (v.kind === 'concrete' && typeof v.value === 'string') {
        const sl = v.value.slice(p, -q);
        const s = new Set();
        for (let i = 0; i < SPECIAL.length; i++) if (sl !== SPECIAL[i]) s.add(SPECIAL[i]);
        return s;
      }
      if (v.kind === 'oneOf' && v.typeName === 'string' && Array.isArray(v.values)) {
        const s = new Set();
        for (let i = 0; i < SPECIAL.length; i++) {
          const k = SPECIAL[i];
          if (v.values.every(x => typeof x === 'string' && x.slice(p, -q) !== k)) s.add(k);
        }
        return s;
      }
      if (v.kind === 'opaque' && v.strPattern) {
        const pre = v.strPattern.prefix || '';
        const suf = v.strPattern.suffix || '';
        const minLen = pre.length + suf.length - maxOverlap(pre, suf);
        let slicePre = '';
        let sliceSuf = '';
        if (pre.length > p && minLen >= pre.length + q) slicePre = pre.slice(p);
        if (suf.length > q && minLen >= p + suf.length) sliceSuf = suf.slice(0, suf.length - q);
        let s = null;
        if (slicePre || sliceSuf) {
          s = new Set();
          for (let i = 0; i < SPECIAL.length; i++) {
            const k = SPECIAL[i];
            if ((slicePre && !k.startsWith(slicePre)) || (sliceSuf && !k.endsWith(sliceSuf))) s.add(k);
          }
        }
        // Reduced-product implication: if `x` starts with `pre` (len >= p),
        // ends with `suf` (len >= q), and does NOT match stateless regex `re`,
        // then `x.slice(p, -q) === k` (for non-empty `k`) forces
        // `x === pre.slice(0, p) + k + suf.slice(suf.length - q)`. If `re`
        // matches that exact candidate string, `x.slice(p, -q)` cannot be `k`.
        if (v.notMatchRe && typeof v.notMatchRe.source === 'string' &&
            pre.length >= p && suf.length >= q) {
          const parsedNm = parseStatelessRe(v.notMatchRe.source, v.notMatchRe.flags || '');
          if (parsedNm) {
            const head = pre.slice(0, p);
            const tail = q > 0 ? suf.slice(suf.length - q) : '';
            for (let i = 0; i < SPECIAL.length; i++) {
              const k = SPECIAL[i];
              if (s && s.has(k)) continue;
              const cand = head + k + tail;
              const bm = RX.createBoundedMatcher(parsedNm, cand, 2000);
              if (bm && bm.ok && bm.matcher && bm.matcher.exec(cand) !== null) {
                if (!s) s = new Set();
                s.add(k);
              }
            }
          }
        }
        if (s && s.size > 0) return s;
      }
      return null;
    };
    return Object.freeze({
      name: 'sliceExcl',
      kind: 'custom',
      scope: 'opaque',
      merge(a, b) {
        const sa = a && a.sliceExcl;
        const sb = b && b.sliceExcl;
        if (!sa && !sb) return null;
        const ref = sa || sb;
        const p = ref.p;
        const q = ref.q;
        const ka = implied(a, p, q);
        const kb = implied(b, p, q);
        if (!ka || !kb) return null;
        const inter = [];
        for (const k of ka) if (kb.has(k)) inter.push(k);
        if (inter.length === 0) return null;
        if (sa && inter.length === sa.keys.size) return sa;
        if (sb && sb.p === p && sb.q === q && inter.length === sb.keys.size) return sb;
        inter.sort();
        return Object.freeze({ p, q, keys: freezeSet(inter) });
      },
      leq(a, b) {
        const sb = b && b.sliceExcl;
        if (!sb || !sb.keys || sb.keys.size === 0) return true;
        if (!a || a.kind === 'bottom') return true;
        const ka = implied(a, sb.p, sb.q);
        if (!ka) return false;
        for (const k of sb.keys) if (!ka.has(k)) return false;
        return true;
      },
      attach(out, val) {
        if (val && val.keys && val.keys.size > 0) {
          if (out.sliceExcl === val) return false;
          out.sliceExcl = val;
          return true;
        }
        if (Object.prototype.hasOwnProperty.call(out, 'sliceExcl')) {
          delete out.sliceExcl;
          return true;
        }
        return false;
      },
    });
  })(),

  // Contravariant match-index prefix facet (ECMA-262 §22.2.5.2.2): attached to
  // `m.index` (prefix / noMatchRe) or `m[0]` / `m[0].length` (oneOfPairs)
  // of a `RegExp.prototype.exec(s)` / `String.prototype.match(re)` result.
  execMatchPrefix: (() => {
    const sameOneOfPairs = (ra, rb) => {
      if (ra === rb) return true;
      if (!Array.isArray(ra) || !Array.isArray(rb) || ra.length !== rb.length) return false;
      for (let i = 0; i < ra.length; i++) {
        if (ra[i][0] !== rb[i][0] || ra[i][1] !== rb[i][1]) return false;
      }
      return true;
    };
    const sameEmp = (ea, eb) => {
      if (ea === eb) return true;
      const nmSame = (ea.noMatchRe === eb.noMatchRe) ||
        (ea.noMatchRe && eb.noMatchRe && ea.noMatchRe.source === eb.noMatchRe.source && ea.noMatchRe.flags === eb.noMatchRe.flags);
      return ea.prefix === eb.prefix &&
        ea.subjectReg === eb.subjectReg &&
        ea.subjectVal === eb.subjectVal &&
        (ea.fnActKey || null) === (eb.fnActKey || null) &&
        nmSame &&
        sameOneOfPairs(ea.oneOfPairs || null, eb.oneOfPairs || null);
    };
    return Object.freeze({
      name: 'execMatchPrefix',
      kind: 'custom',
      scope: 'opaque',
      merge(a, b) {
        const ea = a && a.execMatchPrefix;
        const eb = b && b.execMatchPrefix;
        if (!ea || !eb) return null;
        return sameEmp(ea, eb) ? ea : null;
      },
      leq(a, b) {
        const eb = b && b.execMatchPrefix;
        if (!eb) return true;
        const ea = a && a.execMatchPrefix;
        if (!ea) return false;
        return sameEmp(ea, eb);
      },
      attach(out, val) {
        if (val && (val.prefix || val.noMatchRe || (Array.isArray(val.oneOfPairs) && val.oneOfPairs.length > 0))) {
          if (out.execMatchPrefix === val) return false;
          out.execMatchPrefix = val;
          return true;
        }
        if (Object.prototype.hasOwnProperty.call(out, 'execMatchPrefix')) {
          delete out.execMatchPrefix;
          return true;
        }
        return false;
      },
    });
  })(),

  // Contravariant non-matching regex facet (ECMA-262 §22.2.5.2): records a
  // stateless, anchor-free, lookahead-free `{ source, flags }` regex that
  // provably fails to match any string in this value (e.g. `!re.exec(s)` or
  // `s.slice(0, re.exec(s).index)`).
  notMatchRe: Object.freeze({
    name: 'notMatchRe',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const na = a && a.notMatchRe;
      const nb = b && b.notMatchRe;
      if (na && nb) {
        return (na === nb || (na.source === nb.source && (na.flags || '') === (nb.flags || ''))) ? na : null;
      }
      if (na && valueSatisfiesNotMatchRe(b, na)) return na;
      if (nb && valueSatisfiesNotMatchRe(a, nb)) return nb;
      return null;
    },
    leq(a, b) {
      const nb = b && b.notMatchRe;
      if (!nb) return true;
      return valueSatisfiesNotMatchRe(a, nb);
    },
    attach(out, val) {
      if (val && typeof val.source === 'string') {
        if (out.notMatchRe === val) return false;
        out.notMatchRe = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'notMatchRe')) {
        delete out.notMatchRe;
        return true;
      }
      return false;
    },
  }),

  domHtml: Object.freeze({
    name: 'domHtml',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const domHtmlOfSide = (v, other) => {
        if (!v) return null;
        if (v.domHtml) return v.domHtml;
        if (other && other.typeName === 'String') {
          if (v.kind === V.CONCRETE && typeof v.value === 'string') {
            const lc = v.value.toLowerCase();
            return /^[a-z][a-z0-9-]*$/.test(lc) ? domHtmlFromLiteralTag(lc) : EMPTY_DOM_HTML;
          }
          if (v.kind === V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values)) {
            let acc = EMPTY_DOM_HTML;
            for (let i = 0; i < v.values.length; i++) {
              if (typeof v.values[i] !== 'string') return null;
              const lc = v.values[i].toLowerCase();
              if (/^[a-z][a-z0-9-]*$/.test(lc)) acc = mergeDomHtml(acc, domHtmlFromLiteralTag(lc));
            }
            return acc;
          }
        }
        return null;
      };
      return mergeDomHtml(domHtmlOfSide(a, b), domHtmlOfSide(b, a));
    },
    leq(a, b) {
      const hb = b && b.domHtml;
      if (!hb) return true;
      if (a && a.kind === V.OPAQUE) return domHtmlLeq(a.domHtml, hb);
      if (b.typeName === 'String' && a && a.kind === V.CONCRETE && typeof a.value === 'string') {
        return !domHtmlCannotContainTag(hb, a.value);
      }
      if (b.typeName === 'String' && a && a.kind === V.ONE_OF && a.typeName === 'string' && Array.isArray(a.values)) {
        for (let i = 0; i < a.values.length; i++) {
          if (typeof a.values[i] !== 'string' || domHtmlCannotContainTag(hb, a.values[i])) return false;
        }
        return true;
      }
      return false;
    },
    attach(out, val) {
      if (val && val.tags) {
        if (out.domHtml === val) return false;
        out.domHtml = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'domHtml')) {
        delete out.domHtml;
        return true;
      }
      return false;
    },
  }),
  domTokens: Object.freeze({
    name: 'domTokens',
    kind: 'custom',
    scope: 'opaque',
    merge(a, b) {
      const domTokensOfSide = (v, other) => {
        if (!v) return null;
        if (v.domTokens) return v.domTokens;
        if (other && other.typeName === 'String') {
          if (v.kind === V.CONCRETE && typeof v.value === 'string') {
            return domTokensFromString(v.value);
          }
          if (v.kind === V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values) && v.values.length > 0) {
            let acc = null;
            for (let i = 0; i < v.values.length; i++) {
              if (typeof v.values[i] !== 'string') return null;
              const dt = domTokensFromString(v.values[i]);
              acc = acc ? mergeDomTokens(acc, dt) : dt;
            }
            return acc;
          }
        }
        return null;
      };
      return mergeDomTokens(domTokensOfSide(a, b), domTokensOfSide(b, a));
    },
    leq(a, b) {
      const tb = b && b.domTokens;
      if (!tb) return true;
      if (a && a.kind === V.OPAQUE) return domTokensLeq(a.domTokens, tb);
      if (b.typeName === 'String' && a && a.kind === V.CONCRETE && typeof a.value === 'string') {
        return domTokensLeq(domTokensFromString(a.value), tb);
      }
      if (b.typeName === 'String' && a && a.kind === V.ONE_OF && a.typeName === 'string' && Array.isArray(a.values)) {
        for (let i = 0; i < a.values.length; i++) {
          if (typeof a.values[i] !== 'string' || !domTokensLeq(domTokensFromString(a.values[i]), tb)) return false;
        }
        return true;
      }
      return false;
    },
    attach(out, val) {
      if (val && val.tokens) {
        if (out.domTokens === val) return false;
        out.domTokens = val;
        return true;
      }
      if (Object.prototype.hasOwnProperty.call(out, 'domTokens')) {
        delete out.domTokens;
        return true;
      }
      return false;
    },
  }),
  domEmpty: makeMustFlagFacet('domEmpty'),
  domExactLen: makeIdentityFacet('domExactLen', 'opaque', true),
  domMainDoc: makeMustFlagFacet('domMainDoc'),
  domSelfTag: makeIdentityFacet('domSelfTag', 'opaque', true),
  validDateNow: makeMustFlagFacet('validDateNow'),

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
      if (val && val.length > 0 && canCarryProtoPath(out)) {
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
      if (typeof val === 'string' && val.length > 0 && canCarryKeySourceSym(out)) {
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

function canCarryProtoPath(v) {
  if (!v || !v.kind) return false;
  const k = v.kind;
  if (k === V.OBJECT || k === V.CLOSURE || k === V.BOUND_METHOD || k === V.TOP) return true;
  if (k === V.OPAQUE) {
    const tn = v.typeName;
    return tn !== 'String' && tn !== 'Number' && tn !== 'Boolean' && tn !== 'BigInt' && tn !== 'Symbol';
  }
  return false;
}

function canCarryKeySourceSym(v) {
  if (!v || !v.kind) return false;
  const k = v.kind;
  if (k === V.OBJECT || k === V.STR_PATTERN || k === V.TOP) return true;
  if (k === V.OPAQUE) {
    const tn = v.typeName;
    if (!tn || tn === 'String' || tn === 'Object' || tn === 'Array') return true;
    return !!(v.typeNames && (v.typeNames.has('String') || v.typeNames.has('Object') || v.typeNames.has('Array')));
  }
  if (k === V.CONCRETE) {
    return typeof v.value === 'string' && !!(v.labels && v.labels.size > 0);
  }
  if (k === V.ONE_OF) {
    if (!v.labels || v.labels.size === 0 || !Array.isArray(v.values)) return false;
    for (let i = 0; i < v.values.length; i++) {
      if (typeof v.values[i] === 'string') return true;
    }
    return false;
  }
  return false;
}

const VIA_STEP_KEY_CACHE = new WeakMap();
const VIA_KEY_SET_CACHE = new WeakMap();

function viaStepKey(step) {
  if (!step) return '';
  if (typeof step === 'object') {
    const cached = VIA_STEP_KEY_CACHE.get(step);
    if (cached !== undefined) return cached;
  }
  const kp = Array.isArray(step.keyPath) ? step.keyPath.join('.') : '';
  let key;
  if (step.kind === 'prototype-pollution') {
    key = 'pp|' + (step.target || '') + '|' + (step.property || '') +
      '|' + kp + '|' + (step.writeKeySymbol || '');
  } else {
    const wl = step.writeLoc ? (step.writeLoc.file + ':' + step.writeLoc.pos) : '';
    const rl = step.readLoc ? (step.readLoc.file + ':' + step.readLoc.pos) : '';
    key = (step.kind || '') + '|' + (step.target || '') + '|' + (step.property || '') +
      '|' + kp + '|' + wl + '|' + rl + '|' + (step.writeKeySymbol || '');
  }
  if (typeof step === 'object') VIA_STEP_KEY_CACHE.set(step, key);
  return key;
}

function viaKeySet(arr) {
  let s = VIA_KEY_SET_CACHE.get(arr);
  if (s !== undefined) return s;
  s = new Set();
  for (let i = 0; i < arr.length; i++) s.add(viaStepKey(arr[i]));
  VIA_KEY_SET_CACHE.set(arr, s);
  return s;
}

const VIA_MERGE_CACHE = new WeakMap();

function mergeVia(va, vb) {
  if (!va || va.length === 0) {
    return (vb && vb.length > 0) ? vb : null;
  }
  if (!vb || vb.length === 0) return va;
  if (va === vb) return va;
  if (va.length === 1 && vb.length === 1) {
    const a0 = va[0], b0 = vb[0];
    if (a0 === b0 || viaStepKey(a0) === viaStepKey(b0)) return va;
    return Object.freeze([a0, b0]);
  }
  const byB = VIA_MERGE_CACHE.get(va);
  if (byB) {
    const hit = byB.get(vb);
    if (hit !== undefined) return hit;
  }
  const setA = viaKeySet(va);
  let allBInA = true;
  for (let i = 0; i < vb.length; i++) {
    if (!setA.has(viaStepKey(vb[i]))) { allBInA = false; break; }
  }
  let res;
  if (allBInA) {
    res = va;
  } else {
    const setB = viaKeySet(vb);
    let allAInB = true;
    for (let i = 0; i < va.length; i++) {
      if (!setB.has(viaStepKey(va[i]))) { allAInB = false; break; }
    }
    if (allAInB) {
      res = vb;
    } else {
      const seen = new Set(setA);
      const out = va.slice();
      for (let i = 0; i < vb.length; i++) {
        const k = viaStepKey(vb[i]);
        if (!seen.has(k)) { seen.add(k); out.push(vb[i]); }
      }
      res = Object.freeze(out);
      VIA_KEY_SET_CACHE.set(res, seen);
    }
  }
  let mapB = byB;
  if (!mapB) { mapB = new WeakMap(); VIA_MERGE_CACHE.set(va, mapB); }
  mapB.set(vb, res);
  return res;
}

function mergeProtoPath(pa, pb) {
  if (!pa || pa.length === 0) {
    return (pb && pb.length > 0) ? pb : null;
  }
  if (!pb || pb.length === 0) return pa;
  if (pa === pb) return pa;
  if (pa.length === 1 && pb.length === 1) {
    if (pa[0] === pb[0]) return pa;
    return Object.freeze([pa[0], pb[0]]);
  }
  const seen = new Set(pa);
  const out = pa.slice();
  let added = false;
  for (let i = 0; i < pb.length; i++) {
    if (!seen.has(pb[i])) { seen.add(pb[i]); out.push(pb[i]); added = true; }
  }
  if (!added) return pa;
  return Object.freeze(out);
}

const TRUTHY_OPAQUE_TYPES = new Set([
  'Function', 'Symbol', 'Promise', 'Object', 'Array', 'Map', 'Set', 'WeakMap', 'WeakSet',
  'RegExp', 'Date', 'Error', 'TypeError', 'RangeError', 'SyntaxError', 'ReferenceError', 'URIError', 'EvalError', 'AggregateError',
  'Window', 'Document', 'HTMLDocument', 'XMLDocument', 'DocumentFragment', 'ShadowRoot',
  'Node', 'Element', 'HTMLElement', 'SVGElement', 'MathMLElement', 'Text', 'Comment', 'CharacterData', 'Attr',
  'Location', 'Navigator', 'History', 'Console', 'Performance', 'Crypto', 'Storage',
  'XMLHttpRequest', 'WebSocket', 'EventSource', 'URL', 'URLSearchParams', 'Headers', 'Request', 'Response',
  'FormData', 'Blob', 'File', 'FileReader', 'DOMStringMap', 'CSSStyleDeclaration', 'DOMTokenList',
  'NamedNodeMap', 'MediaQueryList', 'HTMLCollection', 'NodeList', 'FileList', 'DOMImplementation', 'StyleSheetList',
  'DOMParser', 'Range', 'Selection', 'TreeWalker', 'NodeIterator',
  'MutationObserver', 'ResizeObserver', 'IntersectionObserver',
  'AbortController', 'AbortSignal', 'Worker', 'MessagePort', 'MessageChannel', 'BroadcastChannel',
  'TextEncoder', 'TextDecoder', 'Event', 'EventTarget', 'ImportMeta',
  'Buffer', 'ArrayBuffer', 'SharedArrayBuffer', 'DataView', 'TypedArray',
  'Int8Array', 'Uint8Array', 'Uint8ClampedArray', 'Int16Array', 'Uint16Array',
  'Int32Array', 'Uint32Array', 'Float32Array', 'Float64Array', 'BigInt64Array', 'BigUint64Array',
  'TrustedHTML', 'TrustedScript', 'TrustedScriptURL', 'TrustedTypePolicy', 'TrustedTypePolicyFactory',
]);

function isTruthyOpaqueType(typeName) {
  if (!typeName) return false;
  if (TRUTHY_OPAQUE_TYPES.has(typeName)) return true;
  if (typeName.startsWith('Global')) return true;
  if (typeName.startsWith('Node')) return true;
  if (typeName.endsWith('Event') && typeName.length > 5) return true;
  if ((typeName.startsWith('HTML') || typeName.startsWith('SVG')) && typeName.endsWith('Element')) return true;
  return false;
}

function isTruthyOpaqueValue(v) {
  if (!v) return false;
  if (v.kind === V.OBJECT || v.kind === V.CLOSURE || v.kind === V.BOUND_METHOD || v.kind === V.KEY_LIST) {
    return true;
  }
  if (v.kind === V.OPAQUE) {
    if (v.boundCall || (v.strPattern && (v.strPattern.prefix || v.strPattern.suffix))) return true;
    if (v.objectOrNull) return false;
    if (v.typeNames && v.typeNames.size > 0) {
      for (const tn of v.typeNames) {
        if (!isTruthyOpaqueType(tn)) return false;
      }
      return true;
    }
    return isTruthyOpaqueType(v.typeName);
  }
  return false;
}

// Precomputed flat arrays from `SEMANTIC_FACETS` for zero-overhead iteration.
const FACET_LIST = Object.freeze(Object.values(SEMANTIC_FACETS));
const FACET_BY_NAME = Object.freeze(Object.assign(Object.create(null), SEMANTIC_FACETS));
const CORE_FACET_NAMES = new Set(['labels', 'sanitizedFor', 'typeNames', 'assumptionIds', 'provenance']);
const CORE_FACETS = Object.freeze(FACET_LIST.filter(f => CORE_FACET_NAMES.has(f.name)));
const OPT_FACETS = Object.freeze(FACET_LIST.filter(f => !CORE_FACET_NAMES.has(f.name)));
const OPT_FACET_BY_NAME = Object.freeze((() => {
  const m = Object.create(null);
  for (let i = 0; i < OPT_FACETS.length; i++) m[OPT_FACETS[i].name] = OPT_FACETS[i];
  return m;
})());
const UNIVERSAL_LEQ_FACETS = Object.freeze(FACET_LIST.filter(f => f.scope === 'all'));
const OPAQUE_OPT_LEQ_BY_NAME = Object.freeze((() => {
  const m = Object.create(null);
  for (let i = 0; i < FACET_LIST.length; i++) {
    const f = FACET_LIST[i];
    if ((f.scope === 'opaque' || f.scope === 'opaque-or-object' || f.scope === 'id-bearing') &&
        f.name !== 'typeNames' && f.name !== 'assumptionIds') {
      m[f.name] = f;
    }
  }
  return m;
})());

// --- Uniform Reduced Product combinators ----------------------------------

function resolveTypeDB(ctxOrDb) {
  if (!ctxOrDb) return null;
  if (ctxOrDb.types) return ctxOrDb;
  if (ctxOrDb.typeDB && ctxOrDb.typeDB.types) return ctxOrDb.typeDB;
  return null;
}

const _optMergeFacetsCache = new WeakMap();
const _opaqueOptLeqFacetsCache = new WeakMap();

function getCachedFacets(v, byName, cache) {
  let hit = cache.get(v);
  if (hit !== undefined) return hit;
  let list = null;
  for (const k in v) {
    if (v[k] == null) continue;
    const f = byName[k];
    if (f) {
      if (!list) list = [k, f];
      else list.push(k, f);
    }
  }
  if (Object.isFrozen(v)) cache.set(v, list);
  return list;
}

// Single source of truth for merging all auxiliary semantic facets across
// `join`, `widen`, `disjunct`, and `mergeDuplicateVariant`.
function mergeProductFacets(a, b, mode, ctxOrDb, joinValFn) {
  const m = mode || 'join';
  const db = resolveTypeDB(ctxOrDb);
  const out = {
    labels: SEMANTIC_FACETS.labels.merge(a, b, m, db, joinValFn),
    sanitizedFor: SEMANTIC_FACETS.sanitizedFor.merge(a, b, m, db, joinValFn),
    typeNames: SEMANTIC_FACETS.typeNames.merge(a, b, m, db, joinValFn),
    assumptionIds: SEMANTIC_FACETS.assumptionIds.merge(a, b, m, db, joinValFn),
    provenance: SEMANTIC_FACETS.provenance.merge(a, b, m, db, joinValFn),
  };
  const fa = a ? getCachedFacets(a, OPT_FACET_BY_NAME, _optMergeFacetsCache) : null;
  if (fa !== null) {
    for (let i = 0; i < fa.length; i += 2) {
      out[fa[i]] = fa[i + 1].merge(a, b, m, db, joinValFn);
    }
  }
  const fb = b ? getCachedFacets(b, OPT_FACET_BY_NAME, _optMergeFacetsCache) : null;
  if (fb !== null) {
    for (let i = 0; i < fb.length; i += 2) {
      const k = fb[i];
      if (!Object.prototype.hasOwnProperty.call(out, k)) {
        out[k] = fb[i + 1].merge(a, b, m, db, joinValFn);
      }
    }
  }
  if (!Object.prototype.hasOwnProperty.call(out, 'jsonOrProto') &&
      !out.jsonDecoded && ((a && a.jsonDecoded) || (b && b.jsonDecoded))) {
    out.jsonOrProto = SEMANTIC_FACETS.jsonOrProto.merge(a, b, m, db, joinValFn);
  }
  if (out.jsonDecoded && out.jsonOrProto) {
    out.jsonOrProto = false;
  }
  if (!Object.prototype.hasOwnProperty.call(out, 'noStringProto') &&
      out.jsonOrProto && !out.jsonDecoded &&
      ((a && (a.jsonDecoded || a.noStringProto)) || (b && (b.jsonDecoded || b.noStringProto)))) {
    out.noStringProto = SEMANTIC_FACETS.noStringProto.merge(a, b, m, db, joinValFn);
  }
  if ((out.jsonDecoded || !out.jsonOrProto) && out.noStringProto) {
    out.noStringProto = false;
  }
  if (!out.jsonDecoded && Object.prototype.hasOwnProperty.call(out, 'jsonDepth')) {
    out.jsonDepth = null;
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
    if ((a.typeName !== b.typeName || a.typeNames || b.typeNames) && !typeNamesLeq(a, b, db)) {
      return false;
    }
    if (!ignoreAssumptions && a.assumptionIds !== b.assumptionIds &&
        !idsSubsetSorted(a.assumptionIds, b.assumptionIds)) {
      return false;
    }
    const fb = getCachedFacets(b, OPAQUE_OPT_LEQ_BY_NAME, _opaqueOptLeqFacetsCache);
    if (fb !== null) {
      for (let i = 0; i < fb.length; i += 2) {
        if (!fb[i + 1].leq(a, b, db, leqValFn)) return false;
      }
    }
    const fa = getCachedFacets(a, OPAQUE_OPT_LEQ_BY_NAME, _opaqueOptLeqFacetsCache);
    if (fa !== null) {
      for (let i = 0; i < fa.length; i += 2) {
        if (b[fa[i]] == null && !fa[i + 1].leq(a, b, db, leqValFn)) return false;
      }
    }
    return true;
  }
  if (a.kind === V.OBJECT && b.kind === V.OBJECT) {
    if (b.implicitProtoKey && a.implicitProtoKey !== b.implicitProtoKey) return false;
    if (b.valId && a.valId !== b.valId) return false;
    return (!a.typeNames || a.typeNames.size === 0 || a.typeNames === b.typeNames)
      ? true
      : typeNamesLeq(a, b, db);
  }
  if (a.kind === V.BOUND_METHOD && b.kind === V.BOUND_METHOD) {
    if (ignoreAssumptions || a.assumptionIds === b.assumptionIds) return true;
    return idsSubsetSorted(a.assumptionIds, b.assumptionIds);
  }
  if ((a.kind === V.CONCRETE || a.kind === V.ONE_OF || a.kind === V.INTERVAL) &&
      b.kind === V.OPAQUE) {
    const fb = getCachedFacets(b, OPT_FACET_BY_NAME, _optMergeFacetsCache);
    if (fb !== null) {
      if (b.strPattern && !strPatternLeq(a, b)) return false;
      if (b.sliceExcl && !SEMANTIC_FACETS.sliceExcl.leq(a, b)) return false;
      if (b.notMatchRe && !SEMANTIC_FACETS.notMatchRe.leq(a, b)) return false;
      if (b.execMatchPrefix && !SEMANTIC_FACETS.execMatchPrefix.leq(a, b)) return false;
      if (b.ownKeyOf && !SEMANTIC_FACETS.ownKeyOf.leq(a, b)) return false;
      if (b.forInOf && !SEMANTIC_FACETS.forInOf.leq(a, b)) return false;
      if (b.keyFresh && !SEMANTIC_FACETS.keyFresh.leq(a, b)) return false;
      if (b.inBoundsOf && !SEMANTIC_FACETS.inBoundsOf.leq(a, b)) return false;
      if (b.inBoundsNextOf && !SEMANTIC_FACETS.inBoundsNextOf.leq(a, b)) return false;
      if (b.freshRandom && !SEMANTIC_FACETS.freshRandom.leq(a, b)) return false;
      if (b.freshExpando && !SEMANTIC_FACETS.freshExpando.leq(a, b)) return false;
      if (b.keyDerive) return false;
      if (b.staticDataUrl && !SEMANTIC_FACETS.staticDataUrl.leq(a, b)) return false;
      if (b.jsonDecoded && !SEMANTIC_FACETS.jsonDecoded.leq(a, b)) return false;
      if (b.jsonDepth && !SEMANTIC_FACETS.jsonDepth.leq(a, b)) return false;
      if (b.jsonOrProto && !SEMANTIC_FACETS.jsonOrProto.leq(a, b)) return false;
      if (b.noStringProto && !SEMANTIC_FACETS.noStringProto.leq(a, b)) return false;
      if (b.domHtml && !SEMANTIC_FACETS.domHtml.leq(a, b)) return false;
      if (b.domTokens && !SEMANTIC_FACETS.domTokens.leq(a, b)) return false;
      if (b.domEmpty && !SEMANTIC_FACETS.domEmpty.leq(a, b)) return false;
      if (b.domExactLen && !SEMANTIC_FACETS.domExactLen.leq(a, b)) return false;
      if (b.domMainDoc && !SEMANTIC_FACETS.domMainDoc.leq(a, b)) return false;
      if (b.domSelfTag && !SEMANTIC_FACETS.domSelfTag.leq(a, b)) return false;
      if (b.validDateNow && !SEMANTIC_FACETS.validDateNow.leq(a, b)) return false;
    }
    return ignoreAssumptions ? true : SEMANTIC_FACETS.assumptionIds.leq(a, b, db, leqValFn);
  }
  return true;
}

// Clean frozen immutable builder applying all facets specified in `facets`
// onto `baseVal`. Returns `baseVal` unchanged if no facet differs.
function attachProductFacets(baseVal, facets) {
  if (!baseVal || baseVal.kind === V.BOTTOM || !facets) return baseVal;
  let mayChange = false;
  for (const k in facets) {
    const f = FACET_BY_NAME[k];
    if (!f) continue;
    const val = facets[k];
    if (k === 'labels') {
      if (freezeLabels(val) !== baseVal.labels) { mayChange = true; break; }
    } else if (k === 'sanitizedFor') {
      const san = freezeSanitizedFor(val);
      if (san && carriesFacts(baseVal, baseVal.labels)) {
        if (baseVal.sanitizedFor !== san) { mayChange = true; break; }
      } else if (Object.prototype.hasOwnProperty.call(baseVal, 'sanitizedFor')) {
        mayChange = true; break;
      }
    } else if (k === 'typeNames') {
      if (!val || (val instanceof Set && val.size === 0) || (Array.isArray(val) && val.length === 0)) {
        if (Object.prototype.hasOwnProperty.call(baseVal, 'typeNames')) { mayChange = true; break; }
      } else if (baseVal.kind === V.TOP || baseVal.kind === V.BOTTOM) {
        if (Object.prototype.hasOwnProperty.call(baseVal, 'typeNames')) { mayChange = true; break; }
      } else if (val instanceof Set && baseVal.typeNames === val) {
        // identical set ref
      } else if (val instanceof Set && val.size === 1 && baseVal.typeName &&
                 !Object.prototype.hasOwnProperty.call(baseVal, 'typeNames')) {
        let only = null;
        for (const t of val) { only = t; break; }
        if (only !== baseVal.typeName &&
            (canonicalTypeName(only) || only) !== (canonicalTypeName(baseVal.typeName) || baseVal.typeName)) {
          mayChange = true; break;
        }
      } else {
        mayChange = true; break;
      }
    } else if (k === 'assumptionIds') {
      if (!val || val.length === 0) {
        if ((baseVal.kind === V.OPAQUE || baseVal.kind === V.TOP || baseVal.kind === V.BOUND_METHOD ||
             baseVal.kind === V.KEY_LIST || baseVal.kind === V.DISJUNCT) &&
            !(baseVal.assumptionIds && baseVal.assumptionIds.length === 0)) {
          mayChange = true; break;
        }
      } else if (baseVal.assumptionIds !== val) {
        if (!baseVal.assumptionIds || !arraysShallowEqual(baseVal.assumptionIds, val)) {
          mayChange = true; break;
        }
      }
    } else if (k === 'provenance') {
      if (freezeProvenance(val) !== baseVal.provenance) { mayChange = true; break; }
    } else if (val === baseVal[k]) {
      // Exact match (note: for guarded must-flags `notNull`/`objectOrNull`/`notArray`,
      // `baseVal[k] === true` already guarantees the kind guard holds on `baseVal`).
      if (val == null || val === false) {
        if (Object.prototype.hasOwnProperty.call(baseVal, k)) { mayChange = true; break; }
      }
    } else if ((val == null || val === false ||
                (val instanceof Set && val.size === 0) ||
                (Array.isArray(val) && val.length === 0) ||
                val === '') &&
               !Object.prototype.hasOwnProperty.call(baseVal, k)) {
      // Both absent / empty.
    } else {
      mayChange = true; break;
    }
  }
  if (!mayChange) return baseVal;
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
  normalizeAssumptionIds,
  unionAssumptionIds,
  unionAssumptionIdArrays,
  // Provenance
  freezeProvenance,
  mergeProvenance,
  mergeProvenanceMany,
  // Sanitizer / positional facts
  isKeyExclTok,
  valueExcludesKey,
  notMatchReExcludesLiteral,
  notMatchReAllowsLiteral,
  carriesFacts,
  freezeSanitizedFor,
  mergeSanitizedFor,
  sanitizedForEqual,
  sanitizedForEqualModuloAutoNonSpecial,
  sanitizedForLeq,
  // Covariant nominal type sets & TypeDB type helpers
  typeChainIncludes,
  singletonTypeSet,
  typeNameToTypeof,
  isPrimitiveTypeName,
  PLAIN_JS_OPAQUE_TYPES,
  isPlainJsOpaque,
  isUntypedOpaque,
  hasTypeInDB,
  allTypeNames,
  withTypeNames,
  mergeTypeNames,
  // Formula
  formulaHasSym,
  valueFormula,
  // Truthy opaque helper
  isTruthyOpaqueType,
  isTruthyOpaqueValue,
  // Reduced product registry & combinators
  SEMANTIC_FACETS,
  JSON_DEPTH_MAX,
  JSON_CALLABLE_KIND,
  mkJsonDepth,
  viaStepKey,
  mergeVia,
  mergeProtoPath,
  canCarryProtoPath,
  canCarryKeySourceSym,
  mergeProductFacets,
  productFacetsLeq,
  attachProductFacets,
};

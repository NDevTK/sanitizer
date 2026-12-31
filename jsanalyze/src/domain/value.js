// domain/value.js — Value lattice combinators: disjunct normalization,
// disjunct-preserving metadata helpers, closure capture join/widen, `widen`,
// `join`, `joinMany`, string-pattern synthesis, and ToPropertyKey projection.
//
// Pure functions over immutable Values; strictly iterative; zero catch; zero cycles.

'use strict';

const { typeLUB } = require('../typedb.js');
const {
  V,
  freezeSet,
  EMPTY_LABELS,
  EMPTY_IDS,
  EMPTY_TYPE_NAMES,
  freezeLabels,
  unionLabels,
  labelsLeq,
  cmpIds,
  normalizeAssumptionIds,
  unionAssumptionIds,
  unionAssumptionIdArrays,
  freezeProvenance,
  mergeProvenance,
  mergeProvenanceMany,
  isKeyExclTok,
  valueExcludesKey,
  carriesFacts,
  freezeSanitizedFor,
  mergeSanitizedFor,
  sanitizedForEqual,
  sanitizedForLeq,
  typeChainIncludes,
  singletonTypeSet,
  isUntypedOpaque,
  PLAIN_JS_OPAQUE_TYPES,
  isPlainJsOpaque,
  formulaHasSym,
  SEMANTIC_FACETS,
  mergeVia,
  mergeProtoPath,
  canCarryProtoPath,
  canCarryKeySourceSym,
  mergeProductFacets,
  attachProductFacets,
  notMatchReAllowsLiteral,
} = require('./product.js');

function isPlainJsTypeNames(typeNames) {
  if (!typeNames || typeNames.size === 0) return true;
  for (const t of typeNames) {
    if (!PLAIN_JS_OPAQUE_TYPES.has(t)) return false;
  }
  return true;
}

function isCoercedOnlyProtoPath(pp) {
  if (!pp || pp.length === 0) return false;
  for (let i = 0; i < pp.length; i++) {
    if (typeof pp[i] !== 'string' || !pp[i].endsWith(':coerced')) return false;
  }
  return true;
}
const {
  BOTTOM_VALUE,
  EMPTY_CAPS,
  _pairGet,
  _pairSet,
  cloneWithLabels,
  withAssumptionIdsSingle,
  withViaSingle,
  withProtoPathSingle,
  top,
  concrete,
  oneOf,
  oneOfSortedStrings,
  interval,
  objectRef,
  closure,
  boundMethod,
  keyList,
  opaque,
  valueReachableFnIds,
  mergeCaptureEnvIds,
  makeCaptureEntry,
  forInKeyListEqual,
  strPatternKey,
  variantKey,
  cmpVariantKeys,
  inferTypeName,
  canonKey,
} = require('./value-core.js');
const {
  _getDisjunctIndex,
  _oneOfHasValue,
  leq,
} = require('./value-order.js');

function mapDisjunctOrApply(value, fn) {
  if (value.kind !== V.DISJUNCT) return fn(value);
  const vars = value.variants;
  let out = null;
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    const nv = fn(v);
    if (nv !== v && !out) out = vars.slice(0, i);
    if (out) out.push(nv);
  }
  if (!out) return value;
  return disjunct(out, value.provenance);
}

function withLabels(value, labels) {
  if (!value || value.kind === V.BOTTOM) return value;
  const incoming = labels instanceof Set ? labels : new Set(labels || []);
  if (incoming.size === 0) return value;
  return mapDisjunctOrApply(value, (v) => {
    if (!v || v.kind === V.BOTTOM) return v;
    const out = new Set(v.labels || EMPTY_LABELS);
    for (const x of incoming) out.add(x);
    return cloneWithLabels(v, freezeSet(out));
  });
}

function withSanitizedFor(value, sinks) {
  if (!value || value.kind === V.BOTTOM) return value;
  const san = freezeSanitizedFor(sinks);
  if (!san && !value.sanitizedFor) return value;
  return mapDisjunctOrApply(value, (v) => {
    if (!v || v.kind === V.BOTTOM || (!san && !v.sanitizedFor)) return v;
    const base = Object.assign({}, v);
    if (san) base.sanitizedFor = san;
    else delete base.sanitizedFor;
    return Object.freeze(base);
  });
}

function attachMeta(val, ids, sanitizedFor) {
  let out = val;
  if (ids && ids.length > 0) out = withAssumptionIds(out, ids);
  if (sanitizedFor && sanitizedFor.size > 0 && out && carriesFacts(out, out.labels)) {
    out = withSanitizedFor(out, sanitizedFor);
  }
  return out;
}

function withFormula(value, formula) {
  if (!value || value.kind === V.BOTTOM || !formula) return value;
  const res = mapDisjunctOrApply(value, (v) => {
    if (!v || v.kind === V.BOTTOM) return v;
    const base = Object.assign({}, v);
    base.formula = formula;
    return Object.freeze(base);
  });
  if (res.kind === V.DISJUNCT) {
    const base = Object.assign({}, res);
    base.formula = formula;
    return Object.freeze(base);
  }
  return res;
}

function withAssumptionIds(value, ids) {
  if (!value || value.kind === V.BOTTOM || !ids || !ids.length) return value;
  if (value.kind !== V.DISJUNCT) return withAssumptionIdsSingle(value, ids);
  const vars = value.variants;
  let out = null;
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    const nv = withAssumptionIdsSingle(v, ids);
    if (nv !== v && !out) out = vars.slice(0, i);
    if (out) out.push(nv);
  }
  if (!out) return value;
  const mergedIds = unionAssumptionIdArrays(value.assumptionIds, ids);
  const env = Object.assign({}, value);
  env.variants = Object.freeze(out);
  env.assumptionIds = mergedIds || EMPTY_IDS;
  return Object.freeze(env);
}

function withVia(value, viaSteps) {
  if (!value || value.kind === V.BOTTOM || !Array.isArray(viaSteps) || viaSteps.length === 0) return value;
  if (value.kind !== V.DISJUNCT) return withViaSingle(value, viaSteps);
  const vars = value.variants;
  let out = null;
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    const nv = withViaSingle(v, viaSteps);
    if (nv !== v && !out) out = vars.slice(0, i);
    if (out) out.push(nv);
  }
  if (!out) return value;
  const mergedVia = mergeVia(value._via, viaSteps);
  const env = Object.assign({}, value);
  env.variants = Object.freeze(out);
  if (mergedVia && mergedVia.length > 0) env._via = mergedVia;
  return Object.freeze(env);
}

function attachViaIfFlowCarrier(res, viaSteps) {
  if (!res || res.kind === V.BOTTOM || !Array.isArray(viaSteps) || viaSteps.length === 0) return res;
  if (res.kind !== V.DISJUNCT) {
    if ((res.labels && res.labels.size > 0) || res.kind === V.OBJECT ||
        res.kind === V.CLOSURE || res.boundCall) {
      return withViaSingle(res, viaSteps);
    }
    return res;
  }
  const vars = res.variants;
  if (!Array.isArray(vars) || vars.length === 0) return res;
  let changed = false;
  let anyCarrier = false;
  const mapped = new Array(vars.length);
  for (let i = 0; i < vars.length; i++) {
    const vv = vars[i];
    if (vv && ((vv.labels && vv.labels.size > 0) || vv.kind === V.OBJECT ||
        vv.kind === V.CLOSURE || vv.boundCall)) {
      anyCarrier = true;
      const nv = withViaSingle(vv, viaSteps);
      if (nv !== vv) changed = true;
      mapped[i] = nv;
    } else {
      mapped[i] = vv;
    }
  }
  if (!anyCarrier || !changed) return res;
  if (isCanonicalDisjunct(res)) {
    const env = Object.assign({}, res);
    env.variants = Object.freeze(mapped);
    const mergedVia = mergeVia(res._via, viaSteps);
    if (mergedVia && mergedVia.length > 0) env._via = mergedVia;
    return Object.freeze(env);
  }
  return disjunct(mapped, res.provenance);
}

function withProtoPath(value, paths) {
  if (!value || value.kind === V.BOTTOM || !paths) return value;
  if (value.kind !== V.DISJUNCT) return withProtoPathSingle(value, paths);
  const vars = value.variants;
  let out = null;
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    const nv = withProtoPathSingle(v, paths);
    if (nv !== v && !out) out = vars.slice(0, i);
    if (out) out.push(nv);
  }
  if (!out) return value;
  const env = Object.assign({}, value);
  env.variants = Object.freeze(out);
  return Object.freeze(env);
}

// --- Value constructors ---------------------------------------------------

function breakSingleClosureCaptureCycles(val, fnId) {
  if (!val || typeof val !== 'object' || val.kind !== V.CLOSURE) return val;
  if (val.functionId === fnId) {
    return top(val.provenance, val.labels, val.assumptionIds);
  }
  if (!val.captures || val.captures.length === 0) return val;
  if (!valueReachableFnIds(val).has(fnId)) return val;
  return top(val.provenance, val.labels, val.assumptionIds);
}

// Strictly iterative cycle breaker for monkey-patching decorator loops.
function breakClosureCaptureCycles(val, fnId) {
  if (!val || typeof val !== 'object') return val;
  if (val.kind === V.CLOSURE) return breakSingleClosureCaptureCycles(val, fnId);
  if (val.kind === V.DISJUNCT && Array.isArray(val.variants)) {
    if (!valueReachableFnIds(val).has(fnId)) return val;
    let changed = false;
    const out = new Array(val.variants.length);
    for (let i = 0; i < val.variants.length; i++) {
      const v = val.variants[i];
      const nv = breakSingleClosureCaptureCycles(v, fnId);
      if (nv !== v) changed = true;
      out[i] = nv;
    }
    return changed ? disjunct(out, val.provenance) : val;
  }
  return val;
}

const _widenCache = new WeakMap();
const _DEFAULT_WIDEN_DB = Object.freeze({});

function _widenCacheMap(db) {
  const dbKey = db || _DEFAULT_WIDEN_DB;
  let byA = _widenCache.get(dbKey);
  if (!byA) { byA = new WeakMap(); _widenCache.set(dbKey, byA); }
  return byA;
}

function _widenCacheGet(db, a, b) {
  const byB = _widenCacheMap(db).get(a);
  return byB ? byB.get(b) : undefined;
}

function _widenCacheSet(db, a, b, val) {
  const byA = _widenCacheMap(db);
  let byB = byA.get(a);
  if (!byB) { byB = new WeakMap(); byA.set(a, byB); }
  byB.set(b, val);
  return val;
}

function widenClosurePair(a, b, db, _memo) {
  if (a === b) return a;
  const cached = _widenCacheGet(db, a, b);
  if (cached !== undefined) return cached;
  const memo = _memo || new Map();
  const hit = _pairGet(memo, a, b);
  if (hit !== undefined) return hit;
  const widenRec = (x, y) => widen(x, y, db, memo);
  const facets = mergeProductFacets(a, b, 'widen', db, widenRec);
  const capsA = a.captures || EMPTY_CAPS;
  const capsB = b.captures || EMPTY_CAPS;
  let caps;
  let capsSameAsA = false;
  if (capsA === capsB) {
    caps = capsA;
    capsSameAsA = true;
  } else if (capsA.length === capsB.length && capsA.length > 0) {
    let aligned = true;
    for (let i = 0; i < capsA.length; i++) {
      if (!capsA[i] || !capsB[i] || capsA[i].innerReg !== capsB[i].innerReg) {
        aligned = false;
        break;
      }
    }
    if (aligned) {
      let changed = false;
      const out = new Array(capsA.length);
      for (let i = 0; i < capsA.length; i++) {
        const ca = capsA[i];
        const cb = capsB[i];
        const va = ca.value || null;
        const vbRaw = cb.value || null;
        const vb = (vbRaw === va) ? va : (vbRaw ? breakClosureCaptureCycles(vbRaw, a.functionId) : null);
        const widenedVal = (va === vb) ? va : ((va && vb) ? widen(va, vb, db, memo) : (va || vb));
        const nextOuter = ca.outerReg != null ? ca.outerReg : cb.outerReg;
        const nextSlot = ca.slotKey || cb.slotKey || null;
        const nextFinal = ca.finalOuterReg || cb.finalOuterReg || null;
        const nextTop = !!(ca.isTopSlot || cb.isTopSlot);
        const envMerged = mergeCaptureEnvIds(ca, cb);
        if (widenedVal === ca.value && nextOuter === ca.outerReg &&
            nextSlot === (ca.slotKey || null) && nextFinal === (ca.finalOuterReg || null) &&
            nextTop === !!ca.isTopSlot && envMerged.sameAsA) {
          out[i] = ca;
        } else {
          changed = true;
          out[i] = makeCaptureEntry(ca.innerReg, nextOuter, nextSlot, nextFinal, nextTop, envMerged, widenedVal);
        }
      }
      if (!changed) {
        caps = capsA;
        capsSameAsA = true;
      } else {
        caps = Object.freeze(out);
      }
    }
  }
  if (!caps) {
    const byReg = new Map();
    const order = [];
    for (let i = 0; i < capsA.length; i++) {
      const c = capsA[i];
      if (!c) continue;
      byReg.set(c.innerReg, c);
      order.push(c.innerReg);
    }
    for (let i = 0; i < capsB.length; i++) {
      const c = capsB[i];
      if (!c) continue;
      const prev = byReg.get(c.innerReg);
      const cleanedBVal = c.value ? breakClosureCaptureCycles(c.value, a.functionId) : null;
      if (!prev) {
        byReg.set(c.innerReg, cleanedBVal === c.value ? c : Object.freeze(Object.assign({}, c, { value: cleanedBVal })));
        order.push(c.innerReg);
      } else {
        const va = prev.value || null;
        const vb = cleanedBVal;
        const widenedVal = (va === vb) ? va : ((va && vb) ? widen(va, vb, db, memo) : (va || vb));
        const envMerged = mergeCaptureEnvIds(prev, c);
        byReg.set(c.innerReg, makeCaptureEntry(
          prev.innerReg,
          prev.outerReg != null ? prev.outerReg : c.outerReg,
          prev.slotKey || c.slotKey || null,
          prev.finalOuterReg || c.finalOuterReg || null,
          !!(prev.isTopSlot || c.isTopSlot),
          envMerged,
          widenedVal
        ));
      }
    }
    const out = new Array(order.length);
    for (let i = 0; i < order.length; i++) out[i] = byReg.get(order[i]);
    caps = Object.freeze(out);
  }
  if (capsSameAsA &&
      facets.labels === (a.labels || EMPTY_LABELS) &&
      (facets.fnCell || null) === (a.fnCell || null) &&
      sanitizedForEqual(a.sanitizedFor, carriesFacts(a, facets.labels) ? facets.sanitizedFor : null) &&
      (!facets.assumptionIds || facets.assumptionIds.length === (a.assumptionIds ? a.assumptionIds.length : 0))) {
    return _widenCacheSet(db, a, b, _pairSet(memo, a, b, a));
  }
  const base = closure(a.functionId, caps, facets.provenance, facets.labels, facets.fnCell);
  return _widenCacheSet(db, a, b, _pairSet(memo, a, b, attachProductFacets(base, facets)));
}

function joinClosureCaptures(capsA, capsB, db, _memo) {
  if (capsA === capsB) return capsA || EMPTY_CAPS;
  if (!capsA || capsA.length === 0) return capsB ? (Object.isFrozen(capsB) ? capsB : Object.freeze(capsB.slice())) : EMPTY_CAPS;
  if (!capsB || capsB.length === 0) return Object.isFrozen(capsA) ? capsA : Object.freeze(capsA.slice());
  if (capsA.length === capsB.length) {
    let aligned = true;
    for (let i = 0; i < capsA.length; i++) {
      if (!capsA[i] || !capsB[i] || capsA[i].innerReg !== capsB[i].innerReg) {
        aligned = false;
        break;
      }
    }
    if (aligned) {
      let changed = false;
      const out = new Array(capsA.length);
      for (let i = 0; i < capsA.length; i++) {
        const ca = capsA[i];
        const cb = capsB[i];
        const valA = ca.value || BOTTOM_VALUE;
        const valB = cb.value || BOTTOM_VALUE;
        const joinedVal = (valA === valB) ? valA : join(valA, valB, db, _memo);
        const nextOuter = ca.outerReg != null ? ca.outerReg : cb.outerReg;
        const nextSlot = ca.slotKey || cb.slotKey || null;
        const nextFinal = ca.finalOuterReg || cb.finalOuterReg || null;
        const nextTop = !!(ca.isTopSlot || cb.isTopSlot);
        const envMerged = mergeCaptureEnvIds(ca, cb);
        if (joinedVal === ca.value && nextOuter === ca.outerReg &&
            nextSlot === (ca.slotKey || null) && nextFinal === (ca.finalOuterReg || null) &&
            nextTop === !!ca.isTopSlot && envMerged.sameAsA) {
          out[i] = ca;
        } else {
          changed = true;
          out[i] = makeCaptureEntry(ca.innerReg, nextOuter, nextSlot, nextFinal, nextTop, envMerged, joinedVal);
        }
      }
      return changed ? Object.freeze(out) : capsA;
    }
  }
  const byReg = new Map();
  const order = [];
  for (let i = 0; i < capsA.length; i++) {
    const c = capsA[i];
    if (!c) continue;
    byReg.set(c.innerReg, c);
    order.push(c.innerReg);
  }
  for (let i = 0; i < capsB.length; i++) {
    const c = capsB[i];
    if (!c) continue;
    if (!byReg.has(c.innerReg)) {
      byReg.set(c.innerReg, c);
      order.push(c.innerReg);
    } else {
      const prev = byReg.get(c.innerReg);
      const valA = prev.value || BOTTOM_VALUE;
      const valB = c.value || BOTTOM_VALUE;
      const joinedVal = (valA === valB) ? valA : join(valA, valB, db, _memo);
      const envMerged = mergeCaptureEnvIds(prev, c);
      byReg.set(c.innerReg, makeCaptureEntry(
        prev.innerReg,
        prev.outerReg != null ? prev.outerReg : c.outerReg,
        prev.slotKey || c.slotKey || null,
        prev.finalOuterReg || c.finalOuterReg || null,
        !!(prev.isTopSlot || c.isTopSlot),
        envMerged,
        joinedVal
      ));
    }
  }
  const out = new Array(order.length);
  for (let i = 0; i < order.length; i++) out[i] = byReg.get(order[i]);
  return Object.freeze(out);
}

// --- Disjunct factory & variant keys --------------------------------------

const _dupMergeCache = new WeakMap();
const _DUP_DEFAULT_DB = Object.freeze({});

function _dupMergeMap(db) {
  const k = db || _DUP_DEFAULT_DB;
  let m = _dupMergeCache.get(k);
  if (!m) { m = new WeakMap(); _dupMergeCache.set(k, m); }
  return m;
}

function _dupMergeStore(db, a, b, res, memo, hasOuterMemo) {
  if (!hasOuterMemo) {
    const byA = _dupMergeMap(db);
    let byB = byA.get(a);
    if (!byB) { byB = new WeakMap(); byA.set(a, byB); }
    byB.set(b, res);
  }
  return memo ? _pairSet(memo, a, b, res) : res;
}

// Merge two variants with identical `variantKey` using the declarative
// Reduced Product Domain so dedup inside `disjunct()` never drops any facet.
function mergeDuplicateVariant(a, b, db, _memo) {
  if (a === b) return a;
  if (!_memo) {
    const byB = _dupMergeMap(db).get(a);
    if (byB) {
      const hit = byB.get(b);
      if (hit !== undefined) return hit;
    }
  }
  const hasOuterMemo = !!_memo;
  const memo = (a.kind === V.CLOSURE && b.kind === V.CLOSURE) ? (_memo || new Map()) : _memo;
  if (memo) {
    const hit = _pairGet(memo, a, b);
    if (hit !== undefined) return hit;
  }
  if (a.kind === b.kind && a.kind !== V.CLOSURE && a.kind !== V.INTERVAL) {
    let onlyFast = true;
    for (const k in a) {
      if (k === 'provenance' || k === 'assumptionIds' || k === '_via' || k === '_protoPath') continue;
      if (a[k] !== b[k]) { onlyFast = false; break; }
    }
    if (onlyFast) {
      for (const k in b) {
        if (k === 'provenance' || k === 'assumptionIds' || k === '_via' || k === '_protoPath') continue;
        if (a[k] !== b[k]) { onlyFast = false; break; }
      }
    }
    if (onlyFast) {
      const mp = a.provenance === b.provenance ? a.provenance : mergeProvenance(a, b);
      const mi = a.assumptionIds === b.assumptionIds ? a.assumptionIds : unionAssumptionIds(a, b);
      const mv = a._via === b._via ? a._via : mergeVia(a._via, b._via);
      const mpp = a._protoPath === b._protoPath ? a._protoPath : mergeProtoPath(a._protoPath, b._protoPath);
      const aIds = (a.assumptionIds && a.assumptionIds.length > 0) ? a.assumptionIds : null;
      const bIds = (b.assumptionIds && b.assumptionIds.length > 0) ? b.assumptionIds : null;
      const mIds = (mi && mi.length > 0) ? mi : null;
      const aVia = (a._via && a._via.length > 0) ? a._via : null;
      const bVia = (b._via && b._via.length > 0) ? b._via : null;
      const mVia = (mv && mv.length > 0) ? mv : null;
      const aPp = (a._protoPath && a._protoPath.length > 0) ? a._protoPath : null;
      const bPp = (b._protoPath && b._protoPath.length > 0) ? b._protoPath : null;
      const mPp = (mpp && mpp.length > 0) ? mpp : null;
      if (mp === a.provenance && mIds === aIds && mVia === aVia && mPp === aPp) {
        return _dupMergeStore(db, a, b, a, memo, hasOuterMemo);
      }
      if (mp === b.provenance && mIds === bIds && mVia === bVia && mPp === bPp) {
        return _dupMergeStore(db, a, b, b, memo, hasOuterMemo);
      }
      const base = Object.assign({}, a);
      base.provenance = mp;
      if (mIds) base.assumptionIds = normalizeAssumptionIds(mIds);
      if (mVia) base._via = mVia;
      if (mPp) base._protoPath = mPp;
      return _dupMergeStore(db, a, b, Object.freeze(base), memo, hasOuterMemo);
    }
  }
  const joinRec = (x, y) => join(x, y, db, memo);
  const facets = mergeProductFacets(a, b, 'duplicate', db, joinRec);
  if (a.kind === V.CLOSURE && b.kind === V.CLOSURE) {
    const joinedCaps = joinClosureCaptures(a.captures, b.captures, db, memo);
    if (joinedCaps === a.captures &&
        facets.labels === (a.labels || EMPTY_LABELS) &&
        (facets.fnCell || null) === (a.fnCell || null) &&
        sanitizedForEqual(a.sanitizedFor, carriesFacts(a, facets.labels) ? facets.sanitizedFor : null) &&
        (!facets.assumptionIds || facets.assumptionIds.length === (a.assumptionIds ? a.assumptionIds.length : 0))) {
      return _dupMergeStore(db, a, b, a, memo, hasOuterMemo);
    }
    const base = closure(a.functionId, joinedCaps, facets.provenance, facets.labels, facets.fnCell);
    return _dupMergeStore(db, a, b, attachProductFacets(base, facets), memo, hasOuterMemo);
  }
  if (a.kind === V.OBJECT && b.kind === V.OBJECT) {
    const aGeneric = !a.typeName || a.typeName === 'Object' || a.typeName === 'object';
    const bGeneric = !b.typeName || b.typeName === 'Object' || b.typeName === 'object';
    const pickedType = (aGeneric && !bGeneric) ? b.typeName : (a.typeName || b.typeName);
    if (pickedType === a.typeName && !a.typeNames && !b.typeNames &&
        (a.implicitProtoKey || null) === (b.implicitProtoKey || null) &&
        (a.valId || null) === (b.valId || null) &&
        (a.refinedProps || null) === (facets.refinedProps || null) &&
        (a._via || null) === (facets._via || null) &&
        (a._protoPath || null) === (facets._protoPath || null) &&
        (a.formula || null) === (facets.formula || null) &&
        facets.labels === (a.labels || EMPTY_LABELS) &&
        sanitizedForEqual(a.sanitizedFor, carriesFacts(a, facets.labels) ? facets.sanitizedFor : null) &&
        (!facets.assumptionIds || facets.assumptionIds.length === (a.assumptionIds ? a.assumptionIds.length : 0))) {
      return _dupMergeStore(db, a, b, a, memo, hasOuterMemo);
    }
    const base = objectRef(a.objId, pickedType, facets.provenance, facets.labels);
    return _dupMergeStore(db, a, b, attachProductFacets(base, facets), memo, hasOuterMemo);
  }
  let base = a;
  if (a.kind === V.INTERVAL && b.kind === V.INTERVAL) {
    const nextIsInt = a.isInt !== false && b.isInt !== false;
    if (base.isInt !== nextIsInt) {
      base = Object.freeze(Object.assign({}, base, { isInt: nextIsInt }));
    }
  }
  return _dupMergeStore(db, a, b, attachProductFacets(base, facets), memo, hasOuterMemo);
}

// N-ary duplicate-variant merge for a bucket of leaves sharing the same
// `variantKey`: collapses `onlyFast` buckets (differing only in provenance,
// assumptionIds, `_via`, or `_protoPath`) in a single pass with at most one
// frozen allocation, falling back to pairwise `mergeDuplicateVariant` otherwise.
function mergeDuplicateBucket(bucket, db, _memo) {
  const len = bucket.length;
  if (len === 1) return bucket[0];
  if (len === 2) return mergeDuplicateVariant(bucket[0], bucket[1], db, _memo);
  const a0 = bucket[0];
  if (a0.kind !== V.CLOSURE && a0.kind !== V.INTERVAL) {
    let onlyFast = true;
    const baseKeys = [];
    for (const k in a0) {
      if (k === 'provenance' || k === 'assumptionIds' || k === '_via' || k === '_protoPath') continue;
      baseKeys.push(k);
    }
    for (let i = 1; i < len; i++) {
      const bi = bucket[i];
      if (bi.kind !== a0.kind) { onlyFast = false; break; }
      for (let ki = 0; ki < baseKeys.length; ki++) {
        const k = baseKeys[ki];
        if (bi[k] !== a0[k]) { onlyFast = false; break; }
      }
      if (!onlyFast) break;
      for (const k in bi) {
        if (k === 'provenance' || k === 'assumptionIds' || k === '_via' || k === '_protoPath') continue;
        if (a0[k] !== bi[k]) { onlyFast = false; break; }
      }
      if (!onlyFast) break;
    }
    if (onlyFast) {
      let sameProv = true;
      for (let i = 1; i < len; i++) {
        if (bucket[i].provenance !== a0.provenance) { sameProv = false; break; }
      }
      const mp = sameProv ? a0.provenance : mergeProvenanceMany(bucket);
      let mIds = (a0.assumptionIds && a0.assumptionIds.length > 0) ? a0.assumptionIds : null;
      let idsSet = null;
      for (let i = 1; i < len; i++) {
        const bIds = bucket[i].assumptionIds;
        if (!bIds || bIds.length === 0 || bIds === mIds) continue;
        if (!mIds) { mIds = bIds; continue; }
        if (!idsSet) idsSet = new Set(mIds);
        for (let j = 0; j < bIds.length; j++) idsSet.add(bIds[j]);
      }
      if (idsSet && idsSet.size !== mIds.length) {
        const arr = Array.from(idsSet);
        if (arr.length > 1) arr.sort(cmpIds);
        mIds = Object.freeze(arr);
      }
      let mVia = (a0._via && a0._via.length > 0) ? a0._via : null;
      for (let i = 1; i < len; i++) {
        const bv = bucket[i]._via;
        if (!bv || bv.length === 0 || bv === mVia) continue;
        mVia = mVia ? mergeVia(mVia, bv) : bv;
      }
      let mPp = (a0._protoPath && a0._protoPath.length > 0) ? a0._protoPath : null;
      for (let i = 1; i < len; i++) {
        const bp = bucket[i]._protoPath;
        if (!bp || bp.length === 0 || bp === mPp) continue;
        mPp = mPp ? mergeProtoPath(mPp, bp) : bp;
      }
      for (let i = 0; i < len; i++) {
        const bi = bucket[i];
        const biIds = (bi.assumptionIds && bi.assumptionIds.length > 0) ? bi.assumptionIds : null;
        const biVia = (bi._via && bi._via.length > 0) ? bi._via : null;
        const biPp = (bi._protoPath && bi._protoPath.length > 0) ? bi._protoPath : null;
        if (mp === bi.provenance && mIds === biIds && mVia === biVia && mPp === biPp) {
          return bi;
        }
      }
      const base = Object.assign({}, a0);
      base.provenance = mp;
      if (mIds) base.assumptionIds = normalizeAssumptionIds(mIds);
      if (mVia) base._via = mVia;
      if (mPp) base._protoPath = mPp;
      return Object.freeze(base);
    }
  }
  let acc = a0;
  for (let i = 1; i < len; i++) {
    acc = mergeDuplicateVariant(acc, bucket[i], db, _memo);
  }
  return acc;
}

function effectiveFormula(v) {
  if (!v || !v.formula) return null;
  if (v.kind === V.CONCRETE && !formulaHasSym(v.formula)) return null;
  return v.formula;
}

function sameFormula(a, b) {
  const fa = effectiveFormula(a);
  const fb = effectiveFormula(b);
  if (fa === fb) return true;
  if (!fa || !fb) return false;
  return fa.expr === fb.expr;
}

function formulaSubsumes(sup, sub) {
  const fs = effectiveFormula(sup);
  if (!fs) return true;
  const fv = effectiveFormula(sub);
  return !!(fv && fv.expr === fs.expr);
}

function isPureSubsumablePrim(v) {
  return !!(
    v &&
    !v.ownKeyOf && !v.forInOf && !v.keyFresh && !v.inBoundsOf && !v.inBoundsNextOf &&
    !v.singletonKeyId && !v.keyDerive &&
    !v.refinedProps && !v.implicitProtoKey && !v.valId && !v.hasOwnMeta &&
    !v.notArray && !v.noStringProto && !v.objectOrNull && !v.notNull && v.jsonDepth == null &&
    !v.sliceExcl && !v.execMatchPrefix && !v.notMatchRe &&
    !v.domHtml && !v.domTokens && !v.domEmpty && v.domExactLen == null && !v.domMainDoc && !v.domSelfTag && !v.validDateNow &&
    !v.resolutionValue && !v.rejectionValue && !v.freshExpando && !v.freshRandom
  );
}

function isPureSubsumableOpaque(v) {
  return !!(v && !v.formula && isPureSubsumablePrim(v));
}

function isPureNotArrayUntypedOpaque(v) {
  return !!(
    v && v.kind === V.OPAQUE && !v.typeName && (!v.typeNames || v.typeNames.size === 0) &&
    v.notArray === true && !v.formula &&
    !v.entityId && !v.domCell && !v.globalName && !v.boundCall && !v.innerType && !v.strPattern &&
    !v.ownKeyOf && !v.forInOf && !v.keyFresh && !v.inBoundsOf && !v.inBoundsNextOf &&
    !v.singletonKeyId && !v.keyDerive &&
    !v.refinedProps && !v.implicitProtoKey && !v.valId && !v.hasOwnMeta &&
    !v.noStringProto && !v.objectOrNull && !v.notNull && v.jsonDepth == null &&
    !v.sliceExcl && !v.execMatchPrefix && !v.notMatchRe &&
    !v.domHtml && !v.domTokens && !v.domEmpty && v.domExactLen == null && !v.domMainDoc && !v.domSelfTag && !v.validDateNow &&
    !v.resolutionValue && !v.rejectionValue && !v.freshExpando && !v.freshRandom
  );
}

function isSubsumableByPureOpaque(v) {
  return !!(
    v && !v.ownKeyOf && !v.forInOf && !v.keyFresh && !v.inBoundsOf && !v.inBoundsNextOf &&
    !v.singletonKeyId && !v.keyDerive &&
    !v.refinedProps && !v.implicitProtoKey && !v.valId && !v.hasOwnMeta &&
    !v.notArray && !v.noStringProto && !v.objectOrNull && !v.notNull && v.jsonDepth == null &&
    !v.resolutionValue && !v.rejectionValue && !v.freshExpando && !v.freshRandom
  );
}

function sameLabelsAndSan(a, b) {
  const la = a.labels || EMPTY_LABELS;
  const lb = b.labels || EMPTY_LABELS;
  if (la !== lb && (la.size !== lb.size || !labelsLeq(la, lb))) return false;
  const ka = a._keySourceSym;
  const kb = b._keySourceSym;
  if (ka && kb && ka !== kb) return false;
  return sanitizedForEqual(a.sanitizedFor, b.sanitizedFor);
}

function sameLabelsAndSubsumedSan(sup, sub, db) {
  const la = sup.labels || EMPTY_LABELS;
  const lb = sub.labels || EMPTY_LABELS;
  if (la !== lb && (la.size !== lb.size || !labelsLeq(la, lb))) return false;
  const ka = sup._keySourceSym;
  const kb = sub._keySourceSym;
  if (ka && kb && ka !== kb) return false;
  return sanitizedForLeq(sub, sup, db);
}

function sameMeta(a, b) {
  if (!!a.jsonDecoded !== !!b.jsonDecoded) return false;
  if (!!a.jsonOrProto !== !!b.jsonOrProto) return false;
  if (!!a.noStringProto !== !!b.noStringProto) return false;
  return sameLabelsAndSan(a, b);
}

function absorbMeta(u, v) {
  const mp = mergeProvenance(u, v);
  const mi = unionAssumptionIds(u, v);
  const mv = (u._via === v._via) ? u._via : mergeVia(u._via, v._via);
  const uVia = (u._via && u._via.length > 0) ? u._via : null;
  const mVia = (mv && mv.length > 0) ? mv : null;
  const uPp = (u._protoPath && u._protoPath.length > 0) ? u._protoPath : null;
  let mPp = uPp;
  let dropPp = false;
  if (canCarryProtoPath(u)) {
    const vPp = (v._protoPath && v._protoPath.length > 0) ? v._protoPath : null;
    if (isCoercedOnlyProtoPath(uPp) && !vPp && canCarryProtoPath(v)) {
      mPp = null;
      dropPp = true;
    } else if (vPp && vPp !== uPp) {
      mPp = mergeProtoPath(uPp, vPp);
    }
  } else if (uPp) {
    mPp = null;
    dropPp = true;
  }
  const uKss = (typeof u._keySourceSym === 'string' && u._keySourceSym.length > 0) ? u._keySourceSym : null;
  let mKss = uKss;
  let dropKss = false;
  if (canCarryKeySourceSym(u)) {
    const vKss = (typeof v._keySourceSym === 'string' && v._keySourceSym.length > 0) ? v._keySourceSym : null;
    if (vKss && vKss !== uKss) {
      mKss = uKss ? null : vKss;
      if (mKss === null && uKss) dropKss = true;
    }
  } else if (uKss) {
    mKss = null;
    dropKss = true;
  }
  if (mp === u.provenance && (!mi || mi === u.assumptionIds) && mVia === uVia &&
      mPp === uPp && !dropPp && mKss === uKss && !dropKss) {
    return u;
  }
  const copy = Object.assign({}, u);
  if (mp !== u.provenance) copy.provenance = mp;
  if (mi && mi !== u.assumptionIds) copy.assumptionIds = mi;
  if (mVia !== uVia && mVia) copy._via = mVia;
  if (dropPp) delete copy._protoPath;
  else if (mPp !== uPp && mPp) copy._protoPath = mPp;
  if (dropKss) delete copy._keySourceSym;
  else if (mKss !== uKss && mKss) copy._keySourceSym = mKss;
  return Object.freeze(copy);
}

function applyPureMeta(base, template, prov, ids, via, overrideKss) {
  const hasVia = !!(via && via.length > 0);
  const hasPp = !!(template._protoPath && template._protoPath.length > 0 && canCarryProtoPath(base));
  const effKss = overrideKss !== undefined ? overrideKss : template._keySourceSym;
  const hasKss = !!(typeof effKss === 'string' && effKss.length > 0 && canCarryKeySourceSym(base));
  const effFormula = effectiveFormula(template);
  const needPatch = !!(template.jsonDecoded || template.jsonOrProto || template.noStringProto ||
    (template.sanitizedFor && template.sanitizedFor.size > 0) ||
    (ids && ids.length > 0) || hasVia || hasPp || hasKss || effFormula);
  if (!needPatch) return base;
  const patch = {};
  if (template.jsonDecoded) patch.jsonDecoded = true;
  if (template.jsonOrProto) patch.jsonOrProto = true;
  if (template.noStringProto) patch.noStringProto = true;
  if (template.sanitizedFor && template.sanitizedFor.size > 0) patch.sanitizedFor = template.sanitizedFor;
  if (ids && ids.length > 0) patch.assumptionIds = normalizeAssumptionIds(ids);
  if (hasVia) patch._via = via;
  if (hasPp) patch._protoPath = template._protoPath;
  if (hasKss) patch._keySourceSym = effKss;
  if (effFormula) patch.formula = effFormula;
  return Object.freeze(Object.assign({}, base, patch));
}

function elemCoveredBy(u, x) {
  if (u.kind === V.CONCRETE) return Object.is(u.value, x);
  if (u.kind === V.ONE_OF) return Array.isArray(u.values) && _oneOfHasValue(u, x);
  if (u.kind === V.INTERVAL) {
    return typeof x === 'number' && !Number.isNaN(x) && !Object.is(x, -0) &&
      u.lo <= x && x <= u.hi && (!u.isInt || Number.isInteger(x));
  }
  return false;
}

function opaqueSubsumesPrim(u, v, db) {
  if (u.typeNames && u.typeNames.size > 0) return false;
  if (!sameLabelsAndSubsumedSan(u, v, db)) return false;
  if (!SEMANTIC_FACETS.jsonDecoded.leq(v, u) || !SEMANTIC_FACETS.jsonOrProto.leq(v, u)) return false;
  const tn = u.typeName;
  if (v.kind === V.CONCRETE) {
    if (!tn) return false;
    const tv = typeof v.value;
    return (tn === 'String' && tv === 'string') ||
      (tn === 'Number' && tv === 'number') ||
      (tn === 'Boolean' && tv === 'boolean') ||
      (tn === 'BigInt' && tv === 'bigint');
  }
  if (v.kind === V.INTERVAL) {
    return !tn || tn === 'Number';
  }
  if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
    if (!tn) {
      for (let i = 0; i < v.values.length; i++) {
        const x = v.values[i];
        const tx = typeof x;
        if (tx !== 'string' && tx !== 'number' && tx !== 'boolean' && tx !== 'bigint' &&
            x !== null && x !== undefined) {
          return false;
        }
      }
      return true;
    }
    return (tn === 'String' && v.typeName === 'string') ||
      (tn === 'Number' && v.typeName === 'number') ||
      (tn === 'Boolean' && v.typeName === 'boolean') ||
      (tn === 'BigInt' && v.typeName === 'bigint');
  }
  return false;
}

function pureMergeKind(u) {
  if (u.kind === V.CONCRETE) {
    const t = inferTypeName(u.value);
    if (t === 'string' || t === 'number' || t === 'boolean' || t === 'bigint') return t;
    return null;
  }
  if (u.kind === V.ONE_OF && Array.isArray(u.values) && u.values.length > 0) {
    const t = u.typeName;
    if (t === 'string' || t === 'number' || t === 'boolean' || t === 'bigint') return t;
    if (!t) return '*mixed*';
  }
  return null;
}

function isCanonicalDisjunct(v) {
  return !!(v && v.kind === V.DISJUNCT && Array.isArray(v.variants) && v.provenance !== undefined);
}

// Binary search for `targetVal`'s variantKey inside a canonical Disjunct's
// sorted `variants`. Returns matching index `>= 0` when found, or `~insertPos`
// (`< 0`) when absent.
function findKeyIdxSorted(variants, targetVal) {
  let lo = 0;
  let hi = variants.length - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >>> 1;
    const c = cmpVariantKeys(variants[mid], targetVal);
    if (c === 0) return mid;
    if (c < 0) lo = mid + 1;
    else hi = mid - 1;
  }
  return ~lo;
}

function insertSortedString(arr, s) {
  const len = arr.length;
  let lo = 0;
  let hi = len - 1;
  while (lo <= hi) {
    const mid = (lo + hi) >>> 1;
    const mv = arr[mid];
    if (mv === s) return arr;
    if (mv < s) lo = mid + 1;
    else hi = mid - 1;
  }
  const out = new Array(len + 1);
  for (let i = 0; i < lo; i++) out[i] = arr[i];
  out[lo] = s;
  for (let i = lo; i < len; i++) out[i + 1] = arr[i];
  return Object.freeze(out);
}

function mergeSortedStrings(a, b) {
  if (a === b) return a;
  const al = a.length;
  const bl = b.length;
  if (al === 0) return b;
  if (bl === 0) return a;
  let ia = 0;
  let ib = 0;
  let aHasExtra = false;
  let bHasExtra = false;
  while (ia < al && ib < bl) {
    const sa = a[ia];
    const sb = b[ib];
    if (sa === sb) { ia++; ib++; }
    else if (sa < sb) { aHasExtra = true; ia++; }
    else { bHasExtra = true; ib++; }
  }
  if (ia < al) aHasExtra = true;
  if (ib < bl) bHasExtra = true;
  if (!bHasExtra) return a;
  if (!aHasExtra) return b;
  const out = [];
  ia = 0;
  ib = 0;
  while (ia < al && ib < bl) {
    const sa = a[ia];
    const sb = b[ib];
    if (sa === sb) { out.push(sa); ia++; ib++; }
    else if (sa < sb) { out.push(sa); ia++; }
    else { out.push(sb); ib++; }
  }
  while (ia < al) out.push(a[ia++]);
  while (ib < bl) out.push(b[ib++]);
  return Object.freeze(out);
}

function disjunct(variants, provenance, db, _memo, _preSortedUnique) {
  // Fast zero-allocation paths for the overwhelmingly common 2-argument
  // `disjunct([a, b])` case (from `join` / `widen`), plus pre-sorted unique
  // arrays produced by `widen`'s two-pointer canonical merge.
  let unique = null;
  let alreadySorted = false;
  if (_preSortedUnique) {
    if (variants.length === 0) return BOTTOM_VALUE;
    if (variants.length === 1) return variants[0];
    unique = variants;
    alreadySorted = true;
  } else if (variants.length === 2) {
    const a = variants[0];
    const b = variants[1];
    if (!a || a.kind === V.BOTTOM) {
      if (!b || b.kind === V.BOTTOM) return BOTTOM_VALUE;
      if (!provenance) return b;
    } else if (!b || b.kind === V.BOTTOM) {
      if (!provenance) return a;
    } else if (a === b) {
      if (!provenance) return a;
    } else if (a.kind !== V.DISJUNCT && a.kind !== V.TOP &&
               b.kind !== V.DISJUNCT && b.kind !== V.TOP) {
      const c = cmpVariantKeys(a, b);
      if (c === 0) return mergeDuplicateVariant(a, b, db, _memo);
      if (c < 0) {
        unique = [a, b];
      } else {
        unique = [b, a];
      }
      alreadySorted = true;
    } else if (isCanonicalDisjunct(a) && b.kind !== V.DISJUNCT && b.kind !== V.TOP) {
      const av = a.variants;
      const idx = findKeyIdxSorted(av, b);
      if (idx >= 0) {
        if (av[idx] === b) {
          if (!provenance || provenance === a.provenance) return a;
          unique = av.slice();
          alreadySorted = true;
        } else {
          const merged = mergeDuplicateVariant(av[idx], b, db, _memo);
          if (merged === av[idx] && (!provenance || provenance === a.provenance)) return a;
          unique = av.slice();
          unique[idx] = merged;
          alreadySorted = (merged === av[idx] || cmpVariantKeys(merged, b) === 0);
        }
      } else {
        const ins = ~idx;
        const n = av.length;
        unique = new Array(n + 1);
        for (let i = 0; i < ins; i++) unique[i] = av[i];
        unique[ins] = b;
        for (let i = ins; i < n; i++) unique[i + 1] = av[i];
        alreadySorted = true;
      }
    } else if (isCanonicalDisjunct(b) && a.kind !== V.DISJUNCT && a.kind !== V.TOP) {
      const bv = b.variants;
      const idx = findKeyIdxSorted(bv, a);
      if (idx >= 0) {
        if (bv[idx] === a) {
          if (!provenance || provenance === b.provenance) return b;
          unique = bv.slice();
          alreadySorted = true;
        } else {
          const merged = mergeDuplicateVariant(a, bv[idx], db, _memo);
          if (merged === bv[idx] && (!provenance || provenance === b.provenance)) return b;
          unique = bv.slice();
          unique[idx] = merged;
          alreadySorted = (merged === bv[idx] || cmpVariantKeys(merged, a) === 0);
        }
      } else {
        const ins = ~idx;
        const n = bv.length;
        unique = new Array(n + 1);
        for (let i = 0; i < ins; i++) unique[i] = bv[i];
        unique[ins] = a;
        for (let i = ins; i < n; i++) unique[i + 1] = bv[i];
        alreadySorted = true;
      }
    } else if (isCanonicalDisjunct(a) && isCanonicalDisjunct(b)) {
      const av = a.variants;
      const bv = b.variants;
      const al = av.length;
      const bl = bv.length;
      const out = [];
      let ia = 0;
      let ib = 0;
      let allInA = true;
      let allInB = true;
      let sortedOk = true;
      while (ia < al && ib < bl) {
        const va = av[ia];
        const vb = bv[ib];
        if (va === vb) {
          out.push(va);
          ia++;
          ib++;
          continue;
        }
        const c = cmpVariantKeys(va, vb);
        if (c === 0) {
          const merged = mergeDuplicateVariant(va, vb, db, _memo);
          if (merged !== va) allInA = false;
          if (merged !== vb) allInB = false;
          if (merged !== va && merged !== vb && cmpVariantKeys(merged, va) !== 0) sortedOk = false;
          out.push(merged);
          ia++;
          ib++;
        } else if (c < 0) {
          allInB = false;
          out.push(va);
          ia++;
        } else {
          allInA = false;
          out.push(vb);
          ib++;
        }
      }
      if (ia < al) {
        allInB = false;
        while (ia < al) out.push(av[ia++]);
      }
      if (ib < bl) {
        allInA = false;
        while (ib < bl) out.push(bv[ib++]);
      }
      if (allInA && (!provenance || provenance === a.provenance)) return a;
      if (allInB && (!provenance || provenance === b.provenance)) return b;
      unique = out;
      alreadySorted = sortedOk;
    }
  }
  if (!unique) {
    // Identify the largest canonical Disjunct input so multi-arg joins
    // (`[acc, r1, ..., rN]`) can short-circuit in O(N) when all incoming
    // leaves are already present or absorbed, and otherwise bucket by
    // `variantKey` to sort/merge only the K unique buckets instead of all N leaves.
    let firstCanonDisj = null;
    for (let i = 0; i < variants.length; i++) {
      const vi = variants[i];
      if (vi && vi.kind === V.DISJUNCT && isCanonicalDisjunct(vi) &&
          Array.isArray(vi.variants) && vi.variants.length >= 2) {
        if (!firstCanonDisj || vi.variants.length > firstCanonDisj.variants.length) {
          firstCanonDisj = vi;
        }
      }
    }
    const flat = [];
    const stack = [];
    const seenDisj = variants.length >= 4 ? new Set() : null;
    const seenLeaf = seenDisj ? new Set() : null;
    if (seenDisj && firstCanonDisj) seenDisj.add(firstCanonDisj);
    for (let i = variants.length - 1; i >= 0; i--) {
      if (variants[i] !== firstCanonDisj) stack.push(variants[i]);
    }
    let sawTop = null;
    while (stack.length > 0) {
      const v = stack.pop();
      if (!v || v.kind === V.BOTTOM) continue;
      if (v.kind === V.TOP) {
        sawTop = v;
        break;
      }
      if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
        if (seenDisj) {
          if (seenDisj.has(v)) continue;
          seenDisj.add(v);
        }
        for (let i = v.variants.length - 1; i >= 0; i--) stack.push(v.variants[i]);
      } else {
        if (seenLeaf) {
          if (seenLeaf.has(v)) continue;
          seenLeaf.add(v);
        }
        flat.push(v);
      }
    }
    if (sawTop) {
      const labelsAcc = new Set();
      const idsAcc = new Set();
      let accVal = null;
      for (let i = 0; i < variants.length; i++) {
        const w = variants[i];
        if (!w || w.kind === V.BOTTOM) continue;
        if (w.labels && w.labels.size > 0) {
          for (const l of w.labels) labelsAcc.add(l);
        }
        if (w.assumptionIds) {
          for (let j = 0; j < w.assumptionIds.length; j++) idsAcc.add(w.assumptionIds[j]);
        }
        if (accVal === null) {
          accVal = w;
        } else {
          const mergedS = mergeSanitizedFor(accVal, w, db);
          const mergedL = unionLabels(accVal, w);
          let next = top(provenance || (sawTop.provenance || []), mergedL);
          if (mergedS && mergedS.size > 0) next = withSanitizedFor(next, mergedS);
          accVal = next;
        }
      }
      const t = top(
        provenance || (sawTop.provenance || []),
        labelsAcc.size > 0 ? freezeSet(labelsAcc) : EMPTY_LABELS,
        idsAcc.size > 0 ? Array.from(idsAcc) : null
      );
      const finalSan = accVal && accVal.sanitizedFor && accVal.sanitizedFor.size > 0
        ? accVal.sanitizedFor : null;
      return finalSan ? withSanitizedFor(t, finalSan) : t;
    }
    const collapseSortedRuns = (arr) => {
      const n = arr.length;
      if (n <= 1) return { list: arr, sorted: true };
      const out = [];
      let sortedOk = true;
      let i = 0;
      while (i < n) {
        const rep = arr[i];
        let j = i + 1;
        while (j < n && (arr[j] === rep || cmpVariantKeys(rep, arr[j]) === 0)) j++;
        if (j === i + 1) {
          out.push(rep);
        } else {
          // Deduplicate exact reference repeats before merging.
          let bucket = null;
          let prev = rep;
          for (let k = i + 1; k < j; k++) {
            const ak = arr[k];
            if (ak === rep || ak === prev) continue;
            if (!bucket) bucket = [rep];
            bucket.push(ak);
            prev = ak;
          }
          if (!bucket) {
            out.push(rep);
          } else {
            const merged = bucket.length === 2
              ? mergeDuplicateVariant(bucket[0], bucket[1], db, _memo)
              : mergeDuplicateBucket(bucket, db, _memo);
            if (merged !== rep && cmpVariantKeys(merged, rep) !== 0) sortedOk = false;
            out.push(merged);
          }
        }
        i = j;
      }
      return { list: out, sorted: sortedOk };
    };
    if (firstCanonDisj && flat.length === 0) {
      if (!provenance || provenance === firstCanonDisj.provenance) return firstCanonDisj;
      unique = firstCanonDisj.variants.slice();
      alreadySorted = true;
    } else if (firstCanonDisj && flat.length === 1) {
      const fv = firstCanonDisj.variants;
      const x = flat[0];
      let lo = 0;
      let hi = fv.length;
      let hitIdx = -1;
      while (lo < hi) {
        const mid = (lo + hi) >>> 1;
        const c = cmpVariantKeys(fv[mid], x);
        if (c === 0) { hitIdx = mid; break; }
        if (c < 0) lo = mid + 1;
        else hi = mid;
      }
      if (hitIdx !== -1) {
        const merged = mergeDuplicateVariant(fv[hitIdx], x, db, _memo);
        if (merged === fv[hitIdx] && (!provenance || provenance === firstCanonDisj.provenance)) {
          return firstCanonDisj;
        }
        unique = fv.slice();
        unique[hitIdx] = merged;
        alreadySorted = (merged === fv[hitIdx] || cmpVariantKeys(merged, x) === 0);
      } else {
        unique = new Array(fv.length + 1);
        for (let i = 0; i < lo; i++) unique[i] = fv[i];
        unique[lo] = x;
        for (let i = lo; i < fv.length; i++) unique[i + 1] = fv[i];
        alreadySorted = true;
      }
    } else if (!firstCanonDisj && flat.length === 0) {
      return BOTTOM_VALUE;
    } else if (!firstCanonDisj && flat.length === 1) {
      return flat[0];
    } else if (!firstCanonDisj && flat.length === 2) {
      const f0 = flat[0];
      const f1 = flat[1];
      if (f0 === f1) return f0;
      const c = cmpVariantKeys(f0, f1);
      if (c === 0) return mergeDuplicateVariant(f0, f1, db, _memo);
      unique = c < 0 ? [f0, f1] : [f1, f0];
      alreadySorted = true;
    } else if (!firstCanonDisj) {
      flat.sort(cmpVariantKeys);
      const col = collapseSortedRuns(flat);
      unique = col.list;
      alreadySorted = col.sorted;
    } else {
      flat.sort(cmpVariantKeys);
      const col = collapseSortedRuns(flat);
      let bv = col.list;
      if (!col.sorted) {
        bv.sort(cmpVariantKeys);
        const col2 = collapseSortedRuns(bv);
        bv = col2.list;
      }
      const av = firstCanonDisj.variants;
      const al = av.length;
      const bl = bv.length;
      const out = [];
      let ia = 0;
      let ib = 0;
      let allInA = true;
      let sortedOk = true;
      while (ia < al && ib < bl) {
        const va = av[ia];
        const vb = bv[ib];
        if (va === vb) {
          out.push(va);
          ia++;
          ib++;
        } else {
          const c = cmpVariantKeys(va, vb);
          if (c < 0) {
            out.push(va);
            ia++;
          } else if (c > 0) {
            out.push(vb);
            allInA = false;
            ib++;
          } else {
            const merged = mergeDuplicateVariant(va, vb, db, _memo);
            if (merged !== va) {
              allInA = false;
              if (merged !== vb && cmpVariantKeys(merged, va) !== 0) sortedOk = false;
            }
            out.push(merged);
            ia++;
            ib++;
          }
        }
      }
      while (ia < al) out.push(av[ia++]);
      if (ib < bl) {
        allInA = false;
        while (ib < bl) out.push(bv[ib++]);
      }
      if (allInA && (!provenance || provenance === firstCanonDisj.provenance)) {
        return firstCanonDisj;
      }
      unique = out;
      alreadySorted = sortedOk;
    }

    if (unique.length === 1) return unique[0];
  }

  // Fast path for non-subsuming 2-variant disjuncts (e.g. `Object | Object`,
  // `Object | null`, `Object | undefined`, `Closure | Closure`): neither
  // variant can subsume the other and neither carries `inBoundsOf`, so skip
  // the full subsumption classification loop and build the envelope directly.
  if (unique.length === 2) {
    const u0 = unique[0];
    const u1 = unique[1];
    const k0 = u0.kind;
    const k1 = u1.kind;
    const isRef0 = k0 === V.OBJECT || k0 === V.CLOSURE || k0 === V.BOUND_METHOD;
    const isRef1 = k1 === V.OBJECT || k1 === V.CLOSURE || k1 === V.BOUND_METHOD;
    const isNullish0 = k0 === V.CONCRETE && (u0.value === null || u0.value === undefined);
    const isNullish1 = k1 === V.CONCRETE && (u1.value === null || u1.value === undefined);
    if ((isRef0 && (isRef1 || isNullish1)) || (isNullish0 && isRef1)) {
      if ((!u0.labels || u0.labels.size === 0) && (!u1.labels || u1.labels.size === 0) &&
          !u0.sanitizedFor && !u1.sanitizedFor && !u0._via && !u1._via &&
          (!u0.assumptionIds || u0.assumptionIds.length === 0) &&
          (!u1.assumptionIds || u1.assumptionIds.length === 0) &&
          !u0.typeNames && !u1.typeNames) {
        if (!alreadySorted && cmpVariantKeys(u0, u1) > 0) {
          unique[0] = u1;
          unique[1] = u0;
        }
        const env2 = {
          kind: V.DISJUNCT,
          variants: Object.freeze(unique),
          typeName: null,
          provenance: provenance ? freezeProvenance(provenance) : mergeProvenance(unique[0], unique[1]),
          labels: EMPTY_LABELS,
          assumptionIds: EMPTY_IDS,
        };
        const t0 = u0.typeName;
        const t1 = u1.typeName;
        if (t0 && t1) {
          env2.typeNames = t0 === t1 ? singletonTypeSet(t0) : freezeSet([t0, t1]);
        } else if (t0) {
          env2.typeNames = singletonTypeSet(t0);
        } else if (t1) {
          env2.typeNames = singletonTypeSet(t1);
        }
        return Object.freeze(env2);
      }
    }
  }

  // Exact set-theoretic subsumption and merging of pure primitive/interval/
  // string-pattern/opaque variants: `{x} ⊆ S`, `S1 ⊆ ⋃ U_j`, `[a, b] ⊆ [c, d]`,
  // `Concrete/OneOf/Interval ⊆ Opaque(PrimType)`, `Opaque(PlainType) ⊆ Opaque(null)`,
  // interval-trimming of `OneOf`, and same-type/same-metadata `OneOf` union
  // yield identical concrete value sets with zero over-approximation while
  // keeping disjuncts compact.
  // Bitmasks (1=String, 2=Number, 4=Boolean, 8=BigInt) split by taintiness
  // (empty labels vs non-empty labels) since all opaque subsumption checks
  // require identical label sets (`sameLabelsAndSan`).
  let oneOfCount = 0;
  let intervalCount = 0;
  let ibCount = 0;
  let ivTaintMask = 0; // bit 1 = untainted, bit 2 = tainted
  let concUntaintedMask = 0;
  let concTaintedMask = 0;
  let patStrTaintMask = 0;
  let plainStrTaintMask = 0;
  let primOpqUntaintedMask = 0;
  let primOpqTaintedMask = 0;
  let dupPrimOpqSameMask = false;
  let untypedOpqTaintMask = 0;
  let plainTypedOpqTaintMask = 0;
  let otherTypedOpqTaintMask = 0;
  let multiTypeNamesOpqTaintMask = 0;
  let notArrayUntypedTaintMask = 0;
  let arrayOpqTaintMask = 0;
  for (let i = 0; i < unique.length; i++) {
    const u = unique[i];
    const k = u.kind;
    if (k === V.OBJECT || k === V.CLOSURE || k === V.BOUND_METHOD) continue;
    if (u.inBoundsOf && u.inBoundsOf.size > 0 && !u.formula &&
        (k === V.CONCRETE || k === V.ONE_OF || k === V.INTERVAL)) {
      ibCount++;
    }
    const isTainted = !!(u.labels && u.labels.size > 0);
    const tBit = isTainted ? 2 : 1;
    if (k === V.ONE_OF) {
      oneOfCount++;
    } else if (k === V.INTERVAL) {
      intervalCount++;
      ivTaintMask |= tBit;
    } else if (k === V.CONCRETE) {
      const tv = typeof u.value;
      const b = tv === 'string' ? 1 : tv === 'number' ? 2 : tv === 'boolean' ? 4 : tv === 'bigint' ? 8 : 0;
      if (b !== 0) {
        if (isTainted) concTaintedMask |= b;
        else concUntaintedMask |= b;
      }
    } else if (k === V.OPAQUE &&
               !u.entityId && !u.domCell && !u.globalName && !u.boundCall && !u.innerType) {
      const tn = u.typeName;
      if (tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt') {
        const b = tn === 'String' ? 1 : tn === 'Number' ? 2 : tn === 'Boolean' ? 4 : 8;
        if (isTainted) {
          if ((primOpqTaintedMask & b) !== 0) dupPrimOpqSameMask = true;
          primOpqTaintedMask |= b;
        } else {
          if ((primOpqUntaintedMask & b) !== 0) dupPrimOpqSameMask = true;
          primOpqUntaintedMask |= b;
        }
        if (tn === 'String') {
          if (u.strPattern) patStrTaintMask |= tBit;
          else { plainStrTaintMask |= tBit; plainTypedOpqTaintMask |= tBit; }
        } else {
          plainTypedOpqTaintMask |= tBit;
        }
      } else if (!tn) {
        if (u.typeNames && u.typeNames.size > 0) {
          if (!u.strPattern && !u.symbolName) {
            plainTypedOpqTaintMask |= tBit;
            multiTypeNamesOpqTaintMask |= tBit;
          }
        } else if (u.notArray === true) {
          notArrayUntypedTaintMask |= tBit;
        } else if (!u.strPattern && !u.symbolName) {
          untypedOpqTaintMask |= tBit;
        }
      } else if (tn === 'Array') {
        if (!u.strPattern && !u.symbolName) {
          arrayOpqTaintMask |= tBit;
          plainTypedOpqTaintMask |= tBit;
        }
      } else if (PLAIN_JS_OPAQUE_TYPES.has(tn)) {
        if (!u.strPattern && !u.symbolName) {
          plainTypedOpqTaintMask |= tBit;
        }
      } else if (!u.strPattern && !u.symbolName) {
        otherTypedOpqTaintMask |= tBit;
      }
    }
  }
  const hasPureOpaque = (primOpqUntaintedMask | primOpqTaintedMask | untypedOpqTaintMask | arrayOpqTaintMask | plainTypedOpqTaintMask | otherTypedOpqTaintMask) !== 0;
  const hasPatAndPlainStr = (patStrTaintMask & plainStrTaintMask) !== 0;
  const hasPatAndUntyped = (patStrTaintMask & untypedOpqTaintMask) !== 0;
  const hasPatSubsumer = hasPatAndPlainStr || hasPatAndUntyped;
  const hasNotArrAndArr = (notArrayUntypedTaintMask & arrayOpqTaintMask) !== 0;
  const needSubsumption =
    oneOfCount > 0 ||
    intervalCount > 1 ||
    (intervalCount === 1 && (
      ((ivTaintMask & 1) !== 0 && (((concUntaintedMask | primOpqUntaintedMask) & 2) !== 0 || (untypedOpqTaintMask & 1) !== 0)) ||
      ((ivTaintMask & 2) !== 0 && (((concTaintedMask | primOpqTaintedMask) & 2) !== 0 || (untypedOpqTaintMask & 2) !== 0))
    )) ||
    hasPatSubsumer ||
    hasNotArrAndArr ||
    dupPrimOpqSameMask ||
    ((primOpqUntaintedMask & concUntaintedMask) !== 0) ||
    ((primOpqTaintedMask & concTaintedMask) !== 0) ||
    ((untypedOpqTaintMask & plainTypedOpqTaintMask) !== 0) ||
    ((multiTypeNamesOpqTaintMask & (plainTypedOpqTaintMask | otherTypedOpqTaintMask)) !== 0) ||
    ((untypedOpqTaintMask & 1) !== 0 && primOpqUntaintedMask !== 0) ||
    ((untypedOpqTaintMask & 2) !== 0 && primOpqTaintedMask !== 0);
  if (needSubsumption) {
    const dropped = new Array(unique.length).fill(false);
    const purePrimIdx = [];
    const pureOpaqueIdx = hasPureOpaque ? [] : null;
    const notArrayUntypedIdx = hasNotArrAndArr ? [] : null;
    const constrainedOpaqueIdx = ((primOpqUntaintedMask | primOpqTaintedMask | patStrTaintMask) !== 0) ? [] : null;
    const plainStrIdx = hasPatAndPlainStr ? [] : null;
    const patStrIdx = hasPatSubsumer ? [] : null;
    for (let i = 0; i < unique.length; i++) {
      const u = unique[i];
      const uk = u.kind;
      if ((uk === V.CONCRETE || uk === V.ONE_OF || uk === V.INTERVAL) && isPureSubsumablePrim(u)) {
        purePrimIdx.push(i);
      } else if (uk === V.OPAQUE && !u.entityId && !u.domCell && !u.globalName &&
                 !u.boundCall && !u.innerType) {
        if (isPureSubsumableOpaque(u)) {
          if (u.typeName === 'String') {
            if (u.strPattern) {
              if (patStrIdx) patStrIdx.push(i);
            } else if (plainStrIdx) {
              plainStrIdx.push(i);
            }
          }
          if (pureOpaqueIdx && !u.strPattern && !u.symbolName &&
              (isPlainJsTypeNames(u.typeNames) || multiTypeNamesOpqTaintMask !== 0)) {
            pureOpaqueIdx.push(i);
          }
        } else if (notArrayUntypedIdx && isPureNotArrayUntypedOpaque(u)) {
          notArrayUntypedIdx.push(i);
        } else if (constrainedOpaqueIdx && !u.typeNames && isSubsumableByPureOpaque(u) &&
                   (u.typeName === 'String' || u.typeName === 'Number' ||
                    u.typeName === 'Boolean' || u.typeName === 'BigInt')) {
          constrainedOpaqueIdx.push(i);
        }
      }
    }
    let anyChanged = false;
    // Exact Boolean complementarity: `Opaque(null, notArray: true) ∪ Opaque('Array')`
    // with identical metadata equals unconstrained `Opaque(null)`.
    if (notArrayUntypedIdx && notArrayUntypedIdx.length > 0 && pureOpaqueIdx && pureOpaqueIdx.length > 0) {
      for (let ni = 0; ni < notArrayUntypedIdx.length; ni++) {
        const i = notArrayUntypedIdx[ni];
        if (dropped[i]) continue;
        const u = unique[i];
        for (let oi = 0; oi < pureOpaqueIdx.length; oi++) {
          const j = pureOpaqueIdx[oi];
          if (dropped[j]) continue;
          const v = unique[j];
          if (v.typeName !== 'Array' || (v.typeNames && v.typeNames.size > 0)) continue;
          if (sameMeta(u, v)) {
            const copy = Object.assign({}, absorbMeta(u, v));
            delete copy.notArray;
            const merged = Object.freeze(copy);
            unique[i] = merged;
            alreadySorted = false;
            dropped[j] = true;
            pureOpaqueIdx.push(i);
            anyChanged = true;
            break;
          }
        }
      }
    }
    if (patStrIdx && patStrIdx.length > 0) {
      for (let pi = 0; pi < patStrIdx.length; pi++) {
        const i = patStrIdx[pi];
        const v = unique[i];
        let matched = false;
        if (plainStrIdx && plainStrIdx.length > 0) {
          for (let pj = 0; pj < plainStrIdx.length; pj++) {
            const j = plainStrIdx[pj];
            if (dropped[j]) continue;
            if (sameLabelsAndSubsumedSan(unique[j], v, db) &&
                SEMANTIC_FACETS.jsonDecoded.leq(v, unique[j]) &&
                SEMANTIC_FACETS.jsonOrProto.leq(v, unique[j])) {
              unique[j] = absorbMeta(unique[j], v);
              dropped[i] = true;
              anyChanged = true;
              matched = true;
              break;
            }
          }
        }
        if (!matched && hasPatAndUntyped && pureOpaqueIdx && pureOpaqueIdx.length > 0) {
          for (let oj = 0; oj < pureOpaqueIdx.length; oj++) {
            const j = pureOpaqueIdx[oj];
            if (dropped[j]) continue;
            const u = unique[j];
            if (u.typeName || (u.typeNames && u.typeNames.size > 0)) continue;
            if (sameLabelsAndSubsumedSan(u, v, db) &&
                SEMANTIC_FACETS.jsonDecoded.leq(v, u) &&
                SEMANTIC_FACETS.jsonOrProto.leq(v, u)) {
              unique[j] = absorbMeta(unique[j], v);
              dropped[i] = true;
              anyChanged = true;
              break;
            }
          }
        }
      }
    }
    if (pureOpaqueIdx && pureOpaqueIdx.length > 0 && constrainedOpaqueIdx && constrainedOpaqueIdx.length > 0) {
      for (let ci = 0; ci < constrainedOpaqueIdx.length; ci++) {
        const i = constrainedOpaqueIdx[ci];
        if (dropped[i]) continue;
        const v = unique[i];
        for (let oi = 0; oi < pureOpaqueIdx.length; oi++) {
          const j = pureOpaqueIdx[oi];
          if (dropped[j]) continue;
          const u = unique[j];
          if (u.typeNames && u.typeNames.size > 0) continue;
          if (u.typeName && u.typeName !== v.typeName) continue;
          if (sameLabelsAndSubsumedSan(u, v, db) &&
              SEMANTIC_FACETS.jsonDecoded.leq(v, u) &&
              SEMANTIC_FACETS.jsonOrProto.leq(v, u)) {
            unique[j] = absorbMeta(unique[j], v);
            dropped[i] = true;
            anyChanged = true;
            break;
          }
        }
      }
    }
    // Pass 0: exact subsumption by pure Opaque variants:
    //   - `Opaque(String/Number/Boolean/BigInt)` subsumes same-labels/subsumed-sanitizedFor
    //     pure primitives of the matching JS type (when jsonDecoded/jsonOrProto
    //     closure holds).
    //   - Untyped `Opaque(null)` subsumes same-labels/subsumed-sanitizedFor pure
    //     `Opaque(String|Number|Boolean|Object|Array|Function)` (including plain-JS
    //     covariant `typeNames` sets with zero DOM/WebIDL subtypes) and pure
    //     primitives (when jsonDecoded/jsonOrProto closure holds).
    if (pureOpaqueIdx && pureOpaqueIdx.length > 0) {
      for (let pi = 0; pi < purePrimIdx.length; pi++) {
        const i = purePrimIdx[pi];
        if (dropped[i]) continue;
        const v = unique[i];
        for (let oi = 0; oi < pureOpaqueIdx.length; oi++) {
          const j = pureOpaqueIdx[oi];
          if (dropped[j]) continue;
          const u = unique[j];
          if (opaqueSubsumesPrim(u, v, db)) {
            unique[j] = absorbMeta(unique[j], v);
            dropped[i] = true;
            anyChanged = true;
            break;
          }
        }
      }
      for (let oi = 0; oi < pureOpaqueIdx.length; oi++) {
        const i = pureOpaqueIdx[oi];
        if (dropped[i]) continue;
        const v = unique[i];
        const hasVTypes = !!(v.typeName || (v.typeNames && v.typeNames.size > 0));
        if (!hasVTypes) continue;
        const isPlainTyped = v.typeName
          ? PLAIN_JS_OPAQUE_TYPES.has(v.typeName)
          : isPlainJsTypeNames(v.typeNames);
        for (let oj = 0; oj < pureOpaqueIdx.length; oj++) {
          const j = pureOpaqueIdx[oj];
          if (j === i || dropped[j]) continue;
          const u = unique[j];
          const uUntyped = !u.typeName && !(u.typeNames && u.typeNames.size > 0);
          let uCoversTypes = false;
          let sameTypeSet = false;
          if (uUntyped) {
            uCoversTypes = isPlainTyped;
          } else if (u.typeNames && u.typeNames.size > 0) {
            if (v.typeName) {
              uCoversTypes = u.typeNames.has(v.typeName);
            } else if (v.typeNames && v.typeNames.size > 0 && v.typeNames.size <= u.typeNames.size) {
              uCoversTypes = true;
              for (const tn of v.typeNames) {
                if (!u.typeNames.has(tn)) { uCoversTypes = false; break; }
              }
              if (uCoversTypes && v.typeNames.size === u.typeNames.size) sameTypeSet = true;
            }
          }
          if (!uCoversTypes) continue;
          if (sameTypeSet && j > i && sanitizedForEqual(u.sanitizedFor, v.sanitizedFor) &&
              !!u.jsonDecoded === !!v.jsonDecoded && !!u.jsonOrProto === !!v.jsonOrProto &&
              !!u.noStringProto === !!v.noStringProto) {
            continue;
          }
          if (sameLabelsAndSubsumedSan(u, v, db) &&
              SEMANTIC_FACETS.jsonDecoded.leq(v, u) &&
              SEMANTIC_FACETS.jsonOrProto.leq(v, u) &&
              SEMANTIC_FACETS.noStringProto.leq(v, u)) {
            unique[j] = absorbMeta(unique[j], v);
            dropped[i] = true;
            anyChanged = true;
            break;
          }
        }
      }
    }
    // Pass 1: exact interval-subsumption and exact trimming of pure OneOfs
    // against same-meta Intervals.
    if (intervalCount > 1) {
      for (let pi = 0; pi < purePrimIdx.length; pi++) {
        const i = purePrimIdx[pi];
        if (dropped[i]) continue;
        const v = unique[i];
        if (v.kind === V.INTERVAL) {
          let holder = -1;
          for (let pj = 0; pj < purePrimIdx.length; pj++) {
            const j = purePrimIdx[pj];
            if (j === i || dropped[j]) continue;
            const u = unique[j];
            if (u.kind !== V.INTERVAL || !sameMeta(u, v) || !formulaSubsumes(u, v)) continue;
            if (u.lo <= v.lo && v.hi <= u.hi && (!u.isInt || v.isInt)) {
              if (u.lo === v.lo && u.hi === v.hi && u.isInt === v.isInt && sameFormula(u, v) && j > i) continue;
              holder = j;
              break;
            }
          }
          if (holder !== -1) {
            unique[holder] = absorbMeta(unique[holder], v);
            dropped[i] = true;
            anyChanged = true;
          }
        }
      }
    }
    if (intervalCount > 0 && oneOfCount > 0) {
      for (let pi = 0; pi < purePrimIdx.length; pi++) {
        const i = purePrimIdx[pi];
        if (dropped[i]) continue;
        const v = unique[i];
        if (v.kind !== V.ONE_OF || !Array.isArray(v.values) || v.values.length === 0) continue;
        let trimmed = null;
        const ivHolders = [];
        for (let k = 0; k < v.values.length; k++) {
          const x = v.values[k];
          let hj = -1;
          if (typeof x === 'number' && !Number.isNaN(x) && !Object.is(x, -0)) {
            for (let pj = 0; pj < purePrimIdx.length; pj++) {
              const j = purePrimIdx[pj];
              if (j === i || dropped[j]) continue;
              const u = unique[j];
              if (u.kind !== V.INTERVAL || !sameMeta(u, v) || !formulaSubsumes(u, v)) continue;
              if (u.lo <= x && x <= u.hi && (!u.isInt || Number.isInteger(x))) {
                hj = j;
                break;
              }
            }
          }
          if (hj !== -1) {
            if (!trimmed) trimmed = v.values.slice(0, k);
            if (ivHolders.indexOf(hj) === -1) ivHolders.push(hj);
          } else if (trimmed) {
            trimmed.push(x);
          }
        }
        if (trimmed) {
          for (let hi = 0; hi < ivHolders.length; hi++) {
            unique[ivHolders[hi]] = absorbMeta(unique[ivHolders[hi]], v);
          }
          if (trimmed.length === 0) {
            dropped[i] = true;
          } else if (trimmed.length === 1) {
            const cBase = concrete(trimmed[0], inferTypeName(trimmed[0]), v.provenance, v.labels);
            unique[i] = applyPureMeta(cBase, v, v.provenance, v.assumptionIds, v._via);
            alreadySorted = false;
          } else {
            const oBase = oneOf(trimmed, null, v.provenance, v.labels);
            unique[i] = applyPureMeta(oBase, v, v.provenance, v.assumptionIds, v._via);
            alreadySorted = false;
          }
          anyChanged = true;
        }
      }
    }
    // Pass 2: exact union of same-meta same-primitive-type pure OneOf + peer
    // Concrete/OneOf variants (and same-meta mixed-type OneOfs) into a single
    // canonical OneOf whenever at least one peer is already a OneOf (preserving
    // `disjunct([Concrete('a'), Concrete('b')])` variant identity).
    if (oneOfCount > 0) {
      for (let pi = 0; pi < purePrimIdx.length; pi++) {
        const i = purePrimIdx[pi];
        if (dropped[i]) continue;
        const base = unique[i];
        const mk = pureMergeKind(base);
        if (!mk) continue;
        let peers = null;
        let hasOneOfPeer = base.kind === V.ONE_OF;
        for (let pj = pi + 1; pj < purePrimIdx.length; pj++) {
          const j = purePrimIdx[pj];
          if (dropped[j]) continue;
          const other = unique[j];
          if (pureMergeKind(other) !== mk) continue;
          if (!sameMeta(base, other) || !sameFormula(base, other)) continue;
          if (!peers) peers = [i];
          peers.push(j);
          if (other.kind === V.ONE_OF) hasOneOfPeer = true;
        }
        if (peers && hasOneOfPeer) {
          const vals = [];
          let prov = base.provenance;
          let ids = base.assumptionIds || null;
          let via = base._via || null;
          let kss = (typeof base._keySourceSym === 'string' && base._keySourceSym.length > 0) ? base._keySourceSym : null;
          let kssConflict = false;
          for (let k = 0; k < peers.length; k++) {
            const u = unique[peers[k]];
            if (u.kind === V.CONCRETE) vals.push(u.value);
            else for (let vi = 0; vi < u.values.length; vi++) vals.push(u.values[vi]);
            if (k > 0) {
              prov = mergeProvenance({ provenance: prov }, u);
              ids = unionAssumptionIds({ assumptionIds: ids }, u);
              via = mergeVia(via, u._via);
              const uKss = (typeof u._keySourceSym === 'string' && u._keySourceSym.length > 0) ? u._keySourceSym : null;
              if (uKss && !kssConflict) {
                if (kss === null) kss = uKss;
                else if (kss !== uKss) { kss = null; kssConflict = true; }
              }
              dropped[peers[k]] = true;
            }
          }
          const mergedType = mk === '*mixed*' ? null : mk;
          const oBase = oneOf(vals, mergedType, prov, base.labels);
          const mergedVal = (oBase.kind === V.ONE_OF && oBase.values.length === 1)
            ? applyPureMeta(concrete(oBase.values[0], inferTypeName(oBase.values[0]), prov, base.labels), base, prov, ids, via, kss)
            : applyPureMeta(oBase, base, prov, ids, via, kss);
          unique[i] = mergedVal;
          alreadySorted = false;
          anyChanged = true;
        }
      }
    }
    // Pass 3: exact single- and multi-variant subsumption for remaining pure
    // Concrete and OneOf variants (e.g. Concrete covered by Interval or mixed
    // OneOf; typed OneOf covered by mixed OneOf or union of Interval + OneOf).
    if (purePrimIdx.length > 1) {
      for (let pi = 0; pi < purePrimIdx.length; pi++) {
        const i = purePrimIdx[pi];
        if (dropped[i]) continue;
        const v = unique[i];
        if (v.kind === V.CONCRETE) {
          let holder = -1;
          for (let pj = 0; pj < purePrimIdx.length; pj++) {
            const j = purePrimIdx[pj];
            if (j === i || dropped[j]) continue;
            const u = unique[j];
            if (!sameMeta(u, v) || !formulaSubsumes(u, v)) continue;
            if (u.kind === V.CONCRETE && Object.is(u.value, v.value)) {
              if (sameFormula(u, v) && j > i) continue;
              holder = j;
              break;
            }
            if (u.kind === V.ONE_OF && _oneOfHasValue(u, v.value)) {
              holder = j;
              break;
            }
            if (u.kind === V.INTERVAL && typeof v.value === 'number' &&
                !Number.isNaN(v.value) && !Object.is(v.value, -0) &&
                u.lo <= v.value && v.value <= u.hi && (!u.isInt || Number.isInteger(v.value))) {
              holder = j;
              break;
            }
          }
          if (holder !== -1) {
            unique[holder] = absorbMeta(unique[holder], v);
            dropped[i] = true;
            anyChanged = true;
          }
        } else if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          let singleHolder = -1;
          for (let pj = 0; pj < purePrimIdx.length; pj++) {
            const j = purePrimIdx[pj];
            if (j === i || dropped[j]) continue;
            const u = unique[j];
            if (u.kind !== V.ONE_OF || !Array.isArray(u.values) || !sameMeta(u, v) || !formulaSubsumes(u, v)) continue;
            if (u.values.length < v.values.length) continue;
            if (u.values.length === v.values.length && sameFormula(u, v) && j > i) continue;
            let allIn = true;
            for (let k = 0; k < v.values.length; k++) {
              if (!_oneOfHasValue(u, v.values[k])) { allIn = false; break; }
            }
            if (allIn) { singleHolder = j; break; }
          }
          if (singleHolder !== -1) {
            unique[singleHolder] = absorbMeta(unique[singleHolder], v);
            dropped[i] = true;
            anyChanged = true;
          } else {
            // Exact multi-variant cover: drop pure `ONE_OF` whenever every
            // member is already contained in the union of other non-dropped pure
            // `{CONCRETE, INTERVAL, ONE_OF}` variants with matching metadata.
            let allCovered = true;
            const holders = [];
            for (let k = 0; k < v.values.length; k++) {
              const x = v.values[k];
              let hj = -1;
              for (let pj = 0; pj < purePrimIdx.length; pj++) {
                const j = purePrimIdx[pj];
                if (j === i || dropped[j]) continue;
                const u = unique[j];
                if (!sameMeta(u, v) || !formulaSubsumes(u, v)) continue;
                if (elemCoveredBy(u, x)) { hj = j; break; }
              }
              if (hj === -1) { allCovered = false; break; }
              if (holders.indexOf(hj) === -1) holders.push(hj);
            }
            if (allCovered && holders.length > 0) {
              for (let hi = 0; hi < holders.length; hi++) {
                const hj = holders[hi];
                unique[hj] = absorbMeta(unique[hj], v);
              }
              dropped[i] = true;
              anyChanged = true;
            }
          }
        }
      }
    }
    if (anyChanged) {
      let wIdx = 0;
      for (let i = 0; i < unique.length; i++) {
        if (!dropped[i]) {
          unique[wIdx] = unique[i];
          wIdx++;
        }
      }
      unique.length = wIdx;
      if (unique.length === 1) return unique[0];
    }
  }
  if (unique.length >= 2 && ibCount >= 2) {
    const ibKeyOf = (v) => Array.from(v.inBoundsOf).sort().join('\0');
    const byIb = new Map();
    const droppedIb = new Array(unique.length).fill(false);
    let mergedIb = false;
    for (let i = 0; i < unique.length; i++) {
      const v = unique[i];
      if (!v || !v.inBoundsOf || v.inBoundsOf.size === 0 || v.formula) continue;
      const isNum = (v.kind === V.CONCRETE && typeof v.value === 'number' && !Number.isNaN(v.value)) ||
        (v.kind === V.ONE_OF && v.typeName === 'number' && Array.isArray(v.values) && v.values.length > 0) ||
        v.kind === V.INTERVAL;
      if (!isNum) continue;
      const k = ibKeyOf(v);
      const prevIdx = byIb.get(k);
      if (prevIdx !== undefined) {
        unique[prevIdx] = join(unique[prevIdx], v, db, _memo);
        alreadySorted = false;
        droppedIb[i] = true;
        mergedIb = true;
      } else {
        byIb.set(k, i);
      }
    }
    if (mergedIb) {
      let wIdx = 0;
      for (let i = 0; i < unique.length; i++) {
        if (!droppedIb[i]) {
          unique[wIdx] = unique[i];
          wIdx++;
        }
      }
      unique.length = wIdx;
      if (unique.length === 1) return unique[0];
    }
  }

  let singleLabels = null;
  let unionLabelsSet = null;
  let sanAcc = undefined;
  let singleIds = null;
  let unionIds = null;
  let singleType = null;
  let unionTypes = null;
  let hasAnySan = false;
  let hasAnyVia = false;
  for (let i = 0; i < unique.length; i++) {
    const v = unique[i];
    if (v._via) hasAnyVia = true;
    if (v.sanitizedFor && v.sanitizedFor.size > 0) hasAnySan = true;
    if (v.labels && v.labels.size > 0) {
      if (!unionLabelsSet) {
        if (!singleLabels) {
          singleLabels = v.labels;
        } else if (singleLabels !== v.labels) {
          if (v.labels.size <= singleLabels.size) {
            let sub = true;
            for (const l of v.labels) if (!singleLabels.has(l)) { sub = false; break; }
            if (!sub) {
              unionLabelsSet = new Set(singleLabels);
              for (const l of v.labels) unionLabelsSet.add(l);
            }
          } else {
            let sub = true;
            for (const l of singleLabels) if (!v.labels.has(l)) { sub = false; break; }
            if (sub) {
              singleLabels = v.labels;
            } else {
              unionLabelsSet = new Set(singleLabels);
              for (const l of v.labels) unionLabelsSet.add(l);
            }
          }
        }
      } else {
        for (const l of v.labels) unionLabelsSet.add(l);
      }
      if (sanAcc === undefined) {
        sanAcc = (v.sanitizedFor && v.sanitizedFor.size > 0) ? v.sanitizedFor : null;
      } else if (sanAcc !== null) {
        const vs = v.sanitizedFor;
        if (!vs || vs.size === 0) {
          sanAcc = null;
        } else if (vs !== sanAcc) {
          const inter = new Set();
          for (const x of sanAcc) if (vs.has(x)) inter.add(x);
          sanAcc = inter.size > 0 ? freezeSet(inter) : null;
        }
      }
    }
    if (v.assumptionIds && v.assumptionIds.length > 0) {
      if (!unionIds) {
        if (!singleIds) {
          singleIds = v.assumptionIds;
        } else if (singleIds !== v.assumptionIds) {
          const merged = unionAssumptionIdArrays(singleIds, v.assumptionIds);
          if (merged === singleIds) {
            // singleIds already subsumes v.assumptionIds
          } else if (merged === v.assumptionIds) {
            singleIds = v.assumptionIds;
          } else {
            unionIds = new Set(merged);
          }
        }
      } else {
        for (let j = 0; j < v.assumptionIds.length; j++) unionIds.add(v.assumptionIds[j]);
      }
    }
    if (v.typeName) {
      if (!unionTypes) {
        if (!singleType) singleType = v.typeName;
        else if (singleType !== v.typeName) {
          unionTypes = new Set([singleType, v.typeName]);
        }
      } else {
        unionTypes.add(v.typeName);
      }
    }
    if (v.typeNames && v.typeNames.size > 0) {
      if (!unionTypes) {
        unionTypes = new Set();
        if (singleType) unionTypes.add(singleType);
      }
      for (const t of v.typeNames) unionTypes.add(t);
    }
  }
  // Key-exclusion tokens (`!__proto__`, `!constructor`, `!prototype`, `!str:*`,
  // `!sub:*`) hold on a Disjunct ONLY when EVERY variant (labelled or
  // unlabelled) excludes the key — matching `mergeTaintFacts` and
  // `sanitizedForLeq` so lattice reflexivity `leq(d, clone(d))` always holds
  // and unlabelled variants cannot falsely inherit key exclusions.
  if (hasAnySan) {
    let candKeyExcl = null;
    for (let i = 0; i < unique.length; i++) {
      const vs = unique[i].sanitizedFor;
      if (vs && vs.size > 0) {
        for (const tok of vs) {
          if (isKeyExclTok(tok)) {
            if (!candKeyExcl) candKeyExcl = new Set();
            candKeyExcl.add(tok);
          }
        }
      }
    }
    if (candKeyExcl || (sanAcc && sanAcc.size > 0)) {
      let needRebuild = false;
      if (sanAcc && sanAcc.size > 0) {
        for (const x of sanAcc) {
          if (isKeyExclTok(x)) {
            let allOk = true;
            for (let i = 0; i < unique.length; i++) {
              if (!valueExcludesKey(unique[i], x)) { allOk = false; break; }
            }
            if (!allOk) { needRebuild = true; break; }
          }
        }
      }
      if (!needRebuild && candKeyExcl) {
        for (const tok of candKeyExcl) {
          if (sanAcc && sanAcc.has(tok)) continue;
          let allOk = true;
          for (let i = 0; i < unique.length; i++) {
            if (!valueExcludesKey(unique[i], tok)) { allOk = false; break; }
          }
          if (allOk) { needRebuild = true; break; }
        }
      }
      if (needRebuild) {
        const nextSan = new Set();
        if (sanAcc) {
          for (const x of sanAcc) {
            if (!isKeyExclTok(x)) nextSan.add(x);
          }
        }
        if (candKeyExcl) {
          for (const tok of candKeyExcl) {
            let allOk = true;
            for (let i = 0; i < unique.length; i++) {
              if (!valueExcludesKey(unique[i], tok)) { allOk = false; break; }
            }
            if (allOk) nextSan.add(tok);
          }
        }
        sanAcc = nextSan.size > 0 ? freezeSet(nextSan) : null;
      }
    }
  }
  const labelsOut = unionLabelsSet ? freezeSet(unionLabelsSet) : (singleLabels || EMPTY_LABELS);
  const idsOut = unionIds
    ? Object.freeze(Array.from(unionIds).sort(cmpIds))
    : (singleIds ? normalizeAssumptionIds(singleIds) : EMPTY_IDS);

  const provOut = provenance
    ? freezeProvenance(provenance)
    : mergeProvenanceMany(unique);

  if (!alreadySorted) {
    if (unique.length === 2) {
      if (cmpVariantKeys(unique[0], unique[1]) > 0) {
        const tmp = unique[0];
        unique[0] = unique[1];
        unique[1] = tmp;
      }
    } else {
      unique.sort(cmpVariantKeys);
    }
  }

  const env = {
    kind: V.DISJUNCT,
    variants: Object.freeze(unique),
    typeName: null,
    provenance: provOut,
    labels: labelsOut,
    assumptionIds: idsOut,
  };
  if (hasAnyVia) {
    let viaAcc = null;
    for (let i = 0; i < unique.length; i++) {
      const uv = unique[i] && unique[i]._via;
      if (uv && uv !== viaAcc) viaAcc = mergeVia(viaAcc, uv);
    }
    if (viaAcc && viaAcc.length > 0) env._via = viaAcc;
  }
  if (unionTypes && unionTypes.size > 0) env.typeNames = freezeSet(unionTypes);
  else if (singleType) env.typeNames = singletonTypeSet(singleType);
  if (sanAcc && sanAcc.size > 0) env.sanitizedFor = sanAcc;
  return Object.freeze(env);
}

function disjunctMap(value, fn) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind !== V.DISJUNCT) return fn(value);
  const out = [];
  const vars = value.variants;
  for (let i = 0; i < vars.length; i++) {
    const r = fn(vars[i]);
    if (r && r.kind !== V.BOTTOM) out.push(r);
  }
  if (out.length === 0) return BOTTOM_VALUE;
  if (out.length === 1) return out[0];
  return disjunct(out);
}

// --- Numeric helpers ------------------------------------------------------

function numericRange(v) {
  if (!v) return null;
  if (v.kind === V.CONCRETE && typeof v.value === 'number' && Number.isFinite(v.value)) {
    return { lo: v.value, hi: v.value, isInt: Number.isInteger(v.value) };
  }
  if (v.kind === V.ONE_OF && v.typeName === 'number') {
    let lo = Number.POSITIVE_INFINITY;
    let hi = Number.NEGATIVE_INFINITY;
    let allInt = true;
    for (let i = 0; i < v.values.length; i++) {
      const x = v.values[i];
      if (typeof x !== 'number' || !Number.isFinite(x)) return null;
      if (!Number.isInteger(x)) allInt = false;
      if (x < lo) lo = x;
      if (x > hi) hi = x;
    }
    return lo <= hi ? { lo, hi, isInt: allInt } : null;
  }
  if (v.kind === V.INTERVAL) {
    return { lo: v.lo, hi: v.hi, isInt: v.isInt !== false };
  }
  return null;
}

function makeNumericRange(lo, hi, provenance, labels, isInt) {
  if (lo === hi && Number.isFinite(lo)) {
    return concrete(lo, 'number', provenance, labels);
  }
  return interval(lo, hi, provenance, labels, isInt);
}

function isBigIntSide(v) {
  return !!(v && (
    ((v.kind === V.CONCRETE || v.kind === V.ONE_OF) && v.typeName === 'bigint') ||
    (v.kind === V.OPAQUE && v.typeName === 'BigInt')
  ));
}

function isPlainPrimitiveOpaque(v, typeName) {
  return !!(v && v.kind === V.OPAQUE && v.typeName === typeName &&
    !(v.typeNames && v.typeNames.size > 1) &&
    !v.entityId && !v.domCell && !v.globalName && !v.innerType &&
    !v.strPattern && !v.formula && !v.resolutionValue && !v.rejectionValue &&
    !v.boundCall && !v.singletonKeyId && !v.keyDerive && !v.valId && !v.freshExpando && !v.freshRandom &&
    !v.jsonDecoded && !v.jsonOrProto && !v.domHtml && !v.domTokens && !v.domEmpty && v.domExactLen == null && !v.domMainDoc && !v.domSelfTag && !v.validDateNow);
}

function isStringPatternOpaque(v) {
  return !!(v && v.kind === V.OPAQUE && v.typeName === 'String' &&
    !(v.typeNames && v.typeNames.size > 1) &&
    !v.entityId && !v.domCell && !v.globalName && !v.innerType &&
    !v.formula && !v.resolutionValue && !v.rejectionValue &&
    !v.boundCall && !v.singletonKeyId && !v.keyDerive && !v.valId && !v.freshExpando && !v.freshRandom &&
    !v.jsonDecoded && !v.jsonOrProto && !v.domHtml && !v.domTokens && !v.domEmpty && v.domExactLen == null && !v.domMainDoc && !v.domSelfTag && !v.validDateNow);
}

function commonStringPatternOfValues(vals) {
  let pre = null;
  let suf = null;
  const feedPair = (vp, vs) => {
    if (pre === null) {
      pre = vp;
      suf = vs;
      return;
    }
    if (pre.length > 0) {
      let i = 0;
      const n = Math.min(pre.length, vp.length);
      while (i < n && pre.charCodeAt(i) === vp.charCodeAt(i)) i++;
      pre = pre.slice(0, i);
    }
    if (suf.length > 0) {
      let j = 0;
      const n = Math.min(suf.length, vs.length);
      while (j < n && suf.charCodeAt(suf.length - 1 - j) === vs.charCodeAt(vs.length - 1 - j)) j++;
      suf = j > 0 ? suf.slice(suf.length - j) : '';
    }
  };
  for (let i = 0; i < vals.length; i++) {
    const v = vals[i];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.CONCRETE && typeof v.value === 'string') {
      feedPair(v.value, v.value);
    } else if (v.kind === V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values) && v.values.length > 0) {
      for (let j = 0; j < v.values.length; j++) {
        if (typeof v.values[j] !== 'string') return null;
        feedPair(v.values[j], v.values[j]);
        if (!pre && !suf) return null;
      }
    } else if (v.kind === V.OPAQUE && v.strPattern) {
      feedPair(v.strPattern.prefix || '', v.strPattern.suffix || '');
    } else {
      return null;
    }
    if (!pre && !suf) return null;
  }
  if (!pre && !suf) return null;
  return Object.freeze({ prefix: pre || '', suffix: suf || '' });
}

function attachStrPatternToOpaque(opqVal, sp) {
  if (!sp || (!sp.prefix && !sp.suffix)) return opqVal;
  return Object.freeze(Object.assign({}, opqVal, { strPattern: sp }));
}

function isNumSide(v) {
  return !!(v && (
    numericRange(v) ||
    (v.kind === V.CONCRETE && typeof v.value === 'number') ||
    isPlainPrimitiveOpaque(v, 'Number')
  ));
}

function isStringSide(v) {
  return !!(v && (
    (v.kind === V.CONCRETE && typeof v.value === 'string') ||
    (v.kind === V.ONE_OF && v.typeName === 'string') ||
    isPlainPrimitiveOpaque(v, 'String')
  ));
}

function isBoolSide(v) {
  return !!(v && (
    (v.kind === V.CONCRETE && typeof v.value === 'boolean') ||
    (v.kind === V.ONE_OF && v.typeName === 'boolean') ||
    isPlainPrimitiveOpaque(v, 'Boolean')
  ));
}

// Collapse two Opaque values carrying distinct `strPattern`s into a single
// Opaque carrying their longest common prefix/suffix (or plain Opaque).
function collapseStrPatternPair(a, b, db) {
  const facets = mergeProductFacets(a, b, 'widen', db, (x, y) => widen(x, y, db));
  const tn = (a.typeName && b.typeName && a.typeName === b.typeName) ? a.typeName : 'String';
  const base = opaque(facets.assumptionIds || [], tn, facets.provenance, facets.labels);
  return attachProductFacets(base, facets);
}

// --- Lattice operations: widen, join, leq, equals -------------------------

function attachWidenKeyAndVia(val, a, b) {
  const mOwn = SEMANTIC_FACETS.ownKeyOf.merge(a, b);
  const mForIn = SEMANTIC_FACETS.forInOf.merge(a, b);
  const mKeyFresh = SEMANTIC_FACETS.keyFresh.merge(a, b);
  const mInB = SEMANTIC_FACETS.inBoundsOf.merge(a, b);
  const mInBN = SEMANTIC_FACETS.inBoundsNextOf.merge(a, b);
  const mVia = SEMANTIC_FACETS._via.merge(a, b);
  const mProtoPath = canCarryProtoPath(val) ? SEMANTIC_FACETS._protoPath.merge(a, b) : null;
  const mKeySrc = canCarryKeySourceSym(val) ? SEMANTIC_FACETS._keySourceSym.merge(a, b) : null;
  const mJd = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.jsonDecoded.merge(a, b);
  const mJDepth = mJd ? SEMANTIC_FACETS.jsonDepth.merge(a, b) : null;
  const mJp = !mJd && val && val.kind === V.OPAQUE && SEMANTIC_FACETS.jsonOrProto.merge(a, b);
  const mNsp = mJp && SEMANTIC_FACETS.noStringProto.merge(a, b);
  const mSe = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.sliceExcl.merge(a, b);
  const mNmr = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.notMatchRe.merge(a, b);
  const mEmp = val && (val.kind === V.INTERVAL || val.kind === V.ONE_OF || val.kind === V.CONCRETE) && SEMANTIC_FACETS.execMatchPrefix.merge(a, b);
  const mDh = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.domHtml.merge(a, b);
  const mDt = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.domTokens.merge(a, b);
  const mDe = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.domEmpty.merge(a, b);
  const mDl = val && val.kind === V.OPAQUE ? SEMANTIC_FACETS.domExactLen.merge(a, b) : null;
  const mDm = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.domMainDoc.merge(a, b);
  const mDst = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.domSelfTag.merge(a, b);
  const mVdn = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.validDateNow.merge(a, b);
  if (!mOwn && !mForIn && !mKeyFresh && !mInB && !mInBN && !mVia && !mProtoPath && !mKeySrc && !mJd && !mJp && !mNsp && !mSe && !mNmr && !mEmp && !mDh && !mDt && !mDe && !mDl && !mDm && !mDst && !mVdn) return val;
  const ex = {};
  if (mOwn) ex.ownKeyOf = mOwn;
  if (mForIn) ex.forInOf = mForIn;
  if (mKeyFresh) ex.keyFresh = true;
  if (mInB) ex.inBoundsOf = mInB;
  if (mInBN) ex.inBoundsNextOf = mInBN;
  if (mVia) ex._via = mVia;
  if (mProtoPath) ex._protoPath = mProtoPath;
  if (mKeySrc) ex._keySourceSym = mKeySrc;
  if (mJd) ex.jsonDecoded = true;
  if (mJDepth !== null) ex.jsonDepth = mJDepth;
  if (mJp) ex.jsonOrProto = true;
  if (mNsp && (!val.typeName || val.typeName === 'Object' || val.typeName === 'Array' ||
      (val.typeNames && (val.typeNames.has('Object') || val.typeNames.has('Array'))))) {
    ex.noStringProto = true;
  }
  if (mSe) ex.sliceExcl = mSe;
  if (mNmr) ex.notMatchRe = mNmr;
  if (mEmp) ex.execMatchPrefix = mEmp;
  if (mDh) ex.domHtml = mDh;
  if (mDt) ex.domTokens = mDt;
  if (mDe) ex.domEmpty = true;
  if (mDl != null) ex.domExactLen = mDl;
  if (mDm) ex.domMainDoc = true;
  if (mDst) ex.domSelfTag = mDst;
  if (mVdn) ex.validDateNow = true;
  return Object.freeze(Object.assign({}, val, ex));
}

function collapseBucketToOpaque(list, opqTypeName, db) {
  let acc = list[0];
  for (let i = 1; i < list.length; i++) {
    const cur = list[i];
    const mLabels = unionLabels(acc, cur);
    const mIds = unionAssumptionIds(acc, cur);
    const mSan = mergeSanitizedFor(acc, cur, db);
    let nextAcc = attachMeta(opaque(mIds || [], opqTypeName, mergeProvenance(acc, cur), mLabels), null, mSan);
    nextAcc = attachWidenKeyAndVia(nextAcc, acc, cur);
    acc = nextAcc;
  }
  if (list.length >= 2) {
    // Pairwise collapse turns concrete siblings (e.g. `""`, `"a"`) into an
    // unconstrained `Opaque(String)` before encountering a guarded `Opaque`
    // (`!__proto__`, `!str:*`, `!sub:*`), losing exclusions that hold on EVERY
    // original element of `list`. Restore any key-exclusion token present on at
    // least one element when every element of `list` provably excludes it.
    let candToks = null;
    for (let i = 0; i < list.length; i++) {
      const vs = list[i] && list[i].sanitizedFor;
      if (!vs || vs.size === 0) continue;
      for (const tok of vs) {
        if (isKeyExclTok(tok)) {
          if (!acc.sanitizedFor || !acc.sanitizedFor.has(tok)) {
            if (!candToks) candToks = new Set();
            candToks.add(tok);
          }
        }
      }
    }
    if (candToks) {
      let extra = null;
      for (const tok of candToks) {
        let allOk = true;
        for (let i = 0; i < list.length; i++) {
          if (!valueExcludesKey(list[i], tok)) { allOk = false; break; }
        }
        if (allOk) {
          if (!extra) extra = new Set(acc.sanitizedFor || EMPTY_LABELS);
          extra.add(tok);
        }
      }
      if (extra) {
        acc = attachMeta(acc, null, freezeSet(extra));
      }
    }
  }
  return acc;
}

function tryWidenStringNmrBucket(aList, bList, db, out) {
  const onlyList = (aList.length === 0 || bList.length === 0)
    ? (aList.length > 0 ? aList : bList)
    : null;
  const srcList = onlyList || aList;
  let nmr = null;
  const aFin = [];
  const aOpq = [];
  for (let i = 0; i < srcList.length; i++) {
    const v = srcList[i];
    if (!v) return false;
    if ((v.kind === V.CONCRETE && typeof v.value === 'string') ||
        (v.kind === V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values))) {
      aFin.push(v);
    } else if (v.kind === V.OPAQUE && v.notMatchRe && typeof v.notMatchRe.source === 'string') {
      if (!nmr) {
        nmr = v.notMatchRe;
      } else if (v.notMatchRe.source !== nmr.source || (v.notMatchRe.flags || '') !== (nmr.flags || '')) {
        return false;
      }
      aOpq.push(v);
    } else {
      return false;
    }
  }
  if (!nmr || aFin.length === 0 || aOpq.length === 0) return false;
  let finOut = aFin[0];
  for (let i = 1; i < aFin.length; i++) finOut = join(finOut, aFin[i], db);
  let opqOut = aOpq[0];
  for (let i = 1; i < aOpq.length; i++) opqOut = join(opqOut, aOpq[i], db);
  if (onlyList) {
    out.push(finOut);
    out.push(opqOut);
    return true;
  }
  const bFin = [];
  const bOpq = [];
  for (let i = 0; i < bList.length; i++) {
    const v = bList[i];
    if (!v) return false;
    if ((v.kind === V.CONCRETE && typeof v.value === 'string') ||
        (v.kind === V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values))) {
      bFin.push(v);
    } else if (v.kind === V.OPAQUE && v.notMatchRe &&
        v.notMatchRe.source === nmr.source && (v.notMatchRe.flags || '') === (nmr.flags || '')) {
      bOpq.push(v);
    } else {
      return false;
    }
  }
  const aStrSet = new Set();
  if (finOut.kind === V.CONCRETE) aStrSet.add(finOut.value);
  else if (finOut.kind === V.ONE_OF && Array.isArray(finOut.values)) {
    for (let i = 0; i < finOut.values.length; i++) aStrSet.add(finOut.values[i]);
  } else {
    return false;
  }
  for (let i = 0; i < bFin.length; i++) {
    const bf = bFin[i];
    const bVals = bf.kind === V.CONCRETE ? [bf.value] : bf.values;
    for (let j = 0; j < bVals.length; j++) {
      const s = bVals[j];
      if (!aStrSet.has(s) && !notMatchReAllowsLiteral(nmr, s)) return false;
    }
  }
  for (let i = 0; i < bOpq.length; i++) {
    opqOut = widen(opqOut, bOpq[i], db);
    if (!opqOut || opqOut.kind !== V.OPAQUE || !opqOut.notMatchRe ||
        opqOut.notMatchRe.source !== nmr.source || (opqOut.notMatchRe.flags || '') !== (nmr.flags || '')) {
      return false;
    }
  }
  const absorbFinMeta = (target, src) => {
    let t = target;
    const ml = unionLabels(t, src);
    if (ml && ml !== t.labels) t = Object.freeze(Object.assign({}, t, { labels: ml }));
    const mids = unionAssumptionIds(t, src);
    const msan = mergeSanitizedFor(t, src, db);
    if ((mids && mids !== t.assumptionIds) || msan !== t.sanitizedFor) {
      t = attachMeta(t, mids, msan);
    }
    return t;
  };
  for (let i = 0; i < bFin.length; i++) {
    const bf = bFin[i];
    const bVals = bf.kind === V.CONCRETE ? [bf.value] : bf.values;
    let hasInSet = false;
    let hasOutside = false;
    for (let j = 0; j < bVals.length; j++) {
      if (aStrSet.has(bVals[j])) hasInSet = true;
      else hasOutside = true;
    }
    if (hasInSet && !hasOutside) {
      finOut = join(finOut, bf, db);
    } else {
      if (hasInSet) finOut = absorbFinMeta(finOut, bf);
      if (hasOutside) opqOut = absorbFinMeta(opqOut, bf);
    }
  }
  out.push(finOut);
  out.push(opqOut);
  return true;
}

function widenPrimitiveBucket(aList, bList, opqTypeName, db, out, thresholds) {
  if (aList.length === 0 && bList.length === 0) return;
  if (aList.length > 0 && bList.length > 0) {
    const all = aList.concat(bList);
    let hasOpaque = false;
    for (let i = 0; i < all.length; i++) {
      if (all[i].kind === V.OPAQUE) { hasOpaque = true; break; }
    }
    if (hasOpaque) {
      if (opqTypeName === 'String' && tryWidenStringNmrBucket(aList, bList, db, out)) return;
      out.push(collapseBucketToOpaque(all, opqTypeName, db));
      return;
    }
    let aAcc = aList[0];
    for (let i = 1; i < aList.length; i++) aAcc = join(aAcc, aList[i], db);
    let bAcc = bList[0];
    for (let i = 1; i < bList.length; i++) bAcc = join(bAcc, bList[i], db);
    if (aAcc.kind === V.DISJUNCT || bAcc.kind === V.DISJUNCT) {
      if (leq(bAcc, aAcc, db, null, true)) {
        const mergedIds = unionAssumptionIds(aAcc, bAcc);
        out.push(mergedIds ? attachMeta(aAcc, mergedIds, null) : aAcc);
        return;
      }
      let acc = collapseBucketToOpaque(all, opqTypeName, db);
      if (opqTypeName === 'String') {
        acc = attachStrPatternToOpaque(acc, commonStringPatternOfValues(all));
      }
      out.push(acc);
      return;
    }
    out.push(widen(aAcc, bAcc, db, null, thresholds));
  } else {
    const only = aList.length > 0 ? aList : bList;
    let hasOpaque = false;
    for (let i = 0; i < only.length; i++) {
      if (only[i].kind === V.OPAQUE) { hasOpaque = true; break; }
    }
    if (hasOpaque) {
      if (opqTypeName === 'String' && tryWidenStringNmrBucket(aList, bList, db, out)) return;
      out.push(collapseBucketToOpaque(only, opqTypeName, db));
      return;
    }
    let acc = only[0];
    for (let i = 1; i < only.length; i++) acc = join(acc, only[i], db);
    out.push(acc);
  }
}

const _widenIdempCache = new WeakMap();
const _DEFAULT_WIDEN_IDEMP_DB = Object.freeze({});

// Exact WeakMap-cached predicate: true iff `a` (a V.DISJUNCT) is already a
// fixpoint of every internal collapse rule executed by `widen` (primitive
// bucket collapse, duplicate closure functionId, TypeDB subtype->supertype
// fold, duplicate plain-opaque base key, and untyped-opaque absorption).
function isWidenIdempotentDisjunct(a, db) {
  const dbKey = db || _DEFAULT_WIDEN_IDEMP_DB;
  let byVal = _widenIdempCache.get(dbKey);
  if (byVal) {
    const hit = byVal.get(a);
    if (hit !== undefined) return hit;
  } else {
    byVal = new WeakMap();
    _widenIdempCache.set(dbKey, byVal);
  }
  const avs = a.variants;
  let ok = true;
  if (Array.isArray(avs) && avs.length > 1) {
    let nNum = 0, nBig = 0, nStr = 0, nStrFin = 0, nStrNmr = 0, nBool = 0;
    let closIds = null;
    let plainTyped = null;
    let namedSymNames = null;
    let hasUnnamedSym = false;
    let hasUntypedPlainOpq = false;
    let plainJsOpqCount = 0;
    let spCount = 0;
    let klCount = 0;
    let opqs = null;
    for (let i = 0; i < avs.length; i++) {
      const v = avs[i];
      if (!v) continue;
      if (isNumSide(v)) { if (++nNum > 1) { ok = false; break; } continue; }
      if (isBigIntSide(v)) { if (++nBig > 1) { ok = false; break; } continue; }
      if (isStringSide(v)) {
        nStr++;
        if ((v.kind === V.CONCRETE && typeof v.value === 'string') ||
            (v.kind === V.ONE_OF && v.typeName === 'string')) {
          nStrFin++;
        } else if (v.kind === V.OPAQUE && v.notMatchRe && typeof v.notMatchRe.source === 'string') {
          nStrNmr++;
        }
        if (nStr > 1 && !(nStr === 2 && nStrFin === 1 && nStrNmr === 1)) { ok = false; break; }
        continue;
      }
      if (isBoolSide(v)) { if (++nBool > 1) { ok = false; break; } continue; }
      if (v.kind === V.CLOSURE) {
        if (!closIds) closIds = new Set();
        if (closIds.has(v.functionId)) { ok = false; break; }
        closIds.add(v.functionId);
        continue;
      }
      if (v.kind === V.KEY_LIST) {
        if (++klCount >= 2) { ok = false; break; }
        continue;
      }
      if (v.kind === V.OPAQUE) {
        if (v.strPattern && ++spCount >= 2) { ok = false; break; }
        if (db && v.typeName && !v.domCell && !v.innerType && !v.globalName &&
            !v.formula && !v.strPattern && !v.resolutionValue && !v.rejectionValue &&
            !v.entityId && !v.boundCall) {
          if (!plainTyped) plainTyped = [v];
          else plainTyped.push(v);
        }
        if (!v.resolutionValue && !v.rejectionValue && !v.boundCall && !v.entityId) {
          if (v.typeName === 'Symbol') {
            if (v.symbolName) {
              if (!namedSymNames) namedSymNames = new Set();
              namedSymNames.add(v.symbolName);
            } else {
              hasUnnamedSym = true;
            }
          }
          if (!opqs) opqs = [v];
          else opqs.push(v);
          if (!v.innerType && !v.domCell && !v.globalName && !v.strPattern) {
            if (isUntypedOpaque(v)) hasUntypedPlainOpq = true;
            else if (isPlainJsOpaque(v)) plainJsOpqCount++;
          }
        }
      }
    }
    if (ok && hasUntypedPlainOpq && plainJsOpqCount > 0) ok = false;
    if (ok && plainTyped && plainTyped.length >= 2) {
      for (let i = 0; i < plainTyped.length && ok; i++) {
        const vi = plainTyped[i];
        for (let j = 0; j < plainTyped.length; j++) {
          if (i === j) continue;
          const vj = plainTyped[j];
          if (vi.typeName !== vj.typeName &&
              typeChainIncludes(db, vi.typeName, vj.typeName) &&
              labelsLeq(vi, vj)) {
            ok = false;
            break;
          }
        }
      }
    }
    if (ok && opqs && opqs.length >= 2) {
      const keepDistinctNamedSyms = !!(namedSymNames && !hasUnnamedSym && namedSymNames.size <= 8);
      const seenBase = new Set();
      for (let i = 0; i < opqs.length; i++) {
        const v = opqs[i];
        const bk = (v.typeName || (v.typeNames && v.typeNames.size > 0 ? '\x01prim' : '')) + '\0' +
          (keepDistinctNamedSyms && v.typeName === 'Symbol' ? (v.symbolName || '') : '') + '\0' +
          (v.innerType || '') + '\0' +
          (v.elemTypes || '') + '\0' +
          (v.domCell || '') + '\0' + (v.globalName || '') + '\0' +
          (v.strPattern ? strPatternKey(v.strPattern) : '');
        if (seenBase.has(bk)) { ok = false; break; }
        seenBase.add(bk);
      }
    }
  }
  byVal.set(a, ok);
  return ok;
}

// Verify every non-lattice witness facet (`_via`, `_protoPath`, `_keySourceSym`)
// and any non-identical closure / strPattern variant in `b` is already subsumed
// by its matching variant in `a` so returning `a` loses zero witness steps.
function metaFacetsSubsumedInDisjunct(a, b) {
  if (b.kind === V.DISJUNCT) {
    if (b._via && b._via.length > 0 && mergeVia(a._via, b._via) !== a._via) return false;
  }
  const bVars = b.kind === V.DISJUNCT ? b.variants : null;
  const len = bVars ? bVars.length : 1;
  const aCanon = isCanonicalDisjunct(a);
  if (aCanon && bVars && isCanonicalDisjunct(b)) {
    const aVars = a.variants;
    const al = aVars.length;
    let ia = 0;
    for (let i = 0; i < len; i++) {
      const bv = bVars[i];
      if (!bv) continue;
      const hasVia = !!(bv._via && bv._via.length > 0);
      const hasPp = !!(bv._protoPath && bv._protoPath.length > 0);
      const hasKss = !!bv._keySourceSym;
      const isClos = bv.kind === V.CLOSURE;
      const hasSp = !!(bv.kind === V.OPAQUE && bv.strPattern);
      if (!hasVia && !hasPp && !hasKss && !isClos && !hasSp) continue;
      while (ia < al && aVars[ia] !== bv && cmpVariantKeys(aVars[ia], bv) < 0) ia++;
      if (ia >= al) return false;
      const av = aVars[ia];
      if (av === bv) { ia++; continue; }
      if (cmpVariantKeys(av, bv) !== 0) return false;
      ia++;
      if (isClos) return false;
      if (hasVia && mergeVia(av._via, bv._via) !== av._via) return false;
      if (hasPp && mergeProtoPath(av._protoPath, bv._protoPath) !== av._protoPath) return false;
      if (hasKss && av._keySourceSym !== bv._keySourceSym) return false;
    }
    return true;
  }
  let idx = null;
  for (let i = 0; i < len; i++) {
    const bv = bVars ? bVars[i] : b;
    if (!bv) continue;
    const hasVia = !!(bv._via && bv._via.length > 0);
    const hasPp = !!(bv._protoPath && bv._protoPath.length > 0);
    const hasKss = !!bv._keySourceSym;
    const isClos = bv.kind === V.CLOSURE;
    const hasSp = !!(bv.kind === V.OPAQUE && bv.strPattern);
    if (!hasVia && !hasPp && !hasKss && !isClos && !hasSp) continue;
    let av;
    if (aCanon) {
      const pos = findKeyIdxSorted(a.variants, bv);
      av = pos >= 0 ? a.variants[pos] : undefined;
    } else {
      if (!idx) idx = _getDisjunctIndex(a);
      av = idx.byKey.get(variantKey(bv));
    }
    if (!av) return false;
    if (av === bv) continue;
    if (isClos) return false;
    if (hasVia && mergeVia(av._via, bv._via) !== av._via) return false;
    if (hasPp && mergeProtoPath(av._protoPath, bv._protoPath) !== av._protoPath) return false;
    if (hasKss && av._keySourceSym !== bv._keySourceSym) return false;
  }
  return true;
}

function widen(a, b, db, _memo, thresholds) {
  if (a === b) return a;
  if (!a || a.kind === V.BOTTOM) return b;
  if (!b || b.kind === V.BOTTOM) return a;
  if (_memo) {
    const hit = _pairGet(_memo, a, b);
    if (hit !== undefined) return hit;
  }
  const mergedLabels = unionLabels(a, b);
  const mergedIds = unionAssumptionIds(a, b);
  if (a.kind === V.TOP || b.kind === V.TOP) {
    return attachMeta(top(mergeProvenance(a, b), mergedLabels, mergedIds), null, mergeSanitizedFor(a, b, db));
  }
  if (a.kind === V.OPAQUE &&
      !a.strPattern && !a.formula && !a.refinedProps && !a.notMatchRe &&
      !a.sliceExcl && !a.execMatchPrefix && !a.freshExpando &&
      !a.resolutionValue && !a.rejectionValue && !a.boundCall && !a.entityId &&
      !a.jsonDecoded && !a.jsonOrProto &&
      leq(b, a, db, null, false)) {
    if (b.kind !== V.DISJUNCT) return a;
    let bHasMeta = !!(b._via && b._via.length > 0) || !!(b._protoPath && b._protoPath.length > 0) || !!b._keySourceSym;
    if (!bHasMeta && Array.isArray(b.variants)) {
      for (let i = 0; i < b.variants.length; i++) {
        const bv = b.variants[i];
        if (bv && ((bv._via && bv._via.length > 0) || (bv._protoPath && bv._protoPath.length > 0) || bv._keySourceSym)) {
          bHasMeta = true;
          break;
        }
      }
    }
    if (!bHasMeta) return a;
  }

  // Disjunct widening
  if (a.kind === V.DISJUNCT || b.kind === V.DISJUNCT) {
    const hasThresholds = !!(thresholds && thresholds.length > 0);
    if (!hasThresholds) {
      const cachedW = _widenCacheGet(db, a, b);
      if (cachedW !== undefined) return cachedW;
    }
    let memo = _memo || null;
    if (memo) {
      const hit = _pairGet(memo, a, b);
      if (hit !== undefined) return hit;
    }
    if (a.kind === V.DISJUNCT && leq(b, a, db, null, true) &&
        metaFacetsSubsumedInDisjunct(a, b) && isWidenIdempotentDisjunct(a, db)) {
      const bHasIds = !!(b.assumptionIds && b.assumptionIds.length > 0);
      const stableRes = (bHasIds && mergedIds && mergedIds !== a.assumptionIds)
        ? attachMeta(a, mergedIds, null)
        : a;
      if (memo) _pairSet(memo, a, b, stableRes);
      return hasThresholds ? stableRes : _widenCacheSet(db, a, b, stableRes);
    }
    if (a.kind !== V.DISJUNCT && isStringPatternOpaque(a) && a.strPattern && leq(b, a, db, memo, true)) {
      const stableSp = mergedIds ? attachMeta(a, mergedIds, null) : a;
      if (memo) _pairSet(memo, a, b, stableSp);
      return hasThresholds ? stableSp : _widenCacheSet(db, a, b, stableSp);
    }
    const ensureMemo = () => (memo || (memo = new Map()));
    const widenRec = (x, y) => widen(x, y, db, ensureMemo());
    const aIsCanon = isCanonicalDisjunct(a);
    const bIsCanon = isCanonicalDisjunct(b);
    const aVars = a.kind === V.DISJUNCT ? a.variants : [a];
    const bVars = b.kind === V.DISJUNCT ? b.variants : [b];
    let aNums = null, bNums = null, aBigs = null, bBigs = null;
    let aStrs = null, bStrs = null, aBools = null, bBools = null;
    const other = [];
    let otherSorted = false;
    let hasClosureDupRisk = true;
    let plainTypedCount = 0;
    let spCount = 0;
    let klCount = 0;
    let opqCount = 0;
    let hasUntypedPlainOpq = false;
    let hasPlainJsOpq = false;
    const trackNonPrim = (v) => {
      if (!v) return;
      const vk = v.kind;
      if (vk === V.KEY_LIST) {
        klCount++;
      } else if (vk === V.OPAQUE) {
        if (v.strPattern) spCount++;
        if (!v.resolutionValue && !v.rejectionValue && !v.boundCall && !v.entityId) {
          opqCount++;
          if (db && v.typeName && !v.domCell && !v.innerType && !v.globalName &&
              !v.formula && !v.strPattern) {
            plainTypedCount++;
          }
          if (!v.innerType && !v.domCell && !v.globalName && !v.strPattern) {
            if (isUntypedOpaque(v)) hasUntypedPlainOpq = true;
            else if (isPlainJsOpaque(v)) hasPlainJsOpq = true;
          }
        }
      }
    };
    const pushOther = (v) => {
      other.push(v);
      trackNonPrim(v);
    };
    if (aIsCanon && bIsCanon) {
      otherSorted = true;
      hasClosureDupRisk = false;
      const al = aVars.length;
      const bl = bVars.length;
      let ia = 0;
      let ib = 0;
      while (ia < al || ib < bl) {
        while (ia < al) {
          const v = aVars[ia];
          if (isNumSide(v)) { (aNums || (aNums = [])).push(v); ia++; }
          else if (isBigIntSide(v)) { (aBigs || (aBigs = [])).push(v); ia++; }
          else if (isStringSide(v)) { (aStrs || (aStrs = [])).push(v); ia++; }
          else if (isBoolSide(v)) { (aBools || (aBools = [])).push(v); ia++; }
          else break;
        }
        while (ib < bl) {
          const v = bVars[ib];
          if (isNumSide(v)) { (bNums || (bNums = [])).push(v); ib++; }
          else if (isBigIntSide(v)) { (bBigs || (bBigs = [])).push(v); ib++; }
          else if (isStringSide(v)) { (bStrs || (bStrs = [])).push(v); ib++; }
          else if (isBoolSide(v)) { (bBools || (bBools = [])).push(v); ib++; }
          else break;
        }
        if (ia >= al) {
          if (ib < bl) pushOther(bVars[ib++]);
          continue;
        }
        if (ib >= bl) {
          pushOther(aVars[ia++]);
          continue;
        }
        const va = aVars[ia];
        const vb = bVars[ib];
        if (va === vb) {
          pushOther(va);
          ia++;
          ib++;
          continue;
        }
        const c = cmpVariantKeys(va, vb);
        if (c === 0) {
          let mv;
          if (va.kind === V.CLOSURE && vb.kind === V.CLOSURE) {
            mv = widenClosurePair(va, vb, db, ensureMemo());
          } else if (va.kind === V.OPAQUE && vb.kind === V.OPAQUE &&
              !va.resolutionValue && !va.rejectionValue && !va.boundCall && !va.entityId &&
              !vb.resolutionValue && !vb.rejectionValue && !vb.boundCall && !vb.entityId) {
            const facets = mergeProductFacets(va, vb, 'widen', db, widenRec);
            const base = opaque(facets.assumptionIds || [], va.typeName || null, facets.provenance, facets.labels);
            mv = attachProductFacets(base, facets);
          } else {
            mv = mergeDuplicateVariant(va, vb, db, memo);
          }
          if (otherSorted && mv !== va && mv !== vb && cmpVariantKeys(mv, va) !== 0) otherSorted = false;
          pushOther(mv);
          ia++;
          ib++;
        } else if (c < 0) {
          pushOther(va);
          ia++;
        } else {
          pushOther(vb);
          ib++;
        }
      }
    } else {
      const bucket = (vars, isA) => {
        for (let i = 0; i < vars.length; i++) {
          const v = vars[i];
          if (isNumSide(v)) {
            if (isA) (aNums || (aNums = [])).push(v);
            else (bNums || (bNums = [])).push(v);
          } else if (isBigIntSide(v)) {
            if (isA) (aBigs || (aBigs = [])).push(v);
            else (bBigs || (bBigs = [])).push(v);
          } else if (isStringSide(v)) {
            if (isA) (aStrs || (aStrs = [])).push(v);
            else (bStrs || (bStrs = [])).push(v);
          } else if (isBoolSide(v)) {
            if (isA) (aBools || (aBools = [])).push(v);
            else (bBools || (bBools = [])).push(v);
          } else {
            pushOther(v);
          }
        }
      };
      bucket(aVars, true);
      bucket(bVars, false);
    }
    let primOut = null;
    if (aNums || bNums) {
      primOut = primOut || [];
      widenPrimitiveBucket(aNums || [], bNums || [], 'Number', db, primOut, thresholds);
    }
    if (aBigs || bBigs) {
      primOut = primOut || [];
      widenPrimitiveBucket(aBigs || [], bBigs || [], 'BigInt', db, primOut);
    }
    if (aStrs || bStrs) {
      primOut = primOut || [];
      widenPrimitiveBucket(aStrs || [], bStrs || [], 'String', db, primOut);
    }
    if (aBools || bBools) {
      primOut = primOut || [];
      widenPrimitiveBucket(aBools || [], bBools || [], 'Boolean', db, primOut);
    }
    if (primOut) {
      for (let pi = 0; pi < primOut.length; pi++) {
        const pv = primOut[pi];
        if (!pv || pv.kind === V.BOTTOM) continue;
        if (pv.kind === V.DISJUNCT || pv.kind === V.TOP) {
          otherSorted = false;
          other.push(pv);
          if (pv.kind === V.DISJUNCT && Array.isArray(pv.variants)) {
            for (let vi = 0; vi < pv.variants.length; vi++) trackNonPrim(pv.variants[vi]);
          }
        } else if (otherSorted) {
          const idx = findKeyIdxSorted(other, pv);
          if (idx >= 0) {
            const mv = mergeDuplicateVariant(other[idx], pv, db, memo);
            if (mv !== other[idx] && cmpVariantKeys(mv, pv) !== 0) otherSorted = false;
            other[idx] = mv;
          } else {
            other.splice(~idx, 0, pv);
          }
          trackNonPrim(pv);
        } else {
          pushOther(pv);
        }
      }
    }

    // Widen matching Closure variants by functionId.
    let otherClos = other;
    if (hasClosureDupRisk) {
      let hasClos = false;
      for (let i = 0; i < other.length; i++) {
        if (other[i] && other[i].kind === V.CLOSURE) { hasClos = true; break; }
      }
      if (hasClos) {
        const aClosById = new Map();
        otherClos = [];
        for (let i = 0; i < other.length; i++) {
          const v = other[i];
          if (v && v.kind === V.CLOSURE) {
            const prev = aClosById.get(v.functionId);
            if (prev !== undefined) {
              otherClos[prev] = widenClosurePair(otherClos[prev], v, db, ensureMemo());
            } else {
              aClosById.set(v.functionId, otherClos.length);
              otherClos.push(v);
            }
          } else {
            otherClos.push(v);
          }
        }
      }
    }

    // TypeDB supertype widening with covariant `typeNames` preservation:
    // keeps the primary supertype (`typeName`) AND preserves every merged
    // concrete subtype in `typeNames` so subtype sinks are never lost.
    let otherFinal = otherClos;
    if (db && plainTypedCount >= 2) {
      const plainTypedIdx = [];
      for (let i = 0; i < otherClos.length; i++) {
        const v = otherClos[i];
        if (v && v.kind === V.OPAQUE && v.typeName && !v.domCell && !v.innerType &&
            !v.globalName && !v.formula && !v.strPattern && !v.resolutionValue &&
            !v.rejectionValue && !v.entityId && !v.boundCall) {
          plainTypedIdx.push(i);
        }
      }
      if (plainTypedIdx.length >= 2) {
        const dropped = new Set();
        const isNonObjFoldBlocked = (sub, sup) => {
          if (sup.typeName !== 'Object') return false;
          // Primitives are not JS `Object` instances; folding them into `Object`
          // corrupts `typeof`. Folding a non-JSON subtype (e.g. `NodeBuffer`) into
          // a `jsonDecoded`/`jsonOrProto` `Object` drops the closure flag and
          // widens a non-callable value into a callable arbitrary `Object`.
          if (sub.typeName === 'String' || sub.typeName === 'Number' ||
              sub.typeName === 'Boolean' || sub.typeName === 'Symbol' ||
              sub.typeName === 'BigInt') return true;
          if ((sup.jsonDecoded && !sub.jsonDecoded) ||
              (sup.jsonOrProto && !sub.jsonOrProto && !sub.jsonDecoded)) return true;
          return false;
        };
        // 1. Fold direct subtypes into an already-present supertype.
        for (let ii = 0; ii < plainTypedIdx.length; ii++) {
          const i = plainTypedIdx[ii];
          if (dropped.has(i)) continue;
          const vi = otherClos[i];
          for (let jj = 0; jj < plainTypedIdx.length; jj++) {
            if (ii === jj) continue;
            const j = plainTypedIdx[jj];
            if (dropped.has(j)) continue;
            const vj = otherClos[j];
            if (vi.typeName !== vj.typeName &&
                !isNonObjFoldBlocked(vi, vj) &&
                typeChainIncludes(db, vi.typeName, vj.typeName) &&
                labelsLeq(vi, vj)) {
              const facets = mergeProductFacets(vi, vj, 'widen', db, widenRec);
              otherClos[j] = attachProductFacets(vj, facets);
              dropped.add(i);
              break;
            }
          }
        }
        // 2. Collapse 3+ distinct growing subtypes to their TypeDB LUB while
        //    preserving every concrete subtype in covariant `typeNames` (never
        //    widening unrelated primitives/non-callable types all the way to
        //    root `Object`, which would lose `typeof` and non-callability).
        const alive = plainTypedIdx.filter(i => !dropped.has(i));
        const distinctTypes = new Set(alive.map(i => otherClos[i].typeName));
        if (distinctTypes.size >= 3) {
          const aTypeSet = new Set();
          for (let i = 0; i < aVars.length; i++) {
            const av = aVars[i];
            if (av && av.kind === V.OPAQUE && av.typeName) aTypeSet.add(av.typeName);
          }
          let sawNewType = false;
          for (const t of distinctTypes) {
            if (!aTypeSet.has(t)) { sawNewType = true; break; }
          }
          if (sawNewType) {
            let lub = otherClos[alive[0]].typeName;
            for (let k = 1; k < alive.length && lub; k++) {
              lub = typeLUB(db, lub, otherClos[alive[k]].typeName);
            }
            if (lub && lub !== 'Object') {
              let acc = otherClos[alive[0]];
              for (let k = 1; k < alive.length; k++) {
                const vk = otherClos[alive[k]];
                const facets = mergeProductFacets(acc, vk, 'widen', db, widenRec);
                const cov = new Set(facets.typeNames || EMPTY_TYPE_NAMES);
                cov.add(lub);
                facets.typeNames = freezeSet(cov);
                const base = opaque(facets.assumptionIds || [], lub, facets.provenance, facets.labels);
                acc = attachProductFacets(base, facets);
                dropped.add(alive[k]);
              }
              otherClos[alive[0]] = acc;
            }
          }
        }
        if (dropped.size > 0) {
          otherFinal = otherClos.filter((_, idx) => !dropped.has(idx));
          otherSorted = false;
        }
      }
    }

    // Collapse growing `strPattern` Opaque variants on loop back-edges.
    if (spCount >= 2) {
      const spIdx = [];
      for (let i = 0; i < otherFinal.length; i++) {
        const v = otherFinal[i];
        if (v && v.kind === V.OPAQUE && v.strPattern) spIdx.push(i);
      }
      if (spIdx.length >= 2) {
        const aSpKeys = new Set();
        for (let i = 0; i < aVars.length; i++) {
          const av = aVars[i];
          if (av && av.kind === V.OPAQUE && av.strPattern) {
            aSpKeys.add((av.strPattern.prefix || '') + '\0' + (av.strPattern.suffix || ''));
          }
        }
        let sawNewSp = false;
        for (let i = 0; i < spIdx.length; i++) {
          const sp = otherFinal[spIdx[i]].strPattern;
          if (!aSpKeys.has((sp.prefix || '') + '\0' + (sp.suffix || ''))) {
            sawNewSp = true;
            break;
          }
        }
        if (sawNewSp) {
          // Group strPattern variants that share a non-empty leading prefix
          // character (e.g. `jQuery*1` and `jQuery*2`, or duplicate `sizzle*`
          // variants) and collapse each overlapping cluster first. Keep up to
          // two strictly disjoint non-empty-prefix clusters (matching the
          // finite-height `>= 3` threshold for distinct opaque subtypes above);
          // collapse everything once 3+ clusters or an empty-prefix pattern
          // appears so widening always terminates in bounded height.
          const clusters = [];
          let hasEmptyPrefix = false;
          for (let i = 0; i < spIdx.length; i++) {
            const idx = spIdx[i];
            const v = otherFinal[idx];
            const pre = (v.strPattern && v.strPattern.prefix) || '';
            if (pre.length === 0) {
              hasEmptyPrefix = true;
              break;
            }
            let placed = false;
            const c0 = pre.charCodeAt(0);
            for (let ci = 0; ci < clusters.length; ci++) {
              const repPre = (otherFinal[clusters[ci][0]].strPattern && otherFinal[clusters[ci][0]].strPattern.prefix) || '';
              if (repPre.length > 0 && repPre.charCodeAt(0) === c0) {
                clusters[ci].push(idx);
                placed = true;
                break;
              }
            }
            if (!placed) clusters.push([idx]);
          }
          if (!hasEmptyPrefix && clusters.length <= 2) {
            const repByFirstIdx = new Map();
            const spDrop = new Set();
            let didCollapse = false;
            for (let ci = 0; ci < clusters.length; ci++) {
              const cl = clusters[ci];
              if (cl.length >= 2) {
                didCollapse = true;
                let accCl = otherFinal[cl[0]];
                for (let k = 1; k < cl.length; k++) {
                  accCl = collapseStrPatternPair(accCl, otherFinal[cl[k]], db);
                  spDrop.add(cl[k]);
                }
                repByFirstIdx.set(cl[0], accCl);
              }
            }
            if (didCollapse) {
              const nextList = [];
              for (let i = 0; i < otherFinal.length; i++) {
                if (repByFirstIdx.has(i)) nextList.push(repByFirstIdx.get(i));
                else if (!spDrop.has(i)) nextList.push(otherFinal[i]);
              }
              otherFinal = nextList;
              otherSorted = false;
            }
          } else {
            let accSp = otherFinal[spIdx[0]];
            for (let k = 1; k < spIdx.length; k++) {
              accSp = collapseStrPatternPair(accSp, otherFinal[spIdx[k]], db);
            }
            const spDrop = new Set(spIdx.slice(1));
            const nextList = [];
            for (let i = 0; i < otherFinal.length; i++) {
              if (i === spIdx[0]) nextList.push(accSp);
              else if (!spDrop.has(i)) nextList.push(otherFinal[i]);
            }
            otherFinal = nextList;
            otherSorted = false;
          }
        }
      }
    }

    // Collapse growing `KEY_LIST` variants on loop back-edges into a string-typed
    // opaque array so fixed-key `for-in` loops retain exact per-variant key lists
    // while dynamically-mutated key lists still terminate in bounded height.
    if (klCount >= 2) {
      const klIdx = [];
      for (let i = 0; i < otherFinal.length; i++) {
        const v = otherFinal[i];
        if (v && v.kind === V.KEY_LIST) klIdx.push(i);
      }
      if (klIdx.length >= 2) {
        const aKlKeys = new Set();
        for (let i = 0; i < aVars.length; i++) {
          const av = aVars[i];
          if (av && av.kind === V.KEY_LIST) {
            aKlKeys.add(variantKey(av));
          }
        }
        let sawNewKl = false;
        for (let i = 0; i < klIdx.length; i++) {
          const kv = otherFinal[klIdx[i]];
          if (!aKlKeys.has(variantKey(kv))) {
            sawNewKl = true;
            break;
          }
        }
        if (sawNewKl) {
          let prov = otherFinal[klIdx[0]].provenance || [];
          for (let k = 1; k < klIdx.length; k++) {
            prov = mergeProvenance({ provenance: prov }, otherFinal[klIdx[k]]);
          }
          const collapsedKl = Object.freeze(Object.assign({}, opaque([], 'Array', prov), { innerType: 'String' }));
          const klDrop = new Set(klIdx.slice(1));
          const nextList = [];
          for (let i = 0; i < otherFinal.length; i++) {
            if (i === klIdx[0]) nextList.push(collapsedKl);
            else if (!klDrop.has(i)) nextList.push(otherFinal[i]);
          }
          otherFinal = nextList;
          otherSorted = false;
        }
      }
    }

    // Collapse multiple Opaque variants sharing the same structural base.
    // Preserve up to 8 distinct named Symbol variants (unless an unnamed Symbol
    // is already present) so well-known symbols like Symbol.hasInstance |
    // Symbol.iterator do not collapse to unnamed any-Symbol while keeping
    // widening height strictly finite.
    if (opqCount >= 2) {
      let namedSymNames = null;
      let hasUnnamedSym = false;
      for (let i = 0; i < otherFinal.length; i++) {
        const v = otherFinal[i];
        if (v && v.kind === V.OPAQUE && v.typeName === 'Symbol' &&
            !v.resolutionValue && !v.rejectionValue && !v.boundCall && !v.entityId) {
          if (v.symbolName) {
            if (!namedSymNames) namedSymNames = new Set();
            namedSymNames.add(v.symbolName);
          } else {
            hasUnnamedSym = true;
          }
        }
      }
      const keepDistinctNamedSyms = !!(namedSymNames && !hasUnnamedSym && namedSymNames.size <= 8);
      const opqByBase = new Map();
      let hasDupOpqBase = false;
      for (let i = 0; i < otherFinal.length; i++) {
        const v = otherFinal[i];
        if (v && v.kind === V.OPAQUE && !v.resolutionValue && !v.rejectionValue && !v.boundCall && !v.entityId) {
          const bk = (v.typeName || (v.typeNames && v.typeNames.size > 0 ? '\x01prim' : '')) + '\0' +
            (keepDistinctNamedSyms && v.typeName === 'Symbol' ? (v.symbolName || '') : '') + '\0' +
            (v.innerType || '') + '\0' +
            (v.elemTypes || '') + '\0' +
            (v.domCell || '') + '\0' + (v.globalName || '') + '\0' +
            (v.strPattern ? strPatternKey(v.strPattern) : '');
          let arr = opqByBase.get(bk);
          if (!arr) { arr = [i]; opqByBase.set(bk, arr); }
          else { arr.push(i); hasDupOpqBase = true; }
        }
      }
      if (hasDupOpqBase) {
        const dropOpq = new Set();
        const replOpq = new Map();
        for (const [, idxs] of opqByBase) {
          if (idxs.length < 2) continue;
          let acc = otherFinal[idxs[0]];
          for (let k = 1; k < idxs.length; k++) {
            const vk = otherFinal[idxs[k]];
            const facets = mergeProductFacets(acc, vk, 'widen', db, widenRec);
            const base = opaque(facets.assumptionIds || [], acc.typeName || null, facets.provenance, facets.labels);
            acc = attachProductFacets(base, facets);
            dropOpq.add(idxs[k]);
          }
          replOpq.set(idxs[0], acc);
        }
        const nextList = [];
        for (let i = 0; i < otherFinal.length; i++) {
          if (dropOpq.has(i)) continue;
          nextList.push(replOpq.has(i) ? replOpq.get(i) : otherFinal[i]);
        }
        otherFinal = nextList;
        otherSorted = false;
      }
    }

    // Untyped plain Opaque absorbs plain-JS Opaques on widen (matching
    // `typeNamesLeq` and `disjunct` Pass 0; never absorbing host/DOM types,
    // `Global*`, `class:*`, `innerType`, or named Symbols).
    if (hasUntypedPlainOpq && hasPlainJsOpq) {
      let untypedOpqIdx = -1;
      for (let i = 0; i < otherFinal.length; i++) {
        const v = otherFinal[i];
        if (isUntypedOpaque(v) && !v.innerType && !v.domCell &&
            !v.globalName && !v.strPattern && !v.resolutionValue && !v.rejectionValue && !v.boundCall && !v.entityId) {
          untypedOpqIdx = i;
          break;
        }
      }
      if (untypedOpqIdx >= 0) {
        let accU = otherFinal[untypedOpqIdx];
        const dropU = new Set();
        for (let i = 0; i < otherFinal.length; i++) {
          if (i === untypedOpqIdx) continue;
          const v = otherFinal[i];
          if (isPlainJsOpaque(v) && !v.innerType && !v.domCell && !v.globalName &&
              !v.resolutionValue && !v.rejectionValue && !v.boundCall && !v.strPattern && !v.entityId) {
            const facets = mergeProductFacets(accU, v, 'widen', db, widenRec);
            const base = opaque(facets.assumptionIds || [], null, facets.provenance, facets.labels);
            accU = attachProductFacets(base, facets);
            dropU.add(i);
          }
        }
        if (dropU.size > 0) {
          const nextList = [];
          for (let i = 0; i < otherFinal.length; i++) {
            if (dropU.has(i)) continue;
            nextList.push(i === untypedOpqIdx ? accU : otherFinal[i]);
          }
          otherFinal = nextList;
          otherSorted = false;
        }
      }
    }
    const resDisj = attachMeta(disjunct(otherFinal, mergeProvenance(a, b), db, memo, otherSorted), mergedIds, null);
    if (memo) _pairSet(memo, a, b, resDisj);
    return hasThresholds ? resDisj : _widenCacheSet(db, a, b, resDisj);
  }

  // Same-functionId Closure widening
  if (a.kind === V.CLOSURE && b.kind === V.CLOSURE && a.functionId === b.functionId) {
    return widenClosurePair(a, b, db, _memo);
  }

  const widenRec = (x, y) => widen(x, y, db, _memo);

  // Distinct `strPattern` Opaque widening
  if (a.kind === V.OPAQUE && b.kind === V.OPAQUE && a.strPattern && b.strPattern &&
      strPatternKey(a.strPattern) !== strPatternKey(b.strPattern)) {
    return collapseStrPatternPair(a, b, db);
  }
  // `Opaque('String', strPattern)` widened with Concrete / OneOf string
  const aIsFinStr = (a.kind === V.CONCRETE && typeof a.value === 'string') ||
    (a.kind === V.ONE_OF && a.typeName === 'string');
  const bIsFinStr = (b.kind === V.CONCRETE && typeof b.value === 'string') ||
    (b.kind === V.ONE_OF && b.typeName === 'string');
  if ((isStringPatternOpaque(a) && a.strPattern && bIsFinStr) ||
      (isStringPatternOpaque(b) && b.strPattern && aIsFinStr)) {
    if (a.kind === V.OPAQUE && leq(b, a, db, _memo, true)) {
      return mergedIds ? attachMeta(a, mergedIds, null) : a;
    }
    const mergedSan = mergeSanitizedFor(a, b, db);
    const sp = commonStringPatternOfValues([a, b]);
    let widened = attachStrPatternToOpaque(
      attachMeta(opaque(mergedIds || [], 'String', mergeProvenance(a, b), mergedLabels), null, mergedSan),
      sp
    );
    return attachWidenKeyAndVia(widened, a, b);
  }

  // Direct subtype/supertype Opaque widening via TypeDB `extends` chain,
  // preserving BOTH nominal types in covariant `typeNames`.
  if (db && a.kind === V.OPAQUE && b.kind === V.OPAQUE &&
      a.typeName && b.typeName && a.typeName !== b.typeName &&
      !a.domCell && !b.domCell && !a.innerType && !b.innerType &&
      !a.formula && !b.formula && !a.resolutionValue && !b.resolutionValue &&
      !a.rejectionValue && !b.rejectionValue && !a.entityId && !b.entityId &&
      !a.boundCall && !b.boundCall) {
    let superType = null;
    let subVal = null;
    let supVal = null;
    if (typeChainIncludes(db, a.typeName, b.typeName)) { superType = b.typeName; subVal = a; supVal = b; }
    else if (typeChainIncludes(db, b.typeName, a.typeName)) { superType = a.typeName; subVal = b; supVal = a; }
    const blockedObjFold = superType === 'Object' && (
      subVal.typeName === 'String' || subVal.typeName === 'Number' ||
      subVal.typeName === 'Boolean' || subVal.typeName === 'Symbol' ||
      subVal.typeName === 'BigInt' ||
      (supVal.jsonDecoded && !subVal.jsonDecoded) ||
      (supVal.jsonOrProto && !subVal.jsonOrProto && !subVal.jsonDecoded)
    );
    if (superType && !blockedObjFold) {
      const facets = mergeProductFacets(a, b, 'widen', db, widenRec);
      return attachProductFacets(supVal, facets);
    }
  }

  const reusePlainPrimOpaque = (side, other, expectedType, mergedSan, allowVia) => {
    if (side.kind !== V.OPAQUE || side.typeName !== expectedType) return null;
    if (side.strPattern || side.formula || side.refinedProps || side.notMatchRe ||
        side.sliceExcl || side.execMatchPrefix || side.freshExpando ||
        side.resolutionValue || side.rejectionValue || side.boundCall || side.entityId ||
        side.jsonDecoded || side.jsonOrProto || side.typeNames ||
        side.domCell || side.innerType || side.globalName || side.symbolName ||
        side.inBoundsOf || side.inBoundsNextOf || side.ownKeyOf || side.forInOf || side.keyFresh) {
      return null;
    }
    if (mergedLabels !== (side.labels || EMPTY_LABELS)) return null;
    const expectedSan = carriesFacts(side, mergedLabels) ? mergedSan : null;
    if (!sanitizedForEqual(side.sanitizedFor, expectedSan)) return null;
    if (mergedIds && mergedIds.length !== (side.assumptionIds ? side.assumptionIds.length : 0)) return null;
    if (allowVia) {
      if ((other._via && other._via.length > 0 && other._via !== side._via) ||
          (other._protoPath && other._protoPath !== side._protoPath) ||
          (other._keySourceSym && other._keySourceSym !== side._keySourceSym)) {
        return null;
      }
    } else {
      if (side._via || side._protoPath || side._keySourceSym) return null;
    }
    if (mergedLabels.size > 0 && mergeProvenance(side, other) !== side.provenance) return null;
    return side;
  };

  // String / Boolean widening with plain primitive Opaque
  if (isStringSide(a) && isStringSide(b) && (a.kind === V.OPAQUE || b.kind === V.OPAQUE)) {
    const mergedSan = mergeSanitizedFor(a, b, db);
    const reused = reusePlainPrimOpaque(a, b, 'String', mergedSan, true) ||
      reusePlainPrimOpaque(b, a, 'String', mergedSan, true);
    if (reused) return reused;
    const widened = attachMeta(opaque(mergedIds || [], 'String', mergeProvenance(a, b), mergedLabels), null, mergedSan);
    return attachWidenKeyAndVia(widened, a, b);
  }
  if (isBoolSide(a) && isBoolSide(b)) {
    const mergedSan = mergeSanitizedFor(a, b, db);
    if (a.kind === V.OPAQUE || b.kind === V.OPAQUE) {
      const reused = reusePlainPrimOpaque(a, b, 'Boolean', mergedSan, true) ||
        reusePlainPrimOpaque(b, a, 'Boolean', mergedSan, true);
      if (reused) return reused;
      return attachWidenKeyAndVia(
        attachMeta(opaque(mergedIds || [], 'Boolean', mergeProvenance(a, b), mergedLabels), null, mergedSan),
        a, b
      );
    }
    return join(a, b, db);
  }

  // BigInt widening
  if (isBigIntSide(a) && isBigIntSide(b)) {
    const mergedSan = mergeSanitizedFor(a, b, db);
    if (a.kind === V.OPAQUE || b.kind === V.OPAQUE) {
      const reused = reusePlainPrimOpaque(a, b, 'BigInt', mergedSan, false) ||
        reusePlainPrimOpaque(b, a, 'BigInt', mergedSan, false);
      if (reused) return reused;
      return attachMeta(opaque(mergedIds || [], 'BigInt', mergeProvenance(a, b), mergedLabels), null, mergedSan);
    }
    if (a.kind === V.CONCRETE && b.kind === V.CONCRETE && a.value === b.value) {
      return join(a, b);
    }
    if (a.kind === V.ONE_OF && (b.kind === V.ONE_OF || b.kind === V.CONCRETE)) {
      const aSet = new Set(a.values.map(canonKey));
      const bVals = b.kind === V.ONE_OF ? b.values : [b.value];
      if (bVals.every(v => aSet.has(canonKey(v)))) return join(a, b);
    }
    return attachMeta(opaque(mergedIds || [], 'BigInt', mergeProvenance(a, b), mergedLabels), null, mergedSan);
  }

  // Numeric widening (including plain Opaque('Number') and NaN)
  if (isNumSide(a) && isNumSide(b) && (a.kind === V.OPAQUE || b.kind === V.OPAQUE)) {
    const mergedSan = mergeSanitizedFor(a, b, db);
    const reused = reusePlainPrimOpaque(a, b, 'Number', mergedSan, false) ||
      reusePlainPrimOpaque(b, a, 'Number', mergedSan, false);
    if (reused) return reused;
    return attachMeta(opaque(mergedIds || [], 'Number', mergeProvenance(a, b), mergedLabels), null, mergedSan);
  }
  const aRange = numericRange(a);
  const bRange = numericRange(b);
  if (aRange && bRange) {
    const bothInt = aRange.isInt && bRange.isInt;
    if (aRange.lo === bRange.lo && aRange.hi === bRange.hi) return join(a, b);
    let widenedLo = aRange.lo;
    if (bRange.lo < aRange.lo) {
      widenedLo = Number.NEGATIVE_INFINITY;
      if (thresholds && thresholds.length > 0) {
        for (let ti = thresholds.length - 1; ti >= 0; ti--) {
          const t = thresholds[ti];
          if (t <= bRange.lo) { widenedLo = t; break; }
        }
      }
    }
    let widenedHi = aRange.hi;
    if (bRange.hi > aRange.hi) {
      widenedHi = Number.POSITIVE_INFINITY;
      if (thresholds && thresholds.length > 0) {
        for (let ti = 0; ti < thresholds.length; ti++) {
          const t = thresholds[ti];
          if (t >= bRange.hi) { widenedHi = t; break; }
        }
      }
    }
    if (widenedLo === aRange.lo && widenedHi === aRange.hi) return join(a, b);
    const outInt = bothInt &&
      (!Number.isFinite(widenedLo) || Number.isInteger(widenedLo)) &&
      (!Number.isFinite(widenedHi) || Number.isInteger(widenedHi));
    const mergedSan = mergeSanitizedFor(a, b, db);
    if (b.kind === V.INTERVAL && b.lo === widenedLo && b.hi === widenedHi &&
        (b.isInt !== false) === outInt &&
        !b.formula && !b.inBoundsOf && !b.inBoundsNextOf &&
        !b.ownKeyOf && !b.forInOf && !b.keyFresh && !b.execMatchPrefix &&
        !b._via && !b._protoPath &&
        mergedLabels === (b.labels || EMPTY_LABELS) &&
        sanitizedForEqual(b.sanitizedFor, carriesFacts(b, mergedLabels) ? mergedSan : null) &&
        (!mergedIds || mergedIds.length === (b.assumptionIds ? b.assumptionIds.length : 0)) &&
        (mergedLabels.size === 0 || mergeProvenance(a, b) === b.provenance)) {
      return b;
    }
    const prov = mergeProvenance(a, b);
    return attachMeta(makeNumericRange(widenedLo, widenedHi, prov, mergedLabels, outInt), mergedIds, mergedSan);
  }
  if (isNumSide(a) && isNumSide(b)) {
    // One side is Concrete(NaN) and the other is finite number / Interval -> Opaque('Number').
    if (a.kind === V.CONCRETE && b.kind === V.CONCRETE && Object.is(a.value, b.value)) return join(a, b);
    return attachMeta(opaque(mergedIds || [], 'Number', mergeProvenance(a, b), mergedLabels), null, mergeSanitizedFor(a, b, db));
  }

  const widenPrimitiveOneOfFallback = (aVals, bVals, mergedSan) => {
    const isFalsyPrim = (x) =>
      x === false || x === 0 || x === 0n || x === '' || x === null || x === undefined ||
      (typeof x === 'number' && Number.isNaN(x));
    const primTypeTag = (x) => {
      if (x === null) return 'null';
      if (x === undefined) return 'undefined';
      const tx = typeof x;
      if (tx === 'string') return 'String';
      if (tx === 'number') return 'Number';
      if (tx === 'boolean') return 'Boolean';
      if (tx === 'bigint') return 'BigInt';
      if (tx === 'symbol') return 'Symbol';
      return null;
    };
    let allFalsy = true;
    let allPrim = true;
    const primTags = new Set();
    const scan = (arr) => {
      for (let i = 0; i < arr.length; i++) {
        const x = arr[i];
        if (!isFalsyPrim(x)) allFalsy = false;
        const pt = primTypeTag(x);
        if (!pt) { allPrim = false; break; }
        primTags.add(pt);
      }
    };
    scan(aVals);
    if (allPrim) scan(bVals);
    if (allFalsy && allPrim) {
      const seenK = new Set();
      const unionVals = [];
      for (let i = 0; i < aVals.length; i++) {
        const k = canonKey(aVals[i]);
        if (!seenK.has(k)) { seenK.add(k); unionVals.push(aVals[i]); }
      }
      for (let i = 0; i < bVals.length; i++) {
        const k = canonKey(bVals[i]);
        if (!seenK.has(k)) { seenK.add(k); unionVals.push(bVals[i]); }
      }
      return attachWidenKeyAndVia(
        attachMeta(oneOf(unionVals, a.typeName, mergeProvenance(a, b), mergedLabels), mergedIds, mergedSan),
        a, b
      );
    }
    if (allPrim && primTags.size > 0) {
      const base = primTags.size === 1
        ? opaque(mergedIds || [], primTags.values().next().value, mergeProvenance(a, b), mergedLabels)
        : Object.freeze(Object.assign(
            {},
            opaque(mergedIds || [], null, mergeProvenance(a, b), mergedLabels),
            { typeNames: freezeSet(primTags) }
          ));
      return attachWidenKeyAndVia(attachMeta(base, null, mergedSan), a, b);
    }
    return attachWidenKeyAndVia(
      attachMeta(top(mergeProvenance(a, b), mergedLabels, mergedIds), null, mergedSan),
      a, b
    );
  };

  // Non-numeric OneOf widening
  if (a.kind === V.ONE_OF && (b.kind === V.ONE_OF || b.kind === V.CONCRETE) &&
      a.typeName === b.typeName) {
    const mergedSan = mergeSanitizedFor(a, b, db);
    const bVals = b.kind === V.ONE_OF ? b.values : [b.value];
    let subsumed = true;
    for (let i = 0; i < bVals.length; i++) {
      if (!_oneOfHasValue(a, bVals[i])) { subsumed = false; break; }
    }
    if (subsumed) {
      if (mergedLabels === (a.labels || EMPTY_LABELS) &&
          sanitizedForEqual(a.sanitizedFor, carriesFacts(a, mergedLabels) ? mergedSan : null) &&
          (!mergedIds || mergedIds.length === (a.assumptionIds ? a.assumptionIds.length : 0)) &&
          !a.ownKeyOf && !a.forInOf && !a.keyFresh && !a.inBoundsOf && !a.inBoundsNextOf &&
          !a._via && !a._protoPath && !a._keySourceSym && !b._via && !b._protoPath && !b._keySourceSym) {
        return a;
      }
      return attachWidenKeyAndVia(
        attachMeta(Object.freeze({
          kind: V.ONE_OF,
          values: a.values,
          typeName: a.typeName,
          provenance: mergeProvenance(a, b),
          labels: mergedLabels,
        }), mergedIds, mergedSan),
        a, b
      );
    }
    if (a.typeName === 'string') {
      return attachWidenKeyAndVia(
        attachStrPatternToOpaque(
          attachMeta(opaque(mergedIds || [], 'String', mergeProvenance(a, b), mergedLabels), null, mergedSan),
          commonStringPatternOfValues([a, b])
        ),
        a, b
      );
    }
    if (a.typeName === 'boolean') {
      return attachWidenKeyAndVia(
        attachMeta(opaque(mergedIds || [], 'Boolean', mergeProvenance(a, b), mergedLabels), null, mergedSan),
        a, b
      );
    }
    return widenPrimitiveOneOfFallback(a.values, bVals, mergedSan);
  }
  if (a.kind === V.CONCRETE && b.kind === V.ONE_OF && a.typeName === b.typeName) {
    const mergedSan = mergeSanitizedFor(a, b, db);
    const aKey = canonKey(a.value);
    const allInA = b.values.every(v => canonKey(v) === aKey);
    if (allInA) {
      return attachWidenKeyAndVia(
        attachMeta(concrete(a.value, a.typeName, mergeProvenance(a, b), mergedLabels), mergedIds, mergedSan),
        a, b
      );
    }
    // Match `widen(Concrete(x), Concrete(y)) === OneOf([x, y])`: a 2-element
    // union `Concrete(x) ∇ OneOf([x, y])` has height 2 and stays `OneOf([x, y])`
    // rather than collapsing straight to `Opaque`/`Top` on the first new value.
    const unionKeys = new Set([aKey]);
    for (let i = 0; i < b.values.length; i++) unionKeys.add(canonKey(b.values[i]));
    if (unionKeys.size <= 2) {
      return join(a, b, db);
    }
    if (a.typeName === 'string') {
      return attachWidenKeyAndVia(
        attachStrPatternToOpaque(
          attachMeta(opaque(mergedIds || [], 'String', mergeProvenance(a, b), mergedLabels), null, mergedSan),
          commonStringPatternOfValues([a, b])
        ),
        a, b
      );
    }
    if (a.typeName === 'boolean') {
      return attachWidenKeyAndVia(
        attachMeta(opaque(mergedIds || [], 'Boolean', mergeProvenance(a, b), mergedLabels), null, mergedSan),
        a, b
      );
    }
    return widenPrimitiveOneOfFallback([a.value], b.values, mergedSan);
  }

  // Promise resolution/rejection widening via declarative product merge
  if (a.kind === V.OPAQUE && b.kind === V.OPAQUE &&
      (!a.typeName || !b.typeName || a.typeName === b.typeName) &&
      (!a.innerType || !b.innerType || a.innerType === b.innerType) &&
      (a.resolutionValue || b.resolutionValue || a.rejectionValue || b.rejectionValue)) {
    const base = join(a, b, db);
    const extra = {};
    if (a.resolutionValue && b.resolutionValue) {
      extra.resolutionValue = widen(a.resolutionValue, b.resolutionValue, db, _memo);
    } else if (a.resolutionValue || b.resolutionValue) {
      extra.resolutionValue = a.resolutionValue || b.resolutionValue;
    }
    if (a.rejectionValue && b.rejectionValue) {
      extra.rejectionValue = widen(a.rejectionValue, b.rejectionValue, db, _memo);
    } else if (a.rejectionValue || b.rejectionValue) {
      extra.rejectionValue = a.rejectionValue || b.rejectionValue;
    }
    return Object.freeze(Object.assign({}, base, extra));
  }

  return join(a, b, db);
}

const _joinCache = new WeakMap();
const _DEFAULT_JOIN_DB = Object.freeze({});

function _joinCacheMap(db) {
  const dbKey = db || _DEFAULT_JOIN_DB;
  let byA = _joinCache.get(dbKey);
  if (!byA) { byA = new WeakMap(); _joinCache.set(dbKey, byA); }
  return byA;
}

function _joinCacheGet(db, a, b) {
  const byB = _joinCacheMap(db).get(a);
  return byB ? byB.get(b) : undefined;
}

function _joinCacheSet(db, a, b, val) {
  const byA = _joinCacheMap(db);
  let byB = byA.get(a);
  if (!byB) { byB = new WeakMap(); byA.set(a, byB); }
  byB.set(b, val);
  return val;
}

function join(a, b, db, _memo) {
  if (a === b) return a;
  if (!a || a.kind === V.BOTTOM) return b;
  if (!b || b.kind === V.BOTTOM) return a;
  if (_memo) {
    const hit = _pairGet(_memo, a, b);
    if (hit !== undefined) return hit;
  }
  const cachePair = a.kind === V.DISJUNCT || b.kind === V.DISJUNCT ||
    (a.kind === V.CLOSURE && b.kind === V.CLOSURE);
  if (cachePair) {
    const cached = _joinCacheGet(db, a, b);
    if (cached !== undefined) return cached;
  }
  let provAB = null;
  if (a.kind === V.DISJUNCT && b.kind !== V.DISJUNCT && b.kind !== V.TOP) {
    let av;
    if (isCanonicalDisjunct(a)) {
      const idx = findKeyIdxSorted(a.variants, b);
      if (idx >= 0) av = a.variants[idx];
    } else {
      const bk = variantKey(b);
      for (let i = 0; i < a.variants.length; i++) {
        if (variantKey(a.variants[i]) === bk) { av = a.variants[i]; break; }
      }
    }
    if (av !== undefined && (av === b || mergeDuplicateVariant(av, b, db, _memo) === av) &&
        (!b.assumptionIds || b.assumptionIds.length === 0 || unionAssumptionIds(a, b) === a.assumptionIds) &&
        (av === b || (provAB = mergeProvenance(a, b)) === a.provenance)) {
      if (_memo) return _pairSet(_memo, a, b, a);
      return _joinCacheSet(db, a, b, a);
    }
  } else if (b.kind === V.DISJUNCT && a.kind !== V.DISJUNCT && a.kind !== V.TOP) {
    let bv;
    if (isCanonicalDisjunct(b)) {
      const idx = findKeyIdxSorted(b.variants, a);
      if (idx >= 0) bv = b.variants[idx];
    } else {
      const ak = variantKey(a);
      for (let i = 0; i < b.variants.length; i++) {
        if (variantKey(b.variants[i]) === ak) { bv = b.variants[i]; break; }
      }
    }
    if (bv !== undefined && (bv === a || mergeDuplicateVariant(bv, a, db, _memo) === bv) &&
        (!a.assumptionIds || a.assumptionIds.length === 0 || unionAssumptionIds(b, a) === b.assumptionIds) &&
        (bv === a || (provAB = mergeProvenance(b, a)) === b.provenance)) {
      if (_memo) return _pairSet(_memo, a, b, b);
      return _joinCacheSet(db, a, b, b);
    }
  } else if (a.kind === V.DISJUNCT && b.kind === V.DISJUNCT) {
    if (isCanonicalDisjunct(a) && isCanonicalDisjunct(b)) {
      const avs = a.variants;
      const bvs = b.variants;
      const al = avs.length;
      const bl = bvs.length;
      const out = [];
      let ia = 0;
      let ib = 0;
      let allInA = bl <= al;
      let allInB = al <= bl;
      let sortedOk = true;
      while (ia < al && ib < bl) {
        const va = avs[ia];
        const vb = bvs[ib];
        if (va === vb) { out.push(va); ia++; ib++; continue; }
        const c = cmpVariantKeys(va, vb);
        if (c === 0) {
          const merged = mergeDuplicateVariant(va, vb, db, _memo);
          if (merged !== va) allInA = false;
          if (merged !== vb) allInB = false;
          if (merged !== va && merged !== vb && cmpVariantKeys(merged, va) !== 0) sortedOk = false;
          out.push(merged);
          ia++;
          ib++;
        } else if (c < 0) {
          allInB = false;
          out.push(va);
          ia++;
        } else {
          allInA = false;
          out.push(vb);
          ib++;
        }
      }
      if (ia < al) {
        allInB = false;
        while (ia < al) out.push(avs[ia++]);
      }
      if (ib < bl) {
        allInA = false;
        while (ib < bl) out.push(bvs[ib++]);
      }
      const mergedIds = unionAssumptionIds(a, b);
      if (allInA &&
          (!b.assumptionIds || b.assumptionIds.length === 0 || mergedIds === a.assumptionIds) &&
          (provAB = mergeProvenance(a, b)) === a.provenance) {
        if (_memo) return _pairSet(_memo, a, b, a);
        return _joinCacheSet(db, a, b, a);
      }
      if (allInB &&
          (!a.assumptionIds || a.assumptionIds.length === 0 || mergedIds === b.assumptionIds) &&
          (provAB || (provAB = mergeProvenance(b, a))) === b.provenance) {
        if (_memo) return _pairSet(_memo, a, b, b);
        return _joinCacheSet(db, a, b, b);
      }
      let res = disjunct(out, provAB || mergeProvenance(a, b), db, _memo, sortedOk);
      if (mergedIds && mergedIds.length > (res.assumptionIds ? res.assumptionIds.length : 0)) {
        res = attachMeta(res, mergedIds, null);
      }
      if (_memo) return _pairSet(_memo, a, b, res);
      return _joinCacheSet(db, a, b, res);
    } else {
      if (b.variants.length <= a.variants.length) {
        const idxA = _getDisjunctIndex(a);
        let allInA = true;
        for (let i = 0; i < b.variants.length; i++) {
          const bv = b.variants[i];
          const av = idxA.byKey.get(variantKey(bv));
          if (av === undefined || (av !== bv && mergeDuplicateVariant(av, bv, db, _memo) !== av)) {
            allInA = false;
            break;
          }
        }
        if (allInA &&
            (!b.assumptionIds || b.assumptionIds.length === 0 || unionAssumptionIds(a, b) === a.assumptionIds) &&
            (provAB = mergeProvenance(a, b)) === a.provenance) {
          if (_memo) return _pairSet(_memo, a, b, a);
          return _joinCacheSet(db, a, b, a);
        }
      }
      if (a.variants.length <= b.variants.length) {
        const idxB = _getDisjunctIndex(b);
        let allInB = true;
        for (let i = 0; i < a.variants.length; i++) {
          const av = a.variants[i];
          const bv = idxB.byKey.get(variantKey(av));
          if (bv === undefined || (bv !== av && mergeDuplicateVariant(bv, av, db, _memo) !== bv)) {
            allInB = false;
            break;
          }
        }
        if (allInB &&
            (!a.assumptionIds || a.assumptionIds.length === 0 || unionAssumptionIds(b, a) === b.assumptionIds) &&
            (provAB || (provAB = mergeProvenance(b, a))) === b.provenance) {
          if (_memo) return _pairSet(_memo, a, b, b);
          return _joinCacheSet(db, a, b, b);
        }
      }
    }
  }
  const mergedLabels = unionLabels(a, b);
  const mergedIds = unionAssumptionIds(a, b);
  if (a.kind === V.TOP || b.kind === V.TOP) {
    const res = attachMeta(top(provAB || mergeProvenance(a, b), mergedLabels, mergedIds), null, mergeSanitizedFor(a, b, db));
    return cachePair ? _joinCacheSet(db, a, b, res) : res;
  }

  if (a.kind === V.DISJUNCT || b.kind === V.DISJUNCT) {
    let res = disjunct([a, b], provAB || mergeProvenance(a, b), db, _memo);
    if (mergedIds && mergedIds.length > (res.assumptionIds ? res.assumptionIds.length : 0)) {
      res = attachMeta(res, mergedIds, null);
    }
    if (_memo) return _pairSet(_memo, a, b, res);
    return _joinCacheSet(db, a, b, res);
  }

  if (a.kind === V.BOUND_METHOD && b.kind === V.BOUND_METHOD) {
    if (a.ownerType === b.ownerType && a.namespaceName === b.namespaceName && a.methodName === b.methodName) {
      const bmSan = mergedLabels.size > 0 ? mergeSanitizedFor(a, b, db) : null;
      if (mergedLabels === (a.labels || EMPTY_LABELS) &&
          sanitizedForEqual(a.sanitizedFor, bmSan) &&
          !a.formula &&
          (!mergedIds || mergedIds.length === (a.assumptionIds ? a.assumptionIds.length : 0)) &&
          (mergedLabels.size === 0 || a.provenance === b.provenance || !b.provenance || b.provenance.length === 0)) {
        return a;
      }
      if (mergedLabels === (b.labels || EMPTY_LABELS) &&
          sanitizedForEqual(b.sanitizedFor, bmSan) &&
          !b.formula &&
          (!mergedIds || mergedIds.length === (b.assumptionIds ? b.assumptionIds.length : 0)) &&
          (mergedLabels.size === 0 || a.provenance === b.provenance || !a.provenance || a.provenance.length === 0)) {
        return b;
      }
      return attachMeta(
        boundMethod(a.ownerType, a.methodName, mergeProvenance(a, b), mergedLabels, mergedIds || [], a.namespaceName),
        null, bmSan
      );
    }
    return disjunct([a, b], mergeProvenance(a, b));
  }

  if (a.kind === V.KEY_LIST && b.kind === V.KEY_LIST) {
    const adt = a.dynTailKeys;
    const bdt = b.dynTailKeys;
    if (forInKeyListEqual(a.keys, b.keys) && (adt ? adt.length : 0) === (bdt ? bdt.length : 0)) {
      let mergedDt = null;
      if (adt && bdt && adt.length > 0) {
        mergedDt = [];
        for (let di = 0; di < adt.length; di++) {
          mergedDt.push(adt[di] === bdt[di] ? adt[di] : join(adt[di], bdt[di], db));
        }
      }
      return keyList(a.keys, !!(a.isArrayKeys || b.isArrayKeys), mergeProvenance(a, b), mergedDt);
    }
    return Object.freeze(Object.assign({}, opaque([], 'Array', mergeProvenance(a, b)), { innerType: 'String' }));
  }
  if ((a.kind === V.KEY_LIST && b.kind === V.OPAQUE && b.typeName === 'Array') ||
      (b.kind === V.KEY_LIST && a.kind === V.OPAQUE && a.typeName === 'Array')) {
    const opq = a.kind === V.OPAQUE ? a : b;
    if (!opq.entityId && !opq.domCell && !opq.globalName &&
        (!opq.innerType || opq.innerType === 'String')) {
      let base = opaque(mergedIds || [], 'Array', mergeProvenance(a, b), mergedLabels);
      if (opq.innerType === 'String') base = Object.freeze(Object.assign({}, base, { innerType: 'String' }));
      return attachMeta(base, null, mergeSanitizedFor(a, b, db));
    }
    return disjunct([a, b], mergeProvenance(a, b));
  }

  // Opaque + Opaque: merge all auxiliary semantic facets via the Reduced Product Domain.
  if (a.kind === V.OPAQUE && b.kind === V.OPAQUE) {
    if ((a.entityId || null) !== (b.entityId || null)) {
      return disjunct([a, b], mergeProvenance(a, b));
    }
    if ((a.domCell || null) !== (b.domCell || null)) {
      return disjunct([a, b], mergeProvenance(a, b));
    }
    if (a.entityId) {
      const facets = mergeProductFacets(a, b, 'join', db, (x, y) => join(x, y, db, _memo));
      return attachProductFacets(a, facets);
    }
    if (a.typeName && b.typeName && a.typeName !== b.typeName) {
      return disjunct([a, b], mergeProvenance(a, b));
    }
    if (!!a.typeName !== !!b.typeName && !a.strPattern && !b.strPattern) {
      return disjunct([a, b], mergeProvenance(a, b));
    }
    if (a.typeName && a.typeName === b.typeName &&
        a.innerType && b.innerType && a.innerType !== b.innerType) {
      return disjunct([a, b], mergeProvenance(a, b));
    }
    if (a.typeName === 'Symbol' && b.typeName === 'Symbol' &&
        a.symbolName && b.symbolName && a.symbolName !== b.symbolName) {
      return disjunct([a, b], mergeProvenance(a, b));
    }
    if (a.strPattern && b.strPattern &&
        strPatternKey(a.strPattern) !== strPatternKey(b.strPattern)) {
      return disjunct([a, b], mergeProvenance(a, b));
    }
    if ((a.notMatchRe || b.notMatchRe) && !SEMANTIC_FACETS.notMatchRe.merge(a, b) &&
        (a.sliceExcl || b.sliceExcl || a.strPattern || b.strPattern)) {
      return disjunct([a, b], mergeProvenance(a, b));
    }
    const tn = (a.typeName && b.typeName && a.typeName === b.typeName) ? a.typeName : null;
    const facets = mergeProductFacets(a, b, 'join', db, (x, y) => join(x, y, db, _memo));
    const isPlainOpaqueForReuse = (v) =>
      (v.typeName || null) === tn &&
      !v.innerType && !v.globalName && !v.symbolName &&
      !v._promiseBox && !v._proxyRevokeTarget &&
      !v.resolutionValue && !v.rejectionValue &&
      !v.domSelfTag && !v.elementTag &&
      !v.props && !v.entries && !v.blobContent && !v.anyElement;
    if (isPlainOpaqueForReuse(a)) {
      const reusedA = attachProductFacets(a, facets);
      if (reusedA === a) return a;
      if (isPlainOpaqueForReuse(b)) {
        const reusedB = attachProductFacets(b, facets);
        if (reusedB === b) return b;
      }
      return reusedA;
    }
    if (isPlainOpaqueForReuse(b)) {
      return attachProductFacets(b, facets);
    }
    const base = opaque(facets.assumptionIds || [], tn, facets.provenance, facets.labels);
    return attachProductFacets(base, facets);
  }
  if (a.kind === V.OPAQUE || b.kind === V.OPAQUE) {
    return disjunct([a, b], mergeProvenance(a, b));
  }

  const hasLabels = mergedLabels.size > 0;
  const attachNumMeta = (val, ids, san) => attachWidenKeyAndVia(attachMeta(val, ids, san), a, b);
  const canReuseNumSide = (side, other, san) =>
    mergedLabels === (side.labels || EMPTY_LABELS) &&
    sanitizedForEqual(side.sanitizedFor, hasLabels ? san : null) &&
    !side.formula &&
    !a.inBoundsOf && !b.inBoundsOf && !a.inBoundsNextOf && !b.inBoundsNextOf &&
    !a.ownKeyOf && !b.ownKeyOf && !a.forInOf && !b.forInOf &&
    !a.keyFresh && !b.keyFresh &&
    !a.execMatchPrefix && !b.execMatchPrefix &&
    !a._via && !b._via && !a._protoPath && !b._protoPath &&
    (!mergedIds || mergedIds.length === (side.assumptionIds ? side.assumptionIds.length : 0)) &&
    (!hasLabels || side.provenance === other.provenance || !other.provenance || other.provenance.length === 0);
  if ((a.inBoundsOf && a.inBoundsOf.size > 0) !== (b.inBoundsOf && b.inBoundsOf.size > 0)) {
    const isNegPlain = (v) => {
      if (!v || (v.inBoundsOf && v.inBoundsOf.size > 0) || (v.inBoundsNextOf && v.inBoundsNextOf.size > 0)) return false;
      if (v.kind === V.CONCRETE && typeof v.value === 'number' && v.value < 0) return true;
      if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
          v.values.every(n => typeof n === 'number' && n < 0)) return true;
      if (v.kind === V.INTERVAL && typeof v.hi === 'number' && v.hi < 0) return true;
      return false;
    };
    const isNonNegInBounds = (v) => {
      if (!v || !v.inBoundsOf || v.inBoundsOf.size === 0) return false;
      if (v.kind === V.CONCRETE && typeof v.value === 'number' && v.value >= 0) return true;
      if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
          v.values.every(n => typeof n === 'number' && n >= 0)) return true;
      if (v.kind === V.INTERVAL && typeof v.lo === 'number' && v.lo >= 0) return true;
      return false;
    };
    if ((isNegPlain(a) && isNonNegInBounds(b)) || (isNegPlain(b) && isNonNegInBounds(a))) {
      return disjunct([a, b], mergeProvenance(a, b));
    }
  }
  if (a.kind === V.CONCRETE && b.kind === V.CONCRETE && canonKey(a.value) === canonKey(b.value)) {
    const mergedSan = hasLabels ? mergeSanitizedFor(a, b, db) : null;
    if (mergedLabels === (a.labels || EMPTY_LABELS) &&
        sanitizedForEqual(a.sanitizedFor, hasLabels ? mergedSan : null) &&
        !a.inBoundsOf && !b.inBoundsOf && !a.inBoundsNextOf && !b.inBoundsNextOf &&
        !a.ownKeyOf && !b.ownKeyOf && !a.forInOf && !b.forInOf &&
        !a.keyFresh && !b.keyFresh &&
        !a.execMatchPrefix && !b.execMatchPrefix &&
        (!mergedIds || mergedIds.length === (a.assumptionIds ? a.assumptionIds.length : 0))) {
      return a;
    }
    return attachNumMeta(concrete(a.value, a.typeName, mergeProvenance(a, b), mergedLabels), mergedIds, mergedSan);
  }
  if (a.kind === V.CONCRETE && b.kind === V.CONCRETE) {
    if (typeof a.value === typeof b.value) {
      return attachNumMeta(oneOf([a.value, b.value], a.typeName, mergeProvenance(a, b), mergedLabels), mergedIds, hasLabels ? mergeSanitizedFor(a, b, db) : null);
    }
    return disjunct([a, b], mergeProvenance(a, b));
  }
  if (a.kind === V.ONE_OF && b.kind === V.CONCRETE) {
    if (a.typeName && a.typeName === b.typeName) {
      const san = hasLabels ? mergeSanitizedFor(a, b, db) : null;
      if (a.typeName === 'string' && typeof b.value === 'string' &&
          (a.values.length === 0 || typeof a.values[0] === 'string')) {
        const nextVals = insertSortedString(a.values, b.value);
        if (nextVals === a.values && canReuseNumSide(a, b, san)) return a;
        return attachNumMeta(oneOfSortedStrings(nextVals, mergeProvenance(a, b), mergedLabels), mergedIds, san);
      }
      if (_oneOfHasValue(a, b.value)) {
        if (canReuseNumSide(a, b, san)) return a;
        return attachNumMeta(Object.freeze({
          kind: V.ONE_OF, values: a.values, typeName: a.typeName,
          provenance: mergeProvenance(a, b), labels: mergedLabels,
        }), mergedIds, san);
      }
      return attachNumMeta(oneOf(a.values.concat([b.value]), a.typeName, mergeProvenance(a, b), mergedLabels), mergedIds, san);
    }
    return disjunct([a, b], mergeProvenance(a, b));
  }
  if (a.kind === V.CONCRETE && b.kind === V.ONE_OF) {
    if (b.typeName && a.typeName === b.typeName) {
      const san = hasLabels ? mergeSanitizedFor(a, b, db) : null;
      if (b.typeName === 'string' && typeof a.value === 'string' &&
          (b.values.length === 0 || typeof b.values[0] === 'string')) {
        const nextVals = insertSortedString(b.values, a.value);
        if (nextVals === b.values && canReuseNumSide(b, a, san)) return b;
        return attachNumMeta(oneOfSortedStrings(nextVals, mergeProvenance(a, b), mergedLabels), mergedIds, san);
      }
      if (_oneOfHasValue(b, a.value)) {
        if (canReuseNumSide(b, a, san)) return b;
        return attachNumMeta(Object.freeze({
          kind: V.ONE_OF, values: b.values, typeName: b.typeName,
          provenance: mergeProvenance(a, b), labels: mergedLabels,
        }), mergedIds, san);
      }
      return attachNumMeta(oneOf(b.values.concat([a.value]), b.typeName, mergeProvenance(a, b), mergedLabels), mergedIds, san);
    }
    return disjunct([a, b], mergeProvenance(a, b));
  }
  if (a.kind === V.ONE_OF && b.kind === V.ONE_OF) {
    if (a.typeName && a.typeName === b.typeName) {
      const san = hasLabels ? mergeSanitizedFor(a, b, db) : null;
      if (a.values === b.values) {
        if (canReuseNumSide(a, b, san)) return a;
        if (canReuseNumSide(b, a, san)) return b;
        return attachNumMeta(Object.freeze({
          kind: V.ONE_OF, values: a.values, typeName: a.typeName,
          provenance: mergeProvenance(a, b), labels: mergedLabels,
        }), mergedIds, san);
      }
      if (a.typeName === 'string' &&
          (a.values.length === 0 || typeof a.values[0] === 'string') &&
          (b.values.length === 0 || typeof b.values[0] === 'string')) {
        const nextVals = mergeSortedStrings(a.values, b.values);
        if (nextVals === a.values && canReuseNumSide(a, b, san)) return a;
        if (nextVals === b.values && canReuseNumSide(b, a, san)) return b;
        return attachNumMeta(oneOfSortedStrings(nextVals, mergeProvenance(a, b), mergedLabels), mergedIds, san);
      }
      if (a.values.length === b.values.length) {
        let sameVals = true;
        for (let i = 0; i < a.values.length; i++) {
          if (!Object.is(a.values[i], b.values[i])) { sameVals = false; break; }
        }
        if (sameVals) {
          if (canReuseNumSide(a, b, san)) return a;
          if (canReuseNumSide(b, a, san)) return b;
          return attachNumMeta(Object.freeze({
            kind: V.ONE_OF, values: a.values, typeName: a.typeName,
            provenance: mergeProvenance(a, b), labels: mergedLabels,
          }), mergedIds, san);
        }
      }
      return attachNumMeta(oneOf(a.values.concat(b.values), a.typeName, mergeProvenance(a, b), mergedLabels), mergedIds, san);
    }
    return disjunct([a, b], mergeProvenance(a, b));
  }

  // Interval merges (guard NaN; preserve isInt only when both sides are integer-valued).
  if (a.kind === V.INTERVAL || b.kind === V.INTERVAL) {
    let aLo, aHi, aInt, aOk = false;
    if (a.kind === V.INTERVAL) {
      aLo = a.lo; aHi = a.hi; aInt = a.isInt !== false; aOk = true;
    } else if (a.kind === V.CONCRETE && typeof a.value === 'number' && !Number.isNaN(a.value)) {
      aLo = a.value; aHi = a.value; aInt = Number.isInteger(a.value); aOk = true;
    } else if (a.kind === V.ONE_OF) {
      const ar = numericRange(a);
      if (ar) { aLo = ar.lo; aHi = ar.hi; aInt = ar.isInt; aOk = true; }
    }
    let bLo, bHi, bInt, bOk = false;
    if (aOk) {
      if (b.kind === V.INTERVAL) {
        bLo = b.lo; bHi = b.hi; bInt = b.isInt !== false; bOk = true;
      } else if (b.kind === V.CONCRETE && typeof b.value === 'number' && !Number.isNaN(b.value)) {
        bLo = b.value; bHi = b.value; bInt = Number.isInteger(b.value); bOk = true;
      } else if (b.kind === V.ONE_OF) {
        const br = numericRange(b);
        if (br) { bLo = br.lo; bHi = br.hi; bInt = br.isInt; bOk = true; }
      }
    }
    if (aOk && bOk) {
      const outLo = aLo < bLo ? aLo : bLo;
      const outHi = aHi > bHi ? aHi : bHi;
      const outInt = aInt && bInt;
      const san = hasLabels ? mergeSanitizedFor(a, b, db) : null;
      if (a.kind === V.INTERVAL && aLo === outLo && aHi === outHi && aInt === outInt && canReuseNumSide(a, b, san)) {
        return a;
      }
      if (b.kind === V.INTERVAL && bLo === outLo && bHi === outHi && bInt === outInt && canReuseNumSide(b, a, san)) {
        return b;
      }
      return attachNumMeta(
        interval(outLo, outHi, mergeProvenance(a, b), mergedLabels, outInt),
        mergedIds, san
      );
    }
  }

  // Object refs (preserving covariant nominal typeNames when distinct).
  if (a.kind === V.OBJECT && b.kind === V.OBJECT) {
    if (a.objId === b.objId) {
      const mergedSan = hasLabels ? mergeSanitizedFor(a, b, db) : null;
      if (a.typeName === b.typeName && !a.typeNames && !b.typeNames &&
          (a.implicitProtoKey || null) === (b.implicitProtoKey || null) &&
          (a.valId || null) === (b.valId || null) &&
          (a.refinedProps || null) === (b.refinedProps || null) &&
          (a._via || null) === (b._via || null) &&
          (a._protoPath || null) === (b._protoPath || null) &&
          (a.formula || null) === (b.formula || null) &&
          mergedLabels === (a.labels || EMPTY_LABELS) &&
          sanitizedForEqual(a.sanitizedFor, hasLabels ? mergedSan : null) &&
          (!mergedIds || mergedIds.length === (a.assumptionIds ? a.assumptionIds.length : 0))) {
        return a;
      }
      const facets = mergeProductFacets(a, b, 'join', db, (x, y) => join(x, y, db, _memo));
      const aGeneric = !a.typeName || a.typeName === 'Object' || a.typeName === 'object';
      const bGeneric = !b.typeName || b.typeName === 'Object' || b.typeName === 'object';
      const pickedType = (aGeneric && !bGeneric) ? b.typeName : (a.typeName || b.typeName);
      const base = objectRef(a.objId, pickedType, facets.provenance, facets.labels);
      return attachProductFacets(base, facets);
    }
    return disjunct([a, b], mergeProvenance(a, b), db);
  }

  // Same closure: join captures pointwise and merge product facets (DAG-memoized).
  if (a.kind === V.CLOSURE && b.kind === V.CLOSURE) {
    if (a.functionId === b.functionId) {
      const memo = _memo || new Map();
      const hit = _pairGet(memo, a, b);
      if (hit !== undefined) return hit;
      const facets = mergeProductFacets(a, b, 'join', db, (x, y) => join(x, y, db, memo));
      const joinedCaps = joinClosureCaptures(a.captures, b.captures, db, memo);
      if (joinedCaps === a.captures &&
          facets.labels === (a.labels || EMPTY_LABELS) &&
          (facets.fnCell || null) === (a.fnCell || null) &&
          sanitizedForEqual(a.sanitizedFor, carriesFacts(a, facets.labels) ? facets.sanitizedFor : null) &&
          (!facets.assumptionIds || facets.assumptionIds.length === (a.assumptionIds ? a.assumptionIds.length : 0))) {
        return _joinCacheSet(db, a, b, _pairSet(memo, a, b, a));
      }
      const base = closure(a.functionId, joinedCaps, facets.provenance, facets.labels, facets.fnCell);
      return _joinCacheSet(db, a, b, _pairSet(memo, a, b, attachProductFacets(base, facets)));
    }
    return _joinCacheSet(db, a, b, disjunct([a, b], mergeProvenance(a, b), db, _memo));
  }

  const outD = disjunct([a, b], mergeProvenance(a, b), db, _memo);
  return cachePair ? _joinCacheSet(db, a, b, outD) : outD;
}

// O(N log N) bulk lattice join over an array of Values: groups Concrete/OneOf
// primitives by typeName into a single `oneOf()` per primitive type (preserving
// exact labels, assumptionIds, sanitizedFor, provenance, and single-value
// formula semantics identically to pairwise `join()`) before folding any
// remaining values. Avoids O(N^2 log N) repeated sorting & provenance copying
// on large tables/arrays (e.g., HTML entity maps with 2000+ entries).
function joinMany(values, db) {
  if (!values || values.length === 0) return BOTTOM_VALUE;
  const n = values.length;
  if (n === 1) return values[0] || BOTTOM_VALUE;
  if (n === 2) return join(values[0] || BOTTOM_VALUE, values[1] || BOTTOM_VALUE, db);
  let strSrcs = null;
  let strRaw = null;
  let numSrcs = null;
  let numRaw = null;
  let boolSrcs = null;
  let boolRaw = null;
  let rest = null;
  let nonBottomCount = 0;
  let singleVal = null;
  const seenVal = n >= 4 ? new Set() : null;
  let prevV = null;
  for (let i = 0; i < n; i++) {
    const v = values[i];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v === prevV) continue;
    prevV = v;
    if (seenVal) {
      if (seenVal.has(v)) continue;
      seenVal.add(v);
    }
    nonBottomCount++;
    singleVal = v;
    if (v.kind === V.CONCRETE) {
      const t = typeof v.value;
      if (t === 'string' && v.typeName === 'string') {
        if (!strRaw) { strRaw = []; strSrcs = []; }
        strRaw.push(v.value);
        strSrcs.push(v);
        continue;
      }
      if (t === 'number' && v.typeName === 'number') {
        if (!numRaw) { numRaw = []; numSrcs = []; }
        numRaw.push(v.value);
        numSrcs.push(v);
        continue;
      }
      if (t === 'boolean' && v.typeName === 'boolean') {
        if (!boolRaw) { boolRaw = []; boolSrcs = []; }
        boolRaw.push(v.value);
        boolSrcs.push(v);
        continue;
      }
    } else if (v.kind === V.ONE_OF && Array.isArray(v.values)) {
      if (v.typeName === 'string') {
        if (!strRaw) { strRaw = []; strSrcs = []; }
        for (let j = 0; j < v.values.length; j++) strRaw.push(v.values[j]);
        strSrcs.push(v);
        continue;
      }
      if (v.typeName === 'number') {
        if (!numRaw) { numRaw = []; numSrcs = []; }
        for (let j = 0; j < v.values.length; j++) numRaw.push(v.values[j]);
        numSrcs.push(v);
        continue;
      }
      if (v.typeName === 'boolean') {
        if (!boolRaw) { boolRaw = []; boolSrcs = []; }
        for (let j = 0; j < v.values.length; j++) boolRaw.push(v.values[j]);
        boolSrcs.push(v);
        continue;
      }
    }
    if (!rest) rest = [];
    rest.push(v);
  }
  if (nonBottomCount === 0) return BOTTOM_VALUE;
  if (nonBottomCount === 1) return singleVal;
  const collapseBucket = (raw, srcs, typeName) => {
    if (!raw || raw.length === 0) return null;
    if (srcs.length === 1) return srcs[0];
    let labelSet = null;
    let idSet = null;
    for (let i = 0; i < srcs.length; i++) {
      const s = srcs[i];
      if (s.labels && s.labels.size > 0) {
        if (!labelSet) labelSet = new Set();
        for (const l of s.labels) labelSet.add(l);
      }
      if (s.assumptionIds && s.assumptionIds.length > 0) {
        if (!idSet) idSet = new Set();
        for (let j = 0; j < s.assumptionIds.length; j++) idSet.add(s.assumptionIds[j]);
      }
    }
    const mergedLabels = labelSet ? freezeLabels(labelSet) : EMPTY_LABELS;
    let mergedIds = null;
    if (idSet && idSet.size > 0) {
      mergedIds = Array.from(idSet);
      if (mergedIds.length > 1) mergedIds.sort(cmpIds);
      Object.freeze(mergedIds);
    }
    const prov = mergeProvenanceMany(srcs);
    const oo = oneOf(raw, typeName, prov, mergedLabels);
    if (oo.kind === V.ONE_OF && oo.values.length === 1) {
      let single = srcs[0];
      for (let i = 1; i < srcs.length; i++) single = join(single, srcs[i], db);
      return single;
    }
    let mergedSan = null;
    if (mergedLabels.size > 0) {
      let cur = srcs[0];
      for (let i = 1; i < srcs.length; i++) {
        const nextSan = mergeSanitizedFor(cur, srcs[i], db);
        if (!nextSan) { mergedSan = null; break; }
        mergedSan = nextSan;
        cur = { labels: mergedLabels, sanitizedFor: nextSan };
      }
    }
    return attachMeta(oo, mergedIds, mergedSan);
  };
  let acc = null;
  const sVal = collapseBucket(strRaw, strSrcs, 'string');
  if (sVal) acc = sVal;
  const nVal = collapseBucket(numRaw, numSrcs, 'number');
  if (nVal) acc = acc ? join(acc, nVal, db) : nVal;
  const bVal = collapseBucket(boolRaw, boolSrcs, 'boolean');
  if (bVal) acc = acc ? join(acc, bVal, db) : bVal;
  if (rest) {
    for (let i = 0; i < rest.length; i++) {
      if (acc && acc.kind === V.DISJUNCT && rest.length - i > 1) {
        const batch = [acc];
        let extraIds = null;
        if (acc.assumptionIds && acc.assumptionIds.length > 0) {
          extraIds = new Set(acc.assumptionIds);
        }
        for (let j = i; j < rest.length; j++) {
          const rv = rest[j];
          batch.push(rv);
          if (rv && rv.assumptionIds && rv.assumptionIds.length > 0) {
            if (!extraIds) extraIds = new Set();
            for (let k = 0; k < rv.assumptionIds.length; k++) extraIds.add(rv.assumptionIds[k]);
          }
        }
        let res = disjunct(batch, null, db);
        if (extraIds && extraIds.size > (res.assumptionIds ? res.assumptionIds.length : 0)) {
          const merged = Array.from(extraIds);
          if (merged.length > 1) merged.sort(cmpIds);
          res = attachMeta(res, Object.freeze(merged), null);
        }
        return res;
      }
      acc = acc ? join(acc, rest[i], db) : rest[i];
    }
  }
  return acc || BOTTOM_VALUE;
}

// ECMA-262 §7.1.19 ToPropertyKey abstract projection for `computedWriteKey` /
// `dom:__untracked_writes__` key metadata: preserves strings, symbols, string
// patterns, and numeric key ranges while projecting objects/closures/constructors
// to `Opaque('String')` carrying their labels and assumption IDs.
const _coerceKeyCache = new WeakMap();
const _DEFAULT_COERCE_DB = Object.freeze({});

function coercePropertyKeyForMeta(key, loc, db) {
  if (!key || key.kind === V.BOTTOM) return opaque([], 'String', loc);
  const projectStr = (v) => {
    let o = opaque(v.assumptionIds || [], 'String', v.provenance || loc, v.labels);
    if (v.sanitizedFor && v.sanitizedFor.size > 0 && carriesFacts(o, o.labels)) {
      o = withSanitizedFor(o, v.sanitizedFor);
    }
    return o;
  };
  let usedFallbackLoc = false;
  const projectOne = (v) => {
    if (!v || v.kind === V.BOTTOM) return null;
    if (v.kind === V.TOP || v.kind === V.INTERVAL || v.kind === V.STR_PATTERN) return v;
    if (v.kind === V.CONCRETE) {
      if (typeof v.value === 'string' || typeof v.value === 'symbol') return v;
      if (v.value === null || (typeof v.value !== 'object' && typeof v.value !== 'function')) {
        if (!v.provenance) usedFallbackLoc = true;
        let s = concrete(String(v.value), 'string', v.provenance || loc, v.labels);
        if (v.assumptionIds && v.assumptionIds.length > 0) s = withAssumptionIds(s, v.assumptionIds);
        if (v.sanitizedFor && v.sanitizedFor.size > 0 && carriesFacts(s, s.labels)) {
          s = withSanitizedFor(s, v.sanitizedFor);
        }
        return s;
      }
      if (!v.provenance) usedFallbackLoc = true;
      return projectStr(v);
    }
    if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      if (v.typeName === 'string' && v.values.every(x => typeof x === 'string')) return v;
      const strs = [];
      let allPrim = true;
      for (let i = 0; i < v.values.length; i++) {
        const x = v.values[i];
        if (x === null || (typeof x !== 'object' && typeof x !== 'function')) strs.push(String(x));
        else { allPrim = false; break; }
      }
      if (allPrim) {
        if (!v.provenance) usedFallbackLoc = true;
        let oo = oneOf(strs, 'string', v.provenance || loc, v.labels);
        if (v.assumptionIds && v.assumptionIds.length > 0) oo = withAssumptionIds(oo, v.assumptionIds);
        if (v.sanitizedFor && v.sanitizedFor.size > 0 && carriesFacts(oo, oo.labels)) {
          oo = withSanitizedFor(oo, v.sanitizedFor);
        }
        return oo;
      }
      if (!v.provenance) usedFallbackLoc = true;
      return projectStr(v);
    }
    if (v.kind === V.OPAQUE) {
      if (v.typeName === 'String' || v.typeName === 'Number' ||
          v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol') {
        return v;
      }
      if (!v.typeName && (!v.typeNames || v.typeNames.size === 0)) return v;
      if (!v.provenance) usedFallbackLoc = true;
      return projectStr(v);
    }
    if (!v.provenance) usedFallbackLoc = true;
    return projectStr(v);
  };
  if (key.kind !== V.DISJUNCT) {
    return projectOne(key) || opaque([], 'String', loc);
  }
  const dbKey = db || _DEFAULT_COERCE_DB;
  let byKey = _coerceKeyCache.get(dbKey);
  if (byKey) {
    const hit = byKey.get(key);
    if (hit !== undefined) return hit;
  }
  const vs = key.variants;
  let changed = false;
  const out = [];
  let foldedStr = null;
  for (let i = 0; i < vs.length; i++) {
    const pv = projectOne(vs[i]);
    if (pv !== vs[i]) changed = true;
    if (!pv || pv.kind === V.BOTTOM) continue;
    // Collapse multiple plain projected `Opaque('String')` variants directly
    // in O(N) instead of letting `joinMany` repeatedly rebuild disjuncts.
    if (pv.kind === V.OPAQUE && pv.typeName === 'String' &&
        !pv.entityId && !pv.domCell && !pv.globalName && !pv.innerType &&
        !pv.strPattern && !pv.formula && !pv.resolutionValue && !pv.rejectionValue &&
        !pv.boundCall && !pv.refinedProps && !pv.ownKeyOf && !pv.forInOf && !pv.keyFresh &&
        !pv.singletonKeyId && !pv.keyDerive && !pv.implicitProtoKey && !pv.valId && !pv.jsonDecoded && !pv.jsonOrProto &&
        !pv.domHtml && !pv.domTokens && !pv.domEmpty && pv.domExactLen == null && !pv.domMainDoc && !pv.domSelfTag && !pv.validDateNow) {
      foldedStr = foldedStr ? join(foldedStr, pv, db) : pv;
    } else {
      out.push(pv);
    }
  }
  if (foldedStr) out.push(foldedStr);
  const res = !changed ? key : (out.length > 0 ? joinMany(out, db) : opaque([], 'String', loc));
  if (!usedFallbackLoc) {
    if (!byKey) { byKey = new WeakMap(); _coerceKeyCache.set(dbKey, byKey); }
    byKey.set(key, res);
  }
  return res;
}

module.exports = {
  withLabels,
  withSanitizedFor,
  withFormula,
  withAssumptionIds,
  withVia,
  attachViaIfFlowCarrier,
  withProtoPath,
  breakClosureCaptureCycles,
  disjunct,
  disjunctMap,
  join,
  joinMany,
  widen,
  commonStringPatternOfValues,
  coercePropertyKeyForMeta,
};

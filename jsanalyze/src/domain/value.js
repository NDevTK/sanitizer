// domain/value.js — Value lattice: constructors, metadata helpers, branch &
// type refinement, disjunct normalization, fingerprinting, widen, join, leq,
// equality, and truthiness.
//
// Pure functions over immutable Values; depends only on `typedb.js` and
// `domain/product.js` (zero circular dependencies). Strictly iterative; zero catch.

'use strict';

const { canonicalTypeName, typeLUB } = require('../typedb.js');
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
  unionAssumptionIds,
  unionAssumptionIdArrays,
  freezeProvenance,
  mergeProvenance,
  mergeProvenanceMany,
  KEY_EXCL_TOKS,
  KEY_EXCL_SET,
  valueExcludesKey,
  carriesFacts,
  freezeSanitizedFor,
  mergeSanitizedFor,
  sanitizedForEqual,
  sanitizedForLeq,
  typeChainIncludes,
  typeNameToTypeof,
  isPrimitiveTypeName,
  hasTypeInDB,
  allTypeNames,
  withTypeNames: productWithTypeNames,
  isTruthyOpaqueValue,
  SEMANTIC_FACETS,
  mergeVia,
  mergeProtoPath,
  mergeProductFacets,
  productFacetsLeq,
  attachProductFacets,
} = require('./product.js');
// --- Shared sentinels -----------------------------------------------------

const BOTTOM_VALUE = Object.freeze({ kind: V.BOTTOM, labels: EMPTY_LABELS });
const EMPTY_CAPS = Object.freeze([]);
const _fpCache = new WeakMap();
const _fpCacheNoAsm = new WeakMap();
const _vkCache = new WeakMap();

function _pairGet(memo, a, b) {
  if (!memo) return undefined;
  const inner = memo.get(a);
  return inner ? inner.get(b) : undefined;
}

function _pairSet(memo, a, b, val) {
  let inner = memo.get(a);
  if (!inner) { inner = new Map(); memo.set(a, inner); }
  inner.set(b, val);
  return val;
}

// --- Value metadata attachment helpers ------------------------------------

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

function cloneWithLabels(value, labels) {
  const base = Object.assign({}, value);
  base.labels = labels;
  if (base.sanitizedFor) delete base.sanitizedFor;
  return Object.freeze(base);
}

// Return a new value with `labels` unioned onto its label set. Adding raw
// labels clears any prior `sanitizedFor` marker because newly added taint
// has not passed through a sanitizer.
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

function withAssumptionIdsSingle(v, ids) {
  if (!v || v.kind === V.BOTTOM) return v;
  const existing = v.assumptionIds;
  if (!existing || existing.length === 0) {
    const base = Object.assign({}, v);
    base.assumptionIds = Object.isFrozen(ids) ? ids : Object.freeze(ids.slice());
    return Object.freeze(base);
  }
  if (existing === ids) return v;
  const el = existing.length;
  const il = ids.length;
  if (il === 1) {
    const id0 = ids[0];
    for (let i = 0; i < el; i++) {
      if (existing[i] === id0) return v;
    }
    const merged = existing.slice();
    merged.push(id0);
    const base = Object.assign({}, v);
    base.assumptionIds = Object.freeze(merged);
    return Object.freeze(base);
  }
  if (el <= 8 && il <= 8) {
    let extra = null;
    for (let i = 0; i < il; i++) {
      const id = ids[i];
      let found = false;
      for (let j = 0; j < el; j++) {
        if (existing[j] === id) { found = true; break; }
      }
      if (!found && (!extra || extra.indexOf(id) < 0)) {
        if (!extra) extra = [];
        extra.push(id);
      }
    }
    if (!extra) return v;
    const merged = existing.concat(extra);
    const base = Object.assign({}, v);
    base.assumptionIds = Object.freeze(merged);
    return Object.freeze(base);
  }
  const seen = new Set(existing);
  let merged = null;
  for (let i = 0; i < il; i++) {
    const id = ids[i];
    if (!seen.has(id)) {
      seen.add(id);
      if (!merged) merged = existing.slice();
      merged.push(id);
    }
  }
  if (!merged) return v;
  const base = Object.assign({}, v);
  base.assumptionIds = Object.freeze(merged);
  return Object.freeze(base);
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
  env.assumptionIds = mergedIds
    ? (Object.isFrozen(mergedIds) ? mergedIds : Object.freeze(mergedIds.slice()))
    : EMPTY_IDS;
  return Object.freeze(env);
}

function withTypeNames(value, names) {
  return productWithTypeNames(value, names);
}

function withViaSingle(v, viaSteps) {
  if (!v || v.kind === V.BOTTOM || !Array.isArray(viaSteps) || viaSteps.length === 0) return v;
  const merged = mergeVia(v._via, viaSteps);
  if (!merged || merged === v._via) return v;
  const base = Object.assign({}, v);
  base._via = merged;
  return Object.freeze(base);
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

function collectVia(value) {
  if (!value || value.kind === V.BOTTOM) return null;
  let acc = value._via || null;
  if (value.kind === V.DISJUNCT && Array.isArray(value.variants)) {
    for (let i = 0; i < value.variants.length; i++) {
      const v = value.variants[i];
      if (v && v._via) acc = mergeVia(acc, v._via);
    }
  }
  return acc;
}

// Collect `_via` only from variants that actually carry taint labels so
// untainted object/primitive variants inside a mixed Disjunct never attribute
// prototype-pollution provenance to an unrelated tainted flow.
function collectTaintedVia(value) {
  if (!value || value.kind === V.BOTTOM) return null;
  if (value.kind !== V.DISJUNCT) {
    return (value.labels && value.labels.size > 0 && value._via && value._via.length > 0)
      ? value._via : null;
  }
  let acc = null;
  if (Array.isArray(value.variants)) {
    for (let i = 0; i < value.variants.length; i++) {
      const v = value.variants[i];
      if (v && v.labels && v.labels.size > 0 && v._via && v._via.length > 0) {
        acc = mergeVia(acc, v._via);
      }
    }
  }
  return acc;
}

// Attach `_via` only to tainted values and object/closure carriers so clean
// primitives extracted alongside tainted/object values never leak `_via`.
function attachViaIfFlowCarrier(res, viaSteps) {
  if (!res || res.kind === V.BOTTOM || !Array.isArray(viaSteps) || viaSteps.length === 0) return res;
  if (res.kind !== V.DISJUNCT) {
    if ((res.labels && res.labels.size > 0) || res.kind === V.OBJECT ||
        res.kind === V.CLOSURE || res.boundCall) {
      return withViaSingle(res, viaSteps);
    }
    return res;
  }
  if (!Array.isArray(res.variants) || res.variants.length === 0) return res;
  let changed = false;
  let anyCarrier = false;
  const mapped = new Array(res.variants.length);
  for (let i = 0; i < res.variants.length; i++) {
    const vv = res.variants[i];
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
  return disjunct(mapped, res.provenance);
}

function withProtoPathSingle(v, paths) {
  if (!v || v.kind === V.BOTTOM || !paths) return v;
  const arr = Array.isArray(paths) ? paths : [paths];
  if (arr.length === 0) return v;
  const merged = mergeProtoPath(v._protoPath, arr);
  if (!merged || merged === v._protoPath) return v;
  const base = Object.assign({}, v);
  base._protoPath = merged;
  return Object.freeze(base);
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

function bottom() {
  return BOTTOM_VALUE;
}

function top(provenance, labels, assumptionIds) {
  return Object.freeze({
    kind: V.TOP,
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
    assumptionIds: assumptionIds ? Object.freeze(assumptionIds.slice()) : EMPTY_IDS,
  });
}

function concrete(value, typeName, provenance, labels) {
  return Object.freeze({
    kind: V.CONCRETE,
    value,
    typeName: typeName || inferTypeName(value),
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
  });
}

function oneOf(values, typeName, provenance, labels) {
  let clean;
  let allStrings = true;
  for (let i = 0; i < values.length; i++) {
    if (typeof values[i] !== 'string') { allStrings = false; break; }
  }
  if (allStrings) {
    const seen = new Set();
    clean = [];
    for (let i = 0; i < values.length; i++) {
      const v = values[i];
      if (!seen.has(v)) { seen.add(v); clean.push(v); }
    }
    clean.sort();
  } else {
    const seen = new Set();
    const pairs = [];
    for (let i = 0; i < values.length; i++) {
      const v = values[i];
      const k = canonKey(v);
      if (!seen.has(k)) { seen.add(k); pairs.push([k, v]); }
    }
    pairs.sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
    clean = new Array(pairs.length);
    for (let i = 0; i < pairs.length; i++) clean[i] = pairs[i][1];
  }
  let resolvedType = typeName;
  if (!resolvedType && clean.length > 0) {
    if (allStrings) {
      resolvedType = 'string';
    } else {
      const t0 = inferTypeName(clean[0]);
      let sameType = true;
      for (let i = 1; i < clean.length; i++) {
        if (inferTypeName(clean[i]) !== t0) { sameType = false; break; }
      }
      if (sameType) resolvedType = t0;
    }
  }
  return Object.freeze({
    kind: V.ONE_OF,
    values: Object.freeze(clean),
    typeName: resolvedType || null,
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
  });
}

function interval(lo, hi, provenance, labels, isInt) {
  if (Number.isNaN(lo) || Number.isNaN(hi) || lo > hi) {
    throw new Error('domain: invalid interval [' + lo + ', ' + hi + ']');
  }
  const loFinite = Number.isFinite(lo);
  const hiFinite = Number.isFinite(hi);
  const resolvedIsInt = (typeof isInt === 'boolean')
    ? isInt
    : ((!loFinite || Number.isInteger(lo)) && (!hiFinite || Number.isInteger(hi)) && (loFinite || hiFinite));
  return Object.freeze({
    kind: V.INTERVAL,
    lo, hi,
    isInt: resolvedIsInt,
    typeName: 'number',
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
  });
}

function strPattern(pattern, provenance, labels) {
  return Object.freeze({
    kind: V.STR_PATTERN,
    pattern: Object.freeze({ ...pattern }),
    typeName: 'string',
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
  });
}

function objectRef(objId, typeName, provenance, labels) {
  return Object.freeze({
    kind: V.OBJECT,
    objId,
    typeName: canonicalTypeName(typeName) || null,
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
  });
}

function closure(functionId, captureValues, provenance, labels, fnCell) {
  const rec = {
    kind: V.CLOSURE,
    functionId,
    captures: Object.isFrozen(captureValues) ? captureValues : Object.freeze(captureValues.slice()),
    typeName: 'Function',
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
  };
  if (fnCell) rec.fnCell = fnCell;
  return Object.freeze(rec);
}

function boundMethod(ownerType, methodName, provenance, labels, assumptionIds, namespaceName) {
  const rec = {
    kind: V.BOUND_METHOD,
    ownerType: canonicalTypeName(ownerType) || null,
    methodName: methodName || null,
    typeName: 'Function',
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
    assumptionIds: Object.freeze(assumptionIds ? assumptionIds.slice() : []),
  };
  if (namespaceName) rec.namespaceName = namespaceName;
  return Object.freeze(rec);
}

function keyList(keys, isArrayKeys, provenance) {
  return Object.freeze({
    kind: V.KEY_LIST,
    keys: Object.freeze(Array.isArray(keys) ? keys.slice() : []),
    isArrayKeys: !!isArrayKeys,
    typeName: 'Array',
    provenance: freezeProvenance(provenance),
    labels: EMPTY_LABELS,
    assumptionIds: EMPTY_IDS,
  });
}

function opaque(assumptionIds, typeName, provenance, labels) {
  return Object.freeze({
    kind: V.OPAQUE,
    assumptionIds: Object.freeze(assumptionIds.slice()),
    typeName: canonicalTypeName(typeName) || null,
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
  });
}

// --- Branch refinement ----------------------------------------------------

function preserveValueMeta(orig, narrowed) {
  let out = narrowed;
  if (orig.formula && !(out.kind === V.CONCRETE && (out.value === null || out.value === undefined))) {
    out = withFormula(out, orig.formula);
  }
  if (orig.assumptionIds && orig.assumptionIds.length > 0) out = withAssumptionIds(out, orig.assumptionIds);
  if (orig.sanitizedFor && orig.sanitizedFor.size > 0 && carriesFacts(out, out.labels)) {
    out = withSanitizedFor(out, orig.sanitizedFor);
  }
  if (orig._via && orig._via.length > 0) out = withVia(out, orig._via);
  if (orig._protoPath && orig._protoPath.length > 0) out = withProtoPath(out, orig._protoPath);
  if (typeof orig._keySourceSym === 'string' && orig._keySourceSym.length > 0 && !out._keySourceSym) {
    out = Object.freeze(Object.assign({}, out, { _keySourceSym: orig._keySourceSym }));
  }
  return out;
}

function strictEq(a, b) {
  if (a === null && b === null) return true;
  if (a === undefined && b === undefined) return true;
  if (typeof a !== typeof b) return false;
  if (typeof a === 'number') {
    if (Number.isNaN(a) || Number.isNaN(b)) return false;
    return a === b;
  }
  return a === b;
}

function refineEq(value, literal) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineEq(v, literal));
  }
  if (value.kind === V.CONCRETE) {
    return strictEq(value.value, literal) ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.ONE_OF) {
    const kept = [];
    for (let i = 0; i < value.values.length; i++) {
      if (strictEq(value.values[i], literal)) {
        kept.push(value.values[i]);
      }
    }
    if (kept.length === 0) return BOTTOM_VALUE;
    const base = kept.length === 1
      ? concrete(kept[0], value.typeName, value.provenance, value.labels)
      : oneOf(kept, value.typeName, value.provenance, value.labels);
    return preserveValueMeta(value, base);
  }
  if (literal === null && value.kind === V.OPAQUE && value.notNull) {
    return BOTTOM_VALUE;
  }
  if (literal !== null && value.kind === V.OPAQUE && value.objectOrNull) {
    return BOTTOM_VALUE;
  }
  if (typeof literal === 'string') {
    if (value.kind === V.STR_PATTERN) {
      if (value.prefix && !literal.startsWith(value.prefix)) return BOTTOM_VALUE;
      if (value.suffix && !literal.endsWith(value.suffix)) return BOTTOM_VALUE;
      if (value.prefix && value.suffix && literal.length < value.prefix.length + value.suffix.length) return BOTTOM_VALUE;
      if (value.sanitizedFor && value.sanitizedFor.has('!' + literal)) return BOTTOM_VALUE;
    } else if (value.kind === V.OPAQUE && (value.typeName === 'String' || value.typeName === 'string')) {
      if (value.sanitizedFor && value.sanitizedFor.has('!' + literal)) return BOTTOM_VALUE;
      if (value.strPattern) {
        const sp = value.strPattern;
        if (sp.prefix && !literal.startsWith(sp.prefix)) return BOTTOM_VALUE;
        if (sp.suffix && !literal.endsWith(sp.suffix)) return BOTTOM_VALUE;
        if (sp.exactLength !== undefined && literal.length !== sp.exactLength) return BOTTOM_VALUE;
        if (sp.minLength !== undefined && literal.length < sp.minLength) return BOTTOM_VALUE;
        if (sp.maxLength !== undefined && literal.length > sp.maxLength) return BOTTOM_VALUE;
      }
    }
  }
  return value;
}

function jsRelationalCompare(v, op, literal) {
  if (typeof v === 'symbol') return false;
  switch (op) {
    case '<':  return v < literal;
    case '<=': return v <= literal;
    case '>':  return v > literal;
    case '>=': return v >= literal;
    default:   return true;
  }
}

function invertRangeOp(op) {
  switch (op) {
    case '<':  return '>=';
    case '<=': return '>';
    case '>':  return '<=';
    case '>=': return '<';
    default:   return op;
  }
}

function refineNumericRange(value, op, literal, negated) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (typeof literal !== 'number' || !Number.isFinite(literal)) return value;
  const isNeg = !!negated;
  const satisfies = (v) => {
    const res = jsRelationalCompare(v, op, literal);
    return isNeg ? !res : res;
  };
  if (value.kind === V.CONCRETE) {
    return satisfies(value.value) ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.ONE_OF) {
    const kept = value.values.filter(satisfies);
    if (kept.length === 0) return BOTTOM_VALUE;
    if (kept.length === 1) {
      return preserveValueMeta(value, concrete(kept[0], value.typeName, value.provenance, value.labels));
    }
    return preserveValueMeta(value, oneOf(kept, value.typeName, value.provenance, value.labels));
  }
  if (value.kind === V.INTERVAL) {
    const effOp = isNeg ? invertRangeOp(op) : op;
    let lo = value.lo;
    let hi = value.hi;
    const isInt = value.isInt !== false && Number.isInteger(literal);
    const nextIsInt = value.isInt !== false && Number.isInteger(literal);
    switch (effOp) {
      case '<':
        hi = isInt ? Math.min(hi, literal - 1) : Math.min(hi, literal);
        break;
      case '<=':
        hi = Math.min(hi, literal);
        break;
      case '>':
        lo = isInt ? Math.max(lo, literal + 1) : Math.max(lo, literal);
        break;
      case '>=':
        lo = Math.max(lo, literal);
        break;
    }
    if (lo > hi) return BOTTOM_VALUE;
    if (lo === hi && Number.isFinite(lo)) {
      return preserveValueMeta(value, concrete(lo, value.typeName, value.provenance, value.labels));
    }
    return preserveValueMeta(value, interval(lo, hi, value.provenance, value.labels, nextIsInt));
  }
  if (value.kind === V.OPAQUE && value.typeName === 'Number' && !isNeg) {
    let lo = -Infinity;
    let hi = Infinity;
    if (op === '<' || op === '<=') hi = literal;
    else if (op === '>' || op === '>=') lo = literal;
    else return value;
    return preserveValueMeta(value, interval(lo, hi, value.provenance, value.labels, false));
  }
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineNumericRange(v, op, literal, isNeg));
  }
  return value;
}

function refineNeq(value, literal) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineNeq(v, literal));
  }
  if (value.kind === V.CONCRETE) {
    return strictEq(value.value, literal) ? BOTTOM_VALUE : value;
  }
  if (value.kind === V.ONE_OF) {
    const remaining = [];
    for (let i = 0; i < value.values.length; i++) {
      if (!strictEq(value.values[i], literal)) remaining.push(value.values[i]);
    }
    if (remaining.length === 0) return BOTTOM_VALUE;
    if (remaining.length === 1) {
      return preserveValueMeta(value, concrete(remaining[0], value.typeName, value.provenance, value.labels));
    }
    return preserveValueMeta(value, oneOf(remaining, value.typeName, value.provenance, value.labels));
  }
  if (literal === null && value.kind === V.OPAQUE && !value.typeName) {
    if (value.objectOrNull) {
      // ECMA-262 §13.5.3: `typeof x === "object"` AND `x !== null` proves non-null Object.
      const copy = Object.assign({}, value, { typeName: 'Object' });
      delete copy.objectOrNull;
      if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
      return Object.freeze(copy);
    }
    if (!value.notNull) {
      return Object.freeze(Object.assign({}, value, { notNull: true }));
    }
  }
  return value;
}

// --- typeof / instanceof refinement ---------------------------------------

function jsTypeof(v) {
  if (v === null) return 'object';
  if (v === undefined) return 'undefined';
  return typeof v;
}

function refineByTypeCore(value, typeStr, db, negated) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineByTypeCore(v, typeStr, db, negated));
  }
  const matches = (t) => (negated ? t !== typeStr : t === typeStr);
  if (value.kind === V.CONCRETE) {
    return matches(jsTypeof(value.value)) ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.ONE_OF) {
    const remaining = [];
    for (let i = 0; i < value.values.length; i++) {
      if (matches(jsTypeof(value.values[i]))) remaining.push(value.values[i]);
    }
    if (remaining.length === 0) return BOTTOM_VALUE;
    if (remaining.length === 1) {
      return preserveValueMeta(value, concrete(remaining[0], value.typeName, value.provenance, value.labels));
    }
    return preserveValueMeta(value, oneOf(remaining, value.typeName, value.provenance, value.labels));
  }
  if (value.kind === V.OBJECT) {
    const t = ((value.typeName && value.typeName.startsWith('class:')) || value.objId === 'builtin:Function.prototype') ? 'function' : 'object';
    return matches(t) ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.KEY_LIST) {
    return matches('object') ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.CLOSURE || value.kind === V.BOUND_METHOD || value.boundCall) {
    return matches('function') ? value : BOTTOM_VALUE;
  }
  if (value.kind === V.INTERVAL)    return matches('number') ? value : BOTTOM_VALUE;
  if (value.kind === V.STR_PATTERN) return matches('string') ? value : BOTTOM_VALUE;
  if (value.kind === V.OPAQUE) {
    if (value.typeName && value.typeNames && value.typeNames.size > 0) {
      const tns = allTypeNames(value);
      const kept = [];
      for (const tn of tns) {
        const expected = typeNameToTypeof(tn, db);
        if (!expected || matches(expected)) kept.push(tn);
      }
      if (kept.length === 0) return BOTTOM_VALUE;
      if (kept.length === tns.size) return value;
      const nextPrimary = (value.typeName && kept.indexOf(value.typeName) >= 0) ? value.typeName : kept[0];
      const copy = Object.assign({}, value, { typeName: nextPrimary });
      delete copy.typeNames;
      if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
      if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
      return kept.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), kept);
    }
    if (value.jsonDecoded && !negated &&
        (typeStr === 'function' || typeStr === 'symbol' || typeStr === 'bigint')) {
      return BOTTOM_VALUE;
    }
    if (value.jsonOrProto && !negated &&
        (typeStr === 'symbol' || typeStr === 'bigint')) {
      return BOTTOM_VALUE;
    }
    if (value.typeNames && value.typeNames.size > 0) {
      const kept = [];
      for (const tn of value.typeNames) {
        const exp = typeNameToTypeof(tn, db);
        if (!exp || matches(exp)) kept.push(tn);
      }
      if (kept.length === 0) return BOTTOM_VALUE;
      if (kept.length === value.typeNames.size && value.typeName) return value;
      const copy = Object.assign({}, value, { typeName: kept[0] });
      delete copy.typeNames;
      if (kept.every(isPrimitiveTypeName)) {
        if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
        if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
        if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
      }
      return kept.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), kept);
    }
    if (!value.typeName && value.objectOrNull) {
      return matches('object') ? value : BOTTOM_VALUE;
    }
    // ECMA-262 §25.5.1 (JSON.parse) + §25.5.1.1 InternalizeJSONProperty
    // without a reviver: every JSON text value is `null`, an ordinary Object
    // / Array, a String, a Number, or a Boolean, so its `typeof` is one of
    // "object" | "string" | "number" | "boolean" (never "function",
    // "undefined", "symbol", "bigint"). When the refinement excludes
    // "object" the value is provably primitive; record the exact primitive
    // type set so later `[[Set]]` / `__proto__` writes treat it as such.
    if (!value.typeName && value.jsonDecoded) {
      const JSON_TYPEOF = ['object', 'string', 'number', 'boolean'];
      const keptT = JSON_TYPEOF.filter(matches);
      if (keptT.length === 0) return BOTTOM_VALUE;
      if (keptT.indexOf('object') === -1) {
        const names = keptT.map(t => (t === 'string' ? 'String' : (t === 'number' ? 'Number' : 'Boolean')));
        const copy = Object.assign({}, value, { typeName: names[0] });
        if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
        if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
        return names.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), names);
      }
    }
    if (!value.typeName && value.jsonOrProto) {
      const JP_TYPEOF = ['object', 'string', 'number', 'boolean', 'function', 'undefined'];
      const keptT = JP_TYPEOF.filter(matches);
      if (keptT.length === 0) return BOTTOM_VALUE;
      if (keptT.indexOf('object') === -1) {
        const parts = [];
        const names = [];
        for (let ki = 0; ki < keptT.length; ki++) {
          const kt = keptT[ki];
          if (kt === 'undefined') {
            parts.push(preserveValueMeta(value, concrete(undefined, undefined, value.provenance, value.labels)));
          } else {
            names.push(kt === 'string' ? 'String' : (kt === 'number' ? 'Number' : (kt === 'boolean' ? 'Boolean' : 'Function')));
          }
        }
        if (names.length > 0) {
          const copy = Object.assign({}, value, { typeName: names[0] });
          if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
          if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
          if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
          parts.push(names.length === 1 ? Object.freeze(copy) : withTypeNames(Object.freeze(copy), names));
        }
        return parts.length === 1 ? parts[0] : disjunct(parts, value.provenance, db);
      }
    }
    if (value.typeName) {
      const expected = typeNameToTypeof(value.typeName, db);
      if (expected && !matches(expected)) return BOTTOM_VALUE;
    } else if (!negated) {
      if (typeStr === 'undefined') {
        return preserveValueMeta(value, concrete(undefined, undefined, value.provenance, value.labels));
      }
      // ECMA-262 §13.5.3: `typeof x === "object"` iff `x === null` or `x` is
      // a non-callable Object. When `notNull` already excludes `null` (e.g.
      // `!!x && typeof x === "object"` or `x !== null && typeof x === "object"`),
      // narrow directly to `Object`; otherwise record `objectOrNull` so a
      // subsequent `x !== null` / `if (x)` guard completes the narrowing to `Object`.
      if (typeStr === 'object') {
        if (value.notNull) {
          const objCopy = Object.assign({}, value, { typeName: 'Object' });
          delete objCopy.notNull;
          if (Object.prototype.hasOwnProperty.call(objCopy, 'objectOrNull')) delete objCopy.objectOrNull;
          return Object.freeze(objCopy);
        }
        return Object.freeze(Object.assign({}, value, { objectOrNull: true }));
      }
      const typedName =
        typeStr === 'string' ? 'String' :
        typeStr === 'number' ? 'Number' :
        typeStr === 'boolean' ? 'Boolean' :
        typeStr === 'bigint' ? 'BigInt' :
        typeStr === 'symbol' ? 'Symbol' :
        typeStr === 'function' ? 'Function' : null;
      if (typedName) {
        const copy = Object.assign({}, value, { typeName: typedName });
        if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
        if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
        if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
        return Object.freeze(copy);
      }
    } else if (typeStr === 'object' && !value.notNull) {
      // ECMA-262 §13.5.3: `typeof null === "object"`, so `typeof x !== "object"`
      // proves `x !== null`.
      return Object.freeze(Object.assign({}, value, { notNull: true }));
    }
    return value;
  }
  return value;
}

function refineByType(value, typeStr, db) {
  return refineByTypeCore(value, typeStr, db, false);
}

function refineNotByType(value, typeStr, db) {
  return refineByTypeCore(value, typeStr, db, true);
}

function refineInstanceof(value, ctorName, db) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineInstanceof(v, ctorName, db));
  }
  if (value.kind === V.CONCRETE) {
    if (value.value === null || typeof value.value !== 'object') return BOTTOM_VALUE;
    if (ctorName === 'Object' || !value.typeName) return value;
    if (typeChainIncludes(db, value.typeName, ctorName)) return value;
    return (hasTypeInDB(db, value.typeName) && hasTypeInDB(db, ctorName)) ? BOTTOM_VALUE : value;
  }
  if (value.kind === V.ONE_OF || value.kind === V.INTERVAL || value.kind === V.STR_PATTERN) {
    return BOTTOM_VALUE;
  }
  if (value.kind === V.OBJECT || value.kind === V.OPAQUE || value.kind === V.CLOSURE) {
    if (value.kind === V.OPAQUE && !value.typeNames && isPrimitiveTypeName(value.typeName)) return BOTTOM_VALUE;
    if (ctorName === 'Object') return value;
    if (ctorName === 'Function') {
      if (value.kind === V.CLOSURE) return value;
      if (value.kind === V.OBJECT) {
        return (typeof value.typeName === 'string' && value.typeName.startsWith('class:')) ? value : BOTTOM_VALUE;
      }
      if (value.jsonDecoded) return BOTTOM_VALUE;
      const cat = typeNameToTypeof(value.typeName, db);
      if (cat === 'function') return value;
      if (cat === 'object') return BOTTOM_VALUE;
      return value;
    }
    if (value.typeName && value.typeNames && value.typeNames.size > 0) {
      const tns = allTypeNames(value);
      const matched = [];
      let canNarrowToCtor = false;
      let hasUnknown = false;
      for (const tn of tns) {
        if (value.kind === V.OPAQUE && isPrimitiveTypeName(tn)) continue;
        if (typeChainIncludes(db, tn, ctorName)) {
          matched.push(tn);
        } else if (typeChainIncludes(db, ctorName, tn) || (tn === 'Object' && hasTypeInDB(db, ctorName))) {
          canNarrowToCtor = true;
        } else if (!hasTypeInDB(db, tn) || !hasTypeInDB(db, ctorName)) {
          hasUnknown = true;
          matched.push(tn);
        }
      }
      if (matched.length === 0 && !canNarrowToCtor && !hasUnknown) return BOTTOM_VALUE;
      if (matched.length === tns.size && !canNarrowToCtor) return value;
      const kept = matched.slice();
      if (canNarrowToCtor && kept.indexOf(ctorName) < 0) kept.push(ctorName);
      const nextPrimary = kept.indexOf(ctorName) >= 0 ? ctorName : kept[0];
      const narrowed = Object.assign({}, value, { typeName: nextPrimary });
      delete narrowed.typeNames;
      return withTypeNames(Object.freeze(narrowed), kept);
    }
    if (!value.typeName) return value;
    if (typeChainIncludes(db, value.typeName, ctorName)) return value;
    if (typeChainIncludes(db, ctorName, value.typeName)) {
      const narrowed = Object.assign({}, value);
      narrowed.typeName = ctorName;
      return Object.freeze(narrowed);
    }
    if (value.typeName === 'Object') {
      if (hasTypeInDB(db, ctorName)) {
        const narrowed = Object.assign({}, value);
        narrowed.typeName = ctorName;
        return Object.freeze(narrowed);
      }
      return value;
    }
    if (!hasTypeInDB(db, value.typeName) || !hasTypeInDB(db, ctorName)) {
      return value;
    }
    return BOTTOM_VALUE;
  }
  return value;
}

function refineNotInstanceof(value, ctorName, db) {
  if (!value || value.kind === V.BOTTOM) return value;
  if (value.kind === V.DISJUNCT) {
    return disjunctMap(value, (v) => refineNotInstanceof(v, ctorName, db));
  }
  if (value.kind === V.CONCRETE && value.value !== null && typeof value.value === 'object') {
    if (ctorName === 'Object') return BOTTOM_VALUE;
    return (value.typeName && typeChainIncludes(db, value.typeName, ctorName)) ? BOTTOM_VALUE : value;
  }
  if (value.kind === V.CONCRETE || value.kind === V.ONE_OF ||
      value.kind === V.INTERVAL || value.kind === V.STR_PATTERN) {
    return value;
  }
  if (value.kind === V.CLOSURE && ctorName === 'Function') return BOTTOM_VALUE;
  if (value.kind === V.OBJECT || value.kind === V.OPAQUE || value.kind === V.CLOSURE) {
    if (value.kind === V.OPAQUE && !value.typeNames && isPrimitiveTypeName(value.typeName)) return value;
    if (value.typeName && value.typeNames && value.typeNames.size > 0) {
      const tns = allTypeNames(value);
      const kept = [];
      for (const tn of tns) {
        if ((value.kind === V.OPAQUE && isPrimitiveTypeName(tn)) || !typeChainIncludes(db, tn, ctorName)) {
          kept.push(tn);
        }
      }
      if (kept.length === 0) return BOTTOM_VALUE;
      if (kept.length === tns.size) return value;
      const nextPrimary = kept.indexOf(value.typeName) >= 0 ? value.typeName : kept[0];
      const narrowed = Object.assign({}, value, { typeName: nextPrimary });
      delete narrowed.typeNames;
      return withTypeNames(Object.freeze(narrowed), kept);
    }
    if (!value.typeName) return value;
    if (typeChainIncludes(db, value.typeName, ctorName)) return BOTTOM_VALUE;
    return value;
  }
  return value;
}

// --- Closure capture helpers ----------------------------------------------

const _reachableFnIdsCache = new WeakMap();
const _EMPTY_FN_ID_SET = freezeSet(new Set());

// Strictly iterative, WeakMap-memoized computation of the set of all closure
// `functionId`s reachable through `V.CLOSURE.captures` and `V.DISJUNCT.variants`.
// Eliminates O(|disjunct| * |DAG|) re-scans inside `breakClosureCaptureCycles`
// on large module bundles (e.g. 300-function lodash DAGs) with zero mutable
// global state leaks (WeakMap keys are frozen immutable Values).
function valueReachableFnIds(root) {
  if (!root || typeof root !== 'object') return _EMPTY_FN_ID_SET;
  if (root.kind !== V.CLOSURE && root.kind !== V.DISJUNCT) return _EMPTY_FN_ID_SET;
  const cached = _reachableFnIdsCache.get(root);
  if (cached !== undefined) return cached;
  const memo = new Map();
  const active = new Set();
  const hasBackEdge = new Set();
  const stack = [root];
  while (stack.length > 0) {
    const v = stack[stack.length - 1];
    if (!v || typeof v !== 'object' || memo.has(v) || _reachableFnIdsCache.has(v)) {
      stack.pop();
      continue;
    }
    const k = v.kind;
    if (k !== V.CLOSURE && k !== V.DISJUNCT) {
      stack.pop();
      continue;
    }
    let pending = false;
    if (!active.has(v)) {
      active.add(v);
      if (k === V.CLOSURE && Array.isArray(v.captures)) {
        for (let i = 0; i < v.captures.length; i++) {
          const cv = v.captures[i] && v.captures[i].value;
          if (cv && typeof cv === 'object' && (cv.kind === V.CLOSURE || cv.kind === V.DISJUNCT) &&
              !memo.has(cv) && !_reachableFnIdsCache.has(cv) && !active.has(cv)) {
            stack.push(cv);
            pending = true;
          }
        }
      } else if (k === V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = 0; i < v.variants.length; i++) {
          const x = v.variants[i];
          if (x && typeof x === 'object' && (x.kind === V.CLOSURE || x.kind === V.DISJUNCT) &&
              !memo.has(x) && !_reachableFnIdsCache.has(x) && !active.has(x)) {
            stack.push(x);
            pending = true;
          }
        }
      }
      if (pending) continue;
    }
    stack.pop();
    let sawCycle = false;
    let set = null;
    let owned = false;
    const addChild = (child) => {
      if (!child || typeof child !== 'object') return;
      if (child.kind !== V.CLOSURE && child.kind !== V.DISJUNCT) return;
      let cs = memo.get(child);
      if (cs !== undefined) {
        if (hasBackEdge.has(child)) sawCycle = true;
      } else {
        cs = _reachableFnIdsCache.get(child);
        if (cs === undefined) {
          sawCycle = true;
          return;
        }
      }
      if (!cs || cs.size === 0) return;
      if (set === null) {
        set = cs;
        owned = false;
      } else if (set !== cs) {
        if (!owned) {
          set = new Set(set);
          owned = true;
        }
        for (const id of cs) set.add(id);
      }
    };
    if (k === V.CLOSURE) {
      if (Array.isArray(v.captures)) {
        for (let i = 0; i < v.captures.length; i++) {
          const cv = v.captures[i] && v.captures[i].value;
          if (cv) addChild(cv);
        }
      }
      if (v.functionId != null) {
        if (set === null) {
          set = new Set([v.functionId]);
          owned = true;
        } else if (!set.has(v.functionId)) {
          if (!owned) {
            set = new Set(set);
            owned = true;
          }
          set.add(v.functionId);
        }
      }
    } else if (k === V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) addChild(v.variants[i]);
    }
    const res = set || _EMPTY_FN_ID_SET;
    memo.set(v, res);
    if (sawCycle) {
      hasBackEdge.add(v);
    } else if (Object.isFrozen(v)) {
      _reachableFnIdsCache.set(v, res);
    }
  }
  return memo.get(root) || _reachableFnIdsCache.get(root) || _EMPTY_FN_ID_SET;
}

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

function mergeCaptureEnvIds(ca, cb) {
  const aSingle = ca && ca.envCellId ? ca.envCellId : null;
  const bSingle = cb && cb.envCellId ? cb.envCellId : null;
  const aSet = (ca && ca.envCellIds && ca.envCellIds.size > 0) ? ca.envCellIds : null;
  const bSet = (cb && cb.envCellIds && cb.envCellIds.size > 0) ? cb.envCellIds : null;
  if (!aSet && !bSet) {
    if (aSingle === bSingle) return { envCellId: aSingle, envCellIds: null, sameAsA: true };
    if (!aSingle) return { envCellId: bSingle, envCellIds: null, sameAsA: false };
    if (!bSingle) return { envCellId: aSingle, envCellIds: null, sameAsA: true };
    return { envCellId: null, envCellIds: freezeSet(new Set([aSingle, bSingle])), sameAsA: false };
  }
  const merged = new Set();
  if (aSingle) merged.add(aSingle);
  if (aSet) for (const id of aSet) merged.add(id);
  if (bSingle) merged.add(bSingle);
  if (bSet) for (const id of bSet) merged.add(id);
  if (merged.size === 0) return { envCellId: null, envCellIds: null, sameAsA: !aSingle && !aSet };
  if (merged.size === 1) {
    const only = merged.values().next().value;
    return { envCellId: only, envCellIds: null, sameAsA: aSingle === only && !aSet };
  }
  const sameAsA = !!(aSet && aSet.size === merged.size);
  return { envCellId: null, envCellIds: sameAsA ? aSet : freezeSet(merged), sameAsA };
}

function captureEnvIdsLeq(ca, cb) {
  const aSingle = ca && ca.envCellId ? ca.envCellId : null;
  const aSet = (ca && ca.envCellIds && ca.envCellIds.size > 0) ? ca.envCellIds : null;
  if (!aSingle && !aSet) return true;
  const bSingle = cb && cb.envCellId ? cb.envCellId : null;
  const bSet = (cb && cb.envCellIds && cb.envCellIds.size > 0) ? cb.envCellIds : null;
  if (aSingle) return bSingle === aSingle || !!(bSet && bSet.has(aSingle));
  if (!bSet || aSet.size > bSet.size) return false;
  for (const id of aSet) if (!bSet.has(id)) return false;
  return true;
}

function captureEnvIdsFp(c) {
  if (!c) return '';
  if (c.envCellId) return '@' + c.envCellId;
  if (c.envCellIds && c.envCellIds.size > 0) return '@{' + Array.from(c.envCellIds).sort().join('|') + '}';
  return '';
}

function makeCaptureEntry(innerReg, outerReg, slotKey, finalOuterReg, isTopSlot, envMerged, value) {
  const entry = {
    innerReg,
    outerReg,
    slotKey,
    finalOuterReg,
    isTopSlot,
    envCellId: envMerged.envCellId,
    value,
  };
  if (envMerged.envCellIds) entry.envCellIds = envMerged.envCellIds;
  return Object.freeze(entry);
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
  const memo = (a.kind === V.CLOSURE && b.kind === V.CLOSURE) ? (_memo || new Map()) : _memo;
  if (memo) {
    const hit = _pairGet(memo, a, b);
    if (hit !== undefined) return hit;
  }
  const storeDup = (res) => {
    if (!_memo) {
      const byA = _dupMergeMap(db);
      let byB = byA.get(a);
      if (!byB) { byB = new WeakMap(); byA.set(a, byB); }
      byB.set(b, res);
    }
    return memo ? _pairSet(memo, a, b, res) : res;
  };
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
      if (mp === a.provenance && mIds === aIds && mVia === aVia && mPp === aPp) return storeDup(a);
      if (mp === b.provenance && mIds === bIds && mVia === bVia && mPp === bPp) return storeDup(b);
      const base = Object.assign({}, a);
      base.provenance = mp;
      if (mIds) base.assumptionIds = Object.isFrozen(mIds) ? mIds : Object.freeze(mIds.slice());
      if (mVia) base._via = mVia;
      if (mPp) base._protoPath = mPp;
      return storeDup(Object.freeze(base));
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
      return storeDup(a);
    }
    const base = closure(a.functionId, joinedCaps, facets.provenance, facets.labels, facets.fnCell);
    return storeDup(attachProductFacets(base, facets));
  }
  if (a.kind === V.OBJECT && b.kind === V.OBJECT) {
    const aGeneric = !a.typeName || a.typeName === 'Object' || a.typeName === 'object';
    const bGeneric = !b.typeName || b.typeName === 'Object' || b.typeName === 'object';
    const pickedType = (aGeneric && !bGeneric) ? b.typeName : (a.typeName || b.typeName);
    if (pickedType === a.typeName && !a.typeNames && !b.typeNames &&
        (a.implicitProtoKey || null) === (b.implicitProtoKey || null) &&
        (a.valId || null) === (b.valId || null) &&
        facets.labels === (a.labels || EMPTY_LABELS) &&
        sanitizedForEqual(a.sanitizedFor, carriesFacts(a, facets.labels) ? facets.sanitizedFor : null) &&
        (!facets.assumptionIds || facets.assumptionIds.length === (a.assumptionIds ? a.assumptionIds.length : 0))) {
      return storeDup(a);
    }
    const base = objectRef(a.objId, pickedType, facets.provenance, facets.labels);
    return storeDup(attachProductFacets(base, facets));
  }
  let base = a;
  if (a.kind === V.INTERVAL && b.kind === V.INTERVAL) {
    const nextIsInt = a.isInt !== false && b.isInt !== false;
    if (base.isInt !== nextIsInt) {
      base = Object.freeze(Object.assign({}, base, { isInt: nextIsInt }));
    }
  }
  return storeDup(attachProductFacets(base, facets));
}

function disjunct(variants, provenance, db, _memo) {
  // Fast zero-allocation paths for the overwhelmingly common 2-argument
  // `disjunct([a, b])` case (from `join` / `widen`) when one side already
  // contains the exact identical variant reference(s) of the other.
  if (!provenance && variants.length === 2) {
    const a = variants[0];
    const b = variants[1];
    if (!a || a.kind === V.BOTTOM) {
      if (!b || b.kind === V.BOTTOM) return BOTTOM_VALUE;
      return b;
    }
    if (!b || b.kind === V.BOTTOM) return a;
    if (a === b) return a;
    if (a.kind === V.DISJUNCT && b.kind !== V.DISJUNCT && b.kind !== V.TOP && Array.isArray(a.variants)) {
      const av = a.variants;
      for (let i = 0; i < av.length; i++) {
        if (av[i] === b) return a;
      }
    } else if (b.kind === V.DISJUNCT && a.kind !== V.DISJUNCT && a.kind !== V.TOP && Array.isArray(b.variants)) {
      const bv = b.variants;
      for (let i = 0; i < bv.length; i++) {
        if (bv[i] === a) return b;
      }
    } else if (a.kind === V.DISJUNCT && b.kind === V.DISJUNCT && Array.isArray(a.variants) && Array.isArray(b.variants)) {
      const av = a.variants;
      const bv = b.variants;
      if (av.length >= bv.length) {
        let allIn = true;
        for (let i = 0; i < bv.length; i++) {
          if (av.indexOf(bv[i]) === -1) { allIn = false; break; }
        }
        if (allIn) return a;
      } else {
        let allIn = true;
        for (let i = 0; i < av.length; i++) {
          if (bv.indexOf(av[i]) === -1) { allIn = false; break; }
        }
        if (allIn) return b;
      }
    }
  }
  // Iteratively flatten nested Disjuncts and filter Bottom.
  const flat = [];
  const stack = [];
  for (let i = variants.length - 1; i >= 0; i--) stack.push(variants[i]);
  const seenDisj = variants.length >= 4 ? new Set() : null;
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
  if (flat.length === 0) return BOTTOM_VALUE;
  if (flat.length === 1) return flat[0];

  const seenIdx = new Map();
  const seenRef = flat.length >= 16 ? new Set() : null;
  const unique = [];
  const uniqueKeys = [];
  let prevRef = null;
  for (let i = 0; i < flat.length; i++) {
    const v = flat[i];
    if (v === prevRef) continue;
    prevRef = v;
    if (seenRef) {
      if (seenRef.has(v)) continue;
      seenRef.add(v);
    }
    const k = variantKey(v);
    const idx = seenIdx.get(k);
    if (idx === undefined) {
      seenIdx.set(k, unique.length);
      unique.push(v);
      uniqueKeys.push(k);
    } else if (unique[idx] !== v) {
      unique[idx] = mergeDuplicateVariant(unique[idx], v, db, _memo);
    }
  }

  if (unique.length === 1) return unique[0];

  // Exact set-theoretic subsumption and merging of pure primitive/interval/
  // string-pattern/opaque variants: `{x} ⊆ S`, `S1 ⊆ ⋃ U_j`, `[a, b] ⊆ [c, d]`,
  // `Concrete/OneOf/Interval ⊆ Opaque(PrimType)`, `Opaque(PlainType) ⊆ Opaque(null)`,
  // interval-trimming of `OneOf`, and same-type/same-metadata `OneOf` union
  // yield identical concrete value sets with zero over-approximation while
  // keeping disjuncts compact.
  let oneOfCount = 0;
  let intervalCount = 0;
  let hasNumConcrete = false;
  let hasPatStr = false;
  let hasPlainStr = false;
  let hasPureOpaque = false;
  for (let i = 0; i < unique.length; i++) {
    const u = unique[i];
    const k = u.kind;
    if (k === V.ONE_OF) oneOfCount++;
    else if (k === V.INTERVAL) intervalCount++;
    else if (k === V.CONCRETE && typeof u.value === 'number') hasNumConcrete = true;
    else if (k === V.OPAQUE &&
             !u.entityId && !u.domCell && !u.globalName && !u.boundCall && !u.innerType) {
      if (u.typeName === 'String') {
        if (u.strPattern) hasPatStr = true;
        else { hasPlainStr = true; hasPureOpaque = true; }
      } else if (!u.typeName || u.typeName === 'Number' || u.typeName === 'Boolean' || u.typeName === 'BigInt') {
        hasPureOpaque = true;
      }
    }
  }
  if (oneOfCount > 0 || intervalCount > 1 || (intervalCount === 1 && hasNumConcrete) || (hasPatStr && hasPlainStr) || hasPureOpaque) {
    const isPureSubsumable = (v) => !!(
      v && !v.formula && !v.ownKeyOf && !v.forInOf && !v.inBoundsOf && !v.inBoundsNextOf &&
      !v._protoPath && !v._keySourceSym && !v.singletonKeyId &&
      !v.refinedProps && !v.implicitProtoKey && !v.valId && !v.hasOwnMeta &&
      !v.notArray && !v.objectOrNull && !v.notNull && v.jsonDepth == null &&
      !v.sliceExcl && !v.execMatchPrefix && !v.notMatchRe &&
      !v.resolutionValue && !v.rejectionValue && !v.freshExpando && !v.freshRandom
    );
    const sameLabelsAndSan = (a, b) => {
      const la = a.labels || EMPTY_LABELS;
      const lb = b.labels || EMPTY_LABELS;
      if (la !== lb && (la.size !== lb.size || !labelsLeq(la, lb))) return false;
      return sanitizedForEqual(a.sanitizedFor, b.sanitizedFor);
    };
    const sameMeta = (a, b) => {
      if (!!a.jsonDecoded !== !!b.jsonDecoded) return false;
      if (!!a.jsonOrProto !== !!b.jsonOrProto) return false;
      return sameLabelsAndSan(a, b);
    };
    const absorbMeta = (u, v) => {
      const mp = mergeProvenance(u, v);
      const mi = unionAssumptionIds(u, v);
      const mv = (u._via === v._via) ? u._via : mergeVia(u._via, v._via);
      const uVia = (u._via && u._via.length > 0) ? u._via : null;
      const mVia = (mv && mv.length > 0) ? mv : null;
      if (mp === u.provenance && (!mi || mi === u.assumptionIds) && mVia === uVia) return u;
      const patch = {};
      if (mp !== u.provenance) patch.provenance = mp;
      if (mi && mi !== u.assumptionIds) patch.assumptionIds = mi;
      if (mVia !== uVia && mVia) patch._via = mVia;
      return Object.freeze(Object.assign({}, u, patch));
    };
    const applyPureMeta = (base, template, prov, ids, via) => {
      let out = base;
      const hasVia = !!(via && via.length > 0);
      const needPatch = !!(template.jsonDecoded || template.jsonOrProto ||
        (template.sanitizedFor && template.sanitizedFor.size > 0) ||
        (ids && ids.length > 0) || hasVia);
      if (!needPatch) return out;
      const patch = {};
      if (template.jsonDecoded) patch.jsonDecoded = true;
      if (template.jsonOrProto) patch.jsonOrProto = true;
      if (template.sanitizedFor && template.sanitizedFor.size > 0) patch.sanitizedFor = template.sanitizedFor;
      if (ids && ids.length > 0) patch.assumptionIds = Object.isFrozen(ids) ? ids : Object.freeze(ids.slice());
      if (hasVia) patch._via = via;
      return Object.freeze(Object.assign({}, out, patch));
    };
    const elemCoveredBy = (u, x) => {
      if (u.kind === V.CONCRETE) return Object.is(u.value, x);
      if (u.kind === V.ONE_OF) return Array.isArray(u.values) && _oneOfHasValue(u, x);
      if (u.kind === V.INTERVAL) {
        return typeof x === 'number' && !Number.isNaN(x) && !Object.is(x, -0) &&
          u.lo <= x && x <= u.hi && (!u.isInt || Number.isInteger(x));
      }
      return false;
    };
    const isSubsumableByPureOpaque = (v) => !!(
      v && !v.ownKeyOf && !v.forInOf && !v.inBoundsOf && !v.inBoundsNextOf &&
      !v._protoPath && !v._keySourceSym && !v.singletonKeyId &&
      !v.refinedProps && !v.implicitProtoKey && !v.valId && !v.hasOwnMeta &&
      !v.notArray && !v.objectOrNull && !v.notNull && v.jsonDepth == null &&
      !v.resolutionValue && !v.rejectionValue && !v.freshExpando && !v.freshRandom
    );
    const dropped = new Array(unique.length).fill(false);
    const purePrimIdx = [];
    const pureOpaqueIdx = hasPureOpaque ? [] : null;
    const constrainedOpaqueIdx = hasPureOpaque ? [] : null;
    const plainStrIdx = (hasPatStr && hasPlainStr) ? [] : null;
    const patStrIdx = (hasPatStr && hasPlainStr) ? [] : null;
    for (let i = 0; i < unique.length; i++) {
      const u = unique[i];
      const uk = u.kind;
      if ((uk === V.CONCRETE || uk === V.ONE_OF || uk === V.INTERVAL) && isPureSubsumable(u)) {
        purePrimIdx.push(i);
      } else if (uk === V.OPAQUE && !u.entityId && !u.domCell && !u.globalName &&
                 !u.boundCall && !u.innerType) {
        if (isPureSubsumable(u)) {
          if (plainStrIdx && u.typeName === 'String') {
            if (u.strPattern) patStrIdx.push(i);
            else plainStrIdx.push(i);
          }
          if (pureOpaqueIdx && !u.strPattern && !u.typeNames) {
            pureOpaqueIdx.push(i);
          }
        } else if (constrainedOpaqueIdx && !u.typeNames && isSubsumableByPureOpaque(u) &&
                   (u.typeName === 'String' || u.typeName === 'Number' ||
                    u.typeName === 'Boolean' || u.typeName === 'BigInt')) {
          constrainedOpaqueIdx.push(i);
        }
      }
    }
    let anyChanged = false;
    if (plainStrIdx && plainStrIdx.length > 0 && patStrIdx.length > 0) {
      for (let pi = 0; pi < patStrIdx.length; pi++) {
        const i = patStrIdx[pi];
        const v = unique[i];
        for (let pj = 0; pj < plainStrIdx.length; pj++) {
          const j = plainStrIdx[pj];
          if (sameLabelsAndSan(unique[j], v) &&
              SEMANTIC_FACETS.jsonDecoded.leq(v, unique[j]) &&
              SEMANTIC_FACETS.jsonOrProto.leq(v, unique[j])) {
            unique[j] = absorbMeta(unique[j], v);
            dropped[i] = true;
            anyChanged = true;
            break;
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
          if (u.typeName && u.typeName !== v.typeName) continue;
          if (sameLabelsAndSan(u, v) &&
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
    //   - `Opaque(String/Number/Boolean/BigInt)` subsumes same-labels/sanitizedFor
    //     pure primitives of the matching JS type (when jsonDecoded/jsonOrProto
    //     closure holds).
    //   - Untyped `Opaque(null)` subsumes same-labels/sanitizedFor pure
    //     `Opaque(String|Number|Boolean|Object|Array|Function)` and pure
    //     primitives (when jsonDecoded/jsonOrProto closure holds).
    if (pureOpaqueIdx && pureOpaqueIdx.length > 0) {
      const PLAIN_JS_OPAQUE_TYPES = new Set(['String', 'Number', 'Boolean', 'Object', 'Array', 'Function']);
      const opaqueSubsumesPrim = (u, v) => {
        if (!sameLabelsAndSan(u, v)) return false;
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
            return v.values.every(x => {
              const tx = typeof x;
              return tx === 'string' || tx === 'number' || tx === 'boolean' || tx === 'bigint' ||
                x === null || x === undefined;
            });
          }
          return (tn === 'String' && v.typeName === 'string') ||
            (tn === 'Number' && v.typeName === 'number') ||
            (tn === 'Boolean' && v.typeName === 'boolean') ||
            (tn === 'BigInt' && v.typeName === 'bigint');
        }
        return false;
      };
      for (let pi = 0; pi < purePrimIdx.length; pi++) {
        const i = purePrimIdx[pi];
        if (dropped[i]) continue;
        const v = unique[i];
        for (let oi = 0; oi < pureOpaqueIdx.length; oi++) {
          const j = pureOpaqueIdx[oi];
          if (dropped[j]) continue;
          const u = unique[j];
          if (opaqueSubsumesPrim(u, v)) {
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
        if (!v.typeName || !PLAIN_JS_OPAQUE_TYPES.has(v.typeName)) continue;
        for (let oj = 0; oj < pureOpaqueIdx.length; oj++) {
          const j = pureOpaqueIdx[oj];
          if (j === i || dropped[j]) continue;
          const u = unique[j];
          if (u.typeName) continue;
          if (sameLabelsAndSan(u, v) &&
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
    // Pass 1: exact interval-subsumption and exact trimming of pure OneOfs
    // against same-meta Intervals.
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
          if (u.kind !== V.INTERVAL || !sameMeta(u, v)) continue;
          if (u.lo <= v.lo && v.hi <= u.hi && (!u.isInt || v.isInt)) {
            if (u.lo === v.lo && u.hi === v.hi && u.isInt === v.isInt && j > i) continue;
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
              if (u.kind !== V.INTERVAL || !sameMeta(u, v)) continue;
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
            uniqueKeys[i] = variantKey(unique[i]);
          } else {
            const oBase = oneOf(trimmed, null, v.provenance, v.labels);
            unique[i] = applyPureMeta(oBase, v, v.provenance, v.assumptionIds, v._via);
            uniqueKeys[i] = variantKey(unique[i]);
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
      const pureMergeKind = (u) => {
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
      };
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
          if (!sameMeta(base, other)) continue;
          if (!peers) peers = [i];
          peers.push(j);
          if (other.kind === V.ONE_OF) hasOneOfPeer = true;
        }
        if (peers && hasOneOfPeer) {
          const vals = [];
          let prov = base.provenance;
          let ids = base.assumptionIds || null;
          let via = base._via || null;
          for (let k = 0; k < peers.length; k++) {
            const u = unique[peers[k]];
            if (u.kind === V.CONCRETE) vals.push(u.value);
            else for (let vi = 0; vi < u.values.length; vi++) vals.push(u.values[vi]);
            if (k > 0) {
              prov = mergeProvenance({ provenance: prov }, u);
              ids = unionAssumptionIds({ assumptionIds: ids }, u);
              via = mergeVia(via, u._via);
              dropped[peers[k]] = true;
            }
          }
          const mergedType = mk === '*mixed*' ? null : mk;
          const oBase = oneOf(vals, mergedType, prov, base.labels);
          const mergedVal = oBase.values.length === 1
            ? applyPureMeta(concrete(oBase.values[0], inferTypeName(oBase.values[0]), prov, base.labels), base, prov, ids, via)
            : applyPureMeta(oBase, base, prov, ids, via);
          unique[i] = mergedVal;
          uniqueKeys[i] = variantKey(mergedVal);
          anyChanged = true;
        }
      }
    }
    // Pass 3: exact single- and multi-variant subsumption for remaining pure
    // Concrete and OneOf variants (e.g. Concrete covered by Interval or mixed
    // OneOf; typed OneOf covered by mixed OneOf or union of Interval + OneOf).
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
          if (!sameMeta(u, v)) continue;
          if (u.kind === V.CONCRETE && j < i && Object.is(u.value, v.value)) {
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
          if (u.kind !== V.ONE_OF || !Array.isArray(u.values) || !sameMeta(u, v)) continue;
          if (u.values.length < v.values.length) continue;
          if (u.values.length === v.values.length && j > i) continue;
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
              if (!sameMeta(u, v)) continue;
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
    if (anyChanged) {
      let wIdx = 0;
      for (let i = 0; i < unique.length; i++) {
        if (!dropped[i]) {
          unique[wIdx] = unique[i];
          uniqueKeys[wIdx] = uniqueKeys[i];
          wIdx++;
        }
      }
      unique.length = wIdx;
      uniqueKeys.length = wIdx;
      if (unique.length === 1) return unique[0];
    }
  }
  if (unique.length >= 2) {
    let ibCount = 0;
    for (let i = 0; i < unique.length; i++) {
      const v = unique[i];
      if (v && v.inBoundsOf && v.inBoundsOf.size > 0 && !v.formula &&
          (v.kind === V.CONCRETE || v.kind === V.ONE_OF || v.kind === V.INTERVAL)) {
        ibCount++;
      }
    }
    if (ibCount >= 2) {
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
          uniqueKeys[prevIdx] = variantKey(unique[prevIdx]);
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
            uniqueKeys[wIdx] = uniqueKeys[i];
            wIdx++;
          }
        }
        unique.length = wIdx;
        uniqueKeys.length = wIdx;
        if (unique.length === 1) return unique[0];
      }
    }
  }

  let singleLabels = null;
  let unionLabelsSet = null;
  let sanAcc = undefined;
  let singleIds = null;
  let unionIds = null;
  let singleType = null;
  let unionTypes = null;
  for (let i = 0; i < unique.length; i++) {
    const v = unique[i];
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
  let anyKeyExcl = false;
  for (let i = 0; i < unique.length; i++) {
    const vs = unique[i].sanitizedFor;
    if (vs && vs.size > 0) {
      for (let ki = 0; ki < KEY_EXCL_TOKS.length; ki++) {
        if (vs.has(KEY_EXCL_TOKS[ki])) { anyKeyExcl = true; break; }
      }
      if (anyKeyExcl) break;
    }
  }
  if (anyKeyExcl || (sanAcc && sanAcc.size > 0)) {
    let needRebuild = false;
    if (sanAcc && sanAcc.size > 0) {
      for (const x of sanAcc) {
        if (KEY_EXCL_SET.has(x)) {
          let allOk = true;
          for (let i = 0; i < unique.length; i++) {
            if (!valueExcludesKey(unique[i], x)) { allOk = false; break; }
          }
          if (!allOk) { needRebuild = true; break; }
        }
      }
    }
    if (!needRebuild && anyKeyExcl) {
      for (let ki = 0; ki < KEY_EXCL_TOKS.length; ki++) {
        const tok = KEY_EXCL_TOKS[ki];
        if (sanAcc && sanAcc.has(tok)) continue;
        let someHas = false;
        for (let i = 0; i < unique.length; i++) {
          if (unique[i].sanitizedFor && unique[i].sanitizedFor.has(tok)) { someHas = true; break; }
        }
        if (!someHas) continue;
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
          if (!KEY_EXCL_SET.has(x)) nextSan.add(x);
        }
      }
      for (let ki = 0; ki < KEY_EXCL_TOKS.length; ki++) {
        const tok = KEY_EXCL_TOKS[ki];
        let someHas = false;
        for (let i = 0; i < unique.length; i++) {
          if (unique[i].sanitizedFor && unique[i].sanitizedFor.has(tok)) { someHas = true; break; }
        }
        if (!someHas) continue;
        let allOk = true;
        for (let i = 0; i < unique.length; i++) {
          if (!valueExcludesKey(unique[i], tok)) { allOk = false; break; }
        }
        if (allOk) nextSan.add(tok);
      }
      sanAcc = nextSan.size > 0 ? freezeSet(nextSan) : null;
    }
  }
  const labelsOut = unionLabelsSet ? freezeSet(unionLabelsSet) : (singleLabels || EMPTY_LABELS);
  const idsOut = unionIds
    ? Object.freeze(Array.from(unionIds).sort(cmpIds))
    : (singleIds ? (Object.isFrozen(singleIds) ? singleIds : Object.freeze(singleIds.slice())) : EMPTY_IDS);

  const provOut = provenance
    ? freezeProvenance(provenance)
    : mergeProvenanceMany(unique);

  if (unique.length === 2) {
    if (uniqueKeys[0] > uniqueKeys[1]) {
      const tmp = unique[0];
      unique[0] = unique[1];
      unique[1] = tmp;
    }
  } else {
    const order = new Array(unique.length);
    for (let i = 0; i < unique.length; i++) order[i] = i;
    order.sort((ia, ib) => {
      const ka = uniqueKeys[ia];
      const kb = uniqueKeys[ib];
      return ka < kb ? -1 : ka > kb ? 1 : 0;
    });
    const sorted = new Array(unique.length);
    for (let i = 0; i < order.length; i++) sorted[i] = unique[order[i]];
    for (let i = 0; i < order.length; i++) unique[i] = sorted[i];
  }

  const env = {
    kind: V.DISJUNCT,
    variants: Object.freeze(unique),
    typeName: null,
    provenance: provOut,
    labels: labelsOut,
    assumptionIds: idsOut,
  };
  let viaAcc = null;
  for (let i = 0; i < unique.length; i++) {
    if (unique[i] && unique[i]._via) viaAcc = mergeVia(viaAcc, unique[i]._via);
  }
  if (viaAcc && viaAcc.length > 0) env._via = viaAcc;
  if (unionTypes && unionTypes.size > 0) env.typeNames = freezeSet(unionTypes);
  else if (singleType) env.typeNames = freezeSet([singleType]);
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

function disjunctVariants(value) {
  if (!value || value.kind === V.BOTTOM) return [];
  if (value.kind === V.DISJUNCT) return value.variants;
  return [value];
}

function forInKeyListEqual(a, b) {
  if (a === b) return true;
  if (!a || !b || a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function strPatternKey(sp) {
  if (!sp) return '';
  let k = (sp.prefix || '') + '\0' + (sp.suffix || '');
  if (sp.exactLength !== undefined) k += '\x02=' + sp.exactLength;
  else {
    if (sp.minLength !== undefined) k += '\x02>' + sp.minLength;
    if (sp.maxLength !== undefined) k += '\x02<' + sp.maxLength;
  }
  return k;
}

function singleVariantKey(v) {
  switch (v.kind) {
    case V.BOTTOM:    return 'B';
    case V.TOP:       return 'T';
    case V.CONCRETE:  return 'C:' + canonKey(v.value) + ':' + (v.typeName || '');
    case V.ONE_OF: {
      const ks = new Array(v.values.length);
      for (let i = 0; i < v.values.length; i++) ks[i] = canonKey(v.values[i]);
      return 'O:[' + ks.join(',') + ']:' + (v.typeName || '');
    }
    case V.INTERVAL:    return 'I:' + v.lo + ',' + v.hi;
    case V.STR_PATTERN: return 'P:' + JSON.stringify(v.pattern);
    case V.OBJECT:      return 'R:' + v.objId;
    case V.CLOSURE:     return 'F:' + v.functionId;
    case V.BOUND_METHOD:
      return 'BM:' + (v.ownerType || '') + ':' + (v.namespaceName || '') + ':' + (v.methodName || '');
    case V.KEY_LIST:
      return 'KL:' + (v.isArrayKeys ? '1:' : '0:') + v.keys.join(',');
    case V.OPAQUE: {
      const base = 'X:' + (v.typeName || '') +
        (!v.typeName && v.typeNames && v.typeNames.size > 0
          ? ':TN[' + Array.from(v.typeNames).sort().join(',') + ']'
          : '') +
        (v.symbolName ? ':SYM[' + v.symbolName + ']' : '') +
        (v.entityId ? ':E[' + v.entityId + ']' : '') +
        (v.innerType ? '<' + v.innerType + '>' : '') +
        (v.domCell ? ':D[' + v.domCell + ']' : '') +
        (v.globalName ? ':GN[' + v.globalName + ']' : '') +
        (v.boundCall ? ':BC' : '') +
        (v.strPattern ? ':SP[' + strPatternKey(v.strPattern) + ']' : '') +
        (v.notMatchRe && typeof v.notMatchRe.source === 'string'
          ? ':NMR[' + v.notMatchRe.source + '/' + (v.notMatchRe.flags || '') + ']'
          : '');
      if (v.labels && v.labels.size > 0) {
        return base + ':L[' + Array.from(v.labels).sort().join(',') + ']';
      }
      return base;
    }
    default: return '?:' + v.kind;
  }
}

function variantKey(root) {
  if (!root) return 'null';
  const hit = _vkCache.get(root);
  if (hit !== undefined) return hit;
  if (root.kind !== V.DISJUNCT) {
    const k = singleVariantKey(root);
    _vkCache.set(root, k);
    return k;
  }
  const memo = new Map();
  const stack = [root];
  while (stack.length > 0) {
    const v = stack[stack.length - 1];
    if (!v) { stack.pop(); continue; }
    if (memo.has(v) || _vkCache.has(v)) { stack.pop(); continue; }
    if (v.kind !== V.DISJUNCT) {
      const sk = singleVariantKey(v);
      memo.set(v, sk);
      _vkCache.set(v, sk);
      stack.pop();
      continue;
    }
    let pending = false;
    for (let i = 0; i < v.variants.length; i++) {
      const child = v.variants[i];
      if (child && !memo.has(child) && !_vkCache.has(child)) { stack.push(child); pending = true; }
    }
    if (pending) continue;
    stack.pop();
    const ks = new Array(v.variants.length);
    for (let i = 0; i < v.variants.length; i++) {
      const ch = v.variants[i];
      ks[i] = ch ? (memo.get(ch) || _vkCache.get(ch)) : 'null';
    }
    ks.sort();
    const dk = 'D:[' + ks.join('|') + ']';
    memo.set(v, dk);
    _vkCache.set(v, dk);
  }
  return memo.get(root) || _vkCache.get(root);
}

// --- Value utilities & fingerprinting -------------------------------------

function inferTypeName(value) {
  if (value === null) return 'null';
  if (value === undefined) return 'undefined';
  switch (typeof value) {
    case 'string': return 'string';
    case 'number': return 'number';
    case 'boolean': return 'boolean';
    case 'bigint': return 'bigint';
    case 'object': return 'object';
    case 'function': return 'function';
    default: return 'unknown';
  }
}

function canonKey(v) {
  if (v === null) return 'null';
  if (v === undefined) return 'undefined';
  if (typeof v === 'number' && Object.is(v, -0)) return 'number:-0';
  if (typeof v === 'bigint') return 'b:' + v.toString();
  if (v && typeof v === 'object' && typeof v.pattern === 'string') {
    return 're:/' + v.pattern + '/' + (typeof v.flags === 'string' ? v.flags : '');
  }
  return typeof v + ':' + String(v);
}

const _fpRootCache = new WeakMap();
const _fpRootCacheNoAsm = new WeakMap();

// Pure-JS FIPS 180-4 SHA-256 (base64url) over an injective UTF-16 encoding
// (`c < 0x80` -> 1 byte; `c >= 0x80` -> 3 bytes with high-bit tag `0x80..0x8F`)
// used to Merkle-compress large `valueFingerprint` nodes. Guarantees every
// node's fingerprint is <= 96 characters regardless of closure/disjunct DAG
// depth (preventing exponential ConsString blowup on large module bundles)
// with zero mutable global state and zero runtime dependencies.
const SHA256_K = Object.freeze([
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]);
const B64URL = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';

function sha256B64(str) {
  const n = str.length;
  let byteLen = 0;
  for (let i = 0; i < n; i++) {
    byteLen += str.charCodeAt(i) < 0x80 ? 1 : 3;
  }
  const totalLen = ((byteLen + 9 + 63) & ~63);
  const buf = new Uint8Array(totalLen);
  let p = 0;
  for (let i = 0; i < n; i++) {
    const c = str.charCodeAt(i);
    if (c < 0x80) {
      buf[p++] = c;
    } else {
      buf[p++] = 0x80 | (c >>> 12);
      buf[p++] = (c >>> 6) & 0x3f;
      buf[p++] = c & 0x3f;
    }
  }
  buf[p] = 0x80;
  const hiBits = Math.floor(byteLen / 0x20000000) >>> 0;
  const loBits = (byteLen << 3) >>> 0;
  buf[totalLen - 8] = (hiBits >>> 24) & 0xff;
  buf[totalLen - 7] = (hiBits >>> 16) & 0xff;
  buf[totalLen - 6] = (hiBits >>> 8) & 0xff;
  buf[totalLen - 5] = hiBits & 0xff;
  buf[totalLen - 4] = (loBits >>> 24) & 0xff;
  buf[totalLen - 3] = (loBits >>> 16) & 0xff;
  buf[totalLen - 2] = (loBits >>> 8) & 0xff;
  buf[totalLen - 1] = loBits & 0xff;

  let h0 = 0x6a09e667, h1 = 0xbb67ae85, h2 = 0x3c6ef372, h3 = 0xa54ff53a;
  let h4 = 0x510e527f, h5 = 0x9b05688c, h6 = 0x1f83d9ab, h7 = 0x5be0cd19;
  const W = new Int32Array(64);
  for (let off = 0; off < totalLen; off += 64) {
    for (let i = 0; i < 16; i++) {
      const j = off + (i << 2);
      W[i] = (buf[j] << 24) | (buf[j + 1] << 16) | (buf[j + 2] << 8) | buf[j + 3];
    }
    for (let i = 16; i < 64; i++) {
      const w15 = W[i - 15];
      const s0 = ((w15 >>> 7) | (w15 << 25)) ^ ((w15 >>> 18) | (w15 << 14)) ^ (w15 >>> 3);
      const w2 = W[i - 2];
      const s1 = ((w2 >>> 17) | (w2 << 15)) ^ ((w2 >>> 19) | (w2 << 13)) ^ (w2 >>> 10);
      W[i] = (W[i - 16] + s0 + W[i - 7] + s1) | 0;
    }
    let a = h0, b = h1, c = h2, d = h3, e = h4, f = h5, g = h6, h = h7;
    for (let i = 0; i < 64; i++) {
      const S1 = ((e >>> 6) | (e << 26)) ^ ((e >>> 11) | (e << 21)) ^ ((e >>> 25) | (e << 7));
      const ch = (e & f) ^ (~e & g);
      const t1 = (h + S1 + ch + SHA256_K[i] + W[i]) | 0;
      const S0 = ((a >>> 2) | (a << 30)) ^ ((a >>> 13) | (a << 19)) ^ ((a >>> 22) | (a << 10));
      const maj = (a & b) ^ (a & c) ^ (b & c);
      const t2 = (S0 + maj) | 0;
      h = g; g = f; f = e; e = (d + t1) | 0;
      d = c; c = b; b = a; a = (t1 + t2) | 0;
    }
    h0 = (h0 + a) | 0; h1 = (h1 + b) | 0; h2 = (h2 + c) | 0; h3 = (h3 + d) | 0;
    h4 = (h4 + e) | 0; h5 = (h5 + f) | 0; h6 = (h6 + g) | 0; h7 = (h7 + h) | 0;
  }
  const digest = new Uint8Array(32);
  const hs = [h0, h1, h2, h3, h4, h5, h6, h7];
  for (let i = 0; i < 8; i++) {
    const w = hs[i];
    digest[i * 4] = (w >>> 24) & 0xff;
    digest[i * 4 + 1] = (w >>> 16) & 0xff;
    digest[i * 4 + 2] = (w >>> 8) & 0xff;
    digest[i * 4 + 3] = w & 0xff;
  }
  let res = '';
  for (let i = 0; i < 30; i += 3) {
    const tri = (digest[i] << 16) | (digest[i + 1] << 8) | digest[i + 2];
    res += B64URL[(tri >>> 18) & 63] + B64URL[(tri >>> 12) & 63] + B64URL[(tri >>> 6) & 63] + B64URL[tri & 63];
  }
  const rem = (digest[30] << 8) | digest[31];
  res += B64URL[(rem >>> 10) & 63] + B64URL[(rem >>> 4) & 63] + B64URL[(rem << 2) & 63];
  return res;
}

// Strictly iterative value fingerprint for C3 summary cache and D7 recursion guard.
// Immutable Values are memoized in per-mode WeakMaps so repeated calls across
// shared closure DAGs resolve in O(1) without leaking memory. Cyclic roots
// (e.g. mutually-recursive module closures) are memoized in `_fpRootCache*`,
// which is consulted only at top-level entry (never for interior back-edges)
// so output is bit-for-bit identical to a fresh traversal from `root`.
// Any node whose raw descriptor exceeds 96 characters is Merkle-compressed with
// SHA-256 (`#H:<base64url>`) so fingerprint size stays O(1) at arbitrary depth.
function valueFingerprint(root, ignoreAssumptions) {
  if (!root) return 'none';
  const cache = ignoreAssumptions ? _fpCacheNoAsm : _fpCache;
  const rootHit = cache.get(root);
  if (rootHit !== undefined) return rootHit;
  const rootCache = ignoreAssumptions ? _fpRootCacheNoAsm : _fpRootCache;
  const cycHit = rootCache.get(root);
  if (cycHit !== undefined) return cycHit;
  const memo = new Map();
  const active = new Set();
  const hasBackEdge = new Set();
  const stack = [root];
  while (stack.length > 0) {
    const v = stack[stack.length - 1];
    if (!v || memo.has(v) || cache.has(v)) { stack.pop(); continue; }
    const k = v.kind;
    let pending = false;
    if (!active.has(v)) {
      active.add(v);
      if (k === V.OPAQUE) {
        if (v.resolutionValue && !memo.has(v.resolutionValue) && !cache.has(v.resolutionValue) && !active.has(v.resolutionValue)) {
          stack.push(v.resolutionValue); pending = true;
        }
        if (v.rejectionValue && !memo.has(v.rejectionValue) && !cache.has(v.rejectionValue) && !active.has(v.rejectionValue)) {
          stack.push(v.rejectionValue); pending = true;
        }
      } else if (k === V.CLOSURE && v.captures) {
        for (let i = 0; i < v.captures.length; i++) {
          const cv = v.captures[i] && v.captures[i].value;
          if (cv && !memo.has(cv) && !cache.has(cv) && !active.has(cv)) { stack.push(cv); pending = true; }
        }
      } else if (k === V.DISJUNCT && v.variants) {
        for (let i = 0; i < v.variants.length; i++) {
          const x = v.variants[i];
          if (x && !memo.has(x) && !cache.has(x) && !active.has(x)) { stack.push(x); pending = true; }
        }
      }
      if (pending) continue;
    }
    stack.pop();
    let sawCycle = false;
    const fpOf = (x) => {
      if (!x) return 'none';
      const mh = memo.get(x);
      if (mh !== undefined) {
        if (hasBackEdge.has(x)) sawCycle = true;
        return mh;
      }
      const ch = cache.get(x);
      if (ch !== undefined) return ch;
      sawCycle = true;
      return '~';
    };
    const labelPart = (v.labels && v.labels.size > 0)
      ? ':L[' + Array.from(v.labels).sort().join(',') + ']'
      : '';
    const sanPart = (v.sanitizedFor && v.sanitizedFor.size > 0)
      ? ':S[' + Array.from(v.sanitizedFor).sort().join(',') + ']'
      : '';
    const formPart = (v.formula && v.formula.expr)
      ? (v.formula.witnessOnly ? ':WF[' : ':F[') + v.formula.expr + ']'
      : '';
    const metaPart = labelPart + sanPart;
    let out;
    switch (k) {
      case V.BOTTOM:   out = '_'; break;
      case V.TOP:      out = 'T' + metaPart + formPart; break;
      case V.CONCRETE: out = 'c:' + canonKey(v.value) + metaPart; break;
      case V.ONE_OF:   out = 'o:' + (v.values || []).map(canonKey).sort().join(',') + metaPart + formPart; break;
      case V.INTERVAL: out = 'i:' + v.lo + ':' + v.hi + (v.isInt === false ? ':f' : '') + metaPart + formPart; break;
      case V.STR_PATTERN: {
        const p = v.pattern || {};
        out = 's:' + JSON.stringify(p.prefix || '') + ':' + JSON.stringify(p.suffix || '') + metaPart + formPart;
        break;
      }
      case V.BOUND_METHOD:
        out = 'BM:' + (v.ownerType || '') + ':' + (v.namespaceName || '') + ':' + (v.methodName || '') + metaPart;
        break;
      case V.KEY_LIST:
        out = 'KL:' + (v.isArrayKeys ? '1:' : '0:') + v.keys.join(',');
        break;
      case V.OPAQUE: {
        const innerPart = v.innerType ? ':I[' + v.innerType + ']' : '';
        const etPart = v.elemTypes ? ':ET[' + v.elemTypes + ']' : '';
        const cellPart = v.domCell ? ':D[' + v.domCell + ']' : '';
        const gnPart = v.globalName ? ':GN[' + v.globalName + ']' : '';
        const tnPart = (v.typeNames && v.typeNames.size > 0)
          ? ':TN[' + Array.from(v.typeNames).sort().join(',') + ']'
          : '';
        const spPart = v.strPattern
          ? ':SP[' + strPatternKey(v.strPattern) + ']'
          : '';
        const idsPart = (!ignoreAssumptions && v.assumptionIds && v.assumptionIds.length > 0)
          ? ':A[' + v.assumptionIds.slice().sort(cmpIds).join(',') + ']'
          : '';
        const resPart = v.resolutionValue ? ':PR[' + fpOf(v.resolutionValue) + ']' : '';
        const rejPart = v.rejectionValue ? ':PJ[' + fpOf(v.rejectionValue) + ']' : '';
        const entPart = v.entityId ? ':E[' + v.entityId + ']' : '';
        const symPart = v.symbolName ? ':SYM[' + v.symbolName + ']' : '';
        const skPart = v.singletonKeyId ? ':SK[' + v.singletonKeyId + ']' : '';
        const jpPart = v.jsonDecoded
          ? (v.jsonDepth
            ? (v.jsonDepth.lo === v.jsonDepth.hi ? ':JD' + v.jsonDepth.lo : ':JD' + v.jsonDepth.lo + '..' + v.jsonDepth.hi)
            : ':JD')
          : (v.jsonOrProto ? ':JP' : '');
        const nnPart = v.notNull ? ':NN' : '';
        const oonPart = v.objectOrNull ? ':OON' : '';
        const naPart = v.notArray ? ':NA' : '';
        const ipkPart = v.implicitProtoKey ? ':IPK[' + v.implicitProtoKey + ']' : '';
        const vidPart = v.valId ? ':VID[' + v.valId + ']' : '';
        const sePart = (v.sliceExcl && v.sliceExcl.keys && v.sliceExcl.keys.size > 0)
          ? ':SE[' + v.sliceExcl.p + ',' + v.sliceExcl.q + ':' + Array.from(v.sliceExcl.keys).sort().join(',') + ']'
          : '';
        const nmrPart = (v.notMatchRe && typeof v.notMatchRe.source === 'string')
          ? ':NMR[' + v.notMatchRe.source + '/' + (v.notMatchRe.flags || '') + ']'
          : '';
        out = 'O:' + (v.typeName || '?') + tnPart + entPart + symPart + innerPart + etPart + cellPart + gnPart + spPart + skPart + jpPart + nnPart + oonPart + naPart + ipkPart + vidPart + sePart + nmrPart + idsPart + resPart + rejPart + metaPart + formPart;
        break;
      }
      case V.OBJECT: {
        const tnPart = (v.typeNames && v.typeNames.size > 0)
          ? ':TN[' + Array.from(v.typeNames).sort().join(',') + ']'
          : '';
        const ipkPart = v.implicitProtoKey ? ':IPK[' + v.implicitProtoKey + ']' : '';
        const vidPart = v.valId ? ':VID[' + v.valId + ']' : '';
        out = 'R:' + v.objId + ':' + (v.typeName || '?') + tnPart + ipkPart + vidPart + metaPart;
        break;
      }
      case V.CLOSURE: {
        const capPart = (v.captures && v.captures.length > 0)
          ? ':C[' + v.captures.map(c => (c ? (c.innerReg + captureEnvIdsFp(c) + '=' + fpOf(c.value)) : '_')).join(',') + ']'
          : '';
        const fcPart = v.fnCell ? ':FC[' + v.fnCell + ']' : '';
        out = 'f:' + v.functionId + fcPart + capPart + metaPart;
        break;
      }
      case V.DISJUNCT: {
        const parts = v.variants.map(fpOf).sort();
        out = 'D[' + parts.join('|') + ']' + metaPart + formPart;
        break;
      }
      default:
        out = String(k) + metaPart;
        break;
    }
    if (out.length > 96) out = '#H:' + sha256B64(out);
    memo.set(v, out);
    if (sawCycle) {
      hasBackEdge.add(v);
    } else if (typeof v === 'object') {
      cache.set(v, out);
    }
  }
  const finalOut = memo.get(root) || cache.get(root);
  if (typeof root === 'object' && finalOut !== undefined && !cache.has(root)) {
    rootCache.set(root, finalOut);
  }
  return finalOut;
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
    !v.boundCall && !v.singletonKeyId && !v.valId && !v.freshExpando && !v.freshRandom &&
    !v.jsonDecoded && !v.jsonOrProto);
}

function isStringPatternOpaque(v) {
  return !!(v && v.kind === V.OPAQUE && v.typeName === 'String' &&
    !(v.typeNames && v.typeNames.size > 1) &&
    !v.entityId && !v.domCell && !v.globalName && !v.innerType &&
    !v.formula && !v.resolutionValue && !v.rejectionValue &&
    !v.boundCall && !v.singletonKeyId && !v.valId && !v.freshExpando && !v.freshRandom &&
    !v.jsonDecoded && !v.jsonOrProto);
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
  const mInB = SEMANTIC_FACETS.inBoundsOf.merge(a, b);
  const mInBN = SEMANTIC_FACETS.inBoundsNextOf.merge(a, b);
  const mVia = SEMANTIC_FACETS._via.merge(a, b);
  const mProtoPath = SEMANTIC_FACETS._protoPath.merge(a, b);
  const mKeySrc = SEMANTIC_FACETS._keySourceSym.merge(a, b);
  const mJd = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.jsonDecoded.merge(a, b);
  const mJDepth = mJd ? SEMANTIC_FACETS.jsonDepth.merge(a, b) : null;
  const mJp = !mJd && val && val.kind === V.OPAQUE && SEMANTIC_FACETS.jsonOrProto.merge(a, b);
  const mSe = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.sliceExcl.merge(a, b);
  const mNmr = val && val.kind === V.OPAQUE && SEMANTIC_FACETS.notMatchRe.merge(a, b);
  const mEmp = val && val.kind === V.INTERVAL && SEMANTIC_FACETS.execMatchPrefix.merge(a, b);
  if (!mOwn && !mForIn && !mInB && !mInBN && !mVia && !mProtoPath && !mKeySrc && !mJd && !mJp && !mSe && !mNmr && !mEmp) return val;
  const ex = {};
  if (mOwn) ex.ownKeyOf = mOwn;
  if (mForIn) ex.forInOf = mForIn;
  if (mInB) ex.inBoundsOf = mInB;
  if (mInBN) ex.inBoundsNextOf = mInBN;
  if (mVia) ex._via = mVia;
  if (mProtoPath) ex._protoPath = mProtoPath;
  if (mKeySrc) ex._keySourceSym = mKeySrc;
  if (mJd) ex.jsonDecoded = true;
  if (mJDepth !== null) ex.jsonDepth = mJDepth;
  if (mJp) ex.jsonOrProto = true;
  if (mSe) ex.sliceExcl = mSe;
  if (mNmr) ex.notMatchRe = mNmr;
  if (mEmp) ex.execMatchPrefix = mEmp;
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
        if (KEY_EXCL_SET.has(tok) || tok.startsWith('!str:') || tok.startsWith('!sub:')) {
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

function widenPrimitiveBucket(aList, bList, opqTypeName, db, out, thresholds) {
  if (aList.length === 0 && bList.length === 0) return;
  if (aList.length > 0 && bList.length > 0) {
    const all = aList.concat(bList);
    let hasOpaque = false;
    for (let i = 0; i < all.length; i++) {
      if (all[i].kind === V.OPAQUE) { hasOpaque = true; break; }
    }
    if (hasOpaque) {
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
      out.push(collapseBucketToOpaque(only, opqTypeName, db));
      return;
    }
    let acc = only[0];
    for (let i = 1; i < only.length; i++) acc = join(acc, only[i], db);
    out.push(acc);
  }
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

  // Disjunct widening
  if (a.kind === V.DISJUNCT || b.kind === V.DISJUNCT) {
    const hasThresholds = !!(thresholds && thresholds.length > 0);
    if (!hasThresholds) {
      const cachedW = _widenCacheGet(db, a, b);
      if (cachedW !== undefined) return cachedW;
    }
    const memo = _memo || new Map();
    const hit = _pairGet(memo, a, b);
    if (hit !== undefined) return hit;
    if (a.kind === V.DISJUNCT && !b._via && !b._protoPath && !b._keySourceSym && leq(b, a, db, null, true)) {
      let hasUnabsorbedPrim = false;
      const avs = a.variants;
      if (Array.isArray(avs)) {
        let hasPrim = false;
        let hasOpq = false;
        for (let ai = 0; ai < avs.length; ai++) {
          const av = avs[ai];
          if (!av) continue;
          if (av.kind === V.CONCRETE || av.kind === V.ONE_OF || av.kind === V.INTERVAL) hasPrim = true;
          else if (av.kind === V.OPAQUE) hasOpq = true;
          if (hasPrim && hasOpq) { hasUnabsorbedPrim = true; break; }
        }
      }
      if (!hasUnabsorbedPrim) {
        const stableRes = mergedIds ? attachMeta(a, mergedIds, null) : a;
        const r = _pairSet(memo, a, b, stableRes);
        return hasThresholds ? r : _widenCacheSet(db, a, b, r);
      }
    }
    if (a.kind !== V.DISJUNCT && isStringPatternOpaque(a) && a.strPattern && leq(b, a, db, memo, true)) {
      const r = _pairSet(memo, a, b, mergedIds ? attachMeta(a, mergedIds, null) : a);
      return hasThresholds ? r : _widenCacheSet(db, a, b, r);
    }
    const widenRec = (x, y) => widen(x, y, db, memo);
    const aVars = a.kind === V.DISJUNCT ? a.variants : [a];
    const bVars = b.kind === V.DISJUNCT ? b.variants : [b];
    const aNums = [], bNums = [], aBigs = [], bBigs = [], aStrs = [], bStrs = [], aBools = [], bBools = [], other = [];
    const bucket = (vars, nums, bigs, strs, bools) => {
      for (let i = 0; i < vars.length; i++) {
        const v = vars[i];
        if (isNumSide(v)) nums.push(v);
        else if (isBigIntSide(v)) bigs.push(v);
        else if (isStringSide(v)) strs.push(v);
        else if (isBoolSide(v)) bools.push(v);
        else other.push(v);
      }
    };
    bucket(aVars, aNums, aBigs, aStrs, aBools);
    bucket(bVars, bNums, bBigs, bStrs, bBools);
    widenPrimitiveBucket(aNums, bNums, 'Number', db, other, thresholds);
    widenPrimitiveBucket(aBigs, bBigs, 'BigInt', db, other);
    widenPrimitiveBucket(aStrs, bStrs, 'String', db, other);
    widenPrimitiveBucket(aBools, bBools, 'Boolean', db, other);

    // Widen matching Closure variants by functionId.
    const aClosById = new Map();
    const otherClos = [];
    for (let i = 0; i < other.length; i++) {
      const v = other[i];
      if (v && v.kind === V.CLOSURE) {
        const prev = aClosById.get(v.functionId);
        if (prev !== undefined) {
          otherClos[prev] = widenClosurePair(otherClos[prev], v, db, memo);
        } else {
          aClosById.set(v.functionId, otherClos.length);
          otherClos.push(v);
        }
      } else {
        otherClos.push(v);
      }
    }

    // TypeDB supertype widening with covariant `typeNames` preservation:
    // keeps the primary supertype (`typeName`) AND preserves every merged
    // concrete subtype in `typeNames` so subtype sinks are never lost.
    let otherFinal = otherClos;
    if (db) {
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
                typeChainIncludes(db, vi.typeName, vj.typeName) &&
                labelsLeq(vi, vj)) {
              const facets = mergeProductFacets(vi, vj, 'widen', db, widenRec);
              const base = opaque(facets.assumptionIds || [], vj.typeName, facets.provenance, facets.labels);
              otherClos[j] = attachProductFacets(base, facets);
              dropped.add(i);
              break;
            }
          }
        }
        // 2. Collapse 3+ distinct growing subtypes to their TypeDB LUB while
        //    preserving every concrete subtype in covariant `typeNames`.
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
            if (lub) {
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
        }
      }
    }

    // Collapse growing `strPattern` Opaque variants on loop back-edges.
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
      }
    }

    // Collapse growing `KEY_LIST` variants on loop back-edges into a string-typed
    // opaque array so fixed-key `for-in` loops retain exact per-variant key lists
    // while dynamically-mutated key lists still terminate in bounded height.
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
          aKlKeys.add((av.isArrayKeys ? '1:' : '0:') + av.keys.join('\0'));
        }
      }
      let sawNewKl = false;
      for (let i = 0; i < klIdx.length; i++) {
        const kv = otherFinal[klIdx[i]];
        if (!aKlKeys.has((kv.isArrayKeys ? '1:' : '0:') + kv.keys.join('\0'))) {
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
      }
    }

    // Collapse multiple Opaque variants sharing the same structural base.
    // Preserve up to 8 distinct named Symbol variants (unless an unnamed Symbol
    // is already present) so well-known symbols like Symbol.hasInstance |
    // Symbol.iterator do not collapse to unnamed any-Symbol while keeping
    // widening height strictly finite.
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
        const bk = (v.typeName || '') + '\0' +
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
    }

    // Untyped plain Opaque absorbs primitive-wrapper plain Opaques on widen
    // (never absorbing host/DOM types whose sink/source descriptors must survive).
    let untypedOpqIdx = -1;
    for (let i = 0; i < otherFinal.length; i++) {
      const v = otherFinal[i];
      if (v && v.kind === V.OPAQUE && !v.typeName && !v.innerType && !v.domCell &&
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
        if (v && v.kind === V.OPAQUE && !v.domCell && !v.globalName &&
            !v.resolutionValue && !v.rejectionValue && !v.boundCall && !v.strPattern && !v.entityId &&
            (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
             v.typeName === 'BigInt' || v.typeName === 'Symbol')) {
          const facets = mergeProductFacets(accU, v, 'widen', db, (x, y) => widen(x, y, db, memo));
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
      }
    }
    const resDisj = attachMeta(disjunct(otherFinal, mergeProvenance(a, b), db, memo), mergedIds, null);
    const memoRes = _pairSet(memo, a, b, resDisj);
    return hasThresholds ? memoRes : _widenCacheSet(db, a, b, memoRes);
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
    if (typeChainIncludes(db, a.typeName, b.typeName)) superType = b.typeName;
    else if (typeChainIncludes(db, b.typeName, a.typeName)) superType = a.typeName;
    if (superType) {
      const facets = mergeProductFacets(a, b, 'widen', db, widenRec);
      const base = opaque(facets.assumptionIds || [], superType, facets.provenance, facets.labels);
      return attachProductFacets(base, facets);
    }
  }

  // String / Boolean widening with plain primitive Opaque
  if (isStringSide(a) && isStringSide(b) && (a.kind === V.OPAQUE || b.kind === V.OPAQUE)) {
    const mergedSan = mergeSanitizedFor(a, b, db);
    const widened = attachMeta(opaque(mergedIds || [], 'String', mergeProvenance(a, b), mergedLabels), null, mergedSan);
    return attachWidenKeyAndVia(widened, a, b);
  }
  if (isBoolSide(a) && isBoolSide(b)) {
    const mergedSan = mergeSanitizedFor(a, b, db);
    if (a.kind === V.OPAQUE || b.kind === V.OPAQUE) {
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
    return attachMeta(opaque(mergedIds || [], 'Number', mergeProvenance(a, b), mergedLabels), null, mergedSan);
  }
  const aRange = numericRange(a);
  const bRange = numericRange(b);
  if (aRange && bRange) {
    const prov = mergeProvenance(a, b);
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
    return attachMeta(makeNumericRange(widenedLo, widenedHi, prov, mergedLabels, outInt), mergedIds, mergeSanitizedFor(a, b, db));
  }
  if (isNumSide(a) && isNumSide(b)) {
    // One side is Concrete(NaN) and the other is finite number / Interval -> Opaque('Number').
    if (a.kind === V.CONCRETE && b.kind === V.CONCRETE && Object.is(a.value, b.value)) return join(a, b);
    return attachMeta(opaque(mergedIds || [], 'Number', mergeProvenance(a, b), mergedLabels), null, mergeSanitizedFor(a, b, db));
  }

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
          !a.ownKeyOf && !a.forInOf && !a.inBoundsOf && !a.inBoundsNextOf &&
          !a._via && !a._protoPath && !a._keySourceSym && !b._via && !b._protoPath && !b._keySourceSym) {
        return a;
      }
      return attachWidenKeyAndVia(
        attachMeta(oneOf(a.values, a.typeName, mergeProvenance(a, b), mergedLabels), mergedIds, mergedSan),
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
    return attachWidenKeyAndVia(
      attachMeta(top(mergeProvenance(a, b), mergedLabels, mergedIds), null, mergedSan),
      a, b
    );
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
    return attachWidenKeyAndVia(
      attachMeta(top(mergeProvenance(a, b), mergedLabels, mergedIds), null, mergedSan),
      a, b
    );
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
  if (a.kind === V.DISJUNCT && b.kind !== V.DISJUNCT && b.kind !== V.TOP) {
    if (_disjunctHasExact(a, b)) {
      if (_memo) return _pairSet(_memo, a, b, a);
      return _joinCacheSet(db, a, b, a);
    }
    if (a.variants.length >= 4) {
      const av = _getDisjunctIndex(a).byKey.get(variantKey(b));
      if (av !== undefined && mergeDuplicateVariant(av, b, db, _memo) === av &&
          (!b.assumptionIds || b.assumptionIds.length === 0 || unionAssumptionIds(a, b) === a.assumptionIds) &&
          mergeProvenance(a, b) === a.provenance) {
        if (_memo) return _pairSet(_memo, a, b, a);
        return _joinCacheSet(db, a, b, a);
      }
    }
  } else if (b.kind === V.DISJUNCT && a.kind !== V.DISJUNCT && a.kind !== V.TOP) {
    if (_disjunctHasExact(b, a)) {
      if (_memo) return _pairSet(_memo, a, b, b);
      return _joinCacheSet(db, a, b, b);
    }
    if (b.variants.length >= 4) {
      const bv = _getDisjunctIndex(b).byKey.get(variantKey(a));
      if (bv !== undefined && mergeDuplicateVariant(bv, a, db, _memo) === bv &&
          (!a.assumptionIds || a.assumptionIds.length === 0 || unionAssumptionIds(b, a) === b.assumptionIds) &&
          mergeProvenance(b, a) === b.provenance) {
        if (_memo) return _pairSet(_memo, a, b, b);
        return _joinCacheSet(db, a, b, b);
      }
    }
  } else if (a.kind === V.DISJUNCT && b.kind === V.DISJUNCT) {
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
          mergeProvenance(a, b) === a.provenance) {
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
          mergeProvenance(b, a) === b.provenance) {
        if (_memo) return _pairSet(_memo, a, b, b);
        return _joinCacheSet(db, a, b, b);
      }
    }
  }
  const mergedLabels = unionLabels(a, b);
  const mergedIds = unionAssumptionIds(a, b);
  if (a.kind === V.TOP || b.kind === V.TOP) {
    const res = attachMeta(top(mergeProvenance(a, b), mergedLabels, mergedIds), null, mergeSanitizedFor(a, b, db));
    return cachePair ? _joinCacheSet(db, a, b, res) : res;
  }

  if (a.kind === V.DISJUNCT || b.kind === V.DISJUNCT) {
    const aVariants = a.kind === V.DISJUNCT ? a.variants : [a];
    const bVariants = b.kind === V.DISJUNCT ? b.variants : [b];
    let res = disjunct(aVariants.concat(bVariants), mergeProvenance(a, b), db, _memo);
    if (mergedIds && mergedIds.length > (res.assumptionIds ? res.assumptionIds.length : 0)) {
      res = attachMeta(res, mergedIds, null);
    }
    if (_memo) return _pairSet(_memo, a, b, res);
    return _joinCacheSet(db, a, b, res);
  }

  if (a.kind === V.BOUND_METHOD && b.kind === V.BOUND_METHOD) {
    if (a.ownerType === b.ownerType && a.namespaceName === b.namespaceName && a.methodName === b.methodName) {
      return attachMeta(
        boundMethod(a.ownerType, a.methodName, mergeProvenance(a, b), mergedLabels, mergedIds || [], a.namespaceName),
        null, mergedLabels.size > 0 ? mergeSanitizedFor(a, b, db) : null
      );
    }
    return disjunct([a, b], mergeProvenance(a, b));
  }

  if (a.kind === V.KEY_LIST && b.kind === V.KEY_LIST) {
    if (forInKeyListEqual(a.keys, b.keys)) {
      return keyList(a.keys, !!(a.isArrayKeys || b.isArrayKeys), mergeProvenance(a, b));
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
    const base = opaque(facets.assumptionIds || [], tn, facets.provenance, facets.labels);
    return attachProductFacets(base, facets);
  }
  if (a.kind === V.OPAQUE || b.kind === V.OPAQUE) {
    return disjunct([a, b], mergeProvenance(a, b));
  }

  const hasLabels = mergedLabels.size > 0;
  const attachNumMeta = (val, ids, san) => attachWidenKeyAndVia(attachMeta(val, ids, san), a, b);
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
      if (a.values.length > 8 && _oneOfHasValue(a, b.value)) {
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
      if (b.values.length > 8 && _oneOfHasValue(b, a.value)) {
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
        return attachNumMeta(Object.freeze({
          kind: V.ONE_OF, values: a.values, typeName: a.typeName,
          provenance: mergeProvenance(a, b), labels: mergedLabels,
        }), mergedIds, san);
      }
      if (a.values.length === b.values.length && a.values.length > 8) {
        let sameVals = true;
        for (let i = 0; i < a.values.length; i++) {
          if (!Object.is(a.values[i], b.values[i])) { sameVals = false; break; }
        }
        if (sameVals) {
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
    const toRange = (v) => {
      if (v.kind === V.INTERVAL) return { lo: v.lo, hi: v.hi, isInt: v.isInt !== false };
      if (v.kind === V.CONCRETE && typeof v.value === 'number' && !Number.isNaN(v.value)) {
        return { lo: v.value, hi: v.value, isInt: Number.isInteger(v.value) };
      }
      return v.kind === V.ONE_OF ? numericRange(v) : null;
    };
    const ar = toRange(a);
    const br = toRange(b);
    if (ar && br) {
      return attachNumMeta(
        interval(Math.min(ar.lo, br.lo), Math.max(ar.hi, br.hi), mergeProvenance(a, b), mergedLabels, ar.isInt && br.isInt),
        mergedIds, hasLabels ? mergeSanitizedFor(a, b, db) : null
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
  if (values.length === 1) return values[0] || BOTTOM_VALUE;
  let strSrcs = null;
  let strRaw = null;
  let numSrcs = null;
  let numRaw = null;
  let boolSrcs = null;
  let boolRaw = null;
  let rest = null;
  let nonBottomCount = 0;
  let singleVal = null;
  for (let i = 0; i < values.length; i++) {
    const v = values[i];
    if (!v || v.kind === V.BOTTOM) continue;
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
    if (oo.values.length === 1) {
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

function closureCapturesLeq(capsA, capsB, db, _memo, ignoreAssumptions) {
  if (capsA === capsB) return true;
  if (!capsA || capsA.length === 0) return true;
  if (!capsB || capsB.length === 0) return false;
  if (capsA.length === capsB.length) {
    let aligned = true;
    for (let i = 0; i < capsA.length; i++) {
      if (!capsA[i] || !capsB[i] || capsA[i].innerReg !== capsB[i].innerReg) {
        aligned = false;
        break;
      }
    }
    if (aligned) {
      for (let i = 0; i < capsA.length; i++) {
        if (!captureEnvIdsLeq(capsA[i], capsB[i])) return false;
        const va = capsA[i].value || BOTTOM_VALUE;
        const vb = capsB[i].value || BOTTOM_VALUE;
        if (va !== vb && !leq(va, vb, db, _memo, ignoreAssumptions)) return false;
      }
      return true;
    }
  }
  const bMap = new Map();
  for (let i = 0; i < capsB.length; i++) {
    const c = capsB[i];
    if (c) bMap.set(c.innerReg, c);
  }
  for (let i = 0; i < capsA.length; i++) {
    const c = capsA[i];
    if (!c) continue;
    const cb = bMap.get(c.innerReg) || null;
    if (cb && !captureEnvIdsLeq(c, cb)) return false;
    if (!cb && (c.envCellId || (c.envCellIds && c.envCellIds.size > 0))) return false;
    const va = c.value || BOTTOM_VALUE;
    const vb = cb ? (cb.value || BOTTOM_VALUE) : BOTTOM_VALUE;
    if (va !== vb && !leq(va, vb, db, _memo, ignoreAssumptions)) return false;
  }
  return true;
}

const _disjunctIdxCache = new WeakMap();
const _DEFAULT_LEQ_DB = Object.freeze({});
const _leqCacheExact = new WeakMap();
const _leqCacheIgnore = new WeakMap();

function _getDisjunctIndex(d) {
  let idx = _disjunctIdxCache.get(d);
  if (idx) return idx;
  const byKey = new Map();
  const byObjId = new Map();
  const byFnId = new Map();
  const broad = [];
  const vs = d.variants;
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v) continue;
    byKey.set(variantKey(v), v);
    if (v.kind === V.OBJECT) {
      const prev = byObjId.get(v.objId);
      if (prev === undefined) byObjId.set(v.objId, v);
      else if (Array.isArray(prev)) prev.push(v);
      else byObjId.set(v.objId, [prev, v]);
    } else if (v.kind === V.CLOSURE) {
      byFnId.set(v.functionId, v);
    } else if (v.kind === V.ONE_OF || v.kind === V.INTERVAL || v.kind === V.OPAQUE || v.kind === V.TOP) {
      broad.push(v);
    }
  }
  idx = { byKey, byObjId, byFnId, broad };
  _disjunctIdxCache.set(d, idx);
  return idx;
}

function _disjunctHasExact(d, v) {
  const vs = d.variants;
  if (vs.length < 4) {
    for (let i = 0; i < vs.length; i++) {
      if (vs[i] === v) return true;
    }
    return false;
  }
  return _getDisjunctIndex(d).byKey.get(variantKey(v)) === v;
}

const _oneOfLookupCache = new WeakMap();
function _getOneOfLookup(v) {
  const vs = v.values;
  let entry = _oneOfLookupCache.get(vs);
  if (entry) return entry;
  let allStrings = true;
  for (let i = 0; i < vs.length; i++) {
    if (typeof vs[i] !== 'string') { allStrings = false; break; }
  }
  const set = new Set();
  if (allStrings) {
    for (let i = 0; i < vs.length; i++) set.add(vs[i]);
  } else {
    for (let i = 0; i < vs.length; i++) set.add(canonKey(vs[i]));
  }
  entry = { allStrings, set };
  _oneOfLookupCache.set(vs, entry);
  return entry;
}

function _oneOfHasValue(v, rawVal) {
  const entry = _getOneOfLookup(v);
  if (entry.allStrings) return typeof rawVal === 'string' && entry.set.has(rawVal);
  return entry.set.has(canonKey(rawVal));
}

function _leqCacheMap(db, ignoreAssumptions) {
  const root = ignoreAssumptions ? _leqCacheIgnore : _leqCacheExact;
  const dbKey = db || _DEFAULT_LEQ_DB;
  let byA = root.get(dbKey);
  if (!byA) { byA = new WeakMap(); root.set(dbKey, byA); }
  return byA;
}

function _leqCacheGet(db, ignoreAssumptions, a, b) {
  const byA = _leqCacheMap(db, ignoreAssumptions);
  const byB = byA.get(a);
  return byB ? byB.get(b) : undefined;
}

function _leqCacheSet(db, ignoreAssumptions, a, b, val) {
  const byA = _leqCacheMap(db, ignoreAssumptions);
  let byB = byA.get(a);
  if (!byB) { byB = new WeakMap(); byA.set(a, byB); }
  byB.set(b, val);
  return val;
}

const _LEQ_IN_PROGRESS = Object.freeze({});

function leq(a, b, db, _memo, ignoreAssumptions) {
  if (a === b) return true;
  if (!a || a.kind === V.BOTTOM) return true;
  if (!b || b.kind === V.BOTTOM) return a.kind === V.BOTTOM;
  if (!labelsLeq(a, b)) return false;
  if (b.kind === V.TOP) return sanitizedForLeq(a, b, db);
  if (a.kind === V.TOP) return false;

  if (a.kind === V.DISJUNCT) {
    if (a.labels && a.labels.size > 0 && b.sanitizedFor && b.sanitizedFor.size > 0 && !sanitizedForLeq(a, b, db)) {
      return false;
    }
    if (b.kind === V.DISJUNCT) {
      const cached = _leqCacheGet(db, ignoreAssumptions, a, b);
      if (cached !== undefined) return cached;
    }
    if (_memo) {
      const hit = _pairGet(_memo, a, b);
      if (hit !== undefined) return hit;
    }
    const avs = a.variants;
    const memo = _memo || ((b.kind === V.DISJUNCT && avs.length >= 4) ? new Map() : null);
    for (let i = 0; i < avs.length; i++) {
      if (!leq(avs[i], b, db, memo, ignoreAssumptions)) {
        if (memo) _pairSet(memo, a, b, false);
        if (b.kind === V.DISJUNCT && (!memo || !memo._hitCycle || !_memo)) {
          _leqCacheSet(db, ignoreAssumptions, a, b, false);
        }
        return false;
      }
    }
    if (memo) _pairSet(memo, a, b, true);
    if (b.kind === V.DISJUNCT && (!memo || !memo._hitCycle || !_memo)) {
      _leqCacheSet(db, ignoreAssumptions, a, b, true);
    }
    return true;
  }
  if (b.kind === V.DISJUNCT) {
    if (a.labels && a.labels.size > 0 && b.sanitizedFor && b.sanitizedFor.size > 0 && !sanitizedForLeq(a, b, db)) {
      return false;
    }
    if (_memo) {
      const hit = _pairGet(_memo, a, b);
      if (hit !== undefined) return hit;
    }
    const bvs = b.variants;
    if (bvs.length >= 4) {
      const idx = _getDisjunctIndex(b);
      if (a.kind === V.OBJECT) {
        const cand = idx.byObjId.get(a.objId);
        let ok = false;
        if (cand !== undefined) {
          if (Array.isArray(cand)) {
            for (let i = 0; i < cand.length; i++) {
              if (leq(a, cand[i], db, _memo, ignoreAssumptions)) { ok = true; break; }
            }
          } else {
            ok = leq(a, cand, db, _memo, ignoreAssumptions);
          }
        }
        return _memo ? _pairSet(_memo, a, b, ok) : ok;
      }
      if (a.kind === V.CLOSURE) {
        const cand = idx.byFnId.get(a.functionId);
        const ok = cand !== undefined && leq(a, cand, db, _memo, ignoreAssumptions);
        return _memo ? _pairSet(_memo, a, b, ok) : ok;
      }
      const exact = idx.byKey.get(variantKey(a));
      if (exact !== undefined && leq(a, exact, db, _memo, ignoreAssumptions)) {
        return _memo ? _pairSet(_memo, a, b, true) : true;
      }
      if (a.kind === V.BOUND_METHOD || a.kind === V.STR_PATTERN) {
        return _memo ? _pairSet(_memo, a, b, false) : false;
      }
      const oneOfCoveredByDisjunct = () => {
        if (a.kind !== V.ONE_OF || !Array.isArray(a.values) || a.values.length === 0) return false;
        for (let vi = 0; vi < a.values.length; vi++) {
          const x = a.values[vi];
          const elem = Object.assign({}, a, { kind: V.CONCRETE, value: x, typeName: inferTypeName(x) });
          delete elem.values;
          if (!leq(elem, b, db, _memo, ignoreAssumptions)) return false;
        }
        return true;
      };
      const broad = idx.broad;
      for (let i = 0; i < broad.length; i++) {
        if (broad[i] !== exact && leq(a, broad[i], db, _memo, ignoreAssumptions)) {
          return _memo ? _pairSet(_memo, a, b, true) : true;
        }
      }
      const multiOk = oneOfCoveredByDisjunct();
      return _memo ? _pairSet(_memo, a, b, multiOk) : multiOk;
    }
    for (let i = 0; i < bvs.length; i++) {
      if (leq(a, bvs[i], db, _memo, ignoreAssumptions)) return _memo ? _pairSet(_memo, a, b, true) : true;
    }
    if (a.kind === V.ONE_OF && Array.isArray(a.values) && a.values.length > 0) {
      let allCov = true;
      for (let vi = 0; vi < a.values.length; vi++) {
        const x = a.values[vi];
        const elem = Object.assign({}, a, { kind: V.CONCRETE, value: x, typeName: inferTypeName(x) });
        delete elem.values;
        if (!leq(elem, b, db, _memo, ignoreAssumptions)) { allCov = false; break; }
      }
      return _memo ? _pairSet(_memo, a, b, allCov) : allCov;
    }
    return _memo ? _pairSet(_memo, a, b, false) : false;
  }

  const numFacetsLeq = () =>
    SEMANTIC_FACETS.inBoundsOf.leq(a, b) &&
    SEMANTIC_FACETS.inBoundsNextOf.leq(a, b) &&
    SEMANTIC_FACETS.execMatchPrefix.leq(a, b) &&
    SEMANTIC_FACETS.ownKeyOf.leq(a, b) &&
    SEMANTIC_FACETS.forInOf.leq(a, b);
  if (a.kind === V.CONCRETE && b.kind === V.CONCRETE) {
    const av = a.value;
    const bv = b.value;
    if (typeof av !== 'object' || av === null) {
      if (typeof bv !== 'object' || bv === null) return Object.is(av, bv) && sanitizedForLeq(a, b, db) && numFacetsLeq();
      return false;
    }
    return canonKey(av) === canonKey(bv) && sanitizedForLeq(a, b, db) && numFacetsLeq();
  }
  if (a.kind === V.CONCRETE && b.kind === V.ONE_OF) {
    const av = a.value;
    const bvs = b.values;
    let matched = false;
    if (bvs.length > 8) {
      matched = _oneOfHasValue(b, av);
    } else if (typeof av !== 'object' || av === null) {
      for (let i = 0; i < bvs.length; i++) {
        if (Object.is(bvs[i], av)) { matched = true; break; }
      }
    } else {
      const key = canonKey(av);
      for (let i = 0; i < bvs.length; i++) {
        if (canonKey(bvs[i]) === key) { matched = true; break; }
      }
    }
    return matched && sanitizedForLeq(a, b, db) && numFacetsLeq();
  }
  if (a.kind === V.ONE_OF && b.kind === V.ONE_OF) {
    if (a.values !== b.values) {
      if (a.values.length > b.values.length) return false;
      const bLookup = _getOneOfLookup(b);
      const avs = a.values;
      if (bLookup.allStrings && a.typeName === 'string') {
        const bset = bLookup.set;
        for (let i = 0; i < avs.length; i++) {
          if (!bset.has(avs[i])) return false;
        }
      } else {
        for (let i = 0; i < avs.length; i++) {
          if (!_oneOfHasValue(b, avs[i])) return false;
        }
      }
    }
    return sanitizedForLeq(a, b, db) && numFacetsLeq();
  }
  if (a.kind === V.INTERVAL && b.kind === V.INTERVAL) {
    if (b.isInt !== false && a.isInt === false) return false;
    return a.lo >= b.lo && a.hi <= b.hi && sanitizedForLeq(a, b, db) && numFacetsLeq();
  }
  if (a.kind === V.CONCRETE && typeof a.value === 'number' && !Number.isNaN(a.value) && b.kind === V.INTERVAL) {
    if (b.isInt !== false && !Number.isInteger(a.value)) return false;
    return a.value >= b.lo && a.value <= b.hi && sanitizedForLeq(a, b, db) && numFacetsLeq();
  }
  if (a.kind === V.ONE_OF && b.kind === V.INTERVAL) {
    if (!(a.values.length > 0 && a.values.every(v =>
      typeof v === 'number' && !Number.isNaN(v) &&
      (b.isInt === false || Number.isInteger(v)) &&
      v >= b.lo && v <= b.hi
    ))) return false;
    return sanitizedForLeq(a, b, db) && numFacetsLeq();
  }
  if (a.kind === V.STR_PATTERN && b.kind === V.STR_PATTERN) {
    return JSON.stringify(a.pattern) === JSON.stringify(b.pattern) && sanitizedForLeq(a, b, db) && numFacetsLeq();
  }
  const leqChild = (_memo || ignoreAssumptions) ? (x, y, d) => leq(x, y, d, _memo, ignoreAssumptions) : leq;
  if (a.kind === V.OBJECT && b.kind === V.OBJECT) {
    if (a.objId !== b.objId) return false;
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.CLOSURE && b.kind === V.CLOSURE) {
    if (a.functionId !== b.functionId) return false;
    if (!sanitizedForLeq(a, b, db)) return false;
    const cached = _leqCacheGet(db, ignoreAssumptions, a, b);
    if (cached !== undefined) return cached;
    const memo = _memo || new Map();
    const hit = _pairGet(memo, a, b);
    if (hit !== undefined) {
      if (hit === _LEQ_IN_PROGRESS) {
        memo._hitCycle = true;
        return true;
      }
      return hit;
    }
    _pairSet(memo, a, b, _LEQ_IN_PROGRESS);
    const ok = closureCapturesLeq(a.captures, b.captures, db, memo, ignoreAssumptions);
    _pairSet(memo, a, b, ok);
    if (!_memo || !memo._hitCycle) _leqCacheSet(db, ignoreAssumptions, a, b, ok);
    return ok;
  }
  if (a.kind === V.BOUND_METHOD && b.kind === V.BOUND_METHOD) {
    if (a.ownerType !== b.ownerType || a.namespaceName !== b.namespaceName || a.methodName !== b.methodName) {
      return false;
    }
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.KEY_LIST) {
    if (b.kind === V.KEY_LIST) return forInKeyListEqual(a.keys, b.keys) && sanitizedForLeq(a, b, db);
    if (b.kind === V.OPAQUE && (!b.typeName || b.typeName === 'Array') &&
        !b.entityId && !b.domCell && !b.globalName &&
        !b.jsonDecoded && !b.jsonDepth && !b.notArray &&
        !b.freshRandom && !b.freshExpando && !b.staticDataUrl &&
        (!b.innerType || b.innerType === 'String')) return sanitizedForLeq(a, b, db);
    return false;
  }
  const formulaCompatibleForLeq = (sub, sup) =>
    !sup.formula || !!(sub && sub.formula && sub.formula.expr === sup.formula.expr);
  const isUntypedSubsumingOpaque = (v, sub) => !!(
    v && v.kind === V.OPAQUE &&
    !v.typeName && (!v.typeNames || v.typeNames.size === 0) &&
    !v.entityId && !v.domCell && !v.globalName && !v.innerType && !v.strPattern &&
    formulaCompatibleForLeq(sub, v) && !v.resolutionValue && !v.rejectionValue &&
    !v.boundCall && !v.singletonKeyId && !v.valId && !v.freshExpando && !v.freshRandom &&
    !v.objectOrNull && !v.notNull && !v.notArray
  );
  const isPrimSubsumingOpaque = (v, primType, allowStrPattern, sub) => !!(
    v && v.kind === V.OPAQUE &&
    (v.typeName === primType || (v.typeNames && v.typeNames.has(primType)) || isUntypedSubsumingOpaque(v, sub)) &&
    !v.entityId && !v.domCell && !v.globalName && !v.innerType &&
    (allowStrPattern || !v.strPattern) &&
    formulaCompatibleForLeq(sub, v) && !v.resolutionValue && !v.rejectionValue &&
    !v.boundCall && !v.singletonKeyId && !v.valId && !v.freshExpando && !v.freshRandom
  );
  if (a.kind === V.CONCRETE && (a.value === null || a.value === undefined) &&
      isUntypedSubsumingOpaque(b, a)) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.ONE_OF && !a.typeName && Array.isArray(a.values) && a.values.length > 0 &&
      isUntypedSubsumingOpaque(b, a) &&
      a.values.every(x => {
        const tx = typeof x;
        return tx === 'string' || tx === 'number' || tx === 'boolean' || tx === 'bigint' ||
          x === null || x === undefined;
      })) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.CONCRETE && typeof a.value === 'bigint' &&
      b.kind === V.OPAQUE && (b.typeName === 'BigInt' || isPrimSubsumingOpaque(b, 'BigInt', false, a))) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.ONE_OF && a.typeName === 'bigint' &&
      b.kind === V.OPAQUE && (b.typeName === 'BigInt' || isPrimSubsumingOpaque(b, 'BigInt', false, a))) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (((a.kind === V.CONCRETE && typeof a.value === 'string') ||
       (a.kind === V.ONE_OF && a.typeName === 'string')) &&
      isPrimSubsumingOpaque(b, 'String', true, a)) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (((a.kind === V.CONCRETE && typeof a.value === 'boolean') ||
       (a.kind === V.ONE_OF && a.typeName === 'boolean')) &&
      isPrimSubsumingOpaque(b, 'Boolean', false, a)) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (((a.kind === V.CONCRETE && typeof a.value === 'number') ||
       (a.kind === V.ONE_OF && a.typeName === 'number') ||
       a.kind === V.INTERVAL) &&
      isPrimSubsumingOpaque(b, 'Number', false, a)) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.OPAQUE && b.kind === V.OPAQUE) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  return false;
}

function equals(a, b) {
  return leq(a, b) && leq(b, a);
}

// --- Truthiness evaluation ------------------------------------------------

function truthinessPrimitive(x) {
  if (x === null || x === undefined) return false;
  if (x === 0 || x === 0n || x === '' || x === false || Number.isNaN(x)) return false;
  return true;
}

function truthinessSingle(v) {
  if (!v) return null;
  switch (v.kind) {
    case V.BOTTOM: return null;
    case V.TOP:    return null;
    case V.OPAQUE: return isTruthyOpaqueValue(v) ? true : null;
    case V.CONCRETE:
      return truthinessPrimitive(v.value);
    case V.ONE_OF: {
      let anyTruthy = false;
      let anyFalsy = false;
      for (let i = 0; i < v.values.length; i++) {
        const t = truthinessPrimitive(v.values[i]);
        if (t) anyTruthy = true;
        else anyFalsy = true;
        if (anyTruthy && anyFalsy) return null;
      }
      if (anyTruthy && !anyFalsy) return true;
      if (anyFalsy && !anyTruthy) return false;
      return null;
    }
    case V.INTERVAL:
      if (v.lo > 0 || v.hi < 0) return true;
      if (v.lo === 0 && v.hi === 0) return false;
      return null;
    case V.STR_PATTERN:
      if (v.pattern.exactLength !== undefined) return v.pattern.exactLength > 0;
      return null;
    case V.OBJECT:
    case V.CLOSURE:
    case V.BOUND_METHOD:
    case V.KEY_LIST:
      return true;
    default:
      return null;
  }
}

function truthiness(v) {
  if (!v) return null;
  if (v.kind !== V.DISJUNCT) return truthinessSingle(v);
  let anyT = false;
  let anyF = false;
  const stack = [];
  for (let i = v.variants.length - 1; i >= 0; i--) stack.push(v.variants[i]);
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) return null;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = cur.variants.length - 1; i >= 0; i--) stack.push(cur.variants[i]);
      continue;
    }
    const t = truthinessSingle(cur);
    if (t === true) anyT = true;
    else if (t === false) anyF = true;
    else return null;
    if (anyT && anyF) return null;
  }
  if (anyT && !anyF) return true;
  if (anyF && !anyT) return false;
  return null;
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
        !pv.boundCall && !pv.refinedProps && !pv.ownKeyOf && !pv.forInOf &&
        !pv.singletonKeyId && !pv.implicitProtoKey && !pv.valId && !pv.jsonDecoded && !pv.jsonOrProto) {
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
  bottom, top, concrete, oneOf, interval, strPattern, objectRef, closure, boundMethod, keyList, opaque,
  disjunct, disjunctMap, disjunctVariants, variantKey,
  join, joinMany, widen, leq, equals, truthiness,
  withLabels, withSanitizedFor, withFormula, withAssumptionIds, withTypeNames,
  withVia, collectVia, collectTaintedVia, attachViaIfFlowCarrier, withProtoPath,
  refineEq, refineNeq, refineNumericRange, refineByType, refineNotByType,
  refineInstanceof, refineNotInstanceof,
  inferTypeName, canonKey, valueFingerprint, commonStringPatternOfValues,
  coercePropertyKeyForMeta,
};

// domain/value-core.js — Value constructors, single-value metadata helpers,
// closure capture structural helpers, fingerprinting, and truthiness.
//
// Pure functions over immutable Values; depends only on `typedb.js` and
// `domain/product.js`. Strictly iterative; zero catch clauses; zero cycles.

'use strict';

const { canonicalTypeName } = require('../typedb.js');
const {
  V,
  freezeSet,
  EMPTY_LABELS,
  EMPTY_IDS,
  freezeLabels,
  cmpIds,
  normalizeAssumptionIds,
  unionAssumptionIdArrays,
  freezeProvenance,
  withTypeNames: productWithTypeNames,
  isTruthyOpaqueValue,
  mergeVia,
  mergeProtoPath,
  canCarryProtoPath,
} = require('./product.js');

// --- Shared sentinels -----------------------------------------------------

const BOTTOM_VALUE = Object.freeze({ kind: V.BOTTOM, labels: EMPTY_LABELS });
const EMPTY_CAPS = Object.freeze([]);
const _fpCache = new WeakMap();
const _fpCacheNoAsm = new WeakMap();
const _fpCacheNoForm = new WeakMap();
const _fpCacheNoAsmNoForm = new WeakMap();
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


function cloneWithLabels(value, labels) {
  const base = Object.assign({}, value);
  base.labels = labels;
  if (base.sanitizedFor) delete base.sanitizedFor;
  return Object.freeze(base);
}

// Return a new value with `labels` unioned onto its label set. Adding raw
// labels clears any prior `sanitizedFor` marker because newly added taint

function withAssumptionIdsSingle(v, ids) {
  if (!v || v.kind === V.BOTTOM || !ids || ids.length === 0) return v;
  const existing = v.assumptionIds;
  if (!existing || existing.length === 0) {
    const base = Object.assign({}, v);
    base.assumptionIds = normalizeAssumptionIds(ids);
    return Object.freeze(base);
  }
  const merged = unionAssumptionIdArrays(existing, ids);
  if (merged === existing) return v;
  const base = Object.assign({}, v);
  base.assumptionIds = merged;
  return Object.freeze(base);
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

function withProtoPathSingle(v, paths) {
  if (!v || v.kind === V.BOTTOM || !paths || !canCarryProtoPath(v)) return v;
  const arr = Array.isArray(paths) ? paths : [paths];
  if (arr.length === 0) return v;
  const merged = mergeProtoPath(v._protoPath, arr);
  if (!merged || merged === v._protoPath) return v;
  const base = Object.assign({}, v);
  base._protoPath = merged;
  return Object.freeze(base);
}

function bottom() {
  return BOTTOM_VALUE;
}

function top(provenance, labels, assumptionIds) {
  return Object.freeze({
    kind: V.TOP,
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
    assumptionIds: normalizeAssumptionIds(assumptionIds),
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

function oneOfSortedStrings(sortedValues, provenance, labels) {
  return Object.freeze({
    kind: V.ONE_OF,
    values: Object.isFrozen(sortedValues) ? sortedValues : Object.freeze(sortedValues),
    typeName: 'string',
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
  });
}

function oneOf(values, typeName, provenance, labels) {
  const len = values.length;
  if (len === 2) {
    const v0 = values[0];
    const v1 = values[1];
    if (typeof v0 === 'string' && typeof v1 === 'string') {
      const clean = v0 === v1 ? [v0] : (v0 < v1 ? [v0, v1] : [v1, v0]);
      return Object.freeze({
        kind: V.ONE_OF,
        values: Object.freeze(clean),
        typeName: typeName || 'string',
        provenance: freezeProvenance(provenance),
        labels: freezeLabels(labels),
      });
    }
    if (typeof v0 === 'boolean' && typeof v1 === 'boolean' && v0 !== v1) {
      return opaque([], 'Boolean', provenance, labels);
    }
    const k0 = canonKey(v0);
    const k1 = canonKey(v1);
    const clean = k0 === k1 ? [v0] : (k0 < k1 ? [v0, v1] : [v1, v0]);
    let resolvedType = typeName;
    if (!resolvedType) {
      const t0 = inferTypeName(clean[0]);
      if (clean.length === 1 || inferTypeName(clean[1]) === t0) resolvedType = t0;
    }
    return Object.freeze({
      kind: V.ONE_OF,
      values: Object.freeze(clean),
      typeName: resolvedType || null,
      provenance: freezeProvenance(provenance),
      labels: freezeLabels(labels),
    });
  }
  let clean;
  let allStrings = true;
  for (let i = 0; i < len; i++) {
    if (typeof values[i] !== 'string') { allStrings = false; break; }
  }
  if (allStrings) {
    if (len <= 8) {
      clean = [];
      for (let i = 0; i < len; i++) {
        const v = values[i];
        let pos = 0;
        let dup = false;
        while (pos < clean.length) {
          const cur = clean[pos];
          if (cur === v) { dup = true; break; }
          if (cur > v) break;
          pos++;
        }
        if (!dup) clean.splice(pos, 0, v);
      }
    } else {
      const seen = new Set();
      clean = [];
      for (let i = 0; i < len; i++) {
        const v = values[i];
        if (!seen.has(v)) { seen.add(v); clean.push(v); }
      }
      clean.sort();
    }
  } else {
    const seen = new Set();
    const pairs = [];
    for (let i = 0; i < len; i++) {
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
  // ECMA-262 §6.1.2: the Boolean type has exact finite cardinality 2
  // ({false, true}). Canonicalize OneOf([false, true]) to Opaque('Boolean')
  // so Boolean top has a single canonical lattice representation.
  if (clean.length === 2 && clean[0] === false && clean[1] === true) {
    return opaque([], 'Boolean', provenance, labels);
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
    assumptionIds: normalizeAssumptionIds(assumptionIds),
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
    assumptionIds: normalizeAssumptionIds(assumptionIds),
    typeName: canonicalTypeName(typeName) || null,
    provenance: freezeProvenance(provenance),
    labels: freezeLabels(labels),
  });
}

// --- Branch refinement ----------------------------------------------------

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
  if (sp.contains && sp.contains.length > 0) {
    k += '\x01' + (Array.isArray(sp.contains) ? sp.contains.join('\x1f') : Array.from(sp.contains).join('\x1f'));
  }
  if (sp.exactLength !== undefined) k += '\x02=' + sp.exactLength;
  else {
    if (sp.minLength !== undefined) k += '\x02>' + sp.minLength;
    if (sp.maxLength !== undefined) k += '\x02<' + sp.maxLength;
  }
  if (Array.isArray(sp.exactHoleSyms) && sp.exactHoleSyms.length > 0 && Array.isArray(sp.exactParts)) {
    k += '\x03';
    for (let i = 0; i < sp.exactParts.length; i++) {
      if (i > 0) k += '\x1f';
      const p = sp.exactParts[i];
      k += typeof p === 'string' ? ('s:' + p) : ('h:' + (sp.exactHoleSyms[i] || '*'));
    }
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
          ? ':TN[' + (v.typeNames.size === 1 ? v.typeNames.values().next().value : Array.from(v.typeNames).sort().join(',')) + ']'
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
          : '') +
        (v.domHtml ? ':DH[' + v.domHtml.key + ']' : '') +
        (v.domEmpty ? ':DE' : '') +
        (v.domExactLen != null ? ':DL[' + v.domExactLen + ']' : '') +
        (v.domMainDoc ? ':DM' : '') +
        (v.domSelfTag ? ':DST[' + v.domSelfTag + ']' : '') +
        (v.validDateNow ? ':VDN' : '');
      if (v.labels && v.labels.size > 0) {
        return base + ':L[' + (v.labels.size === 1 ? v.labels.values().next().value : Array.from(v.labels).sort().join(',')) + ']';
      }
      return base;
    }
    default: return '?:' + v.kind;
  }
}

function variantKey(root) {
  if (!root) return 'null';
  if (root.kind === V.BOTTOM) return 'B';
  if (root.kind === V.TOP) return 'T';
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

// Lexicographic rank of each Value.kind matching `singleVariantKey` prefixes:
// 'B' < 'BM:' < 'C:' < 'D:[' < 'F:' < 'I:' < 'KL:' < 'O:[' < 'P:' < 'R:' < 'T' < 'X:'
const VARIANT_KIND_RANK = Object.freeze({
  [V.BOTTOM]: 0,
  [V.BOUND_METHOD]: 1,
  [V.CONCRETE]: 2,
  [V.DISJUNCT]: 3,
  [V.CLOSURE]: 4,
  [V.INTERVAL]: 5,
  [V.KEY_LIST]: 6,
  [V.ONE_OF]: 7,
  [V.STR_PATTERN]: 8,
  [V.OBJECT]: 9,
  [V.TOP]: 10,
  [V.OPAQUE]: 11,
});

function cmpVariantKeys(a, b) {
  if (a === b) return 0;
  const ka = a.kind;
  const kb = b.kind;
  if (ka !== kb) {
    const ra = VARIANT_KIND_RANK[ka];
    const rb = VARIANT_KIND_RANK[kb];
    if (ra !== undefined && rb !== undefined) return ra - rb;
  } else if (ka === V.OBJECT) {
    const oa = a.objId;
    const ob = b.objId;
    return oa === ob ? 0 : (oa < ob ? -1 : 1);
  } else if (ka === V.CLOSURE) {
    const fa = a.functionId;
    const fb = b.functionId;
    return fa === fb ? 0 : (fa < fb ? -1 : 1);
  } else if (ka === V.CONCRETE) {
    if (Object.is(a.value, b.value) && (a.typeName || '') === (b.typeName || '')) return 0;
    if (typeof a.value === 'boolean' && typeof b.value === 'boolean' &&
        a.typeName === 'boolean' && b.typeName === 'boolean') {
      return a.value ? 1 : -1;
    }
  } else if (ka === V.INTERVAL) {
    if (a.lo === b.lo && a.hi === b.hi) return 0;
  } else if (ka === V.BOUND_METHOD) {
    if (a.ownerType === b.ownerType && a.namespaceName === b.namespaceName && a.methodName === b.methodName) return 0;
  } else if (ka === V.OPAQUE) {
    if (!a.symbolName && !a.entityId && !a.innerType && !a.domCell && !a.globalName &&
        !a.boundCall && !a.strPattern && !a.notMatchRe && !a.domHtml && !a.domEmpty &&
        a.domExactLen == null && !a.domMainDoc && !a.domSelfTag && !a.validDateNow &&
        (a.typeName || !(a.typeNames && a.typeNames.size > 0)) &&
        !b.symbolName && !b.entityId && !b.innerType && !b.domCell && !b.globalName &&
        !b.boundCall && !b.strPattern && !b.notMatchRe && !b.domHtml && !b.domEmpty &&
        b.domExactLen == null && !b.domMainDoc && !b.domSelfTag && !b.validDateNow &&
        (b.typeName || !(b.typeNames && b.typeNames.size > 0))) {
      const ta = a.typeName || '';
      const tb = b.typeName || '';
      const la = a.labels;
      const lb = b.labels;
      const sa = la ? la.size : 0;
      const sb = lb ? lb.size : 0;
      if (ta === tb) {
        if (sa === 0 && sb === 0) return 0;
        if (la === lb) return 0;
        if (sa === 0) return -1;
        if (sb === 0) return 1;
        if (sa === 1 && sb === 1) {
          const l0 = la.values().next().value;
          const l1 = lb.values().next().value;
          return l0 === l1 ? 0 : (l0 < l1 ? -1 : 1);
        }
      } else if (sa === 0 && sb === 0) {
        return ta < tb ? -1 : 1;
      }
    }
  }
  const sa = variantKey(a);
  const sb = variantKey(b);
  return sa === sb ? 0 : (sa < sb ? -1 : 1);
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
const _fpRootCacheNoForm = new WeakMap();
const _fpRootCacheNoAsmNoForm = new WeakMap();

// Pure-JS FIPS 180-4 SHA-256 (base64url) over an injective UTF-16 encoding
// (`c < 0x80` -> 1 byte; `c >= 0x80` -> 3 bytes with high-bit tag `0x80..0x8F`)
// used to Merkle-compress large `valueFingerprint` nodes. Guarantees every
// node's fingerprint is <= 96 characters regardless of closure/disjunct DAG
// depth (preventing exponential ConsString blowup on large module bundles)
// with zero semantic cross-run state and zero runtime dependencies.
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
const _shaW = new Int32Array(64);
const _shaDigest = new Uint8Array(32);
let _shaBuf = new Uint8Array(2048);

function sha256B64(str) {
  const n = str.length;
  let byteLen = 0;
  for (let i = 0; i < n; i++) {
    byteLen += str.charCodeAt(i) < 0x80 ? 1 : 3;
  }
  const totalLen = ((byteLen + 9 + 63) & ~63);
  if (totalLen > _shaBuf.length) {
    let cap = _shaBuf.length;
    while (cap < totalLen) cap <<= 1;
    _shaBuf = new Uint8Array(cap);
  }
  const buf = _shaBuf;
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
  buf[p++] = 0x80;
  const padEnd = totalLen - 8;
  for (let i = p; i < padEnd; i++) buf[i] = 0;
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
  const W = _shaW;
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
  const digest = _shaDigest;
  digest[0] = (h0 >>> 24) & 0xff; digest[1] = (h0 >>> 16) & 0xff; digest[2] = (h0 >>> 8) & 0xff; digest[3] = h0 & 0xff;
  digest[4] = (h1 >>> 24) & 0xff; digest[5] = (h1 >>> 16) & 0xff; digest[6] = (h1 >>> 8) & 0xff; digest[7] = h1 & 0xff;
  digest[8] = (h2 >>> 24) & 0xff; digest[9] = (h2 >>> 16) & 0xff; digest[10] = (h2 >>> 8) & 0xff; digest[11] = h2 & 0xff;
  digest[12] = (h3 >>> 24) & 0xff; digest[13] = (h3 >>> 16) & 0xff; digest[14] = (h3 >>> 8) & 0xff; digest[15] = h3 & 0xff;
  digest[16] = (h4 >>> 24) & 0xff; digest[17] = (h4 >>> 16) & 0xff; digest[18] = (h4 >>> 8) & 0xff; digest[19] = h4 & 0xff;
  digest[20] = (h5 >>> 24) & 0xff; digest[21] = (h5 >>> 16) & 0xff; digest[22] = (h5 >>> 8) & 0xff; digest[23] = h5 & 0xff;
  digest[24] = (h6 >>> 24) & 0xff; digest[25] = (h6 >>> 16) & 0xff; digest[26] = (h6 >>> 8) & 0xff; digest[27] = h6 & 0xff;
  digest[28] = (h7 >>> 24) & 0xff; digest[29] = (h7 >>> 16) & 0xff; digest[30] = (h7 >>> 8) & 0xff; digest[31] = h7 & 0xff;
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
function formatLeafValueFingerprint(v, ignoreAssumptions, ignoreFormulas) {
  const k = v.kind;
  const labelPart = (v.labels && v.labels.size > 0)
    ? ':L[' + Array.from(v.labels).sort().join(',') + ']'
    : '';
  const sanPart = (v.sanitizedFor && v.sanitizedFor.size > 0)
    ? ':S[' + Array.from(v.sanitizedFor).sort().join(',') + ']'
    : '';
  const formPart = (!ignoreFormulas && v.formula && v.formula.expr)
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
      const entPart = v.entityId ? ':E[' + v.entityId + ']' : '';
      const symPart = v.symbolName ? ':SYM[' + v.symbolName + ']' : '';
      const skPart = v.singletonKeyId ? ':SK[' + v.singletonKeyId + ']' : '';
      const kdPart = v.keyDerive
        ? ':KD[' + v.keyDerive.baseId + ':' + v.keyDerive.extraMin + ':' + (v.keyDerive.exactLen ? 1 : 0) + ':' + (v.keyDerive.pre == null ? '*' : v.keyDerive.pre) + ':' + (v.keyDerive.suf == null ? '*' : v.keyDerive.suf) + ']'
        : '';
      const jpPart = v.jsonDecoded
        ? (v.jsonDepth
          ? (v.jsonDepth.lo === v.jsonDepth.hi ? ':JD' + v.jsonDepth.lo : ':JD' + v.jsonDepth.lo + '..' + v.jsonDepth.hi)
          : ':JD')
        : (v.jsonOrProto ? (v.noStringProto ? ':JPN' : ':JP') : '');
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
      const dhPart = v.domHtml ? ':DH[' + v.domHtml.key + ']' : '';
      const dePart = v.domEmpty ? ':DE' : '';
      const dlPart = v.domExactLen != null ? ':DL[' + v.domExactLen + ']' : '';
      const dmPart = v.domMainDoc ? ':DM' : '';
      const dstPart = v.domSelfTag ? ':DST[' + v.domSelfTag + ']' : '';
      const vdnPart = v.validDateNow ? ':VDN' : '';
      out = 'O:' + (v.typeName || '?') + tnPart + entPart + symPart + innerPart + etPart + cellPart + gnPart + spPart + skPart + kdPart + jpPart + nnPart + oonPart + naPart + ipkPart + vidPart + sePart + nmrPart + dhPart + dePart + dlPart + dmPart + dstPart + vdnPart + idsPart + metaPart + formPart;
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
    default:
      out = String(k) + metaPart;
      break;
  }
  return out.length > 96 ? ('#H:' + sha256B64(out)) : out;
}

function valueFingerprint(root, ignoreAssumptions, ignoreFormulas) {
  if (!root) return 'none';
  const cache = ignoreFormulas
    ? (ignoreAssumptions ? _fpCacheNoAsmNoForm : _fpCacheNoForm)
    : (ignoreAssumptions ? _fpCacheNoAsm : _fpCache);
  const rootHit = cache.get(root);
  if (rootHit !== undefined) return rootHit;
  const rk = root.kind;
  if (rk !== V.CLOSURE && rk !== V.DISJUNCT &&
      !(rk === V.OPAQUE && (root.resolutionValue || root.rejectionValue))) {
    const out = formatLeafValueFingerprint(root, ignoreAssumptions, ignoreFormulas);
    if (typeof root === 'object') cache.set(root, out);
    return out;
  }
  const rootCache = ignoreFormulas
    ? (ignoreAssumptions ? _fpRootCacheNoAsmNoForm : _fpRootCacheNoForm)
    : (ignoreAssumptions ? _fpRootCacheNoAsm : _fpRootCache);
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
    if (k !== V.CLOSURE && k !== V.DISJUNCT &&
        !(k === V.OPAQUE && (v.resolutionValue || v.rejectionValue))) {
      stack.pop();
      const leafOut = formatLeafValueFingerprint(v, ignoreAssumptions, ignoreFormulas);
      memo.set(v, leafOut);
      if (typeof v === 'object') cache.set(v, leafOut);
      continue;
    }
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
    const formPart = (!ignoreFormulas && v.formula && v.formula.expr)
      ? (v.formula.witnessOnly ? ':WF[' : ':F[') + v.formula.expr + ']'
      : '';
    const metaPart = labelPart + sanPart;
    let out;
    if (k === V.OPAQUE) {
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
      const kdPart = v.keyDerive
        ? ':KD[' + v.keyDerive.baseId + ':' + v.keyDerive.extraMin + ':' + (v.keyDerive.exactLen ? 1 : 0) + ':' + (v.keyDerive.pre == null ? '*' : v.keyDerive.pre) + ':' + (v.keyDerive.suf == null ? '*' : v.keyDerive.suf) + ']'
        : '';
      const jpPart = v.jsonDecoded
        ? (v.jsonDepth
          ? (v.jsonDepth.lo === v.jsonDepth.hi ? ':JD' + v.jsonDepth.lo : ':JD' + v.jsonDepth.lo + '..' + v.jsonDepth.hi)
          : ':JD')
        : (v.jsonOrProto ? (v.noStringProto ? ':JPN' : ':JP') : '');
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
      const dhPart = v.domHtml ? ':DH[' + v.domHtml.key + ']' : '';
      const dePart = v.domEmpty ? ':DE' : '';
      const dlPart = v.domExactLen != null ? ':DL[' + v.domExactLen + ']' : '';
      const dmPart = v.domMainDoc ? ':DM' : '';
      const dstPart = v.domSelfTag ? ':DST[' + v.domSelfTag + ']' : '';
      const vdnPart = v.validDateNow ? ':VDN' : '';
      out = 'O:' + (v.typeName || '?') + tnPart + entPart + symPart + innerPart + etPart + cellPart + gnPart + spPart + skPart + kdPart + jpPart + nnPart + oonPart + naPart + ipkPart + vidPart + sePart + nmrPart + dhPart + dePart + dlPart + dmPart + dstPart + vdnPart + idsPart + resPart + rejPart + metaPart + formPart;
    } else if (k === V.CLOSURE) {
      const capPart = (v.captures && v.captures.length > 0)
        ? ':C[' + v.captures.map(c => (c ? (c.innerReg + captureEnvIdsFp(c) + '=' + fpOf(c.value)) : '_')).join(',') + ']'
        : '';
      const fcPart = v.fnCell ? ':FC[' + v.fnCell + ']' : '';
      out = 'f:' + v.functionId + fcPart + capPart + metaPart;
    } else {
      const parts = v.variants.map(fpOf).sort();
      out = 'D[' + parts.join('|') + ']' + metaPart + formPart;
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

module.exports = {
  BOTTOM_VALUE,
  EMPTY_CAPS,
  _pairGet,
  _pairSet,
  cloneWithLabels,
  withAssumptionIdsSingle,
  withTypeNames,
  withViaSingle,
  collectVia,
  collectTaintedVia,
  withProtoPathSingle,
  bottom,
  top,
  concrete,
  oneOf,
  oneOfSortedStrings,
  interval,
  strPattern,
  objectRef,
  closure,
  boundMethod,
  keyList,
  opaque,
  valueReachableFnIds,
  mergeCaptureEnvIds,
  captureEnvIdsLeq,
  makeCaptureEntry,
  disjunctVariants,
  forInKeyListEqual,
  strPatternKey,
  variantKey,
  cmpVariantKeys,
  inferTypeName,
  canonKey,
  valueFingerprint,
  truthiness,
};

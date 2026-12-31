// domain/value-order.js — Partial order (`leq`), equivalence (`equals`),
// closure capture ordering, and O(1) indexed OneOf/Disjunct membership checks.
//
// Pure functions; strictly iterative; zero catch clauses; zero cycles.

'use strict';

const {
  V,
  labelsLeq,
  sanitizedForLeq,
  valueExcludesKey,
  formulaHasSym,
  SEMANTIC_FACETS,
  productFacetsLeq,
} = require('./product.js');
const {
  BOTTOM_VALUE,
  _pairGet,
  _pairSet,
  captureEnvIdsLeq,
  forInKeyListEqual,
  variantKey,
  cmpVariantKeys,
  inferTypeName,
  canonKey,
} = require('./value-core.js');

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
  if (!idx) {
    idx = { d, byKey: null, byObjId: null, byFnId: null, broad: null };
    _disjunctIdxCache.set(d, idx);
  }
  return idx;
}

function _getDisjunctByKey(d) {
  const idx = _getDisjunctIndex(d);
  if (idx.byKey === null) {
    const byKey = new Map();
    const broad = [];
    const vs = d.variants;
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v) continue;
      byKey.set(variantKey(v), v);
      if (v.kind === V.ONE_OF || v.kind === V.INTERVAL || v.kind === V.OPAQUE || v.kind === V.TOP) {
        broad.push(v);
      }
    }
    idx.byKey = byKey;
    idx.broad = broad;
  }
  return idx;
}

function _getDisjunctByObjId(d) {
  const idx = _getDisjunctIndex(d);
  if (idx.byObjId === null) {
    const byObjId = new Map();
    const vs = d.variants;
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v.kind !== V.OBJECT) continue;
      const prev = byObjId.get(v.objId);
      if (prev === undefined) byObjId.set(v.objId, v);
      else if (Array.isArray(prev)) prev.push(v);
      else byObjId.set(v.objId, [prev, v]);
    }
    idx.byObjId = byObjId;
  }
  return idx.byObjId;
}

function _getDisjunctByFnId(d) {
  const idx = _getDisjunctIndex(d);
  if (idx.byFnId === null) {
    const byFnId = new Map();
    const vs = d.variants;
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (v && v.kind === V.CLOSURE) byFnId.set(v.functionId, v);
    }
    idx.byFnId = byFnId;
  }
  return idx.byFnId;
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
  const vs = v.values;
  const len = vs.length;
  if (len === 0) return false;
  if (v.typeName === 'string' && typeof vs[0] === 'string') {
    if (typeof rawVal !== 'string') return false;
    if (len <= 8) {
      for (let i = 0; i < len; i++) if (vs[i] === rawVal) return true;
      return false;
    }
    let lo = 0;
    let hi = len - 1;
    while (lo <= hi) {
      const mid = (lo + hi) >>> 1;
      const mv = vs[mid];
      if (mv === rawVal) return true;
      if (mv < rawVal) lo = mid + 1;
      else hi = mid - 1;
    }
    return false;
  }
  if (len <= 8 && (typeof rawVal !== 'object' || rawVal === null)) {
    for (let i = 0; i < len; i++) {
      if (Object.is(vs[i], rawVal)) return true;
    }
    return false;
  }
  const entry = _getOneOfLookup(v);
  if (entry.allStrings) return typeof rawVal === 'string' && entry.set.has(rawVal);
  return entry.set.has(canonKey(rawVal));
}

let _lastExactDb = null;
let _lastExactByA = null;
let _lastIgnoreDb = null;
let _lastIgnoreByA = null;

function _leqCacheMap(db, ignoreAssumptions) {
  const dbKey = db || _DEFAULT_LEQ_DB;
  if (ignoreAssumptions) {
    if (dbKey === _lastIgnoreDb) return _lastIgnoreByA;
    let byA = _leqCacheIgnore.get(dbKey);
    if (!byA) { byA = new WeakMap(); _leqCacheIgnore.set(dbKey, byA); }
    _lastIgnoreDb = dbKey;
    _lastIgnoreByA = byA;
    return byA;
  }
  if (dbKey === _lastExactDb) return _lastExactByA;
  let byA = _leqCacheExact.get(dbKey);
  if (!byA) { byA = new WeakMap(); _leqCacheExact.set(dbKey, byA); }
  _lastExactDb = dbKey;
  _lastExactByA = byA;
  return byA;
}

function _shouldCacheDisjunctLeq(a, b) {
  const avs = a.variants;
  if (avs.length >= 4 || b.variants.length >= 4) return true;
  for (let i = 0; i < avs.length; i++) {
    if (avs[i] && avs[i].kind === V.CLOSURE) return true;
  }
  return false;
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

function numFacetsLeq(a, b) {
  if (!b.inBoundsOf && !b.inBoundsNextOf && !b.execMatchPrefix &&
      !b.ownKeyOf && !b.forInOf && !b.keyFresh) {
    return true;
  }
  return (!b.inBoundsOf || SEMANTIC_FACETS.inBoundsOf.leq(a, b)) &&
    (!b.inBoundsNextOf || SEMANTIC_FACETS.inBoundsNextOf.leq(a, b)) &&
    (!b.execMatchPrefix || SEMANTIC_FACETS.execMatchPrefix.leq(a, b)) &&
    (!b.ownKeyOf || SEMANTIC_FACETS.ownKeyOf.leq(a, b)) &&
    (!b.forInOf || SEMANTIC_FACETS.forInOf.leq(a, b)) &&
    (!b.keyFresh || SEMANTIC_FACETS.keyFresh.leq(a, b));
}

function formulaCompatibleForLeq(sub, sup) {
  return !sup.formula || !!(sub && sub.formula && sub.formula.expr === sup.formula.expr);
}

function isUntypedSubsumingOpaque(v, sub) {
  return !!(
    v && v.kind === V.OPAQUE &&
    !v.typeName && (!v.typeNames || v.typeNames.size === 0) &&
    !v.entityId && !v.domCell && !v.globalName && !v.innerType && !v.strPattern &&
    formulaCompatibleForLeq(sub, v) && !v.resolutionValue && !v.rejectionValue &&
    !v.boundCall && !v.singletonKeyId && !v.keyDerive && !v.valId && !v.freshExpando && !v.freshRandom &&
    !v.objectOrNull && v.domExactLen == null && !v.validDateNow
  );
}

function isPrimSubsumingOpaque(v, primType, allowStrPattern, sub) {
  return !!(
    v && v.kind === V.OPAQUE &&
    (v.typeName === primType || (v.typeNames && v.typeNames.has(primType)) || isUntypedSubsumingOpaque(v, sub)) &&
    !v.entityId && !v.domCell && !v.globalName && !v.innerType &&
    (allowStrPattern || !v.strPattern) &&
    formulaCompatibleForLeq(sub, v) && !v.resolutionValue && !v.rejectionValue &&
    !v.boundCall && !v.singletonKeyId && !v.keyDerive && !v.valId && !v.freshExpando && !v.freshRandom &&
    v.domExactLen == null && !v.validDateNow
  );
}

function primOpaqueTypeOfVal(x) {
  if (x === null) return 'null';
  if (x === undefined) return 'undefined';
  const tx = typeof x;
  if (tx === 'string') return 'String';
  if (tx === 'number') return 'Number';
  if (tx === 'boolean') return 'Boolean';
  if (tx === 'bigint') return 'BigInt';
  if (tx === 'symbol') return 'Symbol';
  return null;
}

function leq(a, b, db, _memo, ignoreAssumptions) {
  if (a === b) return true;
  if (!a || a.kind === V.BOTTOM) return true;
  if (!b || b.kind === V.BOTTOM) return a.kind === V.BOTTOM;
  if (a.labels !== b.labels && !labelsLeq(a, b)) return false;
  if (b.kind === V.TOP) return sanitizedForLeq(a, b, db);
  if (a.kind === V.TOP) return false;

  if (a.kind === V.DISJUNCT) {
    if (a.labels && a.labels.size > 0 && b.sanitizedFor && b.sanitizedFor.size > 0 && !sanitizedForLeq(a, b, db)) {
      return false;
    }
    const cacheDisj = b.kind === V.DISJUNCT && _shouldCacheDisjunctLeq(a, b);
    if (cacheDisj) {
      const cached = _leqCacheGet(db, ignoreAssumptions, a, b);
      if (cached !== undefined) return cached;
    }
    if (_memo) {
      const hit = _pairGet(_memo, a, b);
      if (hit !== undefined) return hit;
    }
    const avs = a.variants;
    let memo = _memo || null;
    if (b.kind === V.DISJUNCT && a.provenance !== undefined && b.provenance !== undefined) {
      const bvs = b.variants;
      const al = avs.length;
      const bl = bvs.length;
      let ia = 0;
      let ib = 0;
      for (; ia < al; ia++) {
        const av = avs[ia];
        if (!av || av.kind === V.BOTTOM) continue;
        if (ib < bl && bvs[ib] === av) {
          ib++;
          continue;
        }
        let cmp = 1;
        while (ib < bl) {
          if (bvs[ib] === av) { cmp = 0; break; }
          cmp = cmpVariantKeys(bvs[ib], av);
          if (cmp < 0) {
            ib++;
          } else {
            break;
          }
        }
        if (ib < bl && bvs[ib] === av) {
          ib++;
          continue;
        }
        if (ib < bl && cmp === 0) {
          if (!memo && av.kind === V.CLOSURE && al >= 4) memo = new Map();
          if (leq(av, bvs[ib], db, memo, ignoreAssumptions)) {
            ib++;
            continue;
          }
          if (av.kind === V.OBJECT || av.kind === V.CLOSURE ||
              av.kind === V.BOUND_METHOD || av.kind === V.STR_PATTERN) {
            if (memo) _pairSet(memo, a, b, false);
            if (cacheDisj && (!memo || !memo._hitCycle || !_memo)) {
              _leqCacheSet(db, ignoreAssumptions, a, b, false);
            }
            return false;
          }
        }
        if (av.kind === V.OBJECT || av.kind === V.CLOSURE ||
            av.kind === V.BOUND_METHOD || av.kind === V.STR_PATTERN) {
          if (memo) _pairSet(memo, a, b, false);
          if (cacheDisj && (!memo || !memo._hitCycle || !_memo)) {
            _leqCacheSet(db, ignoreAssumptions, a, b, false);
          }
          return false;
        }
        if (!memo && al >= 4) memo = new Map();
        if (!leq(av, b, db, memo, ignoreAssumptions)) {
          if (memo) _pairSet(memo, a, b, false);
          if (cacheDisj && (!memo || !memo._hitCycle || !_memo)) {
            _leqCacheSet(db, ignoreAssumptions, a, b, false);
          }
          return false;
        }
      }
      if (memo) _pairSet(memo, a, b, true);
      if (cacheDisj && (!memo || !memo._hitCycle || !_memo)) {
        _leqCacheSet(db, ignoreAssumptions, a, b, true);
      }
      return true;
    }
    if (!memo && b.kind === V.DISJUNCT && avs.length >= 4) memo = new Map();
    for (let i = 0; i < avs.length; i++) {
      if (!leq(avs[i], b, db, memo, ignoreAssumptions)) {
        if (memo) _pairSet(memo, a, b, false);
        if (cacheDisj && (!memo || !memo._hitCycle || !_memo)) {
          _leqCacheSet(db, ignoreAssumptions, a, b, false);
        }
        return false;
      }
    }
    if (memo) _pairSet(memo, a, b, true);
    if (cacheDisj && (!memo || !memo._hitCycle || !_memo)) {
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
    if (bvs.length >= 8) {
      if (b.provenance !== undefined &&
          (a.kind === V.OBJECT || a.kind === V.CLOSURE || a.kind === V.BOUND_METHOD || a.kind === V.STR_PATTERN)) {
        let lo = 0;
        let hi = bvs.length - 1;
        let match = null;
        while (lo <= hi) {
          const mid = (lo + hi) >>> 1;
          const mv = bvs[mid];
          if (mv === a) { match = mv; break; }
          const c = cmpVariantKeys(mv, a);
          if (c === 0) { match = mv; break; }
          if (c < 0) lo = mid + 1;
          else hi = mid - 1;
        }
        const ok = match !== null && (match === a || leq(a, match, db, _memo, ignoreAssumptions));
        return _memo ? _pairSet(_memo, a, b, ok) : ok;
      }
      if (a.kind === V.OBJECT) {
        const cand = _getDisjunctByObjId(b).get(a.objId);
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
        const cand = _getDisjunctByFnId(b).get(a.functionId);
        const ok = cand !== undefined && leq(a, cand, db, _memo, ignoreAssumptions);
        return _memo ? _pairSet(_memo, a, b, ok) : ok;
      }
      const idx = _getDisjunctByKey(b);
      const exact = idx.byKey.get(variantKey(a));
      if (exact !== undefined && leq(a, exact, db, _memo, ignoreAssumptions)) {
        return _memo ? _pairSet(_memo, a, b, true) : true;
      }
      if (a.kind === V.BOUND_METHOD || a.kind === V.STR_PATTERN) {
        return _memo ? _pairSet(_memo, a, b, false) : false;
      }
      const broad = idx.broad;
      for (let i = 0; i < broad.length; i++) {
        if (broad[i] !== exact && leq(a, broad[i], db, _memo, ignoreAssumptions)) {
          return _memo ? _pairSet(_memo, a, b, true) : true;
        }
      }
      let multiOk = false;
      if (a.kind === V.ONE_OF && Array.isArray(a.values) && a.values.length > 0) {
        multiOk = true;
        for (let vi = 0; vi < a.values.length; vi++) {
          const x = a.values[vi];
          const elem = Object.assign({}, a, { kind: V.CONCRETE, value: x, typeName: inferTypeName(x) });
          delete elem.values;
          if (!leq(elem, b, db, _memo, ignoreAssumptions)) { multiOk = false; break; }
        }
      }
      return _memo ? _pairSet(_memo, a, b, multiOk) : multiOk;
    }
    for (let i = 0; i < bvs.length; i++) {
      if (bvs[i] === a) return _memo ? _pairSet(_memo, a, b, true) : true;
    }
    for (let i = 0; i < bvs.length; i++) {
      if (leq(a, bvs[i], db, _memo, ignoreAssumptions)) return _memo ? _pairSet(_memo, a, b, true) : true;
    }
    if (a.kind === V.OPAQUE && a.typeName === 'String' && (!a.typeNames || a.typeNames.size <= 1)) {
      for (let i = 0; i < bvs.length; i++) {
        const bo = bvs[i];
        if (!bo || bo.kind !== V.OPAQUE || !bo.sanitizedFor || bo.sanitizedFor.size === 0) continue;
        let missingKeys = null;
        let dropToks = null;
        let validSplit = true;
        for (const tok of bo.sanitizedFor) {
          if (valueExcludesKey(a, tok)) continue;
          let keyName = null;
          if (tok === '!__proto__' || tok === '!constructor' || tok === '!prototype') {
            keyName = tok.slice(1);
          } else if (typeof tok === 'string' && tok.startsWith('!str:')) {
            keyName = tok.slice(5);
          } else {
            validSplit = false;
            break;
          }
          if (!missingKeys) { missingKeys = []; dropToks = new Set(); }
          missingKeys.push(keyName);
          dropToks.add(tok);
        }
        if (!validSplit || !missingKeys) continue;
        const keptSan = new Set();
        for (const tok of bo.sanitizedFor) {
          if (!dropToks.has(tok)) keptSan.add(tok);
        }
        const boRelaxed = Object.assign({}, bo, { sanitizedFor: keptSan.size > 0 ? keptSan : null });
        if (!leq(a, boRelaxed, db, _memo, ignoreAssumptions)) continue;
        let allMissingCovered = true;
        for (let mi = 0; mi < missingKeys.length; mi++) {
          const mk = missingKeys[mi];
          let mkCovered = false;
          for (let j = 0; j < bvs.length; j++) {
            const bv = bvs[j];
            if (!bv) continue;
            if (bv.kind === V.CONCRETE && bv.value === mk) {
              const elem = Object.assign({}, a, {
                kind: V.CONCRETE,
                value: mk,
                typeName: 'string',
                formula: a.formula || (bv.formula && !formulaHasSym(bv.formula) ? bv.formula : null),
              });
              if (leq(elem, bv, db, _memo, ignoreAssumptions)) { mkCovered = true; break; }
            } else if (bv.kind === V.ONE_OF && _oneOfHasValue(bv, mk)) {
              const elem = Object.assign({}, a, {
                kind: V.CONCRETE,
                value: mk,
                typeName: 'string',
                formula: a.formula || (bv.formula && !formulaHasSym(bv.formula) ? bv.formula : null),
              });
              if (leq(elem, bv, db, _memo, ignoreAssumptions)) { mkCovered = true; break; }
            }
          }
          if (!mkCovered) { allMissingCovered = false; break; }
        }
        if (allMissingCovered) return _memo ? _pairSet(_memo, a, b, true) : true;
      }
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

  if (a.kind === V.CONCRETE && b.kind === V.CONCRETE) {
    const av = a.value;
    const bv = b.value;
    if (typeof av !== 'object' || av === null) {
      if (typeof bv !== 'object' || bv === null) return Object.is(av, bv) && sanitizedForLeq(a, b, db) && numFacetsLeq(a, b);
      return false;
    }
    return canonKey(av) === canonKey(bv) && sanitizedForLeq(a, b, db) && numFacetsLeq(a, b);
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
    return matched && sanitizedForLeq(a, b, db) && numFacetsLeq(a, b);
  }
  if (a.kind === V.ONE_OF && b.kind === V.ONE_OF) {
    const cacheOneOf = a.values.length >= 4 && b.values.length >= 4;
    if (cacheOneOf) {
      const cached = _leqCacheGet(db, ignoreAssumptions, a, b);
      if (cached !== undefined) return cached;
    }
    let ok = true;
    if (a.values !== b.values) {
      const avs = a.values;
      const bvs = b.values;
      if (avs.length > bvs.length) {
        ok = false;
      } else if (a.typeName === 'string' && b.typeName === 'string' &&
          (avs.length === 0 || typeof avs[0] === 'string') &&
          (bvs.length === 0 || typeof bvs[0] === 'string')) {
        let ia = 0;
        let ib = 0;
        const al = avs.length;
        const bl = bvs.length;
        while (ia < al && ib < bl) {
          const sa = avs[ia];
          const sb = bvs[ib];
          if (sa === sb) { ia++; ib++; }
          else if (sb < sa) { ib++; }
          else { ok = false; break; }
        }
        if (ia < al) ok = false;
      } else if (bvs.length <= 8) {
        for (let i = 0; i < avs.length; i++) {
          if (!_oneOfHasValue(b, avs[i])) { ok = false; break; }
        }
      } else {
        const bLookup = _getOneOfLookup(b);
        if (bLookup.allStrings && a.typeName === 'string') {
          const bset = bLookup.set;
          for (let i = 0; i < avs.length; i++) {
            if (!bset.has(avs[i])) { ok = false; break; }
          }
        } else {
          for (let i = 0; i < avs.length; i++) {
            if (!_oneOfHasValue(b, avs[i])) { ok = false; break; }
          }
        }
      }
    }
    if (ok) ok = sanitizedForLeq(a, b, db) && numFacetsLeq(a, b);
    if (cacheOneOf) _leqCacheSet(db, ignoreAssumptions, a, b, ok);
    return ok;
  }
  if (a.kind === V.INTERVAL && b.kind === V.INTERVAL) {
    if (b.isInt !== false && a.isInt === false) return false;
    return a.lo >= b.lo && a.hi <= b.hi && sanitizedForLeq(a, b, db) && numFacetsLeq(a, b);
  }
  if (a.kind === V.CONCRETE && typeof a.value === 'number' && !Number.isNaN(a.value) && b.kind === V.INTERVAL) {
    if (b.isInt !== false && !Number.isInteger(a.value)) return false;
    return a.value >= b.lo && a.value <= b.hi && sanitizedForLeq(a, b, db) && numFacetsLeq(a, b);
  }
  if (a.kind === V.ONE_OF && b.kind === V.INTERVAL) {
    if (!(a.values.length > 0 && a.values.every(v =>
      typeof v === 'number' && !Number.isNaN(v) &&
      (b.isInt === false || Number.isInteger(v)) &&
      v >= b.lo && v <= b.hi
    ))) return false;
    return sanitizedForLeq(a, b, db) && numFacetsLeq(a, b);
  }
  if (a.kind === V.STR_PATTERN && b.kind === V.STR_PATTERN) {
    return JSON.stringify(a.pattern) === JSON.stringify(b.pattern) && sanitizedForLeq(a, b, db) && numFacetsLeq(a, b);
  }
  if (a.kind === V.CLOSURE && b.kind === V.CLOSURE) {
    if (a.functionId !== b.functionId) return false;
    if (!sanitizedForLeq(a, b, db)) return false;
    if (a.captures === b.captures || !a.captures || a.captures.length === 0) return true;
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
  if (a.kind === V.KEY_LIST) {
    if (b.kind === V.KEY_LIST) {
      if (!forInKeyListEqual(a.keys, b.keys)) return false;
      const adt = a.dynTailKeys;
      const bdt = b.dynTailKeys;
      if ((adt ? adt.length : 0) !== (bdt ? bdt.length : 0)) return false;
      if (adt && bdt) {
        const leqDt = _memo
          ? (x, y) => leq(x, y, db, _memo, ignoreAssumptions)
          : (ignoreAssumptions ? _leqIgnoreAsm : leq);
        for (let di = 0; di < adt.length; di++) {
          if (!leqDt(adt[di], bdt[di], db)) return false;
        }
      }
      return sanitizedForLeq(a, b, db);
    }
    if (b.kind === V.OPAQUE && (!b.typeName || b.typeName === 'Array') &&
        !b.entityId && !b.domCell && !b.globalName &&
        !b.jsonDecoded && !b.jsonDepth && !b.notArray && !b.noStringProto &&
        !b.freshRandom && !b.freshExpando && !b.keyDerive && !b.staticDataUrl &&
        b.domExactLen == null && !b.validDateNow &&
        (!b.innerType || b.innerType === 'String')) return sanitizedForLeq(a, b, db);
    return false;
  }
  const leqChild = _memo
    ? (x, y, d) => leq(x, y, d, _memo, ignoreAssumptions)
    : (ignoreAssumptions ? _leqIgnoreAsm : leq);
  if (a.kind === V.OBJECT && b.kind === V.OBJECT) {
    if (a.objId !== b.objId) return false;
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.BOUND_METHOD && b.kind === V.BOUND_METHOD) {
    if (a.ownerType !== b.ownerType || a.namespaceName !== b.namespaceName || a.methodName !== b.methodName) {
      return false;
    }
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (b.kind !== V.OPAQUE) return false;
  if (a.kind === V.OPAQUE) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.CONCRETE && (a.value === null || a.value === undefined) &&
      !(a.value === null && b.notNull) &&
      (isUntypedSubsumingOpaque(b, a) ||
       isPrimSubsumingOpaque(b, a.value === null ? 'null' : 'undefined', false, a))) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.ONE_OF && !a.typeName && Array.isArray(a.values) && a.values.length > 0 &&
      !(b.notNull && a.values.includes(null)) &&
      (isUntypedSubsumingOpaque(b, a)
        ? a.values.every(x => primOpaqueTypeOfVal(x) !== null)
        : a.values.every(x => {
            const pt = primOpaqueTypeOfVal(x);
            return pt !== null && isPrimSubsumingOpaque(b, pt, false, a);
          }))) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.CONCRETE && typeof a.value === 'bigint' &&
      (b.typeName === 'BigInt' || isPrimSubsumingOpaque(b, 'BigInt', false, a))) {
    return sanitizedForLeq(a, b, db) && productFacetsLeq(a, b, db, leqChild, ignoreAssumptions, true);
  }
  if (a.kind === V.ONE_OF && a.typeName === 'bigint' &&
      (b.typeName === 'BigInt' || isPrimSubsumingOpaque(b, 'BigInt', false, a))) {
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
  return false;
}

function _leqIgnoreAsm(x, y, d) {
  return leq(x, y, d, null, true);
}

function equals(a, b) {
  if (a === b) return true;
  if (!a || a.kind === V.BOTTOM) return !b || b.kind === V.BOTTOM;
  if (!b || b.kind === V.BOTTOM) return false;
  const ak = a.kind;
  const bk = b.kind;
  if (ak !== bk && ak !== V.DISJUNCT && bk !== V.DISJUNCT) return false;
  if (a.labels !== b.labels &&
      ((a.labels ? a.labels.size : 0) !== (b.labels ? b.labels.size : 0))) {
    return false;
  }
  if (ak === V.CONCRETE && bk === V.CONCRETE) {
    const av = a.value;
    const bv = b.value;
    if (typeof av !== 'object' || av === null) {
      if (typeof bv === 'object' && bv !== null) return false;
      if (!Object.is(av, bv)) return false;
    } else if (typeof bv !== 'object' || bv === null || canonKey(av) !== canonKey(bv)) {
      return false;
    }
    if (a.labels === b.labels && !a.sanitizedFor && !b.sanitizedFor &&
        !a.inBoundsOf && !b.inBoundsOf && !a.inBoundsNextOf && !b.inBoundsNextOf &&
        !a.execMatchPrefix && !b.execMatchPrefix && !a.ownKeyOf && !b.ownKeyOf &&
        !a.forInOf && !b.forInOf && !a.keyFresh && !b.keyFresh) {
      return true;
    }
  } else if (ak === V.OBJECT && bk === V.OBJECT) {
    if (a.objId !== b.objId) return false;
    if (a.labels === b.labels && !a.sanitizedFor && !b.sanitizedFor &&
        a.typeName === b.typeName && !a.typeNames && !b.typeNames &&
        a.implicitProtoKey === b.implicitProtoKey && a.valId === b.valId) {
      return true;
    }
  } else if (ak === V.ONE_OF && bk === V.ONE_OF) {
    if (a.values.length !== b.values.length) return false;
    if (a.values === b.values && a.labels === b.labels && a.sanitizedFor === b.sanitizedFor &&
        !a.inBoundsOf && !b.inBoundsOf && !a.inBoundsNextOf && !b.inBoundsNextOf &&
        !a.execMatchPrefix && !b.execMatchPrefix && !a.ownKeyOf && !b.ownKeyOf &&
        !a.forInOf && !b.forInOf && !a.keyFresh && !b.keyFresh) {
      return true;
    }
  } else if (ak === V.OPAQUE && bk === V.OPAQUE) {
    if ((!a.typeNames && !b.typeNames && a.typeName !== b.typeName) ||
        (a.valId || null) !== (b.valId || null) ||
        (a.domCell || null) !== (b.domCell || null) ||
        (a.entityId || null) !== (b.entityId || null) ||
        (a.globalName || null) !== (b.globalName || null) ||
        !!a.strPattern !== !!b.strPattern ||
        !!a.boundCall !== !!b.boundCall ||
        !!a._promiseBox !== !!b._promiseBox) {
      return false;
    }
  } else if (ak === V.CLOSURE && bk === V.CLOSURE) {
    if (a.functionId !== b.functionId) return false;
    if (a.labels === b.labels && !a.sanitizedFor && !b.sanitizedFor &&
        (a.captures === b.captures ||
          ((!a.captures || a.captures.length === 0) && (!b.captures || b.captures.length === 0)))) {
      return true;
    }
  } else if (ak === V.INTERVAL && bk === V.INTERVAL) {
    if (a.lo !== b.lo || a.hi !== b.hi || (a.isInt === false) !== (b.isInt === false)) return false;
    if (a.labels === b.labels && !a.sanitizedFor && !b.sanitizedFor &&
        !a.inBoundsOf && !b.inBoundsOf && !a.inBoundsNextOf && !b.inBoundsNextOf &&
        !a.execMatchPrefix && !b.execMatchPrefix && !a.ownKeyOf && !b.ownKeyOf &&
        !a.forInOf && !b.forInOf && !a.keyFresh && !b.keyFresh) {
      return true;
    }
  } else if (ak === V.BOUND_METHOD && bk === V.BOUND_METHOD) {
    if (a.ownerType !== b.ownerType || a.namespaceName !== b.namespaceName || a.methodName !== b.methodName) {
      return false;
    }
    if (a.labels === b.labels && !a.sanitizedFor && !b.sanitizedFor &&
        a.assumptionIds === b.assumptionIds) {
      return true;
    }
  } else if (ak === V.DISJUNCT && bk === V.DISJUNCT) {
    const avs = a.variants;
    const bvs = b.variants;
    if (avs && bvs && avs.length === bvs.length &&
        a.labels === b.labels && a.sanitizedFor === b.sanitizedFor) {
      let allSame = true;
      for (let i = 0; i < avs.length; i++) {
        if (avs[i] !== bvs[i]) { allSame = false; break; }
      }
      if (allSame) return true;
    }
  }
  return leq(a, b) && leq(b, a);
}

module.exports = {
  _getDisjunctIndex: _getDisjunctByKey,
  _oneOfHasValue,
  leq,
  equals,
};

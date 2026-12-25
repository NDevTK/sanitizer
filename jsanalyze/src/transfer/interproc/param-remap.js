// transfer/interproc/param-remap.js — canonical key-owner token remapping
// and parameter valId minting / collection / remapping for call summaries.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');

function valHasKeyOwnerTokens(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if ((v.ownKeyOf && v.ownKeyOf.size > 0) || (v.forInOf && v.forInOf.size > 0) ||
      (v.inBoundsOf && v.inBoundsOf.size > 0)) return true;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    for (let i = 0; i < v.variants.length; i++) {
      const u = v.variants[i];
      if (u && ((u.ownKeyOf && u.ownKeyOf.size > 0) || (u.forInOf && u.forInOf.size > 0) ||
                (u.inBoundsOf && u.inBoundsOf.size > 0))) return true;
    }
  }
  return false;
}

function remapOwnerSet(set, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!set || set.size === 0) return set;
  let changed = false;
  let out = null;
  const addTok = (t) => {
    if (!t) return;
    if (!out) out = new Set();
    out.add(t);
  };
  for (const rawTok of set) {
    let tok = rawTok;
    let seSuffix = '';
    if (shrinkEpochOpt && typeof rawTok === 'string') {
      const seIdx = rawTok.indexOf('@se:');
      if (seIdx !== -1) {
        const tag = rawTok.slice(seIdx + 4);
        tok = rawTok.slice(0, seIdx);
        if (shrinkEpochOpt.toTag != null) {
          if (Number(tag) !== shrinkEpochOpt.fromEpoch) {
            changed = true;
            continue;
          }
          seSuffix = '@se:' + shrinkEpochOpt.toTag;
          changed = true;
          if (hitOut) hitOut.mapped = true;
        } else if (shrinkEpochOpt.fromTag != null) {
          if (tag !== shrinkEpochOpt.fromTag) {
            changed = true;
            continue;
          }
          seSuffix = '@se:' + shrinkEpochOpt.toEpoch;
          changed = true;
          if (hitOut) hitOut.mapped = true;
        } else if (shrinkEpochOpt.keepEpoch != null) {
          if (Number(tag) !== shrinkEpochOpt.keepEpoch) {
            changed = true;
            continue;
          }
          seSuffix = rawTok.slice(seIdx);
        }
      }
    }
    if (tokenMap && tokenMap.has(tok)) {
      changed = true;
      const rep = tokenMap.get(tok);
      if (Array.isArray(rep)) {
        for (let i = 0; i < rep.length; i++) addTok(rep[i] ? rep[i] + seSuffix : '');
        if (rep.length > 0 && hitOut) hitOut.mapped = true;
      } else if (typeof rep === 'string' && rep.length > 0) {
        addTok(rep + seSuffix);
        if (hitOut) hitOut.mapped = true;
      }
    } else if (stripPrefix && tok.startsWith(stripPrefix)) {
      changed = true;
    } else {
      addTok(tok + seSuffix);
    }
  }
  if (!changed) return set;
  return (out && out.size > 0) ? D.freezeSet(out) : null;
}

function remapSingleValKeyOwners(v, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  const hasOwnS = !!(v.ownKeyOf && v.ownKeyOf.size > 0);
  const hasForInS = !!(v.forInOf && v.forInOf.size > 0);
  const hasInBS = !!(v.inBoundsOf && v.inBoundsOf.size > 0);
  if (!hasOwnS && !hasForInS && !hasInBS) return v;
  const nOwn = hasOwnS ? remapOwnerSet(v.ownKeyOf, tokenMap, stripPrefix, hitOut, null) : v.ownKeyOf;
  const nForIn = hasForInS ? remapOwnerSet(v.forInOf, tokenMap, stripPrefix, hitOut, null) : v.forInOf;
  const ibStrip = stripPrefix ? ('s' + stripPrefix) : null;
  const nInB = hasInBS ? remapOwnerSet(v.inBoundsOf, tokenMap, ibStrip, hitOut, shrinkEpochOpt) : v.inBoundsOf;
  if (nOwn === v.ownKeyOf && nForIn === v.forInOf && nInB === v.inBoundsOf) return v;
  const copy = Object.assign({}, v);
  if (nOwn) copy.ownKeyOf = nOwn;
  else delete copy.ownKeyOf;
  if (nForIn) copy.forInOf = nForIn;
  else delete copy.forInOf;
  if (nInB) copy.inBoundsOf = nInB;
  else delete copy.inBoundsOf;
  return Object.freeze(copy);
}

// Pure referentially-transparent memoization for frozen values/cells known to
// carry zero `ownKeyOf` / `forInOf` / `inBoundsOf` tags. Because cells and
// Disjuncts are `Object.freeze()`d and never mutated in place, absence of all
// three tags is an immutable property independent of `tokenMap`/`stripPrefix`.
const _noKeyOwnerDisjuncts = new WeakSet();
const _noKeyOwnerCells = new WeakSet();

function singleValHasKeyOwners(v) {
  return !!(v && v.kind !== D.V.BOTTOM &&
    ((v.ownKeyOf && v.ownKeyOf.size > 0) ||
     (v.forInOf && v.forInOf.size > 0) ||
     (v.inBoundsOf && v.inBoundsOf.size > 0)));
}

function remapValKeyOwners(v, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    if (_noKeyOwnerDisjuncts.has(v)) return v;
    let changed = false;
    let sawOwner = false;
    let next = null;
    for (let i = 0; i < v.variants.length; i++) {
      const vi = v.variants[i];
      if (!singleValHasKeyOwners(vi)) continue;
      sawOwner = true;
      const nv = remapSingleValKeyOwners(vi, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== vi) {
        if (!changed) {
          changed = true;
          next = v.variants.slice();
        }
        next[i] = nv;
      }
    }
    if (!sawOwner && Object.isFrozen(v)) _noKeyOwnerDisjuncts.add(v);
    return changed ? D.disjunct(next, v.provenance) : v;
  }
  return remapSingleValKeyOwners(v, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
}

function valHasAnyKeyOwner(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    if (_noKeyOwnerDisjuncts.has(v)) return false;
    for (let i = 0; i < v.variants.length; i++) {
      if (singleValHasKeyOwners(v.variants[i])) return true;
    }
    if (Object.isFrozen(v)) _noKeyOwnerDisjuncts.add(v);
    return false;
  }
  return singleValHasKeyOwners(v);
}

function remapCellKeyOwners(cell, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!cell || _noKeyOwnerCells.has(cell)) return cell;
  let newFields = null;
  let sawOwner = false;
  if (cell.fields) {
    for (const k in cell.fields) {
      const fv = cell.fields[k];
      if (!valHasAnyKeyOwner(fv)) continue;
      sawOwner = true;
      const nv = remapValKeyOwners(fv, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== fv) {
        if (!newFields) newFields = Object.assign(Object.create(null), cell.fields);
        newFields[k] = nv;
      }
    }
  }
  let newMeta = null;
  if (cell.meta) {
    for (const mk in cell.meta) {
      if (!Object.prototype.hasOwnProperty.call(cell.meta, mk)) continue;
      const mv = cell.meta[mk];
      if (!valHasAnyKeyOwner(mv)) continue;
      sawOwner = true;
      const nv = remapValKeyOwners(mv, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== mv) {
        if (!newMeta) newMeta = Object.assign(Object.create(null), cell.meta);
        newMeta[mk] = nv;
      }
    }
  }
  if (!sawOwner && Object.isFrozen(cell)) _noKeyOwnerCells.add(cell);
  if (!newFields && !newMeta) return cell;
  const copy = Object.assign({}, cell);
  if (newFields) copy.fields = Object.freeze(newFields);
  if (newMeta) copy.meta = Object.freeze(newMeta);
  return Object.freeze(copy);
}

function remapFieldDeltaKeyOwners(delta, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!delta || !Array.isArray(delta.entries) || delta.entries.length === 0) return delta;
  let newEntries = null;
  for (let i = 0; i < delta.entries.length; i++) {
    const e = delta.entries[i];
    if (!e || (!e.hasVal && !e.keyMeta)) continue;
    const nv = e.hasVal ? remapValKeyOwners(e.val, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) : e.val;
    const nk = e.keyMeta ? remapValKeyOwners(e.keyMeta, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) : e.keyMeta;
    if (nv !== e.val || nk !== e.keyMeta) {
      if (!newEntries) newEntries = delta.entries.slice();
      newEntries[i] = Object.freeze(Object.assign({}, e, { val: nv, keyMeta: nk }));
    }
  }
  if (!newEntries) return delta;
  return Object.freeze(Object.assign({}, delta, { entries: newEntries }));
}

function remapHeapDeltaKeyOwners(heap, deltaKeys, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!heap || !deltaKeys) return heap;
  let updates = null;
  for (const k of deltaKeys) {
    const c = D.overlayGetRaw(heap, k);
    if (!c) continue;
    const nc = remapCellKeyOwners(c, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
    if (nc !== c) {
      if (!updates) updates = new Map();
      updates.set(k, nc);
    }
  }
  return updates ? D.overlayMergeMap(heap, updates) : heap;
}

const VALID_NON_NAN_PRIM_EXCLUSIONS = new Set([
  'Number', 'number', 'String', 'string', 'Boolean', 'boolean',
  'Symbol', 'symbol', 'BigInt', 'bigint', 'undefined', 'null',
]);

function isNonPrimNonNaNOpaqueForValId(u) {
  if (!u || u.kind !== D.V.OPAQUE) return false;
  if (!u.typeName) {
    // Untyped opaque values (e.g. JSON.parse property reads prior to an
    // in-callee `typeof`/truthiness guard) may narrow to an object/function
    // inside the callee; `definiteNonNaNValId` enforces non-NaN at `===`/`==`.
    if (u.typeNames && u.typeNames.size > 0) {
      for (const tn of u.typeNames) {
        if (tn && !VALID_NON_NAN_PRIM_EXCLUSIONS.has(tn)) return true;
      }
      return false;
    }
    return true;
  }
  if (VALID_NON_NAN_PRIM_EXCLUSIONS.has(u.typeName)) return false;
  if (u.typeNames) {
    for (const tn of u.typeNames) {
      if (!tn || VALID_NON_NAN_PRIM_EXCLUSIONS.has(tn)) return false;
    }
  }
  return true;
}

function isNonNaNVariantForValId(u) {
  if (!u) return false;
  if (u.kind === D.V.OBJECT) return true;
  return isNonPrimNonNaNOpaqueForValId(u);
}

function shouldMintParamValId(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(v);
  if (vs.length === 0 || vs.length > 6) return false;
  let hasUntaggedTargetOpaque = false;
  for (let i = 0; i < vs.length; i++) {
    const u = vs[i];
    if (!u || u.kind === D.V.BOTTOM) continue;
    if (isNonPrimNonNaNOpaqueForValId(u) && !(typeof u.valId === 'string' && u.valId)) {
      hasUntaggedTargetOpaque = true;
      break;
    }
  }
  return hasUntaggedTargetOpaque;
}

function attachParamValId(v, vid) {
  if (!v || !vid || v.kind === D.V.BOTTOM) return v;
  const tagOne = (u) => {
    if (!u || !isNonNaNVariantForValId(u)) return u;
    if (typeof u.valId === 'string' && u.valId) return u;
    return Object.freeze(Object.assign({}, u, { valId: vid }));
  };
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    let changed = false;
    let next = null;
    for (let i = 0; i < v.variants.length; i++) {
      const nv = tagOne(v.variants[i]);
      if (nv !== v.variants[i]) {
        if (!changed) { changed = true; next = v.variants.slice(); }
        next[i] = nv;
      }
    }
    return changed ? D.disjunct(next, v.provenance) : v;
  }
  return tagOne(v);
}

const _valValIdsCache = new WeakMap();
const _cellValIdsCache = new WeakMap();
const _valIdTrieCache = new WeakMap();

function getValValIds(root) {
  if (!root || typeof root !== 'object' || root.kind === D.V.BOTTOM) return null;
  if (root.kind === D.V.OPAQUE || root.kind === D.V.OBJECT) {
    return (typeof root.valId === 'string' && root.valId) ? [root.valId] : null;
  }
  if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) return null;
  const cached = _valValIdsCache.get(root);
  if (cached !== undefined) return cached;
  let ids = null;
  let idSet = null;
  const addId = (id) => {
    if (!ids) { ids = [id]; return; }
    if (ids.length === 1) {
      if (ids[0] === id) return;
      ids.push(id);
      return;
    }
    if (!idSet) idSet = new Set(ids);
    if (!idSet.has(id)) { idSet.add(id); ids.push(id); }
  };
  const addFromSubVal = (v) => {
    if (!v || typeof v !== 'object' || v.kind === D.V.BOTTOM) return;
    if (v.kind === D.V.OPAQUE || v.kind === D.V.OBJECT) {
      if (typeof v.valId === 'string' && v.valId) addId(v.valId);
      return;
    }
    if (v.kind !== D.V.DISJUNCT && v.kind !== D.V.CLOSURE) return;
    const sub = getValValIds(v);
    if (sub) {
      for (let j = 0; j < sub.length; j++) addId(sub[j]);
    }
  };
  if (root.kind === D.V.DISJUNCT && Array.isArray(root.variants)) {
    for (let i = 0; i < root.variants.length; i++) {
      addFromSubVal(root.variants[i]);
    }
  } else if (root.kind === D.V.CLOSURE && Array.isArray(root.captures)) {
    for (let i = 0; i < root.captures.length; i++) {
      const c = root.captures[i];
      if (c && c.value) addFromSubVal(c.value);
    }
  }
  _valValIdsCache.set(root, ids);
  return ids;
}

function getCellValIds(cell) {
  if (!cell || typeof cell !== 'object') return null;
  const cached = _cellValIdsCache.get(cell);
  if (cached !== undefined) return cached;
  let ids = null;
  let idSet = null;
  const addId = (id) => {
    if (!ids) { ids = [id]; return; }
    if (ids.length === 1) {
      if (ids[0] !== id) ids.push(id);
      return;
    }
    if (!idSet) idSet = new Set(ids);
    if (!idSet.has(id)) { idSet.add(id); ids.push(id); }
  };
  const addFromVal = (v) => {
    if (!v || typeof v !== 'object' || v.kind === D.V.BOTTOM) return;
    if (v.kind === D.V.OPAQUE || v.kind === D.V.OBJECT) {
      if (typeof v.valId === 'string' && v.valId) addId(v.valId);
      return;
    }
    if (v.kind !== D.V.DISJUNCT && v.kind !== D.V.CLOSURE) return;
    const sub = getValValIds(v);
    if (!sub) return;
    for (let j = 0; j < sub.length; j++) addId(sub[j]);
  };
  if (cell.fields) {
    for (const k in cell.fields) addFromVal(cell.fields[k]);
  }
  if (cell.meta) {
    for (const mk in cell.meta) {
      if (Object.prototype.hasOwnProperty.call(cell.meta, mk)) addFromVal(cell.meta[mk]);
    }
  }
  if (cell.symbols) {
    for (const sk in cell.symbols) addFromVal(cell.symbols[sk]);
  }
  if (cell.entries) {
    for (const ek in cell.entries) addFromVal(cell.entries[ek]);
  }
  if (cell.getters) {
    for (const gk in cell.getters) addFromVal(cell.getters[gk]);
  }
  if (cell.setters) {
    for (const sk in cell.setters) addFromVal(cell.setters[sk]);
  }
  if (cell.symbolGetters) {
    for (const gk in cell.symbolGetters) addFromVal(cell.symbolGetters[gk]);
  }
  if (cell.symbolSetters) {
    for (const sk in cell.symbolSetters) addFromVal(cell.symbolSetters[sk]);
  }
  _cellValIdsCache.set(cell, ids);
  return ids;
}

function cellHasValId(cell) {
  return getCellValIds(cell) !== null;
}

function findValIdDiffKeys(baseHeap, curHeap) {
  return D.overlayMatchingDiffKeys(baseHeap, curHeap, cellHasValId, _valIdTrieCache);
}

function valIdsNeedRemap(ids, vidMap, stripPrefix) {
  if (!ids) return false;
  for (let i = 0; i < ids.length; i++) {
    const id = ids[i];
    if (stripPrefix && id.startsWith(stripPrefix)) return true;
    if (vidMap && vidMap.has(id) && vidMap.get(id) !== id) return true;
  }
  return false;
}

function collectValIdsFromVal(root, vidToCanon, canonToVid) {
  if (!root || typeof root !== 'object' || root.kind === D.V.BOTTOM) return false;
  if (root.kind === D.V.OPAQUE || root.kind === D.V.OBJECT) {
    const id = root.valId;
    if (typeof id !== 'string' || !id) return false;
    if (!vidToCanon.has(id)) {
      const canon = '$v' + canonToVid.length;
      vidToCanon.set(id, canon);
      canonToVid.push(id);
    }
    return true;
  }
  if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) return false;
  const ids = getValValIds(root);
  if (!ids) return false;
  for (let i = 0; i < ids.length; i++) {
    const id = ids[i];
    if (!vidToCanon.has(id)) {
      const canon = '$v' + canonToVid.length;
      vidToCanon.set(id, canon);
      canonToVid.push(id);
    }
  }
  return true;
}

function collectValIdsFromCell(cell, vidToCanon, canonToVid) {
  const ids = getCellValIds(cell);
  if (!ids) return false;
  for (let i = 0; i < ids.length; i++) {
    const id = ids[i];
    if (!vidToCanon.has(id)) {
      const canon = '$v' + canonToVid.length;
      vidToCanon.set(id, canon);
      canonToVid.push(id);
    }
  }
  return true;
}

function remapSingleValId(u, vidMap, stripPrefix) {
  if (!u || typeof u !== 'object') return u;
  if (u.kind === D.V.OPAQUE || u.kind === D.V.OBJECT) {
    const curId = u.valId;
    if (typeof curId !== 'string' || !curId) return u;
    let nextId = curId;
    if (stripPrefix && curId.startsWith(stripPrefix)) {
      nextId = null;
    } else if (vidMap && vidMap.has(curId)) {
      nextId = vidMap.get(curId);
    }
    if (nextId === curId) return u;
    const copy = Object.assign({}, u);
    if (nextId) copy.valId = nextId;
    else delete copy.valId;
    return Object.freeze(copy);
  }
  if (u.kind === D.V.CLOSURE && Array.isArray(u.captures) && u.captures.length > 0) {
    if (!valIdsNeedRemap(getValValIds(u), vidMap, stripPrefix)) return u;
    let nextCaps = null;
    for (let i = 0; i < u.captures.length; i++) {
      const c = u.captures[i];
      if (!c || !c.value) continue;
      const nv = remapValIdInVal(c.value, vidMap, stripPrefix);
      if (nv !== c.value) {
        if (!nextCaps) nextCaps = u.captures.slice();
        nextCaps[i] = Object.freeze(Object.assign({}, c, { value: nv }));
      }
    }
    if (!nextCaps) return u;
    return Object.freeze(Object.assign({}, u, { captures: Object.freeze(nextCaps) }));
  }
  return u;
}

function remapValIdInVal(v, vidMap, stripPrefix) {
  if (!v || typeof v !== 'object' || v.kind === D.V.BOTTOM) return v;
  if (v.kind === D.V.OPAQUE || v.kind === D.V.OBJECT) {
    const curId = v.valId;
    if (typeof curId !== 'string' || !curId) return v;
    let nextId = curId;
    if (stripPrefix && curId.startsWith(stripPrefix)) {
      nextId = null;
    } else if (vidMap && vidMap.has(curId)) {
      nextId = vidMap.get(curId);
    }
    if (nextId === curId) return v;
    const copy = Object.assign({}, v);
    if (nextId) copy.valId = nextId;
    else delete copy.valId;
    return Object.freeze(copy);
  }
  if (v.kind !== D.V.DISJUNCT && v.kind !== D.V.CLOSURE) return v;
  if (!valIdsNeedRemap(getValValIds(v), vidMap, stripPrefix)) return v;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    let changed = false;
    let next = null;
    for (let i = 0; i < v.variants.length; i++) {
      const nv = remapSingleValId(v.variants[i], vidMap, stripPrefix);
      if (nv !== v.variants[i]) {
        if (!changed) { changed = true; next = v.variants.slice(); }
        next[i] = nv;
      }
    }
    return changed ? D.disjunct(next, v.provenance) : v;
  }
  return remapSingleValId(v, vidMap, stripPrefix);
}

function remapValIdInCell(cell, vidMap, stripPrefix) {
  if (!cell) return cell;
  if (!valIdsNeedRemap(getCellValIds(cell), vidMap, stripPrefix)) return cell;
  const remapMapObj = (obj) => {
    if (!obj) return null;
    let out = null;
    for (const k in obj) {
      if (!Object.prototype.hasOwnProperty.call(obj, k)) continue;
      const v = obj[k];
      const nv = remapValIdInVal(v, vidMap, stripPrefix);
      if (nv !== v) {
        if (!out) out = Object.assign(Object.create(null), obj);
        out[k] = nv;
      }
    }
    return out;
  };
  const newFields = remapMapObj(cell.fields);
  const newMeta = remapMapObj(cell.meta);
  const newSymbols = remapMapObj(cell.symbols);
  const newEntries = remapMapObj(cell.entries);
  const newGetters = remapMapObj(cell.getters);
  const newSetters = remapMapObj(cell.setters);
  const newSymGetters = remapMapObj(cell.symbolGetters);
  const newSymSetters = remapMapObj(cell.symbolSetters);
  if (!newFields && !newMeta && !newSymbols && !newEntries &&
      !newGetters && !newSetters && !newSymGetters && !newSymSetters) {
    return cell;
  }
  const copy = Object.assign({}, cell);
  if (newFields) copy.fields = Object.freeze(newFields);
  if (newMeta) copy.meta = Object.freeze(newMeta);
  if (newSymbols) copy.symbols = Object.freeze(newSymbols);
  if (newEntries) copy.entries = Object.freeze(newEntries);
  if (newGetters) copy.getters = Object.freeze(newGetters);
  if (newSetters) copy.setters = Object.freeze(newSetters);
  if (newSymGetters) copy.symbolGetters = Object.freeze(newSymGetters);
  if (newSymSetters) copy.symbolSetters = Object.freeze(newSymSetters);
  return Object.freeze(copy);
}

function remapValIdInFieldDelta(delta, vidMap, stripPrefix) {
  if (!delta || !Array.isArray(delta.entries)) return delta;
  let nextEntries = null;
  for (let i = 0; i < delta.entries.length; i++) {
    const e = delta.entries[i];
    if (!e || (!e.hasVal && !e.keyMeta)) continue;
    const nv = e.hasVal ? remapValIdInVal(e.val, vidMap, stripPrefix) : e.val;
    const nk = e.keyMeta ? remapValIdInVal(e.keyMeta, vidMap, stripPrefix) : e.keyMeta;
    if (nv !== e.val || nk !== e.keyMeta) {
      if (!nextEntries) nextEntries = delta.entries.slice();
      nextEntries[i] = Object.freeze(Object.assign({}, e, { val: nv, keyMeta: nk }));
    }
  }
  if (!nextEntries) return delta;
  return Object.freeze(Object.assign({}, delta, { entries: Object.freeze(nextEntries) }));
}

function remapValIdInHeapKeys(heap, keysIter, vidMap, stripPrefix) {
  if (!heap || !keysIter) return heap;
  let updates = null;
  for (const k of keysIter) {
    const c = D.overlayGetRaw(heap, k);
    if (!c) continue;
    const nc = remapValIdInCell(c, vidMap, stripPrefix);
    if (nc !== c) {
      if (!updates) updates = new Map();
      updates.set(k, nc);
    }
  }
  return updates ? D.overlayMergeMap(heap, updates) : heap;
}

module.exports = Object.freeze({
  valHasKeyOwnerTokens,
  remapValKeyOwners,
  remapCellKeyOwners,
  remapFieldDeltaKeyOwners,
  remapHeapDeltaKeyOwners,
  shouldMintParamValId,
  attachParamValId,
  findValIdDiffKeys,
  collectValIdsFromVal,
  collectValIdsFromCell,
  remapValIdInVal,
  remapValIdInCell,
  remapValIdInFieldDelta,
  remapValIdInHeapKeys,
});

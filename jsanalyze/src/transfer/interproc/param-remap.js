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
const _noKeyOwnerFields = new WeakSet();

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

function fieldsHaveNoKeyOwners(fields) {
  if (!fields) return true;
  if (_noKeyOwnerFields.has(fields)) return true;
  let cur = fields;
  let chain = null;
  for (let hops = 0; hops < 16; hops++) {
    const p = D.getCellFieldParent(cur);
    if (!p) return false;
    if (Object.prototype.hasOwnProperty.call(cur, p.key) && valHasAnyKeyOwner(cur[p.key])) {
      return false;
    }
    if (!chain) chain = [];
    chain.push(cur);
    if (_noKeyOwnerFields.has(p.prev)) {
      for (let i = 0; i < chain.length; i++) {
        if (Object.isFrozen(chain[i])) _noKeyOwnerFields.add(chain[i]);
      }
      return true;
    }
    cur = p.prev;
  }
  return false;
}

function remapCellKeyOwners(cell, tokenMap, stripPrefix, hitOut, shrinkEpochOpt) {
  if (!cell || _noKeyOwnerCells.has(cell)) return cell;
  let newFields = null;
  let sawOwner = false;
  if (cell.fields && !fieldsHaveNoKeyOwners(cell.fields)) {
    let fieldsSawOwner = false;
    for (const k in cell.fields) {
      const fv = cell.fields[k];
      if (!valHasAnyKeyOwner(fv)) continue;
      sawOwner = true;
      fieldsSawOwner = true;
      const nv = remapValKeyOwners(fv, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
      if (nv !== fv) {
        if (!newFields) newFields = Object.assign(Object.create(null), cell.fields);
        newFields[k] = nv;
      }
    }
    if (!fieldsSawOwner && Object.isFrozen(cell.fields)) {
      _noKeyOwnerFields.add(cell.fields);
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
  if (!delta) return delta;
  if (delta.isRecencyJoinDelta && delta.summaryCell) {
    const nc = remapCellKeyOwners(delta.summaryCell, tokenMap, stripPrefix, hitOut, shrinkEpochOpt);
    return nc === delta.summaryCell ? delta : Object.freeze(Object.assign({}, delta, { summaryCell: nc }));
  }
  if (!Array.isArray(delta.entries) || delta.entries.length === 0) return delta;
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
  if (u.domCell === 'dom:global:document' || u.domCell === 'dom:global:window') return false;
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

const VAL_ID_CELL_MAPS_NON_FIELDS = Object.freeze([
  'meta', 'symbols', 'entries', 'getters', 'setters', 'symbolGetters', 'symbolSetters',
]);
const _fieldsValIdsCache = new WeakMap();

function directValIdsOfField(v) {
  if (!v || typeof v !== 'object' || v.kind === D.V.BOTTOM) return null;
  if (v.kind === D.V.OPAQUE || v.kind === D.V.OBJECT) {
    return (typeof v.valId === 'string' && v.valId) ? [v.valId] : null;
  }
  if (v.kind === D.V.DISJUNCT || v.kind === D.V.CLOSURE) {
    return getValValIds(v);
  }
  return null;
}

function getFieldsValIdInfo(fields) {
  if (!fields) return null;
  const cached = _fieldsValIdsCache.get(fields);
  if (cached !== undefined) return cached;
  let cur = fields;
  let chain = null;
  let ancInfo = undefined;
  for (let hops = 0; hops < 16; hops++) {
    const p = D.getCellFieldParent(cur);
    if (!p) break;
    if (!chain) chain = [];
    chain.push({ map: cur, prev: p.prev, key: p.key });
    const hit = _fieldsValIdsCache.get(p.prev);
    if (hit !== undefined) {
      ancInfo = hit;
      break;
    }
    cur = p.prev;
  }
  if (ancInfo !== undefined && chain) {
    let acc = ancInfo;
    let valid = true;
    for (let i = chain.length - 1; i >= 0; i--) {
      const step = chain[i];
      if (acc && acc.keys.indexOf(step.key) !== -1) {
        valid = false;
        break;
      }
      const sub = Object.prototype.hasOwnProperty.call(step.map, step.key)
        ? directValIdsOfField(step.map[step.key])
        : null;
      if (sub) {
        if (!acc) {
          acc = { ids: sub.slice(), keys: [step.key] };
        } else {
          const nextIds = acc.ids.slice();
          let idSet = nextIds.length > 1 ? new Set(nextIds) : null;
          for (let j = 0; j < sub.length; j++) {
            const id = sub[j];
            if (nextIds.length === 1) {
              if (nextIds[0] !== id) nextIds.push(id);
            } else {
              if (!idSet) idSet = new Set(nextIds);
              if (!idSet.has(id)) { idSet.add(id); nextIds.push(id); }
            }
          }
          const nextKeys = acc.keys.slice();
          nextKeys.push(step.key);
          acc = { ids: nextIds, keys: nextKeys };
        }
      }
      if (Object.isFrozen(step.map)) _fieldsValIdsCache.set(step.map, acc);
    }
    if (valid) return acc;
  }
  let ids = null;
  let idSet = null;
  let keys = null;
  const addId = (id) => {
    if (!ids) { ids = [id]; return; }
    if (ids.length === 1) {
      if (ids[0] !== id) ids.push(id);
      return;
    }
    if (!idSet) idSet = new Set(ids);
    if (!idSet.has(id)) { idSet.add(id); ids.push(id); }
  };
  for (const k in fields) {
    const sub = directValIdsOfField(fields[k]);
    if (!sub) continue;
    for (let j = 0; j < sub.length; j++) addId(sub[j]);
    if (!keys) keys = [k];
    else keys.push(k);
  }
  const info = ids ? { ids, keys } : null;
  if (Object.isFrozen(fields)) _fieldsValIdsCache.set(fields, info);
  return info;
}

function getCellValIdInfo(cell) {
  if (!cell || typeof cell !== 'object') return null;
  const cached = _cellValIdsCache.get(cell);
  if (cached !== undefined) return cached;
  let ids = null;
  let idSet = null;
  let slots = null;
  const addId = (id) => {
    if (!ids) { ids = [id]; return; }
    if (ids.length === 1) {
      if (ids[0] !== id) ids.push(id);
      return;
    }
    if (!idSet) idSet = new Set(ids);
    if (!idSet.has(id)) { idSet.add(id); ids.push(id); }
  };
  if (cell.fields) {
    const fi = getFieldsValIdInfo(cell.fields);
    if (fi) {
      for (let j = 0; j < fi.ids.length; j++) addId(fi.ids[j]);
      slots = new Array(fi.keys.length * 2);
      for (let j = 0; j < fi.keys.length; j++) {
        slots[j * 2] = 'fields';
        slots[j * 2 + 1] = fi.keys[j];
      }
    }
  }
  const scanMap = (mapName, obj) => {
    if (!obj) return;
    for (const k in obj) {
      if (mapName === 'meta' && !Object.prototype.hasOwnProperty.call(obj, k)) continue;
      const v = obj[k];
      if (!v || typeof v !== 'object' || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.OPAQUE || v.kind === D.V.OBJECT) {
        if (typeof v.valId === 'string' && v.valId) {
          addId(v.valId);
          if (!slots) slots = [mapName, k];
          else slots.push(mapName, k);
        }
        continue;
      }
      if (v.kind !== D.V.DISJUNCT && v.kind !== D.V.CLOSURE) continue;
      const sub = getValValIds(v);
      if (!sub) continue;
      for (let j = 0; j < sub.length; j++) addId(sub[j]);
      if (!slots) slots = [mapName, k];
      else slots.push(mapName, k);
    }
  };
  for (let mi = 0; mi < VAL_ID_CELL_MAPS_NON_FIELDS.length; mi++) {
    const mn = VAL_ID_CELL_MAPS_NON_FIELDS[mi];
    if (cell[mn]) scanMap(mn, cell[mn]);
  }
  const info = ids ? { ids, slots } : null;
  _cellValIdsCache.set(cell, info);
  return info;
}

function getCellValIds(cell) {
  const info = getCellValIdInfo(cell);
  return info ? info.ids : null;
}

function cellHasValId(cell) {
  return getCellValIdInfo(cell) !== null;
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

function remapSingleValId(u, vidMap, stripPrefix, valMemo) {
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
    if (valMemo && valMemo.has(u)) return valMemo.get(u);
    if (!valIdsNeedRemap(getValValIds(u), vidMap, stripPrefix)) {
      if (valMemo) valMemo.set(u, u);
      return u;
    }
    const memo = valMemo || new Map();
    let nextCaps = null;
    for (let i = 0; i < u.captures.length; i++) {
      const c = u.captures[i];
      if (!c || !c.value) continue;
      const nv = remapValIdInVal(c.value, vidMap, stripPrefix, memo);
      if (nv !== c.value) {
        if (!nextCaps) nextCaps = u.captures.slice();
        nextCaps[i] = Object.freeze(Object.assign({}, c, { value: nv }));
      }
    }
    const res = nextCaps
      ? Object.freeze(Object.assign({}, u, { captures: Object.freeze(nextCaps) }))
      : u;
    memo.set(u, res);
    return res;
  }
  return u;
}

function remapValIdInVal(v, vidMap, stripPrefix, valMemo) {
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
  if (valMemo && valMemo.has(v)) return valMemo.get(v);
  if (!valIdsNeedRemap(getValValIds(v), vidMap, stripPrefix)) {
    if (valMemo) valMemo.set(v, v);
    return v;
  }
  const memo = valMemo || new Map();
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    let changed = false;
    let next = null;
    for (let i = 0; i < v.variants.length; i++) {
      const nv = remapSingleValId(v.variants[i], vidMap, stripPrefix, memo);
      if (nv !== v.variants[i]) {
        if (!changed) { changed = true; next = v.variants.slice(); }
        next[i] = nv;
      }
    }
    if (!changed) {
      memo.set(v, v);
      return v;
    }
    // `singleVariantKey` and disjunct subsumption are independent of `valId`
    // under a bijective `vidMap` (`!stripPrefix`), because every leaf keeps its
    // exact kind, variantKey, presence/absence of `valId`, labels, and metadata.
    let res;
    if (!stripPrefix) {
      res = Object.freeze(Object.assign({}, v, { variants: Object.freeze(next) }));
      const origIds = _valValIdsCache.get(v);
      if (origIds) {
        const mappedIds = new Array(origIds.length);
        for (let i = 0; i < origIds.length; i++) {
          const oid = origIds[i];
          mappedIds[i] = (vidMap && vidMap.has(oid)) ? vidMap.get(oid) : oid;
        }
        _valValIdsCache.set(res, mappedIds);
      }
    } else {
      res = D.disjunct(next, v.provenance);
    }
    memo.set(v, res);
    return res;
  }
  return remapSingleValId(v, vidMap, stripPrefix, memo);
}

function remapValIdInCell(cell, vidMap, stripPrefix, valMemo) {
  if (!cell) return cell;
  const info = getCellValIdInfo(cell);
  if (!info || !valIdsNeedRemap(info.ids, vidMap, stripPrefix)) return cell;
  const memo = valMemo || new Map();
  const slots = info.slots;
  let copyMaps = null;
  let nextIds = null;
  let nextIdSet = null;
  let nextSlots = null;
  const addNextId = (id) => {
    if (!nextIds) { nextIds = [id]; return; }
    if (nextIds.length === 1) {
      if (nextIds[0] !== id) nextIds.push(id);
      return;
    }
    if (!nextIdSet) nextIdSet = new Set(nextIds);
    if (!nextIdSet.has(id)) { nextIdSet.add(id); nextIds.push(id); }
  };
  for (let si = 0; si < slots.length; si += 2) {
    const mapName = slots[si];
    const k = slots[si + 1];
    const srcMap = cell[mapName];
    if (!srcMap) continue;
    const v = srcMap[k];
    const nv = remapValIdInVal(v, vidMap, stripPrefix, memo);
    if (nv !== v) {
      if (!copyMaps) copyMaps = Object.create(null);
      let dst = copyMaps[mapName];
      if (!dst) {
        dst = Object.assign(Object.create(null), srcMap);
        copyMaps[mapName] = dst;
      }
      dst[k] = nv;
    }
    if (nv && typeof nv === 'object' && nv.kind !== D.V.BOTTOM) {
      if (nv.kind === D.V.OPAQUE || nv.kind === D.V.OBJECT) {
        if (typeof nv.valId === 'string' && nv.valId) {
          addNextId(nv.valId);
          if (!nextSlots) nextSlots = [mapName, k];
          else nextSlots.push(mapName, k);
        }
      } else if (nv.kind === D.V.DISJUNCT || nv.kind === D.V.CLOSURE) {
        const sub = getValValIds(nv);
        if (sub) {
          for (let j = 0; j < sub.length; j++) addNextId(sub[j]);
          if (!nextSlots) nextSlots = [mapName, k];
          else nextSlots.push(mapName, k);
        }
      }
    }
  }
  if (!copyMaps) return cell;
  const copy = Object.assign({}, cell);
  for (const mapName in copyMaps) {
    copy[mapName] = Object.freeze(copyMaps[mapName]);
  }
  const frozenCopy = Object.freeze(copy);
  _cellValIdsCache.set(frozenCopy, nextIds ? { ids: nextIds, slots: nextSlots } : null);
  return frozenCopy;
}

function remapValIdInFieldDelta(delta, vidMap, stripPrefix, valMemo) {
  if (!delta) return delta;
  if (delta.isRecencyJoinDelta && delta.summaryCell) {
    const nc = remapValIdInCell(delta.summaryCell, vidMap, stripPrefix, valMemo);
    return nc === delta.summaryCell ? delta : Object.freeze(Object.assign({}, delta, { summaryCell: nc }));
  }
  if (!Array.isArray(delta.entries)) return delta;
  let nextEntries = null;
  for (let i = 0; i < delta.entries.length; i++) {
    const e = delta.entries[i];
    if (!e || (!e.hasVal && !e.keyMeta)) continue;
    const nv = e.hasVal ? remapValIdInVal(e.val, vidMap, stripPrefix, valMemo) : e.val;
    const nk = e.keyMeta ? remapValIdInVal(e.keyMeta, vidMap, stripPrefix, valMemo) : e.keyMeta;
    if (nv !== e.val || nk !== e.keyMeta) {
      if (!nextEntries) nextEntries = delta.entries.slice();
      nextEntries[i] = Object.freeze(Object.assign({}, e, { val: nv, keyMeta: nk }));
    }
  }
  if (!nextEntries) return delta;
  return Object.freeze(Object.assign({}, delta, { entries: Object.freeze(nextEntries) }));
}

function remapValIdInHeapKeys(heap, keysIter, vidMap, stripPrefix, cellMemo, valMemo) {
  if (!heap || !keysIter) return heap;
  let updates = null;
  const memo = valMemo || new Map();
  for (const k of keysIter) {
    const c = D.overlayGetRaw(heap, k);
    if (!c) continue;
    let nc;
    if (cellMemo && cellMemo.has(c)) {
      nc = cellMemo.get(c);
    } else {
      nc = remapValIdInCell(c, vidMap, stripPrefix, memo);
      if (cellMemo) cellMemo.set(c, nc);
    }
    if (nc !== c) {
      if (!updates) updates = new Map();
      updates.set(k, nc);
    }
  }
  return updates ? D.overlayMergeMap(heap, updates) : heap;
}

// Strip caller-scoped key-owner metadata (`ownKeyOf`, `forInOf`, `inBoundsOf`
// tokens that are NOT canonical callee-param `p:`/`sp:` tags, plus `keyFresh`
// and `_keySourceSym`) from a parameter narrowing before storing it into a
// cross-call-site cached splitSummary. Prevents both cross-caller tag leaks
// and spurious `D.leq` mismatches when replaying the summary for a caller
// whose argument carries different `forInOf`/`ownKeyOf` provenance.
function filterCanonicalTokensOnly(set, canonPrefix) {
  if (!set || set.size === 0) return null;
  let kept = null;
  let allCanon = true;
  for (const tok of set) {
    if (typeof tok === 'string' && tok.startsWith(canonPrefix)) {
      if (!kept) kept = new Set();
      kept.add(tok);
    } else {
      allCanon = false;
    }
  }
  if (allCanon) return set;
  return kept && kept.size > 0 ? D.freezeSet(kept) : null;
}

function stripSingleCallerKeyTags(u) {
  if (!u || u.kind === D.V.BOTTOM) return u;
  const hasOwn = !!(u.ownKeyOf && u.ownKeyOf.size > 0);
  const hasForIn = !!(u.forInOf && u.forInOf.size > 0);
  const hasInB = !!(u.inBoundsOf && u.inBoundsOf.size > 0);
  const hasKf = !!u.keyFresh;
  const hasKss = !!u._keySourceSym;
  if (!hasOwn && !hasForIn && !hasInB && !hasKf && !hasKss) return u;
  const nOwn = hasOwn ? filterCanonicalTokensOnly(u.ownKeyOf, 'p:') : u.ownKeyOf;
  const nForIn = hasForIn ? filterCanonicalTokensOnly(u.forInOf, 'p:') : u.forInOf;
  const nInB = hasInB ? filterCanonicalTokensOnly(u.inBoundsOf, 'sp:') : u.inBoundsOf;
  if (nOwn === u.ownKeyOf && nForIn === u.forInOf && nInB === u.inBoundsOf && !hasKf && !hasKss) {
    return u;
  }
  const copy = Object.assign({}, u);
  if (nOwn) copy.ownKeyOf = nOwn;
  else delete copy.ownKeyOf;
  if (nForIn) copy.forInOf = nForIn;
  else delete copy.forInOf;
  if (nInB) copy.inBoundsOf = nInB;
  else delete copy.inBoundsOf;
  if (hasKf) delete copy.keyFresh;
  if (hasKss) delete copy._keySourceSym;
  return Object.freeze(copy);
}

function stripCallerScopedKeyTags(v) {
  if (!v || v.kind === D.V.BOTTOM) return v;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    let changed = false;
    let next = null;
    for (let i = 0; i < v.variants.length; i++) {
      const vi = v.variants[i];
      const nv = stripSingleCallerKeyTags(vi);
      if (nv !== vi) {
        if (!changed) {
          changed = true;
          next = v.variants.slice();
        }
        next[i] = nv;
      }
    }
    return changed ? D.disjunct(next, v.provenance) : v;
  }
  return stripSingleCallerKeyTags(v);
}

function atomHasCallerKeyTags(u) {
  return !!(u && u.kind !== D.V.BOTTOM &&
    ((u.ownKeyOf && u.ownKeyOf.size > 0) ||
     (u.forInOf && u.forInOf.size > 0) ||
     (u.inBoundsOf && u.inBoundsOf.size > 0) ||
     u.keyFresh || u._keySourceSym));
}

function isNarrowAtomCompatibleWithOrig(ev, ov) {
  if (!ev || !ov || ev.kind === D.V.BOTTOM || ov.kind === D.V.BOTTOM) return false;
  if (ov.kind === D.V.TOP || (ov.kind === D.V.OPAQUE && !ov.typeName)) return true;
  if (ov.kind === D.V.OPAQUE && ov.typeName === 'String') {
    return (ev.kind === D.V.OPAQUE && (!ev.typeName || ev.typeName === 'String')) ||
      (ev.kind === D.V.CONCRETE && typeof ev.value === 'string') ||
      (ev.kind === D.V.ONE_OF && ev.typeName === 'string');
  }
  if (ov.kind === D.V.OPAQUE && ov.typeName === 'Number') {
    return (ev.kind === D.V.OPAQUE && (!ev.typeName || ev.typeName === 'Number')) ||
      ev.kind === D.V.INTERVAL ||
      (ev.kind === D.V.CONCRETE && typeof ev.value === 'number') ||
      (ev.kind === D.V.ONE_OF && ev.typeName === 'number');
  }
  return ev.kind === ov.kind && (ev.typeName || null) === (ov.typeName || null);
}

function intersectNonCanonSet(sets, canonPrefix) {
  if (sets.length === 0) return null;
  let inter = null;
  for (let i = 0; i < sets.length; i++) {
    const s = sets[i];
    if (!s || s.size === 0) return null;
    if (inter === null) {
      inter = new Set();
      for (const tok of s) {
        if (!(typeof tok === 'string' && tok.startsWith(canonPrefix))) inter.add(tok);
      }
      if (inter.size === 0) return null;
    } else {
      for (const tok of Array.from(inter)) {
        if (!s.has(tok)) inter.delete(tok);
      }
      if (inter.size === 0) return null;
    }
  }
  return inter && inter.size > 0 ? inter : null;
}

function unionFrozenOwnerSets(existing, added) {
  if (!added || added.size === 0) return existing;
  if (!existing || existing.size === 0) return D.freezeSet(added);
  let changed = false;
  const out = new Set(existing);
  for (const t of added) {
    if (!out.has(t)) { out.add(t); changed = true; }
  }
  return changed ? D.freezeSet(out) : existing;
}

function reattachSingleCallerKeyTags(ev, origVars, preserveKeyFresh) {
  if (!ev || ev.kind === D.V.BOTTOM) return ev;
  const matches = [];
  for (let i = 0; i < origVars.length; i++) {
    if (isNarrowAtomCompatibleWithOrig(ev, origVars[i])) matches.push(origVars[i]);
  }
  if (matches.length === 0) return ev;
  const ownSets = [];
  const forInSets = [];
  const inBSets = [];
  let allKeyFresh = !!preserveKeyFresh;
  let sharedKss = matches[0]._keySourceSym || null;
  for (let i = 0; i < matches.length; i++) {
    const m = matches[i];
    ownSets.push(m.ownKeyOf || null);
    forInSets.push(m.forInOf || null);
    inBSets.push(m.inBoundsOf || null);
    if (!m.keyFresh) allKeyFresh = false;
    if (sharedKss !== null && m._keySourceSym !== sharedKss) sharedKss = null;
  }
  const addOwn = intersectNonCanonSet(ownSets, 'p:');
  const addForIn = intersectNonCanonSet(forInSets, 'p:');
  const addInB = intersectNonCanonSet(inBSets, 'sp:');
  const nOwn = unionFrozenOwnerSets(ev.ownKeyOf, addOwn);
  const nForIn = unionFrozenOwnerSets(ev.forInOf, addForIn);
  const nInB = unionFrozenOwnerSets(ev.inBoundsOf, addInB);
  const setKf = allKeyFresh && !ev.keyFresh;
  const setKss = sharedKss != null && !ev._keySourceSym;
  if (nOwn === ev.ownKeyOf && nForIn === ev.forInOf && nInB === ev.inBoundsOf && !setKf && !setKss) {
    return ev;
  }
  const copy = Object.assign({}, ev);
  if (nOwn) copy.ownKeyOf = nOwn;
  if (nForIn) copy.forInOf = nForIn;
  if (nInB) copy.inBoundsOf = nInB;
  if (setKf) copy.keyFresh = true;
  if (setKss) copy._keySourceSym = sharedKss;
  return Object.freeze(copy);
}

function reattachCallerKeyTags(narrowedVal, origArg, preserveKeyFresh) {
  if (!narrowedVal || narrowedVal.kind === D.V.BOTTOM || !origArg || origArg.kind === D.V.BOTTOM) {
    return narrowedVal;
  }
  const origVars = D.disjunctVariants(origArg);
  let anyTag = false;
  for (let i = 0; i < origVars.length; i++) {
    if (atomHasCallerKeyTags(origVars[i])) { anyTag = true; break; }
  }
  if (!anyTag) return narrowedVal;
  if (narrowedVal.kind === D.V.DISJUNCT && Array.isArray(narrowedVal.variants)) {
    let changed = false;
    let next = null;
    for (let i = 0; i < narrowedVal.variants.length; i++) {
      const vi = narrowedVal.variants[i];
      const nv = reattachSingleCallerKeyTags(vi, origVars, preserveKeyFresh);
      if (nv !== vi) {
        if (!changed) {
          changed = true;
          next = narrowedVal.variants.slice();
        }
        next[i] = nv;
      }
    }
    return changed ? D.disjunct(next, narrowedVal.provenance) : narrowedVal;
  }
  return reattachSingleCallerKeyTags(narrowedVal, origVars, preserveKeyFresh);
}

module.exports = Object.freeze({
  valHasKeyOwnerTokens,
  remapValKeyOwners,
  remapCellKeyOwners,
  remapFieldDeltaKeyOwners,
  remapHeapDeltaKeyOwners,
  stripCallerScopedKeyTags,
  reattachCallerKeyTags,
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

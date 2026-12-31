// domain/heap.js — Heap cell lattice operations, symbolic heap denotation,
// cell cloning, and DOM cell helpers.
//
// Pure functions; strictly iterative; zero catch clauses.

'use strict';

const { V, formulaHasSym } = require('./product.js');
const { freezeSet } = require('../immutable.js');
const SMT = require('../smt.js');
const {
  bottom,
  concrete,
  interval,
  valueFingerprint,
} = require('./value-core.js');
const { leq, equals } = require('./value-order.js');
const { join, widen, disjunct, withFormula } = require('./value.js');

// --- Canonical heap key helpers -------------------------------------------

const OBJECT_PROTO_KEYS = Object.freeze([
  'constructor', 'hasOwnProperty', 'isPrototypeOf', 'propertyIsEnumerable',
  'toLocaleString', 'toString', 'valueOf', '__proto__',
  '__defineGetter__', '__defineSetter__', '__lookupGetter__', '__lookupSetter__',
]);

// Complete ECMA-262 + Annex B property name sets for primitive wrapper prototypes
// (plus Object.prototype) and Function.prototype. Any property outside these sets
// on a primitive receiver is guaranteed `undefined` unless user code tampered
// with the built-in prototype.
const KNOWN_PRIM_PROTO_PROPS = Object.freeze({
  String: freezeSet([
    ...OBJECT_PROTO_KEYS,
    'length', 'anchor', 'at', 'big', 'blink', 'bold', 'charAt', 'charCodeAt',
    'codePointAt', 'concat', 'endsWith', 'fixed', 'fontcolor', 'fontsize',
    'includes', 'indexOf', 'isWellFormed', 'italics', 'lastIndexOf', 'link',
    'localeCompare', 'match', 'matchAll', 'normalize', 'padEnd', 'padStart',
    'repeat', 'replace', 'replaceAll', 'search', 'slice', 'small', 'split',
    'startsWith', 'strike', 'sub', 'substr', 'substring', 'sup',
    'toLocaleLowerCase', 'toLocaleUpperCase', 'toLowerCase', 'toString',
    'toUpperCase', 'toWellFormed', 'trim', 'trimEnd', 'trimLeft', 'trimRight',
    'trimStart', 'valueOf',
  ]),
  Number: freezeSet([
    ...OBJECT_PROTO_KEYS,
    'toExponential', 'toFixed', 'toLocaleString', 'toPrecision', 'toString', 'valueOf',
  ]),
  Boolean: freezeSet([
    ...OBJECT_PROTO_KEYS,
    'toString', 'valueOf',
  ]),
  BigInt: freezeSet([
    ...OBJECT_PROTO_KEYS,
    'toLocaleString', 'toString', 'valueOf',
  ]),
  Symbol: freezeSet([
    ...OBJECT_PROTO_KEYS,
    'description', 'toString', 'valueOf',
  ]),
  Error: freezeSet([
    ...OBJECT_PROTO_KEYS,
    'name', 'message', 'stack', 'cause', 'errors',
    'fileName', 'lineNumber', 'columnNumber', 'description', 'number',
  ]),
});

const FN_PROTO_KEYS = Object.freeze([
  ...OBJECT_PROTO_KEYS,
  'name', 'length', 'prototype', 'call', 'apply', 'bind', 'arguments', 'caller',
]);

// All Value-bearing map compartments on a HeapCell.
// `fields` holds ONLY real own string-keyed page JavaScript properties.
// Every analyzer-internal metadata slot, accessor, symbol property, private
// field, class prototype member, and collection/web-pair entry lives in its
// own disjoint compartment so page JS property names can never collide with
// or overwrite analyzer internals.
const CELL_VALUE_MAPS = Object.freeze([
  'fields',
  'meta',
  'getters',
  'setters',
  'symbols',
  'symbolGetters',
  'symbolSetters',
  'privates',
  'privateGetters',
  'privateSetters',
  'protoFields',
  'protoGetters',
  'protoSetters',
  'protoSymbols',
  'protoSymbolGetters',
  'protoSymbolSetters',
  'protoPrivates',
  'protoPrivateGetters',
  'protoPrivateSetters',
  'entries',
]);

const MAYBE_ABSENT_ENTRY_KINDS = new Set([
  'Map', 'WeakMap', 'WeakSet', 'URLSearchParams', 'Headers', 'FormData',
]);
const MAYBE_ABSENT_FIELD_KINDS = new Set([
  'Object', 'object', 'Array',
]);

function hasOwnProp(obj, key) {
  return !!(obj && Object.prototype.hasOwnProperty.call(obj, key));
}

function cellHasOwnField(cell, key) {
  return hasOwnProp(cell && cell.fields, key) ||
    hasOwnProp(cell && cell.getters, key) ||
    hasOwnProp(cell && cell.setters, key);
}

function removeKeyFromSet(set, key) {
  if (!set || !set.has(key)) return set;
  if (set.size === 1) return undefined;
  const next = new Set(set);
  next.delete(key);
  return freezeSet(next);
}

function removeKeysFromSet(set, keys) {
  if (!set || !keys || keys.length === 0) return set;
  let next = null;
  for (let i = 0; i < keys.length; i++) {
    if (set.has(keys[i])) {
      if (!next) next = new Set(set);
      next.delete(keys[i]);
    }
  }
  if (!next) return set;
  return next.size > 0 ? freezeSet(next) : undefined;
}

// --- Disjoint HeapCell compartment accessors & updaters -------------------

function cellMapGet(cell, mapName, key) {
  if (!cell) return undefined;
  const m = cell[mapName];
  return (m && Object.prototype.hasOwnProperty.call(m, key)) ? m[key] : undefined;
}

function cellMeta(cell, key) {
  if (!cell || !cell.meta) return undefined;
  return Object.prototype.hasOwnProperty.call(cell.meta, key) ? cell.meta[key] : undefined;
}

function sameAssumptionIds(a, b) {
  const ia = a && a.assumptionIds;
  const ib = b && b.assumptionIds;
  if (ia === ib) return true;
  const la = ia ? ia.length : 0;
  const lb = ib ? ib.length : 0;
  if (la !== lb) return false;
  if (la === 0) return true;
  if (la === 1) return ia[0] === ib[0];
  for (let i = 0; i < la; i++) {
    if (ib.indexOf(ia[i]) < 0) return false;
  }
  return true;
}

const _cellFieldParent = new WeakMap();
const FIELD_PARENT_MAX_HOPS = 16;

function getCellFieldParent(fields) {
  return fields ? (_cellFieldParent.get(fields) || null) : null;
}

function _dedupSmallKeyList(keysA, lenA, keysB) {
  const lenB = keysB ? keysB.length : 0;
  const total = lenA + lenB;
  if (total <= 1) return lenA === 1 ? [keysA[0]] : (lenB === 1 ? [keysB[0]] : []);
  if (total <= 4) {
    const out = [];
    for (let i = 0; i < lenA; i++) {
      const k = keysA[i];
      if (out.indexOf(k) === -1) out.push(k);
    }
    for (let i = 0; i < lenB; i++) {
      const k = keysB[i];
      if (out.indexOf(k) === -1) out.push(k);
    }
    return out;
  }
  const seen = new Set();
  const out = [];
  for (let i = 0; i < lenA; i++) {
    const k = keysA[i];
    if (!seen.has(k)) { seen.add(k); out.push(k); }
  }
  for (let i = 0; i < lenB; i++) {
    const k = keysB[i];
    if (!seen.has(k)) { seen.add(k); out.push(k); }
  }
  return out;
}

// Return the deduplicated list of keys that may differ (in presence or value)
// between two frozen null-prototype field maps `ma` and `mb` derived within
// `FIELD_PARENT_MAX_HOPS` single-key steps of a common ancestor via
// `_cellFieldParent`, or `null` if no ancestor link is found within budget.
function findFieldMapDiffKeys(ma, mb) {
  if (!ma || !mb || ma === mb) return null;
  const pa = _cellFieldParent.get(ma);
  if (pa && pa.prev === mb) return [pa.key];
  const pb = _cellFieldParent.get(mb);
  if (pb) {
    if (pb.prev === ma) return [pb.key];
    if (pa && pa.prev === pb.prev) {
      return pa.key === pb.key ? [pa.key] : [pa.key, pb.key];
    }
  }
  if (!pa && !pb) return null;
  const aNodes = [ma];
  const aKeys = [];
  let curA = ma;
  for (let steps = 0; steps < FIELD_PARENT_MAX_HOPS; steps++) {
    const p = steps === 0 ? pa : _cellFieldParent.get(curA);
    if (!p) break;
    aKeys.push(p.key);
    curA = p.prev;
    if (curA === mb) {
      return _dedupSmallKeyList(aKeys, aKeys.length, null);
    }
    aNodes.push(curA);
  }
  if (!pb) return null;
  const bKeys = [];
  let curB = mb;
  for (let steps = 0; steps < FIELD_PARENT_MAX_HOPS; steps++) {
    const p = steps === 0 ? pb : _cellFieldParent.get(curB);
    if (!p) break;
    bKeys.push(p.key);
    curB = p.prev;
    const hitIdx = aNodes.indexOf(curB);
    if (hitIdx >= 0) {
      return _dedupSmallKeyList(aKeys, hitIdx, bKeys);
    }
  }
  return null;
}

function cellWithMap(cell, mapName, key, value, weak) {
  if (!cell) return cell;
  const prev = cell[mapName];
  const absentProp = mapName === 'fields' ? 'maybeAbsentFields'
    : (mapName === 'entries' ? 'maybeAbsentEntries' : null);
  const trackAbsent = !!(absentProp && !cell.isDomCell && (
    mapName === 'fields'
      ? (MAYBE_ABSENT_FIELD_KINDS.has(cell.kind) && !(cell.kind === 'Array' && key === 'length'))
      : MAYBE_ABSENT_ENTRY_KINDS.has(cell.kind)
  ));
  const hadAbsent = !!(absentProp && cell[absentProp] && cell[absentProp].has(key));
  const hadPrevKey = !!(prev && Object.prototype.hasOwnProperty.call(prev, key));
  const prevVal = hadPrevKey ? prev[key] : undefined;
  const shouldBeAbsent = !!(trackAbsent && (weak || cell.isSummary) && (!hadPrevKey || hadAbsent));
  const droppingCwSpecial = !!(mapName === 'meta' && key === 'computedWrite' &&
    prev && (Object.prototype.hasOwnProperty.call(prev, 'cwSpecialTracked') ||
      Object.prototype.hasOwnProperty.call(prev, 'cwCallableTracked')));
  if (shouldBeAbsent === hadAbsent && hadPrevKey && !droppingCwSpecial) {
    if (prevVal === value || (valueEquivalentForMerge(prevVal, value) && sameAssumptionIds(prevVal, value))) {
      return cell;
    }
  }
  const next = Object.assign(Object.create(null), prev || null);
  next[key] = value;
  if (droppingCwSpecial) {
    delete next.cwSpecialTracked;
    delete next.cwProto;
    delete next.cwCtor;
    delete next.cwPrototype;
    delete next.cwCallableTracked;
    delete next.cwCallableKey;
  }
  const frozenNext = Object.freeze(next);
  if (mapName === 'fields' && prev) {
    _cellFieldParent.set(frozenNext, { prev, key });
  }
  if (!droppingCwSpecial && prev) {
    const ph = _valueMapHashMemo.get(prev);
    if (ph) {
      let h1 = ph.h1;
      let h2 = ph.h2;
      let count = ph.count;
      if (hadPrevKey) {
        const pfp = prevVal ? valueFingerprint(prevVal, true) : '\x00';
        h1 = (h1 - mapEntryHash1Fp(key, pfp)) >>> 0;
        h2 = (h2 - mapEntryHash2Fp(key, pfp)) >>> 0;
      } else {
        count++;
      }
      const vfp = value ? valueFingerprint(value, true) : '\x00';
      h1 = (h1 + mapEntryHash1Fp(key, vfp)) >>> 0;
      h2 = (h2 + mapEntryHash2Fp(key, vfp)) >>> 0;
      _valueMapHashMemo.set(frozenNext, { count, h1, h2 });
    }
  }
  const out = Object.assign({}, cell);
  out[mapName] = frozenNext;
  if (mapName === 'fields' && out.denseBounded) delete out.denseBounded;
  if (((mapName === 'fields' && key === 'length') ||
      (mapName === 'meta' && key === 'hasHoles')) && out.denseUpToLength) {
    delete out.denseUpToLength;
  }
  const preservesCopiedFromField = !!(mapName === 'fields' && out.copiedFrom && out.copiedFrom.fields &&
    Object.prototype.hasOwnProperty.call(out.copiedFrom.fields, key) &&
    out.copiedFrom.fields[key] === value);
  if (out.copiedFrom && !preservesCopiedFromField &&
      (mapName === 'fields' || mapName === 'getters' || mapName === 'setters' ||
       mapName === 'symbols' || mapName === 'symbolGetters' || mapName === 'symbolSetters' ||
       (mapName === 'meta' && (key === 'computedWrite' || key === 'any' || key === 'opaqueSource')))) {
    delete out.copiedFrom;
    out.copiedFromBroken = true;
  }
  if (out.cwCopiedFrom && mapName === 'meta' && key === 'computedWrite') {
    delete out.cwCopiedFrom;
  }
  if (out.absentOwn) {
    if (mapName === 'fields' || mapName === 'getters' || mapName === 'setters') {
      if (out.absentOwn.has(key)) {
        const cleanedAo = removeKeyFromSet(out.absentOwn, key);
        if (cleanedAo) out.absentOwn = cleanedAo;
        else delete out.absentOwn;
      }
    } else if (mapName === 'meta' && (key === 'computedWrite' || key === 'any' || key === 'opaqueSource')) {
      delete out.absentOwn;
    }
  }
  if (shouldBeAbsent) {
    if (!hadAbsent) {
      const nextSet = cell[absentProp] ? new Set(cell[absentProp]) : new Set();
      nextSet.add(key);
      out[absentProp] = freezeSet(nextSet);
    }
  } else if (hadAbsent) {
    const cleaned = removeKeyFromSet(cell[absentProp], key);
    if (cleaned) out[absentProp] = cleaned;
    else delete out[absentProp];
  }
  return Object.freeze(out);
}

function cellWithMeta(cell, key, value) {
  return cellWithMap(cell, 'meta', key, value);
}

function cellDeleteMap(cell, mapName) {
  if (!cell || !cell[mapName]) return cell;
  const prev = cell[mapName];
  const absentProp = mapName === 'fields' ? 'maybeAbsentFields'
    : (mapName === 'entries' ? 'maybeAbsentEntries' : null);
  let any = false;
  const delKeys = [];
  for (let i = 2; i < arguments.length; i++) {
    const k = arguments[i];
    delKeys.push(k);
    if (Object.prototype.hasOwnProperty.call(prev, k) ||
        (absentProp && cell[absentProp] && cell[absentProp].has(k))) {
      any = true;
    }
  }
  if (!any) return cell;
  const next = Object.assign(Object.create(null), prev);
  const ph = _valueMapHashMemo.get(prev);
  let h1 = ph ? ph.h1 : 0;
  let h2 = ph ? ph.h2 : 0;
  let count = ph ? ph.count : 0;
  for (let i = 0; i < delKeys.length; i++) {
    const k = delKeys[i];
    if (ph && Object.prototype.hasOwnProperty.call(next, k)) {
      const pv = next[k];
      const pfp = pv ? valueFingerprint(pv, true) : '\x00';
      h1 = (h1 - mapEntryHash1Fp(k, pfp)) >>> 0;
      h2 = (h2 - mapEntryHash2Fp(k, pfp)) >>> 0;
      count--;
    }
    delete next[k];
  }
  const patch = Object.create(null);
  const keepMap = mapName === 'fields' || (ph ? count > 0 : Object.keys(next).length > 0);
  if (keepMap) {
    const frozenNext = Object.freeze(next);
    if (mapName === 'fields' && prev && delKeys.length === 1) {
      _cellFieldParent.set(frozenNext, { prev, key: delKeys[0] });
    }
    if (ph) _valueMapHashMemo.set(frozenNext, { count, h1, h2 });
    patch[mapName] = frozenNext;
  } else {
    patch[mapName] = undefined;
  }
  const out = Object.assign({}, cell, patch);
  if (patch[mapName] === undefined) delete out[mapName];
  if (mapName === 'fields' && out.denseBounded) delete out.denseBounded;
  if (mapName === 'fields' && out.denseUpToLength) delete out.denseUpToLength;
  if (absentProp && out[absentProp]) {
    const cleaned = removeKeysFromSet(out[absentProp], delKeys);
    if (cleaned) out[absentProp] = cleaned;
    else delete out[absentProp];
  }
  return Object.freeze(out);
}

function cellDeleteMeta(cell) {
  const args = [cell, 'meta'];
  for (let i = 1; i < arguments.length; i++) args.push(arguments[i]);
  return cellDeleteMap.apply(null, args);
}

function isCellSubsetOfFields(c, srcFields) {
  if (!c || c.copiedFromBroken || c.isDomCell || !srcFields) return false;
  if (c.kind !== 'Object' && c.kind !== 'object') return false;
  if (c.getters || c.setters || c.symbols || c.symbolGetters || c.symbolSetters) return false;
  if (c.meta && (c.meta.computedWrite || c.meta.any || c.meta.opaqueSource)) return false;
  if (c.fields) {
    for (const k in c.fields) {
      if (!Object.prototype.hasOwnProperty.call(srcFields, k)) return false;
      if (c.fields[k] !== srcFields[k]) return false;
    }
  }
  return true;
}

// Immutably clone a heap cell applying updates to one or more Value-map
// compartments (`{ fields?, meta?, getters?, setters?, symbols?, privates?,
// protoFields?, protoGetters?, protoSetters?, protoSymbols?, entries? }`).
// Setting a key's value to `undefined` deletes that key from the compartment.
function cellPatchMaps(cell, mapUpdates, extraCellProps) {
  if (!cell) return cell;
  let anyMetaChange = false;
  if (extraCellProps) {
    for (const ek in extraCellProps) {
      if (!Object.prototype.hasOwnProperty.call(extraCellProps, ek)) continue;
      if (ek === 'denseUpToLength' && !extraCellProps[ek]) {
        if (Object.prototype.hasOwnProperty.call(cell, 'denseUpToLength')) anyMetaChange = true;
      } else if (!Object.prototype.hasOwnProperty.call(cell, ek) || cell[ek] !== extraCellProps[ek]) {
        anyMetaChange = true;
      }
    }
  }
  const hasFieldsUpd = !!(mapUpdates && Object.prototype.hasOwnProperty.call(mapUpdates, 'fields'));
  const clearDenseBounded = !!(hasFieldsUpd && cell.denseBounded);
  const clearDenseUpToLen = !!(hasFieldsUpd && cell.denseUpToLength &&
    !(extraCellProps && Object.prototype.hasOwnProperty.call(extraCellProps, 'denseUpToLength')));
  let breaksCopy = false;
  if (mapUpdates && cell.copiedFrom && !(extraCellProps && Object.prototype.hasOwnProperty.call(extraCellProps, 'copiedFrom'))) {
    const mu = mapUpdates.meta;
    breaksCopy = !!(
      hasFieldsUpd ||
      Object.prototype.hasOwnProperty.call(mapUpdates, 'getters') ||
      Object.prototype.hasOwnProperty.call(mapUpdates, 'setters') ||
      Object.prototype.hasOwnProperty.call(mapUpdates, 'symbols') ||
      Object.prototype.hasOwnProperty.call(mapUpdates, 'symbolGetters') ||
      Object.prototype.hasOwnProperty.call(mapUpdates, 'symbolSetters') ||
      (mu && ((Object.prototype.hasOwnProperty.call(mu, 'computedWrite') && mu.computedWrite !== undefined) ||
              (Object.prototype.hasOwnProperty.call(mu, 'any') && mu.any !== undefined) ||
              (Object.prototype.hasOwnProperty.call(mu, 'opaqueSource') && mu.opaqueSource !== undefined)))
    );
  }
  const clearCwCopiedFrom = !!(mapUpdates && cell.cwCopiedFrom &&
    !(extraCellProps && Object.prototype.hasOwnProperty.call(extraCellProps, 'cwCopiedFrom')) &&
    mapUpdates.meta && Object.prototype.hasOwnProperty.call(mapUpdates.meta, 'computedWrite'));
  if (clearDenseBounded || clearDenseUpToLen || breaksCopy || clearCwCopiedFrom) {
    anyMetaChange = true;
  }
  let changedMapsMask = 0;
  let auxMapsMask = 0;
  if (mapUpdates) {
    for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
      const mName = CELL_VALUE_MAPS[mi];
      if (!Object.prototype.hasOwnProperty.call(mapUpdates, mName)) continue;
      const upd = mapUpdates[mName];
      const prev = cell[mName];
      const absentProp = mName === 'fields' ? 'maybeAbsentFields'
        : (mName === 'entries' ? 'maybeAbsentEntries' : null);
      if (upd === null) {
        let mapDiff = false;
        if (mName === 'fields') {
          if (!prev || Object.keys(prev).length > 0) mapDiff = true;
        } else if (prev !== undefined) {
          mapDiff = true;
        }
        if (mapDiff) changedMapsMask |= (1 << mi);
        if (absentProp && cell[absentProp]) auxMapsMask |= (1 << mi);
        continue;
      }
      if (!upd) continue;
      let mapDiff = false;
      let auxDiff = false;
      const ao = cell.absentOwn;
      const checkAoKeys = !!(ao && (mName === 'fields' || mName === 'getters' || mName === 'setters'));
      const absSet = absentProp ? cell[absentProp] : null;
      for (const k in upd) {
        if (!Object.prototype.hasOwnProperty.call(upd, k)) continue;
        const uv = upd[k];
        if (!mapDiff) {
          const hadPrev = !!(prev && Object.prototype.hasOwnProperty.call(prev, k));
          if (uv === undefined) {
            if (hadPrev) mapDiff = true;
          } else if (!hadPrev) {
            mapDiff = true;
          } else {
            const pv = prev[k];
            if (pv !== uv && !(valueEquivalentForMerge(pv, uv) && sameAssumptionIds(pv, uv))) {
              mapDiff = true;
            }
          }
        }
        if (checkAoKeys && uv !== undefined && ao.has(k)) auxDiff = true;
        if (absSet && absSet.has(k)) auxDiff = true;
      }
      if (!mapDiff && mName === 'meta' && prev &&
          Object.prototype.hasOwnProperty.call(upd, 'computedWrite') &&
          upd.computedWrite !== undefined &&
          ((!Object.prototype.hasOwnProperty.call(upd, 'cwSpecialTracked') &&
            (Object.prototype.hasOwnProperty.call(prev, 'cwSpecialTracked') ||
             Object.prototype.hasOwnProperty.call(prev, 'cwProto') ||
             Object.prototype.hasOwnProperty.call(prev, 'cwCtor') ||
             Object.prototype.hasOwnProperty.call(prev, 'cwPrototype'))) ||
           (!Object.prototype.hasOwnProperty.call(upd, 'cwCallableTracked') &&
            (Object.prototype.hasOwnProperty.call(prev, 'cwCallableTracked') ||
             Object.prototype.hasOwnProperty.call(prev, 'cwCallableKey'))))) {
        mapDiff = true;
      }
      if (!auxDiff && ao && mName === 'meta' &&
          ((Object.prototype.hasOwnProperty.call(upd, 'computedWrite') && upd.computedWrite !== undefined) ||
           (Object.prototype.hasOwnProperty.call(upd, 'any') && upd.any !== undefined) ||
           (Object.prototype.hasOwnProperty.call(upd, 'opaqueSource') && upd.opaqueSource !== undefined))) {
        auxDiff = true;
      }
      if (mapDiff) changedMapsMask |= (1 << mi);
      if (auxDiff) auxMapsMask |= (1 << mi);
    }
  }
  if (!anyMetaChange && changedMapsMask === 0 && auxMapsMask === 0) {
    return cell;
  }
  const out = Object.assign({}, cell, extraCellProps || null);
  if (clearDenseBounded) {
    delete out.denseBounded;
  }
  if (clearDenseUpToLen) {
    delete out.denseUpToLength;
  } else if (extraCellProps && Object.prototype.hasOwnProperty.call(extraCellProps, 'denseUpToLength') &&
      !out.denseUpToLength) {
    delete out.denseUpToLength;
  }
  if (breaksCopy) {
    delete out.copiedFrom;
    out.copiedFromBroken = true;
  }
  if (clearCwCopiedFrom) {
    delete out.cwCopiedFrom;
  }
  const activeMask = changedMapsMask | auxMapsMask;
  if (activeMask !== 0) {
    for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
      const bit = 1 << mi;
      if ((activeMask & bit) === 0) continue;
      const mName = CELL_VALUE_MAPS[mi];
      const upd = mapUpdates[mName];
      const absentProp = mName === 'fields' ? 'maybeAbsentFields'
        : (mName === 'entries' ? 'maybeAbsentEntries' : null);
      if (upd === null) {
        if ((changedMapsMask & bit) !== 0) {
          if (mName === 'fields') out.fields = Object.freeze(Object.create(null));
          else delete out[mName];
        }
        if (absentProp) delete out[absentProp];
        continue;
      }
      const keys = Object.keys(upd);
      if ((changedMapsMask & bit) !== 0) {
        const next = Object.assign(Object.create(null), cell[mName] || null);
        for (let ki = 0; ki < keys.length; ki++) {
          const k = keys[ki];
          if (upd[k] === undefined) delete next[k];
          else next[k] = upd[k];
        }
        if (mName === 'meta' &&
            Object.prototype.hasOwnProperty.call(upd, 'computedWrite') &&
            upd.computedWrite !== undefined) {
          if (!Object.prototype.hasOwnProperty.call(upd, 'cwSpecialTracked')) {
            delete next.cwSpecialTracked;
            delete next.cwProto;
            delete next.cwCtor;
            delete next.cwPrototype;
          }
          if (!Object.prototype.hasOwnProperty.call(upd, 'cwCallableTracked')) {
            delete next.cwCallableTracked;
            delete next.cwCallableKey;
          }
        }
        if (mName === 'fields' || Object.keys(next).length > 0) {
          const frozenNext = Object.freeze(next);
          if (mName === 'fields' && cell.fields && keys.length === 1) {
            _cellFieldParent.set(frozenNext, { prev: cell.fields, key: keys[0] });
          }
          out[mName] = frozenNext;
        } else {
          delete out[mName];
        }
      }
      if ((auxMapsMask & bit) !== 0) {
        if (out.absentOwn) {
          if (mName === 'fields' || mName === 'getters' || mName === 'setters') {
            const addedKeys = [];
            for (let ki = 0; ki < keys.length; ki++) {
              if (upd[keys[ki]] !== undefined) addedKeys.push(keys[ki]);
            }
            if (addedKeys.length > 0) {
              const cleanedAo = removeKeysFromSet(out.absentOwn, addedKeys);
              if (cleanedAo) out.absentOwn = cleanedAo;
              else delete out.absentOwn;
            }
          } else if (mName === 'meta' &&
              ((Object.prototype.hasOwnProperty.call(upd, 'computedWrite') && upd.computedWrite !== undefined) ||
               (Object.prototype.hasOwnProperty.call(upd, 'any') && upd.any !== undefined) ||
               (Object.prototype.hasOwnProperty.call(upd, 'opaqueSource') && upd.opaqueSource !== undefined))) {
            delete out.absentOwn;
          }
        }
        if (absentProp && out[absentProp]) {
          const cleaned = removeKeysFromSet(out[absentProp], keys);
          if (cleaned) out[absentProp] = cleaned;
          else delete out[absentProp];
        }
      }
    }
  }
  return Object.freeze(out);
}

// Visit every Value stored across all compartments of a HeapCell.
function forEachCellValue(cell, fn) {
  if (!cell) return;
  for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
    const mName = CELL_VALUE_MAPS[mi];
    const m = cell[mName];
    if (!m) continue;
    for (const k in m) {
      fn(m[k], mName, k);
    }
  }
}

// Map every Value across all compartments of a HeapCell. Returns `cell`
// unchanged (preserving reference identity) when no Value changed.
function mapCellValues(cell, fn) {
  if (!cell) return cell;
  let patch = null;
  for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
    const mName = CELL_VALUE_MAPS[mi];
    const m = cell[mName];
    if (!m) continue;
    let nm = null;
    for (const k in m) {
      const v = m[k];
      const nv = fn(v, mName, k);
      if (nv !== v) {
        if (!nm) nm = Object.assign(Object.create(null), m);
        nm[k] = nv;
      }
    }
    if (nm) {
      if (!patch) patch = Object.create(null);
      patch[mName] = Object.freeze(nm);
    }
  }
  if (!patch) return cell;
  const out = Object.assign({}, cell, patch);
  if (out.copiedFrom && (patch.fields || patch.getters || patch.setters ||
      patch.symbols || patch.symbolGetters || patch.symbolSetters || patch.meta)) {
    delete out.copiedFrom;
    out.copiedFromBroken = true;
  }
  if (out.cwCopiedFrom && patch.meta) {
    delete out.cwCopiedFrom;
  }
  return Object.freeze(out);
}

// --- DOM cell helpers -----------------------------------------------------

function isDomCellKey(key) {
  return typeof key === 'string' && key.startsWith('dom:');
}

// Tag a DOM element Value with a stable heap-cell id derived from its access
// path, turning the DOM into a tracked state channel without changing the
// value's lattice shape.
function withDomCell(value, cellId) {
  if (!value || !cellId || value.kind === V.BOTTOM) return value;
  if (value.domCell === cellId) return value;
  if (value.kind === V.DISJUNCT) {
    const vars = value.variants;
    const out = new Array(vars.length);
    for (let i = 0; i < vars.length; i++) {
      const v = vars[i];
      if (!v || v.kind === V.BOTTOM || v.domCell === cellId) {
        out[i] = v;
      } else {
        const copy = Object.assign({}, v);
        copy.domCell = cellId;
        out[i] = Object.freeze(copy);
      }
    }
    return disjunct(out, value.provenance);
  }
  const base = Object.assign({}, value);
  base.domCell = cellId;
  return Object.freeze(base);
}

// Immutably clone a heap cell with updated fields (preserving all metadata
// such as proto, classChain, frozen/sealed/nonExtensible, nonEnum/nonWritable,
// and all disjoint internal compartments).
function cloneHeapCell(cell, fieldUpdates) {
  if (!cell) return cell;
  const nf = Object.assign(Object.create(null), cell.fields || null);
  let updKeys = null;
  if (fieldUpdates) {
    updKeys = Object.keys(fieldUpdates);
    for (let i = 0; i < updKeys.length; i++) {
      const k = updKeys[i];
      nf[k] = fieldUpdates[k];
    }
  }
  const out = Object.assign({}, cell, {
    fields: Object.freeze(nf),
  });
  if (updKeys && updKeys.length > 0 && out.copiedFrom) {
    delete out.copiedFrom;
    out.copiedFromBroken = true;
  }
  if (updKeys && out.maybeAbsentFields) {
    const cleaned = removeKeysFromSet(out.maybeAbsentFields, updKeys);
    if (cleaned) out.maybeAbsentFields = cleaned;
    else delete out.maybeAbsentFields;
  }
  if (updKeys && out.absentOwn) {
    const cleanedAo = removeKeysFromSet(out.absentOwn, updKeys);
    if (cleanedAo) out.absentOwn = cleanedAo;
    else delete out.absentOwn;
  }
  return Object.freeze(out);
}

// --- Symbolic heap values -------------------------------------------------

// The SMT formula denoting a value: its attached formula, or the literal for
// a concrete primitive. Objects, closures, and unconstrained opaques return null.
function symbolicDenotation(v) {
  if (!v || v.kind === V.BOTTOM) return null;
  if (v.formula) return v.formula;
  if (v.kind === V.CONCRETE) {
    const t = typeof v.value;
    if (t === 'string' || t === 'number' || t === 'boolean') {
      const c = SMT.mkConst(v.value);
      return c && !c.incompatible ? c : null;
    }
  }
  return null;
}

function formulasEqual(fa, fb) {
  if (fa === fb) return true;
  if (!fa || !fb) return false;
  const astA = SMT.astOf(fa);
  const astB = SMT.astOf(fb);
  if (astA && astB) return SMT.astEquals(astA, astB);
  return fa.expr === fb.expr;
}

// Build the `ite` formula for a heap field that two merging states disagree
// on. Handles both `(pathA != null)` and the symmetric `(pathA == null &&
// pathB != null)` case. Skipped during widening merges so `ite` chains stay
// structurally bounded by acyclic merge depth.
function guardedFieldFormula(fa, fb, pathA, pathB) {
  if (!pathA || !pathB || formulasEqual(pathA, pathB)) return null;
  const da = symbolicDenotation(fa);
  const db = symbolicDenotation(fb);
  if (!da || !db) return null;
  const { diffA, diffB } = SMT.diffPathPrefix(pathA, pathB);
  let ite = null;
  if (diffA && SMT.hasSym(diffA) && !diffA.incompatible) {
    ite = SMT.mkIte(diffA, da, db);
  } else if (diffB && SMT.hasSym(diffB) && !diffB.incompatible) {
    ite = SMT.mkIte(diffB, db, da);
  }
  if (!ite || ite.incompatible) return null;
  return ite;
}

// Used by the whole-program callback fixpoint gather: when exactly one of
// the two merging values denotes a formula mentioning symbols, adopt it.
function preferSymbolicDenotation(fa, fb) {
  const da = symbolicDenotation(fa);
  const db = symbolicDenotation(fb);
  const aSym = !!(da && SMT.hasSym(da) && !da.incompatible);
  const bSym = !!(db && SMT.hasSym(db) && !db.incompatible);
  if (aSym === bSym) return null;
  return aSym ? da : db;
}

// --- Heap cell lattice operations -----------------------------------------

function setsEqual(sa, sb) {
  if (sa === sb) return true;
  if (!sa || !sb || sa.size !== sb.size) return false;
  for (const x of sa) if (!sb.has(x)) return false;
  return true;
}

const EMPTY_FROZEN_VAL_MAP = Object.freeze(Object.create(null));

function joinValueMap(ma, mb, pathA, pathB, opts, comb, isWidening, db, alwaysReturn) {
  if (!ma && !mb) return alwaysReturn ? EMPTY_FROZEN_VAL_MAP : undefined;
  if (ma === mb) return ma;
  if (!ma) {
    let anyB = false;
    let allTruthy = true;
    for (const k in mb) {
      anyB = true;
      if (!mb[k]) { allTruthy = false; break; }
    }
    if (!anyB) return alwaysReturn ? EMPTY_FROZEN_VAL_MAP : undefined;
    if (allTruthy) return mb;
  } else if (!mb) {
    let anyA = false;
    let allTruthy = true;
    for (const k in ma) {
      anyA = true;
      if (!ma[k]) { allTruthy = false; break; }
    }
    if (!anyA) return alwaysReturn ? EMPTY_FROZEN_VAL_MAP : undefined;
    if (allTruthy) return ma;
  }
  const canGuardPath = !isWidening && !!(pathA && pathB && !formulasEqual(pathA, pathB));
  const preferSym = !!(opts && opts.preferSymbolic);
  let out = null;
  let sameAsA = !!ma;
  let sameAsB = !!mb;
  let keyCount = 0;
  let lastA = null;
  let lastB = null;
  let lastHasA = false;
  let lastHasB = false;
  let lastSameAsA = false;
  let lastMerged = null;
  const mbNullProto = !!(mb && Object.getPrototypeOf(mb) === null);
  const maNullProto = !!(ma && Object.getPrototypeOf(ma) === null);
  const diffKeys = (maNullProto && mbNullProto) ? findFieldMapDiffKeys(ma, mb) : null;
  if (diffKeys !== null) {
    let base = null;
    let baseChangedCount = 0;
    let baseSingleKey = null;
    let baseSingleHad = false;
    let baseSinglePrev = undefined;
    let baseSingleNext = undefined;
    for (let di = 0; di < diffKeys.length; di++) {
      const k = diffKeys[di];
      const hasA = ma[k] !== undefined || hasOwnProp(ma, k);
      const hasB = mb[k] !== undefined || hasOwnProp(mb, k);
      if (!hasA && !hasB) continue;
      const rawA = hasA ? ma[k] : undefined;
      const rawB = hasB ? mb[k] : undefined;
      if (hasA && hasB && rawA && rawA === rawB) continue;
      const fa = hasA ? (rawA || bottom()) : bottom();
      const fb = hasB ? (rawB || bottom()) : bottom();
      let merged;
      if (!hasB) {
        merged = fa;
      } else if (!hasA) {
        merged = fb;
      } else if (fa === fb) {
        merged = fa;
      } else if (fa === lastA && fb === lastB && lastHasA && lastHasB && sameAsA === lastSameAsA) {
        merged = lastMerged;
      } else {
        merged = isWidening ? widen(fa, fb, db) : comb(fa, fb, db);
        if (!merged.formula) {
          const sameFormulaExpr = !!(fa.formula && fb.formula && formulasEqual(fa.formula, fb.formula));
          const maybeGuard = canGuardPath && symbolicDenotation(fa) && symbolicDenotation(fb);
          const maybePreferSym = preferSym && !!(fa.formula || fb.formula);
          if (sameFormulaExpr || maybeGuard || maybePreferSym) {
            if (equals(fa, fb)) {
              if (sameFormulaExpr) merged = withFormula(merged, fa.formula);
            } else {
              const guard = maybeGuard ? guardedFieldFormula(fa, fb, pathA, pathB) : null;
              if (guard) {
                merged = withFormula(merged, guard);
              } else if (maybePreferSym) {
                const pick = preferSymbolicDenotation(fa, fb);
                if (pick) merged = withFormula(merged, pick);
              }
            }
          }
        }
        if (merged !== rawA && sameAssumptionIds(merged, rawA) && valueEquivalentForMerge(merged, rawA)) {
          merged = rawA;
        } else if (!sameAsA && merged !== rawB && sameAssumptionIds(merged, rawB) && valueEquivalentForMerge(merged, rawB)) {
          merged = rawB;
        }
        lastA = fa;
        lastB = fb;
        lastHasA = true;
        lastHasB = true;
        lastSameAsA = sameAsA;
        lastMerged = merged;
      }
      const wasSameAsA = sameAsA;
      const wasSameAsB = sameAsB;
      if (sameAsA && (!hasA || merged !== rawA)) sameAsA = false;
      if (sameAsB && (!hasB || merged !== rawB)) sameAsB = false;
      if (out) {
        const hasBase = base === ma ? hasA : hasB;
        const rawBase = base === ma ? rawA : rawB;
        if (!hasBase || merged !== rawBase) {
          out[k] = merged;
          baseChangedCount++;
          baseSingleKey = k;
          baseSingleHad = hasBase;
          baseSinglePrev = rawBase;
          baseSingleNext = merged;
        }
      } else if (!sameAsA && !sameAsB) {
        base = wasSameAsA ? ma : mb;
        out = Object.assign(Object.create(null), base);
        const hasBase = base === ma ? hasA : hasB;
        const rawBase = base === ma ? rawA : rawB;
        out[k] = merged;
        if (!hasBase || merged !== rawBase) {
          baseChangedCount = 1;
          baseSingleKey = k;
          baseSingleHad = hasBase;
          baseSinglePrev = rawBase;
          baseSingleNext = merged;
        }
      }
    }
    if (sameAsA) {
      if (!alwaysReturn) {
        let anyK = false;
        for (const _ in ma) { anyK = true; break; }
        if (!anyK) return undefined;
      }
      return ma;
    }
    if (sameAsB) {
      if (!alwaysReturn) {
        let anyK = false;
        for (const _ in mb) { anyK = true; break; }
        if (!anyK) return undefined;
      }
      return mb;
    }
    const frozenOut = Object.freeze(out);
    if (base && baseChangedCount === 1 && baseSingleKey !== null) {
      _cellFieldParent.set(frozenOut, { prev: base, key: baseSingleKey });
      const ph = _valueMapHashMemo.get(base);
      if (ph) {
        let h1 = ph.h1;
        let h2 = ph.h2;
        let count = ph.count;
        if (baseSingleHad) {
          const pfp = baseSinglePrev ? valueFingerprint(baseSinglePrev, true) : '\x00';
          h1 = (h1 - mapEntryHash1Fp(baseSingleKey, pfp)) >>> 0;
          h2 = (h2 - mapEntryHash2Fp(baseSingleKey, pfp)) >>> 0;
        } else {
          count++;
        }
        const nfp = baseSingleNext ? valueFingerprint(baseSingleNext, true) : '\x00';
        h1 = (h1 + mapEntryHash1Fp(baseSingleKey, nfp)) >>> 0;
        h2 = (h2 + mapEntryHash2Fp(baseSingleKey, nfp)) >>> 0;
        _valueMapHashMemo.set(frozenOut, { count, h1, h2 });
      }
    }
    return frozenOut;
  }
  if (ma) {
    for (const k in ma) {
      keyCount++;
      const rawA = ma[k];
      if (mbNullProto && rawA && rawA === mb[k]) {
        if (out) out[k] = rawA;
        continue;
      }
      const hasB = !!(mb && (mbNullProto ? (mb[k] !== undefined || hasOwnProp(mb, k)) : hasOwnProp(mb, k)));
      const fa = rawA || bottom();
      const rawB = hasB ? mb[k] : undefined;
      const fb = hasB ? (rawB || bottom()) : bottom();
      let merged;
      if (fa === fb) {
        merged = fa;
      } else if (!hasB) {
        merged = fa;
      } else if (fa === lastA && fb === lastB && lastHasA && lastHasB && sameAsA === lastSameAsA) {
        merged = lastMerged;
      } else {
        merged = isWidening ? widen(fa, fb, db) : comb(fa, fb, db);
        if (!merged.formula) {
          const sameFormulaExpr = !!(fa.formula && fb.formula && formulasEqual(fa.formula, fb.formula));
          const maybeGuard = canGuardPath && symbolicDenotation(fa) && symbolicDenotation(fb);
          const maybePreferSym = preferSym && !!(fa.formula || fb.formula);
          if (sameFormulaExpr || maybeGuard || maybePreferSym) {
            if (equals(fa, fb)) {
              // Preserve matching symbolic formula when a sibling field changed.
              if (sameFormulaExpr) {
                merged = withFormula(merged, fa.formula);
              }
            } else {
              const guard = maybeGuard ? guardedFieldFormula(fa, fb, pathA, pathB) : null;
              if (guard) {
                merged = withFormula(merged, guard);
              } else if (maybePreferSym) {
                const pick = preferSymbolicDenotation(fa, fb);
                if (pick) merged = withFormula(merged, pick);
              }
            }
          }
        }
        if (merged !== rawA && sameAssumptionIds(merged, rawA) && valueEquivalentForMerge(merged, rawA)) {
          merged = rawA;
        } else if (!sameAsA && merged !== rawB && sameAssumptionIds(merged, rawB) && valueEquivalentForMerge(merged, rawB)) {
          merged = rawB;
        }
        lastA = fa;
        lastB = fb;
        lastHasA = true;
        lastHasB = true;
        lastSameAsA = sameAsA;
        lastMerged = merged;
      }
      const wasSameAsA = sameAsA;
      const wasSameAsB = sameAsB;
      if (sameAsA && merged !== rawA) sameAsA = false;
      if (sameAsB && (!hasB || merged !== rawB)) sameAsB = false;
      if (out) {
        out[k] = merged;
      } else if (!sameAsA && !sameAsB) {
        out = Object.assign(Object.create(null), wasSameAsA ? ma : (wasSameAsB ? mb : null));
        out[k] = merged;
      }
    }
  }
  if (mb) {
    for (const k in mb) {
      if (ma && (maNullProto ? (ma[k] !== undefined || hasOwnProp(ma, k)) : hasOwnProp(ma, k))) continue;
      keyCount++;
      const rawB = mb[k];
      const merged = rawB || bottom();
      const wasSameAsA = sameAsA;
      const wasSameAsB = sameAsB;
      sameAsA = false;
      if (sameAsB && merged !== rawB) sameAsB = false;
      if (out) {
        out[k] = merged;
      } else if (!sameAsB) {
        out = Object.assign(Object.create(null), wasSameAsA ? ma : (wasSameAsB ? mb : null));
        out[k] = merged;
      }
    }
  }
  if (keyCount === 0) return alwaysReturn ? EMPTY_FROZEN_VAL_MAP : undefined;
  if (sameAsA) return ma;
  if (sameAsB) return mb;
  return Object.freeze(out);
}

// --- Multi-prototype HeapCell helpers -------------------------------------
//
// Fast path: a cell with a single known prototype stores `cell.proto`
// (`objId` string or `null` for `Object.create(null)`). When a join, loop
// allocation-site merge, or `Disjunct` argument produces >= 2 distinct
// prototype targets, `cell.protos` stores a `FrozenSet<string | null>` and
// `cell.proto` is omitted. `cell.protoUnknown` marks that an unknown or
// default built-in prototype is also possible alongside any recorded targets.

const EMPTY_PROTO_ARR = Object.freeze([]);
const NULL_PROTO_ARR = Object.freeze([null]);
const SINGLE_BUILTIN_PROTO_ARR = Object.freeze(Object.assign(Object.create(null), {
  'builtin:Object.prototype': Object.freeze(['builtin:Object.prototype']),
  'builtin:Array.prototype': Object.freeze(['builtin:Array.prototype']),
  'builtin:Function.prototype': Object.freeze(['builtin:Function.prototype']),
  'builtin:String.prototype': Object.freeze(['builtin:String.prototype']),
  'builtin:Number.prototype': Object.freeze(['builtin:Number.prototype']),
  'builtin:Boolean.prototype': Object.freeze(['builtin:Boolean.prototype']),
}));
const _protoSetArrCache = new WeakMap();
const _protoSetIdsCache = new WeakMap();

function cellProtos(cell) {
  if (!cell) return EMPTY_PROTO_ARR;
  const ps = cell.protos;
  if (ps && ps.size > 0) {
    let arr = _protoSetArrCache.get(ps);
    if (arr === undefined) {
      arr = Object.freeze(Array.from(ps));
      _protoSetArrCache.set(ps, arr);
    }
    return arr;
  }
  const p = cell.proto;
  if (p !== undefined) {
    if (p === null) return NULL_PROTO_ARR;
    return SINGLE_BUILTIN_PROTO_ARR[p] || [p];
  }
  if (cell.nullProto) return NULL_PROTO_ARR;
  return EMPTY_PROTO_ARR;
}

function cellProtoIds(cell) {
  if (!cell) return EMPTY_PROTO_ARR;
  const ps = cell.protos;
  if (ps && ps.size > 0) {
    let arr = _protoSetIdsCache.get(ps);
    if (arr === undefined) {
      const out = [];
      for (const p of ps) {
        if (typeof p === 'string') out.push(p);
      }
      arr = out.length === 0 ? EMPTY_PROTO_ARR : Object.freeze(out);
      _protoSetIdsCache.set(ps, arr);
    }
    return arr;
  }
  const p = cell.proto;
  if (typeof p === 'string') return SINGLE_BUILTIN_PROTO_ARR[p] || [p];
  return EMPTY_PROTO_ARR;
}

function applyProtoSet(target, protoSet, protoUnknown, protoMayHaveAccessors) {
  // Record when an existing cell loses a custom or unknown [[Prototype]]
  // (e.g. `Object.setPrototypeOf(o, other)` after `for..in`) so downstream
  // `forInOf` narrowing never assumes previously inherited keys were absent.
  const prevProtos = cellProtos(target);
  const droppedCustomProto =
    (target.protoUnknown && !protoUnknown) ||
    prevProtos.some(p =>
      p !== null &&
      p !== 'builtin:Object.prototype' &&
      p !== 'builtin:Array.prototype' &&
      p !== 'builtin:Function.prototype' &&
      !(protoSet && protoSet.has(p))
    );
  if (droppedCustomProto) {
    const nextMeta = target.meta ? Object.assign(Object.create(null), target.meta) : Object.create(null);
    nextMeta.hadProtoReplaced = concrete(true, 'boolean', null);
    target.meta = Object.freeze(nextMeta);
  }
  const size = protoSet ? protoSet.size : 0;
  const setUnknownFlags = () => {
    if (protoUnknown) {
      target.protoUnknown = true;
      if (protoMayHaveAccessors === false) target.protoMayHaveAccessors = false;
      else delete target.protoMayHaveAccessors;
    } else {
      delete target.protoUnknown;
      delete target.protoMayHaveAccessors;
    }
  };
  if (size === 0) {
    delete target.proto;
    delete target.protos;
    delete target.nullProto;
    setUnknownFlags();
    return target;
  }
  if (size === 1) {
    const only = protoSet.values().next().value;
    target.proto = only;
    delete target.protos;
    if (protoUnknown) {
      setUnknownFlags();
      delete target.nullProto;
    } else {
      setUnknownFlags();
      if (only === null) target.nullProto = true;
      else delete target.nullProto;
    }
    return target;
  }
  delete target.proto;
  target.protos = freezeSet(protoSet);
  delete target.nullProto;
  setUnknownFlags();
  return target;
}

function cellHasProto(cell, target) {
  if (!cell) return false;
  if (cell.protos && cell.protos.size > 0) return cell.protos.has(target);
  if (cell.proto !== undefined) return cell.proto === target;
  if (cell.nullProto) return target === null;
  return false;
}

function cellProtosEqual(ca, cb) {
  if (ca === cb) return true;
  if (!ca || !cb) return false;
  if (!!ca.protoUnknown !== !!cb.protoUnknown) return false;
  if (!!(ca.protoUnknown && ca.protoMayHaveAccessors === false) !== !!(cb.protoUnknown && cb.protoMayHaveAccessors === false)) return false;
  if (!!ca.nullProto !== !!cb.nullProto) return false;
  const pa = cellProtos(ca);
  const pb = cellProtos(cb);
  if (pa.length !== pb.length) return false;
  for (let i = 0; i < pa.length; i++) {
    if (!cellHasProto(cb, pa[i])) return false;
  }
  return true;
}

function classChainsEqual(a, b) {
  if (a === b) return true;
  if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

const _NO_DB_OBJ_CACHE = Object.freeze({});
const _joinObjCacheByDb = new WeakMap();
const _widenObjCacheByDb = new WeakMap();
const _cellLeqCacheByDb = new WeakMap();
const _cellLeqCacheNoAsmByDb = new WeakMap();

function _objCacheMap(rootMap, db) {
  const key = (db && typeof db === 'object') ? db : _NO_DB_OBJ_CACHE;
  let byA = rootMap.get(key);
  if (!byA) { byA = new WeakMap(); rootMap.set(key, byA); }
  return byA;
}

// Merge two heap cells pointwise using `combine` (`join` or `widen`) across
// all Value-map compartments so heap counters and internal slots widen cleanly.
function joinObject(a, b, pathA, pathB, opts, combine) {
  if (a === b) return a;
  const comb = combine || join;
  const isWidening = comb === widen;
  const db = (opts && opts.typeDB) || null;
  const cacheable = Object.isFrozen(a) && Object.isFrozen(b) &&
    (isWidening || comb === join) &&
    !(opts && opts.preferSymbolic) &&
    (isWidening || !(pathA && pathB && !formulasEqual(pathA, pathB)));
  let objByA = null;
  if (cacheable) {
    objByA = _objCacheMap(isWidening ? _widenObjCacheByDb : _joinObjCacheByDb, db);
    const byB = objByA.get(a);
    if (byB) {
      const hit = byB.get(b);
      if (hit !== undefined) return hit;
    }
  }
  const res = joinObjectCore(a, b, pathA, pathB, opts, comb, isWidening, db);
  if (cacheable) {
    let byB = objByA.get(a);
    if (!byB) { byB = new WeakMap(); objByA.set(a, byB); }
    byB.set(b, res);
  }
  return res;
}

function defaultBuiltinProtoOfCell(c) {
  if (!c || c.isDomCell || c.classChain || c.builtinBase) return null;
  if ((c.kind === 'Object' || c.kind === 'object') &&
      (!c.typeName || c.typeName === 'Object' || c.typeName === 'object')) {
    return 'builtin:Object.prototype';
  }
  if ((c.kind === 'Array' || c.kind === 'array') && (!c.typeName || c.typeName === 'Array')) {
    return 'builtin:Array.prototype';
  }
  if (c.kind === 'String' || c.kind === 'Number' || c.kind === 'Boolean') {
    return 'builtin:' + c.kind + '.prototype';
  }
  return null;
}

function joinObjectCore(a, b, pathA, pathB, opts, comb, isWidening, db) {
  let fields = joinValueMap(a.fields, b.fields, pathA, pathB, opts, comb, isWidening, db, true);
  const kind = a.kind || b.kind;
  const isArrKind = kind === 'Array' || a.kind === 'Array' || b.kind === 'Array';
  if (isArrKind && fields && fields.length && fields.length.kind === V.INTERVAL && fields.length.lo < 0) {
    const fl = fields.length;
    const clampedLen = interval(0, fl.hi < 0 ? 0 : fl.hi, fl.provenance, fl.labels, fl.isInt !== false);
    const nf = Object.assign(Object.create(null), fields);
    nf.length = clampedLen;
    fields = Object.freeze(nf);
  }
  const typeName = (a.typeName && b.typeName && a.typeName === b.typeName) ? a.typeName : null;
  const origin = a.origin || b.origin;
  let sameAsA = fields === a.fields && kind === a.kind && typeName === a.typeName && origin === a.origin;
  const cell = {
    kind,
    fields,
    typeName,
    origin,
  };
  for (let mi = 1; mi < CELL_VALUE_MAPS.length; mi++) {
    const mName = CELL_VALUE_MAPS[mi];
    if (a[mName] || b[mName]) {
      const mergedMap = joinValueMap(a[mName], b[mName], pathA, pathB, opts, comb, isWidening, db, false);
      if (mergedMap) cell[mName] = mergedMap;
      if (sameAsA && mergedMap !== a[mName]) sameAsA = false;
    }
  }
  // `splitSource` / `splitSep` and `sk:*` (must-written singleton dynamic keys)
  // are must-provenance: if either side lacks the entry, drop it from the joined
  // cell so conditional writes or mutations never produce unsound must-facts.
  if (cell.meta) {
    let nextMeta = null;
    if (hasOwnProp(cell.meta, 'splitSource') || hasOwnProp(cell.meta, 'splitSep')) {
      const bothSplit = hasOwnProp(a.meta, 'splitSource') && hasOwnProp(b.meta, 'splitSource') &&
        hasOwnProp(a.meta, 'splitSep') && hasOwnProp(b.meta, 'splitSep');
      if (!bothSplit) {
        nextMeta = Object.assign(Object.create(null), cell.meta);
        delete nextMeta.splitSource;
        delete nextMeta.splitSep;
      }
    }
    for (const mk in cell.meta) {
      if (mk.startsWith('sk:') && (!hasOwnProp(a.meta, mk) || !hasOwnProp(b.meta, mk))) {
        if (!nextMeta) nextMeta = Object.assign(Object.create(null), cell.meta);
        delete nextMeta[mk];
      }
    }
    if (hasOwnProp(cell.meta, 'domSubtreeHtml')) {
      const bothDh = hasOwnProp(a.meta, 'domSubtreeHtml') && hasOwnProp(b.meta, 'domSubtreeHtml') &&
        cell.meta.domSubtreeHtml && cell.meta.domSubtreeHtml.domHtml != null;
      if (!bothDh) {
        if (!nextMeta) nextMeta = Object.assign(Object.create(null), cell.meta);
        delete nextMeta.domSubtreeHtml;
      }
    }
    if (hasOwnProp(cell.meta, 'domExactChildren')) {
      const bothDec = hasOwnProp(a.meta, 'domExactChildren') && hasOwnProp(b.meta, 'domExactChildren') &&
        cell.meta.domExactChildren && cell.meta.domExactChildren.kind === V.CONCRETE &&
        typeof cell.meta.domExactChildren.value === 'string';
      if (!bothDec) {
        if (!nextMeta) nextMeta = Object.assign(Object.create(null), cell.meta);
        delete nextMeta.domExactChildren;
      }
    }
    if (hasOwnProp(cell.meta, 'domExactTag')) {
      const bothDet = hasOwnProp(a.meta, 'domExactTag') && hasOwnProp(b.meta, 'domExactTag') &&
        cell.meta.domExactTag && cell.meta.domExactTag.kind === V.CONCRETE &&
        typeof cell.meta.domExactTag.value === 'string';
      if (!bothDet) {
        if (!nextMeta) nextMeta = Object.assign(Object.create(null), cell.meta);
        delete nextMeta.domExactTag;
      }
    }
    if (hasOwnProp(cell.meta, 'cwSpecialTracked')) {
      const aCwOk = !hasOwnProp(a.meta, 'computedWrite') || hasOwnProp(a.meta, 'cwSpecialTracked');
      const bCwOk = !hasOwnProp(b.meta, 'computedWrite') || hasOwnProp(b.meta, 'cwSpecialTracked');
      if (!(aCwOk && bCwOk)) {
        if (!nextMeta) nextMeta = Object.assign(Object.create(null), cell.meta);
        delete nextMeta.cwSpecialTracked;
        delete nextMeta.cwProto;
        delete nextMeta.cwCtor;
        delete nextMeta.cwPrototype;
      }
    }
    if (hasOwnProp(cell.meta, 'cwCallableTracked')) {
      const aCwCallOk = !hasOwnProp(a.meta, 'computedWrite') || hasOwnProp(a.meta, 'cwCallableTracked');
      const bCwCallOk = !hasOwnProp(b.meta, 'computedWrite') || hasOwnProp(b.meta, 'cwCallableTracked');
      if (!(aCwCallOk && bCwCallOk)) {
        if (!nextMeta) nextMeta = Object.assign(Object.create(null), cell.meta);
        delete nextMeta.cwCallableTracked;
        delete nextMeta.cwCallableKey;
      }
    }
    if (hasOwnProp(cell.meta, 'computedWrite') &&
        hasOwnProp(a.meta, 'computedWrite') !== hasOwnProp(b.meta, 'computedWrite')) {
      if (!nextMeta) nextMeta = Object.assign(Object.create(null), cell.meta);
      nextMeta.cwMaybeAbsent = concrete(true, 'boolean');
    }
    if (hasOwnProp(cell.meta, 'computedWriteKey')) {
      const aCwKeyOk = !hasOwnProp(a.meta, 'computedWrite') || hasOwnProp(a.meta, 'computedWriteKey');
      const bCwKeyOk = !hasOwnProp(b.meta, 'computedWrite') || hasOwnProp(b.meta, 'computedWriteKey');
      if (!(aCwKeyOk && bCwKeyOk)) {
        if (!nextMeta) nextMeta = Object.assign(Object.create(null), cell.meta);
        delete nextMeta.computedWriteKey;
      }
    }
    if (hasOwnProp(cell.meta, 'protoOpaque')) {
      const aUnboundedProto = !!(a.protoUnknown && !(a.meta && hasOwnProp(a.meta, 'protoOpaque')));
      const bUnboundedProto = !!(b.protoUnknown && !(b.meta && hasOwnProp(b.meta, 'protoOpaque')));
      if (aUnboundedProto || bUnboundedProto) {
        if (!nextMeta) nextMeta = Object.assign(Object.create(null), cell.meta);
        delete nextMeta.protoOpaque;
      }
    }
    if (nextMeta) {
      if (Object.keys(nextMeta).length > 0) cell.meta = Object.freeze(nextMeta);
      else delete cell.meta;
      sameAsA = false;
    }
  }
  if (isArrKind && fields && fields.length &&
      fields.length.kind === V.INTERVAL && fields.length.hi === Infinity) {
    const alreadyWidened = !!(cell.meta && cell.meta.widened);
    const lenLo = typeof fields.length.lo === 'number' ? fields.length.lo : 0;
    if (isWidening && !alreadyWidened) {
      let elemJoin = (cell.meta && cell.meta.any) || null;
      for (const fk in fields) {
        if (fk === 'length') continue;
        if (/^(?:0|[1-9]\d*)$/.test(fk)) {
          const idxNum = Number(fk);
          const aHas = !!(a.fields && hasOwnProp(a.fields, fk));
          const bHas = !!(b.fields && hasOwnProp(b.fields, fk));
          if (aHas && bHas && idxNum < lenLo &&
              !(a.maybeAbsentFields && a.maybeAbsentFields.has(fk)) &&
              !(b.maybeAbsentFields && b.maybeAbsentFields.has(fk))) {
            continue;
          }
          const fv = fields[fk];
          if (fv && fv.kind !== V.BOTTOM) {
            elemJoin = elemJoin ? widen(elemJoin, fv, db) : fv;
          }
        }
      }
      const nextMeta = cell.meta ? Object.assign(Object.create(null), cell.meta) : Object.create(null);
      nextMeta.widened = concrete(true, 'boolean', origin);
      if (elemJoin) nextMeta.any = elemJoin;
      cell.meta = Object.freeze(nextMeta);
      sameAsA = false;
    } else if (alreadyWidened) {
      const aNoAny = !(a.meta && a.meta.any);
      const bNoAny = !(b.meta && b.meta.any);
      if (aNoAny || bNoAny) {
        const prevAny = (cell.meta && cell.meta.any) || null;
        let elemJoin = prevAny;
        const foldSide = (sideFields) => {
          if (!sideFields) return;
          for (const fk in sideFields) {
            if (fk === 'length') continue;
            if (/^(?:0|[1-9]\d*)$/.test(fk)) {
              const idxNum = Number(fk);
              const aHas = !!(a.fields && hasOwnProp(a.fields, fk));
              const bHas = !!(b.fields && hasOwnProp(b.fields, fk));
              if (aHas && bHas && idxNum < lenLo &&
                  !(a.maybeAbsentFields && a.maybeAbsentFields.has(fk)) &&
                  !(b.maybeAbsentFields && b.maybeAbsentFields.has(fk))) {
                continue;
              }
              const fv = sideFields[fk];
              if (fv && fv.kind !== V.BOTTOM) {
                elemJoin = elemJoin ? comb(elemJoin, fv, db) : fv;
              }
            }
          }
        };
        if (aNoAny) foldSide(a.fields);
        if (bNoAny) foldSide(b.fields);
        if (elemJoin && elemJoin !== prevAny) {
          const nextMeta = Object.assign(Object.create(null), cell.meta);
          nextMeta.any = elemJoin;
          cell.meta = Object.freeze(nextMeta);
          sameAsA = false;
        }
      }
    }
  }
  if (!a.protoUnknown && !b.protoUnknown && !a.protos && !b.protos &&
      a.proto === b.proto && !!a.nullProto === !!b.nullProto) {
    if (a.proto !== undefined) {
      cell.proto = a.proto;
      if (a.proto === null) cell.nullProto = true;
    } else if (a.nullProto) {
      cell.proto = null;
      cell.nullProto = true;
    }
  } else {
    const pa = cellProtos(a);
    const pb = cellProtos(b);
    const protoSet = new Set();
    for (let i = 0; i < pa.length; i++) protoSet.add(pa[i]);
    for (let i = 0; i < pb.length; i++) protoSet.add(pb[i]);
    const aDefault = pa.length === 0 && !a.protoUnknown;
    const bDefault = pb.length === 0 && !b.protoUnknown;
    let aDefaultUnknown = false;
    let bDefaultUnknown = false;
    if (protoSet.size > 0 || a.protoUnknown || b.protoUnknown) {
      if (aDefault) {
        const defA = defaultBuiltinProtoOfCell(a);
        if (defA) protoSet.add(defA);
        else aDefaultUnknown = true;
      }
      if (bDefault) {
        const defB = defaultBuiltinProtoOfCell(b);
        if (defB) protoSet.add(defB);
        else bDefaultUnknown = true;
      }
    }
    const protoUnknown = !!(a.protoUnknown || b.protoUnknown || aDefaultUnknown || bDefaultUnknown);
    const protoMayHaveAccessors = !!((a.protoUnknown && a.protoMayHaveAccessors !== false) ||
      (b.protoUnknown && b.protoMayHaveAccessors !== false));
    applyProtoSet(cell, protoSet, protoUnknown, protoMayHaveAccessors);
    const hasUnboundedUnknownProto = protoUnknown && (
      (a.protoUnknown && !(a.meta && a.meta.protoOpaque)) ||
      (b.protoUnknown && !(b.meta && b.meta.protoOpaque)) ||
      aDefaultUnknown || bDefaultUnknown
    );
    if (hasUnboundedUnknownProto && cell.meta && hasOwnProp(cell.meta, 'protoOpaque')) {
      const nextMeta = Object.assign(Object.create(null), cell.meta);
      delete nextMeta.protoOpaque;
      if (Object.keys(nextMeta).length > 0) cell.meta = Object.freeze(nextMeta);
      else delete cell.meta;
      sameAsA = false;
    }
    if (sameAsA && !cellProtosEqual(a, cell)) sameAsA = false;
  }
  if (a.classChain && b.classChain && classChainsEqual(a.classChain, b.classChain)) {
    cell.classChain = a.classChain;
  } else if (a.classChain && !b.classChain) {
    cell.classChain = a.classChain;
  } else if (b.classChain && !a.classChain) {
    cell.classChain = b.classChain;
    sameAsA = false;
  } else if (a.classChain) {
    sameAsA = false;
  }
  if (a.builtinBase && b.builtinBase && a.builtinBase === b.builtinBase) {
    cell.builtinBase = a.builtinBase;
  } else if (a.builtinBase) {
    sameAsA = false;
  }
  if (a.nonEnum || b.nonEnum) {
    if (a.nonEnum === b.nonEnum) {
      if (a.nonEnum.size > 0) cell.nonEnum = a.nonEnum;
    } else {
      let mergedNE = null;
      if (a.nonEnum) {
        for (const k of a.nonEnum) {
          if ((b.nonEnum && b.nonEnum.has(k)) || !Object.prototype.hasOwnProperty.call(b.fields, k)) {
            if (!mergedNE) mergedNE = new Set();
            mergedNE.add(k);
          }
        }
      }
      if (b.nonEnum) {
        for (const k of b.nonEnum) {
          if ((a.nonEnum && a.nonEnum.has(k)) || !Object.prototype.hasOwnProperty.call(a.fields, k)) {
            if (!mergedNE) mergedNE = new Set();
            mergedNE.add(k);
          }
        }
      }
      if (mergedNE && mergedNE.size > 0) cell.nonEnum = freezeSet(mergedNE);
      if (sameAsA && !setsEqual(cell.nonEnum, a.nonEnum)) sameAsA = false;
    }
  }
  if (a.nonEnumSymbols || b.nonEnumSymbols) {
    if (a.nonEnumSymbols === b.nonEnumSymbols) {
      if (a.nonEnumSymbols.size > 0) cell.nonEnumSymbols = a.nonEnumSymbols;
    } else {
      const hasSym = (c, k) => hasOwnProp(c.symbols, k) || hasOwnProp(c.symbolGetters, k) || hasOwnProp(c.symbolSetters, k);
      let mergedNES = null;
      if (a.nonEnumSymbols) {
        for (const k of a.nonEnumSymbols) {
          if ((b.nonEnumSymbols && b.nonEnumSymbols.has(k)) || !hasSym(b, k)) {
            if (!mergedNES) mergedNES = new Set();
            mergedNES.add(k);
          }
        }
      }
      if (b.nonEnumSymbols) {
        for (const k of b.nonEnumSymbols) {
          if ((a.nonEnumSymbols && a.nonEnumSymbols.has(k)) || !hasSym(a, k)) {
            if (!mergedNES) mergedNES = new Set();
            mergedNES.add(k);
          }
        }
      }
      if (mergedNES && mergedNES.size > 0) cell.nonEnumSymbols = freezeSet(mergedNES);
      if (sameAsA && !setsEqual(cell.nonEnumSymbols, a.nonEnumSymbols)) sameAsA = false;
    }
  }
  if (a.nonWritable || b.nonWritable) {
    if (a.nonWritable === b.nonWritable) {
      if (a.nonWritable.size > 0) cell.nonWritable = a.nonWritable;
    } else {
      let mergedNW = null;
      if (a.nonWritable) {
        for (const k of a.nonWritable) {
          if ((b.nonWritable && b.nonWritable.has(k)) || !Object.prototype.hasOwnProperty.call(b.fields, k)) {
            if (!mergedNW) mergedNW = new Set();
            mergedNW.add(k);
          }
        }
      }
      if (b.nonWritable) {
        for (const k of b.nonWritable) {
          if ((a.nonWritable && a.nonWritable.has(k)) || !Object.prototype.hasOwnProperty.call(a.fields, k)) {
            if (!mergedNW) mergedNW = new Set();
            mergedNW.add(k);
          }
        }
      }
      if (mergedNW && mergedNW.size > 0) cell.nonWritable = freezeSet(mergedNW);
      if (sameAsA && !setsEqual(cell.nonWritable, a.nonWritable)) sameAsA = false;
    }
  }
  if (a.nonConfig || b.nonConfig) {
    if (a.nonConfig === b.nonConfig) {
      if (a.nonConfig.size > 0) cell.nonConfig = a.nonConfig;
    } else {
      let mergedNC = null;
      if (a.nonConfig) {
        for (const k of a.nonConfig) {
          if ((b.nonConfig && b.nonConfig.has(k)) || !Object.prototype.hasOwnProperty.call(b.fields, k)) {
            if (!mergedNC) mergedNC = new Set();
            mergedNC.add(k);
          }
        }
      }
      if (b.nonConfig) {
        for (const k of b.nonConfig) {
          if ((a.nonConfig && a.nonConfig.has(k)) || !Object.prototype.hasOwnProperty.call(a.fields, k)) {
            if (!mergedNC) mergedNC = new Set();
            mergedNC.add(k);
          }
        }
      }
      if (mergedNC && mergedNC.size > 0) cell.nonConfig = freezeSet(mergedNC);
      if (sameAsA && !setsEqual(cell.nonConfig, a.nonConfig)) sameAsA = false;
    }
  }
  if (a.isDomCell || b.isDomCell) cell.isDomCell = true;
  if (sameAsA && !!cell.isDomCell !== !!a.isDomCell) sameAsA = false;
  if (a.denseBounded && b.denseBounded) cell.denseBounded = true;
  if (sameAsA && !!cell.denseBounded !== !!a.denseBounded) sameAsA = false;
  if (a.denseUpToLength && b.denseUpToLength) cell.denseUpToLength = true;
  if (sameAsA && !!cell.denseUpToLength !== !!a.denseUpToLength) sameAsA = false;
  const trackEntries = MAYBE_ABSENT_ENTRY_KINDS.has(cell.kind) ||
    MAYBE_ABSENT_ENTRY_KINDS.has(a.kind) || MAYBE_ABSENT_ENTRY_KINDS.has(b.kind);
  if (trackEntries && cell.entries) {
    if (a.entries === b.entries && a.maybeAbsentEntries === b.maybeAbsentEntries) {
      if (a.maybeAbsentEntries && a.maybeAbsentEntries.size > 0) cell.maybeAbsentEntries = a.maybeAbsentEntries;
    } else {
      let mergedMAE = null;
      for (const k in cell.entries) {
        if ((a.maybeAbsentEntries && a.maybeAbsentEntries.has(k)) ||
            (b.maybeAbsentEntries && b.maybeAbsentEntries.has(k)) ||
            !hasOwnProp(a.entries, k) || !hasOwnProp(b.entries, k)) {
          if (!mergedMAE) mergedMAE = new Set();
          mergedMAE.add(k);
        }
      }
      if (mergedMAE && mergedMAE.size > 0) cell.maybeAbsentEntries = freezeSet(mergedMAE);
    }
  }
  if (sameAsA && !setsEqual(cell.maybeAbsentEntries, a.maybeAbsentEntries)) sameAsA = false;
  const trackFields = !cell.isDomCell &&
    (MAYBE_ABSENT_FIELD_KINDS.has(cell.kind) ||
     MAYBE_ABSENT_FIELD_KINDS.has(a.kind) || MAYBE_ABSENT_FIELD_KINDS.has(b.kind));
  if (trackFields && cell.fields &&
      !(a.fields === b.fields && !a.maybeAbsentFields && !b.maybeAbsentFields)) {
    if (a.fields === b.fields && a.getters === b.getters && a.setters === b.setters &&
        a.maybeAbsentFields === b.maybeAbsentFields && a.kind === b.kind) {
      if (a.maybeAbsentFields && a.maybeAbsentFields.size > 0) cell.maybeAbsentFields = a.maybeAbsentFields;
    } else {
      let mergedMAF = null;
      const isArr = cell.kind === 'Array' || a.kind === 'Array' || b.kind === 'Array';
      const mafDiffKeys = (a.fields && b.fields) ? findFieldMapDiffKeys(a.fields, b.fields) : null;
      if (mafDiffKeys !== null) {
        if (a.maybeAbsentFields) {
          for (const k of a.maybeAbsentFields) {
            if (isArr && k === 'length') continue;
            if (hasOwnProp(cell.fields, k)) {
              if (!mergedMAF) mergedMAF = new Set();
              mergedMAF.add(k);
            }
          }
        }
        if (b.maybeAbsentFields && b.maybeAbsentFields !== a.maybeAbsentFields) {
          for (const k of b.maybeAbsentFields) {
            if (isArr && k === 'length') continue;
            if (hasOwnProp(cell.fields, k)) {
              if (!mergedMAF) mergedMAF = new Set();
              mergedMAF.add(k);
            }
          }
        }
        for (let di = 0; di < mafDiffKeys.length; di++) {
          const k = mafDiffKeys[di];
          if (isArr && k === 'length') continue;
          if (!hasOwnProp(cell.fields, k)) continue;
          if (!cellHasOwnField(a, k) || !cellHasOwnField(b, k)) {
            if (!mergedMAF) mergedMAF = new Set();
            mergedMAF.add(k);
          }
        }
      } else {
        for (const k in cell.fields) {
          if (isArr && k === 'length') continue;
          if ((a.maybeAbsentFields && a.maybeAbsentFields.has(k)) ||
              (b.maybeAbsentFields && b.maybeAbsentFields.has(k)) ||
              !cellHasOwnField(a, k) || !cellHasOwnField(b, k)) {
            if (!mergedMAF) mergedMAF = new Set();
            mergedMAF.add(k);
          }
        }
      }
      if (mergedMAF && mergedMAF.size > 0) {
        if (a.maybeAbsentFields && setsEqual(mergedMAF, a.maybeAbsentFields)) {
          cell.maybeAbsentFields = a.maybeAbsentFields;
        } else if (b.maybeAbsentFields && setsEqual(mergedMAF, b.maybeAbsentFields)) {
          cell.maybeAbsentFields = b.maybeAbsentFields;
        } else {
          cell.maybeAbsentFields = freezeSet(mergedMAF);
        }
      }
    }
  }
  if (sameAsA && !setsEqual(cell.maybeAbsentFields, a.maybeAbsentFields)) sameAsA = false;
  if (a.absentOwn && b.absentOwn) {
    if (a.absentOwn === b.absentOwn) {
      if (a.absentOwn.size > 0) cell.absentOwn = a.absentOwn;
    } else {
      let interAo = null;
      for (const k of a.absentOwn) {
        if (b.absentOwn.has(k)) {
          if (!interAo) interAo = new Set();
          interAo.add(k);
        }
      }
      if (interAo && interAo.size > 0) cell.absentOwn = freezeSet(interAo);
    }
  }
  if (sameAsA && !setsEqual(cell.absentOwn, a.absentOwn)) sameAsA = false;
  if (a.isSummary || b.isSummary) cell.isSummary = true;
  if (a.frozen && b.frozen) cell.frozen = true;
  if (a.sealed && b.sealed) cell.sealed = true;
  if (a.nonExtensible && b.nonExtensible) cell.nonExtensible = true;
  if (a.copiedFromBroken || b.copiedFromBroken) {
    cell.copiedFromBroken = true;
  } else if (a.copiedFrom && b.copiedFrom &&
      a.copiedFrom.srcId === b.copiedFrom.srcId && a.copiedFrom.fields === b.copiedFrom.fields) {
    cell.copiedFrom = a.copiedFrom;
  } else if (a.copiedFrom && !b.copiedFrom && isCellSubsetOfFields(b, a.copiedFrom.fields)) {
    cell.copiedFrom = a.copiedFrom;
  } else if (b.copiedFrom && !a.copiedFrom && isCellSubsetOfFields(a, b.copiedFrom.fields)) {
    cell.copiedFrom = b.copiedFrom;
  } else if (a.copiedFrom || b.copiedFrom) {
    cell.copiedFromBroken = true;
  }
  const aHasCw = !!(a.meta && a.meta.computedWrite);
  const bHasCw = !!(b.meta && b.meta.computedWrite);
  if (aHasCw && !bHasCw) {
    if (a.cwCopiedFrom) cell.cwCopiedFrom = a.cwCopiedFrom;
  } else if (bHasCw && !aHasCw) {
    if (b.cwCopiedFrom) cell.cwCopiedFrom = b.cwCopiedFrom;
  } else if (aHasCw && bHasCw && a.cwCopiedFrom && b.cwCopiedFrom &&
      a.cwCopiedFrom.srcId === b.cwCopiedFrom.srcId) {
    const acf = a.cwCopiedFrom;
    const bcf = b.cwCopiedFrom;
    const mergedOwn = !!(acf.keyOwnOnly && bcf.keyOwnOnly);
    const mergedNull = !!(acf.nullProto && bcf.nullProto);
    if (acf.fields === bcf.fields &&
        setsEqual(acf.maybeAbsentFields, bcf.maybeAbsentFields)) {
      cell.cwCopiedFrom = (mergedOwn === !!acf.keyOwnOnly && mergedNull === !!acf.nullProto)
        ? acf
        : Object.freeze({
            srcId: acf.srcId,
            fields: acf.fields,
            maybeAbsentFields: acf.maybeAbsentFields || null,
            keyOwnOnly: mergedOwn,
            nullProto: mergedNull,
          });
    } else {
      const mergedCfFields = joinValueMap(acf.fields, bcf.fields, pathA, pathB, opts, comb, isWidening, db, false);
      const mergedCfMaf = new Set();
      for (const k in mergedCfFields) {
        if ((acf.maybeAbsentFields && acf.maybeAbsentFields.has(k)) ||
            (bcf.maybeAbsentFields && bcf.maybeAbsentFields.has(k)) ||
            !hasOwnProp(acf.fields, k) || !hasOwnProp(bcf.fields, k)) {
          mergedCfMaf.add(k);
        }
      }
      const nextMaf = mergedCfMaf.size > 0 ? freezeSet(mergedCfMaf) : null;
      if (mergedCfFields === acf.fields &&
          setsEqual(nextMaf, acf.maybeAbsentFields) &&
          mergedOwn === !!acf.keyOwnOnly &&
          mergedNull === !!acf.nullProto) {
        cell.cwCopiedFrom = acf;
      } else {
        cell.cwCopiedFrom = Object.freeze({
          srcId: acf.srcId,
          fields: mergedCfFields,
          maybeAbsentFields: nextMaf,
          keyOwnOnly: mergedOwn,
          nullProto: mergedNull,
        });
      }
    }
  }
  if (sameAsA &&
      !!cell.isSummary === !!a.isSummary &&
      !!cell.frozen === !!a.frozen &&
      !!cell.sealed === !!a.sealed &&
      !!cell.nonExtensible === !!a.nonExtensible &&
      !!cell.copiedFromBroken === !!a.copiedFromBroken &&
      cell.copiedFrom === a.copiedFrom &&
      cell.cwCopiedFrom === a.cwCopiedFrom) {
    return a;
  }
  return Object.freeze(cell);
}

function widenObject(a, b, pathA, pathB, opts) {
  return joinObject(a, b, pathA, pathB, opts, widen);
}

function valueMapLeq(ma, mb, db, ignoreAssumptions) {
  if (ma === mb) return true;
  if (!ma) return true;
  const diffKeys = mb ? findFieldMapDiffKeys(ma, mb) : null;
  if (diffKeys !== null) {
    let lastA = null;
    let lastB = null;
    for (let di = 0; di < diffKeys.length; di++) {
      const f = diffKeys[di];
      if (!hasOwnProp(ma, f)) continue;
      const va = ma[f] || bottom();
      const vb = mb[f] || bottom();
      if (va === vb || (va === lastA && vb === lastB)) continue;
      if (!leq(va, vb, db, null, ignoreAssumptions)) return false;
      lastA = va;
      lastB = vb;
    }
    return true;
  }
  let lastA = null;
  let lastB = null;
  for (const f in ma) {
    const va = ma[f] || bottom();
    const vb = (mb && mb[f]) || bottom();
    if (va === vb || (va === lastA && vb === lastB)) continue;
    if (!leq(va, vb, db, null, ignoreAssumptions)) return false;
    lastA = va;
    lastB = vb;
  }
  return true;
}

function objectCellLeq(ca, cb, db, ignoreAssumptions) {
  if (ca === cb) return true;
  if (!ca) return true;
  if (!cb) return false;
  const cacheable = Object.isFrozen(ca) && Object.isFrozen(cb);
  let byA = null;
  if (cacheable) {
    byA = _objCacheMap(ignoreAssumptions ? _cellLeqCacheNoAsmByDb : _cellLeqCacheByDb, db);
    const byB = byA.get(ca);
    if (byB) {
      const hit = byB.get(cb);
      if (hit !== undefined) return hit;
    }
  }
  const ok = objectCellLeqCore(ca, cb, db, ignoreAssumptions);
  if (cacheable) {
    let byB = byA.get(ca);
    if (!byB) { byB = new WeakMap(); byA.set(ca, byB); }
    byB.set(cb, ok);
  }
  return ok;
}

function objectCellLeqCore(ca, cb, db, ignoreAssumptions) {
  if (ca.isSummary && !cb.isSummary) return false;
  if (ca.copiedFromBroken && !cb.copiedFromBroken) return false;
  if (cb.copiedFrom &&
      !(ca.copiedFrom && ca.copiedFrom.srcId === cb.copiedFrom.srcId && ca.copiedFrom.fields === cb.copiedFrom.fields) &&
      !isCellSubsetOfFields(ca, cb.copiedFrom.fields)) {
    return false;
  }
  if (cb.cwCopiedFrom && ca.meta && ca.meta.computedWrite) {
    const acf = ca.cwCopiedFrom;
    const bcf = cb.cwCopiedFrom;
    if (!acf || acf.srcId !== bcf.srcId ||
        (bcf.keyOwnOnly && !acf.keyOwnOnly) ||
        (bcf.nullProto && !acf.nullProto)) {
      return false;
    }
    if (acf.fields !== bcf.fields && !valueMapLeq(acf.fields, bcf.fields, db, ignoreAssumptions)) {
      return false;
    }
    if (acf.maybeAbsentFields) {
      for (const k of acf.maybeAbsentFields) {
        if (!(bcf.maybeAbsentFields && bcf.maybeAbsentFields.has(k))) return false;
      }
    }
  }
  if (cb.builtinBase && ca.builtinBase !== cb.builtinBase) return false;
  if (ca.protoUnknown && !cb.protoUnknown) return false;
  if (ca.protoUnknown && ca.protoMayHaveAccessors !== false && cb.protoMayHaveAccessors === false) return false;
  if (cb.nullProto && !ca.nullProto) return false;
  if (!(!ca.protoUnknown && !cb.protoUnknown && !ca.protos && !cb.protos &&
      ca.proto === cb.proto && !!ca.nullProto === !!cb.nullProto)) {
    const pa = cellProtos(ca);
    const pb = cellProtos(cb);
    const aDefault = pa.length === 0 && !ca.protoUnknown;
    const bDefault = pb.length === 0 && !cb.protoUnknown;
    const defB = bDefault ? defaultBuiltinProtoOfCell(cb) : null;
    if (aDefault && !bDefault && !cb.protoUnknown) {
      const defA = defaultBuiltinProtoOfCell(ca);
      if (!defA || !cellHasProto(cb, defA)) return false;
    }
    for (let i = 0; i < pa.length; i++) {
      if (!cellHasProto(cb, pa[i]) && !(bDefault && defB && pa[i] === defB)) return false;
    }
  }
  if (cb.frozen && !ca.frozen) return false;
  if (cb.sealed && !ca.sealed) return false;
  if (cb.nonExtensible && !ca.nonExtensible) return false;
  if (cb.denseUpToLength && !ca.denseUpToLength) return false;
  const fa = ca.fields;
  if (cb.nonWritable) {
    for (const k of cb.nonWritable) {
      if (!(ca.nonWritable && ca.nonWritable.has(k)) &&
          fa && Object.prototype.hasOwnProperty.call(fa, k)) {
        return false;
      }
    }
  }
  if (cb.nonConfig) {
    for (const k of cb.nonConfig) {
      if (!(ca.nonConfig && ca.nonConfig.has(k)) &&
          fa && Object.prototype.hasOwnProperty.call(fa, k)) {
        return false;
      }
    }
  }
  if (cb.nonEnum) {
    for (const k of cb.nonEnum) {
      if (!(ca.nonEnum && ca.nonEnum.has(k)) &&
          fa && Object.prototype.hasOwnProperty.call(fa, k)) {
        return false;
      }
    }
  }
  if (cb.nonEnumSymbols) {
    for (const k of cb.nonEnumSymbols) {
      if (!(ca.nonEnumSymbols && ca.nonEnumSymbols.has(k)) &&
          (hasOwnProp(ca.symbols, k) || hasOwnProp(ca.symbolGetters, k) || hasOwnProp(ca.symbolSetters, k))) {
        return false;
      }
    }
  }
  if (cb.absentOwn) {
    for (const k of cb.absentOwn) {
      if (!(ca.absentOwn && ca.absentOwn.has(k))) return false;
    }
  }
  const trackEntries = MAYBE_ABSENT_ENTRY_KINDS.has(ca.kind) || MAYBE_ABSENT_ENTRY_KINDS.has(cb.kind);
  if (trackEntries) {
    if (ca.maybeAbsentEntries) {
      for (const k of ca.maybeAbsentEntries) {
        if (hasOwnProp(ca.entries, k) && !(cb.maybeAbsentEntries && cb.maybeAbsentEntries.has(k))) {
          return false;
        }
      }
    }
    if (cb.entries) {
      for (const k in cb.entries) {
        if (!hasOwnProp(ca.entries, k) && !(cb.maybeAbsentEntries && cb.maybeAbsentEntries.has(k))) {
          return false;
        }
      }
    }
  }
  const trackFields = !ca.isDomCell && !cb.isDomCell &&
    (MAYBE_ABSENT_FIELD_KINDS.has(ca.kind) || MAYBE_ABSENT_FIELD_KINDS.has(cb.kind));
  if (trackFields && !(ca.fields === cb.fields && !ca.maybeAbsentFields && !cb.maybeAbsentFields)) {
    const isArr = ca.kind === 'Array' || cb.kind === 'Array';
    if (ca.maybeAbsentFields) {
      for (const k of ca.maybeAbsentFields) {
        if (hasOwnProp(ca.fields, k) && !(cb.maybeAbsentFields && cb.maybeAbsentFields.has(k))) {
          return false;
        }
      }
    }
    if (cb.fields && ca.fields !== cb.fields) {
      const fDiffKeys = ca.fields ? findFieldMapDiffKeys(ca.fields, cb.fields) : null;
      if (fDiffKeys !== null) {
        for (let di = 0; di < fDiffKeys.length; di++) {
          const k = fDiffKeys[di];
          if (isArr && k === 'length') continue;
          if (!hasOwnProp(cb.fields, k)) continue;
          if (!cellHasOwnField(ca, k) && !(cb.maybeAbsentFields && cb.maybeAbsentFields.has(k))) {
            return false;
          }
        }
      } else {
        for (const k in cb.fields) {
          if (isArr && k === 'length') continue;
          if (!cellHasOwnField(ca, k) && !(cb.maybeAbsentFields && cb.maybeAbsentFields.has(k))) {
            return false;
          }
        }
      }
    }
  }
  for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
    const mName = CELL_VALUE_MAPS[mi];
    if (mName === 'meta') {
      const ma = ca.meta;
      const mb = cb.meta;
      const aUnboundedProto = !!(ca.protoUnknown && !(ma && hasOwnProp(ma, 'protoOpaque')));
      const bUnboundedProto = !!(cb.protoUnknown && !(mb && hasOwnProp(mb, 'protoOpaque')));
      if (aUnboundedProto && !bUnboundedProto) return false;
      const aUnboundedCw = !!(ma && hasOwnProp(ma, 'computedWrite') && !hasOwnProp(ma, 'cwSpecialTracked'));
      const bUnboundedCw = !!(mb && hasOwnProp(mb, 'computedWrite') && !hasOwnProp(mb, 'cwSpecialTracked'));
      if (aUnboundedCw && !bUnboundedCw) return false;
      const aUnboundedCwCall = !!(ma && hasOwnProp(ma, 'computedWrite') && !hasOwnProp(ma, 'cwCallableTracked'));
      const bUnboundedCwCall = !!(mb && hasOwnProp(mb, 'computedWrite') && !hasOwnProp(mb, 'cwCallableTracked'));
      if (aUnboundedCwCall && !bUnboundedCwCall) return false;
      const aUnboundedCwKey = !!(ma && hasOwnProp(ma, 'computedWrite') && !hasOwnProp(ma, 'computedWriteKey'));
      const bUnboundedCwKey = !!(mb && hasOwnProp(mb, 'computedWrite') && !hasOwnProp(mb, 'computedWriteKey'));
      if (aUnboundedCwKey && !bUnboundedCwKey) return false;
      if (mb && (hasOwnProp(mb, 'splitSource') || hasOwnProp(mb, 'splitSep'))) {
        if (!ma || !hasOwnProp(ma, 'splitSource') || !hasOwnProp(ma, 'splitSep')) return false;
      }
      if (mb && hasOwnProp(mb, 'domSubtreeHtml') && (!ma || !hasOwnProp(ma, 'domSubtreeHtml'))) {
        return false;
      }
      if (mb && hasOwnProp(mb, 'domExactChildren') && (!ma || !hasOwnProp(ma, 'domExactChildren'))) {
        return false;
      }
      if (mb && hasOwnProp(mb, 'domExactTag') && (!ma || !hasOwnProp(ma, 'domExactTag'))) {
        return false;
      }
      if (mb) {
        for (const f in mb) {
          if (f.startsWith('sk:') && (!ma || !hasOwnProp(ma, f))) return false;
        }
      }
      if (ma && ma !== mb) {
        for (const f in ma) {
          if ((f === 'splitSource' || f === 'splitSep' || f === 'domSubtreeHtml' ||
               f === 'domExactChildren' || f === 'domExactTag' || f.startsWith('sk:')) &&
              (!mb || !hasOwnProp(mb, f))) {
            continue;
          }
          if (f === 'protoOpaque' && bUnboundedProto) continue;
          if ((f === 'cwSpecialTracked' || f === 'cwProto' || f === 'cwCtor' || f === 'cwPrototype') && bUnboundedCw) {
            continue;
          }
          if ((f === 'cwCallableTracked' || f === 'cwCallableKey') && bUnboundedCwCall) {
            continue;
          }
          if (f === 'computedWriteKey' && bUnboundedCwKey) {
            continue;
          }
          const va = ma[f] || bottom();
          const vb = (mb && mb[f]) || bottom();
          if (!leq(va, vb, db, null, ignoreAssumptions)) return false;
        }
      }
      continue;
    }
    if (!valueMapLeq(ca[mName], cb[mName], db, ignoreAssumptions)) return false;
  }
  return true;
}

// Strict equivalence of two abstract values for variant merging: requires
// both lattice equality AND identical symbolic formula so merging two
// variants never drops a distinct SMT expression.
function _isRedundantConstFormula(v, f) {
  return !!(f && v && v.kind === V.CONCRETE && !formulaHasSym(f));
}

function valueEquivalentForMerge(a, b) {
  if (a === b) return true;
  if (!a || !b) return (!a || a.kind === V.BOTTOM) && (!b || b.kind === V.BOTTOM);
  if (a.kind !== b.kind && a.kind !== V.DISJUNCT && b.kind !== V.DISJUNCT) return false;
  if (!equals(a, b)) return false;
  const fa = (a.formula && !_isRedundantConstFormula(a, a.formula)) ? a.formula : null;
  const fb = (b.formula && !_isRedundantConstFormula(b, b.formula)) ? b.formula : null;
  if (fa !== fb) {
    if (!fa || !fb) return false;
    if (!!fa.witnessOnly !== !!fb.witnessOnly) return false;
    const astA = SMT.astOf(fa);
    const astB = SMT.astOf(fb);
    if (!astA || !astB || !SMT.astEquals(astA, astB)) return false;
  }
  return true;
}

const _valMapEquivCache = new WeakMap();
const _valMapEquivAsmCache = new WeakMap();

function valueMapEquivalentForMerge(ma, mb, checkAssumptions) {
  if (ma === mb) return true;
  if (!ma && !mb) return true;
  const cacheable = !!(ma && mb && Object.isFrozen(ma) && Object.isFrozen(mb));
  const rootCache = checkAssumptions ? _valMapEquivAsmCache : _valMapEquivCache;
  if (cacheable) {
    const byB = rootCache.get(ma);
    if (byB) {
      const hit = byB.get(mb);
      if (hit !== undefined) return hit;
    }
  }
  let ok = true;
  const diffKeys = (ma && mb) ? findFieldMapDiffKeys(ma, mb) : null;
  if (diffKeys !== null) {
    for (let di = 0; di < diffKeys.length; di++) {
      const k = diffKeys[di];
      const hasA = Object.prototype.hasOwnProperty.call(ma, k);
      const hasB = Object.prototype.hasOwnProperty.call(mb, k);
      if (hasA !== hasB) { ok = false; break; }
      if (!hasA) continue;
      if (!valueEquivalentForMerge(ma[k], mb[k])) { ok = false; break; }
      if (checkAssumptions && !sameAssumptionIds(ma[k], mb[k])) { ok = false; break; }
    }
  } else {
    let cntA = 0;
    if (ma) {
      for (const k in ma) {
        if (!Object.prototype.hasOwnProperty.call(ma, k)) continue;
        cntA++;
        if (!mb || !Object.prototype.hasOwnProperty.call(mb, k)) { ok = false; break; }
        if (!valueEquivalentForMerge(ma[k], mb[k])) { ok = false; break; }
        if (checkAssumptions && !sameAssumptionIds(ma[k], mb[k])) { ok = false; break; }
      }
    }
    if (ok) {
      let cntB = 0;
      if (mb) {
        for (const k in mb) {
          if (Object.prototype.hasOwnProperty.call(mb, k)) cntB++;
        }
      }
      if (cntA !== cntB) ok = false;
    }
  }
  if (cacheable) {
    let byB = rootCache.get(ma);
    if (!byB) { byB = new WeakMap(); rootCache.set(ma, byB); }
    byB.set(mb, ok);
  }
  return ok;
}

const AUX_META_DOM_SUBTREE = 1;
const AUX_META_HAS_NON_WRITABLE = 2;
const AUX_META_IS_SUMMARY = 4;
const AUX_META_ARRAY_ANY = 8;
const AUX_META_LENGTH_SHRUNK = 16;
const AUX_META_ALL = 31;

const _cellCacheFpMemos = Array.from({ length: AUX_META_ALL + 1 }, () => new WeakMap());
const _cellStructCacheFpMemos = Array.from({ length: AUX_META_ALL + 1 }, () => new WeakMap());
const _cellsEquivCacheByMask = Array.from({ length: AUX_META_ALL + 1 }, () => new WeakMap());
const _cellStructEquivCacheByMask = Array.from({ length: AUX_META_ALL + 1 }, () => new WeakMap());
const _cellFieldsFpCacheByMask = Array.from({ length: AUX_META_ALL + 1 }, () => new WeakMap());
const _valueMapHashMemo = new WeakMap();

function fnvMixStr1(seed, s) {
  let h = seed >>> 0;
  for (let i = 0; i < s.length; i++) {
    h ^= s.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  return h;
}

function fnvMixStr2(seed, s) {
  let h = seed >>> 0;
  for (let i = 0; i < s.length; i++) {
    h = Math.imul(h ^ s.charCodeAt(i), 2246822519) >>> 0;
  }
  return h;
}

function mapEntryHash1Fp(k, vfp) {
  let h = fnvMixStr1(2166136261, k);
  h ^= 0x1d;
  h = Math.imul(h, 16777619) >>> 0;
  h = fnvMixStr1(h, vfp);
  h ^= h >>> 16;
  h = Math.imul(h, 0x85ebca6b) >>> 0;
  h ^= h >>> 13;
  return h >>> 0;
}

function mapEntryHash2Fp(k, vfp) {
  let h = fnvMixStr2(0x9e3779b9, k);
  h = Math.imul(h ^ 0x1d, 3266489917) >>> 0;
  h = fnvMixStr2(h, vfp);
  h ^= h >>> 15;
  h = Math.imul(h, 0xc2b2ae35) >>> 0;
  h ^= h >>> 16;
  return h >>> 0;
}

function valueMapHash(m) {
  if (!m) return null;
  const hit = _valueMapHashMemo.get(m);
  if (hit !== undefined) return hit;
  let count = 0;
  let h1 = 0;
  let h2 = 0;
  for (const k in m) {
    if (!Object.prototype.hasOwnProperty.call(m, k)) continue;
    const v = m[k];
    const vfp = v ? valueFingerprint(v, true) : '\x00';
    count++;
    h1 = (h1 + mapEntryHash1Fp(k, vfp)) >>> 0;
    h2 = (h2 + mapEntryHash2Fp(k, vfp)) >>> 0;
  }
  const res = { count, h1, h2 };
  if (Object.isFrozen(m)) _valueMapHashMemo.set(m, res);
  return res;
}

function setsEqualForCache(a, b) {
  if (a === b) return true;
  const sa = a ? a.size : 0;
  const sb = b ? b.size : 0;
  if (sa !== sb) return false;
  if (sa === 0) return true;
  for (const x of a) {
    if (!b.has(x)) return false;
  }
  return true;
}

function classChainCacheTag(cc) {
  if (cc == null) return cc === undefined ? 'u' : 'n';
  if (Array.isArray(cc)) return 'a:' + cc.join('\x1f');
  return 'p' + String(cc);
}

function setCacheTag(s) {
  if (!s) return '-';
  if (s.size === 0) return '0';
  if (s.size === 1) return '1:' + s.values().next().value;
  return s.size + ':' + Array.from(s).sort().join('\x1f');
}

function cellFlagsTag(c, skipIsSummary) {
  return (c.isDomCell ? 1 : 0) |
    ((!skipIsSummary && c.isSummary) ? 2 : 0) |
    (c.frozen ? 4 : 0) |
    (c.sealed ? 8 : 0) |
    (c.nonExtensible ? 16 : 0) |
    (c.protoUnknown ? 32 : 0) |
    (c.nullProto ? 64 : 0) |
    ((c.protoUnknown && c.protoMayHaveAccessors === false) ? 128 : 0) |
    (c.copiedFromBroken ? 256 : 0) |
    (c.copiedFrom ? 512 : 0) |
    (c.cwCopiedFrom ? (c.cwCopiedFrom.keyOwnOnly ? 1024 : 2048) : 0) |
    (c.cwCopiedFrom && c.cwCopiedFrom.nullProto ? 4096 : 0) |
    (c.denseUpToLength ? 8192 : 0) |
    (c.denseBounded ? 16384 : 0);
}

function cwCopiedFromCacheTag(cf) {
  if (!cf) return '';
  const fh = cf.fields ? valueMapHash(cf.fields) : null;
  const fTag = fh && fh.count > 0 ? (fh.count + ':' + fh.h1 + ':' + fh.h2) : '';
  return cf.srcId + '\x1e' + fTag + '\x1e' + setCacheTag(cf.maybeAbsentFields);
}

function cwCopiedFromEquivForCache(ca, cb) {
  if (ca === cb) return true;
  if (!ca || !cb) return false;
  if (ca.srcId !== cb.srcId ||
      !!ca.keyOwnOnly !== !!cb.keyOwnOnly ||
      !!ca.nullProto !== !!cb.nullProto) {
    return false;
  }
  if (!setsEqualForCache(ca.maybeAbsentFields, cb.maybeAbsentFields)) return false;
  const ma = ca.fields;
  const mb = cb.fields;
  if (ma === mb) return true;
  if (!ma || !mb) return false;
  const ha = valueMapHash(ma);
  const hb = valueMapHash(mb);
  if ((ha ? ha.count : 0) !== (hb ? hb.count : 0)) return false;
  if (!ha || ha.count === 0) return true;
  if (ha.h1 !== hb.h1 || ha.h2 !== hb.h2) return false;
  for (const k in ma) {
    if (!Object.prototype.hasOwnProperty.call(ma, k)) continue;
    if (!Object.prototype.hasOwnProperty.call(mb, k)) return false;
    const va = ma[k];
    const vb = mb[k];
    if (va === vb) continue;
    if ((va ? valueFingerprint(va, true) : '\x00') !== (vb ? valueFingerprint(vb, true) : '\x00')) {
      return false;
    }
  }
  return true;
}

function isDomSubtreeAuxMetaKey(k) {
  return k === 'domSubtreeHtml' || k === 'domChildCleared' || k === 'domSubtreeChildren' ||
    k === 'domExactChildren' || k === 'domExactTag';
}

function hasAnyDomSubtreeAuxMeta(m) {
  return !!(m && (
    Object.prototype.hasOwnProperty.call(m, 'domSubtreeHtml') ||
    Object.prototype.hasOwnProperty.call(m, 'domChildCleared') ||
    Object.prototype.hasOwnProperty.call(m, 'domSubtreeChildren') ||
    Object.prototype.hasOwnProperty.call(m, 'domExactChildren') ||
    Object.prototype.hasOwnProperty.call(m, 'domExactTag')
  ));
}

function cellCacheFingerprint(c, auxMetaMask) {
  if (!c) return '';
  const effMask = auxMetaMask === undefined ? AUX_META_ALL : auxMetaMask;
  let skipSummary = false;
  let skipDh = false;
  let skipNw = false;
  let skipAny = false;
  let skipLs = false;
  if (effMask !== AUX_META_ALL) {
    skipSummary = !(effMask & AUX_META_IS_SUMMARY) && !!c.isSummary;
    if (c.meta) {
      skipDh = !(effMask & AUX_META_DOM_SUBTREE) && hasAnyDomSubtreeAuxMeta(c.meta);
      skipNw = !(effMask & AUX_META_HAS_NON_WRITABLE) && Object.prototype.hasOwnProperty.call(c.meta, 'hasNonWritable');
      skipAny = !(effMask & AUX_META_ARRAY_ANY) && Object.prototype.hasOwnProperty.call(c.meta, 'any');
      skipLs = !(effMask & AUX_META_LENGTH_SHRUNK) && Object.prototype.hasOwnProperty.call(c.meta, 'lengthShrunk');
    }
  }
  const metaSkip = skipDh || skipNw || skipAny || skipLs;
  const memo = _cellCacheFpMemos[(skipDh ? AUX_META_DOM_SUBTREE : 0) | (skipNw ? AUX_META_HAS_NON_WRITABLE : 0) | (skipSummary ? AUX_META_IS_SUMMARY : 0) | (skipAny ? AUX_META_ARRAY_ANY : 0) | (skipLs ? AUX_META_LENGTH_SHRUNK : 0)];
  const hit = memo.get(c);
  if (hit !== undefined) return hit;
  const ps = cellProtos(c);
  let protoTag;
  if (ps.length === 0) {
    protoTag = '';
  } else if (ps.length === 1) {
    protoTag = ps[0] === null ? '\x00null' : String(ps[0]);
  } else {
    const arr = new Array(ps.length);
    for (let i = 0; i < ps.length; i++) arr[i] = ps[i] === null ? '\x00null' : String(ps[i]);
    arr.sort();
    protoTag = arr.join('\x1f');
  }
  const parts = [
    c.kind || '',
    c.typeName || '',
    c.builtinBase || '',
    classChainCacheTag(c.classChain),
    cellFlagsTag(c, skipSummary),
    c.copiedFrom ? c.copiedFrom.srcId : '',
    cwCopiedFromCacheTag(c.cwCopiedFrom),
    protoTag,
    setCacheTag(c.maybeAbsentFields),
    setCacheTag(c.maybeAbsentEntries),
    setCacheTag(c.absentOwn),
    setCacheTag(c.nonEnum),
    setCacheTag(c.nonEnumSymbols),
    setCacheTag(c.nonWritable),
    setCacheTag(c.nonConfig),
  ];
  for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
    const mName = CELL_VALUE_MAPS[mi];
    const m = c[mName];
    if (!m) { parts.push(''); continue; }
    const mh = (mName === 'meta' && metaSkip) ? metaMapHashFiltered(m, effMask) : valueMapHash(m);
    parts.push(mh.count === 0 ? '' : (mh.count + ':' + mh.h1 + ':' + mh.h2));
  }
  const fp = parts.join('\x1c');
  if (Object.isFrozen(c)) memo.set(c, fp);
  return fp;
}

function cellsEquivalentForCache(ca, cb, auxMetaMask) {
  if (ca === cb) return true;
  if (!ca || !cb) return false;
  const effMask = auxMetaMask === undefined ? AUX_META_ALL : auxMetaMask;
  const cacheable = Object.isFrozen(ca) && Object.isFrozen(cb);
  let rootCache = null;
  if (cacheable) {
    rootCache = _cellsEquivCacheByMask[effMask];
    if (rootCache) {
      const byB = rootCache.get(ca);
      if (byB) {
        const hit = byB.get(cb);
        if (hit !== undefined) return hit;
      }
    }
  }
  const ok = _cellsEquivalentForCacheCore(ca, cb, effMask);
  if (cacheable && rootCache) {
    let byB = rootCache.get(ca);
    if (!byB) { byB = new WeakMap(); rootCache.set(ca, byB); }
    byB.set(cb, ok);
  }
  return ok;
}

function _cellsEquivalentForCacheCore(ca, cb, effMask) {
  if (ca.kind !== cb.kind || ca.typeName !== cb.typeName || ca.builtinBase !== cb.builtinBase || !classChainsEqual(ca.classChain, cb.classChain)) {
    return false;
  }
  const skipSummary = !(effMask & AUX_META_IS_SUMMARY);
  if (cellFlagsTag(ca, skipSummary) !== cellFlagsTag(cb, skipSummary)) return false;
  if ((ca.copiedFrom || cb.copiedFrom) &&
      !(ca.copiedFrom && cb.copiedFrom &&
        ca.copiedFrom.srcId === cb.copiedFrom.srcId &&
        ca.copiedFrom.fields === cb.copiedFrom.fields)) {
    return false;
  }
  if ((ca.cwCopiedFrom || cb.cwCopiedFrom) && !cwCopiedFromEquivForCache(ca.cwCopiedFrom, cb.cwCopiedFrom)) {
    return false;
  }
  if (!cellProtosEqual(ca, cb)) return false;
  if (!setsEqualForCache(ca.maybeAbsentFields, cb.maybeAbsentFields)) return false;
  if (!setsEqualForCache(ca.maybeAbsentEntries, cb.maybeAbsentEntries)) return false;
  if (!setsEqualForCache(ca.absentOwn, cb.absentOwn)) return false;
  if (!setsEqualForCache(ca.nonEnum, cb.nonEnum)) return false;
  if (!setsEqualForCache(ca.nonEnumSymbols, cb.nonEnumSymbols)) return false;
  if (!setsEqualForCache(ca.nonWritable, cb.nonWritable)) return false;
  if (!setsEqualForCache(ca.nonConfig, cb.nonConfig)) return false;
  if (cellCacheFingerprint(ca, effMask) !== cellCacheFingerprint(cb, effMask)) return false;
  const skipDh = !(effMask & AUX_META_DOM_SUBTREE);
  const skipNw = !(effMask & AUX_META_HAS_NON_WRITABLE);
  const skipAny = !(effMask & AUX_META_ARRAY_ANY);
  const skipLs = !(effMask & AUX_META_LENGTH_SHRUNK);
  for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
    const mName = CELL_VALUE_MAPS[mi];
    const ma = ca[mName];
    const mb = cb[mName];
    if (ma === mb) continue;
    const isMeta = mName === 'meta' && (skipDh || skipNw || skipAny || skipLs);
    const ha = isMeta ? metaMapHashFiltered(ma, effMask) : valueMapHash(ma);
    const hb = isMeta ? metaMapHashFiltered(mb, effMask) : valueMapHash(mb);
    const caCount = ha ? ha.count : 0;
    const cbCount = hb ? hb.count : 0;
    if (caCount !== cbCount) return false;
    if (caCount === 0) continue;
    if (ha.h1 !== hb.h1 || ha.h2 !== hb.h2) return false;
    const diffKeys = (!isMeta && mName === 'fields') ? findFieldMapDiffKeys(ma, mb) : null;
    if (diffKeys !== null) {
      for (let di = 0; di < diffKeys.length; di++) {
        const k = diffKeys[di];
        const hasA = Object.prototype.hasOwnProperty.call(ma, k);
        const hasB = Object.prototype.hasOwnProperty.call(mb, k);
        if (hasA !== hasB) return false;
        if (!hasA) continue;
        const va = ma[k];
        const vb = mb[k];
        if (va === vb) continue;
        if ((va ? valueFingerprint(va, true) : '\x00') !== (vb ? valueFingerprint(vb, true) : '\x00')) {
          return false;
        }
      }
      continue;
    }
    for (const k in ma) {
      if (!Object.prototype.hasOwnProperty.call(ma, k)) continue;
      if (isMeta && ((skipDh && isDomSubtreeAuxMetaKey(k)) || (skipNw && k === 'hasNonWritable') || (skipAny && k === 'any') || (skipLs && k === 'lengthShrunk'))) continue;
      if (!Object.prototype.hasOwnProperty.call(mb, k)) return false;
      const va = ma[k];
      const vb = mb[k];
      if (va === vb) continue;
      if ((va ? valueFingerprint(va, true) : '\x00') !== (vb ? valueFingerprint(vb, true) : '\x00')) {
        return false;
      }
    }
  }
  return true;
}

function metaMapHashFiltered(m, auxMetaMask) {
  if (!m) return null;
  const base = valueMapHash(m);
  if (!base || auxMetaMask === AUX_META_ALL) return base;
  let count = base.count;
  let h1 = base.h1;
  let h2 = base.h2;
  let changed = false;
  const subKey = (key, val) => {
    const vfp = val ? valueFingerprint(val, true) : '\x00';
    count--;
    h1 = (h1 - mapEntryHash1Fp(key, vfp)) >>> 0;
    h2 = (h2 - mapEntryHash2Fp(key, vfp)) >>> 0;
    changed = true;
  };
  if (!(auxMetaMask & AUX_META_DOM_SUBTREE)) {
    if (Object.prototype.hasOwnProperty.call(m, 'domSubtreeHtml')) subKey('domSubtreeHtml', m.domSubtreeHtml);
    if (Object.prototype.hasOwnProperty.call(m, 'domChildCleared')) subKey('domChildCleared', m.domChildCleared);
    if (Object.prototype.hasOwnProperty.call(m, 'domSubtreeChildren')) subKey('domSubtreeChildren', m.domSubtreeChildren);
    if (Object.prototype.hasOwnProperty.call(m, 'domExactChildren')) subKey('domExactChildren', m.domExactChildren);
    if (Object.prototype.hasOwnProperty.call(m, 'domExactTag')) subKey('domExactTag', m.domExactTag);
  }
  if (!(auxMetaMask & AUX_META_HAS_NON_WRITABLE) && Object.prototype.hasOwnProperty.call(m, 'hasNonWritable')) {
    subKey('hasNonWritable', m.hasNonWritable);
  }
  if (!(auxMetaMask & AUX_META_ARRAY_ANY) && Object.prototype.hasOwnProperty.call(m, 'any')) {
    subKey('any', m.any);
  }
  if (!(auxMetaMask & AUX_META_LENGTH_SHRUNK) && Object.prototype.hasOwnProperty.call(m, 'lengthShrunk')) {
    subKey('lengthShrunk', m.lengthShrunk);
  }
  return changed ? { count, h1, h2 } : base;
}

function cellStructCacheFingerprint(c, auxMetaMask) {
  if (!c) return '';
  const effMask = auxMetaMask === undefined ? AUX_META_ALL : auxMetaMask;
  let skipSummary = false;
  let skipDh = false;
  let skipNw = false;
  const skipAnyFlag = !(effMask & AUX_META_ARRAY_ANY);
  const skipNwFlag = !(effMask & AUX_META_HAS_NON_WRITABLE);
  let skipAny = false;
  let skipLs = false;
  const hasSetNw = !!(c.nonWritable && c.nonWritable.size > 0);
  if (effMask !== AUX_META_ALL) {
    skipSummary = !(effMask & AUX_META_IS_SUMMARY) && !!c.isSummary;
    if (c.meta) {
      skipDh = !(effMask & AUX_META_DOM_SUBTREE) && hasAnyDomSubtreeAuxMeta(c.meta);
      skipNw = skipNwFlag && Object.prototype.hasOwnProperty.call(c.meta, 'hasNonWritable');
      skipAny = skipAnyFlag && Object.prototype.hasOwnProperty.call(c.meta, 'any');
      skipLs = !(effMask & AUX_META_LENGTH_SHRUNK) && Object.prototype.hasOwnProperty.call(c.meta, 'lengthShrunk');
    }
    if (!skipNw && skipNwFlag && hasSetNw) {
      skipNw = true;
    }
  }
  const metaSkip = skipDh || skipNw || skipAny || skipLs;
  const memo = _cellStructCacheFpMemos[(skipDh ? AUX_META_DOM_SUBTREE : 0) | (skipNw ? AUX_META_HAS_NON_WRITABLE : 0) | (skipSummary ? AUX_META_IS_SUMMARY : 0) | (skipAny ? AUX_META_ARRAY_ANY : 0) | (skipLs ? AUX_META_LENGTH_SHRUNK : 0)];
  const hit = memo.get(c);
  if (hit !== undefined) return hit;
  const ps = cellProtos(c);
  let protoTag;
  if (ps.length === 0) {
    protoTag = '';
  } else if (ps.length === 1) {
    protoTag = ps[0] === null ? '\x00null' : String(ps[0]);
  } else {
    const arr = new Array(ps.length);
    for (let i = 0; i < ps.length; i++) arr[i] = ps[i] === null ? '\x00null' : String(ps[i]);
    arr.sort();
    protoTag = arr.join('\x1f');
  }
  const parts = [
    c.kind || '',
    c.typeName || '',
    c.builtinBase || '',
    classChainCacheTag(c.classChain),
    cellFlagsTag(c, skipSummary),
    c.copiedFrom ? c.copiedFrom.srcId : '',
    cwCopiedFromCacheTag(c.cwCopiedFrom),
    protoTag,
    setCacheTag(c.maybeAbsentEntries),
    setCacheTag(c.nonEnumSymbols),
    (!skipNw && hasSetNw) ? setCacheTag(c.nonWritable) : '',
  ];
  for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
    const mName = CELL_VALUE_MAPS[mi];
    if (mName === 'fields') continue;
    const m = c[mName];
    if (!m) { parts.push(''); continue; }
    const mh = (mName === 'meta' && metaSkip) ? metaMapHashFiltered(m, effMask) : valueMapHash(m);
    parts.push(mh.count === 0 ? '' : (mh.count + ':' + mh.h1 + ':' + mh.h2));
  }
  const fp = parts.join('\x1c');
  if (Object.isFrozen(c)) memo.set(c, fp);
  return fp;
}

function cellStructEquivForFieldCache(ca, cb, auxMetaMask) {
  if (ca === cb) return true;
  if (!ca || !cb) return false;
  const effMask = auxMetaMask === undefined ? AUX_META_ALL : auxMetaMask;
  const cacheable = Object.isFrozen(ca) && Object.isFrozen(cb);
  let rootCache = null;
  if (cacheable) {
    rootCache = _cellStructEquivCacheByMask[effMask];
    if (rootCache) {
      const byB = rootCache.get(ca);
      if (byB) {
        const hit = byB.get(cb);
        if (hit !== undefined) return hit;
      }
    }
  }
  const ok = _cellStructEquivForFieldCacheCore(ca, cb, effMask);
  if (cacheable && rootCache) {
    let byB = rootCache.get(ca);
    if (!byB) { byB = new WeakMap(); rootCache.set(ca, byB); }
    byB.set(cb, ok);
  }
  return ok;
}

function _cellStructEquivForFieldCacheCore(ca, cb, effMask) {
  if (ca.kind !== cb.kind || ca.typeName !== cb.typeName ||
      ca.builtinBase !== cb.builtinBase || !classChainsEqual(ca.classChain, cb.classChain)) {
    return false;
  }
  const skipSummary = !(effMask & AUX_META_IS_SUMMARY);
  if (cellFlagsTag(ca, skipSummary) !== cellFlagsTag(cb, skipSummary)) return false;
  if ((ca.copiedFrom || cb.copiedFrom) &&
      !(ca.copiedFrom && cb.copiedFrom &&
        ca.copiedFrom.srcId === cb.copiedFrom.srcId &&
        ca.copiedFrom.fields === cb.copiedFrom.fields)) {
    return false;
  }
  if ((ca.cwCopiedFrom || cb.cwCopiedFrom) && !cwCopiedFromEquivForCache(ca.cwCopiedFrom, cb.cwCopiedFrom)) {
    return false;
  }
  if (!cellProtosEqual(ca, cb)) return false;
  if (!setsEqualForCache(ca.maybeAbsentEntries, cb.maybeAbsentEntries)) return false;
  if (!setsEqualForCache(ca.nonEnumSymbols, cb.nonEnumSymbols)) return false;
  const skipAny = !(effMask & AUX_META_ARRAY_ANY);
  const skipDh = !(effMask & AUX_META_DOM_SUBTREE);
  const skipNw = !(effMask & AUX_META_HAS_NON_WRITABLE);
  const skipLs = !(effMask & AUX_META_LENGTH_SHRUNK);
  if (!skipNw && !setsEqualForCache(ca.nonWritable, cb.nonWritable)) return false;
  if (cellStructCacheFingerprint(ca, effMask) !== cellStructCacheFingerprint(cb, effMask)) return false;
  for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
    const mName = CELL_VALUE_MAPS[mi];
    if (mName === 'fields') continue;
    const ma = ca[mName];
    const mb = cb[mName];
    if (ma === mb) continue;
    const isMeta = mName === 'meta' && (skipDh || skipNw || skipAny || skipLs);
    const ha = isMeta ? metaMapHashFiltered(ma, effMask) : valueMapHash(ma);
    const hb = isMeta ? metaMapHashFiltered(mb, effMask) : valueMapHash(mb);
    const caCount = ha ? ha.count : 0;
    const cbCount = hb ? hb.count : 0;
    if (caCount !== cbCount) return false;
    if (caCount === 0) continue;
    if (ha.h1 !== hb.h1 || ha.h2 !== hb.h2) return false;
    for (const k in ma) {
      if (!Object.prototype.hasOwnProperty.call(ma, k)) continue;
      if (isMeta && ((skipDh && isDomSubtreeAuxMetaKey(k)) || (skipNw && k === 'hasNonWritable') || (skipAny && k === 'any') || (skipLs && k === 'lengthShrunk'))) continue;
      if (!Object.prototype.hasOwnProperty.call(mb, k)) return false;
      const va = ma[k];
      const vb = mb[k];
      if (va === vb) continue;
      if ((va ? valueFingerprint(va, true) : '\x00') !== (vb ? valueFingerprint(vb, true) : '\x00')) {
        return false;
      }
    }
  }
  return true;
}

function cellFieldsCacheFingerprint(c, fieldNames, auxMetaMask) {
  if (!c) return '';
  const effMask = auxMetaMask === undefined ? AUX_META_ALL : auxMetaMask;
  const cacheable = Object.isFrozen(c) && Array.isArray(fieldNames) && Object.isFrozen(fieldNames);
  let rootCache = null;
  if (cacheable) {
    rootCache = _cellFieldsFpCacheByMask[effMask];
    if (rootCache) {
      const byFn = rootCache.get(c);
      if (byFn) {
        const hit = byFn.get(fieldNames);
        if (hit !== undefined) return hit;
      }
    }
  }
  const parts = [cellStructCacheFingerprint(c, effMask)];
  const flds = c.fields;
  const ma = c.maybeAbsentFields;
  const ao = c.absentOwn;
  const ne = c.nonEnum;
  const nw = c.nonWritable;
  const nc = c.nonConfig;
  for (let i = 0; i < fieldNames.length; i++) {
    const f = fieldNames[i];
    const flags =
      (ma && ma.has(f) ? 1 : 0) |
      (ao && ao.has(f) ? 2 : 0) |
      (ne && ne.has(f) ? 4 : 0) |
      (nw && nw.has(f) ? 8 : 0) |
      (nc && nc.has(f) ? 16 : 0);
    if (flds && Object.prototype.hasOwnProperty.call(flds, f)) {
      const v = flds[f];
      parts.push(flags + ':' + (v ? valueFingerprint(v, true) : '\x00'));
    } else {
      parts.push(flags + ':-');
    }
  }
  const fp = parts.join('\x1d');
  if (cacheable && rootCache) {
    let byFn = rootCache.get(c);
    if (!byFn) { byFn = new WeakMap(); rootCache.set(c, byFn); }
    byFn.set(fieldNames, fp);
  }
  return fp;
}

function cellsFieldsEquivForCache(ca, cb, fieldNames, auxMetaMask) {
  if (ca === cb) return true;
  if (!ca || !cb) return false;
  if (!cellStructEquivForFieldCache(ca, cb, auxMetaMask)) return false;
  const fa = ca.fields;
  const fb = cb.fields;
  const maA = ca.maybeAbsentFields;
  const maB = cb.maybeAbsentFields;
  const aoA = ca.absentOwn;
  const aoB = cb.absentOwn;
  const neA = ca.nonEnum;
  const neB = cb.nonEnum;
  const nwA = ca.nonWritable;
  const nwB = cb.nonWritable;
  const ncA = ca.nonConfig;
  const ncB = cb.nonConfig;
  for (let i = 0; i < fieldNames.length; i++) {
    const f = fieldNames[i];
    if (!!(maA && maA.has(f)) !== !!(maB && maB.has(f))) return false;
    if (!!(aoA && aoA.has(f)) !== !!(aoB && aoB.has(f))) return false;
    if (!!(neA && neA.has(f)) !== !!(neB && neB.has(f))) return false;
    if (!!(nwA && nwA.has(f)) !== !!(nwB && nwB.has(f))) return false;
    if (!!(ncA && ncA.has(f)) !== !!(ncB && ncB.has(f))) return false;
    const ha = !!(fa && Object.prototype.hasOwnProperty.call(fa, f));
    const hb = !!(fb && Object.prototype.hasOwnProperty.call(fb, f));
    if (ha !== hb) return false;
    if (ha) {
      const va = fa[f];
      const vb = fb[f];
      if (va !== vb && (va ? valueFingerprint(va, true) : '\x00') !== (vb ? valueFingerprint(vb, true) : '\x00')) {
        return false;
      }
    }
  }
  return true;
}

function buildCellFieldDeltaPatch(preCell, postCell) {
  if (!preCell || !postCell) return null;
  if (!cellStructEquivForFieldCache(preCell, postCell)) return null;
  if (!setsEqualForCache(preCell.nonEnum, postCell.nonEnum)) return null;
  if (!setsEqualForCache(preCell.nonWritable, postCell.nonWritable)) return null;
  if (!setsEqualForCache(preCell.nonConfig, postCell.nonConfig)) return null;
  const preF = preCell.fields || null;
  const postF = postCell.fields || null;
  const preMa = preCell.maybeAbsentFields || null;
  const postMa = postCell.maybeAbsentFields || null;
  const preAo = preCell.absentOwn || null;
  const postAo = postCell.absentOwn || null;
  if (preF === postF && preMa === postMa && preAo === postAo) {
    return { entries: [], keys: [] };
  }
  const entries = [];
  const keys = [];
  const checkKey = (k, hadPre, hasPost) => {
    const preV = hadPre ? preF[k] : undefined;
    const postV = hasPost ? postF[k] : undefined;
    const preM = !!(preMa && preMa.has(k));
    const postM = !!(postMa && postMa.has(k));
    const preA = !!(preAo && preAo.has(k));
    const postA = !!(postAo && postAo.has(k));
    if (hadPre === hasPost && preV === postV && preM === postM && preA === postA) return;
    entries.push({ key: k, hasVal: hasPost, val: postV, ma: postM, ao: postA });
    keys.push(k);
  };
  // O(hops) parent-chain/LCA fast path: when `postF` and `preF` share a common
  // ancestor within `FIELD_PARENT_MAX_HOPS` single-key updates (`cellWithMap` /
  // `joinValueMap` / single-entry delta patches), only the keys along the chain
  // (plus any changed maybeAbsent/absentOwn flags) can possibly differ,
  // avoiding O(K) scans of 300+ field module/export objects.
  let chainKeys = null;
  if (postF === preF) {
    chainKeys = [];
  } else if (postF && preF) {
    chainKeys = findFieldMapDiffKeys(postF, preF);
  }
  if (chainKeys !== null) {
    let seenCand = null;
    const visitCand = (k) => {
      if (chainKeys.length > 1 || preMa !== postMa || preAo !== postAo) {
        if (!seenCand) seenCand = new Set();
        if (seenCand.has(k)) return;
        seenCand.add(k);
      }
      const hadPre = !!(preF && Object.prototype.hasOwnProperty.call(preF, k));
      const hasPost = !!(postF && Object.prototype.hasOwnProperty.call(postF, k));
      checkKey(k, hadPre, hasPost);
    };
    for (let i = chainKeys.length - 1; i >= 0; i--) visitCand(chainKeys[i]);
    if (preMa !== postMa) {
      if (preMa) for (const k of preMa) visitCand(k);
      if (postMa) for (const k of postMa) visitCand(k);
    }
    if (preAo !== postAo) {
      if (preAo) for (const k of preAo) visitCand(k);
      if (postAo) for (const k of postAo) visitCand(k);
    }
    return { entries, keys };
  }
  let seenExtra = null;
  if (postF) {
    for (const k in postF) {
      if (!Object.prototype.hasOwnProperty.call(postF, k)) continue;
      const hadPre = !!(preF && Object.prototype.hasOwnProperty.call(preF, k));
      checkKey(k, hadPre, true);
    }
  }
  if (preF && preF !== postF) {
    for (const k in preF) {
      if (!Object.prototype.hasOwnProperty.call(preF, k)) continue;
      if (postF && Object.prototype.hasOwnProperty.call(postF, k)) continue;
      checkKey(k, true, false);
    }
  }
  const checkFlagSet = (s) => {
    if (!s) return;
    for (const k of s) {
      if ((postF && Object.prototype.hasOwnProperty.call(postF, k)) ||
          (preF && Object.prototype.hasOwnProperty.call(preF, k))) continue;
      if (seenExtra && seenExtra.has(k)) continue;
      if (!seenExtra) seenExtra = new Set();
      seenExtra.add(k);
      checkKey(k, false, false);
    }
  };
  if (preMa !== postMa) {
    checkFlagSet(preMa);
    checkFlagSet(postMa);
  }
  if (preAo !== postAo) {
    checkFlagSet(preAo);
    checkFlagSet(postAo);
  }
  return { entries, keys };
}

function buildUwWriteDelta(preCell, postCell, uwWritesMap) {
  if (!postCell) {
    return uwWritesMap ? { isUwDelta: true, entries: [], keys: [] } : null;
  }
  if (!postCell.fields) return null;
  if (postCell.getters || postCell.setters || postCell.symbols ||
      postCell.symbolGetters || postCell.symbolSetters || postCell.entries ||
      postCell.maybeAbsentFields || postCell.absentOwn ||
      postCell.nonEnum || postCell.nonWritable || postCell.nonConfig ||
      postCell.protoUnknown || (postCell.protos && postCell.protos.length > 0)) {
    return null;
  }
  const preF = (preCell && preCell.fields) || null;
  const postF = postCell.fields;
  const preM = (preCell && preCell.meta) || null;
  const postM = postCell.meta || null;
  if (postM) {
    for (const mk in postM) {
      if (Object.prototype.hasOwnProperty.call(postM, mk) && !mk.startsWith('key:')) return null;
    }
  }
  if (preF) {
    for (const bk in preF) {
      if (Object.prototype.hasOwnProperty.call(preF, bk) &&
          !Object.prototype.hasOwnProperty.call(postF, bk)) {
        return null;
      }
    }
  }
  const entries = [];
  const keys = [];
  if (uwWritesMap) {
    // Verify no bucket outside uwWritesMap changed between preCell and postCell
    // (e.g. a recursion cutoff writing directly to dom:__untracked_writes__).
    for (const bk in postF) {
      if (!Object.prototype.hasOwnProperty.call(postF, bk)) continue;
      const preV = (preF && Object.prototype.hasOwnProperty.call(preF, bk)) ? preF[bk] : undefined;
      const postV = postF[bk];
      const mk = 'key:' + bk;
      const preK = (preM && Object.prototype.hasOwnProperty.call(preM, mk)) ? preM[mk] : undefined;
      const postK = (postM && Object.prototype.hasOwnProperty.call(postM, mk)) ? postM[mk] : undefined;
      if ((preV !== postV || preK !== postK) && !uwWritesMap.has(bk)) return null;
    }
    for (const [bk, info] of uwWritesMap) {
      if (!Object.prototype.hasOwnProperty.call(postF, bk)) continue;
      const hadPre = !!(preF && Object.prototype.hasOwnProperty.call(preF, bk));
      if (!hadPre) {
        // Bucket was absent before the call: postF[bk] is 100% pure write from this exit path.
        const mk = 'key:' + bk;
        const postK = (postM && Object.prototype.hasOwnProperty.call(postM, mk)) ? postM[mk] : info.keyMeta;
        entries.push({ key: bk, hasVal: true, val: postF[bk], keyMeta: postK });
      } else {
        // Bucket already existed before the call: use pure callee write from uwWritesMap
        // so neither preCell values mix into the delta nor subsumed writes get dropped.
        entries.push({ key: bk, hasVal: true, val: info.val, keyMeta: info.keyMeta });
      }
      keys.push(bk);
    }
    return { isUwDelta: true, entries, keys };
  }
  for (const bk in postF) {
    if (!Object.prototype.hasOwnProperty.call(postF, bk)) continue;
    const preV = (preF && Object.prototype.hasOwnProperty.call(preF, bk)) ? preF[bk] : undefined;
    const postV = postF[bk];
    const mk = 'key:' + bk;
    const preK = (preM && Object.prototype.hasOwnProperty.call(preM, mk)) ? preM[mk] : undefined;
    const postK = (postM && Object.prototype.hasOwnProperty.call(postM, mk)) ? postM[mk] : undefined;
    if (preV === postV && preK === postK) continue;
    entries.push({ key: bk, hasVal: true, val: postV, keyMeta: postK });
    keys.push(bk);
  }
  return { isUwDelta: true, entries, keys };
}

function applyUwDeltaToCell(curCell, delta, typeDB) {
  const curF = (curCell && curCell.fields) || null;
  const curM = (curCell && curCell.meta) || null;
  let nextFields = null;
  let nextMeta = null;
  for (let i = 0; i < delta.entries.length; i++) {
    const e = delta.entries[i];
    const bk = e.key;
    const hadCur = !!(curF && Object.prototype.hasOwnProperty.call(curF, bk));
    const curV = hadCur ? curF[bk] : undefined;
    const nextV = curV ? (curV === e.val ? curV : join(curV, e.val, typeDB)) : e.val;
    if (!hadCur || nextV !== curV) {
      if (!nextFields) nextFields = Object.assign(Object.create(null), curF);
      nextFields[bk] = nextV;
    }
    if (e.keyMeta !== undefined) {
      const mk = 'key:' + bk;
      const hadCurM = !!(curM && Object.prototype.hasOwnProperty.call(curM, mk));
      const curK = hadCurM ? curM[mk] : undefined;
      const nextK = curK ? (curK === e.keyMeta ? curK : join(curK, e.keyMeta, typeDB)) : e.keyMeta;
      if (!hadCurM || nextK !== curK) {
        if (!nextMeta) nextMeta = Object.assign(Object.create(null), curM);
        nextMeta[mk] = nextK;
      }
    }
  }
  if (!nextFields && !nextMeta) return curCell;
  const base = curCell
    ? Object.assign({}, curCell)
    : {
        kind: 'object',
        fields: Object.freeze(Object.create(null)),
        typeName: null,
        origin: null,
        isDomCell: true,
      };
  if (nextFields) base.fields = Object.freeze(nextFields);
  if (nextMeta) base.meta = Object.freeze(nextMeta);
  return Object.freeze(base);
}

function isPlainWidenedArrayCellForPushDelta(c) {
  if (!c || c.kind !== 'Array' || (c.typeName !== 'Array' && c.typeName !== null)) return false;
  if (c.getters || c.setters || c.symbols || c.symbolGetters || c.symbolSetters ||
      c.entries || (c.maybeAbsentFields && c.maybeAbsentFields.has('length')) ||
      c.maybeAbsentEntries || c.absentOwn ||
      c.nonEnum || c.nonEnumSymbols || c.nonWritable || c.nonConfig ||
      c.protoUnknown || c.copiedFrom || c.cwCopiedFrom ||
      c.denseBounded) {
    return false;
  }
  const m = c.meta;
  if (!m || !m.widened || m.widened.kind !== V.CONCRETE || m.widened.value !== true) return false;
  for (const mk in m) {
    if (!Object.prototype.hasOwnProperty.call(m, mk)) continue;
    if (mk !== 'any' && mk !== 'widened' && mk !== 'lengthShrunk') return false;
  }
  const f = c.fields;
  if (!f || !f.length) return false;
  return true;
}

function buildArrPushDelta(preCell, postCell, pushInfo, typeDB) {
  if (!pushInfo || !pushInfo.pushedVal) return null;
  if (!isPlainWidenedArrayCellForPushDelta(preCell) || !isPlainWidenedArrayCellForPushDelta(postCell)) {
    return null;
  }
  if (preCell.builtinBase !== postCell.builtinBase ||
      !!preCell.isSummary !== !!postCell.isSummary ||
      !!preCell.denseUpToLength !== !!postCell.denseUpToLength ||
      !setsEqualForCache(preCell.maybeAbsentFields, postCell.maybeAbsentFields) ||
      !classChainsEqual(preCell.classChain, postCell.classChain) ||
      !cellProtosEqual(preCell, postCell)) {
    return null;
  }
  const preLs = preCell.meta.lengthShrunk;
  const postLs = postCell.meta.lengthShrunk;
  if (preLs !== postLs &&
      (preLs ? valueFingerprint(preLs, true) : '\x00') !== (postLs ? valueFingerprint(postLs, true) : '\x00')) {
    return null;
  }
  const oldLo = pushInfo.oldLo;
  const pushedVal = pushInfo.pushedVal;
  const preAny = preCell.meta.any || null;
  const postAny = postCell.meta.any || null;
  const expectAny = preAny ? (preAny === pushedVal ? preAny : join(preAny, pushedVal, typeDB)) : pushedVal;
  if (!postAny || (postAny !== expectAny && valueFingerprint(postAny, true) !== valueFingerprint(expectAny, true))) {
    return null;
  }
  const preF = preCell.fields;
  const postF = postCell.fields;
  for (const fk in preF) {
    if (!Object.prototype.hasOwnProperty.call(preF, fk)) continue;
    if (fk === 'length') continue;
    if (!Object.prototype.hasOwnProperty.call(postF, fk)) return null;
    if (/^(?:0|[1-9]\d*)$/.test(fk)) {
      const idx = Number(fk);
      if (idx >= oldLo && idx < 0xffffffff) {
        const expV = preF[fk] === pushedVal ? preF[fk] : join(preF[fk], pushedVal, typeDB);
        const gotV = postF[fk];
        if (gotV !== expV && valueFingerprint(gotV, true) !== valueFingerprint(expV, true)) return null;
        continue;
      }
    }
    if (postF[fk] !== preF[fk]) return null;
  }
  for (const fk in postF) {
    if (!Object.prototype.hasOwnProperty.call(postF, fk)) continue;
    if (fk === 'length' || Object.prototype.hasOwnProperty.call(preF, fk)) continue;
    if (fk === '0' && oldLo === 0) {
      const gotV = postF['0'];
      if (gotV !== pushedVal && valueFingerprint(gotV, true) !== valueFingerprint(pushedVal, true)) return null;
      continue;
    }
    return null;
  }
  return Object.freeze({
    isArrPushDelta: true,
    oldLo,
    postTypeName: postCell.typeName,
    entries: Object.freeze([
      Object.freeze({ key: 'any', hasVal: true, val: pushedVal }),
      Object.freeze({ key: 'length', hasVal: true, val: postF.length }),
    ]),
    keys: Object.freeze(['length']),
  });
}

function applyArrPushDeltaToCell(curCell, delta, typeDB, isThrown) {
  if (!curCell || !delta || !delta.entries || delta.entries.length < 2) return curCell;
  const pushedVal = delta.entries[0].val;
  const postLen = delta.entries[1].val;
  const oldLo = delta.oldLo;
  const curF = curCell.fields || null;
  const curM = curCell.meta || null;
  let nextFields = null;
  const ensureFields = () => {
    if (!nextFields) nextFields = Object.assign(Object.create(null), curF);
    return nextFields;
  };
  if (curF) {
    for (const fk in curF) {
      if (!Object.prototype.hasOwnProperty.call(curF, fk) || fk === 'length') continue;
      if (/^(?:0|[1-9]\d*)$/.test(fk)) {
        const idx = Number(fk);
        if (idx >= oldLo && idx < 0xffffffff) {
          const curV = curF[fk];
          const jv = curV === pushedVal ? curV : join(curV, pushedVal, typeDB);
          if (jv !== curV) ensureFields()[fk] = jv;
        }
      }
    }
  }
  if (oldLo === 0 && !(curF && Object.prototype.hasOwnProperty.call(curF, '0'))) {
    ensureFields()['0'] = pushedVal;
  }
  const curLen = curF && curF.length;
  const nextLen = isThrown
    ? (curLen ? (curLen === postLen ? curLen : join(curLen, postLen, typeDB)) : postLen)
    : postLen;
  if (nextLen !== curLen) {
    ensureFields().length = nextLen;
  }
  let nextMeta = null;
  const curAny = curM && curM.any;
  const nextAny = curAny ? (curAny === pushedVal ? curAny : join(curAny, pushedVal, typeDB)) : pushedVal;
  if (nextAny !== curAny) {
    nextMeta = Object.assign(Object.create(null), curM);
    nextMeta.any = nextAny;
  }
  const typeChanged = !isThrown && delta.postTypeName !== undefined && curCell.typeName !== delta.postTypeName;
  if (!nextFields && !nextMeta && !typeChanged) return curCell;
  const out = Object.assign({}, curCell);
  if (typeChanged) out.typeName = delta.postTypeName;
  if (nextFields) {
    out.fields = Object.freeze(nextFields);
    if (out.copiedFrom) {
      delete out.copiedFrom;
      out.copiedFromBroken = true;
    }
  }
  if (nextMeta) out.meta = Object.freeze(nextMeta);
  return Object.freeze(out);
}

function buildRecencyJoinDelta(preCell, postCell, recInfo, typeDB) {
  if (!preCell || !postCell || !recInfo) return null;
  let summaryCell = recInfo.byPostCell ? recInfo.byPostCell.get(postCell) : undefined;
  if (!summaryCell && recInfo.exitSummaryCell) {
    summaryCell = recInfo.exitSummaryCell;
  }
  if (!summaryCell) return null;
  const expected = joinObject(preCell, summaryCell, null, null, { typeDB }, join);
  if (expected !== postCell && !cellsEquivalentForCache(expected, postCell)) {
    return null;
  }
  return Object.freeze({
    isRecencyJoinDelta: true,
    summaryCell,
    entries: Object.freeze([]),
    keys: Object.freeze([]),
  });
}

function buildFreshRecencyJoinDelta(freshCell) {
  if (!freshCell || freshCell.isSummary) return null;
  const summaryCell = Object.freeze(Object.assign({}, freshCell, { isSummary: true }));
  return Object.freeze({
    isRecencyJoinDelta: true,
    freshCell,
    summaryCell,
    entries: Object.freeze([]),
    keys: Object.freeze([]),
  });
}

function applyCellFieldDeltaPatch(curCell, delta, typeDB) {
  if (!delta) return curCell;
  if (delta.isRecencyJoinDelta && delta.summaryCell) {
    return curCell
      ? joinObject(curCell, delta.summaryCell, null, null, { typeDB }, join)
      : (delta.freshCell || delta.summaryCell);
  }
  if (!delta.entries || delta.entries.length === 0) return curCell;
  if (delta.isUwDelta) return applyUwDeltaToCell(curCell, delta, typeDB);
  if (delta.isArrPushDelta) return applyArrPushDeltaToCell(curCell, delta, typeDB, false);
  if (!curCell) return curCell;
  let nextFields = null;
  let nextMa = null;
  let nextAo = null;
  const curF = curCell.fields || null;
  const curMa = curCell.maybeAbsentFields || null;
  const curAo = curCell.absentOwn || null;
  for (let i = 0; i < delta.entries.length; i++) {
    const e = delta.entries[i];
    const k = e.key;
    const hadCur = !!(curF && Object.prototype.hasOwnProperty.call(curF, k));
    if (e.isJoinWrite) {
      const nextV = hadCur ? join(curF[k], e.val, typeDB) : e.val;
      if (!hadCur || nextV !== curF[k]) {
        if (!nextFields) nextFields = Object.assign(Object.create(null), curF);
        nextFields[k] = nextV;
      }
      if (!hadCur && !curCell.isDomCell) {
        const curM = !!(curMa && curMa.has(k));
        if (!curM) {
          if (!nextMa) nextMa = new Set(curMa || []);
          nextMa.add(k);
        }
        const curA = !!(curAo && curAo.has(k));
        if (curA) {
          if (!nextAo) nextAo = new Set(curAo || []);
          nextAo.delete(k);
        }
      }
      continue;
    }
    if (e.hasVal) {
      if (!hadCur || curF[k] !== e.val) {
        if (!nextFields) nextFields = Object.assign(Object.create(null), curF);
        nextFields[k] = e.val;
      }
    } else if (hadCur) {
      if (!nextFields) nextFields = Object.assign(Object.create(null), curF);
      delete nextFields[k];
    }
    const curM = !!(curMa && curMa.has(k));
    if (curM !== e.ma) {
      if (!nextMa) nextMa = new Set(curMa || []);
      if (e.ma) nextMa.add(k); else nextMa.delete(k);
    }
    const curA = !!(curAo && curAo.has(k));
    if (curA !== e.ao) {
      if (!nextAo) nextAo = new Set(curAo || []);
      if (e.ao) nextAo.add(k); else nextAo.delete(k);
    }
  }
  if (!nextFields && !nextMa && !nextAo) return curCell;
  const out = Object.assign({}, curCell);
  if (nextFields) {
    out.fields = Object.freeze(nextFields);
    if (curF && delta.entries.length === 1) {
      _cellFieldParent.set(out.fields, { prev: curF, key: delta.entries[0].key });
    }
    if (out.copiedFrom) {
      delete out.copiedFrom;
      out.copiedFromBroken = true;
    }
  }
  if (nextMa) {
    if (nextMa.size > 0) out.maybeAbsentFields = freezeSet(nextMa);
    else delete out.maybeAbsentFields;
  }
  if (nextAo) {
    if (nextAo.size > 0) out.absentOwn = freezeSet(nextAo);
    else delete out.absentOwn;
  }
  return Object.freeze(out);
}

function applyThrownFieldDeltaPatch(curCell, delta, typeDB) {
  if (!delta) {
    return { cell: curCell, weakened: false };
  }
  if (delta.isRecencyJoinDelta && delta.summaryCell) {
    const nextCell = curCell
      ? joinObject(curCell, delta.summaryCell, null, null, { typeDB }, join)
      : (delta.freshCell || delta.summaryCell);
    return { cell: nextCell, weakened: nextCell !== curCell };
  }
  if (!delta.entries || delta.entries.length === 0) {
    return { cell: curCell, weakened: false };
  }
  if (delta.isUwDelta) {
    const nextCell = applyUwDeltaToCell(curCell, delta, typeDB);
    return { cell: nextCell, weakened: nextCell !== curCell };
  }
  if (delta.isArrPushDelta) {
    const nextCell = applyArrPushDeltaToCell(curCell, delta, typeDB, true);
    return { cell: nextCell, weakened: nextCell !== curCell };
  }
  if (!curCell) {
    return { cell: curCell, weakened: false };
  }
  let nextFields = null;
  let nextMa = null;
  const curF = curCell.fields || null;
  const curMa = curCell.maybeAbsentFields || null;
  for (let i = 0; i < delta.entries.length; i++) {
    const e = delta.entries[i];
    const k = e.key;
    const sv = (curF && Object.prototype.hasOwnProperty.call(curF, k)) ? curF[k] : undefined;
    if (e.hasVal) {
      const tv = e.val;
      if (tv !== sv) {
        const jv = (sv && tv) ? join(sv, tv, typeDB) : (tv || sv);
        if (jv !== sv) {
          if (!nextFields) nextFields = Object.assign(Object.create(null), curF);
          nextFields[k] = jv;
        }
      }
      if (!sv && !(curMa && curMa.has(k))) {
        if (!nextMa) nextMa = new Set(curMa || []);
        nextMa.add(k);
      }
    } else if (sv !== undefined && !(curMa && curMa.has(k))) {
      if (!nextMa) nextMa = new Set(curMa || []);
      nextMa.add(k);
    }
    if (e.ma && !(curMa && curMa.has(k))) {
      if (!nextMa) nextMa = new Set(curMa || []);
      nextMa.add(k);
    }
  }
  if (!nextFields && !nextMa) return { cell: curCell, weakened: false };
  const out = Object.assign({}, curCell);
  if (nextFields) {
    out.fields = Object.freeze(nextFields);
    if (out.copiedFrom) {
      delete out.copiedFrom;
      out.copiedFromBroken = true;
    }
  }
  if (nextMa && nextMa.size > 0) out.maybeAbsentFields = freezeSet(nextMa);
  return { cell: Object.freeze(out), weakened: true };
}

module.exports = {
  OBJECT_PROTO_KEYS,
  KNOWN_PRIM_PROTO_PROPS,
  FN_PROTO_KEYS,
  CELL_VALUE_MAPS,
  cellMapGet,
  cellMeta,
  cellWithMap,
  getCellFieldParent,
  findFieldMapDiffKeys,
  cellWithMeta,
  cellDeleteMap,
  cellDeleteMeta,
  cellPatchMaps,
  cellProtos,
  cellProtoIds,
  applyProtoSet,
  cellProtosEqual,
  isCellSubsetOfFields,
  forEachCellValue,
  mapCellValues,
  isDomCellKey,
  withDomCell,
  cloneHeapCell,
  joinObject,
  widenObject,
  objectCellLeq,
  valueEquivalentForMerge,
  valueMapEquivalentForMerge,
  cellCacheFingerprint,
  cellsEquivalentForCache,
  cellStructCacheFingerprint,
  cellStructEquivForFieldCache,
  cellFieldsCacheFingerprint,
  cellsFieldsEquivForCache,
  buildCellFieldDeltaPatch,
  buildUwWriteDelta,
  buildArrPushDelta,
  buildRecencyJoinDelta,
  buildFreshRecencyJoinDelta,
  applyCellFieldDeltaPatch,
  applyThrownFieldDeltaPatch,
};

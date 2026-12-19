// domain/state.js — Abstract State construction, path-condition SMT algebra,
// state-level join/widen/leq, variant merging, and live-state subsumption.
//
// Pure functions; strictly iterative; zero catch clauses.

'use strict';

const {
  trieGet,
  trieForEachDiff,
  overlayEmpty,
  overlayFreeze,
  overlayChild,
  flushMutableOverlayInPlace,
  overlayToTrie,
  overlayGet,
  overlayGetRaw,
  overlayWithReadLog,
  overlaySet,
  overlayMergeMap,
  overlaysDelta,
} = require('./hamt.js');

const {
  V,
  labelsEqual,
  formulaHasSym,
  allTypeNames,
} = require('./product.js');

const {
  CELL_VALUE_MAPS,
  cellMeta,
  cellProtos,
  cellProtosEqual,
  isDomCellKey,
  cloneHeapCell,
  joinObject,
  objectCellLeq,
  valueEquivalentForMerge,
  valueMapEquivalentForMerge,
} = require('./heap.js');

const SMT = require('../smt.js');
const { bottom, concrete, opaque, interval, join, joinMany, widen, leq, disjunctVariants } = require('./value.js');

const EMPTY_EFFECTS = Object.freeze([]);
const EMPTY_ASSUMPTION_IDS = Object.freeze([]);
const EMPTY_CALL_STACK = Object.freeze([]);
const EMPTY_THROWS = Object.freeze({
  pending: null,
  definite: false,
  may: false,
});
const EPOCH_TOP = '*';
const MAX_EPOCH_SET = 16;
const GATHER_OPTS = Object.freeze({ preferSymbolic: true });

// --- Dynamic computed-index refinement helpers ----------------------------
//
// `state.dynIdx` maps canonical `(objRef, keyRef)` pairs (within the current
// function) to `{ val, objIds, regs, cells }`, recording the exact written or
// branch-narrowed value of `obj[key]` when ECMA-262 guarantees repeated reads
// with the same `(obj, key)` return the same value until `obj`, its prototype,
// an alias of `obj`, or `key` changes. Always `null` when empty (O(1) fast path).

const DYN_IDX_PRIM_TYPES = new Set([
  'String', 'Number', 'Boolean', 'BigInt', 'Symbol', 'null', 'undefined',
]);

function cellHasAccessors(cell) {
  if (!cell) return false;
  if (cell.getters && Object.keys(cell.getters).length > 0) return true;
  if (cell.setters && Object.keys(cell.setters).length > 0) return true;
  if (cell.symbolGetters && Object.keys(cell.symbolGetters).length > 0) return true;
  if (cell.symbolSetters && Object.keys(cell.symbolSetters).length > 0) return true;
  if (cell.meta && cell.meta.hasAccessor) return true;
  return false;
}

function cellHasNonWritable(cell) {
  if (!cell) return false;
  return !!(cell.frozen || cell.nonWritable ||
    (cell.nonWritableFields && cell.nonWritableFields.size > 0) ||
    (cell.meta && cell.meta.hasNonWritable));
}

function isPlainObjectInheritingObjProto(heap, val) {
  if (!val || val.kind === V.BOTTOM) return false;
  const vs = disjunctVariants(val);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind !== V.OBJECT || !v.objId || String(v.objId).startsWith('builtin:')) return false;
    const c = overlayGet(heap, v.objId);
    if (!c) return false;
    if (c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array' && c.kind !== 'array') return false;
    if (c.nullProto || c.protoUnknown) return false;
    const protos = cellProtos(c);
    for (let pi = 0; pi < protos.length; pi++) {
      const p = protos[pi];
      if (p !== 'builtin:Object.prototype' && p !== 'builtin:Array.prototype') return false;
    }
  }
  return true;
}

function isPlainNonArrayObject(heap, val) {
  if (!val || val.kind === V.BOTTOM) return false;
  const vs = disjunctVariants(val);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind !== V.OBJECT || !v.objId || String(v.objId).startsWith('builtin:')) return false;
    const c = overlayGet(heap, v.objId);
    if (!c) return false;
    if (c.kind !== 'Object' && c.kind !== 'object') return false;
    if (c.nullProto || c.protoUnknown) return false;
    const protos = cellProtos(c);
    for (let pi = 0; pi < protos.length; pi++) {
      if (protos[pi] !== 'builtin:Object.prototype') return false;
    }
    if (c.fields && (c.fields.valueOf || c.fields.toString)) return false;
    if (cellHasAccessors(c)) return false;
  }
  return true;
}

function valueCannotBeNumber(val) {
  if (!val || val.kind === V.BOTTOM) return false;
  const vs = disjunctVariants(val);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.CONCRETE) {
      if (typeof v.value === 'number') return false;
    } else if (v.kind === V.ONE_OF) {
      if (!Array.isArray(v.values) || v.values.length === 0) return false;
      for (let vi = 0; vi < v.values.length; vi++) {
        if (typeof v.values[vi] === 'number') return false;
      }
    } else if (v.kind === V.OBJECT || v.kind === V.CLOSURE || v.kind === V.BOUND_METHOD ||
               v.kind === V.STR_PATTERN || v.kind === V.KEY_LIST) {
      // Never a primitive number.
    } else if (v.kind === V.OPAQUE) {
      if (!v.typeName || v.typeName === 'Number') return false;
    } else {
      return false;
    }
  }
  return true;
}

function primitiveWrapperOfVariant(ov) {
  if (!ov) return null;
  if (ov.kind === V.STR_PATTERN) return 'String';
  if (ov.kind === V.INTERVAL) return 'Number';
  if (ov.kind === V.OPAQUE && !ov.domCell) {
    if (ov.typeName === 'String' || ov.typeName === 'string') return 'String';
    if (ov.typeName === 'Number' || ov.typeName === 'number') return 'Number';
    if (ov.typeName === 'Boolean' || ov.typeName === 'boolean') return 'Boolean';
    if (ov.typeName === 'Symbol' || ov.typeName === 'symbol') return 'Symbol';
    if (ov.typeName === 'BigInt' || ov.typeName === 'bigint') return 'BigInt';
  }
  const primOfRaw = (x) => {
    const t = typeof x;
    if (t === 'string') return 'String';
    if (t === 'number') return 'Number';
    if (t === 'boolean') return 'Boolean';
    if (t === 'symbol') return 'Symbol';
    if (t === 'bigint') return 'BigInt';
    return null;
  };
  if (ov.kind === V.CONCRETE) return primOfRaw(ov.value);
  if (ov.kind === V.ONE_OF && Array.isArray(ov.values) && ov.values.length > 0) {
    const w0 = primOfRaw(ov.values[0]);
    if (!w0) return null;
    for (let i = 1; i < ov.values.length; i++) {
      if (primOfRaw(ov.values[i]) !== w0) return null;
    }
    return w0;
  }
  return null;
}

// Compute canonical `(dynKey, objIds, regs, cells)` for a computed-index
// access `obj[key]` iff ECMA-262 guarantees pure deterministic `ToPropertyKey`,
// an ordinary extensible Object/Array receiver with no custom accessors or
// user-modified prototypes, and (when `forWrite` is true) that reading `obj[key]`
// immediately after `obj[key] = writeVal` yields `storeVal` on normal completion.
function dynIdxKeyAndMeta(ctx, state, objVal, keyVal, objRef, keyRef, forWrite, writeVal, prevDynVal, defineOwnOnly, prevCoveredObjIds) {
  if (!state || !state.heap || !objVal || !keyVal || !objRef || !keyRef) return null;
  const objProtoCell = overlayGet(state.heap, 'builtin:Object.prototype');
  if (cellHasAccessors(objProtoCell)) return null;
  if (forWrite && !defineOwnOnly && cellHasNonWritable(objProtoCell)) {
    return null;
  }
  const arrProtoCell = overlayGet(state.heap, 'builtin:Array.prototype');
  if (cellHasAccessors(arrProtoCell)) return null;
  if (arrProtoCell && (arrProtoCell.protoUnknown ||
      cellProtos(arrProtoCell).some(p => p !== null && p !== 'builtin:Object.prototype'))) {
    return null;
  }
  if (forWrite && !defineOwnOnly && cellHasNonWritable(arrProtoCell)) {
    return null;
  }

  // 1. Key must be definitely primitive so ToPropertyKey is pure & deterministic.
  const kvs = disjunctVariants(keyVal);
  if (kvs.length === 0) return null;
  let keyMayBeProto = false;
  let keyMayBeLength = false;
  for (let i = 0; i < kvs.length; i++) {
    const kv = kvs[i];
    if (!kv || kv.kind === V.BOTTOM) continue;
    if (kv.kind === V.CONCRETE) {
      if (kv.value !== null && (typeof kv.value === 'object' || typeof kv.value === 'function')) return null;
      const ks = String(kv.value);
      if (ks === '__proto__') keyMayBeProto = true;
      if (ks === 'length') keyMayBeLength = true;
    } else if (kv.kind === V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
      for (let vi = 0; vi < kv.values.length; vi++) {
        const x = kv.values[vi];
        if (x !== null && (typeof x === 'object' || typeof x === 'function')) return null;
        const ks = String(x);
        if (ks === '__proto__') keyMayBeProto = true;
        if (ks === 'length') keyMayBeLength = true;
      }
    } else if (kv.kind === V.INTERVAL) {
      // Numbers never stringify to '__proto__' or 'length'.
    } else if (kv.kind === V.STR_PATTERN) {
      keyMayBeProto = true;
      keyMayBeLength = true;
    } else if (kv.kind === V.OPAQUE && kv.typeName && DYN_IDX_PRIM_TYPES.has(kv.typeName)) {
      if (kv.typeName === 'String') {
        if (!(kv.sanitizedFor && (kv.sanitizedFor.has('!__proto__') || kv.sanitizedFor.has('num')))) {
          keyMayBeProto = true;
        }
        if (!(kv.sanitizedFor && kv.sanitizedFor.has('num'))) {
          keyMayBeLength = true;
        }
      }
    } else {
      return null;
    }
  }

  // 2. Collect ordinary Object/Array heap cell(s) with no custom accessors,
  //    immutable flags (for writes), or non-builtin prototypes. Any non-ordinary
  //    variants (Opaque, Proxy, getter objects, primitives on write) are left
  //    uncovered so `applyGetIndex` always re-evaluates them fresh (100% sound
  //    even for stateful getters or opaque receivers) while covered ordinary
  //    objects retain precise computed-index refinements.
  const ovs = disjunctVariants(objVal);
  if (ovs.length === 0) return null;
  const coveredObjIds = [];
  const extraProtoObjIds = [];
  let hasArray = false;
  let preservedPrimWrite = false;
  let uncoveredCount = 0;
  for (let i = 0; i < ovs.length; i++) {
    const ov = ovs[i];
    if (!ov || ov.kind === V.BOTTOM) continue;
    if (ov.kind === V.CONCRETE && (ov.value === null || ov.value === undefined)) {
      // Nullish receivers throw TypeError on property access and cannot reach
      // normal completion, so they do not make the covered set partial.
      continue;
    }
    // ECMA-262 §6.1 / §10.1.8 / §6.2.5.6 (PutValue): pure property reads on
    // primitive scalars are referentially transparent when `<Prim>.prototype`
    // carries no custom accessors or non-standard prototype. On property writes
    // (`forWrite`), primitives are immutable (PutValue either throws TypeError
    // in strict mode or discards the temporary wrapper in sloppy mode), so if
    // the prior `dynIdx` entry already bounded `prim:<Prim>` with `prevDynVal`,
    // keeping `prim:<Prim>` covered and joining `prevDynVal` into `storeVal`
    // remains 100% sound.
    const primW = primitiveWrapperOfVariant(ov);
    if (primW) {
      const covId = 'prim:' + primW;
      const canCoverPrim = !forWrite ||
        (prevDynVal && Array.isArray(prevCoveredObjIds) && prevCoveredObjIds.indexOf(covId) !== -1);
      if (canCoverPrim) {
        const primProtoId = 'builtin:' + primW + '.prototype';
        const primProtoCell = overlayGet(state.heap, primProtoId);
        const primProtoBad = cellHasAccessors(primProtoCell) ||
          (primProtoCell && (primProtoCell.protoUnknown ||
            cellProtos(primProtoCell).some(p => p !== null && p !== 'builtin:Object.prototype')));
        if (!primProtoBad) {
          if (coveredObjIds.indexOf(covId) === -1) coveredObjIds.push(covId);
          if (extraProtoObjIds.indexOf(primProtoId) === -1) extraProtoObjIds.push(primProtoId);
          if (forWrite) preservedPrimWrite = true;
          continue;
        }
      }
    }
    // ECMA-262 §20.1.2 / §10.1.6.3: `%Object%` is an ordinary function object
    // with no accessors unless mutated on `dom:global:Object` or
    // `Function.prototype`. Pure reads (`!forWrite`) are referentially
    // transparent, and `Object.defineProperty(Object, k, { value: v })`
    // (`defineOwnOnly`) either throws TypeError (e.g. non-configurable
    // `Object.prototype`) or establishes own data property `Object[k] === v`.
    // Sloppy-mode `Object[k] = v` (`forWrite && !defineOwnOnly`) is excluded
    // because assigning to non-writable `Object.prototype` silently fails.
    if (ov.kind === V.OPAQUE && ov.typeName === 'GlobalObjectCtor' &&
        (!forWrite || defineOwnOnly)) {
      const fnProtoCell = overlayGet(state.heap, 'builtin:Function.prototype');
      const gCell = overlayGet(state.heap, 'dom:global:Object');
      const fnProtoBad = cellHasAccessors(fnProtoCell) ||
        (fnProtoCell && (fnProtoCell.protoUnknown ||
          cellProtos(fnProtoCell).some(p => p !== null && p !== 'builtin:Object.prototype')));
      const gCellBad = cellHasAccessors(gCell) ||
        (gCell && (gCell.protoUnknown || cellProtos(gCell).length > 0));
      if (!fnProtoBad && !gCellBad) {
        const covId = 'ctor:GlobalObjectCtor';
        if (coveredObjIds.indexOf(covId) === -1) coveredObjIds.push(covId);
        if (extraProtoObjIds.indexOf('dom:global:Object') === -1) extraProtoObjIds.push('dom:global:Object');
        if (extraProtoObjIds.indexOf('builtin:Function.prototype') === -1) extraProtoObjIds.push('builtin:Function.prototype');
        if (extraProtoObjIds.indexOf('dom:__untracked_writes__') === -1) extraProtoObjIds.push('dom:__untracked_writes__');
        continue;
      }
    }
    if (ov.kind !== V.OBJECT || !ov.objId || String(ov.objId).startsWith('builtin:')) {
      uncoveredCount++;
      continue;
    }
    const cell = overlayGet(state.heap, ov.objId);
    if (!cell) { uncoveredCount++; continue; }
    const isObj = cell.kind === 'Object' || cell.kind === 'object';
    const isArr = cell.kind === 'Array' || cell.kind === 'array';
    if (!isObj && !isArr) { uncoveredCount++; continue; }
    if (cellHasAccessors(cell)) { uncoveredCount++; continue; }
    if (forWrite && !defineOwnOnly && (cell.frozen || cell.sealed || cell.nonExtensible || cell.nonWritable ||
        (cell.nonWritableFields && cell.nonWritableFields.size > 0) ||
        (cell.meta && cell.meta.hasNonWritable))) {
      uncoveredCount++;
      continue;
    }
    let badProto = false;
    const cellExtraProtos = [];
    if (forWrite && !defineOwnOnly) {
      if (cell.protoUnknown) { uncoveredCount++; continue; }
      // ECMA-262 §10.1.9.1 (OrdinarySetWithOwnDescriptor): writing `o[k] = v`
      // creates/updates own data property `o[k] = v` across custom prototypes
      // as long as no prototype in the [[Prototype]] chain is a Proxy, has an
      // unknown prototype, defines accessors, or has non-writable properties;
      // every traversed prototype is tracked in `cellExtraProtos` for invalidation.
      const seenProtos = new Set([ov.objId]);
      const pQueue = [];
      const initProtos = cellProtos(cell);
      for (let pi = 0; pi < initProtos.length; pi++) {
        const p = initProtos[pi];
        if (p !== null && p !== 'builtin:Object.prototype' && p !== 'builtin:Array.prototype' && !seenProtos.has(p)) {
          seenProtos.add(p);
          pQueue.push(p);
        }
      }
      for (let qi = 0; qi < pQueue.length; qi++) {
        const pid = pQueue[qi];
        const pc = overlayGet(state.heap, pid);
        if (!pc || pc.kind === 'Proxy' || pc.protoUnknown ||
            cellHasAccessors(pc) || cellHasNonWritable(pc)) {
          badProto = true;
          break;
        }
        cellExtraProtos.push(pid);
        const nextPs = cellProtos(pc);
        for (let npi = 0; npi < nextPs.length; npi++) {
          const np = nextPs[npi];
          if (np !== null && np !== 'builtin:Object.prototype' && np !== 'builtin:Array.prototype' && !seenProtos.has(np)) {
            seenProtos.add(np);
            pQueue.push(np);
          }
        }
      }
    } else {
      // ECMA-262 §10.1.8: OrdinaryGet is pure/referentially transparent across
      // custom prototypes as long as no object on the [[Prototype]] chain is a
      // Proxy, defines accessors, or has an opaque non-JSON prototype that may
      // hold accessors; every prototype cell is added to `objIds` so any
      // subsequent mutation to the chain invalidates the `dynIdx` entry.
      const seenProtos = new Set([ov.objId]);
      const pQueue = [];
      let sawAccessorFreeUnknown = false;
      const checkProtoUnknown = (c) => {
        if (!c.protoUnknown) return true;
        if (c.protoMayHaveAccessors !== false || (ctx && ctx._opaqueMetaMutated)) return false;
        sawAccessorFreeUnknown = true;
        return true;
      };
      if (!checkProtoUnknown(cell)) {
        badProto = true;
      } else {
        const initProtos = cellProtos(cell);
        for (let pi = 0; pi < initProtos.length; pi++) {
          const p = initProtos[pi];
          if (p !== null && p !== 'builtin:Object.prototype' && p !== 'builtin:Array.prototype' && !seenProtos.has(p)) {
            seenProtos.add(p);
            pQueue.push(p);
          }
        }
        for (let qi = 0; qi < pQueue.length; qi++) {
          const pid = pQueue[qi];
          const pc = overlayGet(state.heap, pid);
          if (!pc || pc.kind === 'Proxy' || cellHasAccessors(pc) || !checkProtoUnknown(pc)) {
            badProto = true;
            break;
          }
          cellExtraProtos.push(pid);
          const nextPs = cellProtos(pc);
          for (let npi = 0; npi < nextPs.length; npi++) {
            const np = nextPs[npi];
            if (np !== null && np !== 'builtin:Object.prototype' && np !== 'builtin:Array.prototype' && !seenProtos.has(np)) {
              seenProtos.add(np);
              pQueue.push(np);
            }
          }
        }
        if (!badProto && sawAccessorFreeUnknown) {
          cellExtraProtos.push('dom:__untracked_writes__');
        }
      }
    }
    if (badProto) { uncoveredCount++; continue; }
    if (isArr) hasArray = true;
    if (coveredObjIds.indexOf(ov.objId) === -1) coveredObjIds.push(ov.objId);
    for (let ei = 0; ei < cellExtraProtos.length; ei++) {
      if (extraProtoObjIds.indexOf(cellExtraProtos[ei]) === -1) extraProtoObjIds.push(cellExtraProtos[ei]);
    }
  }
  if (coveredObjIds.length === 0) return null;
  const objIds = coveredObjIds.slice();
  objIds.push('builtin:Object.prototype');
  if (hasArray) objIds.push('builtin:Array.prototype');
  for (let ei = 0; ei < extraProtoObjIds.length; ei++) {
    if (objIds.indexOf(extraProtoObjIds[ei]) === -1) objIds.push(extraProtoObjIds[ei]);
  }

  // 3. On write, ensure `__proto__` (Annex B setter) and `Array.length`
  //    (ECMA-262 §10.4.2.4) cannot silently coerce/fail and diverge from storeVal.
  let storeVal = writeVal;
  if (forWrite) {
    if (!writeVal || writeVal.kind === V.BOTTOM) return null;
    if (hasArray && keyMayBeLength && prevDynVal && valueCannotBeNumber(prevDynVal)) {
      // ECMA-262 §10.4.2.4: `Array.length` is always a number; a prior non-number
      // refinement on the same `(obj, key)` proves `(obj is Array && key === "length")`
      // is impossible on this path.
      keyMayBeLength = false;
    }
    if (!defineOwnOnly && keyMayBeProto && !isPlainObjectInheritingObjProto(state.heap, writeVal)) {
      return null;
    }
    if (hasArray && keyMayBeLength && !isPlainNonArrayObject(state.heap, writeVal)) {
      // ECMA-262 §10.4.2.4: assigning `arr["length"] = writeVal` either throws
      // RangeError or converts `writeVal` to a uint32 in [0, 2^32 - 1]; on all
      // other keys/receivers it stores `writeVal`. Joining `Interval(0, 0xFFFFFFFF)`
      // soundly bounds the post-write read without dropping `dynIdx`.
      storeVal = join(writeVal, interval(0, 0xFFFFFFFF, writeVal.provenance, writeVal.labels, true), ctx ? ctx.typeDB : null);
    }
    if (preservedPrimWrite && prevDynVal) {
      storeVal = join(storeVal, prevDynVal, ctx ? ctx.typeDB : null);
    }
  }

  const regs = [];
  const cells = [];
  const addRefCells = (ref) => {
    if (ref.cellId != null && cells.indexOf(ref.cellId) === -1) cells.push(ref.cellId);
    if (Array.isArray(ref.cellIds)) {
      for (let ci = 0; ci < ref.cellIds.length; ci++) {
        if (cells.indexOf(ref.cellIds[ci]) === -1) cells.push(ref.cellIds[ci]);
      }
    }
  };
  if (objRef.reg != null) regs.push(objRef.reg);
  addRefCells(objRef);
  if (keyRef.reg != null && regs.indexOf(keyRef.reg) === -1) regs.push(keyRef.reg);
  addRefCells(keyRef);
  return {
    dynKey: objRef.key + '\0' + keyRef.key,
    objIds,
    coveredObjIds,
    partial: uncoveredCount > 0,
    regs,
    cells,
    storeVal,
  };
}

// Compute the sound join of all OWN property values on plain object(s) and
// primitive scalars in `objVal` (excluding inherited Object.prototype members
// such as `__proto__` / `constructor`), used when `Object.hasOwn(obj, k)` /
// `Object.prototype.hasOwnProperty.call(obj, k)` is proven true (ECMA-262
// §20.1.3.2 & §10.4.3). Returns `null` when own values cannot be bounded
// (e.g. opaque/unknown source or getters).
function collectOwnObjectValues(state, objVal, db) {
  if (!state || !state.heap || !objVal) return null;
  const ovs = disjunctVariants(objVal);
  if (ovs.length === 0) return null;
  const collected = [];
  for (let i = 0; i < ovs.length; i++) {
    const ov = ovs[i];
    if (!ov || ov.kind === V.BOTTOM) continue;
    if (ov.kind === V.CONCRETE && (ov.value === null || ov.value === undefined)) {
      // ToObject(null/undefined) throws TypeError; contributes nothing on true branch.
      continue;
    }
    const primW = primitiveWrapperOfVariant(ov);
    if (primW) {
      if (primW === 'String') {
        // ECMA-262 §10.4.3 StringGetOwnProperty: own keys are character indices
        // (1-char Strings carrying the string's labels) and `"length"` (uint32).
        collected.push(opaque(ov.assumptionIds || [], 'String', ov.provenance, ov.labels));
        collected.push(ov.kind === V.CONCRETE && typeof ov.value === 'string'
          ? concrete(ov.value.length, 'number', ov.provenance)
          : interval(0, Infinity, ov.provenance, undefined, true));
      }
      // Number / Boolean / Symbol / BigInt wrappers have zero own properties
      // (hasOwnProperty is always false), so they contribute nothing here.
      continue;
    }
    if (ov.kind !== V.OBJECT || !ov.objId || String(ov.objId).startsWith('builtin:')) return null;
    const cell = overlayGet(state.heap, ov.objId);
    if (!cell || (cell.kind !== 'Object' && cell.kind !== 'object')) return null;
    if (cellHasAccessors(cell)) return null;
    if (cellMeta(cell, 'opaqueSource') || cellMeta(cell, 'urlParamsBacked')) return null;
    if (cell.fields) {
      for (const k in cell.fields) {
        if (cell.fields[k]) collected.push(cell.fields[k]);
      }
    }
    const cw = cellMeta(cell, 'computedWrite');
    if (cw && cw.kind !== V.BOTTOM) collected.push(cw);
    const anyV = cellMeta(cell, 'any');
    if (anyV && anyV.kind !== V.BOTTOM) collected.push(anyV);
  }
  if (collected.length === 0) return bottom();
  return joinMany(collected, db);
}

function invalidateDynIdxForObj(dynIdx, objId) {
  if (!dynIdx || objId == null) return dynIdx || null;
  let next = null;
  let kept = 0;
  let dropped = false;
  for (const k in dynIdx) {
    const e = dynIdx[k];
    if ((e.objIds && e.objIds.indexOf(objId) !== -1) ||
        (e.cells && e.cells.indexOf(objId) !== -1)) {
      dropped = true;
      continue;
    }
    if (!next) next = Object.create(null);
    next[k] = e;
    kept++;
  }
  if (!dropped) return dynIdx;
  return kept > 0 ? Object.freeze(next) : null;
}

function invalidateDynIdxForHeap(dynIdx, oldHeap, newHeap) {
  if (!dynIdx || oldHeap === newHeap) return dynIdx || null;
  let next = null;
  let kept = 0;
  let dropped = false;
  for (const k in dynIdx) {
    const e = dynIdx[k];
    let dirty = false;
    if (e.objIds) {
      for (let i = 0; i < e.objIds.length; i++) {
        const id = e.objIds[i];
        if (overlayGetRaw(oldHeap, id) !== overlayGetRaw(newHeap, id)) {
          dirty = true;
          break;
        }
      }
    }
    if (!dirty && e.cells) {
      for (let i = 0; i < e.cells.length; i++) {
        const cid = e.cells[i];
        if (overlayGetRaw(oldHeap, cid) !== overlayGetRaw(newHeap, cid)) {
          dirty = true;
          break;
        }
      }
    }
    if (dirty) {
      dropped = true;
      continue;
    }
    if (!next) next = Object.create(null);
    next[k] = e;
    kept++;
  }
  if (!dropped) return dynIdx;
  return kept > 0 ? Object.freeze(next) : null;
}

function invalidateDynIdxForReg(dynIdx, reg) {
  if (!dynIdx || reg == null) return dynIdx || null;
  let next = null;
  let kept = 0;
  let dropped = false;
  for (const k in dynIdx) {
    const e = dynIdx[k];
    if (e.regs && e.regs.indexOf(reg) !== -1) {
      dropped = true;
      continue;
    }
    if (!next) next = Object.create(null);
    next[k] = e;
    kept++;
  }
  if (!dropped) return dynIdx;
  return kept > 0 ? Object.freeze(next) : null;
}

function sameStringArray(a, b) {
  if (a === b) return true;
  if (!a || !b || a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i] !== b[i]) return false;
  }
  return true;
}

function unionStringArray(a, b) {
  if (sameStringArray(a, b)) return a;
  if (!a || a.length === 0) return b || Object.freeze([]);
  if (!b || b.length === 0) return a;
  const out = a.slice();
  for (let i = 0; i < b.length; i++) {
    if (out.indexOf(b[i]) === -1) out.push(b[i]);
  }
  return Object.freeze(out);
}

function intersectStringArray(a, b) {
  if (sameStringArray(a, b)) return a;
  if (!a || a.length === 0 || !b || b.length === 0) return Object.freeze([]);
  const out = [];
  for (let i = 0; i < a.length; i++) {
    if (b.indexOf(a[i]) !== -1) out.push(a[i]);
  }
  return out.length === a.length ? a : Object.freeze(out);
}

function joinDynIdx(a, b, combine, db) {
  if (!a || !b) return null;
  if (a === b) return a;
  let out = null;
  let count = 0;
  let allSameA = true;
  for (const k in a) {
    if (!Object.prototype.hasOwnProperty.call(b, k)) { allSameA = false; continue; }
    const ea = a[k];
    const eb = b[k];
    if (ea === eb) {
      if (!out) out = Object.create(null);
      out[k] = ea;
      count++;
      continue;
    }
    if (!sameStringArray(ea.regs, eb.regs) || !sameStringArray(ea.cells, eb.cells)) {
      allSameA = false;
      continue;
    }
    const jCovered = intersectStringArray(ea.coveredObjIds, eb.coveredObjIds);
    if (!jCovered || jCovered.length === 0) {
      allSameA = false;
      continue;
    }
    const jv = combine(ea.val, eb.val, db);
    const jObjIds = unionStringArray(ea.objIds, eb.objIds);
    const jPartial = !!(ea.partial || eb.partial ||
      jCovered.length < (ea.coveredObjIds ? ea.coveredObjIds.length : 0) ||
      jCovered.length < (eb.coveredObjIds ? eb.coveredObjIds.length : 0));
    const jAlias = (ea.aliasReg && ea.aliasReg === eb.aliasReg) ? ea.aliasReg : null;
    const sameEntry = jv === ea.val && jObjIds === ea.objIds &&
      jCovered === ea.coveredObjIds && jPartial === !!ea.partial &&
      jAlias === (ea.aliasReg || null);
    if (!sameEntry) allSameA = false;
    if (!out) out = Object.create(null);
    out[k] = sameEntry ? ea : Object.freeze({
      val: jv,
      objIds: jObjIds,
      coveredObjIds: jCovered,
      partial: jPartial,
      regs: ea.regs,
      cells: ea.cells,
      aliasReg: jAlias,
    });
    count++;
  }
  if (count === 0) return null;
  return allSameA ? a : Object.freeze(out);
}

function dynIdxLeq(smaller, bigger, db, ignoreAssumptions) {
  if (!bigger) return true;
  if (!smaller) return false;
  if (smaller === bigger) return true;
  for (const k in bigger) {
    if (!Object.prototype.hasOwnProperty.call(smaller, k)) return false;
    const es = smaller[k];
    const eb = bigger[k];
    if (es === eb) continue;
    if (es.partial && !eb.partial) return false;
    if (eb.aliasReg && es.aliasReg !== eb.aliasReg) return false;
    if (eb.coveredObjIds) {
      if (!es.coveredObjIds || es.coveredObjIds.length < eb.coveredObjIds.length) return false;
      for (let i = 0; i < eb.coveredObjIds.length; i++) {
        if (es.coveredObjIds.indexOf(eb.coveredObjIds[i]) === -1) return false;
      }
    }
    if (!leq(es.val, eb.val, db, null, ignoreAssumptions)) return false;
  }
  return true;
}

function sameDynIdxKeys(a, b) {
  if (a === b) return true;
  if (!a || !b) return false;
  let na = 0;
  for (const k in a) {
    if (!Object.prototype.hasOwnProperty.call(b, k)) return false;
    na++;
  }
  let nb = 0;
  for (const k in b) nb++;
  return na === nb;
}

function setDynIdx(state, dynKey, entry) {
  if (!state || !dynKey || !entry) return state;
  const prev = state.dynIdx;
  const nextMap = Object.create(null);
  if (prev) {
    for (const k in prev) nextMap[k] = prev[k];
  }
  nextMap[dynKey] = Object.freeze({
    val: entry.val,
    objIds: Object.freeze(entry.objIds ? entry.objIds.slice() : []),
    coveredObjIds: Object.freeze(entry.coveredObjIds ? entry.coveredObjIds.slice() : []),
    partial: !!entry.partial,
    regs: Object.freeze(entry.regs ? entry.regs.slice() : []),
    cells: Object.freeze(entry.cells ? entry.cells.slice() : []),
    aliasReg: entry.aliasReg || null,
  });
  const frozenMap = Object.freeze(nextMap);
  if (!state._frozen) {
    state.dynIdx = frozenMap;
    return state;
  }
  return Object.freeze({
    regs: state.regs,
    heap: state.heap,
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    dynIdx: frozenMap,
    _frozen: true,
  });
}

// --- State construction & updates -----------------------------------------

function createState() {
  return Object.freeze({
    regs: overlayEmpty(),
    heap: overlayEmpty(),
    path: null,
    effects: EMPTY_EFFECTS,
    assumptionIds: EMPTY_ASSUMPTION_IDS,
    callStack: EMPTY_CALL_STACK,
    throws: EMPTY_THROWS,
    mutationEpoch: null,
    dynIdx: null,
    _frozen: true,
  });
}

function withHeap(state, newHeap) {
  const nextHeap = overlayFreeze(newHeap);
  return Object.freeze({
    regs: overlayFreeze(state.regs),
    heap: nextHeap,
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    dynIdx: invalidateDynIdxForHeap(state.dynIdx, state.heap, nextHeap),
    _frozen: true,
  });
}

function withPath(state, newPath) {
  return Object.freeze({
    regs: overlayFreeze(state.regs),
    heap: overlayFreeze(state.heap),
    path: newPath || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    dynIdx: state.dynIdx || null,
    _frozen: true,
  });
}

function pushCallStack(state, frame) {
  const next = state.callStack.concat([Object.freeze(frame)]);
  return Object.freeze({
    regs: overlayFreeze(state.regs),
    heap: overlayFreeze(state.heap),
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: Object.freeze(next),
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    dynIdx: state.dynIdx || null,
    _frozen: true,
  });
}

// D7 recursion guard: true iff any frame on the call stack cycles on
// `(funcId, recFp/argsFp)`, widened recursive params, opaque call-site, or
// heap-graph allocation-site cycle.
function callStackContains(state, frame) {
  if (!state.callStack || state.callStack.length === 0) return false;
  const fRec = frame.recFp || frame.argsFp;
  let seenSameFn = false;
  let seenRecursiveSameFn = false;
  let ancestorHasOpaqueArg = false;
  let ancestorHasUnboundedContainer = false;
  let sameRecFp = false;
  let widenedParamsMatch = false;
  let callSiteMatch = false;
  let ancestorObjIds = null;
  let ancestorObjSites = null;
  let ancestorNonEmptyObjSites = null;
  let ancestorIntrinsicIds = null;
  let ancestorPrimSlots = null;
  let ancestorArrSlots = null;
  let ancestorScalars = null;
  let ancestorCapFnIds = null;
  let ancestorArgFnIds = null;
  let rootHeap = null;
  for (let idx = 0; idx < state.callStack.length; idx++) {
    const f = state.callStack[idx];
    if (f.funcId !== frame.funcId) continue;
    if (!seenSameFn && f.rootHeap) rootHeap = f.rootHeap;
    seenSameFn = true;
    if (f.isRecursive) seenRecursiveSameFn = true;
    if (f.hasOpaqueArg) ancestorHasOpaqueArg = true;
    if (f.argObjIds && f.argObjIds.size > 0 && f.nonEmptyArgObjSites && f.nonEmptyArgObjSites.size === 0) {
      ancestorHasUnboundedContainer = true;
    }
    if ((f.recFp || f.argsFp) === fRec) sameRecFp = true;
    if (frame.widenedRec && f.widenedRec &&
        frame.recParamsFp != null && f.recParamsFp === frame.recParamsFp) {
      widenedParamsMatch = true;
    }
    if (frame.callSiteId != null && f.callSiteId === frame.callSiteId &&
        frame.hasOpaqueArg && f.hasOpaqueArg &&
        frame.concreteArgsKey === f.concreteArgsKey) {
      callSiteMatch = true;
    }
    if (f.argObjIds) {
      if (!ancestorObjIds) ancestorObjIds = new Set();
      for (const id of f.argObjIds) ancestorObjIds.add(id);
    }
    if (f.argObjSites) {
      if (!ancestorObjSites) ancestorObjSites = new Set();
      for (const s of f.argObjSites) ancestorObjSites.add(s);
    }
    if (f.nonEmptyArgObjSites) {
      if (!ancestorNonEmptyObjSites) ancestorNonEmptyObjSites = new Set();
      for (const s of f.nonEmptyArgObjSites) ancestorNonEmptyObjSites.add(s);
    }
    if (f.argIntrinsicIds) {
      if (!ancestorIntrinsicIds) ancestorIntrinsicIds = new Set();
      for (const id of f.argIntrinsicIds) ancestorIntrinsicIds.add(id);
    }
    if (Array.isArray(f.argPrimArrRoles)) {
      for (let ri = 0; ri < f.argPrimArrRoles.length; ri++) {
        if (f.argPrimArrRoles[ri] === 1) {
          if (!ancestorPrimSlots) ancestorPrimSlots = new Set();
          ancestorPrimSlots.add(ri);
        } else if (f.argPrimArrRoles[ri] === 2) {
          if (!ancestorArrSlots) ancestorArrSlots = new Set();
          ancestorArrSlots.add(ri);
        }
      }
    }
    if (f.argScalars) {
      if (!ancestorScalars) ancestorScalars = new Set();
      for (const s of f.argScalars) ancestorScalars.add(s);
    }
    if (f.capFnIds) {
      if (!ancestorCapFnIds) ancestorCapFnIds = new Set();
      for (const id of f.capFnIds) ancestorCapFnIds.add(id);
    }
    if (f.argFnIds) {
      if (!ancestorArgFnIds) ancestorArgFnIds = new Set();
      for (const id of f.argFnIds) ancestorArgFnIds.add(id);
    }
  }
  let hasFreshIntrinsic = false;
  if (frame.argIntrinsicIds && frame.argIntrinsicIds.size > 0) {
    for (const id of frame.argIntrinsicIds) {
      if (!ancestorIntrinsicIds || !ancestorIntrinsicIds.has(id)) { hasFreshIntrinsic = true; break; }
    }
  }
  const hasFreshCapScalar = !!frame.hasFreshCapScalar;
  if (sameRecFp && !hasFreshIntrinsic && !hasFreshCapScalar) return true;
  let hasScalarToArrayNorm = false;
  if (seenSameFn && !seenRecursiveSameFn && ancestorPrimSlots && Array.isArray(frame.argPrimArrRoles)) {
    for (let ri = 0; ri < frame.argPrimArrRoles.length; ri++) {
      if (frame.argPrimArrRoles[ri] === 2 && ancestorPrimSlots.has(ri) &&
          (!ancestorArrSlots || !ancestorArrSlots.has(ri))) {
        hasScalarToArrayNorm = true;
        break;
      }
    }
  }
  if (callSiteMatch && !hasFreshIntrinsic && !hasScalarToArrayNorm && !hasFreshCapScalar) return true;
  let hasFreshCapFn = false;
  if (frame.capFnIds && frame.capFnIds.size > 0) {
    for (const id of frame.capFnIds) {
      if (!ancestorCapFnIds || !ancestorCapFnIds.has(id)) { hasFreshCapFn = true; break; }
    }
  }
  if (widenedParamsMatch && !hasFreshCapFn && !hasFreshIntrinsic && !hasScalarToArrayNorm && !hasFreshCapScalar) return true;
  if (seenSameFn && ((frame.hasOpaqueArg && ancestorHasOpaqueArg) ||
      (frame.argObjIds && frame.argObjIds.size > 0 && ancestorObjIds))) {
    let hasFreshObj = false;
    let hasFreshPreExistingObj = false;
    if (frame.argObjIds && frame.argObjIds.size > 0) {
      for (const id of frame.argObjIds) {
        if (!ancestorObjIds || !ancestorObjIds.has(id)) {
          hasFreshObj = true;
          if (rootHeap && !(frame.nonEmptyArgObjSites && frame.nonEmptyArgObjSites.size === 0)) {
            const rc = overlayGetRaw(rootHeap, id);
            const rcLen = rc && rc.kind === 'Array' && rc.fields ? rc.fields.length : null;
            const rcUnboundedArr = !!(rcLen && (
              (rcLen.kind === V.CONCRETE && rcLen.value === 0) ||
              (rcLen.kind === V.INTERVAL && !Number.isFinite(rcLen.hi)) ||
              rcLen.kind === V.OPAQUE || rcLen.kind === V.TOP
            ));
            if (rc && !rcUnboundedArr && !cellMeta(rc, 'widened') && rc.fields && Object.keys(rc.fields).length > 0) {
              hasFreshPreExistingObj = true;
            }
          }
        }
      }
      const preExistingTreeStep = hasFreshPreExistingObj && !(frame.hasOpaqueArg && ancestorHasOpaqueArg);
      if (hasFreshObj && !preExistingTreeStep && (seenRecursiveSameFn || (frame.hasOpaqueArg && ancestorHasOpaqueArg) ||
          (ancestorHasUnboundedContainer && frame.nonEmptyArgObjSites && frame.nonEmptyArgObjSites.size === 0))) {
        // Once already inside a recursive activation of `funcId` (or re-entering
        // with opaque input alongside an opaque ancestor), only a *non-empty*
        // non-widened object argument from a genuinely new allocation site
        // represents new input structure to traverse; freshly allocated empty
        // output accumulators (`[]` / `{}` passed by mutually recursive parser
        // productions) carry no new input data and would otherwise explore all
        // K! grammar-rule permutations.
        const sites = frame.nonEmptyArgObjSites || frame.argObjSites;
        const ancSites = frame.nonEmptyArgObjSites ? ancestorNonEmptyObjSites : ancestorObjSites;
        if (sites) {
          let hasFreshSite = false;
          for (const s of sites) {
            if (!ancSites || !ancSites.has(s)) { hasFreshSite = true; break; }
          }
          if (!hasFreshSite) hasFreshObj = false;
        }
      }
    }
    if (!hasFreshObj) {
      let hasFreshScalar = false;
      if (frame.argScalars && frame.argScalars.size > 0) {
        for (const s of frame.argScalars) {
          if (!ancestorScalars || !ancestorScalars.has(s)) { hasFreshScalar = true; break; }
        }
      }
      let hasFreshArgFn = false;
      if (!hasFreshScalar && !hasFreshCapFn &&
          !(frame.hasOpaqueArg && ancestorHasOpaqueArg && seenRecursiveSameFn) &&
          frame.argFnIds && frame.argFnIds.size > 0) {
        for (const id of frame.argFnIds) {
          if (!ancestorArgFnIds || !ancestorArgFnIds.has(id)) { hasFreshArgFn = true; break; }
        }
      }
      if (!hasFreshScalar && !hasFreshCapFn && !hasFreshArgFn && !hasFreshIntrinsic && !hasScalarToArrayNorm && !hasFreshCapScalar) return true;
    }
  }
  return false;
}

// Produce a fresh callee state whose `regs` are empty and whose `heap`
// shares the caller's persistent HAMT root.
function createStateSharingHeap(callerState) {
  const sharedHeap = (callerState && callerState.heap)
    ? flushMutableOverlayInPlace(callerState.heap)
    : overlayEmpty();
  return Object.freeze({
    regs: overlayEmpty(),
    heap: sharedHeap,
    path: null,
    effects: EMPTY_EFFECTS,
    assumptionIds: EMPTY_ASSUMPTION_IDS,
    callStack: (callerState && callerState.callStack) || EMPTY_CALL_STACK,
    throws: EMPTY_THROWS,
    mutationEpoch: null,
    dynIdx: null,
    _frozen: true,
  });
}

function setReg(state, register, value) {
  if (!register) return state;
  if (!state._frozen) {
    state.regs.own.set(register, value);
    if (state.dynIdx) state.dynIdx = invalidateDynIdxForReg(state.dynIdx, register);
    return state;
  }
  const newRegs = overlaySet(state.regs, register, value);
  return Object.freeze({
    regs: newRegs,
    heap: state.heap,
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    dynIdx: invalidateDynIdxForReg(state.dynIdx, register),
    _frozen: true,
  });
}

function getReg(state, register) {
  if (!register) return bottom();
  return overlayGet(state.regs, register) || bottom();
}

// --- First-class exception & mutation-epoch state fields ------------------

function getThrows(state) {
  return (state && state.throws) || EMPTY_THROWS;
}

function pendingThrown(state) {
  const p = state && state.throws ? state.throws.pending : null;
  return (p && p.kind !== V.BOTTOM) ? p : null;
}

function isDefiniteThrow(state) {
  return !!(state && state.throws && state.throws.definite);
}

function mayThrow(state) {
  return !!(state && state.throws && state.throws.may);
}

function withThrows(state, nextThrows) {
  const t = nextThrows || EMPTY_THROWS;
  if ((state.throws || EMPTY_THROWS) === t) return state;
  if (!state._frozen) {
    state.throws = t;
    return state;
  }
  return Object.freeze({
    regs: state.regs,
    heap: state.heap,
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: t,
    mutationEpoch: state.mutationEpoch || null,
    dynIdx: state.dynIdx || null,
    _frozen: true,
  });
}

function clearThrows(state) {
  return withThrows(state, EMPTY_THROWS);
}

function addPendingThrown(state, errVal, db) {
  if (!errVal || errVal.kind === V.BOTTOM) return state;
  const cur = getThrows(state);
  const nextPending = cur.pending ? join(cur.pending, errVal, db) : errVal;
  if (nextPending === cur.pending) return state;
  return withThrows(state, Object.freeze({
    pending: nextPending,
    definite: cur.definite,
    may: cur.may,
  }));
}

function setDefiniteThrow(state, flag) {
  const b = !!flag;
  const cur = getThrows(state);
  if (cur.definite === b) return state;
  if (!b && !cur.pending && !cur.may) return withThrows(state, EMPTY_THROWS);
  return withThrows(state, Object.freeze({
    pending: cur.pending,
    definite: b,
    may: cur.may,
  }));
}

function setMayThrow(state, flag) {
  const b = !!flag;
  const cur = getThrows(state);
  if (cur.may === b) return state;
  if (!b && !cur.pending && !cur.definite) return withThrows(state, EMPTY_THROWS);
  return withThrows(state, Object.freeze({
    pending: cur.pending,
    definite: cur.definite,
    may: b,
  }));
}

function withMutationEpoch(state, epoch) {
  const next = epoch == null ? null : String(epoch);
  if ((state.mutationEpoch || null) === next) return state;
  if (!state._frozen) {
    state.mutationEpoch = next;
    return state;
  }
  return Object.freeze({
    regs: state.regs,
    heap: state.heap,
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: next,
    dynIdx: state.dynIdx || null,
    _frozen: true,
  });
}

// Create a mutable working copy of `state`. Intra-block writes land in small
// mutable `own` Maps layered over the frozen HAMT roots and flush on `freezeState`.
function unfreezeState(state) {
  return {
    regs: overlayChild(state.regs),
    heap: overlayChild(state.heap),
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    dynIdx: state.dynIdx || null,
    _frozen: false,
  };
}

function freezeState(state) {
  if (state._frozen) return state;
  return Object.freeze({
    regs: overlayFreeze(state.regs),
    heap: overlayFreeze(state.heap),
    path: state.path || null,
    effects: state.effects || EMPTY_EFFECTS,
    assumptionIds: state.assumptionIds,
    callStack: state.callStack,
    throws: state.throws || EMPTY_THROWS,
    mutationEpoch: state.mutationEpoch || null,
    dynIdx: state.dynIdx || null,
    _frozen: true,
  });
}

// Derive a frozen State preserving all canonical fields with selective overrides
// (and optional `_fromBlock` worklist tag).
function deriveState(state, patch) {
  const nextHeap = patch && patch.heap !== undefined ? overlayFreeze(patch.heap) : overlayFreeze(state.heap);
  const nextDynIdx = patch && patch.dynIdx !== undefined
    ? (patch.dynIdx || null)
    : (patch && patch.heap !== undefined
      ? invalidateDynIdxForHeap(state.dynIdx, state.heap, nextHeap)
      : (state.dynIdx || null));
  const out = {
    regs: patch && patch.regs !== undefined ? overlayFreeze(patch.regs) : overlayFreeze(state.regs),
    heap: nextHeap,
    path: patch && patch.path !== undefined ? (patch.path || null) : (state.path || null),
    effects: patch && patch.effects !== undefined ? patch.effects : (state.effects || EMPTY_EFFECTS),
    assumptionIds: patch && patch.assumptionIds !== undefined ? patch.assumptionIds : state.assumptionIds,
    callStack: patch && patch.callStack !== undefined ? patch.callStack : state.callStack,
    throws: patch && patch.throws !== undefined ? (patch.throws || EMPTY_THROWS) : (state.throws || EMPTY_THROWS),
    mutationEpoch: patch && patch.mutationEpoch !== undefined ? (patch.mutationEpoch || null) : (state.mutationEpoch || null),
    dynIdx: nextDynIdx,
    _frozen: true,
  };
  if (patch && Object.prototype.hasOwnProperty.call(patch, '_fromBlock')) {
    out._fromBlock = patch._fromBlock;
  } else if (Object.prototype.hasOwnProperty.call(state, '_fromBlock')) {
    out._fromBlock = state._fromBlock;
  }
  return Object.freeze(out);
}

// --- Path-condition SMT algebra -------------------------------------------

// Iteratively collect top-level `(and ...)` conjunct AST nodes without
// serializing or re-parsing SMT-LIB strings.
function collectTopConjunctsAst(ast) {
  const result = [];
  if (!ast) return result;
  const stack = [ast];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.op === 'and' && Array.isArray(cur.args) && cur.args.length >= 2) {
      for (let i = cur.args.length - 1; i >= 0; i--) stack.push(cur.args[i]);
    } else {
      result.push(cur);
    }
  }
  return result;
}

function collectAstSymsInto(ast, set) {
  if (!ast) return;
  const stack = [ast];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || typeof n !== 'object') continue;
    if (n.sym !== undefined) {
      set.add(n.sym);
      continue;
    }
    const args = n.args;
    if (Array.isArray(args)) {
      for (let i = args.length - 1; i >= 0; i--) stack.push(args[i]);
    }
  }
}

function filterSortsForAst(sourceSorts, ast) {
  const out = Object.create(null);
  if (!sourceSorts || !ast) return out;
  const used = new Set();
  collectAstSymsInto(ast, used);
  for (const k in sourceSorts) {
    if (used.has(k)) out[k] = sourceSorts[k];
  }
  return out;
}

function buildConjunctionAst(conjuncts, sourceSorts, witnessOnly) {
  if (conjuncts.length === 0) return null;
  let ast = conjuncts[0];
  for (let i = 1; i < conjuncts.length; i++) {
    ast = { op: 'and', args: [ast, conjuncts[i]] };
  }
  return SMT._internals.mkFormula(ast, filterSortsForAst(sourceSorts, ast), true, witnessOnly ? { witnessOnly: true } : undefined);
}

function buildAstHashBucket(nodes) {
  const map = new Map();
  for (let i = 0; i < nodes.length; i++) {
    const h = SMT.astHash(nodes[i]);
    let b = map.get(h);
    if (!b) { b = []; map.set(h, b); }
    b.push(nodes[i]);
  }
  return map;
}

function astBucketHas(bucketMap, node) {
  const b = bucketMap.get(SMT.astHash(node));
  if (!b) return false;
  for (let i = 0; i < b.length; i++) {
    if (SMT.astEquals(b[i], node)) return true;
  }
  return false;
}

function joinPaths(a, b) {
  if (a == null || b == null) return null;
  if (a === b) return a;
  const astA = SMT.astOf(a);
  const astB = SMT.astOf(b);
  if (astA && astB && SMT.astEquals(astA, astB)) return a;
  if (!a.incompatible && !b.incompatible && astA && astB) {
    const ca = collectTopConjunctsAst(astA);
    const cb = collectTopConjunctsAst(astB);
    const cbMap = buildAstHashBucket(cb);
    let aSubB = true;
    for (let i = 0; i < ca.length; i++) {
      if (!astBucketHas(cbMap, ca[i])) { aSubB = false; break; }
    }
    if (aSubB) return a;
    const caMap = buildAstHashBucket(ca);
    let bSubA = true;
    for (let i = 0; i < cb.length; i++) {
      if (!astBucketHas(caMap, cb[i])) { bSubA = false; break; }
    }
    if (bSubA) return b;

    const common = [];
    const seenCommon = new Map();
    for (let i = 0; i < ca.length; i++) {
      const ci = ca[i];
      if (astBucketHas(cbMap, ci) && !astBucketHas(seenCommon, ci)) {
        const h = SMT.astHash(ci);
        let bk = seenCommon.get(h);
        if (!bk) { bk = []; seenCommon.set(h, bk); }
        bk.push(ci);
        common.push(ci);
      }
    }
    if (common.length > 0) {
      const remA = [];
      for (let i = 0; i < ca.length; i++) {
        if (!astBucketHas(seenCommon, ca[i])) remA.push(ca[i]);
      }
      const remB = [];
      for (let i = 0; i < cb.length; i++) {
        if (!astBucketHas(seenCommon, cb[i])) remB.push(cb[i]);
      }
      const witnessOnly = !!(a.witnessOnly && b.witnessOnly);
      const commonF = buildConjunctionAst(common, a.sorts, witnessOnly);
      if (remA.length === 0 || remB.length === 0) return commonF;
      const fa = buildConjunctionAst(remA, a.sorts, !!a.witnessOnly);
      const fb = buildConjunctionAst(remB, b.sorts, !!b.witnessOnly);
      const dis = SMT.mkOr(fa, fb);
      if (dis && dis.value && dis.value.kind === 'bool' && dis.value.val === true) {
        return commonF;
      }
      return SMT.mkAnd(commonF, dis);
    }
  }
  const joined = SMT.mkOr(a, b);
  if (joined && joined.value && joined.value.kind === 'bool' && joined.value.val === true) {
    return null;
  }
  return joined;
}

// Structural path-condition widening for loop back-edges: intersect the
// top-level conjuncts of `a` and `b`. Strictly decreasing conjunct count
// guarantees finite height while preserving enclosing outer guards.
function widenPaths(a, b) {
  if (a == null || b == null) return null;
  if (a === b) return a;
  const astA = SMT.astOf(a);
  const astB = SMT.astOf(b);
  if (astA && astB && SMT.astEquals(astA, astB)) return a;
  if (a.incompatible || b.incompatible || !astA || !astB) return null;
  const ca = collectTopConjunctsAst(astA);
  const cb = collectTopConjunctsAst(astB);
  const cbMap = buildAstHashBucket(cb);
  const seen = new Map();
  const common = [];
  for (let i = 0; i < ca.length; i++) {
    const c = ca[i];
    if (astBucketHas(cbMap, c) && !astBucketHas(seen, c)) {
      const h = SMT.astHash(c);
      let bk = seen.get(h);
      if (!bk) { bk = []; seen.set(h, bk); }
      bk.push(c);
      common.push(c);
    }
  }
  if (common.length === 0) return null;
  if (common.length === ca.length) return a;
  if (common.length === cb.length) return b;
  return buildConjunctionAst(common, a.sorts, !!(a.witnessOnly && b.witnessOnly));
}

// --- State-level join / widen / leq ---------------------------------------

function joinEpochs(a, b) {
  if (a === b) return a || null;
  if (!a) return b;
  if (!b) return a;
  if (a === EPOCH_TOP || b === EPOCH_TOP) return EPOCH_TOP;
  const set = new Set();
  if (typeof a === 'string') set.add(a);
  else if (Array.isArray(a)) for (let i = 0; i < a.length; i++) set.add(a[i]);
  if (typeof b === 'string') set.add(b);
  else if (Array.isArray(b)) for (let i = 0; i < b.length; i++) set.add(b[i]);
  if (set.size > MAX_EPOCH_SET) return EPOCH_TOP;
  if (set.size === 1) {
    for (const x of set) return x;
  }
  const arr = Array.from(set).sort();
  if (Array.isArray(a) && a.length === arr.length) {
    let same = true;
    for (let i = 0; i < arr.length; i++) if (a[i] !== arr[i]) { same = false; break; }
    if (same) return a;
  }
  return Object.freeze(arr);
}

function epochLeq(a, b) {
  if (a === b || !a || b === EPOCH_TOP) return true;
  if (!b || a === EPOCH_TOP) return false;
  if (typeof a === 'string') {
    if (typeof b === 'string') return a === b;
    return Array.isArray(b) && b.indexOf(a) !== -1;
  }
  if (Array.isArray(a)) {
    if (!Array.isArray(b) || a.length > b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if (b.indexOf(a[i]) === -1) return false;
    }
    return true;
  }
  return false;
}

function epochEquals(a, b) {
  return epochLeq(a, b) && epochLeq(b, a);
}

function joinThrows(a, b, combine, db) {
  const ta = a || EMPTY_THROWS;
  const tb = b || EMPTY_THROWS;
  if (ta === tb) return ta;
  const pending = !ta.pending
    ? tb.pending
    : (!tb.pending ? ta.pending : combine(ta.pending, tb.pending, db));
  // `definite` is a must-throw property (true ⊑ false): only true when BOTH
  // paths definitely throw. Joining a definitely-throwing path with a normal
  // path yields a may-throw state (`definite: false, may: true`) so normal
  // continuations are never spuriously killed.
  const definite = !!(ta.definite && tb.definite);
  const may = !!(ta.may || tb.may || (ta.definite !== tb.definite));
  if (pending === ta.pending && definite === ta.definite && may === ta.may) return ta;
  if (pending === tb.pending && definite === tb.definite && may === tb.may) return tb;
  if (!pending && !definite && !may) return EMPTY_THROWS;
  return Object.freeze({ pending, definite, may });
}

function throwsLeq(a, b, db) {
  const ta = a || EMPTY_THROWS;
  const tb = b || EMPTY_THROWS;
  if (ta === tb) return true;
  if (!ta.definite && tb.definite) return false;
  const taMay = !!(ta.may || ta.definite);
  const tbMay = !!(tb.may || tb.definite);
  if (taMay && !tbMay) return false;
  if (ta.pending && ta.pending.kind !== V.BOTTOM) {
    if (!tb.pending || tb.pending.kind === V.BOTTOM) return false;
    if (!leq(ta.pending, tb.pending, db)) return false;
  }
  return true;
}

function throwsSubsume(bigger, smaller, db, ignoreAssumptions) {
  const tb = bigger || EMPTY_THROWS;
  const ts = smaller || EMPTY_THROWS;
  if (ts === tb) return true;
  if (!ts.definite && tb.definite) return false;
  const tsMay = !!(ts.may || ts.definite);
  const tbMay = !!(tb.may || tb.definite);
  if (tsMay && !tbMay) return false;
  if (ts.pending && ts.pending.kind !== V.BOTTOM) {
    if (!tb.pending || tb.pending.kind === V.BOTTOM) return false;
    if (!leq(ts.pending, tb.pending, db, null, ignoreAssumptions)) return false;
    if (!valuePreservesOpaqueTypes(ts.pending, tb.pending)) return false;
    if (!valuePreservesSymFormula(ts.pending, tb.pending)) return false;
  }
  return true;
}

function joinStatesCore(a, b, combine, opts) {
  const isWidening = combine === widen;
  const db = (opts && (opts.typeDB || opts.db)) || null;

  const liveRegs = opts && opts.liveRegs ? opts.liveRegs : null;
  let newRegs = overlayFreeze(a.regs);
  if (a.regs !== b.regs) {
    let newRegsOwn = null;
    if (liveRegs) {
      const ta = overlayToTrie(a.regs);
      const tb = overlayToTrie(b.regs);
      if (ta !== tb) {
        if (liveRegs.size > 12) {
          trieForEachDiff(ta, tb, (name, rawA, rawB) => {
            if (!liveRegs.has(name)) return true;
            const va = rawA || bottom();
            const vb = rawB || bottom();
            if (va === vb) return true;
            const joined = isWidening ? widen(va, vb, db) : combine(va, vb, db);
            if (joined !== va) {
              if (!newRegsOwn) newRegsOwn = new Map();
              newRegsOwn.set(name, joined);
            }
            return true;
          });
        } else {
          for (const name of liveRegs) {
            const va = trieGet(ta, name) || bottom();
            const vb = trieGet(tb, name) || bottom();
            if (va === vb) continue;
            const joined = isWidening ? widen(va, vb, db) : combine(va, vb, db);
            if (joined !== va) {
              if (!newRegsOwn) newRegsOwn = new Map();
              newRegsOwn.set(name, joined);
            }
          }
        }
      }
    } else {
      const regsDelta = overlaysDelta(a.regs, b.regs);
      for (const name of regsDelta.keys) {
        const va = overlayGet(a.regs, name) || bottom();
        const vb = overlayGet(b.regs, name) || bottom();
        const joined = isWidening ? widen(va, vb, db) : combine(va, vb, db);
        if (joined !== va) {
          if (!newRegsOwn) newRegsOwn = new Map();
          newRegsOwn.set(name, joined);
        }
      }
    }
    if (newRegsOwn) newRegs = overlayMergeMap(newRegs, newRegsOwn);
  }

  let newHeap = overlayFreeze(a.heap);
  if (a.heap !== b.heap) {
    const heapDelta = overlaysDelta(a.heap, b.heap);
    let newHeapOwn = null;
    for (const id of heapDelta.keys) {
      const oa = overlayGetRaw(a.heap, id);
      const ob = overlayGetRaw(b.heap, id);
      let joined;
      if (!oa) joined = ob;
      else if (!ob) joined = oa;
      else joined = joinObject(oa, ob, a.path, b.path, opts, combine);
      if (joined !== oa) {
        if (!newHeapOwn) newHeapOwn = new Map();
        newHeapOwn.set(id, joined);
      }
    }
    if (newHeapOwn) newHeap = overlayMergeMap(newHeap, newHeapOwn);
    if (newHeap._readLog === undefined && b.heap && b.heap._readLog !== undefined) {
      newHeap = overlayWithReadLog(newHeap, b.heap._readLog);
    }
  }

  const seen = new Set(a.assumptionIds);
  const ids = a.assumptionIds.slice();
  for (let i = 0; i < b.assumptionIds.length; i++) {
    const id = b.assumptionIds[i];
    if (!seen.has(id)) { seen.add(id); ids.push(id); }
  }
  const effSeen = new Set(a.effects);
  const effMerged = a.effects.slice();
  for (let i = 0; i < b.effects.length; i++) {
    const e = b.effects[i];
    if (!effSeen.has(e)) { effSeen.add(e); effMerged.push(e); }
  }

  const joinedPath = isWidening
    ? widenPaths(a.path, b.path)
    : joinPaths(a.path, b.path);
  const joinedThrows = joinThrows(a.throws, b.throws, combine, db);
  const joinedEpoch = joinEpochs(a.mutationEpoch, b.mutationEpoch);
  const joinedDynIdx = joinDynIdx(a.dynIdx, b.dynIdx, combine, db);
  return Object.freeze({
    regs: newRegs,
    heap: newHeap,
    path: joinedPath,
    effects: Object.freeze(effMerged),
    assumptionIds: Object.freeze(ids),
    callStack: a.callStack,
    throws: joinedThrows,
    mutationEpoch: joinedEpoch,
    dynIdx: joinedDynIdx,
    _frozen: true,
  });
}

function widenStates(a, b, opts) {
  return joinStatesCore(a, b, widen, opts);
}

function joinStates(a, b, db) {
  return joinStatesCore(a, b, join, db ? { typeDB: db } : undefined);
}

function gatherStates(a, b, db) {
  return joinStatesCore(a, b, join, db ? { preferSymbolic: true, typeDB: db } : GATHER_OPTS);
}

function gatherWidenStates(a, b, db) {
  return joinStatesCore(a, b, widen, db ? { preferSymbolic: true, typeDB: db } : GATHER_OPTS);
}

function stateLeq(a, b, db) {
  if (!throwsLeq(a.throws, b.throws, db)) return false;
  if (!epochLeq(a.mutationEpoch, b.mutationEpoch)) return false;
  if (!dynIdxLeq(a.dynIdx, b.dynIdx, db)) return false;
  if (a.regs === b.regs && a.heap === b.heap) return true;
  const regsDelta = overlaysDelta(a.regs, b.regs);
  for (const k of regsDelta.keys) {
    const va = overlayGet(a.regs, k) || bottom();
    const vb = overlayGet(b.regs, k) || bottom();
    if (!leq(va, vb, db)) return false;
  }
  const heapDelta = overlaysDelta(a.heap, b.heap);
  for (const k of heapDelta.keys) {
    const ca = overlayGetRaw(a.heap, k);
    if (!ca) continue;
    const cb = overlayGetRaw(b.heap, k);
    if (!cb || !objectCellLeq(ca, cb, db)) return false;
  }
  return true;
}

function stateEquals(a, b) {
  return stateLeq(a, b) && stateLeq(b, a);
}

// --- Variant merging & live-state subsumption -----------------------------

function hasFormulaRec(v) {
  if (!v) return false;
  const stack = [v];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (formulaHasSym(cur.formula)) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

function hasObjectRefRec(v) {
  if (!v) return false;
  const stack = [v];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.kind === V.OBJECT) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

function hasClosureRec(v) {
  if (!v) return false;
  const stack = [v];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.kind === V.CLOSURE) return true;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
    }
  }
  return false;
}

function normPathKeyForMerge(p) {
  if (!p || !p.expr) return '';
  const ast = p.ast;
  if (ast && ast.op === 'or' && Array.isArray(ast.args) && ast.args.length === 2) {
    const a = ast.args[0], b = ast.args[1];
    const eq = SMT.astEquals;
    if (eq && ((a && a.op === 'not' && a.args && a.args.length === 1 && eq(a.args[0], b)) ||
               (b && b.op === 'not' && b.args && b.args.length === 1 && eq(b.args[0], a)))) {
      return '';
    }
  }
  return p.expr;
}

function tryMergeVariantStates(existing, incoming, liveRegs, keepDeadRegs, noMergeRegs, ctrlRegs, ctrlProps, singleUseReadRegs) {
  let diffReg = null;
  let diffField = null;
  let extraDiffRegs = null;
  let extraDiffFields = null;
  let totalDiffs = 0;
  let freshIncomingHeapKeys = null;
  let diffPending = false;
  let diffMetaScalar = false;
  const pcA = normPathKeyForMerge(existing.path);
  const pcB = normPathKeyForMerge(incoming.path);
  const canMultiMerge = !!(ctrlRegs && pcA === pcB);
  const canJoinNonRelational = (va, vb) =>
    !hasFormulaRec(va) && !hasFormulaRec(vb) &&
    !(hasObjectRefRec(va) && hasObjectRefRec(vb)) &&
    !(hasClosureRec(va) && hasClosureRec(vb)) &&
    labelsEqual(va, vb);

  if (existing.regs !== incoming.regs && liveRegs && liveRegs.size > 0) {
    const ta = overlayToTrie(existing.regs);
    const tb = overlayToTrie(incoming.regs);
    if (ta !== tb) {
      // Fast O(1) rejection: any differing register in `noMergeRegs` (such as
      // an exact-finite loop index `idx = 0..N`) forbids merging immediately.
      if (noMergeRegs && noMergeRegs.size > 0) {
        for (const k of noMergeRegs) {
          if (!liveRegs.has(k)) continue;
          const va = trieGet(ta, k) || bottom();
          const vb = trieGet(tb, k) || bottom();
          if (va !== vb && !valueEquivalentForMerge(va, vb)) return null;
        }
      }
      const checkLiveRegDiff = (k, va, vb) => {
        if (va === vb) return true;
        if (!valueEquivalentForMerge(va, vb)) {
          if (noMergeRegs && noMergeRegs.has(k)) return false;
          totalDiffs++;
          if (totalDiffs === 1) {
            diffReg = { key: k, va, vb };
          } else {
            if (!canMultiMerge) return false;
            if (totalDiffs === 2 && diffReg) {
              if ((noMergeRegs && noMergeRegs.has(diffReg.key)) ||
                  ctrlRegs.has(diffReg.key) ||
                  !canJoinNonRelational(diffReg.va, diffReg.vb)) {
                return false;
              }
            }
            if (ctrlRegs.has(k) || !canJoinNonRelational(va, vb)) {
              return false;
            }
            if (!extraDiffRegs) extraDiffRegs = [];
            extraDiffRegs.push({ key: k, va, vb });
          }
        }
        return true;
      };
      if (liveRegs.size > 12) {
        const okRegs = trieForEachDiff(ta, tb, (k, rawA, rawB) => {
          if (!liveRegs.has(k)) return true;
          return checkLiveRegDiff(k, rawA || bottom(), rawB || bottom());
        });
        if (!okRegs) return null;
      } else {
        for (const k of liveRegs) {
          const va = trieGet(ta, k) || bottom();
          const vb = trieGet(tb, k) || bottom();
          if (!checkLiveRegDiff(k, va, vb)) return null;
        }
      }
    }
  }

  // Account for differences in first-class `throws` and `mutationEpoch` fields
  // under the exact same relational-diff guard as live registers.
  const exThrows = existing.throws || EMPTY_THROWS;
  const inThrows = incoming.throws || EMPTY_THROWS;
  const recordMetaDiff = (isPending, va, vb) => {
    totalDiffs++;
    if (totalDiffs === 1) {
      if (pcA !== pcB) return false;
      if (isPending) {
        if (hasFormulaRec(va) || hasFormulaRec(vb)) return false;
        if (hasObjectRefRec(va) && hasObjectRefRec(vb)) return false;
        if (hasClosureRec(va) && hasClosureRec(vb)) return false;
        diffPending = true;
      } else {
        diffMetaScalar = true;
      }
      return true;
    }
    if (!canMultiMerge) return false;
    if (totalDiffs === 2 && diffReg) {
      if ((noMergeRegs && noMergeRegs.has(diffReg.key)) ||
          ctrlRegs.has(diffReg.key) ||
          !canJoinNonRelational(diffReg.va, diffReg.vb)) {
        return false;
      }
    }
    if (isPending) {
      if (!canJoinNonRelational(va, vb)) return false;
      diffPending = true;
    } else {
      diffMetaScalar = true;
    }
    return true;
  };
  if (exThrows !== inThrows) {
    const pa = exThrows.pending || bottom();
    const pb = inThrows.pending || bottom();
    if (pa !== pb && !valueEquivalentForMerge(pa, pb)) {
      if (!recordMetaDiff(true, pa, pb)) return null;
    }
    if (exThrows.definite !== inThrows.definite) {
      if (!recordMetaDiff(false, null, null)) return null;
    }
    if (exThrows.may !== inThrows.may) {
      if (!recordMetaDiff(false, null, null)) return null;
    }
  }
  if (!epochEquals(existing.mutationEpoch, incoming.mutationEpoch)) {
    if (!recordMetaDiff(false, null, null)) return null;
  }

  const sameExactFormula = (va, vb) => {
    let refAst = null;
    const checkAll = (root) => {
      let count = 0;
      const stack = [root];
      while (stack.length > 0) {
        const cur = stack.pop();
        if (!cur || cur.kind === V.BOTTOM) continue;
        if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
          for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
          continue;
        }
        count++;
        if (!cur.formula) return false;
        const ast = SMT.astOf(cur.formula);
        if (!ast) return false;
        if (refAst === null) refAst = ast;
        else if (!SMT.astEquals(refAst, ast)) return false;
      }
      return count > 0;
    };
    return checkAll(va) && checkAll(vb);
  };

  if (totalDiffs === 1 && diffReg) {
    if (noMergeRegs && noMergeRegs.has(diffReg.key)) return null;
    if (pcA !== pcB) return null;
    if (hasFormulaRec(diffReg.va) || hasFormulaRec(diffReg.vb)) {
      if (!sameExactFormula(diffReg.va, diffReg.vb)) return null;
      const joinedF = join(diffReg.va, diffReg.vb);
      if (!valuePreservesSymFormula(diffReg.va, joinedF) || !valuePreservesSymFormula(diffReg.vb, joinedF)) {
        return null;
      }
    }
    const allowSingleReadObj = !!(singleUseReadRegs && singleUseReadRegs.has(diffReg.key));
    if (!allowSingleReadObj && hasObjectRefRec(diffReg.va) && hasObjectRefRec(diffReg.vb)) return null;
    if (hasClosureRec(diffReg.va) && hasClosureRec(diffReg.vb)) return null;
  }

  const recordFieldDiff = (entry) => {
    totalDiffs++;
    if (totalDiffs === 1) {
      diffField = entry;
      return true;
    }
    if (!canMultiMerge) return false;
    if (totalDiffs === 2) {
      if (diffReg) {
        if ((noMergeRegs && noMergeRegs.has(diffReg.key)) ||
            ctrlRegs.has(diffReg.key) ||
            !canJoinNonRelational(diffReg.va, diffReg.vb)) {
          return false;
        }
      } else if (diffPending) {
        const pa = exThrows.pending || bottom();
        const pb = inThrows.pending || bottom();
        if (!canJoinNonRelational(pa, pb)) return false;
      } else if (diffField && !diffField.isWholeArray) {
        if ((ctrlProps && ctrlProps.has(diffField.field)) ||
            !canJoinNonRelational(diffField.va, diffField.vb)) {
          return false;
        }
      }
    }
    if (!entry.isWholeArray) {
      if ((ctrlProps && ctrlProps.has(entry.field)) ||
          !canJoinNonRelational(entry.va, entry.vb)) {
        return false;
      }
    }
    if (!extraDiffFields) extraDiffFields = [];
    extraDiffFields.push(entry);
    return true;
  };

  if (existing.heap !== incoming.heap) {
    const ha = overlayToTrie(existing.heap);
    const hb = overlayToTrie(incoming.heap);
    if (ha !== hb) {
      const ok = trieForEachDiff(ha, hb, (k, ca, cb) => {
        if (ca === cb) return true;
        const isDom = isDomCellKey(k);
        if (!isDom && (!ca || !cb)) {
          if (!ca && cb) {
            if (!freshIncomingHeapKeys) freshIncomingHeapKeys = [];
            freshIncomingHeapKeys.push(k);
          }
          return true;
        }
        if (isDom || !ca || !cb || ca.kind !== cb.kind || ca.typeName !== cb.typeName || !cellProtosEqual(ca, cb)) {
          return false;
        }
        const setsEq = (sa, sb) => {
          if (sa === sb) return true;
          if (!sa || !sb || sa.size !== sb.size) return false;
          for (const x of sa) if (!sb.has(x)) return false;
          return true;
        };
        if (!setsEq(ca.maybeAbsentFields, cb.maybeAbsentFields) ||
            !setsEq(ca.maybeAbsentEntries, cb.maybeAbsentEntries)) {
          return false;
        }
        for (let mi = 1; mi < CELL_VALUE_MAPS.length; mi++) {
          const mName = CELL_VALUE_MAPS[mi];
          if (!valueMapEquivalentForMerge(ca[mName], cb[mName])) return false;
        }
        const fa = ca.fields || Object.create(null);
        const fb = cb.fields || Object.create(null);
        if (fa === fb) return true;
        if (ca.kind === 'Array') {
          let anyDiff = false;
          let labelsOk = true;
          const seenA = new Set();
          for (const f in fa) {
            seenA.add(f);
            const va = fa[f] || bottom();
            const vb = fb[f] || bottom();
            if (va === vb) continue;
            if (!valueEquivalentForMerge(va, vb)) {
              if (hasFormulaRec(va) || hasFormulaRec(vb)) return false;
              if (hasObjectRefRec(va) && hasObjectRefRec(vb)) return false;
              if (hasClosureRec(va) && hasClosureRec(vb)) return false;
              if (!labelsEqual(va, vb)) labelsOk = false;
              anyDiff = true;
            }
          }
          for (const f in fb) {
            if (seenA.has(f)) continue;
            const vb = fb[f] || bottom();
            if (!valueEquivalentForMerge(bottom(), vb)) {
              if (hasFormulaRec(vb)) return false;
              if (!labelsEqual(bottom(), vb)) labelsOk = false;
              anyDiff = true;
            }
          }
          if (anyDiff) {
            if (totalDiffs >= 1 && !labelsOk) return false;
            return recordFieldDiff({ cellKey: k, isWholeArray: true, ca, cb });
          }
          return true;
        }
        const seenF = new Set();
        for (const f in fa) {
          seenF.add(f);
          if (!Object.prototype.hasOwnProperty.call(fb, f)) return false;
          const va = fa[f] || bottom();
          const vb = fb[f] || bottom();
          if (va === vb) continue;
          if (!valueEquivalentForMerge(va, vb)) {
            if (!recordFieldDiff({ cellKey: k, field: f, va, vb, ca })) return false;
          }
        }
        for (const f in fb) {
          if (seenF.has(f)) continue;
          return false;
        }
        return true;
      });
      if (!ok) return null;
    }
  }

  if (totalDiffs === 1 && diffField) {
    if (pcA !== pcB) return null;
    if (!diffField.isWholeArray) {
      if (hasFormulaRec(diffField.va) || hasFormulaRec(diffField.vb)) {
        if (!sameExactFormula(diffField.va, diffField.vb)) return null;
        const joinedF = join(diffField.va, diffField.vb);
        if (!valuePreservesSymFormula(diffField.va, joinedF) || !valuePreservesSymFormula(diffField.vb, joinedF)) {
          return null;
        }
      }
      if (hasObjectRefRec(diffField.va) && hasObjectRefRec(diffField.vb)) return null;
      if (hasClosureRec(diffField.va) && hasClosureRec(diffField.vb)) return null;
    }
  }

  let regsOwn = null;
  let liveChanged = false;
  const applyRegMerge = (entry) => {
    const joined = join(entry.va, entry.vb);
    if (!leq(joined, entry.va)) {
      if (!regsOwn) regsOwn = new Map();
      regsOwn.set(entry.key, joined);
      liveChanged = true;
    }
  };
  if (diffReg) applyRegMerge(diffReg);
  if (extraDiffRegs) {
    for (let i = 0; i < extraDiffRegs.length; i++) applyRegMerge(extraDiffRegs[i]);
  }
  const deadMerge = keepDeadRegs
    ? mergeDeadRegs(existing, incoming, liveRegs, keepDeadRegs)
    : { regs: existing.regs, changed: false };
  let mergedRegs = deadMerge.changed ? deadMerge.regs : existing.regs;
  if (regsOwn) {
    mergedRegs = overlayMergeMap(mergedRegs, regsOwn);
  }

  let heapOwn = null;
  const applyFieldMerge = (entry) => {
    if (entry.isWholeArray) {
      const nextCell = joinObject(entry.ca, entry.cb, existing.path, incoming.path, null, join);
      if (!objectCellLeq(nextCell, entry.ca)) {
        if (!heapOwn) heapOwn = new Map();
        heapOwn.set(entry.cellKey, nextCell);
        liveChanged = true;
      }
      return;
    }
    const joined = join(entry.va, entry.vb);
    if (!leq(joined, entry.va)) {
      if (!heapOwn) heapOwn = new Map();
      const baseCell = heapOwn.get(entry.cellKey) || entry.ca;
      const update = Object.create(null);
      update[entry.field] = joined;
      heapOwn.set(entry.cellKey, cloneHeapCell(baseCell, update));
      liveChanged = true;
    }
  };
  if (diffField) applyFieldMerge(diffField);
  if (extraDiffFields) {
    for (let i = 0; i < extraDiffFields.length; i++) applyFieldMerge(extraDiffFields[i]);
  }
  if (freshIncomingHeapKeys) {
    if (!heapOwn) heapOwn = new Map();
    for (let i = 0; i < freshIncomingHeapKeys.length; i++) {
      const fk = freshIncomingHeapKeys[i];
      heapOwn.set(fk, overlayGetRaw(incoming.heap, fk));
    }
    if (totalDiffs >= 1) liveChanged = true;
  }
  const mergedHeap = heapOwn ? overlayMergeMap(existing.heap, heapOwn) : existing.heap;

  let mergedThrows = exThrows;
  if (exThrows !== inThrows && (diffPending || diffMetaScalar)) {
    const joinedT = joinThrows(exThrows, inThrows, join, null);
    if (!throwsLeq(joinedT, exThrows, null)) {
      mergedThrows = joinedT;
      liveChanged = true;
    }
  }
  let mergedEpoch = existing.mutationEpoch || null;
  if (!epochLeq(incoming.mutationEpoch, mergedEpoch)) {
    mergedEpoch = joinEpochs(mergedEpoch, incoming.mutationEpoch);
    liveChanged = true;
  }
  let mergedDynIdx = existing.dynIdx || null;
  if (existing.dynIdx !== incoming.dynIdx) {
    if (!sameDynIdxKeys(existing.dynIdx, incoming.dynIdx)) return null;
    const joinedD = joinDynIdx(existing.dynIdx, incoming.dynIdx, join, null);
    const dynDiffers = !dynIdxLeq(joinedD, existing.dynIdx, null) ||
      !dynIdxLeq(existing.dynIdx, incoming.dynIdx, null);
    if (dynDiffers) {
      if (totalDiffs >= 1 || pcA !== pcB) return null;
      mergedDynIdx = joinedD;
      liveChanged = true;
    }
  }

  return {
    regs: mergedRegs,
    heap: mergedHeap,
    throws: mergedThrows,
    mutationEpoch: mergedEpoch,
    dynIdx: mergedDynIdx,
    changed: liveChanged,
    deadChanged: deadMerge.changed,
  };
}

function mergeDeadRegs(existing, incoming, liveRegs, deadFilter) {
  if (existing.regs === incoming.regs) {
    return { regs: existing.regs, changed: false };
  }
  let own = null;
  let changed = false;
  if (deadFilter instanceof Set) {
    const ta = overlayToTrie(existing.regs);
    const tb = overlayToTrie(incoming.regs);
    if (ta === tb) return { regs: existing.regs, changed: false };
    const mergeKey = (k, va, vb) => {
      if (va === vb || !vb || vb.kind === V.BOTTOM) return;
      if (!va || va.kind === V.BOTTOM) {
        if (!own) own = new Map();
        own.set(k, vb);
        changed = true;
      } else {
        const joined = join(va, vb);
        if (!leq(joined, va)) {
          if (!own) own = new Map();
          own.set(k, joined);
          changed = true;
        }
      }
    };
    if (deadFilter.size > 12) {
      trieForEachDiff(ta, tb, (k, rawA, rawB) => {
        if (!deadFilter.has(k) || (liveRegs && liveRegs.has(k))) return true;
        mergeKey(k, rawA, rawB);
        return true;
      });
    } else {
      for (const k of deadFilter) {
        if (liveRegs && liveRegs.has(k)) continue;
        mergeKey(k, trieGet(ta, k), trieGet(tb, k));
      }
    }
    if (!own) return { regs: existing.regs, changed: false };
    return { regs: overlayMergeMap(existing.regs, own), changed };
  }
  const delta = overlaysDelta(existing.regs, incoming.regs);
  for (const k of delta.keys) {
    if (liveRegs && liveRegs.has(k)) continue;
    const va = overlayGet(existing.regs, k);
    const vb = overlayGet(incoming.regs, k);
    if (!vb || vb.kind === V.BOTTOM) continue;
    if (!va || va.kind === V.BOTTOM) {
      if (!own) own = new Map();
      own.set(k, vb);
      changed = true;
    } else {
      const joined = join(va, vb);
      if (!leq(joined, va)) {
        if (!own) own = new Map();
        own.set(k, joined);
        changed = true;
      }
    }
  }
  if (!own) return { regs: existing.regs, changed: false };
  return { regs: overlayMergeMap(existing.regs, own), changed };
}

// Strictly iterative check: true iff every symbolic formula carried by `a`
// is preserved in `b`.
function valuePreservesSymFormula(a, b) {
  if (!hasFormulaRec(a)) return true;
  if (!b) return false;
  const bAsts = new Map();
  const bStack = [b];
  while (bStack.length > 0) {
    const cur = bStack.pop();
    if (!cur) continue;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) bStack.push(cur.variants[i]);
    } else if (cur.formula) {
      const ast = SMT.astOf(cur.formula);
      if (ast) {
        const h = SMT.astHash(ast);
        let bk = bAsts.get(h);
        if (!bk) { bk = []; bAsts.set(h, bk); }
        bk.push(ast);
      }
    }
  }
  const aStack = [a];
  while (aStack.length > 0) {
    const cur = aStack.pop();
    if (!cur) continue;
    if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
      for (let i = 0; i < cur.variants.length; i++) aStack.push(cur.variants[i]);
    } else if (formulaHasSym(cur.formula)) {
      const ast = SMT.astOf(cur.formula);
      if (!ast) return false;
      const bk = bAsts.get(SMT.astHash(ast));
      if (!bk) return false;
      let hit = false;
      for (let i = 0; i < bk.length; i++) {
        if (SMT.astEquals(bk[i], ast)) { hit = true; break; }
      }
      if (!hit) return false;
    }
  }
  return true;
}

// True iff every nominal type carried by a typed V.OPAQUE variant in `a`
// is present in `allTypeNames(vb)` for some V.OPAQUE variant in `b` (or
// `b.kind === V.TOP`). Uses covariant `allTypeNames` so widened opaques that
// preserve subtype sets cleanly subsume pre-widening subtype variants while
// never discarding sink-bearing subtypes.
function valuePreservesOpaqueTypes(a, b) {
  if (!a || a.kind === V.BOTTOM) return true;
  if (!b) return false;
  if (b.kind === V.TOP) return true;
  const aVars = a.kind === V.DISJUNCT ? a.variants : [a];
  const bVars = b.kind === V.DISJUNCT ? b.variants : [b];
  let bOpaqueTypes = null;
  for (let j = 0; j < bVars.length; j++) {
    const vb = bVars[j];
    if (!vb || vb.kind !== V.OPAQUE) continue;
    const tns = allTypeNames(vb);
    if (tns.size > 0) {
      if (!bOpaqueTypes) bOpaqueTypes = new Set(tns);
      else for (const t of tns) bOpaqueTypes.add(t);
    }
  }
  for (let i = 0; i < aVars.length; i++) {
    const va = aVars[i];
    if (!va || va.kind !== V.OPAQUE) continue;
    const aTypes = allTypeNames(va);
    if (aTypes.size === 0) continue;
    if (!bOpaqueTypes) return false;
    for (const t of aTypes) {
      if (!bOpaqueTypes.has(t)) return false;
    }
  }
  return true;
}

function liveStateSubsumes(bigger, smaller, liveRegs, db, ignoreAssumptions) {
  if (smaller.path !== bigger.path) {
    if (!smaller.path || !bigger.path) return false;
    const astA = SMT.astOf(smaller.path);
    const astB = SMT.astOf(bigger.path);
    if (!astA || !astB || !SMT.astEquals(astA, astB)) return false;
  }
  if (!throwsSubsume(bigger.throws, smaller.throws, db, ignoreAssumptions)) return false;
  if (!epochLeq(smaller.mutationEpoch, bigger.mutationEpoch)) return false;
  if (!dynIdxLeq(smaller.dynIdx, bigger.dynIdx, db, ignoreAssumptions)) return false;
  if (smaller.regs !== bigger.regs && liveRegs && liveRegs.size > 0) {
    const ta = overlayToTrie(smaller.regs);
    const tb = overlayToTrie(bigger.regs);
    if (ta !== tb) {
      if (liveRegs.size > 12) {
        const okRegs = trieForEachDiff(ta, tb, (k, rawA, rawB) => {
          if (!liveRegs.has(k)) return true;
          const va = rawA || bottom();
          const vb = rawB || bottom();
          if (va === vb) return true;
          if (!leq(va, vb, db, null, ignoreAssumptions)) return false;
          if (!valuePreservesOpaqueTypes(va, vb)) return false;
          if (!valuePreservesSymFormula(va, vb)) return false;
          return true;
        });
        if (!okRegs) return false;
      } else {
        for (const k of liveRegs) {
          const va = trieGet(ta, k) || bottom();
          const vb = trieGet(tb, k) || bottom();
          if (va === vb) continue;
          if (!leq(va, vb, db, null, ignoreAssumptions)) return false;
          if (!valuePreservesOpaqueTypes(va, vb)) return false;
          if (!valuePreservesSymFormula(va, vb)) return false;
        }
      }
    }
  }
  if (smaller.heap !== bigger.heap) {
    const ha = overlayToTrie(smaller.heap);
    const hb = overlayToTrie(bigger.heap);
    if (ha !== hb) {
      return trieForEachDiff(ha, hb, (k, ca, cb) => {
        if (!ca || ca === cb) return true;
        if (!cb) return false;
        if (ca.kind && cb.kind && ca.kind !== cb.kind) return false;
        if (cb.typeName && ca.typeName !== cb.typeName) return false;
        if (!objectCellLeq(ca, cb, db, ignoreAssumptions)) return false;
        for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
          const mName = CELL_VALUE_MAPS[mi];
          const ma = ca[mName];
          const mb = cb[mName];
          if (!ma || ma === mb) continue;
          let lastA = null;
          let lastB = null;
          for (const f in ma) {
            const va = ma[f] || bottom();
            const vb = (mb && mb[f]) || bottom();
            if (va === vb || (va === lastA && vb === lastB)) continue;
            if (!valuePreservesOpaqueTypes(va, vb)) return false;
            if (!valuePreservesSymFormula(va, vb)) return false;
            lastA = va;
            lastB = vb;
          }
        }
        return true;
      });
    }
  }
  return true;
}

module.exports = {
  EMPTY_THROWS,
  createState,
  createStateSharingHeap,
  withHeap,
  withPath,
  pushCallStack,
  callStackContains,
  setReg,
  getReg,
  getThrows,
  pendingThrown,
  isDefiniteThrow,
  mayThrow,
  withThrows,
  clearThrows,
  addPendingThrown,
  setDefiniteThrow,
  setMayThrow,
  withMutationEpoch,
  setDynIdx,
  invalidateDynIdxForObj,
  dynIdxKeyAndMeta,
  collectOwnObjectValues,
  unfreezeState,
  freezeState,
  deriveState,
  joinPaths,
  widenPaths,
  joinStates,
  widenStates,
  gatherStates,
  gatherWidenStates,
  stateLeq,
  stateEquals,
  tryMergeVariantStates,
  mergeDeadRegs,
  liveStateSubsumes,
};

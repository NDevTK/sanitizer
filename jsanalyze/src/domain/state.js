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
  sanitizedForEqual,
  sanitizedForLeq,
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
const { bottom, concrete, opaque, interval, join, joinMany, widen, leq, disjunctVariants, truthiness } = require('./value.js');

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
// `dynIdx` coverage id standing for every JSON-decoded opaque Object/Array
// receiver (see `dynIdxKeyAndMeta` / `dropOpaqueDynIdx`).
const OPAQUE_JSON_COV_ID = 'opaque:json';
const OPAQUE_JSON_OR_PROTO_COV_ID = 'opaque:json-or-proto';

// --- Dynamic computed-index refinement helpers ----------------------------
//
// `state.dynIdx` maps canonical `(objRef, keyRef)` pairs (within the current
// function) to `{ val, objIds, regs, cells }`, recording the exact written or
// branch-narrowed value of `obj[key]` when ECMA-262 guarantees repeated reads
// with the same `(obj, key)` return the same value until `obj`, its prototype,
// an alias of `obj`, or `key` changes. Always `null` when empty (O(1) fast path).

const STD_INTRINSIC_PROTO_IDS = new Set([
  'builtin:Object.prototype', 'builtin:Function.prototype', 'builtin:Array.prototype',
  'builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype',
]);
const DYN_IDX_STD_CTORS = Object.freeze({
  GlobalObjectCtor:   'Object',
  GlobalArrayCtor:    'Array',
  GlobalFunctionCtor: 'Function',
  GlobalStringCtor:   'String',
  GlobalNumber:       'Number',
  GlobalBoolean:      'Boolean',
});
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

function isPlainObjectInheritingObjProto(heap, val, outCells) {
  if (!val || val.kind === V.BOTTOM) return false;
  const vs = disjunctVariants(val);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind !== V.OBJECT || !v.objId || String(v.objId).startsWith('builtin:')) return false;
    const seen = new Set([v.objId]);
    const queue = [v.objId];
    let reachesStdProto = false;
    for (let qi = 0; qi < queue.length; qi++) {
      const cid = queue[qi];
      const c = overlayGet(heap, cid);
      if (!c) return false;
      if (c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array' && c.kind !== 'array') return false;
      if (c.nullProto || c.protoUnknown) return false;
      if (cellHasAccessors(c)) return false;
      // ECMA-262 §B.2.2.1.1: an own data property `"__proto__"` on `v` or any
      // prototype above `v` shadows `Object.prototype.__proto__` getter on read.
      if (c.fields && Object.prototype.hasOwnProperty.call(c.fields, '__proto__')) return false;
      if (c.meta && (c.meta.definedOwnProto || c.meta.opaqueSource)) return false;
      if (outCells && outCells.indexOf(cid) === -1) outCells.push(cid);
      const protos = cellProtos(c);
      if (protos.length === 0) {
        reachesStdProto = true;
        continue;
      }
      for (let pi = 0; pi < protos.length; pi++) {
        const p = protos[pi];
        if (p === null) return false;
        if (p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype') {
          reachesStdProto = true;
          continue;
        }
        if (String(p).startsWith('builtin:')) return false;
        if (!seen.has(p)) {
          seen.add(p);
          queue.push(p);
        }
      }
    }
    if (!reachesStdProto) return false;
  }
  return true;
}

function mayBeCallableForToPrim(heap, val) {
  if (!val || val.kind === V.BOTTOM) return false;
  const vs = disjunctVariants(val);
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.CONCRETE || v.kind === V.INTERVAL ||
        v.kind === V.STR_PATTERN || v.kind === V.ONE_OF || v.kind === V.KEY_LIST) {
      continue;
    }
    if (v.kind === V.OPAQUE) {
      if (v.jsonDecoded) continue;
      if (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
          v.typeName === 'BigInt' || v.typeName === 'Symbol' || v.typeName === 'Array') {
        continue;
      }
      return true;
    }
    if (v.kind === V.OBJECT && v.objId && !String(v.objId).startsWith('builtin:') &&
        !String(v.objId).startsWith('fn:') && v.typeName !== 'Function') {
      const c = overlayGet(heap, v.objId);
      if (c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array') &&
          !c.callable && c.typeName !== 'Function') {
        continue;
      }
    }
    return true;
  }
  return false;
}

// True iff `val` is a plain non-Array Object (either inheriting standard
// `%Object.prototype%` or `null`-prototype from `Object.create(null)`) with no
// callable `valueOf` / `toString` / `[Symbol.toPrimitive]` override, so
// `ToNumber(val)` either returns `NaN` (plain object -> `RangeError` in
// `ArraySetLength`, ECMA-262 §10.4.2.4) or throws `TypeError` (`null`-proto ->
// `OrdinaryToPrimitive`, §7.1.1.1). In both cases `arr["length"] = val` cannot
// succeed normally and diverge from `writeVal`.
function isPlainNonArrayObject(heap, val) {
  if (!val || val.kind === V.BOTTOM) return false;
  const vs = disjunctVariants(val);
  if (vs.length === 0) return false;
  const opCell = overlayGet(heap, 'builtin:Object.prototype');
  const opTampered = !!(opCell && (
    (opCell.fields && (Object.prototype.hasOwnProperty.call(opCell.fields, 'valueOf') ||
      Object.prototype.hasOwnProperty.call(opCell.fields, 'toString'))) ||
    (opCell.symbols && (Object.prototype.hasOwnProperty.call(opCell.symbols, 'toPrimitive') ||
      Object.prototype.hasOwnProperty.call(opCell.symbols, 'Symbol.toPrimitive'))) ||
    cellMeta(opCell, 'computedWrite') || cellMeta(opCell, 'any') || cellMeta(opCell, 'opaqueSource')
  ));
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind !== V.OBJECT || !v.objId || String(v.objId).startsWith('builtin:')) return false;
    const c = overlayGet(heap, v.objId);
    if (!c) return false;
    if (c.kind !== 'Object' && c.kind !== 'object') return false;
    if (c.protoUnknown) return false;
    if (!c.nullProto) {
      if (opTampered) return false;
      const protos = cellProtos(c);
      for (let pi = 0; pi < protos.length; pi++) {
        if (protos[pi] !== 'builtin:Object.prototype') return false;
      }
    }
    if (c.fields) {
      if (Object.prototype.hasOwnProperty.call(c.fields, 'valueOf') &&
          mayBeCallableForToPrim(heap, c.fields.valueOf)) return false;
      if (Object.prototype.hasOwnProperty.call(c.fields, 'toString') &&
          mayBeCallableForToPrim(heap, c.fields.toString)) return false;
    }
    if (c.symbols) {
      if (Object.prototype.hasOwnProperty.call(c.symbols, 'toPrimitive') &&
          mayBeCallableForToPrim(heap, c.symbols.toPrimitive)) return false;
      if (Object.prototype.hasOwnProperty.call(c.symbols, 'Symbol.toPrimitive') &&
          mayBeCallableForToPrim(heap, c.symbols['Symbol.toPrimitive'])) return false;
    }
    if (cellHasAccessors(c) || cellMeta(c, 'opaqueSource')) return false;
    if (mayBeCallableForToPrim(heap, cellMeta(c, 'computedWrite')) ||
        mayBeCallableForToPrim(heap, cellMeta(c, 'any'))) return false;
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
    // A multi-type opaque (`typeNames`, e.g. String|Number|Boolean) has no
    // single wrapper prototype for ECMA-262 §7.1.18 ToObject.
    if (ov.typeNames && ov.typeNames.size > 1) return null;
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

  // 1. Key must be definitely primitive (or, for pure reads `!forWrite`, a
  //    clean reviver-free `JSON.parse()` value whose `ToPropertyKey` can only
  //    invoke untampered built-in `Object.prototype.toString` / `Array.prototype.join`)
  //    so `ToPropertyKey` is pure & deterministic (ECMA-262 §7.1.19, §25.5.1).
  const protoHasToPrimOverride = (c) => {
    if (!c) return false;
    if (cellMeta(c, 'any')) return true;
    const hasCw = !!cellMeta(c, 'computedWrite');
    const cwKey = hasCw ? cellMeta(c, 'computedWriteKey') : null;
    const keys = ['toString', 'valueOf', 'join'];
    for (let ki = 0; ki < keys.length; ki++) {
      const k = keys[ki];
      if ((c.fields && Object.prototype.hasOwnProperty.call(c.fields, k)) ||
          (c.getters && Object.prototype.hasOwnProperty.call(c.getters, k))) return true;
      if (hasCw && !keyValueExcludesProp(cwKey, k, '!' + k)) return true;
    }
    if (c.symbolFields && Object.prototype.hasOwnProperty.call(c.symbolFields, 'Symbol.toPrimitive')) return true;
    return false;
  };
  const canUseJsonKey = !forWrite && !!(ctx && !ctx.opaque.metaMutated &&
    !ctx.opaque.jsonPropMutated && !ctx.opaque.arrayNonIdxMutated) &&
    !protoHasToPrimOverride(objProtoCell) && !protoHasToPrimOverride(arrProtoCell);
  const kvs = disjunctVariants(keyVal);
  if (kvs.length === 0) return null;
  let keyMayBeProto = false;
  let keyMayBeLength = false;
  let hasOpaqueJsonKey = false;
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
    } else if (kv.kind === V.OPAQUE && (kv.typeName || (kv.typeNames && kv.typeNames.size > 0))) {
      let allPrim = true;
      let mayBeStr = false;
      if (kv.typeNames && kv.typeNames.size > 0) {
        for (const tn of kv.typeNames) {
          if (!DYN_IDX_PRIM_TYPES.has(tn)) { allPrim = false; break; }
          if (tn === 'String') mayBeStr = true;
        }
      } else {
        if (!DYN_IDX_PRIM_TYPES.has(kv.typeName)) allPrim = false;
        else if (kv.typeName === 'String') mayBeStr = true;
      }
      if (!allPrim) {
        if (canUseJsonKey && kv.jsonDecoded && !kv.domCell) {
          keyMayBeProto = true;
          keyMayBeLength = true;
          hasOpaqueJsonKey = true;
          continue;
        }
        return null;
      }
      if (mayBeStr) {
        if (!(kv.sanitizedFor && (kv.sanitizedFor.has('!__proto__') || kv.sanitizedFor.has('num')))) {
          keyMayBeProto = true;
        }
        if (!(kv.sanitizedFor && kv.sanitizedFor.has('num'))) {
          keyMayBeLength = true;
        }
      }
    } else if (canUseJsonKey && kv.kind === V.OPAQUE && kv.jsonDecoded && !kv.domCell) {
      keyMayBeProto = true;
      keyMayBeLength = true;
      hasOpaqueJsonKey = true;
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
    // ECMA-262 §10.1.8 / §20.1.2 / §20.2.2 / §22.1.2: standard built-in
    // constructors (`Object`, `Array`, `Function`, `String`, `Number`, `Boolean`)
    // are ordinary function objects with no accessors unless mutated on
    // `dom:global:<Name>` or `Function.prototype`. Pure reads (`!forWrite`) are
    // referentially transparent, and `Object.defineProperty(Ctor, k, { value: v })`
    // (`defineOwnOnly`) either throws TypeError or establishes own data property
    // `Ctor[k] === v` (§10.1.6.3).
    if (ov.kind === V.OPAQUE && ov.typeName &&
        Object.prototype.hasOwnProperty.call(DYN_IDX_STD_CTORS, ov.typeName) &&
        (!forWrite || defineOwnOnly)) {
      const gCellId = 'dom:global:' + DYN_IDX_STD_CTORS[ov.typeName];
      const fnProtoCell = overlayGet(state.heap, 'builtin:Function.prototype');
      const gCell = overlayGet(state.heap, gCellId);
      const fnProtoBad = cellHasAccessors(fnProtoCell) ||
        (fnProtoCell && (fnProtoCell.protoUnknown ||
          cellProtos(fnProtoCell).some(p => p !== null && p !== 'builtin:Object.prototype')));
      const gCellBad = cellHasAccessors(gCell) ||
        (gCell && (gCell.protoUnknown || cellProtos(gCell).length > 0));
      if (!fnProtoBad && !gCellBad) {
        const covId = 'ctor:' + ov.typeName;
        if (coveredObjIds.indexOf(covId) === -1) coveredObjIds.push(covId);
        if (extraProtoObjIds.indexOf(gCellId) === -1) extraProtoObjIds.push(gCellId);
        if (extraProtoObjIds.indexOf('builtin:Function.prototype') === -1) extraProtoObjIds.push('builtin:Function.prototype');
        if (extraProtoObjIds.indexOf('dom:__untracked_writes__') === -1) extraProtoObjIds.push('dom:__untracked_writes__');
        continue;
      }
    }
    // ECMA-262 §20.2.3 / §10.3: built-in methods (`BOUND_METHOD`) are ordinary
    // function objects whose `[[Prototype]]` is `%Function.prototype%` and own
    // mutations land in `dom:bound:*`. Pure reads (`!forWrite`) are deterministic
    // while neither `%Function.prototype%` nor `dom:bound:*` carries accessors or
    // non-standard prototypes.
    if (!forWrite && ov.kind === V.BOUND_METHOD) {
      const bKey = 'dom:bound:' + (ov.ownerType || '') + ':' + (ov.namespaceName || '') + ':' + (ov.methodName || '');
      const fnProtoCell = overlayGet(state.heap, 'builtin:Function.prototype');
      const bCell = overlayGet(state.heap, bKey);
      const fnProtoBad = cellHasAccessors(fnProtoCell) ||
        (fnProtoCell && (fnProtoCell.protoUnknown ||
          cellProtos(fnProtoCell).some(p => p !== null && p !== 'builtin:Object.prototype')));
      const bCellBad = cellHasAccessors(bCell) ||
        (bCell && (bCell.protoUnknown || cellProtos(bCell).length > 0));
      if (!fnProtoBad && !bCellBad) {
        const covId = 'bm:' + bKey;
        if (coveredObjIds.indexOf(covId) === -1) coveredObjIds.push(covId);
        if (extraProtoObjIds.indexOf(bKey) === -1) extraProtoObjIds.push(bKey);
        if (extraProtoObjIds.indexOf('builtin:Function.prototype') === -1) extraProtoObjIds.push('builtin:Function.prototype');
        if (extraProtoObjIds.indexOf('dom:__untracked_writes__') === -1) extraProtoObjIds.push('dom:__untracked_writes__');
        continue;
      }
    }
    // ECMA-262 §10.3 / §20.2.4: built-in non-constructor methods (`O:Function:JP`)
    // are ordinary function objects with `[[Prototype]] === %Function.prototype%`;
    // own writes land in `dom:__untracked_writes__` and prototype writes land on
    // `Function.prototype` / `Object.prototype` (all tracked in `objIds`).
    if (!forWrite && ov.kind === V.OPAQUE && ov.jsonOrProto && ov.typeName === 'Function' &&
        !ov.domCell && !(ov.typeNames && ov.typeNames.size > 1) && !(ctx && ctx.opaque.metaMutated)) {
      const fnProtoCell = overlayGet(state.heap, 'builtin:Function.prototype');
      const fnProtoBad = cellHasAccessors(fnProtoCell) ||
        (fnProtoCell && (fnProtoCell.protoUnknown ||
          cellProtos(fnProtoCell).some(p => p !== null && p !== 'builtin:Object.prototype')));
      if (!fnProtoBad) {
        const covId = 'fn:jp';
        if (coveredObjIds.indexOf(covId) === -1) coveredObjIds.push(covId);
        if (extraProtoObjIds.indexOf('builtin:Function.prototype') === -1) extraProtoObjIds.push('builtin:Function.prototype');
        if (extraProtoObjIds.indexOf('dom:__untracked_writes__') === -1) extraProtoObjIds.push('dom:__untracked_writes__');
        continue;
      }
    }
    // ECMA-262 §10.1.8 OrdinaryGet on a standard intrinsic prototype
    // (`Function.prototype[k]`, `String.prototype[k]`, ...) with a primitive key
    // is deterministic while no analysed code installed accessors / a Proxy /
    // a non-standard [[Prototype]] on it or on %Object.prototype%. The only
    // intrinsic accessor on these chains (Annex B `__proto__`) returns
    // [[GetPrototypeOf]] — itself tracked by the cell — so pure reads are
    // referentially transparent; writes to the cell invalidate via `objIds`.
    // `Object.defineProperty(proto, k, { value: v })` (`defineOwnOnly`) on these
    // ordinary objects either throws (non-configurable / non-extensible) or
    // leaves own data property `k === v` (§10.1.6.3) — except %Array.prototype%
    // "length", whose ArraySetLength coerces the value (§10.4.2.4).
    if ((!forWrite || defineOwnOnly) && ov.kind === V.OBJECT && typeof ov.objId === 'string' &&
        STD_INTRINSIC_PROTO_IDS.has(ov.objId) &&
        !(forWrite && keyMayBeLength && ov.objId === 'builtin:Array.prototype')) {
      const ipc = overlayGet(state.heap, ov.objId);
      const ipcBad = !!(ipc && (ipc.kind === 'Proxy' || cellHasAccessors(ipc) || ipc.protoUnknown ||
        cellProtos(ipc).some(p => p !== null && p !== 'builtin:Object.prototype')));
      if (!ipcBad) {
        if (coveredObjIds.indexOf(ov.objId) === -1) coveredObjIds.push(ov.objId);
        continue;
      }
    }
    // ECMA-262 §25.5.1 JSON.parse (no reviver) + §7.3.5 CreateDataProperty +
    // §10.1.9.1 OrdinarySetWithOwnDescriptor: a JSON-decoded Object/Array is
    // an extensible ordinary object whose own properties are writable data
    // properties and whose [[Prototype]] is %Object.prototype% /
    // %Array.prototype%. Both OrdinaryGet and OrdinarySet with a primitive key
    // are deterministic while (a) standard prototypes carry no accessors,
    // non-writable properties, or non-standard [[Prototype]] (checked above;
    // both are in `objIds`), (b) no analysed code installed accessors /
    // non-extensibility / non-writable descriptors / custom prototypes on an
    // opaque object (`ctx.opaque.metaMutated`), and (c) no subsequent opaque
    // mutation occurred (`dropOpaqueDynIdx`). When `!ov.typeName && !ov.objectOrNull`,
    // `ov` may also be a JSON primitive (strict-mode throws; sloppy-mode no-op
    // preserving `prevDynVal`), handled identically to `prim:<Prim>`.
    if (ov.kind === V.OPAQUE && (ov.jsonDecoded || (!forWrite && ov.jsonOrProto)) && !ov.domCell &&
        !(ov.typeNames && ov.typeNames.size > 1) &&
        (!ov.typeName || ov.typeName === 'Object' || ov.typeName === 'Array' ||
         (!forWrite && ov.jsonOrProto && ov.typeName === 'Function')) &&
        !(ctx && ctx.opaque.metaMutated)) {
      const mayBePrimJson = !ov.typeName && !ov.objectOrNull;
      let canCoverJson = !forWrite || !mayBePrimJson ||
        (prevDynVal && Array.isArray(prevCoveredObjIds) && prevCoveredObjIds.indexOf(OPAQUE_JSON_COV_ID) !== -1);
      if (canCoverJson && (!forWrite && ov.jsonOrProto)) {
        // ECMA-262 §10.1.8: `jsonOrProto` values are either JSON values or
        // intrinsic values reachable from `%Object.prototype%`/`%Array.prototype%`
        // (`Object.prototype`, `Array.prototype`, `Object`, `Array`,
        // `Function.prototype`, built-in methods). Pure reads (`!forWrite`)
        // remain referentially transparent while none of those prototypes or
        // globals carry custom accessors or non-standard `[[Prototype]]`.
        const jpWatched = [
          'builtin:Function.prototype',
          'dom:global:Object',
          'dom:global:Array',
        ];
        if (mayBePrimJson) {
          jpWatched.push('builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype');
        }
        for (let ji = 0; ji < jpWatched.length; ji++) {
          const jid = jpWatched[ji];
          const jc = overlayGet(state.heap, jid);
          if (cellHasAccessors(jc) ||
              (jc && (jc.protoUnknown ||
                cellProtos(jc).some(p => p !== null && p !== 'builtin:Object.prototype' && p !== 'builtin:Function.prototype')))) {
            canCoverJson = false;
            break;
          }
          if (extraProtoObjIds.indexOf(jid) === -1) extraProtoObjIds.push(jid);
        }
        if (canCoverJson && extraProtoObjIds.indexOf('dom:__untracked_writes__') === -1) {
          extraProtoObjIds.push('dom:__untracked_writes__');
        }
      } else if (canCoverJson && forWrite && mayBePrimJson) {
        const primProtos = ['builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype'];
        for (let pi = 0; pi < primProtos.length; pi++) {
          const ppCell = overlayGet(state.heap, primProtos[pi]);
          if (cellHasAccessors(ppCell) ||
              (ppCell && (ppCell.protoUnknown ||
                cellProtos(ppCell).some(p => p !== null && p !== 'builtin:Object.prototype')))) {
            canCoverJson = false;
            break;
          }
          if (extraProtoObjIds.indexOf(primProtos[pi]) === -1) extraProtoObjIds.push(primProtos[pi]);
        }
      }
      if (canCoverJson) {
        const covId = ov.jsonDecoded ? OPAQUE_JSON_COV_ID : OPAQUE_JSON_OR_PROTO_COV_ID;
        if (coveredObjIds.indexOf(covId) === -1) coveredObjIds.push(covId);
        if (extraProtoObjIds.indexOf('builtin:Array.prototype') === -1) extraProtoObjIds.push('builtin:Array.prototype');
        if (!ov.notArray) hasArray = true;
        if (forWrite && mayBePrimJson) preservedPrimWrite = true;
        continue;
      }
    }
    const isClosureFnCell = !!(ov.kind === V.CLOSURE && ov.fnCell && !String(ov.fnCell).startsWith('builtin:'));
    const ovCellId = isClosureFnCell ? ov.fnCell : (ov.kind === V.OBJECT ? ov.objId : null);
    if (!ovCellId || String(ovCellId).startsWith('builtin:')) {
      uncoveredCount++;
      continue;
    }
    const cell = overlayGet(state.heap, ovCellId);
    if (!cell) { uncoveredCount++; continue; }
    const isObj = cell.kind === 'Object' || cell.kind === 'object' ||
      (isClosureFnCell && cell.kind === 'Function');
    const isArr = cell.kind === 'Array' || cell.kind === 'array';
    const isPureReadBuiltin = !forWrite && (
      cell.kind === 'TypedArray' || cell.kind === 'ArrayBuffer' ||
      cell.kind === 'DataView' || cell.kind === 'Date' ||
      cell.kind === 'RegExp' || cell.kind === 'Map' ||
      cell.kind === 'Set' || cell.kind === 'Error' || cell.kind === 'Arguments'
    );
    if (!isObj && !isArr && !isPureReadBuiltin) { uncoveredCount++; continue; }
    if (cellHasAccessors(cell)) { uncoveredCount++; continue; }
    if (forWrite && !defineOwnOnly && (cell.frozen || cell.sealed || cell.nonExtensible || cell.nonWritable ||
        (cell.nonWritableFields && cell.nonWritableFields.size > 0) ||
        (cell.meta && cell.meta.hasNonWritable))) {
      uncoveredCount++;
      continue;
    }
    let badProto = false;
    const cellExtraProtos = [];
    if (isClosureFnCell) {
      const fnProtoCell = overlayGet(state.heap, 'builtin:Function.prototype');
      if (cellHasAccessors(fnProtoCell) ||
          (forWrite && !defineOwnOnly && cellHasNonWritable(fnProtoCell)) ||
          (fnProtoCell && (fnProtoCell.protoUnknown ||
            cellProtos(fnProtoCell).some(p => p !== null && p !== 'builtin:Object.prototype')))) {
        badProto = true;
      } else {
        cellExtraProtos.push('builtin:Function.prototype');
      }
    }
    if (isPureReadBuiltin) {
      // Backing ArrayBuffer mutations (via this or another TypedArray/DataView view)
      // affect indexed reads on TypedArray/DataView, so track the backing buffer cell.
      if ((cell.kind === 'TypedArray' || cell.kind === 'DataView') &&
          cell.fields && cell.fields.buffer && cell.fields.buffer.kind === V.OBJECT &&
          cell.fields.buffer.objId) {
        cellExtraProtos.push(cell.fields.buffer.objId);
      }
      // Track the implicit default built-in prototype when no explicit proto overrides it.
      if (!cell.nullProto && cellProtos(cell).length === 0 && cell.kind !== 'Arguments') {
        const defBuiltinP = cell.kind === 'TypedArray'
          ? ('builtin:' + (cell.typeName || 'Uint8Array') + '.prototype')
          : ('builtin:' + cell.kind + '.prototype');
        const defPIds = cell.kind === 'TypedArray'
          ? [defBuiltinP, 'builtin:TypedArray.prototype']
          : [defBuiltinP];
        for (let dpi = 0; dpi < defPIds.length; dpi++) {
          const dpid = defPIds[dpi];
          const dpc = overlayGet(state.heap, dpid);
          if (dpc && (dpc.kind === 'Proxy' || cellHasAccessors(dpc) || dpc.protoUnknown)) {
            badProto = true;
            break;
          }
          cellExtraProtos.push(dpid);
        }
      }
    }
    if (!badProto && forWrite && !defineOwnOnly) {
      // ECMA-262 §10.1.9.1 (OrdinarySetWithOwnDescriptor) + §25.5.1: writing
      // `o[k] = v` creates/updates own data property `o[k] = v` across custom
      // prototypes as long as no prototype in the [[Prototype]] chain is a
      // Proxy, defines accessors, has non-writable properties, or is an unknown
      // non-JSON prototype (JSON.parse values have only writable plain data
      // properties and standard Object/Array prototypes). Every traversed
      // prototype is tracked in `cellExtraProtos` for invalidation.
      let sawJsonUnknownWrite = false;
      const checkWriteProtoUnknown = (c) => {
        if (!c.protoUnknown) return true;
        if (c.protoMayHaveAccessors !== false || (ctx && ctx.opaque.metaMutated)) return false;
        const po = cellMeta(c, 'protoOpaque');
        if (!po || po.kind === V.BOTTOM) return false;
        const pvs = disjunctVariants(po);
        if (pvs.length === 0) return false;
        for (let pi = 0; pi < pvs.length; pi++) {
          const pv = pvs[pi];
          if (!pv || pv.kind === V.BOTTOM) continue;
          if (pv.kind === V.OPAQUE && pv.jsonDecoded) continue;
          return false;
        }
        sawJsonUnknownWrite = true;
        return true;
      };
      if (!checkWriteProtoUnknown(cell)) { uncoveredCount++; continue; }
      const seenProtos = new Set([ovCellId]);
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
        if (!pc || pc.kind === 'Proxy' || !checkWriteProtoUnknown(pc) ||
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
      if (!badProto && sawJsonUnknownWrite) {
        cellExtraProtos.push('dom:__untracked_writes__');
      }
    } else if (!badProto) {
      // ECMA-262 §10.1.8: OrdinaryGet is pure/referentially transparent across
      // custom prototypes as long as no object on the [[Prototype]] chain is a
      // Proxy, defines accessors, or has an opaque non-JSON prototype that may
      // hold accessors; every prototype cell is added to `objIds` so any
      // subsequent mutation to the chain invalidates the `dynIdx` entry.
      const seenProtos = new Set([ovCellId]);
      const pQueue = [];
      let sawAccessorFreeUnknown = false;
      const checkProtoUnknown = (c) => {
        if (!c.protoUnknown) return true;
        if (c.protoMayHaveAccessors !== false || (ctx && ctx.opaque.metaMutated)) return false;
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
          if (!pc) {
            if (typeof pid === 'string' && pid.startsWith('builtin:')) {
              cellExtraProtos.push(pid);
              if (pid !== 'builtin:TypedArray.prototype' && pid.endsWith('Array.prototype') &&
                  !seenProtos.has('builtin:TypedArray.prototype')) {
                seenProtos.add('builtin:TypedArray.prototype');
                pQueue.push('builtin:TypedArray.prototype');
              }
              continue;
            }
            badProto = true;
            break;
          }
          if (pc.kind === 'Proxy' || cellHasAccessors(pc) || !checkProtoUnknown(pc)) {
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
    if (coveredObjIds.indexOf(ovCellId) === -1) coveredObjIds.push(ovCellId);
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
    if (!defineOwnOnly && keyMayBeProto) {
      const writeProtoCells = [];
      if (!isPlainObjectInheritingObjProto(state.heap, writeVal, writeProtoCells)) {
        return null;
      }
      for (let wi = 0; wi < writeProtoCells.length; wi++) {
        if (objIds.indexOf(writeProtoCells[wi]) === -1) objIds.push(writeProtoCells[wi]);
      }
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

  if (hasOpaqueJsonKey) {
    if (objIds.indexOf('builtin:Object.prototype') === -1) objIds.push('builtin:Object.prototype');
    if (objIds.indexOf('builtin:Array.prototype') === -1) objIds.push('builtin:Array.prototype');
    if (objIds.indexOf('@opaqueJsonKey') === -1) objIds.push('@opaqueJsonKey');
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
function collectOwnObjectValues(state, objVal, db, ctx, keyVal) {
  if (!state || !state.heap || !objVal) return null;
  const ovs = disjunctVariants(objVal);
  if (ovs.length === 0) return null;
  let allowedKeys = null;
  if (keyVal && keyVal.kind === V.CONCRETE && typeof keyVal.value !== 'symbol') {
    allowedKeys = [String(keyVal.value)];
  } else if (keyVal && keyVal.kind === V.ONE_OF && Array.isArray(keyVal.values) &&
      keyVal.values.length > 0 && keyVal.values.every(x => typeof x !== 'symbol')) {
    const uniq = [];
    const seen = new Set();
    for (let ki = 0; ki < keyVal.values.length; ki++) {
      const ks = String(keyVal.values[ki]);
      if (!seen.has(ks)) { seen.add(ks); uniq.push(ks); }
    }
    allowedKeys = uniq;
  }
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
        if (allowedKeys) {
          for (let ki = 0; ki < allowedKeys.length; ki++) {
            const ks = allowedKeys[ki];
            if (ks === 'length') {
              collected.push(ov.kind === V.CONCRETE && typeof ov.value === 'string'
                ? concrete(ov.value.length, 'number', ov.provenance)
                : interval(0, Infinity, ov.provenance, undefined, true));
            } else if (/^(0|[1-9]\d*)$/.test(ks)) {
              const idx = Number(ks);
              if (ov.kind === V.CONCRETE && typeof ov.value === 'string') {
                if (idx < ov.value.length) {
                  collected.push(concrete(ov.value[idx], 'string', ov.provenance, ov.labels));
                }
              } else {
                collected.push(opaque(ov.assumptionIds || [], 'String', ov.provenance, ov.labels));
              }
            }
          }
        } else {
          collected.push(opaque(ov.assumptionIds || [], 'String', ov.provenance, ov.labels));
          collected.push(ov.kind === V.CONCRETE && typeof ov.value === 'string'
            ? concrete(ov.value.length, 'number', ov.provenance)
            : interval(0, Infinity, ov.provenance, undefined, true));
        }
      }
      // Number / Boolean / Symbol / BigInt wrappers have zero own properties
      // (hasOwnProperty is always false), so they contribute nothing here.
      continue;
    }
    // ECMA-262 §25.5.1 JSON.parse (no reviver): every own property of a clean
    // JSON-decoded Object/Array (and Array `.length` uint32) is itself a JSON
    // value (`jsonDecoded: true`), never an inherited prototype/constructor.
    // When opaque writes stayed within the `jsonOrProto` closure (no meta or
    // non-closure mutations), own properties degrade soundly to `jsonOrProto`.
    if (ov.kind === V.OPAQUE && ov.jsonDecoded && !ov.domCell &&
        !(ov.typeNames && ov.typeNames.size > 1) &&
        (!ov.typeName || ov.typeName === 'Object' || ov.typeName === 'Array') &&
        ctx && !ctx.opaque.metaMutated &&
        (!ctx.opaque.jsonPropMutated || !ctx.opaque.jsonOrProtoMutated)) {
      let jv = opaque(ov.assumptionIds || [], null, ov.provenance, ov.labels);
      jv = Object.freeze(Object.assign({}, jv, !ctx.opaque.jsonPropMutated ? { jsonDecoded: true } : { jsonOrProto: true }));
      collected.push(jv);
      continue;
    }
    if (ov.kind !== V.OBJECT || !ov.objId || String(ov.objId).startsWith('builtin:')) return null;
    const cell = overlayGet(state.heap, ov.objId);
    if (!cell || (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) return null;
    if (cellHasAccessors(cell)) return null;
    if (cellMeta(cell, 'opaqueSource') || cellMeta(cell, 'urlParamsBacked')) return null;
    if (allowedKeys) {
      if (cell.fields) {
        for (let ki = 0; ki < allowedKeys.length; ki++) {
          const k = allowedKeys[ki];
          if (Object.prototype.hasOwnProperty.call(cell.fields, k) && cell.fields[k]) {
            collected.push(cell.fields[k]);
          }
        }
      }
      if (cell.kind === 'Array' && allowedKeys.indexOf('length') !== -1 &&
          (!cell.fields || !Object.prototype.hasOwnProperty.call(cell.fields, 'length'))) {
        collected.push(interval(0, Infinity, ov.provenance, undefined, true));
      }
      const cw = cellMeta(cell, 'computedWrite');
      if (cw && cw.kind !== V.BOTTOM) {
        const cwKey = cellMeta(cell, 'computedWriteKey');
        if (!cwKey || allowedKeys.some(k => !keyValueExcludesProp(cwKey, k))) {
          collected.push(cw);
        }
      }
      const anyV = cellMeta(cell, 'any');
      if (anyV && anyV.kind !== V.BOTTOM) collected.push(anyV);
    } else {
      if (cell.fields) {
        for (const k in cell.fields) {
          if (cell.fields[k]) collected.push(cell.fields[k]);
        }
      }
      if (cell.kind === 'Array' && (!cell.fields || !Object.prototype.hasOwnProperty.call(cell.fields, 'length'))) {
        collected.push(interval(0, Infinity, ov.provenance, undefined, true));
      }
      const cw = cellMeta(cell, 'computedWrite');
      if (cw && cw.kind !== V.BOTTOM) collected.push(cw);
      const anyV = cellMeta(cell, 'any');
      if (anyV && anyV.kind !== V.BOTTOM) collected.push(anyV);
    }
  }
  if (collected.length === 0) return bottom();
  return joinMany(collected, db);
}

function keyValueExcludesProp(kv, propName, guardFact) {
  if (!kv || kv.kind === V.BOTTOM) return false;
  const vars = disjunctVariants(kv);
  if (vars.length === 0) return false;
  const effFact = guardFact || ('!' + propName);
  const strExcl = '!str:' + propName;
  for (let i = 0; i < vars.length; i++) {
    const v = vars[i];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.CONCRETE) {
      if (typeof v.value === 'symbol') continue;
      if (String(v.value) === propName) return false;
      continue;
    }
    if (v.kind === V.ONE_OF) {
      if (!Array.isArray(v.values) || v.values.length === 0) return false;
      for (let j = 0; j < v.values.length; j++) {
        const x = v.values[j];
        if (typeof x !== 'symbol' && String(x) === propName) return false;
      }
      continue;
    }
    if (v.kind === V.INTERVAL) continue;
    const isDefStr = v.kind === V.STR_PATTERN ||
      (v.kind === V.OPAQUE && (v.typeName === 'String' || v.typeName === 'string') &&
       !(v.typeNames && v.typeNames.size > 1));
    if (v.sanitizedFor && (v.sanitizedFor.has(effFact) || (isDefStr && v.sanitizedFor.has(strExcl)) || v.sanitizedFor.has('num'))) {
      continue;
    }
    if (v.kind === V.STR_PATTERN || (v.kind === V.OPAQUE && v.strPattern)) {
      const sp = v.kind === V.STR_PATTERN ? v : v.strPattern;
      if (typeof sp.exactLength === 'number' && sp.exactLength !== propName.length) continue;
      if (typeof sp.prefix === 'string' && sp.prefix.length > 0 &&
          !propName.startsWith(sp.prefix) && !sp.prefix.startsWith(propName)) {
        continue;
      }
      if (typeof sp.suffix === 'string' && sp.suffix.length > 0 &&
          !propName.endsWith(sp.suffix) && !sp.suffix.endsWith(propName)) {
        continue;
      }
      return false;
    }
    if (v.kind === V.OPAQUE) {
      if (v.typeNames && v.typeNames.size > 0) {
        let allSafePrim = true;
        for (const tn of v.typeNames) {
          if (tn !== 'Number' && tn !== 'Boolean' && tn !== 'Symbol' && tn !== 'BigInt') {
            allSafePrim = false;
            break;
          }
        }
        if (allSafePrim) continue;
        return false;
      }
      if (v.typeName === 'Number' || v.typeName === 'Boolean' ||
          v.typeName === 'Symbol' || v.typeName === 'BigInt') {
        continue;
      }
    }
    return false;
  }
  return true;
}

const OBJ_PROTO_BUILTIN_PROPS = Object.freeze([
  'toString', 'valueOf', 'hasOwnProperty',
  'isPrototypeOf', 'propertyIsEnumerable', 'toLocaleString',
]);
const FN_PROTO_BUILTIN_PROPS = Object.freeze([
  'toString', 'valueOf', 'hasOwnProperty',
  'isPrototypeOf', 'propertyIsEnumerable', 'toLocaleString',
  'call', 'apply', 'bind',
]);

function builtinTrackPropsForObjIds(objIds) {
  if (!Array.isArray(objIds) || objIds.length === 0) return null;
  if (objIds.indexOf('builtin:Function.prototype') !== -1) return FN_PROTO_BUILTIN_PROPS;
  if (objIds.indexOf('builtin:Object.prototype') !== -1) return OBJ_PROTO_BUILTIN_PROPS;
  return null;
}

function objProtoSetterIntact(heap) {
  if (!heap) return false;
  const op = overlayGet(heap, 'builtin:Object.prototype');
  if (!op) return true;
  if (op.hasDeletedProp || cellMeta(op, 'hasDeletedProp') ||
      cellMeta(op, 'opaqueSource') || cellMeta(op, 'definedOwnProto')) {
    return false;
  }
  if ((op.fields && Object.prototype.hasOwnProperty.call(op.fields, '__proto__')) ||
      (op.getters && Object.prototype.hasOwnProperty.call(op.getters, '__proto__')) ||
      (op.setters && Object.prototype.hasOwnProperty.call(op.setters, '__proto__'))) {
    return false;
  }
  return true;
}

// ECMA-262 §10.1.8 / Annex B §B.2.2.1: determine whether a heap mutation to
// `id` (from `oldCell` to `newCell`) preserves the read result of
// `obj["__proto__"]` (`protoStable`), `obj["constructor"]` (`ctorStable`), and
// any tracked built-in prototype method keys (`trackProps`).
function cellSpecialKeyStability(id, oldCell, newCell, forceCheckCw, protoSetterIntact, trackProps) {
  const allUnstable = { protoStable: false, ctorStable: false, stableProps: null };
  const allStable = {
    protoStable: true,
    ctorStable: true,
    stableProps: (trackProps && trackProps.length > 0) ? trackProps : null,
  };
  if (id === '@opaqueJsonKey') {
    return (forceCheckCw || oldCell !== newCell) ? allUnstable : allStable;
  }
  if (id === 'dom:__untracked_writes__') {
    if (!forceCheckCw && oldCell === newCell) return allStable;
    if (!newCell || !newCell.fields) return allUnstable;
    const untrackedExcludes = (propName, guardFact) => {
      for (const wt in newCell.fields) {
        const prevV = oldCell && oldCell.fields ? oldCell.fields[wt] : undefined;
        const nextV = newCell.fields[wt];
        const prevK = oldCell ? cellMeta(oldCell, 'key:' + wt) : null;
        const nextK = cellMeta(newCell, 'key:' + wt);
        if (!forceCheckCw && prevV === nextV && prevK === nextK) continue;
        if (!keyValueExcludesProp(nextK, propName, guardFact)) return false;
      }
      return true;
    };
    let stableProps = null;
    if (trackProps && trackProps.length > 0) {
      const kept = [];
      for (let ti = 0; ti < trackProps.length; ti++) {
        const tp = trackProps[ti];
        if (untrackedExcludes(tp, '!' + tp)) kept.push(tp);
      }
      if (kept.length > 0) {
        stableProps = kept.length === trackProps.length ? trackProps : Object.freeze(kept);
      }
    }
    return {
      protoStable: untrackedExcludes('__proto__', '!__proto__'),
      ctorStable: untrackedExcludes('constructor', '!constructor'),
      stableProps,
    };
  }
  if (!newCell) {
    return (oldCell !== newCell) ? allUnstable : allStable;
  }
  if ((oldCell && oldCell.kind === 'Proxy') || newCell.kind === 'Proxy') {
    return allUnstable;
  }
  if (!oldCell) {
    const isIntrinsicProto = typeof id === 'string' && STD_INTRINSIC_PROTO_IDS.has(id);
    const isDomGlobalOrBound = typeof id === 'string' &&
      (id.startsWith('dom:global:') || id.startsWith('dom:bound:'));
    if (!isIntrinsicProto && !isDomGlobalOrBound) {
      return allUnstable;
    }
    if (newCell.protoUnknown) return allUnstable;
    const nps = cellProtos(newCell);
    if (isIntrinsicProto) {
      if (newCell.nullProto && id !== 'builtin:Object.prototype') {
        return allUnstable;
      }
      const validPs = nps.length === 0 ||
        (id !== 'builtin:Object.prototype' && nps.length === 1 && nps[0] === 'builtin:Object.prototype') ||
        (id === 'builtin:Object.prototype' && nps.length === 1 && nps[0] === null);
      if (!validPs) return allUnstable;
    } else {
      if (newCell.nullProto || nps.length > 0) return allUnstable;
    }
  } else {
    if (Boolean(oldCell.nullProto) !== Boolean(newCell.nullProto) ||
        Boolean(oldCell.protoUnknown) !== Boolean(newCell.protoUnknown) ||
        !sameStringArray(cellProtos(oldCell), cellProtos(newCell))) {
      return allUnstable;
    }
  }
  if (cellMeta(oldCell, 'protoOpaque') !== cellMeta(newCell, 'protoOpaque') ||
      cellMeta(oldCell, 'opaqueSource') !== cellMeta(newCell, 'opaqueSource') ||
      cellMeta(oldCell, 'urlParamsBacked') !== cellMeta(newCell, 'urlParamsBacked') ||
      cellMeta(oldCell, 'dynamicGetter') !== cellMeta(newCell, 'dynamicGetter') ||
      Boolean(oldCell && oldCell.hasDeletedProp) !== Boolean(newCell.hasDeletedProp) ||
      cellMeta(oldCell, 'hasDeletedProp') !== cellMeta(newCell, 'hasDeletedProp') ||
      cellMeta(oldCell, 'definedOwnProto') !== cellMeta(newCell, 'definedOwnProto')) {
    return allUnstable;
  }
  const isArr = (newCell.kind === 'Array' || newCell.kind === 'array') &&
    (!oldCell || oldCell.kind === 'Array' || oldCell.kind === 'array');
  if (!isArr && cellMeta(oldCell, 'any') !== cellMeta(newCell, 'any')) {
    return allUnstable;
  }
  const ownMapUnchanged = (mapName, propName) => {
    const om = oldCell && oldCell[mapName];
    const nm = newCell && newCell[mapName];
    const hasO = !!(om && Object.prototype.hasOwnProperty.call(om, propName));
    const hasN = !!(nm && Object.prototype.hasOwnProperty.call(nm, propName));
    if (hasO !== hasN) return false;
    if (hasO && om[propName] !== nm[propName]) return false;
    return true;
  };
  const newCw = cellMeta(newCell, 'computedWrite');
  const oldCw = cellMeta(oldCell, 'computedWrite');
  const newCwKey = cellMeta(newCell, 'computedWriteKey');
  const oldCwKey = cellMeta(oldCell, 'computedWriteKey');
  const propStable = (propName, guardFact) => {
    if (!ownMapUnchanged('fields', propName) ||
        !ownMapUnchanged('getters', propName) ||
        !ownMapUnchanged('setters', propName)) {
      return false;
    }
    const oMay = Boolean(oldCell && oldCell.maybeAbsentFields && oldCell.maybeAbsentFields.has(propName));
    const nMay = Boolean(newCell.maybeAbsentFields && newCell.maybeAbsentFields.has(propName));
    if (oMay !== nMay) return false;
    const oAbs = Boolean(oldCell && oldCell.absentOwn && oldCell.absentOwn.has(propName));
    const nAbs = Boolean(newCell.absentOwn && newCell.absentOwn.has(propName));
    if (oAbs !== nAbs) return false;
    if (propName === '__proto__' && !cellMeta(newCell, 'definedOwnProto')) {
      if (id === 'builtin:Object.prototype') {
        // ECMA-262 §10.4.7 + Annex B §B.2.2.1.2: Object.prototype is an
        // immutable prototype exotic object; ordinary [[Set]] (`computedWrite`)
        // cannot create an own data `__proto__` property or replace its Annex B
        // `__proto__` accessor (checked via fields/getters/setters/definedOwnProto above).
        return true;
      }
      if (protoSetterIntact && !newCell.nullProto && !newCell.protoUnknown) {
        const nps = cellProtos(newCell);
        const inheritsOp = nps.length === 0 ||
          nps.every(p => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
            p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
            p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype');
        if (inheritsOp) {
          // Ordinary [[Set]] with key `'__proto__'` invokes the inherited
          // Annex B setter (mutating [[Prototype]], checked above), never
          // creating an own `'__proto__'` data property.
          return true;
        }
      }
    }
    if (newCw && newCw.kind !== V.BOTTOM) {
      if (forceCheckCw || newCell !== oldCell || newCw !== oldCw || newCwKey !== oldCwKey) {
        if (!keyValueExcludesProp(newCwKey, propName, guardFact)) return false;
      }
    } else if (oldCw && oldCw.kind !== V.BOTTOM) {
      return false;
    }
    return true;
  };
  let stableProps = null;
  if (trackProps && trackProps.length > 0) {
    const kept = [];
    for (let ti = 0; ti < trackProps.length; ti++) {
      const tp = trackProps[ti];
      if (propStable(tp, '!' + tp)) kept.push(tp);
    }
    if (kept.length > 0) {
      stableProps = kept.length === trackProps.length ? trackProps : Object.freeze(kept);
    }
  }
  return {
    protoStable: propStable('__proto__', '!__proto__'),
    ctorStable: propStable('constructor', '!constructor'),
    stableProps,
  };
}

function collectDynSameValRegs(e) {
  if (!e) return null;
  const out = [];
  if (!e.partial && e.aliasReg != null) out.push(e.aliasReg);
  if (Array.isArray(e.sameValRegs)) {
    for (let i = 0; i < e.sameValRegs.length; i++) {
      const r = e.sameValRegs[i];
      if (r != null && out.indexOf(r) === -1) out.push(r);
    }
  }
  return out.length > 0 ? out : null;
}

function isOpaqueJsonDynEntry(e) {
  return !!(e && (
    (e.coveredObjIds && (e.coveredObjIds.indexOf(OPAQUE_JSON_COV_ID) !== -1 ||
      e.coveredObjIds.indexOf(OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) ||
    (e.objIds && e.objIds.indexOf('@opaqueJsonKey') !== -1)
  ));
}

function demoteDynIdxEntry(e, protoStable, ctorStable, stableProps) {
  if (!e || (e.partial && !e.specialOnly) || isOpaqueJsonDynEntry(e)) return null;
  const nextProto = (e.specialOnly ? !!e.protoStable : true) && !!protoStable;
  const nextCtor = (e.specialOnly ? !!e.ctorStable : true) && !!ctorStable;
  let nextProps = null;
  if (stableProps && stableProps.length > 0) {
    if (e.specialOnly) {
      const inter = e.stableProps ? intersectStringArray(e.stableProps, stableProps) : null;
      if (inter && inter.length > 0) nextProps = Object.isFrozen(inter) ? inter : Object.freeze(inter);
    } else {
      nextProps = Object.isFrozen(stableProps) ? stableProps : Object.freeze(stableProps.slice());
    }
  }
  if (!nextProto && !nextCtor && !nextProps) return null;
  const svRegs = collectDynSameValRegs(e);
  if (!svRegs) return null;
  if (e.specialOnly && !!e.protoStable === nextProto && !!e.ctorStable === nextCtor &&
      sameStringArray(e.stableProps || null, nextProps) &&
      sameStringArray(e.sameValRegs, svRegs)) {
    return e;
  }
  const built = {
    val: null,
    objIds: e.objIds,
    coveredObjIds: Object.freeze([]),
    partial: true,
    specialOnly: true,
    protoStable: nextProto,
    ctorStable: nextCtor,
    regs: e.regs,
    cells: e.cells,
    aliasReg: null,
    sameValRegs: Object.freeze(svRegs),
  };
  if (nextProps) built.stableProps = nextProps;
  return Object.freeze(built);
}

function invalidateDynIdxForObj(dynIdx, objId, oldCell, newCell, heap) {
  if (!dynIdx || objId == null) return dynIdx || null;
  const canDemote = arguments.length >= 4;
  let stabNone = null;
  let stabObj = null;
  let stabFn = null;
  let next = null;
  let kept = 0;
  let changed = false;
  for (const k in dynIdx) {
    const e = dynIdx[k];
    if (e.cells && e.cells.indexOf(objId) !== -1) {
      changed = true;
      continue;
    }
    if (e.objIds && e.objIds.indexOf(objId) !== -1) {
      if (canDemote) {
        const trackProps = e.specialOnly ? (e.stableProps || null) : builtinTrackPropsForObjIds(e.objIds);
        let stab;
        if (!trackProps) {
          if (!stabNone) stabNone = cellSpecialKeyStability(objId, oldCell, newCell, true, objProtoSetterIntact(heap), null);
          stab = stabNone;
        } else if (trackProps === OBJ_PROTO_BUILTIN_PROPS) {
          if (!stabObj) stabObj = cellSpecialKeyStability(objId, oldCell, newCell, true, objProtoSetterIntact(heap), OBJ_PROTO_BUILTIN_PROPS);
          stab = stabObj;
        } else if (trackProps === FN_PROTO_BUILTIN_PROPS) {
          if (!stabFn) stabFn = cellSpecialKeyStability(objId, oldCell, newCell, true, objProtoSetterIntact(heap), FN_PROTO_BUILTIN_PROPS);
          stab = stabFn;
        } else {
          stab = cellSpecialKeyStability(objId, oldCell, newCell, true, objProtoSetterIntact(heap), trackProps);
        }
        const dem = demoteDynIdxEntry(e, stab.protoStable, stab.ctorStable, stab.stableProps);
        if (dem) {
          if (dem !== e) changed = true;
          if (!next) next = Object.create(null);
          next[k] = dem;
          kept++;
          continue;
        }
      }
      changed = true;
      continue;
    }
    if (!next) next = Object.create(null);
    next[k] = e;
    kept++;
  }
  if (!changed) return dynIdx;
  return kept > 0 ? Object.freeze(next) : null;
}

function invalidateDynIdxForHeap(dynIdx, oldHeap, newHeap, writtenKeys) {
  if (!dynIdx || (oldHeap === newHeap && (!writtenKeys || writtenKeys.size === 0))) return dynIdx || null;
  let next = null;
  let kept = 0;
  let changed = false;
  let stabCache = null;
  let protoSetterOk = null;
  for (const k in dynIdx) {
    const e = dynIdx[k];
    let cellDirty = false;
    if (e.cells) {
      for (let i = 0; i < e.cells.length; i++) {
        const cid = e.cells[i];
        if (overlayGetRaw(oldHeap, cid) !== overlayGetRaw(newHeap, cid) ||
            (writtenKeys && writtenKeys.has(cid))) {
          cellDirty = true;
          break;
        }
      }
    }
    if (cellDirty) {
      changed = true;
      continue;
    }
    let objDirty = false;
    let protoOk = true;
    let ctorOk = true;
    const initTrackProps = e.specialOnly ? (e.stableProps || null) : builtinTrackPropsForObjIds(e.objIds);
    let propsOk = initTrackProps;
    if (e.objIds) {
      for (let i = 0; i < e.objIds.length; i++) {
        const id = e.objIds[i];
        const rawChanged = overlayGetRaw(oldHeap, id) !== overlayGetRaw(newHeap, id);
        const forced = !!(writtenKeys && writtenKeys.has(id));
        if (!rawChanged && !forced) continue;
        objDirty = true;
        if (!protoOk && !ctorOk && (!propsOk || propsOk.length === 0)) continue;
        if (e.partial && !e.specialOnly) {
          protoOk = false;
          ctorOk = false;
          propsOk = null;
          break;
        }
        if (!stabCache) stabCache = new Map();
        const propTag = !propsOk ? '' : (propsOk === OBJ_PROTO_BUILTIN_PROPS ? ':O' : (propsOk === FN_PROTO_BUILTIN_PROPS ? ':F' : (':' + propsOk.join(','))));
        const ck = (forced ? ('f:' + id) : id) + propTag;
        let st = stabCache.get(ck);
        if (!st) {
          if (protoSetterOk === null) protoSetterOk = objProtoSetterIntact(newHeap);
          st = cellSpecialKeyStability(id, overlayGet(oldHeap, id), overlayGet(newHeap, id), forced, protoSetterOk, propsOk);
          stabCache.set(ck, st);
        }
        if (!st.protoStable) protoOk = false;
        if (!st.ctorStable) ctorOk = false;
        if (propsOk && propsOk.length > 0) {
          if (!st.stableProps || st.stableProps.length === 0) {
            propsOk = null;
          } else if (st.stableProps !== propsOk) {
            const inter = intersectStringArray(propsOk, st.stableProps);
            propsOk = (inter && inter.length > 0) ? (Object.isFrozen(inter) ? inter : Object.freeze(inter)) : null;
          }
        }
      }
    }
    if (objDirty) {
      const dem = (protoOk || ctorOk || (propsOk && propsOk.length > 0))
        ? demoteDynIdxEntry(e, protoOk, ctorOk, propsOk) : null;
      if (dem) {
        if (dem !== e) changed = true;
        if (!next) next = Object.create(null);
        next[k] = dem;
        kept++;
        continue;
      }
      changed = true;
      continue;
    }
    if (!next) next = Object.create(null);
    next[k] = e;
    kept++;
  }
  if (!changed) return dynIdx;
  return kept > 0 ? Object.freeze(next) : null;
}

// Drop every `dynIdx` entry that relies on `OPAQUE_JSON_COV_ID` coverage.
// Opaque JSON objects have no heap cell whose identity could witness a write,
// so the worklist calls this after any instruction that may have mutated an
// opaque object (ECMA-262 [[Set]] / [[Delete]] / [[DefineOwnProperty]] reached
// through a call, an implicit user-function invocation, a resumption, or a
// write on a non-ordinary receiver).
function dropOpaqueDynIdx(state, keepKey) {
  const di = state ? state.dynIdx : null;
  if (!di) return state;
  const isOpaqueEntry = (e) => !!(e && (
    (e.coveredObjIds && (e.coveredObjIds.indexOf(OPAQUE_JSON_COV_ID) !== -1 ||
      e.coveredObjIds.indexOf(OPAQUE_JSON_OR_PROTO_COV_ID) !== -1)) ||
    (e.objIds && e.objIds.indexOf('@opaqueJsonKey') !== -1)
  ));
  let hit = false;
  for (const k in di) {
    if (k === keepKey) continue;
    if (isOpaqueEntry(di[k])) { hit = true; break; }
  }
  if (!hit) return state;
  let next = null;
  let kept = 0;
  for (const k in di) {
    const e = di[k];
    if (k !== keepKey && isOpaqueEntry(e)) {
      continue;
    }
    if (!next) next = Object.create(null);
    next[k] = e;
    kept++;
  }
  const finalDi = kept > 0 ? Object.freeze(next) : null;
  if (!state._frozen) {
    state.dynIdx = finalDi;
    return state;
  }
  return deriveState(state, { dynIdx: finalDi });
}

function invalidateDynIdxForReg(dynIdx, reg) {
  if (!dynIdx || reg == null) return dynIdx || null;
  let next = null;
  let kept = 0;
  let changed = false;
  for (const k in dynIdx) {
    const e = dynIdx[k];
    if (e.regs && e.regs.indexOf(reg) !== -1) {
      changed = true;
      continue;
    }
    let outE = e;
    if (e.sameValRegs && e.sameValRegs.indexOf(reg) !== -1) {
      changed = true;
      const filtered = e.sameValRegs.filter(r => r !== reg);
      if (e.specialOnly && filtered.length === 0) continue;
      const obj = {
        val: e.val,
        objIds: e.objIds,
        coveredObjIds: e.coveredObjIds,
        partial: e.partial,
        regs: e.regs,
        cells: e.cells,
        aliasReg: e.aliasReg || null,
        sameValRegs: filtered.length > 0 ? Object.freeze(filtered) : null,
      };
      if (e.specialOnly) {
        obj.specialOnly = true;
        obj.protoStable = !!e.protoStable;
        obj.ctorStable = !!e.ctorStable;
        if (e.stableProps && e.stableProps.length > 0) obj.stableProps = e.stableProps;
      }
      outE = Object.freeze(obj);
    }
    if (!next) next = Object.create(null);
    next[k] = outE;
    kept++;
  }
  if (!changed) return dynIdx;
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
    if (ea.specialOnly || eb.specialOnly) {
      if ((ea.partial && !ea.specialOnly) || (eb.partial && !eb.specialOnly) ||
          isOpaqueJsonDynEntry(ea) || isOpaqueJsonDynEntry(eb)) {
        allSameA = false;
        continue;
      }
      const jProto = (ea.specialOnly ? !!ea.protoStable : true) && (eb.specialOnly ? !!eb.protoStable : true);
      const jCtor = (ea.specialOnly ? !!ea.ctorStable : true) && (eb.specialOnly ? !!eb.ctorStable : true);
      let jProps = null;
      if (ea.specialOnly && eb.specialOnly) {
        if (ea.stableProps && eb.stableProps) {
          const inter = intersectStringArray(ea.stableProps, eb.stableProps);
          if (inter.length > 0) jProps = Object.isFrozen(inter) ? inter : Object.freeze(inter);
        }
      } else if (ea.specialOnly) {
        jProps = (ea.stableProps && ea.stableProps.length > 0) ? ea.stableProps : null;
      } else {
        jProps = (eb.stableProps && eb.stableProps.length > 0) ? eb.stableProps : null;
      }
      if (!jProto && !jCtor && !jProps) { allSameA = false; continue; }
      const svA = collectDynSameValRegs(ea);
      const svB = collectDynSameValRegs(eb);
      const jSameArr = (svA && svB) ? intersectStringArray(svA, svB) : null;
      if (!jSameArr || jSameArr.length === 0) { allSameA = false; continue; }
      const jObjIds = unionStringArray(ea.objIds, eb.objIds);
      const sameEntry = !!ea.specialOnly && !!ea.protoStable === jProto && !!ea.ctorStable === jCtor &&
        sameStringArray(ea.stableProps || null, jProps) &&
        jObjIds === ea.objIds && sameStringArray(jSameArr, ea.sameValRegs || null);
      if (!sameEntry) allSameA = false;
      if (!out) out = Object.create(null);
      if (sameEntry) {
        out[k] = ea;
      } else {
        const jObj = {
          val: null,
          objIds: jObjIds,
          coveredObjIds: Object.freeze([]),
          partial: true,
          specialOnly: true,
          protoStable: jProto,
          ctorStable: jCtor,
          regs: ea.regs,
          cells: ea.cells,
          aliasReg: null,
          sameValRegs: Object.isFrozen(jSameArr) ? jSameArr : Object.freeze(jSameArr),
        };
        if (jProps) jObj.stableProps = jProps;
        out[k] = Object.freeze(jObj);
      }
      count++;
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
    const jSameArr = (ea.sameValRegs && eb.sameValRegs)
      ? intersectStringArray(ea.sameValRegs, eb.sameValRegs)
      : null;
    const jSameVal = (jSameArr && jSameArr.length > 0) ? jSameArr : null;
    const sameEntry = jv === ea.val && jObjIds === ea.objIds &&
      jCovered === ea.coveredObjIds && jPartial === !!ea.partial &&
      jAlias === (ea.aliasReg || null) &&
      sameStringArray(jSameVal, ea.sameValRegs || null);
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
      sameValRegs: jSameVal,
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
    if (eb.specialOnly) {
      if (es.partial && !es.specialOnly) return false;
      if (eb.protoStable && !(es.specialOnly ? es.protoStable : true)) return false;
      if (eb.ctorStable && !(es.specialOnly ? es.ctorStable : true)) return false;
      if (eb.stableProps && eb.stableProps.length > 0 && es.specialOnly) {
        if (!es.stableProps || es.stableProps.length < eb.stableProps.length) return false;
        for (let i = 0; i < eb.stableProps.length; i++) {
          if (es.stableProps.indexOf(eb.stableProps[i]) === -1) return false;
        }
      }
      if (eb.sameValRegs && eb.sameValRegs.length > 0) {
        const sRegs = collectDynSameValRegs(es);
        if (!sRegs || sRegs.length < eb.sameValRegs.length) return false;
        for (let i = 0; i < eb.sameValRegs.length; i++) {
          if (sRegs.indexOf(eb.sameValRegs[i]) === -1) return false;
        }
      }
      continue;
    }
    if (es.specialOnly) return false;
    if (es.partial && !eb.partial) return false;
    if (eb.aliasReg && es.aliasReg !== eb.aliasReg) return false;
    if (eb.sameValRegs && eb.sameValRegs.length > 0) {
      if (!es.sameValRegs || es.sameValRegs.length < eb.sameValRegs.length) return false;
      for (let i = 0; i < eb.sameValRegs.length; i++) {
        if (es.sameValRegs.indexOf(eb.sameValRegs[i]) === -1) return false;
      }
    }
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
  let normSameVal = null;
  if (Array.isArray(entry.sameValRegs) && entry.sameValRegs.length > 0) {
    const uniq = [];
    for (let i = 0; i < entry.sameValRegs.length; i++) {
      const r = entry.sameValRegs[i];
      if (r != null && uniq.indexOf(r) === -1) uniq.push(r);
    }
    if (uniq.length > 0) normSameVal = Object.freeze(uniq);
  }
  const built = {
    val: entry.specialOnly ? null : entry.val,
    objIds: Object.freeze(entry.objIds ? entry.objIds.slice() : []),
    coveredObjIds: Object.freeze(entry.specialOnly ? [] : (entry.coveredObjIds ? entry.coveredObjIds.slice() : [])),
    partial: entry.specialOnly ? true : !!entry.partial,
    regs: Object.freeze(entry.regs ? entry.regs.slice() : []),
    cells: Object.freeze(entry.cells ? entry.cells.slice() : []),
    aliasReg: entry.specialOnly ? null : (entry.aliasReg || null),
    sameValRegs: normSameVal,
  };
  if (entry.specialOnly) {
    built.specialOnly = true;
    built.protoStable = !!entry.protoStable;
    built.ctorStable = !!entry.ctorStable;
    if (Array.isArray(entry.stableProps) && entry.stableProps.length > 0) {
      built.stableProps = Object.isFrozen(entry.stableProps) ? entry.stableProps : Object.freeze(entry.stableProps.slice());
    }
  }
  nextMap[dynKey] = Object.freeze(built);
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

function areSameValueRegs(ctx, state, r1, r2) {
  if (r1 == null || r2 == null) return false;
  if (r1 === r2) return true;
  if (ctx && ctx.frame && ctx.frame.sameValRegPairs && ctx.frame.sameValRegPairs.size > 0) {
    const pk = r1 < r2 ? (r1 + '\0' + r2) : (r2 + '\0' + r1);
    if (ctx.frame.sameValRegPairs.has(pk)) return true;
  }
  const di = state && state.dynIdx;
  if (di) {
    for (const k in di) {
      const e = di[k];
      if (!e || e.partial) continue;
      const has1 = e.aliasReg === r1 || (e.sameValRegs && e.sameValRegs.indexOf(r1) !== -1);
      if (!has1) continue;
      const has2 = e.aliasReg === r2 || (e.sameValRegs && e.sameValRegs.indexOf(r2) !== -1);
      if (has2) return true;
    }
  }
  return false;
}

function findSpecialStableDynKeys(state, r1, r2) {
  if (!state || !state.dynIdx || r1 == null || r2 == null) return null;
  const di = state.dynIdx;
  let hits = null;
  for (const dk in di) {
    const e = di[dk];
    if (!e || (e.partial && !e.specialOnly)) continue;
    const protoStable = e.specialOnly ? !!e.protoStable : true;
    const ctorStable = e.specialOnly ? !!e.ctorStable : true;
    const stableProps = e.specialOnly ? (e.stableProps || null) : builtinTrackPropsForObjIds(e.objIds);
    if (!protoStable && !ctorStable && (!stableProps || stableProps.length === 0)) continue;
    const has1 = (!e.partial && e.aliasReg === r1) || (e.sameValRegs && e.sameValRegs.indexOf(r1) !== -1);
    if (!has1) continue;
    const has2 = (!e.partial && e.aliasReg === r2) || (e.sameValRegs && e.sameValRegs.indexOf(r2) !== -1);
    if (!has2) continue;
    const sep = dk.indexOf('\0');
    if (sep === -1) continue;
    const kPart = dk.slice(sep + 1);
    if (!kPart.startsWith('r:')) continue;
    const keyReg = kPart.slice(2);
    if (!keyReg) continue;
    if (!hits) hits = [];
    hits.push({ keyReg, protoStable, ctorStable, stableProps });
  }
  return hits;
}

function addDynIdxSameValReg(state, dynKey, reg) {
  if (!state || !state.dynIdx || !dynKey || reg == null) return state;
  const e = state.dynIdx[dynKey];
  if (!e || (e.partial && !e.specialOnly)) return state;
  if ((!e.partial && e.aliasReg === reg) || (e.sameValRegs && e.sameValRegs.indexOf(reg) !== -1)) return state;
  const nextSame = e.sameValRegs ? e.sameValRegs.concat([reg]) : [reg];
  return setDynIdx(state, dynKey, Object.assign({}, e, { sameValRegs: nextSame }));
}

function propagateDynIdxSameVal(state, fromReg, toReg) {
  if (!state || !state.dynIdx || fromReg == null || toReg == null || fromReg === toReg) return state;
  let cur = state;
  const di = cur.dynIdx;
  for (const k in di) {
    const e = di[k];
    if (!e || (e.partial && !e.specialOnly)) continue;
    const matches = (!e.partial && e.aliasReg === fromReg) || (e.sameValRegs && e.sameValRegs.indexOf(fromReg) !== -1);
    if (!matches) continue;
    if ((!e.partial && e.aliasReg === toReg) || (e.sameValRegs && e.sameValRegs.indexOf(toReg) !== -1)) continue;
    const nextSame = e.sameValRegs ? e.sameValRegs.concat([toReg]) : [toReg];
    cur = setDynIdx(cur, k, Object.assign({}, e, { sameValRegs: nextSame }));
  }
  return cur;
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
function callStackContains(state, frame, outFlags) {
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
        if (f.argPrimArrRoles[ri] === 1 || f.argPrimArrRoles[ri] === 3) {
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
  let freshIntrinsicId = null;
  if (frame.argIntrinsicIds && frame.argIntrinsicIds.size > 0) {
    const CTOR_SUF = 'type:GlobalObjectCtor';
    for (const id of frame.argIntrinsicIds) {
      if (ancestorIntrinsicIds && id.endsWith(CTOR_SUF)) {
        const protoPeer = id.slice(0, id.length - CTOR_SUF.length) + 'builtin:Object.prototype';
        if (ancestorIntrinsicIds.has(protoPeer)) continue;
      }
      if (!ancestorIntrinsicIds || !ancestorIntrinsicIds.has(id)) {
        hasFreshIntrinsic = true;
        freshIntrinsicId = id;
        break;
      }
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
  let freshCapFnId = null;
  if (frame.capFnIds && frame.capFnIds.size > 0) {
    for (const id of frame.capFnIds) {
      if (!ancestorCapFnIds || !ancestorCapFnIds.has(id)) {
        hasFreshCapFn = true;
        freshCapFnId = id;
        break;
      }
    }
  }
  if (widenedParamsMatch && !hasFreshCapFn && !hasFreshIntrinsic && !hasScalarToArrayNorm && !hasFreshCapScalar) return true;
  if (seenSameFn && ((frame.hasOpaqueArg && ancestorHasOpaqueArg) ||
      (ancestorHasOpaqueArg && (!frame.argObjIds || frame.argObjIds.size === 0)) ||
      (frame.argObjIds && frame.argObjIds.size > 0 && ancestorObjIds))) {
    let hasFreshObj = false;
    let freshObjId = null;
    let hasFreshPreExistingObj = false;
    let freshPreObjId = null;
    if (frame.argObjIds && frame.argObjIds.size > 0) {
      for (const id of frame.argObjIds) {
        if (!ancestorObjIds || !ancestorObjIds.has(id)) {
          hasFreshObj = true;
          if (!freshObjId) freshObjId = id;
          if (rootHeap && !(frame.nonEmptyArgObjSites && frame.nonEmptyArgObjSites.size === 0)) {
            if (outFlags) outFlags.usedRootHeap = true;
            const rc = overlayGetRaw(rootHeap, id);
            const rcLen = rc && rc.kind === 'Array' && rc.fields ? rc.fields.length : null;
            const rcUnboundedArr = !!(rcLen && (
              (rcLen.kind === V.CONCRETE && rcLen.value === 0) ||
              (rcLen.kind === V.INTERVAL && !Number.isFinite(rcLen.hi)) ||
              rcLen.kind === V.OPAQUE || rcLen.kind === V.TOP
            ));
            if (rc && rc.kind !== 'TypedArray' && !rcUnboundedArr && !cellMeta(rc, 'widened') &&
                !cellMeta(rc, 'computedWrite') && rc.fields && Object.keys(rc.fields).length > 0) {
              hasFreshPreExistingObj = true;
              if (!freshPreObjId) freshPreObjId = id;
            }
          }
        }
      }
      let ancestorIsSummaryPool = false;
      if (hasFreshPreExistingObj && rootHeap && ancestorObjIds) {
        for (const aid of ancestorObjIds) {
          const ac = overlayGetRaw(rootHeap, aid);
          if (ac && (cellMeta(ac, 'computedWrite') || cellMeta(ac, 'widened')) &&
              (!ac.fields || Object.keys(ac.fields).length === 0)) {
            ancestorIsSummaryPool = true;
            break;
          }
        }
      }
      const preExistingTreeStep = hasFreshPreExistingObj && !ancestorIsSummaryPool && !(frame.hasOpaqueArg && ancestorHasOpaqueArg);
      let freshSiteId = null;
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
        const ancSites = ancestorObjSites;
        if (sites) {
          let hasFreshSite = false;
          for (const s of sites) {
            if (!ancSites || !ancSites.has(s)) { hasFreshSite = true; freshSiteId = s; break; }
          }
          if (!hasFreshSite) hasFreshObj = false;
        }
      }
      if (hasFreshObj && outFlags && outFlags.recordReason) {
        outFlags.nonCutoffReason = preExistingTreeStep
          ? ('freshPreObj:' + freshPreObjId)
          : (freshSiteId ? ('freshSite:' + freshSiteId) : ('freshObj:' + freshObjId));
      }
    }
    if (!hasFreshObj) {
      let hasFreshScalar = false;
      let freshScalarVal = null;
      if (frame.argScalars && frame.argScalars.size > 0) {
        for (const s of frame.argScalars) {
          if (!ancestorScalars || !ancestorScalars.has(s)) { hasFreshScalar = true; freshScalarVal = s; break; }
        }
      }
      let hasFreshArgFn = false;
      let freshArgFnId = null;
      if (!hasFreshScalar && !hasFreshCapFn &&
          frame.argFnIds && frame.argFnIds.size > 0) {
        for (const id of frame.argFnIds) {
          if (!ancestorArgFnIds || !ancestorArgFnIds.has(id)) { hasFreshArgFn = true; freshArgFnId = id; break; }
        }
      }
      if (!hasFreshScalar && !hasFreshCapFn && !hasFreshArgFn && !hasFreshIntrinsic && !hasScalarToArrayNorm && !hasFreshCapScalar) return true;
      if (outFlags && outFlags.recordReason) {
        outFlags.nonCutoffReason = hasFreshIntrinsic ? ('freshIntrinsic:' + freshIntrinsicId)
          : hasFreshScalar ? ('freshScalar:' + freshScalarVal)
          : hasFreshCapFn ? ('freshCapFn:' + freshCapFnId)
          : hasFreshArgFn ? ('freshArgFn:' + freshArgFnId)
          : hasScalarToArrayNorm ? 'scalarToArrayNorm'
          : 'freshCapScalar';
      }
    }
  } else if (seenSameFn && outFlags && outFlags.recordReason) {
    outFlags.nonCutoffReason = hasFreshIntrinsic ? ('freshIntrinsic:' + freshIntrinsicId)
      : hasFreshCapScalar ? 'freshCapScalar'
      : hasScalarToArrayNorm ? 'scalarToArrayNorm'
      : hasFreshCapFn ? ('freshCapFn:' + freshCapFnId)
      : 'distinctConcreteArgs';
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

// Narrow an existing register's abstract value on a branch guard (e.g.
// `e != "__proto__"`, `typeof x === "object"`). Because branch refinement adds
// a predicate about the *same* runtime value rather than reassigning the
// register, `state.dynIdx` entries referencing `register` remain sound.
function refineReg(state, register, value) {
  if (!register) return state;
  if (!state._frozen) {
    state.regs.own.set(register, value);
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
    dynIdx: state.dynIdx || null,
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
  const thresholdsByReg = (isWidening && opts && opts.thresholdsByReg) ? opts.thresholdsByReg : null;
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
            const ts = thresholdsByReg ? thresholdsByReg.get(name) : null;
            const joined = isWidening ? widen(va, vb, db, null, ts) : combine(va, vb, db);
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
            const ts = thresholdsByReg ? thresholdsByReg.get(name) : null;
            const joined = isWidening ? widen(va, vb, db, null, ts) : combine(va, vb, db);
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
        const ts = thresholdsByReg ? thresholdsByReg.get(name) : null;
        const joined = isWidening ? widen(va, vb, db, null, ts) : combine(va, vb, db);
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

function joinStates(a, b, db, liveRegs) {
  if (liveRegs) return joinStatesCore(a, b, join, { typeDB: db || null, liveRegs });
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

function pathsCollapseCleanly(a, b) {
  if (!a || !b || a.incompatible || b.incompatible) return false;
  const astA = SMT.astOf(a);
  const astB = SMT.astOf(b);
  if (!astA || !astB) return false;
  // Fast O(1) direct complement check before splitting conjuncts.
  if ((astA.op === 'not' && astA.args && astA.args.length === 1 && SMT.astEquals(astA.args[0], astB)) ||
      (astB.op === 'not' && astB.args && astB.args.length === 1 && SMT.astEquals(astB.args[0], astA))) {
    return true;
  }
  const ca = collectTopConjunctsAst(astA);
  const cb = collectTopConjunctsAst(astB);
  if (ca.length !== cb.length) return false;
  const cbMap = buildAstHashBucket(cb);
  const seenCommon = new Map();
  let remA = null;
  for (let i = 0; i < ca.length; i++) {
    const ci = ca[i];
    if (astBucketHas(cbMap, ci) && !astBucketHas(seenCommon, ci)) {
      const h = SMT.astHash(ci);
      let bk = seenCommon.get(h);
      if (!bk) { bk = []; seenCommon.set(h, bk); }
      bk.push(ci);
    } else {
      if (remA !== null) return false;
      remA = ci;
    }
  }
  if (remA === null) return false;
  let remB = null;
  for (let i = 0; i < cb.length; i++) {
    const ci = cb[i];
    if (!astBucketHas(seenCommon, ci)) {
      if (remB !== null) return false;
      remB = ci;
    }
  }
  if (remB === null) return false;
  return !!((remA.op === 'not' && remA.args && remA.args.length === 1 && SMT.astEquals(remA.args[0], remB)) ||
    (remB.op === 'not' && remB.args && remB.args.length === 1 && SMT.astEquals(remB.args[0], remA)));
}

// Classify a value as strictly callable ('fn'), strictly non-callable object ('obj'),
// or mixed/primitive/unknown ('') per ECMA-262 §13.5.3 `typeof` and §20.2.3
// (`typeof Function.prototype === 'function'`).
function valueCallabilityTag(v, db) {
  if (!v || v.kind === V.BOTTOM) return '';
  const vs = disjunctVariants(v);
  let tag = null;
  for (let i = 0; i < vs.length; i++) {
    const u = vs[i];
    if (!u || u.kind === V.BOTTOM) continue;
    let ut = null;
    if (u.kind === V.CLOSURE || u.kind === V.BOUND_METHOD || u.boundCall) {
      ut = 'fn';
    } else if (u.kind === V.OBJECT) {
      ut = ((u.typeName && u.typeName.startsWith('class:')) || u.objId === 'builtin:Function.prototype') ? 'fn' : 'obj';
    } else if (u.kind === V.KEY_LIST) {
      ut = 'obj';
    } else if (u.kind === V.OPAQUE) {
      if (u.typeName) {
        const tns = allTypeNames(u);
        for (const tn of tns) {
          let ct = null;
          if (tn === 'Function') ct = 'fn';
          else if (tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'Symbol' || tn === 'BigInt') return '';
          else if (db && db.types && Object.prototype.hasOwnProperty.call(db.types, tn)) {
            const td = db.types[tn];
            ct = (td && (td.call || td.construct)) ? 'fn' : 'obj';
          } else if (tn.startsWith('Global') && tn.endsWith('Ctor')) {
            ct = 'fn';
          } else {
            ct = 'obj';
          }
          if (ut === null) ut = ct;
          else if (ut !== ct) return '';
        }
      } else if (u.objectOrNull) {
        ut = 'obj';
      } else {
        return '';
      }
    } else {
      return '';
    }
    if (!ut) return '';
    if (tag === null) tag = ut;
    else if (tag !== ut) return '';
  }
  return tag || '';
}

function hasCallabilityConflict(va, vb, db) {
  const ca = valueCallabilityTag(va, db);
  if (!ca) return false;
  const cb = valueCallabilityTag(vb, db);
  return !!cb && ca !== cb;
}

function plainDataObjectRefsMergeable(va, vb, heapA, heapB, ctrlProps, typeDB) {
  if (!heapA || !heapB) return false;
  let hasNonObj = false;
  const collectIds = (root, out) => {
    const stk = [root];
    while (stk.length > 0) {
      const cur = stk.pop();
      if (!cur || cur.kind === V.BOTTOM) continue;
      if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
        continue;
      }
      if (cur.kind === V.CONCRETE && cur.value === undefined) continue;
      if (cur.kind === V.OPAQUE || cur.kind === V.TOP) {
        if (cur.domCell || cur.boundCall || cur._promiseBox || valueCallabilityTag(cur, typeDB) === 'fn') return false;
        hasNonObj = true;
        continue;
      }
      if (cur.kind !== V.OBJECT || !cur.objId || typeof cur.objId !== 'string') return false;
      if (cur.typeName && cur.typeName.startsWith('class:')) return false;
      if (cur.objId.startsWith('builtin:') || cur.objId.startsWith('dom:')) return false;
      out.add(cur.objId);
    }
    return out.size > 0;
  };
  const idsA = new Set();
  const idsB = new Set();
  if (!collectIds(va, idsA) || !collectIds(vb, idsB)) return false;
  const allCells = [];
  const checkSet = (ids, heap) => {
    for (const id of ids) {
      const c = overlayGetRaw(heap, id);
      if (!c || (c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array')) return false;
      if (c.getters || c.setters || cellMeta(c, 'hasAccessor')) return false;
      if (c.protoUnknown || cellMeta(c, 'protoOpaque')) return false;
      allCells.push(c);
    }
    return true;
  };
  if (!checkSet(idsA, heapA) || !checkSet(idsB, heapB)) return false;
  if (ctrlProps && ctrlProps.size > 0 && allCells.length > 0) {
    if (hasNonObj) {
      for (const cp of ctrlProps) {
        for (let i = 0; i < allCells.length; i++) {
          if (allCells[i].fields && Object.prototype.hasOwnProperty.call(allCells[i].fields, cp)) {
            return false;
          }
        }
      }
    } else if (allCells.length > 1) {
      const ref0 = allCells[0];
      for (const cp of ctrlProps) {
        const v0 = (ref0.fields && Object.prototype.hasOwnProperty.call(ref0.fields, cp)) ? ref0.fields[cp] : null;
        for (let i = 1; i < allCells.length; i++) {
          const ci = allCells[i];
          const vi = (ci.fields && Object.prototype.hasOwnProperty.call(ci.fields, cp)) ? ci.fields[cp] : null;
          if (v0 === vi) continue;
          if (!v0 || !vi || !valueEquivalentForMerge(v0, vi)) return false;
        }
      }
    }
  }
  return true;
}

function summarizeMergeVal(v) {
  if (!v) return 'null';
  if (v.kind === V.BOTTOM) return 'bot';
  if (v.kind === V.TOP) return 'top';
  if (v.kind === V.CONCRETE) {
    if (typeof v.value === 'string') return 'c:' + JSON.stringify(v.value.length > 24 ? v.value.slice(0, 24) + '...' : v.value);
    if (v.value === undefined) return 'c:undefined';
    if (v.value === null) return 'c:null';
    return 'c:' + String(v.value);
  }
  if (v.kind === V.INTERVAL) return 'Int[' + v.lo + ',' + v.hi + ']';
  if (v.kind === V.STR_PATTERN) return 'Pat(' + (v.prefix || '') + '*' + (v.suffix || '') + ')';
  if (v.kind === V.ONE_OF) {
    const n = Array.isArray(v.values) ? v.values.length : 0;
    const head = n > 0 ? v.values.slice(0, 4).map(x => typeof x === 'string' ? JSON.stringify(x) : String(x)).join(',') : '';
    return 'OneOf(' + n + ')[' + head + (n > 4 ? ',...' : '') + ']';
  }
  if (v.kind === V.OBJECT) return 'Obj(' + (v.objId || v.typeName || '?') + ')';
  if (v.kind === V.CLOSURE) return 'Clos(' + (v.fnId || '?') + ')';
  if (v.kind === V.BOUND_METHOD) return 'BM(' + (v.ownerType || '?') + '.' + (v.methodName || '?') + ')';
  if (v.kind === V.KEY_LIST) return 'KL(' + (v.objId || '?') + ')';
  if (v.kind === V.OPAQUE) {
    const flags = (v.jsonDecoded ? ':JD' : (v.jsonOrProto ? ':JP' : '')) +
      (v.objectOrNull ? ':ON' : '') + (v.notArray ? ':NA' : '') +
      (v.labels && v.labels.size > 0 ? ':T' : '');
    return 'O:' + (v.typeName || '?') + flags;
  }
  if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
    const head = v.variants.slice(0, 5).map(summarizeMergeVal).join('|');
    return 'Disj(' + v.variants.length + ')[' + head + (v.variants.length > 5 ? '|...' : '') + ']';
  }
  return String(v.kind || '?');
}

function tryMergeVariantStates(existing, incoming, liveRegs, keepDeadRegs, noMergeRegs, ctrlRegs, ctrlProps, singleUseReadRegs, entryHeap, ctrlLengthRegs, diagOut, typeDB) {
  const reject = (reason, key, va, vb) => {
    if (diagOut) {
      diagOut.reason = reason;
      diagOut.key = key || null;
      diagOut.samplePair = (va !== undefined || vb !== undefined)
        ? [summarizeMergeVal(va), summarizeMergeVal(vb)]
        : null;
    }
    return null;
  };
  const rejectBool = (reason, key, va, vb) => {
    if (diagOut) {
      diagOut.reason = reason;
      diagOut.key = key || null;
      diagOut.samplePair = (va !== undefined || vb !== undefined)
        ? [summarizeMergeVal(va), summarizeMergeVal(vb)]
        : null;
    }
    return false;
  };
  let diffReg = null;
  let diffField = null;
  let extraDiffRegs = null;
  let extraDiffFields = null;
  let totalDiffs = 0;
  let freshIncomingHeapKeys = null;
  let deadHeapMerges = null;
  let diffPending = false;
  let diffMetaScalar = false;
  let diffThrowsMay = false;
  const pcA = normPathKeyForMerge(existing.path);
  const pcB = normPathKeyForMerge(incoming.path);
  const samePath = (pcA === pcB);
  let _compChecked = false;
  let _compResult = false;
  const isCompPaths = () => {
    if (samePath) return false;
    if (!_compChecked) {
      _compChecked = true;
      _compResult = !!(ctrlRegs && pathsCollapseCleanly(existing.path, incoming.path));
    }
    return _compResult;
  };
  const canMultiMerge = () => !!(ctrlRegs && (samePath || isCompPaths()));
  const specialKeyBits = (v) => {
    if (!v || v.kind === V.BOTTOM) return 0;
    let bits = 0;
    const stk = [v];
    while (stk.length > 0) {
      const cur = stk.pop();
      if (!cur || cur.kind === V.BOTTOM) continue;
      if (cur.kind === V.CONCRETE && typeof cur.value === 'string') {
        if (cur.value === '__proto__') bits |= 1;
        else if (cur.value === 'constructor') bits |= 2;
        else if (cur.value === 'prototype') bits |= 4;
      } else if (cur.kind === V.ONE_OF && Array.isArray(cur.values)) {
        for (let i = 0; i < cur.values.length; i++) {
          const x = cur.values[i];
          if (x === '__proto__') bits |= 1;
          else if (x === 'constructor') bits |= 2;
          else if (x === 'prototype') bits |= 4;
        }
      } else if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
      }
    }
    return bits;
  };
  const hasSpecialProtoKeyConflict = (va, vb) => {
    const ba = specialKeyBits(va);
    const bb = specialKeyBits(vb);
    return (ba !== 0 || bb !== 0) && ba !== bb;
  };
  const canJoinNonRelational = (va, vb) =>
    !hasFormulaRec(va) && !hasFormulaRec(vb) &&
    !(hasObjectRefRec(va) && hasObjectRefRec(vb)) &&
    !(hasClosureRec(va) && hasClosureRec(vb)) &&
    !hasCallabilityConflict(va, vb, typeDB) &&
    !hasSpecialProtoKeyConflict(va, vb) &&
    labelsEqual(va, vb) &&
    sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor);
  const hasPathConstrainedFormula = (v, pa, pb) => {
    if (!v) return false;
    const sa = pa && pa.sorts ? pa.sorts : null;
    const sb = pb && pb.sorts ? pb.sorts : null;
    if (!sa && !sb) return false;
    const stack = [v];
    while (stack.length > 0) {
      const cur = stack.pop();
      if (!cur) continue;
      if (cur.formula && cur.formula.sorts) {
        for (const sn in cur.formula.sorts) {
          if ((sa && Object.prototype.hasOwnProperty.call(sa, sn)) ||
              (sb && Object.prototype.hasOwnProperty.call(sb, sn))) {
            return true;
          }
        }
      }
      if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stack.push(cur.variants[i]);
      }
    }
    return false;
  };
  const canJoinFieldNonRelational = (va, vb, isPlainObj) => {
    if (canJoinNonRelational(va, vb)) return true;
    if (!samePath || !isPlainObj) return false;
    if (hasObjectRefRec(va) && hasObjectRefRec(vb)) return false;
    if (hasClosureRec(va) && hasClosureRec(vb)) return false;
    if (hasCallabilityConflict(va, vb, typeDB)) return false;
    if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) return false;
    return !hasPathConstrainedFormula(va, existing.path, incoming.path) &&
      !hasPathConstrainedFormula(vb, existing.path, incoming.path);
  };
  const hasConcretePrimVal = (v, ignoreUndef) => {
    if (!v || v.kind === V.BOTTOM) return false;
    if (v.kind === V.CONCRETE) return !(ignoreUndef && v.value === undefined);
    if (v.kind === V.ONE_OF) {
      if (!ignoreUndef) return true;
      return Array.isArray(v.values) && v.values.some(x => x !== undefined);
    }
    if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) {
        if (hasConcretePrimVal(v.variants[i], ignoreUndef)) return true;
      }
    }
    return false;
  };
  const homogeneousPlainObjMergeable = (regKey, va, vb, allowCtrlReg) => {
    if (!samePath) return false;
    if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) return false;
    // Fast exact case: if `va` and `vb` carry the exact same set of OBJECT
    // refs (same objId, labels, sanitizedFor, implicitProtoKey) and only differ
    // in non-closure/non-DOM/non-callable opaque or undefined siblings, joining
    // them introduces zero new heap aliasing.
    const extractObjSigSet = (root) => {
      const sigs = new Set();
      const stk = [root];
      while (stk.length > 0) {
        const cur = stk.pop();
        if (!cur || cur.kind === V.BOTTOM) continue;
        if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
          for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
          continue;
        }
        if (cur.kind === V.CONCRETE && cur.value === undefined) continue;
        if (cur.kind === V.OPAQUE) {
          if (cur.domCell || cur.boundCall || cur._promiseBox || valueCallabilityTag(cur, typeDB) === 'fn') return null;
          continue;
        }
        if (cur.kind !== V.OBJECT || !cur.objId || typeof cur.objId !== 'string') return null;
        const lbl = cur.labels && cur.labels.size > 0 ? Array.from(cur.labels).sort().join(',') : '';
        const san = cur.sanitizedFor && cur.sanitizedFor.size > 0 ? Array.from(cur.sanitizedFor).sort().join(',') : '';
        const ipk = cur.implicitProtoKey || '';
        const vid = cur.valId || '';
        sigs.add(cur.objId + '|' + lbl + '|' + san + '|' + ipk + '|' + vid);
      }
      return sigs.size > 0 ? sigs : null;
    };
    if (allowCtrlReg || !(ctrlRegs && ctrlRegs.has(regKey))) {
      const sigA = extractObjSigSet(va);
      const sigB = sigA ? extractObjSigSet(vb) : null;
      if (sigA && sigB && sigA.size === sigB.size) {
        let sameSigs = true;
        for (const s of sigA) {
          if (!sigB.has(s)) { sameSigs = false; break; }
        }
        if (sameSigs) return true;
      }
    }
    if (ctrlRegs && ctrlRegs.has(regKey)) return false;
    const collect = (root, heap, outCells) => {
      const stk = [root];
      let sawObj = false;
      while (stk.length > 0) {
        const cur = stk.pop();
        if (!cur || cur.kind === V.BOTTOM) continue;
        if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
          for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
          continue;
        }
        if (cur.kind === V.CONCRETE && cur.value === undefined) continue;
        if (cur.kind === V.OPAQUE) {
          if (cur.domCell || cur.boundCall || cur._promiseBox || valueCallabilityTag(cur, typeDB) === 'fn') return false;
          continue;
        }
        if (cur.kind !== V.OBJECT || !cur.objId || typeof cur.objId !== 'string') return false;
        if (cur.typeName && cur.typeName.startsWith('class:')) return false;
        // Standard Object/Array prototypes are non-callable ordinary objects;
        // Function.prototype is a built-in function object (ECMA-262 §20.2.3)
        // with `typeof === 'function'` and `.constructor === Function`.
        const isStdProto = cur.objId === 'builtin:Object.prototype' ||
          cur.objId === 'builtin:Array.prototype';
        if (!isStdProto && (cur.objId.startsWith('builtin:') || cur.objId.startsWith('dom:') || cur.objId.startsWith('env:'))) {
          return false;
        }
        let c = overlayGetRaw(heap, cur.objId);
        if (!c) {
          if (!isStdProto) return false;
          c = { kind: 'Object', fields: null, meta: null, _isStdProto: true };
        } else {
          if (c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array') return false;
          if (c.getters || c.setters || cellMeta(c, 'hasAccessor') || c.protoUnknown || cellMeta(c, 'protoOpaque')) return false;
          const ps = cellProtos(c);
          for (let pi = 0; pi < ps.length; pi++) {
            if (ps[pi] !== null && ps[pi] !== 'builtin:Object.prototype' &&
                ps[pi] !== 'builtin:Array.prototype') {
              return false;
            }
          }
          if (isStdProto) c = Object.assign({ _isStdProto: true }, c);
        }
        outCells.push(c);
        sawObj = true;
      }
      return sawObj;
    };
    const cellsA = [];
    const cellsB = [];
    if (!collect(va, existing.heap, cellsA) || !collect(vb, incoming.heap, cellsB)) return false;
    const allCells = cellsA.concat(cellsB);
    // Require identical joined taint-label sets across user cells (never merge a
    // clean user object/array with a tainted one, nor cells with differing non-empty
    // computedWrite/any taint). Standard Object/Array prototypes are inherited by
    // every plain object/array so their labels already reach every sibling cell.
    const cellLabelSig = (c) => {
      const ls = new Set();
      const addV = (v) => {
        if (v && v.labels) for (const l of v.labels) ls.add(l);
      };
      if (c.fields) {
        for (const k in c.fields) addV(c.fields[k]);
      }
      if (c.meta) {
        addV(c.meta.any);
        addV(c.meta.computedWrite);
        addV(c.meta.opaqueSource);
      }
      return ls.size === 0 ? '' : Array.from(ls).sort().join(',');
    };
    let refLblSig = null;
    for (let i = 0; i < allCells.length; i++) {
      if (allCells[i]._isStdProto) continue;
      const sig = cellLabelSig(allCells[i]);
      if (refLblSig === null) refLblSig = sig;
      else if (sig !== refLblSig) return false;
    }
    const allWidenedArrays = allCells.length > 0 &&
      allCells.every(c => c.kind === 'Array') &&
      allCells.some(c => cellMeta(c, 'widened') || cellMeta(c, 'any'));
    // Reject if any pair of cells has disagreeing concrete primitive fields
    // (e.g. `{ safe: true }` vs `{ safe: false }`) or differing ctrlProps.
    const fieldVals = Object.create(null);
    for (let i = 0; i < allCells.length; i++) {
      const f = allCells[i].fields;
      if (!f) continue;
      const isArr = allCells[i].kind === 'Array';
      for (const k in f) {
        if (isArr && k === 'length') continue;
        const fv = f[k];
        if (!fv || fv.kind === V.BOTTOM) continue;
        const isArrIdx = isArr && /^\d+$/.test(k);
        if (allWidenedArrays && isArrIdx && !(ctrlProps && ctrlProps.has(k))) continue;
        if (hasConcretePrimVal(fv, isArrIdx) || (ctrlProps && ctrlProps.has(k))) {
          if (Object.prototype.hasOwnProperty.call(fieldVals, k)) {
            if (!valueEquivalentForMerge(fieldVals[k], fv)) return false;
          } else {
            fieldVals[k] = fv;
          }
        }
      }
    }
    // Also require any field recorded in fieldVals to exist consistently across
    // all cells (so `{ safe: true }` doesn't merge with `{}`).
    for (const k in fieldVals) {
      for (let i = 0; i < allCells.length; i++) {
        const f = allCells[i].fields;
        if (!f || !Object.prototype.hasOwnProperty.call(f, k) ||
            !valueEquivalentForMerge(fieldVals[k], f[k])) {
          return false;
        }
      }
    }
    return true;
  };
  const sameTopFormula = (a, b) => !!(
    a && b && a.formula && b.formula &&
    a.formula.expr === b.formula.expr &&
    !!a.formula.witnessOnly === !!b.formula.witnessOnly
  );
  const canJoinRegInMultiMerge = (regKey, va, vb) => {
    if (canJoinNonRelational(va, vb)) return true;
    if (!samePath || (ctrlRegs && ctrlRegs.has(regKey))) return false;
    if (hasClosureRec(va) && hasClosureRec(vb)) return false;
    if (hasCallabilityConflict(va, vb, typeDB)) return false;
    if (hasSpecialProtoKeyConflict(va, vb)) return false;
    if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) return false;
    if (hasFormulaRec(va) || hasFormulaRec(vb)) {
      if (va.kind === V.CONCRETE || vb.kind === V.CONCRETE ||
          va.kind === V.ONE_OF || vb.kind === V.ONE_OF) return false;
      if (!sameTopFormula(va, vb) &&
          (hasPathConstrainedFormula(va, existing.path, incoming.path) ||
           hasPathConstrainedFormula(vb, existing.path, incoming.path))) return false;
      const joinedF = join(va, vb);
      if (!valuePreservesSymFormula(va, joinedF) || !valuePreservesSymFormula(vb, joinedF)) return false;
    }
    if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
      return homogeneousPlainObjMergeable(regKey, va, vb);
    }
    return true;
  };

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
          if (va !== vb && !valueEquivalentForMerge(va, vb)) return reject('noMergeReg', k, va, vb);
        }
      }
      const checkLiveRegDiff = (k, va, vb) => {
        if (va === vb) return true;
        if (!valueEquivalentForMerge(va, vb)) {
          if (noMergeRegs && noMergeRegs.has(k)) return rejectBool('noMergeReg', k, va, vb);
          totalDiffs++;
          if (totalDiffs === 1) {
            diffReg = { key: k, va, vb };
          } else {
            if (totalDiffs === 2 && diffReg) {
              if ((noMergeRegs && noMergeRegs.has(diffReg.key)) ||
                  !ctrlRegs || ctrlRegs.has(diffReg.key) ||
                  !canJoinRegInMultiMerge(diffReg.key, diffReg.va, diffReg.vb)) {
                return rejectBool('multiRegDiff', diffReg.key + ',' + k, diffReg.va, diffReg.vb);
              }
            }
            if (!ctrlRegs || ctrlRegs.has(k) || !canJoinRegInMultiMerge(k, va, vb)) {
              return rejectBool('multiRegDiff', k, va, vb);
            }
            if (!canMultiMerge()) return rejectBool('multiRegPath', k, va, vb);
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
  const canJoinPendingThrows = (va, vb) => {
    if (canJoinNonRelational(va, vb)) return true;
    return !!(samePath &&
      !hasFormulaRec(va) && !hasFormulaRec(vb) &&
      !(hasClosureRec(va) && hasClosureRec(vb)) &&
      labelsEqual(va, vb) &&
      sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor) &&
      (leq(va, vb) || leq(vb, va)));
  };
  const recordMetaDiff = (isPending, va, vb) => {
    totalDiffs++;
    if (totalDiffs === 1) {
      if (!samePath && !isCompPaths()) return false;
      if (isPending) {
        if (hasFormulaRec(va) || hasFormulaRec(vb)) return false;
        if (hasClosureRec(va) && hasClosureRec(vb)) return false;
        if (!samePath && !canJoinNonRelational(va, vb)) return false;
        diffPending = true;
      } else {
        diffMetaScalar = true;
      }
      return true;
    }
    if (totalDiffs === 2 && diffReg) {
      if ((noMergeRegs && noMergeRegs.has(diffReg.key)) ||
          !ctrlRegs || ctrlRegs.has(diffReg.key) ||
          !canJoinRegInMultiMerge(diffReg.key, diffReg.va, diffReg.vb)) {
        return false;
      }
    }
    if (isPending) {
      if (!canJoinPendingThrows(va, vb)) return false;
      if (!canMultiMerge()) return false;
      diffPending = true;
    } else {
      if (!canMultiMerge()) return false;
      diffMetaScalar = true;
    }
    return true;
  };
  if (exThrows !== inThrows) {
    const pa = exThrows.pending || bottom();
    const pb = inThrows.pending || bottom();
    if (pa !== pb && !valueEquivalentForMerge(pa, pb)) {
      if (!recordMetaDiff(true, pa, pb)) return reject('throwsPending', diffReg ? diffReg.key : null, pa, pb);
    }
    if (exThrows.definite !== inThrows.definite) {
      if (!samePath) return reject('throwsDefinitePath', null);
      if (!recordMetaDiff(false, null, null)) return reject('throwsDefinite', diffReg ? diffReg.key : null);
    }
    if (exThrows.may !== inThrows.may) {
      diffThrowsMay = true;
    }
  }
  if (!epochEquals(existing.mutationEpoch, incoming.mutationEpoch)) {
    if (!recordMetaDiff(false, null, null)) return reject('mutationEpoch', diffReg ? diffReg.key : null);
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
    if (noMergeRegs && noMergeRegs.has(diffReg.key)) return reject('noMergeReg', diffReg.key, diffReg.va, diffReg.vb);
    if (!samePath) {
      if (!ctrlRegs || ctrlRegs.has(diffReg.key) || !canJoinNonRelational(diffReg.va, diffReg.vb) || !isCompPaths()) {
        return reject('regPathMismatch', diffReg.key, diffReg.va, diffReg.vb);
      }
    }
    if (hasFormulaRec(diffReg.va) || hasFormulaRec(diffReg.vb)) {
      const regUnconstrained = !!(samePath &&
        labelsEqual(diffReg.va, diffReg.vb) &&
        sanitizedForEqual(diffReg.va && diffReg.va.sanitizedFor, diffReg.vb && diffReg.vb.sanitizedFor) &&
        diffReg.va.kind !== V.CONCRETE && diffReg.vb.kind !== V.CONCRETE &&
        diffReg.va.kind !== V.ONE_OF && diffReg.vb.kind !== V.ONE_OF &&
        !hasPathConstrainedFormula(diffReg.va, existing.path, incoming.path) &&
        !hasPathConstrainedFormula(diffReg.vb, existing.path, incoming.path));
      if (!regUnconstrained && !sameExactFormula(diffReg.va, diffReg.vb)) return reject('regFormula', diffReg.key, diffReg.va, diffReg.vb);
      const joinedF = join(diffReg.va, diffReg.vb);
      if (!valuePreservesSymFormula(diffReg.va, joinedF) || !valuePreservesSymFormula(diffReg.vb, joinedF)) {
        return reject('regFormula', diffReg.key, diffReg.va, diffReg.vb);
      }
    }
    const allowSingleReadObj = !!(samePath && singleUseReadRegs && singleUseReadRegs.has(diffReg.key));
    if (!allowSingleReadObj && hasObjectRefRec(diffReg.va) && hasObjectRefRec(diffReg.vb) &&
        !homogeneousPlainObjMergeable(diffReg.key, diffReg.va, diffReg.vb, true)) {
      return reject('regObjectRef', diffReg.key, diffReg.va, diffReg.vb);
    }
    if (!allowSingleReadObj && hasCallabilityConflict(diffReg.va, diffReg.vb, typeDB)) {
      return reject('regCallability', diffReg.key, diffReg.va, diffReg.vb);
    }
    if (hasSpecialProtoKeyConflict(diffReg.va, diffReg.vb)) {
      return reject('regSpecialProtoKey', diffReg.key, diffReg.va, diffReg.vb);
    }
    if (hasClosureRec(diffReg.va) && hasClosureRec(diffReg.vb)) return reject('regClosure', diffReg.key, diffReg.va, diffReg.vb);
  }

  const recordFieldDiff = (entry) => {
    totalDiffs++;
    if (totalDiffs === 1) {
      diffField = entry;
      return true;
    }
    if (totalDiffs === 2) {
      if (diffReg) {
        if ((noMergeRegs && noMergeRegs.has(diffReg.key)) ||
            !ctrlRegs || ctrlRegs.has(diffReg.key) ||
            !canJoinRegInMultiMerge(diffReg.key, diffReg.va, diffReg.vb)) {
          return false;
        }
      } else if (diffPending) {
        const pa = exThrows.pending || bottom();
        const pb = inThrows.pending || bottom();
        if (!canJoinPendingThrows(pa, pb)) return false;
      } else if (diffField && diffField.isWholeCell) {
        const pairAnyPath = !!(diffField.allowAnyPath && entry.isWholeCell && entry.allowAnyPath && !diffReg && !diffPending && !diffMetaScalar);
        if (!diffField.labelsOk || !diffField.noCtrlDiff ||
            (!samePath && !pairAnyPath && !(diffField.allowCompPath && isCompPaths()))) {
          return false;
        }
      } else if (diffField) {
        if ((!samePath && !(diffField.isPlainDataObj && isCompPaths())) ||
            (ctrlProps && ctrlProps.has(diffField.field)) ||
            !canJoinFieldNonRelational(diffField.va, diffField.vb, diffField.isPlainDataObj)) {
          return false;
        }
      }
    }
    const allAnyPathWholeCells = !!(entry.isWholeCell && entry.allowAnyPath &&
      !diffReg && !diffPending && !diffMetaScalar &&
      (!diffField || (diffField.isWholeCell && diffField.allowAnyPath)) &&
      (!extraDiffFields || extraDiffFields.every(ef => ef.isWholeCell && ef.allowAnyPath)));
    if (entry.isWholeCell) {
      if (!entry.labelsOk || !entry.noCtrlDiff ||
          (!samePath && !allAnyPathWholeCells && !(entry.allowCompPath && isCompPaths()))) {
        return false;
      }
    } else {
      if ((!samePath && !(entry.isPlainDataObj && isCompPaths())) ||
          (ctrlProps && ctrlProps.has(entry.field)) ||
          !canJoinFieldNonRelational(entry.va, entry.vb, entry.isPlainDataObj)) {
        return false;
      }
    }
    if (!allAnyPathWholeCells && !canMultiMerge()) return false;
    if (!extraDiffFields) extraDiffFields = [];
    extraDiffFields.push(entry);
    return true;
  };

  let _reachableHeapIds = undefined;
  const isDeadLocalHeapCell = (k, ca, cb) => {
    if (!entryHeap || keepDeadRegs === true) return false;
    if (isDomCellKey(k) || k.startsWith('builtin:') || k.startsWith('env:')) return false;
    if ((ca && ca.kind === 'ClosureCell') || (cb && cb.kind === 'ClosureCell')) return false;
    if (overlayGetRaw(entryHeap, k)) return false;
    if (_reachableHeapIds === undefined) {
      const reach = new Set();
      const queue = [];
      const addId = (id) => {
        if (typeof id === 'string' && !reach.has(id)) { reach.add(id); queue.push(id); }
      };
      const seenVals = new Set();
      const addVal = (root) => {
        if (!root || seenVals.has(root)) return;
        const stk = [root];
        while (stk.length > 0) {
          const cur = stk.pop();
          if (!cur || cur.kind === V.BOTTOM || seenVals.has(cur)) continue;
          seenVals.add(cur);
          if (cur.kind === V.OBJECT && cur.objId) addId(cur.objId);
          else if (cur.kind === V.CLOSURE) {
            if (cur.fnCell) addId(cur.fnCell);
            if (Array.isArray(cur.captures)) {
              for (let i = 0; i < cur.captures.length; i++) {
                const cap = cur.captures[i];
                if (cap) {
                  if (cap.envCellId) addId(cap.envCellId);
                  if (cap.envCellIds) {
                    for (const eid of cap.envCellIds) addId(eid);
                  }
                  if (cap.value && !seenVals.has(cap.value)) stk.push(cap.value);
                }
              }
            }
          } else if (cur.kind === V.OPAQUE && cur.domCell) addId(cur.domCell);
          else if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
            for (let i = 0; i < cur.variants.length; i++) {
              const vv = cur.variants[i];
              if (vv && !seenVals.has(vv)) stk.push(vv);
            }
          }
          if (cur.boundCall) {
            if (cur.boundCall.target) stk.push(cur.boundCall.target);
            if (cur.boundCall.thisArg) stk.push(cur.boundCall.thisArg);
            const bArgs = cur.boundCall.boundArgs || cur.boundCall.args;
            if (Array.isArray(bArgs)) {
              for (let i = 0; i < bArgs.length; i++) stk.push(bArgs[i]);
            }
          }
          if (cur.resolutionValue) stk.push(cur.resolutionValue);
          if (cur.rejectionValue) stk.push(cur.rejectionValue);
        }
      };
      if (liveRegs) {
        const ta = overlayToTrie(existing.regs);
        const tb = overlayToTrie(incoming.regs);
        for (const r of liveRegs) {
          addVal(trieGet(ta, r));
          addVal(trieGet(tb, r));
        }
      }
      if (keepDeadRegs instanceof Set) {
        const ta = overlayToTrie(existing.regs);
        const tb = overlayToTrie(incoming.regs);
        for (const r of keepDeadRegs) {
          addVal(trieGet(ta, r));
          addVal(trieGet(tb, r));
        }
      }
      if (exThrows.pending) addVal(exThrows.pending);
      if (inThrows.pending) addVal(inThrows.pending);
      const addDynRoots = (dm) => {
        if (!dm) return;
        for (const dk in dm) {
          const entry = dm[dk];
          if (entry) { addVal(entry.val); addVal(entry.obj); addVal(entry.key); }
        }
      };
      addDynRoots(existing.dynIdx);
      addDynRoots(incoming.dynIdx);
      const enTrie = overlayToTrie(entryHeap);
      const exTrie = overlayToTrie(existing.heap);
      const inTrie = overlayToTrie(incoming.heap);
      const addModifiedRoot = (hk, hc, enC) => {
        if (!hc || typeof hk !== 'string') return;
        if (enC !== undefined || isDomCellKey(hk) || hk.startsWith('builtin:') || hk.startsWith('env:') || hc.kind === 'ClosureCell') {
          addId(hk);
        }
      };
      if (exTrie !== enTrie) {
        trieForEachDiff(enTrie, exTrie, (hk, enC, exC) => {
          addModifiedRoot(hk, exC, enC);
          return true;
        });
      }
      if (inTrie !== enTrie) {
        trieForEachDiff(enTrie, inTrie, (hk, enC, inC) => {
          addModifiedRoot(hk, inC, enC);
          return true;
        });
      }
      const scanCell = (c) => {
        if (!c) return;
        const ps = cellProtos(c);
        for (let i = 0; i < ps.length; i++) if (typeof ps[i] === 'string') addId(ps[i]);
        for (let mi = 0; mi < CELL_VALUE_MAPS.length; mi++) {
          const m = c[CELL_VALUE_MAPS[mi]];
          if (!m) continue;
          for (const fk in m) addVal(m[fk]);
        }
      };
      for (let qi = 0; qi < queue.length; qi++) {
        const id = queue[qi];
        const enC = trieGet(enTrie, id);
        const exC = trieGet(exTrie, id);
        const inC = trieGet(inTrie, id);
        // Any cell identical to its frozen entryHeap snapshot cannot reference
        // a fresh post-entry cell `k` (all its references existed at entry; any
        // subsequently mutated pre-entry target is already seeded above).
        if (exC === enC && inC === enC) continue;
        if (exC !== enC) scanCell(exC);
        if (inC !== enC && inC !== exC) scanCell(inC);
      }
      _reachableHeapIds = reach;
    }
    return !_reachableHeapIds.has(k);
  };

  let _ctrlLengthObjIds = undefined;
  const isLengthCtrlArray = (k) => {
    if (!ctrlProps || !ctrlProps.has('length')) return false;
    if (!ctrlLengthRegs) return true;
    if (entryHeap && overlayGetRaw(entryHeap, k)) return true;
    if (_ctrlLengthObjIds === undefined) {
      const ids = new Set();
      const seenLenVals = new Set();
      const collectIds = (root, h) => {
        if (!root || seenLenVals.has(root)) return;
        const stk = [root];
        while (stk.length > 0) {
          const cur = stk.pop();
          if (!cur || cur.kind === V.BOTTOM || seenLenVals.has(cur)) continue;
          seenLenVals.add(cur);
          if (cur.kind === V.OBJECT && cur.objId) {
            if (!ids.has(cur.objId)) {
              ids.add(cur.objId);
              const cc = h && overlayGetRaw(h, cur.objId);
              if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v) stk.push(cc.fields.v);
            }
          } else if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
            for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
          }
        }
      };
      const ta = overlayToTrie(existing.regs);
      const tb = overlayToTrie(incoming.regs);
      for (const r of ctrlLengthRegs) {
        collectIds(trieGet(ta, r), existing.heap);
        collectIds(trieGet(tb, r), incoming.heap);
      }
      _ctrlLengthObjIds = ids;
    }
    return _ctrlLengthObjIds.has(k);
  };

  // Pure may-summary HeapCell.meta keys whose pointwise join does not drop
  // must-provenance (`splitSource`/`splitSep`/`sk:*`) or structural semantics
  // (`opaqueSource`, `urlParamsBacked`, `proxyTarget`, `hasAccessor`, etc.).
  const isMergeableMetaKey = (mk, isArr, isSummaryAcc) => (
    mk === 'computedWrite' || mk === 'computedWriteKey' ||
    mk === 'any' || mk === 'widened' || mk === 'hasDeletedProp' ||
    mk === 'lengthShrunk' || mk === 'hasHoles' ||
    (isArr && mk === 'writer') ||
    (isSummaryAcc && mk.startsWith('key:'))
  );

  // True iff a differing value carries a concrete/finite primitive that could
  // correlate with a path condition in a downstream equality check.
  const hasConcretePrimDiff = (v) => {
    if (!v || v.kind === V.BOTTOM) return false;
    if (v.kind === V.CONCRETE || v.kind === V.ONE_OF) return true;
    if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) {
        if (hasConcretePrimDiff(v.variants[i])) return true;
      }
    }
    return false;
  };

  // Inspect differing HeapCell.meta entries for Array or plain data Object cells.
  // Returns null if any structural/must meta entry or relational formula blocks
  // merging; otherwise returns `{ anyDiff, labelsOk, noConcreteDiff }`.
  const inspectMergeableMeta = (ma, mb, isArr, isBuiltinMeta, isSummaryAcc) => {
    if (ma === mb) return { anyDiff: false, labelsOk: true, noConcreteDiff: true };
    const a = ma || Object.create(null);
    const b = mb || Object.create(null);
    let anyDiff = false;
    let labelsOk = true;
    let noConcreteDiff = true;
    const seen = new Set();
    const checkKey = (mk, hasA, hasB) => {
      const va = hasA ? (a[mk] || bottom()) : bottom();
      const vb = hasB ? (b[mk] || bottom()) : bottom();
      if (hasA && hasB && va === vb) return true;
      if (!isMergeableMetaKey(mk, isArr, isSummaryAcc)) {
        if (hasA !== hasB) return false;
        return valueEquivalentForMerge(va, vb);
      }
      if (valueEquivalentForMerge(va, vb)) return true;
      const isKeyMeta = mk === 'computedWriteKey' || (isSummaryAcc && mk.startsWith('key:'));
      if (hasFormulaRec(va) || hasFormulaRec(vb)) {
        // `computedWriteKey` (and `dom:__untracked_writes__` `key:*`) records
        // a sound over-approximation of written keys for key-exclusion /
        // pattern matching. When one side is absent (`hasA !== hasB`),
        // `join(v, bottom) === v` is lossless; on builtin/global/summary meta
        // cells its formula is never used for value-sink correlation.
        const skipKeyFormulaReject = (isKeyMeta && (hasA !== hasB || isBuiltinMeta || isSummaryAcc)) ||
          (samePath && sameTopFormula(va, vb));
        if (!skipKeyFormulaReject) {
          if (!samePath || hasPathConstrainedFormula(va, existing.path, incoming.path) ||
              hasPathConstrainedFormula(vb, existing.path, incoming.path)) {
            return false;
          }
          noConcreteDiff = false;
        }
      }
      if (hasClosureRec(va) && hasClosureRec(vb)) return false;
      if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
        if (!(samePath && (leq(va, vb) || leq(vb, va))) &&
            !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps)) {
          return false;
        }
      }
      if (isKeyMeta) {
        const spA = va && va.strPattern;
        const spB = vb && vb.strPattern;
        if (hasA && hasB && (spA || spB) && !valueEquivalentForMerge(va, vb)) {
          labelsOk = false;
        }
      } else if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
        labelsOk = false;
      }
      if (mk !== 'widened' && mk !== 'hasDeletedProp' && mk !== 'lengthShrunk' &&
          mk !== 'hasHoles' && mk !== 'writer' && !isKeyMeta &&
          (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb))) {
        noConcreteDiff = false;
      }
      anyDiff = true;
      return true;
    };
    for (const mk in a) {
      seen.add(mk);
      if (!checkKey(mk, true, Object.prototype.hasOwnProperty.call(b, mk))) return null;
    }
    for (const mk in b) {
      if (seen.has(mk)) continue;
      if (!checkKey(mk, false, true)) return null;
    }
    return { anyDiff, labelsOk, noConcreteDiff };
  };

  if (existing.heap !== incoming.heap) {
    const ha = overlayToTrie(existing.heap);
    const hb = overlayToTrie(incoming.heap);
    if (ha !== hb) {
      const ok = trieForEachDiff(ha, hb, (k, ca, cb) => {
        if (ca === cb) return true;
        const isDom = isDomCellKey(k);
        const isSummaryAccumulator = (k === 'dom:__untracked_writes__');
        const isBuiltinOrGlobalMetaCell = !isSummaryAccumulator && (
          k.startsWith('builtin:') || k.startsWith('dom:global:') || k.startsWith('dom:bound:')
        );
        if (!isDom && !isBuiltinOrGlobalMetaCell && (!ca || !cb)) {
          if (!ca && cb) {
            if (!freshIncomingHeapKeys) freshIncomingHeapKeys = [];
            freshIncomingHeapKeys.push(k);
          }
          return true;
        }
        const failOrDead = () => {
          if (isDeadLocalHeapCell(k, ca, cb)) {
            if (!deadHeapMerges) deadHeapMerges = [];
            deadHeapMerges.push({ cellKey: k, ca, cb });
            return true;
          }
          return rejectBool('heapCell', k);
        };
        if ((isBuiltinOrGlobalMetaCell || isSummaryAccumulator) && (!ca || !cb)) {
          const present = ca || cb;
          const emptyCell = Object.freeze({
            kind: present.kind,
            typeName: present.typeName,
            proto: present.proto,
            protos: present.protos,
            nullProto: present.nullProto,
            protoUnknown: false,
            fields: Object.freeze(Object.create(null)),
            meta: Object.freeze(Object.create(null)),
          });
          if (!ca) ca = emptyCell;
          if (!cb) cb = emptyCell;
        }
        if ((isDom && !isSummaryAccumulator && !isBuiltinOrGlobalMetaCell) || !ca || !cb || ca.kind !== cb.kind || ca.typeName !== cb.typeName || !cellProtosEqual(ca, cb)) {
          return failOrDead();
        }
        const setsEq = (sa, sb) => {
          if (sa === sb) return true;
          if (!sa || !sb || sa.size !== sb.size) return false;
          for (const x of sa) if (!sb.has(x)) return false;
          return true;
        };
        if (!setsEq(ca.maybeAbsentEntries, cb.maybeAbsentEntries)) {
          return failOrDead();
        }
        // Check all non-fields, non-meta compartments strictly (`mi >= 2`).
        for (let mi = 2; mi < CELL_VALUE_MAPS.length; mi++) {
          const mName = CELL_VALUE_MAPS[mi];
          if (!valueMapEquivalentForMerge(ca[mName], cb[mName])) return failOrDead();
        }
        const isPlainDataObj = !isDom && !k.startsWith('builtin:') && !k.startsWith('env:') &&
          (ca.kind === 'Object' || ca.kind === 'object') &&
          !ca.getters && !ca.setters && !cb.getters && !cb.setters;
        const metaEquiv = valueMapEquivalentForMerge(ca.meta, cb.meta);
        const maybeAbsentDiff = !setsEq(ca.maybeAbsentFields, cb.maybeAbsentFields);
        const fa = ca.fields || Object.create(null);
        const fb = cb.fields || Object.create(null);
        if (isSummaryAccumulator || isBuiltinOrGlobalMetaCell) {
          let labelsOk = true;
          let noConcreteDiff = true;
          let anyDiff = maybeAbsentDiff;
          if (!metaEquiv) {
            const miRes = inspectMergeableMeta(ca.meta, cb.meta, false, isBuiltinOrGlobalMetaCell, isSummaryAccumulator);
            if (!miRes) return failOrDead();
            if (miRes.anyDiff) anyDiff = true;
            if (!miRes.labelsOk) labelsOk = false;
            if (!miRes.noConcreteDiff) noConcreteDiff = false;
          }
          if (fa !== fb) {
            const seenU = new Set();
            for (const f in fa) {
              seenU.add(f);
              const va = fa[f] || bottom();
              const vb = fb[f] || bottom();
              if (va === vb) continue;
              if (!valueEquivalentForMerge(va, vb)) {
                if (hasFormulaRec(va) || hasFormulaRec(vb)) return failOrDead();
                if (hasClosureRec(va) && hasClosureRec(vb)) return failOrDead();
                if (hasObjectRefRec(va) && hasObjectRefRec(vb) &&
                    !(samePath && (leq(va, vb) || leq(vb, va))) &&
                    !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps)) {
                  return failOrDead();
                }
                if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) labelsOk = false;
                if (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
            }
            for (const f in fb) {
              if (seenU.has(f)) continue;
              const vb = fb[f] || bottom();
              if (!valueEquivalentForMerge(bottom(), vb)) {
                if (hasFormulaRec(vb)) return failOrDead();
                if (!labelsEqual(bottom(), vb)) labelsOk = false;
                if (hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
            }
          }
          if (anyDiff) {
            if ((totalDiffs >= 1 || !samePath) && !labelsOk) return failOrDead();
            const allowAnyPath = !!(labelsOk && noConcreteDiff);
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk, noCtrlDiff: true, allowCompPath: labelsOk, allowAnyPath })) return failOrDead();
          }
          return true;
        }
        if (!metaEquiv && ca.kind !== 'Array' && !isPlainDataObj) {
          return failOrDead();
        }
        if (maybeAbsentDiff && ca.kind !== 'Array' && !isPlainDataObj) {
          return failOrDead();
        }
        if (ca.kind === 'Array') {
          let anyDiff = maybeAbsentDiff;
          let labelsOk = true;
          let noConcreteDiff = true;
          if (!metaEquiv) {
            const miRes = inspectMergeableMeta(ca.meta, cb.meta, true);
            if (!miRes) return failOrDead();
            if (miRes.anyDiff) anyDiff = true;
            if (!miRes.labelsOk) labelsOk = false;
            if (!miRes.noConcreteDiff) noConcreteDiff = false;
          }
          if (fa !== fb) {
            // Preserve empty-vs-nonempty Array length discrimination whenever
            // `.length` of this array (or a caller-owned array) feeds control flow.
            // On the same path, if one side's length already subsumes the other
            // (e.g. `0 ⊑ [0, Infinity]`), joining yields the existing length
            // without introducing new empty/nonempty ambiguity.
            if (isLengthCtrlArray(k)) {
              const la = fa.length || bottom();
              const lb = fb.length || bottom();
              const trA = truthiness(la);
              const trB = truthiness(lb);
              if (trA !== trB && !(samePath && (leq(la, lb) || leq(lb, la)))) {
                return failOrDead();
              }
            }
            const seenA = new Set();
            for (const f in fa) {
              seenA.add(f);
              const va = fa[f] || bottom();
              const vb = fb[f] || bottom();
              if (va === vb) continue;
              if (!valueEquivalentForMerge(va, vb)) {
                if (hasFormulaRec(va) || hasFormulaRec(vb)) {
                  if (!samePath || f === 'length' ||
                      (!sameTopFormula(va, vb) &&
                        (hasPathConstrainedFormula(va, existing.path, incoming.path) ||
                         hasPathConstrainedFormula(vb, existing.path, incoming.path)))) {
                    return failOrDead();
                  }
                  if (!sameTopFormula(va, vb)) noConcreteDiff = false;
                }
                if (hasClosureRec(va) && hasClosureRec(vb)) return failOrDead();
                if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
                  if (!(samePath && (leq(va, vb) || leq(vb, va))) &&
                      !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps)) {
                    return failOrDead();
                  }
                }
                if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
                  labelsOk = false;
                }
                if (f !== 'length' && (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb))) {
                  noConcreteDiff = false;
                }
                anyDiff = true;
              }
            }
            for (const f in fb) {
              if (seenA.has(f)) continue;
              const vb = fb[f] || bottom();
              if (!valueEquivalentForMerge(bottom(), vb)) {
                if (hasFormulaRec(vb)) {
                  if (!samePath || f === 'length' ||
                      hasPathConstrainedFormula(vb, existing.path, incoming.path)) {
                    return failOrDead();
                  }
                  noConcreteDiff = false;
                }
                if (!labelsEqual(bottom(), vb)) labelsOk = false;
                if (f !== 'length' && hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
            }
          }
          if (anyDiff) {
            if ((totalDiffs >= 1 || !samePath) && !labelsOk) return failOrDead();
            const allowAnyPath = !!(labelsOk && noConcreteDiff);
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk, noCtrlDiff: true, allowCompPath: labelsOk, allowAnyPath })) return failOrDead();
            return true;
          }
          return true;
        }
        if (isPlainDataObj && (!metaEquiv || maybeAbsentDiff)) {
          let anyDiff = maybeAbsentDiff;
          let labelsOk = true;
          let noCtrlDiff = true;
          let noConcreteDiff = true;
          if (!metaEquiv) {
            const miRes = inspectMergeableMeta(ca.meta, cb.meta, false);
            if (!miRes) return failOrDead();
            if (miRes.anyDiff) anyDiff = true;
            if (!miRes.labelsOk) labelsOk = false;
            if (!miRes.noConcreteDiff) noConcreteDiff = false;
          }
          if (fa !== fb) {
            const seenO = new Set();
            for (const f in fa) {
              seenO.add(f);
              const hasB = Object.prototype.hasOwnProperty.call(fb, f);
              const va = fa[f] || bottom();
              const vb = hasB ? (fb[f] || bottom()) : bottom();
              if (hasB && va === vb) continue;
              if (!hasB || !valueEquivalentForMerge(va, vb)) {
                if (ctrlProps && ctrlProps.has(f)) {
                  if (!hasB || !samePath || totalDiffs >= 1) return failOrDead();
                  noCtrlDiff = false;
                }
                if (hasFormulaRec(va) || hasFormulaRec(vb)) return failOrDead();
                if (hasClosureRec(va) && hasClosureRec(vb)) return failOrDead();
                if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
                  if (!(samePath && (leq(va, vb) || leq(vb, va))) &&
                      !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps, typeDB)) {
                    return failOrDead();
                  }
                }
                if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
                  labelsOk = false;
                }
                if (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
            }
            for (const f in fb) {
              if (seenO.has(f)) continue;
              const vb = fb[f] || bottom();
              if (ctrlProps && ctrlProps.has(f)) return failOrDead();
              if (!valueEquivalentForMerge(bottom(), vb)) {
                if (hasFormulaRec(vb)) return failOrDead();
                if (!labelsEqual(bottom(), vb)) labelsOk = false;
                if (hasConcretePrimDiff(vb)) noConcreteDiff = false;
                anyDiff = true;
              }
            }
          }
          if (anyDiff) {
            const allowCompPath = labelsOk && noCtrlDiff;
            const allowAnyPath = !!(allowCompPath && noConcreteDiff);
            if ((totalDiffs >= 1 || !samePath) && !labelsOk) return failOrDead();
            if (!samePath && !allowCompPath) return failOrDead();
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk, noCtrlDiff, allowCompPath, allowAnyPath })) return failOrDead();
            return true;
          }
          return true;
        }
        if (fa === fb) return true;
        const seenF = new Set();
        let plainMissingKey = false;
        let plainAllNonCtrlNonConcrete = isPlainDataObj;
        let plainAnyDiff = false;
        let plainLabelsOk = true;
        for (const f in fa) {
          seenF.add(f);
          if (!Object.prototype.hasOwnProperty.call(fb, f)) {
            if (!isPlainDataObj) return failOrDead();
            plainMissingKey = true;
            break;
          }
          if (plainAllNonCtrlNonConcrete) {
            const va = fa[f] || bottom();
            const vb = fb[f] || bottom();
            if (va !== vb && !valueEquivalentForMerge(va, vb)) {
              plainAnyDiff = true;
              if ((ctrlProps && ctrlProps.has(f)) || hasFormulaRec(va) || hasFormulaRec(vb) ||
                  (hasClosureRec(va) && hasClosureRec(vb)) ||
                  (hasObjectRefRec(va) && hasObjectRefRec(vb) &&
                    !(samePath && (leq(va, vb) || leq(vb, va))) &&
                    !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps, typeDB)) ||
                  hasConcretePrimDiff(va) || hasConcretePrimDiff(vb)) {
                plainAllNonCtrlNonConcrete = false;
              } else if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
                plainLabelsOk = false;
              }
            }
          }
        }
        if (!plainMissingKey && isPlainDataObj) {
          for (const f in fb) {
            if (!seenF.has(f)) { plainMissingKey = true; break; }
          }
        }
        if (!plainMissingKey && plainAnyDiff && plainAllNonCtrlNonConcrete && plainLabelsOk) {
          if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk: true, noCtrlDiff: true, allowCompPath: true, allowAnyPath: true })) {
            return failOrDead();
          }
          return true;
        }
        if (plainMissingKey) {
          let labelsOk = true;
          let anyDiff = false;
          let noConcreteDiff = true;
          const seenP = new Set();
          for (const f in fa) {
            seenP.add(f);
            const hasB = Object.prototype.hasOwnProperty.call(fb, f);
            const va = fa[f] || bottom();
            const vb = hasB ? (fb[f] || bottom()) : bottom();
            if (hasB && va === vb) continue;
            if (!hasB || !valueEquivalentForMerge(va, vb)) {
              if (ctrlProps && ctrlProps.has(f)) return failOrDead();
              if (hasFormulaRec(va) || hasFormulaRec(vb)) return failOrDead();
              if (hasClosureRec(va) && hasClosureRec(vb)) return failOrDead();
              if (hasObjectRefRec(va) && hasObjectRefRec(vb)) {
                if (!(samePath && (leq(va, vb) || leq(vb, va))) &&
                    !plainDataObjectRefsMergeable(va, vb, existing.heap, incoming.heap, ctrlProps, typeDB)) {
                  return failOrDead();
                }
              }
              if (!labelsEqual(va, vb) || !sanitizedForEqual(va && va.sanitizedFor, vb && vb.sanitizedFor)) {
                labelsOk = false;
              }
              if (hasConcretePrimDiff(va) || hasConcretePrimDiff(vb)) noConcreteDiff = false;
              anyDiff = true;
            }
          }
          for (const f in fb) {
            if (seenP.has(f)) continue;
            const vb = fb[f] || bottom();
            if (ctrlProps && ctrlProps.has(f)) return failOrDead();
            if (!valueEquivalentForMerge(bottom(), vb)) {
              if (hasFormulaRec(vb)) return failOrDead();
              if (!labelsEqual(bottom(), vb)) labelsOk = false;
              if (hasConcretePrimDiff(vb)) noConcreteDiff = false;
              anyDiff = true;
            }
          }
          if (anyDiff) {
            if ((totalDiffs >= 1 || !samePath) && !labelsOk) return failOrDead();
            const allowAnyPath = !!(labelsOk && noConcreteDiff);
            if (!recordFieldDiff({ cellKey: k, isWholeCell: true, ca, cb, labelsOk, noCtrlDiff: true, allowCompPath: labelsOk, allowAnyPath })) return failOrDead();
          }
          return true;
        }
        for (const f in fa) {
          const va = fa[f] || bottom();
          const vb = fb[f] || bottom();
          if (va === vb) continue;
          if (!valueEquivalentForMerge(va, vb)) {
            if (!recordFieldDiff({ cellKey: k, field: f, va, vb, ca, isPlainDataObj })) return failOrDead();
          }
        }
        for (const f in fb) {
          if (seenF.has(f)) continue;
          return failOrDead();
        }
        return true;
      });
      if (!ok) return null;
    }
  }

  if (diffThrowsMay && totalDiffs === 0 && !samePath && !isCompPaths()) {
    return reject('throwsMayPath', null);
  }
  if (totalDiffs === 1 && diffField) {
    const fKey = diffField.cellKey + (diffField.field ? '.' + diffField.field : '');
    const sharedEntryConcrete = !!(diffField.isPlainDataObj && entryHeap &&
      overlayGetRaw(entryHeap, diffField.cellKey) &&
      (hasConcretePrimDiff(diffField.va) || hasConcretePrimDiff(diffField.vb)));
    if (!samePath && !(diffField.isWholeCell && diffField.allowAnyPath) &&
        !(((diffField.isWholeCell && diffField.allowCompPath) ||
           (diffField.isPlainDataObj && !sharedEntryConcrete &&
            !(ctrlProps && ctrlProps.has(diffField.field)) &&
            canJoinNonRelational(diffField.va, diffField.vb))) && isCompPaths())) {
      return reject('fieldPathMismatch', fKey);
    }
    if (!diffField.isWholeCell) {
      if (hasFormulaRec(diffField.va) || hasFormulaRec(diffField.vb)) {
        const plainUnconstrained = !!(samePath && diffField.isPlainDataObj &&
          !(ctrlProps && ctrlProps.has(diffField.field)) &&
          labelsEqual(diffField.va, diffField.vb) &&
          sanitizedForEqual(diffField.va && diffField.va.sanitizedFor, diffField.vb && diffField.vb.sanitizedFor) &&
          !hasPathConstrainedFormula(diffField.va, existing.path, incoming.path) &&
          !hasPathConstrainedFormula(diffField.vb, existing.path, incoming.path));
        if (!plainUnconstrained) {
          if (!sameExactFormula(diffField.va, diffField.vb)) return reject('fieldFormula', fKey);
          const joinedF = join(diffField.va, diffField.vb);
          if (!valuePreservesSymFormula(diffField.va, joinedF) || !valuePreservesSymFormula(diffField.vb, joinedF)) {
            return reject('fieldFormula', fKey);
          }
        }
      }
      if (hasObjectRefRec(diffField.va) && hasObjectRefRec(diffField.vb)) return reject('fieldObjectRef', fKey);
      if (hasClosureRec(diffField.va) && hasClosureRec(diffField.vb)) return reject('fieldClosure', fKey);
    }
  }

  let regsOwn = null;
  let liveChanged = false;
  const applyRegMerge = (entry) => {
    if (leq(entry.vb, entry.va)) return;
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
    if (entry.isWholeCell) {
      const nextCell = joinObject(entry.ca, entry.cb, existing.path, incoming.path, null, join);
      if (!objectCellLeq(nextCell, entry.ca)) {
        if (!heapOwn) heapOwn = new Map();
        heapOwn.set(entry.cellKey, nextCell);
        liveChanged = true;
      }
      return;
    }
    if (leq(entry.vb, entry.va)) return;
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
  if (deadHeapMerges) {
    for (let i = 0; i < deadHeapMerges.length; i++) {
      const dm = deadHeapMerges[i];
      const nextCell = joinObject(dm.ca, dm.cb, existing.path, incoming.path, null, join);
      if (!objectCellLeq(nextCell, dm.ca)) {
        if (!heapOwn) heapOwn = new Map();
        heapOwn.set(dm.cellKey, nextCell);
      }
    }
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
  if (exThrows !== inThrows && (diffPending || diffMetaScalar || diffThrowsMay)) {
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
    if (!sameDynIdxKeys(existing.dynIdx, incoming.dynIdx)) return reject('dynIdxKeys', null);
    const joinedD = joinDynIdx(existing.dynIdx, incoming.dynIdx, join, null);
    const dynDiffers = !dynIdxLeq(joinedD, existing.dynIdx, null) ||
      !dynIdxLeq(existing.dynIdx, incoming.dynIdx, null);
    if (dynDiffers) {
      if (totalDiffs >= 1 || pcA !== pcB) return reject('dynIdxDiff', null);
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
        if (leq(vb, va)) return;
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
      if (leq(vb, va)) continue;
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
// is preserved in `b`. When `alphaCtx` is supplied (from `liveStateSubsumes`),
// bare atomic symbols not constrained by `path` or compound formulas may be
// matched bijectively (`aSym <-> bSym`) across registers and heap cells with
// matching sort, witnessOnly flag, and taint labels.
function valuePreservesSymFormula(a, b, alphaCtx) {
  if (!hasFormulaRec(a)) return true;
  if (!b) return false;
  const bAsts = new Map();
  let bBareSyms = null;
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
        if (alphaCtx && ast.sym !== undefined && cur.formula.symName) {
          if (!bBareSyms) bBareSyms = [];
          bBareSyms.push(cur);
        }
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
      let hit = false;
      if (bk) {
        for (let i = 0; i < bk.length; i++) {
          if (SMT.astEquals(bk[i], ast)) { hit = true; break; }
        }
      }
      if (hit) {
        if (alphaCtx) {
          if (ast.sym !== undefined && cur.formula.symName) {
            const sn = cur.formula.symName;
            const mapped = alphaCtx.fwd.get(sn);
            if (mapped !== undefined && mapped !== sn) return false;
            const rev = alphaCtx.rev.get(sn);
            if (rev !== undefined && rev !== sn) return false;
            alphaCtx.fwd.set(sn, sn);
            alphaCtx.rev.set(sn, sn);
          } else if (cur.formula.sorts) {
            for (const sn in cur.formula.sorts) {
              const mapped = alphaCtx.fwd.get(sn);
              if (mapped !== undefined && mapped !== sn) return false;
              const rev = alphaCtx.rev.get(sn);
              if (rev !== undefined && rev !== sn) return false;
              alphaCtx.fwd.set(sn, sn);
              alphaCtx.rev.set(sn, sn);
            }
          }
        }
        continue;
      }
      if (!alphaCtx || ast.sym === undefined || !cur.formula.symName) {
        return false;
      }
      const snA = cur.formula.symName;
      if (alphaCtx.pathSyms && alphaCtx.pathSyms.has(snA)) return false;
      if (bBareSyms) {
        const existingTarget = alphaCtx.fwd.get(snA);
        let matchedTarget = null;
        for (let bi = 0; bi < bBareSyms.length; bi++) {
          const bv = bBareSyms[bi];
          const snB = bv.formula.symName;
          if (alphaCtx.pathSyms && alphaCtx.pathSyms.has(snB)) continue;
          if (existingTarget !== undefined && snB !== existingTarget) continue;
          if (existingTarget === undefined) {
            const revOwner = alphaCtx.rev.get(snB);
            if (revOwner !== undefined && revOwner !== snA) continue;
          }
          if (!!cur.formula.witnessOnly !== !!bv.formula.witnessOnly) continue;
          if (!!cur.formula.isBool !== !!bv.formula.isBool) continue;
          if (!!cur.formula.stringResult !== !!bv.formula.stringResult) continue;
          if (!labelsEqual(cur, bv)) continue;
          matchedTarget = snB;
          break;
        }
        if (matchedTarget !== null) {
          alphaCtx.fwd.set(snA, matchedTarget);
          alphaCtx.rev.set(matchedTarget, snA);
          continue;
        }
      }
      // Widened `bigger` state may have dropped an unconstrained bare symbol
      // (joining two distinct iteration symbols `_4` and `_6` into an opaque
      // without formula). If `snA` is not constrained by `smaller.path` or
      // pinned to a compound formula, and `b` carries a subsuming `OPAQUE`/`TOP`
      // variant with matching taint labels, `b` soundly over-approximates `a`.
      if (alphaCtx.fwd.get(snA) === undefined) {
        const bVars = b.kind === V.DISJUNCT ? b.variants : [b];
        let matchedWidened = false;
        for (let bi = 0; bi < bVars.length; bi++) {
          const bv = bVars[bi];
          if (!bv || (bv.kind !== V.OPAQUE && bv.kind !== V.TOP)) continue;
          if (bv.formula) continue;
          if (labelsEqual(cur, bv) && sanitizedForLeq(cur, bv, null)) {
            matchedWidened = true;
            break;
          }
        }
        if (matchedWidened) continue;
      }
      return false;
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
  let alphaCtx = null;
  const getAlphaCtx = () => {
    if (!alphaCtx) {
      let pathSyms = null;
      if (smaller.path && smaller.path.sorts) {
        pathSyms = new Set(Object.keys(smaller.path.sorts));
      }
      alphaCtx = { fwd: new Map(), rev: new Map(), pathSyms };
    }
    return alphaCtx;
  };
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
          if (!valuePreservesSymFormula(va, vb, getAlphaCtx())) return false;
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
          if (!valuePreservesSymFormula(va, vb, getAlphaCtx())) return false;
        }
      }
    }
  }
  if (smaller.heap !== bigger.heap) {
    const ha = overlayToTrie(smaller.heap);
    const hb = overlayToTrie(bigger.heap);
    if (ha !== hb) {
      const okHeap = trieForEachDiff(ha, hb, (k, ca, cb) => {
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
            if (!valuePreservesSymFormula(va, vb, getAlphaCtx())) return false;
            lastA = va;
            lastB = vb;
          }
        }
        return true;
      });
      if (!okHeap) return false;
    }
  }
  if (alphaCtx && alphaCtx.fwd.size > 0 && liveRegs && liveRegs.size > 0) {
    let renamedSyms = null;
    for (const [snA, snB] of alphaCtx.fwd) {
      if (snA !== snB) {
        if (!renamedSyms) renamedSyms = new Set();
        renamedSyms.add(snA);
        renamedSyms.add(snB);
      }
    }
    if (renamedSyms) {
      const ta = overlayToTrie(smaller.regs);
      const tb = overlayToTrie(bigger.regs);
      for (const k of liveRegs) {
        const va = trieGet(ta, k);
        if (!va || va !== trieGet(tb, k)) continue;
        const stk = [va];
        while (stk.length > 0) {
          const cur = stk.pop();
          if (!cur) continue;
          if (cur.kind === V.DISJUNCT && Array.isArray(cur.variants)) {
            for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
          } else if (cur.formula && cur.formula.sorts) {
            for (const sn in cur.formula.sorts) {
              if (renamedSyms.has(sn)) return false;
            }
          }
        }
      }
    }
  }
  return true;
}

function scoreVariantSimilarity(a, b, liveRegs) {
  if (!liveRegs || liveRegs.size === 0) return 0;
  if (a.regs === b.regs) return liveRegs.size * 4;
  const ta = overlayToTrie(a.regs);
  const tb = overlayToTrie(b.regs);
  if (ta === tb) return liveRegs.size * 4;
  if (liveRegs.size > 12) {
    let score = liveRegs.size * 4;
    trieForEachDiff(ta, tb, (rName, rawA, rawB) => {
      if (!liveRegs.has(rName)) return true;
      const va = rawA || bottom();
      const vb = rawB || bottom();
      if (va === vb) return true;
      if (va && vb && va.kind === vb.kind) {
        score -= (va.kind === V.CONCRETE && typeof va.value === typeof vb.value) ? 2 : 3;
      } else {
        score -= 4;
      }
      return true;
    });
    return score;
  }
  let score = 0;
  for (const rName of liveRegs) {
    const va = trieGet(ta, rName) || bottom();
    const vb = trieGet(tb, rName) || bottom();
    if (va === vb) score += 4;
    else if (va && vb && va.kind === vb.kind) {
      score += (va.kind === V.CONCRETE && typeof va.value === typeof vb.value) ? 2 : 1;
    }
  }
  return score;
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
  refineReg,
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
  areSameValueRegs,
  findSpecialStableDynKeys,
  addDynIdxSameValReg,
  propagateDynIdxSameVal,
  invalidateDynIdxForObj,
  invalidateDynIdxForHeap,
  dropOpaqueDynIdx,
  OPAQUE_JSON_COV_ID,
  OPAQUE_JSON_OR_PROTO_COV_ID,
  DYN_IDX_STD_CTORS,
  keyValueExcludesProp,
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
  valueCallabilityTag,
  mergeDeadRegs,
  liveStateSubsumes,
  scoreVariantSimilarity,
};

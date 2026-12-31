// domain/dyn-idx.js — Dynamic computed-index (`state.dynIdx`) abstract
// tracking, stability analysis, heap/register invalidation, and lattice ops.
//
// Pure functions; strictly iterative; zero catch clauses; zero cycles.

'use strict';

const { overlayGet, overlayGetRaw, noteAuxMetaRead, AUX_META_HAS_NON_WRITABLE } = require('./hamt.js');
const { V, freezeSet, JSON_CALLABLE_KIND } = require('./product.js');
const { cellMeta, cellProtos } = require('./heap.js');
const {
  bottom,
  concrete,
  opaque,
  objectRef,
  interval,
  disjunctVariants,
  withTypeNames,
} = require('./value-core.js');
const { leq } = require('./value-order.js');
const { join, joinMany } = require('./value.js');

const NON_CALLABLE_JSON_OR_PROTO_TYPES = freezeSet(new Set([
  'Object', 'Array', 'String', 'Number', 'Boolean', 'null', 'undefined',
]));

// `dynIdx` coverage id standing for every JSON-decoded opaque Object/Array
// receiver (see `dynIdxKeyAndMeta` / `dropOpaqueDynIdx`).
const OPAQUE_JSON_COV_ID = 'opaque:json';
const OPAQUE_JSON_OR_PROTO_COV_ID = 'opaque:json-or-proto';
const DYN_IDX_RET_REG = '$ret';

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

// True iff `val` cannot succeed normally as the RHS of `ArraySetLength`
// (`arr["length"] = val`, ECMA-262 §10.4.2.4):
//  - A plain non-Array Object (standard `%Object.prototype%` or `null`-proto)
//    with no callable `valueOf`/`toString`/`[Symbol.toPrimitive]` override:
//    `ToNumber(val)` yields `NaN` (`RangeError`) or throws `TypeError`.
//  - An ordinary Array with proven `length >= 2` inheriting untampered
//    `%Array.prototype%` (`toString` -> `join(',')`) and `%Object.prototype%`:
//    `Array.prototype.join` either throws during element `ToString` or produces
//    a string containing `','`, which `ToNumber` (§7.1.4.1.1) always converts
//    to `NaN`, so `ArraySetLength` always throws `RangeError`.
function isPlainNonArrayObject(heap, val) {
  if (!val || val.kind === V.BOTTOM) return false;
  const vs = disjunctVariants(val);
  if (vs.length === 0) return false;
  const opCell = overlayGet(heap, 'builtin:Object.prototype');
  const opTampered = !!(opCell && (
    (opCell.fields && (
      (Object.prototype.hasOwnProperty.call(opCell.fields, 'valueOf') && mayBeCallableForToPrim(heap, opCell.fields.valueOf)) ||
      (Object.prototype.hasOwnProperty.call(opCell.fields, 'toString') && mayBeCallableForToPrim(heap, opCell.fields.toString))
    )) ||
    (opCell.symbols && (
      (Object.prototype.hasOwnProperty.call(opCell.symbols, 'toPrimitive') && mayBeCallableForToPrim(heap, opCell.symbols.toPrimitive)) ||
      (Object.prototype.hasOwnProperty.call(opCell.symbols, 'Symbol.toPrimitive') && mayBeCallableForToPrim(heap, opCell.symbols['Symbol.toPrimitive']))
    )) ||
    cellHasAccessors(opCell) ||
    mayBeCallableForToPrim(heap, cellMeta(opCell, 'computedWrite')) ||
    mayBeCallableForToPrim(heap, cellMeta(opCell, 'any')) ||
    cellMeta(opCell, 'opaqueSource')
  ));
  let apTampered = null;
  const isArrProtoTampered = () => {
    if (apTampered !== null) return apTampered;
    const apCell = overlayGet(heap, 'builtin:Array.prototype');
    apTampered = !!(opTampered || (apCell && (
      apCell.protoUnknown ||
      cellProtos(apCell).some(p => p !== null && p !== 'builtin:Object.prototype') ||
      (apCell.fields && (
        (Object.prototype.hasOwnProperty.call(apCell.fields, 'valueOf') && mayBeCallableForToPrim(heap, apCell.fields.valueOf)) ||
        (Object.prototype.hasOwnProperty.call(apCell.fields, 'toString') && mayBeCallableForToPrim(heap, apCell.fields.toString)) ||
        (Object.prototype.hasOwnProperty.call(apCell.fields, 'join') && mayBeCallableForToPrim(heap, apCell.fields.join))
      )) ||
      (apCell.symbols && (
        (Object.prototype.hasOwnProperty.call(apCell.symbols, 'toPrimitive') && mayBeCallableForToPrim(heap, apCell.symbols.toPrimitive)) ||
        (Object.prototype.hasOwnProperty.call(apCell.symbols, 'Symbol.toPrimitive') && mayBeCallableForToPrim(heap, apCell.symbols['Symbol.toPrimitive']))
      )) ||
      cellHasAccessors(apCell) ||
      mayBeCallableForToPrim(heap, cellMeta(apCell, 'computedWrite')) ||
      cellMeta(apCell, 'opaqueSource')
    )));
    return apTampered;
  };
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind !== V.OBJECT || !v.objId || String(v.objId).startsWith('builtin:')) return false;
    const c = overlayGet(heap, v.objId);
    if (!c) return false;
    const isArr = c.kind === 'Array' || c.kind === 'array';
    if (!isArr && c.kind !== 'Object' && c.kind !== 'object') return false;
    if (c.protoUnknown) return false;
    if (isArr) {
      if (c.nullProto || isArrProtoTampered()) return false;
      const protos = cellProtos(c);
      for (let pi = 0; pi < protos.length; pi++) {
        if (protos[pi] !== 'builtin:Array.prototype') return false;
      }
      const fl = c.fields && c.fields.length;
      const lenAtLeast2 = !!(fl && (
        (fl.kind === V.CONCRETE && typeof fl.value === 'number' && Number.isInteger(fl.value) &&
          fl.value >= 2 && fl.value <= 0xFFFFFFFF) ||
        (fl.kind === V.INTERVAL && fl.isInt && typeof fl.lo === 'number' && fl.lo >= 2)
      ));
      if (!lenAtLeast2) return false;
      if (c.fields && Object.prototype.hasOwnProperty.call(c.fields, 'join') &&
          mayBeCallableForToPrim(heap, c.fields.join)) return false;
    } else if (!c.nullProto) {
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
    if (mayBeCallableForToPrim(heap, cellMeta(c, 'computedWrite'))) return false;
    if (!isArr && mayBeCallableForToPrim(heap, cellMeta(c, 'any'))) return false;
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
  if (forWrite && !defineOwnOnly) {
    noteAuxMetaRead(state.heap, 'builtin:Object.prototype', AUX_META_HAS_NON_WRITABLE);
    if (cellHasNonWritable(objProtoCell)) return null;
  }
  const arrProtoCell = overlayGet(state.heap, 'builtin:Array.prototype');
  if (cellHasAccessors(arrProtoCell)) return null;
  if (arrProtoCell && (arrProtoCell.protoUnknown ||
      cellProtos(arrProtoCell).some(p => p !== null && p !== 'builtin:Object.prototype'))) {
    return null;
  }
  if (forWrite && !defineOwnOnly) {
    noteAuxMetaRead(state.heap, 'builtin:Array.prototype', AUX_META_HAS_NON_WRITABLE);
    if (cellHasNonWritable(arrProtoCell)) return null;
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
  const isWriteJsonOrProtoObjType = (v) => {
    if (!v || v.kind !== V.OPAQUE || !v.jsonOrProto || v.jsonDecoded || v.domCell) return false;
    if (v.typeNames && v.typeNames.size > 1) {
      let hasObjOrArr = false;
      for (const tn of v.typeNames) {
        if (tn === 'Object' || tn === 'Array') { hasObjOrArr = true; continue; }
        if (tn === 'null' || tn === 'Null' || tn === 'undefined' || tn === 'Undefined') continue;
        return false;
      }
      return hasObjOrArr;
    }
    return v.typeName === 'Object' || v.typeName === 'Array';
  };
  let hasUncoverableWriteJsonOrProto = false;
  if (forWrite) {
    for (let oi = 0; oi < ovs.length; oi++) {
      const wv = ovs[oi];
      if (wv && wv.kind === V.OPAQUE && wv.jsonOrProto && !wv.jsonDecoded && !wv.domCell &&
          !isWriteJsonOrProtoObjType(wv)) {
        hasUncoverableWriteJsonOrProto = true;
        break;
      }
    }
  }
  const isProtoOpaqueSafe = (cell) => {
    if (!cell.protoUnknown) return true;
    const po = cellMeta(cell, 'protoOpaque');
    if (!po || po.kind === V.BOTTOM) return false;
    const pvs = disjunctVariants(po);
    for (let pi = 0; pi < pvs.length; pi++) {
      const pv = pvs[pi];
      if (!pv || pv.kind === V.BOTTOM) continue;
      if (pv.kind === V.CONCRETE && (pv.value === null || typeof pv.value !== 'object' && typeof pv.value !== 'function')) continue;
      if (pv.kind === V.OPAQUE && (pv.jsonDecoded || pv.noStringProto)) continue;
      if (pv.kind === V.OBJECT && (pv.objId === 'builtin:Object.prototype' || pv.objId === 'builtin:Array.prototype' ||
          pv.objId === 'builtin:Number.prototype' || pv.objId === 'builtin:Boolean.prototype')) continue;
      return false;
    }
    return true;
  };
  const hasExoticJsonOrProtoCell = () => {
    const ids = ctx && ctx.opaque && ctx.opaque.jsonOrProtoEscapedObjIds;
    if (ids && ids.size > 0) {
      for (const eid of ids) {
        const ec = overlayGet(state.heap, eid);
        if (!ec) continue;
        noteAuxMetaRead(state.heap, eid, AUX_META_HAS_NON_WRITABLE);
        if (ec.kind === 'String' || ec.frozen || cellHasNonWritable(ec) || ec.sealed || ec.nonExtensible ||
            !isProtoOpaqueSafe(ec) ||
            cellProtos(ec).some(p => p === 'builtin:String.prototype' || p === 'builtin:Function.prototype')) {
          return true;
        }
      }
    }
    // Also verify no frozen/non-writable/exotic cell escaped via fields written
    // onto standard prototypes (which bypass `noteOpaquePropWrite`).
    const stdProtos = [
      'builtin:Object.prototype', 'builtin:Array.prototype',
      'builtin:Boolean.prototype', 'builtin:Number.prototype', 'builtin:String.prototype',
    ];
    for (let pi = 0; pi < stdProtos.length; pi++) {
      const pc = overlayGet(state.heap, stdProtos[pi]);
      if (!pc) continue;
      const checkValCell = (v) => {
        if (!v || v.kind === V.BOTTOM) return false;
        const vs = disjunctVariants(v);
        for (let vi = 0; vi < vs.length; vi++) {
          const vv = vs[vi];
          if (!vv || vv.kind !== V.OBJECT || !vv.objId || vv.objId.startsWith('builtin:')) continue;
          const fc = overlayGet(state.heap, vv.objId);
          if (!fc) return true;
          noteAuxMetaRead(state.heap, vv.objId, AUX_META_HAS_NON_WRITABLE);
          if (fc.kind === 'String' || fc.kind === 'Proxy' || fc.frozen || cellHasNonWritable(fc) ||
              fc.sealed || fc.nonExtensible || !isProtoOpaqueSafe(fc) || cellHasAccessors(fc) ||
              cellProtos(fc).some(p => p === 'builtin:String.prototype' || p === 'builtin:Function.prototype')) {
            return true;
          }
        }
        return false;
      };
      if (checkValCell(cellMeta(pc, 'any')) || checkValCell(cellMeta(pc, 'computedWrite'))) return true;
      if (pc.fields) {
        for (const fk in pc.fields) {
          if (checkValCell(pc.fields[fk])) return true;
        }
      }
    }
    return false;
  };
  const coveredObjIds = [];
  const extraProtoObjIds = [];
  let hasArray = false;
  let hasStringProto = false;
  let hasObjProto = false;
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
    // ECMA-262 §10.1.8 / §10.1.9.1: OrdinaryGet and OrdinarySet on standard
    // intrinsic prototypes (`Object.prototype`, `Array.prototype`,
    // `Boolean.prototype`, `Number.prototype`, `String.prototype`,
    // `Function.prototype`) with a primitive key are deterministic while no
    // analysed code installed accessors / a Proxy / non-standard [[Prototype]]
    // (or non-writable/non-extensible flags on write).
    // - On non-`defineOwnOnly` write, `Function.prototype` is excluded due to
    //   non-writable `length`/`name`; `Object.prototype` excludes `__proto__`
    //   (immutable prototype exotic object §10.4.7.1); `Array.prototype` tracks
    //   `hasArray` (§10.4.2.4); `String.prototype` tracks `hasStringProto`
    //   (non-writable `length: 0` §10.4.3).
    // - `Object.defineProperty(proto, k, { value: v })` (`defineOwnOnly`) on these
    //   ordinary objects either throws or leaves own data property `k === v`
    //   (§10.1.6.3) — except %Array.prototype% "length".
    if (ov.kind === V.OBJECT && typeof ov.objId === 'string' &&
        STD_INTRINSIC_PROTO_IDS.has(ov.objId) &&
        !(forWrite && defineOwnOnly && keyMayBeLength && ov.objId === 'builtin:Array.prototype') &&
        !(forWrite && !defineOwnOnly && ov.objId === 'builtin:Function.prototype')) {
      const ipc = overlayGet(state.heap, ov.objId);
      if (forWrite && !defineOwnOnly) {
        noteAuxMetaRead(state.heap, ov.objId, AUX_META_HAS_NON_WRITABLE);
      }
      let ipcBad = !!(ipc && (
        ipc.kind === 'Proxy' || cellHasAccessors(ipc) || ipc.protoUnknown ||
        (forWrite && !defineOwnOnly && (cellHasNonWritable(ipc) || ipc.sealed || ipc.nonExtensible))
      ));
      const ipcExtraProtos = [];
      if (!ipcBad && ipc) {
        const initIpcProtos = cellProtos(ipc);
        if (initIpcProtos.length > 0) {
          const seenIpc = new Set([ov.objId]);
          const qIpc = [];
          for (let pi = 0; pi < initIpcProtos.length; pi++) {
            const p = initIpcProtos[pi];
            if (p !== null && p !== 'builtin:Object.prototype' && p !== 'builtin:Array.prototype' && !seenIpc.has(p)) {
              seenIpc.add(p);
              qIpc.push(p);
            }
          }
          for (let qi = 0; qi < qIpc.length; qi++) {
            const pid = qIpc[qi];
            const pc = overlayGet(state.heap, pid);
            if (forWrite && !defineOwnOnly) noteAuxMetaRead(state.heap, pid, AUX_META_HAS_NON_WRITABLE);
            if (!pc || pc.kind === 'Proxy' || pc.protoUnknown || cellHasAccessors(pc) ||
                (forWrite && !defineOwnOnly && cellHasNonWritable(pc))) {
              ipcBad = true;
              break;
            }
            ipcExtraProtos.push(pid);
            const nextPs = cellProtos(pc);
            for (let npi = 0; npi < nextPs.length; npi++) {
              const np = nextPs[npi];
              if (np !== null && np !== 'builtin:Object.prototype' && np !== 'builtin:Array.prototype' && !seenIpc.has(np)) {
                seenIpc.add(np);
                qIpc.push(np);
              }
            }
          }
        }
      }
      if (!ipcBad) {
        if (forWrite && !defineOwnOnly) {
          if (ov.objId === 'builtin:Array.prototype') hasArray = true;
          if (ov.objId === 'builtin:String.prototype') hasStringProto = true;
          if (ov.objId === 'builtin:Object.prototype') hasObjProto = true;
        }
        if (coveredObjIds.indexOf(ov.objId) === -1) coveredObjIds.push(ov.objId);
        for (let ei = 0; ei < ipcExtraProtos.length; ei++) {
          if (extraProtoObjIds.indexOf(ipcExtraProtos[ei]) === -1) extraProtoObjIds.push(ipcExtraProtos[ei]);
        }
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
    // opaque object (`ctx.opaque.metaMutated` / `integrityMutated`), and (c) no
    // subsequent opaque mutation occurred (`dropOpaqueDynIdx`). Similarly, an
    // Object/Array-typed `jsonOrProto` receiver on `!keyMayBeProto` write can
    // only be a plain JSON Object/Array or a standard object-typed intrinsic
    // prototype (`Object/Array/Boolean/Number/String.prototype`, all writable
    // except `Array.length` and `String.prototype.length === 0`).
    const isJsonCoveredType = (v, allowFn) => {
      if (v.typeNames && v.typeNames.size > 1) {
        let hasNonNullish = false;
        for (const tn of v.typeNames) {
          if (tn === 'null' || tn === 'Null' || tn === 'undefined' || tn === 'Undefined') continue;
          if (tn !== 'Object' && tn !== 'Array' && !(allowFn && tn === 'Function')) return false;
          hasNonNullish = true;
        }
        return hasNonNullish;
      }
      return !v.typeName || v.typeName === 'Object' || v.typeName === 'Array' ||
        (allowFn && v.typeName === 'Function');
    };
    const isWriteJsonOrProtoObj = !!(
      forWrite && !defineOwnOnly &&
      !hasUncoverableWriteJsonOrProto && !keyMayBeProto &&
      isWriteJsonOrProtoObjType(ov) &&
      !(ctx && (ctx.opaque.jsonOrProtoMutated || ctx.opaque.integrityMutated))
    );
    if (ov.kind === V.OPAQUE && (ov.jsonDecoded || (!forWrite && ov.jsonOrProto) || isWriteJsonOrProtoObj) &&
        !ov.domCell &&
        isJsonCoveredType(ov, !forWrite && !!ov.jsonOrProto) &&
        !(ctx && ctx.opaque.metaMutated) &&
        !(forWrite && !defineOwnOnly && ctx && ctx.opaque.integrityMutated)) {
      const mayBePrimJson = !ov.typeName && !(ov.typeNames && ov.typeNames.size > 0) && !ov.objectOrNull;
      let canCoverJson = !forWrite || !mayBePrimJson ||
        (prevDynVal && Array.isArray(prevCoveredObjIds) && prevCoveredObjIds.indexOf(OPAQUE_JSON_COV_ID) !== -1);
      if (canCoverJson && isWriteJsonOrProtoObj) {
        if (hasExoticJsonOrProtoCell()) {
          canCoverJson = false;
        } else {
          const jpwProtos = (ov.noStringProto && !(ctx && ctx.opaque.jsonOrProtoExoticWritten))
            ? ['builtin:Boolean.prototype', 'builtin:Number.prototype']
            : ['builtin:Boolean.prototype', 'builtin:Number.prototype', 'builtin:String.prototype'];
          for (let ji = 0; ji < jpwProtos.length; ji++) {
            const jid = jpwProtos[ji];
            const jc = overlayGet(state.heap, jid);
            noteAuxMetaRead(state.heap, jid, AUX_META_HAS_NON_WRITABLE);
            if (cellHasAccessors(jc) ||
                (jc && (jc.kind === 'Proxy' || jc.protoUnknown || cellHasNonWritable(jc) ||
                  jc.sealed || jc.nonExtensible ||
                  cellProtos(jc).some(p => p !== null && p !== 'builtin:Object.prototype')))) {
              canCoverJson = false;
              break;
            }
            if (extraProtoObjIds.indexOf(jid) === -1) extraProtoObjIds.push(jid);
          }
          if (canCoverJson && extraProtoObjIds.indexOf('dom:__untracked_writes__') === -1) {
            extraProtoObjIds.push('dom:__untracked_writes__');
          }
        }
      } else if (canCoverJson && (!forWrite && ov.jsonOrProto)) {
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
        if (forWrite && !defineOwnOnly && extraProtoObjIds.indexOf('@opaqueWrite') === -1) {
          extraProtoObjIds.push('@opaqueWrite');
        }
        if (!ov.notArray && (!(ov.typeNames && ov.typeNames.size > 1) || ov.typeNames.has('Array') || ov.typeNames.has('Object'))) hasArray = true;
        if (isWriteJsonOrProtoObj && (ov.typeName === 'Object' || (ov.typeNames && ov.typeNames.has('Object'))) &&
            !(ov.noStringProto && !(ctx && ctx.opaque.jsonOrProtoExoticWritten))) {
          hasStringProto = true;
        }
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
    if (forWrite && !defineOwnOnly) {
      noteAuxMetaRead(state.heap, ovCellId, AUX_META_HAS_NON_WRITABLE);
      if (cell.frozen || cell.sealed || cell.nonExtensible || cell.nonWritable ||
          (cell.nonWritableFields && cell.nonWritableFields.size > 0) ||
          (cell.meta && cell.meta.hasNonWritable)) {
        uncoveredCount++;
        continue;
      }
    }
    let badProto = false;
    const cellExtraProtos = [];
    if (isClosureFnCell) {
      const fnProtoCell = overlayGet(state.heap, 'builtin:Function.prototype');
      if (forWrite && !defineOwnOnly) noteAuxMetaRead(state.heap, 'builtin:Function.prototype', AUX_META_HAS_NON_WRITABLE);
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
        noteAuxMetaRead(state.heap, pid, AUX_META_HAS_NON_WRITABLE);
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
    if ((hasArray || hasStringProto) && keyMayBeLength && prevDynVal && valueCannotBeNumber(prevDynVal)) {
      // ECMA-262 §10.4.2.4 / §10.4.3: `Array.length` and `String.prototype.length`
      // are always numbers; a prior non-number refinement on the same `(obj, key)`
      // proves `(obj is Array/String.prototype && key === "length")` is impossible.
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
    if (hasStringProto && keyMayBeLength) {
      // ECMA-262 §10.4.3 / §22.1.3: `String.prototype.length` is non-writable 0
      // (strict mode throws TypeError; sloppy mode leaves 0 unchanged).
      storeVal = join(storeVal, concrete(0, 'number', writeVal.provenance, writeVal.labels), ctx ? ctx.typeDB : null);
    }
    if (hasObjProto && keyMayBeProto) {
      // ECMA-262 §10.4.7.1: `%Object.prototype%` is an immutable prototype exotic
      // object whose `[[Prototype]]` is `null`; assigning `Object.prototype['__proto__'] = v`
      // either throws TypeError or leaves `null` unchanged in sloppy mode.
      storeVal = join(storeVal, concrete(null, 'null', writeVal.provenance, writeVal.labels), ctx ? ctx.typeDB : null);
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
      const isPureJson = !ctx.opaque.jsonPropMutated;
      const markNsp = !isPureJson && !ctx.opaque.jsonOrProtoExoticWritten;
      jv = Object.freeze(Object.assign({}, jv, isPureJson
        ? { jsonDecoded: true }
        : (markNsp ? { jsonOrProto: true, noStringProto: true } : { jsonOrProto: true })));
      if (jv.jsonOrProto) {
        let cMask = 0;
        if (ctx.opaque.jsonPropCallableWritten) {
          const ck = ctx.opaque.jsonPropCallableKeys;
          let mayMatch = true;
          if (allowedKeys && ck) {
            mayMatch = false;
            for (let ki = 0; ki < allowedKeys.length; ki++) {
              const ak = allowedKeys[ki];
              if (ck.all ? !(ck.excluded && ck.excluded.has(ak))
                : ((ck.exact && ck.exact.has(ak)) || (ck.numeric && /^(?:0|[1-9]\d*)$/.test(ak)))) {
                mayMatch = true;
                break;
              }
            }
          }
          if (mayMatch) {
            cMask = (ck && typeof ck.kinds === 'number') ? ck.kinds : JSON_CALLABLE_KIND.ALL;
          }
        }
        if (cMask === 0) {
          collected.push(withTypeNames(jv, NON_CALLABLE_JSON_OR_PROTO_TYPES));
        } else if ((cMask & JSON_CALLABLE_KIND.Other) === 0) {
          const ckSp = ctx.opaque.jsonPropCallableKeys;
          const onlySp = (ckSp && !ckSp.all && !ckSp.numeric && ckSp.exact && ckSp.exact.size === 1)
            ? ckSp.exact.values().next().value
            : null;
          const impSp = (onlySp === 'constructor' || onlySp === '__proto__' || onlySp === 'prototype') ? onlySp : null;
          collected.push(withTypeNames(jv, NON_CALLABLE_JSON_OR_PROTO_TYPES));
          const ctorBits = [
            [JSON_CALLABLE_KIND.Object, 'GlobalObjectCtor'],
            [JSON_CALLABLE_KIND.Array, 'GlobalArrayCtor'],
            [JSON_CALLABLE_KIND.Function, 'GlobalFunctionCtor'],
            [JSON_CALLABLE_KIND.String, 'GlobalStringCtor'],
            [JSON_CALLABLE_KIND.Number, 'GlobalNumber'],
            [JSON_CALLABLE_KIND.Boolean, 'GlobalBoolean'],
          ];
          for (let ci = 0; ci < ctorBits.length; ci++) {
            if ((cMask & ctorBits[ci][0]) !== 0) {
              let cv = opaque(ov.assumptionIds || [], ctorBits[ci][1], ov.provenance, ov.labels);
              if (impSp) cv = Object.freeze(Object.assign({}, cv, { implicitProtoKey: impSp }));
              collected.push(cv);
            }
          }
          if ((cMask & JSON_CALLABLE_KIND.Method) !== 0) {
            collected.push(Object.freeze(Object.assign({}, jv, impSp
              ? { typeName: 'Function', implicitProtoKey: impSp }
              : { typeName: 'Function' })));
          }
        } else {
          collected.push(jv);
        }
      } else {
        collected.push(jv);
      }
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
  const isNumProp = /^-?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?$|^NaN$|^-?Infinity$/.test(propName);
  const isBoolProp = propName === 'true' || propName === 'false';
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
    if (v.kind === V.INTERVAL) {
      if (!isNumProp) continue;
      return false;
    }
    const isDefStr = v.kind === V.STR_PATTERN ||
      (v.kind === V.OPAQUE && (v.typeName === 'String' || v.typeName === 'string') &&
       !(v.typeNames && v.typeNames.size > 1));
    if (v.sanitizedFor && (v.sanitizedFor.has(effFact) || (isDefStr && v.sanitizedFor.has(strExcl)) ||
        (!isNumProp && !isBoolProp && v.sanitizedFor.has('num')))) {
      continue;
    }
    if (v.kind === V.STR_PATTERN || (v.kind === V.OPAQUE && v.strPattern)) {
      const sp = v.kind === V.STR_PATTERN ? (v.pattern || v) : v.strPattern;
      const pre = typeof sp.prefix === 'string' ? sp.prefix : '';
      const suf = typeof sp.suffix === 'string' ? sp.suffix : '';
      if (typeof sp.exactLength === 'number' && sp.exactLength !== propName.length) continue;
      if (typeof sp.minLength === 'number' && propName.length < sp.minLength) continue;
      if (typeof sp.maxLength === 'number' && propName.length > sp.maxLength) continue;
      if (propName.length < pre.length + suf.length) continue;
      if (pre.length > 0 && !propName.startsWith(pre)) continue;
      if (suf.length > 0 && !propName.endsWith(suf)) continue;
      return false;
    }
    if (v.kind === V.OPAQUE) {
      const isExcludedPrimType = (tn) => {
        if (tn === 'Symbol') return true;
        if (tn === 'Number' || tn === 'BigInt') return !isNumProp;
        if (tn === 'Boolean') return !isBoolProp;
        return false;
      };
      if (v.typeNames && v.typeNames.size > 0) {
        let allSafePrim = true;
        for (const tn of v.typeNames) {
          if (!isExcludedPrimType(tn)) {
            allSafePrim = false;
            break;
          }
        }
        if (allSafePrim) continue;
        return false;
      }
      if (isExcludedPrimType(v.typeName)) {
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
function dropOpaqueDynIdxMap(di, keepKey) {
  if (!di) return di;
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
  if (!hit) return di;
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
  return kept > 0 ? Object.freeze(next) : null;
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

function dynCoveredIdMayMatchVal(cid, objVal, smallerHeap) {
  if (!objVal || objVal.kind === V.BOTTOM) return false;
  const vs = disjunctVariants(objVal);
  const isPrim = cid.startsWith('prim:');
  const primName = isPrim ? cid.slice(5) : null;
  const isCtor = !isPrim && cid.startsWith('ctor:');
  const ctorName = isCtor ? cid.slice(5) : null;
  const isBm = !isPrim && !isCtor && cid.startsWith('bm:');
  const isFnJp = cid === 'fn:jp';
  const isJsonCov = cid === OPAQUE_JSON_COV_ID;
  const isJsonOrProtoCov = cid === OPAQUE_JSON_OR_PROTO_COV_ID;
  const isPlainObjCell = !isPrim && !isCtor && !isBm && !isFnJp && !isJsonCov && !isJsonOrProtoCov &&
    !cid.startsWith('builtin:') && smallerHeap && (() => {
      const c = overlayGet(smallerHeap, cid);
      return !!(c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array'));
    })();
  for (let i = 0; i < vs.length; i++) {
    const ov = vs[i];
    if (!ov || ov.kind === V.BOTTOM) continue;
    if (ov.kind === V.TOP) return true;
    if (ov.kind === V.CONCRETE && (ov.value === null || ov.value === undefined)) continue;
    const pw = primitiveWrapperOfVariant(ov);
    if (pw) {
      if (isPrim && pw === primName) return true;
      continue;
    }
    if (ov.kind === V.OBJECT) {
      if (ov.objId === cid) return true;
      continue;
    }
    if (ov.kind === V.CLOSURE) {
      if (ov.fnCell === cid) return true;
      continue;
    }
    if (ov.kind === V.BOUND_METHOD) {
      if (isBm && cid === 'bm:dom:bound:' + (ov.ownerType || '') + ':' + (ov.namespaceName || '') + ':' + (ov.methodName || '')) {
        return true;
      }
      continue;
    }
    if (ov.kind === V.OPAQUE) {
      if (ov.typeName && Object.prototype.hasOwnProperty.call(DYN_IDX_STD_CTORS, ov.typeName)) {
        if (isCtor && ov.typeName === ctorName) return true;
        continue;
      }
      if (isJsonCov && ov.jsonDecoded) return true;
      if (isJsonOrProtoCov && ov.jsonOrProto) return true;
      if (isFnJp && ov.jsonOrProto && ov.typeName === 'Function') return true;
      if (ov.typeName === 'Function' && !(ov.typeNames && ov.typeNames.size > 1)) {
        if (isPrim || isPlainObjCell) continue;
        return true;
      }
      return true;
    }
    return true;
  }
  return false;
}

function concreteKeyDynEntrySatisfied(dk, eb, smallerState, db, ignoreAssumptions) {
  if (!smallerState || !smallerState.regs || !smallerState.heap || !eb || !eb.val || eb.val.kind === V.BOTTOM) {
    return false;
  }
  if (eb.specialOnly || eb.aliasReg || (eb.sameValRegs && eb.sameValRegs.length > 0)) {
    return false;
  }
  const sep = dk.indexOf('\0');
  if (sep <= 2 || !dk.startsWith('r:')) return false;
  const kPart = dk.slice(sep + 1);
  if (!kPart.startsWith('r:')) return false;
  const oReg = dk.slice(2, sep);
  const kReg = kPart.slice(2);
  const kVal = overlayGet(smallerState.regs, kReg);
  if (!kVal || kVal.kind !== V.CONCRETE || typeof kVal.value !== 'string') return false;
  const ks = kVal.value;
  const oVal = overlayGet(smallerState.regs, oReg);
  if (!oVal || oVal.kind === V.BOTTOM) return true;
  const heap = smallerState.heap;
  const ovs = disjunctVariants(oVal);
  const valLeqEb = (v) => leq(v, eb.val, db, null, ignoreAssumptions);
  for (let i = 0; i < ovs.length; i++) {
    const ov = ovs[i];
    if (!ov || ov.kind === V.BOTTOM) continue;
    if (ov.kind === V.CONCRETE && (ov.value === null || ov.value === undefined)) continue;
    if (eb.partial && eb.coveredObjIds) {
      let covered = false;
      for (let ci = 0; ci < eb.coveredObjIds.length; ci++) {
        if (dynCoveredIdMayMatchVal(eb.coveredObjIds[ci], ov, heap)) { covered = true; break; }
      }
      if (!covered) continue;
    }
    if (ov.kind === V.OPAQUE && ov.typeName &&
        Object.prototype.hasOwnProperty.call(DYN_IDX_STD_CTORS, ov.typeName)) {
      const ctorName = DYN_IDX_STD_CTORS[ov.typeName];
      const gCell = overlayGet(heap, 'dom:global:' + ctorName);
      if (gCell) {
        if (cellHasAccessors(gCell) || gCell.protoUnknown || cellMeta(gCell, 'any') ||
            cellMeta(gCell, 'widened') || cellMeta(gCell, 'opaqueSource')) return false;
        const gcw = cellMeta(gCell, 'computedWrite');
        if (gcw && !keyValueExcludesProp(cellMeta(gCell, 'computedWriteKey'), ks, '!' + ks) && !valLeqEb(gcw)) {
          return false;
        }
        if (gCell.fields && Object.prototype.hasOwnProperty.call(gCell.fields, ks)) {
          if (!valLeqEb(gCell.fields[ks])) return false;
          if (!(gCell.maybeAbsentFields && gCell.maybeAbsentFields.has(ks))) continue;
        }
      }
      if (ks === 'prototype') {
        if (!valLeqEb(objectRef('builtin:' + ctorName + '.prototype', null, null))) return false;
        continue;
      }
      if (ks === 'constructor') {
        const fp = overlayGet(heap, 'builtin:Function.prototype');
        if (fp) {
          if (cellHasAccessors(fp) || fp.protoUnknown || cellMeta(fp, 'any') || cellMeta(fp, 'widened')) return false;
          const fcw = cellMeta(fp, 'computedWrite');
          if (fcw && !keyValueExcludesProp(cellMeta(fp, 'computedWriteKey'), ks, '!' + ks) && !valLeqEb(fcw)) return false;
          if (fp.fields && Object.prototype.hasOwnProperty.call(fp.fields, ks) && !valLeqEb(fp.fields[ks])) return false;
        }
        if (!valLeqEb(opaque('GlobalFunctionCtor', null, null))) return false;
        continue;
      }
      return false;
    }
    if (ov.kind === V.OBJECT && ov.objId && !String(ov.objId).startsWith('builtin:')) {
      const cell = overlayGet(heap, ov.objId);
      if (!cell || (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) return false;
      if (cellHasAccessors(cell) || cell.protoUnknown || cellMeta(cell, 'opaqueSource') ||
          cellMeta(cell, 'any') || cellMeta(cell, 'widened')) return false;
      const cw = cellMeta(cell, 'computedWrite');
      if (cw && !keyValueExcludesProp(cellMeta(cell, 'computedWriteKey'), ks, '!' + ks) && !valLeqEb(cw)) {
        return false;
      }
      if (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, ks)) {
        if (!valLeqEb(cell.fields[ks])) return false;
        if (!(cell.maybeAbsentFields && cell.maybeAbsentFields.has(ks))) continue;
      }
      if (cell.nullProto) {
        if (!valLeqEb(concrete(undefined, undefined, null))) return false;
        continue;
      }
      const ps = cellProtos(cell);
      for (let pi = 0; pi < ps.length; pi++) {
        if (ps[pi] !== 'builtin:Object.prototype' && ps[pi] !== 'builtin:Array.prototype') return false;
      }
      const protoIds = cell.kind === 'Array'
        ? ['builtin:Array.prototype', 'builtin:Object.prototype']
        : ['builtin:Object.prototype'];
      let protoHasDefinite = false;
      for (let pi = 0; pi < protoIds.length; pi++) {
        const pc = overlayGet(heap, protoIds[pi]);
        if (!pc) continue;
        if (cellHasAccessors(pc) || pc.protoUnknown || cellMeta(pc, 'opaqueSource') ||
            cellMeta(pc, 'any') || cellMeta(pc, 'widened')) return false;
        const pcw = cellMeta(pc, 'computedWrite');
        if (pcw && !keyValueExcludesProp(cellMeta(pc, 'computedWriteKey'), ks, '!' + ks) && !valLeqEb(pcw)) {
          return false;
        }
        if (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, ks)) {
          if (!valLeqEb(pc.fields[ks])) return false;
          if (!(pc.maybeAbsentFields && pc.maybeAbsentFields.has(ks))) {
            protoHasDefinite = true;
            break;
          }
        }
      }
      if (protoHasDefinite) continue;
      if (ks === 'constructor') {
        const ctorTn = cell.kind === 'Array' ? 'GlobalArrayCtor' : 'GlobalObjectCtor';
        if (!valLeqEb(opaque(ctorTn, null, null))) return false;
        continue;
      }
      if (ks === 'prototype') {
        if (!valLeqEb(concrete(undefined, undefined, null))) return false;
        continue;
      }
      return false;
    }
    return false;
  }
  return true;
}

function dynIdxLeq(smaller, bigger, db, ignoreAssumptions, smallerState) {
  if (!bigger) return true;
  if (smaller === bigger) return true;
  for (const k in bigger) {
    const eb = bigger[k];
    if (!smaller || !Object.prototype.hasOwnProperty.call(smaller, k)) {
      if (concreteKeyDynEntrySatisfied(k, eb, smallerState, db, ignoreAssumptions)) continue;
      return false;
    }
    const es = smaller[k];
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
    // When `!es.partial`, `es` unconditionally bounds `o[k] ∈ γ(es.val)` for
    // every non-throwing concrete receiver of `smaller`, so `eb`'s per-receiver
    // guard `o ∈ eb.coveredObjIds ⇒ o[k] ∈ γ(eb.val)` is already implied once
    // `es.val ⊑ eb.val` — even when `bigger` added new receiver variants to
    // `eb.coveredObjIds` that do not exist in `smaller`.
    // When `es.partial` is true and `smallerState` is available, any id in
    // `eb.coveredObjIds` that cannot match any receiver variant of `smallerState`
    // is vacuously satisfied.
    if (eb.coveredObjIds && es.partial) {
      if (!es.coveredObjIds) return false;
      let smallerObjVal = undefined;
      for (let i = 0; i < eb.coveredObjIds.length; i++) {
        const cid = eb.coveredObjIds[i];
        if (es.coveredObjIds.indexOf(cid) !== -1) continue;
        if (smallerObjVal === undefined) {
          if (smallerState && smallerState.regs && k.startsWith('r:')) {
            const sep = k.indexOf('\0');
            smallerObjVal = sep > 2 ? (overlayGet(smallerState.regs, k.slice(2, sep)) || null) : null;
          } else {
            smallerObjVal = null;
          }
        }
        if (!smallerObjVal || dynCoveredIdMayMatchVal(cid, smallerObjVal, smallerState && smallerState.heap)) {
          return false;
        }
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
      if (has2) {
        if (ctx && ctx.walk && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(k)) {
          if (!ctx.walk.entryDynIdxHitKeys) ctx.walk.entryDynIdxHitKeys = new Set();
          ctx.walk.entryDynIdxHitKeys.add(k);
        }
        return true;
      }
    }
  }
  return false;
}

function findSpecialStableDynKeys(state, r1, r2, ctx) {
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
    if (ctx && ctx.walk && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(dk)) {
      if (!ctx.walk.entryDynIdxHitKeys) ctx.walk.entryDynIdxHitKeys = new Set();
      ctx.walk.entryDynIdxHitKeys.add(dk);
    }
    if (!hits) hits = [];
    hits.push({ keyReg, protoStable, ctorStable, stableProps });
  }
  return hits;
}

function matchesDynPart(part, use) {
  if (!use || !part) return true;
  if (part.startsWith('r:')) return use.regs.has(part.slice(2));
  if (part.startsWith('c:')) return !!use.mayBeCell;
  if (part.startsWith('p:') || part.startsWith('rp:')) {
    const colon = part.lastIndexOf(':');
    if (colon === -1) return true;
    return use.props.has(part.slice(colon + 1));
  }
  return true;
}

function valHasImplicitProtoKey(val) {
  if (!val || val.kind === V.BOTTOM) return false;
  if (val.implicitProtoKey) return true;
  if (val.kind === V.DISJUNCT && Array.isArray(val.variants)) {
    for (let i = 0; i < val.variants.length; i++) {
      const vv = val.variants[i];
      if (vv && vv.implicitProtoKey) return true;
    }
  }
  return false;
}

function hasOpaqueJsonCoveredId(e) {
  const cov = e && e.coveredObjIds;
  if (!cov || cov.length === 0) return false;
  for (let i = 0; i < cov.length; i++) {
    if (cov[i] === OPAQUE_JSON_COV_ID || cov[i] === OPAQUE_JSON_OR_PROTO_COV_ID) return true;
  }
  return false;
}

function isSinglePlainCoveredObj(e) {
  if (!e || !Array.isArray(e.coveredObjIds) || e.coveredObjIds.length !== 1) return false;
  const cid = e.coveredObjIds[0];
  return typeof cid === 'string' && !cid.startsWith('prim:') && !cid.startsWith('ctor:') &&
    !cid.startsWith('bm:') && cid !== 'fn:jp' &&
    cid !== OPAQUE_JSON_COV_ID && cid !== OPAQUE_JSON_OR_PROTO_COV_ID;
}

function pruneDeadDynIdx(dynIdx, liveRegs, paramRegs, blockRel, stateRegs) {
  if (!dynIdx) return null;
  let next = null;
  let kept = 0;
  for (const dk in dynIdx) {
    const e = dynIdx[dk];
    if (!e) {
      if (!next) {
        next = Object.create(null);
        for (const pk in dynIdx) {
          if (pk === dk) break;
          next[pk] = dynIdx[pk];
          kept++;
        }
      }
      continue;
    }
    const isKeptReg = (r) => !!((liveRegs && liveRegs.has(r)) || (paramRegs && paramRegs.has(r)));
    let allRegsLiveOrParam = true;
    if (e.regs && e.regs.length > 0) {
      for (let ri = 0; ri < e.regs.length; ri++) {
        if (!isKeptReg(e.regs[ri])) { allRegsLiveOrParam = false; break; }
      }
    }
    let liveSameCount = 0;
    let paramSameCount = 0;
    let hasDeadAlias = false;
    let hasDeadSame = false;
    let hasCallArgSameReg = false;
    let hasCorrValSameReg = false;
    let hasPhiSrcSameReg = false;
    let hasImplicitProtoSameReg = false;
    const checkLiveSameRole = (sr) => {
      if (!blockRel) return;
      if (!hasCallArgSameReg && blockRel.callArgRegs.has(sr)) hasCallArgSameReg = true;
      if (!hasCorrValSameReg && blockRel.corrValRegs.has(sr)) hasCorrValSameReg = true;
      if (!hasPhiSrcSameReg && blockRel.phiSrcRegs.has(sr)) hasPhiSrcSameReg = true;
      if (!hasImplicitProtoSameReg) {
        if (!stateRegs || valHasImplicitProtoKey(overlayGet(stateRegs, sr))) {
          hasImplicitProtoSameReg = true;
        }
      }
    };
    const rawAlias = (!e.partial && e.aliasReg != null) ? e.aliasReg : null;
    if (rawAlias != null) {
      const aLive = !!(liveRegs && liveRegs.has(rawAlias));
      const aParam = !!(paramRegs && paramRegs.has(rawAlias));
      if (aLive) {
        liveSameCount++;
        checkLiveSameRole(rawAlias);
      }
      if (aParam) paramSameCount++;
      if (!aLive && !aParam) hasDeadAlias = true;
    }
    if (e.sameValRegs && e.sameValRegs.length > 0) {
      for (let si = 0; si < e.sameValRegs.length; si++) {
        const sr = e.sameValRegs[si];
        if (sr === rawAlias) continue;
        const sLive = !!(liveRegs && liveRegs.has(sr));
        const sParam = !!(paramRegs && paramRegs.has(sr));
        if (sLive) {
          liveSameCount++;
          checkLiveSameRole(sr);
        }
        if (sParam) paramSameCount++;
        if (!sLive && !sParam) hasDeadSame = true;
      }
    }
    let keep = allRegsLiveOrParam;
    if (!keep) {
      if ((!e.partial || e.specialOnly) && liveSameCount >= 2) {
        keep = true;
      } else if (!e.partial && !e.specialOnly && Array.isArray(e.coveredObjIds) && e.coveredObjIds.length === 1 &&
          (paramSameCount > 0 || (liveSameCount >= 1 && (hasCorrValSameReg || hasCallArgSameReg || hasPhiSrcSameReg)))) {
        const sep = dk.indexOf('\0');
        if (sep !== -1) {
          const kp = dk.slice(sep + 1);
          const keyLiveOrRebindable = kp.startsWith('c:') || kp.startsWith('p:') ||
            kp.startsWith('rp:') ||
            (kp.startsWith('r:') && (
              (paramSameCount > 0 && !!(paramRegs && paramRegs.has(kp.slice(2)))) ||
              (liveSameCount >= 1 && (hasCorrValSameReg || hasCallArgSameReg || hasPhiSrcSameReg) &&
                !!(liveRegs && liveRegs.has(kp.slice(2))))
            ));
          if (keyLiveOrRebindable) {
            keep = true;
          }
        }
      }
    }
    if (keep && e.specialOnly && liveSameCount === 0 && paramSameCount === 0) {
      keep = false;
    }
    if (keep && blockRel) {
      const sep = dk.indexOf('\0');
      if (sep !== -1) {
        const objPart = dk.slice(0, sep);
        const keyPart = dk.slice(sep + 1);
        let needed = false;
        if (keyPart.startsWith('lit:') || objPart.startsWith('own:')) {
          needed = true;
        } else if (rawAlias != null && liveRegs && liveRegs.has(rawAlias)) {
          needed = true;
        } else if ((!e.partial || e.specialOnly) && liveSameCount >= 2) {
          needed = true;
        } else if (matchesDynPart(objPart, blockRel.idxObj) && matchesDynPart(keyPart, blockRel.idxKey)) {
          needed = true;
        } else if (!e.partial && !e.specialOnly && hasCorrValSameReg && matchesDynPart(keyPart, blockRel.corrKey)) {
          needed = true;
        } else if ((!e.partial || e.specialOnly) && hasPhiSrcSameReg) {
          needed = true;
        } else if ((!e.partial || e.specialOnly) && hasCallArgSameReg) {
          needed = true;
        } else if ((!e.partial || e.specialOnly) && liveSameCount >= 1 &&
            keyPart.startsWith('r:') && blockRel.branchKeyRegs.has(keyPart.slice(2)) &&
            (hasImplicitProtoSameReg || valHasImplicitProtoKey(e.val))) {
          needed = true;
        } else if (!hasOpaqueJsonCoveredId(e)) {
          if (blockRel.canReachCall) {
            const isCallPart = (p) => p.startsWith('c:') || p.startsWith('p:') ||
              p.startsWith('rp:') || (p.startsWith('r:') && blockRel.callArgRegs.has(p.slice(2)));
            if (isCallPart(keyPart) && (!e.specialOnly || hasCallArgSameReg) &&
                (isCallPart(objPart) || (!e.partial && !e.specialOnly && hasCallArgSameReg && isSinglePlainCoveredObj(e)))) {
              needed = true;
            }
          }
          if (!needed && blockRel.canReachReturn && paramRegs) {
            const isRetPart = (p) => p.startsWith('c:') || p.startsWith('p:') ||
              p.startsWith('rp:this:') || (p.startsWith('r:') && paramRegs.has(p.slice(2)));
            if (isRetPart(keyPart) && (!e.specialOnly || paramSameCount > 0) &&
                (isRetPart(objPart) || (!e.partial && !e.specialOnly && paramSameCount > 0 && isSinglePlainCoveredObj(e)))) {
              needed = true;
            }
          }
        }
        if (!needed) keep = false;
      }
    }
    let outEntry = e;
    if (keep && (hasDeadAlias || hasDeadSame)) {
      const nextAlias = (e.aliasReg != null && isKeptReg(e.aliasReg)) ? e.aliasReg : null;
      let nextSame = null;
      if (e.sameValRegs && e.sameValRegs.length > 0) {
        const arr = [];
        for (let si = 0; si < e.sameValRegs.length; si++) {
          const sr = e.sameValRegs[si];
          if (isKeptReg(sr)) arr.push(sr);
        }
        if (arr.length > 0) nextSame = Object.freeze(arr);
      }
      if (e.specialOnly && !nextSame) {
        keep = false;
      } else {
        outEntry = Object.freeze(Object.assign({}, e, {
          aliasReg: nextAlias,
          sameValRegs: nextSame,
        }));
      }
    }
    if (!keep || outEntry !== e) {
      if (!next) {
        next = Object.create(null);
        for (const pk in dynIdx) {
          if (pk === dk) break;
          next[pk] = dynIdx[pk];
          kept++;
        }
      }
      if (keep) {
        next[dk] = outEntry;
        kept++;
      }
    } else if (next) {
      next[dk] = e;
      kept++;
    }
  }
  if (!next) return dynIdx;
  return kept > 0 ? Object.freeze(next) : null;
}

function builtinCoercionUntampered(ctx, state) {
  if (ctx && ctx.tamper) {
    if (ctx.tamper.builtinProtoTouched) return false;
    if (ctx.tamper.methodNames && (
        ctx.tamper.methodNames.has('toString') ||
        ctx.tamper.methodNames.has('valueOf') ||
        ctx.tamper.methodNames.has('join') ||
        ctx.tamper.methodNames.has('Symbol.toPrimitive'))) {
      return false;
    }
  }
  if (state && state.heap) {
    const protos = ['builtin:Object.prototype', 'builtin:Array.prototype'];
    for (let i = 0; i < protos.length; i++) {
      const pc = overlayGet(state.heap, protos[i]);
      if (!pc) continue;
      if (cellMeta(pc, 'any') || cellMeta(pc, 'widened') ||
          cellMeta(pc, 'opaqueSource') || cellMeta(pc, 'hasDeletedProp') ||
          cellMeta(pc, 'symToPrimitive') || cellMeta(pc, 'computedWrite')) {
        return false;
      }
      if ((pc.fields && (Object.prototype.hasOwnProperty.call(pc.fields, 'toString') ||
          Object.prototype.hasOwnProperty.call(pc.fields, 'valueOf') ||
          Object.prototype.hasOwnProperty.call(pc.fields, 'join'))) ||
          (pc.getters && (Object.prototype.hasOwnProperty.call(pc.getters, 'toString') ||
          Object.prototype.hasOwnProperty.call(pc.getters, 'valueOf') ||
          Object.prototype.hasOwnProperty.call(pc.getters, 'join')))) {
        return false;
      }
    }
  }
  return true;
}

// ECMA-262 §7.1.19 ToPropertyKey vs §22.1.1.1 String(x):
// Returns true iff every concrete value represented by `val` has a pure,
// deterministic `String(x)` equal to `ToPropertyKey(x)` (or is a Symbol, which
// never matches string keys `'__proto__'`, `'constructor'`, `'prototype'`).
function isCoercionPureKey(ctx, state, val) {
  if (!val || val.kind === V.BOTTOM) return false;
  let untampered = null;
  const checkUntampered = () => {
    if (untampered === null) untampered = builtinCoercionUntampered(ctx, state);
    return untampered;
  };
  const jsonClean = !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropCallableWritten || ctx.opaque.jsonTreeMutated));
  const seenObj = new Set();
  const work = [val];
  let sawAny = false;
  while (work.length > 0) {
    const cur = work.pop();
    if (!cur || cur.kind === V.BOTTOM) continue;
    const vs = disjunctVariants(cur);
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === V.BOTTOM) continue;
      sawAny = true;
      if (vv.kind === V.CONCRETE) {
        if (vv.value === null || typeof vv.value !== 'object') continue;
        return false;
      }
      if (vv.kind === V.INTERVAL || vv.kind === V.STR_PATTERN) continue;
      if (vv.kind === V.ONE_OF) {
        if (Array.isArray(vv.values) && vv.values.length > 0 &&
            vv.values.every(x => x === null || typeof x !== 'object')) {
          continue;
        }
        return false;
      }
      if (vv.kind === V.OPAQUE) {
        const isSafePrimName = (tn) => tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol';
        if (vv.typeNames && vv.typeNames.size > 0) {
          let allPrim = true;
          for (const tn of vv.typeNames) {
            if (!isSafePrimName(tn)) { allPrim = false; break; }
          }
          if (allPrim) continue;
        } else if (isSafePrimName(vv.typeName)) {
          continue;
        }
        if (vv.jsonDecoded && jsonClean && checkUntampered()) continue;
        return false;
      }
      if (vv.kind === V.OBJECT && vv.objId && state && state.heap) {
        if (!checkUntampered()) return false;
        if (seenObj.has(vv.objId)) continue;
        seenObj.add(vv.objId);
        const cell = overlayGet(state.heap, vv.objId);
        if (!cell || (cell.kind !== 'Object' && cell.kind !== 'object' && cell.kind !== 'Array')) return false;
        if (cell.protoUnknown || cell.nullProto ||
            cellMeta(cell, 'opaqueSource') || cellMeta(cell, 'any') ||
            cellMeta(cell, 'widened') || cellMeta(cell, 'symToPrimitive') ||
            cellMeta(cell, 'computedWrite')) {
          return false;
        }
        const protos = cellProtos(cell);
        if (protos.some(p => p !== 'builtin:Object.prototype' && p !== 'builtin:Array.prototype')) return false;
        if ((cell.fields && (Object.prototype.hasOwnProperty.call(cell.fields, 'toString') ||
            Object.prototype.hasOwnProperty.call(cell.fields, 'valueOf') ||
            Object.prototype.hasOwnProperty.call(cell.fields, 'join'))) ||
            (cell.getters && (Object.prototype.hasOwnProperty.call(cell.getters, 'toString') ||
            Object.prototype.hasOwnProperty.call(cell.getters, 'valueOf') ||
            Object.prototype.hasOwnProperty.call(cell.getters, 'join')))) {
          return false;
        }
        if (cell.kind === 'Array' && cell.fields) {
          for (const fk in cell.fields) {
            if (fk === 'length') continue;
            work.push(cell.fields[fk]);
          }
        }
        continue;
      }
      return false;
    }
  }
  return sawAny;
}

module.exports = {
  OPAQUE_JSON_COV_ID,
  OPAQUE_JSON_OR_PROTO_COV_ID,
  DYN_IDX_RET_REG,
  isCoercionPureKey,
  DYN_IDX_STD_CTORS,
  keyValueExcludesProp,
  dynIdxKeyAndMeta,
  collectOwnObjectValues,
  invalidateDynIdxForObj,
  invalidateDynIdxForHeap,
  dropOpaqueDynIdxMap,
  invalidateDynIdxForReg,
  joinDynIdx,
  dynIdxLeq,
  concreteKeyDynEntrySatisfied,
  sameDynIdxKeys,
  areSameValueRegs,
  findSpecialStableDynKeys,
  pruneDeadDynIdx,
};

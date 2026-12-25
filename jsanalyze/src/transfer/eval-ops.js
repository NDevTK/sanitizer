// transfer/eval-ops.js — Expression, operator, key-enumeration, ToPrimitive,
// instanceof, URLSearchParams serialization, and custom-iterable evaluation.
//
// Extracted from `src/transfer.js` and wired via the shared frozen
// `TransferRegistry` view (`deps`). Strictly iterative; zero catch clauses.

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const GEN = require('../generations.js');
const RX = require('../regex.js');
const SMT = require('../smt.js');
const TDB = require('../typedb.js');
const TF = require('../taint-facts.js');
const { REASONS } = require('../assumptions.js');
const { computeBinOp, binOpThrowInfo, isStringLikeValue } = require('./operators.js');
const { getFunctionById, siteObjId, classProtoParentId, intrinsicDefaultParentId } = require('./primitives.js');
const { cwKeyCouldMatchProp, cellSpecialCwForProp } = require('./props/helpers.js');
const { checkBudget } = require('../pipeline/context.js');

const { OBJECT_PROTO_KEYS } = D;

function createEvalOps(deps) {
  const {
    ERROR_CTORS,
    DEFAULT_ITERATOR_METHOD,
    hasOwn,
    dbType,
    mergeLabelSets,
    unwrapPromiseValue,
    markMayThrow,
    markDefiniteThrow,
    instrLoc,
    raiseGeneratorThrow,
    domCellRead,
    extractValueFormula,
    builtinProtoChain,
    builtinProtoId,
    builtinInstanceTypeOfCtor,
    propLookupForVariant,
    knownBuiltinCtorProps,
    getFnProtoKeys,
    boundMethodCellKey,
    strPatternOfKey,
    strPatternMatches,
    strPatternsCouldOverlap,
    resolveProxyChain,
    invokeCalleeValue,
    isArrayCell,
    inspectArrayCell,
    isSetCell,
    isGeneratorCell,
    isMapCell,
    collectSetElements,
    collectMapEntries,
    allocArrayFromValues,
  } = deps;

  // ECMA-262 §17 / §14.7.5.6: standard built-in constructors have no built-in
  // enumerable own properties and define an own non-configurable, non-enumerable
  // `prototype` property that permanently shadows any inherited `prototype` key.
  const BUILTIN_CTOR_GLOBAL_NAMES = Object.freeze({
    GlobalObjectCtor: 'Object',
    GlobalArrayCtor: 'Array',
    GlobalFunctionCtor: 'Function',
    GlobalStringCtor: 'String',
    GlobalNumber: 'Number',
    GlobalBoolean: 'Boolean',
    GlobalRegExpCtor: 'RegExp',
    GlobalDateCtor: 'Date',
    GlobalErrorCtor: 'Error',
    GlobalPromiseCtor: 'Promise',
    GlobalMapCtor: 'Map',
    GlobalSetCtor: 'Set',
    GlobalWeakMapCtor: 'WeakMap',
    GlobalWeakSetCtor: 'WeakSet',
    GlobalSymbolCtor: 'Symbol',
    GlobalBigIntCtor: 'BigInt',
  });

  function extractExactOwnObjectKeys(state, objVal, opts) {
    if (!objVal || !state.heap) return null;
    const includeNonEnum = !!(opts && opts.includeNonEnum);
    const variants = D.disjunctVariants(objVal);
    if (variants.length !== 1) return null;
    const v = variants[0];
    if (v.kind === D.V.CONCRETE) {
      if (v.value === null || v.value === undefined ||
          typeof v.value === 'boolean' || typeof v.value === 'number' || typeof v.value === 'bigint') {
        return { keys: [], nullProto: false, isArray: false, isFn: false, cell: null };
      }
      if (typeof v.value === 'string') {
        const sk = [];
        for (let i = 0; i < v.value.length; i++) sk.push(String(i));
        return { keys: sk, nullProto: true, isArray: v.value.length > 64, isFn: false, cell: null };
      }
      return null;
    }
    if (v.kind === D.V.INTERVAL ||
        (v.kind === D.V.OPAQUE && (v.typeName === 'Boolean' || v.typeName === 'Number'))) {
      return { keys: [], nullProto: false, isArray: false, isFn: false, cell: null };
    }
    let cellId = null;
    let isBuiltinCtor = false;
    let isFn = !!(v.kind === D.V.CLOSURE || v.boundCall);
    if (v.kind === D.V.OBJECT && v.objId) cellId = v.objId;
    else if (isFn && v.fnCell) cellId = v.fnCell;
    else if (!includeNonEnum && v.kind === D.V.OPAQUE && !v.typeNames &&
             v.typeName && hasOwn(BUILTIN_CTOR_GLOBAL_NAMES, v.typeName)) {
      cellId = 'dom:global:' + BUILTIN_CTOR_GLOBAL_NAMES[v.typeName];
      isBuiltinCtor = true;
      isFn = true;
    } else return null;
    const isUserCtorProto = v.kind === D.V.OBJECT && typeof cellId === 'string' &&
      cellId.endsWith(':proto') && (cellId.startsWith('O:fn:') || cellId.startsWith('O:cls:'));
    const cell = D.overlayGet(state.heap, cellId);
    if (!cell || !cell.fields) {
      if (v.kind === D.V.CLOSURE || isBuiltinCtor) {
        if (cell && (cell.kind === 'Proxy' || cell.protoUnknown ||
            D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') ||
            D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite'))) {
          return null;
        }
        return {
          keys: [],
          nullProto: !!(cell && cell.nullProto && !cell.protoUnknown),
          isArray: false,
          isFn: true,
          proto: cell ? cell.proto : undefined,
          protos: cell ? D.cellProtos(cell) : undefined,
          protoUnknown: !!(cell && cell.protoUnknown),
          shadowedNonEnum: isBuiltinCtor ? ['prototype'] : null,
          cell: cell || null,
        };
      }
      // ECMA-262 §10.2.5 MakeConstructor: an unmaterialized ordinary constructor
      // `.prototype` object inherits from `%Object.prototype%` and has a single
      // non-enumerable own data property `constructor`.
      if (isUserCtorProto && !cell) {
        return {
          keys: includeNonEnum ? ['constructor'] : [],
          nullProto: false,
          isArray: false,
          isArguments: false,
          isFn: false,
          proto: undefined,
          protos: undefined,
          protoUnknown: false,
          maybeAbsentFields: null,
          cell: null,
        };
      }
      return null;
    }
    if (cell.kind === 'Proxy') return null;
    if (v.kind === D.V.OBJECT && cell.kind !== 'object' && cell.kind !== 'Object' &&
        cell.kind !== 'Array' && cell.kind !== 'Arguments') return null;
    if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') || D.cellMeta(cell, 'urlParamsBacked') ||
        D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'computedWrite')) return null;
    const fields = cell.fields;
    const keys = [];
    const seen = new Set();
    for (const k in fields) {
      if (k === 'length' && (cell.kind === 'Array' || cell.kind === 'Arguments') && !includeNonEnum) continue;
      if (isBuiltinCtor && k === 'prototype' && !includeNonEnum) continue;
      if (!includeNonEnum && cell.nonEnum && cell.nonEnum.has(k)) continue;
      seen.add(k);
      keys.push(k);
    }
    if (cell.getters) {
      for (const k in cell.getters) {
        if (seen.has(k) || (isBuiltinCtor && k === 'prototype' && !includeNonEnum) ||
            (!includeNonEnum && cell.nonEnum && cell.nonEnum.has(k))) continue;
        seen.add(k);
        keys.push(k);
      }
    }
    if (cell.setters) {
      for (const k in cell.setters) {
        if (seen.has(k) || (isBuiltinCtor && k === 'prototype' && !includeNonEnum) ||
            (!includeNonEnum && cell.nonEnum && cell.nonEnum.has(k))) continue;
        seen.add(k);
        keys.push(k);
      }
    }
    let maybeAbsentFields = cell.maybeAbsentFields || null;
    if (isUserCtorProto && includeNonEnum && !seen.has('constructor')) {
      seen.add('constructor');
      keys.push('constructor');
      if (D.cellMeta(cell, 'hasDeletedProp')) {
        const nextMa = maybeAbsentFields ? new Set(maybeAbsentFields) : new Set();
        nextMa.add('constructor');
        maybeAbsentFields = nextMa;
      }
    }
    const isNullProto = !!(cell.nullProto && !cell.protoUnknown);
    const protos = D.cellProtos(cell);
    return {
      keys,
      nullProto: isNullProto,
      isArray: cell.kind === 'Array',
      isArguments: cell.kind === 'Arguments',
      isFn,
      proto: cell.proto,
      protos,
      protoUnknown: !!cell.protoUnknown,
      maybeAbsentFields,
      shadowedNonEnum: isBuiltinCtor ? ['prototype'] : null,
      cell,
    };
  }

  // forInKeys — what `for (k in o)` enumerates: the object's own
  // enumerable keys, then those of each object on its prototype chain
  // (`Object.create(proto)`, `F.prototype.x = …`, mutated `Object.prototype`),
  // each name once. Returns null when any link of the chain is not exactly known.
  function forInKeys(state, v) {
    if (v && v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
      let first = null;
      let allSame = true;
      let allNullProto = true;
      const distinctLists = [];
      const seenSig = new Set();
      for (let i = 0; i < v.variants.length; i++) {
        const vv = v.variants[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        const info = forInKeysSingle(state, vv);
        if (!info) return null;
        if (!info.nullProto) allNullProto = false;
        const sig = (info.isArray ? '1:' : '0:') + info.keys.join('\0');
        if (!seenSig.has(sig)) {
          seenSig.add(sig);
          distinctLists.push({ keys: info.keys, isArray: !!info.isArray });
        }
        if (!first) {
          first = info;
        } else if (allSame) {
          if (!!info.isArray !== !!first.isArray || info.keys.length !== first.keys.length) {
            allSame = false;
          } else {
            for (let ki = 0; ki < first.keys.length; ki++) {
              if (info.keys[ki] !== first.keys[ki]) { allSame = false; break; }
            }
          }
        }
      }
      if (!first) return null;
      if (allSame || distinctLists.length === 1) {
        return { keys: first.keys, nullProto: allNullProto, isArray: first.isArray, proto: undefined, protos: undefined };
      }
      return { keyLists: distinctLists, nullProto: allNullProto, isArray: false, proto: undefined, protos: undefined };
    }
    return forInKeysSingle(state, v);
  }

  function forInKeysSingle(state, v) {
    const own = extractExactOwnObjectKeys(state, v);
    if (!own) return null;
    if (own.protoUnknown) return null;
    if (own.nullProto) return own;
    const keys = own.keys.slice();
    const seenKeys = new Set(keys);
    // ECMA-262 §14.7.5.6 step 6: own non-enumerable properties (such as
    // standard built-in constructor `.prototype` or `nonEnum` keys) are added
    // to `visited` and shadow enumerable properties of the same name on prototypes.
    if (own.shadowedNonEnum) {
      for (let si = 0; si < own.shadowedNonEnum.length; si++) seenKeys.add(own.shadowedNonEnum[si]);
    }
    if (own.cell && own.cell.nonEnum) {
      for (const nek of own.cell.nonEnum) seenKeys.add(nek);
    }
    const seenCells = new Set();
    const work = [];
    let endsAtNull = false;
    if (own.protos && own.protos.length > 0) {
      endsAtNull = true;
      for (let i = 0; i < own.protos.length; i++) {
        const p = own.protos[i];
        if (typeof p === 'string') work.push(p);
        else if (p !== null) endsAtNull = false;
      }
    }
    while (work.length > 0) {
      const protoId = work.pop();
      if (seenCells.has(protoId)) continue;
      seenCells.add(protoId);
      const pc = D.overlayGet(state.heap, protoId);
      if (!pc) {
        if (!protoId.startsWith('builtin:')) endsAtNull = false;
        continue;
      }
      const inherited = extractExactOwnObjectKeys(state, D.objectRef(protoId, 'Object', null));
      if (!inherited || inherited.protoUnknown) return null;
      for (const k of inherited.keys) {
        if (!seenKeys.has(k)) { seenKeys.add(k); keys.push(k); }
      }
      if (inherited.cell && inherited.cell.nonEnum) {
        for (const nek of inherited.cell.nonEnum) seenKeys.add(nek);
      }
      if (inherited.nullProto) continue;
      if (!inherited.protos || inherited.protos.length === 0) {
        if (!protoId.startsWith('builtin:')) endsAtNull = false;
        continue;
      }
      for (let i = 0; i < inherited.protos.length; i++) {
        const np = inherited.protos[i];
        if (typeof np === 'string' && !seenCells.has(np)) {
          work.push(np);
        } else if (np !== null) {
          endsAtNull = false;
        }
      }
    }
    // Include any enumerable properties written onto built-in prototypes
    // (`Object.prototype.x = 1`, `Array.prototype.x = 1`, `Function.prototype.x = 1`).
    if (!endsAtNull) {
      const builtinIds = own.isFn
        ? ['builtin:Function.prototype', 'builtin:Object.prototype']
        : (own.isArray ? ['builtin:Array.prototype', 'builtin:Object.prototype'] : ['builtin:Object.prototype']);
      for (let bi = 0; bi < builtinIds.length; bi++) {
        const bid = builtinIds[bi];
        if (seenCells.has(bid)) continue;
        const bc = D.overlayGet(state.heap, bid);
        if (!bc) continue;
        const bInfo = extractExactOwnObjectKeys(state, D.objectRef(bid, 'Object', null));
        if (!bInfo) return null;
        for (const k of bInfo.keys) {
          if (!seenKeys.has(k)) { seenKeys.add(k); keys.push(k); }
        }
        if (bInfo.cell && bInfo.cell.nonEnum) {
          for (const nek of bInfo.cell.nonEnum) seenKeys.add(nek);
        }
      }
    }
    return { keys, nullProto: false, isArray: own.isArray, proto: own.proto, protos: own.protos };
  }

  function collectProtoChainKeys(state, startProtos) {
    if (!startProtos || startProtos.length === 0 || !state || !state.heap) {
      return { keys: [], endsAtNull: false, protoUnknown: false, hasMaybeAbsent: false };
    }
    const keys = [];
    const seenKey = new Set();
    const visited = new Set();
    const work = [];
    let allEndAtNull = true;
    let protoUnknown = false;
    let hasMaybeAbsent = false;
    for (let i = 0; i < startProtos.length; i++) {
      const p = startProtos[i];
      if (typeof p === 'string') work.push(p);
      else if (p !== null) allEndAtNull = false;
    }
    while (work.length > 0) {
      const curId = work.pop();
      if (visited.has(curId)) continue;
      visited.add(curId);
      const c = D.overlayGet(state.heap, curId);
      if (!c) { allEndAtNull = false; continue; }
      if (c.kind === 'Proxy' || D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
          D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'opaqueSource')) return null;
      if (c.protoUnknown) { protoUnknown = true; allEndAtNull = false; }
      if (c.maybeAbsentFields && c.maybeAbsentFields.size > 0) hasMaybeAbsent = true;
      if (c.fields) {
        for (const k in c.fields) {
          if (!seenKey.has(k)) { seenKey.add(k); keys.push(k); }
        }
      }
      if (c.getters) {
        for (const k in c.getters) {
          if (!seenKey.has(k)) { seenKey.add(k); keys.push(k); }
        }
      }
      if (c.setters) {
        for (const k in c.setters) {
          if (!seenKey.has(k)) { seenKey.add(k); keys.push(k); }
        }
      }
      const nextProtos = D.cellProtos(c);
      if (nextProtos.length === 0 || c.protoUnknown) {
        if (!c.nullProto) allEndAtNull = false;
      }
      for (let i = 0; i < nextProtos.length; i++) {
        const np = nextProtos[i];
        if (typeof np === 'string' && !visited.has(np)) work.push(np);
      }
    }
    return { keys, endsAtNull: allEndAtNull && !protoUnknown, protoUnknown, hasMaybeAbsent };
  }

  // Membership of `ks` beyond the enumerable own keys already checked:
  // true / false when decidable, null when the engine cannot tell.
  function inheritedOrHiddenMember(state, db, objVal, info, ks) {
    const v = D.disjunctVariants(objVal)[0];
    if (!v) return null;
    const cellId = (v.kind === D.V.OBJECT && v.objId) ? v.objId
      : (((v.kind === D.V.CLOSURE || v.boundCall) && v.fnCell) ? v.fnCell : null);
    const cell = cellId ? D.overlayGet(state.heap, cellId) : null;
    if (cell) {
      if (cell.fields && hasOwn(cell.fields, ks)) return true;
      if (D.cellMapGet(cell, 'getters', ks) !== undefined ||
          D.cellMapGet(cell, 'setters', ks) !== undefined) {
        return true;
      }
    }
    if (info.protoUnknown) return null;
    if (info.nullProto) return false;
    const isFn = v.kind === D.V.CLOSURE || !!v.boundCall;
    if (isFn && ks === 'prototype') return true;
    const builtinType = isFn ? 'Function' : (info.isArray ? 'Array' : 'Object');
    const chain = builtinProtoChain(db, builtinType);
    for (let i = 0; i < chain.length; i++) {
      const pc = D.overlayGet(state.heap, builtinProtoId(chain[i]));
      if (pc && pc.fields && pc.fields[ks] !== undefined) return true;
      if (pc && (D.cellMapGet(pc, 'getters', ks) !== undefined || D.cellMapGet(pc, 'setters', ks) !== undefined)) {
        return true;
      }
      if (pc && (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'computedWrite'))) {
        return null;
      }
    }
    if (db && (TDB.lookupProp(db, builtinType, ks) || TDB.lookupMethod(db, builtinType, ks))) return true;
    if (ks === 'constructor') return true;
    // Object.prototype and Function.prototype are closed sets; so are
    // the index / length slots of a fully tracked array.
    if (builtinType !== 'Array') return false;
    const idx = Number(ks);
    if (ks === 'length' || (Number.isInteger(idx) && idx >= 0 && String(idx) === ks)) return false;
    return null;
  }

  function keyMayBeSymbol(kv, ctx) {
    if (!kv || kv.kind === D.V.BOTTOM) return false;
    const vars = D.disjunctVariants(kv);
    for (let i = 0; i < vars.length; i++) {
      const v = vars[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.TOP) return true;
      if (v.kind === D.V.OPAQUE) {
        if (v.typeName === 'Symbol') return true;
        if (!v.typeName && !v.jsonDecoded && !(v.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) return true;
      }
      if (v.kind === D.V.CONCRETE && typeof v.value === 'symbol') return true;
      if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.some(x => typeof x === 'symbol')) {
        return true;
      }
    }
    return false;
  }

  function cellHasSymbolStatus(cell, symName, cellId, ctx) {
    if (!cell) return 'no';
    if (D.cellMeta(cell, 'anySymbol')) return 'maybe';
    // ECMA-262 §6.1.7 + §23.1.3: String property keys and Symbol property keys
    // occupy disjoint spaces. Indexed-only kinds (including %Array.prototype%,
    // which is an Array exotic object) use `any`/`widened` metadata for numeric
    // indices, and a `computedWrite` whose `computedWriteKey` cannot evaluate
    // to a Symbol never creates a Symbol property.
    const isIndexedOnlyKind = cell.kind === 'Array' || cellId === 'builtin:Array.prototype' ||
      cell.kind === 'Arguments' || cell.kind === 'TypedArray' || cell.kind === 'String' ||
      cell.kind === 'Number' || cell.kind === 'Boolean';
    if (!isIndexedOnlyKind) {
      const anyV = D.cellMeta(cell, 'any');
      const osV = D.cellMeta(cell, 'opaqueSource');
      if (anyV) {
        const anyIsJsonOnly = !!(osV && anyV === osV &&
          D.disjunctVariants(osV).every(v => v && v.kind === D.V.OPAQUE && v.jsonDecoded));
        if (!anyIsJsonOnly) return 'maybe';
      }
      if (D.cellMeta(cell, 'widened')) return 'maybe';
    }
    if (D.cellMeta(cell, 'computedWrite')) {
      const cwKey = D.cellMeta(cell, 'computedWriteKey');
      if (!cwKey || keyMayBeSymbol(cwKey, ctx)) return 'maybe';
    }
    const maps = [cell.symbols, cell.symbolGetters, cell.symbolSetters];
    if (!symName || symName === 'any') {
      for (let i = 0; i < maps.length; i++) {
        const m = maps[i];
        if (!m) continue;
        for (const _k in m) return 'maybe';
      }
      return 'no';
    }
    for (let i = 0; i < maps.length; i++) {
      const m = maps[i];
      if (!m) continue;
      if (hasOwn(m, symName)) return 'yes';
    }
    for (let i = 0; i < maps.length; i++) {
      const m = maps[i];
      if (!m) continue;
      if (hasOwn(m, 'any')) return 'maybe';
    }
    return 'no';
  }

  function evalObjectHasKey(state, objVal, keyVal, includeProto, loc, db, ctx) {
    // ECMA-262 §13.10.1 (`in`) and §20.1.3.2 (`hasOwnProperty`) inspect the
    // Promise object itself (inheriting `Promise.prototype`), never its
    // fulfilled value; do not unwrap Promises here.
    const kv0 = keyVal;
    const obj0 = objVal;
    if (obj0 && obj0.kind === D.V.DISJUNCT && Array.isArray(obj0.variants) && obj0.variants.length > 0) {
      let sawTrue = false;
      let sawFalse = false;
      for (let vi = 0; vi < obj0.variants.length; vi++) {
        const v = obj0.variants[vi];
        if (!v || v.kind === D.V.BOTTOM) continue;
        // null/undefined receivers throw TypeError on both `in` and `hasOwnProperty`;
        // only non-nullish variants reach a normal boolean result.
        if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) continue;
        const vr = evalObjectHasKey(state, v, kv0, includeProto, loc, db, ctx);
        if (!vr || vr.kind !== D.V.CONCRETE || typeof vr.value !== 'boolean') {
          return null;
        }
        if (vr.value) sawTrue = true;
        else sawFalse = true;
        if (sawTrue && sawFalse) return null;
      }
      if (sawTrue && !sawFalse) return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
      if (sawFalse && !sawTrue) return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
      return null;
    }
    // Own-property check (`Object.prototype.hasOwnProperty` / `Object.hasOwn`)
    // on JS primitive values: numbers/booleans have zero own properties; strings
    // only have `'length'` and in-bounds integer indices `'0'..length-1`.
    if (!includeProto && obj0 && kv0 && kv0.kind === D.V.CONCRETE && kv0.value != null &&
        (typeof kv0.value === 'string' || typeof kv0.value === 'number' || typeof kv0.value === 'boolean')) {
      const ks0 = String(kv0.value);
      if (obj0.kind === D.V.CONCRETE) {
        if (typeof obj0.value === 'string') {
          const idx = Number(ks0);
          const has = ks0 === 'length' ||
            (Number.isInteger(idx) && idx >= 0 && idx < obj0.value.length && String(idx) === ks0);
          return D.withFormula(D.concrete(has, 'boolean', loc), SMT.mkConst(has));
        }
        if (typeof obj0.value === 'number' || typeof obj0.value === 'boolean' || typeof obj0.value === 'bigint') {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
      } else if (obj0.kind === D.V.INTERVAL ||
          (obj0.kind === D.V.OPAQUE && (obj0.typeName === 'Number' || obj0.typeName === 'Boolean'))) {
        return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
      } else if (obj0.kind === D.V.STR_PATTERN || (obj0.kind === D.V.OPAQUE && obj0.typeName === 'String')) {
        const idx = Number(ks0);
        const isIndex = Number.isInteger(idx) && idx >= 0 && String(idx) === ks0;
        if (ks0 === 'length') {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        if (!isIndex) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
      } else if (obj0.kind === D.V.OPAQUE && obj0.typeName === 'Array') {
        const idx = Number(ks0);
        const isArrIdx = Number.isInteger(idx) && idx >= 0 && idx < 4294967295 && String(idx) === ks0;
        if (ks0 === 'length') {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        if (!isArrIdx &&
            (obj0.jsonDecoded || (obj0.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) &&
            !(ctx && ctx.opaque.arrayNonIdxMutated)) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
      }
    }
    // TypeDB host object / builtin prototype property check (e.g. `"withCredentials" in xhr`,
    // `"addEventListener" in window`, `"call" in Function.prototype`).
    if (includeProto && db && obj0 && obj0.typeName &&
        (obj0.kind === D.V.OPAQUE || (obj0.kind === D.V.OBJECT && typeof obj0.objId === 'string' && obj0.objId.startsWith('builtin:')))) {
      if (kv0 && kv0.kind === D.V.CONCRETE && typeof kv0.value === 'string') {
        const ks0 = kv0.value;
        if (obj0.domCell) {
          const tracked = domCellRead(state, obj0.domCell, ks0);
          if (tracked) return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        if (TDB.lookupProp(db, obj0.typeName, ks0) || TDB.lookupMethod(db, obj0.typeName, ks0)) {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
      }
    }
    // ECMA-262 §13.10.1 / §20.1.3.2 / §20.1.2.13: standard own methods, `constructor`,
    // and `__proto__` on built-in prototypes (`"constructor" in String.prototype`,
    // `Object.hasOwn(Array.prototype, "push")`), unless a property was deleted on that prototype.
    if (db && db.types && obj0 && obj0.kind === D.V.OBJECT &&
        typeof obj0.objId === 'string' && obj0.objId.startsWith('builtin:') &&
        obj0.objId.endsWith('.prototype') &&
        kv0 && kv0.kind === D.V.CONCRETE && typeof kv0.value === 'string') {
      const pc = D.overlayGet(state.heap, obj0.objId);
      const protoType = obj0.objId.slice('builtin:'.length, -'.prototype'.length);
      const ks0 = kv0.value;
      if (!(pc && D.cellMeta(pc, 'hasDeletedProp'))) {
        const tDesc = db.types[protoType];
        if (ks0 === 'constructor' ||
            (protoType === 'Object' && OBJECT_PROTO_KEYS.indexOf(ks0) !== -1) ||
            (tDesc && tDesc.methods && Object.prototype.hasOwnProperty.call(tDesc.methods, ks0))) {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
      }
      // ECMA-262 §20.1.3: `Object.prototype` has `[[Prototype]] === null` and a
      // closed standard own-property set (`OBJECT_PROTO_KEYS`). When unpolluted
      // for `ks0`, both `hasOwnProperty` and `in` are provably `false`.
      if (protoType === 'Object' && OBJECT_PROTO_KEYS.indexOf(ks0) === -1) {
        const hasPcField = !!(pc && (
          (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, ks0)) ||
          (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, ks0)) ||
          (pc.setters && Object.prototype.hasOwnProperty.call(pc.setters, ks0)) ||
          D.cellMeta(pc, 'any') ||
          D.cellMeta(pc, 'widened') ||
          D.cellMeta(pc, 'opaqueSource') ||
          (D.cellMeta(pc, 'computedWrite') && cwKeyCouldMatchProp(D.cellMeta(pc, 'computedWriteKey'), ks0))
        ));
        if (!hasPcField) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
      }
    }
    // ECMA-262 §13.10.1 / §20.1.2 / §20.2.2: own `prototype` (non-configurable on
    // built-in constructors) and own static methods on built-in `Global*`
    // constructors/namespaces (applies to both `in` and `hasOwnProperty`; negative
    // `noPrototype` folding stays restricted to `!includeProto` so prototype-chain
    // writes to `Object.prototype.prototype` remain sound).
    if (db && db.types && obj0 && obj0.kind === D.V.OPAQUE &&
        typeof obj0.typeName === 'string' && obj0.typeName.startsWith('Global') &&
        kv0 && kv0.kind === D.V.CONCRETE && typeof kv0.value === 'string') {
      const ks0 = kv0.value;
      const tDesc = db.types[obj0.typeName];
      const bName = TDB.builtinNameOf(db, obj0);
      const gc = (bName && state && state.heap) ? D.overlayGet(state.heap, 'dom:global:' + bName) : null;
      if (ks0 === 'prototype') {
        if (tDesc && tDesc.noPrototype) {
          if (!includeProto && (!gc || (!D.cellMeta(gc, 'computedWrite') && !D.cellMeta(gc, 'any') && !D.cellMeta(gc, 'opaqueSource') &&
              !(gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, 'prototype')) &&
              !(gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, 'prototype'))))) {
            return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
          }
        } else if (builtinInstanceTypeOfCtor(db, obj0)) {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
      } else if (tDesc && tDesc.methods && Object.prototype.hasOwnProperty.call(tDesc.methods, ks0)) {
        if (!(gc && (D.cellMeta(gc, 'hasDeletedProp') || (gc.absentOwn && gc.absentOwn.has(ks0))))) {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
      }
    }
    // ECMA-262 §25.5.1 + §6.1.5: JSON.parse only produces string-keyed data
    // properties (never Symbol keys), and string computed writes (`obj[str] = v`)
    // live in a disjoint key space from Symbols. On a JSON-decoded value whose
    // prototype chain only inherits standard prototypes without `symKey`,
    // `symKey in obj` is `false` (for `Symbol.iterator`/`Symbol.unscopables`,
    // restrict to `typeName === 'Object'` since Array/String define them).
    if (obj0 && kv0 && kv0.kind === D.V.OPAQUE && kv0.typeName === 'Symbol' &&
        kv0.symbolName && kv0.symbolName !== 'any') {
      const symKey = kv0.symbolName;
      const protoHasSym = (pid) => {
        if (!includeProto || !state || !state.heap) return false;
        const pc = D.overlayGet(state.heap, pid);
        if (!pc) return false;
        return !!(
          (pc.symbols && Object.prototype.hasOwnProperty.call(pc.symbols, symKey)) ||
          (pc.symbolGetters && Object.prototype.hasOwnProperty.call(pc.symbolGetters, symKey)) ||
          (pc.symbolSetters && Object.prototype.hasOwnProperty.call(pc.symbolSetters, symKey)) ||
          D.cellMeta(pc, 'anySymbol')
        );
      };
      if (!includeProto) {
        // ECMA-262 §7.1.18 + §7.3.12: ToObject on primitive values yields
        // wrapper objects with zero own Symbol properties (String wrappers
        // only define own string keys `'length'` and integer indices).
        if (obj0.kind === D.V.CONCRETE && obj0.value !== null && obj0.value !== undefined &&
            typeof obj0.value !== 'object' && typeof obj0.value !== 'function') {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
        if (obj0.kind === D.V.INTERVAL || obj0.kind === D.V.STR_PATTERN) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
        if (obj0.kind === D.V.ONE_OF && Array.isArray(obj0.values) && obj0.values.length > 0 &&
            obj0.values.every(x => x !== null && x !== undefined && typeof x !== 'object' && typeof x !== 'function')) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
        if (obj0.kind === D.V.OPAQUE && (obj0.typeName || (obj0.typeNames && obj0.typeNames.size > 0))) {
          const tns = D.allTypeNames(obj0);
          let allPrim = tns.size > 0;
          for (const tn of tns) {
            if (tn !== 'String' && tn !== 'Number' && tn !== 'Boolean' && tn !== 'BigInt' && tn !== 'Symbol') {
              allPrim = false;
              break;
            }
          }
          if (allPrim) {
            return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
          }
        }
      }
      const objProtoHasSym = protoHasSym('builtin:Object.prototype');
      if (!objProtoHasSym) {
        if (obj0.kind === D.V.OPAQUE && (obj0.jsonDecoded || obj0.jsonOrProto) &&
            !(ctx && ctx.opaque.toStringTagMutated)) {
          if (obj0.typeName === 'Object' && obj0.notArray && !(obj0.typeNames && obj0.typeNames.size > 1) &&
              symKey !== 'iterator' && symKey !== 'unscopables') {
            return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
          }
          const jsonSafeSym = symKey !== 'iterator' && symKey !== 'unscopables' &&
            (!obj0.jsonOrProto || (symKey !== 'hasInstance' && symKey !== 'species'));
          const tns = (obj0.typeName || (obj0.typeNames && obj0.typeNames.size > 0)) ? D.allTypeNames(obj0) : null;
          let allJsonTypes = true;
          if (tns && tns.size > 0) {
            for (const tn of tns) {
              if (tn === 'Object' || tn === 'Array' || tn === 'String' || tn === 'Number' || tn === 'Boolean') continue;
              if (obj0.jsonOrProto && (tn === 'Function' ||
                  tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
                  tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
                  tn === 'GlobalNumber' || tn === 'GlobalBoolean')) continue;
              allJsonTypes = false;
              break;
            }
          }
          if (jsonSafeSym && allJsonTypes &&
              !protoHasSym('builtin:Array.prototype') &&
              !protoHasSym('builtin:String.prototype') &&
              !protoHasSym('builtin:Number.prototype') &&
              !protoHasSym('builtin:Boolean.prototype') &&
              (!obj0.jsonOrProto || !protoHasSym('builtin:Function.prototype'))) {
            return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
          }
        }
        if (obj0.kind === D.V.BOUND_METHOD &&
            symKey !== 'hasInstance' &&
            !protoHasSym('builtin:Function.prototype')) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
        if (obj0.kind === D.V.OPAQUE && obj0.typeName && db &&
            symKey !== 'hasInstance' && symKey !== 'species' &&
            !protoHasSym('builtin:Function.prototype')) {
          const td0 = dbType(db, obj0.typeName);
          if (td0 && (td0.call || td0.construct)) {
            const gKey = typeof td0.builtinName === 'string' ? ('dom:global:' + td0.builtinName) : null;
            const gCell = gKey && state && state.heap ? D.overlayGet(state.heap, gKey) : null;
            const gHasSym = !!(gCell && (
              (gCell.symbols && Object.prototype.hasOwnProperty.call(gCell.symbols, symKey)) ||
              (gCell.symbolGetters && Object.prototype.hasOwnProperty.call(gCell.symbolGetters, symKey)) ||
              (gCell.symbolSetters && Object.prototype.hasOwnProperty.call(gCell.symbolSetters, symKey)) ||
              D.cellMeta(gCell, 'anySymbol')
            ));
            if (!gHasSym) {
              return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
            }
          }
        }
        if (obj0.kind === D.V.OBJECT && obj0.objId && state && state.heap) {
          const c = D.overlayGetStruct(state.heap, obj0.objId);
          if (!c && typeof obj0.objId === 'string' && obj0.objId.startsWith('builtin:') && obj0.objId.endsWith('.prototype')) {
            const bid = obj0.objId;
            if (bid === 'builtin:Object.prototype' || bid === 'builtin:Number.prototype' ||
                bid === 'builtin:Boolean.prototype' || bid === 'builtin:Error.prototype') {
              return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
            }
            if (bid === 'builtin:Array.prototype') {
              const has = symKey === 'iterator' || symKey === 'unscopables';
              return D.withFormula(D.concrete(has, 'boolean', loc), SMT.mkConst(has));
            }
            if (bid === 'builtin:Function.prototype') {
              const has = symKey === 'hasInstance';
              return D.withFormula(D.concrete(has, 'boolean', loc), SMT.mkConst(has));
            }
            if (bid === 'builtin:String.prototype') {
              const has = symKey === 'iterator';
              return D.withFormula(D.concrete(has, 'boolean', loc), SMT.mkConst(has));
            }
            if (bid === 'builtin:Date.prototype') {
              const has = symKey === 'toPrimitive';
              return D.withFormula(D.concrete(has, 'boolean', loc), SMT.mkConst(has));
            }
            if (bid === 'builtin:RegExp.prototype') {
              const has = symKey === 'match' || symKey === 'matchAll' || symKey === 'replace' ||
                symKey === 'search' || symKey === 'split';
              return D.withFormula(D.concrete(has, 'boolean', loc), SMT.mkConst(has));
            }
          }
          const isStdNonSymKind = !!(c && (
            c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array' ||
            c.kind === 'String' || c.kind === 'Number' || c.kind === 'Boolean' ||
            c.kind === 'Arguments' ||
            (obj0.objId === 'builtin:Function.prototype' && symKey !== 'hasInstance')
          ));
          const cProtoOpaque = c ? D.cellMeta(c, 'protoOpaque') : null;
          if (isStdNonSymKind && (!includeProto || !c.protoUnknown || (cProtoOpaque && cProtoOpaque.kind !== D.V.BOTTOM))) {
            const ownSt = cellHasSymbolStatus(c, symKey, obj0.objId, ctx);
            if (ownSt === 'yes') {
              return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
            }
            if (ownSt === 'no') {
              if (!includeProto) {
                if ((c.kind === 'Arguments' && symKey === 'iterator') ||
                    (obj0.objId === 'builtin:String.prototype' && symKey === 'iterator') ||
                    (obj0.objId === 'builtin:Array.prototype' && (symKey === 'iterator' || symKey === 'unscopables'))) {
                  return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                }
                return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
              }
              if (((c.kind === 'Array' || obj0.objId === 'builtin:Array.prototype') && (symKey === 'iterator' || symKey === 'unscopables')) ||
                  ((c.kind === 'String' || obj0.objId === 'builtin:String.prototype' || c.kind === 'Arguments') && symKey === 'iterator')) {
                return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
              }
              if (c.nullProto && !c.protos && !c.protoUnknown) {
                return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
              }
              let protoOk = true;
              let protoYes = false;
              const checkProtoOpaque = (po) => {
                if (!po || po.kind === D.V.BOTTOM) return false;
                const pvs = D.disjunctVariants(po);
                for (let pi = 0; pi < pvs.length; pi++) {
                  const pv = pvs[pi];
                  if (!pv || pv.kind === D.V.BOTTOM) continue;
                  if (pv.kind === D.V.CONCRETE && (pv.value === null || pv.value === undefined)) continue;
                  if (pv.kind === D.V.OBJECT && pv.objId === obj0.objId) return false;
                  const pr = evalObjectHasKey(state, pv, kv0, true, loc, db, ctx);
                  if (!pr || pr.kind !== D.V.CONCRETE || typeof pr.value !== 'boolean') return false;
                  if (pr.value) protoYes = true;
                }
                return true;
              };
              if (c.protoUnknown) {
                if (!checkProtoOpaque(cProtoOpaque)) protoOk = false;
              }
              const pSeen = new Set([obj0.objId]);
              const pWork = D.cellProtos(c).filter(p => typeof p === 'string');
              if (c.kind === 'Array') pWork.push('builtin:Array.prototype');
              else if (c.kind === 'String') pWork.push('builtin:String.prototype');
              else if (c.kind === 'Number') pWork.push('builtin:Number.prototype');
              else if (c.kind === 'Boolean') pWork.push('builtin:Boolean.prototype');
              while (protoOk && pWork.length > 0) {
                const pid = pWork.pop();
                if (pSeen.has(pid)) continue;
                pSeen.add(pid);
                if (pid === 'builtin:Object.prototype') continue; // already checked !objProtoHasSym
                const pc = D.overlayGetStruct(state.heap, pid);
                if (!pc) {
                  if (pid === 'builtin:Array.prototype' || pid === 'builtin:String.prototype' ||
                      pid === 'builtin:Number.prototype' || pid === 'builtin:Boolean.prototype' ||
                      pid === 'builtin:Function.prototype') {
                    continue;
                  }
                  protoOk = false;
                  break;
                }
                if (pc.kind === 'Proxy') {
                  protoOk = false;
                  break;
                }
                if (pc.protoUnknown) {
                  const pcpo = D.cellMeta(pc, 'protoOpaque');
                  if (!checkProtoOpaque(pcpo)) { protoOk = false; break; }
                }
                const pst = cellHasSymbolStatus(pc, symKey, pid, ctx);
                if (pst === 'yes') { protoYes = true; break; }
                if (pst === 'maybe') { protoOk = false; break; }
                const nps = D.cellProtos(pc);
                for (let ni = 0; ni < nps.length; ni++) {
                  if (typeof nps[ni] === 'string' && !pSeen.has(nps[ni])) pWork.push(nps[ni]);
                }
              }
              if (protoYes) {
                return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
              }
              if (protoOk) {
                return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
              }
            }
          }
        }
      }
    }
    const patternFromKeyVariant = (kv) => {
      if (!kv || kv.kind === D.V.BOTTOM) return null;
      if (kv.kind === D.V.CONCRETE && kv.value != null &&
          (typeof kv.value === 'string' || typeof kv.value === 'number' || typeof kv.value === 'boolean')) {
        const ks = String(kv.value);
        return { pat: { prefix: ks, suffix: '', exactLength: ks.length }, exact: ks };
      }
      const sp = strPatternOfKey(kv);
      if (sp) return { pat: sp, exact: null };
      return null;
    };
    const cwKeyCouldMatchPat = (cwKey, keyPat) => {
      if (!cwKey) return true;
      const wvs = D.disjunctVariants(cwKey);
      if (wvs.length === 0) return true;
      for (let i = 0; i < wvs.length; i++) {
        const wkv = wvs[i];
        if (!wkv || wkv.kind === D.V.BOTTOM) continue;
        if (wkv.kind === D.V.CONCRETE) {
          if (wkv.value === null || (typeof wkv.value !== 'object' && typeof wkv.value !== 'function')) {
            if (strPatternMatches(keyPat, String(wkv.value))) return true;
            continue;
          }
          return true;
        }
        if (wkv.kind === D.V.ONE_OF && Array.isArray(wkv.values) && wkv.values.length > 0) {
          for (let vi = 0; vi < wkv.values.length; vi++) {
            const x = wkv.values[vi];
            if (x !== null && (typeof x === 'object' || typeof x === 'function')) return true;
            if (strPatternMatches(keyPat, String(x))) return true;
          }
          continue;
        }
        if (wkv.kind === D.V.OPAQUE && (wkv.typeName === 'Symbol' || wkv.typeName === 'symbol')) {
          continue;
        }
        if (keyPat && keyPat.exactLength !== undefined && keyPat.prefix && keyPat.prefix.length === keyPat.exactLength) {
          if (cwKeyCouldMatchProp(wkv, keyPat.prefix)) return true;
          continue;
        }
        const wPat = strPatternOfKey(wkv);
        if (!wPat || strPatternsCouldOverlap(wPat, keyPat)) return true;
      }
      return false;
    };
    const cellCouldMatchPattern = (cell, keyPat) => {
      if (!cell) return false;
      if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') || D.cellMeta(cell, 'opaqueSource')) {
        return true;
      }
      if (D.cellMeta(cell, 'computedWrite')) {
        const exactName = (keyPat && keyPat.exactLength !== undefined &&
          keyPat.prefix && keyPat.prefix.length === keyPat.exactLength) ? keyPat.prefix : null;
        const specCw = exactName ? cellSpecialCwForProp(cell, exactName) : null;
        if (specCw) {
          if (specCw.value) return true;
        } else if (cwKeyCouldMatchPat(D.cellMeta(cell, 'computedWriteKey'), keyPat)) {
          return true;
        }
      }
      if (cell.fields) {
        for (const fk in cell.fields) {
          if (strPatternMatches(keyPat, fk)) return true;
        }
      }
      if (cell.getters) {
        for (const fk in cell.getters) {
          if (strPatternMatches(keyPat, fk)) return true;
        }
      }
      if (cell.setters) {
        for (const fk in cell.setters) {
          if (strPatternMatches(keyPat, fk)) return true;
        }
      }
      return false;
    };
    const untrackedWritesCouldMatchPat = (objTypeName, keyPat) => {
      if (!state || !state.heap) return false;
      const scell = D.overlayGet(state.heap, 'dom:__untracked_writes__');
      if (!scell || !scell.fields) return false;
      for (const ut in scell.fields) {
        if (ut === '*' || !objTypeName || ut === objTypeName ||
            (db && (D.typeChainIncludes(db, objTypeName, ut) || D.typeChainIncludes(db, ut, objTypeName)))) {
          const cwKey = D.cellMeta(scell, 'key:' + ut);
          if (cwKeyCouldMatchPat(cwKey, keyPat)) return true;
        }
      }
      return false;
    };
    // ECMA-262 §20.1–§27: closed built-in constructors (`Promise`, `Set`, `Map`,
    // `WeakMap`, `DataView`, `Object`, ...) and built-in bound methods (`Object.create`,
    // `Function.prototype.toString`, ...) have known finite intrinsic + Function.prototype
    // + Object.prototype property sets. When a string-pattern or concrete key cannot
    // match any intrinsic key and no matching write has touched the target, its
    // prototype chain, or untracked opaque writes, `key in fn` is provably `false`.
    if (obj0 && kv0 && state && state.heap &&
        ((obj0.kind === D.V.OPAQUE && obj0.typeName && knownBuiltinCtorProps(obj0.typeName) &&
          !(obj0.labels && obj0.labels.size > 0)) ||
         obj0.kind === D.V.BOUND_METHOD)) {
      const kVars = D.disjunctVariants(kv0);
      if (kVars.length > 0) {
        const isBound = obj0.kind === D.V.BOUND_METHOD;
        const knownSet = isBound ? null : knownBuiltinCtorProps(obj0.typeName);
        const fnProtoKeys = isBound ? getFnProtoKeys() : null;
        const tdCtor = !isBound && db ? dbType(db, obj0.typeName) : null;
        const targetCellKey = isBound
          ? boundMethodCellKey(obj0)
          : ((tdCtor && typeof tdCtor.builtinName === 'string') ? ('dom:global:' + tdCtor.builtinName) : null);
        const targetCell = targetCellKey ? D.overlayGet(state.heap, targetCellKey) : null;
        const fnProtoCell = includeProto ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
        const objProtoCell = includeProto ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
        let allFalse = true;
        for (let ki = 0; ki < kVars.length; ki++) {
          const pk = patternFromKeyVariant(kVars[ki]);
          if (!pk) { allFalse = false; break; }
          const keyPat = pk.pat;
          let matchedKnown = false;
          if (knownSet) {
            for (const kn of knownSet) {
              if (strPatternMatches(keyPat, kn)) { matchedKnown = true; break; }
            }
          } else {
            for (let fi = 0; fi < fnProtoKeys.length; fi++) {
              if (strPatternMatches(keyPat, fnProtoKeys[fi])) { matchedKnown = true; break; }
            }
          }
          if (matchedKnown ||
              cellCouldMatchPattern(targetCell, keyPat) ||
              cellCouldMatchPattern(fnProtoCell, keyPat) ||
              cellCouldMatchPattern(objProtoCell, keyPat) ||
              untrackedWritesCouldMatchPat(isBound ? 'Function' : obj0.typeName, keyPat)) {
            allFalse = false;
            break;
          }
        }
        if (allFalse) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
      }
    }
    if (!includeProto && obj0 && obj0.kind === D.V.OBJECT && obj0.objId && state && state.heap &&
        kv0 && kv0.kind === D.V.CONCRETE && kv0.value != null &&
        (typeof kv0.value === 'string' || typeof kv0.value === 'number' || typeof kv0.value === 'boolean')) {
      const cell0 = D.overlayGet(state.heap, obj0.objId);
      if (cell0 && cell0.kind === 'Array') {
        const ks0 = String(kv0.value);
        if (ks0 === 'length') {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        const idx0 = Number(ks0);
        const isArrIdx0 = Number.isInteger(idx0) && idx0 >= 0 && idx0 < 4294967295 && String(idx0) === ks0;
        if (!isArrIdx0 && !D.cellMeta(cell0, 'opaqueSource') &&
            !(cell0.fields && hasOwn(cell0.fields, ks0)) &&
            !(cell0.getters && hasOwn(cell0.getters, ks0)) &&
            !(cell0.setters && hasOwn(cell0.setters, ks0))) {
          const cw0 = D.cellMeta(cell0, 'computedWrite');
          const specCw0 = cw0 ? cellSpecialCwForProp(cell0, ks0) : null;
          const cwMatches0 = cw0 && (specCw0 ? !!specCw0.value : cwKeyCouldMatchProp(D.cellMeta(cell0, 'computedWriteKey'), ks0));
          if (!cwMatches0) {
            return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
          }
        }
      } else if (cell0 && (cell0.kind === 'Object' || cell0.kind === 'object')) {
        const ks0 = String(kv0.value);
        if (!D.cellMeta(cell0, 'opaqueSource') && !D.cellMeta(cell0, 'any') && !D.cellMeta(cell0, 'widened') &&
            !(cell0.fields && hasOwn(cell0.fields, ks0)) &&
            !(cell0.getters && hasOwn(cell0.getters, ks0)) &&
            !(cell0.setters && hasOwn(cell0.setters, ks0))) {
          const cw0 = D.cellMeta(cell0, 'computedWrite');
          const specCw0 = cw0 ? cellSpecialCwForProp(cell0, ks0) : null;
          const cwMatches0 = cw0 && (specCw0 ? !!specCw0.value : cwKeyCouldMatchProp(D.cellMeta(cell0, 'computedWriteKey'), ks0));
          if (!cwMatches0) {
            return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
          }
        }
      }
    }
    const info = extractExactOwnObjectKeys(state, obj0, { includeNonEnum: true });
    if (!info) return null;
    let ownKeys = info.keys;
    if ((info.isArray || info.isArguments) && ownKeys.indexOf('length') === -1) {
      ownKeys = ownKeys.concat(['length']);
    }
    if (info.isArguments && ownKeys.indexOf('callee') === -1) {
      ownKeys = ownKeys.concat(['callee']);
    }
    let allKeys = ownKeys;
    let protoKeysAll = [];
    let protoChainUnknown = !!info.protoUnknown;
    let protoHasMaybeAbsent = false;
    let endsAtNull = !!info.nullProto;
    if (includeProto && !info.nullProto && !protoChainUnknown) {
      let protoKeys = [];
      if (info.protos && info.protos.length > 0) {
        const pInfo = collectProtoChainKeys(state, info.protos);
        if (!pInfo) {
          protoChainUnknown = true;
        } else {
          protoKeys = pInfo.keys;
          endsAtNull = pInfo.endsAtNull;
          if (pInfo.protoUnknown) protoChainUnknown = true;
          if (pInfo.hasMaybeAbsent) protoHasMaybeAbsent = true;
        }
      }
      if (!protoChainUnknown) {
        const extraBuiltinKeys = [];
        if (!endsAtNull) {
          const objProtoCell = D.overlayGet(state.heap, 'builtin:Object.prototype');
          if (objProtoCell) {
            if (D.cellMeta(objProtoCell, 'any') || D.cellMeta(objProtoCell, 'widened') ||
                D.cellMeta(objProtoCell, 'computedWrite')) {
              protoChainUnknown = true;
            } else {
              if (objProtoCell.maybeAbsentFields && objProtoCell.maybeAbsentFields.size > 0) {
                protoHasMaybeAbsent = true;
              }
              if (objProtoCell.fields) for (const k in objProtoCell.fields) extraBuiltinKeys.push(k);
              if (objProtoCell.getters) for (const k in objProtoCell.getters) extraBuiltinKeys.push(k);
              if (objProtoCell.setters) for (const k in objProtoCell.setters) extraBuiltinKeys.push(k);
            }
          }
        }
        protoKeysAll = endsAtNull
          ? protoKeys
          : protoKeys.concat(OBJECT_PROTO_KEYS, extraBuiltinKeys);
        allKeys = ownKeys.concat(protoKeysAll);
      }
    }
    const kv = unwrapPromiseValue(keyVal);
    if (kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') {
      const symName = (kv.symbolName && kv.symbolName !== 'any') ? kv.symbolName : null;
      const ownSt = cellHasSymbolStatus(info.cell, symName, info.objId || (obj0 && obj0.objId), ctx);
      if (ownSt === 'yes') {
        return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
      }
      if (info.isArguments && symName === 'iterator') {
        return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
      }
      if (ownSt === 'maybe') return null;
      if (!includeProto) {
        if (info.isArguments && !symName) return null;
        return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
      }
      if (protoChainUnknown) return null;
      if (info.nullProto) {
        return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
      }
      const seen = new Set();
      const work = [];
      if (info.protos) {
        for (let i = 0; i < info.protos.length; i++) {
          if (typeof info.protos[i] === 'string') work.push(info.protos[i]);
        }
      }
      if (!endsAtNull) {
        work.push('builtin:Object.prototype');
        if (info.isArray) work.push('builtin:Array.prototype');
        if (info.isFn) work.push('builtin:Function.prototype');
      }
      let anyMaybe = false;
      while (work.length > 0) {
        const pid = work.pop();
        if (seen.has(pid)) continue;
        seen.add(pid);
        const pc = D.overlayGet(state.heap, pid);
        if (!pc) {
          if (!pid.startsWith('builtin:')) anyMaybe = true;
          continue;
        }
        if (pc.kind === 'Proxy' || pc.protoUnknown) { anyMaybe = true; continue; }
        const pst = cellHasSymbolStatus(pc, symName, pid, ctx);
        if (pst === 'yes') {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        if (pst === 'maybe') anyMaybe = true;
        const nps = D.cellProtos(pc);
        for (let i = 0; i < nps.length; i++) {
          if (typeof nps[i] === 'string' && !seen.has(nps[i])) work.push(nps[i]);
        }
      }
      if (info.isArray) {
        if (symName === 'iterator' || symName === 'unscopables') {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        if (!symName) anyMaybe = true;
      }
      if (info.isFn) {
        if (symName === 'hasInstance') {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        if (!symName) anyMaybe = true;
      }
      if (anyMaybe) return null;
      return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
    }
    if (kv && kv.kind === D.V.CONCRETE && kv.value != null &&
        (typeof kv.value === 'string' || typeof kv.value === 'number' || typeof kv.value === 'boolean')) {
      const ks = String(kv.value);
      if (info.maybeAbsentFields && info.maybeAbsentFields.has(ks) &&
          (!includeProto || protoChainUnknown || protoKeysAll.indexOf(ks) === -1)) {
        return null;
      }
      if (ownKeys.indexOf(ks) !== -1) {
        return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
      }
      if (!includeProto) {
        if (info.isFn) {
          if (ks === 'name' || ks === 'length') {
            return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
          }
          if (ks === 'prototype') return null;
        }
        return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
      }
      if (protoChainUnknown) return null;
      let has = protoKeysAll.indexOf(ks) !== -1;
      if (!has) {
        // An `in` test also sees inherited built-in prototype members — and
        // for Array.prototype the engine's list is not exhaustive, so an
        // unlisted name is "unknown", never "absent".
        const more = inheritedOrHiddenMember(state, db, obj0, info, ks);
        if (more === null) return null;
        has = more;
      }
      let out = D.concrete(has, 'boolean', loc);
      out = D.withFormula(out, SMT.mkConst(has));
      return out;
    }
    // String-pattern key on a closed plain object / array / function: if no
    // own key, prototype key, or standard built-in prototype key can match the
    // key's prefix/suffix/length pattern, membership is provably `false`.
    if (kv && (!includeProto || !protoChainUnknown)) {
      const kVars = D.disjunctVariants(kv);
      if (kVars.length > 0) {
        const fnProtoKeys = info.isFn ? getFnProtoKeys() : null;
        const fnProtoCell = (includeProto && info.isFn && !endsAtNull)
          ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
        const arrProtoCell = (includeProto && info.isArray && !endsAtNull)
          ? D.overlayGet(state.heap, 'builtin:Array.prototype') : null;
        const arrProtoKeys = (includeProto && info.isArray && !endsAtNull)
          ? Object.getOwnPropertyNames(Array.prototype) : null;
        let allFalse = true;
        for (let ki = 0; ki < kVars.length; ki++) {
          const pk = patternFromKeyVariant(kVars[ki]);
          if (!pk) { allFalse = false; break; }
          const keyPat = pk.pat;
          let matched = false;
          for (let i = 0; i < allKeys.length; i++) {
            if (strPatternMatches(keyPat, allKeys[i])) { matched = true; break; }
          }
          if (!matched && info.isFn) {
            for (let i = 0; i < fnProtoKeys.length; i++) {
              if (strPatternMatches(keyPat, fnProtoKeys[i])) { matched = true; break; }
            }
            if (!matched && cellCouldMatchPattern(fnProtoCell, keyPat)) matched = true;
          }
          if (!matched && arrProtoKeys) {
            for (let i = 0; i < arrProtoKeys.length; i++) {
              if (strPatternMatches(keyPat, arrProtoKeys[i])) { matched = true; break; }
            }
            if (!matched && cellCouldMatchPattern(arrProtoCell, keyPat)) matched = true;
          }
          if (matched) { allFalse = false; break; }
        }
        if (allFalse) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
      }
    }
    const keyF = extractValueFormula(kv);
    const closedForSymbolic = !(info.maybeAbsentFields && info.maybeAbsentFields.size > 0) &&
      (!includeProto
        ? !info.isFn
        : (!protoChainUnknown && !protoHasMaybeAbsent && !info.isArray && !info.isFn));
    if (keyF && !keyF.incompatible && closedForSymbolic) {
      if (allKeys.length === 0) {
        return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
      }
      let disj = null;
      for (let i = 0; i < allKeys.length; i++) {
        const eqF = SMT.mkCmp('===', keyF, SMT.mkConst(allKeys[i]));
        if (!eqF || eqF.incompatible) { disj = null; break; }
        disj = disj ? SMT.mkOr(disj, eqF) : eqF;
      }
      if (disj && !disj.incompatible) {
        return D.withFormula(D.opaque([], 'Boolean', loc), disj);
      }
    }
    return null;
  }

  function serializeUrlSearchParamsValue(state, val, loc) {
    if (!val || val.kind !== D.V.OBJECT || !val.objId) return null;
    const cell = D.overlayGet(state.heap, val.objId);
    if (!cell || cell.kind !== 'URLSearchParams') return null;
    const entries = [];
    let allLabels = val.labels || D.EMPTY_LABELS;
    const idSet = new Set(val.assumptionIds || []);
    if (cell.entries) {
      for (const k in cell.entries) {
        const v = cell.entries[k];
        entries.push({ key: k, val: v });
        if (v && v.labels && v.labels.size > 0) allLabels = mergeLabelSets(allLabels, v.labels);
        if (v && v.assumptionIds) for (const id of v.assumptionIds) idSet.add(id);
      }
    }
    const anyVal = D.cellMeta(cell, 'any');
    const keysVal = D.cellMeta(cell, 'keys');
    const taintedVal = D.cellMeta(cell, 'tainted');
    const hasDyn = !!(anyVal || keysVal || taintedVal || (cell.maybeAbsentEntries && cell.maybeAbsentEntries.size > 0));
    if (anyVal) {
      if (anyVal.labels && anyVal.labels.size > 0) {
        allLabels = mergeLabelSets(allLabels, anyVal.labels);
      }
      if (anyVal.assumptionIds) for (const id of anyVal.assumptionIds) idSet.add(id);
    }
    if (keysVal) {
      if (keysVal.labels && keysVal.labels.size > 0) {
        allLabels = mergeLabelSets(allLabels, keysVal.labels);
      }
      if (keysVal.assumptionIds) for (const id of keysVal.assumptionIds) idSet.add(id);
    }
    if (taintedVal) {
      allLabels = mergeLabelSets(allLabels, D.freezeSet(['url']));
    }
    const ids = Array.from(idSet);
    if (!hasDyn && entries.length === 0) {
      return D.concrete('', 'string', loc, allLabels);
    }
    if (!hasDyn) {
      const allConcrete = entries.every(e =>
        e.val && e.val.kind === D.V.CONCRETE &&
        (typeof e.val.value === 'string' || typeof e.val.value === 'number' || typeof e.val.value === 'boolean')
      );
      if (allConcrete) {
        const sp = new URLSearchParams();
        for (const e of entries) sp.append(e.key, String(e.val.value));
        let out = D.concrete(sp.toString(), 'string', loc, allLabels);
        if (ids.length > 0) out = D.withAssumptionIds(out, ids);
        return out;
      }
      // Build maximal static prefix up to the first symbolic value and static
      // suffix after the last symbolic value so query keys (`q=<*>`) and exact
      // origins survive string concatenation (`url + '?' + new URLSearchParams(...)`).
      let firstDyn = -1;
      let lastDyn = -1;
      for (let i = 0; i < entries.length; i++) {
        const ev = entries[i].val;
        const isConc = !!(ev && ev.kind === D.V.CONCRETE &&
          (typeof ev.value === 'string' || typeof ev.value === 'number' || typeof ev.value === 'boolean'));
        if (!isConc) {
          if (firstDyn < 0) firstDyn = i;
          lastDyn = i;
        }
      }
      const encKey = (k) => new URLSearchParams([[k, '']]).toString(); // yields `enc(k)=`
      const preParts = [];
      for (let i = 0; i < firstDyn; i++) {
        preParts.push(new URLSearchParams([[entries[i].key, String(entries[i].val.value)]]).toString());
      }
      const prefix = (preParts.length > 0 ? preParts.join('&') + '&' : '') + encKey(entries[firstDyn].key);
      const sufParts = [];
      for (let i = lastDyn + 1; i < entries.length; i++) {
        sufParts.push(new URLSearchParams([[entries[i].key, String(entries[i].val.value)]]).toString());
      }
      const suffix = sufParts.length > 0 ? '&' + sufParts.join('&') : '';
      let out = D.opaque(ids, 'String', loc, allLabels);
      if (allLabels.size > 0) out = D.withSanitizedFor(out, TF.NAMED_FACTS.urlSearchParams);
      if (prefix || suffix) {
        out = Object.freeze(Object.assign({}, out, {
          strPattern: Object.freeze({ prefix, suffix }),
        }));
      }
      return out;
    }
    let out = D.opaque(ids, 'String', loc, allLabels);
    if (allLabels.size > 0) out = D.withSanitizedFor(out, TF.NAMED_FACTS.urlSearchParams);
    return out;
  }

  async function evalProtoInstanceof(ctx, state, objVal, ctorVal, loc, instr) {
    if (!state || !state.heap || !objVal || !ctorVal) return { state, value: null };
    const db = ctx ? ctx.typeDB : null;
    const ctorVars = D.disjunctVariants(unwrapPromiseValue(ctorVal));
    const objVars = D.disjunctVariants(unwrapPromiseValue(objVal));
    if (ctorVars.length === 0 || objVars.length === 0) return { state, value: null };
    // Expand any Proxy object variants via `resolveProxyChain(..., 'getPrototypeOf')`,
    // invoking live `getPrototypeOf` traps per ECMA-262 §7.3.20 / §10.5.1.
    const expandedObjs = [];
    let anyRevokedDefThrow = false;
    let anyTrapBottom = false;
    for (let oi = 0; oi < objVars.length; oi++) {
      const ov = objVars[oi];
      if (!ov || ov.kind === D.V.BOTTOM) continue;
      if (ov.kind === D.V.OBJECT && ov.objId) {
        const c = D.overlayGetStruct(state.heap, ov.objId);
        if (c && c.kind === 'Proxy') {
          const chain = resolveProxyChain(state, ov, 'getPrototypeOf');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            if (objVars.length === 1) {
              state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
              return { state, value: D.bottom(), threw: true };
            }
            anyRevokedDefThrow = true;
            state = markMayThrow(state);
            continue;
          }
          if (chain.revoked) state = markMayThrow(state);
          for (let ti = 0; ti < chain.traps.length; ti++) {
            const tr = chain.traps[ti];
            const r = await invokeCalleeValue(
              ctx, state, instr || { _id: 'proxy_io_gpo' }, tr.trap, tr.handler, [tr.target], loc
            );
            state = r.state;
            if (D.isDefiniteThrow(state)) {
              if (objVars.length === 1 && chain.traps.length === 1 && chain.targets.length === 0) {
                return { state, value: D.bottom(), threw: true };
              }
              continue;
            }
            if (!r.value || r.value.kind === D.V.BOTTOM) {
              anyTrapBottom = true;
              continue;
            }
            const pVars = D.disjunctVariants(r.value);
            if (pVars.length === 0) {
              anyTrapBottom = true;
            } else {
              for (let pi = 0; pi < pVars.length; pi++) {
                const pv = pVars[pi];
                if (!pv || pv.kind === D.V.BOTTOM) continue;
                expandedObjs.push({ ov: pv, isDirectProto: true });
              }
            }
          }
          for (let ti = 0; ti < chain.targets.length; ti++) {
            expandedObjs.push({ ov: chain.targets[ti], isDirectProto: false });
          }
          continue;
        }
      }
      expandedObjs.push({ ov, isDirectProto: false });
    }
    if (expandedObjs.length === 0) {
      if (anyRevokedDefThrow) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom(), threw: true };
      }
      if (anyTrapBottom) {
        return { state, value: D.bottom() };
      }
    }
    const isPrimOpaque = (tn) => (
      tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol'
    );
    const evalPair = async (ov, cv, isDirectProto) => {
      let targetProto = null;
      let targetClass = null;
      let targetProtoExtra = null;
      let targetBuiltin = null;
      if (cv && cv.kind === D.V.CLOSURE && cv.fnCell) {
        const fnCell = D.overlayGet(state.heap, cv.fnCell);
        if (fnCell && fnCell.fields && hasOwn(fnCell.fields, 'prototype')) {
          const customP = fnCell.fields.prototype;
          if (!customP || customP.kind !== D.V.OBJECT || !customP.objId) return null;
          const pc = D.overlayGet(state.heap, customP.objId);
          if (pc && pc.kind === 'Proxy') return null;
          targetProto = customP.objId;
        } else {
          targetProto = cv.fnCell + ':proto';
        }
      } else if (cv && cv.kind === D.V.OBJECT && cv.objId) {
        const clsCell = D.overlayGet(state.heap, cv.objId);
        if (clsCell && D.cellMeta(clsCell, 'ctor')) {
          targetClass = cv.objId;
          targetProto = cv.objId + ':proto';
          if (clsCell.fields && hasOwn(clsCell.fields, 'prototype')) {
            const cp = clsCell.fields.prototype;
            if (cp && cp.kind === D.V.OBJECT && cp.objId) targetProtoExtra = cp.objId;
          }
        } else {
          return null;
        }
      } else if (cv && cv.kind === D.V.OPAQUE && cv.typeName && db) {
        const instType = builtinInstanceTypeOfCtor(db, cv);
        if (!instType) return null;
        targetBuiltin = instType;
        targetProto = builtinProtoId(instType);
      } else {
        return null;
      }
      // Primitives (never `instanceof` anything) vs object-valued concrete literals (RegExp).
      if (ov.kind === D.V.CONCRETE) {
        if (ov.value && typeof ov.value === 'object') {
          const isRe = ov.typeName === 'RegExp' || ov.value instanceof RegExp ||
            typeof ov.value.pattern === 'string' || ov.value.value instanceof RegExp;
          if (isRe) {
            if (targetBuiltin) return D.concrete(targetBuiltin === 'RegExp' || targetBuiltin === 'Object', 'boolean', loc);
            return D.concrete(false, 'boolean', loc);
          }
          return null;
        }
        return D.concrete(false, 'boolean', loc);
      }
      if (ov.kind === D.V.ONE_OF || ov.kind === D.V.INTERVAL || ov.kind === D.V.STR_PATTERN) {
        return D.concrete(false, 'boolean', loc);
      }
      if (ov.kind === D.V.BOUND_METHOD) {
        const fnProtoCell = D.overlayGet(state.heap, 'builtin:Function.prototype');
        const hasCustomFnProto = !!(fnProtoCell && (fnProtoCell.nullProto || fnProtoCell.protoUnknown || fnProtoCell.proto || (fnProtoCell.protos && fnProtoCell.protos.length > 0)));
        if (!hasCustomFnProto) {
          if (targetBuiltin) {
            return D.concrete(builtinProtoChain(db, 'Function').includes(targetBuiltin), 'boolean', loc);
          }
          return D.concrete(targetProto === 'builtin:Function.prototype' || targetProto === 'builtin:Object.prototype' ||
            targetProtoExtra === 'builtin:Function.prototype' || targetProtoExtra === 'builtin:Object.prototype', 'boolean', loc);
        }
      }
      if (ov.kind === D.V.CLOSURE) {
        const fc = ov.fnCell ? D.overlayGet(state.heap, ov.fnCell) : null;
        const hasCustomFnProto = !!(fc && (fc.nullProto || fc.protoUnknown || fc.proto || (fc.protos && fc.protos.length > 0)));
        if (!hasCustomFnProto) {
          if (targetBuiltin) {
            const fn = ov.functionId && ctx && ctx.module ? getFunctionById(ctx.module, ov.functionId) : null;
            const effFnType = (fn && fn.isAsync && fn.isGenerator) ? 'AsyncGeneratorFunction'
              : (fn && fn.isGenerator) ? 'GeneratorFunction'
              : (fn && fn.isAsync) ? 'AsyncFunction'
              : 'Function';
            return D.concrete(builtinProtoChain(db, effFnType).includes(targetBuiltin), 'boolean', loc);
          }
          return D.concrete(false, 'boolean', loc);
        }
        // Fall through to the heap-cell prototype-chain walk below with `fc`.
      }
      if (ov.kind === D.V.OPAQUE && (ov.jsonDecoded || ov.jsonOrProto)) {
        if (!(ctx && ctx.opaque.metaMutated)) {
          // ECMA-262 §25.5.1: `JSON.parse(text)` (without reviver) yields only
          // JSON primitives, plain Objects (`Object.prototype`), or Arrays
          // (`Array.prototype`); `jsonOrProto` additionally admits Functions
          // (`Function.prototype`), never Date/RegExp/Map/Set/TypedArray/Buffer.
          const allowFn = !!ov.jsonOrProto && !ov.jsonDecoded;
          if (targetBuiltin) {
            if (targetBuiltin !== 'Object' && targetBuiltin !== 'Array' && (!allowFn || targetBuiltin !== 'Function')) {
              return D.concrete(false, 'boolean', loc);
            }
          } else if (targetProto &&
              targetProto !== 'builtin:Object.prototype' &&
              targetProto !== 'builtin:Array.prototype' &&
              (!allowFn || targetProto !== 'builtin:Function.prototype') &&
              (!targetProtoExtra || (targetProtoExtra !== 'builtin:Object.prototype' &&
                targetProtoExtra !== 'builtin:Array.prototype' &&
                (!allowFn || targetProtoExtra !== 'builtin:Function.prototype')))) {
            return D.concrete(false, 'boolean', loc);
          }
        } else if (!(ctx && ctx.opaque.jsonOrProtoMutated)) {
          const isJsonProtoBuiltin = (b) => b === 'Object' || b === 'Array' || b === 'Function' ||
            b === 'String' || b === 'Number' || b === 'Boolean';
          const isJsonBuiltinProtoId = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
            p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
            p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype';
          if (targetBuiltin && !isJsonProtoBuiltin(targetBuiltin)) {
            return D.concrete(false, 'boolean', loc);
          }
          if (!targetBuiltin && typeof targetProto === 'string' && targetProto.startsWith('builtin:') &&
              !isJsonBuiltinProtoId(targetProto) &&
              (!targetProtoExtra || (typeof targetProtoExtra === 'string' && targetProtoExtra.startsWith('builtin:') && !isJsonBuiltinProtoId(targetProtoExtra)))) {
            return D.concrete(false, 'boolean', loc);
          }
        }
      }
      if (ov.kind === D.V.OPAQUE && ov.typeName) {
        if (isPrimOpaque(ov.typeName)) return D.concrete(false, 'boolean', loc);
        if (targetBuiltin && db && dbType(db, ov.typeName)) {
          const ovTd = dbType(db, ov.typeName);
          const ovChain = (ovTd && (ovTd.call || ovTd.construct) && ov.typeName !== targetBuiltin)
            ? ['Function', 'Object']
            : builtinProtoChain(db, ov.typeName);
          if (ovChain.includes(targetBuiltin)) return D.concrete(true, 'boolean', loc);
          // If `targetBuiltin` is a subtype of `ov.typeName` (e.g. `HTMLElement instanceof HTMLFormElement`
          // or `Object instanceof FormData`), the concrete instance might be that subtype.
          if (ov.typeName === 'Object' || builtinProtoChain(db, targetBuiltin).includes(ov.typeName)) {
            return null;
          }
          return D.concrete(false, 'boolean', loc);
        }
        return null;
      }
      if ((ov.kind === D.V.OBJECT && ov.objId) || (ov.kind === D.V.CLOSURE && ov.fnCell)) {
        const cellId = ov.kind === D.V.CLOSURE ? ov.fnCell : ov.objId;
        const isIntrinsicProto = typeof cellId === 'string' &&
          cellId.startsWith('builtin:') && cellId.endsWith('.prototype');
        const cell = D.overlayGetStruct(state.heap, cellId);
        if (!cell && !isDirectProto && !isIntrinsicProto) return null;
        let matched = false;
        let anyUnknown = false;
        if (!isDirectProto && cell && targetClass && Array.isArray(cell.classChain) && cell.classChain.includes(targetClass)) {
          matched = true;
        }
        const reachedBuiltins = [];
        let endsAtNull = isDirectProto ? true : !!(cell && cell.nullProto);
        if (!matched) {
          const seen = new Set();
          const seenProxyChain = new Set();
          let startIds = isDirectProto ? [cellId] : (cell ? D.cellProtoIds(cell) : []);
          if (!isDirectProto && isIntrinsicProto && startIds.length === 0 && !(cell && (cell.nullProto || cell.protoUnknown))) {
            const defP = intrinsicDefaultParentId(db, cellId);
            if (defP === null) endsAtNull = true;
            else if (typeof defP === 'string') startIds = [defP];
          }
          let multiProto = isDirectProto ? false : (startIds.length > 1 || (startIds.length > 0 && !!(cell && cell.nullProto)));
          const work = startIds.slice();
          const targetMatchesFnProto = !!(
            targetBuiltin === 'Object' || targetBuiltin === 'Function' ||
            targetProto === 'builtin:Object.prototype' || targetProto === 'builtin:Function.prototype' ||
            targetProtoExtra === 'builtin:Object.prototype' || targetProtoExtra === 'builtin:Function.prototype'
          );
          const isJsonProtoBuiltin = (b) => b === 'Object' || b === 'Array' || b === 'Function' ||
            b === 'String' || b === 'Number' || b === 'Boolean';
          const isJsonBuiltinProtoId = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
            p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
            p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype';
          // ECMA-262 §7.3.21: an unknown [[Prototype]] bounded by `protoOpaque`
          // (or returned by an intermediate Proxy's `getPrototypeOf` trap)
          // can only make `OrdinaryHasInstance(C, o)` true if some variant `pv`
          // can equal `C.prototype` or inherit from `C.prototype`.
          const checkProtoValue = (pv) => {
            if (!pv || pv.kind === D.V.BOTTOM) return;
            if (pv.kind === D.V.CONCRETE) {
              if (pv.value === null) { endsAtNull = true; return; }
              if (typeof pv.value !== 'object' && typeof pv.value !== 'function') return;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.ONE_OF) {
              if (Array.isArray(pv.values) && pv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) {
                if (pv.values.includes(null)) endsAtNull = true;
                return;
              }
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) return;
            if (pv.kind === D.V.OBJECT && pv.objId) {
              multiProto = true;
              if (!seen.has(pv.objId)) work.push(pv.objId);
              return;
            }
            if (pv.kind === D.V.BOUND_METHOD) {
              if (targetMatchesFnProto) anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.CLOSURE) {
              if (pv.fnCell) {
                multiProto = true;
                if (!seen.has(pv.fnCell)) work.push(pv.fnCell);
              } else if (targetMatchesFnProto) {
                anyUnknown = true;
              }
              return;
            }
            if (pv.kind === D.V.OPAQUE) {
              const tns = (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) ? D.allTypeNames(pv) : null;
              if (tns && tns.size > 0) {
                let allPrim = true;
                for (const tn of tns) {
                  if (!isPrimOpaque(tn)) { allPrim = false; break; }
                }
                if (allPrim) return;
              }
              if (pv.typeName && !(pv.typeNames && pv.typeNames.size > 1)) {
                const pvTd = db ? dbType(db, pv.typeName) : null;
                if (pv.typeName === 'Function' || (pvTd && (pvTd.call || pvTd.construct))) {
                  if (targetMatchesFnProto) anyUnknown = true;
                  return;
                }
              }
              if (pv.jsonDecoded || pv.jsonOrProto) {
                if (!(ctx && ctx.opaque.metaMutated)) {
                  const allowExt = !!pv.jsonOrProto && !pv.jsonDecoded;
                  const okB = targetBuiltin
                    ? (allowExt ? isJsonProtoBuiltin(targetBuiltin) : (targetBuiltin === 'Object' || targetBuiltin === 'Array'))
                    : false;
                  const okP = (p) => allowExt ? isJsonBuiltinProtoId(p) : (p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype');
                  if (okB || (targetProto && okP(targetProto)) || (targetProtoExtra && okP(targetProtoExtra))) {
                    anyUnknown = true;
                  }
                  return;
                }
                if (!(ctx && ctx.opaque.jsonOrProtoMutated)) {
                  if (targetBuiltin && !isJsonProtoBuiltin(targetBuiltin)) return;
                  if (!targetBuiltin && typeof targetProto === 'string' && targetProto.startsWith('builtin:') &&
                      !isJsonBuiltinProtoId(targetProto) &&
                      (!targetProtoExtra || (typeof targetProtoExtra === 'string' && targetProtoExtra.startsWith('builtin:') && !isJsonBuiltinProtoId(targetProtoExtra)))) {
                    return;
                  }
                }
              }
            }
            anyUnknown = true;
          };
          const checkProtoOpaque = (fullCell) => {
            const po = D.cellMeta(fullCell, 'protoOpaque');
            if (!po || po.kind === D.V.BOTTOM) { anyUnknown = true; return; }
            const pvs = D.disjunctVariants(po);
            for (let pi = 0; pi < pvs.length && !anyUnknown; pi++) {
              checkProtoValue(pvs[pi]);
            }
          };
          if (!isDirectProto && cell && cell.protoUnknown) {
            const fullRoot = D.overlayGet(state.heap, cellId);
            checkProtoOpaque(fullRoot || cell);
          }
          while (work.length > 0) {
            const cur = work.pop();
            if (typeof cur !== 'string' || seen.has(cur)) continue;
            seen.add(cur);
            if (cur === targetProto || (targetProtoExtra && cur === targetProtoExtra)) {
              matched = true;
              if (!multiProto) break;
              continue;
            }
            if (cur.startsWith('builtin:') && cur.endsWith('.prototype')) {
              const bt = cur.slice('builtin:'.length, -'.prototype'.length);
              if (bt) reachedBuiltins.push(bt);
            }
            const pc = D.overlayGetStruct(state.heap, cur);
            if (!pc) {
              const ip = intrinsicDefaultParentId(db, cur);
              if (ip === null) { endsAtNull = true; continue; }
              if (typeof ip === 'string') {
                if (!seen.has(ip)) work.push(ip);
                continue;
              }
              const pp = classProtoParentId(state, cur);
              if (pp !== undefined) {
                if (pp === null) endsAtNull = true;
                else if (!seen.has(pp)) work.push(pp);
                continue;
              }
              if (!cur.startsWith('builtin:') && !cur.endsWith(':proto')) anyUnknown = true;
              continue;
            }
            if (pc.kind === 'Proxy') {
              // ECMA-262 §7.3.21 + §10.5.1: OrdinaryHasInstance advances past a
              // Proxy link in the [[Prototype]] chain by invoking its
              // [[GetPrototypeOf]] trap (or forwarding to [[ProxyTarget]]).
              if (seenProxyChain.has(cur)) continue;
              seenProxyChain.add(cur);
              const pChain = resolveProxyChain(state, D.objectRef(cur, 'Object', loc), 'getPrototypeOf');
              if (pChain.revoked) state = markMayThrow(state);
              if (pChain.traps.length === 0 && pChain.targets.length === 0) {
                if (!pChain.revoked) anyUnknown = true;
                continue;
              }
              if (pChain.traps.length + pChain.targets.length > 1) multiProto = true;
              for (let ti = 0; ti < pChain.traps.length; ti++) {
                const tr = pChain.traps[ti];
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                state = r.state;
                if (!r.value || r.value.kind === D.V.BOTTOM) continue;
                const rVars = D.disjunctVariants(r.value);
                if (rVars.length > 1) multiProto = true;
                for (let pi = 0; pi < rVars.length; pi++) checkProtoValue(rVars[pi]);
              }
              for (let ti = 0; ti < pChain.targets.length; ti++) {
                const pt = pChain.targets[ti];
                if (pt && pt.kind === D.V.OBJECT && pt.objId) {
                  const ptCell = D.overlayGetStruct(state.heap, pt.objId);
                  if (ptCell) {
                    if (ptCell.protoUnknown) {
                      const fullPt = D.overlayGet(state.heap, pt.objId);
                      checkProtoOpaque(fullPt || ptCell);
                    }
                    if (ptCell.nullProto && pt.objId !== 'builtin:Object.prototype') endsAtNull = true;
                    const ptNext = D.cellProtoIds(ptCell);
                    if (ptNext.length > 0) {
                      for (let ni = 0; ni < ptNext.length; ni++) {
                        if (!seen.has(ptNext[ni])) work.push(ptNext[ni]);
                      }
                    } else if (!ptCell.nullProto && pt.objId !== 'builtin:Object.prototype') {
                      const impBt = (ptCell.kind === 'array' || ptCell.kind === 'Array') ? 'Array'
                        : (ptCell.kind === 'Class' ? 'Function' : (ptCell.typeName || ptCell.kind));
                      const impPid = (impBt && impBt !== 'Object' && impBt !== 'object' && db && dbType(db, impBt))
                        ? builtinProtoId(impBt) : 'builtin:Object.prototype';
                      if (impPid && !seen.has(impPid)) work.push(impPid);
                    }
                  } else {
                    anyUnknown = true;
                  }
                } else {
                  checkProtoValue(pt);
                }
              }
              continue;
            }
            if (pc.protoUnknown) {
              const fullPc = D.overlayGet(state.heap, cur);
              checkProtoOpaque(fullPc || pc);
            }
            if (pc.nullProto && cur !== 'builtin:Object.prototype') endsAtNull = true;
            const nextIds = D.cellProtoIds(pc);
            if (nextIds.length > 0) {
              for (let ni = 0; ni < nextIds.length; ni++) {
                if (!seen.has(nextIds[ni])) work.push(nextIds[ni]);
              }
            } else if (!pc.nullProto && cur !== 'builtin:Object.prototype') {
              const ip = intrinsicDefaultParentId(db, cur);
              if (ip === null) {
                endsAtNull = true;
              } else if (typeof ip === 'string') {
                if (!seen.has(ip)) work.push(ip);
              } else {
                const pp = classProtoParentId(state, cur);
                if (pp === null) endsAtNull = true;
                else if (typeof pp === 'string' && !seen.has(pp)) work.push(pp);
                else if (pc.kind && pc.kind !== 'Object' && pc.kind !== 'object') {
                  const impBt = (pc.kind === 'array' || pc.kind === 'Array') ? 'Array'
                    : (pc.kind === 'Class' ? 'Function' : (pc.typeName || pc.kind));
                  if (impBt && db && dbType(db, impBt)) {
                    const impPid = builtinProtoId(impBt);
                    if (impPid && !seen.has(impPid)) work.push(impPid);
                  }
                } else if (isDirectProto && !cur.startsWith('builtin:')) {
                  if (!seen.has('builtin:Object.prototype')) work.push('builtin:Object.prototype');
                }
              }
            }
          }
          if (matched && multiProto) anyUnknown = true;
        }
        if (!matched && !anyUnknown && targetBuiltin && db) {
          for (let bi = 0; bi < reachedBuiltins.length; bi++) {
            if (builtinProtoChain(db, reachedBuiltins[bi]).includes(targetBuiltin)) {
              matched = true;
              break;
            }
          }
          if (!matched && !endsAtNull && !isIntrinsicProto && !isDirectProto && cell) {
            const effType = ov.kind === D.V.CLOSURE
              ? 'Function'
              : ((cell.kind === 'array' || cell.kind === 'Array')
                ? 'Array'
                : (cell.kind === 'Class' ? 'Function' : (ov.typeName || cell.typeName || 'Object')));
            if (builtinProtoChain(db, effType).includes(targetBuiltin)) {
              matched = true;
            }
          }
        }
        if (anyUnknown) return null;
        return D.concrete(matched, 'boolean', loc);
      }
      return null;
    };
    let acc = null;
    for (let oi = 0; oi < expandedObjs.length; oi++) {
      const entry = expandedObjs[oi];
      for (let ci = 0; ci < ctorVars.length; ci++) {
        const cv = ctorVars[ci];
        if (!cv || cv.kind === D.V.BOTTOM) continue;
        const r = await evalPair(entry.ov, cv, entry.isDirectProto);
        if (!r) return { state, value: null };
        acc = acc ? D.join(acc, r) : r;
      }
    }
    return { state, value: acc };
  }

  // ECMA-262 §7.1.1 ToPrimitive(input, preferredType):
  //   1. If `input[Symbol.toPrimitive]` is a user callable, invoke it with `hint`.
  //   2. Try user-defined `toString` / `valueOf` in hint order (before built-in
  //      defaults, so instance overrides like `err.toString = fn` and Proxy
  //      `get` traps take precedence).
  //   3. Built-in fast paths (`URLSearchParams`, `URL`, `Error`, `Array`).
  // Zero overhead for non-Object values (immediate return).
  async function resolveCustomToPrimitive(ctx, state, instr, objVal, hint, loc) {
    const NON_CALLABLE_OPAQUE_TYPES = new Set([
      'String', 'Number', 'Boolean', 'BigInt', 'Symbol', 'Array', 'Object',
      'RegExp', 'Date', 'Map', 'Set', 'WeakMap', 'WeakSet', 'Error',
      'TypeError', 'RangeError', 'ReferenceError', 'SyntaxError', 'URIError', 'EvalError',
      'ArrayBuffer', 'SharedArrayBuffer', 'DataView', 'Promise', 'URL', 'URLSearchParams',
    ]);
    const mayBeCallableForPrim = (val, skipObjValueOf) => {
      if (!val || val.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(val);
      for (let i = 0; i < vs.length; i++) {
        const vv = vs[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind === D.V.CONCRETE || vv.kind === D.V.ONE_OF ||
            vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
            vv.kind === D.V.KEY_LIST) {
          continue;
        }
        if (vv.kind === D.V.OBJECT) {
          const c = vv.objId && state.heap ? D.overlayGet(state.heap, vv.objId) : null;
          if (!c || c.kind === 'Proxy' || c.kind === 'Class' || c.kind === 'Function' ||
              vv.objId === 'builtin:Function.prototype') {
            return true;
          }
          continue;
        }
        if (vv.kind === D.V.BOUND_METHOD) {
          if (skipObjValueOf && vv.ownerType === 'Object' && vv.methodName === 'valueOf') continue;
          return true;
        }
        if (vv.kind === D.V.CLOSURE || vv.boundCall) return true;
        if (vv.kind === D.V.OPAQUE) {
          if (vv.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated))) continue;
          if (vv.typeName && NON_CALLABLE_OPAQUE_TYPES.has(vv.typeName) &&
              !(vv.typeNames && vv.typeNames.size > 1) && !vv.boundCall) {
            continue;
          }
          return true;
        }
        return true;
      }
      return false;
    };
    // 1. Custom `obj[Symbol.toPrimitive](hint)` (including Proxy `get` traps / targets)
    const symRead = await readPropForIter(ctx, state, instr, objVal, { propName: 'toPrimitive', propKind: 'symbol' }, loc);
    state = symRead.state;
    if (symRead.revoked) return { state, handled: true, value: D.bottom() };
    const symFn = symRead.value;
    if (symFn && D.disjunctVariants(symFn).some(v => v && (v.kind === D.V.CLOSURE || v.boundCall))) {
      const r = await invokeCalleeValue(
        ctx, state, instr, symFn, objVal, [D.concrete(hint || 'default', 'string', loc)], loc
      );
      return { state: r.state, handled: true, value: r.value };
    }
    const symMayBeCallable = mayBeCallableForPrim(symFn, false);
    // 2. OrdinaryToPrimitive (§7.1.1.1): try `toString` / `valueOf` in hint order
    //    (takes precedence over built-in Error/URL/Array prototype defaults).
    const order = hint === 'string' ? ['toString', 'valueOf'] : ['valueOf', 'toString'];
    let anyOrdinaryMayYieldPrim = symMayBeCallable;
    for (let oi = 0; oi < order.length; oi++) {
      const mName = order[oi];
      const fnRead = await readPropForIter(ctx, state, instr, objVal, { propName: mName }, loc);
      state = fnRead.state;
      if (fnRead.revoked) return { state, handled: true, value: D.bottom() };
      const fnVal = fnRead.value;
      const userClosures = fnVal
        ? D.disjunctVariants(fnVal).filter(v => v && (v.kind === D.V.CLOSURE || v.boundCall))
        : [];
      if (userClosures.length > 0) {
        const callTarget = userClosures.length === 1 ? userClosures[0] : D.disjunct(userClosures, loc);
        const r = await invokeCalleeValue(ctx, state, instr, callTarget, objVal, [], loc);
        state = r.state;
        const rv = r.value;
        if (rv && rv.kind !== D.V.OBJECT) {
          return { state, handled: true, value: rv };
        }
        // User closure returned an Object: check if any non-closure sibling may still yield a primitive.
        const nonClosure = D.disjunctVariants(fnVal).filter(v => v && v.kind !== D.V.CLOSURE && !v.boundCall);
        if (nonClosure.length > 0 && mayBeCallableForPrim(nonClosure.length === 1 ? nonClosure[0] : D.disjunct(nonClosure, loc), mName === 'valueOf')) {
          anyOrdinaryMayYieldPrim = true;
        }
        continue;
      }
      if (!anyOrdinaryMayYieldPrim && mayBeCallableForPrim(fnVal, mName === 'valueOf')) {
        anyOrdinaryMayYieldPrim = true;
      }
    }
    // ECMA-262 §7.1.1.1 Step 6: if neither [Symbol.toPrimitive] nor any
    // OrdinaryToPrimitive method (`valueOf`, `toString`) can return a primitive
    // (including `Object.prototype.valueOf`, which always returns `this`),
    // ToPrimitive definitely throws a TypeError.
    if (!anyOrdinaryMayYieldPrim) {
      state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return { state, handled: true, value: D.bottom() };
    }
    return { state, handled: false, value: null };
  }

  async function coerceObjectToPrimitive(ctx, state, instr, val, hint, loc) {
    if (!val || val.kind === D.V.BOTTOM) return { state, value: val };
    const isRefinedJsonObj = (v) => !!(v && v.kind === D.V.OPAQUE && v.jsonDecoded &&
      v.refinedProps && GEN.refinementLive(ctx, v.refinedProps) &&
      (hasOwn(v.refinedProps, 'toString') || hasOwn(v.refinedProps, 'valueOf')));
    if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
      let anyCoercible = false;
      for (let i = 0; i < val.variants.length; i++) {
        const vi = val.variants[i];
        if (vi && (vi.kind === D.V.OBJECT || isRefinedJsonObj(vi))) { anyCoercible = true; break; }
      }
      if (!anyCoercible) return { state, value: val };
      const outVals = [];
      let curSt = state;
      let anyThrew = false;
      for (let i = 0; i < val.variants.length; i++) {
        const vv = val.variants[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind !== D.V.OBJECT && vv.kind !== D.V.DISJUNCT && !isRefinedJsonObj(vv)) {
          outVals.push(vv);
          continue;
        }
        const wasDefThrow = D.isDefiniteThrow(curSt);
        const r = await coerceObjectToPrimitive(ctx, curSt, instr, vv, hint, loc);
        if (!wasDefThrow && D.isDefiniteThrow(r.state)) {
          anyThrew = true;
          curSt = D.setDefiniteThrow(r.state, false);
        } else {
          curSt = r.state;
        }
        if (r.value && r.value.kind !== D.V.BOTTOM) outVals.push(r.value);
      }
      if (outVals.length === 0 && anyThrew) {
        curSt = markDefiniteThrow(ctx, curSt, D.opaque([], 'TypeError', loc), loc);
        return { state: curSt, value: D.bottom() };
      }
      if (anyThrew) curSt = markMayThrow(curSt);
      return { state: curSt, value: outVals.length > 0 ? D.joinMany(outVals, ctx.typeDB) : val };
    }
    if (isRefinedJsonObj(val)) {
      const custom = await resolveCustomToPrimitive(ctx, state, instr, val, hint, loc);
      state = custom.state;
      if (custom.handled) return { state, value: custom.value };
      return { state, value: val };
    }
    if (val.kind !== D.V.OBJECT || !val.objId) return { state, value: val };
    const cell = D.overlayGet(state.heap, val.objId);
    if (!cell) return { state, value: val };
    if (!ctx.step.inToPrimitive) ctx.step.inToPrimitive = new Set();
    const guardKey = val.objId + ':' + hint;
    if (ctx.step.inToPrimitive.has(guardKey)) return { state, value: val };
    const objVia = (val._via && val._via.length > 0) ? val._via : null;
    const wrapObjVia = (st, v, extraVia) => {
      let via = objVia;
      if (extraVia && extraVia.length > 0) via = via ? D.mergeVia(via, extraVia) : extraVia;
      if (via && via.length > 0 && v && v.kind !== D.V.BOTTOM &&
          ((v.labels && v.labels.size > 0) || v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE || v.boundCall)) {
        return { state: st, value: D.withVia(v, via) };
      }
      return { state: st, value: v };
    };
    ctx.step.inToPrimitive.add(guardKey);
    try {
      const custom = await resolveCustomToPrimitive(ctx, state, instr, val, hint, loc);
      state = custom.state;
      if (custom.handled) return wrapObjVia(state, custom.value);
      // Unwrap transparent Proxy target for built-in default coercions below.
      let effVal = val;
      let effCell = cell;
      if (effCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, val, null);
        if (chain.targets.length === 1 && chain.targets[0].kind === D.V.OBJECT && chain.targets[0].objId) {
          const tc = D.overlayGet(state.heap, chain.targets[0].objId);
          if (tc) { effVal = chain.targets[0]; effCell = tc; }
        }
      }
      // 3. Built-in boxed primitive wrappers (`new String(v)` / `new Number(v)` / `new Boolean(v)`)
      //    and live objects with well-known string coercion
      const boxedPrim = D.cellMeta(effCell, 'primitiveValue');
      if (boxedPrim && boxedPrim.kind !== D.V.BOTTOM) {
        return wrapObjVia(state, boxedPrim);
      }
      if (hint !== 'number') {
        if (effCell.kind === 'URLSearchParams' || effVal.typeName === 'URLSearchParams') {
          const ser = serializeUrlSearchParamsValue(state, effVal, loc);
          if (ser) return wrapObjVia(state, ser);
        }
        if ((effCell.kind === 'URL' || effVal.typeName === 'URL') && effCell.fields && effCell.fields.href) {
          return wrapObjVia(state, effCell.fields.href);
        }
        if (effCell.kind === 'RegExp') {
          const reMeta = D.cellMeta(effCell, 'regexVal');
          if (reMeta && reMeta.kind === D.V.CONCRETE && reMeta.value && typeof reMeta.value === 'object') {
            const src = RX.regexSourceOf(reMeta.value);
            if (src) {
              const s = '/' + (src.pattern || '(?:)') + '/' + (src.flags || '');
              return wrapObjVia(state, D.withFormula(D.concrete(s, 'string', loc, reMeta.labels), SMT.mkConst(s)), reMeta._via);
            }
          }
        }
        if (effVal.typeName && ERROR_CTORS.has(effVal.typeName) && effCell.fields) {
          const nm = effCell.fields.name && effCell.fields.name.kind === D.V.CONCRETE
            ? String(effCell.fields.name.value) : effVal.typeName;
          const mv = effCell.fields.message;
          if (mv && mv.kind === D.V.CONCRETE && typeof mv.value === 'string') {
            const s = mv.value ? (nm + ': ' + mv.value) : nm;
            return wrapObjVia(state, D.withFormula(D.concrete(s, 'string', loc, mv.labels), SMT.mkConst(s)), mv._via);
          }
          if (mv && mv.kind === D.V.OPAQUE) {
            return wrapObjVia(state, D.opaque(mv.assumptionIds || [], 'String', loc, mv.labels), mv._via);
          }
        }
      }
      // 4. Built-in Array default coercion (`[a, b] -> "a,b"`)
      if (isArrayCell(effVal, effCell)) {
        const info = inspectArrayCell(effCell);
        const isExactArr = info.exactLen !== null &&
          !D.cellMeta(effCell, 'widened') && !D.cellMeta(effCell, 'any');
        if (isExactArr) {
          let allConc = true;
          const parts = [];
          let labels = effVal.labels || D.EMPTY_LABELS;
          let elemVia = effVal._via || null;
          const idSet = new Set(effVal.assumptionIds || []);
          let firstCoerced = null;
          for (let i = 0; i < info.exactLen; i++) {
            const k = String(i);
            let ev;
            if (effCell.getters && hasOwn(effCell.getters, k)) {
              const gVal = effCell.getters[k];
              if (gVal && (gVal.kind === D.V.CLOSURE || gVal.boundCall || gVal.kind === D.V.DISJUNCT)) {
                const gr = await invokeCalleeValue(ctx, state, instr, gVal, effVal, [], loc);
                state = gr.state;
                ev = unwrapPromiseValue(gr.value);
              } else {
                ev = D.concrete(undefined, undefined, loc);
              }
            } else {
              ev = hasOwn(info.fields, k) ? unwrapPromiseValue(info.fields[k]) : D.concrete(undefined, undefined, loc);
            }
            if (ev && (ev.kind === D.V.OBJECT || ev.kind === D.V.DISJUNCT)) {
              const er = await coerceObjectToPrimitive(ctx, state, instr, ev, 'string', loc);
              state = er.state;
              ev = er.value;
            }
            if (i === 0) firstCoerced = ev;
            if (ev && ev.labels && ev.labels.size > 0) labels = mergeLabelSets(labels, ev.labels);
            if (ev && ev._via && ev._via.length > 0) elemVia = D.mergeVia(elemVia, ev._via);
            if (ev && ev.assumptionIds) for (const id of ev.assumptionIds) idSet.add(id);
            if (ev && ev.kind === D.V.CONCRETE) {
              parts.push(ev.value == null ? '' : String(ev.value));
            } else {
              allConc = false;
            }
          }
          const ids = idSet.size > 0 ? Array.from(idSet) : [];
          if (allConc) {
            const joinedStr = parts.join(',');
            let out = D.withFormula(D.concrete(joinedStr, 'string', loc, labels), SMT.mkConst(joinedStr));
            if (ids.length > 0) out = D.withAssumptionIds(out, ids);
            return wrapObjVia(state, out, elemVia);
          }
          if (info.exactLen === 1 && firstCoerced && isStringLikeValue(firstCoerced)) {
            return wrapObjVia(state, firstCoerced, elemVia);
          }
          return wrapObjVia(state, D.opaque(ids, 'String', loc, labels), elemVia);
        }
        // Widened or dynamic-length Array: iteratively traverse all reachable
        // array elements with a visited object-id set so cyclic widened-array
        // graphs (e.g. `a = a.concat(b)` across merged objects) run in O(V + E)
        // instead of O(V!) while preserving every nested taint label, assumption
        // id, getter, and custom Symbol.toPrimitive/toString/valueOf side effect.
        let labels = effVal.labels || D.EMPTY_LABELS;
        let elemVia = effVal._via || null;
        const idSet = new Set(effVal.assumptionIds || []);
        const absorbMeta = (ev) => {
          if (!ev) return;
          if (ev.labels && ev.labels.size > 0) labels = mergeLabelSets(labels, ev.labels);
          if (ev._via && ev._via.length > 0) elemVia = D.mergeVia(elemVia, ev._via);
          if (ev.assumptionIds) {
            for (let k = 0; k < ev.assumptionIds.length; k++) idSet.add(ev.assumptionIds[k]);
          }
        };
        const seenObjs = new Set([effVal.objId]);
        if (val.objId !== effVal.objId) seenObjs.add(val.objId);
        const arrWork = [{ v: effVal, c: effCell, info }];
        for (let wi = 0; wi < arrWork.length; wi++) {
          const cur = arrWork[wi];
          absorbMeta(cur.v);
          const elemSources = [];
          if (cur.info.joinedElems) elemSources.push(cur.info.joinedElems);
          if (cur.c.getters) {
            for (const gk in cur.c.getters) {
              if (!/^\d+$/.test(gk)) continue;
              const gVal = cur.c.getters[gk];
              if (gVal && (gVal.kind === D.V.CLOSURE || gVal.boundCall || gVal.kind === D.V.DISJUNCT)) {
                const gr = await invokeCalleeValue(ctx, state, instr, gVal, cur.v, [], loc);
                state = gr.state;
                if (gr.value && gr.value.kind !== D.V.BOTTOM) elemSources.push(gr.value);
              }
            }
          }
          for (let si = 0; si < elemSources.length; si++) {
            const unwrapped = unwrapPromiseValue(elemSources[si]);
            const vars = D.disjunctVariants(unwrapped);
            for (let vi = 0; vi < vars.length; vi++) {
              const ev = vars[vi];
              if (!ev || ev.kind === D.V.BOTTOM) continue;
              if (ev.kind !== D.V.OBJECT || !ev.objId) {
                absorbMeta(ev);
                continue;
              }
              absorbMeta(ev);
              if (seenObjs.has(ev.objId)) continue;
              seenObjs.add(ev.objId);
              const ec = D.overlayGet(state.heap, ev.objId);
              if (!ec) continue;
              const subGuard = ev.objId + ':string';
              if (ctx.step.inToPrimitive.has(subGuard)) continue;
              if (ec.kind !== 'Proxy' && isArrayCell(ev, ec)) {
                const eInfo = inspectArrayCell(ec);
                const eIsExact = eInfo.exactLen !== null &&
                  !D.cellMeta(ec, 'widened') && !D.cellMeta(ec, 'any');
                if (!eIsExact && !D.cellMeta(ec, 'primitiveValue')) {
                  ctx.step.inToPrimitive.add(subGuard);
                  let subCustom;
                  try {
                    subCustom = await resolveCustomToPrimitive(ctx, state, instr, ev, 'string', loc);
                  } finally {
                    ctx.step.inToPrimitive.delete(subGuard);
                  }
                  state = subCustom.state;
                  if (subCustom.handled) {
                    absorbMeta(subCustom.value);
                  } else {
                    arrWork.push({ v: ev, c: ec, info: eInfo });
                  }
                  continue;
                }
              }
              const er = await coerceObjectToPrimitive(ctx, state, instr, ev, 'string', loc);
              state = er.state;
              absorbMeta(er.value);
            }
          }
        }
        const ids = idSet.size > 0 ? Array.from(idSet) : [];
        return wrapObjVia(state, D.opaque(ids, 'String', loc, labels), elemVia);
      }
      return { state, value: val };
    } finally {
      ctx.step.inToPrimitive.delete(guardKey);
    }
  }

  async function readPropForIter(ctx, state, instr, objVal, propSpec, loc) {
    if (objVal && objVal.kind === D.V.OBJECT && objVal.objId) {
      const c = D.overlayGet(state.heap, objVal.objId);
      if (c && c.kind === 'Proxy') {
        const chain = resolveProxyChain(state, objVal, 'get');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markMayThrow(state);
          return { state, value: D.bottom(), revoked: true, proxyChain: chain };
        }
        if (chain.revoked) state = markMayThrow(state);
        const keyVal = propSpec.propKind === 'symbol'
          ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propSpec.propName }))
          : D.concrete(propSpec.propName, 'string', loc);
        let outVal = null;
        for (let ti = 0; ti < chain.traps.length; ti++) {
          const tr = chain.traps[ti];
          const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, keyVal, objVal], loc);
          state = r.state;
          if (r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
        for (let ti = 0; ti < chain.targets.length; ti++) {
          const pv = propLookupForVariant(ctx, state, chain.targets[ti], propSpec, loc);
          if (pv && pv.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, pv, ctx.typeDB) : pv;
          }
        }
        return { state, value: outVal || D.concrete(undefined, undefined, loc), revoked: false, proxyChain: chain };
      }
    }
    return {
      state,
      value: propLookupForVariant(ctx, state, objVal, propSpec, loc),
      revoked: false,
      proxyChain: null,
    };
  }

  // Program-derived threshold widening + state-fingerprint cycle detection for
  // user-defined `[Symbol.iterator]` / `[Symbol.asyncIterator]` objects and
  // `Proxy`-trapped or `Proxy`-wrapped iterables (zero magic caps).
  async function materializeCustomIterable(ctx, state, instr, srcVal, isAsyncIter, loc) {
    if (!srcVal || srcVal.kind !== D.V.OBJECT || !srcVal.objId) return null;
    if (!ctx.step.inCustomIter) ctx.step.inCustomIter = new Set();
    const guardKey = srcVal.objId + ':' + (isAsyncIter ? 'a' : 's');
    if (ctx.step.inCustomIter.has(guardKey)) return null;
    ctx.step.inCustomIter.add(guardKey);
    try {
      const srcCell = D.overlayGet(state.heap, srcVal.objId);
      const isProxySrc = !!(srcCell && srcCell.kind === 'Proxy');
      const iterSym = isAsyncIter ? 'asyncIterator' : 'iterator';
      let iterRead = await readPropForIter(ctx, state, instr, srcVal, { propName: iterSym, propKind: 'symbol' }, loc);
      state = iterRead.state;
      if (iterRead.revoked) return { state, items: [], exact: true };
      let iterMethod = iterRead.value;
      let usingAsync = !!isAsyncIter;
      if ((!iterMethod || iterMethod.kind === D.V.BOTTOM ||
           (iterMethod.kind === D.V.CONCRETE && iterMethod.value == null)) && isAsyncIter) {
        iterRead = await readPropForIter(ctx, state, instr, srcVal, { propName: 'iterator', propKind: 'symbol' }, loc);
        state = iterRead.state;
        if (iterRead.revoked) return { state, items: [], exact: true };
        iterMethod = iterRead.value;
        usingAsync = false;
      }
      if (!iterMethod || iterMethod.kind === D.V.BOTTOM ||
          (iterMethod.kind === D.V.CONCRETE && iterMethod.value == null)) {
        return null;
      }
      const iterVars = D.disjunctVariants(iterMethod);
      const hasCallable = iterVars.some(v => v && (v.kind === D.V.CLOSURE || v.boundCall));

      // Proxy wrapping a built-in iterable (`Array`, `Set`, `Map`, `Generator`,
      // `Iterator`, `TypedArray`, `Arguments`) whose `[Symbol.iterator]` resolves
      // to `DEFAULT_ITERATOR_METHOD`: unwrap the underlying target and, for array-like
      // targets, read `length` and each element through the Proxy's `get` trap chain.
      if (!hasCallable) {
        const hasBuiltinIter = isProxySrc && iterVars.some(v =>
          v && v.kind === D.V.BOUND_METHOD && v.methodName === DEFAULT_ITERATOR_METHOD);
        if (!hasBuiltinIter) return null;
        const targetChain = resolveProxyChain(state, srcVal, null);
        if (targetChain.revoked && targetChain.targets.length === 0) {
          state = markMayThrow(state);
          return { state, items: [], exact: true };
        }
        if (targetChain.revoked) state = markMayThrow(state);
        const items = [];
        let exact = targetChain.targets.length === 1;
        let matched = false;
        for (let ti = 0; ti < targetChain.targets.length; ti++) {
          const pt = targetChain.targets[ti];
          if (!pt || pt.kind !== D.V.OBJECT || !pt.objId) continue;
          const ptc = D.overlayGet(state.heap, pt.objId);
          if (!ptc) continue;
          if (isArrayCell(pt, ptc) || ptc.kind === 'Arguments' || ptc.kind === 'TypedArray') {
            matched = true;
            const lenRead = await readPropForIter(ctx, state, instr, srcVal, { propName: 'length' }, loc);
            state = lenRead.state;
            const info = inspectArrayCell(ptc);
            let exactLen = null;
            if (lenRead.value && lenRead.value.kind === D.V.CONCRETE &&
                typeof lenRead.value.value === 'number' &&
                Number.isInteger(lenRead.value.value) && lenRead.value.value >= 0) {
              exactLen = lenRead.value.value;
            } else if (info.exactLen !== null) {
              exactLen = info.exactLen;
            }
            if (exactLen !== null) {
              for (let i = 0; i < exactLen; i++) {
                const elemRead = await readPropForIter(ctx, state, instr, srcVal, { propName: String(i) }, loc);
                state = elemRead.state;
                items.push(elemRead.value);
              }
            } else {
              exact = false;
              const getChain = resolveProxyChain(state, srcVal, 'get');
              let joined = info.joinedElems || null;
              const dynIdx = D.opaque([], 'Number', loc);
              for (let gi = 0; gi < getChain.traps.length; gi++) {
                const tr = getChain.traps[gi];
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, dynIdx, srcVal], loc);
                state = r.state;
                if (r.value && r.value.kind !== D.V.BOTTOM) {
                  joined = joined ? D.join(joined, r.value, ctx.typeDB) : r.value;
                }
              }
              if (joined) items.push(joined);
            }
          } else if (isSetCell(pt, ptc) || isGeneratorCell(pt, ptc)) {
            matched = true;
            state = raiseGeneratorThrow(state, ptc);
            const se = collectSetElements(ptc);
            if (!se.exact) exact = false;
            for (let i = 0; i < se.items.length; i++) items.push(se.items[i]);
          } else if (isMapCell(pt, ptc)) {
            matched = true;
            const me = collectMapEntries(ptc, loc);
            if (me.hasDynamic || (ptc.maybeAbsentEntries && ptc.maybeAbsentEntries.size > 0)) exact = false;
            for (let i = 0; i < me.entries.length; i++) {
              const pair = allocArrayFromValues(
                ctx, state, instr, 'pmi' + i, [me.entries[i].key, me.entries[i].val], 2, loc
              );
              state = pair.state;
              items.push(pair.ref);
            }
          } else if (ptc.kind === 'URLSearchParams' || ptc.kind === 'Headers' || ptc.kind === 'FormData') {
            matched = true;
            const fbLabel = ptc.kind === 'URLSearchParams' ? 'url'
              : (ptc.kind === 'FormData' ? 'postMessage' : 'network');
            let wi = 0;
            if (ptc.entries) {
              for (const k in ptc.entries) {
                const pair = allocArrayFromValues(
                  ctx, state, instr, 'pwi' + (wi++),
                  [D.concrete(k, 'string', loc), ptc.entries[k]], 2, loc
                );
                state = pair.state;
                items.push(pair.ref);
              }
            }
            const ptAny = D.cellMeta(ptc, 'any');
            if (ptAny) {
              exact = false;
              const pair = allocArrayFromValues(
                ctx, state, instr, 'pwi' + (wi++),
                [D.opaque([], 'String', loc), ptAny], 2, loc
              );
              state = pair.state;
              items.push(pair.ref);
            }
            if (D.cellMeta(ptc, 'tainted')) {
              exact = false;
              const tv = D.opaque(pt.assumptionIds || [], 'String', loc,
                mergeLabelSets(pt.labels, D.freezeSet([fbLabel])));
              const pair = allocArrayFromValues(ctx, state, instr, 'pwi' + (wi++), [tv, tv], 2, loc);
              state = pair.state;
              items.push(pair.ref);
            }
            if (ptc.maybeAbsentEntries && ptc.maybeAbsentEntries.size > 0) exact = false;
          }
        }
        return matched ? { state, items, exact } : null;
      }

      const itRes = await invokeCalleeValue(ctx, state, instr, iterMethod, srcVal, [], loc);
      state = itRes.state;
      const iterObj = unwrapPromiseValue(itRes.value);
      if (!iterObj || iterObj.kind !== D.V.OBJECT || !iterObj.objId) return null;
      const iterCell = D.overlayGet(state.heap, iterObj.objId);
      if (iterCell && (iterCell.kind === 'Generator' || iterCell.kind === 'Iterator')) {
        const se = collectSetElements(iterCell);
        return { state, items: se.items.slice(), exact: se.exact };
      }
      const nextRead = await readPropForIter(ctx, state, instr, iterObj, { propName: 'next' }, loc);
      state = nextRead.state;
      if (nextRead.revoked) return { state, items: [], exact: true };
      const nextMethod = nextRead.value;
      const nextClosures = nextMethod
        ? D.disjunctVariants(nextMethod).filter(v => v && (v.kind === D.V.CLOSURE || v.boundCall))
        : [];
      if (nextClosures.length === 0) return null;

      // Derive finite numeric threshold bounds solely from constants appearing in
      // `next()`'s IR, the iterator's initial fields, and referenced array lengths.
      let minThresh = 0;
      let maxThresh = 0;
      const observeBound = (n) => {
        if (typeof n === 'number' && Number.isFinite(n)) {
          if (n < minThresh) minThresh = n;
          if (n > maxThresh) maxThresh = n;
        }
      };
      for (let ci = 0; ci < nextClosures.length; ci++) {
        const nc = nextClosures[ci];
        const fn = nc.functionId ? getFunctionById(ctx.module, nc.functionId) : null;
        if (fn && fn.cfg) {
          for (const [, blk] of fn.cfg.blocks) {
            for (const ins of blk.instructions) {
              if (ins.op === OP.CONST && typeof ins.value === 'number') observeBound(ins.value);
            }
          }
        }
        if (nc.captures) {
          for (const cap of nc.captures) {
            if (!cap) continue;
            const envIds = cap.envCellIds ? Array.from(cap.envCellIds) : (cap.envCellId ? [cap.envCellId] : []);
            for (let ei = 0; ei < envIds.length; ei++) {
              const ec = D.overlayGet(state.heap, envIds[ei]);
              const ev = ec && ec.fields ? ec.fields[cap.slotKey] : null;
              if (ev && ev.kind === D.V.CONCRETE && typeof ev.value === 'number') observeBound(ev.value);
              if (ev && ev.kind === D.V.OBJECT && ev.objId) {
                const cc = D.overlayGet(state.heap, ev.objId);
                if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v) {
                  const cv = cc.fields.v;
                  if (cv.kind === D.V.CONCRETE && typeof cv.value === 'number') observeBound(cv.value);
                  if (cv.kind === D.V.OBJECT && cv.objId) {
                    const tc = D.overlayGet(state.heap, cv.objId);
                    if (tc && tc.fields && tc.fields.length && tc.fields.length.kind === D.V.CONCRETE) {
                      observeBound(tc.fields.length.value);
                    }
                  }
                } else if (cc && cc.fields && cc.fields.length && cc.fields.length.kind === D.V.CONCRETE) {
                  observeBound(cc.fields.length.value);
                }
              }
            }
          }
        }
      }
      const collectCellBounds = (objRef) => {
        if (!objRef || objRef.kind !== D.V.OBJECT || !objRef.objId) return;
        const c = D.overlayGet(state.heap, objRef.objId);
        if (!c || !c.fields) return;
        for (const k in c.fields) {
          const fv = c.fields[k];
          if (fv && fv.kind === D.V.CONCRETE && typeof fv.value === 'number') observeBound(fv.value);
          if (fv && fv.kind === D.V.OBJECT && fv.objId) {
            const fc = D.overlayGet(state.heap, fv.objId);
            if (fc && fc.fields && fc.fields.length && fc.fields.length.kind === D.V.CONCRETE) {
              observeBound(fc.fields.length.value);
            }
          }
        }
      };
      collectCellBounds(srcVal);
      collectCellBounds(iterObj);

      const snapshotIterState = (st) => {
        const parts = [];
        let outOfBounds = false;
        const checkVal = (v) => {
          if (v && v.kind === D.V.CONCRETE && typeof v.value === 'number' &&
              (v.value > maxThresh + 1 || v.value < minThresh - 1)) {
            outOfBounds = true;
          }
        };
        const ic = D.overlayGet(st.heap, iterObj.objId);
        if (ic && ic.fields) {
          const ks = Object.keys(ic.fields).sort();
          for (let i = 0; i < ks.length; i++) {
            const fv = ic.fields[ks[i]];
            checkVal(fv);
            parts.push('i:' + ks[i] + '=' + (fv ? D.valueFingerprint(fv, true) : ''));
          }
        }
        for (let ci = 0; ci < nextClosures.length; ci++) {
          const nc = nextClosures[ci];
          if (!nc.captures) continue;
          for (const cap of nc.captures) {
            if (!cap) continue;
            const envIds = cap.envCellIds ? Array.from(cap.envCellIds).sort() : (cap.envCellId ? [cap.envCellId] : []);
            for (let ei = 0; ei < envIds.length; ei++) {
              const ec = D.overlayGet(st.heap, envIds[ei]);
              const ev = ec && ec.fields ? ec.fields[cap.slotKey] : null;
              if (ev && ev.kind === D.V.OBJECT && ev.objId) {
                const cc = D.overlayGet(st.heap, ev.objId);
                if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v) {
                  checkVal(cc.fields.v);
                  parts.push('c:' + cap.slotKey + '@' + envIds[ei] + '=' + D.valueFingerprint(cc.fields.v, true));
                }
              }
            }
          }
        }
        return { sig: parts.join('|'), outOfBounds };
      };

      const items = [];
      let exact = true;
      const seenStepSigs = new Set();
      while (true) {
        if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
          exact = false;
          break;
        }
        const snap = snapshotIterState(state);
        if (seenStepSigs.has(snap.sig) || snap.outOfBounds) {
          exact = false;
          break;
        }
        seenStepSigs.add(snap.sig);
        const stepCall = await invokeCalleeValue(ctx, state, instr, nextMethod, iterObj, [], loc);
        state = stepCall.state;
        let stepObj = stepCall.value;
        if (usingAsync && stepObj && stepObj.rejectionValue) {
          state = D.addPendingThrown(state, stepObj.rejectionValue, ctx.typeDB);
        }
        stepObj = unwrapPromiseValue(stepObj);
        if (!stepObj || stepObj.kind !== D.V.OBJECT || !stepObj.objId) {
          exact = false;
          break;
        }
        const doneRead = await readPropForIter(ctx, state, instr, stepObj, { propName: 'done' }, loc);
        state = doneRead.state;
        const valRead = await readPropForIter(ctx, state, instr, stepObj, { propName: 'value' }, loc);
        state = valRead.state;
        const doneVal = doneRead.value;
        let valVal = valRead.value;
        const doneTruth = D.truthiness(doneVal);
        if (doneTruth === true) {
          break;
        }
        if (usingAsync && valVal && valVal.rejectionValue) {
          state = D.addPendingThrown(state, valVal.rejectionValue, ctx.typeDB);
        }
        if (usingAsync) valVal = unwrapPromiseValue(valVal);
        if (doneTruth === false) {
          items.push(valVal);
          continue;
        }
        if (valVal && valVal.kind !== D.V.BOTTOM) items.push(valVal);
        exact = false;
        break;
      }
      return { state, items, exact, iterObj };
    } finally {
      ctx.step.inCustomIter.delete(guardKey);
    }
  }

  async function applyBinOp(ctx, state, instr) {
    let left = D.getReg(state, instr.left);
    const rawLeft = instr.left ? D.overlayGet(state.regs, instr.left) : undefined;
    const rawRight = instr.right ? D.overlayGet(state.regs, instr.right) : undefined;
    let right = D.getReg(state, instr.right);
    const loc = instrLoc(ctx, instr);
    const op = instr.operator;
    if ((rawLeft && rawLeft.kind === D.V.BOTTOM) ||
        (rawRight && rawRight.kind === D.V.BOTTOM && op !== '||' && op !== '&&' && op !== '??')) {
      return D.setReg(state, instr.dest, D.bottom());
    }
    const throwInfo = binOpThrowInfo(op, left, right);
    if (throwInfo) {
      if (throwInfo.kind === 'definite') {
        state = markDefiniteThrow(ctx, state, D.opaque([], throwInfo.errorType, loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      state = markMayThrow(state);
    }
    if (op === 'in') {
      if (instr.isWithCheck && right && (right.kind === D.V.OPAQUE || right.kind === D.V.TOP)) {
        return D.setReg(state, instr.dest, D.concrete(false, 'boolean', loc));
      }
      if (!instr.isPrivateIn && right && right.kind === D.V.OBJECT && right.objId) {
        const rCell = D.overlayGet(state.heap, right.objId);
        if (rCell && rCell.kind === 'Proxy') {
          const chain = resolveProxyChain(state, right, 'has');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
            return D.setReg(state, instr.dest, D.bottom());
          }
          if (chain.revoked) state = markMayThrow(state);
          let trapOut = null;
          let trapKey = left || D.concrete(undefined, undefined, loc);
          if (trapKey.kind === D.V.CONCRETE && typeof trapKey.value !== 'string' && typeof trapKey.value !== 'symbol') {
            let sk = D.concrete(String(trapKey.value), 'string', loc, trapKey.labels);
            if (trapKey.assumptionIds && trapKey.assumptionIds.length > 0) {
              sk = D.withAssumptionIds(sk, trapKey.assumptionIds);
            }
            trapKey = sk;
          } else if (trapKey.kind === D.V.ONE_OF && Array.isArray(trapKey.values) &&
              trapKey.values.length > 0 && trapKey.values.every(x => typeof x !== 'symbol') &&
              !trapKey.values.every(x => typeof x === 'string')) {
            let sk = D.oneOf(trapKey.values.map(x => String(x)), 'string', loc, trapKey.labels);
            if (trapKey.assumptionIds && trapKey.assumptionIds.length > 0) {
              sk = D.withAssumptionIds(sk, trapKey.assumptionIds);
            }
            trapKey = sk;
          } else if (trapKey.kind === D.V.INTERVAL) {
            trapKey = D.opaque(trapKey.assumptionIds || [], 'String', loc, trapKey.labels);
          } else if (trapKey.kind === D.V.OPAQUE && trapKey.typeName !== 'String' && trapKey.typeName !== 'Symbol' &&
              (trapKey.jsonDecoded || trapKey.typeName === 'Number' || trapKey.typeName === 'Boolean' ||
               trapKey.typeName === 'BigInt')) {
            trapKey = D.opaque(trapKey.assumptionIds || [], 'String', loc, trapKey.labels);
          }
          let anyTrapBottom = false;
          for (const trEntry of chain.traps) {
            const r = await invokeCalleeValue(ctx, state, instr, trEntry.trap, trEntry.handler, [trEntry.target, trapKey], loc);
            state = r.state;
            if (!r.value || r.value.kind === D.V.BOTTOM) { anyTrapBottom = true; continue; }
            const tr = D.truthiness(r.value);
            const outB = tr !== null
              ? D.withFormula(D.concrete(tr, 'boolean', loc), SMT.mkConst(tr))
              : D.opaque(r.value && r.value.assumptionIds ? r.value.assumptionIds : [], 'Boolean', loc, r.value && r.value.labels);
            trapOut = trapOut ? D.join(trapOut, outB, ctx.typeDB) : outB;
          }
          if (chain.targets.length === 0) {
            return D.setReg(state, instr.dest, trapOut || (anyTrapBottom ? D.bottom() : D.opaque([], 'Boolean', loc)));
          }
          right = chain.targets.length === 1 ? chain.targets[0] : D.disjunct(chain.targets, loc);
          if (trapOut) {
            const res = evalObjectHasKey(state, right, left, false, loc, ctx.typeDB, ctx);
            const combined = res ? D.join(trapOut, res, ctx.typeDB) : D.opaque([], 'Boolean', loc);
            return D.setReg(state, instr.dest, combined);
          }
        }
      }
      if (instr.isPrivateIn && left && left.kind === D.V.CONCRETE && typeof left.value === 'string') {
        // ES2022 `#priv in obj`: checks own private field/method/accessor directly on heap cell.
        const privKey = left.value;
        const rVars = D.disjunctVariants(unwrapPromiseValue(right));
        let acc = null;
        let allKnown = rVars.length > 0;
        for (const rv of rVars) {
          if (rv && rv.kind === D.V.OBJECT && rv.objId) {
            const cell = D.overlayGet(state.heap, rv.objId);
            if (cell) {
              const has = D.cellMapGet(cell, 'privates', privKey) !== undefined ||
                D.cellMapGet(cell, 'privateGetters', privKey) !== undefined ||
                D.cellMapGet(cell, 'privateSetters', privKey) !== undefined;
              const bVal = D.withFormula(D.concrete(has, 'boolean', loc), SMT.mkConst(has));
              acc = acc ? D.join(acc, bVal, ctx.typeDB) : bVal;
              continue;
            }
          }
          allKnown = false;
          break;
        }
        if (allKnown && acc) return D.setReg(state, instr.dest, acc);
      }
      const inRes = evalObjectHasKey(state, right, left, !instr.isPrivateIn, loc, ctx.typeDB, ctx);
      if (inRes) return D.setReg(state, instr.dest, inRes);
    }
    if (op === 'instanceof') {
      const rVars = D.disjunctVariants(unwrapPromiseValue(right));
      let hasCustomHook = false;
      let allCustomHook = rVars.length > 0;
      let hookResult = null;
      let anyHookBottom = false;
      for (let ri = 0; ri < rVars.length; ri++) {
        const rv = rVars[ri];
        const symFn = rv && (rv.kind === D.V.OBJECT || rv.kind === D.V.CLOSURE || rv.boundCall)
          ? propLookupForVariant(ctx, state, rv, { propName: 'hasInstance', propKind: 'symbol' }, loc)
          : null;
        const callables = symFn
          ? D.disjunctVariants(symFn).filter(v => v && (v.kind === D.V.CLOSURE || v.boundCall))
          : [];
        if (callables.length > 0) {
          hasCustomHook = true;
          for (let ci = 0; ci < callables.length; ci++) {
            const hr = await invokeCalleeValue(ctx, state, instr, callables[ci], rv, [left], loc);
            state = hr.state;
            if (!hr.value || hr.value.kind === D.V.BOTTOM) { anyHookBottom = true; continue; }
            const tr = D.truthiness(hr.value);
            const bv = tr !== null
              ? D.withFormula(D.concrete(tr, 'boolean', loc), SMT.mkConst(tr))
              : D.opaque([], 'Boolean', loc);
            hookResult = hookResult ? D.join(hookResult, bv, ctx.typeDB) : bv;
          }
        } else {
          allCustomHook = false;
        }
      }
      if (hasCustomHook) {
        if (allCustomHook && (hookResult || anyHookBottom)) return D.setReg(state, instr.dest, hookResult || D.bottom());
        const io = await evalProtoInstanceof(ctx, state, left, right, loc, instr);
        state = io.state;
        if (io.threw && !hookResult) return D.setReg(state, instr.dest, D.bottom());
        const combined = (io.value && hookResult) ? D.join(hookResult, io.value, ctx.typeDB) : (hookResult || io.value);
        if (combined) return D.setReg(state, instr.dest, combined);
      }
      const io = await evalProtoInstanceof(ctx, state, left, right, loc, instr);
      state = io.state;
      if (io.threw) return D.setReg(state, instr.dest, D.bottom());
      if (io.value) return D.setReg(state, instr.dest, io.value);
    }
    // ECMA-262 implicit ToPrimitive coercions on Object operands:
    if (op === '+') {
      const hint = instr.isTemplateConcat ? 'string' : 'default';
      if (left && (left.kind === D.V.OBJECT || left.kind === D.V.DISJUNCT)) {
        const lr = await coerceObjectToPrimitive(ctx, state, instr, left, hint, loc);
        state = lr.state; left = lr.value;
      }
      if (right && (right.kind === D.V.OBJECT || right.kind === D.V.DISJUNCT)) {
        const rr = await coerceObjectToPrimitive(ctx, state, instr, right, hint, loc);
        state = rr.state; right = rr.value;
      }
    } else if (op === '-' || op === '*' || op === '/' || op === '%' || op === '**' ||
               op === '&' || op === '|' || op === '^' || op === '<<' || op === '>>' || op === '>>>' ||
               op === '<' || op === '<=' || op === '>' || op === '>=') {
      if (left && (left.kind === D.V.OBJECT || left.kind === D.V.DISJUNCT)) {
        const lr = await coerceObjectToPrimitive(ctx, state, instr, left, 'number', loc);
        state = lr.state; left = lr.value;
      }
      if (right && (right.kind === D.V.OBJECT || right.kind === D.V.DISJUNCT)) {
        const rr = await coerceObjectToPrimitive(ctx, state, instr, right, 'number', loc);
        state = rr.state; right = rr.value;
      }
    } else if ((op === '==' || op === '!=') &&
               !D.areSameValueRegs(ctx, state, instr.left, instr.right)) {
      const isNonNullishPrim = (v) => {
        if (!v) return false;
        if (v.kind === D.V.CONCRETE) return v.value != null && typeof v.value !== 'object';
        if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return true;
        if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          return v.values.every(x => x != null && typeof x !== 'object');
        }
        if (v.kind === D.V.OPAQUE) {
          const tn = v.typeName;
          return tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol';
        }
        return false;
      };
      const hasCoercibleObj = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return false;
        const vs = D.disjunctVariants(v);
        for (let i = 0; i < vs.length; i++) {
          const vv = vs[i];
          if (!vv) continue;
          if (vv.kind === D.V.OBJECT) return true;
          if (vv.kind === D.V.OPAQUE && vv.jsonDecoded && vv.refinedProps &&
              GEN.refinementLive(ctx, vv.refinedProps) &&
              (hasOwn(vv.refinedProps, 'toString') || hasOwn(vv.refinedProps, 'valueOf'))) {
            return true;
          }
        }
        return false;
      };
      const lIsObj = hasCoercibleObj(left);
      const rIsObj = hasCoercibleObj(right);
      if (lIsObj && !rIsObj && isNonNullishPrim(right)) {
        const lr = await coerceObjectToPrimitive(ctx, state, instr, left, 'default', loc);
        state = lr.state; left = lr.value;
        if (D.isDefiniteThrow(state)) return D.setReg(state, instr.dest, D.bottom());
      } else if (rIsObj && !lIsObj && isNonNullishPrim(left)) {
        const rr = await coerceObjectToPrimitive(ctx, state, instr, right, 'default', loc);
        state = rr.state; right = rr.value;
        if (D.isDefiniteThrow(state)) return D.setReg(state, instr.dest, D.bottom());
      }
    }
    if ((op === '===' || op === '!==' || op === '==' || op === '!=') &&
        left && left.kind !== D.V.BOTTOM && right && right.kind !== D.V.BOTTOM &&
        D.areSameValueRegs(ctx, state, instr.left, instr.right)) {
      const isDefNotNaN = (v) => {
        if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.TOP) return false;
        const vars = D.disjunctVariants(v);
        if (vars.length === 0) return false;
        for (let i = 0; i < vars.length; i++) {
          const vv = vars[i];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (vv.kind === D.V.TOP) return false;
          if (vv.kind === D.V.CONCRETE) {
            if (typeof vv.value === 'number' && Number.isNaN(vv.value)) return false;
            continue;
          }
          if (vv.kind === D.V.ONE_OF) {
            if (!Array.isArray(vv.values) || vv.values.some(x => typeof x === 'number' && Number.isNaN(x))) return false;
            continue;
          }
          if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN ||
              vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE ||
              vv.kind === D.V.BOUND_METHOD || vv.kind === D.V.KEY_LIST) {
            continue;
          }
          if (vv.kind === D.V.OPAQUE) {
            if (vv.jsonDecoded) continue;
            if (vv.typeNames && vv.typeNames.size > 0) {
              for (const tn of vv.typeNames) {
                if (!tn || tn === 'Number' || tn === 'number') return false;
              }
              continue;
            }
            if (vv.typeName && vv.typeName !== 'Number' && vv.typeName !== 'number') continue;
            if (vv.objectOrNull || vv.boundCall || vv.strPattern) continue;
            return false;
          }
          return false;
        }
        return true;
      };
      if (isDefNotNaN(left) || isDefNotNaN(right)) {
        const resBool = (op === '===' || op === '==');
        return D.setReg(state, instr.dest, D.withFormula(D.concrete(resBool, 'boolean', loc), SMT.mkConst(resBool)));
      }
    }
    let result = computeBinOp(op, left, right, loc, ctx.typeDB, ctx);
    if (op === '+' && result &&
        (result.kind === D.V.CONCRETE || result.kind === D.V.ONE_OF || result.kind === D.V.INTERVAL)) {
      const nextSet = (left && left.inBoundsNextOf && left.inBoundsNextOf.size > 0 &&
          right && right.kind === D.V.CONCRETE && right.value === 1)
        ? left.inBoundsNextOf
        : ((right && right.inBoundsNextOf && right.inBoundsNextOf.size > 0 &&
            left && left.kind === D.V.CONCRETE && left.value === 1)
          ? right.inBoundsNextOf : null);
      if (nextSet) {
        const mergedSet = (result.inBoundsOf && result.inBoundsOf.size > 0)
          ? D.freezeSet([...result.inBoundsOf, ...nextSet])
          : nextSet;
        result = Object.freeze(Object.assign({}, result, { inBoundsOf: mergedSet }));
      }
    }
    if (op === '+' && result && result.kind === D.V.OPAQUE && result.typeName === 'String' &&
        result.freshExpando &&
        !(result.labels && result.labels.size > 0) && ctx && instr && instr._id != null) {
      const skId = siteObjId(ctx, state, instr, 'sk');
      if (ctx.alloc.seenSingletonKeyIds.has(skId)) {
        ctx.alloc.multiSingletonKeyIds.add(skId);
      } else {
        ctx.alloc.seenSingletonKeyIds.add(skId);
        if (result.strPattern) {
          ctx.alloc.singletonKeyPatterns.set(skId, result.strPattern);
        }
        result = Object.freeze(Object.assign({}, result, { singletonKeyId: skId }));
      }
    }
    return D.setReg(state, instr.dest, result);
  }

  async function applyUnOp(ctx, state, instr) {
    const rawOperand = instr.operand ? D.overlayGet(state.regs, instr.operand) : undefined;
    if (rawOperand && rawOperand.kind === D.V.BOTTOM) {
      return D.setReg(state, instr.dest, D.bottom());
    }
    let operand = D.getReg(state, instr.operand);
    const loc = instrLoc(ctx, instr);
    const op = instr.operator;
    if ((op === '+' || op === '-' || op === '~') &&
        operand && (operand.kind === D.V.OBJECT || operand.kind === D.V.DISJUNCT)) {
      const cr = await coerceObjectToPrimitive(ctx, state, instr, operand, 'number', loc);
      state = cr.state;
      operand = cr.value;
    }
    if ((op === '+' || op === '-' || op === '~') && operand && operand.kind === D.V.DISJUNCT) {
      const vars = D.disjunctVariants(operand);
      let anyThrow = false;
      let allThrow = vars.length > 0;
      for (let i = 0; i < vars.length; i++) {
        const v = vars[i];
        const vThrows = !!(v && (
          (v.kind === D.V.OPAQUE && (v.typeName === 'Symbol' || (op === '+' && v.typeName === 'BigInt'))) ||
          (op === '+' && v.kind === D.V.CONCRETE && typeof v.value === 'bigint') ||
          (op === '+' && v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.every(x => typeof x === 'bigint'))
        ));
        if (vThrows) anyThrow = true;
        else allThrow = false;
      }
      if (allThrow) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (anyThrow) state = markMayThrow(state);
    }
    const opLabels = (operand && operand.labels) || D.EMPTY_LABELS;
    const opIds = (operand && operand.assumptionIds) ? operand.assumptionIds.slice() : [];
    const opSan = (op === '~' && opLabels.size > 0)
      ? TF.NUM_ATOM
      : ((operand && operand.sanitizedFor) || null);
    const preserveTaint = (op !== 'void' && op !== 'typeof');

    const attachUnOpMeta = (val) => {
      let out = val;
      if (preserveTaint && opLabels.size > 0) {
        if (!out.labels || out.labels.size === 0) out = D.withLabels(out, opLabels);
        if (opSan) out = D.withSanitizedFor(out, opSan);
      }
      if (opIds.length > 0) out = D.withAssumptionIds(out, opIds);
      return out;
    };

    if (op === 'void') {
      return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
    }
    if (operand && operand.kind === D.V.INTERVAL) {
      if (op === '+') {
        return D.setReg(state, instr.dest, operand);
      }
      if (op === '-') {
        if (opLabels.size > 0) {
          return D.setReg(state, instr.dest, attachUnOpMeta(D.opaque(opIds, 'Number', loc, opLabels)));
        }
        return D.setReg(state, instr.dest, attachUnOpMeta(
          D.interval(-operand.hi, -operand.lo, loc, undefined, operand.isInt !== false)
        ));
      }
    }
    if (operand && operand.kind === D.V.ONE_OF && Array.isArray(operand.values) && operand.values.length > 0 &&
        (op === '+' || op === '-' || op === '~' || op === '!')) {
      if (op === '+' && operand.values.every(x => typeof x === 'number')) {
        return D.setReg(state, instr.dest, operand);
      }
      const outVals = [];
      let mayBigIntThrow = false;
      let allBigIntThrow = true;
      for (let i = 0; i < operand.values.length; i++) {
        const v = operand.values[i];
        if (op === '+' && typeof v === 'bigint') {
          mayBigIntThrow = true;
          continue;
        }
        allBigIntThrow = false;
        if (op === '+') outVals.push(+v);
        else if (op === '-') outVals.push(-v);
        else if (op === '~') outVals.push(~v);
        else if (op === '!') outVals.push(!v);
      }
      if (allBigIntThrow) {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (mayBigIntThrow) state = markMayThrow(state);
      if (outVals.length > 0) {
        if (preserveTaint && opLabels.size > 0) {
          const allBig = outVals.every(x => typeof x === 'bigint');
          const resType = op === '!' ? 'Boolean' : (allBig ? 'BigInt' : 'Number');
          return D.setReg(state, instr.dest, attachUnOpMeta(D.opaque(opIds, resType, loc, opLabels)));
        }
        const val = outVals.length === 1
          ? D.concrete(outVals[0], undefined, loc)
          : D.oneOf(outVals, undefined, loc);
        return D.setReg(state, instr.dest, attachUnOpMeta(val));
      }
    }
    if (operand && operand.kind === D.V.CONCRETE) {
      const v = operand.value;
      if (op === '+' && typeof v === 'number') {
        return D.setReg(state, instr.dest, operand);
      }
      let r;
      switch (op) {
        case '-':      r = -v; break;
        case '+':
          // Unary `+` on a BigInt throws TypeError in JS.
          if (typeof v === 'bigint') {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
            return D.setReg(state, instr.dest, D.bottom());
          }
          r = +v;
          break;
        case '!':      r = !v; break;
        case '~':      r = ~v; break;
        case 'typeof': r = typeof v; break;
        default:
          return D.setReg(state, instr.dest, attachUnOpMeta(D.top(loc, preserveTaint ? opLabels : D.EMPTY_LABELS, opIds)));
      }
      return D.setReg(state, instr.dest, attachUnOpMeta(D.concrete(r, undefined, loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
    }
    if (op === '!' && operand) {
      const tr = D.truthiness(operand);
      if (tr !== null) {
        return D.setReg(state, instr.dest, attachUnOpMeta(D.concrete(!tr, 'boolean', loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
      }
    }
    if (op === 'typeof' && operand) {
      const typeofSingle = (v) => {
        if (!v) return null;
        if (v.kind === D.V.CONCRETE) return D.concrete(typeof v.value, undefined, loc);
        if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
          let acc = null;
          for (let i = 0; i < v.values.length; i++) {
            const t = D.concrete(typeof v.values[i], undefined, loc);
            acc = acc ? D.join(acc, t, ctx.typeDB) : t;
          }
          return acc;
        }
        if (v.kind === D.V.OBJECT) {
          if (v.objId) {
            const oc = D.overlayGetRaw(state.heap, v.objId);
            if (oc && oc.kind === 'Proxy') {
              D.overlayGet(state.heap, v.objId);
              const chain = resolveProxyChain(state, v, null);
              if (chain.targets.length === 0) return D.concrete('object', undefined, loc);
              let acc = null;
              for (let ti = 0; ti < chain.targets.length; ti++) {
                const tv = chain.targets[ti];
                const tVal = typeofSingle(tv);
                acc = acc ? D.join(acc, tVal, ctx.typeDB) : tVal;
              }
              return acc || D.concrete('object', undefined, loc);
            }
          }
          const t = ((v.typeName && v.typeName.startsWith('class:')) || v.objId === 'builtin:Function.prototype') ? 'function' : 'object';
          return D.concrete(t, undefined, loc);
        }
        if (v.kind === D.V.KEY_LIST) return D.concrete('object', undefined, loc);
        if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) {
          return D.concrete('function', undefined, loc);
        }
        if (v.kind === D.V.INTERVAL)    return D.concrete('number', undefined, loc);
        if (v.kind === D.V.STR_PATTERN) return D.concrete('string', undefined, loc);
        if (v.kind === D.V.OPAQUE) {
          if (v.objectOrNull && !v.typeName) return D.concrete('object', undefined, loc);
          const typeofForTypeName = (tn) => {
            if (tn === 'String') return 'string';
            if (tn === 'Boolean') return 'boolean';
            if (tn === 'Number') return 'number';
            if (tn === 'Function') return 'function';
            if (tn === 'Symbol') return 'symbol';
            if (tn === 'BigInt') return 'bigint';
            if (ctx.typeDB && dbType(ctx.typeDB, tn)) {
              const td = dbType(ctx.typeDB, tn);
              return (td && (td.call || td.construct || td.prototypeName)) ? 'function' : 'object';
            }
            return null;
          };
          if (v.typeName && v.typeNames && v.typeNames.size > 0) {
            const tns = D.allTypeNames(v);
            let accT = null;
            let allKnown = tns && tns.size > 0;
            if (tns) {
              for (const tn of tns) {
                const ts = typeofForTypeName(tn);
                if (!ts) { allKnown = false; break; }
                const tv = D.concrete(ts, undefined, loc);
                accT = accT ? D.join(accT, tv, ctx.typeDB) : tv;
              }
            }
            if (allKnown && accT) return accT;
          }
          if (v.typeName) {
            const ts = typeofForTypeName(v.typeName);
            if (ts) return D.concrete(ts, undefined, loc);
          }
          // ECMA-262 §25.5.1: JSON.parse only produces null, boolean, number,
          // string, plain Object, or Array (`typeof null === 'object'`).
          if (v.jsonDecoded) {
            return D.oneOf(['boolean', 'number', 'string', 'object'], 'string', loc);
          }
          if (v.jsonOrProto) {
            return D.oneOf(['undefined', 'boolean', 'number', 'string', 'function', 'object'], 'string', loc);
          }
          return D.oneOf(['undefined', 'boolean', 'number', 'bigint', 'string', 'symbol', 'function', 'object'], 'string', loc);
        }
        if (v.kind === D.V.TOP) {
          return D.oneOf(['undefined', 'boolean', 'number', 'bigint', 'string', 'symbol', 'function', 'object'], 'string', loc);
        }
        return null;
      };
      const vars = D.disjunctVariants(operand);
      let typeofAcc = null;
      let allResolved = vars.length > 0;
      for (let i = 0; i < vars.length; i++) {
        const tv = typeofSingle(vars[i]);
        if (!tv) { allResolved = false; break; }
        typeofAcc = typeofAcc ? D.join(typeofAcc, tv, ctx.typeDB) : tv;
      }
      if (allResolved && typeofAcc) {
        return D.setReg(state, instr.dest, typeofAcc);
      }
    }
    if ((op === '+' || op === '-' || op === '~') && operand) {
      if (operand.kind === D.V.INTERVAL) {
        if (op === '+') return D.setReg(state, instr.dest, attachUnOpMeta(operand));
        if (op === '-') {
          return D.setReg(state, instr.dest, attachUnOpMeta(
            D.interval(-operand.hi, -operand.lo, loc, preserveTaint ? opLabels : D.EMPTY_LABELS, operand.isInt !== false)
          ));
        }
        return D.setReg(state, instr.dest, attachUnOpMeta(
          D.interval(-2147483648, 2147483647, loc, preserveTaint ? opLabels : D.EMPTY_LABELS, true)
        ));
      }
      if (operand.kind === D.V.ONE_OF && Array.isArray(operand.values) && operand.values.length > 0) {
        const mapped = [];
        let anyThrow = false;
        let allPrim = true;
        for (let i = 0; i < operand.values.length; i++) {
          const pv = operand.values[i];
          if (pv !== null && typeof pv === 'object') { allPrim = false; break; }
          if (typeof pv === 'symbol' || (op === '+' && typeof pv === 'bigint')) {
            anyThrow = true;
            continue;
          }
          const rv = op === '+' ? +pv : (op === '-' ? -pv : ~pv);
          mapped.push(rv);
        }
        if (allPrim) {
          if (mapped.length === 0 && anyThrow) {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
            return D.setReg(state, instr.dest, D.bottom());
          }
          if (anyThrow) state = markMayThrow(state);
          if (mapped.length > 0) {
            let acc = null;
            for (let i = 0; i < mapped.length; i++) {
              const cv = D.concrete(mapped[i], undefined, loc, preserveTaint ? opLabels : D.EMPTY_LABELS);
              acc = acc ? D.join(acc, cv, ctx.typeDB) : cv;
            }
            return D.setReg(state, instr.dest, attachUnOpMeta(acc));
          }
        }
      }
    }
    if (operand && operand.kind === D.V.OPAQUE) {
      if ((op === '+' || op === '-' || op === '~') && operand.typeName === 'Symbol') {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      if (op === '+' && operand.typeName === 'BigInt') {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      const chainIds = opIds.slice();
      // Formula preservation: translate '-', '+', '!' to SMT
      // primitives when the operand has a formula. Other unary ops
      // (~ / typeof / void) don't have clean SMT mappings and drop
      // the formula — we announce via unsolvable-math when that
      // matters.
      let resultFormula = null;
      const operandFormula = extractValueFormula(operand);
      if (operandFormula) {
        if (op === '!') {
          if (operandFormula.isBool || operand.typeName === 'Boolean' ||
              operand.typeName === 'String' || operand.typeName === 'Number') {
            resultFormula = SMT.mkNot(operandFormula);
          }
        } else if (op === '-') {
          resultFormula = SMT.mkArith('-', SMT.mkConst(0), operandFormula);
        } else if (op === '+') {
          const sort = SMT._internals.sortOf(operandFormula);
          if (sort === 'Int') resultFormula = operandFormula;
        } else {
          const a = ctx.assumptions.raise(
            REASONS.UNSOLVABLE_MATH,
            'unary `' + op + '` on symbolic value ' +
            'not translated to SMT; formula dropped',
            loc,
            { chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(a.id);
        }
      }
      const resType = (op === '!') ? 'Boolean'
        : (op === 'typeof') ? 'String'
        : (op === '-' || op === '+' || op === '~')
          ? (operand.typeName === 'BigInt' ? 'BigInt' : 'Number')
          : null;
      let v = D.opaque(chainIds, resType, loc, preserveTaint ? opLabels : D.EMPTY_LABELS);
      if (preserveTaint && opSan && v.labels && v.labels.size > 0) {
        v = D.withSanitizedFor(v, opSan);
      }
      return D.setReg(state, instr.dest,
        resultFormula ? D.withFormula(v, resultFormula) : v);
    }
    if (op === '!') {
      return D.setReg(state, instr.dest,
        attachUnOpMeta(D.opaque(opIds, 'Boolean', loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
    }
    if (op === 'typeof') {
      return D.setReg(state, instr.dest,
        attachUnOpMeta(D.opaque(opIds, 'String', loc, D.EMPTY_LABELS)));
    }
    if (op === '+') {
      return D.setReg(state, instr.dest,
        attachUnOpMeta(D.opaque(opIds, 'Number', loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
    }
    if (op === '-' || op === '~') {
      const mayBeBigInt = !!(operand && D.disjunctVariants(operand).some(v =>
        !v || v.kind === D.V.TOP ||
        (v.kind === D.V.CONCRETE && typeof v.value === 'bigint') ||
        (v.kind === D.V.ONE_OF && v.typeName === 'bigint') ||
        (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'BigInt'))
      ));
      if (!mayBeBigInt) {
        return D.setReg(state, instr.dest,
          attachUnOpMeta(D.opaque(opIds, 'Number', loc, preserveTaint ? opLabels : D.EMPTY_LABELS)));
      }
    }
    return D.setReg(state, instr.dest,
      attachUnOpMeta(D.top(loc, preserveTaint ? opLabels : D.EMPTY_LABELS, opIds.length > 0 ? opIds : null)));
  }

  return {
    OBJECT_PROTO_KEYS,
    extractExactOwnObjectKeys,
    forInKeys,
    collectProtoChainKeys,
    inheritedOrHiddenMember,
    evalObjectHasKey,
    serializeUrlSearchParamsValue,
    evalProtoInstanceof,
    coerceObjectToPrimitive,
    materializeCustomIterable,
    applyBinOp,
    applyUnOp,
  };
}

module.exports = { createEvalOps, OBJECT_PROTO_KEYS };

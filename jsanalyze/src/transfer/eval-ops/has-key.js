// transfer/eval-ops/has-key.js — Property-key enumeration, prototype-chain key
// collection, hidden-member lookup, and `in` / `evalObjectHasKey` evaluation.
//
// Extracted from `src/transfer/eval-ops.js`. Strictly iterative; zero catch clauses.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const {
  BUILTIN_SPECIES_CTORS,
  BUILTIN_TO_STRING_TAG,
  GLOBAL_TO_STRING_TAG,
  builtinIteratorSpec,
  cwKeyCouldMatchProp,
  cwKeyCouldMatchPat,
  cellSpecialCwForProp,
} = require('../props/helpers.js');

const { OBJECT_PROTO_KEYS } = D;

function createHasKey(deps) {
  const {
    hasOwn,
    dbType,
    unwrapPromiseValue,
    domCellRead,
    extractValueFormula,
    builtinProtoChain,
    builtinProtoId,
    builtinInstanceTypeOfCtor,
    knownBuiltinCtorProps,
    getFnProtoKeys,
    boundMethodCellKey,
    strPatternOfKey,
    strPatternMatches,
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
      if (v.value === null || v.value === undefined) {
        return { keys: [], nullProto: true, isArray: false, isFn: false, cell: null };
      }
      if (typeof v.value === 'boolean' || typeof v.value === 'number' || typeof v.value === 'bigint') {
        const bp = typeof v.value === 'boolean' ? 'builtin:Boolean.prototype'
          : (typeof v.value === 'number' ? 'builtin:Number.prototype' : 'builtin:BigInt.prototype');
        return { keys: [], nullProto: false, isArray: false, isFn: false, proto: bp, protos: [bp], cell: null };
      }
      if (typeof v.value === 'string') {
        const sk = [];
        for (let i = 0; i < v.value.length; i++) sk.push(String(i));
        return { keys: sk, nullProto: false, isArray: v.value.length > 64, isFn: false, proto: 'builtin:String.prototype', protos: ['builtin:String.prototype'], cell: null };
      }
      return null;
    }
    if (v.kind === D.V.INTERVAL) {
      return { keys: [], nullProto: false, isArray: false, isFn: false, proto: 'builtin:Number.prototype', protos: ['builtin:Number.prototype'], cell: null };
    }
    if (v.kind === D.V.OPAQUE) {
      if (v.typeNames && v.typeNames.size > 0) {
        const pList = [];
        let allZeroOwnPrim = true;
        for (const tn of v.typeNames) {
          if (tn === 'null' || tn === 'undefined') continue;
          if (tn === 'Boolean' || tn === 'Number' || tn === 'BigInt' || tn === 'Symbol') {
            pList.push('builtin:' + tn + '.prototype');
          } else {
            allZeroOwnPrim = false;
            break;
          }
        }
        if (allZeroOwnPrim) {
          return {
            keys: [],
            nullProto: pList.length === 0,
            isArray: false,
            isFn: false,
            proto: pList.length === 1 ? pList[0] : undefined,
            protos: pList.length > 0 ? pList : undefined,
            cell: null,
          };
        }
      } else if (v.typeName === 'Boolean' || v.typeName === 'Number' ||
                 v.typeName === 'BigInt' || v.typeName === 'Symbol') {
        const bp = 'builtin:' + v.typeName + '.prototype';
        return { keys: [], nullProto: false, isArray: false, isFn: false, proto: bp, protos: [bp], cell: null };
      }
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
        cell.kind !== 'Array' && cell.kind !== 'Arguments' &&
        cell.kind !== 'Number' && cell.kind !== 'Boolean' &&
        cell.kind !== 'BigInt' && cell.kind !== 'Symbol' && cell.kind !== 'String') return null;
    if (D.cellMeta(cell, 'any') || D.cellMeta(cell, 'widened') || D.cellMeta(cell, 'urlParamsBacked') ||
        D.cellMeta(cell, 'opaqueSource')) return null;
    let dynTailKeys = null;
    if (D.cellMeta(cell, 'computedWrite')) {
      if (!(opts && opts.allowSingletonComputedKey) || !opts.ctx || !opts.ctx.alloc ||
          D.cellMeta(cell, 'cwMaybeAbsent') || D.cellMeta(cell, 'hasDeletedProp')) {
        return null;
      }
      const cwk = D.cellMeta(cell, 'computedWriteKey');
      if (!cwk || cwk.kind !== D.V.OPAQUE || cwk.typeName !== 'String' ||
          !cwk.singletonKeyId ||
          (opts.ctx.alloc.multiSingletonKeyIds && opts.ctx.alloc.multiSingletonKeyIds.has(cwk.singletonKeyId)) ||
          !cwk.strPattern || (!cwk.strPattern.prefix && !cwk.strPattern.suffix)) {
        return null;
      }
      const skVal = D.cellMeta(cell, 'sk:' + cwk.singletonKeyId);
      if (!skVal || skVal.kind === D.V.BOTTOM) return null;
      dynTailKeys = [cwk];
    }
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
    if (dynTailKeys) {
      const sp = dynTailKeys[0].strPattern;
      for (let ki = 0; ki < keys.length; ki++) {
        if (strPatternMatches(sp, keys[ki])) return null;
      }
      if (cell.nonEnum) {
        for (const nek of cell.nonEnum) {
          if (strPatternMatches(sp, nek)) return null;
        }
      }
    }
    const isNullProto = !!(cell.nullProto && !cell.protoUnknown);
    const protos = D.cellProtos(cell);
    return {
      keys,
      dynTailKeys,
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
  function forInKeys(state, v, ctx) {
    if (v && v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
      let first = null;
      let allSame = true;
      let allNullProto = true;
      const distinctLists = [];
      const seenSig = new Set();
      for (let i = 0; i < v.variants.length; i++) {
        const vv = v.variants[i];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        const info = forInKeysSingle(state, vv, ctx);
        if (!info) return null;
        if (!info.nullProto) allNullProto = false;
        const dtSig = (info.dynTailKeys && info.dynTailKeys.length > 0)
          ? ('\x01' + info.dynTailKeys.map(k => k.singletonKeyId || '').join('\x02'))
          : '';
        const sig = (info.isArray ? '1:' : '0:') + info.keys.join('\0') + dtSig;
        if (!seenSig.has(sig)) {
          seenSig.add(sig);
          distinctLists.push({ keys: info.keys, dynTailKeys: info.dynTailKeys || null, isArray: !!info.isArray });
        }
        if (!first) {
          first = info;
        } else if (allSame) {
          const fDt = first.dynTailKeys;
          const iDt = info.dynTailKeys;
          if (!!info.isArray !== !!first.isArray || info.keys.length !== first.keys.length ||
              (fDt ? fDt.length : 0) !== (iDt ? iDt.length : 0)) {
            allSame = false;
          } else {
            for (let ki = 0; ki < first.keys.length; ki++) {
              if (info.keys[ki] !== first.keys[ki]) { allSame = false; break; }
            }
            if (allSame && fDt && iDt) {
              for (let di = 0; di < fDt.length; di++) {
                if (fDt[di].singletonKeyId !== iDt[di].singletonKeyId) { allSame = false; break; }
              }
            }
          }
        }
      }
      if (!first) return null;
      if (allSame || distinctLists.length === 1) {
        return {
          keys: first.keys,
          dynTailKeys: first.dynTailKeys || null,
          nullProto: allNullProto,
          isArray: first.isArray,
          proto: undefined,
          protos: undefined,
        };
      }
      return { keyLists: distinctLists, nullProto: allNullProto, isArray: false, proto: undefined, protos: undefined };
    }
    return forInKeysSingle(state, v, ctx);
  }

  function forInKeysSingle(state, v, ctx) {
    const skOpts = ctx ? { allowSingletonComputedKey: true, ctx } : null;
    const own = extractExactOwnObjectKeys(state, v, skOpts);
    if (!own) return null;
    if (own.protoUnknown) return null;
    if (own.nullProto) return own;
    const keys = own.keys.slice();
    const seenKeys = new Set(keys);
    const dynTailKeys = own.dynTailKeys ? own.dynTailKeys.slice() : [];
    const seenDynSk = new Set(dynTailKeys.map(k => k.singletonKeyId));
    const addDynTails = (list) => {
      if (!list || list.length === 0) return;
      for (let di = 0; di < list.length; di++) {
        const dk = list[di];
        if (!dk || !dk.singletonKeyId || seenDynSk.has(dk.singletonKeyId)) continue;
        seenDynSk.add(dk.singletonKeyId);
        dynTailKeys.push(dk);
      }
    };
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
        if (protoId.startsWith('builtin:') && protoId !== 'builtin:Object.prototype') {
          if (!seenCells.has('builtin:Object.prototype')) work.push('builtin:Object.prototype');
        } else if (!protoId.startsWith('builtin:')) {
          endsAtNull = false;
        }
        continue;
      }
      const inherited = extractExactOwnObjectKeys(state, D.objectRef(protoId, 'Object', null), skOpts);
      if (!inherited || inherited.protoUnknown) return null;
      for (const k of inherited.keys) {
        if (!seenKeys.has(k)) { seenKeys.add(k); keys.push(k); }
      }
      addDynTails(inherited.dynTailKeys);
      if (inherited.cell && inherited.cell.nonEnum) {
        for (const nek of inherited.cell.nonEnum) seenKeys.add(nek);
      }
      if (inherited.nullProto) continue;
      if (!inherited.protos || inherited.protos.length === 0) {
        if (protoId.startsWith('builtin:') && protoId !== 'builtin:Object.prototype') {
          if (!seenCells.has('builtin:Object.prototype')) work.push('builtin:Object.prototype');
        } else if (!protoId.startsWith('builtin:')) {
          endsAtNull = false;
        }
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
        const bInfo = extractExactOwnObjectKeys(state, D.objectRef(bid, 'Object', null), skOpts);
        if (!bInfo) return null;
        for (const k of bInfo.keys) {
          if (!seenKeys.has(k)) { seenKeys.add(k); keys.push(k); }
        }
        addDynTails(bInfo.dynTailKeys);
        if (bInfo.cell && bInfo.cell.nonEnum) {
          for (const nek of bInfo.cell.nonEnum) seenKeys.add(nek);
        }
      }
    }
    if (dynTailKeys.length > 0) {
      // Ensure every dynamic singleton tail key is provably disjoint from every
      // collected own/inherited concrete & nonEnum key so no key can be
      // double-enumerated or shadowed.
      for (let di = 0; di < dynTailKeys.length; di++) {
        const sp = dynTailKeys[di].strPattern;
        for (const sk of seenKeys) {
          if (strPatternMatches(sp, sk)) return null;
        }
      }
    }
    return {
      keys,
      dynTailKeys: dynTailKeys.length > 0 ? dynTailKeys : null,
      nullProto: false,
      isArray: own.isArray,
      proto: own.proto,
      protos: own.protos,
    };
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

  function evalObjectHasKey(state, objVal, keyVal, includeProto, loc, db, ctx, keyReg, objReg) {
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
        const vr = evalObjectHasKey(state, v, kv0, includeProto, loc, db, ctx, keyReg, objReg);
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
    // `"setRequestHeader" in new XMLHttpRequest()`, `"addEventListener" in window`,
    // `"call" in Function.prototype`).
    if (includeProto && db && obj0 && obj0.typeName &&
        kv0 && kv0.kind === D.V.CONCRETE && typeof kv0.value === 'string') {
      const ks0 = kv0.value;
      const isOpaqueOrBuiltin = obj0.kind === D.V.OPAQUE ||
        (obj0.kind === D.V.OBJECT && typeof obj0.objId === 'string' && obj0.objId.startsWith('builtin:'));
      let isHostTypedObj = false;
      if (!isOpaqueOrBuiltin && obj0.kind === D.V.OBJECT && obj0.objId && state && state.heap) {
        const hc = D.overlayGetField(state.heap, obj0.objId, ks0);
        if (hc && hc.kind !== 'Object' && hc.kind !== 'object' && hc.kind !== 'Array' &&
            hc.kind !== 'Arguments' && hc.kind !== 'Proxy' &&
            !hc.nullProto && !hc.protoUnknown && D.cellProtos(hc).length === 0) {
          isHostTypedObj = true;
        }
      }
      if (isOpaqueOrBuiltin || isHostTypedObj) {
        if (obj0.domCell) {
          const tracked = domCellRead(state, obj0.domCell, ks0);
          if (tracked) return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        if (TDB.lookupProp(db, obj0.typeName, ks0) || TDB.lookupMethod(db, obj0.typeName, ks0)) {
          let protoOk = true;
          if (isHostTypedObj && state && state.heap) {
            let curT = obj0.typeName;
            const seenT = new Set();
            while (curT && !seenT.has(curT)) {
              seenT.add(curT);
              const pc = D.overlayGetField(state.heap, 'builtin:' + curT + '.prototype', ks0);
              if (pc && (D.cellMeta(pc, 'hasDeletedProp') || (pc.absentOwn && pc.absentOwn.has(ks0)))) {
                protoOk = false;
                break;
              }
              const td = dbType(db, curT);
              const ownOnTd = !!(td && (
                (td.props && Object.prototype.hasOwnProperty.call(td.props, ks0)) ||
                (td.methods && Object.prototype.hasOwnProperty.call(td.methods, ks0))
              ));
              if (ownOnTd) break;
              if (pc && (pc.nullProto || pc.protoUnknown || D.cellProtos(pc).length > 0)) {
                protoOk = false;
                break;
              }
              curT = td && td.extends ? td.extends : null;
            }
          }
          if (protoOk) {
            return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
          }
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
      const pcHasOwn = !!(pc && (
        (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, ks0)) ||
        (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, ks0)) ||
        (pc.setters && Object.prototype.hasOwnProperty.call(pc.setters, ks0)) ||
        D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
        (D.cellMeta(pc, 'computedWrite') && cwKeyCouldMatchProp(D.cellMeta(pc, 'computedWriteKey'), ks0))
      ));
      if (!includeProto && !pcHasOwn && pc && pc.absentOwn && pc.absentOwn.has(ks0)) {
        return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
      }
      if (!(pc && (D.cellMeta(pc, 'hasDeletedProp') || (pc.absentOwn && pc.absentOwn.has(ks0))))) {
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
        if (!pcHasOwn) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
      }
    }
    // ECMA-262 §13.10.1 / §20.1.2 / §20.2.2: own `prototype` (non-configurable on
    // built-in constructors), own `length`/`name` on built-in functions, and own
    // static methods/constants on built-in `Global*` constructors/namespaces.
    if (db && db.types && obj0 && obj0.kind === D.V.OPAQUE &&
        typeof obj0.typeName === 'string' && obj0.typeName.startsWith('Global') &&
        kv0 && kv0.kind === D.V.CONCRETE && typeof kv0.value === 'string') {
      const ks0 = kv0.value;
      const tDesc = db.types[obj0.typeName];
      const bName = TDB.builtinNameOf(db, obj0);
      const gc = (bName && state && state.heap) ? D.overlayGet(state.heap, 'dom:global:' + bName) : null;
      const gcHasOwn = !!(gc && (
        (gc.fields && Object.prototype.hasOwnProperty.call(gc.fields, ks0)) ||
        (gc.getters && Object.prototype.hasOwnProperty.call(gc.getters, ks0)) ||
        (gc.setters && Object.prototype.hasOwnProperty.call(gc.setters, ks0)) ||
        D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') || D.cellMeta(gc, 'opaqueSource') ||
        (D.cellMeta(gc, 'computedWrite') && cwKeyCouldMatchProp(D.cellMeta(gc, 'computedWriteKey'), ks0))
      ));
      if (!includeProto && !gcHasOwn && gc && gc.absentOwn && gc.absentOwn.has(ks0)) {
        return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
      }
      if (ks0 === 'prototype') {
        if (tDesc && tDesc.noPrototype) {
          if (!includeProto && !gcHasOwn) {
            return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
          }
        } else if (builtinInstanceTypeOfCtor(db, obj0)) {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
      } else if ((tDesc && tDesc.methods && Object.prototype.hasOwnProperty.call(tDesc.methods, ks0)) ||
          (tDesc && tDesc.props && Object.prototype.hasOwnProperty.call(tDesc.props, ks0)) ||
          (ks0 === 'BYTES_PER_ELEMENT' && /^Global(?:Int|Uint|Float|BigInt|BigUint)\d*(?:Clamped)?ArrayCtor$/.test(obj0.typeName)) ||
          ((ks0 === 'length' || ks0 === 'name') && tDesc && (tDesc.construct || tDesc.call || tDesc.prototypeName))) {
        if (!(gc && (D.cellMeta(gc, 'hasDeletedProp') || (gc.absentOwn && gc.absentOwn.has(ks0))))) {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
      }
    }
    // ECMA-262 §10.2.9 / §10.2.10 / §10.3.3: built-in bound methods have own
    // `length` and `name` properties (`configurable: true, writable: false`).
    if (obj0 && obj0.kind === D.V.BOUND_METHOD &&
        kv0 && kv0.kind === D.V.CONCRETE && typeof kv0.value === 'string' &&
        (kv0.value === 'length' || kv0.value === 'name')) {
      const ks0 = kv0.value;
      const bmKey = boundMethodCellKey(obj0);
      const bmCell = (bmKey && state && state.heap) ? D.overlayGet(state.heap, bmKey) : null;
      const bmHasOwn = !!(bmCell && (
        (bmCell.fields && Object.prototype.hasOwnProperty.call(bmCell.fields, ks0)) ||
        (bmCell.getters && Object.prototype.hasOwnProperty.call(bmCell.getters, ks0)) ||
        (bmCell.setters && Object.prototype.hasOwnProperty.call(bmCell.setters, ks0)) ||
        D.cellMeta(bmCell, 'any') || D.cellMeta(bmCell, 'widened') || D.cellMeta(bmCell, 'opaqueSource') ||
        (D.cellMeta(bmCell, 'computedWrite') && cwKeyCouldMatchProp(D.cellMeta(bmCell, 'computedWriteKey'), ks0))
      ));
      if (!includeProto && !bmHasOwn && bmCell && bmCell.absentOwn && bmCell.absentOwn.has(ks0)) {
        return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
      }
      if (!(bmCell && (D.cellMeta(bmCell, 'hasDeletedProp') || (bmCell.absentOwn && bmCell.absentOwn.has(ks0))))) {
        return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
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
      const symAbsKey = '\x01sym:' + symKey;
      // Built-in prototypes (`builtin:<Type>.prototype`) own standard Symbol properties
      // (`@@toStringTag`, `@@iterator`, `@@unscopables`, `@@hasInstance`), unless deleted.
      if (obj0.kind === D.V.OBJECT && typeof obj0.objId === 'string' &&
          obj0.objId.startsWith('builtin:') && obj0.objId.endsWith('.prototype')) {
        const ptName = obj0.objId.slice('builtin:'.length, -'.prototype'.length);
        const pc = state && state.heap ? D.overlayGet(state.heap, obj0.objId) : null;
        const pcHasSym = !!(pc && (
          (pc.symbols && Object.prototype.hasOwnProperty.call(pc.symbols, symKey)) ||
          (pc.symbolGetters && Object.prototype.hasOwnProperty.call(pc.symbolGetters, symKey)) ||
          (pc.symbolSetters && Object.prototype.hasOwnProperty.call(pc.symbolSetters, symKey)) ||
          D.cellMeta(pc, 'anySymbol') || D.cellMeta(pc, 'opaqueSource')
        ));
        if (!includeProto && !pcHasSym && pc && pc.absentOwn && pc.absentOwn.has(symAbsKey)) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
        const isStdOwnSym =
          (symKey === 'toStringTag' && Object.prototype.hasOwnProperty.call(BUILTIN_TO_STRING_TAG, ptName)) ||
          (symKey === 'iterator' && !!builtinIteratorSpec(ptName, '@@iterator', true)) ||
          (symKey === 'asyncIterator' && (ptName === 'AsyncIterator' || ptName === 'AsyncGenerator')) ||
          (symKey === 'unscopables' && ptName === 'Array') ||
          (symKey === 'hasInstance' && ptName === 'Function') ||
          (symKey === 'toPrimitive' && (ptName === 'Symbol' || ptName === 'Date')) ||
          ((symKey === 'match' || symKey === 'matchAll' || symKey === 'replace' || symKey === 'search' || symKey === 'split') && ptName === 'RegExp') ||
          (symKey === 'dispose' && (ptName === 'Iterator' || ptName === 'DisposableStack')) ||
          (symKey === 'asyncDispose' && (ptName === 'AsyncIterator' || ptName === 'AsyncDisposableStack'));
        if (isStdOwnSym && !(pc && (D.cellMeta(pc, 'hasDeletedProp') || (pc.absentOwn && pc.absentOwn.has(symAbsKey))))) {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        if (!includeProto && !pcHasSym && !isStdOwnSym) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
      }
      // Built-in `Global*` objects own `@@toStringTag` (namespaces) and `@@species` (constructors).
      if (obj0.kind === D.V.OPAQUE && typeof obj0.typeName === 'string' && obj0.typeName.startsWith('Global')) {
        const bName = db ? TDB.builtinNameOf(db, obj0) : null;
        const gc = (bName && state && state.heap) ? D.overlayGet(state.heap, 'dom:global:' + bName) : null;
        const gcHasSym = !!(gc && (
          (gc.symbols && Object.prototype.hasOwnProperty.call(gc.symbols, symKey)) ||
          (gc.symbolGetters && Object.prototype.hasOwnProperty.call(gc.symbolGetters, symKey)) ||
          (gc.symbolSetters && Object.prototype.hasOwnProperty.call(gc.symbolSetters, symKey)) ||
          D.cellMeta(gc, 'anySymbol') || D.cellMeta(gc, 'opaqueSource')
        ));
        if (!includeProto && !gcHasSym && gc && gc.absentOwn && gc.absentOwn.has(symAbsKey)) {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
        const isStdGlobalSym =
          (symKey === 'toStringTag' && Object.prototype.hasOwnProperty.call(GLOBAL_TO_STRING_TAG, obj0.typeName)) ||
          (symKey === 'species' && BUILTIN_SPECIES_CTORS.has(obj0.typeName));
        if (isStdGlobalSym && !(gc && (D.cellMeta(gc, 'hasDeletedProp') || (gc.absentOwn && gc.absentOwn.has(symAbsKey))))) {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
      }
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
                if ((obj0.objId === 'builtin:String.prototype' && symKey === 'iterator') ||
                    (obj0.objId === 'builtin:Array.prototype' && (symKey === 'iterator' || symKey === 'unscopables'))) {
                  return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                }
                return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
              }
              if (((c.kind === 'Array' || obj0.objId === 'builtin:Array.prototype') && (symKey === 'iterator' || symKey === 'unscopables')) ||
                  ((c.kind === 'String' || obj0.objId === 'builtin:String.prototype') && symKey === 'iterator')) {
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
      if (state.heap._readLog !== undefined) {
        const patTag = keyPat
          ? ((keyPat.prefix || '') + '\x01' + (keyPat.suffix || '') + '\x01' + (keyPat.exactLength != null ? keyPat.exactLength : ''))
          : '';
        D.noteUntrackedWriteQuery(state.heap, {
          kind: 'pat',
          objTypeName: objTypeName || null,
          readPat: keyPat || null,
          dedupKey: 't:' + (objTypeName || '*') + '\x02' + patTag,
        });
      }
      const scell = D.overlayGetRaw(state.heap, 'dom:__untracked_writes__');
      if (!scell || !scell.fields) return false;
      for (const bk in scell.fields) {
        const sep = bk.indexOf('\0');
        const ut = sep >= 0 ? bk.slice(0, sep) : bk;
        if (ut === '*' || !objTypeName || ut === objTypeName ||
            (db && (D.typeChainIncludes(db, objTypeName, ut) || D.typeChainIncludes(db, ut, objTypeName)))) {
          const cwKey = D.cellMeta(scell, 'key:' + bk);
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
    if (obj0 && obj0.kind === D.V.OPAQUE && obj0.typeName && !(obj0.typeNames && obj0.typeNames.size > 1) &&
        (obj0.typeName === 'NodeList' || obj0.typeName === 'HTMLCollection' ||
         obj0.typeName === 'NamedNodeMap' || obj0.typeName === 'FileList' ||
         obj0.typeName === 'DOMTokenList' || obj0.typeName === 'StyleSheetList' ||
         obj0.typeName === 'TypedArray' || obj0.typeName === 'Int8Array' ||
         obj0.typeName === 'Uint8Array' || obj0.typeName === 'Uint8ClampedArray' ||
         obj0.typeName === 'Int16Array' || obj0.typeName === 'Uint16Array' ||
         obj0.typeName === 'Int32Array' || obj0.typeName === 'Uint32Array' ||
         obj0.typeName === 'Float16Array' || obj0.typeName === 'Float32Array' ||
         obj0.typeName === 'Float64Array' || obj0.typeName === 'BigInt64Array' ||
         obj0.typeName === 'BigUint64Array') &&
        kv0 && D.isNonNegativeIntVal(kv0) && objReg != null &&
        !(ctx && ctx.tamper && ctx.tamper.builtinProtoTouched)) {
      const lrO = (keyReg != null && state && state.denseRel && state.denseRel.lenReg)
        ? state.denseRel.lenReg[keyReg]
        : null;
      if (lrO && lrO.delta === -1 && lrO.objId === 'oreg:' + objReg) {
        return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
      }
    }
    if (obj0 && obj0.kind === D.V.OBJECT && obj0.objId && state && state.heap &&
        kv0 && D.isNonNegativeIntVal(kv0)) {
      const cellD = D.overlayGetRaw(state.heap, obj0.objId);
      if (cellD && cellD.denseUpToLength === true) {
        const lr = (keyReg != null && state.denseRel && state.denseRel.lenReg)
          ? state.denseRel.lenReg[keyReg]
          : null;
        if (lr && lr.objId === obj0.objId && lr.delta === -1) {
          D.overlayGetStruct(state.heap, obj0.objId);
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        const lf = cellD.fields && hasOwn(cellD.fields, 'length') &&
          !(cellD.maybeAbsentFields && cellD.maybeAbsentFields.has('length'))
          ? cellD.fields.length : null;
        let minLen = -1;
        if (lf) {
          if (lf.kind === D.V.CONCRETE && typeof lf.value === 'number' && Number.isInteger(lf.value) && lf.value >= 1) {
            minLen = lf.value;
          } else if (lf.kind === D.V.INTERVAL && typeof lf.lo === 'number' && lf.lo >= 1) {
            minLen = lf.lo;
          } else if (lf.kind === D.V.ONE_OF && Array.isArray(lf.values) && lf.values.length > 0) {
            let m = Infinity;
            for (let li = 0; li < lf.values.length; li++) {
              const lv = lf.values[li];
              if (typeof lv !== 'number' || !Number.isInteger(lv) || lv < 1) { m = -1; break; }
              if (lv < m) m = lv;
            }
            if (Number.isFinite(m) && m >= 1) minLen = m;
          }
        }
        if (minLen >= 1) {
          let maxKey = Infinity;
          if (kv0.kind === D.V.CONCRETE) maxKey = kv0.value;
          else if (kv0.kind === D.V.INTERVAL && typeof kv0.hi === 'number') maxKey = kv0.hi;
          else if (kv0.kind === D.V.ONE_OF && Array.isArray(kv0.values) && kv0.values.length > 0) {
            let mk = -1;
            for (let ki = 0; ki < kv0.values.length; ki++) {
              if (kv0.values[ki] > mk) mk = kv0.values[ki];
            }
            maxKey = mk;
          }
          if (maxKey >= 0 && maxKey < minLen) {
            D.overlayGetField(state.heap, obj0.objId, 'length');
            return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
          }
        }
      }
    }
    if (obj0 && obj0.kind === D.V.OBJECT && obj0.objId && state && state.heap &&
        kv0 && kv0.kind === D.V.CONCRETE && kv0.value != null &&
        (typeof kv0.value === 'string' || typeof kv0.value === 'number' || typeof kv0.value === 'boolean')) {
      const ks0 = String(kv0.value);
      const cell0 = D.overlayGetField(state.heap, obj0.objId, ks0);
      if (cell0 && (cell0.kind === 'Array' || cell0.kind === 'Object' || cell0.kind === 'object' || cell0.kind === 'Arguments')) {
        const isArray0 = cell0.kind === 'Array';
        const isArgs0 = cell0.kind === 'Arguments';
        const isMaybeAbsentOwn = !!(cell0.maybeAbsentFields && cell0.maybeAbsentFields.has(ks0));
        const definiteOwn =
          ((isArray0 || isArgs0) && ks0 === 'length') ||
          (isArgs0 && ks0 === 'callee') ||
          (cell0.fields && hasOwn(cell0.fields, ks0) &&
            cell0.fields[ks0] && cell0.fields[ks0].kind !== D.V.BOTTOM &&
            !isMaybeAbsentOwn) ||
          (cell0.getters && hasOwn(cell0.getters, ks0)) ||
          (cell0.setters && hasOwn(cell0.setters, ks0));
        if (definiteOwn) {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        const idx0 = Number(ks0);
        const isArrIdx0 = Number.isInteger(idx0) && idx0 >= 0 && idx0 < 4294967295 && String(idx0) === ks0;
        const hasOwnSlot = !!(
          (cell0.fields && hasOwn(cell0.fields, ks0)) ||
          (cell0.getters && hasOwn(cell0.getters, ks0)) ||
          (cell0.setters && hasOwn(cell0.setters, ks0))
        );
        const cw0 = D.cellMeta(cell0, 'computedWrite');
        const specCw0 = cw0 ? cellSpecialCwForProp(cell0, ks0) : null;
        const cwMatches0 = !!(cw0 && (specCw0 ? !!specCw0.value : cwKeyCouldMatchProp(D.cellMeta(cell0, 'computedWriteKey'), ks0)));
        let ownProvablyAbsent = false;
        if (!hasOwnSlot && !D.cellMeta(cell0, 'opaqueSource') && !cwMatches0) {
          if (isArray0) {
            if (!isArrIdx0 || (!D.cellMeta(cell0, 'any') && !D.cellMeta(cell0, 'widened'))) {
              ownProvablyAbsent = true;
            }
          } else {
            if (!D.cellMeta(cell0, 'any') && !D.cellMeta(cell0, 'widened')) {
              ownProvablyAbsent = true;
            }
          }
        }
        if (!includeProto) {
          if (ownProvablyAbsent) {
            return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
          }
          return null;
        }
        // Field-granular prototype chain traversal for `ks0 in obj0` — avoids
        // `extractExactOwnObjectKeys` -> `D.overlayGet` full-cell poisoning.
        if (cell0.protoUnknown) return null;
        let protoStatus = 'no'; // 'yes' | 'no' | 'maybe'
        let endsAtNull0 = !!cell0.nullProto;
        if (!endsAtNull0) {
          const startProtos = D.cellProtos(cell0);
          if (startProtos && startProtos.length > 0) {
            const pSeen = new Set([obj0.objId]);
            const pWork = [];
            let allNull = true;
            let pUnknown = false;
            let hadMultiProto = startProtos.length > 1;
            for (let pi = 0; pi < startProtos.length; pi++) {
              const sp = startProtos[pi];
              if (typeof sp === 'string') pWork.push(sp);
              else if (sp !== null) allNull = false;
            }
            while (pWork.length > 0) {
              const pid = pWork.pop();
              if (pSeen.has(pid)) continue;
              pSeen.add(pid);
              const pc = D.overlayGetField(state.heap, pid, ks0);
              if (!pc) { allNull = false; continue; }
              if (pc.kind === 'Proxy') { pUnknown = true; allNull = false; continue; }
              const pHasOwn = !!(
                (pc.fields && hasOwn(pc.fields, ks0) && pc.fields[ks0] && pc.fields[ks0].kind !== D.V.BOTTOM) ||
                (pc.getters && hasOwn(pc.getters, ks0)) ||
                (pc.setters && hasOwn(pc.setters, ks0))
              );
              const pMaybeAbsent = !!(pc.maybeAbsentFields && pc.maybeAbsentFields.has(ks0));
              if (pHasOwn && !pMaybeAbsent) {
                if (!hadMultiProto && !pUnknown) {
                  protoStatus = 'yes';
                  break;
                }
                protoStatus = 'maybe';
              } else if (pHasOwn && pMaybeAbsent) {
                protoStatus = 'maybe';
              }
              if (D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened')) {
                pUnknown = true;
              } else {
                const pcw = D.cellMeta(pc, 'computedWrite');
                if (pcw) {
                  const pSpecCw = cellSpecialCwForProp(pc, ks0);
                  const pCwMatch = pSpecCw ? !!pSpecCw.value : cwKeyCouldMatchProp(D.cellMeta(pc, 'computedWriteKey'), ks0);
                  if (pCwMatch) pUnknown = true;
                }
              }
              if (pc.protoUnknown) { pUnknown = true; allNull = false; }
              const nextPs = D.cellProtos(pc);
              if (nextPs.length > 1) hadMultiProto = true;
              if (nextPs.length === 0 || pc.protoUnknown) {
                if (!pc.nullProto) allNull = false;
              }
              for (let ni = 0; ni < nextPs.length; ni++) {
                const np = nextPs[ni];
                if (typeof np === 'string' && !pSeen.has(np)) pWork.push(np);
              }
            }
            if (protoStatus !== 'yes') {
              if (pUnknown) protoStatus = 'maybe';
              endsAtNull0 = allNull && !pUnknown;
            }
          }
        }
        if (protoStatus === 'yes') {
          return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
        }
        if (!endsAtNull0 && protoStatus !== 'maybe') {
          const builtinType0 = isArray0 ? 'Array' : 'Object';
          const chain0 = builtinProtoChain(db, builtinType0);
          let builtinHit = false;
          let builtinUnknown = false;
          for (let bi = 0; bi < chain0.length; bi++) {
            const bpc = D.overlayGetField(state.heap, builtinProtoId(chain0[bi]), ks0);
            if (!bpc) continue;
            const bHas = !!(
              (bpc.fields && hasOwn(bpc.fields, ks0) && bpc.fields[ks0] && bpc.fields[ks0].kind !== D.V.BOTTOM) ||
              (bpc.getters && hasOwn(bpc.getters, ks0)) ||
              (bpc.setters && hasOwn(bpc.setters, ks0))
            );
            const bMaybeAbs = !!(bpc.maybeAbsentFields && bpc.maybeAbsentFields.has(ks0));
            if (bHas && !bMaybeAbs) { builtinHit = true; break; }
            if (bHas && bMaybeAbs) { builtinUnknown = true; continue; }
            if (D.cellMeta(bpc, 'any') || D.cellMeta(bpc, 'widened') || D.cellMeta(bpc, 'opaqueSource')) {
              builtinUnknown = true;
            } else {
              const bcw = D.cellMeta(bpc, 'computedWrite');
              if (bcw) {
                const bSpecCw = cellSpecialCwForProp(bpc, ks0);
                const bCwMatch = bSpecCw ? !!bSpecCw.value : cwKeyCouldMatchProp(D.cellMeta(bpc, 'computedWriteKey'), ks0);
                if (bCwMatch) builtinUnknown = true;
              }
            }
          }
          if (builtinHit) {
            return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
          }
          if (!builtinUnknown) {
            if (OBJECT_PROTO_KEYS.indexOf(ks0) !== -1 || ks0 === 'constructor' ||
                (db && (TDB.lookupProp(db, builtinType0, ks0) || TDB.lookupMethod(db, builtinType0, ks0)))) {
              return D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
            }
            if (builtinType0 === 'Array' && ks0 !== 'length' && !isArrIdx0) {
              // Array.prototype list in TypeDB is not exhaustive: unknown, never false.
              protoStatus = 'maybe';
            }
          } else {
            protoStatus = 'maybe';
          }
        }
        if (ownProvablyAbsent && protoStatus === 'no') {
          return D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
        }
        return null;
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
        const pc = D.overlayGetStruct(state.heap, pid);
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

  return {
    extractExactOwnObjectKeys,
    forInKeys,
    collectProtoChainKeys,
    inheritedOrHiddenMember,
    evalObjectHasKey,
  };
}

module.exports = Object.freeze({ createHasKey });

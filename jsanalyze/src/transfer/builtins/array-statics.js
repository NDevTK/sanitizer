// transfer/builtins/array-statics.js — ArrayBuffer.isView, Array.isArray/of/from/fromAsync, TypedArray.of/from & Error.isError
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const { checkBudget } = require('../../pipeline/context.js');
const { refineClosureCellIfRead } = require('../../worklist/refine.js');
const { getFunctionById } = require('../primitives.js');

function createArrayStatics(deps, helpers) {
  const {
    hasOwn, dbType, unwrapPromiseValue, wrapPromiseValue, collectReachableHeapTaint,
    iteratedElementTypeForValue, collectWebPairEntries, raiseGeneratorThrow, invokeCalleeValue, materializeCustomIterable,
    resolveProxyChain, markMayThrow, isArrayCell, inspectArrayCell, allocArrayFromValues,
    isMapCell, isSetCell, isGeneratorCell, collectSetElements, collectMapEntries,
    applyConstructValue, writePropCore,
  } = deps;
  const {
    TYPED_ARRAY_BPE, nonCallableKind, allocTypedArrayFromValues,
  } = helpers;

  function isPossibleConstructor(ctx, state, v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      return v.variants.some(x => isPossibleConstructor(ctx, state, x));
    }
    if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
        v.kind === D.V.STR_PATTERN || v.kind === D.V.KEY_LIST || v.kind === D.V.BOUND_METHOD) {
      return false;
    }
    if (v.kind === D.V.CLOSURE && v.functionId) {
      const fn = getFunctionById(ctx.module, v.functionId);
      if (fn && (fn.isArrow || fn.isAsync || fn.isGenerator)) return false;
      return true;
    }
    if (v.kind === D.V.OBJECT && v.objId) {
      const c = D.overlayGet(state.heap, v.objId);
      return !!(c && (c.kind === 'Class' || c.kind === 'Proxy' || D.cellMeta(c, 'ctor')));
    }
    if (v.kind === D.V.OPAQUE) {
      if (v.boundCall) return true;
      if (v.typeName && v.typeName.startsWith('Global') && ctx.typeDB) {
        const td = dbType(ctx.typeDB, v.typeName);
        if (td && !td.construct && !td.prototypeName && v.typeName !== 'GlobalAbortSignalCtor') return false;
        return true;
      }
      return !v.typeName || v.typeName === 'Function' || v.typeName === 'Object';
    }
    return v.kind === D.V.TOP;
  }

  function handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    const tvBuiltin = TDB.builtinNameOf(ctx.typeDB, tv);
    if (tvBuiltin === 'ArrayBuffer' && m === 'isView') {
      const arg = unwrapPromiseValue(effectiveArgs[0]);
      if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.concrete(false, 'boolean', loc) };
      const vars = D.disjunctVariants(arg);
      let acc = null;
      for (const v of vars) {
        let res = null;
        if (v.kind === D.V.OBJECT && v.objId) {
          const c = D.overlayGetStruct(state.heap, v.objId);
          res = !!(c && (c.kind === 'TypedArray' || c.kind === 'DataView'));
        } else if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.CLOSURE ||
            v.kind === D.V.BOUND_METHOD || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN ||
            v.kind === D.V.KEY_LIST) {
          res = false;
        } else if (v.kind === D.V.OPAQUE && (v.jsonDecoded || v.jsonOrProto)) {
          res = false;
        } else if (v.kind === D.V.OPAQUE && v.typeName) {
          if (v.typeName === 'DataView' || hasOwn(TYPED_ARRAY_BPE, v.typeName)) {
            res = true;
          } else if (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
              v.typeName === 'BigInt' || v.typeName === 'Symbol' || v.typeName === 'Function' ||
              v.typeName === 'Array' || v.typeName === 'ArrayBuffer' || v.typeName === 'SharedArrayBuffer' ||
              v.typeName.startsWith('Global')) {
            res = false;
          }
        }
        const bv = res !== null ? D.withFormula(D.concrete(res, 'boolean', loc), SMT.mkConst(res)) : D.opaque([], 'Boolean', loc);
        acc = acc ? D.join(acc, bv) : bv;
      }
      return { state, value: acc || D.opaque([], 'Boolean', loc) };
    }
    // Node.js `process.binding('util')` returns the internal C++ util binding
    // exposing the same V8 internal-slot type guards re-exported by `util.types`.
    if (tv && tv.kind === D.V.OPAQUE && tv.typeName === 'NodeProcess' && m === 'binding') {
      const arg0 = effectiveArgs[0];
      if (arg0 && arg0.kind === D.V.CONCRETE && arg0.value === 'util' &&
          ctx.typeDB && dbType(ctx.typeDB, 'NodeUtilTypes')) {
        return { state, value: D.opaque([], 'NodeUtilTypes', loc) };
      }
      return null;
    }
    // Node.js `Buffer.isBuffer(v)` & `util.types.is*(v)`: exact V8 internal-slot
    // predicates (do NOT unwrap Promises, and Proxy wrappers do not inherit
    // target internal slots).
    if ((tvBuiltin === 'Buffer' && m === 'isBuffer') || tvBuiltin === 'util.types') {
      const UTIL_SLOT_PRED = {
        isBuffer:           'NodeBuffer',
        isTypedArray:       'TypedArray',
        isArrayBufferView:  'ArrayBufferView',
        isArrayBuffer:      'ArrayBuffer',
        isSharedArrayBuffer:'SharedArrayBuffer',
        isAnyArrayBuffer:   'AnyArrayBuffer',
        isDataView:         'DataView',
        isDate:             'Date',
        isRegExp:           'RegExp',
        isMap:              'Map',
        isSet:              'Set',
        isWeakMap:          'WeakMap',
        isWeakSet:          'WeakSet',
        isPromise:          'Promise',
        isArgumentsObject:  'Arguments',
        isNativeError:      'Error',
        isGeneratorObject:  'Generator',
        isProxy:            'Proxy',
        isInt8Array:        'Int8Array',
        isUint8Array:       'Uint8Array',
        isUint8ClampedArray:'Uint8ClampedArray',
        isInt16Array:       'Int16Array',
        isUint16Array:      'Uint16Array',
        isInt32Array:       'Int32Array',
        isUint32Array:      'Uint32Array',
        isFloat32Array:     'Float32Array',
        isFloat64Array:     'Float64Array',
        isBigInt64Array:    'BigInt64Array',
        isBigUint64Array:   'BigUint64Array',
      };
      const want = hasOwn(UTIL_SLOT_PRED, m) ? UTIL_SLOT_PRED[m] : null;
      if (want) {
        const arg = effectiveArgs[0];
        if (!arg || arg.kind === D.V.BOTTOM) {
          return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
        }
        const matchesTypeName = (tn) => {
          if (!tn || tn === 'Object') return null;
          if (want === 'NodeBuffer') {
            if (tn === 'NodeBuffer') return true;
            if (tn === 'Uint8Array' || tn === 'TypedArray') return null;
            return false;
          }
          if (want === 'TypedArray') {
            if (tn === 'NodeBuffer' || tn === 'TypedArray' || hasOwn(TYPED_ARRAY_BPE, tn)) return true;
            return false;
          }
          if (want === 'ArrayBufferView') {
            if (tn === 'DataView' || tn === 'NodeBuffer' || tn === 'TypedArray' || hasOwn(TYPED_ARRAY_BPE, tn)) return true;
            return false;
          }
          if (want === 'AnyArrayBuffer') {
            if (tn === 'ArrayBuffer' || tn === 'SharedArrayBuffer') return true;
            return false;
          }
          if (want === 'Uint8Array') {
            if (tn === 'Uint8Array' || tn === 'NodeBuffer') return true;
            if (tn === 'TypedArray') return null;
            return false;
          }
          if (want === 'Error') {
            if (tn === 'Error' || (ctx.typeDB && D.typeChainIncludes(ctx.typeDB, tn, 'Error'))) return true;
            return false;
          }
          if (hasOwn(TYPED_ARRAY_BPE, want)) {
            if (tn === want) return true;
            if (tn === 'TypedArray') return null;
            return false;
          }
          return tn === want;
        };
        const KNOWN_NON_CLASS_KINDS = {
          Object: true, object: true, Array: true, Arguments: true, Function: true,
          ClosureCell: true, Map: true, Set: true, WeakMap: true, WeakSet: true,
          RegExp: true, Date: true, Promise: true, ArrayBuffer: true,
          SharedArrayBuffer: true, DataView: true, TypedArray: true, Error: true,
          Generator: true, Proxy: true, NodeBuffer: true,
        };
        const vars = D.disjunctVariants(arg);
        let acc = null;
        for (let vi = 0; vi < vars.length; vi++) {
          const v = vars[vi];
          let res = null;
          if (!v || v.kind === D.V.BOTTOM) {
            res = false;
          } else if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
              v.kind === D.V.STR_PATTERN || v.kind === D.V.KEY_LIST ||
              v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) {
            res = false;
          } else if (v.kind === D.V.OPAQUE && (v.jsonDecoded || v.jsonOrProto)) {
            res = false;
          } else if (v.kind === D.V.OBJECT && v.objId) {
            const c = D.overlayGetStruct(state.heap, v.objId);
            const vtn = v.typeName || (c && c.typeName) || null;
            if (vtn && typeof vtn === 'string' && vtn.startsWith('class:')) {
              res = (want === 'Proxy') ? false : null;
            } else if (c && hasOwn(KNOWN_NON_CLASS_KINDS, c.kind)) {
              const effKind = (c.kind === 'Object' || c.kind === 'object')
                ? (c.typeName || v.typeName || 'Object')
                : (c.kind === 'TypedArray' ? (c.typeName || v.typeName || 'TypedArray') : c.kind);
              if (effKind === 'Object' || effKind === 'object' || effKind === 'Array' ||
                  effKind === 'Function' || effKind === 'ClosureCell') {
                res = false;
              } else {
                res = matchesTypeName(effKind);
              }
            }
          } else if (v.kind === D.V.OPAQUE) {
            if (v.typeNames && v.typeNames.size > 1) {
              let allT = true;
              let allF = true;
              for (const tn of v.typeNames) {
                const mRes = matchesTypeName(tn);
                if (mRes !== true) allT = false;
                if (mRes !== false) allF = false;
              }
              res = allT ? true : (allF ? false : null);
            } else if (v.typeName) {
              if (v.typeName === 'Object' || v.typeName === 'Proxy') {
                res = (v.typeName === 'Proxy') ? (want === 'Proxy') : null;
              } else if (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean' ||
                  v.typeName === 'BigInt' || v.typeName === 'Symbol' || v.typeName === 'Function' ||
                  v.typeName.startsWith('Global') ||
                  (ctx.typeDB && dbType(ctx.typeDB, v.typeName))) {
                res = matchesTypeName(v.typeName);
              }
            }
          }
          const bv = res !== null
            ? D.withFormula(D.concrete(res, 'boolean', loc), SMT.mkConst(res))
            : D.opaque([], 'Boolean', loc);
          acc = acc ? D.join(acc, bv) : bv;
        }
        return { state, value: acc || D.opaque([], 'Boolean', loc) };
      }
    }
    // --- 6. Array & TypedArray static methods ---
    const isTypedArrayCtor = !!(tvBuiltin && (tvBuiltin === 'TypedArray' || hasOwn(TYPED_ARRAY_BPE, tvBuiltin)));
    if (tvBuiltin === 'Array' || isTypedArrayCtor) {
      if (m === 'of') {
        if (isTypedArrayCtor) {
          const hasExplicit = !!(instr && hasOwn(instr, 'explicitThis'));
          const explicitC = hasExplicit && instr.explicitThis ? unwrapPromiseValue(instr.explicitThis) : null;
          const ctorThis = hasExplicit ? explicitC : tv;
          if (!ctorThis || !isPossibleConstructor(ctx, state, ctorThis)) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (tvBuiltin === 'TypedArray' && (!explicitC || (explicitC.kind === D.V.OPAQUE && explicitC.typeName === 'GlobalTypedArrayCtor'))) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          return allocTypedArrayFromValues(
            ctx, state, instr, 'tao', tvBuiltin, TYPED_ARRAY_BPE[tvBuiltin] || 1, effectiveArgs, true, loc
          );
        }
        // ECMA-262 §23.1.2.3 Array.of(...items): if `this` (`C`) is a constructor
        // (distinct from `%Array%`), construct `new C(items.length)`, define own
        // properties `0..len-1`, set `length = len`, and return `A`.
        const explicitC = instr && instr.explicitThis ? unwrapPromiseValue(instr.explicitThis) : null;
        if (explicitC && !(explicitC.kind === D.V.OPAQUE && explicitC.typeName === 'GlobalArrayCtor') &&
            isPossibleConstructor(ctx, state, explicitC)) {
          return (async () => {
            const lenVal = D.concrete(effectiveArgs.length, 'number', loc);
            const cr = await applyConstructValue(ctx, state, instr, explicitC, [lenVal], loc);
            state = cr.state;
            if (D.isDefiniteThrow(state)) return { state, value: D.bottom() };
            const targetA = cr.value;
            for (let i = 0; i < effectiveArgs.length; i++) {
              const wr = writePropCore(ctx, state, targetA, String(i), effectiveArgs[i], loc, false, undefined, undefined, true);
              state = (wr && typeof wr.then === 'function') ? await wr : wr;
              if (D.isDefiniteThrow(state)) return { state, value: D.bottom() };
            }
            const lwr = writePropCore(ctx, state, targetA, 'length', lenVal, loc, false, undefined, undefined, false);
            state = (lwr && typeof lwr.then === 'function') ? await lwr : lwr;
            if (D.isDefiniteThrow(state)) return { state, value: D.bottom() };
            return { state, value: targetA };
          })();
        }
        const res = allocArrayFromValues(ctx, state, instr, 'ao', effectiveArgs, effectiveArgs.length, loc);
        return { state: res.state, value: res.ref };
      }
      if (tvBuiltin === 'Array' && m === 'isArray') {
        // ECMA-262 §23.1.2.2: Array.isArray does NOT unwrap Promises, and
        // `Array.prototype` IS an Array exotic object (`Array.isArray(Array.prototype) === true`).
        const arg = effectiveArgs[0];
        if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.concrete(false, 'boolean', loc) };
        let threwRevoked = false;
        let sawNonRevoked = false;
        const isArrayVariant = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return D.concrete(false, 'boolean', loc);
          if (v.kind === D.V.KEY_LIST) { sawNonRevoked = true; return D.concrete(true, 'boolean', loc); }
          if (v.kind === D.V.OBJECT && v.objId) {
            if (v.objId === 'builtin:Array.prototype') {
              sawNonRevoked = true;
              return D.concrete(true, 'boolean', loc);
            }
            const c = D.overlayGetRaw(state.heap, v.objId);
            if (!c) {
              D.overlayGetStruct(state.heap, v.objId);
            } else if (c.kind === 'Proxy') {
              const chain = resolveProxyChain(state, v, null);
              if (chain.revoked) threwRevoked = true;
              if (chain.targets.length === 0) return null;
              let sub = null;
              for (let ti = 0; ti < chain.targets.length; ti++) {
                const r = isArrayVariant(chain.targets[ti]);
                if (r) sub = sub ? D.join(sub, r) : r;
              }
              return sub;
            }
            sawNonRevoked = true;
            return D.concrete(isArrayCell(v, c), 'boolean', loc);
          }
          sawNonRevoked = true;
          if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF ||
              v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN ||
              v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) {
            return D.concrete(false, 'boolean', loc);
          }
          if (v.kind === D.V.OPAQUE && v.typeName === 'Array' && !(v.typeNames && v.typeNames.size > 1)) {
            return D.concrete(true, 'boolean', loc);
          }
          if (v.kind === D.V.OPAQUE && v.notArray) {
            return D.concrete(false, 'boolean', loc);
          }
          const isDefNonArrayTypeName = (tn) => !!(
            tn && tn !== 'Array' && tn !== 'Object' && (
              tn === 'String' || tn === 'Boolean' || tn === 'Number' || tn === 'Function' ||
              tn === 'Symbol' || tn === 'BigInt' || tn.startsWith('Global') ||
              (ctx.typeDB && dbType(ctx.typeDB, tn))
            )
          );
          if (v.kind === D.V.OPAQUE) {
            if (v.typeNames && v.typeNames.size > 0) {
              let allNonArr = true;
              for (const tn of v.typeNames) {
                if (!isDefNonArrayTypeName(tn)) { allNonArr = false; break; }
              }
              if (allNonArr) return D.concrete(false, 'boolean', loc);
            } else if (isDefNonArrayTypeName(v.typeName)) {
              return D.concrete(false, 'boolean', loc);
            }
          }
          return D.opaque([], 'Boolean', loc);
        };
        const narrowOpaqueArraySplit = (vv, isTrue) => {
          if (!vv || vv.kind !== D.V.OPAQUE || vv.domCell) return vv;
          if (isTrue) {
            if (vv.notArray) return D.bottom();
            if (vv.typeNames && vv.typeNames.size > 0) {
              if (!vv.typeNames.has('Array') && !vv.typeNames.has('Object')) return D.bottom();
            } else if (vv.typeName && vv.typeName !== 'Object' && vv.typeName !== 'Array') {
              return vv;
            }
            const copy = Object.assign({}, vv, { typeName: 'Array' });
            if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
            if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
            if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
            return Object.freeze(copy);
          }
          if (vv.typeNames && vv.typeNames.size > 0) {
            if (!vv.typeNames.has('Array') && !vv.typeNames.has('Object')) return vv;
            const kept = [];
            for (const tn of vv.typeNames) {
              if (tn !== 'Array') kept.push(tn);
            }
            if (kept.length === 0) return D.bottom();
            const copy = Object.assign({}, vv, { typeName: kept[0] });
            delete copy.typeNames;
            if (kept.indexOf('Object') !== -1) copy.notArray = true;
            const base = Object.freeze(copy);
            return kept.length === 1 ? base : D.withTypeNames(base, kept);
          }
          if ((!vv.typeName || vv.typeName === 'Object') && !vv.notArray) {
            return Object.freeze(Object.assign({}, vv, { notArray: true }));
          }
          return vv;
        };
        const vars = D.disjunctVariants(arg);
        let acc = null;
        let trueVars = null;
        let falseVars = null;
        let unkVars = null;
        for (let i = 0; i < vars.length; i++) {
          const v = vars[i];
          const r = isArrayVariant(v);
          if (r) {
            acc = acc ? D.join(acc, r) : r;
            if (vars.length >= 2) {
              if (r.kind === D.V.CONCRETE && r.value === true) {
                if (!trueVars) trueVars = [];
                trueVars.push(v);
              } else if (r.kind === D.V.CONCRETE && r.value === false) {
                if (!falseVars) falseVars = [];
                falseVars.push(v);
              } else {
                if (!unkVars) unkVars = [];
                unkVars.push(v);
              }
            }
          }
        }
        if (threwRevoked && !sawNonRevoked) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (threwRevoked) state = markMayThrow(state);
        const outVal = acc || D.opaque([], 'Boolean', loc);
        if (!threwRevoked && vars.length >= 2 &&
            instr && !instr.hasSpread && Array.isArray(instr.args) &&
            typeof instr.args[0] === 'string' && instr.dest != null) {
          const tBucket = trueVars ? trueVars.slice() : [];
          const fBucket = falseVars ? falseVars.slice() : [];
          if (unkVars) {
            for (let ui = 0; ui < unkVars.length; ui++) {
              const tvU = narrowOpaqueArraySplit(unkVars[ui], true);
              if (tvU && tvU.kind !== D.V.BOTTOM) tBucket.push(tvU);
              const fvU = narrowOpaqueArraySplit(unkVars[ui], false);
              if (fvU && fvU.kind !== D.V.BOTTOM) fBucket.push(fvU);
            }
          }
          if (tBucket.length > 0 && fBucket.length > 0 &&
              (tBucket.length < vars.length || fBucket.length < vars.length)) {
            const argReg = instr.args[0];
            const curFn = (ctx && ctx.module && ctx.step.currentFnId)
              ? getFunctionById(ctx.module, ctx.step.currentFnId)
              : null;
            const wantSplit = !curFn || !curFn._ctrlOrRetRegs || curFn._ctrlOrRetRegs.has(instr.dest);
            if (wantSplit && D.getReg(state, argReg) === arg) {
              const baseState = D.freezeState(state);
              const tArg = tBucket.length === 1 ? tBucket[0] : D.joinMany(tBucket, ctx.typeDB);
              const fArg = fBucket.length === 1 ? fBucket[0] : D.joinMany(fBucket, ctx.typeDB);
              const callerDefs = curFn && curFn._defs;
              let tSt = D.refineReg(baseState, argReg, tArg);
              let fSt = D.refineReg(baseState, argReg, fArg);
              if (callerDefs) {
                tSt = refineClosureCellIfRead(tSt, callerDefs, argReg, tArg);
                fSt = refineClosureCellIfRead(fSt, callerDefs, argReg, fArg);
              }
              return {
                state: baseState,
                value: outVal,
                splitOutputs: [
                  { state: tSt, value: D.concrete(true, 'boolean', loc) },
                  { state: fSt, value: D.concrete(false, 'boolean', loc) },
                ],
              };
            }
          }
        }
        return { state, value: outVal };
      }
      if (m === 'from' || (!isTypedArrayCtor && m === 'fromAsync')) {
        return (async () => {
        const isAsync = m === 'fromAsync';
        const failFrom = (st, errVal) => isAsync
          ? { state: st, value: wrapPromiseValue(null, loc, errVal) }
          : { state: st, threw: true, thrownValue: errVal };
        const iter = unwrapPromiseValue(effectiveArgs[0]);
        const mapFn = effectiveArgs[1];
        const mapThis = effectiveArgs[2] || D.concrete(undefined, undefined, loc);
        // Validate nullish `items` and non-callable `mapFn` per ECMA-262.
        if (mapFn && mapFn.kind !== D.V.BOTTOM && !(mapFn.kind === D.V.CONCRETE && mapFn.value === undefined)) {
          const nck = nonCallableKind(ctx, state, mapFn);
          if (nck === 'definite') return failFrom(state, D.opaque([], 'TypeError', loc));
          if (nck === 'may' && !isAsync) state = markMayThrow(state);
        }
        if (!iter || (iter.kind === D.V.CONCRETE && (iter.value === null || iter.value === undefined))) {
          return failFrom(state, D.opaque([], 'TypeError', loc));
        }
        const iterVars = D.disjunctVariants(iter);
        if (iterVars.length > 0 && iterVars.every(iv => iv && iv.kind === D.V.CONCRETE && (iv.value === null || iv.value === undefined))) {
          return failFrom(state, D.opaque([], 'TypeError', loc));
        }
        const prevThrows = isAsync ? D.getThrows(state) : null;
        const prevFlag = isAsync ? ctx.step.instrThrew : false;
        if (isAsync) { state = D.clearThrows(state); ctx.step.instrThrew = false; }
        let elems = [];
        let exact = true;
        const web = collectWebPairEntries(ctx, state, iter, loc);
        if (web) {
          exact = !web.hasTainted;
          for (let i = 0; i < web.entries.length; i++) {
            const pair = allocArrayFromValues(
              ctx, state, instr, 'afw' + i,
              [web.entries[i].key, web.entries[i].val], 2, loc
            );
            state = pair.state;
            elems.push(pair.ref);
          }
          if (web.hasTainted) {
            const kVal = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
            const vVal = D.opaque(web.chainIds, 'String', loc, web.taintedLabels);
            const pair = allocArrayFromValues(ctx, state, instr, 'afwt', [kVal, vVal], 2, loc);
            state = pair.state;
            elems.push(pair.ref);
          }
        } else if (iter && iter.kind === D.V.OBJECT && iter.objId) {
          const c = D.overlayGet(state.heap, iter.objId);
          if (isArrayCell(iter, c) || (c && (c.kind === 'Arguments' || c.kind === 'TypedArray'))) {
            const info = inspectArrayCell(c);
            let bufAny = null;
            if (c && c.kind === 'TypedArray' && c.fields && c.fields.buffer &&
                c.fields.buffer.kind === D.V.OBJECT && c.fields.buffer.objId) {
              const bc = D.overlayGet(state.heap, c.fields.buffer.objId);
              if (bc && bc.kind === 'ArrayBuffer') bufAny = D.cellMeta(bc, 'any') || null;
            }
            if (info.exactLen !== null) {
              for (let i = 0; i < info.exactLen; i++) {
                const ev = hasOwn(info.fields, String(i))
                  ? info.fields[String(i)]
                  : (c && c.kind === 'TypedArray' ? (bufAny || D.cellMeta(c, 'any') || D.concrete(0, 'number', loc)) : D.concrete(undefined, undefined, loc));
                elems.push(ev);
              }
            } else {
              exact = false;
              const j = info.joinedElems ? (bufAny ? D.join(info.joinedElems, bufAny) : info.joinedElems) : bufAny;
              if (j) elems.push(j);
            }
          } else if (isSetCell(iter, c) || isGeneratorCell(iter, c)) {
            state = raiseGeneratorThrow(state, c);
            const se = collectSetElements(c);
            exact = se.exact;
            elems = se.items.slice();
          } else if (isMapCell(iter, c)) {
            const me = collectMapEntries(c, loc);
            exact = !me.hasDynamic && !(c.maybeAbsentEntries && c.maybeAbsentEntries.size > 0);
            for (let i = 0; i < me.entries.length; i++) {
              const pair = allocArrayFromValues(ctx, state, instr, 'afm' + i, [me.entries[i].key, me.entries[i].val], 2, loc);
              state = pair.state;
              elems.push(pair.ref);
            }
          } else {
            const customIt = await materializeCustomIterable(ctx, state, instr, iter, isAsync, loc);
            if (customIt) {
              state = customIt.state;
              exact = customIt.exact;
              elems = customIt.items.slice();
            } else {
              let lenFieldVal = (c && c.fields && hasOwn(c.fields, 'length')) ? c.fields.length : null;
              if (c && c.getters && hasOwn(c.getters, 'length')) {
                const lgr = await invokeCalleeValue(ctx, state, instr, c.getters.length, iter, [], loc);
                state = lgr.state;
                if (D.isDefiniteThrow(state)) {
                  return failFrom(state, D.pendingThrown(state) || D.opaque([], 'TypeError', loc));
                }
                lenFieldVal = unwrapPromiseValue(lgr.value);
              }
              if (lenFieldVal &&
                  lenFieldVal.kind === D.V.CONCRETE &&
                  typeof lenFieldVal.value === 'number' &&
                  Number.isInteger(lenFieldVal.value) &&
                  lenFieldVal.value >= 0 && lenFieldVal.value <= 64 &&
                  !(c && c.maybeAbsentFields && c.maybeAbsentFields.size > 0) &&
                  !(c && D.cellMeta(c, 'opaqueSource'))) {
                for (let i = 0; i < lenFieldVal.value; i++) {
                  elems.push(c && c.fields && hasOwn(c.fields, String(i)) ? c.fields[String(i)] : D.concrete(undefined, undefined, loc));
                }
              } else {
                exact = false;
                const reached = collectReachableHeapTaint(state, [iter]);
                elems.push(D.opaque(reached.chainIds, null, loc, reached.labels));
              }
            }
          }
        } else if (iter && iter.kind === D.V.CONCRETE && typeof iter.value === 'string') {
          for (const chStr of Array.from(iter.value)) {
            let ch = D.concrete(chStr, 'string', loc, iter.labels);
            if (iter.assumptionIds) ch = D.withAssumptionIds(ch, iter.assumptionIds);
            elems.push(ch);
          }
        } else if (iter) {
          exact = false;
          let joined = null;
          for (const iv of iterVars) {
            const iterType = iteratedElementTypeForValue(ctx, iv);
            const reached = collectReachableHeapTaint(state, [iv]);
            const e = D.opaque(reached.chainIds, iterType, loc, reached.labels);
            joined = joined ? D.join(joined, e) : e;
          }
          if (joined) elems.push(joined);
        }
        if (isAsync) {
          for (let i = 0; i < elems.length; i++) {
            elems[i] = unwrapPromiseValue(elems[i]);
          }
        }
        if (mapFn && mapFn.kind !== D.V.BOTTOM && !(mapFn.kind === D.V.CONCRETE && mapFn.value === undefined)) {
          if (exact) {
            const mapped = [];
            for (let i = 0; i < elems.length; i++) {
              const r = await invokeCalleeValue(ctx, state, instr, mapFn, mapThis, [elems[i], D.concrete(i, 'number', loc)], loc);
              state = r.state;
              mapped.push(isAsync ? unwrapPromiseValue(r.value) : r.value);
            }
            elems = mapped;
          } else if (elems.length > 0) {
            let joinedElem = null;
            for (let i = 0; i < elems.length; i++) joinedElem = joinedElem ? D.join(joinedElem, elems[i], ctx.typeDB) : elems[i];
            const idxVal = D.interval(0, Infinity, loc, undefined, true);
            let curState = state;
            let rvAcc = null;
            let it = 0;
            const prevInLoopAf = ctx.step.inLoopBlock;
            ctx.step.inLoopBlock = true;
            try {
              while (true) {
                if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
                  if (!rvAcc) rvAcc = D.top(loc);
                  break;
                }
                const r = await invokeCalleeValue(ctx, curState, instr, mapFn, mapThis, [joinedElem, idxVal], loc);
                const stepVal = isAsync ? unwrapPromiseValue(r.value) : r.value;
                const nextRv = rvAcc
                  ? (it === 0 ? D.join(rvAcc, stepVal, ctx.typeDB) : D.widen(rvAcc, stepVal, ctx.typeDB))
                  : stepVal;
                const nextState = it === 0
                  ? D.joinStates(curState, r.state, ctx.typeDB)
                  : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
                const rvConv = it === 0 || (rvAcc !== null && D.leq(nextRv, rvAcc, ctx.typeDB));
                const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
                rvAcc = nextRv;
                curState = nextState;
                if (rvConv && stConv) break;
                it++;
              }
            } finally {
              ctx.step.inLoopBlock = prevInLoopAf;
            }
            state = curState;
            elems = rvAcc ? [rvAcc] : [];
          }
        }
        if (isAsync) {
          const thrown = D.pendingThrown(state);
          const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(state);
          ctx.step.instrThrew = prevFlag;
          state = D.withThrows(state, prevThrows);
          if (defThrew && thrown) {
            return { state, value: wrapPromiseValue(null, loc, thrown) };
          }
          const res = allocArrayFromValues(ctx, state, instr, 'afa', elems, exact ? elems.length : null, loc);
          return { state: res.state, value: wrapPromiseValue(res.ref, loc, thrown || null) };
        }
        if (isTypedArrayCtor) {
          return allocTypedArrayFromValues(
            ctx, state, instr, 'taf', tvBuiltin, TYPED_ARRAY_BPE[tvBuiltin], elems, exact, loc
          );
        }
        const res = allocArrayFromValues(ctx, state, instr, 'af', elems, exact ? elems.length : null, loc);
        return { state: res.state, value: res.ref };
        })();
      }
    }
    return null;
  }

  return {
    handle,
  };
}

module.exports = { createArrayStatics };

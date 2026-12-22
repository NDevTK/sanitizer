// transfer/builtins/object.js — Object, Reflect, Proxy.revocable & hasOwnProperty builtins
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const { REASONS } = require('../../assumptions.js');
const D = require('../../domain.js');
const GEN = require('../../generations.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const RX = require('../../regex.js');
const { accessorClosures, builtinCtorDefaultParent, classProtoParentId, dbType, getFunctionById, intrinsicDefaultParentId, materializeProtoTargetCell, noteArrayLengthShrunk } = require('../primitives.js');
const { noteAccessorClosures } = require('../effects.js');
const { profilerRecordPrecisionEvent } = require('../../pipeline/context.js');
const { refineClosureCellIfRead } = require('../../worklist/refine.js');

function createObjectBuiltins(deps) {
  const {
    hasOwn, mergeLabelSets, unwrapPromiseValue,
    collectReachableHeapTaint, extractStringCandidates,
    evalObjectHasKey, deletePropFromObjectCell, propLookupForVariant,
    writePropCore, recordDynamicOpaqueWrite, noteOpaquePropWrite, recordProtoPollutionWrite, replaceHeapCell, writeHeapCell,
    mergeOpaqueSourceIntoFields, collectWebPairEntries, enumerableOwnEntries,
    invokeCalleeValue, expandSpreadArgs, applyConstructValue, siteObjId,
    materializeCustomIterable, resolveProxyChain, markMayThrow, markDefiniteThrow,
    maybeEmitDynamicDomWriteSink,
    isArrayCell, isMapCell, isSetCell, isGeneratorCell,
    collectSetElements, collectMapEntries,
    inspectArrayCell, allocArrayFromValues, isCallableValue,
    resolveDynRef, resolveOwnKeyRefToken, coerceObjectToPrimitive,
    builtinInstanceTypeOfCtor, builtinProtoId,
  } = deps;

  function isConcreteRegex(v) {
    return !!(v && v.kind === D.V.CONCRETE && v.value && typeof v.value === 'object' && RX.regexSourceOf(v.value));
  }

  function closureBuiltinProtoId(ctx, v) {
    if (v && v.kind === D.V.CLOSURE && v.functionId && ctx && ctx.module) {
      const fn = getFunctionById(ctx.module, v.functionId);
      if (fn) {
        if (fn.isAsync && fn.isGenerator) return 'builtin:AsyncGeneratorFunction.prototype';
        if (fn.isGenerator) return 'builtin:GeneratorFunction.prototype';
        if (fn.isAsync) return 'builtin:AsyncFunction.prototype';
      }
    }
    return 'builtin:Function.prototype';
  }

  function builtinProtoParent(ctx, objId) {
    if (typeof objId !== 'string' || !objId.startsWith('builtin:')) return undefined;
    switch (objId) {
      case 'builtin:Object.prototype':
        return null;
      case 'builtin:AsyncFunction.prototype':
      case 'builtin:GeneratorFunction.prototype':
      case 'builtin:AsyncGeneratorFunction.prototype':
        return 'builtin:Function.prototype';
      case 'builtin:Generator.prototype':
        return 'builtin:Iterator.prototype';
      case 'builtin:AsyncGenerator.prototype':
        return 'builtin:AsyncIterator.prototype';
      case 'builtin:Int8Array.prototype':
      case 'builtin:Uint8Array.prototype':
      case 'builtin:Uint8ClampedArray.prototype':
      case 'builtin:Int16Array.prototype':
      case 'builtin:Uint16Array.prototype':
      case 'builtin:Int32Array.prototype':
      case 'builtin:Uint32Array.prototype':
      case 'builtin:Float16Array.prototype':
      case 'builtin:Float32Array.prototype':
      case 'builtin:Float64Array.prototype':
      case 'builtin:BigInt64Array.prototype':
      case 'builtin:BigUint64Array.prototype':
        return 'builtin:TypedArray.prototype';
      case 'builtin:TypeError.prototype':
      case 'builtin:RangeError.prototype':
      case 'builtin:SyntaxError.prototype':
      case 'builtin:ReferenceError.prototype':
      case 'builtin:URIError.prototype':
      case 'builtin:EvalError.prototype':
      case 'builtin:AggregateError.prototype':
        return 'builtin:Error.prototype';
      case 'builtin:TypedArray.prototype':
      case 'builtin:Iterator.prototype':
      case 'builtin:AsyncIterator.prototype':
      case 'builtin:Array.prototype':
      case 'builtin:Function.prototype':
      case 'builtin:String.prototype':
      case 'builtin:Number.prototype':
      case 'builtin:Boolean.prototype':
      case 'builtin:RegExp.prototype':
      case 'builtin:BigInt.prototype':
      case 'builtin:Symbol.prototype':
      case 'builtin:Map.prototype':
      case 'builtin:Set.prototype':
      case 'builtin:WeakMap.prototype':
      case 'builtin:WeakSet.prototype':
      case 'builtin:WeakRef.prototype':
      case 'builtin:FinalizationRegistry.prototype':
      case 'builtin:ArrayBuffer.prototype':
      case 'builtin:SharedArrayBuffer.prototype':
      case 'builtin:DataView.prototype':
      case 'builtin:Date.prototype':
      case 'builtin:Error.prototype':
      case 'builtin:Promise.prototype':
        return 'builtin:Object.prototype';
      default:
        return intrinsicDefaultParentId(ctx ? ctx.typeDB : null, objId);
    }
  }

  function isDefNullish(v) {
    return !v || (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined));
  }

  function isDefPrimitive(v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.CONCRETE) return !isConcreteRegex(v);
    if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return true;
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      return v.values.every(x => x === null || typeof x !== 'object');
    }
    if (v.kind === D.V.OPAQUE && (v.typeName === 'String' || v.typeName === 'Number' ||
        v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol')) {
      return true;
    }
    return false;
  }

  function isDefInvalidProto(v) {
    return isDefPrimitive(v) && !(v.kind === D.V.CONCRETE && v.value === null);
  }

  function classifyNullishThrow(val) {
    if (!val || val.kind === D.V.BOTTOM) return 'definite';
    const vars = D.disjunctVariants(val);
    if (vars.length === 0) return 'definite';
    let anyNullish = false;
    let allNullish = true;
    for (let i = 0; i < vars.length; i++) {
      if (isDefNullish(vars[i])) anyNullish = true;
      else allNullish = false;
    }
    if (allNullish) return 'definite';
    return anyNullish ? 'may' : null;
  }

  function classifyNonObjectThrow(val) {
    if (!val || val.kind === D.V.BOTTOM) return 'definite';
    const vars = D.disjunctVariants(val);
    if (vars.length === 0) return 'definite';
    let anyPrim = false;
    let allPrim = true;
    for (let i = 0; i < vars.length; i++) {
      if (isDefPrimitive(vars[i])) anyPrim = true;
      else allPrim = false;
    }
    if (allPrim) return 'definite';
    return anyPrim ? 'may' : null;
  }

  function classifyInvalidProtoThrow(val) {
    if (!val || val.kind === D.V.BOTTOM) return 'definite';
    const vars = D.disjunctVariants(val);
    if (vars.length === 0) return 'definite';
    let anyBad = false;
    let allBad = true;
    for (let i = 0; i < vars.length; i++) {
      if (isDefInvalidProto(vars[i])) anyBad = true;
      else allBad = false;
    }
    if (allBad) return 'definite';
    return anyBad ? 'may' : null;
  }

  function checkCellIntegrity(c, mode) {
    if (!c) return null;
    if (mode === 'isExtensible') {
      return !(c.nonExtensible || c.sealed || c.frozen);
    }
    if (mode === 'isSealed') {
      if (c.sealed || c.frozen) return true;
      if (!c.nonExtensible) return false;
    } else {
      if (c.frozen) return true;
      if (!(c.nonExtensible || c.sealed)) return false;
    }
    if (D.cellMeta(c, 'any') || D.cellMeta(c, 'opaqueSource') ||
        D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'widened')) {
      return null;
    }
    if ((c.symbols && Object.keys(c.symbols).length > 0) ||
        (c.symbolGetters && Object.keys(c.symbolGetters).length > 0) ||
        (c.symbolSetters && Object.keys(c.symbolSetters).length > 0)) {
      return null;
    }
    const isKeyNonConfig = (k) => !!(c.sealed || (c.nonConfig && c.nonConfig.has(k)) ||
      (c.kind === 'Array' && k === 'length'));
    if (c.getters) {
      for (const k in c.getters) {
        if (!isKeyNonConfig(k)) return false;
      }
    }
    if (c.setters) {
      for (const k in c.setters) {
        if (!isKeyNonConfig(k)) return false;
      }
    }
    if (c.fields) {
      for (const k in c.fields) {
        if (!isKeyNonConfig(k)) return false;
        if (mode === 'isFrozen') {
          const isDataNonWrit = !!(c.nonWritable && c.nonWritable.has(k));
          if (!isDataNonWrit) return false;
        }
      }
    }
    return true;
  }

  // Strictly iterative lookup for a property on an ordinary descriptor object
  // (including inherited properties and getters along the prototype chain).
  async function readDescriptorProp(ctx, state, instr, descVal, fieldName, loc) {
    const getters = accessorClosures(state, descVal, 'get', fieldName, 'field');
    if (getters.length > 0) {
      let acc = null;
      for (let gi = 0; gi < getters.length; gi++) {
        const r = await invokeCalleeValue(ctx, state, instr, getters[gi], descVal, [], loc);
        state = r.state;
        const rv = r.value || D.concrete(undefined, undefined, loc);
        acc = acc ? D.join(acc, rv, ctx.typeDB) : rv;
      }
      return { state, present: true, definite: true, value: acc || D.concrete(undefined, undefined, loc) };
    }
    const seen = new Set();
    const stack = [descVal.objId];
    let present = false;
    let definite = false;
    let acc = null;
    while (stack.length > 0) {
      const cid = stack.pop();
      if (!cid || seen.has(cid)) continue;
      seen.add(cid);
      const c = D.overlayGet(state.heap, cid);
      if (!c) continue;
      if (c.fields && hasOwn(c.fields, fieldName)) {
        present = true;
        if (!(c.maybeAbsentFields && c.maybeAbsentFields.has(fieldName))) definite = true;
        const fv = c.fields[fieldName];
        acc = acc ? D.join(acc, fv, ctx.typeDB) : fv;
        continue;
      }
      if (c.setters && hasOwn(c.setters, fieldName)) {
        present = true;
        definite = true;
        const uv = D.concrete(undefined, undefined, loc);
        acc = acc ? D.join(acc, uv, ctx.typeDB) : uv;
        continue;
      }
      const dyn = D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'any') || D.cellMeta(c, 'computedWrite');
      if (dyn) {
        present = true;
        acc = acc ? D.join(acc, dyn, ctx.typeDB) : dyn;
      }
      const pids = D.cellProtoIds(c);
      if (pids.length === 0 && !c.nullProto && cid !== 'builtin:Object.prototype') {
        if (D.overlayGet(state.heap, 'builtin:Object.prototype')) {
          stack.push('builtin:Object.prototype');
        }
      } else {
        for (let pi = pids.length - 1; pi >= 0; pi--) stack.push(pids[pi]);
      }
    }
    return { state, present, definite, value: acc };
  }

  function noteDefinedOpaqueProp(ctx, state, val, loc, tgt, ks) {
    noteOpaquePropWrite(ctx, state, val, loc, tgt, ks);
  }

  // Install a property descriptor onto `target` per ECMA-262 §10.1.6.3:
  // tracks `value`/`get`/`set`, `enumerable` (defaults `false` on new own
  // properties), `writable` (defaults `false` on new data properties), and
  // forwards through `Proxy.defineProperty` traps.
  // When `statusBox` is provided (`Reflect.defineProperty`), records boolean
  // success (`statusBox.ok`: `true` | `false` | `null`) instead of throwing
  // for non-extensible/frozen/non-configurable rejection.
  async function definePropertyOnTarget(ctx, state, instr, tgt, ks, descVal, loc, w, isSymbol, statusBox) {
    const reflectMode = !!statusBox;
    const noteOk = (b) => {
      if (!statusBox) return;
      if (statusBox.ok === undefined) statusBox.ok = b;
      else if (statusBox.ok !== b) statusBox.ok = null;
    };
    if (!tgt) { noteOk(null); return state; }
    // A function object's own properties live in its `fnCell`
    // (`Object.defineProperty(Ctor, 'create', …)` — static members).
    let isFnCellTarget = false;
    if ((tgt.kind === D.V.CLOSURE || tgt.boundCall) && tgt.fnCell) {
      isFnCellTarget = true;
      tgt = D.objectRef(tgt.fnCell, 'Object', loc);
    }
    if (tgt.kind === D.V.OPAQUE && tgt.domCell && !isSymbol && typeof ks === 'string') {
      const descInfo = await extractDescriptorDefinedValue(ctx, state, instr, descVal, loc);
      state = descInfo.state;
      if (descInfo.getterFn) noteAccessorClosures(ctx, descInfo.getterFn);
      if (descInfo.setterFn) noteAccessorClosures(ctx, descInfo.setterFn);
      if (descInfo.value && descInfo.value.kind !== D.V.BOTTOM) {
        state = await writePropCore(ctx, state, tgt, ks, descInfo.value, loc, w);
      }
      noteOk(null);
      return state;
    }
    if (tgt.kind === D.V.OPAQUE && tgt.typeName && tgt.typeName.startsWith('Global') && ctx.typeDB) {
      const descInfo = await extractDescriptorDefinedValue(ctx, state, instr, descVal, loc);
      state = descInfo.state;
      if (descInfo.getterFn) noteAccessorClosures(ctx, descInfo.getterFn);
      if (descInfo.setterFn) noteAccessorClosures(ctx, descInfo.setterFn);
      const tdG = ctx.typeDB.types ? ctx.typeDB.types[tgt.typeName] : null;
      if (tdG && typeof tdG.builtinName === 'string') {
        const gKey = 'dom:global:' + tdG.builtinName;
        if (!descInfo.exactDataDesc) {
          const prevG = D.overlayGet(state.heap, gKey) || Object.freeze({
            kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: 'Object', origin: loc,
          });
          state = replaceHeapCell(state, gKey, D.cellWithMeta(prevG, 'hasAccessor', D.concrete(true, 'boolean', loc)), true);
        } else if (isSymbol && descInfo.value && descInfo.value.kind !== D.V.BOTTOM) {
          state = await writePropCore(ctx, state, tgt, ks || 'any', descInfo.value, loc, w, 'symbol');
        } else if (!isSymbol && typeof ks === 'string' && ks !== 'prototype' &&
            descInfo.value && descInfo.value.kind !== D.V.BOTTOM) {
          state = await writePropCore(ctx, state, tgt, ks, descInfo.value, loc, w);
        }
      }
      noteOk(null);
      return state;
    }
    if (tgt.kind === D.V.OPAQUE) {
      const mayBeJsonTarget = !tgt.domCell &&
        (tgt.jsonDecoded || tgt.jsonOrProto || !tgt.typeName ||
         tgt.typeName === 'Object' || tgt.typeName === 'Array' || tgt.typeName === 'Function');
      if (mayBeJsonTarget) {
        const descInfo = await extractDescriptorDefinedValue(ctx, state, instr, descVal, loc);
        state = descInfo.state;
        if (descInfo.getterFn) noteAccessorClosures(ctx, descInfo.getterFn);
        if (descInfo.setterFn) noteAccessorClosures(ctx, descInfo.setterFn);
        const mayBeArrayTarget = !tgt.notArray && (!tgt.typeName || tgt.typeName === 'Array');
        const mayBeSparseArrTarget = !tgt.notArray && (!tgt.typeName || tgt.typeName === 'Object' || tgt.typeName === 'Array');
        if (!descInfo.exactEnumerable) ctx.opaque.nonEnumMutated = true;
        if (!(descInfo.exactDataDesc && !isSymbol && typeof ks === 'string')) {
          if (!ctx.opaque.metaMutated && ctx.profiler) {
            profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, tgt, ks, 'defineProperty');
          }
          ctx.opaque.metaMutated = true;
          ctx.opaque.toStringTagMutated = true;
          ctx.opaque.jsonOrProtoMutated = true;
          if (mayBeSparseArrTarget) ctx.opaque.arraySparseMutated = true;
        } else {
          const isArrIdx = /^(?:0|[1-9]\d*)$/.test(ks) && Number(ks) < 4294967295;
          if (mayBeArrayTarget && !isArrIdx) {
            if (!ctx.opaque.arrayNonIdxMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueArrayNonIdxMutated', loc, tgt, ks, 'defineProperty');
            }
            ctx.opaque.arrayNonIdxMutated = true;
          }
          if (mayBeSparseArrTarget && (ks === 'length' || isArrIdx)) {
            ctx.opaque.arraySparseMutated = true;
          }
          noteDefinedOpaqueProp(ctx, state, descInfo.value, loc, tgt, ks);
        }
      }
      noteOk(null);
      return state;
    }
    if (tgt.kind !== D.V.OBJECT || !tgt.objId) { noteOk(null); return state; }
    // A prototype object nothing has written to yet (`F.prototype`,
    // `C.prototype`) has no heap cell: defining a property creates it.
    const tc0 = D.overlayGet(state.heap, tgt.objId) || Object.freeze({
      kind: 'object',
      fields: Object.freeze(Object.create(null)),
      typeName: null,
      origin: loc,
    });
    if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
    if (tc0.kind === 'Proxy') {
      const chain = resolveProxyChain(state, tgt, 'defineProperty');
      if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
        noteOk(null);
        return markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      }
      if (chain.revoked) state = markMayThrow(state);
      const multi = w || (chain.traps.length + chain.targets.length > 1);
      for (const tr of chain.traps) {
        const keyArg = isSymbol
          ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: ks }))
          : D.concrete(ks, 'string', loc);
        const r = await invokeCalleeValue(
          ctx, state, instr, tr.trap, tr.handler,
          [tr.target, keyArg, descVal || D.concrete(undefined, undefined, loc)], loc
        );
        state = r.state;
        const trBool = D.truthiness(r.value);
        if (reflectMode) {
          noteOk(trBool);
        } else if (trBool === false) {
          state = multi ? markMayThrow(state) : markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        } else if (trBool === null) {
          state = markMayThrow(state);
        }
      }
      for (const nextTgt of chain.targets) {
        state = await definePropertyOnTarget(ctx, state, instr, nextTgt, ks, descVal, loc, multi, isSymbol, statusBox);
      }
      return state;
    }
    const valMap = isSymbol ? 'symbols' : 'fields';
    const getMap = isSymbol ? 'symbolGetters' : 'getters';
    const setMap = isSymbol ? 'symbolSetters' : 'setters';
    const prevVals = tc0[valMap];
    const existingOwn = !!(
      (prevVals && hasOwn(prevVals, ks)) ||
      (tc0[getMap] && hasOwn(tc0[getMap], ks)) ||
      (tc0[setMap] && hasOwn(tc0[setMap], ks))
    );
    const descNonObj = classifyNonObjectThrow(descVal);
    if (descNonObj === 'definite') {
      noteOk(null);
      return markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
    }
    if (descNonObj === 'may') {
      state = markMayThrow(state);
    }
    if (tc0.nonExtensible && !existingOwn) {
      if (reflectMode) { noteOk(false); return state; }
      return w ? markMayThrow(state) : markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
    }
    if (tc0.frozen && !existingOwn) {
      if (reflectMode) { noteOk(false); return state; }
      return w ? markMayThrow(state) : markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
    }
    let hasValue = false;
    let propVal = null;
    let getterFn = null;
    let setterFn = null;
    let hasEnum = false;
    let enumTruth = null;
    let hasWritable = false;
    let writableTruth = null;
    let hasConfig = false;
    let configTruth = null;
    if (descVal && descVal.kind === D.V.OBJECT && descVal.objId) {
      const dc = D.overlayGet(state.heap, descVal.objId);
      if (dc && dc.kind === 'Proxy') {
        const readDescProp = async (fieldName) => {
          const getChain = resolveProxyChain(state, descVal, 'get');
          if (getChain.revoked && getChain.traps.length === 0 && getChain.targets.length === 0) {
            state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
            return { present: false, value: null, revoked: true };
          }
          if (getChain.revoked) state = markMayThrow(state);
          let present = false;
          let acc = null;
          for (let ti = 0; ti < getChain.traps.length; ti++) {
            const tr = getChain.traps[ti];
            const r = await invokeCalleeValue(
              ctx, state, instr, tr.trap, tr.handler,
              [tr.target, D.concrete(fieldName, 'string', loc), descVal], loc
            );
            state = r.state;
            if (r.value && r.value.kind !== D.V.BOTTOM &&
                !(r.value.kind === D.V.CONCRETE && r.value.value === undefined)) {
              present = true;
              acc = acc ? D.join(acc, r.value, ctx.typeDB) : r.value;
            }
          }
          for (let ti = 0; ti < getChain.targets.length; ti++) {
            const pt = getChain.targets[ti];
            if (pt && pt.kind === D.V.OBJECT && pt.objId) {
              const pr = await readDescriptorProp(ctx, state, instr, pt, fieldName, loc);
              state = pr.state;
              if (pr.present) {
                present = true;
                acc = acc ? D.join(acc, pr.value, ctx.typeDB) : pr.value;
              }
            }
          }
          return { present, value: acc, revoked: false };
        };
        const vR = await readDescProp('value');
        if (vR.revoked) { noteOk(null); return state; }
        if (vR.present) { hasValue = true; propVal = vR.value; }
        const gR = await readDescProp('get');
        if (gR.revoked) { noteOk(null); return state; }
        if (gR.present) getterFn = gR.value;
        const sR = await readDescProp('set');
        if (sR.revoked) { noteOk(null); return state; }
        if (sR.present) setterFn = sR.value;
        const eR = await readDescProp('enumerable');
        if (eR.revoked) { noteOk(null); return state; }
        if (eR.present) { hasEnum = true; enumTruth = D.truthiness(eR.value); }
        const wR = await readDescProp('writable');
        if (wR.revoked) { noteOk(null); return state; }
        if (wR.present) { hasWritable = true; writableTruth = D.truthiness(wR.value); }
        const cR = await readDescProp('configurable');
        if (cR.revoked) { noteOk(null); return state; }
        if (cR.present) { hasConfig = true; configTruth = D.truthiness(cR.value); }
      } else if (dc) {
        const vR = await readDescriptorProp(ctx, state, instr, descVal, 'value', loc);
        state = vR.state;
        if (vR.present) { hasValue = true; propVal = vR.value; }
        const gR = await readDescriptorProp(ctx, state, instr, descVal, 'get', loc);
        state = gR.state;
        if (gR.present && !(gR.value && gR.value.kind === D.V.CONCRETE && gR.value.value === undefined)) getterFn = gR.value;
        const sR = await readDescriptorProp(ctx, state, instr, descVal, 'set', loc);
        state = sR.state;
        if (sR.present && !(sR.value && sR.value.kind === D.V.CONCRETE && sR.value.value === undefined)) setterFn = sR.value;
        const eR = await readDescriptorProp(ctx, state, instr, descVal, 'enumerable', loc);
        state = eR.state;
        if (eR.present) { hasEnum = true; enumTruth = D.truthiness(eR.value); }
        const wR = await readDescriptorProp(ctx, state, instr, descVal, 'writable', loc);
        state = wR.state;
        if (wR.present) { hasWritable = true; writableTruth = D.truthiness(wR.value); }
        const cR = await readDescriptorProp(ctx, state, instr, descVal, 'configurable', loc);
        state = cR.state;
        if (cR.present) { hasConfig = true; configTruth = D.truthiness(cR.value); }
        // ECMA-262 §6.2.5.5 Step 9 (ToPropertyDescriptor): a descriptor with
        // both a data attribute (`value`/`writable`) and an accessor attribute
        // (`get`/`set`) ALWAYS throws `TypeError` — it can never define an
        // accessor on the non-throwing continuation. When `get`/`set` is only
        // maybe-present (e.g. inherited from `Object.prototype` computedWrite),
        // the conflict path throws and the succeeding path installs the data
        // property without phantom accessors.
        if (vR.definite || wR.definite) {
          if (gR.definite || sR.definite) {
            noteOk(null);
            return w ? markMayThrow(state) : markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          }
          if (gR.present || sR.present) {
            state = markMayThrow(state);
            getterFn = null;
            setterFn = null;
          }
        }
      }
    }
    const isAccessor = !!(getterFn || setterFn);
    if (tc0.frozen) {
      if (reflectMode) {
        const definitelyBad = (hasConfig && configTruth === true) || (hasWritable && writableTruth === true);
        noteOk(definitelyBad ? false : null);
        return state;
      }
      return markMayThrow(state);
    }
    if (!isSymbol && existingOwn && (tc0.sealed || (tc0.nonConfig && tc0.nonConfig.has(ks)))) {
      const wasNonWritable = !!(tc0.nonWritable && tc0.nonWritable.has(ks));
      if ((hasConfig && configTruth === true) ||
          (wasNonWritable && ((hasWritable && writableTruth === true) || hasValue || isAccessor))) {
        if (reflectMode) {
          const definitelyBad = (hasConfig && configTruth === true) || (wasNonWritable && hasWritable && writableTruth === true);
          noteOk(definitelyBad ? false : null);
          return state;
        }
        return markMayThrow(state);
      }
    }
    const mapPatch = Object.create(null);
    const descResolved = !!(descVal && descVal.kind === D.V.OBJECT && descVal.objId &&
      D.overlayGet(state.heap, descVal.objId));
    const prevVal = prevVals && hasOwn(prevVals, ks) ? prevVals[ks] : undefined;
    if (!descResolved && descVal && descVal.kind !== D.V.CONCRETE && descVal.kind !== D.V.BOTTOM) {
      // A descriptor the analysis cannot see into may define anything:
      // the property becomes an unknown value carrying whatever taint
      // the descriptor can reach, and the gap is recorded.
      const reached = collectReachableHeapTaint(state, [descVal]);
      const a = ctx.assumptions.raise(
        REASONS.UNIMPLEMENTED,
        'property `' + ks + '` defined from a descriptor object the analysis cannot resolve — ' +
          'its value / accessors are unknown',
        loc,
        { affects: ks, chain: reached.chainIds.length > 0 ? reached.chainIds : undefined }
      );
      const unk = D.opaque(reached.chainIds.concat([a.id]), null, loc, reached.labels);
      if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
        recordProtoPollutionWrite(ctx, tgt.objId, tgt, ks, null, unk, loc);
      }
      mapPatch[valMap] = { [ks]: prevVal !== undefined ? D.join(prevVal, unk) : unk };
      noteOk(null);
    } else if (isAccessor) {
      if (!w) mapPatch[valMap] = { [ks]: undefined };
      if (getterFn) {
        noteAccessorClosures(ctx, getterFn);
        mapPatch[getMap] = { [ks]: getterFn };
      }
      if (setterFn) {
        noteAccessorClosures(ctx, setterFn);
        mapPatch[setMap] = { [ks]: setterFn };
      }
    } else if (hasValue) {
      if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
        recordProtoPollutionWrite(ctx, tgt.objId, tgt, ks, null, propVal, loc);
      }
      mapPatch[valMap] = { [ks]: (w && prevVal !== undefined) ? D.join(prevVal, propVal) : propVal };
      if (!w) {
        mapPatch[getMap] = { [ks]: undefined };
        mapPatch[setMap] = { [ks]: undefined };
      }
    } else if (!existingOwn) {
      // ECMA-262 §10.1.6.3: redefining attributes (`{ writable: false }`) on a
      // function's intrinsic own `prototype` / `name` / `length` without a
      // `value` descriptor (e.g. Babel `_createClass`'s
      // `Object.defineProperty(Ctor, "prototype", { writable: false })`)
      // preserves the existing intrinsic value rather than overwriting with undefined.
      if (isFnCellTarget && !isSymbol && ks === 'prototype') {
        mapPatch[valMap] = { [ks]: D.objectRef(tgt.objId + ':proto', 'Object', loc) };
      } else if (!(isFnCellTarget && !isSymbol && (ks === 'name' || ks === 'length'))) {
        mapPatch[valMap] = { [ks]: D.concrete(undefined, undefined, loc) };
      }
    }
    let nextCell = D.cellPatchMaps(tc0, mapPatch);
    if (!isSymbol) {
      let nextNonEnum = tc0.nonEnum ? new Set(tc0.nonEnum) : null;
      const finalEnum = hasEnum ? enumTruth : (existingOwn ? null : false);
      if (finalEnum === false) {
        if (!nextNonEnum) nextNonEnum = new Set();
        nextNonEnum.add(ks);
      } else if (finalEnum === true && nextNonEnum) {
        nextNonEnum.delete(ks);
      }
      let nextNonWritable = tc0.nonWritable ? new Set(tc0.nonWritable) : null;
      if (!isAccessor) {
        const finalWritable = hasWritable ? writableTruth : (existingOwn ? null : false);
        if (finalWritable === false) {
          if (!nextNonWritable) nextNonWritable = new Set();
          nextNonWritable.add(ks);
        } else if (finalWritable === true && nextNonWritable) {
          nextNonWritable.delete(ks);
        }
      }
      let nextNonConfig = tc0.nonConfig ? new Set(tc0.nonConfig) : null;
      const finalConfig = hasConfig ? configTruth : (existingOwn ? null : false);
      if (finalConfig === false) {
        if (!nextNonConfig) nextNonConfig = new Set();
        nextNonConfig.add(ks);
      } else if (finalConfig === true && nextNonConfig) {
        nextNonConfig.delete(ks);
      }
      // ECMA-262 §10.4.2.1: Array exotic [[DefineOwnProperty]] keeps `.length`
      // coherent on integer index writes, truncates elements >= new length, and
      // invalidates cached string-split metadata.
      if (tc0.kind === 'Array' || tgt.typeName === 'Array') {
        if (D.cellMeta(nextCell, 'splitSource') || D.cellMeta(nextCell, 'splitSep')) {
          nextCell = D.cellDeleteMeta(nextCell, 'splitSource', 'splitSep');
        }
        if (ks === 'length' && hasValue && !isAccessor) {
          const nv = unwrapPromiseValue(propVal);
          let exactN = null;
          if (nv && nv.kind === D.V.CONCRETE &&
              (typeof nv.value === 'number' || typeof nv.value === 'string')) {
            const num = Number(nv.value);
            if (Number.isInteger(num) && num >= 0 && num <= 0xffffffff) {
              exactN = num;
            }
          }
          const oldLenV = tc0.fields && tc0.fields.length;
          const oldExactLen = (oldLenV && oldLenV.kind === D.V.CONCRETE && typeof oldLenV.value === 'number' &&
            Number.isInteger(oldLenV.value) && oldLenV.value >= 0) ? oldLenV.value : null;
          if (exactN === null || oldExactLen === null || exactN < oldExactLen) {
            nextCell = D.cellWithMeta(nextCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
            noteArrayLengthShrunk(ctx);
          }
          if (exactN === null || oldExactLen === null || exactN > oldExactLen) {
            nextCell = D.cellWithMeta(nextCell, 'hasHoles', D.concrete(true, 'boolean', loc));
          }
          if (nextCell.fields) {
            let nf = null;
            let ng = null;
            let ns = null;
            if (exactN !== null && nv && typeof nv.value !== 'number') {
              nf = Object.assign(Object.create(null), nextCell.fields);
              const normLen = D.concrete(exactN, 'number', loc, nv.labels);
              nf.length = (w && prevVal !== undefined) ? D.join(prevVal, normLen) : normLen;
            }
            for (const k in nextCell.fields) {
              const n = Number(k);
              if (!Number.isInteger(n) || n < 0 || String(n) !== k) continue;
              if (exactN !== null && n < exactN) continue;
              if (nextNonConfig && nextNonConfig.has(k)) continue;
              if (!nf) nf = Object.assign(Object.create(null), nextCell.fields);
              if (exactN !== null && !w) {
                delete nf[k];
                if (nextNonEnum) nextNonEnum.delete(k);
                if (nextNonWritable) nextNonWritable.delete(k);
              } else {
                nf[k] = D.join(nextCell.fields[k], D.concrete(undefined, undefined, loc));
              }
            }
            if (exactN !== null && !w && nextCell.getters) {
              for (const k in nextCell.getters) {
                const n = Number(k);
                if (!Number.isInteger(n) || n < 0 || String(n) !== k || n < exactN) continue;
                if (nextNonConfig && nextNonConfig.has(k)) continue;
                if (!ng) ng = Object.assign(Object.create(null), nextCell.getters);
                delete ng[k];
              }
            }
            if (exactN !== null && !w && nextCell.setters) {
              for (const k in nextCell.setters) {
                const n = Number(k);
                if (!Number.isInteger(n) || n < 0 || String(n) !== k || n < exactN) continue;
                if (nextNonConfig && nextNonConfig.has(k)) continue;
                if (!ns) ns = Object.assign(Object.create(null), nextCell.setters);
                delete ns[k];
              }
            }
            if (nf || ng || ns) {
              const truncPatch = Object.create(null);
              if (nf) truncPatch.fields = Object.freeze(nf);
              if (ng) truncPatch.getters = Object.freeze(ng);
              if (ns) truncPatch.setters = Object.freeze(ns);
              nextCell = Object.freeze(Object.assign({}, nextCell, truncPatch));
            }
          }
        } else {
          const idx = Number(ks);
          if (Number.isInteger(idx) && idx >= 0 && idx < 0xffffffff && String(idx) === ks) {
            const oldLen = tc0.fields && tc0.fields.length;
            const denseAtIdx = idx === 0 || !!(oldLen && (
              (oldLen.kind === D.V.CONCRETE && typeof oldLen.value === 'number' && idx <= oldLen.value) ||
              (oldLen.kind === D.V.INTERVAL && typeof oldLen.lo === 'number' && idx <= oldLen.lo)
            ));
            if (!denseAtIdx) {
              nextCell = D.cellWithMeta(nextCell, 'hasHoles', D.concrete(true, 'boolean', loc));
            }
            if (oldLen && oldLen.kind === D.V.CONCRETE && typeof oldLen.value === 'number' &&
                idx + 1 > oldLen.value) {
              if (tc0.nonWritable && tc0.nonWritable.has('length')) {
                if (reflectMode) { noteOk(false); return state; }
                return w ? markMayThrow(state) : markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
              }
              const nextLen = D.concrete(idx + 1, 'number', loc);
              const nf = Object.assign(Object.create(null), nextCell.fields);
              nf.length = w ? D.join(oldLen, nextLen) : nextLen;
              nextCell = Object.freeze(Object.assign({}, nextCell, { fields: Object.freeze(nf) }));
            }
          }
        }
      }
      const nextObj = Object.assign({}, nextCell);
      if (nextNonEnum && nextNonEnum.size > 0) nextObj.nonEnum = D.freezeSet(nextNonEnum);
      else delete nextObj.nonEnum;
      if (nextNonWritable && nextNonWritable.size > 0) nextObj.nonWritable = D.freezeSet(nextNonWritable);
      else delete nextObj.nonWritable;
      if (nextNonConfig && nextNonConfig.size > 0) nextObj.nonConfig = D.freezeSet(nextNonConfig);
      else delete nextObj.nonConfig;
      nextCell = Object.freeze(nextObj);
    } else {
      let nextNonEnumSymbols = tc0.nonEnumSymbols ? new Set(tc0.nonEnumSymbols) : null;
      const finalEnum = hasEnum ? enumTruth : (existingOwn ? null : false);
      if (finalEnum === false) {
        if (!nextNonEnumSymbols) nextNonEnumSymbols = new Set();
        nextNonEnumSymbols.add(ks);
      } else if (finalEnum === true && nextNonEnumSymbols) {
        nextNonEnumSymbols.delete(ks);
      }
      const nextObj = Object.assign({}, nextCell);
      if (nextNonEnumSymbols && nextNonEnumSymbols.size > 0) nextObj.nonEnumSymbols = D.freezeSet(nextNonEnumSymbols);
      else delete nextObj.nonEnumSymbols;
      nextCell = Object.freeze(nextObj);
    }
    noteOk(descResolved ? true : null);
    return replaceHeapCell(state, tgt.objId, nextCell, w);
  }

  async function extractDescriptorDefinedValue(ctx, state, instr, descVal, loc) {
    if (!descVal || descVal.kind === D.V.BOTTOM) {
      return { state, value: D.concrete(undefined, undefined, loc), getterFn: null, setterFn: null, exactDataDesc: false, exactWritableDataDesc: false, exactEnumerable: false };
    }
    let outVal = null;
    let getterFn = null;
    let setterFn = null;
    let sawResolved = false;
    let exactDataDesc = true;
    let exactWritableDataDesc = true;
    let exactEnumerable = true;
    const descVars = D.disjunctVariants(descVal);
    if (descVars.length === 0) {
      exactDataDesc = false;
      exactWritableDataDesc = false;
      exactEnumerable = false;
    }
    for (const dv of descVars) {
      if (!dv || dv.kind === D.V.BOTTOM) continue;
      if (dv.kind === D.V.OBJECT && dv.objId) {
        const dc = D.overlayGet(state.heap, dv.objId);
        if (dc && dc.kind === 'Proxy') {
          exactDataDesc = false;
          exactWritableDataDesc = false;
          exactEnumerable = false;
          const chain = resolveProxyChain(state, dv, 'get');
          if (chain.revoked) state = markMayThrow(state);
          for (const tr of chain.traps) {
            const rv = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, D.concrete('value', 'string', loc), tr.proxy], loc);
            state = rv.state;
            if (rv.value && rv.value.kind !== D.V.BOTTOM) {
              outVal = outVal ? D.join(outVal, rv.value, ctx.typeDB) : rv.value;
            }
          }
          sawResolved = true;
          continue;
        }
        if (dc && dc.fields) {
          sawResolved = true;
          const hasDefValue = hasOwn(dc.fields, 'value') &&
            !(dc.maybeAbsentFields && dc.maybeAbsentFields.has('value'));
          if (hasOwn(dc.fields, 'value')) {
            outVal = outVal ? D.join(outVal, dc.fields.value, ctx.typeDB) : dc.fields.value;
          }
          const hasDefWritableTrue = hasOwn(dc.fields, 'writable') &&
            !(dc.maybeAbsentFields && dc.maybeAbsentFields.has('writable')) &&
            D.truthiness(dc.fields.writable) === true;
          if (!hasDefWritableTrue) exactWritableDataDesc = false;
          const hasDefEnumTrue = hasOwn(dc.fields, 'enumerable') &&
            !(dc.maybeAbsentFields && dc.maybeAbsentFields.has('enumerable')) &&
            D.truthiness(dc.fields.enumerable) === true;
          if (!hasDefEnumTrue) exactEnumerable = false;
          if (hasOwn(dc.fields, 'get')) {
            const g = unwrapPromiseValue(dc.fields.get);
            if (g && !(g.kind === D.V.CONCRETE && g.value === undefined)) {
              getterFn = getterFn ? D.join(getterFn, g, ctx.typeDB) : g;
              exactDataDesc = false;
              exactWritableDataDesc = false;
            }
          }
          if (hasOwn(dc.fields, 'set')) {
            const s = unwrapPromiseValue(dc.fields.set);
            if (s && !(s.kind === D.V.CONCRETE && s.value === undefined)) {
              setterFn = setterFn ? D.join(setterFn, s, ctx.typeDB) : s;
              exactDataDesc = false;
              exactWritableDataDesc = false;
            }
          }
          const anyOrCw = D.cellMeta(dc, 'any') || D.cellMeta(dc, 'computedWrite') || D.cellMeta(dc, 'opaqueSource');
          if (anyOrCw) {
            outVal = outVal ? D.join(outVal, anyOrCw, ctx.typeDB) : anyOrCw;
            exactDataDesc = false;
            exactWritableDataDesc = false;
            exactEnumerable = false;
          }
          if (!hasDefValue || dc.protoUnknown || dc.proto || dc.protos || dc.getters || dc.setters) {
            exactDataDesc = false;
            exactWritableDataDesc = false;
            if (dc.protoUnknown || dc.proto || dc.protos || dc.getters || dc.setters) exactEnumerable = false;
          }
          continue;
        }
      }
      exactDataDesc = false;
      exactWritableDataDesc = false;
      exactEnumerable = false;
      const reached = collectReachableHeapTaint(state, [dv]);
      const unk = D.opaque(reached.chainIds, null, loc, reached.labels);
      outVal = outVal ? D.join(outVal, unk, ctx.typeDB) : unk;
    }
    if (!outVal && !sawResolved) {
      exactDataDesc = false;
      exactWritableDataDesc = false;
      exactEnumerable = false;
      const reached = collectReachableHeapTaint(state, [descVal]);
      outVal = D.opaque(reached.chainIds, null, loc, reached.labels);
    }
    const isExactData = exactDataDesc && sawResolved && !getterFn && !setterFn;
    return {
      state,
      value: outVal || D.concrete(undefined, undefined, loc),
      getterFn,
      setterFn,
      exactDataDesc: isExactData,
      exactWritableDataDesc: isExactData && exactWritableDataDesc,
      exactEnumerable: sawResolved && exactEnumerable,
    };
  }

  async function defineDynamicPropOnTargets(ctx, state, instr, targetVariants, keyVal, descVal, loc) {
    const descInfo = await extractDescriptorDefinedValue(ctx, state, instr, descVal, loc);
    state = descInfo.state;
    if (descInfo.getterFn) noteAccessorClosures(ctx, descInfo.getterFn);
    if (descInfo.setterFn) noteAccessorClosures(ctx, descInfo.setterFn);
    let defVal = descInfo.value;
    if (descInfo.getterFn) {
      const reached = collectReachableHeapTaint(state, [descInfo.getterFn]);
      const gUnk = D.opaque(reached.chainIds, null, loc, reached.labels);
      defVal = defVal ? D.join(defVal, gUnk, ctx.typeDB) : gUnk;
    }
    const keyIsNumeric = !!(keyVal && (keyVal.kind === D.V.INTERVAL ||
      (keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Number')));
    const isSingleDomTarget = targetVariants.length === 1;
    for (let ti = 0; ti < targetVariants.length; ti++) {
      let tgt = targetVariants[ti];
      if (!tgt) continue;
      if ((tgt.kind === D.V.CLOSURE || tgt.boundCall) && tgt.fnCell) {
        tgt = D.objectRef(tgt.fnCell, 'Object', loc);
      }
      if (tgt.kind === D.V.OPAQUE) {
        const mayBeJsonTarget = !tgt.domCell &&
          (tgt.jsonDecoded || !tgt.typeName || tgt.typeName === 'Object' || tgt.typeName === 'Array');
        if (mayBeJsonTarget) {
          const protoHasToPrim = (pid) => {
            const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
            return !!(pc && ((pc.symbols && hasOwn(pc.symbols, 'toPrimitive')) || D.cellMeta(pc, 'anySymbol')));
          };
          const stdProtosNoToPrim = !protoHasToPrim('builtin:Object.prototype') &&
            !protoHasToPrim('builtin:Array.prototype') &&
            !protoHasToPrim('builtin:Function.prototype');
          const keyNonSymbol = !!(keyVal && keyVal.kind !== D.V.BOTTOM &&
            D.disjunctVariants(keyVal).every(kv => {
              if (!kv || kv.kind === D.V.BOTTOM) return true;
              if (kv.kind === D.V.CONCRETE) return typeof kv.value !== 'symbol';
              if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => typeof x !== 'symbol');
              if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
              if (kv.kind === D.V.OPAQUE) {
                if (kv.typeName === 'Symbol') return false;
                if (kv.jsonDecoded || kv.jsonOrProto) return stdProtosNoToPrim;
                return kv.typeName === 'String' || kv.typeName === 'Number' ||
                  kv.typeName === 'Boolean' || kv.typeName === 'BigInt' ||
                  (stdProtosNoToPrim && (kv.typeName === 'Function' ||
                    (typeof kv.typeName === 'string' && kv.typeName.startsWith('Global'))));
              }
              if (kv.kind === D.V.OBJECT && kv.objId && stdProtosNoToPrim) {
                if (kv.objId === 'builtin:Object.prototype' || kv.objId === 'builtin:Array.prototype' ||
                    kv.objId === 'builtin:Function.prototype') return true;
                const kc = state && state.heap ? D.overlayGet(state.heap, kv.objId) : null;
                if (kc && (kc.kind === 'Object' || kc.kind === 'object' || kc.kind === 'Array') &&
                    !kc.protoUnknown && !D.cellMeta(kc, 'anySymbol') &&
                    !(kc.symbols && hasOwn(kc.symbols, 'toPrimitive')) &&
                    D.cellProtoIds(kc).every(p => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype')) {
                  return true;
                }
              }
              return false;
            }));
          if (!descInfo.exactEnumerable) ctx.opaque.nonEnumMutated = true;
          if (!(descInfo.exactDataDesc && keyNonSymbol)) {
            ctx.opaque.metaMutated = true;
            ctx.opaque.toStringTagMutated = true;
            ctx.opaque.jsonOrProtoMutated = true;
          } else {
            noteDefinedOpaqueProp(ctx, state, defVal, loc, tgt, keyVal);
          }
        }
        if (!keyIsNumeric && tgt.typeName && maybeEmitDynamicDomWriteSink) {
          maybeEmitDynamicDomWriteSink(ctx, tgt, defVal, loc, 'Object.defineProperty(<dynamic>)');
        }
        state = recordDynamicOpaqueWrite(ctx, state, tgt, keyVal, defVal, loc, isSingleDomTarget, true);
        if (!descInfo.exactDataDesc && tgt.typeName && tgt.typeName.startsWith('Global') && ctx.typeDB) {
          const tdG = ctx.typeDB.types ? ctx.typeDB.types[tgt.typeName] : null;
          if (tdG && typeof tdG.builtinName === 'string') {
            const gKey = 'dom:global:' + tdG.builtinName;
            const prevG = D.overlayGet(state.heap, gKey) || Object.freeze({
              kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: 'Object', origin: loc,
            });
            state = replaceHeapCell(state, gKey, D.cellWithMeta(prevG, 'hasAccessor', D.concrete(true, 'boolean', loc)), true);
          }
        }
      } else if (tgt.kind === D.V.OBJECT && tgt.objId) {
        const isBuiltinOrProto = typeof tgt.objId === 'string' &&
          (tgt.objId.startsWith('builtin:') || tgt.objId.endsWith(':proto'));
        let tc = D.overlayGet(state.heap, tgt.objId);
        if (!tc) {
          if (!isBuiltinOrProto) continue;
          tc = Object.freeze({
            kind: 'object',
            fields: Object.freeze(Object.create(null)),
            typeName: null,
            origin: loc,
          });
        }
        if (tc.frozen) {
          state = markMayThrow(state);
          continue;
        }
        if (tc.kind === 'Proxy') {
          const chain = resolveProxyChain(state, tgt, 'defineProperty');
          if (chain.revoked) state = markMayThrow(state);
          for (const tr of chain.traps) {
            const r = await invokeCalleeValue(
              ctx, state, instr, tr.trap, tr.handler,
              [tr.target, keyVal || D.opaque([], 'String', loc), descVal || D.concrete(undefined, undefined, loc)], loc
            );
            state = r.state;
          }
          if (chain.targets.length > 0) {
            state = await defineDynamicPropOnTargets(ctx, state, instr, chain.targets, keyVal, descVal, loc);
          }
          continue;
        }
        if (tc.nonExtensible) {
          state = markMayThrow(state);
          // ECMA-262 §10.1.6.3: non-extensible object rejects adding new properties,
          // though re-defining an existing configurable property can still succeed.
          const hasExisting = !!(tc.fields && Object.keys(tc.fields).length > 0);
          if (!hasExisting) continue;
        }
        if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
          ctx.tamper.builtinProtoTouched = true;
          recordProtoPollutionWrite(ctx, tgt.objId, tgt, null, keyVal, defVal, loc);
        }
        const prevCw = D.cellMeta(tc, 'computedWrite');
        const nextCw = prevCw ? D.join(prevCw, defVal, ctx.typeDB) : defVal;
        const keyMetaVal = D.coercePropertyKeyForMeta(keyVal, loc, ctx ? ctx.typeDB : null);
        const prevCwKey = D.cellMeta(tc, 'computedWriteKey');
        const nextCwKey = prevCw
          ? (prevCwKey ? D.join(prevCwKey, keyMetaVal, ctx ? ctx.typeDB : null) : D.opaque([], 'String', loc))
          : keyMetaVal;
        const metaPatch = { computedWrite: nextCw, computedWriteKey: nextCwKey };
        if (!(keyVal && keyVal.sanitizedFor && keyVal.sanitizedFor.has('!__proto__'))) {
          metaPatch.definedOwnProto = D.concrete(true, 'boolean', loc);
        }
        if (!descInfo.exactDataDesc) {
          metaPatch.hasAccessor = D.concrete(true, 'boolean', loc);
        }
        if (!descInfo.exactWritableDataDesc) {
          metaPatch.hasNonWritable = D.concrete(true, 'boolean', loc);
        }
        if (!descInfo.exactEnumerable) {
          metaPatch.hasNonEnumWrite = D.concrete(true, 'boolean', loc);
        }
        const keyIsSymbolOnly = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
        if (!keyIsSymbolOnly && descInfo.getterFn) {
          const prevDg = D.cellMeta(tc, 'dynamicGetter');
          metaPatch.dynamicGetter = prevDg ? D.join(prevDg, descInfo.getterFn, ctx.typeDB) : descInfo.getterFn;
        }
        if (!keyIsSymbolOnly && descInfo.setterFn) {
          const prevDs = D.cellMeta(tc, 'dynamicSetter');
          metaPatch.dynamicSetter = prevDs ? D.join(prevDs, descInfo.setterFn, ctx.typeDB) : descInfo.setterFn;
        }
        const updated = D.cellPatchMaps(tc, {
          meta: metaPatch,
        });
        state = replaceHeapCell(state, tgt.objId, updated, true);
      }
    }
    // ECMA-262 §10.1.6.3: when Object.defineProperty defines an exact data
    // descriptor `{ value: v }` on an ordinary object, subsequent reads of
    // `obj[key]` on normal completion yield `v` (even when `key === "__proto__"`).
    if (descInfo.exactDataDesc && resolveDynRef && instr &&
        Array.isArray(instr.args) && instr.args.length >= 2 &&
        !(instr.spreadIndices && instr.spreadIndices.length > 0)) {
      const oRef = resolveDynRef(ctx, state, instr.args[0]);
      const kRef = resolveDynRef(ctx, state, instr.args[1]);
      if (oRef && kRef) {
        const tgtVal = targetVariants.length === 1 ? targetVariants[0] : D.disjunct(targetVariants, loc);
        const meta = D.dynIdxKeyAndMeta(ctx, state, tgtVal, keyVal, oRef, kRef, true, defVal, null, true);
        if (meta) {
          state = D.setDynIdx(state, meta.dynKey, {
            val: meta.storeVal || defVal,
            objIds: meta.objIds,
            coveredObjIds: meta.coveredObjIds,
            partial: meta.partial,
            regs: meta.regs,
            cells: meta.cells,
          });
        }
      }
    }
    return state;
  }

  function buildDescriptorObj(ctx, state, instr, cell, ks, tag, loc, isSymbol) {
    if (!cell) return { state, value: D.concrete(undefined, undefined, loc) };
    const valMap = isSymbol ? 'symbols' : 'fields';
    const getMap = isSymbol ? 'symbolGetters' : 'getters';
    const setMap = isSymbol ? 'symbolSetters' : 'setters';
    const hasGet = !!(cell[getMap] && hasOwn(cell[getMap], ks));
    const hasSet = !!(cell[setMap] && hasOwn(cell[setMap], ks));
    const hasVal = !!(cell[valMap] && hasOwn(cell[valMap], ks));
    if (!hasVal && !hasGet && !hasSet) {
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    const isEnum = isSymbol
      ? !(cell.nonEnumSymbols && cell.nonEnumSymbols.has(ks))
      : (!(cell.nonEnum && cell.nonEnum.has(ks)) && !(cell.kind === 'Array' && ks === 'length'));
    const isConfig = !cell.frozen && !cell.sealed &&
      !(isSymbol ? false : (cell.nonConfig && cell.nonConfig.has(ks))) &&
      !(cell.kind === 'Array' && ks === 'length');
    const dId = siteObjId(ctx, state, instr, tag);
    const df = Object.create(null);
    if (hasGet || hasSet) {
      df.get = hasGet ? cell[getMap][ks] : D.concrete(undefined, undefined, loc);
      df.set = hasSet ? cell[setMap][ks] : D.concrete(undefined, undefined, loc);
    } else {
      const isWrit = isSymbol
        ? !cell.frozen
        : (!cell.frozen && !(cell.nonWritable && cell.nonWritable.has(ks)));
      df.value = cell[valMap][ks];
      df.writable = D.withFormula(D.concrete(isWrit, 'boolean', loc), SMT.mkConst(isWrit));
    }
    df.enumerable = D.withFormula(D.concrete(isEnum, 'boolean', loc), SMT.mkConst(isEnum));
    df.configurable = D.withFormula(D.concrete(isConfig, 'boolean', loc), SMT.mkConst(isConfig));
    const dCell = Object.freeze({
      kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
    });
    state = replaceHeapCell(state, dId, dCell, false);
    let ref = D.objectRef(dId, 'Object', loc);
    if (!isSymbol && cell.maybeAbsentFields && cell.maybeAbsentFields.has(ks)) {
      ref = D.disjunct([ref, D.concrete(undefined, undefined, loc)], loc);
    }
    return { state, value: ref };
  }

  async function handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    const tvBuiltin = TDB.builtinNameOf(ctx.typeDB, tv);
    // --- 4. Object static methods ---
    if (tvBuiltin === 'Object') {
      switch (m) {
        case 'assign': {
          const target = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishTgt = classifyNullishThrow(target);
          if (nullishTgt === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (nullishTgt === 'may') state = markMayThrow(state);
          const targetVariants = D.disjunctVariants(target).filter(v => !isDefNullish(v));
          const targetWeak = targetVariants.length > 1;
          for (let si = 1; si < effectiveArgs.length; si++) {
            const src = unwrapPromiseValue(effectiveArgs[si]);
            if (!src || src.kind === D.V.BOTTOM) continue;
            const srcVariants = D.disjunctVariants(src);
            const srcWeak = targetWeak || srcVariants.length > 1;
            for (const sv of srcVariants) {
              if (!sv || sv.kind === D.V.BOTTOM || isDefNullish(sv)) continue;
              if (sv.kind === D.V.CONCRETE && typeof sv.value === 'string' && sv.value.length <= 256) {
                const s = sv.value;
                for (let ci = 0; ci < s.length; ci++) {
                  let chVal = D.withFormula(D.concrete(s[ci], 'string', loc, sv.labels), SMT.mkConst(s[ci]));
                  if (sv.assumptionIds && sv.assumptionIds.length > 0) chVal = D.withAssumptionIds(chVal, sv.assumptionIds);
                  for (const tgt of targetVariants) {
                    state = await writePropCore(ctx, state, tgt, String(ci), chVal, loc, srcWeak);
                  }
                }
                continue;
              }
              const srcObjVal = ((sv.kind === D.V.CLOSURE || sv.boundCall) && sv.fnCell)
                ? D.objectRef(sv.fnCell, 'Object', loc)
                : sv;
              if (srcObjVal && srcObjVal.kind === D.V.OBJECT && srcObjVal.objId) {
                const sc = D.overlayGet(state.heap, srcObjVal.objId);
                if (sc && (sc.fields || sc.getters || sc.symbols || sc.symbolGetters || sc.kind === 'Proxy')) {
                  // [[Get]] on the source (getters & Proxy traps run), [[Set]] on the target.
                  const own = await enumerableOwnEntries(ctx, state, srcObjVal, sc, loc, { includeSymbols: true });
                  state = own.state;
                  for (const ent of own.entries) {
                    for (const tgt of targetVariants) {
                      state = await writePropCore(ctx, state, tgt, ent.key, ent.value, loc, srcWeak, ent.isSymbol ? 'symbol' : undefined);
                    }
                  }
                  const opaqueList = Array.isArray(own.opaqueSources) && own.opaqueSources.length > 0
                    ? own.opaqueSources
                    : (D.cellMeta(sc, 'opaqueSource')
                        ? [{ value: D.cellMeta(sc, 'opaqueSource'), omit: D.cellMeta(sc, 'restOmit') }]
                        : []);
                  for (const os of opaqueList) {
                    const scOpaque = os.value;
                    const scOmit = os.omit;
                    const srcMayHaveProtoKey = !(scOmit && scOmit.kind === D.V.CONCRETE && typeof scOmit.value === 'string' &&
                      scOmit.value.indexOf('\0__proto__\0') !== -1) &&
                      !(sc && sc.absentOwn && sc.absentOwn.has('__proto__'));
                    for (const tgt of targetVariants) {
                      if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
                        if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
                          ctx.tamper.builtinProtoTouched = true;
                          recordProtoPollutionWrite(ctx, tgt.objId, tgt, null, null, scOpaque, loc);
                        }
                        const tc = D.overlayGet(state.heap, tgt.objId);
                        if (tc && tc.fields) {
                          const nf = Object.assign(Object.create(null), tc.fields);
                          const nMeta = Object.assign(Object.create(null), tc.meta || null);
                          mergeOpaqueSourceIntoFields(ctx, state, nf, nMeta, scOpaque, loc, scOmit);
                          if (srcMayHaveProtoKey && !tc.nullProto && tc.proto !== null &&
                              tgt.objId !== 'builtin:Object.prototype' &&
                              !(tc.fields && hasOwn(tc.fields, '__proto__'))) {
                            nMeta.protoOpaque = nMeta.protoOpaque ? D.join(nMeta.protoOpaque, scOpaque) : scOpaque;
                          }
                          state = replaceHeapCell(state, tgt.objId, D.cellPatchMaps(tc, { fields: nf, meta: nMeta }), srcWeak);
                        }
                      } else if (tgt && tgt.kind === D.V.OPAQUE) {
                        if (tgt.typeName && maybeEmitDynamicDomWriteSink) {
                          maybeEmitDynamicDomWriteSink(ctx, tgt, scOpaque, loc, 'Object.assign');
                        }
                        state = recordDynamicOpaqueWrite(ctx, state, tgt, null, scOpaque, loc, false);
                      }
                    }
                  }
                  const srcCw = own.computedWrite || D.cellMeta(sc, 'computedWrite');
                  if (srcCw) {
                    for (const tgt of targetVariants) {
                      if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
                        if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
                          ctx.tamper.builtinProtoTouched = true;
                          recordProtoPollutionWrite(ctx, tgt.objId, tgt, null, D.cellMeta(sc, 'computedWriteKey'), srcCw, loc);
                        }
                        const tc = D.overlayGet(state.heap, tgt.objId);
                        if (tc && tc.fields) {
                          const nf = Object.assign(Object.create(null), tc.fields);
                          for (const k in nf) {
                            nf[k] = D.join(nf[k], srcCw);
                          }
                          const prevCw = D.cellMeta(tc, 'computedWrite');
                          const nextCw = prevCw ? D.join(prevCw, srcCw) : srcCw;
                          const cwMeta = { computedWrite: nextCw };
                          if (D.cellMeta(sc, 'definedOwnProto')) {
                            cwMeta.definedOwnProto = D.concrete(true, 'boolean', loc);
                          }
                          const prevCwKey = D.cellMeta(tc, 'computedWriteKey');
                          const srcCwKey = D.cellMeta(sc, 'computedWriteKey');
                          if (prevCwKey || srcCwKey) {
                            const keyA = prevCw ? (prevCwKey || D.opaque([], 'String', loc)) : null;
                            const keyB = srcCwKey || D.opaque([], 'String', loc);
                            cwMeta.computedWriteKey = keyA ? D.join(keyA, keyB) : keyB;
                          }
                          state = replaceHeapCell(state, tgt.objId, D.cellPatchMaps(tc, {
                            fields: nf,
                            meta: cwMeta,
                          }), true);
                        }
                      } else if (tgt && tgt.kind === D.V.OPAQUE) {
                        if (tgt.typeName && maybeEmitDynamicDomWriteSink) {
                          maybeEmitDynamicDomWriteSink(ctx, tgt, srcCw, loc, 'Object.assign');
                        }
                        state = recordDynamicOpaqueWrite(ctx, state, tgt, null, srcCw, loc, false);
                      }
                    }
                  }
                }
              } else if (sv && (sv.kind === D.V.OPAQUE || sv.kind === D.V.TOP)) {
                const svMayHaveProtoKey = !!(sv.kind === D.V.TOP || sv.jsonDecoded || !sv.typeName || sv.typeName === 'Object');
                for (const tgt of targetVariants) {
                  if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
                    if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
                      ctx.tamper.builtinProtoTouched = true;
                      recordProtoPollutionWrite(ctx, tgt.objId, tgt, null, null, sv, loc);
                    }
                    const tc = D.overlayGet(state.heap, tgt.objId);
                    if (tc && tc.fields) {
                      const nf = Object.assign(Object.create(null), tc.fields);
                      const nMeta = Object.assign(Object.create(null), tc.meta || null);
                      mergeOpaqueSourceIntoFields(ctx, state, nf, nMeta, sv, loc);
                      if (svMayHaveProtoKey && !tc.nullProto && tc.proto !== null &&
                          tgt.objId !== 'builtin:Object.prototype' &&
                          !(tc.fields && hasOwn(tc.fields, '__proto__'))) {
                        nMeta.protoOpaque = nMeta.protoOpaque ? D.join(nMeta.protoOpaque, sv) : sv;
                      }
                      state = replaceHeapCell(state, tgt.objId, D.cellPatchMaps(tc, { fields: nf, meta: nMeta }), srcWeak);
                    }
                  } else if (tgt && tgt.kind === D.V.OPAQUE) {
                    if (tgt.typeName && maybeEmitDynamicDomWriteSink) {
                      maybeEmitDynamicDomWriteSink(ctx, tgt, sv, loc, 'Object.assign');
                    }
                    state = recordDynamicOpaqueWrite(ctx, state, tgt, null, sv, loc, false);
                  }
                }
              }
            }
          }
          const outTgt = targetVariants.length === 1 ? targetVariants[0] : D.disjunct(targetVariants, loc);
          return { state, value: outTgt, mayThrow: nullishTgt === 'may' };
        }
        case 'keys':
        case 'getOwnPropertyNames':
        case 'values':
        case 'entries': {
          const isKeyListOp = (m === 'keys' || m === 'getOwnPropertyNames');
          let arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = false;
          if (nullishKind === 'may') {
            anyMayThrow = true;
            state = markMayThrow(state);
            const nonNull = D.disjunctVariants(arg).filter(v => !isDefNullish(v));
            arg = nonNull.length === 1 ? nonNull[0] : D.disjunct(nonNull, loc);
          }
          if (arg.kind === D.V.CONCRETE) {
            if (typeof arg.value === 'number' || typeof arg.value === 'boolean' || typeof arg.value === 'bigint') {
              const res = allocArrayFromValues(ctx, state, instr, 'ov', [], 0, loc);
              return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
            }
            if (typeof arg.value === 'string' && arg.value.length <= 256) {
              const s = arg.value;
              const items = [];
              for (let si = 0; si < s.length; si++) {
                const kVal = D.concrete(String(si), 'string', loc);
                if (isKeyListOp) {
                  items.push(kVal);
                } else {
                  let chVal = D.concrete(s[si], 'string', loc, arg.labels);
                  if (arg.assumptionIds && arg.assumptionIds.length > 0) chVal = D.withAssumptionIds(chVal, arg.assumptionIds);
                  if (m === 'values') {
                    items.push(chVal);
                  } else {
                    const pair = allocArrayFromValues(ctx, state, instr, 'ose' + si, [kVal, chVal], 2, loc);
                    state = pair.state;
                    items.push(pair.ref);
                  }
                }
              }
              if (m === 'getOwnPropertyNames') items.push(D.concrete('length', 'string', loc));
              const res = allocArrayFromValues(ctx, state, instr, 'ov', items, items.length, loc);
              return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
            }
          }
          // Proxy `ownKeys` + `get` trap dispatch for `keys`, `getOwnPropertyNames`, `values`, `entries`:
          if (arg.kind === D.V.OBJECT && arg.objId) {
            const pc = D.overlayGet(state.heap, arg.objId);
            if (pc && pc.kind === 'Proxy') {
              const origProxy = arg;
              const chain = resolveProxyChain(state, arg, 'ownKeys');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
              if (chain.traps.length > 0 && chain.targets.length === 0) {
                let trapVal = null;
                for (const tr of chain.traps) {
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                  state = r.state;
                  trapVal = trapVal ? D.join(trapVal, r.value, ctx.typeDB) : r.value;
                }
                if (isKeyListOp) {
                  return { state, value: trapVal || D.opaque([], 'Array', loc), mayThrow: anyMayThrow };
                }
                // `Object.values(proxy)` / `Object.entries(proxy)`: read each key from `ownKeys` via `get` trap / target.
                const keyVals = [];
                let exactKeys = true;
                for (const kv of D.disjunctVariants(trapVal)) {
                  if (kv && kv.kind === D.V.OBJECT && kv.objId) {
                    const kc = D.overlayGet(state.heap, kv.objId);
                    if (kc && isArrayCell(kv, kc)) {
                      const info = inspectArrayCell(kc);
                      if (info.exactLen !== null) {
                        for (let ki = 0; ki < info.exactLen; ki++) {
                          if (hasOwn(info.fields, String(ki))) keyVals.push(info.fields[String(ki)]);
                        }
                      } else {
                        exactKeys = false;
                        if (info.joinedElems) keyVals.push(info.joinedElems);
                      }
                      continue;
                    }
                  }
                  exactKeys = false;
                }
                const getChain = resolveProxyChain(state, origProxy, 'get');
                const outElems = [];
                for (let ki = 0; ki < keyVals.length; ki++) {
                  const kVal = keyVals[ki];
                  const kStrs = extractStringCandidates(kVal);
                  let readVal = null;
                  for (const tr of getChain.traps) {
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler,
                      [tr.target, kVal, origProxy], loc);
                    state = r.state;
                    readVal = readVal ? D.join(readVal, r.value, ctx.typeDB) : r.value;
                  }
                  for (const pt of getChain.targets) {
                    if (kStrs.length > 0) {
                      for (const ks of kStrs) {
                        const pv = propLookupForVariant(ctx, state, pt, { propName: ks }, loc);
                        readVal = readVal ? D.join(readVal, pv, ctx.typeDB) : pv;
                      }
                    } else {
                      const reached = collectReachableHeapTaint(state, [pt]);
                      const pv = D.opaque(reached.chainIds, null, loc, reached.labels);
                      readVal = readVal ? D.join(readVal, pv, ctx.typeDB) : pv;
                    }
                  }
                  const fv = readVal || D.concrete(undefined, undefined, loc);
                  if (m === 'values') {
                    outElems.push(fv);
                  } else {
                    const pair = allocArrayFromValues(ctx, state, instr, 'ope' + ki, [kVal, fv], 2, loc);
                    state = pair.state;
                    outElems.push(pair.ref);
                  }
                }
                const res = allocArrayFromValues(ctx, state, instr, 'opv', outElems, exactKeys ? outElems.length : null, loc);
                return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
              }
              if (chain.targets.length > 0) {
                const getChain = !isKeyListOp ? resolveProxyChain(state, origProxy, 'get') : null;
                if (getChain && getChain.traps.length > 0) {
                  // No `ownKeys` trap, but a `get` trap exists: read target's enumerable keys through `get` trap.
                  const outElems = [];
                  let exactAll = true;
                  for (const pt of chain.targets) {
                    const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGet(state.heap, pt.objId) : null;
                    if (!ptc) { exactAll = false; continue; }
                    const own = await enumerableOwnEntries(ctx, state, pt, ptc, loc, { keysOnly: true });
                    state = own.state;
                    for (let ei = 0; ei < own.entries.length; ei++) {
                      const kVal = D.concrete(own.entries[ei].key, 'string', loc);
                      let readVal = null;
                      for (const tr of getChain.traps) {
                        const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler,
                          [tr.target, kVal, origProxy], loc);
                        state = r.state;
                        readVal = readVal ? D.join(readVal, r.value, ctx.typeDB) : r.value;
                      }
                      const fv = readVal || D.concrete(undefined, undefined, loc);
                      if (m === 'values') outElems.push(fv);
                      else {
                        const pair = allocArrayFromValues(ctx, state, instr, 'opg' + ei, [kVal, fv], 2, loc);
                        state = pair.state;
                        outElems.push(pair.ref);
                      }
                    }
                  }
                  const res = allocArrayFromValues(ctx, state, instr, 'opv', outElems, exactAll ? outElems.length : null, loc);
                  return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
                }
                arg = chain.targets.length === 1 ? chain.targets[0] : D.disjunct(chain.targets, loc);
              }
            }
          }
          const variants = D.disjunctVariants(arg);
          // Collect all concrete heap cells when every variant is a concrete
          // ObjectRef / Closure cell on the heap, throwing nullish primitive
          // (ECMA-262 §7.1.18 ToObject), zero-own-property primitive wrapper
          // (Boolean/Number/Symbol/BigInt), or untampered built-in function/
          // constructor whose intrinsic properties are non-enumerable (§10.3/§17).
          const resolvedCells = [];
          const resolvedVals = [];
          let emptyPrimCount = 0;
          let threwCount = 0;
          let stringPrimCount = 0;
          let stringPrimLabels = D.EMPTY_LABELS;
          let stringPrimIds = null;
          let allHeapCells = variants.length > 0;
          const isZeroOwnPrim = (v) => (
            typeof v === 'boolean' || typeof v === 'number' ||
            typeof v === 'symbol' || typeof v === 'bigint'
          );
          const recordStrPrim = (vv) => {
            stringPrimCount++;
            if (vv.labels && vv.labels.size > 0) stringPrimLabels = mergeLabelSets(stringPrimLabels, vv.labels);
            if (vv.assumptionIds && vv.assumptionIds.length > 0) {
              if (!stringPrimIds) stringPrimIds = [];
              for (let ai = 0; ai < vv.assumptionIds.length; ai++) {
                if (stringPrimIds.indexOf(vv.assumptionIds[ai]) === -1) stringPrimIds.push(vv.assumptionIds[ai]);
              }
            }
          };
          const isCleanZeroEnumCell = (c) => {
            if (!c) return true;
            if (c.fields) {
              for (const fk in c.fields) {
                if (hasOwn(c.fields, fk) && (!c.nonEnum || !c.nonEnum.has(fk))) return false;
              }
            }
            if (c.getters) {
              for (const gk in c.getters) {
                if (hasOwn(c.getters, gk) && (!c.nonEnum || !c.nonEnum.has(gk))) return false;
              }
            }
            if (c.setters) {
              for (const sk in c.setters) {
                if (hasOwn(c.setters, sk) && (!c.nonEnum || !c.nonEnum.has(sk))) return false;
              }
            }
            return !D.cellMeta(c, 'computedWrite') && !D.cellMeta(c, 'opaqueSource') && !D.cellMeta(c, 'any');
          };
          for (let vi = 0; vi < variants.length; vi++) {
            const vv = variants[vi];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            if (vv.kind === D.V.CONCRETE) {
              if (vv.value === null || vv.value === undefined) {
                anyMayThrow = true;
                threwCount++;
                continue;
              }
              if (isZeroOwnPrim(vv.value)) {
                emptyPrimCount++;
                continue;
              }
              if (typeof vv.value === 'string' && isKeyListOp) {
                if (vv.value.length === 0 && m !== 'getOwnPropertyNames') {
                  emptyPrimCount++;
                } else if (vv.value.length <= 32) {
                  // ECMA-262 §10.4.3.5 StringOwnPropertyKeys: concrete string own
                  // keys are exact integer indices `"0".."len-1"` (enumerable)
                  // plus non-enumerable `"length"`.
                  const synFields = Object.create(null);
                  for (let si = 0; si < vv.value.length; si++) {
                    synFields[String(si)] = D.concrete(vv.value[si], 'string', loc, vv.labels);
                  }
                  if (m === 'getOwnPropertyNames') {
                    synFields.length = D.concrete(vv.value.length, 'number', loc, vv.labels);
                  }
                  resolvedCells.push(Object.freeze({
                    kind: 'object',
                    fields: Object.freeze(synFields),
                    nonEnum: m === 'getOwnPropertyNames' ? D.freezeSet(['length']) : undefined,
                  }));
                  resolvedVals.push(vv);
                } else {
                  recordStrPrim(vv);
                }
                continue;
              }
              allHeapCells = false;
              break;
            }
            if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
              let hasNullish = false;
              let hasEmptyPrim = false;
              let hasStrPrim = false;
              let hasOther = false;
              for (let oi = 0; oi < vv.values.length; oi++) {
                const x = vv.values[oi];
                if (x === null || x === undefined) hasNullish = true;
                else if (isZeroOwnPrim(x)) hasEmptyPrim = true;
                else if (typeof x === 'string' && isKeyListOp) {
                  if (x.length === 0 && m !== 'getOwnPropertyNames') hasEmptyPrim = true;
                  else hasStrPrim = true;
                } else { hasOther = true; break; }
              }
              if (!hasOther) {
                if (hasNullish) { anyMayThrow = true; threwCount++; }
                if (hasEmptyPrim) emptyPrimCount++;
                if (hasStrPrim) recordStrPrim(vv);
                continue;
              }
              allHeapCells = false;
              break;
            }
            if (vv.kind === D.V.INTERVAL) {
              emptyPrimCount++;
              continue;
            }
            if (vv.kind === D.V.STR_PATTERN && isKeyListOp) {
              recordStrPrim(vv);
              continue;
            }
            if (vv.kind === D.V.OPAQUE && (
                vv.typeName === 'Boolean' || vv.typeName === 'Number' ||
                vv.typeName === 'Symbol' || vv.typeName === 'BigInt')) {
              emptyPrimCount++;
              continue;
            }
            if (vv.kind === D.V.OPAQUE && vv.typeName === 'String' && isKeyListOp) {
              recordStrPrim(vv);
              continue;
            }
            if (m !== 'getOwnPropertyNames' && vv.kind === D.V.BOUND_METHOD) {
              const bKey = 'dom:bound:' + (vv.ownerType || '') + ':' + (vv.namespaceName || '') + ':' + (vv.methodName || '');
              const bc = D.overlayGet(state.heap, bKey);
              if (isCleanZeroEnumCell(bc)) {
                emptyPrimCount++;
                continue;
              }
              if (bc && bc.fields) {
                resolvedCells.push(bc);
                resolvedVals.push(vv);
                continue;
              }
              allHeapCells = false;
              break;
            }
            if (m !== 'getOwnPropertyNames' && vv.kind === D.V.OPAQUE &&
                vv.typeName && vv.typeName.startsWith('Global') && !vv.domCell) {
              const tdG = dbType(ctx ? ctx.typeDB : null, vv.typeName);
              if (tdG && typeof tdG.builtinName === 'string') {
                const gc = D.overlayGet(state.heap, 'dom:global:' + tdG.builtinName);
                if (isCleanZeroEnumCell(gc)) {
                  emptyPrimCount++;
                  continue;
                }
              }
              allHeapCells = false;
              break;
            }
            const cid = (vv.kind === D.V.OBJECT && vv.objId)
              ? vv.objId
              : ((vv.kind === D.V.CLOSURE && vv.fnCell) ? vv.fnCell : null);
            const cell = cid ? D.overlayGet(state.heap, cid) : null;
            const isBuiltinProto = vv.kind === D.V.OBJECT && typeof cid === 'string' &&
              cid.startsWith('builtin:') && cid.endsWith('.prototype');
            const isUserCtorProto = vv.kind === D.V.OBJECT && typeof cid === 'string' &&
              cid.endsWith(':proto') && (cid.startsWith('O:fn:') || cid.startsWith('O:cls:'));
            if (m !== 'getOwnPropertyNames' && isBuiltinProto && isCleanZeroEnumCell(cell)) {
              // ECMA-262 §17: all built-in own properties on standard intrinsic
              // prototypes (`Object.prototype`, `Array.prototype`, `Function.prototype`, ...)
              // are non-enumerable; when no user-added enumerable properties exist on
              // the prototype cell, `Object.keys/values/entries` yields `[]`.
              emptyPrimCount++;
              continue;
            }
            if (cell && cell.fields) {
              resolvedCells.push(cell);
              resolvedVals.push(vv);
            } else if (isUserCtorProto && !cell) {
              // ECMA-262 §10.2.5 MakeConstructor: an unmaterialized ordinary
              // constructor `.prototype` has zero own enumerable properties
              // and a single non-enumerable own data property `constructor`.
              if (m !== 'getOwnPropertyNames') {
                emptyPrimCount++;
                continue;
              }
              const synFields = Object.create(null);
              synFields.constructor = D.top(loc);
              resolvedCells.push(Object.freeze({
                kind: 'object',
                fields: Object.freeze(synFields),
                nonEnum: D.freezeSet(['constructor']),
              }));
              resolvedVals.push(vv);
            } else {
              allHeapCells = false;
              break;
            }
          }
          if (allHeapCells && resolvedCells.length === 0) {
            if (emptyPrimCount === 0 && stringPrimCount === 0 && threwCount > 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (stringPrimCount === 0) {
              const res = allocArrayFromValues(ctx, state, instr, 'ov', [], 0, loc, { denseBounded: true });
              return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
            }
            let strKey = D.opaque(stringPrimIds || [], 'String', loc, stringPrimLabels);
            strKey = D.withSanitizedFor(strKey, D.freezeSet(['!__proto__', '!constructor', '!prototype']));
            const res = allocArrayFromValues(ctx, state, instr, 'ov', [strKey], null, loc);
            return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
          }
          if (allHeapCells) {
            const totalNormalVariants = resolvedCells.length + emptyPrimCount + stringPrimCount;
            let keyOrder = [];
            const valByKey = new Map();
            const maybeAbsentKeys = new Set();
            let dynSrc = stringPrimCount > 0
              ? D.withSanitizedFor(
                D.opaque(stringPrimIds || [], 'String', loc, stringPrimLabels),
                D.freezeSet(['!__proto__', '!constructor', '!prototype'])
              )
              : null;
            let dynKeySrc = dynSrc;
            let hasMaybeAbsent = (emptyPrimCount + stringPrimCount) > 0;
            let hasUnknownDyn = stringPrimCount > 0;
            let firstVariantKeys = null;
            let allVariantsSameKeys = (emptyPrimCount + stringPrimCount) === 0;
            const variantKeyLists = [];
            const keyVariantCount = new Map();
            for (let ci = 0; ci < resolvedCells.length; ci++) {
              const c = resolvedCells[ci];
              const rv = resolvedVals[ci];
              // Accessor properties are keys too; `values` / `entries`
              // read them (the getter runs), the key lists do not.
              const own = await enumerableOwnEntries(ctx, state, rv, c, loc, {
                includeNonEnumerable: m === 'getOwnPropertyNames',
                keysOnly: isKeyListOp,
              });
              state = own.state;
              const varKeys = [];
              let sawCtor = false;
              for (const ent of own.entries) {
                const k = ent.key;
                if (k === 'constructor') sawCtor = true;
                varKeys.push(k);
                keyVariantCount.set(k, (keyVariantCount.get(k) || 0) + 1);
                if (c && c.maybeAbsentFields && c.maybeAbsentFields.has(k)) {
                  hasMaybeAbsent = true;
                  maybeAbsentKeys.add(k);
                }
                if (!valByKey.has(k)) {
                  keyOrder.push(k);
                  valByKey.set(k, ent.value);
                } else if (!isKeyListOp) {
                  valByKey.set(k, D.join(valByKey.get(k), ent.value));
                }
              }
              if (m === 'getOwnPropertyNames' && !sawCtor &&
                  rv && rv.kind === D.V.OBJECT && typeof rv.objId === 'string' &&
                  rv.objId.endsWith(':proto') && (rv.objId.startsWith('O:fn:') || rv.objId.startsWith('O:cls:'))) {
                varKeys.push('constructor');
                keyVariantCount.set('constructor', (keyVariantCount.get('constructor') || 0) + 1);
                if (D.cellMeta(c, 'hasDeletedProp')) {
                  hasMaybeAbsent = true;
                  maybeAbsentKeys.add('constructor');
                }
                if (!valByKey.has('constructor')) {
                  keyOrder.push('constructor');
                  valByKey.set('constructor', null);
                }
              }
              variantKeyLists.push(varKeys);
              if (firstVariantKeys === null) {
                firstVariantKeys = varKeys;
              } else if (varKeys.length !== firstVariantKeys.length ||
                  varKeys.some((vk, idx) => vk !== firstVariantKeys[idx])) {
                allVariantsSameKeys = false;
              }
              const isBoundedTa = !!(c && c.kind === 'TypedArray' && c.fields && c.fields.length &&
                c.fields.length.kind === D.V.CONCRETE && typeof c.fields.length.value === 'number' &&
                Number.isInteger(c.fields.length.value) && c.fields.length.value >= 0 &&
                c.fields.length.value <= 256);
              const os = D.cellMeta(c, 'opaqueSource') || (isBoundedTa ? null : D.cellMeta(c, 'any')) || null;
              const cw = D.cellMeta(c, 'computedWrite') || null;
              const cwk = D.cellMeta(c, 'computedWriteKey') || null;
              const ds = os || cw || null;
              if (ds) {
                hasUnknownDyn = true;
                if (ds.labels && ds.labels.size > 0) {
                  dynSrc = dynSrc ? D.join(dynSrc, ds) : ds;
                } else if (!dynSrc) {
                  dynSrc = ds;
                }
              }
              if (os) dynKeySrc = dynKeySrc ? D.join(dynKeySrc, os) : os;
              if (cwk) dynKeySrc = dynKeySrc ? D.join(dynKeySrc, cwk) : cwk;
              else if (cw) dynKeySrc = dynKeySrc ? D.join(dynKeySrc, cw) : cw;
              if (D.cellMeta(c, 'widened')) hasUnknownDyn = true;
            }
            let orderConsistent = allVariantsSameKeys;
            if (!allVariantsSameKeys && !dynSrc && !hasUnknownDyn && keyOrder.length > 0) {
              // Check whether all variants share a single consistent ECMA-262
              // enumeration supersequence (acyclic precedence DAG via Kahn's sort).
              const adj = new Map();
              const indeg = new Map();
              for (let ki = 0; ki < keyOrder.length; ki++) {
                adj.set(keyOrder[ki], new Set());
                indeg.set(keyOrder[ki], 0);
              }
              for (let vi = 0; vi < variantKeyLists.length; vi++) {
                const vk = variantKeyLists[vi];
                for (let j = 0; j + 1 < vk.length; j++) {
                  const u = vk[j];
                  const w = vk[j + 1];
                  const s = adj.get(u);
                  if (!s.has(w)) {
                    s.add(w);
                    indeg.set(w, indeg.get(w) + 1);
                  }
                }
              }
              const queue = [];
              for (let ki = 0; ki < keyOrder.length; ki++) {
                if (indeg.get(keyOrder[ki]) === 0) queue.push(keyOrder[ki]);
              }
              const topo = [];
              let qHead = 0;
              while (qHead < queue.length) {
                const cur = queue[qHead++];
                topo.push(cur);
                for (const nxt of adj.get(cur)) {
                  const d = indeg.get(nxt) - 1;
                  indeg.set(nxt, d);
                  if (d === 0) queue.push(nxt);
                }
              }
              if (topo.length === keyOrder.length) {
                keyOrder = topo;
                orderConsistent = true;
                for (let ki = 0; ki < keyOrder.length; ki++) {
                  const k = keyOrder[ki];
                  if (keyVariantCount.get(k) < totalNormalVariants) {
                    maybeAbsentKeys.add(k);
                    hasMaybeAbsent = true;
                  }
                }
              }
            }
            const firstCid = (resolvedVals[0] && resolvedVals[0].kind === D.V.OBJECT && resolvedVals[0].objId)
              ? resolvedVals[0].objId
              : ((resolvedVals[0] && resolvedVals[0].kind === D.V.CLOSURE && resolvedVals[0].fnCell) ? resolvedVals[0].fnCell : null);
            const srcBaseM = firstCid ? /^O:[^:]+:(i\d+|u\d+)/.exec(firstCid) : null;
            const srcTagSuf = srcBaseM ? ('_' + srcBaseM[1]) : '';
            const isEnumKeyListOp = (m === 'keys');
            let ownKeyOwnersSet = null;
            let sameRefTok = null;
            if (isKeyListOp && resolveOwnKeyRefToken && instr && Array.isArray(instr.args) &&
                instr.args.length >= 1 && !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
                unwrapPromiseValue(D.getReg(state, instr.args[0])) === arg) {
              const allNonProxyPlain = (isEnumKeyListOp || (emptyPrimCount === 0 && stringPrimCount === 0)) &&
                resolvedCells.every((c) => c &&
                (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array' || c.kind === 'array') &&
                !D.cellMeta(c, 'hasDeletedProp'));
              if (allNonProxyPlain) {
                sameRefTok = resolveOwnKeyRefToken(ctx, state, instr.args[0], true);
              }
            }
            if (isKeyListOp && resolvedCells.length > 0 && (isEnumKeyListOp || emptyPrimCount === 0) && stringPrimCount === 0) {
              let allPlainNonSummary = true;
              const ownerIds = [];
              for (let ci = 0; ci < resolvedCells.length; ci++) {
                const c = resolvedCells[ci];
                const rv = resolvedVals[ci];
                const cid = (rv && rv.kind === D.V.OBJECT && rv.objId) ? rv.objId : null;
                if (!cid || !c || (c.kind !== 'Object' && c.kind !== 'object' &&
                    c.kind !== 'Array' && c.kind !== 'array') ||
                    c.isSummary || D.cellMeta(c, 'hasDeletedProp')) {
                  allPlainNonSummary = false;
                  break;
                }
                if (ownerIds.indexOf(cid) === -1) ownerIds.push(cid);
              }
              if (allPlainNonSummary && ownerIds.length > 0) {
                if (sameRefTok) ownerIds.push(sameRefTok);
                ownKeyOwnersSet = D.freezeSet(ownerIds);
              } else if (sameRefTok) {
                ownKeyOwnersSet = D.freezeSet([sameRefTok]);
              }
            }
            const ownKeyExtra = ownKeyOwnersSet
              ? (isEnumKeyListOp ? { ownKeyOf: ownKeyOwnersSet, forInOf: ownKeyOwnersSet } : { ownKeyOf: ownKeyOwnersSet })
              : null;
            const items = [];
            let pairIdx = 0;
            for (let ki = 0; ki < keyOrder.length; ki++) {
              const k = keyOrder[ki];
              const fv = valByKey.get(k);
              if (isKeyListOp) {
                let kVal = D.concrete(k, 'string', loc);
                if (ownKeyExtra) kVal = Object.freeze(Object.assign({}, kVal, ownKeyExtra));
                items.push(kVal);
              } else if (m === 'values') {
                items.push(fv);
              } else {
                const pair = allocArrayFromValues(
                  ctx, state, instr, 'oe' + (pairIdx++) + srcTagSuf,
                  [D.concrete(k, 'string', loc), fv], 2, loc
                );
                state = pair.state;
                items.push(pair.ref);
              }
            }
            if (dynSrc) {
              const keySrc = dynKeySrc || dynSrc;
              let dynKey = D.opaque(keySrc.assumptionIds || [], 'String', loc, keySrc.labels);
              if (isKeyListOp) {
                const opCell = D.overlayGet(state.heap, 'builtin:Object.prototype');
                const opCw = opCell && D.cellMeta(opCell, 'computedWrite');
                const opCwk = opCw ? D.cellMeta(opCell, 'computedWriteKey') : null;
                const opCwMayHitProto = !!(opCw && (!opCwk || !D.disjunctVariants(opCwk).every(kv =>
                  kv && (kv.kind === D.V.INTERVAL ||
                    (kv.kind === D.V.CONCRETE && String(kv.value) !== '__proto__') ||
                    (kv.sanitizedFor && (kv.sanitizedFor.has('!__proto__') || kv.sanitizedFor.has('num'))))
                )));
                const objProtoHasIntactProtoSetter = !(opCell && (
                  (opCell.fields && hasOwn(opCell.fields, '__proto__')) ||
                  (opCell.getters && hasOwn(opCell.getters, '__proto__')) ||
                  (opCell.setters && hasOwn(opCell.setters, '__proto__')) ||
                  D.cellMeta(opCell, 'definedOwnProto') ||
                  D.cellMeta(opCell, 'hasDeletedProp') ||
                  opCwMayHitProto ||
                  D.cellMeta(opCell, 'opaqueSource')
                ));
                const SPECIAL_K = ['__proto__', 'constructor', 'prototype'];
                let allFromComputedWrite = resolvedCells.length > 0;
                let interSan = stringPrimCount > 0 ? new Set(['!__proto__', '!constructor', '!prototype']) : null;
                let allNoOwnProto = resolvedCells.length > 0;
                const intersectInto = (cur, add) => {
                  if (!add || add.size === 0) return null;
                  if (cur === null) return new Set(add);
                  for (const f of cur) { if (!add.has(f)) cur.delete(f); }
                  return cur.size > 0 ? cur : null;
                };
                for (let ci = 0; ci < resolvedCells.length; ci++) {
                  const c = resolvedCells[ci];
                  const hasCellCw = !!D.cellMeta(c, 'computedWrite');
                  const hasCellAny = !!D.cellMeta(c, 'any');
                  const hasCellOs = !!D.cellMeta(c, 'opaqueSource');
                  const isArrCell = c.kind === 'Array' || c.kind === 'array';
                  if (c.nullProto || c.protoUnknown ||
                      (c.fields && hasOwn(c.fields, '__proto__')) ||
                      (c.getters && hasOwn(c.getters, '__proto__')) ||
                      (c.setters && hasOwn(c.setters, '__proto__')) ||
                      D.cellMeta(c, 'definedOwnProto') || hasCellOs) {
                    allNoOwnProto = false;
                  } else if (hasCellCw) {
                    if (!objProtoHasIntactProtoSetter) {
                      allNoOwnProto = false;
                    } else {
                      const pSeen = new Set();
                      const pQueue = D.cellProtos(c).slice();
                      for (let qi = 0; qi < pQueue.length && allNoOwnProto; qi++) {
                        const pid = pQueue[qi];
                        if (pid === null) { allNoOwnProto = false; break; }
                        if (pid === 'builtin:Object.prototype' || pSeen.has(pid)) continue;
                        pSeen.add(pid);
                        if (typeof pid !== 'string') { allNoOwnProto = false; break; }
                        const pc = D.overlayGet(state.heap, pid);
                        if (!pc) {
                          if (pid.startsWith('builtin:') && pid.endsWith('.prototype')) continue;
                          allNoOwnProto = false;
                          break;
                        }
                        if (pc.nullProto || pc.protoUnknown ||
                            (pc.fields && hasOwn(pc.fields, '__proto__')) ||
                            (pc.getters && hasOwn(pc.getters, '__proto__')) ||
                            (pc.setters && hasOwn(pc.setters, '__proto__')) ||
                            D.cellMeta(pc, 'definedOwnProto') || D.cellMeta(pc, 'opaqueSource')) {
                          allNoOwnProto = false;
                          break;
                        }
                        const nps = D.cellProtos(pc);
                        for (let ni = 0; ni < nps.length; ni++) pQueue.push(nps[ni]);
                      }
                    }
                  }
                  if (hasCellOs || (!isArrCell && hasCellAny)) {
                    allFromComputedWrite = false;
                  } else {
                    // Array `meta.any` only holds integer-index keys ("0".."4294967294"),
                    // which can never equal __proto__, constructor, or prototype.
                    if (isArrCell && hasCellAny) {
                      interSan = intersectInto(interSan, new Set(['!__proto__', '!constructor', '!prototype']));
                      if (!interSan) allFromComputedWrite = false;
                    }
                    if (hasCellCw) {
                      const cwk = D.cellMeta(c, 'computedWriteKey');
                      const cwkSan = cwk ? (() => {
                        const kvs = D.disjunctVariants(cwk);
                        let common = null;
                        for (let ki = 0; ki < kvs.length; ki++) {
                          const kv = kvs[ki];
                          if (!kv || kv.kind === D.V.BOTTOM) continue;
                          let vSet = null;
                          if (kv.kind === D.V.INTERVAL) {
                            vSet = new Set(['!__proto__', '!constructor', '!prototype']);
                          } else if (kv.kind === D.V.CONCRETE) {
                            const ks = String(kv.value);
                            vSet = new Set();
                            for (let si = 0; si < SPECIAL_K.length; si++) {
                              if (ks !== SPECIAL_K[si]) vSet.add('!' + SPECIAL_K[si]);
                            }
                            if (kv.sanitizedFor && kv.sanitizedFor.size > 0) {
                              for (const f of kv.sanitizedFor) vSet.add(f);
                            }
                          } else if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
                            vSet = new Set();
                            for (let si = 0; si < SPECIAL_K.length; si++) {
                              const sk = SPECIAL_K[si];
                              if (kv.values.every(x => String(x) !== sk)) vSet.add('!' + sk);
                            }
                            if (kv.sanitizedFor && kv.sanitizedFor.size > 0) {
                              for (const f of kv.sanitizedFor) vSet.add(f);
                            }
                          } else if (kv.sanitizedFor && kv.sanitizedFor.size > 0) {
                            vSet = kv.sanitizedFor;
                          }
                          if (!vSet || vSet.size === 0) return null;
                          common = intersectInto(common, vSet);
                          if (!common) return null;
                        }
                        return common;
                      })() : null;
                      if (!cwkSan) {
                        allFromComputedWrite = false;
                      } else {
                        interSan = intersectInto(interSan, cwkSan);
                        if (!interSan) allFromComputedWrite = false;
                      }
                    }
                  }
                }
                let interOmit = null;
                for (let ci = 0; ci < resolvedCells.length; ci++) {
                  const c = resolvedCells[ci];
                  const osV = D.cellMeta(c, 'opaqueSource');
                  const anyV = D.cellMeta(c, 'any');
                  const hasDyn = !!(osV || D.cellMeta(c, 'computedWrite') || anyV);
                  if (!hasDyn) continue;
                  const ov = D.cellMeta(c, 'restOmit');
                  if (!ov || ov.kind !== D.V.CONCRETE || typeof ov.value !== 'string' ||
                      (anyV && anyV !== osV)) {
                    interOmit = null;
                    break;
                  }
                  const hasCw = !!D.cellMeta(c, 'computedWrite');
                  const cwk = hasCw ? D.cellMeta(c, 'computedWriteKey') : null;
                  const cSet = new Set();
                  const parts = ov.value.split('\0');
                  for (let pi = 0; pi < parts.length; pi++) {
                    const ok = parts[pi];
                    if (!ok) continue;
                    if ((c.fields && hasOwn(c.fields, ok)) ||
                        (c.getters && hasOwn(c.getters, ok)) ||
                        (c.setters && hasOwn(c.setters, ok))) {
                      continue;
                    }
                    if (hasCw) {
                      if (!cwk) continue;
                      const kvs = D.disjunctVariants(cwk);
                      if (kvs.length === 0 || !kvs.every(kv => kv && kv.sanitizedFor && kv.sanitizedFor.has('!' + ok))) {
                        continue;
                      }
                    }
                    cSet.add(ok);
                  }
                  if (cSet.size === 0) { interOmit = null; break; }
                  if (interOmit === null) interOmit = cSet;
                  else {
                    for (const ok of interOmit) { if (!cSet.has(ok)) interOmit.delete(ok); }
                    if (interOmit.size === 0) { interOmit = null; break; }
                  }
                }
                const hasLabels = !!(dynKey.labels && dynKey.labels.size > 0);
                let keySan = null;
                if (allFromComputedWrite && interSan && interSan.size > 0) {
                  for (const tok of interSan) {
                    if (hasLabels || tok === '!__proto__' || tok === '!constructor' || tok === '!prototype' ||
                        tok.startsWith('!str:') || tok.startsWith('!sub:')) {
                      if (!keySan) keySan = new Set();
                      keySan.add(tok);
                    }
                  }
                }
                if (allNoOwnProto) {
                  if (!keySan) keySan = new Set();
                  keySan.add('!__proto__');
                }
                if (interOmit && interOmit.size > 0) {
                  if (!keySan) keySan = new Set();
                  for (const ok of interOmit) keySan.add('!' + ok);
                }
                if (keySan && keySan.size > 0) {
                  dynKey = D.withSanitizedFor(dynKey, D.freezeSet(keySan));
                }
                if (ownKeyExtra) {
                  dynKey = Object.freeze(Object.assign({}, dynKey, ownKeyExtra));
                }
                items.push(dynKey);
              } else if (m === 'values') {
                items.push(dynSrc);
              } else {
                const pair = allocArrayFromValues(
                  ctx, state, instr, 'oe' + (pairIdx++) + srcTagSuf,
                  [dynKey, dynSrc], 2, loc
                );
                state = pair.state;
                items.push(pair.ref);
              }
            }
            const ovTag = 'ov' + srcTagSuf;
            let outItems = items;
            let exactLen = (dynSrc || hasUnknownDyn || hasMaybeAbsent || !orderConsistent) ? null : items.length;
            let arrOpts;
            if (!dynSrc && !hasUnknownDyn && hasMaybeAbsent && orderConsistent && items.length > 0) {
              // Every key in `keyOrder` is in exact ECMA-262 enumeration order;
              // some subset (`maybeAbsentKeys`) may be absent at runtime.
              // A key at original index `p` can shift left by at most the count
              // `maBefore[p]` of maybe-absent keys before `p`. Keys strictly
              // before the first maybe-absent key stay at exact indices, and
              // `length` is bounded in exact integer `[defCount, items.length]`.
              const maBefore = new Array(keyOrder.length);
              let maSeen = 0;
              let defCount = 0;
              for (let p = 0; p < keyOrder.length; p++) {
                maBefore[p] = maSeen;
                if (maybeAbsentKeys.has(keyOrder[p])) maSeen++;
                else defCount++;
              }
              if (defCount === 0) {
                // Every key is maybe-absent: summarize all items into `meta.any`
                // with exact bounded length `[0, items.length]` in O(N log N)
                // instead of materializing N quadratic suffix OneOf slots.
                outItems = [];
                arrOpts = {
                  lengthVal: D.interval(0, items.length, loc, undefined, true),
                  anyElem: D.joinMany(items, ctx.typeDB),
                };
              } else {
                // `p - maBefore[p]` is monotonically non-decreasing in `p`, so the
                // reachable items for slot `pos` form a contiguous slice `[pos, right)`
                // computable via a single two-pointer sweep + bulk `D.joinMany`.
                outItems = new Array(items.length);
                const maFields = new Set();
                let right = 0;
                for (let pos = 0; pos < items.length; pos++) {
                  if (right < pos) right = pos;
                  while (right < items.length && right - maBefore[right] <= pos) right++;
                  if (right <= pos + 1) {
                    outItems[pos] = items[pos];
                  } else {
                    outItems[pos] = D.joinMany(items.slice(pos, right), ctx.typeDB);
                  }
                  if (pos >= defCount) maFields.add(String(pos));
                }
                arrOpts = {
                  lengthVal: D.interval(defCount, items.length, loc, undefined, true),
                  maybeAbsentFields: maFields,
                  denseBounded: true,
                };
              }
            } else if (!dynSrc && !hasUnknownDyn && exactLen != null) {
              arrOpts = { denseBounded: true };
            }
            const res = allocArrayFromValues(ctx, state, instr, ovTag, outItems, exactLen, loc, arrOpts);
            return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
          }
          const reached = collectReachableHeapTaint(state, [arg]);
          let elemVal;
          if (isKeyListOp) {
            elemVal = D.opaque(reached.chainIds, 'String', loc, reached.labels);
            if (resolveOwnKeyRefToken && instr && Array.isArray(instr.args) &&
                instr.args.length >= 1 && !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
                unwrapPromiseValue(D.getReg(state, instr.args[0])) === arg) {
              const allSafeOwnKeys = variants.length > 0 && variants.every((vv) => {
                if (!vv || vv.kind === D.V.BOTTOM) return true;
                if (vv.kind === D.V.CONCRETE && (vv.value === null || vv.value === undefined || isZeroOwnPrim(vv.value))) return true;
                if (vv.kind === D.V.INTERVAL) return true;
                if (vv.kind === D.V.OBJECT && vv.objId) {
                  const c = D.overlayGet(state.heap, vv.objId);
                  if (!c && typeof vv.objId === 'string' && vv.objId.startsWith('builtin:') && vv.objId.endsWith('.prototype')) {
                    return true;
                  }
                  return !!(c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array' || c.kind === 'array') &&
                    !D.cellMeta(c, 'hasDeletedProp'));
                }
                return !!(vv.kind === D.V.OPAQUE && vv.jsonDecoded && !(ctx && ctx.opaque.metaMutated));
              });
              if (allSafeOwnKeys) {
                const refTok = resolveOwnKeyRefToken(ctx, state, instr.args[0], true);
                if (refTok) {
                  const refSet = D.freezeSet([refTok]);
                  const fallbackExtra = (m === 'keys') ? { ownKeyOf: refSet, forInOf: refSet } : { ownKeyOf: refSet };
                  elemVal = Object.freeze(Object.assign({}, elemVal, fallbackExtra));
                }
              }
            }
            const unwrapKeySym = (symName) => {
              if (!symName || !ctx || !ctx.symbols) return symName || null;
              let cur = symName;
              const seen = new Set();
              while (cur && !seen.has(cur)) {
                seen.add(cur);
                const sm = ctx.symbols.table[cur];
                if (sm && sm.parent && sm.prop === '0' && !sm.splitRoot &&
                    !(ctx.symbols.table[sm.parent] && ctx.symbols.table[sm.parent].splitRoot)) {
                  cur = sm.parent;
                  continue;
                }
                break;
              }
              return cur;
            };
            let argKeySym = null;
            for (let vi = 0; vi < variants.length; vi++) {
              const sv = variants[vi];
              if (!sv || sv.kind === D.V.BOTTOM || (sv.kind === D.V.CONCRETE && (sv.value === null || sv.value === undefined))) continue;
              let cand = sv._keySourceSym || (sv.formula && sv.formula.symName) || null;
              if (!cand && sv.kind === D.V.OBJECT && sv.objId && state && state.heap) {
                const sc = D.overlayGet(state.heap, sv.objId);
                const os = sc ? D.cellMeta(sc, 'opaqueSource') : null;
                if (os) cand = os._keySourceSym || (os.formula && os.formula.symName) || null;
              }
              cand = unwrapKeySym(cand);
              if (!cand) continue;
              if (argKeySym === null) argKeySym = cand;
              else if (argKeySym !== cand) { argKeySym = null; break; }
            }
            if (argKeySym) {
              elemVal = Object.freeze(Object.assign({}, elemVal, { _keySourceSym: argKeySym }));
            }
          } else if (m === 'values') {
            elemVal = D.opaque(reached.chainIds, null, loc, reached.labels);
          } else {
            let entryKey = D.opaque(reached.chainIds, 'String', loc, reached.labels);
            let entryVal = D.opaque(reached.chainIds, null, loc, reached.labels);
            if (variants.length === 1 && variants[0]) {
              const sv = variants[0];
              const cand = sv._keySourceSym || (sv.formula && sv.formula.symName) || null;
              if (cand) {
                entryKey = Object.freeze(Object.assign({}, entryKey, { _keySourceSym: cand }));
                entryVal = Object.freeze(Object.assign({}, entryVal, { _keySourceSym: cand }));
              }
            }
            const pair = allocArrayFromValues(
              ctx, state, instr, 'oe',
              [entryKey, entryVal],
              2, loc
            );
            state = pair.state;
            elemVal = pair.ref;
          }
          const res = allocArrayFromValues(ctx, state, instr, 'ov', [elemVal], null, loc);
          return { state: res.state, value: res.ref, mayThrow: anyMayThrow };
        }
        case 'fromEntries': {
          const arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const primThrow = classifyNonObjectThrow(arg);
          if (primThrow === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = primThrow === 'may';
          if (anyMayThrow) state = markMayThrow(state);
          const objId = siteObjId(ctx, state, instr, 'of');
          const fields = Object.create(null);
          let symbols = null;
          let meta = null;
          let objLabels = D.EMPTY_LABELS;
          let objChainIds = [];
          const recordKeyVal = (ek, ev, weakEntry) => {
            const keyVars = ek ? D.disjunctVariants(ek) : [D.concrete(undefined, undefined, loc)];
            const isW = weakEntry || keyVars.length > 1;
            for (let ki = 0; ki < keyVars.length; ki++) {
              const kv = keyVars[ki];
              if (kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' && kv.symbolName) {
                if (!symbols) symbols = Object.create(null);
                symbols[kv.symbolName] = (isW || hasOwn(symbols, kv.symbolName))
                  ? (hasOwn(symbols, kv.symbolName) ? D.join(symbols[kv.symbolName], ev) : ev)
                  : ev;
                continue;
              }
              if (kv && kv.kind === D.V.CONCRETE && typeof kv.value !== 'symbol') {
                let ks = null;
                if (kv.value && typeof kv.value === 'object') {
                  const rxSrc = RX.regexSourceOf(kv.value);
                  if (rxSrc) ks = '/' + (rxSrc.pattern || '(?:)') + '/' + (rxSrc.flags || '');
                } else {
                  ks = String(kv.value);
                }
                if (ks !== null) {
                  fields[ks] = hasOwn(fields, ks) ? D.join(fields[ks], ev) : ev;
                  continue;
                }
              }
              if (ev && ev.labels && ev.labels.size > 0) {
                objLabels = mergeLabelSets(objLabels, ev.labels);
              }
              if (!meta) meta = Object.create(null);
              meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, ev) : ev;
              if (!(kv && kv.sanitizedFor && kv.sanitizedFor.has('!__proto__'))) {
                meta.definedOwnProto = D.concrete(true, 'boolean', loc);
              }
            }
          };
          const absorbPairEntry = (entry, weakOuter) => {
            const eVars = entry ? D.disjunctVariants(entry) : [];
            const isW = weakOuter || eVars.length > 1;
            for (let ei = 0; ei < eVars.length; ei++) {
              const ev0 = eVars[ei];
              if (isDefPrimitive(ev0)) {
                anyMayThrow = true;
                state = markMayThrow(state);
                continue;
              }
              if (ev0 && ev0.kind === D.V.OBJECT && ev0.objId) {
                const ec = D.overlayGet(state.heap, ev0.objId);
                if (ec && ec.fields) {
                  const ek = hasOwn(ec.fields, '0') ? ec.fields['0'] : D.concrete(undefined, undefined, loc);
                  const ev = hasOwn(ec.fields, '1') ? ec.fields['1'] : D.concrete(undefined, undefined, loc);
                  recordKeyVal(ek, ev, isW);
                }
              } else if (ev0 && (ev0.kind === D.V.OPAQUE || ev0.kind === D.V.TOP)) {
                const reachedE = collectReachableHeapTaint(state, [ev0]);
                if (reachedE.labels.size > 0) objLabels = mergeLabelSets(objLabels, reachedE.labels);
                if (!meta) meta = Object.create(null);
                const valE = D.opaque(reachedE.chainIds, null, loc, reachedE.labels);
                meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, valE) : valE;
                meta.definedOwnProto = D.concrete(true, 'boolean', loc);
              }
            }
          };
          const outerVars = D.disjunctVariants(arg).filter(v => !isDefPrimitive(v));
          const multiOuter = outerVars.length > 1;
          let handledConcrete = false;
          for (let oi = 0; oi < outerVars.length; oi++) {
            const iv = outerVars[oi];
            const web = collectWebPairEntries(ctx, state, iv, loc);
            if (web) {
              handledConcrete = true;
              for (const ent of web.entries) {
                recordKeyVal(ent.key, ent.val, multiOuter);
              }
              if (web.hasTainted) {
                if (web.chainIds.length > 0) objChainIds = objChainIds.concat(web.chainIds);
                if (web.kind === 'URLSearchParams') {
                  if (!meta) meta = Object.create(null);
                  meta.urlParamsBacked = D.concrete(true, 'boolean', loc);
                  meta.definedOwnProto = D.concrete(true, 'boolean', loc);
                } else {
                  objLabels = mergeLabelSets(objLabels, web.taintedLabels);
                }
              }
              continue;
            }
            if (iv && iv.kind === D.V.OBJECT && iv.objId) {
              handledConcrete = true;
              const c = D.overlayGet(state.heap, iv.objId);
              if (isMapCell(iv, c)) {
                const me = collectMapEntries(c, loc);
                for (const ent of me.entries) {
                  recordKeyVal(ent.key, ent.val, multiOuter);
                }
                if (me.hasDynamic && me.joinedVals) {
                  if (me.joinedVals.labels && me.joinedVals.labels.size > 0) {
                    objLabels = mergeLabelSets(objLabels, me.joinedVals.labels);
                  }
                  if (!meta) meta = Object.create(null);
                  meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, me.joinedVals) : me.joinedVals;
                  meta.definedOwnProto = D.concrete(true, 'boolean', loc);
                }
              } else if (c && (isGeneratorCell(iv, c) || isSetCell(iv, c))) {
                if (c.entries) {
                  for (const k in c.entries) absorbPairEntry(c.entries[k], multiOuter);
                }
                const anyItem = D.cellMeta(c, 'any');
                if (anyItem) absorbPairEntry(anyItem, true);
              } else if (c && isArrayCell(iv, c) && c.fields) {
                const info = inspectArrayCell(c);
                if (info.exactLen !== null) {
                  for (let i = 0; i < info.exactLen; i++) {
                    if (hasOwn(info.fields, String(i))) absorbPairEntry(info.fields[String(i)], multiOuter);
                    else { anyMayThrow = true; state = markMayThrow(state); }
                  }
                } else {
                  for (const k in c.fields) {
                    if (c.kind === 'Array' && !(/^(?:0|[1-9]\d*)$/.test(k) && Number(k) < 0xffffffff)) continue;
                    absorbPairEntry(c.fields[k], true);
                  }
                  const anyItem = D.cellMeta(c, 'any');
                  if (anyItem) absorbPairEntry(anyItem, true);
                }
              } else if (c) {
                const customIt = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
                if (customIt) {
                  state = customIt.state;
                  for (let ci = 0; ci < customIt.items.length; ci++) absorbPairEntry(customIt.items[ci], multiOuter || !customIt.exact);
                } else if (c.fields) {
                  for (const k in c.fields) {
                    absorbPairEntry(c.fields[k], multiOuter);
                  }
                }
              }
            } else if (iv) {
              const reached = collectReachableHeapTaint(state, [iv]);
              objLabels = mergeLabelSets(objLabels, reached.labels);
              if (!handledConcrete && outerVars.length === 1 && objLabels.size > 0) {
                return { state, value: D.opaque(reached.chainIds, 'Object', loc, objLabels), mayThrow: anyMayThrow };
              }
              if (objLabels.size > 0) {
                if (!meta) meta = Object.create(null);
                const ov = D.opaque(reached.chainIds, null, loc, reached.labels);
                meta.computedWrite = meta.computedWrite ? D.join(meta.computedWrite, ov) : ov;
                meta.definedOwnProto = D.concrete(true, 'boolean', loc);
              }
            }
          }
          const cellObj = {
            kind: 'object', fields: Object.freeze(fields), typeName: null, origin: loc,
          };
          if (symbols) cellObj.symbols = Object.freeze(symbols);
          if (meta) cellObj.meta = Object.freeze(meta);
          const cell = Object.freeze(cellObj);
          state = writeHeapCell(state, objId, cell);
          let ref = D.objectRef(objId, null, loc);
          if (objLabels.size > 0) ref = D.withLabels(ref, objLabels);
          if (objChainIds.length > 0) ref = D.withAssumptionIds(ref, objChainIds);
          return { state, value: ref, mayThrow: anyMayThrow };
        }
        case 'hasOwn': {
          const objArg = unwrapPromiseValue(effectiveArgs[0]);
          let keyArg = unwrapPromiseValue(effectiveArgs[1]);
          if (coerceObjectToPrimitive && keyArg &&
              D.disjunctVariants(keyArg).some(kv => kv && kv.kind === D.V.OBJECT)) {
            const kr = await coerceObjectToPrimitive(ctx, state, instr, keyArg, 'string', loc);
            state = kr.state;
            if (kr.threw) {
              return { state, value: D.bottom(), threw: true, thrownValue: kr.thrownValue };
            }
            keyArg = kr.value;
          }
          if (objArg && objArg.kind === D.V.OBJECT && objArg.objId) {
            const pc = D.overlayGet(state.heap, objArg.objId);
            if (pc && pc.kind === 'Proxy') {
              const chain = resolveProxyChain(state, objArg, 'getOwnPropertyDescriptor');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (chain.revoked) state = markMayThrow(state);
              let trapKey = keyArg || D.concrete(undefined, undefined, loc);
              if (trapKey.kind === D.V.CONCRETE && typeof trapKey.value !== 'string') {
                let sk = D.concrete(String(trapKey.value), 'string', loc, trapKey.labels);
                if (trapKey.assumptionIds && trapKey.assumptionIds.length > 0) {
                  sk = D.withAssumptionIds(sk, trapKey.assumptionIds);
                }
                trapKey = sk;
              }
              let acc = null;
              for (const tr of chain.traps) {
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, trapKey], loc);
                state = r.state;
                for (const dv of D.disjunctVariants(r.value)) {
                  if (!dv || dv.kind === D.V.BOTTOM) continue;
                  const b = (dv.kind === D.V.CONCRETE && dv.value === undefined)
                    ? D.concrete(false, 'boolean', loc)
                    : (dv.kind === D.V.OBJECT ? D.concrete(true, 'boolean', loc) : D.opaque([], 'Boolean', loc));
                  acc = acc ? D.join(acc, b) : b;
                }
              }
              for (const pt of chain.targets) {
                const tv2 = evalObjectHasKey(state, pt, keyArg, false, loc, ctx.typeDB, ctx) || D.opaque([], 'Boolean', loc);
                acc = acc ? D.join(acc, tv2) : tv2;
              }
              return { state, value: acc || D.opaque([], 'Boolean', loc) };
            }
          }
          const resVal = evalObjectHasKey(state, objArg, keyArg, false, loc, ctx.typeDB, ctx);
          return { state, value: resVal || D.opaque([], 'Boolean', loc) };
        }
        case 'getPrototypeOf': {
          let arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = false;
          if (nullishKind === 'may') {
            anyMayThrow = true;
            state = markMayThrow(state);
          }
          if (arg && arg.kind === D.V.OBJECT && arg.objId) {
            const pc = D.overlayGet(state.heap, arg.objId);
            if (pc && pc.kind === 'Proxy') {
              const chain = resolveProxyChain(state, arg, 'getPrototypeOf');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
              if (chain.traps.length > 0 && chain.targets.length === 0) {
                let trapVal = null;
                for (const tr of chain.traps) {
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                  state = r.state;
                  trapVal = trapVal ? D.join(trapVal, r.value, ctx.typeDB) : r.value;
                }
                return { state, value: trapVal || D.opaque([], 'Object', loc), mayThrow: anyMayThrow };
              }
              if (chain.targets.length > 0) {
                arg = chain.targets.length === 1 ? chain.targets[0] : D.disjunct(chain.targets, loc);
              }
            }
          }
          const getProtoSingle = (v) => {
            if (v && v.kind === D.V.CONCRETE) {
              if (v.value === null || v.value === undefined) return D.bottom();
              if (isConcreteRegex(v)) return D.objectRef('builtin:RegExp.prototype', 'RegExp', loc);
              if (typeof v.value === 'string') return D.objectRef('builtin:String.prototype', 'String', loc);
              if (typeof v.value === 'number') return D.objectRef('builtin:Number.prototype', 'Number', loc);
              if (typeof v.value === 'boolean') return D.objectRef('builtin:Boolean.prototype', 'Boolean', loc);
              if (typeof v.value === 'bigint') return D.objectRef('builtin:BigInt.prototype', 'BigInt', loc);
            }
            if (v && (v.kind === D.V.CLOSURE || v.boundCall)) {
              if (v.fnCell) {
                const fc = D.overlayGet(state.heap, v.fnCell);
                if (fc) {
                  const protos = D.cellProtos(fc);
                  const po = D.cellMeta(fc, 'protoOpaque');
                  if (protos.length > 0 || fc.protoUnknown || fc.nullProto) {
                    let pAcc = null;
                    for (let pi = 0; pi < protos.length; pi++) {
                      const pVal = protos[pi] === null
                        ? D.concrete(null, 'null', loc)
                        : D.objectRef(protos[pi], protos[pi] === 'builtin:Function.prototype' ? 'Function' : 'Object', loc);
                      pAcc = pAcc ? D.join(pAcc, pVal, ctx.typeDB) : pVal;
                    }
                    if (fc.protoUnknown) {
                      const unkP = (po && po.kind !== D.V.BOTTOM)
                        ? po
                        : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc);
                      pAcc = pAcc ? D.join(pAcc, unkP, ctx.typeDB) : unkP;
                    }
                    if (pAcc) return pAcc;
                  }
                }
              }
              const pId = v.kind === D.V.CLOSURE ? closureBuiltinProtoId(ctx, v) : 'builtin:Function.prototype';
              return D.objectRef(pId, pId === 'builtin:Function.prototype' ? 'Function' : 'Object', loc);
            }
            if (v && v.kind === D.V.BOUND_METHOD) {
              return D.objectRef('builtin:Function.prototype', 'Function', loc);
            }
            if (v && v.kind === D.V.ONE_OF) {
              if (v.typeName === 'string') return D.objectRef('builtin:String.prototype', 'String', loc);
              if (v.typeName === 'number') return D.objectRef('builtin:Number.prototype', 'Number', loc);
              if (v.typeName === 'boolean') return D.objectRef('builtin:Boolean.prototype', 'Boolean', loc);
            }
            if (v && v.kind === D.V.INTERVAL) return D.objectRef('builtin:Number.prototype', 'Number', loc);
            if (v && v.kind === D.V.STR_PATTERN) return D.objectRef('builtin:String.prototype', 'String', loc);
            if (v && v.kind === D.V.OPAQUE) {
              if (v.typeName === 'String') return D.objectRef('builtin:String.prototype', 'String', loc);
              if (v.typeName === 'Number') return D.objectRef('builtin:Number.prototype', 'Number', loc);
              if (v.typeName === 'Boolean') return D.objectRef('builtin:Boolean.prototype', 'Boolean', loc);
              if (v.typeName === 'BigInt') return D.objectRef('builtin:BigInt.prototype', 'BigInt', loc);
              if (v.typeName === 'Symbol') return D.objectRef('builtin:Symbol.prototype', 'Symbol', loc);
              if (v.typeName) {
                const tdG = dbType(ctx ? ctx.typeDB : null, v.typeName);
                const gCellKey = (tdG && typeof tdG.builtinName === 'string') ? ('dom:global:' + tdG.builtinName) : null;
                const gc = gCellKey && state && state.heap ? D.overlayGet(state.heap, gCellKey) : null;
                if (gc) {
                  const gProtos = D.cellProtos(gc);
                  const gPo = D.cellMeta(gc, 'protoOpaque');
                  if (gProtos.length > 0 || gc.protoUnknown) {
                    let gAcc = null;
                    for (let gi = 0; gi < gProtos.length; gi++) {
                      const pv = gProtos[gi] === null
                        ? D.concrete(null, 'null', loc)
                        : D.objectRef(gProtos[gi], gProtos[gi] === 'builtin:Function.prototype' ? 'Function' : 'Object', loc);
                      gAcc = gAcc ? D.join(gAcc, pv, ctx.typeDB) : pv;
                    }
                    if (gc.protoUnknown) {
                      const unkP = (gPo && gPo.kind !== D.V.BOTTOM)
                        ? gPo
                        : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc);
                      gAcc = gAcc ? D.join(gAcc, unkP, ctx.typeDB) : unkP;
                    }
                    return gAcc;
                  }
                }
                const ctorParent = builtinCtorDefaultParent(ctx ? ctx.typeDB : null, v.typeName);
                if (ctorParent) {
                  return ctorParent.kind === 'opaque'
                    ? D.opaque([], ctorParent.typeName, loc)
                    : D.objectRef(ctorParent.objId, ctorParent.typeName, loc);
                }
              }
              const mayBeArrProto = !v.notArray && (!v.typeName || v.typeName === 'Array' || v.typeName === 'Object');
              if ((v.jsonDecoded || v.jsonOrProto) && !(ctx && ctx.opaque.metaMutated) &&
                  !(mayBeArrProto && ctx && ctx.opaque.arrayNonIdxMutated)) {
                if (v.typeName === 'Array') {
                  const arrP = D.objectRef('builtin:Array.prototype', 'Array', loc);
                  return v.jsonDecoded ? arrP : D.disjunct([arrP, D.objectRef('builtin:Object.prototype', 'Object', loc)], loc);
                }
                if (v.typeName === 'Object') {
                  const objP = D.objectRef('builtin:Object.prototype', 'Object', loc);
                  const ps = [objP];
                  if (!v.notArray) ps.push(D.objectRef('builtin:Array.prototype', 'Array', loc));
                  if (v.jsonOrProto) ps.push(D.concrete(null, 'null', loc));
                  return ps.length === 1 ? ps[0] : D.disjunct(ps, loc);
                }
                if (!v.typeName) {
                  if (!v.notNull) { anyMayThrow = true; state = markMayThrow(state); }
                  const ps = [
                    D.objectRef('builtin:Object.prototype', 'Object', loc),
                    D.objectRef('builtin:String.prototype', 'String', loc),
                    D.objectRef('builtin:Number.prototype', 'Number', loc),
                    D.objectRef('builtin:Boolean.prototype', 'Boolean', loc),
                  ];
                  if (!v.notArray) ps.push(D.objectRef('builtin:Array.prototype', 'Array', loc));
                  if (v.jsonOrProto) {
                    ps.push(D.objectRef('builtin:Function.prototype', 'Function', loc));
                    ps.push(D.concrete(null, 'null', loc));
                  }
                  return D.disjunct(ps, loc);
                }
              } else if ((v.jsonDecoded || v.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
                if (!v.typeName && !v.notNull) { anyMayThrow = true; state = markMayThrow(state); }
                const jpObj = Object.freeze(Object.assign({}, D.opaque([], 'Object', loc), { jsonOrProto: true }));
                return D.disjunct([jpObj, D.concrete(null, 'null', loc)], loc);
              }
            }
            if (v && v.kind === D.V.OBJECT && v.objId) {
              if (v.objId === 'builtin:Object.prototype') {
                return D.concrete(null, 'null', loc);
              }
              const c = D.overlayGet(state.heap, v.objId);
              if (c) {
                const protos = D.cellProtos(c);
                const po = D.cellMeta(c, 'protoOpaque');
                if (protos.length > 0 || c.protoUnknown) {
                  let pAcc = null;
                  for (let pi = 0; pi < protos.length; pi++) {
                    const pVal = protos[pi] === null
                      ? D.concrete(null, 'null', loc)
                      : D.objectRef(protos[pi], 'Object', loc);
                    pAcc = pAcc ? D.join(pAcc, pVal, ctx.typeDB) : pVal;
                  }
                  if (c.protoUnknown) {
                    const unkP = (po && po.kind !== D.V.BOTTOM)
                      ? po
                      : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc);
                    pAcc = pAcc ? D.join(pAcc, unkP, ctx.typeDB) : unkP;
                  }
                  return pAcc;
                }
              }
              const bParent = builtinProtoParent(ctx, v.objId);
              if (bParent !== undefined) {
                return bParent === null
                  ? D.concrete(null, 'null', loc)
                  : D.objectRef(bParent, bParent === 'builtin:Function.prototype' ? 'Function' : 'Object', loc);
              }
              const classParentProto = classProtoParentId(state, v.objId);
              if (classParentProto !== undefined) {
                return classParentProto === null
                  ? D.concrete(null, 'null', loc)
                  : D.objectRef(classParentProto, 'Object', loc);
              }
              if (c && (c.kind === 'Array' || v.typeName === 'Array')) {
                const protoId = 'builtin:Array.prototype';
                if (!D.overlayGet(state.heap, protoId)) {
                  const pf = Object.create(null);
                  pf.constructor = D.opaque([], 'GlobalArrayCtor', loc);
                  state = writeHeapCell(state, protoId, Object.freeze({
                    kind: 'Object', fields: Object.freeze(pf), typeName: 'Array', origin: null,
                    proto: 'builtin:Object.prototype',
                    nonEnum: D.freezeSet(['constructor']),
                  }));
                }
                return D.objectRef(protoId, 'Array', loc);
              }
              if (c && c.kind === 'TypedArray') {
                const tn = c.typeName || v.typeName || 'Uint8Array';
                return D.objectRef('builtin:' + tn + '.prototype', tn, loc);
              }
              if (c && (c.kind === 'Map' || c.kind === 'Set' || c.kind === 'WeakMap' || c.kind === 'WeakSet' ||
                  c.kind === 'Date' || c.kind === 'RegExp' || c.kind === 'ArrayBuffer' ||
                  c.kind === 'SharedArrayBuffer' || c.kind === 'DataView' || c.kind === 'Promise')) {
                return D.objectRef('builtin:' + c.kind + '.prototype', c.kind, loc);
              }
              if (c && (c.kind === 'Object' || c.kind === 'object')) {
                if (c.typeName && c.typeName !== 'Object' && c.typeName !== 'object' &&
                    dbType(ctx ? ctx.typeDB : null, c.typeName)) {
                  return D.objectRef('builtin:' + c.typeName + '.prototype', c.typeName, loc);
                }
                const protoId = 'builtin:Object.prototype';
                if (!D.overlayGet(state.heap, protoId)) {
                  const pf = Object.create(null);
                  pf.constructor = D.opaque([], 'GlobalObjectCtor', loc);
                  state = writeHeapCell(state, protoId, Object.freeze({
                    kind: 'Object', fields: Object.freeze(pf), typeName: 'Object', origin: null,
                    proto: null, nullProto: true,
                    nonEnum: D.freezeSet(['constructor']),
                  }));
                }
                return D.objectRef(protoId, 'Object', loc);
              }
            }
            return D.opaque([], 'Object', loc);
          };
          const vars = D.disjunctVariants(arg);
          let acc = null;
          const rawGroups = vars.length >= 2 ? new Map() : null;
          const protoBucketKey = (p) => {
            if (!p) return 'other';
            if (p.kind === D.V.CONCRETE && p.value === null) return 'null';
            if (p.kind === D.V.OBJECT && p.objId) return 'obj:' + p.objId;
            return 'other';
          };
          for (let i = 0; i < vars.length; i++) {
            const vi = vars[i];
            const p = getProtoSingle(vi);
            if (p && p.kind === D.V.BOTTOM) {
              anyMayThrow = true;
              state = markMayThrow(state);
              continue;
            }
            acc = acc ? D.join(acc, p, ctx.typeDB) : p;
            if (rawGroups) {
              const bk = protoBucketKey(p);
              let g = rawGroups.get(bk);
              if (!g) { g = { argVars: [], protoVal: null }; rawGroups.set(bk, g); }
              g.argVars.push(vi);
              g.protoVal = g.protoVal ? D.join(g.protoVal, p, ctx.typeDB) : p;
            }
          }
          if (!acc || acc.kind === D.V.BOTTOM) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (rawGroups && rawGroups.size >= 2 &&
              instr && Array.isArray(instr.args) && instr.args.length === effectiveArgs.length &&
              instr.args.length > 0 && typeof instr.args[0] === 'string' &&
              !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
              D.getReg(state, instr.args[0]) === arg) {
            const argReg = instr.args[0];
            const ordered = [];
            const pushKey = (k) => {
              if (rawGroups.has(k)) {
                ordered.push({ key: k, g: rawGroups.get(k) });
                rawGroups.delete(k);
              }
            };
            pushKey('null');
            pushKey('obj:builtin:Object.prototype');
            for (const [k, g] of rawGroups) {
              if (ordered.length < 3) {
                ordered.push({ key: k, g });
              } else {
                let tail = ordered.length === 4 ? ordered[3] : null;
                if (!tail) {
                  tail = { key: 'other', g: { argVars: [], protoVal: null } };
                  ordered.push(tail);
                }
                for (let ai = 0; ai < g.argVars.length; ai++) tail.g.argVars.push(g.argVars[ai]);
                tail.g.protoVal = tail.g.protoVal ? D.join(tail.g.protoVal, g.protoVal, ctx.typeDB) : g.protoVal;
              }
            }
            if (ordered.length >= 2) {
              const baseState = D.freezeState(state);
              const curFn = (ctx && ctx.module && ctx._currentFnId)
                ? getFunctionById(ctx.module, ctx._currentFnId)
                : null;
              const callerDefs = curFn && curFn._defs;
              const splitOutputs = [];
              for (let oi = 0; oi < ordered.length; oi++) {
                const og = ordered[oi].g;
                const gArg = og.argVars.length === 1 ? og.argVars[0] : D.joinMany(og.argVars, ctx.typeDB);
                let gSt = D.refineReg(baseState, argReg, gArg);
                if (callerDefs) gSt = refineClosureCellIfRead(gSt, callerDefs, argReg, gArg);
                splitOutputs.push({ state: gSt, value: og.protoVal, mayThrow: anyMayThrow });
              }
              return { state: baseState, value: acc, mayThrow: anyMayThrow, splitOutputs };
            }
          }
          return { state, value: acc, mayThrow: anyMayThrow };
        }
        case 'setPrototypeOf': {
          const origTarget = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const proto = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const nullishTgt = classifyNullishThrow(origTarget);
          if (nullishTgt === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const badProto = classifyInvalidProtoThrow(proto);
          if (badProto === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = (nullishTgt === 'may' || badProto === 'may');
          if (anyMayThrow) state = markMayThrow(state);
          const protoSet = new Set();
          let protoUnknown = false;
          let protoUnbounded = false;
          let protoOpaque = null;
          for (const pv of D.disjunctVariants(proto)) {
            if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
            } else if (pv && pv.kind === D.V.OBJECT && pv.objId) {
              protoSet.add(pv.objId);
            } else if (pv && pv.kind !== D.V.BOTTOM && !isDefInvalidProto(pv)) {
              protoUnknown = true;
              if (pv.kind === D.V.TOP) protoUnbounded = true;
              else if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
            }
          }
          const setProtoOpaqueMeta = (cellObj) => {
            if (protoUnknown && !protoUnbounded && protoOpaque && protoOpaque.kind !== D.V.BOTTOM) {
              const nm = Object.assign(Object.create(null), cellObj.meta || null);
              nm.protoOpaque = protoOpaque;
              cellObj.meta = Object.freeze(nm);
            } else if (cellObj.meta && hasOwn(cellObj.meta, 'protoOpaque')) {
              const nm = Object.assign(Object.create(null), cellObj.meta);
              delete nm.protoOpaque;
              if (Object.keys(nm).length > 0) cellObj.meta = Object.freeze(nm);
              else delete cellObj.meta;
            }
          };
          const tVars = D.disjunctVariants(origTarget).filter(v => !isDefNullish(v));
          const isMultiTarget = weak || tVars.length > 1;
          for (let ti = 0; ti < tVars.length; ti++) {
            let target = tVars[ti];
            if (target && target.kind === D.V.OPAQUE) {
              ctx.opaque.metaMutated = true;
              ctx.opaque.toStringTagMutated = true;
              ctx.opaque.jsonOrProtoMutated = true;
            }
            const isFnTgt = !!(target && (target.kind === D.V.CLOSURE || target.boundCall) && target.fnCell);
            const tgtObjId = (target && target.kind === D.V.OBJECT && target.objId)
              ? target.objId
              : (isFnTgt ? target.fnCell : null);
            if (!tgtObjId) continue;
            if (tgtObjId === 'builtin:Object.prototype') {
              // §10.4.7.1 immutable prototype exotic object: SetImmutablePrototype
              // returns false (→ TypeError) unless the new value is the current null.
              if (!(protoSet.size === 1 && protoSet.has(null) && !protoUnknown)) {
                if (!isMultiTarget && !protoSet.has(null) && !protoUnknown) {
                  return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                anyMayThrow = true;
                state = markMayThrow(state);
              }
              continue;
            }
            let tc = D.overlayGet(state.heap, tgtObjId);
            if (!tc && isFnTgt) {
              const defFnProto = target.kind === D.V.CLOSURE ? closureBuiltinProtoId(ctx, target) : 'builtin:Function.prototype';
              tc = Object.freeze({
                kind: 'object',
                fields: Object.freeze(Object.create(null)),
                typeName: 'Function',
                origin: loc,
                proto: defFnProto,
              });
              if (isMultiTarget) state = replaceHeapCell(state, tgtObjId, tc, false);
            } else if (!tc && typeof tgtObjId === 'string' &&
                (tgtObjId.startsWith('builtin:') || tgtObjId.endsWith(':proto'))) {
              // Lazily-materialised intrinsic / class prototype: §10.1.2
              // OrdinarySetPrototypeOf still mutates its [[Prototype]]; a weak
              // (may) update joins with its spec-default [[Prototype]].
              tc = materializeProtoTargetCell(ctx, state, tgtObjId, loc);
              if (isMultiTarget) state = replaceHeapCell(state, tgtObjId, tc, false);
              if (tgtObjId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
            }
            if (tc && tc.kind === 'Proxy') {
              const chain = resolveProxyChain(state, target, 'setPrototypeOf');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
              for (const tr of chain.traps) {
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, proto], loc);
                state = r.state;
                const trBool = D.truthiness(r.value);
                if (trBool === false && !isMultiTarget && chain.traps.length === 1 && chain.targets.length === 0) {
                  return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (trBool !== true) { anyMayThrow = true; state = markMayThrow(state); }
              }
              const subWeak = isMultiTarget || chain.targets.length > 1 || chain.traps.length > 0;
              for (let ci = 0; ci < chain.targets.length; ci++) {
                const nextTgt = chain.targets[ci];
                if (!nextTgt || nextTgt.kind !== D.V.OBJECT || !nextTgt.objId) continue;
                const ntc = D.overlayGet(state.heap, nextTgt.objId);
                if (!ntc) continue;
                if (ntc.nonExtensible) { anyMayThrow = true; state = markMayThrow(state); continue; }
                const nextCellObj = Object.assign({}, ntc);
                D.applyProtoSet(nextCellObj, protoSet, protoUnknown);
                setProtoOpaqueMeta(nextCellObj);
                state = replaceHeapCell(state, nextTgt.objId, Object.freeze(nextCellObj), subWeak);
              }
              continue;
            }
            if (tc && tc.nonExtensible) {
              anyMayThrow = true;
              state = markMayThrow(state);
              continue;
            }
            if (tc) {
              const nextCellObj = Object.assign({}, tc);
              D.applyProtoSet(nextCellObj, protoSet, protoUnknown);
              setProtoOpaqueMeta(nextCellObj);
              state = replaceHeapCell(state, tgtObjId, Object.freeze(nextCellObj), isMultiTarget);
            }
          }
          const outTgt = tVars.length === 1 ? tVars[0] : (tVars.length > 1 ? D.disjunct(tVars, loc) : D.opaque([], 'Object', loc));
          return { state, value: outTgt, mayThrow: anyMayThrow };
        }
        case 'create': {
          const proto = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const badProto = classifyInvalidProtoThrow(proto);
          if (badProto === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = badProto === 'may';
          if (anyMayThrow) state = markMayThrow(state);
          const propsArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
          if (propsArg && !(propsArg.kind === D.V.CONCRETE && propsArg.value === undefined)) {
            const propsVars = D.disjunctVariants(propsArg);
            const isNullOnly = (v) => !!(v && v.kind === D.V.CONCRETE && v.value === null);
            if (propsVars.length > 0 && propsVars.every(isNullOnly)) {
              return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (propsVars.some(isNullOnly)) {
              anyMayThrow = true;
              state = markMayThrow(state);
            }
          }
          const objId = siteObjId(ctx, state, instr, 'oc');
          const fields = Object.create(null);
          const protoSet = new Set();
          let protoUnknown = false;
          let protoUnbounded = false;
          let protoOpaque = null;
          for (const pv of D.disjunctVariants(proto)) {
            if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
            } else if (pv && pv.kind === D.V.OBJECT && pv.objId) {
              protoSet.add(pv.objId);
            } else if (pv && pv.kind !== D.V.BOTTOM && !isDefInvalidProto(pv)) {
              protoUnknown = true;
              if (pv.kind === D.V.TOP) protoUnbounded = true;
              else if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
            }
          }
          const cellObj = {
            kind: 'object',
            fields: Object.freeze(fields),
            typeName: 'Object',
            origin: loc,
          };
          D.applyProtoSet(cellObj, protoSet, protoUnknown);
          if (protoUnknown && !protoUnbounded && protoOpaque && protoOpaque.kind !== D.V.BOTTOM) {
            cellObj.meta = Object.freeze({ protoOpaque });
          }
          state = writeHeapCell(state, objId, Object.freeze(cellObj));
          const createdRef = D.objectRef(objId, 'Object', loc);
          if (propsArg && propsArg.kind === D.V.OBJECT && propsArg.objId) {
            const pc = D.overlayGet(state.heap, propsArg.objId);
            if (pc) {
              const ownRes = await enumerableOwnEntries(ctx, state, propsArg, pc, loc, { includeSymbols: true });
              state = ownRes.state;
              if (ownRes.revoked) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              for (let ei = 0; ei < ownRes.entries.length; ei++) {
                const ent = ownRes.entries[ei];
                state = await definePropertyOnTarget(ctx, state, instr, createdRef, ent.key, unwrapPromiseValue(ent.value), loc, false, !!ent.isSymbol);
                if (D.isDefiniteThrow(state)) {
                  return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                }
              }
            }
          }
          return { state, value: createdRef, mayThrow: anyMayThrow };
        }
        case 'freeze':
        case 'seal':
        case 'preventExtensions': {
          const target = unwrapPromiseValue(effectiveArgs[0]);
          if (!target || target.kind === D.V.BOTTOM) {
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          const applyIntegrity = (tgtVal, weakUpd) => {
            if (!tgtVal || tgtVal.kind !== D.V.OBJECT || !tgtVal.objId) return;
            const isBuiltinOrProto = typeof tgtVal.objId === 'string' &&
              (tgtVal.objId.startsWith('builtin:') || tgtVal.objId.endsWith(':proto'));
            let c = D.overlayGet(state.heap, tgtVal.objId);
            if (!c) {
              if (!isBuiltinOrProto) return;
              c = Object.freeze({
                kind: 'object',
                fields: Object.freeze(Object.create(null)),
                typeName: null,
                origin: loc,
              });
            }
            const extra = { nonExtensible: true };
            if (m === 'seal' || m === 'freeze') extra.sealed = true;
            if (m === 'freeze') extra.frozen = true;
            state = replaceHeapCell(state, tgtVal.objId, Object.freeze(Object.assign({}, c, extra)), weakUpd);
          };
          const tVars = D.disjunctVariants(target);
          const multiTop = weak || tVars.length > 1;
          let anyMayThrow = false;
          for (const tgt of tVars) {
            if (tgt && tgt.kind === D.V.OPAQUE) ctx.opaque.metaMutated = true;
            if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
              const tc = D.overlayGet(state.heap, tgt.objId);
              if (tc && tc.kind === 'Proxy') {
                const chain = resolveProxyChain(state, tgt, 'preventExtensions');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
                for (const tr of chain.traps) {
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                  state = r.state;
                  const trBool = D.truthiness(r.value);
                  if (trBool === false && !multiTop && chain.traps.length === 1 && chain.targets.length === 0) {
                    return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                  }
                  if (trBool !== true) { anyMayThrow = true; state = markMayThrow(state); }
                }
                const multi = multiTop || chain.traps.length + chain.targets.length > 1;
                for (const pt of chain.targets) applyIntegrity(pt, multi);
              } else {
                applyIntegrity(tgt, multiTop);
              }
            }
          }
          return { state, value: target, mayThrow: anyMayThrow };
        }
        case 'isFrozen':
        case 'isSealed':
        case 'isExtensible': {
          const arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          if (!arg || arg.kind === D.V.BOTTOM) return { state, value: D.opaque([], 'Boolean', loc) };
          const vars = D.disjunctVariants(arg);
          let acc = null;
          for (const v of vars) {
            let b = null;
            if (isConcreteRegex(v)) {
              b = m === 'isExtensible';
            } else if (v.kind === D.V.CONCRETE || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) {
              b = m !== 'isExtensible';
            } else if ((v.kind === D.V.CLOSURE || v.boundCall) && v.fnCell) {
              const fc = D.overlayGet(state.heap, v.fnCell);
              if (fc) b = checkCellIntegrity(fc, m);
            } else if (v.kind === D.V.OBJECT && v.objId) {
              const c = D.overlayGet(state.heap, v.objId);
              if (c && c.kind === 'Proxy') {
                const chain = resolveProxyChain(state, v, 'isExtensible');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (chain.revoked) state = markMayThrow(state);
                let pAcc = null;
                for (const tr of chain.traps) {
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                  state = r.state;
                  const trv = D.truthiness(r.value);
                  const bv = (m === 'isExtensible' && trv !== null)
                    ? D.withFormula(D.concrete(trv, 'boolean', loc), SMT.mkConst(trv))
                    : D.opaque([], 'Boolean', loc);
                  pAcc = pAcc ? D.join(pAcc, bv) : bv;
                }
                for (const pt of chain.targets) {
                  const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGet(state.heap, pt.objId) : null;
                  const tb = ptc ? checkCellIntegrity(ptc, m) : null;
                  const bv = tb !== null
                    ? D.withFormula(D.concrete(tb, 'boolean', loc), SMT.mkConst(tb))
                    : D.opaque([], 'Boolean', loc);
                  pAcc = pAcc ? D.join(pAcc, bv) : bv;
                }
                acc = acc ? D.join(acc, pAcc || D.opaque([], 'Boolean', loc)) : (pAcc || D.opaque([], 'Boolean', loc));
                continue;
              }
              if (c) {
                b = checkCellIntegrity(c, m);
              }
            }
            const bv = b !== null
              ? D.withFormula(D.concrete(b, 'boolean', loc), SMT.mkConst(b))
              : D.opaque([], 'Boolean', loc);
            acc = acc ? D.join(acc, bv) : bv;
          }
          return { state, value: acc || D.opaque([], 'Boolean', loc) };
        }
        case 'is': {
          const a = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const b = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const expandAtoms = (v) => {
            const out = [];
            for (const dv of D.disjunctVariants(v)) {
              if (!dv || dv.kind === D.V.BOTTOM) continue;
              if (dv.kind === D.V.ONE_OF && Array.isArray(dv.values)) {
                for (let i = 0; i < dv.values.length; i++) {
                  out.push(D.concrete(dv.values[i], typeof dv.values[i], loc));
                }
              } else {
                out.push(dv);
              }
            }
            return out;
          };
          const sameValueAtom = (x, y) => {
            if (x.kind === D.V.CONCRETE && y.kind === D.V.CONCRETE) {
              if (x.value !== null && typeof x.value === 'object' && x.value === y.value) {
                return null;
              }
              return Object.is(x.value, y.value);
            }
            if (x.kind === D.V.OBJECT && y.kind === D.V.OBJECT && x.objId && y.objId) {
              if (x.objId !== y.objId) return false;
              if (x.objId.startsWith('builtin:') ||
                  (x.typeName && x.typeName.startsWith('class:') && !x.objId.includes('@'))) {
                return true;
              }
              return null;
            }
            if (x.kind === D.V.CLOSURE && y.kind === D.V.CLOSURE &&
                x.functionId && y.functionId && x.functionId !== y.functionId) {
              return false;
            }
            const xSym = x.kind === D.V.OPAQUE && x.typeName === 'Symbol';
            const ySym = y.kind === D.V.OPAQUE && y.typeName === 'Symbol';
            if (xSym && ySym) {
              if (x.symbolName && y.symbolName && x.symbolName !== 'any' && y.symbolName !== 'any') {
                return x.symbolName === y.symbolName;
              }
              return null;
            }
            const checkConcreteVsOther = (c, o) => {
              const cv = c.value;
              if (o.kind === D.V.OBJECT || o.kind === D.V.CLOSURE ||
                  o.kind === D.V.BOUND_METHOD || o.kind === D.V.KEY_LIST) {
                return false;
              }
              if (o.kind === D.V.OPAQUE && o.typeName === 'Symbol') return false;
              if (o.kind === D.V.INTERVAL) {
                if (typeof cv !== 'number') return false;
                if (!Number.isNaN(cv) && (cv < o.lo || cv > o.hi)) return false;
                return null;
              }
              if (o.kind === D.V.STR_PATTERN) {
                if (typeof cv !== 'string') return false;
                if (o.prefix && !cv.startsWith(o.prefix)) return false;
                if (o.suffix && !cv.endsWith(o.suffix)) return false;
                return null;
              }
              if (o.kind === D.V.OPAQUE && o.typeName) {
                const tn = o.typeName;
                if (cv === null || cv === undefined) {
                  if (tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
                      tn === 'BigInt' || tn === 'Function' || tn.startsWith('Global')) {
                    return false;
                  }
                } else if (typeof cv === 'string' && tn !== 'String' && tn !== 'Object') {
                  if (tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Function') return false;
                } else if (typeof cv === 'number' && tn !== 'Number' && tn !== 'Object') {
                  if (tn === 'String' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Function') return false;
                } else if (typeof cv === 'boolean' && tn !== 'Boolean' && tn !== 'Object') {
                  if (tn === 'String' || tn === 'Number' || tn === 'BigInt' || tn === 'Function') return false;
                }
              }
              return null;
            };
            if (x.kind === D.V.CONCRETE) return checkConcreteVsOther(x, y);
            if (y.kind === D.V.CONCRETE) return checkConcreteVsOther(y, x);
            return null;
          };
          const aAtoms = expandAtoms(a);
          const bAtoms = expandAtoms(b);
          if (aAtoms.length > 0 && bAtoms.length > 0) {
            let sawTrue = false;
            let sawFalse = false;
            let undecidable = false;
            for (let ai = 0; ai < aAtoms.length && !undecidable; ai++) {
              for (let bi = 0; bi < bAtoms.length; bi++) {
                const r = sameValueAtom(aAtoms[ai], bAtoms[bi]);
                if (r === null) { undecidable = true; break; }
                if (r) sawTrue = true;
                else sawFalse = true;
                if (sawTrue && sawFalse) { undecidable = true; break; }
              }
            }
            if (!undecidable && (sawTrue !== sawFalse)) {
              return { state, value: D.withFormula(D.concrete(sawTrue, 'boolean', loc), SMT.mkConst(sawTrue)) };
            }
          }
          // When SameValue agrees with `===` (non-zero non-NaN numbers, strings,
          // booleans, null/undefined), attach the SMT equality formula so branch
          // refinement (`if (Object.is(location.hash, "safe"))`) stays precise.
          const isStrictEqSafeConc = (v) => !!(v && v.kind === D.V.CONCRETE &&
            (typeof v.value === 'string' || typeof v.value === 'boolean' ||
             v.value === null || v.value === undefined ||
             (typeof v.value === 'number' && v.value !== 0 && !Number.isNaN(v.value))));
          const fa = a && (a.formula || (isStrictEqSafeConc(a) ? SMT.mkConst(a.value) : null));
          const fb = b && (b.formula || (isStrictEqSafeConc(b) ? SMT.mkConst(b.value) : null));
          if (fa && fb && !fa.incompatible && !fb.incompatible &&
              (isStrictEqSafeConc(a) || isStrictEqSafeConc(b) ||
               (fa.sort === 'String' && fb.sort === 'String'))) {
            const eqF = SMT.mkCmp('===', fa, fb);
            if (eqF && !eqF.incompatible) {
              return { state, value: D.withFormula(D.opaque([], 'Boolean', loc), eqF) };
            }
          }
          return { state, value: D.opaque([], 'Boolean', loc) };
        }
        case 'getOwnPropertySymbols': {
          const arg = effectiveArgs.length > 0
            ? unwrapPromiseValue(effectiveArgs[0])
            : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = false;
          if (nullishKind === 'may') { anyMayThrow = true; state = markMayThrow(state); }
          // ECMA-262 built-in own Symbol properties on the 6 closed standard
          // prototypes and their constructors (none have @@toStringTag).
          const BUILTIN_PROTO_OWN_SYMS = {
            'builtin:Object.prototype': [],
            'builtin:Number.prototype': [],
            'builtin:Boolean.prototype': [],
            'builtin:Function.prototype': ['hasInstance'],
            'builtin:Array.prototype': ['iterator', 'unscopables'],
            'builtin:String.prototype': ['iterator'],
          };
          const GLOBAL_CTOR_OWN_SYMS = {
            GlobalObjectCtor: { cell: 'dom:global:Object', syms: [] },
            GlobalArrayCtor: { cell: 'dom:global:Array', syms: ['species'] },
            GlobalFunctionCtor: { cell: 'dom:global:Function', syms: [] },
            GlobalStringCtor: { cell: 'dom:global:String', syms: [] },
            GlobalNumber: { cell: 'dom:global:Number', syms: [] },
            GlobalBoolean: { cell: 'dom:global:Boolean', syms: [] },
          };
          const variants = D.disjunctVariants(arg);
          const seen = new Set();
          const syms = [];
          let unknownSyms = false;
          let minSymCount = Infinity;
          let maxSymCount = 0;
          let validVariants = 0;
          let firstNonEmptyKey = null;
          let distinctNonEmpty = false;
          const cwMayBeSym = (c) => {
            const cw = D.cellMeta(c, 'computedWrite');
            const cwk = D.cellMeta(c, 'computedWriteKey');
            if (!cw || cw.kind === D.V.BOTTOM) return false;
            const kvMayBeSym = (kv) => {
              if (!kv || kv.kind === D.V.BOTTOM) return false;
              if (kv.kind === D.V.TOP) return true;
              if (kv.kind === D.V.OPAQUE) {
                if (kv.typeName === 'Symbol') return true;
                if (!kv.typeName) {
                  if (kv.jsonDecoded) return false;
                  if (kv.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated)) return false;
                  return true;
                }
              }
              return false;
            };
            return !cwk || D.disjunctVariants(cwk).some(kvMayBeSym);
          };
          const addSymName = (k, vSeen) => {
            if (k === 'any') { unknownSyms = true; return false; }
            vSeen.add(k);
            if (!seen.has(k)) {
              seen.add(k);
              syms.push(Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: k })));
            }
            return true;
          };
          const collectCellSyms = (c, vSeen) => {
            if (!c) return true;
            if (c.kind === 'Proxy' || D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'anySymbol') || cwMayBeSym(c)) {
              unknownSyms = true;
              return false;
            }
            const maps = [c.symbols, c.symbolGetters, c.symbolSetters];
            for (let mi = 0; mi < maps.length; mi++) {
              const mp = maps[mi];
              if (!mp) continue;
              for (const k in mp) {
                if (!addSymName(k, vSeen)) return false;
              }
            }
            return true;
          };
          const noteVariantSet = (vSeen, vMin, vMax, isSubsets) => {
            if (vMin < minSymCount) minSymCount = vMin;
            if (vMax > maxSymCount) maxSymCount = vMax;
            if (isSubsets && vSeen.size > 1) distinctNonEmpty = true;
            if (vSeen.size > 0) {
              const sig = Array.from(vSeen).join('\0');
              if (firstNonEmptyKey === null) firstNonEmptyKey = sig;
              else if (firstNonEmptyKey !== sig) distinctNonEmpty = true;
            }
          };
          for (let vi = 0; vi < variants.length; vi++) {
            const v = variants[vi];
            if (!v || v.kind === D.V.BOTTOM) continue;
            if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) continue;
            validVariants++;
            if (v.kind === D.V.OBJECT && v.objId) {
              const c = D.overlayGet(state.heap, v.objId);
              const bpOwn = hasOwn(BUILTIN_PROTO_OWN_SYMS, v.objId) ? BUILTIN_PROTO_OWN_SYMS[v.objId] : null;
              if (bpOwn) {
                const vSeen = new Set();
                for (let bi = 0; bi < bpOwn.length; bi++) addSymName(bpOwn[bi], vSeen);
                if (c && !collectCellSyms(c, vSeen)) break;
                const hasDel = !!(c && D.cellMeta(c, 'hasDeletedProp'));
                noteVariantSet(vSeen, hasDel ? 0 : vSeen.size, vSeen.size, hasDel);
              } else {
                if (!c || !collectCellSyms(c, new Set())) {
                  if (!c) unknownSyms = true;
                  break;
                }
                const vSeen = new Set();
                collectCellSyms(c, vSeen);
                noteVariantSet(vSeen, vSeen.size, vSeen.size, false);
              }
            } else if (v.kind === D.V.CLOSURE) {
              const vSeen = new Set();
              if (v.fnCell) {
                const fc = D.overlayGet(state.heap, v.fnCell);
                if (fc && !collectCellSyms(fc, vSeen)) break;
              }
              noteVariantSet(vSeen, vSeen.size, vSeen.size, false);
            } else if (v.kind === D.V.BOUND_METHOD) {
              const bKey = 'dom:bound:' + (v.ownerType || '') + ':' + (v.namespaceName || '') + ':' + (v.methodName || '');
              const bc = state.heap ? D.overlayGet(state.heap, bKey) : null;
              const vSeen = new Set();
              if (bc && !collectCellSyms(bc, vSeen)) break;
              noteVariantSet(vSeen, vSeen.size, vSeen.size, false);
            } else if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
                       v.kind === D.V.STR_PATTERN ||
                       (v.kind === D.V.OPAQUE && (
                         (v.jsonDecoded && !(ctx && ctx.opaque.metaMutated)) ||
                         v.typeName === 'String' || v.typeName === 'Number' ||
                         v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol'
                       ))) {
              // ECMA-262 §20.1.2.11 + §25.5.1: boxed primitives and unmutated
              // JSON.parse values have no own Symbol-keyed properties.
              if (0 < minSymCount) minSymCount = 0;
            } else if (v.kind === D.V.OPAQUE && v.typeName && hasOwn(GLOBAL_CTOR_OWN_SYMS, v.typeName)) {
              const gSpec = GLOBAL_CTOR_OWN_SYMS[v.typeName];
              const gc = state.heap ? D.overlayGet(state.heap, gSpec.cell) : null;
              const vSeen = new Set();
              for (let bi = 0; bi < gSpec.syms.length; bi++) addSymName(gSpec.syms[bi], vSeen);
              if (gc && !collectCellSyms(gc, vSeen)) break;
              const hasDel = !!(gc && D.cellMeta(gc, 'hasDeletedProp'));
              noteVariantSet(vSeen, hasDel ? 0 : vSeen.size, vSeen.size, hasDel);
            } else if (v.kind === D.V.OPAQUE && v.jsonOrProto &&
                       !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated))) {
              // ECMA-262 closure of JSON values + standard built-in prototypes
              // and their constructors/methods. Own symbols are drawn only from
              // the candidate intrinsics (plain JSON objects/primitives have 0).
              const vSeen = new Set();
              const checkProtos = [];
              const checkGlobals = [];
              const tn = v.typeName;
              if (tn === 'Function') {
                checkProtos.push('builtin:Function.prototype');
                checkGlobals.push('GlobalObjectCtor', 'GlobalArrayCtor', 'GlobalFunctionCtor', 'GlobalStringCtor', 'GlobalNumber', 'GlobalBoolean');
              } else if (tn === 'Array') {
                checkProtos.push('builtin:Array.prototype');
              } else if (tn === 'Object') {
                checkProtos.push('builtin:Object.prototype', 'builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype');
                if (!v.notArray) checkProtos.push('builtin:Array.prototype');
              } else {
                checkProtos.push('builtin:Object.prototype', 'builtin:Function.prototype', 'builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype');
                if (!v.notArray) checkProtos.push('builtin:Array.prototype');
                checkGlobals.push('GlobalObjectCtor', 'GlobalArrayCtor', 'GlobalFunctionCtor', 'GlobalStringCtor', 'GlobalNumber', 'GlobalBoolean');
              }
              for (let pi = 0; pi < checkProtos.length; pi++) {
                const pid = checkProtos[pi];
                const bpOwn = BUILTIN_PROTO_OWN_SYMS[pid];
                for (let bi = 0; bi < bpOwn.length; bi++) addSymName(bpOwn[bi], vSeen);
                const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
                if (pc && !collectCellSyms(pc, vSeen)) break;
              }
              if (unknownSyms) break;
              for (let gi = 0; gi < checkGlobals.length; gi++) {
                const gSpec = GLOBAL_CTOR_OWN_SYMS[checkGlobals[gi]];
                for (let bi = 0; bi < gSpec.syms.length; bi++) addSymName(gSpec.syms[bi], vSeen);
                const gc = state.heap ? D.overlayGet(state.heap, gSpec.cell) : null;
                if (gc && !collectCellSyms(gc, vSeen)) break;
              }
              if (unknownSyms) break;
              noteVariantSet(vSeen, 0, vSeen.size, true);
            } else {
              unknownSyms = true;
              break;
            }
          }
          if (!unknownSyms && validVariants > 0) {
            if (syms.length === 0) {
              const res = allocArrayFromValues(ctx, state, instr, 'osym', [], 0, loc);
              return anyMayThrow ? { state: res.state, value: res.ref, mayThrow: true } : { state: res.state, value: res.ref };
            }
            if (!distinctNonEmpty && minSymCount === maxSymCount && minSymCount === syms.length) {
              const res = allocArrayFromValues(ctx, state, instr, 'osym', syms, syms.length, loc);
              return anyMayThrow ? { state: res.state, value: res.ref, mayThrow: true } : { state: res.state, value: res.ref };
            }
            const outElems = distinctNonEmpty
              ? new Array(maxSymCount).fill(D.joinMany(syms, ctx.typeDB))
              : syms;
            const ma = new Set();
            for (let si = minSymCount; si < outElems.length; si++) ma.add(String(si));
            const res = allocArrayFromValues(ctx, state, instr, 'osym', outElems, null, loc, {
              lengthVal: D.interval(minSymCount, maxSymCount, loc, undefined, true),
              maybeAbsentFields: ma,
              denseBounded: true,
            });
            return anyMayThrow ? { state: res.state, value: res.ref, mayThrow: true } : { state: res.state, value: res.ref };
          }
          const res = allocArrayFromValues(ctx, state, instr, 'osym', [], null, loc, {
            anyElem: D.opaque([], 'Symbol', loc),
          });
          return anyMayThrow ? { state: res.state, value: res.ref, mayThrow: true } : { state: res.state, value: res.ref };
        }
        case 'getOwnPropertyDescriptor': {
          const arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = false;
          if (nullishKind === 'may') { anyMayThrow = true; state = markMayThrow(state); }
          const keyVal = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
          const keyCands = isSymKey
            ? [keyVal.symbolName || 'any']
            : extractStringCandidates(keyVal);
          if (arg && arg.kind === D.V.OBJECT && arg.objId && keyCands.length === 1) {
            let c = D.overlayGet(state.heap, arg.objId);
            if (c && c.kind === 'Proxy') {
              const chain = resolveProxyChain(state, arg, 'getOwnPropertyDescriptor');
              if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
              if (chain.traps.length > 0 && chain.targets.length === 0) {
                let trapVal = null;
                for (const tr of chain.traps) {
                  const r = await invokeCalleeValue(
                    ctx, state, instr, tr.trap, tr.handler,
                    [tr.target, keyVal || D.concrete(keyCands[0], 'string', loc)], loc
                  );
                  state = r.state;
                  trapVal = trapVal ? D.join(trapVal, r.value, ctx.typeDB) : r.value;
                }
                return { state, value: trapVal || D.opaque([], 'Object', loc), mayThrow: anyMayThrow };
              }
              const nextTgt = chain.targets[0];
              c = (nextTgt && nextTgt.kind === D.V.OBJECT && nextTgt.objId)
                ? D.overlayGet(state.heap, nextTgt.objId)
                : null;
            }
            if (c) {
              const bd = buildDescriptorObj(ctx, state, instr, c, keyCands[0], 'gopd', loc, isSymKey);
              if (!(bd.value && bd.value.kind === D.V.CONCRETE && bd.value.value === undefined &&
                    typeof arg.objId === 'string' && arg.objId.startsWith('builtin:'))) {
                return anyMayThrow ? { state: bd.state, value: bd.value, mayThrow: true } : bd;
              }
            }
          }
          // ECMA-262 §20.1.2.8 & §B.2.2.1: own properties written onto materialized
          // `dom:global:<Name>` cells and built-in descriptors on built-in prototypes
          // (`Function.prototype.call`, `Array.prototype.slice`,
          // `Object.prototype.__proto__`, ...) and Global* namespaces.
          if (keyCands.length === 1 && ctx.typeDB && ctx.typeDB.types && arg &&
              ((arg.kind === D.V.OBJECT && typeof arg.objId === 'string' && arg.objId.startsWith('builtin:') && arg.typeName) ||
               (arg.kind === D.V.OPAQUE && typeof arg.typeName === 'string' && arg.typeName.startsWith('Global')))) {
            const ks = keyCands[0];
            if (arg.kind === D.V.OPAQUE) {
              const bName = TDB.builtinNameOf(ctx.typeDB, arg);
              const gc = (bName && state && state.heap) ? D.overlayGet(state.heap, 'dom:global:' + bName) : null;
              if (gc) {
                const hasOwnEntry = isSymKey
                  ? !!((gc.symbols && hasOwn(gc.symbols, ks)) ||
                       (gc.symbolGetters && hasOwn(gc.symbolGetters, ks)) ||
                       (gc.symbolSetters && hasOwn(gc.symbolSetters, ks)))
                  : !!((gc.fields && hasOwn(gc.fields, ks)) ||
                       (gc.getters && hasOwn(gc.getters, ks)) ||
                       (gc.setters && hasOwn(gc.setters, ks)));
                if (hasOwnEntry) {
                  const bd = buildDescriptorObj(ctx, state, instr, gc, ks, 'gopd', loc, isSymKey);
                  return anyMayThrow ? { state: bd.state, value: bd.value, mayThrow: true } : bd;
                }
              }
            }
            if (!isSymKey) {
              if (arg.kind === D.V.OBJECT && arg.objId === 'builtin:Object.prototype' && ks === '__proto__') {
                const pc = D.overlayGet(state.heap, arg.objId);
                if (!(pc && D.cellMeta(pc, 'hasDeletedProp'))) {
                  const dId = siteObjId(ctx, state, instr, 'gopdp');
                  const df = Object.create(null);
                  df.get = D.boundMethod('Object', '__getProto__', loc);
                  df.set = D.boundMethod('Object', '__setProto__', loc);
                  df.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                  df.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                  const dCell = Object.freeze({
                    kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
                  });
                  state = replaceHeapCell(state, dId, dCell, false);
                  return { state, value: D.objectRef(dId, 'Object', loc), mayThrow: anyMayThrow };
                }
              }
              const tDesc = ctx.typeDB.types[arg.typeName];
              if (arg.kind === D.V.OPAQUE && ks === 'prototype') {
                const bName = TDB.builtinNameOf(ctx.typeDB, arg);
                const gc = (bName && state && state.heap) ? D.overlayGet(state.heap, 'dom:global:' + bName) : null;
                if (tDesc && tDesc.noPrototype) {
                  if (!gc || (!D.cellMeta(gc, 'computedWrite') && !D.cellMeta(gc, 'any') && !D.cellMeta(gc, 'opaqueSource'))) {
                    return { state, value: D.concrete(undefined, undefined, loc), mayThrow: anyMayThrow };
                  }
                } else {
                  const instType = builtinInstanceTypeOfCtor(ctx.typeDB, arg);
                  if (instType) {
                    const dId = siteObjId(ctx, state, instr, 'gopdb');
                    const df = Object.create(null);
                    df.value = D.objectRef(builtinProtoId(instType), instType, loc);
                    df.writable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                    df.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                    df.configurable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                    const dCell = Object.freeze({
                      kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
                    });
                    state = replaceHeapCell(state, dId, dCell, false);
                    return { state, value: D.objectRef(dId, 'Object', loc), mayThrow: anyMayThrow };
                  }
                }
              }
              if (tDesc && tDesc.methods && hasOwn(tDesc.methods, ks)) {
                const dId = siteObjId(ctx, state, instr, 'gopdb');
                const df = Object.create(null);
                df.value = D.boundMethod(arg.typeName, ks, loc);
                df.writable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                df.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                df.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                const dCell = Object.freeze({
                  kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
                });
                state = replaceHeapCell(state, dId, dCell, false);
                return { state, value: D.objectRef(dId, 'Object', loc), mayThrow: anyMayThrow };
              }
            }
          }
          // ECMA-262 §20.1.2.8: dynamic key or multi-variant receiver.
          // Construct a sound descriptor carrying receiver values, accessors,
          // taint labels, and `jsonDecoded` provenance instead of returning an
          // untainted `Opaque('Object')`.
          const dynVars = D.disjunctVariants(arg);
          let descValJoin = null;
          let descGetJoin = null;
          let descSetJoin = null;
          let anyHasGet = false;
          let anyHasSet = false;
          let allJsonData = dynVars.length > 0;
          let anyUnresolved = false;
          let protoAccessorRef = null;
          let descLabels = D.EMPTY_LABELS;
          const descChain = [];
          const addChain = (ids) => {
            if (!ids) return;
            for (let ci = 0; ci < ids.length; ci++) {
              if (descChain.indexOf(ids[ci]) < 0) descChain.push(ids[ci]);
            }
          };
          const keyCanMatchProto = !isSymKey && (!keyVal || !(
            keyVal.kind === D.V.INTERVAL ||
            (keyVal.kind === D.V.CONCRETE && String(keyVal.value) !== '__proto__') ||
            (keyVal.kind === D.V.ONE_OF && Array.isArray(keyVal.values) &&
              !keyVal.values.some(v => String(v) === '__proto__')) ||
            (keyVal.sanitizedFor && (keyVal.sanitizedFor.has('!__proto__') || keyVal.sanitizedFor.has('num')))
          ));
          for (let di = 0; di < dynVars.length; di++) {
            const dv = dynVars[di];
            if (!dv || dv.kind === D.V.BOTTOM) continue;
            if (dv.kind === D.V.CONCRETE && (dv.value === null || dv.value === undefined)) continue;
            if (dv.kind === D.V.OPAQUE && dv.jsonDecoded && !ctx.opaque.metaMutated &&
                (!ctx.opaque.jsonPropMutated || !ctx.opaque.jsonOrProtoMutated)) {
              if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
              addChain(dv.assumptionIds);
              let jv = D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], null, loc, dv.labels);
              jv = Object.freeze(Object.assign({}, jv, !ctx.opaque.jsonPropMutated ? { jsonDecoded: true } : { jsonOrProto: true }));
              descValJoin = descValJoin ? D.join(descValJoin, jv, ctx.typeDB) : jv;
              continue;
            }
            allJsonData = false;
            if (dv.kind === D.V.OBJECT && dv.objId) {
              const dc = D.overlayGet(state.heap, dv.objId);
              if (dv.objId === 'builtin:Object.prototype' && keyCanMatchProto &&
                  !(dc && D.cellMeta(dc, 'hasDeletedProp'))) {
                if (!protoAccessorRef) {
                  const pId = siteObjId(ctx, state, instr, 'gopdp');
                  const pf = Object.create(null);
                  pf.get = D.boundMethod('Object', '__getProto__', loc);
                  pf.set = D.boundMethod('Object', '__setProto__', loc);
                  pf.enumerable = D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false));
                  pf.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                  const pCell = Object.freeze({
                    kind: 'Object', fields: Object.freeze(pf), typeName: 'Object', origin: loc,
                  });
                  state = replaceHeapCell(state, pId, pCell, false);
                  protoAccessorRef = D.objectRef(pId, 'Object', loc);
                }
              }
              if (dc && dc.kind === 'Proxy') {
                const chain = resolveProxyChain(state, dv, 'getOwnPropertyDescriptor');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (chain.revoked) { anyMayThrow = true; state = markMayThrow(state); }
                for (const tr of chain.traps) {
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, keyVal], loc);
                  state = r.state;
                }
                anyUnresolved = true;
                continue;
              }
              if (dc) {
                const valMap = isSymKey ? dc.symbols : dc.fields;
                if (valMap) {
                  for (const fk in valMap) {
                    const fv = valMap[fk];
                    if (fv && fv.kind !== D.V.BOTTOM) {
                      descValJoin = descValJoin ? D.join(descValJoin, fv, ctx.typeDB) : fv;
                    }
                  }
                }
                const cw = !isSymKey ? D.cellMeta(dc, 'computedWrite') : null;
                if (cw && cw.kind !== D.V.BOTTOM) {
                  descValJoin = descValJoin ? D.join(descValJoin, cw, ctx.typeDB) : cw;
                }
                const anyV = !isSymKey ? D.cellMeta(dc, 'any') : null;
                if (anyV && anyV.kind !== D.V.BOTTOM) {
                  descValJoin = descValJoin ? D.join(descValJoin, anyV, ctx.typeDB) : anyV;
                }
                const os = !isSymKey ? D.cellMeta(dc, 'opaqueSource') : null;
                if (os && os.kind !== D.V.BOTTOM) {
                  const osVal = D.opaque(os.assumptionIds ? os.assumptionIds.slice() : [], null, loc, os.labels);
                  descValJoin = descValJoin ? D.join(descValJoin, osVal, ctx.typeDB) : osVal;
                }
                const gm = isSymKey ? dc.symbolGetters : dc.getters;
                if (gm) {
                  for (const gk in gm) {
                    anyHasGet = true;
                    descGetJoin = descGetJoin ? D.join(descGetJoin, gm[gk], ctx.typeDB) : gm[gk];
                  }
                }
                const sm = isSymKey ? dc.symbolSetters : dc.setters;
                if (sm) {
                  for (const sk in sm) {
                    anyHasSet = true;
                    descSetJoin = descSetJoin ? D.join(descSetJoin, sm[sk], ctx.typeDB) : sm[sk];
                  }
                }
                if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
                addChain(dv.assumptionIds);
                continue;
              }
              if (dv.objId === 'builtin:Object.prototype') {
                // Unmaterialized Object.prototype: may match __proto__ accessor,
                // standard own methods, or absent (undefined).
                continue;
              }
            }
            if (dv.kind === D.V.OPAQUE) {
              if (dv.labels && dv.labels.size > 0) descLabels = mergeLabelSets(descLabels, dv.labels);
              addChain(dv.assumptionIds);
              if (typeof dv.typeName === 'string' && dv.typeName.startsWith('Global') && ctx.typeDB && state.heap) {
                const bNameG = TDB.builtinNameOf(ctx.typeDB, dv);
                if (bNameG && D.overlayGet(state.heap, 'dom:global:' + bNameG)) {
                  const gReached = collectReachableHeapTaint(state, [D.objectRef('dom:global:' + bNameG, 'Object', loc)]);
                  if (gReached.labels && gReached.labels.size > 0) descLabels = mergeLabelSets(descLabels, gReached.labels);
                  addChain(gReached.chainIds);
                }
              }
              const ov = D.opaque(dv.assumptionIds ? dv.assumptionIds.slice() : [], null, loc, dv.labels);
              descValJoin = descValJoin ? D.join(descValJoin, ov, ctx.typeDB) : ov;
              anyUnresolved = true;
              continue;
            }
            anyUnresolved = true;
          }
          if (!anyUnresolved && (descValJoin || anyHasGet || anyHasSet || protoAccessorRef)) {
            let outVal = null;
            if (descValJoin || anyHasGet || anyHasSet) {
              const dId = siteObjId(ctx, state, instr, 'gopdd');
              const df = Object.create(null);
              if (allJsonData) {
                df.value = descValJoin;
                df.writable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                df.enumerable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
                df.configurable = D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true));
              } else {
                if (descValJoin) {
                  df.value = (anyHasGet || anyHasSet)
                    ? D.join(descValJoin, D.concrete(undefined, undefined, loc), ctx.typeDB)
                    : descValJoin;
                  df.writable = D.opaque([], 'Boolean', loc);
                }
                if (anyHasGet) df.get = D.join(descGetJoin, D.concrete(undefined, undefined, loc), ctx.typeDB);
                if (anyHasSet) df.set = D.join(descSetJoin, D.concrete(undefined, undefined, loc), ctx.typeDB);
                df.enumerable = D.opaque([], 'Boolean', loc);
                df.configurable = D.opaque([], 'Boolean', loc);
              }
              const dCell = Object.freeze({
                kind: 'Object', fields: Object.freeze(df), typeName: 'Object', origin: loc,
              });
              state = replaceHeapCell(state, dId, dCell, false);
              outVal = D.objectRef(dId, 'Object', loc);
            }
            if (protoAccessorRef) {
              outVal = outVal ? D.join(outVal, protoAccessorRef, ctx.typeDB) : protoAccessorRef;
              outVal = D.join(outVal, D.concrete(undefined, undefined, loc), ctx.typeDB);
            }
            return { state, value: outVal, mayThrow: anyMayThrow };
          }
          const reached = collectReachableHeapTaint(state, [arg]);
          if (reached.labels && reached.labels.size > 0) descLabels = mergeLabelSets(descLabels, reached.labels);
          addChain(reached.chainIds);
          let fallbackDesc = D.opaque(descChain, 'Object', loc, descLabels);
          if (protoAccessorRef) {
            fallbackDesc = D.join(fallbackDesc, protoAccessorRef, ctx.typeDB);
          }
          return { state, value: fallbackDesc, mayThrow: anyMayThrow };
        }
        case 'getOwnPropertyDescriptors': {
          const arg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const nullishKind = classifyNullishThrow(arg);
          if (nullishKind === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (nullishKind === 'may') state = markMayThrow(state);
          const variants = arg ? D.disjunctVariants(arg).filter(v => !isDefNullish(v)) : [];
          const cid = (variants.length === 1 && variants[0].kind === D.V.OBJECT && variants[0].objId)
            ? variants[0].objId
            : ((variants.length === 1 && variants[0].kind === D.V.CLOSURE && variants[0].fnCell)
              ? variants[0].fnCell : null);
          if (cid) {
            let c = D.overlayGet(state.heap, cid);
            if (c && c.kind === 'Proxy') {
              const origProxy = variants[0];
              const ownChain = resolveProxyChain(state, origProxy, 'ownKeys');
              if (ownChain.revoked && ownChain.traps.length === 0 && ownChain.targets.length === 0) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (ownChain.revoked) state = markMayThrow(state);
              const descChain = resolveProxyChain(state, origProxy, 'getOwnPropertyDescriptor');
              const outFields = Object.create(null);
              let outSymbols = null;
              let dIdx = 0;
              const seenKeys = new Set();
              const addDescForKey = async (kStr, isSym, rawKeyVal) => {
                if (seenKeys.has((isSym ? 'S:' : 'P:') + kStr)) return;
                seenKeys.add((isSym ? 'S:' : 'P:') + kStr);
                let dVal = null;
                for (const tr of descChain.traps) {
                  const trapKey = rawKeyVal || (isSym
                    ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: kStr }))
                    : D.concrete(kStr, 'string', loc));
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, trapKey], loc);
                  state = r.state;
                  dVal = dVal ? D.join(dVal, r.value, ctx.typeDB) : r.value;
                }
                for (const pt of descChain.targets) {
                  const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGet(state.heap, pt.objId) : null;
                  if (ptc) {
                    const bd = buildDescriptorObj(ctx, state, instr, ptc, kStr, 'gpd' + (dIdx++), loc, isSym);
                    state = bd.state;
                    dVal = dVal ? D.join(dVal, bd.value, ctx.typeDB) : bd.value;
                  }
                }
                if (dVal && !(dVal.kind === D.V.CONCRETE && dVal.value === undefined)) {
                  if (isSym) {
                    if (!outSymbols) outSymbols = Object.create(null);
                    outSymbols[kStr] = dVal;
                  } else {
                    outFields[kStr] = dVal;
                  }
                }
              };
              if (ownChain.traps.length > 0 && ownChain.targets.length === 0) {
                for (const tr of ownChain.traps) {
                  const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                  state = r.state;
                  for (const kv of D.disjunctVariants(r.value)) {
                    if (kv && kv.kind === D.V.OBJECT && kv.objId) {
                      const kc = D.overlayGet(state.heap, kv.objId);
                      if (kc && isArrayCell(kv, kc)) {
                        const info = inspectArrayCell(kc);
                        const len = info.exactLen !== null ? info.exactLen : info.numKeys.length;
                        for (let ki = 0; ki < len; ki++) {
                          const el = info.fields[String(ki)];
                          if (!el) continue;
                          if (el.kind === D.V.OPAQUE && el.typeName === 'Symbol') {
                            await addDescForKey(el.symbolName || 'any', true, el);
                          } else {
                            for (const ks of extractStringCandidates(el)) {
                              await addDescForKey(ks, false, el);
                            }
                          }
                        }
                      }
                    }
                  }
                }
              } else {
                for (const pt of ownChain.targets) {
                  const ptc = (pt && pt.kind === D.V.OBJECT && pt.objId) ? D.overlayGet(state.heap, pt.objId) : null;
                  if (!ptc) continue;
                  for (const mp of [ptc.fields, ptc.getters, ptc.setters]) {
                    if (mp) for (const k in mp) await addDescForKey(k, false, null);
                  }
                  for (const mp of [ptc.symbols, ptc.symbolGetters, ptc.symbolSetters]) {
                    if (mp) for (const k in mp) await addDescForKey(k, true, null);
                  }
                }
              }
              const resId = siteObjId(ctx, state, instr, 'gpds');
              const resCellObj = {
                kind: 'Object',
                fields: Object.freeze(outFields),
                typeName: 'Object',
                origin: loc,
              };
              if (outSymbols) resCellObj.symbols = Object.freeze(outSymbols);
              state = replaceHeapCell(state, resId, Object.freeze(resCellObj), false);
              return { state, value: D.objectRef(resId, 'Object', loc) };
            }
            if (c) {
              const outFields = Object.create(null);
              let outSymbols = null;
              let dIdx = 0;
              const seenKeys = new Set();
              const addStringKeys = (mp) => {
                if (!mp) return;
                for (const k in mp) {
                  if (seenKeys.has(k)) continue;
                  seenKeys.add(k);
                  const bd = buildDescriptorObj(ctx, state, instr, c, k, 'gpd' + (dIdx++), loc, false);
                  state = bd.state;
                  outFields[k] = bd.value;
                }
              };
              addStringKeys(c.fields);
              addStringKeys(c.getters);
              addStringKeys(c.setters);
              const seenSyms = new Set();
              const addSymKeys = (mp) => {
                if (!mp) return;
                for (const k in mp) {
                  if (seenSyms.has(k)) continue;
                  seenSyms.add(k);
                  const bd = buildDescriptorObj(ctx, state, instr, c, k, 'gpd' + (dIdx++), loc, true);
                  state = bd.state;
                  if (!outSymbols) outSymbols = Object.create(null);
                  outSymbols[k] = bd.value;
                }
              };
              addSymKeys(c.symbols);
              addSymKeys(c.symbolGetters);
              addSymKeys(c.symbolSetters);
              const resId = siteObjId(ctx, state, instr, 'gpds');
              const resCellObj = {
                kind: 'Object',
                fields: Object.freeze(outFields),
                typeName: 'Object',
                origin: loc,
              };
              if (outSymbols) resCellObj.symbols = Object.freeze(outSymbols);
              const resCell = Object.freeze(resCellObj);
              state = replaceHeapCell(state, resId, resCell, false);
              return { state, value: D.objectRef(resId, 'Object', loc) };
            }
          }
          return { state, value: D.opaque([], 'Object', loc) };
        }
        case 'defineProperty': {
          const target = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const keyVal = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const descVal = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : D.concrete(undefined, undefined, loc);
          const tgtNonObj = classifyNonObjectThrow(target);
          if (tgtNonObj === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const descNonObj = classifyNonObjectThrow(descVal);
          if (descNonObj === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = (tgtNonObj === 'may' || descNonObj === 'may');
          if (anyMayThrow) state = markMayThrow(state);
          const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
          const keyCands = isSymKey
            ? [keyVal.symbolName || 'any']
            : extractStringCandidates(keyVal);
          const hasDynamicKey = !isSymKey && (keyCands.length === 0 ||
            D.disjunctVariants(keyVal).some(v => v && v.kind !== D.V.BOTTOM && extractStringCandidates(v).length === 0));
          const targetVariants = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
          if (targetVariants.length > 0 && keyCands.length > 0) {
            const w = hasDynamicKey || targetVariants.length > 1 || keyCands.length > 1;
            for (const ks of keyCands) {
              for (const tgt of targetVariants) {
                state = await definePropertyOnTarget(ctx, state, instr, tgt, ks, descVal, loc, w, isSymKey);
                if (D.isDefiniteThrow(state)) {
                  return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                }
              }
            }
          }
          if (hasDynamicKey && targetVariants.length > 0) {
            state = await defineDynamicPropOnTargets(ctx, state, instr, targetVariants, keyVal, descVal, loc);
          }
          const outTgt = targetVariants.length === 1 ? targetVariants[0] : (targetVariants.length > 1 ? D.disjunct(targetVariants, loc) : target);
          return { state, value: outTgt, mayThrow: anyMayThrow };
        }
        case 'defineProperties': {
          const target = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const propsObj = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
          const tgtNonObj = classifyNonObjectThrow(target);
          if (tgtNonObj === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const propsNullish = classifyNullishThrow(propsObj);
          if (propsNullish === 'definite') {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          let anyMayThrow = (tgtNonObj === 'may' || propsNullish === 'may');
          if (anyMayThrow) state = markMayThrow(state);
          const targetVariants = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
          if (propsObj && propsObj.kind === D.V.OBJECT && propsObj.objId) {
            const pc = D.overlayGet(state.heap, propsObj.objId);
            const w = targetVariants.length > 1;
            if (pc) {
              const ownRes = await enumerableOwnEntries(ctx, state, propsObj, pc, loc, { includeSymbols: true });
              state = ownRes.state;
              if (ownRes.revoked) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              for (let ei = 0; ei < ownRes.entries.length; ei++) {
                const ent = ownRes.entries[ei];
                const descVal = unwrapPromiseValue(ent.value);
                for (const tgt of targetVariants) {
                  state = await definePropertyOnTarget(ctx, state, instr, tgt, ent.key, descVal, loc, w, !!ent.isSymbol);
                  if (D.isDefiniteThrow(state)) {
                    return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                  }
                }
              }
            }
          }
          const outTgt = targetVariants.length === 1 ? targetVariants[0] : (targetVariants.length > 1 ? D.disjunct(targetVariants, loc) : target);
          return { state, value: outTgt, mayThrow: anyMayThrow };
        }
        case 'groupBy': {
          const itemsArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
          const cb = effectiveArgs.length >= 2 ? effectiveArgs[1] : D.concrete(undefined, undefined, loc);
          const isDefNonIterableGb = (v) => {
            if (!v || v.kind === D.V.BOTTOM) return true;
            if (v.kind === D.V.CONCRETE) return typeof v.value !== 'string';
            if (v.kind === D.V.INTERVAL || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) return true;
            if (v.kind === D.V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol')) return true;
            return false;
          };
          const itemVars = itemsArg ? D.disjunctVariants(itemsArg) : [];
          if (itemVars.length === 0 || itemVars.every(isDefNonIterableGb)) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const cbVars = cb ? D.disjunctVariants(cb) : [];
          const cbCanBeCallable = cbVars.some(v => v && (isCallableValue(ctx, v) ||
            (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Object' || v.typeName === 'any' || v.typeName === 'unknown' || v.typeName === 'Function')) ||
            (v.kind === D.V.OBJECT && v.objId && (() => { const c = D.overlayGet(state.heap, v.objId); return !!(c && c.kind === 'Proxy'); })())));
          if (!cbCanBeCallable) {
            return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const objId = siteObjId(ctx, state, instr, 'ogb');
          const fields = Object.create(null);
          let meta = null;
          const groupBuckets = new Map();
          const addBucket = (kStr, elem) => {
            let arr = groupBuckets.get(kStr);
            if (!arr) { arr = []; groupBuckets.set(kStr, arr); }
            arr.push(elem);
          };
          let dynamicElems = null;
          let iterExact = true;
          const processOne = async (elem, idxVal) => {
            if (cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
              const r = await invokeCalleeValue(ctx, state, instr, cb, D.concrete(undefined, undefined, loc), [elem, idxVal], loc);
              state = r.state;
              const kc = extractStringCandidates(r.value);
              if (kc.length === 1) addBucket(kc[0], elem);
              else dynamicElems = dynamicElems ? D.join(dynamicElems, elem) : elem;
            } else {
              dynamicElems = dynamicElems ? D.join(dynamicElems, elem) : elem;
            }
          };
          if (itemsArg && itemsArg.kind === D.V.CONCRETE && typeof itemsArg.value === 'string') {
            const chars = Array.from(itemsArg.value);
            for (let i = 0; i < chars.length; i++) {
              let ch = D.withFormula(D.concrete(chars[i], 'string', loc, itemsArg.labels), SMT.mkConst(chars[i]));
              if (itemsArg.assumptionIds && itemsArg.assumptionIds.length > 0) ch = D.withAssumptionIds(ch, itemsArg.assumptionIds);
              await processOne(ch, D.concrete(i, 'number', loc));
            }
          } else if (itemsArg && itemsArg.kind === D.V.OBJECT && itemsArg.objId) {
            const ic = D.overlayGet(state.heap, itemsArg.objId);
            if (ic && isArrayCell(itemsArg, ic)) {
              const info = inspectArrayCell(ic);
              if (info.exactLen !== null) {
                for (let i = 0; i < info.exactLen; i++) {
                  const elem = hasOwn(info.fields, String(i)) ? info.fields[String(i)] : D.concrete(undefined, undefined, loc);
                  await processOne(elem, D.concrete(i, 'number', loc));
                }
              } else {
                iterExact = false;
                if (info.joinedElems) {
                  await processOne(info.joinedElems, D.interval(0, Infinity, loc, undefined, true));
                }
              }
            } else if (ic) {
              let iterItems = null;
              let subExact = false;
              if (isSetCell(itemsArg, ic) || isGeneratorCell(itemsArg, ic)) {
                const se = collectSetElements(ic);
                iterItems = se.items;
                subExact = se.exact;
              } else if (isMapCell(itemsArg, ic)) {
                const me = collectMapEntries(ic, loc);
                subExact = !me.hasDynamic;
                iterItems = [];
                for (let i = 0; i < me.entries.length; i++) {
                  const pair = allocArrayFromValues(ctx, state, instr, 'ogbm' + i, [me.entries[i].key, me.entries[i].val], 2, loc);
                  state = pair.state;
                  iterItems.push(pair.ref);
                }
              } else {
                const customIt = await materializeCustomIterable(ctx, state, instr, itemsArg, false, loc);
                if (customIt) {
                  state = customIt.state;
                  iterItems = customIt.items;
                  subExact = customIt.exact;
                }
              }
              if (!subExact) iterExact = false;
              if (iterItems) {
                for (let i = 0; i < iterItems.length; i++) {
                  const elem = iterItems[i];
                  const idxVal = subExact ? D.concrete(i, 'number', loc) : D.interval(0, Infinity, loc, undefined, true);
                  await processOne(elem, idxVal);
                }
              }
            }
          } else if (itemsArg && (itemsArg.kind === D.V.OPAQUE || itemsArg.kind === D.V.TOP || itemsArg.kind === D.V.DISJUNCT)) {
            iterExact = false;
            const elem = (itemsArg.formula && itemsArg.formula.symName && itemsArg.labels && itemsArg.labels.size > 0)
              ? propLookupForVariant(ctx, state, itemsArg, { propName: '0' }, loc)
              : D.opaque(itemsArg.assumptionIds || [], null, loc, itemsArg.labels);
            await processOne(elem, D.interval(0, Infinity, loc, undefined, true));
          }
          let bIdx = 0;
          const bucketExact = iterExact && !dynamicElems;
          for (const [kStr, elems] of groupBuckets.entries()) {
            const finalElems = dynamicElems ? elems.concat([dynamicElems]) : elems;
            const arr = allocArrayFromValues(ctx, state, instr, 'ogba' + (bIdx++), finalElems, bucketExact ? finalElems.length : null, loc);
            state = arr.state;
            fields[kStr] = arr.ref;
          }
          if (dynamicElems) {
            const dArr = allocArrayFromValues(ctx, state, instr, 'ogbd', [dynamicElems], null, loc);
            state = dArr.state;
            meta = Object.create(null);
            meta.any = dArr.ref;
          }
          const cellObj = {
            kind: 'Object', fields: Object.freeze(fields), typeName: null, origin: loc,
            proto: null, nullProto: true,
          };
          if (meta) cellObj.meta = Object.freeze(meta);
          state = writeHeapCell(state, objId, Object.freeze(cellObj));
          const reached = collectReachableHeapTaint(state, itemsArg ? [itemsArg] : []);
          let ref = D.objectRef(objId, null, loc);
          if (reached.labels.size > 0) ref = D.withLabels(ref, reached.labels);
          if (reached.chainIds.length > 0) ref = D.withAssumptionIds(ref, reached.chainIds);
          return { state, value: ref };
        }
        default:
          break;
      }
    }

    if (tvBuiltin === 'Proxy' && m === 'revocable') {
      const pTarget = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(undefined, undefined, loc);
      const pHandler = unwrapPromiseValue(effectiveArgs[1]) || D.concrete(undefined, undefined, loc);
      const proxyId = siteObjId(ctx, state, instr, 'prxp');
      const pMeta = Object.create(null);
      pMeta.proxyTarget = pTarget;
      pMeta.proxyHandler = pHandler;
      state = writeHeapCell(state, proxyId, Object.freeze({
        kind: 'Proxy',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze(pMeta),
        typeName: pTarget.typeName || null,
        origin: loc,
      }));
      if (ctx) ctx.tamper.accessorSlotKeysWildcard = true;
      let proxyRef = D.objectRef(proxyId, pTarget.typeName || null, loc);
      if (pTarget.labels && pTarget.labels.size > 0) proxyRef = D.withLabels(proxyRef, pTarget.labels);
      if (pTarget.assumptionIds && pTarget.assumptionIds.length > 0) proxyRef = D.withAssumptionIds(proxyRef, pTarget.assumptionIds);
      const wrapId = siteObjId(ctx, state, instr, 'prxr');
      const wFields = Object.create(null);
      wFields.proxy = proxyRef;
      wFields.revoke = Object.freeze(Object.assign({}, D.opaque([], 'Function', loc), {
        _proxyRevokeTarget: proxyId,
      }));
      state = writeHeapCell(state, wrapId, Object.freeze({
        kind: 'Object', fields: Object.freeze(wFields), typeName: null, origin: loc,
      }));
      return { state, value: D.objectRef(wrapId, null, loc) };
    }

    // --- 4b. Reflect static methods ---
    if (tvBuiltin === 'Reflect') {
      if (m === 'get' || m === 'set' || m === 'has' || m === 'ownKeys' ||
          m === 'defineProperty' || m === 'deleteProperty' ||
          m === 'getOwnPropertyDescriptor' || m === 'getPrototypeOf' ||
          m === 'setPrototypeOf' || m === 'isExtensible' || m === 'preventExtensions') {
        const rawTgt = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
        const tgtNonObj = classifyNonObjectThrow(rawTgt);
        if (tgtNonObj === 'definite') {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (tgtNonObj === 'may') state = markMayThrow(state);
      }
      if (m === 'get') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = unwrapPromiseValue(effectiveArgs[1]);
        const hasReceiver = effectiveArgs.length >= 3;
        const receiverVal = hasReceiver ? unwrapPromiseValue(effectiveArgs[2]) : target;
        if (!target || target.kind === D.V.BOTTOM) {
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
        const keyCands = isSymKey
          ? [keyVal.symbolName || 'any']
          : extractStringCandidates(keyVal);
        if (keyCands.length > 0) {
          let joined = null;
          const accNs = isSymKey ? 'symbol' : 'field';
          for (const ks of keyCands) {
            const lookupInstr = isSymKey ? { propName: ks, propKind: 'symbol' } : { propName: ks };
            const readOne = async (tgtObj, rcv) => {
              const getters = accessorClosures(state, tgtObj, 'get', ks, accNs);
              if (getters.length > 0) {
                let gOut = null;
                for (let gi = 0; gi < getters.length; gi++) {
                  const r = await invokeCalleeValue(ctx, state, instr, getters[gi], rcv, [], loc);
                  state = r.state;
                  if (r.value && r.value.kind !== D.V.BOTTOM) {
                    gOut = gOut ? D.join(gOut, r.value, ctx.typeDB) : r.value;
                  }
                }
                return gOut || D.concrete(undefined, undefined, loc);
              }
              return propLookupForVariant(ctx, state, tgtObj, lookupInstr, loc);
            };
            for (const tgt of D.disjunctVariants(target)) {
              if (isDefPrimitive(tgt)) continue;
              const effRcv = hasReceiver ? receiverVal : tgt;
              if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
                const tc = D.overlayGet(state.heap, tgt.objId);
                if (tc && tc.kind === 'Proxy') {
                  const chain = resolveProxyChain(state, tgt, 'get');
                  if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                    return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                  }
                  if (chain.revoked) state = markMayThrow(state);
                  for (const tr of chain.traps) {
                    const trapRcv = hasReceiver ? receiverVal : tr.proxy;
                    const trapKey = isSymKey ? keyVal : D.concrete(ks, 'string', loc);
                    const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler,
                      [tr.target, trapKey, trapRcv], loc);
                    state = r.state;
                    joined = joined ? D.join(joined, r.value, ctx.typeDB) : r.value;
                  }
                  for (const pt of chain.targets) {
                    const pv = await readOne(pt, effRcv);
                    joined = joined ? D.join(joined, pv, ctx.typeDB) : pv;
                  }
                  continue;
                }
              }
              const v = await readOne(tgt, effRcv);
              joined = joined ? D.join(joined, v, ctx.typeDB) : v;
            }
          }
          return { state, value: joined || D.concrete(undefined, undefined, loc) };
        }
        const reached = collectReachableHeapTaint(state, [target]);
        return { state, value: D.opaque(reached.chainIds, null, loc, reached.labels) };
      }
      if (m === 'set') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = unwrapPromiseValue(effectiveArgs[1]);
        const val = effectiveArgs[2] || D.concrete(undefined, undefined, loc);
        const receiver = effectiveArgs.length >= 4 ? unwrapPromiseValue(effectiveArgs[3]) : undefined;
        const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
        const keyCands = isSymKey
          ? [keyVal.symbolName || 'any']
          : extractStringCandidates(keyVal);
        if (target && target.kind !== D.V.BOTTOM && keyCands.length > 0) {
          const targetVariants = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
          const w = targetVariants.length > 1 || keyCands.length > 1;
          for (const ks of keyCands) {
            for (const tgt of targetVariants) {
              state = await writePropCore(ctx, state, tgt, ks, val, loc, w, isSymKey ? 'symbol' : undefined, receiver);
            }
          }
        } else if (target && target.kind !== D.V.BOTTOM) {
          const writeTgt = receiver || target;
          const targetVariants = D.disjunctVariants(writeTgt).filter(v => !isDefPrimitive(v));
          const isSingleDomTarget = targetVariants.length === 1;
          for (const tgt of targetVariants) {
            if (tgt && tgt.kind === D.V.OPAQUE) {
              if (tgt.typeName && maybeEmitDynamicDomWriteSink) {
                maybeEmitDynamicDomWriteSink(ctx, tgt, val, loc, 'Reflect.set(<dynamic>)');
              }
              state = recordDynamicOpaqueWrite(ctx, state, tgt, keyVal, val, loc, isSingleDomTarget);
            } else if (tgt && tgt.kind === D.V.OBJECT && tgt.objId) {
              if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
              const tc = D.overlayGet(state.heap, tgt.objId);
              if (tc && !tc.frozen) {
                const prevCw = D.cellMeta(tc, 'computedWrite');
                const nextCw = prevCw ? D.join(prevCw, val) : val;
                let updated = D.cellWithMeta(tc, 'computedWrite', nextCw);
                const keyMetaVal = (keyVal && keyVal.kind !== D.V.BOTTOM) ? keyVal : D.opaque([], 'String', loc);
                const prevCwKey = D.cellMeta(tc, 'computedWriteKey');
                const nextCwKey = prevCw
                  ? (prevCwKey ? D.join(prevCwKey, keyMetaVal) : D.opaque([], 'String', loc))
                  : keyMetaVal;
                updated = D.cellWithMeta(updated, 'computedWriteKey', nextCwKey);
                if (receiver && !(keyVal && keyVal.sanitizedFor && keyVal.sanitizedFor.has('!__proto__'))) {
                  updated = D.cellWithMeta(updated, 'definedOwnProto', D.concrete(true, 'boolean', loc));
                }
                state = replaceHeapCell(state, tgt.objId, updated, true);
              }
            }
          }
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      if (m === 'has') {
        let target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = unwrapPromiseValue(effectiveArgs[1]);
        if (target && target.kind === D.V.OBJECT && target.objId) {
          const tc = D.overlayGet(state.heap, target.objId);
          if (tc && tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, target, 'has');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            let trapOut = null;
            for (const trEntry of chain.traps) {
              const r = await invokeCalleeValue(ctx, state, instr, trEntry.trap, trEntry.handler, [trEntry.target, keyVal], loc);
              state = r.state;
              const tr = D.truthiness(r.value);
              const outB = tr !== null ? D.withFormula(D.concrete(tr, 'boolean', loc), SMT.mkConst(tr)) : D.opaque([], 'Boolean', loc);
              trapOut = trapOut ? D.join(trapOut, outB, ctx.typeDB) : outB;
            }
            if (chain.targets.length === 0) {
              return { state, value: trapOut || D.opaque([], 'Boolean', loc) };
            }
            target = chain.targets.length === 1 ? chain.targets[0] : D.disjunct(chain.targets, loc);
            const hr = evalObjectHasKey(state, target, keyVal, true, loc, ctx.typeDB);
            const finalVal = trapOut && hr ? D.join(trapOut, hr, ctx.typeDB) : (hr || trapOut || D.opaque([], 'Boolean', loc));
            return { state, value: finalVal };
          }
        }
        const hr = evalObjectHasKey(state, target, keyVal, true, loc, ctx.typeDB);
        return { state, value: hr || D.opaque([], 'Boolean', loc) };
      }
      if (m === 'ownKeys') {
        let target = unwrapPromiseValue(effectiveArgs[0]);
        if (target && target.kind === D.V.OBJECT && target.objId) {
          let tc = D.overlayGet(state.heap, target.objId);
          if (tc && tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, target, 'ownKeys');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            if (chain.traps.length > 0 && chain.targets.length === 0) {
              let trapVal = null;
              for (const tr of chain.traps) {
                const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
                state = r.state;
                trapVal = trapVal ? D.join(trapVal, r.value, ctx.typeDB) : r.value;
              }
              return { state, value: trapVal || D.opaque([], 'Array', loc) };
            }
            const nextTgt = chain.targets[0];
            tc = (nextTgt && nextTgt.kind === D.V.OBJECT && nextTgt.objId)
              ? D.overlayGet(state.heap, nextTgt.objId)
              : null;
          }
          if (tc) {
            const items = [];
            const seenStr = new Set();
            const collectStr = (mp) => {
              if (!mp) return;
              for (const k in mp) {
                if (seenStr.has(k)) continue;
                seenStr.add(k);
                items.push(D.concrete(k, 'string', loc));
              }
            };
            collectStr(tc.fields);
            collectStr(tc.getters);
            collectStr(tc.setters);
            const seenSym = new Set();
            const collectSym = (mp) => {
              if (!mp) return;
              for (const k in mp) {
                if (seenSym.has(k)) continue;
                seenSym.add(k);
                items.push(Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: k })));
              }
            };
            collectSym(tc.symbols);
            collectSym(tc.symbolGetters);
            collectSym(tc.symbolSetters);
            const res = allocArrayFromValues(ctx, state, instr, 'rok', items, items.length, loc);
            return { state: res.state, value: res.ref };
          }
        }
        const res = allocArrayFromValues(ctx, state, instr, 'rok', [], null, loc);
        return { state: res.state, value: res.ref };
      }
      if (m === 'defineProperty') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
        const descVal = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : D.concrete(undefined, undefined, loc);
        const descNonObj = classifyNonObjectThrow(descVal);
        if (descNonObj === 'definite') {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (descNonObj === 'may') state = markMayThrow(state);
        const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
        const keyCands = isSymKey
          ? [keyVal.symbolName || 'any']
          : extractStringCandidates(keyVal);
        const hasDynamicKey = !isSymKey && (keyCands.length === 0 ||
          D.disjunctVariants(keyVal).some(v => v && v.kind !== D.V.BOTTOM && extractStringCandidates(v).length === 0));
        const tVars = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
        if (tVars.length > 0 && keyCands.length > 0) {
          const statusBox = { ok: undefined };
          const w = hasDynamicKey || tVars.length > 1 || keyCands.length > 1;
          for (const ks of keyCands) {
            for (const tgt of tVars) {
              state = await definePropertyOnTarget(ctx, state, instr, tgt, ks, descVal, loc, w, isSymKey, statusBox);
              if (D.isDefiniteThrow(state)) {
                return { state, value: D.bottom(), threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
              }
            }
          }
          if (!hasDynamicKey && (statusBox.ok === true || statusBox.ok === false)) {
            return { state, value: D.withFormula(D.concrete(statusBox.ok, 'boolean', loc), SMT.mkConst(statusBox.ok)) };
          }
        }
        if (tVars.length > 0 && hasDynamicKey) {
          state = await defineDynamicPropOnTargets(ctx, state, instr, tVars, keyVal, descVal, loc);
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      if (m === 'getOwnPropertyDescriptor') {
        return await handle(ctx, state, instr, D.opaque([], 'GlobalObjectCtor', loc), effectiveArgs, loc, weak, 'getOwnPropertyDescriptor');
      }
      if (m === 'getPrototypeOf') {
        return await handle(ctx, state, instr, D.opaque([], 'GlobalObjectCtor', loc), effectiveArgs, loc, weak, 'getPrototypeOf');
      }
      if (m === 'setPrototypeOf') {
        const origTarget = unwrapPromiseValue(effectiveArgs[0]);
        const proto = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : D.concrete(undefined, undefined, loc);
        const badProto = classifyInvalidProtoThrow(proto);
        if (badProto === 'definite') {
          return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (badProto === 'may') state = markMayThrow(state);
        const protoSet = new Set();
        let protoUnknown = false;
        let protoUnbounded = false;
        let protoOpaque = null;
        for (const pv of D.disjunctVariants(proto)) {
          if (pv && pv.kind === D.V.CONCRETE && pv.value === null) protoSet.add(null);
          else if (pv && pv.kind === D.V.OBJECT && pv.objId) protoSet.add(pv.objId);
          else if (pv && pv.kind !== D.V.BOTTOM && !isDefInvalidProto(pv)) {
            protoUnknown = true;
            if (pv.kind === D.V.TOP) protoUnbounded = true;
            else if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
          }
        }
        const setProtoOpaqueMeta = (cellObj) => {
          if (protoUnknown && !protoUnbounded && protoOpaque && protoOpaque.kind !== D.V.BOTTOM) {
            const nm = Object.assign(Object.create(null), cellObj.meta || null);
            nm.protoOpaque = protoOpaque;
            cellObj.meta = Object.freeze(nm);
          } else if (cellObj.meta && hasOwn(cellObj.meta, 'protoOpaque')) {
            const nm = Object.assign(Object.create(null), cellObj.meta);
            delete nm.protoOpaque;
            if (Object.keys(nm).length > 0) cellObj.meta = Object.freeze(nm);
            else delete cellObj.meta;
          }
        };
        let ok = undefined;
        const noteOk = (b) => { if (ok === undefined) ok = b; else if (ok !== b) ok = null; };
        const tVars = D.disjunctVariants(origTarget).filter(v => !isDefPrimitive(v));
        const isMultiTarget = weak || tVars.length > 1;
        for (let ti = 0; ti < tVars.length; ti++) {
          const target = tVars[ti];
          if (target && target.kind === D.V.OPAQUE) {
            ctx.opaque.metaMutated = true;
            ctx.opaque.toStringTagMutated = true;
            ctx.opaque.jsonOrProtoMutated = true;
          }
          const isFnTgt = !!(target && (target.kind === D.V.CLOSURE || target.boundCall) && target.fnCell);
          const tgtObjId = (target && target.kind === D.V.OBJECT && target.objId)
            ? target.objId
            : (isFnTgt ? target.fnCell : null);
          if (!tgtObjId) { noteOk(null); continue; }
          if (tgtObjId === 'builtin:Object.prototype') {
            if (protoSet.size === 1 && protoSet.has(null) && !protoUnknown) noteOk(true);
            else if (!protoSet.has(null) && !protoUnknown) noteOk(false);
            else noteOk(null);
            continue;
          }
          let tc = D.overlayGet(state.heap, tgtObjId);
          if (!tc && isFnTgt) {
            const defFnProto = target.kind === D.V.CLOSURE ? closureBuiltinProtoId(ctx, target) : 'builtin:Function.prototype';
            tc = Object.freeze({
              kind: 'object',
              fields: Object.freeze(Object.create(null)),
              typeName: 'Function',
              origin: loc,
              proto: defFnProto,
            });
            if (isMultiTarget) state = replaceHeapCell(state, tgtObjId, tc, false);
          } else if (!tc && typeof tgtObjId === 'string' &&
              (tgtObjId.startsWith('builtin:') || tgtObjId.endsWith(':proto'))) {
            tc = materializeProtoTargetCell(ctx, state, tgtObjId, loc);
            if (isMultiTarget) state = replaceHeapCell(state, tgtObjId, tc, false);
            if (tgtObjId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
          }
          if (!tc) { noteOk(null); continue; }
          if (tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, target, 'setPrototypeOf');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            for (const tr of chain.traps) {
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, proto], loc);
              state = r.state;
              noteOk(D.truthiness(r.value));
            }
            const subWeak = isMultiTarget || chain.targets.length > 1 || chain.traps.length > 0;
            for (let ci = 0; ci < chain.targets.length; ci++) {
              const nextTgt = chain.targets[ci];
              if (!nextTgt || nextTgt.kind !== D.V.OBJECT || !nextTgt.objId) { noteOk(null); continue; }
              const ntc = D.overlayGet(state.heap, nextTgt.objId);
              if (!ntc) { noteOk(null); continue; }
              if (ntc.nonExtensible) { noteOk(null); continue; }
              const nextCellObj = Object.assign({}, ntc);
              D.applyProtoSet(nextCellObj, protoSet, protoUnknown);
              setProtoOpaqueMeta(nextCellObj);
              state = replaceHeapCell(state, nextTgt.objId, Object.freeze(nextCellObj), subWeak);
              noteOk(true);
            }
            continue;
          }
          if (tc.nonExtensible) {
            if (!protoUnknown && protoSet.size === 1 && !tc.protoUnknown) {
              const wantProto = Array.from(protoSet)[0];
              const curProtos = D.cellProtos(tc);
              const curSingle = curProtos.length === 1 ? curProtos[0]
                : (curProtos.length === 0 ? (tc.nullProto ? null : 'builtin:Object.prototype') : undefined);
              if (curSingle !== undefined) {
                noteOk(curSingle === wantProto);
                continue;
              }
            }
            noteOk(null);
            continue;
          }
          const nextCellObj = Object.assign({}, tc);
          D.applyProtoSet(nextCellObj, protoSet, protoUnknown);
          setProtoOpaqueMeta(nextCellObj);
          state = replaceHeapCell(state, tgtObjId, Object.freeze(nextCellObj), isMultiTarget);
          noteOk(true);
        }
        if (ok === true || ok === false) {
          return { state, value: D.withFormula(D.concrete(ok, 'boolean', loc), SMT.mkConst(ok)) };
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      if (m === 'isExtensible') {
        return await handle(ctx, state, instr, D.opaque([], 'GlobalObjectCtor', loc), effectiveArgs, loc, weak, 'isExtensible');
      }
      if (m === 'preventExtensions') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        let ok = undefined;
        const noteOk = (b) => { if (ok === undefined) ok = b; else if (ok !== b) ok = null; };
        const tVars = D.disjunctVariants(target).filter(v => !isDefPrimitive(v));
        const multiTop = weak || tVars.length > 1;
        for (let ti = 0; ti < tVars.length; ti++) {
          const tgt = tVars[ti];
          if (tgt && tgt.kind === D.V.OPAQUE) ctx.opaque.metaMutated = true;
          if (!tgt || tgt.kind !== D.V.OBJECT || !tgt.objId) { noteOk(null); continue; }
          const isBuiltinOrProto = typeof tgt.objId === 'string' &&
            (tgt.objId.startsWith('builtin:') || tgt.objId.endsWith(':proto'));
          let tc = D.overlayGet(state.heap, tgt.objId);
          if (!tc) {
            if (!isBuiltinOrProto) { noteOk(null); continue; }
            tc = Object.freeze({
              kind: 'object',
              fields: Object.freeze(Object.create(null)),
              typeName: null,
              origin: loc,
            });
          }
          if (tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, tgt, 'preventExtensions');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            for (const tr of chain.traps) {
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
              state = r.state;
              noteOk(D.truthiness(r.value));
            }
            const multi = multiTop || chain.traps.length + chain.targets.length > 1;
            for (const pt of chain.targets) {
              if (pt && pt.kind === D.V.OBJECT && pt.objId) {
                const ptc = D.overlayGet(state.heap, pt.objId);
                if (ptc) {
                  state = replaceHeapCell(state, pt.objId, Object.freeze(Object.assign({}, ptc, { nonExtensible: true })), multi);
                  noteOk(true);
                } else {
                  noteOk(null);
                }
              } else {
                noteOk(null);
              }
            }
            continue;
          }
          state = replaceHeapCell(state, tgt.objId, Object.freeze(Object.assign({}, tc, { nonExtensible: true })), multiTop);
          noteOk(true);
        }
        if (ok === true || ok === false) {
          return { state, value: D.withFormula(D.concrete(ok, 'boolean', loc), SMT.mkConst(ok)) };
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
      if (m === 'apply') {
        const fnVal = effectiveArgs[0];
        const thisArg = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
        const arrArg = effectiveArgs[2];
        const fnVars = fnVal ? D.disjunctVariants(fnVal) : [];
        const canCall = fnVars.some(v => v && (isCallableValue(ctx, v) ||
          (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Object' || v.typeName === 'any' || v.typeName === 'unknown' || v.typeName === 'Function')) ||
          (v.kind === D.V.OBJECT && v.objId && (() => { const c = D.overlayGet(state.heap, v.objId); return !!(c && c.kind === 'Proxy'); })())));
        if (!canCall || !arrArg) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom(), threw: true };
        }
        const exp = await expandSpreadArgs(ctx, state, instr, [arrArg], [0], loc, { arrayLike: true });
        state = exp.state;
        if (exp.threw) return { state, value: D.bottom(), threw: true };
        return await invokeCalleeValue(ctx, state, instr, fnVal, thisArg, exp.args, loc);
      }
      if (m === 'construct') {
        const ctorVal = unwrapPromiseValue(effectiveArgs[0]);
        const arrArg = effectiveArgs[1];
        const newTargetVal = effectiveArgs.length >= 3 ? unwrapPromiseValue(effectiveArgs[2]) : null;
        const ctorVars = ctorVal ? D.disjunctVariants(ctorVal) : [];
        const canCtor = ctorVars.some(v => v && (isCallableValue(ctx, v) ||
          (v.typeName && v.typeName.startsWith('class:')) ||
          (v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'Object' || v.typeName === 'any' || v.typeName === 'unknown' || v.typeName === 'Function')) ||
          (v.kind === D.V.OBJECT && v.objId && (() => { const c = D.overlayGet(state.heap, v.objId); return !!(c && (c.kind === 'Proxy' || c.kind === 'Class' || c.ctorFnId)); })())));
        if (!canCtor || !arrArg) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom(), threw: true };
        }
        const exp = await expandSpreadArgs(ctx, state, instr, [arrArg], [0], loc, { arrayLike: true });
        state = exp.state;
        if (exp.threw) return { state, value: D.bottom(), threw: true };
        const cr = await applyConstructValue(ctx, state, instr, ctorVal, exp.args, loc, newTargetVal);
        return D.isDefiniteThrow(cr.state)
          ? { state: cr.state, value: cr.value, threw: true }
          : cr;
      }
      if (m === 'deleteProperty') {
        const target = unwrapPromiseValue(effectiveArgs[0]);
        const keyVal = unwrapPromiseValue(effectiveArgs[1]);
        const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
        const keyCands = isSymKey
          ? [keyVal.symbolName || 'any']
          : extractStringCandidates(keyVal);
        if (target && target.kind === D.V.OBJECT && target.objId) {
          const tc = D.overlayGet(state.heap, target.objId);
          if (tc && tc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, target, 'deleteProperty');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            let trapOut = null;
            const trapKey = isSymKey
              ? keyVal
              : (keyCands.length === 1
                ? D.concrete(keyCands[0], 'string', loc)
                : (keyVal || D.concrete('undefined', 'string', loc)));
            for (const tr of chain.traps) {
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, trapKey], loc);
              state = r.state;
              const tb = D.truthiness(r.value);
              const bv = tb !== null ? D.withFormula(D.concrete(tb, 'boolean', loc), SMT.mkConst(tb)) : D.opaque([], 'Boolean', loc);
              trapOut = trapOut ? D.join(trapOut, bv, ctx.typeDB) : bv;
            }
            const multi = chain.traps.length + chain.targets.length > 1 || keyCands.length !== 1;
            for (const pt of chain.targets) {
              if (pt && pt.kind === D.V.OBJECT) {
                for (let ki = 0; ki < keyCands.length; ki++) {
                  state = deletePropFromObjectCell(state, pt, keyCands[ki], multi, loc, isSymKey ? 'symbol' : undefined);
                }
              }
            }
            return { state, value: trapOut || D.opaque([], 'Boolean', loc) };
          }
          if (keyCands.length === 1) {
            const ks = keyCands[0];
            state = deletePropFromObjectCell(state, target, ks, false, loc, isSymKey ? 'symbol' : undefined);
            const afterCell = D.overlayGet(state.heap, target.objId);
            const stillPresent = !!(afterCell && (isSymKey
              ? ((afterCell.symbols && hasOwn(afterCell.symbols, ks)) ||
                 (afterCell.symbolGetters && hasOwn(afterCell.symbolGetters, ks)) ||
                 (afterCell.symbolSetters && hasOwn(afterCell.symbolSetters, ks)))
              : ((afterCell.fields && hasOwn(afterCell.fields, ks)) ||
                 (afterCell.getters && hasOwn(afterCell.getters, ks)) ||
                 (afterCell.setters && hasOwn(afterCell.setters, ks)))));
            const isNonConfig = !isSymKey && !!(afterCell && ((afterCell.nonConfig && afterCell.nonConfig.has(ks)) || (afterCell.kind === 'Array' && ks === 'length')));
            const ok = !(afterCell && (afterCell.frozen || afterCell.sealed || isNonConfig) && stillPresent);
            return { state, value: D.withFormula(D.concrete(ok, 'boolean', loc), SMT.mkConst(ok)) };
          }
          if (keyCands.length > 1) {
            for (let ki = 0; ki < keyCands.length; ki++) {
              state = deletePropFromObjectCell(state, target, keyCands[ki], true, loc, isSymKey ? 'symbol' : undefined);
            }
          } else if (tc && !tc.frozen && !tc.sealed && !D.cellMeta(tc, 'hasDeletedProp')) {
            state = replaceHeapCell(state, target.objId, D.cellWithMeta(tc, 'hasDeletedProp', D.concrete(true, 'boolean', loc)), false);
          }
        } else if (ctx && !isSymKey && target) {
          for (const tv of D.disjunctVariants(target)) {
            if (!tv || tv.kind === D.V.BOTTOM || tv.kind === D.V.OBJECT) continue;
            if (tv.kind === D.V.TOP || (tv.kind === D.V.OPAQUE && !tv.domCell &&
                (tv.jsonDecoded || tv.jsonOrProto || !tv.typeName || tv.typeName === 'Object' || tv.typeName === 'Array'))) {
              ctx.opaque.jsonPropMutated = true;
              if ((tv.kind === D.V.TOP || (!tv.notArray && (!tv.typeName || tv.typeName === 'Object' || tv.typeName === 'Array'))) &&
                  (keyCands.length === 0 || keyCands.some(pn => /^(?:0|[1-9]\d*)$/.test(pn) && Number(pn) < 4294967295))) {
                ctx.opaque.arraySparseMutated = true;
              }
            }
          }
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
    }

    // --- 4b0. ECMA-262 §B.2.2.1 Object.prototype.__proto__ getter/setter ---
    if (m === '__getProto__') {
      return await handle(ctx, state, instr, D.opaque([], 'GlobalObjectCtor', loc), [tv], loc, weak, 'getPrototypeOf');
    }
    if (m === '__setProto__') {
      const protoArg = effectiveArgs.length > 0 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc);
      return await handle(ctx, state, instr, D.opaque([], 'GlobalObjectCtor', loc), [tv, protoArg], loc, weak, 'setPrototypeOf');
    }

    // Helper for correlating branch-confirmed `hasOwnProperty` / `Object.hasOwn`
    // facts stored in `state.dynIdx` under `'own:<ref>\0lit:<ks>'`.
    const hasConfirmedOwnKey = (ks) => {
      if (!state.dynIdx || !resolveDynRef || !instr || instr.thisArg == null) return false;
      const oRef = resolveDynRef(ctx, state, instr.thisArg);
      if (!oRef || !oRef.key) return false;
      const dk = 'own:' + oRef.key + '\0lit:' + ks;
      const entry = state.dynIdx[dk];
      if (entry && ctx && ctx._entryDynIdxKeys && ctx._entryDynIdxKeys.has(dk)) {
        ctx._entryDynIdxHit = true;
      }
      return !!(entry && entry.val && entry.val.kind === D.V.CONCRETE && entry.val.value === true &&
        (!entry.refMarker || GEN.refinementLive(ctx, entry.refMarker)));
    };
    // ECMA-262 §20.1.3.4 + §25.5.1: true iff every variant of `recv` guarantees
    // that if `ks` is an own property of `recv`, it has `[[Enumerable]]: true`.
    const ownKeyAlwaysEnumerable = (recv, ks) => {
      if (!recv || recv.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(recv);
      if (vs.length === 0) return false;
      const db = ctx && ctx.typeDB;
      const isBuiltinNonEnum = (ks === 'length' || ks === 'name' || ks === 'prototype' ||
        ks === 'arguments' || ks === 'caller' || ks === 'constructor' || ks === '__proto__' ||
        ks === '__defineGetter__' || ks === '__defineSetter__' ||
        ks === '__lookupGetter__' || ks === '__lookupSetter__' ||
        ks === 'toString' || ks === 'toLocaleString' || ks === 'valueOf' ||
        ks === 'hasOwnProperty' || ks === 'isPrototypeOf' || ks === 'propertyIsEnumerable' ||
        !!(db && db.types && (TDB.lookupMethod(db, 'Object', ks) ||
          TDB.lookupMethod(db, 'Array', ks) || TDB.lookupMethod(db, 'Function', ks))));
      for (let i = 0; i < vs.length; i++) {
        const v = vs[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE) {
          if (typeof v.value === 'string' && ks === 'length') return false;
          continue;
        }
        if (v.kind === D.V.ONE_OF) {
          if (ks === 'length' && Array.isArray(v.values) && v.values.some(x => typeof x === 'string')) return false;
          continue;
        }
        if (v.kind === D.V.INTERVAL) continue;
        if (v.kind === D.V.STR_PATTERN) { if (ks === 'length') return false; continue; }
        if (v.kind === D.V.OBJECT && v.objId) {
          if (typeof v.objId === 'string' && v.objId.startsWith('builtin:')) {
            if ((v.objId !== 'builtin:Object.prototype' && v.objId !== 'builtin:Array.prototype' &&
                 v.objId !== 'builtin:Function.prototype') || isBuiltinNonEnum) return false;
            const bc = D.overlayGet(state.heap, v.objId);
            if (bc && ((bc.nonEnum && bc.nonEnum.has(ks)) || D.cellMeta(bc, 'hasNonEnumWrite'))) return false;
            continue;
          }
          const c = D.overlayGet(state.heap, v.objId);
          if (!c || c.kind === 'Proxy' || c.kind === 'Arguments') return false;
          if (c.nonEnum && c.nonEnum.has(ks)) return false;
          if (D.cellMeta(c, 'hasNonEnumWrite')) return false;
          if ((c.kind === 'Array' || c.kind === 'String' || v.typeName === 'Array' || v.typeName === 'String') && ks === 'length') return false;
          if ((c.kind === 'Function' || (v.typeName && v.typeName.startsWith('class:'))) && isBuiltinNonEnum) return false;
          continue;
        }
        if (v.kind === D.V.OPAQUE) {
          if (ctx && ctx.opaque.nonEnumMutated) return false;
          if (v.typeName === 'String' && ks === 'length') return false;
          if (v.typeName === 'Array' && ks === 'length') return false;
          if (v.jsonDecoded) {
            if (v.typeName === 'Object' && v.notArray) continue;
            if (ks !== 'length') continue;
            return false;
          }
          if (v.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
            if (v.typeName === 'Object' && v.notArray) continue;
            if (!isBuiltinNonEnum) continue;
          }
          return false;
        }
        return false;
      }
      return true;
    };

    // --- 4b1. Object.prototype.hasOwnProperty (`obj.hasOwnProperty(k)`) ---
    if (m === 'hasOwnProperty' && effectiveArgs.length >= 1) {
      let keyArg = unwrapPromiseValue(effectiveArgs[0]);
      if (coerceObjectToPrimitive && keyArg &&
          D.disjunctVariants(keyArg).some(kv => kv && kv.kind === D.V.OBJECT)) {
        const kr = await coerceObjectToPrimitive(ctx, state, instr, keyArg, 'string', loc);
        state = kr.state;
        if (kr.threw) {
          return { state, value: D.bottom(), threw: true, thrownValue: kr.thrownValue };
        }
        keyArg = kr.value;
      }
      if (tv && tv.kind === D.V.OBJECT && tv.objId) {
        const pc = D.overlayGet(state.heap, tv.objId);
        if (pc && pc.kind === 'Proxy') {
          return await handle(ctx, state, instr, D.opaque([], 'GlobalObjectCtor', loc), [tv, keyArg], loc, weak, 'hasOwn');
        }
      }
      const resVal = evalObjectHasKey(state, tv, keyArg, false, loc, ctx.typeDB, ctx);
      if (resVal) return { state, value: resVal };
      if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null &&
          typeof keyArg.value !== 'object' && typeof keyArg.value !== 'function' &&
          hasConfirmedOwnKey(String(keyArg.value))) {
        return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
      }
    }
    // --- 4b1b. Object.prototype.propertyIsEnumerable (`obj.propertyIsEnumerable(k)`) ---
    if (m === 'propertyIsEnumerable' && effectiveArgs.length >= 1) {
      const keyArg = unwrapPromiseValue(effectiveArgs[0]);
      if (tv && tv.kind === D.V.OBJECT && tv.objId) {
        const pc = D.overlayGet(state.heap, tv.objId);
        if (pc && pc.kind === 'Proxy') {
          const chain = resolveProxyChain(state, tv, 'getOwnPropertyDescriptor');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (chain.revoked) state = markMayThrow(state);
          const isSym = !!(keyArg && keyArg.kind === D.V.OPAQUE && keyArg.typeName === 'Symbol');
          const trapKey = (!isSym && keyArg && keyArg.kind === D.V.CONCRETE && typeof keyArg.value !== 'string')
            ? D.concrete(String(keyArg.value), 'string', loc, keyArg.labels)
            : (keyArg || D.concrete('undefined', 'string', loc));
          let acc = null;
          for (let ti = 0; ti < chain.traps.length; ti++) {
            const tr = chain.traps[ti];
            const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, trapKey], loc);
            state = r.state;
            let ev = D.opaque([], 'Boolean', loc);
            const dv = unwrapPromiseValue(r.value);
            if (dv && dv.kind === D.V.CONCRETE && dv.value === undefined) {
              ev = D.concrete(false, 'boolean', loc);
            } else if (dv && dv.kind === D.V.OBJECT && dv.objId) {
              const dc = D.overlayGet(state.heap, dv.objId);
              if (dc && dc.fields && hasOwn(dc.fields, 'enumerable')) {
                const trb = D.truthiness(dc.fields.enumerable);
                if (trb !== null) ev = D.concrete(trb, 'boolean', loc);
              }
            }
            acc = acc ? D.join(acc, ev) : ev;
          }
          for (let ti = 0; ti < chain.targets.length; ti++) {
            const pt = chain.targets[ti];
            const res = await handle(ctx, state, instr, pt, [keyArg], loc, true, 'propertyIsEnumerable');
            if (res) {
              state = res.state;
              acc = acc ? D.join(acc, res.value) : res.value;
            }
          }
          return { state, value: acc || D.opaque([], 'Boolean', loc) };
        }
        if (pc && keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value !== undefined) {
          const ks = String(keyArg.value);
          if ((pc.nonEnum && pc.nonEnum.has(ks)) ||
              ((pc.kind === 'Array' || pc.kind === 'String' || tv.typeName === 'Array' || tv.typeName === 'String') && ks === 'length')) {
            return { state, value: D.concrete(false, 'boolean', loc) };
          }
        } else if (pc && keyArg && keyArg.kind === D.V.OPAQUE && keyArg.typeName === 'Symbol' && keyArg.symbolName) {
          if (pc.nonEnumSymbols && pc.nonEnumSymbols.has(keyArg.symbolName)) {
            return { state, value: D.concrete(false, 'boolean', loc) };
          }
        }
      }
      if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null &&
          typeof keyArg.value !== 'object' && typeof keyArg.value !== 'function') {
        const ks = String(keyArg.value);
        if (ks === 'length' && tv &&
            ((tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
             tv.kind === D.V.STR_PATTERN ||
             (tv.kind === D.V.OPAQUE && (tv.typeName === 'String' || tv.typeName === 'Array')))) {
          return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
        }
        if (hasConfirmedOwnKey(ks) && ownKeyAlwaysEnumerable(tv, ks)) {
          return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
        }
      }
      const resVal = evalObjectHasKey(state, tv, keyArg, false, loc, ctx.typeDB, ctx);
      if (resVal) return { state, value: resVal };
      return { state, value: D.opaque([], 'Boolean', loc) };
    }
    // --- 4b1c. Object.prototype.isPrototypeOf (`proto.isPrototypeOf(v)`) ---
    if (m === 'isPrototypeOf') {
      const targetArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      if (!targetArg || targetArg.kind === D.V.BOTTOM ||
          (targetArg.kind === D.V.CONCRETE && !isConcreteRegex(targetArg)) ||
          targetArg.kind === D.V.INTERVAL ||
          targetArg.kind === D.V.STR_PATTERN) {
        return { state, value: D.concrete(false, 'boolean', loc) };
      }
      const protoId = (tv && tv.kind === D.V.OBJECT && tv.objId) ? tv.objId : null;
      let mayTrue = false;
      let mayFalse = false;
      let unknown = false;
      const seen = new Set();
      const implicitProtoForCell = (cc, val) => {
        if (!cc) return null;
        if (cc.kind === 'Array' || (val && val.typeName === 'Array')) return 'builtin:Array.prototype';
        if (cc.kind === 'RegExp' || (val && val.typeName === 'RegExp')) return 'builtin:RegExp.prototype';
        if (cc.kind === 'Map' || (val && val.typeName === 'Map')) return 'builtin:Map.prototype';
        if (cc.kind === 'Set' || (val && val.typeName === 'Set')) return 'builtin:Set.prototype';
        if (cc.kind === 'Date' || (val && val.typeName === 'Date')) return 'builtin:Date.prototype';
        if (cc.kind === 'Error' || cc.kind === 'DOMException') return 'builtin:Error.prototype';
        if (cc.kind === 'Promise') return 'builtin:Promise.prototype';
        return null;
      };
      const work = D.disjunctVariants(targetArg).slice();
      while (work.length > 0) {
        const cur = work.pop();
        if (!cur || cur.kind === D.V.BOTTOM) continue;
        if (isConcreteRegex(cur)) {
          if (protoId === 'builtin:RegExp.prototype' || protoId === 'builtin:Object.prototype') mayTrue = true;
          else mayFalse = true;
          continue;
        }
        if (cur.kind === D.V.CONCRETE || cur.kind === D.V.INTERVAL || cur.kind === D.V.STR_PATTERN) {
          mayFalse = true;
          continue;
        }
        if (cur.kind === D.V.CLOSURE || cur.boundCall) {
          if (cur.fnCell) {
            const fc = D.overlayGet(state.heap, cur.fnCell);
            if (fc && (fc.protoUnknown || fc.nullProto || D.cellProtos(fc).length > 0)) {
              work.push(D.objectRef(cur.fnCell, 'Function', loc));
              continue;
            }
          }
          const fnProto = cur.kind === D.V.CLOSURE ? closureBuiltinProtoId(ctx, cur) : 'builtin:Function.prototype';
          if (protoId && fnProto === protoId) mayTrue = true;
          else work.push(D.objectRef(fnProto, 'Function', loc));
          continue;
        }
        if (cur.kind === D.V.BOUND_METHOD) {
          if (protoId === 'builtin:Function.prototype') mayTrue = true;
          else work.push(D.objectRef('builtin:Function.prototype', 'Function', loc));
          continue;
        }
        if (cur.kind !== D.V.OBJECT || !cur.objId) {
          unknown = true;
          continue;
        }
        if (seen.has(cur.objId)) { mayFalse = true; continue; }
        seen.add(cur.objId);
        const cc = D.overlayGet(state.heap, cur.objId);
        if (!cc) {
          const bParent = builtinProtoParent(ctx, cur.objId);
          if (bParent !== undefined) {
            if (bParent === null) mayFalse = true;
            else if (protoId && bParent === protoId) mayTrue = true;
            else if (bParent === 'builtin:Object.prototype') mayFalse = true;
            else work.push(D.objectRef(bParent, null, loc));
            continue;
          }
          unknown = true;
          continue;
        }
        if (cc.kind === 'Proxy') {
          const chain = resolveProxyChain(state, cur, 'getPrototypeOf');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (chain.revoked) state = markMayThrow(state);
          for (let ti = 0; ti < chain.traps.length; ti++) {
            const tr = chain.traps[ti];
            const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target], loc);
            state = r.state;
            const rv = unwrapPromiseValue(r.value);
            for (const pv of D.disjunctVariants(rv)) {
              if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
                mayFalse = true;
              } else if (pv && pv.kind === D.V.OBJECT && pv.objId) {
                if (protoId && pv.objId === protoId) mayTrue = true;
                else work.push(pv);
              } else {
                unknown = true;
              }
            }
          }
          for (let ti = 0; ti < chain.targets.length; ti++) {
            work.push(chain.targets[ti]);
          }
          continue;
        }
        if (cc.protoUnknown) { unknown = true; continue; }
        const pids = D.cellProtos(cc);
        if (pids.length === 0) {
          if (cc.nullProto) {
            mayFalse = true;
          } else {
            const imp = implicitProtoForCell(cc, cur);
            if (protoId === 'builtin:Object.prototype' || (imp && protoId === imp)) mayTrue = true;
            else mayFalse = true;
          }
          continue;
        }
        for (let pi = 0; pi < pids.length; pi++) {
          const pid = pids[pi];
          if (pid === null) {
            mayFalse = true;
          } else if (protoId && pid === protoId) {
            mayTrue = true;
          } else if (pid === 'builtin:Object.prototype') {
            mayFalse = true;
          } else {
            work.push(D.objectRef(pid, null, loc));
          }
        }
      }
      if (!unknown && mayTrue && !mayFalse) return { state, value: D.concrete(true, 'boolean', loc) };
      if (!unknown && !mayTrue && mayFalse) return { state, value: D.concrete(false, 'boolean', loc) };
      return { state, value: D.opaque([], 'Boolean', loc) };
    }
    // --- 4b2. Annex B Object.prototype.__defineGetter__ / __defineSetter__ ---
    if ((m === '__defineGetter__' || m === '__defineSetter__') && effectiveArgs.length >= 2) {
      const keyVal = unwrapPromiseValue(effectiveArgs[0]);
      const fnVal = unwrapPromiseValue(effectiveArgs[1]);
      const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
      const keyCands = isSymKey ? [keyVal.symbolName || 'any'] : extractStringCandidates(keyVal);
      const tVars = D.disjunctVariants(tv);
      const isMulti = weak || tVars.length > 1 || keyCands.length > 1;
      const accMap = m === '__defineGetter__'
        ? (isSymKey ? 'symbolGetters' : 'getters')
        : (isSymKey ? 'symbolSetters' : 'setters');
      const dataMap = isSymKey ? 'symbols' : 'fields';
      if (fnVal && fnVal.kind !== D.V.BOTTOM && keyCands.length > 0) {
        noteAccessorClosures(ctx, fnVal);
        for (const t of tVars) {
          if (t && t.kind === D.V.OPAQUE) {
            ctx.opaque.metaMutated = true;
            ctx.opaque.toStringTagMutated = true;
            ctx.opaque.jsonOrProtoMutated = true;
          }
          if (!t || t.kind !== D.V.OBJECT || !t.objId) continue;
          if (typeof t.objId === 'string' && t.objId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
          const cell0 = D.overlayGet(state.heap, t.objId);
          if (!cell0) continue;
          if (cell0.frozen || cell0.nonExtensible) {
            state = markMayThrow(state);
            continue;
          }
          for (const ks of keyCands) {
            const cur = D.overlayGet(state.heap, t.objId);
            const prevFn = D.cellMapGet(cur, accMap, ks);
            const nextFn = (isMulti && prevFn !== undefined) ? D.join(prevFn, fnVal, ctx.typeDB) : fnVal;
            const patch = Object.create(null);
            patch[accMap] = Object.create(null);
            patch[accMap][ks] = nextFn;
            if (!isMulti && cur && cur[dataMap] && hasOwn(cur[dataMap], ks)) {
              patch[dataMap] = Object.create(null);
              patch[dataMap][ks] = undefined;
            }
            state = replaceHeapCell(state, t.objId, D.cellPatchMaps(cur, patch), isMulti);
          }
        }
      }
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    // --- 4b3. Annex B Object.prototype.__lookupGetter__ / __lookupSetter__ ---
    if ((m === '__lookupGetter__' || m === '__lookupSetter__') && effectiveArgs.length >= 1) {
      const keyVal = unwrapPromiseValue(effectiveArgs[0]);
      const isSymKey = !!(keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol');
      const keyCands = isSymKey ? [keyVal.symbolName || 'any'] : extractStringCandidates(keyVal);
      const accMap = m === '__lookupGetter__'
        ? (isSymKey ? 'symbolGetters' : 'getters')
        : (isSymKey ? 'symbolSetters' : 'setters');
      const otherAccMap = m === '__lookupGetter__'
        ? (isSymKey ? 'symbolSetters' : 'setters')
        : (isSymKey ? 'symbolGetters' : 'getters');
      const dataMap = isSymKey ? 'symbols' : 'fields';
      if (keyCands.length > 0) {
        let joined = null;
        for (const t of D.disjunctVariants(tv)) {
          if (!t || t.kind !== D.V.OBJECT || !t.objId) continue;
          for (const ks of keyCands) {
            const seen = new Set();
            const stack = [t.objId];
            let foundAny = false;
            while (stack.length > 0) {
              const cid = stack.pop();
              if (!cid || seen.has(cid)) continue;
              seen.add(cid);
              const c = D.overlayGet(state.heap, cid);
              if (!c) continue;
              const hit = D.cellMapGet(c, accMap, ks);
              if (hit !== undefined) {
                foundAny = true;
                joined = joined ? D.join(joined, hit, ctx.typeDB) : hit;
                continue;
              }
              if (D.cellMapGet(c, otherAccMap, ks) !== undefined ||
                  D.cellMapGet(c, dataMap, ks) !== undefined) {
                continue;
              }
              const pids = D.cellProtoIds(c);
              for (let pi = pids.length - 1; pi >= 0; pi--) stack.push(pids[pi]);
            }
            if (!foundAny && joined) {
              joined = D.join(joined, D.concrete(undefined, undefined, loc), ctx.typeDB);
            }
          }
        }
        return { state, value: joined || D.concrete(undefined, undefined, loc) };
      }
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    return null;
  }

  return { handle };
}

module.exports = { createObjectBuiltins };

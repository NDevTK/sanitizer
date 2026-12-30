// transfer/builtins/object-descriptors.js — Property descriptor, integrity, and prototype-chain helpers
// Strictly iterative, catch-free helper module shared by Object/Reflect/Object.prototype handlers.

'use strict';

const { REASONS } = require('../../assumptions.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const RX = require('../../regex.js');
const { accessorClosures, getFunctionById, intrinsicDefaultParentId, noteArrayLengthShrunk } = require('../primitives.js');
const { buildComputedWriteMetaPatch } = require('../props/helpers.js');
const { valueMayBeCallable } = require('../props/json-closure.js');
const { noteAccessorClosures } = require('../effects.js');
const { profilerRecordPrecisionEvent, profilerRecordComputedWrite } = require('../../pipeline/context.js');
function createObjectDescriptors(deps) {
  const {
    hasOwn, unwrapPromiseValue, collectReachableHeapTaint, writePropCore,
    recordDynamicOpaqueWrite, noteOpaquePropWrite, recordProtoPollutionWrite, replaceHeapCell,
    invokeCalleeValue, siteObjId, resolveProxyChain, markMayThrow,
    markDefiniteThrow, maybeEmitDynamicDomWriteSink, resolveDynRef, coerceObjectToPrimitive,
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
      case 'builtin:ArrayIterator.prototype':
      case 'builtin:MapIterator.prototype':
      case 'builtin:SetIterator.prototype':
      case 'builtin:StringIterator.prototype':
      case 'builtin:RegExpStringIterator.prototype':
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
      if (descInfo.getterFn) noteAccessorClosures(ctx, descInfo.getterFn, ks, 'field');
      if (descInfo.setterFn) noteAccessorClosures(ctx, descInfo.setterFn, ks, 'field');
      if (descInfo.value && descInfo.value.kind !== D.V.BOTTOM) {
        state = await writePropCore(ctx, state, tgt, ks, descInfo.value, loc, w);
      }
      noteOk(null);
      return state;
    }
    if (tgt.kind === D.V.OPAQUE && tgt.typeName && tgt.typeName.startsWith('Global') && ctx.typeDB) {
      const descInfo = await extractDescriptorDefinedValue(ctx, state, instr, descVal, loc);
      state = descInfo.state;
      const gNs = isSymbol ? 'symbol' : 'field';
      if (descInfo.getterFn) noteAccessorClosures(ctx, descInfo.getterFn, ks, gNs);
      if (descInfo.setterFn) noteAccessorClosures(ctx, descInfo.setterFn, ks, gNs);
      const tdG = ctx.typeDB.types ? ctx.typeDB.types[tgt.typeName] : null;
      if (tdG && typeof tdG.builtinName === 'string') {
        const gKey = 'dom:global:' + tdG.builtinName;
        if (!descInfo.exactDataDesc) {
          if (ctx && ctx.tamper) { ctx.tamper.hasAccessor = true; ctx.tamper.accessorPropWildcard = true; }
          const prevG = D.overlayGet(state.heap, gKey) || Object.freeze({
            kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: 'Object', origin: loc,
          });
          state = replaceHeapCell(state, gKey, D.cellWithMeta(prevG, 'hasAccessor', D.concrete(true, 'boolean', loc)), true);
        } else if (isSymbol && descInfo.value && descInfo.value.kind !== D.V.BOTTOM) {
          state = await writePropCore(ctx, state, tgt, ks || 'any', descInfo.value, loc, w, 'symbol', null, true);
        } else if (!isSymbol && typeof ks === 'string' && ks !== 'prototype' &&
            descInfo.value && descInfo.value.kind !== D.V.BOTTOM) {
          state = await writePropCore(ctx, state, tgt, ks, descInfo.value, loc, w, 'field', null, true);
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
        const oNs = isSymbol ? 'symbol' : 'field';
        if (descInfo.getterFn) noteAccessorClosures(ctx, descInfo.getterFn, ks, oNs);
        if (descInfo.setterFn) noteAccessorClosures(ctx, descInfo.setterFn, ks, oNs);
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
    if (descVal && descVal.kind === D.V.DISJUNCT && Array.isArray(descVal.variants) && descVal.variants.length > 0) {
      const baseState = D.freezeState(state);
      let accState = null;
      let throwState = null;
      let anyThrew = false;
      let allThrew = true;
      for (let dvi = 0; dvi < descVal.variants.length; dvi++) {
        const dv = descVal.variants[dvi];
        if (!dv || dv.kind === D.V.BOTTOM) continue;
        const subSt = await definePropertyOnTarget(ctx, baseState, instr, tgt, ks, dv, loc, w, isSymbol, statusBox);
        if (D.isDefiniteThrow(subSt)) {
          anyThrew = true;
          throwState = throwState ? D.joinStates(throwState, subSt, ctx.typeDB) : subSt;
        } else {
          allThrew = false;
          accState = accState ? D.joinStates(accState, subSt, ctx.typeDB) : subSt;
        }
      }
      if (allThrew) {
        return throwState || markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      }
      let outSt = accState || state;
      if (anyThrew) {
        const pt = throwState && throwState.throws && throwState.throws.pending;
        outSt = markMayThrow(outSt);
        if (pt && pt.kind !== D.V.BOTTOM) outSt = D.addPendingThrown(outSt, pt, ctx.typeDB);
      }
      return outSt;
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
      const aNs = isSymbol ? 'symbol' : 'field';
      if (!w) mapPatch[valMap] = { [ks]: undefined };
      if (getterFn) {
        noteAccessorClosures(ctx, getterFn, ks, aNs);
        mapPatch[getMap] = { [ks]: getterFn };
      }
      if (setterFn) {
        noteAccessorClosures(ctx, setterFn, ks, aNs);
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
      // ECMA-262 §10.4.5.3: TypedArray exotic [[DefineOwnProperty]] coerces
      // canonical numeric index values via ToBigInt/ToNumber (invoking valueOf /
      // @@toPrimitive and throwing on abrupt completions or Symbol/type mismatch).
      if (tc0.kind === 'TypedArray' && hasValue && !isAccessor && /^\d+$/.test(ks)) {
        const isBigTa = tc0.typeName === 'BigInt64Array' || tc0.typeName === 'BigUint64Array';
        let rawVal = unwrapPromiseValue(propVal);
        if (rawVal && (rawVal.kind === D.V.OBJECT || rawVal.kind === D.V.DISJUNCT) && coerceObjectToPrimitive) {
          const cr = await coerceObjectToPrimitive(ctx, state, instr, rawVal, 'number', loc);
          state = cr.state;
          if (cr.threw || D.isDefiniteThrow(state)) {
            state = markDefiniteThrow(ctx, state, cr.thrownValue || D.pendingThrown(state) || D.opaque([], 'TypeError', loc), loc);
            return state;
          }
          if (cr.value && cr.value.kind !== D.V.BOTTOM) rawVal = unwrapPromiseValue(cr.value);
        }
        const isSymVal = !!(rawVal && ((rawVal.kind === D.V.CONCRETE && typeof rawVal.value === 'symbol') ||
          (rawVal.kind === D.V.OPAQUE && rawVal.typeName === 'Symbol')));
        const badBig = isBigTa && rawVal && (
          (rawVal.kind === D.V.CONCRETE && (typeof rawVal.value === 'number' || rawVal.value === undefined || rawVal.value === null)) ||
          (rawVal.kind === D.V.OPAQUE && rawVal.typeName === 'Number')
        );
        const badNum = !isBigTa && rawVal && (
          (rawVal.kind === D.V.CONCRETE && typeof rawVal.value === 'bigint') ||
          (rawVal.kind === D.V.OPAQUE && rawVal.typeName === 'BigInt')
        );
        if (isSymVal || badBig || badNum) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return state;
        }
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
              if (!Number.isInteger(n) || n < 0 || n >= 0xffffffff || String(n) !== k) continue;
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
                if (!Number.isInteger(n) || n < 0 || n >= 0xffffffff || String(n) !== k || n < exactN) continue;
                if (nextNonConfig && nextNonConfig.has(k)) continue;
                if (!ng) ng = Object.assign(Object.create(null), nextCell.getters);
                delete ng[k];
              }
            }
            if (exactN !== null && !w && nextCell.setters) {
              for (const k in nextCell.setters) {
                const n = Number(k);
                if (!Number.isInteger(n) || n < 0 || n >= 0xffffffff || String(n) !== k || n < exactN) continue;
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
    const getterOnlyGetProto = !!(descInfo.getterFn &&
      D.disjunctVariants(descInfo.getterFn).length > 0 &&
      D.disjunctVariants(descInfo.getterFn).every(gv =>
        !gv || gv.kind === D.V.BOTTOM ||
        (gv.kind === D.V.CONCRETE && gv.value === undefined) ||
        (gv.kind === D.V.BOUND_METHOD && gv.ownerType === 'Object' && gv.methodName === '__getProto__')
      ));
    let defVal = descInfo.value;
    if (descInfo.getterFn && !getterOnlyGetProto) {
      const reached = collectReachableHeapTaint(state, [descInfo.getterFn]);
      const gUnk = D.opaque(reached.chainIds, null, loc, reached.labels);
      defVal = defVal ? D.join(defVal, gUnk, ctx.typeDB) : gUnk;
    }
    const protoGetterValForCell = (tc) => {
      if (!tc) return D.objectRef('builtin:Object.prototype', 'Object', loc);
      const protos = D.cellProtos(tc);
      const po = D.cellMeta(tc, 'protoOpaque');
      let pAcc = null;
      for (let pi = 0; pi < protos.length; pi++) {
        const pv = protos[pi] === null
          ? D.concrete(null, 'null', loc)
          : D.objectRef(protos[pi], protos[pi] === 'builtin:Function.prototype' ? 'Function' : 'Object', loc);
        pAcc = pAcc ? D.join(pAcc, pv, ctx.typeDB) : pv;
      }
      if (tc.protoUnknown) {
        const unkP = (po && po.kind !== D.V.BOTTOM)
          ? po
          : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc);
        pAcc = pAcc ? D.join(pAcc, unkP, ctx.typeDB) : unkP;
      }
      if (pAcc) return pAcc;
      if (tc.nullProto) return D.concrete(null, 'null', loc);
      return tc.kind === 'Array'
        ? D.objectRef('builtin:Array.prototype', 'Array', loc)
        : D.objectRef('builtin:Object.prototype', 'Object', loc);
    };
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
        let tgtDefVal = defVal;
        if (getterOnlyGetProto) {
          const gpVal = ((tgt.jsonDecoded || tgt.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated))
            ? D.disjunct([Object.freeze(Object.assign({}, D.opaque([], 'Object', loc), { jsonOrProto: true })), D.concrete(null, 'null', loc)], loc)
            : D.disjunct([D.opaque([], 'Object', loc), D.concrete(null, 'null', loc)], loc);
          tgtDefVal = tgtDefVal ? D.join(tgtDefVal, gpVal, ctx.typeDB) : gpVal;
        }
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
            if (!ctx.opaque.metaMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, tgt, keyVal, 'defineProperty-dynamic');
            }
            ctx.opaque.metaMutated = true;
            if (!ctx.opaque.toStringTagMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, tgt, keyVal, 'defineProperty-dynamic');
            }
            ctx.opaque.toStringTagMutated = true;
            if (!ctx.opaque.jsonOrProtoMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, tgt, keyVal, 'defineProperty-dynamic');
            }
            ctx.opaque.jsonOrProtoMutated = true;
          } else {
            noteDefinedOpaqueProp(ctx, state, tgtDefVal, loc, tgt, keyVal);
          }
        }
        if (!keyIsNumeric && tgt.typeName && maybeEmitDynamicDomWriteSink) {
          maybeEmitDynamicDomWriteSink(ctx, tgt, tgtDefVal, loc, 'Object.defineProperty(<dynamic>)');
        }
        state = recordDynamicOpaqueWrite(ctx, state, tgt, keyVal, tgtDefVal, loc, isSingleDomTarget, true);
        if (!descInfo.exactDataDesc && tgt.typeName && tgt.typeName.startsWith('Global') && ctx.typeDB) {
          const tdG = ctx.typeDB.types ? ctx.typeDB.types[tgt.typeName] : null;
          if (tdG && typeof tdG.builtinName === 'string') {
            const gKey = 'dom:global:' + tdG.builtinName;
            const prevG = D.overlayGet(state.heap, gKey) || Object.freeze({
              kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: 'Object', origin: loc,
            });
            if (ctx && ctx.tamper) { ctx.tamper.hasAccessor = true; ctx.tamper.accessorPropWildcard = true; }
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
        let tgtDefVal = defVal;
        if (getterOnlyGetProto) {
          const gpVal = protoGetterValForCell(tc);
          tgtDefVal = tgtDefVal ? D.join(tgtDefVal, gpVal, ctx.typeDB) : gpVal;
        }
        if (typeof tgt.objId === 'string' && tgt.objId.startsWith('builtin:')) {
          ctx.tamper.builtinProtoTouched = true;
          recordProtoPollutionWrite(ctx, tgt.objId, tgt, null, keyVal, tgtDefVal, loc);
        }
        const keyMetaVal = D.coercePropertyKeyForMeta(keyVal, loc, ctx ? ctx.typeDB : null);
        const metaPatch = buildComputedWriteMetaPatch(tc, tgtDefVal, keyMetaVal, loc, ctx ? ctx.typeDB : null, ctx, valueMayBeCallable(state, tgtDefVal));
        if (ctx && ctx.profiler) {
          profilerRecordComputedWrite(ctx.profiler, 'computedWrite', tgt.objId, metaPatch.computedWriteKey, metaPatch.computedWrite, loc);
        }
        if (!(keyVal && keyVal.sanitizedFor && keyVal.sanitizedFor.has('!__proto__'))) {
          metaPatch.definedOwnProto = D.concrete(true, 'boolean', loc);
        }
        if (!descInfo.exactDataDesc) {
          if (ctx && ctx.tamper) { ctx.tamper.hasAccessor = true; ctx.tamper.accessorPropWildcard = true; }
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

  return {
    isConcreteRegex,
    closureBuiltinProtoId,
    builtinProtoParent,
    isDefNullish,
    isDefPrimitive,
    isDefInvalidProto,
    classifyNullishThrow,
    classifyNonObjectThrow,
    classifyInvalidProtoThrow,
    checkCellIntegrity,
    readDescriptorProp,
    noteDefinedOpaqueProp,
    definePropertyOnTarget,
    extractDescriptorDefinedValue,
    defineDynamicPropOnTargets,
    buildDescriptorObj,
  };
}

module.exports = { createObjectDescriptors };

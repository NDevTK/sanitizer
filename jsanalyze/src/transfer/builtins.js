// transfer/builtins.js — Modular dispatcher for JS & Web-API builtins.
// Composes focused domain handler modules under `src/transfer/builtins/`
// with exact dispatch ordering and zero circular requires.

'use strict';

const D = require('../domain.js');
const SMT = require('../smt.js');
const TDB = require('../typedb.js');
const BOUNDS = require('../bounds.js');
const { REASONS } = require('../assumptions.js');
const { createCoreBuiltins } = require('./builtins/core.js');
const { createArrayHelpers } = require('./builtins/array-helpers.js');
const { createArrayBinaryBuiltins } = require('./builtins/array-binary.js');
const { createArrayMethods } = require('./builtins/array-methods.js');
const { createArrayIterBuiltins } = require('./builtins/array-iter.js');
const { createArrayStatics } = require('./builtins/array-statics.js');
const { createObjectDescriptors } = require('./builtins/object-descriptors.js');
const { createObjectKeysEntries } = require('./builtins/object-keys.js');
const { createObjectProtoMeta } = require('./builtins/object-proto.js');
const { createObjectReflectProto } = require('./builtins/object-reflect.js');
const { createCollectionBuiltins } = require('./builtins/collections.js');
const { createWebBuiltins } = require('./builtins/web.js');
const { createStringRegexpHelpers } = require('./builtins/string-regexp-helpers.js');
const { createStringReplaceBuiltins } = require('./builtins/string-replace.js');
const { createStringMatchBuiltins } = require('./builtins/string-match.js');
const { createStringRegexpBuiltins } = require('./builtins/string-regexp.js');
const { getFunctionById } = require('./primitives.js');
const { refineClosureCellIfRead } = require('../worklist/refine.js');

function decodeBase64Strict(raw) { return SMT.decodeBase64Latin1(raw); }
function encodeBase64Latin1(raw) { return SMT.encodeBase64Latin1(raw); }
function decodeUriSafe(raw, isComponent) { return SMT.decodePercentUtf8(raw, !isComponent); }

function createBuiltins(deps) {
  const {
    hasOwn, resolveCallReturnViaDB, applyCallWrites, collectReachableHeapTaint,
    propLookupForVariant, isDefinitelyNotCallable, isArrayCell, inspectArrayCell,
  } = deps;
  const baseDeps = Object.assign(Object.create(deps), {
    decodeBase64Strict,
    encodeBase64Latin1,
    decodeUriSafe,
  });

  const _web = createWebBuiltins(baseDeps);
  const _core = createCoreBuiltins(baseDeps);
  const _arrayHelpers = createArrayHelpers(baseDeps);
  const _arrayBinary = createArrayBinaryBuiltins(baseDeps, _arrayHelpers);
  const _arrayMethods = createArrayMethods(baseDeps, _arrayHelpers);
  const _arrayIter = createArrayIterBuiltins(baseDeps, _arrayHelpers);
  const _arrayStatics = createArrayStatics(baseDeps, _arrayHelpers);
  const _objDesc = createObjectDescriptors(baseDeps);
  const _objKeys = createObjectKeysEntries(baseDeps, _objDesc);
  const _objProto = createObjectProtoMeta(baseDeps, _objDesc);
  const _objReflect = createObjectReflectProto(baseDeps, _objDesc, _objProto);
  const _collections = createCollectionBuiltins(baseDeps);
  const _stringRegexpHelpers = createStringRegexpHelpers(baseDeps);
  const _stringReplace = createStringReplaceBuiltins(baseDeps, _stringRegexpHelpers);
  const _stringMatch = createStringMatchBuiltins(baseDeps, _stringRegexpHelpers);
  const _stringRegexp = createStringRegexpBuiltins(baseDeps, _stringRegexpHelpers, _stringReplace, _stringMatch);

  async function handleArrayInstances(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    if (tv.kind !== D.V.OBJECT || !tv.objId) return null;
    const binRes = await _arrayBinary.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
    if (binRes !== null) return binRes;
    const cell = D.overlayGet(state.heap, tv.objId);
    if (cell && cell.kind === 'Proxy') {
      const proxyRes = await _arrayHelpers.handleProxyArray(
        ctx, state, instr, tv, effectiveArgs, loc, weak, m, handleArrayInstances
      );
      if (proxyRes !== null) return proxyRes;
    }
    const arrCell = (tv.objId === 'builtin:Array.prototype' && (!cell || (cell.kind !== 'Array' && cell.kind !== 'Proxy')))
      ? Object.freeze(Object.assign(
          cell ? Object.assign({}, cell) : { origin: null },
          {
            kind: 'Array',
            typeName: 'Array',
            fields: (cell && cell.fields && hasOwn(cell.fields, 'length'))
              ? cell.fields
              : Object.freeze(Object.assign(Object.create(null), cell && cell.fields, {
                  length: D.concrete(0, 'number', loc),
                })),
          }
        ))
      : cell;
    if (!isArrayCell(tv, arrCell)) return null;
    if (tv.objId === 'builtin:Array.prototype' && ctx && _arrayHelpers.PROXY_ARRAY_MUTATE_METHODS.has(m)) {
      ctx.tamper.builtinProtoTouched = true;
    }
    const info = inspectArrayCell(arrCell);
    const mutWeak = weak || !!arrCell.isSummary;
    const r1 = await _arrayMethods.handle(ctx, state, instr, tv, arrCell, info, effectiveArgs, loc, weak, mutWeak, m);
    if (r1 !== null) return r1;
    return await _arrayIter.handleArray(ctx, state, instr, tv, arrCell, info, effectiveArgs, loc, weak, mutWeak, m);
  }

  async function handleObjectReflectAndProto(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    const tvBuiltin = TDB.builtinNameOf(ctx.typeDB, tv);
    if (tvBuiltin === 'Object') {
      const r1 = await _objKeys.handle(ctx, state, instr, effectiveArgs, loc, m);
      if (r1 !== null) return r1;
      const r2 = await _objProto.handle(ctx, state, instr, effectiveArgs, loc, weak, m);
      if (r2 !== null) return r2;
    }
    return await _objReflect.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m, tvBuiltin);
  }

  const handlers = [
    _core.handleFunctionAndPromise,
    handleArrayInstances,
    handleObjectReflectAndProto,
    _collections.handleDefaultIterators,
    _collections.handleGroupBy,
    _web.handleMessaging,
    _collections.handleInstances,
    _web.handleInstances,
    _core.handleStatics,
    _arrayStatics.handle,
    _web.handleStatics,
    _core.handlePrimitives,
    _stringRegexp.handle,
    _arrayIter.handleOpaque,
  ];

  async function applyBuiltinOnVariant(ctx, state, instr, tv, effectiveArgs, loc, weak) {
    const m = instr.methodName;
    if (!m || !tv || tv.kind === D.V.BOTTOM) return null;
    for (let i = 0; i < handlers.length; i++) {
      const raw = handlers[i](ctx, state, instr, tv, effectiveArgs, loc, weak, m);
      if (!raw) continue;
      const res = typeof raw.then === 'function' ? await raw : raw;
      if (res) return res;
    }
    return null;
  }

  const applyBuiltinGlobalCall = _core.applyBuiltinGlobalCall;

  function collectReachableLabelsForVia(val, heap, outSet, ctx, loc) {
    if (!val || val.kind === D.V.BOTTOM) return;
    const queue = [];
    const visited = new Set();
    let truncated = false;
    const enqueueVal = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      if (v.labels && v.labels.size > 0) {
        for (const l of v.labels) outSet.add(l);
      }
      if (!heap) return;
      const vars = D.disjunctVariants(v);
      for (let i = 0; i < vars.length; i++) {
        const vv = vars[i];
        if (vv && vv.kind === D.V.OBJECT && vv.objId && !visited.has(vv.objId)) {
          if (visited.size >= BOUNDS.VIA_HEAP_TRAVERSAL_LIMIT) {
            truncated = true;
            continue;
          }
          visited.add(vv.objId);
          queue.push(vv.objId);
        }
      }
    };
    enqueueVal(val);
    let qi = 0;
    while (qi < queue.length) {
      const cell = D.overlayGet(heap, queue[qi++]);
      if (!cell) continue;
      if (cell.fields) {
        for (const fk in cell.fields) enqueueVal(cell.fields[fk]);
      }
      const anyE = D.cellMeta(cell, 'any');
      if (anyE) enqueueVal(anyE);
      const cw = D.cellMeta(cell, 'computedWrite');
      if (cw) enqueueVal(cw);
      const os = D.cellMeta(cell, 'opaqueSource');
      if (os) enqueueVal(os);
    }
    if (truncated && ctx && ctx.assumptions) {
      ctx.assumptions.raise(
        REASONS.HEAP_ESCAPE,
        'prototype-pollution provenance label traversal exceeded VIA_HEAP_TRAVERSAL_LIMIT (' +
          BOUNDS.VIA_HEAP_TRAVERSAL_LIMIT + '); deeper nested cells were not scanned',
        loc || { file: (ctx.module && ctx.module.name) || '<input>', line: 0, col: 0, pos: 0 }
      );
    }
  }

  function propagateBuiltinVia(ctx, res, thisValue, effectiveArgs, state, loc) {
    if (!ctx || !ctx.tamper.protoWrites || !res || res.threw || !res.value) return res;
    const directOutLabels = (res.value.labels && res.value.labels.size > 0) ? res.value.labels : null;
    const outHeap = (res.state && res.state.heap) || (state && state.heap) || null;
    let targetLabels = directOutLabels;
    if (!targetLabels) {
      const resVars = D.disjunctVariants(res.value);
      let hasObjOut = false;
      for (let i = 0; i < resVars.length; i++) {
        if (resVars[i] && resVars[i].kind === D.V.OBJECT && resVars[i].objId) { hasObjOut = true; break; }
      }
      if (!hasObjOut || !outHeap) return res;
      const reachLabels = new Set();
      collectReachableLabelsForVia(res.value, outHeap, reachLabels, ctx, loc);
      if (reachLabels.size === 0) return res;
      targetLabels = reachLabels;
    }
    const outVia = [];
    const seen = new Set();
    let truncated = false;
    const pushSteps = (steps) => {
      if (!steps || steps.length === 0) return;
      for (let i = 0; i < steps.length; i++) {
        const st = steps[i];
        const k = D.viaStepKey(st);
        if (!seen.has(k)) { seen.add(k); outVia.push(st); }
      }
    };
    const labelsOverlap = (lbls) => {
      if (!lbls || lbls.size === 0) return false;
      for (const l of lbls) { if (targetLabels.has(l)) return true; }
      return false;
    };
    const collectFromVal = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      const vars = D.disjunctVariants(v);
      const heap = state && state.heap;
      const queue = [];
      const visited = new Set();
      const visitVal = (val, ancVia) => {
        if (!val || val.kind === D.V.BOTTOM) return;
        const vvs = D.disjunctVariants(val);
        for (let vi = 0; vi < vvs.length; vi++) {
          const vv = vvs[vi];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          const ownVia = (vv._via && vv._via.length > 0) ? vv._via : null;
          const effVia = ownVia ? (ancVia ? D.mergeVia(ancVia, ownVia) : ownVia) : ancVia;
          if (effVia && labelsOverlap(vv.labels)) {
            pushSteps(effVia);
          }
          if (heap && vv.kind === D.V.OBJECT && vv.objId && !visited.has(vv.objId)) {
            if (visited.size >= BOUNDS.VIA_HEAP_TRAVERSAL_LIMIT) {
              truncated = true;
              if (effVia) pushSteps(effVia);
              continue;
            }
            visited.add(vv.objId);
            queue.push({ objId: vv.objId, via: effVia });
          }
        }
      };
      for (let vi = 0; vi < vars.length; vi++) visitVal(vars[vi], null);
      let qi = 0;
      while (qi < queue.length) {
        const item = queue[qi++];
        const cell = D.overlayGet(heap, item.objId);
        if (!cell) continue;
        if (cell.fields) {
          for (const fk in cell.fields) visitVal(cell.fields[fk], item.via);
        }
        const anyE = D.cellMeta(cell, 'any');
        if (anyE) visitVal(anyE, item.via);
        const cw = D.cellMeta(cell, 'computedWrite');
        if (cw) visitVal(cw, item.via);
        const os = D.cellMeta(cell, 'opaqueSource');
        if (os) visitVal(os, item.via);
      }
    };
    collectFromVal(thisValue);
    if (Array.isArray(effectiveArgs)) {
      for (let ai = 0; ai < effectiveArgs.length; ai++) collectFromVal(effectiveArgs[ai]);
    }
    if (truncated && ctx && ctx.assumptions) {
      ctx.assumptions.raise(
        REASONS.HEAP_ESCAPE,
        'prototype-pollution provenance propagation exceeded VIA_HEAP_TRAVERSAL_LIMIT (' +
          BOUNDS.VIA_HEAP_TRAVERSAL_LIMIT + '); deeper argument cells were not scanned',
        loc || { file: (ctx.module && ctx.module.name) || '<input>', line: 0, col: 0, pos: 0 }
      );
    }
    if (outVia.length === 0) return res;
    const nextVal = D.attachViaIfFlowCarrier(res.value, outVia);
    if (nextVal === res.value) return res;
    return Object.assign({}, res, { value: nextVal });
  }

  async function applyBuiltinMethodCall(ctx, state, instr, thisValue, effectiveArgs, loc, callee) {
    const globalRes = await applyBuiltinGlobalCall(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
    if (globalRes) return propagateBuiltinVia(ctx, globalRes, thisValue, effectiveArgs, state, loc);
    if (!instr.methodName || !thisValue) return null;
    // User-assigned closure property overrides builtin prototype methods,
    // including when joined with a builtin method in a Disjunct callee.
    if (callee && (callee.kind === D.V.CLOSURE ||
        (callee.kind === D.V.DISJUNCT && callee.variants.some(v => v && (v.kind === D.V.CLOSURE || v.boundCall))))) {
      return null;
    }
    const isDirectMemberCall = !!(callee && callee.kind !== D.V.BOUND_METHOD && instr.thisArg);
    if (isDirectMemberCall && isDefinitelyNotCallable(ctx, state, instr, callee, thisValue)) {
      return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
    }
    const variants = D.disjunctVariants(thisValue);
    if (variants.length === 1) {
      const singleRes = await applyBuiltinOnVariant(ctx, state, instr, variants[0], effectiveArgs, loc, false);
      return propagateBuiltinVia(ctx, singleRes, thisValue, effectiveArgs, state, loc);
    }
    state = D.freezeState(state);
    const savedInstrThrew = ctx.step.instrThrew;
    let anyHandled = false;
    let outState = null;
    let throwOutState = null;
    let outVal = null;
    let anyThrew = false;
    let allThrew = true;
    let anyMayThrow = false;
    let thrownAcc = null;
    let baseStateIncluded = false;
    const survivingThis = [];
    const throwingThis = [];
    const joinVariantState = (s) => {
      if (s === state) {
        if (baseStateIncluded) return;
        baseStateIncluded = true;
      }
      outState = outState ? D.joinStates(outState, s, ctx.typeDB) : s;
    };
    const joinThrowState = (s) => {
      throwOutState = throwOutState ? D.joinStates(throwOutState, s, ctx.typeDB) : s;
    };
    let loopVariants = variants;
    ctx.step.instrThrew = false;
    const coalesced = await _arrayIter.coalesceSummaryIterVariants(ctx, state, instr, variants, effectiveArgs, loc, instr.methodName);
    const hasCoalesced = !!coalesced;
    if (coalesced) {
      anyHandled = true;
      const cr = coalesced.result;
      const cDefThrew = !!(cr.threw || ctx.step.instrThrew || D.isDefiniteThrow(cr.state));
      if (cDefThrew) {
        anyThrew = true;
        const cErr = cr.thrownValue || D.pendingThrown(cr.state) || D.opaque([], 'Error', loc);
        thrownAcc = thrownAcc ? D.join(thrownAcc, cErr, ctx.typeDB) : cErr;
        joinThrowState(cr.state);
        if (cr.state !== state) joinVariantState(cr.state);
      } else {
        joinVariantState(cr.state);
        allThrew = false;
        if (cr.mayThrow || D.mayThrow(cr.state)) anyMayThrow = true;
        if (cr.value && cr.value.kind !== D.V.BOTTOM) {
          outVal = outVal ? D.join(outVal, cr.value, ctx.typeDB) : cr.value;
        }
      }
      loopVariants = coalesced.remaining;
    }
    for (const tv of loopVariants) {
      let cachedTvCallee;
      let hasCachedTvCallee = false;
      if (isDirectMemberCall && callee.kind === D.V.DISJUNCT) {
        cachedTvCallee = propLookupForVariant(ctx, state, tv, {
          object: instr.thisArg, propName: instr.methodName, dest: instr.dest,
        }, loc);
        hasCachedTvCallee = true;
        if (isDefinitelyNotCallable(ctx, state, instr, cachedTvCallee, tv)) {
          anyHandled = true;
          anyThrew = true;
          throwingThis.push(tv);
          joinThrowState(state);
          const te = D.opaque([], 'TypeError', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
          continue;
        }
      }
      ctx.step.instrThrew = false;
      const r = await applyBuiltinOnVariant(ctx, state, instr, tv, effectiveArgs, loc, true);
      if (r) {
        anyHandled = true;
        const vDefThrew = !!(r.threw || ctx.step.instrThrew || D.isDefiniteThrow(r.state));
        if (vDefThrew) {
          anyThrew = true;
          throwingThis.push(tv);
          joinThrowState(r.state);
          const tvErr = r.thrownValue || D.pendingThrown(r.state) || D.opaque([], 'Error', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, tvErr, ctx.typeDB) : tvErr;
        } else {
          survivingThis.push(tv);
          joinVariantState(r.state);
          allThrew = false;
          if (r.mayThrow || D.mayThrow(r.state)) anyMayThrow = true;
          if (r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
      } else {
        // ECMA-262 §13.3.2 / §13.3.6.1: calling a method on `null`/`undefined`,
        // or on a variant whose property lookup provably yields a non-callable
        // value (e.g. `undefined` on a closed Object/primitive/boxed wrapper),
        // throws TypeError on that variant rather than returning an opaque value.
        if (tv && tv.kind === D.V.CONCRETE && (tv.value === null || tv.value === undefined)) {
          anyThrew = true;
          throwingThis.push(tv);
          joinThrowState(state);
          const te = D.opaque([], 'TypeError', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
          continue;
        }
        const tdbRes = resolveCallReturnViaDB(ctx, state, instr, tv, effectiveArgs, loc, callee, false);
        if (tdbRes) {
          allThrew = false;
          survivingThis.push(tv);
          const s2 = applyCallWrites(ctx, state, tv, effectiveArgs, tdbRes.desc, loc);
          joinVariantState(s2);
          outVal = outVal ? D.join(outVal, tdbRes.value, ctx.typeDB) : tdbRes.value;
        } else {
          const tvCallee = hasCachedTvCallee ? cachedTvCallee : propLookupForVariant(ctx, state, tv, {
            object: instr.thisArg, propName: instr.methodName, dest: instr.dest,
          }, loc);
          if (isDefinitelyNotCallable(ctx, state, instr, tvCallee, tv)) {
            anyThrew = true;
            throwingThis.push(tv);
            joinThrowState(state);
            const te = D.opaque([], 'TypeError', loc);
            thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
            continue;
          }
          allThrew = false;
          survivingThis.push(tv);
          joinVariantState(state);
          const reached = collectReachableHeapTaint(state, [tv, ...effectiveArgs]);
          let v2 = D.opaque(reached.chainIds, null, loc, reached.labels);
          if (tv && tv.kind === D.V.OPAQUE && tv.jsonDecoded && !tv.domCell &&
              instr.methodName === 'slice' &&
              !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.arrayNonIdxMutated))) {
            const sliceTampered = (pid) => {
              const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
              if (!pc) return false;
              if (D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'any')) return true;
              return !!(
                (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, 'slice')) ||
                (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, 'slice'))
              );
            };
            if (!sliceTampered('builtin:String.prototype') &&
                !sliceTampered('builtin:Array.prototype') &&
                !sliceTampered('builtin:Object.prototype')) {
              v2 = Object.freeze(Object.assign({}, v2, { jsonDecoded: true }));
            }
          }
          outVal = outVal ? D.join(outVal, v2, ctx.typeDB) : v2;
        }
      }
    }
    ctx.step.instrThrew = savedInstrThrew;
    if (!anyHandled) return null;
    if (anyThrew && allThrew) {
      return { state: throwOutState || outState || state, threw: true, thrownValue: thrownAcc || D.opaque([], 'Error', loc) };
    }
    let finalState = outState || state;
    if (anyThrew) {
      if (throwOutState && throwOutState !== state) {
        finalState = D.joinStates(finalState, throwOutState, ctx.typeDB);
      }
      finalState = D.setDefiniteThrow(finalState, false);
      finalState = D.setMayThrow(finalState, true);
      if (thrownAcc) finalState = D.addPendingThrown(finalState, thrownAcc);
    }
    const baseRes = propagateBuiltinVia(ctx, {
      state: finalState,
      value: outVal || D.concrete(undefined, undefined, loc),
      mayThrow: anyThrew || anyMayThrow,
    }, thisValue, effectiveArgs, state, loc);
    // ECMA-262 §13.3.6.1: when a method call on a Disjunct receiver provably
    // throws on some variants (`throwingThis`, e.g. `null`/`undefined` or a
    // non-callable own JSON property) and succeeds on others (`survivingThis`),
    // split the normal continuation (receiver narrowed to `survivingThis`) from
    // the throwing continuation (receiver narrowed to `throwingThis`) so both
    // normal flow and any enclosing `catch` handler stay exact.
    if (anyThrew && !hasCoalesced && instr.thisArg != null &&
        survivingThis.length > 0 && throwingThis.length > 0) {
      const narrowedOk = D.joinMany(survivingThis, ctx.typeDB);
      const narrowedErr = D.joinMany(throwingThis, ctx.typeDB);
      // Freeze both arm bases first: `state` is transiently mutable inside
      // `worklist.js`, so mutating `okSt` and `errSt` without freezing would
      // alias both arms onto the same mutable state object.
      const okBase = D.freezeState(outState || state);
      const errBase = D.freezeState(throwOutState || state);
      const curFn = (ctx && ctx.module && ctx.step.currentFnId)
        ? getFunctionById(ctx.module, ctx.step.currentFnId)
        : null;
      const callerDefs = curFn && curFn._defs;
      let okSt = D.setDefiniteThrow(okBase, false);
      if (D.getReg(okSt, instr.thisArg) === thisValue && narrowedOk && narrowedOk !== thisValue) {
        okSt = D.refineReg(okSt, instr.thisArg, narrowedOk);
        if (callerDefs) okSt = refineClosureCellIfRead(okSt, callerDefs, instr.thisArg, narrowedOk);
      }
      let errSt = errBase;
      if (D.getReg(errSt, instr.thisArg) === thisValue && narrowedErr && narrowedErr !== thisValue) {
        errSt = D.refineReg(errSt, instr.thisArg, narrowedErr);
        if (callerDefs) errSt = refineClosureCellIfRead(errSt, callerDefs, instr.thisArg, narrowedErr);
      }
      return Object.assign({}, baseRes, {
        splitOutputs: [
          { state: okSt, value: baseRes.value, mayThrow: anyMayThrow },
          { state: errSt, value: D.bottom(), threw: true, thrownValue: thrownAcc || D.opaque([], 'TypeError', loc) },
        ],
      });
    }
    return baseRes;
  }

  return {
    applyBuiltinOnVariant,
    deepCloneValue: _core.deepCloneValue,
    serializeConcreteHeapJson: _core.serializeConcreteHeapJson,
    materializeJsonValue: _core.materializeJsonValue,
    isSafeBaseUrlArg: _web.isSafeBaseUrlArg,
    constructLiveUrl: _web.constructLiveUrl,
    applyBuiltinGlobalCall: _core.applyBuiltinGlobalCall,
    applyBuiltinMethodCall,
  };
}

module.exports = { createBuiltins };

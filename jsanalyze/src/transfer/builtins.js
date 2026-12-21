// transfer/builtins.js — Modular dispatcher for JS & Web-API builtins.
// Composes focused domain handler modules under `src/transfer/builtins/`
// with exact dispatch ordering and zero circular requires.

'use strict';

const D = require('../domain.js');
const SMT = require('../smt.js');
const { createCoreBuiltins } = require('./builtins/core.js');
const { createArrayBuiltins } = require('./builtins/array.js');
const { createObjectBuiltins } = require('./builtins/object.js');
const { createCollectionBuiltins } = require('./builtins/collections.js');
const { createWebBuiltins } = require('./builtins/web.js');
const { createStringRegexpBuiltins } = require('./builtins/string-regexp.js');

function decodeBase64Strict(raw) { return SMT.decodeBase64Latin1(raw); }
function encodeBase64Latin1(raw) { return SMT.encodeBase64Latin1(raw); }
function decodeUriSafe(raw, isComponent) { return SMT.decodePercentUtf8(raw, !isComponent); }

function createBuiltins(deps) {
  const {
    resolveCallReturnViaDB, applyCallWrites, collectReachableHeapTaint,
    propLookupForVariant, isDefinitelyNotCallable,
  } = deps;
  const baseDeps = Object.assign(Object.create(deps), {
    decodeBase64Strict,
    encodeBase64Latin1,
    decodeUriSafe,
  });

  const _web = createWebBuiltins(baseDeps);
  const _core = createCoreBuiltins(baseDeps);
  const _array = createArrayBuiltins(baseDeps);
  const _object = createObjectBuiltins(baseDeps);
  const _collections = createCollectionBuiltins(baseDeps);
  const _stringRegexp = createStringRegexpBuiltins(baseDeps);

  const handlers = [
    _core.handleFunctionAndPromise,
    _array.handleInstances,
    _object.handle,
    _collections.handleDefaultIterators,
    _collections.handleGroupBy,
    _web.handleMessaging,
    _collections.handleInstances,
    _web.handleInstances,
    _core.handleStatics,
    _array.handleStatics,
    _web.handleStatics,
    _core.handlePrimitives,
    _stringRegexp.handle,
    _array.handleOpaqueIter,
  ];

  async function applyBuiltinOnVariant(ctx, state, instr, tv, effectiveArgs, loc, weak) {
    const m = instr.methodName;
    if (!m || !tv || tv.kind === D.V.BOTTOM) return null;
    for (let i = 0; i < handlers.length; i++) {
      const res = await handlers[i](ctx, state, instr, tv, effectiveArgs, loc, weak, m);
      if (res) return res;
    }
    return null;
  }

  const applyBuiltinGlobalCall = _core.applyBuiltinGlobalCall;

  function propagateBuiltinVia(ctx, res, thisValue, effectiveArgs, state) {
    if (!ctx || !ctx._protoWrites || !res || res.threw || !res.value) return res;
    const outLabels = res.value.labels;
    if (!outLabels || outLabels.size === 0) return res;
    const outVia = [];
    const seen = new Set();
    const collectFromVal = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      const vVia = D.collectVia(v);
      if (vVia && vVia.length > 0 && v.labels && v.labels.size > 0) {
        let overlap = false;
        for (const l of v.labels) { if (outLabels.has(l)) { overlap = true; break; } }
        if (overlap) {
          for (let i = 0; i < vVia.length; i++) {
            const st = vVia[i];
            const k = D.viaStepKey(st);
            if (!seen.has(k)) { seen.add(k); outVia.push(st); }
          }
        }
      }
      if (state && state.heap) {
        const vars = D.disjunctVariants(v);
        for (let vi = 0; vi < vars.length; vi++) {
          const vv = vars[vi];
          if (!vv || vv.kind !== D.V.OBJECT || !vv.objId) continue;
          const cell = D.overlayGet(state.heap, vv.objId);
          if (!cell) continue;
          if (cell.fields) {
            for (const fk in cell.fields) {
              const fv = cell.fields[fk];
              if (fv && fv.labels && fv.labels.size > 0) {
                const fvVia = D.collectVia(fv);
                if (fvVia && fvVia.length > 0) {
                  for (let i = 0; i < fvVia.length; i++) {
                    const k = D.viaStepKey(fvVia[i]);
                    if (!seen.has(k)) { seen.add(k); outVia.push(fvVia[i]); }
                  }
                }
              }
            }
          }
          const anyE = D.cellMeta(cell, 'any');
          if (anyE && anyE.labels && anyE.labels.size > 0) {
            const aeVia = D.collectVia(anyE);
            if (aeVia && aeVia.length > 0) {
              for (let i = 0; i < aeVia.length; i++) {
                const k = D.viaStepKey(aeVia[i]);
                if (!seen.has(k)) { seen.add(k); outVia.push(aeVia[i]); }
              }
            }
          }
        }
      }
    };
    collectFromVal(thisValue);
    if (Array.isArray(effectiveArgs)) {
      for (let ai = 0; ai < effectiveArgs.length; ai++) collectFromVal(effectiveArgs[ai]);
    }
    if (outVia.length === 0) return res;
    const nextVal = D.withVia(res.value, outVia);
    if (nextVal === res.value) return res;
    return Object.assign({}, res, { value: nextVal });
  }

  async function applyBuiltinMethodCall(ctx, state, instr, thisValue, effectiveArgs, loc, callee) {
    const globalRes = await applyBuiltinGlobalCall(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
    if (globalRes) return propagateBuiltinVia(ctx, globalRes, thisValue, effectiveArgs, state);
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
      return propagateBuiltinVia(ctx, singleRes, thisValue, effectiveArgs, state);
    }
    const savedInstrThrew = ctx._instrThrew;
    let anyHandled = false;
    let outState = null;
    let outVal = null;
    let anyThrew = false;
    let allThrew = true;
    let anyMayThrow = false;
    let thrownAcc = null;
    let baseStateIncluded = false;
    const joinVariantState = (s) => {
      if (s === state) {
        if (baseStateIncluded) return;
        baseStateIncluded = true;
      }
      outState = outState ? D.joinStates(outState, s, ctx.typeDB) : s;
    };
    let loopVariants = variants;
    ctx._instrThrew = false;
    const coalesced = await _array.coalesceSummaryIterVariants(ctx, state, instr, variants, effectiveArgs, loc, instr.methodName);
    if (coalesced) {
      anyHandled = true;
      const cr = coalesced.result;
      const cDefThrew = !!(cr.threw || ctx._instrThrew || D.isDefiniteThrow(cr.state));
      if (cDefThrew) {
        anyThrew = true;
        const cErr = cr.thrownValue || D.pendingThrown(cr.state) || D.opaque([], 'Error', loc);
        thrownAcc = thrownAcc ? D.join(thrownAcc, cErr, ctx.typeDB) : cErr;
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
          const te = D.opaque([], 'TypeError', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
          continue;
        }
      }
      ctx._instrThrew = false;
      const r = await applyBuiltinOnVariant(ctx, state, instr, tv, effectiveArgs, loc, true);
      if (r) {
        anyHandled = true;
        const vDefThrew = !!(r.threw || ctx._instrThrew || D.isDefiniteThrow(r.state));
        if (vDefThrew) {
          anyThrew = true;
          const tvErr = r.thrownValue || D.pendingThrown(r.state) || D.opaque([], 'Error', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, tvErr, ctx.typeDB) : tvErr;
          if (r.state !== state) joinVariantState(r.state);
        } else {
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
          const te = D.opaque([], 'TypeError', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
          continue;
        }
        const tdbRes = resolveCallReturnViaDB(ctx, state, instr, tv, effectiveArgs, loc, callee, false);
        if (tdbRes) {
          allThrew = false;
          const s2 = applyCallWrites(ctx, state, tv, effectiveArgs, tdbRes.desc, loc);
          joinVariantState(s2);
          outVal = outVal ? D.join(outVal, tdbRes.value, ctx.typeDB) : tdbRes.value;
        } else {
          const tvCallee = hasCachedTvCallee ? cachedTvCallee : propLookupForVariant(ctx, state, tv, {
            object: instr.thisArg, propName: instr.methodName, dest: instr.dest,
          }, loc);
          if (isDefinitelyNotCallable(ctx, state, instr, tvCallee, tv)) {
            anyThrew = true;
            const te = D.opaque([], 'TypeError', loc);
            thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
            continue;
          }
          allThrew = false;
          joinVariantState(state);
          const reached = collectReachableHeapTaint(state, [tv, ...effectiveArgs]);
          const v2 = D.opaque(reached.chainIds, null, loc, reached.labels);
          outVal = outVal ? D.join(outVal, v2, ctx.typeDB) : v2;
        }
      }
    }
    ctx._instrThrew = savedInstrThrew;
    if (!anyHandled) return null;
    if (anyThrew && allThrew) {
      return { state: outState || state, threw: true, thrownValue: thrownAcc || D.opaque([], 'Error', loc) };
    }
    let finalState = outState || state;
    if (anyThrew) {
      finalState = D.setDefiniteThrow(finalState, false);
      finalState = D.setMayThrow(finalState, true);
      if (thrownAcc) finalState = D.addPendingThrown(finalState, thrownAcc);
    }
    return propagateBuiltinVia(ctx, {
      state: finalState,
      value: outVal || D.concrete(undefined, undefined, loc),
      mayThrow: anyThrew || anyMayThrow,
    }, thisValue, effectiveArgs, state);
  }

  return {
    applyBuiltinOnVariant,
    deepCloneValue: _core.deepCloneValue,
    serializeConcreteHeapJson: _core.serializeConcreteHeapJson,
    isSafeBaseUrlArg: _web.isSafeBaseUrlArg,
    constructLiveUrl: _web.constructLiveUrl,
    applyBuiltinGlobalCall: _core.applyBuiltinGlobalCall,
    applyBuiltinMethodCall,
  };
}

module.exports = { createBuiltins };

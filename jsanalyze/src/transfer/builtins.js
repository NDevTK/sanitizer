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

  async function applyBuiltinMethodCall(ctx, state, instr, thisValue, effectiveArgs, loc, callee) {
    const globalRes = await applyBuiltinGlobalCall(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
    if (globalRes) return globalRes;
    if (!instr.methodName || !thisValue) return null;
    // User-assigned closure property overrides builtin prototype methods,
    // including when joined with a builtin method in a Disjunct callee.
    if (callee && (callee.kind === D.V.CLOSURE ||
        (callee.kind === D.V.DISJUNCT && callee.variants.some(v => v && (v.kind === D.V.CLOSURE || v.boundCall))))) {
      return null;
    }
    const variants = D.disjunctVariants(thisValue);
    if (variants.length === 1) {
      return await applyBuiltinOnVariant(ctx, state, instr, variants[0], effectiveArgs, loc, false);
    }
    let anyHandled = false;
    let outState = null;
    let outVal = null;
    let anyThrew = false;
    let allThrew = true;
    let anyMayThrow = false;
    let thrownAcc = null;
    for (const tv of variants) {
      const r = await applyBuiltinOnVariant(ctx, state, instr, tv, effectiveArgs, loc, true);
      if (r) {
        anyHandled = true;
        outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
        if (r.threw) {
          anyThrew = true;
          const tvErr = r.thrownValue || D.opaque([], 'Error', loc);
          thrownAcc = thrownAcc ? D.join(thrownAcc, tvErr, ctx.typeDB) : tvErr;
        } else {
          allThrew = false;
          if (r.mayThrow) anyMayThrow = true;
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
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
          outState = outState ? D.joinStates(outState, state, ctx.typeDB) : state;
          continue;
        }
        const tdbRes = resolveCallReturnViaDB(ctx, state, instr, tv, effectiveArgs, loc, callee, false);
        if (tdbRes) {
          allThrew = false;
          const s2 = applyCallWrites(ctx, state, tv, effectiveArgs, tdbRes.desc, loc);
          outState = outState ? D.joinStates(outState, s2, ctx.typeDB) : s2;
          outVal = outVal ? D.join(outVal, tdbRes.value, ctx.typeDB) : tdbRes.value;
        } else {
          const tvCallee = propLookupForVariant(ctx, state, tv, {
            object: instr.thisArg, propName: instr.methodName, dest: instr.dest,
          }, loc);
          if (isDefinitelyNotCallable(ctx, state, instr, tvCallee, tv)) {
            anyThrew = true;
            const te = D.opaque([], 'TypeError', loc);
            thrownAcc = thrownAcc ? D.join(thrownAcc, te, ctx.typeDB) : te;
            outState = outState ? D.joinStates(outState, state, ctx.typeDB) : state;
            continue;
          }
          allThrew = false;
          outState = outState ? D.joinStates(outState, state, ctx.typeDB) : state;
          const reached = collectReachableHeapTaint(state, [tv, ...effectiveArgs]);
          const v2 = D.opaque(reached.chainIds, null, loc, reached.labels);
          outVal = outVal ? D.join(outVal, v2, ctx.typeDB) : v2;
        }
      }
    }
    if (!anyHandled) return null;
    if (anyThrew && allThrew) {
      return { state: outState || state, threw: true, thrownValue: thrownAcc || D.opaque([], 'Error', loc) };
    }
    let finalState = outState || state;
    if (anyThrew && thrownAcc) {
      finalState = D.addPendingThrown(finalState, thrownAcc);
    }
    return {
      state: finalState,
      value: outVal || D.concrete(undefined, undefined, loc),
      mayThrow: anyThrew || anyMayThrow,
    };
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

// transfer/builtins/core-promise.js — Function.prototype.{call,apply,bind} & Promise instance/static builtins
// Strictly iterative, catch-free Function/Promise builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const { checkBudget } = require('../../pipeline/context.js');
const { pushFrameEnv, popFrameEnv } = require('../frame-env.js');

function createCorePromise(deps, hooks) {
  const {
    PROMISE_METHODS, hasOwn, dbType, wrapPromiseValue, collectReachableHeapTaint,
    writeHeapCell, invokeCalleeValue, expandSpreadArgs, getSpreadTail, withSpreadTail,
    siteObjId, promiseBoxFor, promiseResolverValues, withPromiseBox, derivedPromiseBox,
    linkPromisePassThrough, promiseResolvedWith, isArrayCell, isMapCell, isSetCell,
    isGeneratorCell, collectSetElements, collectMapEntries, inspectArrayCell,
    allocArrayFromValues, isCallableValue, materializeCustomIterable, resolveProxyChain,
  } = deps;
  const { isSymbolVal } = hooks;

  async function invokePromiseReaction(ctx, state, instr, cb, args, loc, kind, calleeName) {
    const saved = pushFrameEnv(ctx, {
      callbackTrigger: Object.freeze({
        phase: 'promise',
        kind,
        name: null,
        event: null,
        calleeName,
        registrationSite: loc || null,
      }),
    });
    try {
      return await invokeCalleeValue(ctx, state, instr, cb, D.concrete(undefined, undefined, loc), args, loc);
    } finally {
      popFrameEnv(ctx, saved);
    }
  }

  // Queue a reaction on a promise box, once per (call site, callback).
  function addBoxWaiter(list, cb, loc, instr) {
    const key = (instr && instr._id != null ? instr._id : '?') + '|' + D.valueFingerprint(cb);
    for (let i = 0; i < list.length; i++) {
      if (list[i].key === key) { list[i].cb = cb; return; }
    }
    list.push({ key, cb, loc, instr });
  }

  // The promise that `then` / `catch` on a boxed promise returns:
  // `known` (what the synchronous evaluation already produced, if
  // anything) plus a box of its own that later reactions settle.
  // `passFulfil` / `passReject`: the parent's outcome of that kind
  // has no handler here and becomes this promise's outcome.
  function derivedPromise(ctx, parentBox, instr, known, loc, passFulfil, passReject) {
    if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
    const dbox = derivedPromiseBox(ctx, parentBox, instr);
    const adopt = (slot, val) => {
      if (!val) return;
      const prev = dbox[slot];
      const next = prev ? D.join(prev, val) : val;
      if (!prev || D.valueFingerprint(next) !== D.valueFingerprint(prev)) {
        dbox[slot] = next;
        ctx.epochs.promise = (ctx.epochs.promise || 0) + 1;
      }
    };
    if (passFulfil) {
      linkPromisePassThrough(ctx, parentBox, dbox, 'fulfil');
      adopt('value', parentBox.value);
    }
    if (passReject) {
      linkPromisePassThrough(ctx, parentBox, dbox, 'reject');
      adopt('rejected', parentBox.rejected);
    }
    return withPromiseBox(known, dbox, loc);
  }

  // A value `then` / `catch` / `finally` can call: a user
  // function, a bound function, a native method, or a promise
  // resolver (`p.then(resolve)`).
  function isReactionCallable(v) {
    return !!(v && (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall ||
      v._promiseResolveToken || v._promiseRejectToken));
  }

  // Extract fulfillment and rejection outcomes from a Promise, thenable, disjunct,
  // or ordinary value (strictly iterative). `explicitRej` distinguishes an actual
  // known rejection (`Promise.reject`, rejected `_promiseBox`, throwing thenable)
  // from an opaque Promise that might reject at runtime.
  async function extractPromiseOutcomes(ctx, state, instr, rawVal, loc, tag) {
    let curState = state;
    let fulVal = null;
    let rejVal = null;
    let explicitRejVal = null;
    let canFulfill = false;
    let canReject = false;
    let definiteReject = false;
    const seen = new Set();
    const seenBoxes = new Set();
    const adoptedObjIds = new Set();
    const checkedNonThenableObjIds = new Set();
    const queue = [rawVal];
    let qHead = 0;
    let budgetTruncated = null;
    const addFul = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      canFulfill = true;
      fulVal = fulVal ? D.join(fulVal, v, ctx.typeDB) : v;
    };
    const addRej = (v, isExplicit) => {
      if (!v || v.kind === D.V.BOTTOM) return;
      canReject = true;
      rejVal = rejVal ? D.join(rejVal, v, ctx.typeDB) : v;
      if (isExplicit) {
        explicitRejVal = explicitRejVal ? D.join(explicitRejVal, v, ctx.typeDB) : v;
      }
    };
    while (qHead < queue.length) {
      const cur = queue[qHead++];
      if (!cur || cur.kind === D.V.BOTTOM) continue;
      if (seen.has(cur)) continue;
      seen.add(cur);
      if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) queue.push(cur.variants[i]);
        continue;
      }
      const isPromise = cur.typeName === 'Promise' || !!cur._promiseBox ||
        !!cur.resolutionValue || !!cur.rejectionValue;
      if (isPromise) {
        const box = cur._promiseBox || null;
        if (box) {
          if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
          if (seenBoxes.has(box) && !cur.resolutionValue && !cur.rejectionValue && !cur.innerType) continue;
          seenBoxes.add(box);
        }
        const f = (box && box.value)
          ? (cur.resolutionValue ? D.join(cur.resolutionValue, box.value, ctx.typeDB) : box.value)
          : cur.resolutionValue;
        const r = (box && box.rejected)
          ? (cur.rejectionValue ? D.join(cur.rejectionValue, box.rejected, ctx.typeDB) : box.rejected)
          : cur.rejectionValue;
        if (f) {
          addFul(f);
          if (r) addRej(r, true);
        } else if (r) {
          addRej(r, true);
        } else if (cur.innerType) {
          const validType = ctx.typeDB && dbType(ctx.typeDB, cur.innerType) ? cur.innerType : null;
          let fv = D.opaque(cur.assumptionIds || [], validType, loc, cur.labels);
          if (cur.formula) fv = D.withFormula(fv, cur.formula);
          if (cur.sanitizedFor && cur.labels && cur.labels.size > 0) {
            fv = D.withSanitizedFor(fv, cur.sanitizedFor);
          }
          if (cur.jsonDecoded) {
            fv = Object.freeze(Object.assign({}, fv, { jsonDecoded: true }));
          }
          addFul(fv);
          addRej(D.opaque([], null, loc), false);
        } else {
          let fv = D.opaque(cur.assumptionIds || [], null, loc, cur.labels);
          if (cur.formula) fv = D.withFormula(fv, cur.formula);
          if (cur.sanitizedFor && cur.labels && cur.labels.size > 0) {
            fv = D.withSanitizedFor(fv, cur.sanitizedFor);
          }
          addFul(fv);
          addRej(D.opaque([], null, loc), false);
        }
        continue;
      }
      if (cur.kind === D.V.OBJECT && cur.objId) {
        if (adoptedObjIds.has(cur.objId)) continue;
        if (!checkedNonThenableObjIds.has(cur.objId)) {
          if (ctx && ctx.budget && checkBudget(ctx.budget, null, null, false)) {
            if (!budgetTruncated) budgetTruncated = [];
            budgetTruncated.push(cur);
            continue;
          }
          const adopted = await promiseResolvedWith(ctx, curState, instr, cur, loc, tag || 'pout');
          if (adopted) {
            adoptedObjIds.add(cur.objId);
            curState = adopted.state;
            if (adopted.value) queue.push(adopted.value);
            continue;
          }
          checkedNonThenableObjIds.add(cur.objId);
        }
      }
      addFul(cur);
    }
    if (budgetTruncated && budgetTruncated.length > 0) {
      const remLabels = new Set();
      const remIds = [];
      const remIdSet = new Set();
      const addId = (id) => {
        if (id != null && !remIdSet.has(id)) { remIdSet.add(id); remIds.push(id); }
      };
      const remSeen = new Set();
      const remStack = budgetTruncated.slice();
      while (remStack.length > 0) {
        const rv = remStack.pop();
        if (!rv || rv.kind === D.V.BOTTOM || remSeen.has(rv)) continue;
        remSeen.add(rv);
        if (rv.labels && rv.labels.size > 0) {
          for (const l of rv.labels) remLabels.add(l);
        }
        if (Array.isArray(rv.assumptionIds)) {
          for (let ai = 0; ai < rv.assumptionIds.length; ai++) addId(rv.assumptionIds[ai]);
        }
        if (rv.kind === D.V.DISJUNCT && Array.isArray(rv.variants)) {
          for (let vi = 0; vi < rv.variants.length; vi++) remStack.push(rv.variants[vi]);
        }
        if (rv.resolutionValue) remStack.push(rv.resolutionValue);
        if (rv.rejectionValue) remStack.push(rv.rejectionValue);
        if (rv._promiseBox) {
          if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
          if (rv._promiseBox.value) remStack.push(rv._promiseBox.value);
          if (rv._promiseBox.rejected) remStack.push(rv._promiseBox.rejected);
        }
      }
      const fallback = D.opaque(remIds, null, loc, remLabels.size > 0 ? remLabels : null);
      addFul(fallback);
      addRej(fallback, false);
    }
    definiteReject = canReject && !canFulfill;
    return { state: curState, fulVal, rejVal, explicitRejVal, canFulfill, canReject, definiteReject };
  }

  function handleFunctionAndPromise(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 1. Function.prototype.call / apply / bind ---
    let tvCallable = isCallableValue(ctx, tv) ||
      !!(tv && tv.kind === D.V.OPAQUE && tv.typeName === 'Function');
    if (!tvCallable && (m === 'call' || m === 'apply' || m === 'bind') &&
        tv && tv.kind === D.V.OBJECT && tv.objId) {
      const pCell = D.overlayGet(state.heap, tv.objId);
      if (pCell && pCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, tv, 'apply');
        if (chain.traps.length > 0 || chain.revoked || chain.targets.some(t => isCallableValue(ctx, t))) {
          tvCallable = true;
        }
      }
    }
    if ((m === 'call' || m === 'apply' || m === 'bind') && tvCallable) {
      const boundThis = effectiveArgs.length > 0 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc);
      if (m === 'bind') {
        const boundArgs = effectiveArgs.slice(1);
        const fnCell = siteObjId(ctx, state, instr, 'bfn');
        const boundVal = Object.freeze(Object.assign(
          {},
          D.opaque(tv.assumptionIds || [], 'Function', loc, tv.labels),
          {
            fnCell,
            // One specific function object: never blended with another
            // bound function when values are joined (see domain.join).
            entityId: 'bfn:' + fnCell,
            boundCall: Object.freeze({
              target: tv,
              thisArg: boundThis,
              args: Object.freeze(boundArgs),
            }),
          }
        ));
        return { state, value: boundVal };
      }
      if (m === 'call') {
        const callArgs = effectiveArgs.slice(1);
        const st = getSpreadTail(effectiveArgs);
        if (st) {
          withSpreadTail(
            callArgs,
            st.tail,
            Math.max(0, st.tailStart - 1),
            Math.max(0, st.minLen - 1),
            st.exactMaxLen != null ? Math.max(0, st.exactMaxLen - 1) : undefined
          );
        }
        return invokeCalleeValue(ctx, state, instr, tv, boundThis, callArgs, loc);
      }
      const arrArg = effectiveArgs[1];
      if (!arrArg || (arrArg.kind === D.V.CONCRETE && arrArg.value == null)) {
        return invokeCalleeValue(ctx, state, instr, tv, boundThis, [], loc);
      }
      const finishApply = (exp) => {
        if (exp.threw) return { state: exp.state, value: D.bottom(), threw: true };
        return invokeCalleeValue(ctx, exp.state, instr, tv, boundThis, exp.args, loc);
      };
      const expOrP = expandSpreadArgs(ctx, state, instr, [arrArg], [0], loc, { arrayLike: true });
      if (expOrP && typeof expOrP.then === 'function') return expOrP.then(finishApply);
      return finishApply(expOrP);
    }

    // --- 2. Promise.prototype.then / catch / finally value chaining ---
    if (PROMISE_METHODS.has(m) && tv.typeName === 'Promise') {
      return (async () => {
      const db = ctx.typeDB;
      const box = tv._promiseBox || null;
      if (box && ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
      const curRes = (box && box.value)
        ? (tv.resolutionValue ? D.join(tv.resolutionValue, box.value) : box.value)
        : tv.resolutionValue;
      const curRej = (box && box.rejected)
        ? (tv.rejectionValue ? D.join(tv.rejectionValue, box.rejected) : box.rejected)
        : tv.rejectionValue;
      let resolvedParam = null;
      if (curRes) {
        resolvedParam = curRes;
      } else if (tv.innerType) {
        const validType = db && dbType(db, tv.innerType) ? tv.innerType : null;
        resolvedParam = D.opaque(tv.assumptionIds || [], validType, loc, tv.labels);
        if (tv.formula) resolvedParam = D.withFormula(resolvedParam, tv.formula);
        if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) {
          resolvedParam = D.withSanitizedFor(resolvedParam, tv.sanitizedFor);
        }
        if (tv.jsonDecoded) {
          resolvedParam = Object.freeze(Object.assign({}, resolvedParam, { jsonDecoded: true }));
        }
      } else if (!curRej) {
        resolvedParam = D.opaque(tv.assumptionIds || [], null, loc, tv.labels);
        if (tv.formula) resolvedParam = D.withFormula(resolvedParam, tv.formula);
        if (tv.sanitizedFor) resolvedParam = D.withSanitizedFor(resolvedParam, tv.sanitizedFor);
      }
      const rejectedParam = curRej || D.opaque([], null, loc);
      if (m === 'finally') {
        const onFinally = effectiveArgs[0];
        if (onFinally && !(onFinally.kind === D.V.CONCRETE && onFinally.value == null)) {
          const hasFinCb = D.disjunctVariants(onFinally).some(v =>
            isReactionCallable(v));
          if (hasFinCb) {
            const prevThrows = D.getThrows(state);
            const prevFlag = ctx.step.instrThrew;
            const callSt = D.clearThrows(state);
            ctx.step.instrThrew = false;
            const res = await invokePromiseReaction(
              ctx, callSt, instr, onFinally, [], loc, 'promise-finally', 'Promise.finally'
            );
            const thrown = D.pendingThrown(res.state);
            const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(res.state);
            ctx.step.instrThrew = prevFlag;
            let nextSt = D.withThrows(res.state, prevThrows);
            let finOut = null;
            if (!defThrew && res.value && res.value.kind !== D.V.BOTTOM) {
              finOut = await extractPromiseOutcomes(ctx, nextSt, instr, res.value, loc, 'pfin');
              nextSt = finOut.state;
            }
            let finRej = thrown || null;
            if (finOut && finOut.explicitRejVal) {
              finRej = finRej ? D.join(finRej, finOut.explicitRejVal, ctx.typeDB) : finOut.explicitRejVal;
            }
            const finDefReject = defThrew || !!(finOut && finOut.definiteReject);
            if (finDefReject && finRej) {
              return { state: nextSt, value: wrapPromiseValue(null, loc, finRej) };
            }
            if (finRej) {
              const combinedRej = curRej ? D.join(curRej, finRej, ctx.typeDB) : finRej;
              const combinedVal = wrapPromiseValue(resolvedParam, loc, combinedRej);
              if (box) {
                return {
                  state: nextSt,
                  value: derivedPromise(ctx, box, instr, combinedVal, loc, true, true),
                };
              }
              return { state: nextSt, value: combinedVal };
            }
            return { state: nextSt, value: tv };
          }
        }
        return { state, value: tv };
      }
      if (m === 'then') {
        const onFulfilled = effectiveArgs[0];
        const onRejected = effectiveArgs[1];
        const hasFulfillArg = !!(onFulfilled && !(onFulfilled.kind === D.V.CONCRETE && onFulfilled.value == null));
        const hasRejectArg = !!(onRejected && !(onRejected.kind === D.V.CONCRETE && onRejected.value == null));
        if (!hasFulfillArg && !hasRejectArg) {
          return { state, value: tv };
        }
        if (box) {
          if (hasFulfillArg) addBoxWaiter(box.onFulfilled, onFulfilled, loc, instr);
          if (hasRejectArg) addBoxWaiter(box.onRejected, onRejected, loc, instr);
        }
        let outVal = null;
        if (hasFulfillArg && resolvedParam) {
          const hasUserCb = D.disjunctVariants(onFulfilled).some(v =>
            isReactionCallable(v));
          if (hasUserCb) {
            const prevThrows = D.getThrows(state);
            const prevFlag = ctx.step.instrThrew;
            const callSt = D.clearThrows(state);
            ctx.step.instrThrew = false;
            const res = await invokePromiseReaction(
              ctx, callSt, instr, onFulfilled, [resolvedParam], loc, 'promise-fulfill', 'Promise.then'
            );
            const thrown = D.pendingThrown(res.state);
            const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(res.state);
            ctx.step.instrThrew = prevFlag;
            const hasThrown = !!thrown;
            const passthroughRej = !hasRejectArg ? curRej : null;
            const combinedRej = (hasThrown && passthroughRej)
              ? D.join(passthroughRej, thrown)
              : (hasThrown ? thrown : passthroughRej);
            outVal = wrapPromiseValue(defThrew ? null : res.value, loc, combinedRej);
            state = D.withThrows(res.state, prevThrows);
          } else {
            const reached = collectReachableHeapTaint(state, [resolvedParam, onFulfilled]);
            outVal = D.opaque(reached.chainIds, 'Promise', loc, reached.labels);
            if (!hasRejectArg && curRej) {
              outVal = Object.freeze(Object.assign({}, outVal, { rejectionValue: curRej }));
            }
          }
        } else if (!hasFulfillArg && resolvedParam) {
          outVal = wrapPromiseValue(resolvedParam, loc);
        }
        const canReject = !!(curRej || !curRes || box);
        if (hasRejectArg && canReject) {
          const hasRejCb = D.disjunctVariants(onRejected).some(v =>
            isReactionCallable(v));
          if (hasRejCb) {
            const prevThrows = D.getThrows(state);
            const prevFlag = ctx.step.instrThrew;
            const callSt = D.clearThrows(state);
            ctx.step.instrThrew = false;
            const rjRes = await invokePromiseReaction(
              ctx, callSt, instr, onRejected, [rejectedParam], loc, 'promise-reject', 'Promise.then'
            );
            const thrown = D.pendingThrown(rjRes.state);
            const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(rjRes.state);
            ctx.step.instrThrew = prevFlag;
            const hasThrown = !!thrown;
            const wrappedRj = wrapPromiseValue(defThrew ? null : rjRes.value, loc, hasThrown ? thrown : null);
            outVal = outVal ? D.join(outVal, wrappedRj) : wrappedRj;
            state = D.withThrows(rjRes.state, prevThrows);
          } else if (curRej) {
            const reached = collectReachableHeapTaint(state, [rejectedParam, onRejected]);
            const w = D.opaque(reached.chainIds, 'Promise', loc, reached.labels);
            outVal = outVal ? D.join(outVal, w) : w;
          }
        }
        if (box) {
          // The promise `.then()` returns has its own box: the reactions
          // settle it when they run (now, or later from the fixpoint),
          // and an outcome with no handler passes through unchanged.
          return {
            state,
            value: derivedPromise(ctx, box, instr, outVal, loc, !hasFulfillArg, !hasRejectArg),
          };
        }
        return { state, value: outVal || tv };
      }
      if (m === 'catch') {
        const onRejected = effectiveArgs[0];
        const hasCatchArg = !!(onRejected && !(onRejected.kind === D.V.CONCRETE && onRejected.value == null));
        if (box && hasCatchArg) addBoxWaiter(box.onRejected, onRejected, loc, instr);
        const canReject = !!(curRej || !curRes || box);
        const hasUserCb = canReject && onRejected && D.disjunctVariants(onRejected).some(v =>
          v && (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall));
        if (hasUserCb) {
          const prevThrows = D.getThrows(state);
          const prevFlag = ctx.step.instrThrew;
          const callSt = D.clearThrows(state);
          ctx.step.instrThrew = false;
          const res = await invokePromiseReaction(
            ctx, callSt, instr, onRejected, [rejectedParam], loc, 'promise-reject', 'Promise.catch'
          );
          const thrown = D.pendingThrown(res.state);
          const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(res.state);
          ctx.step.instrThrew = prevFlag;
          const hasThrown = !!thrown;
          const caughtVal = wrapPromiseValue(defThrew ? null : res.value, loc, hasThrown ? thrown : null);
          const nextSt = D.withThrows(res.state, prevThrows);
          const caughtOut = resolvedParam ? D.join(wrapPromiseValue(resolvedParam, loc), caughtVal) : caughtVal;
          if (box) {
            return { state: nextSt, value: derivedPromise(ctx, box, instr, caughtOut, loc, true, false) };
          }
          return { state: nextSt, value: caughtOut };
        }
        if (box && hasCatchArg) {
          return {
            state,
            value: derivedPromise(ctx, box, instr, resolvedParam ? wrapPromiseValue(resolvedParam, loc) : null, loc, true, false),
          };
        }
        return { state, value: tv };
      }
      return null;
      })();
    }
    return null;
  }

  async function handlePromiseStatic(ctx, state, instr, m, effectiveArgs, loc) {
    if (m === 'resolve') {
      const adopted = await promiseResolvedWith(ctx, state, instr, effectiveArgs[0], loc, 'prthn');
      if (adopted) return adopted;
      return { state, value: wrapPromiseValue(effectiveArgs[0], loc) };
    }
    if (m === 'reject') {
      return {
        state,
        value: wrapPromiseValue(null, loc, effectiveArgs[0] || D.concrete(undefined, undefined, loc)),
      };
    }
    if (m === 'try') {
      const fnArg = effectiveArgs[0];
      const fnArgs = effectiveArgs.slice(1);
      const fnVars = fnArg ? D.disjunctVariants(fnArg) : [];
      let anyCallable = false;
      let anyNonCallable = false;
      for (let fi = 0; fi < fnVars.length; fi++) {
        const fv = fnVars[fi];
        if (!fv || fv.kind === D.V.BOTTOM) continue;
        const isProxy = fv.kind === D.V.OBJECT && fv.objId && (() => {
          const c = D.overlayGet(state.heap, fv.objId);
          return !!(c && c.kind === 'Proxy');
        })();
        const isUnknownOpaque = fv.kind === D.V.OPAQUE &&
          (!fv.typeName || fv.typeName === 'Object' || fv.typeName === 'any' ||
           fv.typeName === 'unknown' || fv.typeName === 'Function');
        if (isCallableValue(ctx, fv) || isProxy || isUnknownOpaque) {
          anyCallable = true;
        } else {
          anyNonCallable = true;
        }
      }
      if (!fnArg || fnArg.kind === D.V.BOTTOM || !anyCallable) {
        return { state, value: wrapPromiseValue(null, loc, D.opaque([], 'TypeError', loc)) };
      }
      const prevThrows = D.getThrows(state);
      const prevFlag = ctx.step.instrThrew;
      const callState = D.clearThrows(state);
      ctx.step.instrThrew = false;
      const res = await invokeCalleeValue(
        ctx, callState, instr, fnArg, D.concrete(undefined, undefined, loc), fnArgs, loc
      );
      const thrown = D.pendingThrown(res.state);
      const defThrew = ctx.step.instrThrew || D.isDefiniteThrow(res.state);
      ctx.step.instrThrew = prevFlag;
      let nextState = D.withThrows(res.state, prevThrows);
      let combRej = thrown || null;
      if (anyNonCallable) {
        const te = D.opaque([], 'TypeError', loc);
        combRej = combRej ? D.join(combRej, te, ctx.typeDB) : te;
      }
      const retVal = res.value;
      const hasRet = !defThrew && !!(retVal && retVal.kind !== D.V.BOTTOM);
      if (!hasRet) {
        return { state: nextState, value: wrapPromiseValue(null, loc, combRej || D.opaque([], 'Error', loc)) };
      }
      if (!combRej && retVal.typeName === 'Promise') {
        return { state: nextState, value: retVal };
      }
      const out = await extractPromiseOutcomes(ctx, nextState, instr, retVal, loc, 'ptry');
      nextState = out.state;
      const finalFul = out.canFulfill ? out.fulVal : null;
      let finalRej = combRej;
      if (out.canReject && out.rejVal) {
        finalRej = finalRej ? D.join(finalRej, out.rejVal, ctx.typeDB) : out.rejVal;
      }
      return {
        state: nextState,
        value: wrapPromiseValue(finalFul, loc, finalRej),
      };
    }
    if (m === 'withResolvers') {
      const resId = siteObjId(ctx, state, instr, 'pwr');
      const box = promiseBoxFor(ctx, resId);
      const { resolveFn, rejectFn } = promiseResolverValues(box, loc);
      const promVal = withPromiseBox(D.opaque([], 'Promise', loc), box, loc);
      const resCell = Object.freeze({
        kind: 'Object',
        fields: Object.freeze({
          promise: promVal,
          resolve: resolveFn,
          reject: rejectFn,
        }),
        typeName: null,
        origin: loc,
      });
      state = writeHeapCell(state, resId, resCell);
      return { state, value: D.objectRef(resId, null, loc) };
    }
    if (m === 'all' || m === 'allSettled' || m === 'race' || m === 'any') {
      const rawIter = effectiveArgs.length > 0 ? effectiveArgs[0] : D.concrete(undefined, undefined, loc);
      const isDefNonIterable = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return true;
        if (v.kind === D.V.CONCRETE) return typeof v.value !== 'string';
        if (v.kind === D.V.INTERVAL || v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) return true;
        if (isSymbolVal(v)) return true;
        if (v.typeName === 'Promise' || v._promiseBox || v.resolutionValue || v.rejectionValue) return true;
        return false;
      };
      if (D.disjunctVariants(rawIter).every(isDefNonIterable)) {
        return { state, value: wrapPromiseValue(null, loc, D.opaque([], 'TypeError', loc)) };
      }
      const iter = rawIter;
      let iterElems = null;
      let iterExact = false;
      let iterMayReject = false;
      let iterRejErr = null;
      if (iter && iter.kind === D.V.CONCRETE && typeof iter.value === 'string') {
        iterExact = true;
        iterElems = [];
        const chars = Array.from(iter.value);
        for (let ci = 0; ci < chars.length; ci++) {
          let cv = D.withFormula(D.concrete(chars[ci], 'string', loc, iter.labels), SMT.mkConst(chars[ci]));
          if (iter.assumptionIds && iter.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, iter.assumptionIds);
          iterElems.push(cv);
        }
      } else if (iter && iter.kind === D.V.OBJECT && iter.objId) {
        const c = D.overlayGet(state.heap, iter.objId);
        if (c && (isArrayCell(iter, c) || c.kind === 'Arguments')) {
          const info = inspectArrayCell(c);
          iterExact = info.exactLen !== null;
          iterElems = [];
          if (iterExact) {
            for (let i = 0; i < info.exactLen; i++) {
              iterElems.push(hasOwn(info.fields, String(i)) ? info.fields[String(i)] : D.concrete(undefined, undefined, loc));
            }
          } else if (info.joinedElems) {
            iterElems.push(info.joinedElems);
          }
        } else if (c && (isSetCell(iter, c) || isGeneratorCell(iter, c))) {
          const se = collectSetElements(c);
          iterExact = se.exact;
          iterElems = se.items.slice();
        } else if (c && isMapCell(iter, c)) {
          const me = collectMapEntries(c);
          iterExact = me.exact;
          iterElems = [];
          for (let i = 0; i < me.entries.length; i++) {
            const pair = allocArrayFromValues(ctx, state, instr, 'pm' + i, [me.entries[i].key, me.entries[i].val], 2, loc);
            state = pair.state;
            iterElems.push(pair.ref);
          }
          if (me.anyVal) {
            const anyPair = allocArrayFromValues(ctx, state, instr, 'pma', [D.opaque([], null, loc), me.anyVal], 2, loc);
            state = anyPair.state;
            iterElems.push(anyPair.ref);
          }
        } else if (c) {
          const prevThrows = D.getThrows(state);
          const prevFlag = ctx.step.instrThrew;
          const callSt = D.clearThrows(state);
          ctx.step.instrThrew = false;
          const customIt = await materializeCustomIterable(ctx, callSt, instr, iter, false, loc);
          const itThrown = customIt ? D.pendingThrown(customIt.state) : null;
          const itDefThrew = ctx.step.instrThrew || !!(customIt && D.isDefiniteThrow(customIt.state));
          ctx.step.instrThrew = prevFlag;
          if (customIt) {
            state = D.withThrows(customIt.state, prevThrows);
            if (itDefThrew) {
              return { state, value: wrapPromiseValue(null, loc, itThrown || D.opaque([], 'TypeError', loc)) };
            }
            if (itThrown) {
              iterMayReject = true;
              iterRejErr = itThrown;
            }
            iterExact = customIt.exact;
            iterElems = customIt.items.slice();
          } else if (c.kind !== 'Proxy' && !D.cellMeta(c, 'opaqueSource') && !D.cellMeta(c, 'any')) {
            return { state, value: wrapPromiseValue(null, loc, D.opaque([], 'TypeError', loc)) };
          }
        }
      }
      if (iterElems !== null) {
        const outcomes = [];
        for (let i = 0; i < iterElems.length; i++) {
          const o = await extractPromiseOutcomes(ctx, state, instr, iterElems[i], loc, 'pc' + i);
          state = o.state;
          outcomes.push(o);
        }
        if (m === 'race') {
          if (outcomes.length === 0 && iterExact) {
            return { state, value: iterMayReject ? wrapPromiseValue(null, loc, iterRejErr) : D.opaque([], 'Promise', loc) };
          }
          let joinedFul = null;
          let joinedRej = iterRejErr;
          for (let i = 0; i < outcomes.length; i++) {
            if (outcomes[i].canFulfill && outcomes[i].fulVal) {
              joinedFul = joinedFul ? D.join(joinedFul, outcomes[i].fulVal, ctx.typeDB) : outcomes[i].fulVal;
            }
            if (outcomes[i].canReject && outcomes[i].rejVal) {
              joinedRej = joinedRej ? D.join(joinedRej, outcomes[i].rejVal, ctx.typeDB) : outcomes[i].rejVal;
            }
          }
          if (!joinedFul && !joinedRej) {
            return { state, value: D.opaque([], 'Promise', loc) };
          }
          return { state, value: wrapPromiseValue(joinedFul, loc, joinedRej) };
        }
        if (m === 'any') {
          const buildAggError = (rejElems, exactErrs) => {
            const errArr = allocArrayFromValues(ctx, state, instr, 'pae', rejElems, exactErrs ? rejElems.length : null, loc);
            state = errArr.state;
            const reachedRej = collectReachableHeapTaint(state, rejElems);
            const eid = siteObjId(ctx, state, instr, 'pagg');
            const ecell = Object.freeze({
              kind: 'Error',
              typeName: 'AggregateError',
              fields: Object.freeze({
                name: D.concrete('AggregateError', 'string', loc),
                message: D.concrete('All promises were rejected', 'string', loc),
                errors: errArr.ref,
              }),
              origin: loc,
            });
            state = writeHeapCell(state, eid, ecell);
            let eref = D.objectRef(eid, 'AggregateError', loc);
            if (reachedRej.labels.size > 0) eref = D.withLabels(eref, reachedRej.labels);
            if (reachedRej.chainIds.length > 0) eref = D.withAssumptionIds(eref, reachedRej.chainIds);
            return eref;
          };
          if (outcomes.length === 0 && iterExact) {
            const agg = buildAggError([], true);
            const rej = iterRejErr ? D.join(iterRejErr, agg, ctx.typeDB) : agg;
            return { state, value: wrapPromiseValue(null, loc, rej) };
          }
          let joinedFul = null;
          const rejElems = [];
          let allCanReject = !iterExact || outcomes.length === 0;
          if (iterExact && outcomes.length > 0) {
            allCanReject = outcomes.every(o => o.canReject);
          }
          for (let i = 0; i < outcomes.length; i++) {
            if (outcomes[i].canFulfill && outcomes[i].fulVal) {
              joinedFul = joinedFul ? D.join(joinedFul, outcomes[i].fulVal, ctx.typeDB) : outcomes[i].fulVal;
            }
            if (outcomes[i].canReject && outcomes[i].rejVal) {
              rejElems.push(outcomes[i].rejVal);
            }
          }
          let aggRej = iterRejErr;
          if (allCanReject || !joinedFul) {
            const agg = buildAggError(rejElems, iterExact && rejElems.length === outcomes.length);
            aggRej = aggRej ? D.join(aggRej, agg, ctx.typeDB) : agg;
          }
          return { state, value: wrapPromiseValue(joinedFul, loc, aggRej) };
        }
        if (m === 'all') {
          let anyDefReject = false;
          let joinedRej = iterRejErr;
          const outElems = [];
          for (let i = 0; i < outcomes.length; i++) {
            const o = outcomes[i];
            if (o.definiteReject && iterExact) anyDefReject = true;
            if (o.canReject && o.rejVal) {
              joinedRej = joinedRej ? D.join(joinedRej, o.rejVal, ctx.typeDB) : o.rejVal;
            }
            if (o.canFulfill && o.fulVal) {
              outElems.push(o.fulVal);
            } else {
              outElems.push(D.concrete(undefined, undefined, loc));
            }
          }
          if (anyDefReject) {
            return { state, value: wrapPromiseValue(null, loc, joinedRej || D.opaque([], null, loc)) };
          }
          const arr = allocArrayFromValues(ctx, state, instr, 'pa', outElems, iterExact ? outElems.length : null, loc);
          state = arr.state;
          const taintInputs = joinedRej ? outElems.concat([joinedRej]) : outElems;
          const reached = collectReachableHeapTaint(state, taintInputs);
          let p = D.opaque(reached.chainIds, 'Promise', loc, reached.labels);
          const patch = { resolutionValue: arr.ref };
          if (joinedRej) patch.rejectionValue = joinedRej;
          p = Object.freeze(Object.assign({}, p, patch));
          return { state, value: p };
        }
        // Promise.allSettled
        const allocSettledObj = (tag, statusStr, fieldName, fieldVal) => {
          const sf = Object.create(null);
          sf.status = D.concrete(statusStr, 'string', loc);
          sf[fieldName] = fieldVal;
          const sid = siteObjId(ctx, state, instr, tag);
          const scell = Object.freeze({
            kind: 'Object',
            fields: Object.freeze(sf),
            typeName: null,
            origin: loc,
          });
          state = writeHeapCell(state, sid, scell);
          return D.objectRef(sid, null, loc);
        };
        const outElems = [];
        for (let i = 0; i < outcomes.length; i++) {
          const o = outcomes[i];
          if (o.canFulfill && !o.canReject) {
            outElems.push(allocSettledObj('ps' + i, 'fulfilled', 'value', o.fulVal));
          } else if (!o.canFulfill && o.canReject) {
            outElems.push(allocSettledObj('ps' + i, 'rejected', 'reason', o.rejVal));
          } else if (o.canFulfill && o.canReject) {
            const fRef = allocSettledObj('psf' + i, 'fulfilled', 'value', o.fulVal);
            const rRef = allocSettledObj('psr' + i, 'rejected', 'reason', o.rejVal);
            outElems.push(D.disjunct([fRef, rRef], loc));
          } else {
            outElems.push(allocSettledObj('ps' + i, 'fulfilled', 'value', D.concrete(undefined, undefined, loc)));
          }
        }
        const arr = allocArrayFromValues(ctx, state, instr, 'pa', outElems, iterExact ? outElems.length : null, loc);
        state = arr.state;
        const reached = collectReachableHeapTaint(state, iterRejErr ? outElems.concat([iterRejErr]) : outElems);
        let p = D.opaque(reached.chainIds, 'Promise', loc, reached.labels);
        const patch = { resolutionValue: arr.ref };
        if (iterRejErr) patch.rejectionValue = iterRejErr;
        p = Object.freeze(Object.assign({}, p, patch));
        return { state, value: p };
      }
      const reached = collectReachableHeapTaint(state, iter ? [iter] : []);
      return { state, value: D.opaque(reached.chainIds, 'Promise', loc, reached.labels) };
    }
    return null;
  }

  return {
    handleFunctionAndPromise,
    handlePromiseStatic,
  };
}

module.exports = { createCorePromise };

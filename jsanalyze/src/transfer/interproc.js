// transfer/interproc.js — interprocedural call dispatch, k-CFA summary caching
// (keyed by EffectSummary + structured ctx epoch snapshots), Promise boxes,
// channels, callbacks, and entry-point registration.
//
// Strictly iterative, zero silent catches, zero circular requires (wired via
// createInterproc(deps) from transfer.js).

'use strict';

const { OP } = require('../ir.js');
const D = require('../domain.js');
const SMT = require('../smt.js');
const { REASONS } = require('../assumptions.js');
const TDB = require('../typedb.js');
const { effectSummaryOf, snapshotEpochs, epochCacheTag } = require('./effects.js');
const { pushFrameEnv, popFrameEnv } = require('./frame-env.js');
const { getFunctionById } = require('./primitives.js');
const { refineForBranch, refineClosureCellIfRead, refineImplicitProtoKeyReads } = require('../worklist/refine.js');
const { profilerRecordSummaryHit } = require('../pipeline/context.js');

function stripUntypedNullArrayFacets(v) {
  if (!v || v.kind !== D.V.OPAQUE || v.typeName || (!v.notNull && !v.notArray)) return v;
  const copy = Object.assign({}, v);
  delete copy.notNull;
  delete copy.notArray;
  return copy;
}

function isValidParamNarrowing(evParam, origArg, heap, db) {
  if (!evParam || evParam.kind === D.V.BOTTOM || !origArg || evParam === origArg) return false;
  if (evParam.kind === D.V.OBJECT && evParam.objId && heap) {
    const c = D.overlayGet(heap, evParam.objId);
    if (c && c.kind === 'ClosureCell') return false;
  }
  if (origArg.kind === D.V.OPAQUE && !origArg.typeName &&
      evParam.kind === D.V.OPAQUE && !evParam.typeName &&
      paramSplitFp(evParam) === paramSplitFp(origArg)) {
    return false;
  }
  if (D.leq(evParam, origArg, db)) return true;
  // `typeNamesLeq` treats untyped Opaque (`typeName == null`) as NOT subsuming
  // typed Opaque (so `join` preserves nominal types). For return-driven
  // parameter narrowing (`typeof t === "object"`, `Array.isArray(t)`, etc.),
  // refining an untyped Opaque or Top argument to a narrower value is sound
  // provided all taint labels are preserved and non-null proofs are respected.
  if (origArg.kind === D.V.TOP || (origArg.kind === D.V.OPAQUE && !origArg.typeName)) {
    if (origArg.notNull && evParam.kind === D.V.CONCRETE && evParam.value === null) return false;
    if (origArg.labels && origArg.labels.size > 0) {
      if (!evParam.labels) return false;
      for (const l of origArg.labels) {
        if (!evParam.labels.has(l)) return false;
      }
    }
    return true;
  }
  return false;
}

function paramSplitFp(v) {
  if (!v) return '';
  let fp = D.valueFingerprint(stripUntypedNullArrayFacets(v), true);
  if (v.refinedProps) {
    const ks = Object.keys(v.refinedProps).sort();
    if (ks.length > 0) {
      let rp = ':RP{';
      for (let i = 0; i < ks.length; i++) {
        rp += (i ? ',' : '') + ks[i] + '=' + D.valueFingerprint(v.refinedProps[ks[i]], true);
      }
      fp += rp + '}';
    }
  }
  return fp;
}

function createInterproc(deps) {
  const {
    hasOwn, dbType, dbEvent, mergeLabelSets, unwrapPromiseVariant, unwrapPromiseValue,
    collectReachableHeapTaint, getAnalyseFunction, iteratedElementTypeForValue,
    getCapturedSlotKeySet, currentEnvCellId, evalObjectHasKey,
    markMayThrow, markDefiniteThrow, markEscapedArgsValue,
    recordCallTaintEscapes, unresolvedCalleeReason, isDefinitelyNotCallable, resolveCallReturnViaDB,
    applyCallWrites, siteObjId, applyConstructValue, getSpreadTail, withSpreadTail, allocRestArray, writeHeapCell,
    recordSourceDelivery, sourceLabelToReason, maybeEmitSinkFlowForCall,
    resolveCallDescriptor, isDomMutationType,
    isArrayCell, allocArrayFromValues, applyBuiltinMethodCall,
    resolveProxyChain, propLookupForVariant, writeHeapMeta,
    implicitCallInstr,
  } = deps;

  // --- SetProp / SetIndex / SetGlobal -------------------------------------

  function channelKeyForTarget(state, targetVal) {
    if (!state || !state.heap || !targetVal || targetVal.kind !== D.V.OBJECT || !targetVal.objId) {
      return null;
    }
    const cell = D.overlayGet(state.heap, targetVal.objId);
    if (!cell) return null;
    if (cell.kind === 'MessagePort') {
      return { key: 'port:' + targetVal.objId, isBroadcast: false, ownerObjId: targetVal.objId };
    }
    if (cell.kind === 'BroadcastChannel') {
      const cn = D.cellMeta(cell, 'channelName');
      if (cn && cn.kind === D.V.CONCRETE && typeof cn.value === 'string') {
        return { key: 'bc:' + cn.value, isBroadcast: true, ownerObjId: targetVal.objId };
      }
    }
    return null;
  }

  // --- Callable resolution ---------------------------------------------------
  //
  // Every place the platform accepts "a function to call later"
  // (event listeners, `on*` handlers, timers, observers, promise
  // reactions, callbacks handed to unanalysed code) goes through
  // `resolveCallableTargets`, so they all agree on what counts as
  // callable:
  //
  //   * a closure;
  //   * a `.bind()` result — unwrapped to its target with the bound
  //     `this` and the bound leading arguments;
  //   * an EventListener object (`{ handleEvent(e) {…} }`) where the
  //     API takes one — the method, with the object as `this`;
  //   * a promise resolver / rejecter (`setTimeout(resolve, 10)`);
  //   * a Disjunct of the above — each variant.
  //
  // Each target is `{ closure | native, thisValue, boundArgs, hasBoundThis }`.
  // `unknown` is true when some variant may be a function the engine
  // cannot see into (an untyped Opaque, a value from unanalysed
  // code): the caller reports that the callback body is unanalysed.
  function resolveCallableTargets(ctx, state, value, loc, opts) {
    const targets = [];
    let unknown = false;
    const acceptListenerObject = !!(opts && opts.listenerObject);
    const seenObjs = new Set();
    const work = [{ v: value, thisValue: null, boundArgs: [], hasBoundThis: false }];
    while (work.length > 0) {
      const item = work.pop();
      let v = item.v;
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = v.variants.length - 1; i >= 0; i--) {
          work.push({ v: v.variants[i], thisValue: item.thisValue, boundArgs: item.boundArgs, hasBoundThis: item.hasBoundThis });
        }
        continue;
      }
      let thisValue = item.thisValue;
      let boundArgs = item.boundArgs;
      let hasBoundThis = item.hasBoundThis;
      if (v.boundCall) {
        const b = unwrapBoundCall(v, null, []);
        // A bound function ignores the `this` it is called with.
        thisValue = b.thisValue;
        hasBoundThis = true;
        boundArgs = (b.args || []).concat(boundArgs);
        v = b.callee;
        if (!v) continue;
        if (v.kind === D.V.DISJUNCT) {
          work.push({ v, thisValue, boundArgs, hasBoundThis });
          continue;
        }
      }
      if (v.kind === D.V.CLOSURE && v.functionId) {
        targets.push({ closure: v, native: null, thisValue, boundArgs, hasBoundThis });
        continue;
      }
      if (v._promiseResolveToken || v._promiseRejectToken) {
        targets.push({ closure: null, native: v, thisValue, boundArgs, hasBoundThis });
        continue;
      }
      if (v.kind === D.V.BOUND_METHOD) continue;          // native method: nothing to walk
      if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
          v.kind === D.V.STR_PATTERN || v.kind === D.V.KEY_LIST) {
        continue;                                          // not a function
      }
      if (v.kind === D.V.OBJECT && v.objId) {
        const cell = D.overlayGet(state.heap, v.objId);
        const pt = cell && cell.kind === 'Proxy' ? D.cellMeta(cell, 'proxyTarget') : null;
        if (pt) {
          if (!seenObjs.has(v.objId)) {
            seenObjs.add(v.objId);
            work.push({ v: pt, thisValue, boundArgs, hasBoundThis });
          }
          continue;
        }
        if (acceptListenerObject && !seenObjs.has(v.objId)) {
          seenObjs.add(v.objId);
          const he = propLookupForVariant(ctx, state, v, { propName: 'handleEvent' }, loc);
          if (he && he.kind !== D.V.BOTTOM && !(he.kind === D.V.CONCRETE && he.value == null)) {
            work.push({ v: he, thisValue: v, boundArgs: [], hasBoundThis: true });
          }
        }
        continue;
      }
      if (v.kind === D.V.OPAQUE) {
        // A typed platform value that is not a function type is not callable.
        const td = v.typeName ? dbType(ctx.typeDB, v.typeName) : null;
        if (td && !td.call && !td.construct) continue;
        if (td && (td.call || td.construct)) continue;    // native callable: nothing to walk
        if (v.typeName && v.typeName !== 'Function' && v.typeName !== 'Object') continue;
        unknown = true;
        continue;
      }
      if (v.kind === D.V.TOP) unknown = true;
    }
    return { targets, unknown };
  }

  async function registerChannelListener(ctx, state, chanInfo, cb, loc, instr, thisValue) {
    if (!chanInfo || !cb || cb.kind !== D.V.CLOSURE || !cb.functionId) return state;
    if (!ctx._channelListeners) ctx._channelListeners = new Map();
    let list = ctx._channelListeners.get(chanInfo.key);
    if (!list) { list = []; ctx._channelListeners.set(chanInfo.key, list); }
    if (!list.some(item => item.cb.functionId === cb.functionId && item.ownerObjId === chanInfo.ownerObjId)) {
      list.push({ cb, loc, instr: instr || null, thisValue: thisValue || null, ownerObjId: chanInfo.ownerObjId });
    }
    if (ctx._channelMessages && ctx._channelMessages.has(chanInfo.key)) {
      if (!ctx._channelFired) ctx._channelFired = new Set();
      const msgs = ctx._channelMessages.get(chanInfo.key);
      for (let mi = 0; mi < msgs.length; mi++) {
        const msg = msgs[mi];
        if (chanInfo.isBroadcast && msg.senderObjId === chanInfo.ownerObjId) continue;
        const fireKey = chanInfo.key + ':' + cb.functionId + ':' + msg.fp;
        if (ctx._channelFired.has(fireKey)) continue;
        ctx._channelFired.add(fireKey);
        const r = await invokeCalleeValue(
          ctx, state, instr || { _id: 'ch_ev' }, cb,
          thisValue || D.concrete(undefined, undefined, loc),
          [msg.evRef], loc
        );
        state = r.state;
      }
    }
    return state;
  }

  // Register `on*` event handler assignments (e.g. `window.onmessage = fn`,
  // `el.onclick = fn`, `onmessage = fn`) on the callback fixpoint queue.
  // Returns true if at least one closure handler was registered.
  async function maybeRegisterOnEventHandler(ctx, state, targetTypeName, propName, val, loc, targetVal) {
    if (typeof propName !== 'string' || propName.length <= 2 || !propName.startsWith('on')) {
      return false;
    }
    // `el.onclick = f` calls `f` with `this` = `el`. Bound functions
    // and promise resolvers are callable handlers too; an EventListener
    // object is NOT (an `on*` property ignores non-callables).
    const resolvedCb = resolveCallableTargets(ctx, state, val, loc, { listenerObject: false });
    if (resolvedCb.targets.length === 0) {
      if (resolvedCb.unknown && targetTypeName && isDomMutationType(ctx, targetTypeName)) {
        ctx.assumptions.raise(
          REASONS.OPAQUE_CALL,
          'handler assigned to `' + targetTypeName + '.' + propName +
            '` is not a function the analysis can resolve — its body is not analysed',
          loc
        );
      }
      return false;
    }
    const db = ctx.typeDB;
    const evName = propName.slice(2).toLowerCase();
    const mapped = dbEvent(db, evName);
    let firstParamType = (mapped && dbType(db, mapped)) ? mapped : null;
    if (!firstParamType && targetTypeName) {
      firstParamType = defaultEventTypeFor(db, targetTypeName, evName);
    }
    const handlerContext = {
      event: evName,
      registrationSite: loc,
      calleeName: (targetTypeName ? targetTypeName + '.' : '') + propName,
    };
    const chanInfo = evName === 'message' ? channelKeyForTarget(state, targetVal) : null;
    // The global object's handlers (`window.onmessage = f`, bare
    // `onmessage = f`) run with `this` = window, which is the default.
    const targetIsGlobal = !!(targetVal && targetVal.domCell === 'dom:global:window');
    const platformThis = (targetVal && !targetIsGlobal) ? targetVal : null;
    for (const target of resolvedCb.targets) {
      const callOpts = {
        native: target.native,
        thisValue: target.hasBoundThis ? target.thisValue : platformThis,
        boundArgs: target.boundArgs,
        eventTarget: targetVal || null,
      };
      if (chanInfo && target.closure) {
        await registerChannelListener(ctx, state, chanInfo, target.closure, loc, null, callOpts.thisValue || targetVal);
      }
      await walkCallback(ctx, state, target.closure, loc, firstParamType, handlerContext, null, null, false, callOpts);
    }
    return true;
  }


  // --- Wave 12b: trace-enrichment recorders -------------------------------
  //
  // Every observation the consumers need flows into a
  // dedicated trace field. Consumers read these arrays via the
  // query.* functions. Records are generic and consumer-
  // agnostic: a single record can serve multiple consumers.




  // walkCallbackArgs — interprocedural walk of callback
  // arguments to registration APIs (addEventListener, setTimeout,
  // setInterval, requestAnimationFrame, queueMicrotask, etc.).
  //
  // The TypeDB's method descriptor declares `callbackArgs: [N, ...]`
  // listing argument indices that receive a function value the
  // runtime will invoke later.
  async function walkCallbackArgs(ctx, state, instr, thisValue, argValues, loc, callee) {
    const db = ctx.typeDB;
    if (!db) return;
    const thisVariants = thisValue ? D.disjunctVariants(thisValue) : [null];
    for (const tv of thisVariants) {
      const resolved = resolveCallDescriptor(db, instr, callee, tv, false);
      const desc = resolved && resolved.desc;
      if (!desc || !Array.isArray(desc.callbackArgs) || desc.callbackArgs.length === 0) continue;

      // Infer the typeName of the callback's first parameter
      // when the descriptor declares `callbackEventNameArg`.
      let firstParamType = null;
      let eventName = null;
      if (typeof desc.callbackEventNameArg === 'number' && db.eventMap) {
        const evNameVal = argValues[desc.callbackEventNameArg];
        if (evNameVal && evNameVal.kind === D.V.CONCRETE &&
            typeof evNameVal.value === 'string') {
          eventName = evNameVal.value;
          const mapped = dbEvent(db, eventName);
          if (mapped && dbType(db, mapped)) {
            firstParamType = mapped;
          }
        }
      }

      const handlerContext = eventName
        ? { event: eventName, registrationSite: loc, calleeName: resolved.prop || instr.methodName || instr.calleeName || null }
        : null;

      // Promise resolution (`p.then(cb)`).
      let firstParamValue = null;
      if (desc.callbackResolvesReceiver && tv) {
        if (tv.resolutionValue) {
          firstParamValue = tv.resolutionValue;
          if (!firstParamType && firstParamValue.typeName) {
            firstParamType = firstParamValue.typeName;
          }
        }
        const inner = firstParamValue ? null : (tv.innerType || null);
        if (inner && dbType(db, inner)) {
          firstParamType = inner;
          firstParamValue = D.opaque(tv.assumptionIds || [], inner, loc,
            tv.labels);
          if (tv.formula) firstParamValue = D.withFormula(firstParamValue, tv.formula);
          if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) {
            firstParamValue = D.withSanitizedFor(firstParamValue, tv.sanitizedFor);
          }
          if (tv.jsonDecoded) {
            firstParamValue = Object.freeze(Object.assign({}, firstParamValue, { jsonDecoded: true }));
          }
        } else if (!firstParamValue && tv.kind !== D.V.BOTTOM) {
          firstParamValue = tv;
          if (!firstParamType && tv.typeName) firstParamType = tv.typeName;
        }
      }

      // Headers / URLSearchParams / FormData `.forEach((value, key) => ...)`:
      // supply the collection's tainted (or stored heap) value and key parameters.
      let skipEmptyLiveForEach = false;
      let webCollectionExtraArgs = null;
      if (!firstParamValue && tv &&
          (tv.typeName === 'Headers' || tv.typeName === 'URLSearchParams' || tv.typeName === 'FormData')) {
        firstParamType = 'String';
        const srcLabel = tv.typeName === 'URLSearchParams' ? 'url'
          : (tv.typeName === 'FormData' ? 'postMessage' : 'network');
        let joinedK = null;
        if (tv.kind === D.V.OBJECT && tv.objId) {
          const spCell = D.overlayGet(state.heap, tv.objId);
          let joinedV = null;
          if (spCell) {
            if (spCell.entries) {
              for (const k in spCell.entries) {
                const fv = spCell.entries[k];
                if (fv) joinedV = joinedV ? D.join(joinedV, fv) : fv;
                const kv = D.concrete(k, 'string', loc);
                joinedK = joinedK ? D.join(joinedK, kv) : kv;
              }
            }
            const anyV = D.cellMeta(spCell, 'any');
            if (anyV) joinedV = joinedV ? D.join(joinedV, anyV) : anyV;
            const anyK = D.cellMeta(spCell, 'keys');
            if (anyK) joinedK = joinedK ? D.join(joinedK, anyK) : anyK;
            if (D.cellMeta(spCell, 'tainted')) {
              const uv = D.opaque(tv.assumptionIds || [], 'String', loc,
                mergeLabelSets(tv.labels, D.freezeSet([srcLabel])));
              joinedV = joinedV ? D.join(joinedV, uv) : uv;
              joinedK = joinedK ? D.join(joinedK, uv) : uv;
            }
          }
          if (joinedV || joinedK) {
            firstParamValue = joinedV || D.opaque([], 'String', loc);
            webCollectionExtraArgs = [joinedK || D.opaque([], 'String', loc), tv];
          } else if (spCell && !D.cellMeta(spCell, 'tainted')) {
            skipEmptyLiveForEach = true;
          }
        }
        if (!firstParamValue && !skipEmptyLiveForEach) {
          const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
          if (tv.typeName === 'URLSearchParams') {
            const a = ctx.assumptions.raise(
              sourceLabelToReason('url'),
              'URLSearchParams.forEach yields attacker-controlled query values',
              loc,
              { chain: chainIds.length > 0 ? chainIds : undefined }
            );
            chainIds.push(a.id);
            recordSourceDelivery(ctx, 'url', 'location-search', a.id);
          }
          firstParamValue = D.opaque(chainIds, 'String', loc,
            mergeLabelSets(tv.labels, D.freezeSet([srcLabel])));
          webCollectionExtraArgs = [firstParamValue, tv];
        }
      }
      if (skipEmptyLiveForEach) continue;

      const extraCbArgs = (typeof desc.callbackExtraArgsFrom === 'number' &&
        argValues.length > desc.callbackExtraArgsFrom)
        ? argValues.slice(desc.callbackExtraArgsFrom)
        : webCollectionExtraArgs;

      const msgChanInfo = eventName === 'message' ? channelKeyForTarget(state, tv) : null;
      for (const idx of desc.callbackArgs) {
        if (typeof idx !== 'number') continue;
        const cbValue = argValues[idx];
        if (!cbValue) continue;
        let cbParamType = firstParamType;
        let cbParamVal = firstParamValue;
        if (desc.callbackRejectArg === idx) {
          // Definitely-fulfilled Promise (e.g. `Promise.resolve(x)`) cannot reject.
          if (tv && tv.typeName === 'Promise' && tv.resolutionValue && !tv.rejectionValue && !tv._promiseBox) {
            continue;
          }
          cbParamVal = (tv && tv.rejectionValue) ? tv.rejectionValue : null;
          cbParamType = (cbParamVal && cbParamVal.typeName) ? cbParamVal.typeName : null;
        } else if (tv && tv.typeName === 'Promise' && tv.rejectionValue && !tv.resolutionValue && !tv._promiseBox &&
                   instr.methodName === 'then' && idx === 0) {
          // Definitely-rejected Promise (e.g. `Promise.reject(e)`) cannot fulfill.
          continue;
        }
        // Typed iterable callback (`NodeList.forEach(el => ...)`):
        // prefer the receiver's selector-narrowed `innerType` before
        // falling back to generic `iteratesType` (e.g. `HTMLElement`).
        if (!cbParamType && desc.args && desc.args[idx] &&
            desc.args[idx].usesReceiverIteratesType && tv) {
          const iterType = iteratedElementTypeForValue(ctx, tv);
          if (iterType) cbParamType = iterType;
        }
        // An event listener runs with `this` = the EventTarget it was
        // added to (`event.currentTarget`); `.forEach(cb, thisArg)` honors its
        // optional 2nd `thisArg` parameter; other callback APIs run with `this`
        // undefined (the global object in sloppy code).
        const isListenerApi = typeof desc.callbackEventNameArg === 'number';
        const forEachThis = (!isListenerApi && instr.methodName === 'forEach' &&
          argValues.length >= 2 && argValues[1] &&
          !(argValues[1].kind === D.V.CONCRETE && argValues[1].value === undefined))
          ? argValues[1] : null;
        const platformThis = isListenerApi ? (tv || null) : forEachThis;
        // An untyped target (`es.addEventListener('update', …)` on an
        // EventSource) still delivers its type's default event.
        if (isListenerApi && !cbParamType && tv && tv.typeName) {
          const dflt = defaultEventTypeFor(db, tv.typeName, eventName);
          if (dflt) cbParamType = dflt;
        }
        const resolvedCb = resolveCallableTargets(ctx, state, cbValue, loc, { listenerObject: isListenerApi });
        if (resolvedCb.unknown) {
          ctx.assumptions.raise(
            REASONS.OPAQUE_CALL,
            'callback passed to `' + (resolved.prop || instr.methodName || instr.calleeName || 'call') +
              '` is not a function the analysis can resolve — its body is not analysed',
            loc
          );
        }
        for (const target of resolvedCb.targets) {
          const v = target.closure;
          const callOpts = {
            native: target.native,
            thisValue: target.hasBoundThis ? target.thisValue : platformThis,
            boundArgs: target.boundArgs,
            eventTarget: isListenerApi ? (tv || null) : null,
          };
          // A reaction on a boxed promise reads its argument from the box
          // every time it is walked, and its result settles the promise
          // `.then()` returned.
          if (tv && tv._promiseBox && (instr.methodName === 'then' || instr.methodName === 'catch')) {
            callOpts.promiseBox = tv._promiseBox;
            callOpts.promiseReject = desc.callbackRejectArg === idx;
            callOpts.derivedBox = derivedPromiseBox(ctx, tv._promiseBox, instr);
          }
          if (!v) {
            // Promise resolver used directly as the callback.
            await walkCallback(ctx, state, null, loc, cbParamType, handlerContext, cbParamVal, extraCbArgs, false, callOpts);
            continue;
          }
          {
            if (msgChanInfo) {
              await registerChannelListener(ctx, state, msgChanInfo, v, loc, instr, callOpts.thisValue || tv);
            }
            if (eventName) {
              if (!ctx._customEventListeners) ctx._customEventListeners = new Map();
              let list = ctx._customEventListeners.get(eventName);
              if (!list) { list = []; ctx._customEventListeners.set(eventName, list); }
              if (!list.some(item => item.cb.functionId === v.functionId && item.loc === loc)) {
                list.push({ cb: v, loc, instr, thisValue: callOpts.thisValue || tv || null });
              }
              if (!cbParamVal && ctx._dispatchedEvents && ctx._dispatchedEvents.has(eventName)) {
                cbParamVal = ctx._dispatchedEvents.get(eventName);
                if (!cbParamType && cbParamVal && cbParamVal.typeName) {
                  cbParamType = cbParamVal.typeName;
                }
              }
            }
            // For `Promise.prototype.then/catch`, `builtins/core.js` already walks
            // settled callbacks synchronously and hooks pending deferred boxes via
            // `box.onFulfilled`/`box.onRejected`. Skip redundant post-top
            // re-registration when any continuation passed to this `.then(a, u)`
            // is already active on the call stack (mutually-recursive async step
            // pairs like `_asyncToGenerator`'s `Promise.resolve(s).then(a, u)`).
            if (tv && tv.typeName === 'Promise' &&
                (instr.methodName === 'then' || instr.methodName === 'catch') &&
                state.callStack && state.callStack.length > 0) {
              let anyCbOnStack = false;
              for (const cidx of desc.callbackArgs) {
                if (typeof cidx !== 'number' || !argValues[cidx]) continue;
                for (const cv of D.disjunctVariants(argValues[cidx])) {
                  if (cv && cv.kind === D.V.CLOSURE && cv.functionId &&
                      state.callStack.some(f => f.funcId === cv.functionId)) {
                    anyCbOnStack = true;
                    break;
                  }
                }
                if (anyCbOnStack) break;
              }
              if (anyCbOnStack) continue;
            }
            await walkCallback(ctx, state, v, loc, cbParamType, handlerContext, cbParamVal, extraCbArgs, false, callOpts);
          }
        }
      }
    }
  }

  // Event type a target delivers for an event name the global
  // `eventMap` does not classify, declared on the target's type as
  // `eventTypes: { '*': 'MessageEvent', open: 'Event', … }`.
  function defaultEventTypeFor(db, typeName, eventName) {
    const seen = new Set();
    let cur = typeName;
    while (typeof cur === 'string' && cur && !seen.has(cur)) {
      seen.add(cur);
      const td = dbType(db, cur);
      if (!td) return null;
      if (td.eventTypes) {
        const et = (eventName != null && hasOwn(td.eventTypes, eventName))
          ? td.eventTypes[eventName]
          : (hasOwn(td.eventTypes, '*') ? td.eventTypes['*'] : null);
        if (et && dbType(db, et)) return et;
        if (et) return null;
      }
      cur = td.extends || null;
    }
    return null;
  }

  // walkCallback — REGISTRATION ONLY (post-fixpoint redesign).
  //
  // Records the callback on `ctx._registeredCallbacks` so the
  // whole-program fixpoint driver (src/index.js) can re-walk it
  // against the accumulated post-top heap.
  // Resolve a single closure capture entry against the live caller
  // state (preferring exact call-site `liveBindings[slotKey]`, then
  // live enclosing call-stack `_liveSlots[slotKey]`, then creation-time
  // snapshot `c.value`, and finally direct `c.outerReg` for legacy
  // closures without a `slotKey`).
  function resolveEnvCellSlot(heap, c, db) {
    if (!heap || !c || !c.slotKey) return null;
    if (c.envCellId) {
      const ec = D.overlayGet(heap, c.envCellId);
      if (ec && ec.fields && ec.fields[c.slotKey] && ec.fields[c.slotKey].kind !== D.V.BOTTOM) {
        return ec.fields[c.slotKey];
      }
      return null;
    }
    if (c.envCellIds && c.envCellIds.size > 0) {
      let acc = null;
      for (const eid of c.envCellIds) {
        const ec = D.overlayGet(heap, eid);
        const v = ec && ec.fields && ec.fields[c.slotKey];
        if (v && v.kind !== D.V.BOTTOM) {
          acc = acc ? D.join(acc, v, db) : v;
        }
      }
      return acc;
    }
    return null;
  }

  function resolveCaptureValue(ctx, state, instr, c) {
    if (!c || c.innerReg == null) return null;
    if (c.slotKey) {
      const colonIdx = c.slotKey.indexOf(':');
      const declFnId = colonIdx > 0 ? c.slotKey.slice(0, colonIdx) : null;
      const inDeclFn = !!(declFnId && ctx && ctx._currentFnId === declFnId);
      const declFn = (declFnId && ctx && ctx.module) ? getFunctionById(ctx.module, declFnId) : null;
      const isMutatedOrHoisted = !c.value || c.value.kind === D.V.BOTTOM ||
        (c.finalOuterReg != null && c.finalOuterReg !== c.outerReg) ||
        !!(declFn && declFn._mutatedOrHoistedSlots && declFn._mutatedOrHoistedSlots.has(c.slotKey));
      const isPerIter = !!(declFn && declFn._perIterationSlots && declFn._perIterationSlots.has(c.slotKey));
      const isPerIterMutated = !!(isPerIter && declFn._perIterationMutatedSlots && declFn._perIterationMutatedSlots.has(c.slotKey));
      // ECMA-262 §9.1: when invoked from the closure's declaring/forwarding
      // function in the same lexical activation, check the current frame's
      // `liveBindings` and transitive capture registers BEFORE walking ancestor
      // frames on `ctx._liveSlots` (otherwise recursive inner activations with
      // transitively-captured bindings would read the outer activation's stale
      // frame from `ctx._liveSlots`).
      const curEnvId = inDeclFn ? currentEnvCellId(state, declFnId) : null;
      const envMatchesCurrent = !inDeclFn || !c.envCellId || c.envCellId === curEnvId;
      if (envMatchesCurrent) {
        if (instr && instr.liveBindings && instr.liveBindings[c.slotKey] != null) {
          const live = D.getReg(state, instr.liveBindings[c.slotKey]);
          if (live && live.kind !== D.V.BOTTOM) return live;
        }
        if (inDeclFn && !isPerIter && declFn) {
          const finalReg = declFn._finalSlotRegs && declFn._finalSlotRegs[c.slotKey];
          if (finalReg != null && (finalReg === c.outerReg || isMutatedOrHoisted)) {
            const liveFinal = D.getReg(state, finalReg);
            if (liveFinal && liveFinal.kind !== D.V.BOTTOM) return liveFinal;
          }
        }
      }
      if (!inDeclFn || envMatchesCurrent) {
        if (ctx._slotReadLog) ctx._slotReadLog.add(c.slotKey);
        const ancestorVal = readLiveSlotFrame(ctx._liveSlots, c.slotKey);
        if (ancestorVal && ancestorVal.kind !== D.V.BOTTOM) {
          const ancEnv = (ctx._envCells && declFnId) ? ctx._envCells[declFnId] : null;
          if (!c.envCellId || !ancEnv || c.envCellId === ancEnv) {
            return ancestorVal;
          }
        }
      }
      // Escaped closure reading a hoisted or reassigned outer lexical binding
      // (e.g. UMD/IIFE factory `var e = {}; e = function() { new e.Req(); }; e.Req = R; return e;`),
      // or a per-iteration loop-body lexical binding mutated after capture:
      // consult the persisted lexical environment cell(s) on the heap.
      if ((isMutatedOrHoisted || isPerIterMutated) && state && state.heap && (c.envCellId || c.envCellIds)) {
        const ev = resolveEnvCellSlot(state.heap, c, ctx.typeDB);
        if (ev) return ev;
      }
      if (c.value && c.value.kind !== D.V.BOTTOM) return c.value;
      if (c.outerReg != null) {
        const live = D.getReg(state, c.outerReg);
        if (live && live.kind !== D.V.BOTTOM) return live;
      }
      return null;
    }
    if (c.outerReg != null) {
      const live = D.getReg(state, c.outerReg);
      if (live && live.kind !== D.V.BOTTOM) return live;
    }
    if (c.value && c.value.kind !== D.V.BOTTOM) return c.value;
    return null;
  }

  const LIVE_SLOT_FRAME_TAG = Symbol('LiveSlotFrame');

  function readLiveSlotFrame(frame, sk) {
    if (!frame) return undefined;
    if (frame.tag !== LIVE_SLOT_FRAME_TAG) return frame[sk];
    if (frame.onlyKeys && !frame.onlyKeys.has(sk)) return undefined;
    if (frame.cache && Object.prototype.hasOwnProperty.call(frame.cache, sk)) {
      return frame.cache[sk];
    }
    let cur = frame;
    let res = undefined;
    while (cur) {
      if (cur.tag !== LIVE_SLOT_FRAME_TAG) {
        res = cur[sk];
        break;
      }
      if (cur.onlyKeys && !cur.onlyKeys.has(sk)) {
        res = undefined;
        break;
      }
      if (cur.cache && Object.prototype.hasOwnProperty.call(cur.cache, sk)) {
        res = cur.cache[sk];
        break;
      }
      let v = null;
      if (cur.liveBindings && cur.liveBindings[sk] != null) {
        v = D.getReg(cur.state, cur.liveBindings[sk]);
      } else if (cur.finalSlots && cur.finalSlots[sk] != null && (!cur.capturedKeys || cur.capturedKeys.has(sk))) {
        v = D.getReg(cur.state, cur.finalSlots[sk]);
      }
      if (v && v.kind !== D.V.BOTTOM) {
        res = v;
        break;
      }
      cur = cur.prev;
    }
    if (!frame.cache) frame.cache = Object.create(null);
    frame.cache[sk] = res;
    return res;
  }

  // O(1) live-slot lookup matching `buildMergedLiveSlots` without cloning all
  // enclosing slots on summary-cache hits.
  function lookupCallerLiveSlot(prev, state, liveBindings, finalSlots, capturedKeys, sk) {
    let v = null;
    if (liveBindings && liveBindings[sk] != null) {
      v = D.getReg(state, liveBindings[sk]);
    } else if (finalSlots && finalSlots[sk] != null && (!capturedKeys || capturedKeys.has(sk))) {
      v = D.getReg(state, finalSlots[sk]);
    }
    if (v && v.kind !== D.V.BOTTOM) return v;
    return readLiveSlotFrame(prev, sk);
  }

  function callerShadowsLiveSlot(state, liveBindings, finalSlots, capturedKeys, sk) {
    if (liveBindings && liveBindings[sk] != null) {
      const v = D.getReg(state, liveBindings[sk]);
      if (v && v.kind !== D.V.BOTTOM) return true;
    } else if (finalSlots && finalSlots[sk] != null && (!capturedKeys || capturedKeys.has(sk))) {
      const v = D.getReg(state, finalSlots[sk]);
      if (v && v.kind !== D.V.BOTTOM) return true;
    }
    return false;
  }

  // Build O(1) lazy linked live-slot frame for a call site so nested helper
  // calls inside a closure's defining function still observe the defining
  // function's live mutated bindings without copying 200+ enclosing UMD slots.
  function buildMergedLiveSlots(ctx, state, instr, onlyKeys) {
    if (onlyKeys && onlyKeys.size === 0) return null;
    const prev = ctx._liveSlots || null;
    const curFn = (ctx && ctx.module && ctx._currentFnId)
      ? getFunctionById(ctx.module, ctx._currentFnId)
      : null;
    const finalSlots = (curFn && curFn._finalSlotRegs) || null;
    const liveBindings = (instr && instr.liveBindings) || null;
    if (!onlyKeys && !liveBindings && !finalSlots) return prev;
    if (prev && prev.tag === LIVE_SLOT_FRAME_TAG && !onlyKeys && !prev.onlyKeys &&
        prev.state === state && prev.liveBindings === liveBindings && prev.finalSlots === finalSlots) {
      return prev;
    }
    const capturedKeys = finalSlots ? getCapturedSlotKeySet(ctx) : null;
    return {
      tag: LIVE_SLOT_FRAME_TAG,
      prev,
      state,
      liveBindings,
      finalSlots,
      capturedKeys,
      onlyKeys: onlyKeys || null,
      cache: null,
    };
  }

  // registerCallable — the single registration entry point. Resolves
  // `value` to its callable targets and queues each for the
  // whole-program fixpoint with the platform's calling convention:
  //
  //   spec.thisValue     the `this` the platform supplies (the
  //                      EventTarget for a listener); a bound
  //                      function's own `this` takes precedence and
  //                      arrow functions ignore both.
  //   spec.eventTarget   the object the event is dispatched on, used
  //                      to type `event.currentTarget` (and `target`
  //                      when the target cannot have descendants).
  //   spec.listenerObject accept `{ handleEvent }` objects.
  //
  // Returns the number of targets registered. A callable the engine
  // cannot resolve raises a soundness assumption: its body, and any
  // sink in it, is not analysed.
  async function registerCallable(ctx, state, value, loc, spec) {
    const res = resolveCallableTargets(ctx, state, value, loc, { listenerObject: !!spec.listenerObject });
    for (const t of res.targets) {
      await walkCallback(
        ctx, state, t.closure, loc, spec.firstParamType || null, spec.handlerContext || null,
        spec.firstParamValue || null, spec.extraArgs || null, !!spec.opaqueFallback,
        {
          native: t.native,
          thisValue: t.hasBoundThis ? t.thisValue : (spec.thisValue || null),
          boundArgs: t.boundArgs,
          eventTarget: spec.eventTarget || null,
        }
      );
    }
    if (res.unknown && !spec.silentUnknown) {
      ctx.assumptions.raise(
        REASONS.OPAQUE_CALL,
        'callback registered with `' + (spec.calleeLabel || 'a platform API') +
          '` is not a function the analysis can resolve — its body is not analysed',
        loc
      );
    }
    return res.targets.length;
  }

  // --- Entry points ------------------------------------------------------------
  //
  // A function the analysed code never calls can still run: an
  // `export`ed binding is called by whoever imports the module, and a
  // function stored on the global object (`window.render = r`) by any
  // other script on the page. Those are entry points. Each is queued
  // for the whole-program fixpoint like a registered callback and
  // walked with UNKNOWN arguments — opaque, untainted placeholders.
  //
  // Unknown, not attacker-controlled: an entry point's caller is other
  // trusted code, so `export function show(el, h) { el.innerHTML = h }`
  // alone is not a finding; a source read inside the function, or
  // state the program itself tainted, is.
  //
  // A class is entered through an instance: the constructor runs once
  // with unknown arguments and every prototype method is queued with
  // that instance as `this` (static methods with the class). A plain
  // object's function-valued properties are queued with the object as
  // `this`. `registerEntryPoints` returns the state after any
  // construction it performed.
  async function registerEntryPoints(ctx, state, entries) {
    for (const entry of entries) {
      const value = entryPointValue(state, entry.value);
      if (!value) continue;
      for (const v of D.disjunctVariants(unwrapPromiseValue(value))) {
        if (!v) continue;
        if (v.kind === D.V.CLOSURE || v.boundCall) {
          await registerEntryCallable(ctx, state, v, entry.name, null, entry.onlyIfUncalled);
          continue;
        }
        if (v.kind !== D.V.OBJECT || !v.objId) continue;
        const cell = D.overlayGet(state.heap, v.objId);
        if (!cell) continue;
        if (cell.kind === 'Class' || D.cellMeta(cell, 'ctor')) {
          state = await registerEntryClass(ctx, state, v, cell, entry.name, entry.onlyIfUncalled);
          continue;
        }
        if (cell.kind !== 'Object' && cell.kind !== 'object') continue;
        if (cell.fields) {
          for (const k in cell.fields) {
            const fv = entryPointValue(state, cell.fields[k]);
            if (fv) await registerEntryCallable(ctx, state, fv, entry.name + '.' + k, v, entry.onlyIfUncalled);
          }
        }
      }
    }
    return state;
  }

  // A binding assigned from a nested function is held in a ClosureCell.
  function entryPointValue(state, v) {
    if (!v || v.kind === D.V.BOTTOM) return null;
    if (v.kind === D.V.OBJECT && v.typeName === 'ClosureCell' && v.objId) {
      const cc = D.overlayGet(state.heap, v.objId);
      return (cc && cc.fields && cc.fields.v && cc.fields.v.kind !== D.V.BOTTOM) ? cc.fields.v : null;
    }
    return v;
  }

  function entryPointLoc(ctx, closure) {
    const fn = closure && closure.functionId
      ? getFunctionById(ctx.module, closure.functionId)
      : null;
    return (fn && (fn.location || fn.loc)) ||
      (closure && closure.provenance && closure.provenance[0]) ||
      { file: ctx.module.name, line: 0, col: 0, pos: 0 };
  }

  function isExternalLibraryGlobalEntry(ctx, loc, onlyIfUncalled) {
    return !!(onlyIfUncalled && loc && typeof loc.file === 'string' &&
      /^https?:\/\//i.test(loc.file) &&
      ctx && ctx.htmlDomIndex && ctx.htmlDomIndex.isHtmlDocument &&
      !ctx.htmlDomIndex.hasUnloadedExternalScripts);
  }

  async function registerEntryCallable(ctx, state, value, name, thisValue, onlyIfUncalled) {
    const res = resolveCallableTargets(ctx, state, value, null, { listenerObject: false });
    for (const t of res.targets) {
      if (!t.closure) continue;
      const loc = entryPointLoc(ctx, t.closure);
      if (isExternalLibraryGlobalEntry(ctx, loc, onlyIfUncalled)) continue;
      await walkCallback(ctx, state, t.closure, loc, null, null, null, null, true, {
        thisValue: t.hasBoundThis ? t.thisValue : (thisValue || null),
        boundArgs: t.boundArgs,
        entryPoint: name,
        onlyIfUncalled: !!onlyIfUncalled,
      });
    }
  }

  async function registerEntryClass(ctx, state, classRef, classCell, name, onlyIfUncalled) {
    if (!ctx._entryClassesDone) ctx._entryClassesDone = new Set();
    if (ctx._entryClassesDone.has(classRef.objId)) return state;
    ctx._entryClassesDone.add(classRef.objId);
    // Construct one instance with unknown arguments.
    const ctorVal = D.cellMeta(classCell, 'ctor');
    const ctorFn = (ctorVal && ctorVal.kind === D.V.CLOSURE && ctorVal.functionId)
      ? getFunctionById(ctx.module, ctorVal.functionId)
      : null;
    // Published on the global object and already instantiated by the
    // analysed code: its callers are visible.
    if (onlyIfUncalled && ctorFn && ctx._invokedFns && ctx._invokedFns.has(ctorFn.id)) return state;
    const loc = entryPointLoc(ctx, ctorVal) || { file: ctx.module.name, line: 0, col: 0, pos: 0 };
    if (isExternalLibraryGlobalEntry(ctx, loc, onlyIfUncalled)) return state;
    const nParams = (ctorFn && ctorFn.params) ? ctorFn.params.length : 0;
    const args = [];
    for (let i = 0; i < nParams; i++) args.push(D.opaque([], null, loc));
    const synthInstr = {
      op: OP.NEW, _id: 'entry:' + classRef.objId, dest: null, ctor: null, args: [], spreadAt: null,
      calleeName: null,
    };
    const savedPath = ctx.currentPath;
    ctx.currentPath = null;
    let working = D.unfreezeState(D.freezeState(state));
    const savedThrew = ctx._instrThrew;
    const res = await applyConstructValue(ctx, working, synthInstr, classRef, args, loc);
    ctx._instrThrew = savedThrew;
    ctx.currentPath = savedPath;
    const instance = res.value;
    working = clearThrowRegs(res.state);
    state = D.freezeState(working);
    const thisForMethods = (instance && instance.kind !== D.V.BOTTOM) ? instance : null;
    // Prototype methods and accessors (own and inherited) with the instance as `this`.
    const seen = new Set();
    let cls = classCell;
    while (cls && !seen.has(cls)) {
      seen.add(cls);
      const protoMaps = [cls.protoFields, cls.protoGetters, cls.protoSetters, cls.protoSymbols];
      for (let pi = 0; pi < protoMaps.length; pi++) {
        const pm = protoMaps[pi];
        if (!pm) continue;
        for (const k in pm) {
          const mv = pm[k];
          if (mv) await registerEntryCallable(ctx, state, mv, name + '.prototype.' + k, thisForMethods, onlyIfUncalled);
        }
      }
      const parent = D.cellMeta(cls, 'parent');
      cls = (parent && parent.kind === D.V.OBJECT && parent.objId) ? D.overlayGet(state.heap, parent.objId) : null;
    }
    // Static methods with the class as `this`.
    if (classCell.fields) {
      for (const k in classCell.fields) {
        const sv = classCell.fields[k];
        if (sv && (sv.kind === D.V.CLOSURE || sv.boundCall)) {
          await registerEntryCallable(ctx, state, sv, name + '.' + k, classRef, onlyIfUncalled);
        }
      }
    }
    return state;
  }

  function clearThrowRegs(state) {
    return D.clearThrows(state);
  }

  const _fnUsesArgsCache = new WeakMap();
  function fnUsesArguments(fn) {
    if (!fn || !fn.cfg) return false;
    const hit = _fnUsesArgsCache.get(fn);
    if (hit !== undefined) return hit;
    let uses = false;
    for (const [, blk] of fn.cfg.blocks) {
      const instrs = blk && blk.instructions;
      if (!instrs) continue;
      for (let i = 0; i < instrs.length; i++) {
        if (instrs[i].op === OP.GET_ARGS) { uses = true; break; }
      }
      if (uses) break;
    }
    _fnUsesArgsCache.set(fn, uses);
    return uses;
  }

  async function walkCallback(ctx, state, closureValue, loc, firstParamType, handlerContext,
                              firstParamValue, extraArgs, opaqueFallback, callOpts) {
    const nativeCallee = (callOpts && callOpts.native) || null;
    const calleeFn = closureValue
      ? getFunctionById(ctx.module, closureValue.functionId)
      : null;
    if (!nativeCallee && (!calleeFn || !calleeFn.cfg)) return;
    const cbThis = (callOpts && callOpts.thisValue) || null;
    const boundArgs = (callOpts && callOpts.boundArgs && callOpts.boundArgs.length > 0)
      ? callOpts.boundArgs.slice() : null;
    const eventTarget = (callOpts && callOpts.eventTarget) || null;
    const promiseBox = (callOpts && callOpts.promiseBox) || null;
    const promiseReject = !!(callOpts && callOpts.promiseReject);
    const derivedBox = (callOpts && callOpts.derivedBox) || null;

    // Snapshot captures (preferring live slot value at registration
    // time, falling back to the closure's applyFunc-time snapshot).
    const closureCaptures = (closureValue && closureValue.captures) || [];
    const resolvedCaptures = [];
    for (const c of closureCaptures) {
      if (!c || c.innerReg == null) continue;
      const val = resolveCaptureValue(ctx, state, ctx._currentCallInstr || null, c);
      if (val) resolvedCaptures.push({ innerReg: c.innerReg, value: val });
    }

    if (firstParamValue) markEscapedArgsValue(ctx, firstParamValue);
    if (cbThis) markEscapedArgsValue(ctx, cbThis);
    if (extraArgs) {
      for (let i = 0; i < extraArgs.length; i++) markEscapedArgsValue(ctx, extraArgs[i]);
    }
    if (boundArgs) {
      for (let i = 0; i < boundArgs.length; i++) markEscapedArgsValue(ctx, boundArgs[i]);
    }

    if (!ctx._registeredCallbacks) ctx._registeredCallbacks = [];
    if (!ctx._registeredCallbackBySite) ctx._registeredCallbackBySite = new Map();
    const capFp = resolvedCaptures.length > 0
      ? resolvedCaptures.map(rc => rc.innerReg + '=' + D.valueFingerprint(rc.value)).join(',')
      : '';
    const extraFp = (extraArgs && extraArgs.length > 0)
      ? '|x=' + extraArgs.map(D.valueFingerprint).join(',')
      : '';
    const bindFp = (cbThis ? '|t=' + D.valueFingerprint(cbThis) : '') +
      (boundArgs ? '|b=' + boundArgs.map(D.valueFingerprint).join(',') : '') +
      (promiseBox ? '|pb=' + (promiseReject ? 'R:' : 'F:') + promiseBox.key : '');
    const paramFp = (firstParamType || '') + '|' +
      (firstParamValue ? D.valueFingerprint(firstParamValue) : '') + extraFp + bindFp;
    const evKey = (handlerContext && handlerContext.event) || '';
    const pathKey = ctx.currentPath ? ctx.currentPath.expr : '';
    const calleeKey = calleeFn
      ? (calleeFn.id || 0)
      : ('native:' + (nativeCallee._promiseResolveToken || nativeCallee._promiseRejectToken || ''));
    const isZeroParamIgnorableEvent = !!(
      calleeFn &&
      (!calleeFn.params || calleeFn.params.length === 0) &&
      !calleeFn.restParam &&
      !fnUsesArguments(calleeFn) &&
      !firstParamValue &&
      (!extraArgs || extraArgs.length === 0) &&
      !promiseBox
    );
    const key = isZeroParamIgnorableEvent
      ? ('0p:' + calleeKey + '|p=' + pathKey + '|c=' + capFp + '|b=' + bindFp)
      : (calleeKey + '@' +
        (loc && loc.file ? loc.file : '') + ':' +
        (loc && loc.pos != null ? loc.pos : 0) +
        '|e=' + evKey + '|p=' + pathKey + '|c=' + capFp + '|a=' + paramFp);
    if (!ctx._registeredCallbackKeys) ctx._registeredCallbackKeys = new Set();
    if (ctx._registeredCallbackKeys.has(key)) return;
    ctx._registeredCallbackKeys.add(key);

    // Merge re-registrations of the exact same `(fn, site, event, firstParamType,
    // path, taintSig)` in place (joining captures/args) rather than appending
    // redundant copies that differ only in untainted assumption chains or
    // iteration-specific sibling values. Because `taintSig` includes every
    // taint label and symbolic formula expression across captures/args, clean
    // vs tainted registrations and distinct symbolic witnesses always stay
    // completely separate.
    const collectTaintSig = (v, lbls, forms) => {
      if (!v) return;
      if (v.labels && v.labels.size > 0) {
        for (const l of v.labels) lbls.add(l);
      }
      if (v.formula && v.formula.sorts) {
        for (const _ in v.formula.sorts) { forms.add(v.formula.expr); break; }
      }
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = 0; i < v.variants.length; i++) collectTaintSig(v.variants[i], lbls, forms);
      }
    };
    const sigLbls = new Set();
    const sigForms = new Set();
    collectTaintSig(firstParamValue, sigLbls, sigForms);
    if (extraArgs) {
      for (let i = 0; i < extraArgs.length; i++) collectTaintSig(extraArgs[i], sigLbls, sigForms);
    }
    for (let i = 0; i < resolvedCaptures.length; i++) {
      collectTaintSig(resolvedCaptures[i].value, sigLbls, sigForms);
    }
    const taintSig = (sigLbls.size > 0 ? 'L[' + Array.from(sigLbls).sort().join(',') + ']' : '') +
      (sigForms.size > 0 ? 'F[' + Array.from(sigForms).sort().join('|') + ']' : '');
    if (cbThis) collectTaintSig(cbThis, sigLbls, sigForms);
    if (boundArgs) {
      for (let i = 0; i < boundArgs.length; i++) collectTaintSig(boundArgs[i], sigLbls, sigForms);
    }
    const taintSig2 = (sigLbls.size > 0 ? 'L[' + Array.from(sigLbls).sort().join(',') + ']' : '') +
      (sigForms.size > 0 ? 'F[' + Array.from(sigForms).sort().join('|') + ']' : '');
    const tgKey = (eventTarget && eventTarget.domCell) ? ('|tg=' + eventTarget.domCell) : '';
    const baseSiteKey = calleeKey + '@' +
      (loc && loc.file ? loc.file : '') + ':' +
      (loc && loc.pos != null ? loc.pos : 0) +
      '|e=' + evKey + '|t=' + (firstParamType || '') + tgKey +
      '|bn=' + (boundArgs ? boundArgs.length : 0) +
      (promiseBox ? '|pb=' + (promiseReject ? 'R:' : 'F:') + promiseBox.key : '');
    const siteKey = baseSiteKey + '|ts=' + (cbThis || boundArgs ? taintSig2 : taintSig);
    if (!ctx._registeredCallbackByBaseSite) ctx._registeredCallbackByBaseSite = new Map();
    const prev = ctx._registeredCallbackBySite.get(siteKey) ||
      (ctx._callbackFixpointWidening ? ctx._registeredCallbackByBaseSite.get(baseSiteKey) : null);
    if (prev) {
      const comb = ctx._callbackFixpointWidening ? D.widen : D.join;
      let changed = false;
      const mergeVal = (oldV, newV) => {
        if (!newV) return oldV;
        if (!oldV) { changed = true; return newV; }
        if (oldV === newV || D.leq(newV, oldV, ctx.typeDB)) return oldV;
        const merged = comb(oldV, newV, ctx.typeDB);
        if (merged !== oldV && !D.leq(merged, oldV, ctx.typeDB)) changed = true;
        return merged;
      };
      if (cbThis) prev.thisValue = mergeVal(prev.thisValue, cbThis);
      if (eventTarget) prev.eventTarget = mergeVal(prev.eventTarget, eventTarget);
      if (boundArgs && prev.boundArgs) {
        for (let i = 0; i < boundArgs.length; i++) {
          prev.boundArgs[i] = mergeVal(prev.boundArgs[i], boundArgs[i]);
        }
      }
      const nextPath = D.joinPaths(prev.registrationPath, ctx.currentPath || null);
      if (nextPath !== prev.registrationPath) {
        prev.registrationPath = nextPath;
        changed = true;
      }
      const byReg = new Map();
      for (let i = 0; i < prev.resolvedCaptures.length; i++) {
        byReg.set(prev.resolvedCaptures[i].innerReg, prev.resolvedCaptures[i]);
      }
      for (let i = 0; i < resolvedCaptures.length; i++) {
        const rc = resolvedCaptures[i];
        const ex = byReg.get(rc.innerReg);
        if (ex) {
          ex.value = mergeVal(ex.value, rc.value);
        } else {
          prev.resolvedCaptures.push(rc);
          byReg.set(rc.innerReg, rc);
          changed = true;
        }
      }
      if (firstParamValue) {
        prev.firstParamValue = mergeVal(prev.firstParamValue, firstParamValue);
      }
      if (extraArgs && extraArgs.length > 0) {
        if (!prev.extraArgs) {
          prev.extraArgs = extraArgs.slice();
          changed = true;
        } else {
          for (let i = 0; i < extraArgs.length; i++) {
            prev.extraArgs[i] = mergeVal(prev.extraArgs[i], extraArgs[i]);
          }
        }
      }
      if (changed) prev._dirty = true;
      return;
    }
    const entry = {
      fn: calleeFn,
      resolvedCaptures,
      rawCaptures: closureCaptures,
      firstParamType,
      firstParamValue: firstParamValue || null,
      extraArgs: extraArgs || null,
      handlerContext,
      registrationLoc: loc,
      registrationPath: ctx.currentPath || null,
      opaqueFallback: !!opaqueFallback,
      native: nativeCallee,
      thisValue: cbThis,
      boundArgs,
      eventTarget,
      promiseBox,
      promiseReject,
      derivedBox,
      entryPoint: (callOpts && callOpts.entryPoint) || null,
      onlyIfUncalled: !!(callOpts && callOpts.onlyIfUncalled),
    };
    ctx._registeredCallbackBySite.set(siteKey, entry);
    if (!ctx._registeredCallbackByBaseSite.has(baseSiteKey)) {
      ctx._registeredCallbackByBaseSite.set(baseSiteKey, entry);
    }
    ctx._registeredCallbacks.push(entry);
  }

  // The Event object a listener receives, as far as the registration
  // tells us: `currentTarget` is the object the listener sits on. For
  // a target that cannot have descendants (XHR, WebSocket, FileReader,
  // a Worker, `window` …) the event is dispatched AT it, so `target`
  // and `srcElement` are the same object. A DOM Node may receive an
  // event bubbling up from a descendant, so those stay unknown.
  function refineEventParam(ctx, evVal, cb) {
    if (!evVal || evVal.kind !== D.V.OPAQUE) return evVal;
    const tgt = cb.eventTarget;
    const evName = cb.handlerContext && typeof cb.handlerContext.event === 'string' &&
      cb.handlerContext.event.length > 0 ? cb.handlerContext.event : null;
    if (!tgt && !evName) return evVal;
    const props = Object.assign(Object.create(null), evVal.refinedProps || null);
    if (evName && !hasOwn(props, 'type')) {
      props.type = D.concrete(evName, 'string', cb.registrationLoc);
    }
    if (tgt) {
      if (!hasOwn(props, 'currentTarget')) props.currentTarget = tgt;
      let canBubbleFromDescendant = false;
      for (const tv of D.disjunctVariants(tgt)) {
        const tn = tv && tv.typeName;
        if (!tn || D.typeChainIncludes(ctx.typeDB, tn, 'Node') || tn === 'Window') {
          canBubbleFromDescendant = true;
          break;
        }
      }
      if (!canBubbleFromDescendant) {
        if (!hasOwn(props, 'target')) props.target = tgt;
        if (!hasOwn(props, 'srcElement')) props.srcElement = tgt;
      }
    }
    return Object.freeze(Object.assign({}, evVal, { refinedProps: Object.freeze(props) }));
  }

  function buildCallbackInitState(ctx, cb, persistedState) {
    let init = D.createStateSharingHeap(persistedState);
    for (const rc of cb.resolvedCaptures) {
      init = D.setReg(init, rc.innerReg, rc.value);
    }
    // For module-top-level or persisted-env captured variables initialized or
    // updated after callback registration (e.g. `addEventListener('click', fn);
    // const s = location.hash; function fn() { innerHTML = s; }`),
    // pick up the live post-initialization value from `persistedState`.
    if (cb.rawCaptures && cb.rawCaptures.length > 0 && persistedState) {
      for (const c of cb.rawCaptures) {
        if (!c || c.innerReg == null) continue;
        if (c.isTopSlot) {
          const topReg = (ctx && ctx.module && ctx.module.top && ctx.module.top._finalSlotRegs && c.slotKey)
            ? (ctx.module.top._finalSlotRegs[c.slotKey] || c.finalOuterReg)
            : c.finalOuterReg;
          if (topReg != null) {
            const postTopVal = D.getReg(persistedState, topReg);
            if (postTopVal && postTopVal.kind !== D.V.BOTTOM) {
              init = D.setReg(init, c.innerReg, postTopVal);
              continue;
            }
          }
        }
        const colonIdx = c.slotKey ? c.slotKey.indexOf(':') : -1;
        const declFnId = colonIdx > 0 ? c.slotKey.slice(0, colonIdx) : null;
        const declFn = (declFnId && ctx && ctx.module) ? getFunctionById(ctx.module, declFnId) : null;
        const isMutatedOrHoisted = !c.value || c.value.kind === D.V.BOTTOM ||
          (c.finalOuterReg != null && c.finalOuterReg !== c.outerReg) ||
          !!(declFn && declFn._mutatedOrHoistedSlots && declFn._mutatedOrHoistedSlots.has(c.slotKey));
        if (isMutatedOrHoisted && c.slotKey && persistedState.heap) {
          const ev = resolveEnvCellSlot(persistedState.heap, c, ctx.typeDB);
          if (ev) init = D.setReg(init, c.innerReg, ev);
        }
      }
    }
    // Lexical `this` register: nested arrow functions read the
    // handler's `this` through it.
    if (cb.fn.thisReg != null) {
      init = D.setReg(init, cb.fn.thisReg, cb.thisValue ||
        D.withDomCell(D.opaque([], 'Window', cb.registrationLoc), 'dom:global:window'));
    }
    const params = cb.fn.params || [];
    const nBound = cb.boundArgs ? cb.boundArgs.length : 0;
    if (!ctx._calledParamAssumptions) ctx._calledParamAssumptions = new Set();
    for (let ppi = 0; ppi < params.length; ppi++) {
      const paramReg = params[ppi];
      // Arguments fixed by `.bind(thisArg, a, b)` come first; the
      // runtime-supplied ones (event, timer args) follow.
      if (ppi < nBound) {
        init = D.setReg(init, paramReg, cb.boundArgs[ppi] || D.concrete(undefined, undefined, cb.registrationLoc));
        continue;
      }
      const pi = ppi - nBound;
      if (cb.extraArgs && pi < cb.extraArgs.length && cb.extraArgs[pi]) {
        init = D.setReg(init, paramReg, cb.extraArgs[pi]);
        continue;
      }
      const typeName = (pi === 0 && cb.firstParamType) ? cb.firstParamType : null;
      const paramKey = cb.fn.id + ':' + paramReg;
      let aId;
      if (!ctx._calledParamAssumptions.has(paramKey)) {
        // An entry point's caller is code outside the analysis: what it
        // passes is unknown, and walking with an untainted placeholder
        // can miss a flow that depends on it — a soundness assumption.
        const a = cb.entryPoint
          ? ctx.assumptions.raise(
            REASONS.EXTERNAL_MODULE,
            'parameter of entry point `' + cb.entryPoint + '` is supplied by a caller outside the analysed code — ' +
              'walked with an unknown, untainted placeholder; a flow that depends on what the caller passes is not reported',
            cb.registrationLoc,
            { severity: 'soundness' }
          )
          : ctx.assumptions.raise(
            REASONS.UI_INTERACTION,
            'callback argument is supplied by the runtime — walking with an Opaque placeholder' +
              (typeName ? ' typed as ' + typeName : ''),
            cb.registrationLoc
          );
        aId = a.id;
        ctx._calledParamAssumptions.add(paramKey);
        ctx._calledParamAssumptionIds = ctx._calledParamAssumptionIds || Object.create(null);
        ctx._calledParamAssumptionIds[paramKey] = aId;
      } else {
        aId = (ctx._calledParamAssumptionIds && ctx._calledParamAssumptionIds[paramKey]) || null;
      }
      // A known resolution value (see walkCallbackArgs) replaces
      // the opaque placeholder for the first parameter, so taint
      // carried by the promise reaches the handler body.
      const p0 = pi === 0 ? callbackFirstArg(cb) : null;
      if (p0) {
        init = D.setReg(init, paramReg, p0);
        continue;
      }
      let pv = D.opaque(aId != null ? [aId] : [], typeName, cb.registrationLoc);
      if (pi === 0 && cb.handlerContext && cb.handlerContext.event) pv = refineEventParam(ctx, pv, cb);
      init = D.setReg(init, paramReg, pv);
    }
    if (cb.registrationPath) init = D.withPath(init, cb.registrationPath);
    return init;
  }

  // First runtime-supplied argument of a registered callback when it
  // is known: the value recorded at registration, joined — for a
  // promise reaction — with whatever the promise's box holds NOW, so
  // a resolution that happened after registration is seen on the next
  // fixpoint pass.
  function callbackFirstArg(cb) {
    let p0 = cb.firstParamValue || null;
    if (cb.promiseBox) {
      const bv = cb.promiseReject ? cb.promiseBox.rejected : cb.promiseBox.value;
      if (bv) {
        // A registration-time value that is the still-pending promise
        // itself says nothing beyond what the box now says.
        p0 = (p0 && !p0._promiseBox) ? D.join(p0, bv) : bv;
      }
    }
    return p0;
  }

  // The runtime-supplied argument list of a registered callback, for
  // targets that are not closures (promise resolvers).
  function callbackRuntimeArgs(ctx, cb) {
    const out = cb.boundArgs ? cb.boundArgs.slice() : [];
    if (cb.extraArgs && cb.extraArgs.length > 0) {
      for (let i = 0; i < cb.extraArgs.length; i++) {
        out.push(cb.extraArgs[i] || D.concrete(undefined, undefined, cb.registrationLoc));
      }
      return out;
    }
    const p0 = callbackFirstArg(cb);
    if (p0) {
      out.push(p0);
    } else {
      let pv = D.opaque([], cb.firstParamType || null, cb.registrationLoc);
      if (cb.handlerContext && cb.handlerContext.event) pv = refineEventParam(ctx, pv, cb);
      out.push(pv);
    }
    return out;
  }

  // walkRegisteredCallback — walks one registered callback against
  // a supplied persisted state, returning the callback's exit
  // state (or null when recursion-guarded). Used by the fixpoint
  // driver to iterate callbacks with the growing persisted heap.
  async function walkRegisteredCallback(ctx, cb, persistedState) {
    if (cb.native) {
      // A native callable registered as a callback (a promise resolver
      // handed to a timer or used as an event handler): "calling" it
      // settles its promise with the runtime-supplied argument.
      let st = D.createStateSharingHeap(persistedState);
      if (cb.registrationPath) st = D.withPath(st, cb.registrationPath);
      const savedNativeFrame = pushFrameEnv(ctx, {
        _activeForInKey: null,
        currentPath: cb.registrationPath || null,
        _currentHandlerContext: cb.handlerContext || null,
      });
      try {
        const r = await invokeCalleeValue(
          ctx, st, { _id: 'cbn' }, cb.native,
          cb.thisValue || D.concrete(undefined, undefined, cb.registrationLoc),
          callbackRuntimeArgs(ctx, cb), cb.registrationLoc
        );
        const end = D.freezeState(r.state);
        return { exitState: end, exitVariants: [end], thrownStates: [] };
      } finally {
        popFrameEnv(ctx, savedNativeFrame);
      }
    }
    if (!cb.fn || !cb.fn.cfg) return null;
    let init = buildCallbackInitState(ctx, cb, persistedState);
    const cbThis = cb.fn.isArrow ? null : (cb.thisValue || null);
    const fp = buildArgsFingerprint(cb.fn, init, cb.fn.captures || [], cbThis);
    const frame = { funcId: cb.fn.id, argsFp: fp, callSiteId: 'cb:' + cb.fn.id };
    if (D.callStackContains(init, frame)) return null;
    init = D.pushCallStack(init, frame);

    // `arguments` inside the callback: the values bound to its
    // parameters, then any further runtime-supplied arguments.
    const runtimeArgs = callbackRuntimeArgs(ctx, cb);
    const cbParams = cb.fn.params || [];
    const restAt = cb.fn.restParamIndex != null ? cb.fn.restParamIndex : -1;
    const effArgs = [];
    for (let ai = 0; ai < Math.max(runtimeArgs.length, restAt >= 0 ? 0 : cbParams.length); ai++) {
      const pv = (ai < cbParams.length && ai !== restAt && (restAt < 0 || ai < restAt))
        ? D.getReg(init, cbParams[ai])
        : null;
      effArgs.push((pv && pv.kind !== D.V.BOTTOM) ? pv : (runtimeArgs[ai] || D.concrete(undefined, undefined, cb.registrationLoc)));
    }
    const savedCbFrame = pushFrameEnv(ctx, {
      _activeForInKey: null,
      _currentThisValue: cbThis,
      _currentHandlerContext: cb.handlerContext || null,
      _currentEffectiveArgs: effArgs,
      _frameArgsIds: null,
    });
    try {
      const analyse = getAnalyseFunction(ctx);
      const result = await analyse(ctx.module, cb.fn, init, ctx);
      // A promise reaction's outcome settles the promise that `then` /
      // `catch` returned: its return value fulfils it, an uncaught
      // throw rejects it. (An async reaction's own Promise is adopted.)
      if (cb.derivedBox && result) {
        let st = D.freezeState(result.exitState || init);
        let rv = result.returnValue || null;
        const tv = result.thrownValue || null;
        if (cb.fn.isAsync && (rv || tv)) {
          rv = wrapPromiseValue(result.alwaysThrows ? null : rv, cb.registrationLoc, tv);
        }
        if (rv && rv.kind !== D.V.BOTTOM && !(result.alwaysThrows && !cb.fn.isAsync)) {
          st = await settlePromiseBox(ctx, st, { _id: 'cbr' }, cb.derivedBox, false, rv, cb.registrationLoc);
        }
        if (!cb.fn.isAsync && tv && tv.kind !== D.V.BOTTOM) {
          st = await settlePromiseBox(ctx, st, { _id: 'cbr' }, cb.derivedBox, true, tv, cb.registrationLoc);
        }
      }
      return result;
    } finally {
      popFrameEnv(ctx, savedCbFrame);
    }
  }





  function buildArgsFingerprintParts(calleeFn, calleeInit, closureCaptures, thisValue, effectiveArgs, ignoreAssumptions) {
    let base = '';
    const paramCount = calleeFn.params ? calleeFn.params.length : 0;
    if (calleeFn.params) {
      const p = ['p='];
      for (let i = 0; i < calleeFn.params.length; i++) {
        p.push(D.valueFingerprint(D.getReg(calleeInit, calleeFn.params[i]), ignoreAssumptions), ',');
      }
      base = p.join('');
    }
    if (effectiveArgs && effectiveArgs.length > paramCount) {
      const ea = ['|ea='];
      for (let i = paramCount; i < effectiveArgs.length; i++) {
        ea.push(D.valueFingerprint(effectiveArgs[i], ignoreAssumptions), ',');
      }
      base += ea.join('');
    }
    let caps = '';
    if (closureCaptures && closureCaptures.length > 0) {
      const cp = ['|c='];
      for (let i = 0; i < closureCaptures.length; i++) {
        const c = closureCaptures[i];
        if (!c) continue;
        const v = c.innerReg != null ? D.getReg(calleeInit, c.innerReg) : null;
        cp.push(D.valueFingerprint(v, ignoreAssumptions), ',');
      }
      caps = cp.join('');
    }
    const thisPart = thisValue ? ('|t=' + D.valueFingerprint(thisValue, ignoreAssumptions)) : '';
    return {
      full: base + caps + thisPart,
      noCaps: base + thisPart,
      noThis: base + caps,
    };
  }

  function buildArgsFingerprint(calleeFn, calleeInit, closureCaptures, thisValue, includeHeap, effectiveArgs, ignoreAssumptions) {
    const fp = buildArgsFingerprintParts(calleeFn, calleeInit, closureCaptures, thisValue, effectiveArgs, ignoreAssumptions).full;
    return includeHeap ? (fp + '|h=' + heapIdentityTag(calleeInit.heap)) : fp;
  }

  // Assign a stable, process-unique id + in-place mutation epoch to
  // each heap overlay object. Unfrozen intra-block mutations bump
  // `o._ver`, so a heap write between two calls in the same basic
  // block always invalidates the summary cache key.
  const _heapIdMap = new WeakMap();
  let _nextHeapId = 1;
  function heapIdentityTag(heap) {
    if (!heap) return '0';
    if (heap._trie !== undefined) {
      if (heap._mutable && heap.own && heap.own.size > 0) {
        let id = _heapIdMap.get(heap);
        if (id == null) { id = _nextHeapId++; _heapIdMap.set(heap, id); }
        return 'm' + id + ':' + (heap._ver || 0);
      }
      const keyObj = heap._trie || heap;
      let id = _heapIdMap.get(keyObj);
      if (id == null) { id = _nextHeapId++; _heapIdMap.set(keyObj, id); }
      return id + ':0';
    }
    let o = heap;
    while (o && o.own && o.own.size === 0 && o.parent) o = o.parent;
    if (!o) return '0';
    let id = _heapIdMap.get(o);
    if (id == null) {
      id = _nextHeapId++;
      _heapIdMap.set(o, id);
    }
    return id + ':' + (o._ver || 0);
  }

  // True iff `candidate` adds no writes over `base` —
  // i.e. same persistent trie root (and empty mutable overlays).
  function isEmptyOverlayOver(candidate, base) {
    if (candidate === base) return true;
    if (!candidate || !base) return false;
    if (candidate._trie !== undefined && base._trie !== undefined) {
      return candidate._trie === base._trie &&
        (!candidate.own || candidate.own.size === 0) &&
        (!base.own || base.own.size === 0);
    }
    let o = candidate;
    while (o && o !== base) {
      if (o.own && o.own.size > 0) return false;
      o = o.parent;
    }
    return o === base;
  }

  // Lexical-scope-safe fallback lookup for hoisted or free-reference
  // user functions. Walks from `ctx._currentFnId` up its `parentId`
  // chain to `module.top`, preventing nested functions inside
  // unrelated scopes from hijacking globals or sibling calls.
  function resolveUserFunctionByName(ctx, name) {
    if (!name || !ctx || !ctx.module || !ctx.module.functions) return null;
    const fns = ctx.module.functions;
    const topId = ctx.module.top ? ctx.module.top.id : null;
    const ancestors = [];
    const seen = new Set();
    let curId = ctx._currentFnId != null ? ctx._currentFnId : topId;
    while (curId != null && !seen.has(curId)) {
      seen.add(curId);
      ancestors.push(curId);
      const curFn = fns.find(f => f.id === curId);
      curId = (curFn && curFn.parentId != null) ? curFn.parentId : null;
    }
    if (topId != null && !seen.has(topId)) ancestors.push(topId);
    for (const parentId of ancestors) {
      for (const f of fns) {
        if (f.name === name && f.parentId === parentId) return f;
      }
    }
    for (const f of fns) {
      if (f.name === name && f.parentId == null && f !== ctx.module.top) return f;
    }
    return null;
  }

  // Unwrap chained `.bind()` wrappers (`f.bind(a, 1).bind(b, 2)(3)`).
  // Outermost bind's `thisArg` wins (JS spec) and bound args prepend
  // from innermost to outermost.
  function unwrapBoundCall(callee, thisValue, args) {
    if (!callee || !callee.boundCall) {
      return { callee, thisValue, args };
    }
    const origTail = getSpreadTail(args);
    let cur = callee;
    let boundThis = thisValue;
    let effectiveArgs = args;
    let prepended = 0;
    const seen = new Set();
    while (cur && cur.boundCall && !seen.has(cur.boundCall)) {
      seen.add(cur.boundCall);
      const bc = cur.boundCall;
      if (bc.args && bc.args.length > 0) {
        effectiveArgs = bc.args.concat(effectiveArgs);
        prepended += bc.args.length;
      }
      boundThis = bc.thisArg;
      cur = bc.target;
    }
    if (origTail && effectiveArgs !== args) {
      withSpreadTail(
        effectiveArgs,
        origTail.tail,
        origTail.tailStart + prepended,
        origTail.minLen + prepended
      );
    }
    return { callee: cur, thisValue: boundThis, args: effectiveArgs };
  }

  function wrapPromiseValue(val, loc, rejVal) {
    if (!val && rejVal) {
      const wrapped = D.opaque(rejVal.assumptionIds || [], 'Promise', loc);
      return Object.freeze(Object.assign({}, wrapped, { rejectionValue: rejVal }));
    }
    const v = val || D.concrete(undefined, undefined, loc);
    if (v.typeName === 'Promise' && (v.resolutionValue || v.rejectionValue || v.innerType)) {
      if (rejVal) {
        const nextRej = v.rejectionValue ? D.join(v.rejectionValue, rejVal) : rejVal;
        return Object.freeze(Object.assign({}, v, { rejectionValue: nextRej }));
      }
      return v;
    }
    let wrapped = D.opaque(v.assumptionIds || [], 'Promise', loc, v.labels);
    if (v.formula) wrapped = D.withFormula(wrapped, v.formula);
    if (v.sanitizedFor && v.labels && v.labels.size > 0) {
      wrapped = D.withSanitizedFor(wrapped, v.sanitizedFor);
    }
    const extra = { resolutionValue: v };
    if (rejVal) extra.rejectionValue = rejVal;
    return Object.freeze(Object.assign({}, wrapped, extra));
  }

  // --- Promise boxes -----------------------------------------------------------
  //
  // A promise created by `new Promise(executor)` (or
  // `Promise.withResolvers()`, or `.then()` on such a promise) is
  // settled by calling its resolver functions — and those are
  // first-class values: stored, passed to `setTimeout`, called from an
  // XHR `onload` three callbacks later. The value the promise resolves
  // to is therefore not known where the promise is created.
  //
  // Each such promise owns a BOX, keyed by its allocation site so that
  // re-walking the site (loop, callback fixpoint) finds the same box.
  // The box holds the JOIN of every value any call of its resolve /
  // reject function has passed, wherever that call happened. That is a
  // flow-insensitive summary, sound because it only grows. The promise
  // value and both resolver values point at the box, and reads of the
  // promise (`await`, `.then` reactions, property access through
  // `unwrapPromiseValue`) consult it at the time of the read.
  //
  // Late resolution is handled by the whole-program fixpoint:
  //   * a `.then` / `.catch` reaction is a registered callback whose
  //     parameter is read from the box each time it is walked;
  //   * the callback's return value settles the DERIVED promise's box,
  //     so chains propagate;
  //   * `ctx._promiseEpoch` counts box growth, and the driver keeps
  //     iterating while it changes (and re-walks the top level when a
  //     top-level `await` read a box that later grew).
  function promiseBoxFor(ctx, key) {
    if (!ctx._promiseResolveBoxes) ctx._promiseResolveBoxes = new Map();
    let box = ctx._promiseResolveBoxes.get(key);
    if (!box) {
      box = {
        key,
        value: null,
        rejected: null,
        onFulfilled: [],
        onRejected: [],
        fired: new Set(),
        passFulfil: [],     // boxes that adopt this box's fulfilment unchanged
        passReject: [],     // boxes that adopt this box's rejection unchanged
      };
      ctx._promiseResolveBoxes.set(key, box);
    }
    return box;
  }

  function promiseResolverValues(box, loc) {
    const resolveFn = Object.freeze(Object.assign({},
      D.opaque([], 'Function', loc),
      { _promiseResolveToken: box.key, entityId: 'pres:' + box.key }
    ));
    const rejectFn = Object.freeze(Object.assign({},
      D.opaque([], 'Function', loc),
      { _promiseRejectToken: box.key, entityId: 'prej:' + box.key }
    ));
    return { resolveFn, rejectFn };
  }

  // Attach `box` to a promise value (each variant of a Disjunct).
  function withPromiseBox(val, box, loc) {
    const attach = (v) => {
      const base = (v && v.kind === D.V.OPAQUE && v.typeName === 'Promise')
        ? v
        : wrapPromiseValue(v, loc);
      return Object.freeze(Object.assign({}, base, { _promiseBox: box, entityId: 'pbox:' + box.key }));
    };
    if (!val || val.kind === D.V.BOTTOM) return attach(D.opaque([], 'Promise', loc));
    if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
      let acc = null;
      for (const v of val.variants) {
        const a = attach(v);
        acc = acc ? D.join(acc, a) : a;
      }
      return acc;
    }
    return attach(val);
  }

  // The box a `then` / `catch` call on a boxed promise
  // settles: one per (parent box, call site).
  function derivedPromiseBox(ctx, parentBox, instr) {
    return promiseBoxFor(ctx, 'then:' + parentBox.key + '@' + (instr && instr._id != null ? instr._id : '?'));
  }

  function linkPromisePassThrough(ctx, from, to, kind) {
    const list = kind === 'reject' ? from.passReject : from.passFulfil;
    if (from === to || list.indexOf(to) !== -1) return;
    list.push(to);
  }

  // The user-defined `then` method of a heap object (a "thenable"), or
  // null. Promises of the engine's own are not heap objects.
  function userThenOf(ctx, state, v, loc) {
    if (!v || v.kind !== D.V.OBJECT || !v.objId) return null;
    const cell = D.overlayGet(state.heap, v.objId);
    if (!cell || !cell.fields) return null;
    const thenVal = propLookupForVariant(ctx, state, v, { propName: 'then' }, loc);
    if (!thenVal) return null;
    const callables = D.disjunctVariants(thenVal).filter(x => x && (x.kind === D.V.CLOSURE || x.boundCall));
    if (callables.length === 0) return null;
    return callables.length === 1 ? callables[0] : D.disjunct(callables, loc);
  }

  // A promise resolved with `value` where `value` is, or may be, a user
  // thenable (`Promise.resolve(th)`, `return th` from an async
  // function): the promise adopts the thenable — its `then` is called
  // with the promise's resolving functions. Returns `{ state, value }`
  // with a boxed promise, or null when no variant of `value` is a
  // thenable and the ordinary representation applies.
  async function promiseResolvedWith(ctx, state, instr, value, loc, tag) {
    if (!value || value.kind === D.V.BOTTOM) return null;
    if (!D.disjunctVariants(value).some(v => userThenOf(ctx, state, v, loc))) return null;
    const box = promiseBoxFor(ctx, siteObjId(ctx, state, instr, tag || 'thn'));
    state = await settlePromiseBox(ctx, state, instr, box, false, value, loc);
    return { state, value: withPromiseBox(null, box, loc) };
  }

  // settlePromiseBox — record that `box` may be resolved (or rejected)
  // with `val`, then run whatever is already waiting on it. Returns
  // the state after any reactions it ran. Resolving with a promise
  // adopts that promise's own outcome.
  async function settlePromiseBox(ctx, state, instr, box, isReject, val, loc) {
    const work = [{ box, isReject, val }];
    const linked = new Set();
    while (work.length > 0) {
      const item = work.pop();
      const b = item.box;
      let v = item.val || D.concrete(undefined, undefined, loc);
      if (!item.isReject) {
        // Adoption: `resolve(otherPromise)`.
        const pvs = D.disjunctVariants(v);
        let plain = null;
        let adopted = false;
        for (const pv of pvs) {
          if (pv && pv.kind === D.V.OPAQUE && pv.typeName === 'Promise' &&
              (pv.resolutionValue || pv.rejectionValue || pv._promiseBox || pv.innerType)) {
            adopted = true;
            if (pv.resolutionValue) work.push({ box: b, isReject: false, val: pv.resolutionValue });
            if (pv.rejectionValue) work.push({ box: b, isReject: true, val: pv.rejectionValue });
            if (pv._promiseBox && pv._promiseBox !== b) {
              const src = pv._promiseBox;
              linkPromisePassThrough(ctx, src, b, 'fulfil');
              linkPromisePassThrough(ctx, src, b, 'reject');
              if (src.value) work.push({ box: b, isReject: false, val: src.value });
              if (src.rejected) work.push({ box: b, isReject: true, val: src.rejected });
            }
            if (!pv.resolutionValue && !pv._promiseBox && pv.innerType) {
              work.push({ box: b, isReject: false, val: unwrapPromiseVariant(pv) });
            }
          } else if (pv && userThenOf(ctx, state, pv, loc)) {
            // Adoption of a user thenable: `resolve({ then(res, rej) {…} })`
            // calls its `then` with this promise's resolving functions.
            adopted = true;
            const thenKey = b.key + '|' + pv.objId;
            if (!linked.has(thenKey)) {
              linked.add(thenKey);
              const fns = promiseResolverValues(b, loc);
              const tr = await invokeCalleeValue(ctx, state, instr, userThenOf(ctx, state, pv, loc), pv,
                [fns.resolveFn, fns.rejectFn], loc);
              state = tr.state;
            }
          } else if (pv) {
            plain = plain ? D.join(plain, pv) : pv;
          }
        }
        if (adopted) {
          if (!plain) continue;
          v = plain;
        }
      }
      const slot = item.isReject ? 'rejected' : 'value';
      const prev = b[slot];
      const next = prev ? D.join(prev, v) : v;
      if (!prev || D.valueFingerprint(next) !== D.valueFingerprint(prev)) {
        b[slot] = next;
        ctx._promiseEpoch = (ctx._promiseEpoch || 0) + 1;
      }
      // Reactions registered before this settlement run now, in the
      // settling job's state (their own walk as registered callbacks
      // covers the rest).
      const waiters = item.isReject ? b.onRejected : b.onFulfilled;
      if (waiters && waiters.length > 0) {
        const vfp = D.valueFingerprint(b[slot]);
        for (let wi = 0; wi < waiters.length; wi++) {
          const w = waiters[wi];
          const fireKey = (item.isReject ? 'R:' : 'F:') + wi + ':' + vfp;
          if (b.fired.has(fireKey)) continue;
          b.fired.add(fireKey);
          const r = await invokeCalleeValue(
            ctx, state, w.instr || instr, w.cb,
            D.concrete(undefined, undefined, w.loc || loc), [b[slot]], w.loc || loc
          );
          state = r.state;
        }
      }
      const pass = item.isReject ? b.passReject : b.passFulfil;
      for (let pi = 0; pi < pass.length; pi++) {
        const lk = b.key + '>' + pass[pi].key + ':' + slot + ':' + D.valueFingerprint(b[slot]);
        if (linked.has(lk)) continue;
        linked.add(lk);
        work.push({ box: pass[pi], isReject: item.isReject, val: b[slot] });
      }
    }
    return state;
  }

  // An `await` (which cannot be re-run on its own) read `box`. Remember
  // what it saw while the top-level job was being walked, so the driver
  // can tell whether a later settlement made that read stale.
  function promiseBoxFingerprint(box) {
    return (box.value ? D.valueFingerprint(box.value) : '-') + '/' +
      (box.rejected ? D.valueFingerprint(box.rejected) : '-');
  }

  function noteAwaitRead(ctx, box) {
    if (!ctx._inTopLevelWalk) return;
    if (!ctx._awaitReads) ctx._awaitReads = new Map();
    ctx._awaitReads.set(box, promiseBoxFingerprint(box));
  }

  // True when some promise box awaited during the top-level walk has
  // since been settled with more than that `await` saw.
  function hasStaleAwaitReads(ctx) {
    if (!ctx._awaitReads) return false;
    for (const [box, fp] of ctx._awaitReads) {
      if (promiseBoxFingerprint(box) !== fp) return true;
    }
    return false;
  }

  // Values the promise boxes keep alive (heap GC roots for the driver).
  function promiseBoxRoots(ctx) {
    const out = [];
    if (!ctx._promiseResolveBoxes) return out;
    for (const box of ctx._promiseResolveBoxes.values()) {
      if (box.value) out.push(box.value);
      if (box.rejected) out.push(box.rejected);
      for (const w of box.onFulfilled) if (w.cb) out.push(w.cb);
      for (const w of box.onRejected) if (w.cb) out.push(w.cb);
    }
    return out;
  }

  // invokeAccessor — run an accessor body and return its value.
  //
  // Returns `{ state, value }`: the state carries any heap writes the
  // accessor performed (a setter's whole purpose) and, like any call,
  // whatever it threw (`state.throws.pending`, a definite throw aborts
  // the instruction so an enclosing `catch` sees it).
  //
  // An accessor call is an ordinary function call that happens to have
  // no call syntax, so it goes through `invokeUserFunction`: captured
  // variables resolve through the same live-binding path explicit
  // calls use (the property-access instruction being applied carries
  // `liveBindings` just like a `Call`), `arguments` is the argument
  // list, recursion is guarded, and the summary cache applies.
  async function invokeAccessor(ctx, state, closureValue, thisValue, args, loc) {
    const fn = closureValue && closureValue.functionId
      ? getFunctionById(ctx.module, closureValue.functionId)
      : null;
    if (!fn || !fn.cfg) return { state, value: null };
    return await invokeUserFunction(
      ctx, state, implicitCallInstr(ctx, 'acc:' + fn.id), closureValue, fn,
      thisValue || null, args || [], loc
    );
  }




  // Walk a resolved user function with the given `thisValue` and
  // expanded `effectiveArgs`, returning `{ state, value }`.
  async function invokeUserFunction(ctx, state, instr, calleeVariant, calleeFn, thisValue, effectiveArgs, loc, callOpts) {
    let calleeInit = D.createStateSharingHeap(state);
    // Interprocedural path-sensitivity (Phase D / Wave 11):
    // seed the callee's initial `path` with the caller's
    // current `path`. As the callee branches, every split
    // refines this by conjoining the local branch formula, so
    // any sink fired anywhere inside the callee carries the
    // FULL path from the outermost function entry down to the
    // sink — including all caller-side branches. Without this
    // seeding, the callee analyses under an empty `path` and
    // the Z3 refutation layer cannot use caller-side
    // constraints to prove infeasibility.
    const callerPath = ctx.currentPath || null;
    if (callerPath) {
      calleeInit = D.withPath(calleeInit, callerPath);
    }
    // Closure captures: bind each captured register in the
    // callee's init state. We prefer the caller's CURRENT
    // state over the applyFunc-time snapshot:
    //
    //   * If the caller's state has a value for the capture's
    //     outerReg, use it. This gives correct semantics when
    //     the outer variable was reassigned between closure
    //     creation and the current call (the closure sees the
    //     latest value, matching JS live-environment
    //     semantics).
    //
    //   * Otherwise, fall back to the applyFunc-time snapshot.
    //     This is what ESCAPED closures need: the closure was
    //     returned from an outer function whose state is no
    //     longer available, so the snapshot is the only record
    //     of the captured value.
    //
    // The fixup pass at IR build time ensures outerReg is
    // the register the declaring function bound LAST for the
    // name — so when we check caller state, we check the
    // latest register.
    const closureCaptures = (calleeVariant && calleeVariant.captures) || [];
    for (const c of closureCaptures) {
      if (!c || c.innerReg == null) continue;
      const val = resolveCaptureValue(ctx, state, instr, c);
      if (val) {
        calleeInit = D.setReg(calleeInit, c.innerReg, val);
      }
    }
    // Named FunctionExpression self-reference register.
    if (calleeFn.selfReg != null && calleeVariant) {
      calleeInit = D.setReg(calleeInit, calleeFn.selfReg, calleeVariant);
    }
    // Lexical `this` and `new.target` registers (captured by nested arrow functions).
    if (calleeFn.thisReg != null) {
      calleeInit = D.setReg(calleeInit, calleeFn.thisReg, thisValue || D.opaque([], null, loc));
    }
    const isSuperCtorCall = !!(instr && instr.isSuperCtorCall);
    const callNewTarget = isSuperCtorCall
      ? (ctx._currentNewTarget || D.concrete(undefined, undefined, loc))
      : D.concrete(undefined, undefined, loc);
    if (calleeFn.newTargetReg != null) {
      calleeInit = D.setReg(calleeInit, calleeFn.newTargetReg, callNewTarget);
    }
    const spreadTail = getSpreadTail(effectiveArgs);
    const restIdx = calleeFn.restParamIndex != null ? calleeFn.restParamIndex : -1;
    const normalParamCount = restIdx >= 0 ? restIdx : calleeFn.params.length;
    for (let i = 0; i < normalParamCount && i < calleeFn.params.length; i++) {
      const paramReg = calleeFn.params[i];
      let argValue;
      if (spreadTail && i >= spreadTail.tailStart) {
        argValue = i < spreadTail.minLen
          ? spreadTail.tail
          : D.join(spreadTail.tail, D.concrete(undefined, undefined, loc));
      } else {
        argValue = effectiveArgs[i] || D.concrete(undefined, undefined, loc);
      }
      calleeInit = D.setReg(calleeInit, paramReg, argValue);
    }
    let restEntryObjId = null;
    let restEntryCell = null;
    if (restIdx >= 0 && restIdx < calleeFn.params.length) {
      // Collect the remaining args into a fresh Array object.
      const restParamReg = calleeFn.params[restIdx];
      const tailArgs = effectiveArgs.slice(restIdx);
      const restObj = allocRestArray(ctx, state, instr, tailArgs, loc, spreadTail, restIdx);
      calleeInit = writeHeapCell(calleeInit, restObj.objId, restObj.cell);
      calleeInit = D.setReg(calleeInit, restParamReg, restObj.ref);
      if (!spreadTail && restObj.objId) {
        restEntryObjId = restObj.objId;
        restEntryCell = D.overlayGet(calleeInit.heap, restObj.objId) || null;
      }
    }

    // Interprocedural call-stack back-edge widening (the exact dual of loop-header
    // widening): when `calleeFn.id` is already active on `state.callStack` as a
    // recursive frame (or at the exact same call site `instr._id`), widen incoming
    // parameters/args against that ancestor frame so recursive functions with
    // monotonically growing indices (`walk(arr, i + 1)`), distinct event/key
    // strings (`add(el, 'focus', ...) -> add(el, 'blur', ...)`), or multi-site
    // mutual recursion (`merge@A -> merge@B -> merge@A`) converge in finite
    // lattice height with zero magic depth caps.
    let anySameFnFrame = null;
    let prevRecFrame = null;
    if (state.callStack && state.callStack.length > 0) {
      for (let si = state.callStack.length - 1; si >= 0; si--) {
        const f = state.callStack[si];
        if (f.funcId !== calleeFn.id) continue;
        if (!anySameFnFrame) anySameFnFrame = f;
        if (f.isRecursive) {
          prevRecFrame = f;
          break;
        }
      }
    }
    const isRecursive = anySameFnFrame !== null;
    let effArgsForCall = effectiveArgs;
    const isStringAtom = (v) => !!(v && (
      (v.kind === D.V.CONCRETE && typeof v.value === 'string') ||
      (v.kind === D.V.ONE_OF && v.typeName === 'string') ||
      (v.kind === D.V.OPAQUE && v.typeName === 'String')
    ));
    const isStringScalar = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vars = D.disjunctVariants(v);
      return vars.length > 0 && vars.every(isStringAtom);
    };
    const isBoolScalar = (v) => !!(v && (
      (v.kind === D.V.CONCRETE && typeof v.value === 'boolean') ||
      (v.kind === D.V.ONE_OF && v.typeName === 'boolean') ||
      (v.kind === D.V.OPAQUE && v.typeName === 'Boolean')
    ));
    const isScalarWideningCandidate = (v) => !!(v && (
      v.kind === D.V.TOP ||
      v.kind === D.V.INTERVAL ||
      (v.kind === D.V.CONCRETE && (typeof v.value === 'number' || typeof v.value === 'string' || typeof v.value === 'boolean')) ||
      (v.kind === D.V.ONE_OF && (v.typeName === 'number' || v.typeName === 'string' || v.typeName === 'boolean')) ||
      (v.kind === D.V.OPAQUE && (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean')) ||
      isStringScalar(v)
    ));
    const widenScalarPair = (pa, ca) => {
      if (isStringScalar(pa) && isStringScalar(ca)) {
        const j = D.join(pa, ca, ctx.typeDB);
        let wv = D.opaque(j.assumptionIds || [], 'String', loc, j.labels);
        const sp = D.commonStringPatternOfValues(D.disjunctVariants(pa).concat(D.disjunctVariants(ca)));
        if (sp) wv = Object.freeze(Object.assign({}, wv, { strPattern: sp }));
        if (j.sanitizedFor && j.sanitizedFor.size > 0) wv = D.withSanitizedFor(wv, j.sanitizedFor);
        return wv;
      }
      if (isBoolScalar(pa) && isBoolScalar(ca)) {
        const j = D.join(pa, ca, ctx.typeDB);
        let wv = D.opaque(j.assumptionIds || [], 'Boolean', loc, j.labels);
        if (j.sanitizedFor && j.sanitizedFor.size > 0) wv = D.withSanitizedFor(wv, j.sanitizedFor);
        return wv;
      }
      return D.widen(pa, ca, ctx.typeDB);
    };
    if (prevRecFrame && prevRecFrame.argVals) {
      const prevArgs = prevRecFrame.argVals;
      const maxLen = Math.max(prevArgs.length, effectiveArgs ? effectiveArgs.length : 0);
      const widenedArgs = [];
      let didWidenAny = false;
      for (let ai = 0; ai < maxLen; ai++) {
        const pa = prevArgs[ai] || D.concrete(undefined, undefined, loc);
        const ca = (effectiveArgs && effectiveArgs[ai]) || D.concrete(undefined, undefined, loc);
        // Only widen scalar numeric/string/boolean induction arguments across
        // recursive call-stack back-edges; never widen distinct `ObjectRef`s
        // together, or a higher-order helper (`forEach(childObj, cb)` nested
        // inside `forEach(parentObj, cb)`) would inherit `parentObj` and
        // re-traverse the parent forever!
        if (isScalarWideningCandidate(pa) && isScalarWideningCandidate(ca) && !D.equals(pa, ca)) {
          widenedArgs.push(widenScalarPair(pa, ca));
          didWidenAny = true;
        } else {
          widenedArgs.push(ca);
        }
      }
      if (didWidenAny) {
        effArgsForCall = widenedArgs;
        const restIdxW = calleeFn.restParamIndex != null ? calleeFn.restParamIndex : -1;
        const normCountW = restIdxW >= 0 ? restIdxW : (calleeFn.params ? calleeFn.params.length : 0);
        for (let pi = 0; pi < normCountW && calleeFn.params && pi < calleeFn.params.length; pi++) {
          calleeInit = D.setReg(calleeInit, calleeFn.params[pi], widenedArgs[pi] || D.concrete(undefined, undefined, loc));
        }
      }
    }

    // Track captured scalar `ClosureCell` values across recursive call-stack
    // back-edges (`let done = false; function step() { if (done) ...; done = true; step(); }`,
    // async worker queues like `p-map`). First recursive step with a mutated scalar
    // cell runs with the exact updated value; subsequent recursive steps widen
    // changed scalar cells into finite lattice height so termination is guaranteed.
    let capScalarMap = null;
    let hasFreshCapScalar = false;
    if (closureCaptures && closureCaptures.length > 0 && calleeInit.heap) {
      const baseCapMap = prevRecFrame
        ? prevRecFrame.capScalarMap
        : (anySameFnFrame ? anySameFnFrame.capScalarMap : null);
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const cap = closureCaptures[ci];
        if (!cap || cap.innerReg == null) continue;
        const ref = D.getReg(calleeInit, cap.innerReg);
        if (!ref || ref.kind !== D.V.OBJECT || !ref.objId) continue;
        const cCell = D.overlayGet(calleeInit.heap, ref.objId);
        if (!cCell || cCell.kind !== 'ClosureCell' || !cCell.fields) continue;
        const cv = cCell.fields.v;
        if (!isScalarWideningCandidate(cv)) continue;
        if (!capScalarMap) capScalarMap = new Map();
        const prevCv = baseCapMap ? baseCapMap.get(ref.objId) : undefined;
        if (prevRecFrame && prevCv && !D.leq(cv, prevCv, ctx.typeDB)) {
          const wv = widenScalarPair(prevCv, cv);
          capScalarMap.set(ref.objId, wv);
          if (!D.leq(wv, prevCv, ctx.typeDB)) {
            hasFreshCapScalar = true;
            const nf = Object.assign(Object.create(null), cCell.fields);
            nf.v = wv;
            calleeInit = writeHeapCell(calleeInit, ref.objId, Object.freeze(Object.assign({}, cCell, {
              fields: Object.freeze(nf),
            })));
          }
        } else {
          capScalarMap.set(ref.objId, cv);
          if (anySameFnFrame && !prevRecFrame && prevCv && !D.equals(prevCv, cv)) {
            hasFreshCapScalar = true;
          }
        }
      }
    }

    const recFpParts = buildArgsFingerprintParts(calleeFn, calleeInit, closureCaptures, thisValue, effArgsForCall, true);
    const recFp = recFpParts.full;
    const recParamsFp = recFpParts.noCaps;
    let hasOpaqueArg = false;
    const concParts = [];
    const inspectArgForRec = (v) => {
      if (!v) return;
      if (v.kind === D.V.OPAQUE || v.kind === D.V.TOP) {
        hasOpaqueArg = true;
      } else if (v.kind === D.V.CONCRETE) {
        concParts.push(typeof v.value + ':' + String(v.value));
      } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let vi = 0; vi < v.variants.length; vi++) {
          const vv = v.variants[vi];
          if (vv && (vv.kind === D.V.OPAQUE || vv.kind === D.V.TOP)) hasOpaqueArg = true;
        }
      }
    };
    if (effArgsForCall) {
      for (let ai = 0; ai < effArgsForCall.length; ai++) inspectArgForRec(effArgsForCall[ai]);
    }
    const baseObjSite = (objId) => {
      if (typeof objId !== 'string') return null;
      if (objId.startsWith('builtin:')) return objId;
      const m = /^O:[^:]+:(i\d+|u\d+)/.exec(objId);
      return m ? m[1] : null;
    };
    let objCtx = null;
    if (thisValue && thisValue.kind === D.V.OBJECT && thisValue.objId) {
      objCtx = baseObjSite(thisValue.objId);
    }
    if (!objCtx && effArgsForCall && effArgsForCall.length > 0) {
      for (let ai = effArgsForCall.length - 1; ai >= 0; ai--) {
        const av = effArgsForCall[ai];
        if (av && av.kind === D.V.OBJECT && av.objId) {
          objCtx = baseObjSite(av.objId);
          if (objCtx) break;
        } else if (av && av.kind === D.V.DISJUNCT && Array.isArray(av.variants)) {
          for (let vi = 0; vi < av.variants.length; vi++) {
            const vv = av.variants[vi];
            if (vv && vv.kind === D.V.OBJECT && vv.objId) {
              objCtx = baseObjSite(vv.objId);
              if (objCtx) break;
            }
          }
          if (objCtx) break;
        }
      }
    }
    const argObjIds = new Set();
    const argObjSites = new Set();
    const nonEmptyArgObjSites = new Set();
    const argScalars = new Set();
    const argFnIds = new Set();
    const capFnIds = new Set();
    const collectFnIdsFromValue = (v, outSet, allowOneHopObj) => {
      if (!v) return;
      if (v.boundCall && v.boundCall.callee) {
        collectFnIdsFromValue(v.boundCall.callee, outSet, false);
      }
      if (v.kind === D.V.CLOSURE && v.functionId) {
        outSet.add(v.functionId);
        return;
      }
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let vi = 0; vi < v.variants.length; vi++) {
          collectFnIdsFromValue(v.variants[vi], outSet, allowOneHopObj);
        }
        return;
      }
      if (allowOneHopObj && v.kind === D.V.OBJECT && v.objId && state && state.heap) {
        const cell = D.overlayGet(state.heap, v.objId);
        if (!cell || D.cellMeta(cell, 'widened')) return;
        if (cell.kind === 'ClosureCell') {
          if (cell.fields && cell.fields.v) {
            collectFnIdsFromValue(cell.fields.v, outSet, false);
          }
          return;
        }
        if ((cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') && cell.fields) {
          for (const fk in cell.fields) {
            collectFnIdsFromValue(cell.fields[fk], outSet, false);
          }
        }
      }
    };
    let activeRootHeap = null;
    let activeRecursiveSameFn = false;
    if (state && state.callStack && state.callStack.length > 0) {
      for (let si = 0; si < state.callStack.length; si++) {
        const sf = state.callStack[si];
        if (!sf || sf.funcId !== calleeFn.id) continue;
        if (!activeRootHeap && sf.rootHeap) activeRootHeap = sf.rootHeap;
        if (sf.isRecursive) activeRecursiveSameFn = true;
      }
    }
    const isEmptyOrWidenedContainer = (objId) => {
      if (!state || !state.heap || !objId) return false;
      if (typeof objId === 'string' && objId.startsWith('builtin:')) return false;
      const c = D.overlayGet(state.heap, objId);
      if (!c || c.kind === 'Proxy') return false;
      // Already-widened containers (e.g. output arrays widened by an earlier
      // recursion cutoff or loop widening) cannot serve as a finite decreasing
      // structural-recursion witness.
      if (D.cellMeta(c, 'widened')) return true;
      // An object created inside an already-recursive activation (absent from
      // `rootHeap`) represents recursively constructed output (`let s = {}`
      // inside a recursive merge/clone), never a finite decreasing pre-existing
      // input tree node.
      if (activeRecursiveSameFn && activeRootHeap && !D.overlayGet(activeRootHeap, objId)) {
        return true;
      }
      if (c.kind === 'Array') {
        const lv = c.fields && c.fields.length;
        if (lv && lv.kind === D.V.CONCRETE && lv.value === 0) return true;
        if (lv && ((lv.kind === D.V.INTERVAL && !Number.isFinite(lv.hi)) || lv.kind === D.V.OPAQUE || lv.kind === D.V.TOP)) return true;
        return false;
      }
      if (D.cellMeta(c, 'any') || D.cellMeta(c, 'opaqueSource') || D.cellMeta(c, 'computedWrite')) return false;
      if (c.kind === 'Object' || c.kind === 'object') {
        if (c.fields) {
          for (const _k in c.fields) return false;
        }
        if (c.getters) {
          for (const _k in c.getters) return false;
        }
        return true;
      }
      return false;
    };
    let _recArgLabels = undefined;
    const intrinsicAtFixpoint = (objId) => {
      if (!isRecursive || !hasOpaqueArg || !state || !state.heap) return false;
      const cell = D.overlayGet(state.heap, objId);
      const cw = cell && cell.meta && (cell.meta.computedWrite || cell.meta.any);
      if (!cw || cw.kind === D.V.BOTTOM) return false;
      if (_recArgLabels === undefined) {
        const roots = effArgsForCall ? effArgsForCall.slice() : [];
        if (thisValue) roots.push(thisValue);
        _recArgLabels = collectReachableHeapTaint(state, roots).labels;
      }
      const needLabels = _recArgLabels;
      const vars = D.disjunctVariants(cw);
      for (let vi = 0; vi < vars.length; vi++) {
        const vv = vars[vi];
        if (!vv || (vv.kind !== D.V.TOP && !(vv.kind === D.V.OPAQUE && !vv.typeName))) continue;
        if (vv.sanitizedFor && vv.sanitizedFor.size > 0) continue;
        if (!needLabels || needLabels.size === 0) return true;
        if (!vv.labels || vv.labels.size < needLabels.size) continue;
        let covers = true;
        for (const l of needLabels) if (!vv.labels.has(l)) { covers = false; break; }
        if (covers) return true;
      }
      return false;
    };
    const isIntrinsicSiteAtFixpoint = (objId) =>
      typeof objId === 'string' && objId.startsWith('builtin:') && intrinsicAtFixpoint(objId);
    const collectArgIdentity = (v) => {
      if (!v) return;
      collectFnIdsFromValue(v, argFnIds, false);
      if (v.kind === D.V.OBJECT && v.objId) {
        argObjIds.add(v.objId);
        const bs = baseObjSite(v.objId);
        if (bs) {
          argObjSites.add(bs);
          if (!isEmptyOrWidenedContainer(v.objId) && !isIntrinsicSiteAtFixpoint(v.objId)) nonEmptyArgObjSites.add(bs);
        }
      } else if (v.kind === D.V.CONCRETE && v.value !== undefined && v.value !== null) {
        argScalars.add(typeof v.value + ':' + String(v.value));
      } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        let hasOpaquePrim = false;
        for (let vi = 0; vi < v.variants.length; vi++) {
          const vv = v.variants[vi];
          if (vv && (vv.kind === D.V.TOP || vv.kind === D.V.OPAQUE)) hasOpaquePrim = true;
        }
        for (let vi = 0; vi < v.variants.length; vi++) {
          const vv = v.variants[vi];
          if (vv && vv.kind === D.V.OBJECT && vv.objId) {
            argObjIds.add(vv.objId);
            const bs = baseObjSite(vv.objId);
            if (bs) {
              argObjSites.add(bs);
              if (!isEmptyOrWidenedContainer(vv.objId) && !isIntrinsicSiteAtFixpoint(vv.objId)) nonEmptyArgObjSites.add(bs);
            }
          } else if (!hasOpaquePrim && vv && vv.kind === D.V.CONCRETE && vv.value !== undefined && vv.value !== null) {
            argScalars.add(typeof vv.value + ':' + String(vv.value));
          }
        }
      }
    };
    const argIntrinsicIds = new Set();
    const collectIntrinsicIds = (v, allowClosureCell, allowClosureCaptures) => {
      if (!v) return;
      if (v.kind === D.V.OBJECT && typeof v.objId === 'string') {
        if (v.objId.startsWith('builtin:')) {
          if (!intrinsicAtFixpoint(v.objId)) argIntrinsicIds.add(v.objId);
          return;
        }
        if (state && state.heap) {
          const cell = D.overlayGet(state.heap, v.objId);
          if (cell && !cell.nullProto &&
              (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array')) {
            argIntrinsicIds.add('proto:Object.prototype');
          }
          if (allowClosureCell && cell && cell.kind === 'ClosureCell' && cell.fields && cell.fields.v) {
            collectIntrinsicIds(cell.fields.v, false, false);
          }
        }
      } else if (v.kind === D.V.OPAQUE && v.typeName === 'GlobalObjectCtor') {
        if (!(intrinsicAtFixpoint('builtin:Object.prototype') && intrinsicAtFixpoint('dom:global:Object'))) {
          argIntrinsicIds.add('type:GlobalObjectCtor');
        }
      } else if (allowClosureCaptures && v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
        for (let ci = 0; ci < v.captures.length; ci++) {
          const cap = v.captures[ci];
          if (cap && cap.value) collectIntrinsicIds(cap.value, true, false);
        }
      } else if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let vi = 0; vi < v.variants.length; vi++) {
          collectIntrinsicIds(v.variants[vi], allowClosureCell, allowClosureCaptures);
        }
      }
    };
    if (thisValue) {
      collectArgIdentity(thisValue);
      collectIntrinsicIds(thisValue, false, true);
    }
    if (effArgsForCall) {
      for (let ai = 0; ai < effArgsForCall.length; ai++) {
        collectArgIdentity(effArgsForCall[ai]);
        collectIntrinsicIds(effArgsForCall[ai], false, true);
      }
    }
    if (closureCaptures && closureCaptures.length > 0) {
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const cap = closureCaptures[ci];
        if (!cap || cap.innerReg == null) continue;
        const capVal = D.getReg(calleeInit, cap.innerReg);
        collectFnIdsFromValue(capVal, capFnIds, true);
        collectIntrinsicIds(capVal, true, false);
      }
    }
    let activeForInKey = (ctx && typeof ctx._activeForInKey === 'string') ? ctx._activeForInKey : null;
    if (activeForInKey === null && state && state.callStack && state.callStack.length > 0) {
      const topFrame = state.callStack[state.callStack.length - 1];
      if (topFrame && typeof topFrame.forInKey === 'string') activeForInKey = topFrame.forInKey;
    }
    const primOrArrRole = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return 0;
      if (v.kind === D.V.CONCRETE) {
        return (typeof v.value === 'string' || typeof v.value === 'number') ? 1 : 0;
      }
      if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return 1;
      if (v.kind === D.V.ONE_OF) return (v.typeName === 'string' || v.typeName === 'number') ? 1 : 0;
      if (v.kind === D.V.OBJECT && v.objId) {
        const c = D.overlayGet(state.heap, v.objId);
        return (c && c.kind === 'Array') ? 2 : 0;
      }
      if (v.kind === D.V.OPAQUE) {
        if (v.typeName === 'String' || v.typeName === 'Number') return 1;
        if (v.typeName === 'Array') return 2;
      }
      return 0;
    };
    const argPrimArrRoles = effArgsForCall ? effArgsForCall.map(primOrArrRole) : null;
    const recursionFrame = {
      funcId: calleeFn.id,
      argsFp: recFp,
      recFp,
      recParamsFp,
      isRecursive,
      widenedRec: prevRecFrame !== null,
      callSiteId: instr._id,
      forInKey: activeForInKey,
      objCtx,
      hasOpaqueArg,
      concreteArgsKey: concParts.join(','),
      argPrimArrRoles,
      argObjIds,
      argObjSites,
      nonEmptyArgObjSites,
      argIntrinsicIds,
      argScalars,
      argFnIds,
      capFnIds,
      capScalarMap,
      hasFreshCapScalar,
      argVals: effArgsForCall ? effArgsForCall.slice() : [],
      thisVal: thisValue || null,
      rootHeap: isRecursive ? null : state.heap,
    };
    if (D.callStackContains(state, recursionFrame)) {
      if (ctx._hasRefinements) {
        let hasRp = !!(thisValue && thisValue.refinedProps);
        if (!hasRp && effArgsForCall) {
          for (let ai = 0; ai < effArgsForCall.length; ai++) {
            if (effArgsForCall[ai] && effArgsForCall[ai].refinedProps) { hasRp = true; break; }
          }
        }
        if (hasRp) ctx._mutCount = (ctx._mutCount || 0) + 1;
      }
      const a = ctx.assumptions.raise(
        REASONS.UNIMPLEMENTED,
        'recursive call to `' + (calleeFn.name || calleeFn.id) +
          '` with the same argument fingerprint already on the call stack — return value conservatively inherits all argument labels',
        loc
      );
      const reached = collectReachableHeapTaint(state, thisValue ? [thisValue, ...effArgsForCall] : effArgsForCall);
      const recChain = [a.id, ...reached.chainIds];
      const recTaint = D.opaque(recChain, null, loc, reached.labels);
      let retSpec = calleeFn._returnSpec;
      if (retSpec === undefined) {
        retSpec = null;
        if (!calleeFn.isAsync && !calleeFn.isGenerator &&
            calleeFn.cfg && calleeFn.cfg.blocks &&
            Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
          const exitBid = calleeFn.cfg.exit;
          const defsByReg = new Map();
          const defCounts = new Map();
          const restReg = (typeof calleeFn.restParamIndex === 'number' && calleeFn.restParamIndex >= 0)
            ? calleeFn.params[calleeFn.restParamIndex] : null;
          let restMutated = false;
          const restMutOrEscapeBlocks = new Set();
          const restReadSites = [];
          for (const [bid, block] of calleeFn.cfg.blocks) {
            for (let ii = 0; ii < block.instructions.length; ii++) {
              const ins = block.instructions[ii];
              if (ins.dest != null) {
                defsByReg.set(ins.dest, { ins, bid, idx: ii });
                defCounts.set(ins.dest, (defCounts.get(ins.dest) || 0) + 1);
                if (restReg && ins.dest === restReg) restMutated = true;
              }
              if (restReg) {
                if ((ins.op === OP.SET_PROP || ins.op === OP.SET_INDEX ||
                     ins.op === OP.DELETE_PROP || ins.op === OP.DELETE_INDEX) &&
                    ins.object === restReg) {
                  restMutated = true;
                } else if (ins.op === OP.CALL || ins.op === OP.NEW || ins.op === OP.CONSTRUCT ||
                           ins.op === OP.SET_GLOBAL || ins.op === OP.STORE_CELL) {
                  const args = ins.args;
                  if (ins.callee === restReg || ins.thisArg === restReg || ins.value === restReg ||
                      (Array.isArray(args) && args.indexOf(restReg) !== -1)) {
                    restMutOrEscapeBlocks.add(bid);
                    restReadSites.push({ bid, idx: ii, isEscape: true });
                  }
                }
              }
            }
          }
          const evalConstPrim = (startReg) => {
            const unOps = [];
            const seenR = new Set();
            let cur = startReg;
            let base = null;
            let foundBase = false;
            while (cur != null && !seenR.has(cur)) {
              seenR.add(cur);
              if ((defCounts.get(cur) || 0) !== 1) return { ok: false };
              const d = defsByReg.get(cur);
              if (!d) return { ok: false };
              const ins = d.ins;
              if (ins.op === OP.CONST) {
                const v = ins.value;
                if (v === null || (typeof v !== 'object' && typeof v !== 'function')) {
                  base = v;
                  foundBase = true;
                  break;
                }
                return { ok: false };
              }
              if (ins.op === OP.COPY && ins.src != null) { cur = ins.src; continue; }
              if (ins.op === OP.UN_OP && ins.operand != null &&
                  (ins.operator === '!' || ins.operator === 'void' ||
                   ins.operator === '-' || ins.operator === '+' || ins.operator === '~')) {
                unOps.push(ins.operator);
                cur = ins.operand;
                continue;
              }
              return { ok: false };
            }
            if (!foundBase) return { ok: false };
            let outV = base;
            for (let ui = unOps.length - 1; ui >= 0; ui--) {
              const op = unOps[ui];
              if (op === '!') outV = !outV;
              else if (op === 'void') outV = undefined;
              else if (op === '-') outV = -outV;
              else if (op === '+') outV = +outV;
              else if (op === '~') outV = ~outV;
            }
            return { ok: true, value: outV };
          };
          const restCleanBefore = (targetBid, targetIdx) => {
            if (!restReg || restMutated) return false;
            if (restMutOrEscapeBlocks.size === 0) return true;
            for (let ri = 0; ri < restReadSites.length; ri++) {
              const rs = restReadSites[ri];
              if (rs.bid === targetBid && rs.idx < targetIdx) return false;
            }
            // BFS backwards from predecessors of targetBid to verify no escape
            // block can reach targetBid before targetIdx.
            const predsOf = new Map();
            for (const [bid, blk] of calleeFn.cfg.blocks) {
              const t = blk.terminator;
              if (!t) continue;
              const addE = (to) => {
                if (to == null) return;
                let arr = predsOf.get(to);
                if (!arr) { arr = []; predsOf.set(to, arr); }
                arr.push(bid);
              };
              if (t.op === OP.JUMP) addE(t.target);
              else if (t.op === OP.BRANCH) { addE(t.trueTarget); addE(t.falseTarget); }
              else if (t.op === OP.SWITCH) {
                for (let ci = 0; ci < (t.cases || []).length; ci++) addE(t.cases[ci].target);
                addE(t.defaultTarget);
              }
            }
            const seen = new Set([targetBid]);
            const queue = (predsOf.get(targetBid) || []).slice();
            for (let qi = 0; qi < queue.length; qi++) {
              const pb = queue[qi];
              if (seen.has(pb)) continue;
              seen.add(pb);
              if (restMutOrEscapeBlocks.has(pb)) return false;
              const pps = predsOf.get(pb);
              if (pps) {
                for (let pi = 0; pi < pps.length; pi++) queue.push(pps[pi]);
              }
            }
            return true;
          };
          const items = [];
          const seenKeys = new Set();
          let hasReturn = false;
          let ok = true;
          for (const [bid, block] of calleeFn.cfg.blocks) {
            if (bid === exitBid) continue;
            const term = block.terminator;
            if (!term) continue;
            if (term.op === OP.RETURN) {
              if (term.value == null) { ok = false; break; }
              hasReturn = true;
              let cur = term.value;
              const seenCopy = new Set();
              while (cur != null && !seenCopy.has(cur)) {
                seenCopy.add(cur);
                const d = defsByReg.get(cur);
                if (d && (defCounts.get(cur) || 0) === 1 && d.ins.op === OP.COPY && d.ins.src != null) {
                  cur = d.ins.src;
                  continue;
                }
                break;
              }
              const pIdx = calleeFn.params.indexOf(cur);
              if (pIdx >= 0 && pIdx !== calleeFn.restParamIndex && (defCounts.get(cur) || 0) === 0) {
                const k = 'p:' + pIdx;
                if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'param', index: pIdx }); }
                continue;
              }
              const cp = evalConstPrim(cur);
              if (cp.ok) {
                const k = 'c:' + typeof cp.value + ':' + String(cp.value);
                if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'const', value: cp.value }); }
                continue;
              }
              const d = defsByReg.get(cur);
              if (restReg && d && (defCounts.get(cur) || 0) === 1 &&
                  d.ins.op === OP.GET_INDEX && d.ins.object === restReg) {
                const kc = evalConstPrim(d.ins.key);
                if (kc.ok && typeof kc.value === 'number' && Number.isInteger(kc.value) && kc.value >= 0 &&
                    restCleanBefore(d.bid, d.idx)) {
                  const fullIdx = calleeFn.restParamIndex + kc.value;
                  const k = 'p:' + fullIdx;
                  if (!seenKeys.has(k)) { seenKeys.add(k); items.push({ kind: 'param', index: fullIdx }); }
                  continue;
                }
              }
              ok = false;
              break;
            } else if ((term.op === OP.JUMP && term.target === exitBid) ||
                       (term.op === OP.BRANCH && (term.trueTarget === exitBid || term.falseTarget === exitBid))) {
              ok = false;
              break;
            }
          }
          if (ok && hasReturn && items.length > 0 && items.some(it => it.kind === 'param')) {
            retSpec = items;
          }
        }
        calleeFn._returnSpec = retSpec;
      }
      let recRet = recTaint;
      if (retSpec && retSpec.length > 0) {
        const retParts = [];
        for (let ri = 0; ri < retSpec.length; ri++) {
          const it = retSpec[ri];
          if (it.kind === 'param') {
            const av = (effArgsForCall && it.index < effArgsForCall.length)
              ? effArgsForCall[it.index]
              : D.concrete(undefined, undefined, loc);
            if (av && av.kind !== D.V.BOTTOM) retParts.push(av);
          } else {
            retParts.push(D.concrete(it.value, it.value === null ? 'null' : typeof it.value, loc));
          }
        }
        if (retParts.length > 0) recRet = D.joinMany(retParts, ctx.typeDB);
      }
      // Soundly over-approximate mutations to freshly allocated empty Array/Object
      // output accumulators passed into a truncated recursive call (e.g.
      // recursive-descent parsers `blockTokens(src, [])` pushing into `outArr`,
      // or deep-clone/extend helpers `extend({}, src)`).
      const recEff = effectSummaryOf(ctx, calleeFn);
      if (recEff && recEff.mutatesHeap && argObjIds.size > 0) {
        for (const oid of argObjIds) {
          const c = D.overlayGet(state.heap, oid);
          if (!c || c.frozen) continue;
          if (c.kind === 'Array') {
            const lv = c.fields && c.fields.length;
            if (!(lv && lv.kind === D.V.CONCRETE && lv.value === 0)) continue;
            const prevAny = D.cellMeta(c, 'any');
            const nextAny = prevAny ? D.join(prevAny, recTaint, ctx.typeDB) : recTaint;
            let nc = D.cellWithMeta(c, 'any', nextAny);
            nc = D.cellWithMeta(nc, 'widened', D.concrete(true, 'boolean', loc));
            nc = D.cellWithMap(nc, 'fields', 'length', D.interval(0, Infinity, loc, undefined, true));
            state = D.withHeap(state, D.overlaySet(state.heap, oid, nc));
          } else if ((c.kind === 'Object' || c.kind === 'object') &&
                     c.fields && Object.keys(c.fields).length === 0 &&
                     !D.cellMeta(c, 'computedWrite')) {
            const nc = D.cellWithMeta(c, 'computedWrite', recTaint);
            state = D.withHeap(state, D.overlaySet(state.heap, oid, nc));
          }
        }
      }
      state = markMayThrow(state);
      return { state, value: recRet };
    }
    effectiveArgs = effArgsForCall;

    // --- C3 (D7): state-correlated function summary cache ---
    const cacheAllowed = !calleeFn.isGenerator &&
      (ctx.accept == null || ctx.accept.has(REASONS.SUMMARY_REUSED));
    if (!calleeFn._summaryCache) calleeFn._summaryCache = new Map();
    // Consult the module's transitive EffectSummary to determine whether this
    // call can possibly read from the caller's heap or closure slots: if no
    // param, capture, `this`, or liveSlot holds an ObjectRef/domCell and the
    // callee never transitively accesses global heap, its result is
    // heap-independent and can cache across arbitrary heap tags.
    const eff = effectSummaryOf(ctx, calleeFn);
    let slotFilterKeys = eff.usedSlotKeys;
    if (eff.accessesProps && slotFilterKeys !== null) {
      if (ctx._accessorSlotKeysWildcard) {
        slotFilterKeys = null;
      } else if (ctx._accessorSlotKeys && ctx._accessorSlotKeys.size > 0) {
        const combined = new Set(slotFilterKeys);
        for (const sk of ctx._accessorSlotKeys) combined.add(sk);
        slotFilterKeys = combined;
      }
    }
    const prevLiveSlots = ctx._liveSlots || null;
    const parentSlotReadLog = ctx._slotReadLog || null;
    const callerLiveBindings = (instr && instr.liveBindings) || null;
    const callerFn = (ctx && ctx.module && ctx._currentFnId)
      ? getFunctionById(ctx.module, ctx._currentFnId)
      : null;
    const callerFinalSlots = (callerFn && callerFn._finalSlotRegs) || null;
    let _capturedKeysCache;
    const getCallerCapturedKeys = () => {
      if (_capturedKeysCache === undefined) {
        _capturedKeysCache = callerFinalSlots ? getCapturedSlotKeySet(ctx) : null;
      }
      return _capturedKeysCache;
    };
    const matchSlotReadSnap = (slotSnap) => {
      if (!slotSnap || slotSnap.length === 0) return true;
      const ck = getCallerCapturedKeys();
      for (let si = 0; si < slotSnap.length; si += 2) {
        const curVal = lookupCallerLiveSlot(prevLiveSlots, state, callerLiveBindings, callerFinalSlots, ck, slotSnap[si]);
        const cachedVal = slotSnap[si + 1];
        if (curVal !== cachedVal && !(curVal && cachedVal && D.equals(curVal, cachedVal))) {
          return false;
        }
      }
      return true;
    };
    const valueHasHeapHandle = (root) => {
      if (!root) return false;
      if (root.kind === D.V.OBJECT || root.kind === D.V.CLOSURE ||
          root.domCell || root.entityId || root.boundCall || root._promiseBox) {
        return true;
      }
      if (!root.resolutionValue && !root.rejectionValue && root.kind !== D.V.DISJUNCT) {
        return false;
      }
      const stack = [root];
      const seen = new Set();
      while (stack.length > 0) {
        const v = stack.pop();
        if (!v || seen.has(v)) continue;
        seen.add(v);
        if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE ||
            v.domCell || v.entityId || v.boundCall || v._promiseBox) {
          return true;
        }
        if (v.resolutionValue) stack.push(v.resolutionValue);
        if (v.rejectionValue) stack.push(v.rejectionValue);
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = 0; i < v.variants.length; i++) {
            if (v.variants[i]) stack.push(v.variants[i]);
          }
        }
      }
      return false;
    };
    let heapIndependentInputs = !eff.readsGlobalHeap && !ctx._builtinProtoTouched &&
      (!eff.usesThis || !valueHasHeapHandle(thisValue));
    if (heapIndependentInputs && calleeFn.params) {
      for (let i = 0; i < calleeFn.params.length; i++) {
        if (valueHasHeapHandle(D.getReg(calleeInit, calleeFn.params[i]))) {
          heapIndependentInputs = false;
          break;
        }
      }
    }
    if (heapIndependentInputs && effectiveArgs) {
      for (let i = 0; i < effectiveArgs.length; i++) {
        if (valueHasHeapHandle(effectiveArgs[i])) {
          heapIndependentInputs = false;
          break;
        }
      }
    }
    if (heapIndependentInputs && closureCaptures) {
      for (let i = 0; i < closureCaptures.length; i++) {
        const c = closureCaptures[i];
        if (c && c.innerReg != null && valueHasHeapHandle(D.getReg(calleeInit, c.innerReg))) {
          heapIndependentInputs = false;
          break;
        }
      }
    }
    let elemAliasTag = '';
    if (callOpts && callOpts.arrElemAlias && !isRecursive && calleeFn.params) {
      const { arrVal, elemArgIdx, idxArgIdx, arrArgIdx } = callOpts.arrElemAlias;
      if (arrVal && arrVal.kind === D.V.OBJECT && arrVal.objId &&
          elemArgIdx < normalParamCount && idxArgIdx < normalParamCount &&
          elemArgIdx < calleeFn.params.length && idxArgIdx < calleeFn.params.length) {
        const elemReg = calleeFn.params[elemArgIdx];
        const idxReg = calleeFn.params[idxArgIdx];
        const elemVal = D.getReg(calleeInit, elemReg);
        const idxVal = D.getReg(calleeInit, idxReg);
        if (elemVal && elemVal.kind !== D.V.BOTTOM && idxVal && idxVal.kind !== D.V.BOTTOM) {
          const idxRef = { key: 'r:' + idxReg, reg: idxReg, cellId: null };
          const objRefs = [];
          if (arrArgIdx < normalParamCount && arrArgIdx < calleeFn.params.length) {
            const arrParamReg = calleeFn.params[arrArgIdx];
            objRefs.push({ key: 'r:' + arrParamReg, reg: arrParamReg, cellId: null });
          }
          if (closureCaptures && closureCaptures.length > 0 && calleeInit.heap) {
            for (let ci = 0; ci < closureCaptures.length; ci++) {
              const cap = closureCaptures[ci];
              if (!cap || cap.innerReg == null) continue;
              const capVal = D.getReg(calleeInit, cap.innerReg);
              if (!capVal || capVal.kind !== D.V.OBJECT || !capVal.objId) continue;
              if (capVal.objId === arrVal.objId) {
                objRefs.push({ key: 'r:' + cap.innerReg, reg: cap.innerReg, cellId: null });
              } else {
                const capCell = D.overlayGet(calleeInit.heap, capVal.objId);
                const innerV = capCell && capCell.kind === 'ClosureCell' && capCell.fields ? capCell.fields.v : null;
                if (innerV && innerV.kind === D.V.OBJECT && innerV.objId === arrVal.objId) {
                  objRefs.push({ key: 'c:' + capVal.objId, reg: null, cellId: capVal.objId });
                }
              }
            }
          }
          const seededKeys = [];
          for (let ri = 0; ri < objRefs.length; ri++) {
            const meta = D.dynIdxKeyAndMeta(ctx, calleeInit, arrVal, idxVal, objRefs[ri], idxRef, false, null);
            if (!meta || meta.partial) continue;
            const regs = meta.regs.indexOf(elemReg) === -1 ? meta.regs.concat([elemReg]) : meta.regs;
            calleeInit = D.setDynIdx(calleeInit, meta.dynKey, {
              val: elemVal,
              objIds: meta.objIds,
              coveredObjIds: meta.coveredObjIds,
              partial: false,
              regs,
              cells: meta.cells,
              aliasReg: elemReg,
            });
            seededKeys.push(meta.dynKey);
          }
          if (seededKeys.length > 0) {
            elemAliasTag = '|ea=' + arrVal.objId + ':' + seededKeys.join(',');
          }
        }
      }
    }
    const thisObjIdForDyn = (() => {
      if (!thisValue || thisValue.kind === D.V.BOTTOM) return null;
      if (thisValue.kind === D.V.OBJECT && thisValue.objId) return thisValue.objId;
      if (thisValue.kind === D.V.DISJUNCT && Array.isArray(thisValue.variants) && thisValue.variants.length > 0) {
        let first = null;
        for (let vi = 0; vi < thisValue.variants.length; vi++) {
          const vv = thisValue.variants[vi];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (vv.kind !== D.V.OBJECT || !vv.objId) return null;
          if (!first) first = vv.objId;
        }
        return first;
      }
      return null;
    })();
    const callerThisArgReg = (instr && instr.thisArg != null &&
      D.getReg(state, instr.thisArg) === thisValue) ? instr.thisArg : null;
    const callerThisDef = (callerThisArgReg != null && callerFn && callerFn._defs)
      ? callerFn._defs.get(callerThisArgReg) : null;
    const callerThisDynKey = (callerThisDef && callerThisDef.op === OP.GET_THIS && !callerThisDef.isNewTarget)
      ? 'this' : (callerThisArgReg != null ? String(callerThisArgReg) : null);
    const calleeThisDynKey = calleeFn.isArrow ? null : 'this';
    let callerToParamDyn = null;
    let paramToCallerDyn = null;
    if (instr && Array.isArray(instr.args) &&
        !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
        Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
      const nMap = Math.min(calleeFn.params.length, instr.args.length);
      for (let pi = 0; pi < nMap; pi++) {
        const pReg = calleeFn.params[pi];
        const aReg = instr.args[pi];
        if (pReg == null || aReg == null) continue;
        if (D.getReg(state, aReg) !== effectiveArgs[pi]) continue;
        if (!callerToParamDyn) {
          callerToParamDyn = new Map();
          paramToCallerDyn = new Map();
        }
        const aKey = 'r:' + aReg;
        const pKey = 'r:' + pReg;
        if (!callerToParamDyn.has(aKey)) callerToParamDyn.set(aKey, { part: pKey, trackReg: pReg });
        if (!paramToCallerDyn.has(pKey)) paramToCallerDyn.set(pKey, { part: aKey, trackReg: aReg });
      }
    }
    const rebindDynIdx = (srcDynIdx, fromThisKey, toThisKey, toTrackReg, validThisObjId, partMap) => {
      if (!srcDynIdx) return null;
      const fromPrefix = (fromThisKey != null && toThisKey != null && validThisObjId != null)
        ? ('rp:' + fromThisKey + ':') : null;
      const toPrefix = fromPrefix ? ('rp:' + toThisKey + ':') : null;
      const rebindPart = (part) => {
        if (part.startsWith('c:') || part.startsWith('p:')) return { part, trackReg: null };
        if (fromPrefix && part.startsWith(fromPrefix)) {
          return { part: toPrefix + part.slice(fromPrefix.length), trackReg: toTrackReg };
        }
        if (partMap && partMap.has(part)) return partMap.get(part);
        return null;
      };
      let out = null;
      for (const dk in srcDynIdx) {
        const sep = dk.indexOf('\0');
        if (sep === -1) continue;
        const ro = rebindPart(dk.slice(0, sep));
        if (!ro) continue;
        const rk = rebindPart(dk.slice(sep + 1));
        if (!rk) continue;
        const e = srcDynIdx[dk];
        if (!e || !e.val || e.val.kind === D.V.BOTTOM) continue;
        const regs = [];
        if (ro.trackReg != null) regs.push(ro.trackReg);
        if (rk.trackReg != null && regs.indexOf(rk.trackReg) === -1) regs.push(rk.trackReg);
        if (!out) out = [];
        out.push({
          key: ro.part + '\0' + rk.part,
          entry: {
            val: e.val,
            objIds: e.objIds,
            coveredObjIds: e.coveredObjIds,
            partial: !!e.partial,
            regs,
            cells: e.cells,
            aliasReg: null,
          },
        });
      }
      return out;
    };
    const entryReboundDynIdx = (!isRecursive && state.dynIdx)
      ? rebindDynIdx(state.dynIdx, callerThisDynKey, calleeThisDynKey, null, thisObjIdForDyn, callerToParamDyn)
      : null;
    if (entryReboundDynIdx && entryReboundDynIdx.length > 0) {
      for (let di = 0; di < entryReboundDynIdx.length; di++) {
        calleeInit = D.setDynIdx(calleeInit, entryReboundDynIdx[di].key, entryReboundDynIdx[di].entry);
      }
    }
    const dynIdxBypassCache = !!(entryReboundDynIdx && entryReboundDynIdx.length > 0);
    const pathKey = ctx.currentPath ? ctx.currentPath.expr : '';
    const heapTag = heapIdentityTag(calleeInit.heap);
    // Use assumption-ID-free fingerprints (`recFp`) for summary cache lookup so
    // semantically identical calls whose inputs accumulated extra audit
    // `assumptionIds` across loop iterations still hit the summary cache; any
    // extra caller assumptionIds are merged back onto the cached return/state
    // upon hit so assumption provenance stays intact.
    const cacheArgsFp = elemAliasTag ? (recFp + elemAliasTag) : recFp;
    const pureArgsFp = (heapIndependentInputs && !elemAliasTag && !eff.usesThis && thisValue)
      ? recFpParts.noThis
      : cacheArgsFp;
    // Structured snapshot of every non-heap side-channel mutation epoch on `ctx`.
    // `ctx._mutCount` is strictly the `refinedProps` liveness epoch; include it
    // in `epochKey` only when the call's inputs actually carry live `refinedProps`,
    // so unrelated opaque-property writes elsewhere in the program do not bust
    // every function summary cache. On cache hits whose cached walk bumped
    // `_mutCount`, bump `_mutCount` on replay so caller `refinedProps` stay sound.
    const valHasRefinedProps = (root) => {
      if (!root || !ctx._hasRefinements) return false;
      if (root.refinedProps) return true;
      if (root.kind !== D.V.DISJUNCT) return false;
      const st = [root];
      const seen = new Set();
      while (st.length > 0) {
        const v = st.pop();
        if (!v || seen.has(v)) continue;
        seen.add(v);
        if (v.refinedProps) return true;
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = 0; i < v.variants.length; i++) st.push(v.variants[i]);
        }
      }
      return false;
    };
    let inputsHaveRefinedProps = false;
    if (ctx._hasRefinements) {
      if (valHasRefinedProps(thisValue)) inputsHaveRefinedProps = true;
      if (!inputsHaveRefinedProps && effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) {
          if (valHasRefinedProps(effectiveArgs[ai])) { inputsHaveRefinedProps = true; break; }
        }
      }
      if (!inputsHaveRefinedProps && closureCaptures) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          if (valHasRefinedProps(closureCaptures[ci] && closureCaptures[ci].value)) {
            inputsHaveRefinedProps = true; break;
          }
        }
      }
    }
    const preEp = snapshotEpochs(ctx);
    const epochKey = epochCacheTag(preEp, inputsHaveRefinedProps);
    const parentBranchTestSyms = ctx._branchTestSyms || null;
    const projectPathKeyForSyms = (p, symSet) => {
      if (!p || !symSet || symSet.size === 0) return '';
      if (p.incompatible) return null;
      const pSorts = p.sorts;
      if (pSorts) {
        let intersects = false;
        for (const s of symSet) {
          if (Object.prototype.hasOwnProperty.call(pSorts, s)) { intersects = true; break; }
        }
        if (!intersects) return '';
      }
      const root = SMT.astOf(p);
      if (!root) return null;
      const conjs = [];
      const stk = [root];
      while (stk.length > 0) {
        const cur = stk.pop();
        if (!cur) continue;
        if (cur.op === 'and' && Array.isArray(cur.args)) {
          for (let i = cur.args.length - 1; i >= 0; i--) stk.push(cur.args[i]);
        } else {
          conjs.push(cur);
        }
      }
      const cSyms = new Array(conjs.length);
      for (let i = 0; i < conjs.length; i++) {
        const syms = [];
        const ws = [conjs[i]];
        while (ws.length > 0) {
          const n = ws.pop();
          if (!n) continue;
          if (n.sym !== undefined) syms.push(n.sym);
          else if (Array.isArray(n.args)) {
            for (let ai = 0; ai < n.args.length; ai++) ws.push(n.args[ai]);
          }
        }
        cSyms[i] = syms;
      }
      const active = new Set(symSet);
      const picked = new Uint8Array(conjs.length);
      let anyPicked = false;
      let changed = true;
      while (changed) {
        changed = false;
        for (let i = 0; i < conjs.length; i++) {
          if (picked[i]) continue;
          const syms = cSyms[i];
          let hit = false;
          for (let si = 0; si < syms.length; si++) {
            if (active.has(syms[si])) { hit = true; break; }
          }
          if (hit) {
            picked[i] = 1;
            anyPicked = true;
            changed = true;
            for (let si = 0; si < syms.length; si++) active.add(syms[si]);
          }
        }
      }
      if (!anyPicked) return '';
      const parts = [];
      for (let i = 0; i < conjs.length; i++) {
        if (picked[i]) parts.push(SMT.serializeSmtAst(conjs[i]));
      }
      parts.sort();
      return parts.join('\x02');
    };
    const pathProjOk = (entry) => {
      if (!entry || !entry.testedSyms || entry.testedSyms.size === 0) return true;
      const pk = projectPathKeyForSyms(callerPath, entry.testedSyms);
      return pk !== null && pk === entry.projPathKey;
    };
    const pureCacheKey = (heapIndependentInputs && !elemAliasTag)
      ? ('b=' + calleeFn.id + '|a=' + pureArgsFp + '|p=' + pathKey + epochKey)
      : null;
    const pureAnyPathKey = (heapIndependentInputs && !elemAliasTag)
      ? ('b=' + calleeFn.id + '|a=' + pureArgsFp + '|p=*' + epochKey)
      : null;
    const baseCacheKey = 'b=' + calleeFn.id + '|a=' + cacheArgsFp + '|h=' + heapTag + '|p=' + pathKey + epochKey;
    const siteCacheKey = baseCacheKey + '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
    const fpBaseKey = 'fp=' + calleeFn.id + '|a=' + cacheArgsFp + '|p=' + pathKey + epochKey;
    const fpSiteKey = fpBaseKey + '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
    const fpAnyPBaseKey = 'fp=' + calleeFn.id + '|a=' + cacheArgsFp + '|p=*' + epochKey;
    const fpAnyPSiteKey = fpAnyPBaseKey + '|cs=' + instr._id + (activeForInKey ? '|fk=' + activeForInKey : '');
    const parentReadLog = state.heap ? state.heap._readLog : undefined;
    const rawPreCallHeap = D.overlayWithoutReadLog(calleeInit.heap);

    // Structural canonicalization for freshly allocated plain Object/Array
    // arguments (`f({ a, b })` at different literal/call sites): alpha-rename
    // non-captured, non-global plain data `objId`s to `$A0, $A1, ...` + cell
    // fingerprint so read-only callees (e.g. error formatters / helpers) hit
    // the summary cache across distinct literal allocation sites while
    // preserving exact ECMA-262 §7.2.15 reference aliasing (`f(x, x)` vs `f(x, y)`).
    let structCanon = undefined;
    const getStructCanon = () => {
      if (structCanon !== undefined) return structCanon;
      structCanon = null;
      if (heapIndependentInputs || elemAliasTag || !rawPreCallHeap) return null;
      const capObjIds = new Set();
      if (closureCaptures && closureCaptures.length > 0) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cap = closureCaptures[ci];
          if (!cap || cap.innerReg == null) continue;
          const cv = D.getReg(calleeInit, cap.innerReg);
          if (!cv) continue;
          for (const vv of D.disjunctVariants(cv)) {
            if (vv && vv.kind === D.V.OBJECT && vv.objId) capObjIds.add(vv.objId);
          }
        }
      }
      const oidToCanon = new Map();
      const canonOids = [];
      const canonCells = [];
      const tryAddOid = (oid) => {
        if (typeof oid !== 'string' || oidToCanon.has(oid) || capObjIds.has(oid)) return;
        if (oid.startsWith('builtin:') || oid.startsWith('dom:') || oid.startsWith('env:')) return;
        const c = D.overlayGetRaw(rawPreCallHeap, oid);
        if (!c || (c.kind !== 'Object' && c.kind !== 'object' && c.kind !== 'Array')) return;
        if (c.getters || c.setters || D.cellMeta(c, 'hasAccessor')) return;
        oidToCanon.set(oid, '$A' + canonOids.length);
        canonOids.push(oid);
        canonCells.push(c);
      };
      const scanArg = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return;
        if (v.kind === D.V.OBJECT && v.objId) tryAddOid(v.objId);
      };
      if (eff.usesThis && thisValue) scanArg(thisValue);
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) scanArg(effectiveArgs[ai]);
      }
      if (canonOids.length === 0) return null;
      let stArgsFp = eff.usesThis ? cacheArgsFp : recFpParts.noThis;
      for (let i = 0; i < canonOids.length; i++) {
        const oid = canonOids[i];
        const tag = '$A' + i + '@' + D.cellCacheFingerprint(canonCells[i]);
        stArgsFp = stArgsFp.split(oid).join(tag);
      }
      structCanon = {
        oidToCanon,
        canonOids,
        canonCells,
        structKey: 'st=' + calleeFn.id + '|a=' + stArgsFp + '|p=' + pathKey + epochKey,
        structAnyPKey: 'st=' + calleeFn.id + '|a=' + stArgsFp + '|p=*' + epochKey,
      };
      return structCanon;
    };

    let calleeResult = null;
    let cacheHit = false;
    let isFpHit = false;
    let isStructHit = false;
    if (cacheAllowed && !dynIdxBypassCache) {
      const mutCountOk = (e) => e.requiredMutCount == null || e.requiredMutCount === preEp.mutCount;
      if (pureCacheKey) {
        const hit = calleeFn._summaryCache.get(pureCacheKey);
        if (hit && mutCountOk(hit) && matchSlotReadSnap(hit.slotReadSnap)) {
          calleeResult = hit;
          cacheHit = true;
        } else if (pureAnyPathKey) {
          const apVal = calleeFn._summaryCache.get(pureAnyPathKey);
          if (Array.isArray(apVal)) {
            for (let bi = apVal.length - 1; bi >= 0; bi--) {
              const e = apVal[bi];
              if (mutCountOk(e) && pathProjOk(e) && matchSlotReadSnap(e.slotReadSnap)) {
                calleeResult = e;
                cacheHit = true;
                break;
              }
            }
          } else if (apVal && mutCountOk(apVal) && pathProjOk(apVal) && matchSlotReadSnap(apVal.slotReadSnap)) {
            calleeResult = apVal;
            cacheHit = true;
          }
        }
      }
      if (!cacheHit) {
        const bHit = calleeFn._summaryCache.get(baseCacheKey);
        if (bHit && mutCountOk(bHit) && matchSlotReadSnap(bHit.slotReadSnap)) {
          calleeResult = bHit;
          cacheHit = true;
        } else {
          const sHit = calleeFn._summaryCache.get(siteCacheKey);
          if (sHit && mutCountOk(sHit) && matchSlotReadSnap(sHit.slotReadSnap)) {
            calleeResult = sHit;
            cacheHit = true;
          }
        }
      }
      if (!cacheHit) {
        // Read-footprint summary lookup: match across unrelated heap and
        // live-slot mutations whenever every heap cell and enclosing live slot
        // actually read (or written) by the cached walk matches in the current
        // pre-call state.
        let heapLookupCache = null;
        const readCellCached = (k) => {
          if (heapLookupCache) {
            const hit = heapLookupCache.get(k);
            if (hit !== undefined) return hit === null ? undefined : hit;
            const c = D.overlayGetRaw(rawPreCallHeap, k);
            heapLookupCache.set(k, c === undefined ? null : c);
            return c;
          }
          return D.overlayGetRaw(rawPreCallHeap, k);
        };
        const matchEntrySnap = (entry, startIdx, checkProj) => {
          if (!mutCountOk(entry)) return false;
          if (checkProj && !pathProjOk(entry)) return false;
          const snap = entry.readSnap;
          const hotIdx = entry._hotIdx || 0;
          if (hotIdx >= startIdx && hotIdx < snap.length) {
            const hc = readCellCached(snap[hotIdx]);
            const hCached = snap[hotIdx + 1];
            if (hc !== hCached && !D.cellsEquivalentForCache(hc, hCached)) {
              return false;
            }
          }
          for (let si = startIdx; si < snap.length; si += 2) {
            if (si === hotIdx && hotIdx >= startIdx) continue;
            const curCell = readCellCached(snap[si]);
            const cachedCell = snap[si + 1];
            if (curCell !== cachedCell && !D.cellsEquivalentForCache(curCell, cachedCell)) {
              entry._hotIdx = si;
              return false;
            }
          }
          return matchSlotReadSnap(entry.slotReadSnap);
        };
        const matchFpBucket = (bKey, checkProj) => {
          const bucket = calleeFn._summaryCache.get(bKey);
          if (!bucket) return null;
          if (!heapLookupCache) heapLookupCache = new Map();
          if (bucket.byFirst) {
            for (const [firstId, fpMap] of bucket.byFirst) {
              const curCell = readCellCached(firstId);
              const list = fpMap.get(D.cellCacheFingerprint(curCell));
              if (!list) continue;
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (matchEntrySnap(list[bi], 0, checkProj)) return list[bi];
              }
            }
          }
          if (bucket.empty) {
            for (let bi = bucket.empty.length - 1; bi >= 0; bi--) {
              const e = bucket.empty[bi];
              if (mutCountOk(e) && (!checkProj || pathProjOk(e)) && matchSlotReadSnap(e.slotReadSnap)) return e;
            }
          }
          return null;
        };
        const fpHit = matchFpBucket(fpBaseKey, false) || matchFpBucket(fpSiteKey, false) ||
          matchFpBucket(fpAnyPBaseKey, true) || matchFpBucket(fpAnyPSiteKey, true);
        if (fpHit) {
          calleeResult = fpHit;
          cacheHit = true;
          isFpHit = true;
        }
        if (!cacheHit && calleeFn._hasStructCache) {
          const sc = getStructCanon();
          if (sc) {
            const matchStructList = (list, checkProj) => {
              if (!list) return null;
              if (!heapLookupCache) heapLookupCache = new Map();
              for (let bi = list.length - 1; bi >= 0; bi--) {
                const e = list[bi];
                if (!mutCountOk(e)) continue;
                if (checkProj && !pathProjOk(e)) continue;
                if (!e.canonCells || e.canonCells.length !== sc.canonCells.length) continue;
                let cellsOk = true;
                for (let ci = 0; ci < sc.canonCells.length; ci++) {
                  const ca = sc.canonCells[ci];
                  const cb = e.canonCells[ci];
                  if (ca !== cb && !D.cellsEquivalentForCache(ca, cb)) { cellsOk = false; break; }
                }
                if (!cellsOk) continue;
                const os = e.otherReadSnap;
                let otherOk = true;
                for (let si = 0; si < os.length; si += 2) {
                  const curC = readCellCached(os[si]);
                  const cabC = os[si + 1];
                  if (curC !== cabC && !D.cellsEquivalentForCache(curC, cabC)) { otherOk = false; break; }
                }
                if (!otherOk) continue;
                if (matchSlotReadSnap(e.slotReadSnap)) return e;
              }
              return null;
            };
            const stHit = matchStructList(calleeFn._summaryCache.get(sc.structKey), false) ||
              matchStructList(calleeFn._summaryCache.get(sc.structAnyPKey), true);
            if (stHit) {
              calleeResult = stHit;
              cacheHit = true;
              isFpHit = true;
              isStructHit = true;
            }
          }
        }
      }
    }
    if (cacheHit && ctx && ctx.profiler) {
      profilerRecordSummaryHit(ctx.profiler, calleeFn);
    }
    if (cacheHit) {
      if (calleeResult && calleeResult.mutatedRefinements && ctx._hasRefinements) {
        ctx._mutCount = (ctx._mutCount || 0) + 1;
      }
      if (parentBranchTestSyms && calleeResult && calleeResult.testedSyms) {
        for (const sn of calleeResult.testedSyms) parentBranchTestSyms.add(sn);
      }
      if (parentReadLog !== undefined) {
        if (isStructHit && structCanon) {
          for (let ci = 0; ci < structCanon.canonOids.length; ci++) {
            parentReadLog.add(structCanon.canonOids[ci]);
          }
          const os = calleeResult.otherReadSnap;
          if (os) {
            for (let si = 0; si < os.length; si += 2) parentReadLog.add(os[si]);
          }
        } else if (calleeResult.readSnap) {
          for (let si = 0; si < calleeResult.readSnap.length; si += 2) {
            parentReadLog.add(calleeResult.readSnap[si]);
          }
        } else if (!calleeResult.isPureHit) {
          parentReadLog._fullScan = true;
        }
      }
      if (parentSlotReadLog && calleeResult.slotReadSnap && calleeResult.slotReadSnap.length > 0) {
        const ck = getCallerCapturedKeys();
        const ss = calleeResult.slotReadSnap;
        for (let si = 0; si < ss.length; si += 2) {
          if (!callerShadowsLiveSlot(state, callerLiveBindings, callerFinalSlots, ck, ss[si])) {
            parentSlotReadLog.add(ss[si]);
          }
        }
      }
      ctx.assumptions.raise(
        REASONS.SUMMARY_REUSED,
        'call to `' + (calleeFn.name || calleeFn.id) + '` replayed from summary cache instead of walking fresh',
        loc
      );
    }

    if ((!calleeFn.params || calleeFn.params.length === 0) &&
        (!effectiveArgs || effectiveArgs.length === 0)) {
      if (!ctx._syncInvokedZeroArgFns) ctx._syncInvokedZeroArgFns = new Set();
      ctx._syncInvokedZeroArgFns.add(calleeFn.id);
    }
    // Functions the analysed code itself calls (see entry points: a
    // function published on the global object is an entry point only
    // while nothing analysed calls it).
    if (!ctx._invokedFns) ctx._invokedFns = new Set();
    ctx._invokedFns.add(calleeFn.id);
    calleeInit = D.pushCallStack(calleeInit, recursionFrame);

    const calleeEnvCellId = currentEnvCellId(calleeInit, calleeFn.id);
    const nextEnvCells = Object.assign(Object.create(null), ctx._envCells || null);
    if (closureCaptures && closureCaptures.length > 0) {
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const cap = closureCaptures[ci];
        if (!cap || !cap.slotKey) continue;
        const colonIdx = cap.slotKey.indexOf(':');
        if (colonIdx <= 0) continue;
        const fnKey = cap.slotKey.slice(0, colonIdx);
        if (cap.envCellId) {
          nextEnvCells[fnKey] = cap.envCellId;
        } else if (cap.envCellIds && cap.envCellIds.size > 0) {
          // Prefer a deterministic representative when a joined closure spans multiple env cells.
          let firstId = null;
          for (const eid of cap.envCellIds) {
            if (firstId === null || eid < firstId) firstId = eid;
          }
          if (firstId) nextEnvCells[fnKey] = firstId;
        }
      }
    }
    nextEnvCells[calleeFn.id] = calleeEnvCellId;
    const genYieldBag = calleeFn.isGenerator ? { items: [], exact: true } : null;
    let hasDiscriminatedExitSplits = !!(cacheHit && calleeResult &&
      Array.isArray(calleeResult.splitSummaries) && calleeResult.splitSummaries.length >= 2);
    let callerWantsExitSplits = hasDiscriminatedExitSplits;
    let splitDiscPropPairs = null;
    let splitChangedParamIndices = null;
    if (!cacheHit) {
      const mergedLiveSlots = buildMergedLiveSlots(ctx, state, instr, slotFilterKeys);
      const calleeSlotReadLog = (cacheAllowed || parentSlotReadLog) ? new Set() : null;
      // An arrow function has no `this` of its own: one that reads
      // `this` directly (rather than through its host's lexical
      // register) sits at the top level, where `this` is the global.
      const calleeReadLog = (cacheAllowed || parentReadLog !== undefined) ? new Set() : null;
      if (calleeReadLog) {
        calleeInit = D.withHeap(calleeInit, D.overlayWithReadLog(rawPreCallHeap, calleeReadLog));
      }
      const framePatch = {
        _activeForInKey: null,
        _currentThisValue: calleeFn.isArrow ? null : (thisValue || null),
        _currentNewTarget: callNewTarget,
        _liveSlots: mergedLiveSlots,
        _slotReadLog: calleeSlotReadLog,
        _branchTestSyms: new Set(),
        _envCells: nextEnvCells,
        _currentEffectiveArgs: effectiveArgs,
        _frameArgsIds: null,
        _currentRestEntry: restEntryObjId ? { objId: restEntryObjId, cell: restEntryCell } : null,
      };
      const calleeBranchSyms = framePatch._branchTestSyms;
      if (calleeFn.isGenerator) framePatch._currentGeneratorYields = genYieldBag;
      const savedCallFrame = pushFrameEnv(ctx, framePatch);
      const flowsBefore = ctx._flowEmitCount || 0;
      const cbsBefore = ctx._registeredCallbacks ? ctx._registeredCallbacks.length : 0;
      const pathObsBefore = ctx._pathObsSeq || 0;
      const pathPrunedBefore = ctx._pathPrunedSeq || 0;
      const sinkObsBefore = ctx._sinkObsSeq || 0;
      try {
        const analyse = getAnalyseFunction(ctx);
        calleeResult = await analyse(ctx.module, calleeFn, calleeInit, ctx);
      } finally {
        popFrameEnv(ctx, savedCallFrame);
      }
      if (parentBranchTestSyms && calleeBranchSyms.size > 0) {
        for (const sn of calleeBranchSyms) parentBranchTestSyms.add(sn);
      }
      if (calleeReadLog && parentReadLog !== undefined) {
        if (calleeReadLog._fullScan) {
          parentReadLog._fullScan = true;
        } else {
          for (const rk of calleeReadLog) parentReadLog.add(rk);
        }
      }
      if (calleeSlotReadLog && parentSlotReadLog && calleeSlotReadLog.size > 0) {
        const ck = getCallerCapturedKeys();
        for (const sk of calleeSlotReadLog) {
          if (!callerShadowsLiveSlot(state, callerLiveBindings, callerFinalSlots, ck, sk)) {
            parentSlotReadLog.add(sk);
          }
        }
      }
      const flowsAfter = ctx._flowEmitCount || 0;
      const cbsAfter = ctx._registeredCallbacks ? ctx._registeredCallbacks.length : 0;
      const rawExitHeap = (calleeResult && calleeResult.exitState)
        ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
        : null;
      const rawThrownHeap = (calleeResult && calleeResult.thrownHeap)
        ? D.overlayWithoutReadLog(calleeResult.thrownHeap)
        : null;
      let freshEnvSnapshot = null;
      if (calleeResult && calleeResult.exitState && calleeFn._finalSlotRegs) {
        const capturedKeys = getCapturedSlotKeySet(ctx);
        for (const sk in calleeFn._finalSlotRegs) {
          if (capturedKeys && !capturedKeys.has(sk)) continue;
          const v = D.getReg(calleeResult.exitState, calleeFn._finalSlotRegs[sk]);
          if (v && v.kind !== D.V.BOTTOM) {
            if (!freshEnvSnapshot) freshEnvSnapshot = Object.create(null);
            freshEnvSnapshot[sk] = v;
          }
        }
      }
      const isCallerArgLiveAfterCall = (pi) => {
        if (!callerFn || !instr || !Array.isArray(instr.args) ||
            (instr.spreadIndices && instr.spreadIndices.length > 0)) {
          return true;
        }
        if (pi >= instr.args.length) {
          return !!(effectiveArgs && pi < effectiveArgs.length);
        }
        const argReg = instr.args[pi];
        if (argReg == null) return false;
        if (effectiveArgs && pi < effectiveArgs.length &&
            D.getReg(state, argReg) !== effectiveArgs[pi]) {
          return true;
        }
        if (callerFn.params && callerFn.params.indexOf(argReg) !== -1) return true;
        const isRegLiveInSuccs = (r) => {
          if (r == null) return false;
          if (callerFn.params && callerFn.params.indexOf(r) !== -1) return true;
          const rDef = callerFn._defs && callerFn._defs.get(r);
          if (rDef && rDef.op === OP.LOAD_CELL) return true;
          const blkId0 = ctx.currentBlockId;
          const blk0 = (blkId0 != null && callerFn.cfg && callerFn.cfg.blocks)
            ? callerFn.cfg.blocks.get(blkId0) : null;
          if (blk0 && callerFn._liveAfterPhis) {
            const succs0 = blk0.succs || [];
            for (let si0 = 0; si0 < succs0.length; si0++) {
              const sLive0 = callerFn._liveAfterPhis.get(succs0[si0]);
              if (sLive0 && sLive0.has(r)) return true;
            }
          }
          return false;
        };
        if (callerFn._defs) {
          const ad = callerFn._defs.get(argReg);
          if (ad && ad.op === OP.LOAD_CELL) return true;
          if (ad && ad.op === OP.GET_PROP && ad.object != null && isRegLiveInSuccs(ad.object)) {
            return true;
          }
          if (ad && ad.op === OP.GET_INDEX && ad.object != null && ad.key != null &&
              isRegLiveInSuccs(ad.object)) {
            const kv0 = D.getReg(state, ad.key);
            if ((kv0 && kv0.kind === D.V.CONCRETE) || isRegLiveInSuccs(ad.key)) return true;
          }
        }
        const blkId = ctx.currentBlockId;
        const blk = (blkId != null && callerFn.cfg && callerFn.cfg.blocks)
          ? callerFn.cfg.blocks.get(blkId) : null;
        if (!blk) return true;
        if (callerFn._branchPhiRefRegs) {
          const refSet = callerFn._branchPhiRefRegs.get(blkId);
          if (refSet && refSet.has(argReg)) return true;
        }
        const ins = blk.instructions;
        let seenSelf = false;
        for (let ii = 0; ii < ins.length; ii++) {
          const ci = ins[ii];
          if (!seenSelf) {
            if (ci === instr) seenSelf = true;
            continue;
          }
          if (!ci) continue;
          if (ci.operand === argReg || ci.left === argReg || ci.right === argReg ||
              ci.object === argReg || ci.key === argReg || ci.value === argReg ||
              ci.src === argReg || ci.source === argReg || ci.callee === argReg ||
              ci.thisArg === argReg || ci.ctor === argReg || ci.restSource === argReg ||
              ci.catchFallbackReg === argReg || ci.savedThrowReg === argReg || ci.savedDefReg === argReg) {
            return true;
          }
          if (ci.args && ci.args.indexOf(argReg) !== -1) return true;
          if (ci.elements && ci.elements.indexOf(argReg) !== -1) return true;
          if (ci.properties) {
            for (const pk in ci.properties) if (ci.properties[pk] === argReg) return true;
          }
          if (ci.liveBindings) {
            for (const lk in ci.liveBindings) if (ci.liveBindings[lk] === argReg) return true;
          }
          if (ci.captures) {
            for (let ki = 0; ki < ci.captures.length; ki++) {
              const cap = ci.captures[ki];
              if (cap && (cap.outerReg === argReg || cap.finalOuterReg === argReg)) return true;
            }
          }
          if (ci.fields) {
            for (let ki = 0; ki < ci.fields.length; ki++) {
              const pair = ci.fields[ki];
              if (Array.isArray(pair) && pair[1] === argReg) return true;
            }
          }
          if (ci.entries) {
            for (let ki = 0; ki < ci.entries.length; ki++) {
              const e = ci.entries[ki];
              if (e && (e.valReg === argReg || e.keyReg === argReg || e.reg === argReg)) return true;
            }
          }
          if (ci.computed) {
            for (let ki = 0; ki < ci.computed.length; ki++) {
              const p = ci.computed[ki];
              if (p && (p.keyReg === argReg || p.valReg === argReg)) return true;
            }
          }
          if (ci.spreads) {
            for (let ki = 0; ki < ci.spreads.length; ki++) {
              const sp = ci.spreads[ki];
              if (sp === argReg || (sp && sp.reg === argReg)) return true;
            }
          }
        }
        if (!seenSelf) return true;
        const term = blk.terminator;
        if (term && (term.cond === argReg || term.value === argReg || term.discriminant === argReg)) return true;
        const liveMap = callerFn._liveAfterPhis;
        if (!liveMap) return true;
        const succs = blk.succs || [];
        for (let si = 0; si < succs.length; si++) {
          const sid = succs[si];
          const sLive = liveMap.get(sid);
          if (sLive && sLive.has(argReg)) return true;
          const sBlk = callerFn.cfg.blocks.get(sid);
          if (sBlk) {
            for (let pi2 = 0; pi2 < sBlk.instructions.length; pi2++) {
              const phi = sBlk.instructions[pi2];
              if (phi.op !== OP.PHI) break;
              if (phi.incoming) {
                for (let ki = 0; ki < phi.incoming.length; ki++) {
                  const inc = phi.incoming[ki];
                  if (inc && inc.pred === blkId && inc.value === argReg) return true;
                }
              }
            }
          }
        }
        return false;
      };
      callerWantsExitSplits = false;
      hasDiscriminatedExitSplits = (() => {
        if (calleeFn.isAsync || calleeFn.isGenerator || isRecursive) return false;
        if (ctx._callbackFixpointWidening &&
            !(isEmptyOverlayOver(rawExitHeap, rawPreCallHeap) &&
              (!rawThrownHeap || isEmptyOverlayOver(rawThrownHeap, rawPreCallHeap)))) {
          return false;
        }
        if (!calleeResult || calleeResult.alwaysThrows) return false;
        const evs = calleeResult.exitVariants;
        const ervs = calleeResult.exitVariantReturns;
        if (!evs || evs.length < 2 || !ervs || ervs.length !== evs.length) return false;
        const callerP = state.path || null;
        let hasDistinctPath = false;
        const path0 = evs[0] && evs[0].path ? evs[0].path : null;
        for (let vi = 1; vi < evs.length; vi++) {
          const pv = evs[vi] && evs[vi].path ? evs[vi].path : null;
          if (pv !== path0 && (pv !== callerP || path0 !== callerP)) {
            hasDistinctPath = true;
            break;
          }
        }
        const candObjIds = new Set();
        const collectObjIds = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return;
          for (const vv of D.disjunctVariants(v)) {
            if (vv && vv.kind === D.V.OBJECT && vv.objId) candObjIds.add(vv.objId);
          }
        };
        for (let vi = 0; vi < ervs.length; vi++) collectObjIds(ervs[vi]);
        if (effectiveArgs) {
          for (let ai = 0; ai < effectiveArgs.length; ai++) collectObjIds(effectiveArgs[ai]);
        }
        const sanSig = (v) => {
          if (!v) return '';
          const lbl = v.labels && v.labels.size > 0 ? 'T:' : 'C:';
          if (!v.sanitizedFor || v.sanitizedFor.size === 0) return lbl;
          return lbl + Array.from(v.sanitizedFor).sort().join(',');
        };
        let hasSanOrTaintSplit = false;
        let hasCallerSanOrTaintSplit = false;
        const rvSig0 = sanSig(ervs[0]);
        for (let vi = 1; vi < ervs.length; vi++) {
          if (sanSig(ervs[vi]) !== rvSig0) {
            hasSanOrTaintSplit = true;
            hasCallerSanOrTaintSplit = true;
            break;
          }
        }
        let hasLiveParamSplit = false;
        if (calleeFn.params && calleeFn.params.length > 0) {
          for (let pi = 0; pi < calleeFn.params.length; pi++) {
            if (pi === calleeFn.restParamIndex) continue;
            const pr = calleeFn.params[pi];
            const pv0 = evs[0] && D.getReg(evs[0], pr);
            const pSig0 = sanSig(pv0);
            const origArg = effectiveArgs && effectiveArgs[pi];
            const isNarrowableArg = !!(origArg && (origArg.kind === D.V.DISJUNCT ||
              origArg.kind === D.V.TOP || (origArg.kind === D.V.OPAQUE && !origArg.typeName)));
            const fp0 = pv0 ? paramSplitFp(pv0) : null;
            let paramDiffered = false;
            let paramSanOrNarrow = false;
            for (let vi = 1; vi < evs.length; vi++) {
              const pvi = evs[vi] && D.getReg(evs[vi], pr);
              if (sanSig(pvi) !== pSig0) {
                hasSanOrTaintSplit = true;
                paramSanOrNarrow = true;
                paramDiffered = true;
                break;
              }
              if (pvi && (pv0 !== origArg || pvi !== origArg) &&
                  paramSplitFp(pvi) !== fp0) {
                const typedOpaqueRefined = !!(origArg && origArg.kind === D.V.OPAQUE && origArg.typeName &&
                  ((pv0 && pv0.refinedProps) !== (pvi && pvi.refinedProps) ||
                   (pv0 && pv0.typeName) !== (pvi && pvi.typeName)));
                if (isNarrowableArg || typedOpaqueRefined) { hasSanOrTaintSplit = true; paramSanOrNarrow = true; }
                paramDiffered = true;
              }
            }
            if (paramDiffered) {
              if (isCallerArgLiveAfterCall(pi)) {
                hasLiveParamSplit = true;
                if (paramSanOrNarrow) hasCallerSanOrTaintSplit = true;
                if (!splitChangedParamIndices) splitChangedParamIndices = [];
                splitChangedParamIndices.push(pi);
              }
            }
          }
        }
        const valueTypeTag = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return null;
          if (v.kind === D.V.CONCRETE) return v.value === null ? 'null' : typeof v.value;
          if (v.kind === D.V.OBJECT) return 'object';
          if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) return 'function';
          if (v.kind === D.V.INTERVAL) return 'number';
          if (v.kind === D.V.ONE_OF && v.typeName) return v.typeName;
          if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
            let uniform = null;
            for (let i = 0; i < v.variants.length; i++) {
              const t = valueTypeTag(v.variants[i]);
              if (t === null) return null;
              if (uniform === null) uniform = t;
              else if (uniform !== t) return null;
            }
            return uniform;
          }
          return null;
        };
        let hasDiscriminator = false;
        const finiteValsOf = (v) => {
          if (!v) return null;
          if (v.kind === D.V.CONCRETE) return [v.value];
          if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) return v.values;
          return null;
        };
        const setsDisjoint = (a, b) => {
          for (let i = 0; i < a.length; i++) {
            for (let j = 0; j < b.length; j++) {
              if (Object.is(a[i], b[j])) return false;
            }
          }
          return true;
        };
        const tr0 = D.truthiness(ervs[0]);
        const tag0 = valueTypeTag(ervs[0]);
        const fvs = ervs.map(finiteValsOf);
        const labelsLeqSimple = (a, b) => {
          if (!a || !a.labels || a.labels.size === 0) return true;
          if (!b || !b.labels || b.labels.size === 0) return false;
          for (const l of a.labels) if (!b.labels.has(l)) return false;
          return true;
        };
        const sanLeqSimple = (a, b) => {
          if (!a || !a.sanitizedFor || a.sanitizedFor.size === 0) return true;
          if (!b || !b.sanitizedFor || b.sanitizedFor.size === 0) return false;
          for (const f of a.sanitizedFor) if (!b.sanitizedFor.has(f)) return false;
          return true;
        };
        for (let vi = 1; vi < ervs.length; vi++) {
          const tri = D.truthiness(ervs[vi]);
          if ((tr0 !== null || tri !== null) && tr0 !== tri) {
            if (tr0 !== null && tri !== null) {
              hasDiscriminator = true;
              break;
            }
            // One side has definite truthiness and the other is unknown (`null`).
            // Pruning the definite side on its opposite branch improves precision
            // when exits have distinct paths, narrow a live caller parameter (e.g.
            // `safeGet(o, k) => k === '__proto__' ? undefined : o[k]`), or when the
            // definite side carries extra taint / fewer sanitizer facts.
            const defV = tr0 !== null ? ervs[0] : ervs[vi];
            const nullV = tr0 !== null ? ervs[vi] : ervs[0];
            if (hasDistinctPath || hasLiveParamSplit || !labelsLeqSimple(defV, nullV) || !sanLeqSimple(nullV, defV)) {
              hasDiscriminator = true;
              break;
            }
          }
          const tagi = valueTypeTag(ervs[vi]);
          if (tag0 !== null && tagi !== null && tag0 !== tagi) {
            hasDiscriminator = true;
            break;
          }
        }
        if (!hasDiscriminator && fvs.every(Boolean)) {
          for (let i = 0; i < fvs.length && !hasDiscriminator; i++) {
            for (let j = i + 1; j < fvs.length; j++) {
              if (setsDisjoint(fvs[i], fvs[j])) {
                hasDiscriminator = true;
                break;
              }
            }
          }
        }
        // Distinct returned Array lengths (e.g. `return bad ? [] : arr`) directly
        // discriminate exits for callers testing `res.length === 0` or iterating
        // `for (let i = 0; i < res.length; i++)`.
        if (!hasDiscriminator) {
          let sawZeroLen = false;
          let sawNonZeroLen = false;
          for (let vi = 0; vi < ervs.length; vi++) {
            const rv = ervs[vi];
            if (rv && rv.kind === D.V.OBJECT && rv.objId && evs[vi] && evs[vi].heap) {
              const rc = D.overlayGet(evs[vi].heap, rv.objId);
              if (rc && rc.kind === 'Array' && rc.fields && rc.fields.length) {
                const lv = rc.fields.length;
                if (lv.kind === D.V.CONCRETE && lv.value === 0) sawZeroLen = true;
                else sawNonZeroLen = true;
              }
            }
          }
          if (sawZeroLen && sawNonZeroLen) hasDiscriminator = true;
        }
        const hasDirectReturnDiscriminator = hasDiscriminator;
        const calleeCanThrow = !!(calleeResult.mayThrow || calleeResult.thrownValue);
        if (calleeCanThrow && !hasDirectReturnDiscriminator) return false;
        const argObjIdSet = new Set();
        if (effectiveArgs) {
          for (let ai = 0; ai < effectiveArgs.length; ai++) {
            const av = effectiveArgs[ai];
            if (!av || av.kind === D.V.BOTTOM) continue;
            for (const vv of D.disjunctVariants(av)) {
              if (vv && vv.kind === D.V.OBJECT && vv.objId) argObjIdSet.add(vv.objId);
            }
          }
        }
        let hasArgObjSplit = false;
        if (!hasSanOrTaintSplit || !hasDiscriminator || evs.length > 2) {
          for (const oid of candObjIds) {
            const cells = new Array(evs.length);
            const allKeys = new Set();
            let anyObj = false;
            let anyArr = false;
            for (let vi = 0; vi < evs.length; vi++) {
              const c = evs[vi] && evs[vi].heap ? D.overlayGet(evs[vi].heap, oid) : null;
              cells[vi] = c;
              if (c && c.fields && (c.kind === 'Object' || c.kind === 'object')) {
                anyObj = true;
                for (const k in c.fields) allKeys.add(k);
              } else if (c && c.kind === 'Array') {
                anyArr = true;
                if (c.fields) {
                  for (const k in c.fields) allKeys.add(k);
                }
              }
            }
            if (anyArr && !hasSanOrTaintSplit) {
              for (const mk of ['any', 'computedWrite']) {
                let firstMetaSan = null;
                for (let vi = 0; vi < evs.length; vi++) {
                  const c = cells[vi];
                  const mv = c && c.meta ? c.meta[mk] : undefined;
                  const ms = sanSig(mv);
                  if (firstMetaSan === null) firstMetaSan = ms;
                  else if (firstMetaSan !== ms) {
                    hasSanOrTaintSplit = true;
                    hasCallerSanOrTaintSplit = true;
                    if (argObjIdSet.has(oid)) hasArgObjSplit = true;
                    break;
                  }
                }
                if (hasSanOrTaintSplit) break;
              }
            }
            if (!anyObj && !anyArr) continue;
            for (const k of allKeys) {
              let sawDefPresent = false;
              let sawAbsent = false;
              let sawTrue = false;
              let sawFalse = false;
              let firstConc;
              let hasConc = false;
              let diffConc = false;
              let firstSan = null;
              let propSanDiff = false;
              for (let vi = 0; vi < evs.length; vi++) {
                const c = cells[vi];
                const hasK = !!(c && c.fields && Object.prototype.hasOwnProperty.call(c.fields, k));
                const isMa = !!(c && c.maybeAbsentFields && c.maybeAbsentFields.has(k));
                if (hasK && !isMa) {
                  sawDefPresent = true;
                  const fv = c.fields[k];
                  const t = D.truthiness(fv);
                  if (t === true) sawTrue = true;
                  else if (t === false) sawFalse = true;
                  if (fv && fv.kind === D.V.CONCRETE) {
                    if (!hasConc) { hasConc = true; firstConc = fv.value; }
                    else if (!Object.is(firstConc, fv.value)) diffConc = true;
                  }
                  const ss = sanSig(fv);
                  if (firstSan === null) firstSan = ss;
                  else if (firstSan !== ss) { hasSanOrTaintSplit = true; hasCallerSanOrTaintSplit = true; propSanDiff = true; }
                } else if (!hasK) {
                  sawAbsent = true;
                }
              }
              if ((sawDefPresent && sawAbsent) || (sawTrue && sawFalse) || diffConc || propSanDiff) {
                if ((sawDefPresent && sawAbsent) || (sawTrue && sawFalse) || diffConc) {
                  hasDiscriminator = true;
                }
                if (argObjIdSet.has(oid)) hasArgObjSplit = true;
                if (!anyArr || k === 'length') {
                  if (!splitDiscPropPairs) splitDiscPropPairs = [];
                  splitDiscPropPairs.push({ oid, k });
                }
              }
            }
          }
        }
        let hasDynSplit = false;
        if (!hasSanOrTaintSplit && hasDiscriminator) {
          const dynSig = (st) => {
            const rb = st && st.dynIdx
              ? rebindDynIdx(st.dynIdx, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn)
              : null;
            if (!rb || rb.length === 0) return '';
            const parts = [];
            for (let ri = 0; ri < rb.length; ri++) {
              parts.push(rb[ri].key + '=' + D.valueFingerprint(rb[ri].entry.val, true));
            }
            parts.sort();
            return parts.join(';');
          };
          const d0 = dynSig(evs[0]);
          for (let vi = 1; vi < evs.length; vi++) {
            if (dynSig(evs[vi]) !== d0) { hasSanOrTaintSplit = true; hasCallerSanOrTaintSplit = true; hasDynSplit = true; break; }
          }
        }
        const calleeWants = ctx._callbackFixpointWidening
          ? (hasSanOrTaintSplit && hasDiscriminator)
          : ((hasDistinctPath || hasSanOrTaintSplit) && hasDiscriminator);
        if (!calleeWants) return false;
        const callerRelevant = hasLiveParamSplit || hasDynSplit || hasArgObjSplit ||
          (hasCallerSanOrTaintSplit && hasDistinctPath) ||
          !callerFn || !callerFn._ctrlOrRetRegs ||
          (instr != null && instr.dest != null && callerFn._ctrlOrRetRegs.has(instr.dest));
        callerWantsExitSplits = callerRelevant && (hasDistinctPath || hasCallerSanOrTaintSplit);
        return true;
      })();
      const freshExitPath = (calleeResult && calleeResult.exitState && calleeResult.exitState.path) || null;
      const freshThrownPath = (calleeResult && calleeResult.thrownPath) || null;
      const freshHasThrown = !!(calleeResult && calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM);
      let freshParamAddedSan = null;
      let freshParamTruth = null;
      if (!calleeFn.isAsync && !calleeFn.isGenerator &&
          calleeResult && !calleeResult.alwaysThrows && calleeResult.exitState &&
          calleeFn.params && calleeFn.params.length > 0 && effectiveArgs) {
        const bvMap = calleeResult.blockVariants || null;
        const exitVars = calleeResult.exitVariants && calleeResult.exitVariants.length > 0
          ? calleeResult.exitVariants
          : [calleeResult.exitState];
        for (let pi = 0; pi < calleeFn.params.length; pi++) {
          if (pi === calleeFn.restParamIndex) {
            if (restEntryObjId && restEntryCell && !spreadTail) {
              const tailLen = effectiveArgs.length - pi;
              for (let rk = 0; rk < tailLen; rk++) {
                const origArg = effectiveArgs[pi + rk];
                if (!origArg || origArg.kind === D.V.BOTTOM || D.truthiness(origArg) !== null) continue;
                let commonTruth = null;
                let okTruth = true;
                for (let ei = 0; ei < exitVars.length; ei++) {
                  const ev = exitVars[ei];
                  const rc = ev && ev.heap ? D.overlayGet(ev.heap, restEntryObjId) : null;
                  const rt = rc ? D.cellMeta(rc, 'rt:' + rk) : null;
                  if (!rt || rt.kind !== D.V.CONCRETE || typeof rt.value !== 'boolean') {
                    okTruth = false;
                    break;
                  }
                  if (commonTruth === null) commonTruth = rt.value;
                  else if (commonTruth !== rt.value) { okTruth = false; break; }
                }
                if (okTruth && (commonTruth === true || commonTruth === false)) {
                  if (!freshParamTruth) freshParamTruth = new Array(effectiveArgs.length).fill(null);
                  freshParamTruth[pi + rk] = commonTruth;
                }
              }
            }
            continue;
          }
          const origArg = effectiveArgs[pi];
          if (!origArg || origArg.kind === D.V.BOTTOM || D.truthiness(origArg) !== null) continue;
          const pReg = calleeFn.params[pi];
          let commonTruth = null;
          let okTruth = true;
          for (let ei = 0; ei < exitVars.length; ei++) {
            const ev = exitVars[ei];
            const pv = D.getReg(ev, pReg);
            if (!pv || pv.kind === D.V.BOTTOM) { okTruth = false; break; }
            if (pv.kind === D.V.OBJECT && pv.objId && ev.heap) {
              const pc = D.overlayGet(ev.heap, pv.objId);
              if (pc && pc.kind === 'ClosureCell') { okTruth = false; break; }
            }
            const tr = D.truthiness(pv);
            if (tr === null) { okTruth = false; break; }
            if (commonTruth === null) commonTruth = tr;
            else if (commonTruth !== tr) { okTruth = false; break; }
          }
          if (okTruth && (commonTruth === true || commonTruth === false)) {
            if (!freshParamTruth) freshParamTruth = new Array(calleeFn.params.length).fill(null);
            freshParamTruth[pi] = commonTruth;
          }
        }
        const collectParamPhiAliases = (paramReg) => {
          if (!bvMap || !calleeFn.cfg || !calleeFn.cfg.blocks) return null;
          const aliasSet = new Set([paramReg]);
          let changed = true;
          while (changed) {
            changed = false;
            for (const [_bid, blk] of calleeFn.cfg.blocks) {
              const blkVars = bvMap.get(_bid);
              if (!blkVars || blkVars.length === 0) continue;
              const ins = blk.instructions;
              for (let ii = 0; ii < ins.length; ii++) {
                const phi = ins[ii];
                if (phi.op !== OP.PHI) break;
                if (phi.dest == null || aliasSet.has(phi.dest) || !Array.isArray(phi.incoming)) continue;
                let sawLive = false;
                let allAlias = true;
                for (let ki = 0; ki < phi.incoming.length; ki++) {
                  const inc = phi.incoming[ki];
                  const pVars = bvMap.get(inc.pred);
                  if (!pVars || pVars.length === 0) continue;
                  sawLive = true;
                  if (!aliasSet.has(inc.value)) { allAlias = false; break; }
                }
                if (sawLive && allAlias) {
                  aliasSet.add(phi.dest);
                  changed = true;
                }
              }
            }
          }
          return aliasSet.size > 1 ? aliasSet : null;
        };
        const extractEffectiveSan = (v) => {
          if (!v || v.kind === D.V.BOTTOM) return null;
          if (v.sanitizedFor && v.sanitizedFor.size > 0) return v.sanitizedFor;
          if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
            let common = null;
            for (let vi = 0; vi < v.variants.length; vi++) {
              const vv = v.variants[vi];
              if (!vv || vv.kind === D.V.BOTTOM) continue;
              // ECMA-262 §7.1.12.1: numeric values never stringify to magic property keys.
              if (vv.kind === D.V.INTERVAL || (vv.kind === D.V.OPAQUE && vv.typeName === 'Number') ||
                  (vv.kind === D.V.CONCRETE && typeof vv.value === 'number')) {
                const numSan = new Set(['!__proto__', '!prototype', '!constructor']);
                if (vv.sanitizedFor) for (const f of vv.sanitizedFor) numSan.add(f);
                if (common === null) common = numSan;
                else for (const f of common) if (!numSan.has(f)) common.delete(f);
                continue;
              }
              if (!vv.sanitizedFor || vv.sanitizedFor.size === 0) return null;
              if (common === null) common = new Set(vv.sanitizedFor);
              else for (const f of common) if (!vv.sanitizedFor.has(f)) common.delete(f);
              if (common.size === 0) return null;
            }
            return common && common.size > 0 ? common : null;
          }
          return null;
        };
        for (let pi = 0; pi < calleeFn.params.length; pi++) {
          if (pi === calleeFn.restParamIndex) continue;
          const origArg = effectiveArgs[pi];
          if (!origArg || !(origArg.labels && origArg.labels.size > 0)) continue;
          const origSan = origArg.sanitizedFor;
          const candidateRegs = [calleeFn.params[pi]];
          const phiAliases = collectParamPhiAliases(calleeFn.params[pi]);
          if (phiAliases) {
            for (const r of phiAliases) {
              if (r !== calleeFn.params[pi]) candidateRegs.push(r);
            }
          }
          let addedSet = null;
          for (let ci = 0; ci < candidateRegs.length; ci++) {
            const cReg = candidateRegs[ci];
            // Every normal exit variant must define `cReg` and prove the fact
            // so an early return before `cReg` cannot smuggle an unguarded path.
            let common = null;
            let okAll = true;
            for (let ei = 0; ei < exitVars.length; ei++) {
              const ev = D.getReg(exitVars[ei], cReg);
              const evSan = extractEffectiveSan(ev);
              if (!evSan || evSan.size === 0) {
                okAll = false;
                break;
              }
              if (common === null) {
                common = new Set(evSan);
              } else {
                for (const f of common) {
                  if (!evSan.has(f)) common.delete(f);
                }
                if (common.size === 0) { okAll = false; break; }
              }
            }
            if (!okAll || !common || common.size === 0) continue;
            for (const f of common) {
              if (!origSan || !origSan.has(f)) {
                if (!addedSet) addedSet = new Set();
                addedSet.add(f);
              }
            }
          }
          if (addedSet && addedSet.size > 0) {
            if (!freshParamAddedSan) freshParamAddedSan = new Array(calleeFn.params.length).fill(null);
            freshParamAddedSan[pi] = D.freezeSet(addedSet);
          }
        }
      }
      const exitHasPropagatedDynIdx = !!(
        !calleeFn.isAsync && !calleeFn.isGenerator &&
        calleeResult && !calleeResult.alwaysThrows &&
        calleeResult.exitState && calleeResult.exitState.dynIdx &&
        rebindDynIdx(calleeResult.exitState.dynIdx, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn)
      );
      if (cacheAllowed && !dynIdxBypassCache && !exitHasPropagatedDynIdx && calleeResult && calleeResult.exitState && flowsAfter === flowsBefore) {
        const rawExitHeapClean = isEmptyOverlayOver(rawExitHeap, rawPreCallHeap);
        const thrownClean = !rawThrownHeap || isEmptyOverlayOver(rawThrownHeap, rawPreCallHeap);
        // Cross-call-site caching is alias-safe whenever the callee does not
        // return an ObjectRef, Closure, DOM cell, or Promise resolution/rejection
        // payload referencing call-site-scoped state (factory functions still
        // cache per-call-site via siteCacheKey).
        const hasCallScopedRef = (root) => {
          if (!root) return false;
          const rvStack = [root];
          const rvSeen = new Set();
          while (rvStack.length > 0) {
            const v = rvStack.pop();
            if (!v || rvSeen.has(v)) continue;
            rvSeen.add(v);
            if (v.kind === D.V.OBJECT || v.kind === D.V.CLOSURE ||
                v.domCell || v.entityId || v.boundCall || v._promiseBox ||
                v.resolutionValue || v.rejectionValue) {
              return true;
            }
            if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
              for (let vi = 0; vi < v.variants.length; vi++) {
                if (v.variants[vi]) rvStack.push(v.variants[vi]);
              }
            }
          }
          return false;
        };
        const thrownHasCallScopedRef = !!(calleeResult.thrownValue && hasCallScopedRef(calleeResult.thrownValue));
        const thrownHeapKeys = thrownClean
          ? null
          : Array.from(D.overlaysDelta(rawPreCallHeap, rawThrownHeap).keys);
        let thrownLocalAllocOnly = false;
        if (!thrownClean && thrownHeapKeys && thrownHeapKeys.length > 0 && !thrownHasCallScopedRef) {
          thrownLocalAllocOnly = true;
          for (let ti = 0; ti < thrownHeapKeys.length; ti++) {
            const tk = thrownHeapKeys[ti];
            if (tk.startsWith('builtin:') || tk.startsWith('dom:') || tk.startsWith('env:') ||
                D.overlayGetRaw(rawPreCallHeap, tk) !== undefined) {
              thrownLocalAllocOnly = false;
              break;
            }
          }
        }
        const effThrownClean = thrownClean || thrownLocalAllocOnly;
        const heapClean = rawExitHeapClean && effThrownClean;
        const freshStrengthenedPath = !!(
          !calleeFn.isAsync && !calleeFn.isGenerator &&
          calleeResult && !calleeResult.alwaysThrows && freshHasThrown &&
          freshExitPath !== null &&
          freshExitPath !== callerPath &&
          !(callerPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(freshExitPath)))
        );
        let returnsObjRef = hasCallScopedRef(calleeResult.returnValue);
        let splitSummaries = null;
        let splitAllCleanDelta = false;
        let splitHasHeapOrSiteRef = false;
        let skipSplitStore = false;
        const postEp = snapshotEpochs(ctx);
        const canFpCacheBase = cbsAfter === cbsBefore &&
          calleeReadLog && !calleeReadLog._fullScan &&
          epochCacheTag(postEp, inputsHaveRefinedProps) === epochKey;
        const splitExtraFpKeys = new Set();
        if (hasDiscriminatedExitSplits) {
          // Cache discriminated exit-split predicates/helpers:
          //   - Pure splits (`heapClean && !returnsObjRef`) cache site-independently.
          //   - Heap-mutating / site-allocating splits (e.g. helpers returning fresh
          //     empty vs non-empty error arrays) cache site-specifically via per-bucket
          //     `writtenPatch` whenever `canFpCacheBase` holds.
          //   - Calls with `mayThrow` / `freshHasThrown` remain eligible when the
          //     throw path neither mutates observable heap (`effThrownClean`) nor
          //     strengthens the exit path (`!freshStrengthenedPath`).
          const evs = calleeResult.exitVariants;
          const ervs = calleeResult.exitVariantReturns;
          const pureSplitEligible = heapClean && !returnsObjRef;
          const siteSplitEligible = !pureSplitEligible && canFpCacheBase;
          if ((!pureSplitEligible && !siteSplitEligible) ||
              ((freshHasThrown || calleeResult.mayThrow) && (!effThrownClean || freshStrengthenedPath || calleeResult.alwaysThrows)) ||
              cbsAfter !== cbsBefore || freshEnvSnapshot ||
              !Array.isArray(evs) || !Array.isArray(ervs) || evs.length !== ervs.length || evs.length < 2) {
            skipSplitStore = true;
          } else {
            const buckets = [];
            const bMap = new Map();
            let allEvOk = true;
            for (let vi = 0; vi < evs.length; vi++) {
              const ev = evs[vi];
              if (!ev) continue;
              const rawVh = ev.heap ? D.overlayWithoutReadLog(ev.heap) : null;
              const evHasHeap = !!(rawVh && !isEmptyOverlayOver(rawVh, rawPreCallHeap));
              if (evHasHeap && !siteSplitEligible) { allEvOk = false; break; }
              if (evHasHeap) splitHasHeapOrSiteRef = true;
              if (ev.dynIdx) {
                const evDyn = rebindDynIdx(ev.dynIdx, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn);
                if (evDyn && evDyn.length > 0) { allEvOk = false; break; }
              }
              const vv = ervs[vi] || D.concrete(undefined, undefined, loc);
              if (hasCallScopedRef(vv)) {
                if (!siteSplitEligible) { allEvOk = false; break; }
                splitHasHeapOrSiteRef = true;
              }
              let pNarrow = null;
              let pKey = '';
              if (calleeFn.params && calleeFn.params.length > 0 && effectiveArgs) {
                for (let pi = 0; pi < calleeFn.params.length; pi++) {
                  if (pi === calleeFn.restParamIndex) continue;
                  const origArg = effectiveArgs[pi];
                  if (!origArg) continue;
                  const evParam = D.getReg(ev, calleeFn.params[pi]);
                  if (isValidParamNarrowing(evParam, origArg, ev.heap, ctx.typeDB)) {
                    if (!pNarrow) pNarrow = new Map();
                    pNarrow.set(pi, evParam);
                  }
                }
              }
              let splitParam0 = null;
              if (calleeFn.params && calleeFn.params.length > 0 && calleeFn.restParamIndex !== 0 &&
                  effectiveArgs && effectiveArgs[0]) {
                const p0 = D.getReg(ev, calleeFn.params[0]);
                const orig0 = effectiveArgs[0];
                const isClosureCellRef = !!(p0 && p0.kind === D.V.OBJECT && p0.objId && ev.heap &&
                  D.overlayGet(ev.heap, p0.objId) && D.overlayGet(ev.heap, p0.objId).kind === 'ClosureCell');
                if (p0 && p0.kind !== D.V.BOTTOM && !isClosureCellRef &&
                    (D.leq(p0, orig0, ctx.typeDB) || orig0.kind === D.V.TOP ||
                     (orig0.kind === D.V.OPAQUE && !orig0.typeName))) {
                  splitParam0 = p0;
                }
              }
              let retKey;
              if (!vv || vv.kind === D.V.BOTTOM) retKey = 'B';
              else if (vv.kind === D.V.CONCRETE) retKey = 'C:' + typeof vv.value + ':' + String(vv.value);
              else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) retKey = 'O:' + vv.values.map(x => typeof x + ':' + String(x)).sort().join(',');
              else if (vv.kind === D.V.OBJECT && vv.objId && ev.heap) {
                const rc = D.overlayGet(ev.heap, vv.objId);
                if (rc && rc.kind === 'Array') {
                  const lv = rc.fields && rc.fields.length;
                  retKey = 'A:' + (lv && lv.kind === D.V.CONCRETE && lv.value === 0 ? '0' : 'nz');
                } else {
                  retKey = 'R:' + vv.objId;
                }
              } else retKey = 'V:' + String(D.truthiness(vv)) + ':' + (vv.typeName || vv.kind);
              const retLbl = (vv && vv.labels && vv.labels.size > 0) ? Array.from(vv.labels).sort().join(',') : '';
              const retSan = (vv && vv.sanitizedFor && vv.sanitizedFor.size > 0) ? Array.from(vv.sanitizedFor).sort().join(',') : '';
              const retForm = (vv && vv.formula && vv.formula.expr) ? vv.formula.expr : '';
              pKey = '';
              if (calleeFn.params && calleeFn.params.length > 0) {
                for (let pi = 0; pi < calleeFn.params.length; pi++) {
                  if (pi === calleeFn.restParamIndex) continue;
                  const pv = D.getReg(ev, calleeFn.params[pi]);
                  const pLbl = (pv && pv.labels && pv.labels.size > 0) ? Array.from(pv.labels).sort().join(',') : '';
                  const pSan = (pv && pv.sanitizedFor && pv.sanitizedFor.size > 0) ? Array.from(pv.sanitizedFor).sort().join(',') : '';
                  if (pLbl || pSan) pKey += '|s' + pi + '=' + pLbl + '/' + pSan;
                }
              }
              if (splitChangedParamIndices && calleeFn.params && splitChangedParamIndices.length > 1) {
                for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
                  const pi = splitChangedParamIndices[ci];
                  const pv = D.getReg(ev, calleeFn.params[pi]);
                  pKey += '|' + pi + '=' + (pv ? paramSplitFp(pv) : '');
                }
              }
              let oKey = '';
              if (splitDiscPropPairs && ev.heap) {
                for (let oi = 0; oi < splitDiscPropPairs.length; oi++) {
                  const { oid, k } = splitDiscPropPairs[oi];
                  const oc = D.overlayGet(ev.heap, oid);
                  const hasK = !!(oc && oc.fields && Object.prototype.hasOwnProperty.call(oc.fields, k));
                  const isMa = !!(oc && oc.maybeAbsentFields && oc.maybeAbsentFields.has(k));
                  if (hasK && !isMa) {
                    const fv = oc.fields[k];
                    if (k === 'length' && oc.kind === 'Array') {
                      oKey += '|' + oid + '.length=' + (fv && fv.kind === D.V.CONCRETE && fv.value === 0 ? '0' : 'nz');
                    } else {
                      oKey += '|' + oid + '.' + k + '=' + D.valueFingerprint(fv, true);
                    }
                  } else {
                    oKey += '|' + oid + '.' + k + '=' + (hasK ? '?' : '-');
                  }
                }
              }
              const bk = retKey + '\x01' + retLbl + '\x01' + retSan + '\x01' + retForm + '\x01' + pKey + '\x01' + oKey;
              const existingIdx = bMap.get(bk);
              if (existingIdx !== undefined) {
                const prev = buckets[existingIdx];
                const oldPrevPath = prev.path;
                prev.value = D.join(prev.value, vv, ctx.typeDB);
                prev.path = D.joinPaths(oldPrevPath, ev.path);
                if (evHasHeap || prev.heap) {
                  const pa = prev.heap || rawPreCallHeap;
                  const pb = rawVh || rawPreCallHeap;
                  prev.heap = pa === pb ? pa : D.joinStates(
                    D.withPath(D.withHeap(state, pa), oldPrevPath),
                    D.withPath(D.withHeap(state, pb), ev.path || null),
                    ctx.typeDB
                  ).heap;
                }
                if (prev.param0 && splitParam0 && prev.param0 !== splitParam0) {
                  prev.param0 = D.join(prev.param0, splitParam0, ctx.typeDB);
                } else if (!splitParam0) {
                  prev.param0 = null;
                }
                if (prev.pNarrow) {
                  for (const [pi, pv] of prev.pNarrow) {
                    const nv = pNarrow ? pNarrow.get(pi) : null;
                    if (!nv) prev.pNarrow.delete(pi);
                    else if (nv !== pv) prev.pNarrow.set(pi, D.join(pv, nv, ctx.typeDB));
                  }
                  if (prev.pNarrow.size === 0) prev.pNarrow = null;
                }
              } else {
                bMap.set(bk, buckets.length);
                buckets.push({ value: vv, path: ev.path || null, param0: splitParam0, pNarrow, heap: evHasHeap ? rawVh : null });
              }
            }
            if (!allEvOk || buckets.length < 2) {
              skipSplitStore = true;
            } else {
              splitAllCleanDelta = true;
              splitSummaries = new Array(buckets.length);
              for (let bi = 0; bi < buckets.length; bi++) {
                const b = buckets[bi];
                const dRes = SMT.extractPathDelta(callerPath, b.path);
                if (!dRes.ok) splitAllCleanDelta = false;
                let paramNarrowings = null;
                if (b.pNarrow && b.pNarrow.size > 0) {
                  paramNarrowings = [];
                  for (const [pi, val] of b.pNarrow) paramNarrowings.push({ pi, val });
                }
                let bWrittenPatch = null;
                let bDeletedKeys = null;
                if (b.heap) {
                  const bDelta = Array.from(D.overlaysDelta(rawPreCallHeap, b.heap).keys);
                  if (bDelta.length > 0) {
                    bWrittenPatch = new Map();
                    for (let di = 0; di < bDelta.length; di++) {
                      const dk = bDelta[di];
                      splitExtraFpKeys.add(dk);
                      const dv = D.overlayGetRaw(b.heap, dk);
                      if (dv === undefined) {
                        if (!bDeletedKeys) bDeletedKeys = [];
                        bDeletedKeys.push(dk);
                      } else {
                        bWrittenPatch.set(dk, dv);
                      }
                    }
                  }
                }
                splitSummaries[bi] = {
                  value: b.value,
                  param0: b.param0,
                  hasCleanDelta: dRes.ok,
                  pathDelta: dRes.ok ? dRes.delta : null,
                  absPath: dRes.ok ? null : b.path,
                  paramNarrowings,
                  writtenPatch: bWrittenPatch,
                  deletedKeys: bDeletedKeys,
                };
              }
            }
          }
        }
        if (!skipSplitStore) {
        let slotReadSnap = null;
        let readCellHasRefinedProps = false;
        if (calleeSlotReadLog && calleeSlotReadLog.size > 0) {
          slotReadSnap = new Array(calleeSlotReadLog.size * 2);
          let ssi = 0;
          for (const sk of calleeSlotReadLog) {
            const sv = (mergedLiveSlots && mergedLiveSlots[sk] !== undefined) ? mergedLiveSlots[sk] : undefined;
            if (!inputsHaveRefinedProps && ctx._hasRefinements && sv && valHasRefinedProps(sv)) {
              readCellHasRefinedProps = true;
            }
            slotReadSnap[ssi++] = sk;
            slotReadSnap[ssi++] = sv;
          }
        }
        const writtenHeapKeys = rawExitHeapClean
          ? null
          : Array.from(D.overlaysDelta(rawPreCallHeap, rawExitHeap).keys);
        // Calls that allocate only dead local temporaries (e.g. `var t = [e]; ... return t.join('\n')`),
        // mutating zero pre-existing/global/DOM/builtin/env heap cells and escaping zero object refs,
        // are observationally heap-clean and eligible for site-free & structural summary reuse.
        let localAllocOnly = false;
        if (!rawExitHeapClean && writtenHeapKeys && writtenHeapKeys.length > 0 &&
            !returnsObjRef && !freshEnvSnapshot && !splitHasHeapOrSiteRef &&
            !thrownHasCallScopedRef) {
          localAllocOnly = true;
          for (let wi = 0; wi < writtenHeapKeys.length; wi++) {
            const wk = writtenHeapKeys[wi];
            if (wk.startsWith('builtin:') || wk.startsWith('dom:') || wk.startsWith('env:') ||
                D.overlayGetRaw(rawPreCallHeap, wk) !== undefined) {
              localAllocOnly = false;
              break;
            }
          }
        }
        const effHeapClean = (rawExitHeapClean || localAllocOnly) && effThrownClean;
        const isPureStore = !!(pureCacheKey && effHeapClean && !returnsObjRef && !slotReadSnap && !splitHasHeapOrSiteRef);
        const storeKey = isPureStore
          ? pureCacheKey
          : ((effHeapClean && !returnsObjRef && !splitHasHeapOrSiteRef) ? baseCacheKey : siteCacheKey);
        let readSnap = null;
        let writtenPatch = null;
        let deletedKeys = null;
        let thrownPatch = null;
        const mutatedRefinements = postEp.mutCount !== preEp.mutCount;
        const canFpCache = !isPureStore && canFpCacheBase;
        if (canFpCache) {
          const fpKeys = new Set(calleeReadLog);
          for (const sk of splitExtraFpKeys) fpKeys.add(sk);
          if (writtenHeapKeys && !localAllocOnly) {
            writtenPatch = new Map();
            for (let wi = 0; wi < writtenHeapKeys.length; wi++) {
              const wk = writtenHeapKeys[wi];
              fpKeys.add(wk);
              const nv = D.overlayGetRaw(rawExitHeap, wk);
              if (nv === undefined) {
                if (!deletedKeys) deletedKeys = [];
                deletedKeys.push(wk);
              } else {
                writtenPatch.set(wk, nv);
              }
            }
          }
          if (!effThrownClean && rawThrownHeap && thrownHeapKeys && thrownHeapKeys.length > 0) {
            thrownPatch = new Map();
            for (let ti = 0; ti < thrownHeapKeys.length; ti++) {
              const tk = thrownHeapKeys[ti];
              fpKeys.add(tk);
              const tv = D.overlayGetRaw(rawThrownHeap, tk);
              if (tv !== undefined) thrownPatch.set(tk, tv);
            }
          }
          const snapKeys = [];
          for (const rk of fpKeys) {
            if ((localAllocOnly || thrownLocalAllocOnly) &&
                D.overlayGetRaw(rawPreCallHeap, rk) === undefined &&
                !rk.startsWith('builtin:') && !rk.startsWith('dom:') && !rk.startsWith('env:') &&
                !(writtenPatch && writtenPatch.has(rk)) &&
                !(thrownPatch && thrownPatch.has(rk))) {
              continue;
            }
            snapKeys.push(rk);
          }
          readSnap = new Array(snapKeys.length * 2);
          let si = 0;
          for (let ki = 0; ki < snapKeys.length; ki++) {
            const rk = snapKeys[ki];
            const rc = D.overlayGetRaw(rawPreCallHeap, rk);
            if (!inputsHaveRefinedProps && ctx._hasRefinements && rc && rc.fields) {
              for (const fk in rc.fields) {
                if (valHasRefinedProps(rc.fields[fk])) { readCellHasRefinedProps = true; break; }
              }
            }
            readSnap[si++] = rk;
            readSnap[si++] = rc;
          }
        }
        let thrownPathClean = true;
        let thrownPathDelta = null;
        if (freshHasThrown && freshThrownPath) {
          if (freshThrownPath !== callerPath &&
              !(callerPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(freshThrownPath)))) {
            const td = SMT.extractPathDelta(callerPath, freshThrownPath);
            if (td.ok) {
              thrownPathDelta = td.delta;
            } else {
              thrownPathClean = false;
            }
          }
        }
        const strictPathInvariant = splitSummaries
          ? (splitAllCleanDelta && thrownPathClean && (ctx._pathPrunedSeq || 0) === pathPrunedBefore &&
              (ctx._sinkObsSeq || 0) === sinkObsBefore &&
              cbsAfter === cbsBefore && !freshStrengthenedPath)
          : (thrownPathClean && (ctx._pathObsSeq || 0) === pathObsBefore &&
              (ctx._sinkObsSeq || 0) === sinkObsBefore &&
              cbsAfter === cbsBefore && !freshStrengthenedPath);
        // Projected-path summary invariance: when the callee emitted no
        // sinks/DOM mutations/callbacks/non-projectable prunes, preserved the
        // exit path (and any thrown path is a clean delta over `callerPath`),
        // and did not embed unrelated caller-path symbols into any output
        // formula (e.g. via `guardedFieldFormula`), the summary depends ONLY on
        // the projection of `callerPath` onto the symbols actually tested inside
        // the callee (`calleeBranchSyms`). By disjoint-support satisfiability,
        // even caller-path branch prunes over symbols in `calleeBranchSyms` are
        // identically preserved whenever `projectPathKeyForSyms(callerPath, calleeBranchSyms)`
        // matches.
        let projPathInvariant = false;
        let testedSymsForEntry = null;
        let projPathKeyForEntry = '';
        if (!strictPathInvariant && thrownPathClean &&
            (ctx._sinkObsSeq || 0) === sinkObsBefore &&
            cbsAfter === cbsBefore && !freshStrengthenedPath &&
            (!splitSummaries || splitAllCleanDelta)) {
          const sameExitP = splitSummaries || calleeResult.alwaysThrows ||
            freshExitPath === callerPath ||
            (callerPath && freshExitPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(freshExitPath)));
          if (sameExitP) {
            const pKey = projectPathKeyForSyms(callerPath, calleeBranchSyms);
            if (pKey !== null) {
              let leaksForeign = false;
              if (callerPath && callerPath.sorts) {
                let foreignSyms = null;
                for (const sn in callerPath.sorts) {
                  if (!calleeBranchSyms.has(sn)) {
                    if (!foreignSyms) foreignSyms = new Set();
                    foreignSyms.add(sn);
                  }
                }
                if (foreignSyms) {
                  const dropInputValSyms = (v) => {
                    if (!v || v.kind === D.V.BOTTOM || foreignSyms.size === 0) return;
                    if (v.formula && v.formula.sorts) {
                      for (const sn in v.formula.sorts) foreignSyms.delete(sn);
                    }
                    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                      for (let i = 0; i < v.variants.length; i++) dropInputValSyms(v.variants[i]);
                    }
                  };
                  if (thisValue) dropInputValSyms(thisValue);
                  if (effectiveArgs) {
                    for (let ai = 0; ai < effectiveArgs.length; ai++) dropInputValSyms(effectiveArgs[ai]);
                  }
                  if (slotReadSnap) {
                    for (let si = 1; si < slotReadSnap.length; si += 2) dropInputValSyms(slotReadSnap[si]);
                  }
                  if (readSnap && foreignSyms.size > 0) {
                    for (let si = 1; si < readSnap.length; si += 2) {
                      const rc = readSnap[si];
                      if (!rc) continue;
                      for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                        const m = rc[D.CELL_VALUE_MAPS[mi]];
                        if (!m) continue;
                        for (const fk in m) dropInputValSyms(m[fk]);
                      }
                      if (foreignSyms.size === 0) break;
                    }
                  }
                }
                if (foreignSyms && foreignSyms.size > 0) {
                  const hasForeignSym = (sorts) => {
                    if (!sorts) return false;
                    for (const sn of foreignSyms) {
                      if (Object.prototype.hasOwnProperty.call(sorts, sn)) return true;
                    }
                    return false;
                  };
                  const formHasForeignIte = (f) => {
                    if (!f || !hasForeignSym(f.sorts)) return false;
                    const ast = SMT.astOf(f);
                    if (!ast) return true;
                    const st = [ast];
                    while (st.length > 0) {
                      const n = st.pop();
                      if (!n) continue;
                      if (n.op === 'ite') return true;
                      if (Array.isArray(n.args)) {
                        for (let ai = 0; ai < n.args.length; ai++) st.push(n.args[ai]);
                      }
                    }
                    return false;
                  };
                  const valLeaks = (v) => {
                    if (!v || v.kind === D.V.BOTTOM) return false;
                    if (v.formula && formHasForeignIte(v.formula)) return true;
                    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
                      for (let i = 0; i < v.variants.length; i++) if (valLeaks(v.variants[i])) return true;
                    }
                    return false;
                  };
                  const patchLeaks = (patch) => {
                    if (!patch) return false;
                    for (const cell of patch.values()) {
                      if (!cell) continue;
                      for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
                        const m = cell[D.CELL_VALUE_MAPS[mi]];
                        if (!m) continue;
                        for (const fk in m) if (valLeaks(m[fk])) return true;
                      }
                    }
                    return false;
                  };
                  if (valLeaks(calleeResult.returnValue) ||
                      valLeaks(calleeResult.thrownValue) ||
                      patchLeaks(writtenPatch) ||
                      patchLeaks(thrownPatch) ||
                      (thrownPathDelta && hasForeignSym(thrownPathDelta.sorts))) {
                    leaksForeign = true;
                  }
                  if (!leaksForeign && splitSummaries) {
                    for (let bi = 0; bi < splitSummaries.length; bi++) {
                      const sb = splitSummaries[bi];
                      if (valLeaks(sb.value) || patchLeaks(sb.writtenPatch) ||
                          (sb.pathDelta && hasForeignSym(sb.pathDelta.sorts))) {
                        leaksForeign = true; break;
                      }
                    }
                  }
                }
              }
              if (!leaksForeign) {
                projPathInvariant = true;
                testedSymsForEntry = calleeBranchSyms.size > 0 ? calleeBranchSyms : null;
                projPathKeyForEntry = pKey;
              }
            }
          }
        }
        const anyPathAllowed = strictPathInvariant || projPathInvariant;
        const cacheEntry = {
          exitHeap: effHeapClean ? null : rawExitHeap,
          writtenHeapKeys: effHeapClean ? null : writtenHeapKeys,
          writtenPatch,
          deletedKeys,
          thrownPatch,
          readSnap,
          slotReadSnap,
          requiredMutCount: readCellHasRefinedProps ? preEp.mutCount : null,
          _hotIdx: 0,
          mutatedRefinements,
          isPureHit: isPureStore,
          envSnapshot: freshEnvSnapshot,
          returnValue: calleeResult.returnValue,
          thrownValue: calleeResult.thrownValue || null,
          thrownHeap: effThrownClean ? null : rawThrownHeap,
          exitPath: (anyPathAllowed && !freshStrengthenedPath) ? null : freshExitPath,
          thrownPath: anyPathAllowed ? null : freshThrownPath,
          thrownPathDelta: anyPathAllowed ? thrownPathDelta : null,
          paramAddedSan: freshParamAddedSan,
          paramTruth: freshParamTruth,
          splitSummaries,
          testedSyms: testedSymsForEntry,
          projPathKey: projPathKeyForEntry,
          alwaysThrows: !!calleeResult.alwaysThrows,
          mayThrow: !!calleeResult.mayThrow,
          heapClean: effHeapClean,
        };
        if (isPureStore && anyPathAllowed && pureAnyPathKey) {
          if (testedSymsForEntry) {
            const existingAp = calleeFn._summaryCache.get(pureAnyPathKey);
            if (Array.isArray(existingAp)) {
              existingAp.push(cacheEntry);
            } else if (existingAp) {
              calleeFn._summaryCache.set(pureAnyPathKey, [existingAp, cacheEntry]);
            } else {
              calleeFn._summaryCache.set(pureAnyPathKey, [cacheEntry]);
            }
          } else {
            calleeFn._summaryCache.set(pureAnyPathKey, cacheEntry);
          }
        } else {
          calleeFn._summaryCache.set(storeKey, cacheEntry);
        }
        if (canFpCache && readSnap) {
          const siteFree = effHeapClean && !returnsObjRef && !splitHasHeapOrSiteRef;
          const fpStoreKey = anyPathAllowed
            ? (siteFree ? fpAnyPBaseKey : fpAnyPSiteKey)
            : (siteFree ? fpBaseKey : fpSiteKey);
          let bucket = calleeFn._summaryCache.get(fpStoreKey);
          if (!bucket) {
            bucket = { byFirst: null, empty: null };
            calleeFn._summaryCache.set(fpStoreKey, bucket);
          }
          if (readSnap.length >= 2) {
            if (!bucket.byFirst) bucket.byFirst = new Map();
            const firstId = readSnap[0];
            let fpMap = bucket.byFirst.get(firstId);
            if (!fpMap) {
              fpMap = new Map();
              bucket.byFirst.set(firstId, fpMap);
            }
            const firstFp = D.cellCacheFingerprint(readSnap[1]);
            let list = fpMap.get(firstFp);
            if (!list) {
              list = [];
              fpMap.set(firstFp, list);
            }
            list.push(cacheEntry);
          } else {
            if (!bucket.empty) bucket.empty = [];
            bucket.empty.push(cacheEntry);
          }
          // Store structural object-arg summary for read-only calls taking freshly
          // allocated plain Object/Array literals so subsequent calls at different
          // literal sites share the cached summary.
          if (siteFree && effThrownClean && !splitSummaries && !freshEnvSnapshot &&
              !thrownHasCallScopedRef) {
            const sc = getStructCanon();
            if (sc) {
              const otherReadSnap = [];
              for (let si = 0; si < readSnap.length; si += 2) {
                if (!sc.oidToCanon.has(readSnap[si])) {
                  otherReadSnap.push(readSnap[si], readSnap[si + 1]);
                }
              }
              const stKey = anyPathAllowed ? sc.structAnyPKey : sc.structKey;
              let stList = calleeFn._summaryCache.get(stKey);
              if (!stList) {
                stList = [];
                calleeFn._summaryCache.set(stKey, stList);
              }
              stList.push(Object.assign({}, cacheEntry, {
                canonCells: sc.canonCells,
                otherReadSnap,
              }));
              calleeFn._hasStructCache = true;
            }
          }
        }
        }
      }
      if (calleeResult) {
        calleeResult = Object.assign({}, calleeResult, {
          exitHeap: rawExitHeap,
          thrownHeap: rawThrownHeap,
          exitPath: freshExitPath,
          thrownPath: freshThrownPath,
          paramAddedSan: freshParamAddedSan,
          paramTruth: freshParamTruth,
          envSnapshot: freshEnvSnapshot,
        });
      }
    }
    const calleeExitPath = (calleeResult && calleeResult.exitPath) ||
      (calleeResult && calleeResult.exitState && calleeResult.exitState.path) || null;
    const calleeThrownPath = (calleeResult && calleeResult.thrownPathDelta)
      ? (callerPath ? SMT.mkAnd(callerPath, calleeResult.thrownPathDelta) : calleeResult.thrownPathDelta)
      : ((calleeResult && calleeResult.thrownPath) || null);
    const hasCalleeThrown = !!(calleeResult && calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM);
    const hasStrongerExitPath = !!(
      !calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows && hasCalleeThrown &&
      calleeExitPath !== null &&
      calleeExitPath !== callerPath &&
      !(callerPath && SMT.astEquals(SMT.astOf(callerPath), SMT.astOf(calleeExitPath)))
    );
    const paramAddedSan = (!calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows && calleeResult.paramAddedSan) || null;
    const hasParamSanPostCond = !!(
      paramAddedSan && effectiveArgs && instr && Array.isArray(instr.args) &&
      !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
      paramAddedSan.some((f, pi) => f && pi < instr.args.length &&
        instr.args[pi] != null && D.getReg(state, instr.args[pi]) === effectiveArgs[pi])
    );
    const paramTruth = (!calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows && calleeResult.paramTruth) || null;
    let paramTruthArgMap = null;
    if (paramTruth && callerFn && callerFn._defs && effectiveArgs && instr && Array.isArray(instr.args)) {
      const spreadList = (instr.spreadAt && instr.spreadAt.length > 0)
        ? instr.spreadAt
        : ((instr.spreadIndices && instr.spreadIndices.length > 0) ? instr.spreadIndices : null);
      if (!spreadList) {
        for (let pi = 0; pi < paramTruth.length && pi < instr.args.length; pi++) {
          const t = paramTruth[pi];
          if ((t === true || t === false) && instr.args[pi] != null &&
              D.getReg(state, instr.args[pi]) === effectiveArgs[pi]) {
            if (!paramTruthArgMap) paramTruthArgMap = new Map();
            paramTruthArgMap.set(pi, { reg: instr.args[pi] });
          }
        }
      } else {
        const spreadSet = new Set(spreadList);
        const curRest = ctx._currentRestEntry || null;
        let effIdx = 0;
        for (let ai = 0; ai < instr.args.length; ai++) {
          const argReg = instr.args[ai];
          if (!spreadSet.has(ai)) {
            const t = paramTruth[effIdx];
            if ((t === true || t === false) && argReg != null &&
                D.getReg(state, argReg) === effectiveArgs[effIdx]) {
              if (!paramTruthArgMap) paramTruthArgMap = new Map();
              paramTruthArgMap.set(effIdx, { reg: argReg });
            }
            effIdx++;
          } else {
            const sv = argReg != null ? D.getReg(state, argReg) : null;
            if (!sv || sv.kind !== D.V.OBJECT || !sv.objId) break;
            const sc = D.overlayGet(state.heap, sv.objId);
            if (!sc || sc.kind !== 'Array' || sc.isSummary || !sc.fields ||
                !sc.fields.length || sc.fields.length.kind !== D.V.CONCRETE ||
                typeof sc.fields.length.value !== 'number' ||
                D.cellMeta(sc, 'widened') || D.cellMeta(sc, 'any') ||
                (sc.maybeAbsentFields && sc.maybeAbsentFields.size > 0)) {
              break;
            }
            const slen = sc.fields.length.value;
            const isUntouchedRest = !!(curRest && curRest.objId === sv.objId && curRest.cell === sc);
            if (isUntouchedRest) {
              for (let k = 0; k < slen; k++) {
                const t = paramTruth[effIdx + k];
                if ((t === true || t === false) && sc.fields[String(k)] === effectiveArgs[effIdx + k]) {
                  if (!paramTruthArgMap) paramTruthArgMap = new Map();
                  paramTruthArgMap.set(effIdx + k, { spreadObjId: sv.objId, spreadIndex: k });
                }
              }
            }
            effIdx += slen;
          }
        }
      }
    }
    const hasParamTruthPostCond = !!(paramTruthArgMap && paramTruthArgMap.size > 0);
    // Adopt the callee's heap writes so method-body side
    // effects on `this` are visible to the caller. We only
    // replace the heap if the callee actually wrote something
    // — if the callee's exit heap is an empty overlay whose
    // parent is the caller's original heap (or a heapClean
    // pure cache hit), there are no new writes and we keep
    // the caller's heap reference unchanged.
    const mayHaveThrownHeap = !!(
      !calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeResult && !calleeResult.alwaysThrows &&
      (calleeResult.mayThrow || hasCalleeThrown) &&
      ((isFpHit && calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
        (calleeResult.thrownHeap && calleeResult.thrownHeap !== state.heap))
    );
    const preCallState = (callerWantsExitSplits || hasStrongerExitPath || hasParamSanPostCond || hasParamTruthPostCond || mayHaveThrownHeap) ? D.freezeState(state) : null;
    const preCallHeap = state.heap;
    if (cacheHit && calleeResult && calleeResult.writtenHeapKeys && ctx._singletonObjIds && ctx._singletonObjIds.size > 0) {
      for (let wi = 0; wi < calleeResult.writtenHeapKeys.length; wi++) {
        const wk = calleeResult.writtenHeapKeys[wi];
        if (D.overlayGetRaw(preCallHeap, wk)) {
          ctx._singletonObjIds.delete(wk);
          if (!ctx._multiAllocObjIds) ctx._multiAllocObjIds = new Set();
          ctx._multiAllocObjIds.add(wk);
        }
      }
    }
    if (calleeResult && !calleeResult.heapClean) {
      if (isFpHit && (calleeResult.writtenPatch || calleeResult.deletedKeys)) {
        let patchedHeap = state.heap;
        if (calleeResult.writtenPatch && calleeResult.writtenPatch.size > 0) {
          patchedHeap = D.overlayMergeMap(patchedHeap, calleeResult.writtenPatch);
        }
        if (calleeResult.deletedKeys) {
          for (let di = 0; di < calleeResult.deletedKeys.length; di++) {
            patchedHeap = D.overlayDelete(patchedHeap, calleeResult.deletedKeys[di]);
          }
        }
        if (patchedHeap !== state.heap) state = D.withHeap(state, patchedHeap);
      } else {
        const calleeExitHeap = calleeResult.exitHeap || (calleeResult.exitState && calleeResult.exitState.heap) || null;
        if (calleeExitHeap && !isEmptyOverlayOver(calleeExitHeap, state.heap)) {
          const nextHeap = parentReadLog !== undefined
            ? D.overlayWithReadLog(calleeExitHeap, parentReadLog)
            : calleeExitHeap;
          state = D.withHeap(state, nextHeap);
        }
      }
    }
    let reboundExitDyn = null;
    if (!calleeFn.isAsync && !calleeFn.isGenerator && calleeResult && !calleeResult.alwaysThrows &&
        calleeResult.exitState && calleeResult.exitState.dynIdx) {
      const exitDyn = rebindDynIdx(calleeResult.exitState.dynIdx, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn);
      if (exitDyn && exitDyn.length > 0) {
        reboundExitDyn = exitDyn;
        for (let di = 0; di < exitDyn.length; di++) {
          state = D.setDynIdx(state, exitDyn[di].key, exitDyn[di].entry);
        }
      }
    }
    // Persist final values of any lexical slots in `calleeFn` that are captured
    // by inner closures, so closures that escape `calleeFn` (UMD/IIFE factories,
    // hoisted functions capturing later declarations, or reassigned bindings)
    // observe the live post-initialization lexical environment on `state.heap`.
    if (calleeResult && calleeResult.envSnapshot) {
      const existingEnv = D.overlayGet(state.heap, calleeEnvCellId);
      const envFields = existingEnv && existingEnv.fields
        ? Object.assign(Object.create(null), existingEnv.fields)
        : Object.create(null);
      for (const sk in calleeResult.envSnapshot) {
        const v = calleeResult.envSnapshot[sk];
        envFields[sk] = envFields[sk] ? D.join(envFields[sk], v) : v;
      }
      const envCell = Object.freeze({
        kind: 'Env',
        fields: Object.freeze(envFields),
        typeName: null,
        origin: loc,
      });
      state = writeHeapCell(state, calleeEnvCellId, envCell);
    }
    const normalPostState = ((hasStrongerExitPath || hasParamSanPostCond || hasParamTruthPostCond || mayHaveThrownHeap) && !callerWantsExitSplits) ? D.freezeState(state) : null;
    // Merge only cells/fields that were actually created or modified along the
    // callee's throw path (relative to `preCallHeap`) so thrown error objects
    // and pre-throw mutations stay visible to enclosing `catch` blocks without
    // reverting strong updates performed along the callee's normal return path.
    // Track `hasThrownHeapWeakening` whenever this merge modifies an existing
    // cell in `normalPostState.heap` so synchronous callers receive a clean
    // normal/throw split rather than letting throw-path state weaken the
    // normal return heap (ECMA-262 §6.2.4 Completion Record separation).
    let hasThrownHeapWeakening = false;
    if (calleeResult && isFpHit && calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) {
      let heapUpdates = null;
      for (const [k, tc] of calleeResult.thrownPatch) {
        if (!tc) continue;
        const pc = D.overlayGet(preCallHeap, k);
        if (tc === pc) continue;
        const sc = D.overlayGet(state.heap, k);
        if (tc === sc) continue;
        if (!pc || !sc) {
          const merged = sc ? D.joinObject(sc, tc) : tc;
          if (merged !== sc) {
            if (sc) hasThrownHeapWeakening = true;
            if (!heapUpdates) heapUpdates = new Map();
            heapUpdates.set(k, merged);
          }
          continue;
        }
        if (!tc.fields) continue;
        let nf = null;
        for (const f in tc.fields) {
          const tv = tc.fields[f];
          const sv = sc.fields ? sc.fields[f] : undefined;
          if (tv === sv) continue;
          const pv = pc.fields ? pc.fields[f] : undefined;
          if (tv === pv || (tv && pv && D.equals(tv, pv))) continue;
          const jv = (sv && tv) ? D.join(sv, tv, ctx.typeDB) : (tv || sv);
          if (jv !== sv) {
            if (!nf) nf = Object.assign(Object.create(null), sc.fields || null);
            nf[f] = jv;
          }
        }
        if (nf) {
          hasThrownHeapWeakening = true;
          const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
          if (!heapUpdates) heapUpdates = new Map();
          heapUpdates.set(k, updated);
        }
      }
      if (heapUpdates) state = D.withHeap(state, D.overlayMergeMap(state.heap, heapUpdates));
    } else if (calleeResult && calleeResult.thrownHeap &&
        calleeResult.thrownHeap !== state.heap &&
        !isEmptyOverlayOver(calleeResult.thrownHeap, preCallHeap)) {
      const tDelta = D.overlaysDelta(calleeResult.thrownHeap, preCallHeap);
      let heapUpdates = null;
      for (const k of tDelta.keys) {
        const tc = D.overlayGet(calleeResult.thrownHeap, k);
        if (!tc) continue;
        const pc = D.overlayGet(preCallHeap, k);
        if (tc === pc) continue;
        const sc = D.overlayGet(state.heap, k);
        if (tc === sc) continue;
        if (!pc || !sc) {
          const merged = sc ? D.joinObject(sc, tc) : tc;
          if (merged !== sc) {
            if (sc) hasThrownHeapWeakening = true;
            if (!heapUpdates) heapUpdates = new Map();
            heapUpdates.set(k, merged);
          }
          continue;
        }
        if (!tc.fields) continue;
        let nf = null;
        for (const f in tc.fields) {
          const tv = tc.fields[f];
          const sv = sc.fields ? sc.fields[f] : undefined;
          if (tv === sv) continue;
          const pv = pc.fields ? pc.fields[f] : undefined;
          if (tv === pv || (tv && pv && D.equals(tv, pv))) continue;
          const jv = (sv && tv) ? D.join(sv, tv, ctx.typeDB) : (tv || sv);
          if (jv !== sv) {
            if (!nf) nf = Object.assign(Object.create(null), sc.fields || null);
            nf[f] = jv;
          }
        }
        if (nf) {
          hasThrownHeapWeakening = true;
          const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
          if (!heapUpdates) heapUpdates = new Map();
          heapUpdates.set(k, updated);
        }
      }
      if (heapUpdates) state = D.withHeap(state, D.overlayMergeMap(state.heap, heapUpdates));
    }

    // Generator functions return an iterable Generator object carrying all
    // yielded (and `yield*`-delegated) values, its exact step cursor, and its
    // return value; `ctx._generatorMeta` retains invocation context so two-way
    // `gen.next(arg)` / `gen.throw(err)` can re-walk with consumer-supplied values.
    if (calleeFn.isGenerator) {
      let genRet = (calleeResult && calleeResult.returnValue) || null;
      if (!genRet && calleeFn.returns && calleeFn.returns.length > 0 && calleeResult && calleeResult.exitState) {
        for (const retReg of calleeFn.returns) {
          const v = D.getReg(calleeResult.exitState, retReg);
          if (v) genRet = genRet ? D.join(genRet, v) : v;
        }
      }
      const genId = siteObjId(ctx, state, instr, 'gen');
      const gEntries = Object.create(null);
      const items = genYieldBag ? genYieldBag.items : [];
      for (let i = 0; i < items.length; i++) {
        gEntries[String(i)] = items[i];
      }
      const gMeta = Object.create(null);
      gMeta.genCursor = D.concrete(0, 'number', loc);
      if (genRet && genRet.kind !== D.V.BOTTOM) gMeta.genReturn = genRet;
      // The body runs when the generator is CONSUMED, so what it throws
      // surfaces at `next()` / `for…of` / spread, not at this call.
      const genThrown = calleeResult && calleeResult.thrownValue;
      if (genThrown && genThrown.kind !== D.V.BOTTOM) gMeta.genThrown = genThrown;
      if (genYieldBag && !genYieldBag.exact) {
        gMeta.widened = D.concrete(true, 'boolean', loc);
      }
      const genCellObj = {
        kind: 'Generator',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze(gMeta),
        typeName: 'Generator',
        origin: loc,
      };
      if (items.length > 0) genCellObj.entries = Object.freeze(gEntries);
      state = writeHeapCell(state, genId, Object.freeze(genCellObj));
      if (!ctx._generatorMeta) ctx._generatorMeta = new Map();
      ctx._generatorMeta.set(genId, {
        callee: calleeVariant,
        calleeFn,
        thisValue: thisValue || D.concrete(undefined, undefined, loc),
        args: effectiveArgs ? effectiveArgs.slice() : [],
        nextArg: null,
        throwArg: null,
        loc,
      });
      return { state, value: D.objectRef(genId, 'Generator', loc) };
    }

    // Pull the return value from the callee's exit state.
    // `fn.returns` is the list of registers that flow into
    // explicit `return` statements; their values from the
    // exit state are joined to produce the call's result.
    // If the function has no explicit returns (only the
    // implicit `return undefined`), fn.returns may be empty
    // or contain the synthesized undef register — either way,
    // we fall back to `undefined`.
    let returnValue = (calleeResult && calleeResult.returnValue) || null;
    if (cacheHit && returnValue && ((returnValue.labels && returnValue.labels.size > 0) ||
        (returnValue.assumptionIds && returnValue.assumptionIds.length > 0))) {
      // Preserve caller-side assumptionIds carried by arguments/`this` that were
      // excluded from `cacheArgsFp` so assumption provenance chains stay sound.
      const extraIds = [];
      const seenRetIds = new Set(returnValue.assumptionIds || []);
      const scanValIds = (v) => {
        if (!v) return;
        if (v.assumptionIds) {
          for (let i = 0; i < v.assumptionIds.length; i++) {
            const id = v.assumptionIds[i];
            if (!seenRetIds.has(id)) { seenRetIds.add(id); extraIds.push(id); }
          }
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let vi = 0; vi < v.variants.length; vi++) scanValIds(v.variants[vi]);
        }
      };
      if (thisValue) scanValIds(thisValue);
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) scanValIds(effectiveArgs[ai]);
      }
      if (extraIds.length > 0) {
        returnValue = D.withAssumptionIds(returnValue, (returnValue.assumptionIds || []).concat(extraIds));
      }
    }
    if (!returnValue && calleeFn.returns && calleeFn.returns.length > 0 && calleeResult.exitState) {
      for (const retReg of calleeFn.returns) {
        const v = D.getReg(calleeResult.exitState, retReg);
        if (v) {
          returnValue = returnValue ? D.join(returnValue, v) : v;
        }
      }
    }
    const thrownValue = (calleeResult && calleeResult.thrownValue) || null;
    const alwaysThrows = !!(calleeResult && calleeResult.alwaysThrows);
    const calleeMayThrow = !!(calleeResult && calleeResult.mayThrow);
    // An async function returns a Promise: `resolutionValue` carries what
    // the body returned and `rejectionValue` carries any uncaught `throw`.
    // A synchronous function propagates its uncaught `thrownValue` into
    // `state.throws.pending` so an enclosing try/catch handler binds it.
    if (calleeFn.isAsync && (returnValue || thrownValue)) {
      const adopted = (!alwaysThrows && !thrownValue)
        ? await promiseResolvedWith(ctx, state, instr, returnValue, loc, 'athn')
        : null;
      if (adopted) {
        state = adopted.state;
        returnValue = adopted.value;
      } else {
        returnValue = wrapPromiseValue(alwaysThrows ? null : returnValue, loc, thrownValue);
      }
    } else if (!calleeFn.isAsync && alwaysThrows && thrownValue && thrownValue.kind !== D.V.BOTTOM) {
      state = markDefiniteThrow(ctx, state, thrownValue, loc);
    } else if (!calleeFn.isAsync && thrownValue && thrownValue.kind !== D.V.BOTTOM) {
      state = D.addPendingThrown(state, thrownValue);
    } else if (!calleeFn.isAsync && calleeMayThrow) {
      state = markMayThrow(state);
    }
    if (!returnValue) {
      returnValue = D.concrete(undefined, undefined, loc);
    }
    markEscapedArgsValue(ctx, returnValue, true);
    if (thrownValue) markEscapedArgsValue(ctx, thrownValue, true);
    if (cacheHit && callerWantsExitSplits && preCallState &&
        calleeResult && Array.isArray(calleeResult.splitSummaries) &&
        calleeResult.splitSummaries.length >= 2) {
      const replayedSplits = [];
      const canBindArgs = !!(instr && Array.isArray(instr.args) &&
        !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
        effectiveArgs && calleeFn.params && calleeFn.params.length > 0);
      const callerDefs = callerFn && callerFn._defs;
      const callerExtraIds = [];
      const seenCallerIds = new Set();
      const collectCallerIds = (v) => {
        if (!v) return;
        if (v.assumptionIds) {
          for (let i = 0; i < v.assumptionIds.length; i++) {
            const id = v.assumptionIds[i];
            if (!seenCallerIds.has(id)) { seenCallerIds.add(id); callerExtraIds.push(id); }
          }
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let vi = 0; vi < v.variants.length; vi++) collectCallerIds(v.variants[vi]);
        }
      };
      if (thisValue) collectCallerIds(thisValue);
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) collectCallerIds(effectiveArgs[ai]);
      }
      const attachCallerIds = (v) => {
        if (!v || callerExtraIds.length === 0) return v;
        if (!((v.labels && v.labels.size > 0) || (v.assumptionIds && v.assumptionIds.length > 0))) return v;
        const have = new Set(v.assumptionIds || []);
        const add = [];
        for (let i = 0; i < callerExtraIds.length; i++) {
          if (!have.has(callerExtraIds[i])) add.push(callerExtraIds[i]);
        }
        return add.length > 0 ? D.withAssumptionIds(v, (v.assumptionIds || []).concat(add)) : v;
      };
      for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
        const sb = calleeResult.splitSummaries[bi];
        let bPath;
        if (sb.hasCleanDelta) {
          if (parentBranchTestSyms && sb.pathDelta && sb.pathDelta.sorts) {
            for (const sn in sb.pathDelta.sorts) parentBranchTestSyms.add(sn);
          }
          bPath = sb.pathDelta
            ? (callerPath ? SMT.mkAnd(callerPath, sb.pathDelta) : sb.pathDelta)
            : callerPath;
        } else {
          ctx._sinkObsSeq = (ctx._sinkObsSeq || 0) + 1;
          bPath = sb.absPath;
        }
        if (bPath && bPath.value && bPath.value.kind === 'bool') {
          if (bPath.value.val === false) {
            if (callerPath !== null) {
              ctx._pathPrunedSeq = (ctx._pathPrunedSeq || 0) + 1;
              if (callerPath.incompatible || (sb.pathDelta && sb.pathDelta.incompatible)) {
                ctx._sinkObsSeq = (ctx._sinkObsSeq || 0) + 1;
              }
            }
            continue;
          }
          if (bPath.value.val === true) bPath = null;
        }
        if (bPath && bPath !== callerPath && ctx.solverCheckPathSat &&
            SMT.hasSym(bPath) && !bPath.incompatible && !SMT.tryWitnessSat(bPath)) {
          const verdict = await ctx.solverCheckPathSat(bPath);
          if (verdict === 'unsat') {
            if (callerPath !== null) {
              ctx._pathPrunedSeq = (ctx._pathPrunedSeq || 0) + 1;
              if (callerPath.incompatible || (sb.pathDelta && sb.pathDelta.incompatible)) {
                ctx._sinkObsSeq = (ctx._sinkObsSeq || 0) + 1;
              }
            }
            continue;
          }
        }
        let vs = preCallState;
        if ((sb.writtenPatch && sb.writtenPatch.size > 0) || (sb.deletedKeys && sb.deletedKeys.length > 0)) {
          let nextVh = D.overlayWithoutReadLog(vs.heap);
          if (sb.writtenPatch && sb.writtenPatch.size > 0) {
            nextVh = D.overlayMergeMap(nextVh, sb.writtenPatch);
          }
          if (sb.deletedKeys && sb.deletedKeys.length > 0) {
            for (let di = 0; di < sb.deletedKeys.length; di++) {
              nextVh = D.overlaySet(nextVh, sb.deletedKeys[di], undefined);
            }
          }
          if (parentReadLog !== undefined) nextVh = D.overlayWithReadLog(nextVh, parentReadLog);
          vs = D.withHeap(vs, nextVh);
        }
        if (bPath !== vs.path) vs = D.withPath(vs, bPath);
        if (canBindArgs && sb.paramNarrowings && sb.paramNarrowings.length > 0) {
          for (let ni = 0; ni < sb.paramNarrowings.length; ni++) {
            const { pi, val } = sb.paramNarrowings[ni];
            if (pi >= instr.args.length) continue;
            const argReg = instr.args[pi];
            if (argReg == null) continue;
            const origArg = effectiveArgs[pi];
            if (!origArg || D.getReg(preCallState, argReg) !== origArg) continue;
            if (isValidParamNarrowing(val, origArg, preCallState.heap, ctx.typeDB)) {
              let nv = val;
              if (origArg.assumptionIds && origArg.assumptionIds.length > 0) {
                const have = new Set(nv.assumptionIds || []);
                const add = origArg.assumptionIds.filter(id => !have.has(id));
                if (add.length > 0) nv = D.withAssumptionIds(nv, (nv.assumptionIds || []).concat(add));
              }
              vs = D.setReg(vs, argReg, nv);
              if (callerDefs) {
                vs = refineClosureCellIfRead(vs, callerDefs, argReg, nv);
                if (nv.sanitizedFor && nv.sanitizedFor.size > 0) {
                  vs = refineImplicitProtoKeyReads(vs, callerDefs, argReg, nv.sanitizedFor);
                }
              }
            }
          }
        }
        if (!calleeFn.isAsync) {
          if (thrownValue && thrownValue.kind !== D.V.BOTTOM) {
            vs = D.addPendingThrown(vs, thrownValue);
          } else if (calleeMayThrow) {
            vs = markMayThrow(vs);
          }
        }
        const bVal = attachCallerIds(sb.value || D.concrete(undefined, undefined, loc));
        markEscapedArgsValue(ctx, bVal, true);
        replayedSplits.push({ state: vs, value: bVal, param0: sb.param0 });
      }
      if (replayedSplits.length >= 2) {
        return { state, value: returnValue, splitOutputs: replayedSplits };
      }
      if (replayedSplits.length === 1) {
        return { state: replayedSplits[0].state, value: replayedSplits[0].value };
      }
    }
    if (callerWantsExitSplits && preCallState &&
        calleeResult && Array.isArray(calleeResult.exitVariants) &&
        Array.isArray(calleeResult.exitVariantReturns) &&
        calleeResult.exitVariants.length === calleeResult.exitVariantReturns.length) {
      const splitOutputs = [];
      const splitBucketMap = new Map();
      const capturedKeys = calleeFn._finalSlotRegs ? getCapturedSlotKeySet(ctx) : null;
      const splitDiscKeyFor = (ev, vs, vv, evDyn, splitParam0) => {
        let retKey;
        if (!vv || vv.kind === D.V.BOTTOM) {
          retKey = 'B';
        } else if (vv.kind === D.V.CONCRETE) {
          retKey = 'C:' + typeof vv.value + ':' + String(vv.value);
        } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
          retKey = 'O:' + vv.values.map(x => typeof x + ':' + String(x)).sort().join(',');
        } else if (vv.kind === D.V.OBJECT && vv.objId && ev.heap) {
          const rc = D.overlayGet(ev.heap, vv.objId);
          if (rc && rc.kind === 'Array') {
            const lv = rc.fields && rc.fields.length;
            retKey = 'A:' + (lv && lv.kind === D.V.CONCRETE && lv.value === 0 ? '0' : 'nz');
          } else {
            retKey = 'R:' + vv.objId;
          }
        } else if (vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD) {
          retKey = 'F:' + D.valueFingerprint(vv, true);
        } else {
          retKey = 'V:' + String(D.truthiness(vv)) + ':' + (vv.typeName || vv.kind);
        }
        const retLbl = (vv && vv.labels && vv.labels.size > 0) ? Array.from(vv.labels).sort().join(',') : '';
        const retSan = (vv && vv.sanitizedFor && vv.sanitizedFor.size > 0) ? Array.from(vv.sanitizedFor).sort().join(',') : '';
        const retForm = (vv && vv.formula && vv.formula.expr) ? vv.formula.expr : '';
        let pKey = '';
        if (calleeFn.params && calleeFn.params.length > 0) {
          for (let pi = 0; pi < calleeFn.params.length; pi++) {
            if (pi === calleeFn.restParamIndex) continue;
            const pv = D.getReg(ev, calleeFn.params[pi]);
            const pLbl = (pv && pv.labels && pv.labels.size > 0) ? Array.from(pv.labels).sort().join(',') : '';
            const pSan = (pv && pv.sanitizedFor && pv.sanitizedFor.size > 0) ? Array.from(pv.sanitizedFor).sort().join(',') : '';
            if (pLbl || pSan) pKey += '|s' + pi + '=' + pLbl + '/' + pSan;
          }
        }
        if (splitChangedParamIndices && calleeFn.params && splitChangedParamIndices.length > 1) {
          for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
            const pi = splitChangedParamIndices[ci];
            const pv = D.getReg(ev, calleeFn.params[pi]);
            pKey += '|' + pi + '=' + (pv ? paramSplitFp(pv) : '');
          }
        }
        let oKey = '';
        if (splitDiscPropPairs && ev.heap) {
          for (let oi = 0; oi < splitDiscPropPairs.length; oi++) {
            const { oid, k } = splitDiscPropPairs[oi];
            const oc = D.overlayGet(ev.heap, oid);
            const hasK = !!(oc && oc.fields && Object.prototype.hasOwnProperty.call(oc.fields, k));
            const isMa = !!(oc && oc.maybeAbsentFields && oc.maybeAbsentFields.has(k));
            if (hasK && !isMa) {
              const fv = oc.fields[k];
              if (k === 'length' && oc.kind === 'Array') {
                oKey += '|' + oid + '.length=' + (fv && fv.kind === D.V.CONCRETE && fv.value === 0 ? '0' : 'nz');
              } else {
                oKey += '|' + oid + '.' + k + '=' + D.valueFingerprint(fv, true);
              }
            } else {
              oKey += '|' + oid + '.' + k + '=' + (hasK ? '?' : '-');
            }
          }
        }
        let dKey = '';
        if (evDyn && evDyn.length > 0) {
          const dp = new Array(evDyn.length);
          for (let di = 0; di < evDyn.length; di++) {
            dp[di] = evDyn[di].key + '=' + D.valueFingerprint(evDyn[di].entry.val, true);
          }
          dp.sort();
          dKey = dp.join(';');
        }
        const thKey = D.isDefiniteThrow(vs) ? 'DT' : (D.mayThrow(vs) ? 'MT' : 'NT');
        return retKey + '\x01' + retLbl + '\x01' + retSan + '\x01' + retForm +
          '\x01' + pKey + '\x01' + oKey + '\x01' + dKey + '\x01' + thKey;
      };
      for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
        const ev = calleeResult.exitVariants[vi];
        if (!ev) continue;
        let vs = preCallState;
        const rawVh = ev.heap ? D.overlayWithoutReadLog(ev.heap) : null;
        if (rawVh && !isEmptyOverlayOver(rawVh, preCallState.heap)) {
          const nextVh = parentReadLog !== undefined
            ? D.overlayWithReadLog(rawVh, parentReadLog)
            : rawVh;
          vs = D.withHeap(vs, nextVh);
        }
        if (calleeFn._finalSlotRegs) {
          let vEnvSnap = null;
          for (const sk in calleeFn._finalSlotRegs) {
            if (capturedKeys && !capturedKeys.has(sk)) continue;
            const sv = D.getReg(ev, calleeFn._finalSlotRegs[sk]);
            if (sv && sv.kind !== D.V.BOTTOM) {
              if (!vEnvSnap) vEnvSnap = Object.create(null);
              vEnvSnap[sk] = sv;
            }
          }
          if (vEnvSnap) {
            const existingEnv = D.overlayGet(vs.heap, calleeEnvCellId);
            const envFields = existingEnv && existingEnv.fields
              ? Object.assign(Object.create(null), existingEnv.fields)
              : Object.create(null);
            for (const sk in vEnvSnap) {
              const sv = vEnvSnap[sk];
              envFields[sk] = envFields[sk] ? D.join(envFields[sk], sv) : sv;
            }
            vs = writeHeapCell(vs, calleeEnvCellId, Object.freeze({
              kind: 'Env',
              fields: Object.freeze(envFields),
              typeName: null,
              origin: loc,
            }));
          }
        }
        if (ev.path !== vs.path) {
          vs = D.withPath(vs, ev.path);
        }
        if (calleeFn.params && calleeFn.params.length > 0 && effectiveArgs &&
            instr && Array.isArray(instr.args) &&
            !(instr.spreadIndices && instr.spreadIndices.length > 0)) {
          const callerDefs = callerFn && callerFn._defs;
          for (let pi = 0; pi < calleeFn.params.length && pi < instr.args.length; pi++) {
            if (pi === calleeFn.restParamIndex) continue;
            const argReg = instr.args[pi];
            if (argReg == null) continue;
            const origArg = effectiveArgs[pi];
            if (!origArg || D.getReg(preCallState, argReg) !== origArg) continue;
            const evParam = D.getReg(ev, calleeFn.params[pi]);
            if (isValidParamNarrowing(evParam, origArg, ev.heap, ctx.typeDB)) {
              let nv = evParam;
              if (origArg.assumptionIds && origArg.assumptionIds.length > 0) {
                const have = new Set(nv.assumptionIds || []);
                const add = origArg.assumptionIds.filter(id => !have.has(id));
                if (add.length > 0) nv = D.withAssumptionIds(nv, (nv.assumptionIds || []).concat(add));
              }
              vs = D.setReg(vs, argReg, nv);
              if (callerDefs) {
                vs = refineClosureCellIfRead(vs, callerDefs, argReg, nv);
                if (nv.sanitizedFor && nv.sanitizedFor.size > 0) {
                  vs = refineImplicitProtoKeyReads(vs, callerDefs, argReg, nv.sanitizedFor);
                }
              }
            }
          }
        }
        // Rebind callee `dynIdx` AFTER narrowing caller argument registers so
        // `D.setReg` does not invalidate the newly-rebound `(obj, key)` entries
        // proved by the callee exit variant.
        let evDyn = null;
        if (ev && ev.dynIdx) {
          evDyn = rebindDynIdx(ev.dynIdx, calleeThisDynKey, callerThisDynKey, callerThisDynKey === 'this' ? null : callerThisArgReg, thisObjIdForDyn, paramToCallerDyn);
          if (evDyn && evDyn.length > 0) {
            for (let di = 0; di < evDyn.length; di++) {
              vs = D.setDynIdx(vs, evDyn[di].key, evDyn[di].entry);
            }
          }
        }
        if (!calleeFn.isAsync) {
          if (thrownValue && thrownValue.kind !== D.V.BOTTOM) {
            vs = D.addPendingThrown(vs, thrownValue);
          } else if (calleeMayThrow) {
            vs = markMayThrow(vs);
          }
        }
        const vv = calleeResult.exitVariantReturns[vi] || D.concrete(undefined, undefined, loc);
        markEscapedArgsValue(ctx, vv, true);
        let splitParam0 = null;
        if (!calleeFn.isAsync && !calleeFn.isGenerator &&
            calleeFn.params && calleeFn.params.length > 0 && calleeFn.restParamIndex !== 0 &&
            effectiveArgs && effectiveArgs[0]) {
          const p0 = D.getReg(ev, calleeFn.params[0]);
          const orig0 = effectiveArgs[0];
          const isClosureCellRef = !!(p0 && p0.kind === D.V.OBJECT && p0.objId && ev.heap &&
            D.overlayGet(ev.heap, p0.objId) && D.overlayGet(ev.heap, p0.objId).kind === 'ClosureCell');
          if (p0 && p0.kind !== D.V.BOTTOM && !isClosureCellRef &&
              (D.leq(p0, orig0, ctx.typeDB) || orig0.kind === D.V.TOP ||
               (orig0.kind === D.V.OPAQUE && !orig0.typeName))) {
            splitParam0 = p0;
          }
        }
        const bKey = splitDiscKeyFor(ev, vs, vv, evDyn, splitParam0);
        const existingIdx = splitBucketMap.get(bKey);
        if (existingIdx !== undefined) {
          const prev = splitOutputs[existingIdx];
          prev.state = D.joinStates(prev.state, vs, ctx.typeDB);
          prev.value = D.join(prev.value, vv, ctx.typeDB);
          if (prev.param0 && splitParam0 && prev.param0 !== splitParam0) {
            prev.param0 = D.join(prev.param0, splitParam0, ctx.typeDB);
          } else if (!splitParam0) {
            prev.param0 = null;
          }
        } else {
          splitBucketMap.set(bKey, splitOutputs.length);
          splitOutputs.push({ state: vs, value: vv, param0: splitParam0 });
        }
      }
      if (splitOutputs.length >= 2) {
        return { state, value: returnValue, splitOutputs };
      }
    }
    if ((hasStrongerExitPath || hasParamSanPostCond || hasParamTruthPostCond || hasThrownHeapWeakening) && preCallState && normalPostState) {
      const applyParamAddedSan = (st) => {
        let out = st;
        if (hasParamSanPostCond) {
          for (let pi = 0; pi < paramAddedSan.length && pi < instr.args.length; pi++) {
            const added = paramAddedSan[pi];
            if (!added) continue;
            const argReg = instr.args[pi];
            if (argReg == null || D.getReg(preCallState, argReg) !== effectiveArgs[pi]) continue;
            const curVal = D.getReg(out, argReg);
            if (!curVal || curVal.kind === D.V.BOTTOM) continue;
            const merged = curVal.sanitizedFor && curVal.sanitizedFor.size > 0
              ? D.freezeSet([...curVal.sanitizedFor, ...added])
              : added;
            const sanVal = D.withSanitizedFor(curVal, merged);
            out = D.setReg(out, argReg, sanVal);
            if (callerFn && callerFn._defs) {
              out = refineClosureCellIfRead(out, callerFn._defs, argReg, sanVal);
              out = refineImplicitProtoKeyReads(out, callerFn._defs, argReg, merged);
            }
          }
        }
        if (hasParamTruthPostCond && paramTruthArgMap) {
          const callerDefs = callerFn && callerFn._defs;
          const callerBlocks = callerFn && callerFn.cfg && callerFn.cfg.blocks;
          if (callerDefs) {
            for (const [pi, entry] of paramTruthArgMap) {
              const t = paramTruth[pi];
              if (t !== true && t !== false) continue;
              if (entry.reg != null) {
                if (D.getReg(preCallState, entry.reg) !== effectiveArgs[pi]) continue;
                out = refineForBranch(
                  out, entry.reg, callerDefs, t, ctx.typeDB,
                  out._fromBlock || null, callerBlocks || null, ctx.currentBlockId || null, ctx
                );
              } else if (entry.spreadObjId != null) {
                const preCell = D.overlayGet(preCallState.heap, entry.spreadObjId);
                const curCell = D.overlayGet(out.heap, entry.spreadObjId);
                if (preCell && curCell && curCell === preCell) {
                  const patched = D.cellWithMeta(curCell, 'rt:' + entry.spreadIndex, D.concrete(t, 'boolean', loc));
                  out = D.withHeap(out, D.overlaySet(out.heap, entry.spreadObjId, patched));
                }
              }
            }
          }
        }
        if (reboundExitDyn && reboundExitDyn.length > 0 && out !== st) {
          for (let di = 0; di < reboundExitDyn.length; di++) {
            out = D.setDynIdx(out, reboundExitDyn[di].key, reboundExitDyn[di].entry);
          }
        }
        return out;
      };
      const hasThrow = !!(calleeMayThrow || (thrownValue && thrownValue.kind !== D.V.BOTTOM));
      if (!hasThrow) {
        if (hasStrongerExitPath) state = D.withPath(state, calleeExitPath);
        state = applyParamAddedSan(state);
      } else {
        let normalSplitState = hasStrongerExitPath
          ? D.withPath(normalPostState, calleeExitPath)
          : normalPostState;
        normalSplitState = applyParamAddedSan(normalSplitState);
        let throwSplitState = preCallState;
        if (isFpHit && calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) {
          throwSplitState = D.withHeap(throwSplitState, D.overlayMergeMap(throwSplitState.heap, calleeResult.thrownPatch));
        } else if (calleeResult.thrownHeap && calleeResult.thrownHeap !== preCallHeap &&
            !isEmptyOverlayOver(calleeResult.thrownHeap, preCallHeap)) {
          const nextThHeap = parentReadLog !== undefined
            ? D.overlayWithReadLog(calleeResult.thrownHeap, parentReadLog)
            : calleeResult.thrownHeap;
          throwSplitState = D.withHeap(throwSplitState, nextThHeap);
        }
        const effThrownPath = calleeThrownPath || callerPath || null;
        if (effThrownPath !== throwSplitState.path) {
          throwSplitState = D.withPath(throwSplitState, effThrownPath);
        }
        const effErr = (thrownValue && thrownValue.kind !== D.V.BOTTOM)
          ? thrownValue
          : D.opaque([], 'Error', loc);
        throwSplitState = D.setDefiniteThrow(D.addPendingThrown(throwSplitState, effErr, ctx.typeDB), true);
        return {
          state,
          value: returnValue,
          splitOutputs: [
            { state: normalSplitState, value: returnValue },
            { state: throwSplitState, value: D.bottom() },
          ],
        };
      }
    }
    return { state, value: returnValue };
  }

  // Invoke a dynamic callee Value (used by Function.prototype.call/apply,
  // Array higher-order methods, Promise.then chaining, and Disjunct
  // callee fan-out). Returns `{ state, value }`.
  function objectToStringTagSingle(state, val, db) {
    if (!val) return 'Undefined';
    if (val.typeName === 'Promise' || val._promiseBox || val.resolutionValue !== undefined || val.rejectionValue !== undefined) {
      return 'Promise';
    }
    const target = val;
    if (target.kind === D.V.CONCRETE && target.value === undefined) return 'Undefined';
    if (target.kind === D.V.CONCRETE && target.value === null) return 'Null';
    if (target.kind === D.V.CONCRETE) {
      if (target.value instanceof RegExp ||
          (typeof target.value === 'object' && target.value && typeof target.value.pattern === 'string')) {
        return 'RegExp';
      }
      const tv = typeof target.value;
      if (tv === 'string') return 'String';
      if (tv === 'number') return 'Number';
      if (tv === 'boolean') return 'Boolean';
      if (tv === 'bigint') return 'BigInt';
      return null;
    }
    if (target.kind === D.V.ONE_OF) {
      if (target.typeName === 'string') return 'String';
      if (target.typeName === 'number') return 'Number';
      if (target.typeName === 'boolean') return 'Boolean';
      return null;
    }
    if (target.kind === D.V.INTERVAL) return 'Number';
    if (target.kind === D.V.STR_PATTERN) return 'String';
    if (target.kind === D.V.CLOSURE || target.kind === D.V.BOUND_METHOD || target.boundCall) return 'Function';
    if (target.kind === D.V.KEY_LIST) return 'Array';
    if (target.kind === D.V.OBJECT && target.objId) {
      const c = D.overlayGet(state.heap, target.objId);
      if (!c) return 'Object';
      if (c.kind === 'Proxy') {
        const chain = resolveProxyChain(state, target, null);
        if (chain.targets.length === 1 && !chain.revoked) {
          const pt = chain.targets[0];
          if (pt && (pt.kind === D.V.CLOSURE || pt.kind === D.V.BOUND_METHOD || pt.boundCall)) return 'Function';
          if (pt && pt.kind === D.V.OBJECT && pt.objId) {
            const pc = D.overlayGet(state.heap, pt.objId);
            if (pc && (pc.kind === 'Array' || pt.typeName === 'Array')) return 'Array';
            if (pc && pc.kind === 'Class') return 'Function';
          }
        }
        return 'Object';
      }
      if (c.kind === 'Array' || target.typeName === 'Array') return 'Array';
      if (c.kind === 'RegExp' || target.typeName === 'RegExp') return 'RegExp';
      if (c.kind === 'Class') return 'Function';
      if (c.kind === 'TypedArray') return c.typeName || target.typeName || 'Uint8Array';
      if (c.kind === 'ArrayBuffer') return c.typeName === 'SharedArrayBuffer' ? 'SharedArrayBuffer' : 'ArrayBuffer';
      if (c.kind === 'DataView') return 'DataView';
      if (c.kind === 'Arguments') return 'Arguments';
      if (c.kind === 'Map' || c.kind === 'Set' || c.kind === 'Date' || c.kind === 'Error' ||
          c.kind === 'WeakMap' || c.kind === 'WeakSet' || c.kind === 'WeakRef' ||
          c.kind === 'Generator' || c.kind === 'Iterator' || c.kind === 'URL' || c.kind === 'URLSearchParams' ||
          c.kind === 'Headers' || c.kind === 'FormData' || c.kind === 'Request' ||
          c.kind === 'Response' || c.kind === 'AbortController' || c.kind === 'AbortSignal' ||
          c.kind === 'MessagePort' || c.kind === 'BroadcastChannel' || c.kind === 'TrustedTypePolicy') {
        return c.kind;
      }
      if (c.kind === 'Blob') return c.typeName === 'File' ? 'File' : 'Blob';
      if (c.kind === 'Event') return c.typeName || 'Event';
      return 'Object';
    }
    if (target.kind === D.V.OPAQUE && target.typeName) {
      if (target.jsonDecoded || target.jsonOrProto || target.typeName === 'Object') return null;
      if (target.typeName === 'String') return 'String';
      if (target.typeName === 'Boolean') return 'Boolean';
      if (target.typeName === 'Number') return 'Number';
      if (target.typeName === 'BigInt') return 'BigInt';
      if (target.typeName === 'Symbol') return 'Symbol';
      if (target.typeName === 'Function') return 'Function';
      if (target.typeName === 'Document') return 'HTMLDocument';
      if (db && dbType(db, target.typeName)) {
        const td = dbType(db, target.typeName);
        if (td && (td.call || td.construct)) return 'Function';
        if (td && td.builtinName) return td.builtinName;
        return target.typeName;
      }
    }
    return null;
  }

  function objectToStringTag(state, val, db) {
    if (val && val.kind === D.V.DISJUNCT && Array.isArray(val.variants) && val.variants.length > 0) {
      let common = null;
      for (let i = 0; i < val.variants.length; i++) {
        const t = objectToStringTagSingle(state, val.variants[i], db);
        if (!t) return null;
        if (common === null) common = t;
        else if (common !== t) return null;
      }
      return common;
    }
    return objectToStringTagSingle(state, val, db);
  }

  async function dispatchBuiltinBoundMethod(ctx, state, instr, effCallee, effThis, effArgs, loc) {
    if (!effCallee || effCallee.kind !== D.V.BOUND_METHOD) return null;
    if (effCallee.namespaceName && effCallee.methodName) {
      const nsRecv = D.opaque([], effCallee.ownerType, loc);
      const nsInstr = {
        _id: instr._id,
        calleeName: null,
        methodName: effCallee.methodName,
        args: (instr && Array.isArray(instr.args)) ? instr.args : [],
        spreadAt: (instr && instr.spreadAt) || null,
        spreadIndices: (instr && instr.spreadIndices) || null,
      };
      const res = await applyBuiltinMethodCall(ctx, state, nsInstr, nsRecv, effArgs, loc, effCallee);
      if (res) return res;
      return null;
    }
    if (effCallee.ownerType === 'Function' && effCallee.methodName === 'toString') {
      const target = unwrapPromiseValue(effThis);
      const bn = TDB.builtinNameOf(ctx.typeDB, target);
      if (bn) {
        return { state, value: D.concrete('function ' + bn + '() { [native code] }', 'string', loc) };
      }
      if (target && target.kind === D.V.BOUND_METHOD && target.methodName) {
        return { state, value: D.concrete('function ' + target.methodName + '() { [native code] }', 'string', loc) };
      }
      return { state, value: D.opaque([], 'String', loc) };
    }
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'toString') {
      const vars = D.disjunctVariants(effThis);
      let acc = null;
      let allKnown = vars.length > 0;
      for (let i = 0; i < vars.length; i++) {
        const vr = vars[i];
        let customTagVal = null;
        if (vr && vr.kind === D.V.OBJECT && vr.objId) {
          const vc = D.overlayGet(state.heap, vr.objId);
          if (vc && vc.kind === 'Proxy') {
            const chain = resolveProxyChain(state, vr, 'get');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            }
            if (chain.revoked) state = markMayThrow(state);
            const symKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: 'toStringTag' }));
            for (let ti = 0; ti < chain.traps.length; ti++) {
              const tr = chain.traps[ti];
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, symKey, vr], loc);
              state = r.state;
              if (r.value && r.value.kind !== D.V.BOTTOM) {
                customTagVal = customTagVal ? D.join(customTagVal, r.value, ctx.typeDB) : r.value;
              }
            }
            for (let ti = 0; ti < chain.targets.length; ti++) {
              const tv = propLookupForVariant(ctx, state, chain.targets[ti], { propName: 'toStringTag', propKind: 'symbol' }, loc);
              if (tv && tv.kind !== D.V.BOTTOM) {
                customTagVal = customTagVal ? D.join(customTagVal, tv, ctx.typeDB) : tv;
              }
            }
          } else {
            customTagVal = propLookupForVariant(ctx, state, vr, { propName: 'toStringTag', propKind: 'symbol' }, loc);
          }
        }
        if (customTagVal && customTagVal.kind === D.V.CONCRETE && typeof customTagVal.value === 'string') {
          let v = D.concrete('[object ' + customTagVal.value + ']', 'string', loc, customTagVal.labels);
          if (customTagVal.assumptionIds && customTagVal.assumptionIds.length > 0) {
            v = D.withAssumptionIds(v, customTagVal.assumptionIds);
          }
          acc = acc ? D.join(acc, v) : v;
          continue;
        }
        if (customTagVal && (customTagVal.typeName === 'String' || customTagVal.kind === D.V.STR_PATTERN ||
            (customTagVal.kind === D.V.ONE_OF && customTagVal.typeName === 'string'))) {
          const v = D.opaque(customTagVal.assumptionIds || [], 'String', loc, customTagVal.labels);
          acc = acc ? D.join(acc, v) : v;
          continue;
        }
        const tag = objectToStringTag(state, vr, ctx.typeDB);
        if (tag) {
          const v = D.concrete('[object ' + tag + ']', 'string', loc);
          acc = acc ? D.join(acc, v) : v;
          continue;
        }
        if (vr && vr.kind === D.V.OPAQUE && (vr.jsonDecoded || vr.jsonOrProto) && !(ctx && ctx._opaqueMetaMutated)) {
          const protoHasToStringTag = (pid) => {
            const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
            if (!pc) return false;
            if (pc.symbols && Object.prototype.hasOwnProperty.call(pc.symbols, 'toStringTag')) return true;
            if (D.cellMeta(pc, 'anySymbol')) return true;
            return false;
          };
          const objTagClean = !protoHasToStringTag('builtin:Object.prototype') &&
            !protoHasToStringTag('builtin:Array.prototype');
          if (vr.typeName === 'Array' && objTagClean) {
            const v = D.concrete('[object Array]', 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            continue;
          }
          if (vr.typeName === 'Object' && objTagClean) {
            const v = vr.notArray
              ? D.concrete('[object Object]', 'string', loc)
              : D.oneOf(['[object Object]', '[object Array]'], 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            continue;
          }
          if (vr.jsonOrProto && vr.typeName === 'Function' && objTagClean && !protoHasToStringTag('builtin:Function.prototype')) {
            const v = D.concrete('[object Function]', 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            continue;
          }
          if (!vr.typeName && objTagClean &&
              !protoHasToStringTag('builtin:String.prototype') &&
              !protoHasToStringTag('builtin:Number.prototype') &&
              !protoHasToStringTag('builtin:Boolean.prototype') &&
              (!vr.jsonOrProto || !protoHasToStringTag('builtin:Function.prototype'))) {
            const baseTags = vr.jsonDecoded
              ? ['[object Object]', '[object Array]', '[object String]', '[object Number]', '[object Boolean]', '[object Null]']
              : ['[object Object]', '[object Array]', '[object Function]', '[object String]', '[object Number]', '[object Boolean]', '[object Null]', '[object Undefined]'];
            const tags = vr.notArray ? baseTags.filter(t => t !== '[object Array]') : baseTags;
            const v = D.oneOf(tags, 'string', loc);
            acc = acc ? D.join(acc, v) : v;
            continue;
          }
        }
        allKnown = false;
        break;
      }
      if (allKnown && acc) {
        return { state, value: acc };
      }
      return { state, value: D.opaque([], 'String', loc) };
    }
    // `Object.prototype.valueOf` returns its receiver unchanged.
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'valueOf' && effThis) {
      const recv = unwrapPromiseValue(effThis);
      if (recv && recv.kind !== D.V.BOTTOM &&
          !(recv.kind === D.V.CONCRETE && (recv.value === null || recv.value === undefined))) {
        return { state, value: recv };
      }
    }
    if (effCallee.ownerType === 'Object' && effCallee.methodName === 'hasOwnProperty') {
      const recv = unwrapPromiseValue(effThis);
      const rc = (recv && recv.kind === D.V.OBJECT && recv.objId) ? D.overlayGet(state.heap, recv.objId) : null;
      if (!(rc && rc.kind === 'Proxy')) {
        const res = evalObjectHasKey(state, effThis, effArgs[0], false, loc, ctx.typeDB);
        if (res) return { state, value: res };
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
    }
    // Any other detached prototype method (`Array.prototype.slice.call(x)`,
    // `String.prototype.trim.call(s)`, `Number.prototype.toFixed.call(n, 2)`,
    // `Function.prototype.bind.call(fn, thisArg)`):
    // run the receiver-typed built-in model with the explicit `this`.
    if (effThis && effCallee.methodName &&
        (effCallee.ownerType !== 'Function' ||
         effCallee.methodName === 'call' ||
         effCallee.methodName === 'apply' ||
         effCallee.methodName === 'bind')) {
      const detachedInstr = {
        _id: instr._id,
        calleeName: null,
        methodName: effCallee.methodName,
        args: [],
        spreadAt: null,
      };
      // An Array method borrowed for an array-LIKE object
      // (`[].slice.call({0: x, length: 1})`) reads `length` and the
      // index properties: run the Array model on that view.
      if (effCallee.ownerType === 'Array') {
        const view = arrayLikeView(ctx, state, detachedInstr, effThis, loc);
        if (view) {
          const vRes = await applyBuiltinMethodCall(ctx, view.state, detachedInstr, view.value, effArgs, loc, effCallee);
          if (vRes) return vRes;
        }
      }
      const bmRes = await applyBuiltinMethodCall(ctx, state, detachedInstr, effThis, effArgs, loc, effCallee);
      if (bmRes) return bmRes;
    }
    return null;
  }

  // arrayLikeView — the Array an Array.prototype method sees when its
  // receiver is a plain object with a `length` and index properties.
  // Returns `{ state, value }` (a fresh Array holding the indexed
  // elements; exact when `length` is a known integer, otherwise a
  // widened one), or null when the receiver is not such an object —
  // real arrays, `arguments` and typed collections keep their own models.
  function arrayLikeView(ctx, state, instr, recv, loc) {
    const v = unwrapPromiseValue(recv);
    // A host list (`NodeList`, `HTMLCollection`, `FileList`): unknown
    // length, elements of the type the TypeDB says it iterates.
    if (v && v.kind === D.V.OPAQUE && v.typeName && v.typeName !== 'Array') {
      const elemType = iteratedElementTypeForValue(ctx, v);
      if (!elemType) return null;
      const elem = D.opaque(v.assumptionIds || [], elemType, loc, v.labels);
      const hostRes = allocArrayFromValues(ctx, state, instr, 'alv', [elem], null, loc);
      return { state: hostRes.state, value: hostRes.ref };
    }
    if (!v || v.kind !== D.V.OBJECT || !v.objId) return null;
    const cell = D.overlayGet(state.heap, v.objId);
    if (!cell || !cell.fields ||
        (cell.kind !== 'Object' && cell.kind !== 'object' &&
         cell.kind !== 'Arguments' && cell.kind !== 'TypedArray')) {
      return null;
    }
    if (isArrayCell(v, cell) || cell.fields.length === undefined) return null;
    let bufAny = null;
    if (cell.kind === 'TypedArray' && cell.fields.buffer &&
        cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
      const bc = D.overlayGet(state.heap, cell.fields.buffer.objId);
      if (bc && bc.kind === 'ArrayBuffer') bufAny = D.cellMeta(bc, 'any') || null;
    }
    const lenV = cell.fields.length;
    const exact = (lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' &&
      Number.isInteger(lenV.value) && lenV.value >= 0) ? lenV.value : null;
    const items = [];
    if (exact !== null) {
      for (let i = 0; i < exact; i++) {
        const fv = cell.fields[String(i)];
        if (fv !== undefined) {
          items.push(fv);
        } else if (cell.kind === 'TypedArray') {
          items.push(bufAny || D.cellMeta(cell, 'any') || D.concrete(0, 'number', loc));
        } else {
          items.push(D.concrete(undefined, undefined, loc));
        }
      }
    } else {
      let joined = bufAny;
      for (const k in cell.fields) {
        if (!/^\d+$/.test(k)) continue;
        joined = joined ? D.join(joined, cell.fields[k]) : cell.fields[k];
      }
      const dyn = D.cellMeta(cell, 'any') || D.cellMeta(cell, 'opaqueSource') || null;
      if (dyn) joined = joined ? D.join(joined, dyn) : dyn;
      if (joined) items.push(joined);
    }
    const res = allocArrayFromValues(ctx, state, instr, 'alv', items, exact, loc);
    return { state: res.state, value: res.ref };
  }

  async function invokeCalleeValue(ctx, state, instr, calleeVal, thisVal, args, loc, callOpts) {
    const unwrapped = unwrapPromiseValue(calleeVal);
    if (!unwrapped || unwrapped.kind === D.V.BOTTOM) {
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    if (unwrapped.kind === D.V.DISJUNCT) {
      state = D.freezeState(state);
      const savedInstrThrew = ctx._instrThrew;
      let outState = null;
      let outVal = null;
      let allThrew = unwrapped.variants.length > 0;
      let anyThrew = false;
      for (const variant of unwrapped.variants) {
        ctx._instrThrew = false;
        const r = await invokeCalleeValue(ctx, state, instr, variant, thisVal, args, loc, callOpts);
        const vDefThrew = !!(ctx._instrThrew || D.isDefiniteThrow(r.state));
        if (vDefThrew) anyThrew = true;
        else allThrew = false;
        outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
        if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
      }
      ctx._instrThrew = allThrew ? true : savedInstrThrew;
      if (anyThrew && !allThrew && outState) {
        outState = D.setDefiniteThrow(outState, false);
        outState = D.setMayThrow(outState, true);
      }
      return {
        state: outState || state,
        value: allThrew ? D.bottom() : (outVal || D.concrete(undefined, undefined, loc)),
      };
    }
    const bound = unwrapBoundCall(unwrapped, thisVal, args);
    const effCallee = bound.callee;
    const effThis = bound.thisValue;
    const effArgs = bound.args;
    const fwdCallOpts = (callOpts && effArgs.length === args.length) ? callOpts : null;
    if (effCallee && effCallee._proxyRevokeTarget) {
      state = writeHeapMeta(state, effCallee._proxyRevokeTarget, 'revoked', D.concrete(true, 'boolean', loc));
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    if (effCallee && effCallee.kind === D.V.OBJECT && effCallee.objId) {
      const pCell = D.overlayGet(state.heap, effCallee.objId);
      if (pCell && pCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, effCallee, 'apply');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return { state, value: D.bottom() };
        }
        if (chain.revoked) state = markMayThrow(state);
        state = D.freezeState(state);
        const savedInstrThrew = ctx._instrThrew;
        let outState = null;
        let outVal = null;
        const totalBranches = chain.traps.length + chain.targets.length;
        let allThrew = totalBranches > 0;
        let anyThrew = false;
        for (const tr of chain.traps) {
          ctx._instrThrew = false;
          const argArr = allocArrayFromValues(ctx, state, instr, 'pa', effArgs, effArgs.length, loc);
          const r = await invokeCalleeValue(
            ctx, argArr.state, instr, tr.trap, tr.handler,
            [tr.target, effThis || D.concrete(undefined, undefined, loc), argArr.ref], loc
          );
          const vDefThrew = !!(ctx._instrThrew || D.isDefiniteThrow(r.state));
          if (vDefThrew) anyThrew = true;
          else allThrew = false;
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
        for (const tgt of chain.targets) {
          ctx._instrThrew = false;
          const r = await invokeCalleeValue(ctx, state, instr, tgt, effThis, effArgs, loc);
          const vDefThrew = !!(ctx._instrThrew || D.isDefiniteThrow(r.state));
          if (vDefThrew) anyThrew = true;
          else allThrew = false;
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          if (!vDefThrew && r.value && r.value.kind !== D.V.BOTTOM) {
            outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
          }
        }
        ctx._instrThrew = allThrew ? true : savedInstrThrew;
        if (outState) {
          if (anyThrew && !allThrew) {
            outState = D.setDefiniteThrow(outState, false);
            outState = D.setMayThrow(outState, true);
          }
          return { state: outState, value: allThrew ? D.bottom() : (outVal || D.concrete(undefined, undefined, loc)) };
        }
        const reached = collectReachableHeapTaint(state, effArgs);
        return { state, value: D.opaque(reached.chainIds, null, loc, reached.labels) };
      }
    }
    if (effCallee && (effCallee._promiseResolveToken || effCallee._promiseRejectToken) && ctx._promiseResolveBoxes) {
      const isReject = !effCallee._promiseResolveToken;
      const box = ctx._promiseResolveBoxes.get(effCallee._promiseResolveToken || effCallee._promiseRejectToken);
      if (box) {
        state = await settlePromiseBox(ctx, state, instr, box, isReject,
          effArgs[0] || D.concrete(undefined, undefined, loc), loc);
      }
      return { state, value: D.concrete(undefined, undefined, loc) };
    }
    const syntheticInstr = {
      _id: instr._id,
      calleeName: null,
      methodName: (effCallee && effCallee.kind === D.V.BOUND_METHOD) ? effCallee.methodName : null,
      args: [],
      spreadAt: null,
    };
    maybeEmitSinkFlowForCall(ctx, syntheticInstr, effThis, effArgs, loc, effCallee, false);

    if (effCallee && effCallee.kind === D.V.CLOSURE && effCallee.functionId) {
      const fn = getFunctionById(ctx.module, effCallee.functionId);
      if (fn && fn.cfg) {
        return await invokeUserFunction(ctx, state, instr, effCallee, fn, effThis, effArgs, loc, fwdCallOpts);
      }
    }
    // Detached Object.prototype.toString / hasOwnProperty, Function.prototype.toString,
    // Array.prototype.*, and TypeDB static namespace methods (`Object.getPrototypeOf`, `Array.isArray`, ...).
    if (effCallee && effCallee.kind === D.V.BOUND_METHOD) {
      const bmRes = await dispatchBuiltinBoundMethod(ctx, state, syntheticInstr, effCallee, effThis, effArgs, loc);
      if (bmRes) return bmRes;
    }
    if (effCallee && TDB.builtinNameOf(ctx.typeDB, effCallee)) {
      const gRes = await applyBuiltinMethodCall(ctx, state, syntheticInstr, effThis, effArgs, loc, effCallee);
      if (gRes) {
        if (gRes.threw) {
          const nextSt = markDefiniteThrow(
            ctx, gRes.state, gRes.thrownValue || D.opaque([], 'TypeError', loc), loc
          );
          return { state: nextSt, value: D.bottom() };
        }
        let nextSt = gRes.state;
        if (gRes.mayThrow) nextSt = markMayThrow(nextSt);
        return { state: nextSt, value: gRes.value };
      }
    }
    const tdbRes = resolveCallReturnViaDB(ctx, state, syntheticInstr, effThis, effArgs, loc, effCallee, false);
    if (tdbRes) {
      // A TypeDB-described method reached indirectly
      // (`[].forEach.call(nodeList, fn)`, `el.addEventListener.call(el, …)`)
      // invokes / registers its callback arguments just as a direct call does.
      if (effCallee && effCallee.kind === D.V.BOUND_METHOD && syntheticInstr.methodName) {
        await walkCallbackArgs(ctx, state, syntheticInstr, effThis, effArgs, loc, effCallee);
      }
      const nextState = applyCallWrites(ctx, state, effThis, effArgs, tdbRes.desc, loc);
      return { state: nextState, value: tdbRes.value };
    }
    if (isDefinitelyNotCallable(ctx, state, syntheticInstr, effCallee, effThis)) {
      const nextState = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
      return { state: nextState, value: D.bottom() };
    }
    const reached = collectReachableHeapTaint(state, effThis ? [effThis, ...effArgs] : effArgs);
    // A callee value the analysis cannot see into, invoked indirectly
    // (`f.call(x, v)`, a stored callback): same contract as a direct
    // unresolved call.
    const chain = reached.chainIds.slice();
    const isUnknownCallable = !!(effCallee && (effCallee.kind === D.V.TOP ||
      (effCallee.kind === D.V.OPAQUE && !effCallee.unknownMemberOf &&
       (!effCallee.typeName || effCallee.typeName === 'Function' || effCallee.typeName === 'Object'))));
    if (isUnknownCallable) {
      for (let ai = 0; ai < effArgs.length; ai++) {
        const av = effArgs[ai];
        if (!av) continue;
        const cbTargets = resolveCallableTargets(ctx, state, av, loc, { listenerObject: false }).targets;
        for (const target of cbTargets) {
          await walkCallback(ctx, state, target.closure, loc, null, null, null, null, true, {
            native: target.native,
            thisValue: target.hasBoundThis ? target.thisValue : null,
            boundArgs: target.boundArgs,
          });
        }
      }
      const a = ctx.assumptions.raise(
        REASONS.OPAQUE_CALL,
        'indirect call to an unresolved or unanalysed callee — return value conservatively inherits all argument labels',
        loc,
        { chain: chain.length > 0 ? chain : undefined }
      );
      chain.push(a.id);
      recordCallTaintEscapes(ctx, state, syntheticInstr, loc, effCallee, effThis, effArgs,
        unresolvedCalleeReason(ctx, effCallee), a.id);
    }
    return { state, value: D.opaque(chain, null, loc, reached.labels) };
  }





  return {
    channelKeyForTarget,
    resolveCallableTargets,
    registerChannelListener,
    maybeRegisterOnEventHandler,
    walkCallbackArgs,
    defaultEventTypeFor,
    resolveCaptureValue,
    buildMergedLiveSlots,
    registerCallable,
    registerEntryPoints,
    entryPointValue,
    entryPointLoc,
    registerEntryCallable,
    registerEntryClass,
    clearThrowRegs,
    walkCallback,
    refineEventParam,
    buildCallbackInitState,
    callbackFirstArg,
    callbackRuntimeArgs,
    walkRegisteredCallback,
    buildArgsFingerprint,
    heapIdentityTag,
    isEmptyOverlayOver,
    resolveUserFunctionByName,
    unwrapBoundCall,
    wrapPromiseValue,
    promiseBoxFor,
    promiseResolverValues,
    withPromiseBox,
    derivedPromiseBox,
    linkPromisePassThrough,
    userThenOf,
    promiseResolvedWith,
    settlePromiseBox,
    promiseBoxFingerprint,
    noteAwaitRead,
    hasStaleAwaitReads,
    promiseBoxRoots,
    invokeAccessor,
    invokeUserFunction,
    objectToStringTagSingle,
    objectToStringTag,
    dispatchBuiltinBoundMethod,
    arrayLikeView,
    invokeCalleeValue,
  };
}

module.exports = { createInterproc };

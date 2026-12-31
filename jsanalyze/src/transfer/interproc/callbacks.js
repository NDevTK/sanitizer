// transfer/interproc/callbacks.js — channel listeners, event handlers,
// closure capture resolution, live-slot frames, entry-point registration,
// and callback execution helpers extracted from transfer/interproc.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const { OP } = require('../../ir.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const { REASONS } = require('../../assumptions.js');
const { pushFrameEnv, popFrameEnv } = require('../frame-env.js');
const { getFunctionById } = require('../primitives.js');
const { addFnCtrlTaint } = require('../../taint-sites.js');
const { profilerRecordOpaqueCall } = require('../../pipeline/context.js');
const { isEventHandlerIdlAttr } = require('../props/helpers.js');

function createCallbackHelpers(deps, hooks) {
  const {
    hasOwn, dbType, dbEvent, mergeLabelSets, unwrapPromiseValue,
    getAnalyseFunction, iteratedElementTypeForValue, getCapturedSlotKeySet,
    currentEnvCellId, markEscapedArgsValue, applyConstructValue,
    recordSourceDelivery, sourceLabelToReason, resolveCallDescriptor,
    isDomMutationType, propLookupForVariant, writeHeapMeta, allocSourceSym,
  } = deps;
  const {
    buildArgsFingerprint, unwrapBoundCall, wrapPromiseValue,
    derivedPromiseBox, settlePromiseBox, invokeCalleeValue,
  } = hooks;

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

  function registerChannelListener(ctx, state, chanInfo, cb, loc, instr, thisValue, eventTarget) {
    if (!chanInfo || !cb || cb.kind !== D.V.CLOSURE || !cb.functionId) return state;
    const evs = ctx.events;
    let list = evs.channelListeners.get(chanInfo.key);
    if (!list) { list = []; evs.channelListeners.set(chanInfo.key, list); }
    if (!list.some(item => item.cb.functionId === cb.functionId && item.ownerObjId === chanInfo.ownerObjId)) {
      list.push({
        cb,
        loc,
        instr: instr || null,
        thisValue: thisValue || null,
        eventTarget: eventTarget || null,
        ownerObjId: chanInfo.ownerObjId,
      });
    }
    if (evs.channelMessages.has(chanInfo.key)) {
      const msgs = evs.channelMessages.get(chanInfo.key);
      const calleeName = chanInfo.isBroadcast ? 'BroadcastChannel.onmessage' : 'MessagePort.onmessage';
      const handlerContext = {
        event: 'message',
        registrationSite: loc,
        calleeName,
      };
      for (let mi = 0; mi < msgs.length; mi++) {
        const msg = msgs[mi];
        if (chanInfo.isBroadcast && msg.senderObjId === chanInfo.ownerObjId) continue;
        const fireKey = chanInfo.key + ':' + cb.functionId + ':' + msg.fp;
        if (evs.channelFired.has(fireKey)) continue;
        evs.channelFired.add(fireKey);
        // WHATWG HTML §9.5.3 / §9.4: queued channel messages are delivered
        // asynchronously as event-loop tasks, never synchronously inside
        // listener registration or the onmessage setter.
        walkCallback(
          ctx, state, cb, loc, 'MessageEvent', handlerContext,
          msg.evRef, null, false,
          {
            thisValue: thisValue || null,
            eventTarget: eventTarget || null,
            calleeName,
            channelDelivery: true,
          }
        );
      }
    }
    return state;
  }

  // Register `on*` event handler assignments (e.g. `window.onmessage = fn`,
  // `el.onclick = fn`, `onmessage = fn`) on the callback fixpoint queue.
  // Returns true if at least one closure handler was registered.
  function maybeRegisterOnEventHandler(ctx, state, targetTypeName, propName, val, loc, targetVal) {
    if (!isEventHandlerIdlAttr(ctx, propName)) {
      return false;
    }
    // `el.onclick = f` calls `f` with `this` = `el`. Bound functions
    // and promise resolvers are callable handlers too; an EventListener
    // object is NOT (an `on*` property ignores non-callables).
    const resolvedCb = resolveCallableTargets(ctx, state, val, loc, { listenerObject: false });
    if (resolvedCb.targets.length === 0) {
      if (resolvedCb.unknown && targetTypeName && isDomMutationType(ctx, targetTypeName)) {
        if (ctx.profiler) profilerRecordOpaqueCall(ctx.profiler, loc, 'ON_HANDLER', val);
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
        registerChannelListener(ctx, state, chanInfo, target.closure, loc, null, callOpts.thisValue || targetVal, targetVal || null);
      }
      walkCallback(ctx, state, target.closure, loc, firstParamType, handlerContext, null, null, false, callOpts);
    }
    return true;
  }


  // --- Wave 12b: trace-enrichment recorders -------------------------------
  //
  // Every observation the consumers need flows into a
  // dedicated trace field. Consumers read these arrays via the
  // query.* functions. Records are generic and consumer-
  // agnostic: a single record can serve multiple consumers.




  // WHATWG HTML §4.13.4: `customElements.define(name, constructor, options)`
  // upgrades elements matching `name` by constructing an instance of
  // `constructor` (with `domCell = dom:customElement(<tag>)` so static HTML
  // `dataset` / `getAttribute` reflection works cleanly) and scheduling any
  // defined lifecycle reaction callbacks (`connectedCallback`,
  // `disconnectedCallback`, `adoptedCallback`, `attributeChangedCallback`).
  async function registerCustomElementDefinition(ctx, state, instr, argValues, loc, db) {
    const nameVal = argValues && argValues.length >= 1 ? argValues[0] : null;
    const ctorVal = argValues && argValues.length >= 2 ? argValues[1] : null;
    if (!ctorVal || ctorVal.kind === D.V.BOTTOM) return state;
    const tagLower = (nameVal && nameVal.kind === D.V.CONCRETE &&
      typeof nameVal.value === 'string' && nameVal.value.length > 0)
      ? nameVal.value.toLowerCase()
      : null;
    const domCellId = tagLower ? ('dom:customElement(' + tagLower + ')') : null;
    let curState = state;
    let instVal = null;
    const ctorInstr = {
      op: OP.NEW,
      dest: null,
      args: [],
      calleeName: tagLower || 'CustomElement',
      loc: loc || (instr && instr.loc) || null,
      pos: (instr && instr.pos != null) ? instr.pos : null,
      endPos: (instr && instr.endPos != null) ? instr.endPos : null,
      liveBindings: (instr && instr.liveBindings) || null,
    };
    let cRes = applyConstructValue(ctx, curState, ctorInstr, ctorVal, [], loc);
    if (cRes && typeof cRes.then === 'function') cRes = await cRes;
    if (cRes && cRes.state) curState = cRes.state;
    const cVal = (cRes && cRes.value !== undefined) ? cRes.value : null;
    if (cVal && cVal.kind !== D.V.BOTTOM) {
      instVal = cVal;
    } else {
      instVal = D.opaque([], 'HTMLElement', loc);
    }
    if (domCellId && instVal) {
      const ivs = D.disjunctVariants(instVal);
      let rebuilt = null;
      let changedInst = false;
      for (let i = 0; i < ivs.length; i++) {
        let v = ivs[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.OBJECT && v.objId) {
          curState = writeHeapMeta(curState, v.objId, 'domCell', D.concrete(domCellId, 'string', loc));
        } else if (v.kind === D.V.OPAQUE && !v.domCell) {
          v = D.withDomCell(v, domCellId);
          changedInst = true;
        }
        rebuilt = rebuilt ? D.join(rebuilt, v, db) : v;
      }
      if (changedInst && rebuilt) instVal = rebuilt;
    }

    // Read static `ctor.observedAttributes` array (if concretely populated)
    // to supply precise attribute names to `attributeChangedCallback`.
    let obsAttrVal = null;
    if (ctorVal.kind === D.V.OBJECT || ctorVal.kind === D.V.CLOSURE || ctorVal.kind === D.V.DISJUNCT) {
      const obsProp = propLookupForVariant(ctx, curState, ctorVal, { propName: 'observedAttributes' }, loc);
      if (obsProp && obsProp.kind === D.V.OBJECT && obsProp.objId && curState.heap) {
        const oc = D.overlayGet(curState.heap, obsProp.objId);
        if (oc && oc.fields && !D.cellMeta(oc, 'any') && !D.cellMeta(oc, 'widened')) {
          const lenV = oc.fields.length;
          if (lenV && lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' && lenV.value >= 0) {
            for (let oi = 0; oi < lenV.value; oi++) {
              const ev = oc.fields[String(oi)];
              if (ev && ev.kind !== D.V.BOTTOM) {
                obsAttrVal = obsAttrVal ? D.join(obsAttrVal, ev, db) : ev;
              }
            }
          }
        }
      }
    }

    const reactions = ['connectedCallback', 'disconnectedCallback', 'adoptedCallback', 'attributeChangedCallback'];
    for (let ri = 0; ri < reactions.length; ri++) {
      const cbName = reactions[ri];
      let cbVal = null;
      const ivs = D.disjunctVariants(instVal);
      for (let vi = 0; vi < ivs.length; vi++) {
        const iv = ivs[vi];
        if (!iv || iv.kind === D.V.BOTTOM ||
            (iv.kind === D.V.CONCRETE && (iv.value === null || iv.value === undefined))) continue;
        const looked = propLookupForVariant(ctx, curState, iv, { propName: cbName }, loc);
        if (!looked || looked.kind === D.V.BOTTOM ||
            (looked.kind === D.V.CONCRETE && looked.value === undefined)) continue;
        cbVal = cbVal ? D.join(cbVal, looked, db) : looked;
      }
      if (!cbVal) continue;
      const resolvedCb = resolveCallableTargets(ctx, curState, cbVal, loc, { listenerObject: false });
      if (!resolvedCb || !resolvedCb.targets || resolvedCb.targets.length === 0) continue;
      let firstParamType = null;
      let firstParamVal = null;
      let extraArgs = null;
      if (cbName === 'attributeChangedCallback') {
        firstParamType = 'String';
        firstParamVal = obsAttrVal || D.opaque([], 'String', loc);
        const nullableStr = D.disjunct([D.opaque([], 'String', loc), D.concrete(null, 'null', loc)], loc, db);
        extraArgs = [nullableStr, nullableStr];
      }
      const handlerContext = {
        event: 'customElement:' + cbName,
        target: tagLower,
        registrationSite: loc,
        calleeName: 'define',
      };
      for (let ti = 0; ti < resolvedCb.targets.length; ti++) {
        const target = resolvedCb.targets[ti];
        if (!target || !target.closure) continue;
        walkCallback(
          ctx, curState, target.closure, loc,
          firstParamType, handlerContext, firstParamVal, extraArgs, false,
          {
            native: target.native,
            thisValue: target.hasBoundThis ? target.thisValue : instVal,
            boundArgs: target.boundArgs,
            calleeName: cbName,
          }
        );
      }
    }
    return curState;
  }

  // walkCallbackArgs — interprocedural walk of callback
  // arguments to registration APIs (addEventListener, setTimeout,
  // setInterval, requestAnimationFrame, queueMicrotask, customElements.define, etc.).
  //
  // The TypeDB's method descriptor declares `callbackArgs: [N, ...]`
  // listing argument indices that receive a function value the
  // runtime will invoke later, or `customElementDefine: true` for
  // CustomElementRegistry.prototype.define.
  function walkCallbackArgs(ctx, state, instr, thisValue, argValues, loc, callee) {
    const db = ctx.typeDB;
    if (!db) return;
    const thisVariants = thisValue ? D.disjunctVariants(thisValue) : [null];
    let matched = null;
    for (let vi = 0; vi < thisVariants.length; vi++) {
      const tv = thisVariants[vi];
      const resolved = resolveCallDescriptor(db, instr, callee, tv, false);
      const desc = resolved && resolved.desc;
      if (!desc) continue;
      const hasCbArgs = Array.isArray(desc.callbackArgs) && desc.callbackArgs.length > 0;
      if (!hasCbArgs && !desc.customElementDefine) continue;
      if (!matched) matched = [];
      matched.push({ tv, resolved, desc });
    }
    if (!matched) return;
    return walkCallbackArgsMatched(ctx, state, instr, argValues, loc, db, matched);
  }

  function walkCallbackArgsMatched(ctx, state, instr, argValues, loc, db, matched) {
    let curState = state;
    for (let mi = 0; mi < matched.length; mi++) {
      const entry = matched[mi];
      if (entry.desc.customElementDefine) {
        return (async () => {
          for (let j = mi; j < matched.length; j++) {
            const e = matched[j];
            if (e.desc.customElementDefine) {
              curState = await registerCustomElementDefinition(ctx, curState, instr, argValues, loc, db);
            } else {
              walkCallbackArgsMatchedOne(ctx, state, instr, argValues, loc, db, e);
            }
          }
          if (curState !== state) return { state: curState };
        })();
      }
      walkCallbackArgsMatchedOne(ctx, state, instr, argValues, loc, db, entry);
    }
    return undefined;
  }

  function walkCallbackArgsMatchedOne(ctx, state, instr, argValues, loc, db, entry) {
    const { tv, resolved, desc } = entry;
    if (tv && tv.kind === D.V.OPAQUE && tv.domEmpty === true &&
        (resolved.prop === 'forEach' || instr.methodName === 'forEach')) {
      return;
    }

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
      if (skipEmptyLiveForEach) return;

      let typedExtraCbArgs = null;
      if (Array.isArray(desc.callbackParamTypes) && desc.callbackParamTypes.length > 0) {
        if (!firstParamType && !firstParamValue && desc.callbackParamTypes[0] &&
            dbType(db, desc.callbackParamTypes[0])) {
          firstParamType = desc.callbackParamTypes[0];
        }
        if (desc.callbackParamTypes.length > 1) {
          typedExtraCbArgs = [null];
          for (let pti = 1; pti < desc.callbackParamTypes.length; pti++) {
            const ptn = desc.callbackParamTypes[pti];
            typedExtraCbArgs.push(ptn && dbType(db, ptn) ? D.opaque([], ptn, loc) : D.opaque([], null, loc));
          }
        }
      }

      const extraCbArgs = (typeof desc.callbackExtraArgsFrom === 'number' &&
        argValues.length > desc.callbackExtraArgsFrom)
        ? argValues.slice(desc.callbackExtraArgsFrom)
        : (webCollectionExtraArgs || typedExtraCbArgs);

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
        if (isListenerApi && !cbParamVal && tv && tv.typeName && eventName) {
          const evSrc = lookupEventSourceFor(db, tv.typeName, eventName);
          if (evSrc) {
            if (evSrc.source) {
              const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
              const a = ctx.assumptions.raise(
                sourceLabelToReason(evSrc.source),
                tv.typeName + '.on(' + JSON.stringify(eventName) + ') yields attacker-controlled data (TypeDB source: ' + evSrc.source + ')',
                loc,
                { chain: chainIds.length > 0 ? chainIds : undefined }
              );
              chainIds.push(a.id);
              if (evSrc.delivery) recordSourceDelivery(ctx, evSrc.source, evSrc.delivery, a.id);
              const sym = allocSourceSym
                ? allocSourceSym(ctx, evSrc.source, loc, tv.typeName + '.' + eventName, 'String', 'call', {
                    delivery: evSrc.delivery || null,
                    assumptionId: a.id,
                  })
                : null;
              const evLabels = mergeLabelSets(tv.labels, D.freezeSet([evSrc.source]));
              const rawVal = D.opaque(chainIds, cbParamType || 'NodeBuffer', loc, evLabels);
              cbParamVal = sym ? D.withFormula(rawVal, sym) : rawVal;
            } else if (evSrc.preservesLabelsFromReceiver && tv.labels && tv.labels.size > 0) {
              cbParamVal = D.opaque(tv.assumptionIds || [], cbParamType || 'NodeBuffer', loc, tv.labels);
              if (tv.formula) cbParamVal = D.withFormula(cbParamVal, tv.formula);
            }
          }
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
            calleeName: resolved.prop || instr.methodName || instr.calleeName || null,
          };
          // A reaction on a boxed promise reads its argument from the box
          // every time it is walked, and its result settles the promise
          // `.then()` returned.
          if (tv && tv._promiseBox && (instr.methodName === 'then' || instr.methodName === 'catch')) {
            if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
            callOpts.promiseBox = tv._promiseBox;
            callOpts.promiseReject = desc.callbackRejectArg === idx;
            callOpts.derivedBox = derivedPromiseBox(ctx, tv._promiseBox, instr);
          }
          if (!v) {
            // Promise resolver used directly as the callback.
            walkCallback(ctx, state, null, loc, cbParamType, handlerContext, cbParamVal, extraCbArgs, false, callOpts);
            continue;
          }
          {
            if (msgChanInfo) {
              registerChannelListener(ctx, state, msgChanInfo, v, loc, instr, callOpts.thisValue || tv, tv || null);
            }
            if (eventName) {
              const evs = ctx.events;
              const targetObjId = (tv && tv.kind === D.V.OBJECT && tv.objId) ? tv.objId : null;
              let list = evs.customEventListeners.get(eventName);
              if (!list) { list = []; evs.customEventListeners.set(eventName, list); }
              if (!list.some(item => item.cb.functionId === v.functionId && item.loc === loc && item.targetObjId === targetObjId)) {
                list.push({
                  cb: v,
                  loc,
                  instr,
                  thisValue: callOpts.thisValue || tv || null,
                  hasBoundThis: !!target.hasBoundThis,
                  targetObjId,
                });
              }
              if (!cbParamVal && evs.dispatchedEvents.has(eventName)) {
                cbParamVal = evs.dispatchedEvents.get(eventName);
                if (!cbParamType && cbParamVal && cbParamVal.typeName) {
                  cbParamType = cbParamVal.typeName;
                }
              } else if (!cbParamVal && evs.emittedEventArgs && evs.emittedEventArgs.has(eventName)) {
                const em = evs.emittedEventArgs.get(eventName);
                if (em && Array.isArray(em.args) && em.args.length > 0) {
                  cbParamVal = em.args[0];
                  if (!cbParamType && cbParamVal && cbParamVal.typeName) {
                    cbParamType = cbParamVal.typeName;
                  }
                  if (!extraCbArgs && em.args.length > 1) {
                    callOpts.emittedExtraArgs = em.args.slice(1);
                  }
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
            walkCallback(ctx, state, v, loc, cbParamType, handlerContext, cbParamVal, extraCbArgs || callOpts.emittedExtraArgs || null, false, callOpts);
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

  function lookupEventSourceFor(db, typeName, eventName) {
    const seen = new Set();
    let cur = typeName;
    while (typeof cur === 'string' && cur && !seen.has(cur)) {
      seen.add(cur);
      const td = dbType(db, cur);
      if (!td) return null;
      if (td.eventSources && eventName != null && hasOwn(td.eventSources, eventName)) {
        return td.eventSources[eventName];
      }
      cur = td.extends || null;
    }
    return null;
  }

  // walkCallback — REGISTRATION ONLY (post-fixpoint redesign).
  //
  // Records the callback on `ctx.events.registeredCallbacks` so the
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
      const ec = D.overlayGetField(heap, c.envCellId, c.slotKey);
      if (ec && ec.fields && ec.fields[c.slotKey] && ec.fields[c.slotKey].kind !== D.V.BOTTOM) {
        return ec.fields[c.slotKey];
      }
      return null;
    }
    if (c.envCellIds && c.envCellIds.size > 0) {
      let acc = null;
      for (const eid of c.envCellIds) {
        const ec = D.overlayGetField(heap, eid, c.slotKey);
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
      const inDeclFn = !!(declFnId && ctx && ctx.step.currentFnId === declFnId);
      const declFn = (declFnId && ctx && ctx.module) ? getFunctionById(ctx.module, declFnId) : null;
      const isMutatedOrHoisted = !c.value || c.value.kind === D.V.BOTTOM ||
        (c.finalOuterReg != null && c.finalOuterReg !== c.outerReg) ||
        !!(declFn && declFn._mutatedOrHoistedSlots && declFn._mutatedOrHoistedSlots.has(c.slotKey));
      const isPerIter = !!(declFn && declFn._perIterationSlots && declFn._perIterationSlots.has(c.slotKey));
      const isPerIterMutated = !!(isPerIter && declFn._perIterationMutatedSlots && declFn._perIterationMutatedSlots.has(c.slotKey));
      // ECMA-262 §9.1: when invoked from the closure's declaring/forwarding
      // function in the same lexical activation, check the current frame's
      // `liveBindings` and transitive capture registers BEFORE walking ancestor
      // frames on `ctx.frame.liveSlots` (otherwise recursive inner activations with
      // transitively-captured bindings would read the outer activation's stale
      // frame from `ctx.frame.liveSlots`).
      const curEnvId = inDeclFn ? currentEnvCellId(state, declFnId, ctx) : null;
      const envMatchesCurrent = !inDeclFn || !c.envCellId || c.envCellId === curEnvId;
      if (envMatchesCurrent) {
        if (instr && instr.liveBindings && instr.liveBindings[c.slotKey] != null) {
          const live = D.getReg(state, instr.liveBindings[c.slotKey]);
          if (live && live.kind !== D.V.BOTTOM) return live;
        }
        if (inDeclFn && !isPerIter && declFn) {
          const finalSlots = declFn._finalSlotRegs;
          const finalReg = finalSlots && finalSlots[c.slotKey];
          if (finalReg != null && (finalReg === c.outerReg || isMutatedOrHoisted)) {
            let liveFinal = D.getReg(state, finalReg);
            if (!liveFinal || liveFinal.kind === D.V.BOTTOM) {
              const fb = finalSlots[EXIT_SLOT_FALLBACK];
              if (fb && fb[c.slotKey] != null) liveFinal = D.getReg(state, fb[c.slotKey]);
            }
            if (liveFinal && liveFinal.kind !== D.V.BOTTOM) return liveFinal;
          }
        }
      }
      if (!inDeclFn || envMatchesCurrent) {
        if (ctx.frame.slotReadLog) ctx.frame.slotReadLog.add(c.slotKey);
        const ancestorVal = readLiveSlotFrame(ctx.frame.liveSlots, c.slotKey);
        if (ancestorVal && ancestorVal.kind !== D.V.BOTTOM) {
          if (c.envCellId && declFnId) {
            if (!ctx.frame.usedEnvCellFns) ctx.frame.usedEnvCellFns = new Set();
            ctx.frame.usedEnvCellFns.add(declFnId);
          }
          const ancEnv = (ctx.frame.envCells && declFnId) ? ctx.frame.envCells[declFnId] : null;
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
  const EXIT_SLOT_FALLBACK = Symbol.for('jsanalyze.exitSlotFallback');

  function readFinalSlotWithFallback(state, finalSlots, sk) {
    let v = D.getReg(state, finalSlots[sk]);
    if (!v || v.kind === D.V.BOTTOM) {
      const fb = finalSlots[EXIT_SLOT_FALLBACK];
      if (fb && fb[sk] != null) v = D.getReg(state, fb[sk]);
    }
    return v;
  }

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
        v = readFinalSlotWithFallback(cur.state, cur.finalSlots, sk);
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
      v = readFinalSlotWithFallback(state, finalSlots, sk);
    }
    if (v && v.kind !== D.V.BOTTOM) return v;
    return readLiveSlotFrame(prev, sk);
  }

  function callerShadowsLiveSlot(state, liveBindings, finalSlots, capturedKeys, sk) {
    if (liveBindings && liveBindings[sk] != null) {
      const v = D.getReg(state, liveBindings[sk]);
      if (v && v.kind !== D.V.BOTTOM) return true;
    } else if (finalSlots && finalSlots[sk] != null && (!capturedKeys || capturedKeys.has(sk))) {
      const v = readFinalSlotWithFallback(state, finalSlots, sk);
      if (v && v.kind !== D.V.BOTTOM) return true;
    }
    return false;
  }

  // Build O(1) lazy linked live-slot frame for a call site so nested helper
  // calls inside a closure's defining function still observe the defining
  // function's live mutated bindings without copying 200+ enclosing UMD slots.
  function buildMergedLiveSlots(ctx, state, instr, onlyKeys) {
    if (onlyKeys && onlyKeys.size === 0) return null;
    const prev = ctx.frame.liveSlots || null;
    const curFn = (ctx && ctx.module && ctx.step.currentFnId)
      ? getFunctionById(ctx.module, ctx.step.currentFnId)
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
  function registerCallable(ctx, state, value, loc, spec) {
    const res = resolveCallableTargets(ctx, state, value, loc, { listenerObject: !!spec.listenerObject });
    for (const t of res.targets) {
      walkCallback(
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
          registerEntryCallable(ctx, state, v, entry.name, null, entry.onlyIfUncalled);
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
            if (fv) registerEntryCallable(ctx, state, fv, entry.name + '.' + k, v, entry.onlyIfUncalled);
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
    if (!onlyIfUncalled || !loc || typeof loc.file !== 'string') return false;
    const domIdx = ctx && ctx.htmlDomIndex;
    if (domIdx && domIdx.isHtmlDocument && !domIdx.hasUnloadedExternalScripts) {
      if (domIdx.loadedScriptFiles && domIdx.loadedScriptFiles.has(loc.file)) return true;
      if (/^https?:\/\//i.test(loc.file)) return true;
    }
    if (ctx && ctx.cjs && ctx.cjs.cache && ctx.cjs.cache.has(loc.file) &&
        /(?:^|\/)node_modules\//.test(loc.file)) {
      return true;
    }
    return false;
  }

  function registerEntryCallable(ctx, state, value, name, thisValue, onlyIfUncalled) {
    const res = resolveCallableTargets(ctx, state, value, null, { listenerObject: false });
    for (const t of res.targets) {
      if (!t.closure) continue;
      const loc = entryPointLoc(ctx, t.closure);
      if (isExternalLibraryGlobalEntry(ctx, loc, onlyIfUncalled)) continue;
      walkCallback(ctx, state, t.closure, loc, null, null, null, null, true, {
        thisValue: t.hasBoundThis ? t.thisValue : (thisValue || null),
        boundArgs: t.boundArgs,
        entryPoint: name,
        onlyIfUncalled: !!onlyIfUncalled,
      });
    }
  }

  async function registerEntryClass(ctx, state, classRef, classCell, name, onlyIfUncalled) {
    if (ctx.events.entryClassesDone.has(classRef.objId)) return state;
    ctx.events.entryClassesDone.add(classRef.objId);
    // Construct one instance with unknown arguments.
    const ctorVal = D.cellMeta(classCell, 'ctor');
    const ctorFn = (ctorVal && ctorVal.kind === D.V.CLOSURE && ctorVal.functionId)
      ? getFunctionById(ctx.module, ctorVal.functionId)
      : null;
    // Published on the global object and already instantiated by the
    // analysed code: its callers are visible.
    if (onlyIfUncalled && ctorFn && ctx.walk.invokedFns && ctx.walk.invokedFns.has(ctorFn.id)) return state;
    const loc = entryPointLoc(ctx, ctorVal) || { file: ctx.module.name, line: 0, col: 0, pos: 0 };
    if (isExternalLibraryGlobalEntry(ctx, loc, onlyIfUncalled)) return state;
    const nParams = (ctorFn && ctorFn.params) ? ctorFn.params.length : 0;
    const args = [];
    for (let i = 0; i < nParams; i++) args.push(D.opaque([], null, loc));
    const synthInstr = {
      op: OP.NEW, _id: 'entry:' + classRef.objId, dest: null, ctor: null, args: [], spreadAt: null,
      calleeName: null,
    };
    const savedPath = ctx.frame.path;
    ctx.frame.path = null;
    let working = D.unfreezeState(D.freezeState(state));
    const savedThrew = ctx.step.instrThrew;
    const res = await applyConstructValue(ctx, working, synthInstr, classRef, args, loc);
    ctx.step.instrThrew = savedThrew;
    ctx.frame.path = savedPath;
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
          if (mv) registerEntryCallable(ctx, state, mv, name + '.prototype.' + k, thisForMethods, onlyIfUncalled);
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
          registerEntryCallable(ctx, state, sv, name + '.' + k, classRef, onlyIfUncalled);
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

  function walkCallback(ctx, state, closureValue, loc, firstParamType, handlerContext,
                        firstParamValue, extraArgs, opaqueFallback, callOpts) {
    const nativeCallee = (callOpts && callOpts.native) || null;
    const calleeFn = closureValue
      ? getFunctionById(ctx.module, closureValue.functionId)
      : null;
    if (!nativeCallee && (!calleeFn || !calleeFn.cfg)) return;
    if (calleeFn && ctx.step.activeCtrlTaintLabels) {
      addFnCtrlTaint(ctx, calleeFn.id, ctx.step.activeCtrlTaintLabels);
    }
    const cbThis = (callOpts && callOpts.thisValue) || null;
    const boundArgs = (callOpts && callOpts.boundArgs && callOpts.boundArgs.length > 0)
      ? callOpts.boundArgs.slice() : null;
    const eventTarget = (callOpts && callOpts.eventTarget) || null;
    const promiseBox = (callOpts && callOpts.promiseBox) || null;
    const promiseReject = !!(callOpts && callOpts.promiseReject);
    const derivedBox = (callOpts && callOpts.derivedBox) || null;
    const channelDelivery = !!(callOpts && callOpts.channelDelivery);
    const isZeroParamCallee = !!(
      calleeFn &&
      (!calleeFn.params || calleeFn.params.length === 0) &&
      !calleeFn.restParam &&
      !fnUsesArguments(calleeFn)
    );
    // If a MessagePort/BroadcastChannel listener takes zero parameters and
    // does not touch `arguments`, delivering `evRef` cannot change its inputs;
    // coalesce with the existing listener registration.
    if (channelDelivery && isZeroParamCallee) {
      firstParamValue = null;
    }

    // Snapshot captures (preferring live slot value at registration
    // time, falling back to the closure's applyFunc-time snapshot).
    const closureCaptures = (closureValue && closureValue.captures) || [];
    const resolvedCaptures = [];
    for (const c of closureCaptures) {
      if (!c || c.innerReg == null) continue;
      const val = resolveCaptureValue(ctx, state, ctx.step.currentCallInstr || null, c);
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

    const evs = ctx.events;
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
    const pathKey = ctx.frame.path ? ctx.frame.path.expr : '';
    const calleeKey = calleeFn
      ? (calleeFn.id || 0)
      : ('native:' + (nativeCallee._promiseResolveToken || nativeCallee._promiseRejectToken || ''));
    const isZeroParamIgnorableEvent = !!(
      isZeroParamCallee &&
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
    if (evs.registeredCallbackKeys.has(key)) return;
    evs.registeredCallbackKeys.add(key);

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
    const rawTgCell = eventTarget && eventTarget.domCell;
    const normTgCell = (typeof rawTgCell === 'string' &&
        (rawTgCell.startsWith('cel:') || rawTgCell.startsWith('celchild:cel:')))
      ? rawTgCell.replace(/@[cp]\d+/g, '')
      : rawTgCell;
    const tgKey = normTgCell ? ('|tg=' + normTgCell) : '';
    const curEvVal = evKey ? D.concrete(evKey, 'string', loc) : null;
    // Coalesce distinct event names registered at the exact same syntactic call
    // site (e.g. a loop registering 60+ delegated UI listeners onto one
    // dispatcher) when they share the same callee, event interface type
    // (`firstParamType`), target, bound arity, and taint signature. Taint-
    // carrying event interfaces (`MessageEvent`, `DragEvent`, `ClipboardEvent`,
    // `HashChangeEvent`, `StorageEvent`, `PopStateEvent`) remain strictly
    // isolated from plain `Event` listeners via `|t=`, and tainted vs clean
    // registrations stay separate via `|ts=`.
    const baseSiteKey = calleeKey + '@' +
      (loc && loc.file ? loc.file : '') + ':' +
      (loc && loc.pos != null ? loc.pos : 0) +
      (evKey ? '|ev' : '') + '|t=' + (firstParamType || '') + tgKey +
      '|bn=' + (boundArgs ? boundArgs.length : 0) +
      (channelDelivery && firstParamValue ? '|ch' : '') +
      (promiseBox ? '|pb=' + (promiseReject ? 'R:' : 'F:') + promiseBox.key : '');
    const siteKey = baseSiteKey + '|ts=' + (cbThis || boundArgs ? taintSig2 : taintSig);
    const prev = evs.registeredCallbackBySite.get(siteKey) ||
      (ctx.walk.callbackFixpointWidening ? evs.registeredCallbackByBaseSite.get(baseSiteKey) : null);
    if (prev) {
      const evCoalescing = !!(curEvVal && prev.eventTypeVal && !D.leq(curEvVal, prev.eventTypeVal, ctx.typeDB));
      if (evCoalescing) prev._eventCoalesced = true;
      const comb = (ctx.walk.callbackFixpointWidening || evCoalescing || prev._eventCoalesced) ? D.widen : D.join;
      const evComb = ctx.walk.callbackFixpointWidening ? D.widen : D.join;
      let changed = false;
      const mergeValWith = (oldV, newV, fn) => {
        if (!newV) return oldV;
        if (!oldV) { changed = true; return newV; }
        if (oldV === newV || D.leq(newV, oldV, ctx.typeDB)) return oldV;
        const merged = fn(oldV, newV, ctx.typeDB);
        if (merged !== oldV && !D.leq(merged, oldV, ctx.typeDB)) changed = true;
        return merged;
      };
      const mergeVal = (oldV, newV) => mergeValWith(oldV, newV, comb);
      if (curEvVal) prev.eventTypeVal = mergeValWith(prev.eventTypeVal, curEvVal, evComb);
      if (cbThis) prev.thisValue = mergeVal(prev.thisValue, cbThis);
      if (eventTarget) prev.eventTarget = mergeVal(prev.eventTarget, eventTarget);
      if (boundArgs && prev.boundArgs) {
        for (let i = 0; i < boundArgs.length; i++) {
          prev.boundArgs[i] = mergeVal(prev.boundArgs[i], boundArgs[i]);
        }
      }
      const nextPath = ctx.walk.callbackFixpointWidening
        ? D.widenPaths(prev.registrationPath, ctx.frame.path || null)
        : D.joinPaths(prev.registrationPath, ctx.frame.path || null);
      const pathChanged = nextPath !== prev.registrationPath &&
        !(prev.registrationPath && nextPath && SMT.astEquals(SMT.astOf(prev.registrationPath), SMT.astOf(nextPath)));
      if (pathChanged) {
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
      if (callOpts && callOpts.opaqueCallAssumptionId != null && prev.opaqueCallAssumptionId == null) {
        prev.opaqueCallAssumptionId = callOpts.opaqueCallAssumptionId;
        changed = true;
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
      eventTypeVal: curEvVal,
      registrationLoc: loc,
      registrationPath: ctx.frame.path || null,
      opaqueFallback: !!opaqueFallback,
      opaqueCallAssumptionId: (callOpts && callOpts.opaqueCallAssumptionId != null) ? callOpts.opaqueCallAssumptionId : null,
      native: nativeCallee,
      thisValue: cbThis,
      boundArgs: boundArgs ? boundArgs.slice() : null,
      eventTarget,
      promiseBox,
      promiseReject,
      derivedBox,
      entryPoint: (callOpts && callOpts.entryPoint) || null,
      onlyIfUncalled: !!(callOpts && callOpts.onlyIfUncalled),
      calleeName: (callOpts && callOpts.calleeName) || null,
    };
    evs.registeredCallbackBySite.set(siteKey, entry);
    if (!evs.registeredCallbackByBaseSite.has(baseSiteKey)) {
      evs.registeredCallbackByBaseSite.set(baseSiteKey, entry);
    }
    evs.registeredCallbacks.push(entry);
  }

  // The Event object a listener receives, as far as the registration
  // tells us: `currentTarget` is the object the listener sits on. For
  // a target that cannot have descendants (XHR, WebSocket, FileReader,
  // a Worker, `window` …) the event is dispatched AT it, so `target`
  // and `srcElement` are the same object. A DOM Node may receive an
  // event bubbling up from a descendant, so those stay unknown.
  function isMainDocEventTargetNode(heap, v) {
    if (!v || v.kind !== D.V.OPAQUE) return false;
    if (v.domMainDoc === true) return true;
    const dc = v.domCell;
    if (typeof dc !== 'string') return false;
    if (dc === 'dom:global:document' || dc === 'dom:Document.body' ||
        dc === 'dom:Document.head' || dc === 'dom:Document.documentElement' ||
        dc === 'celchild:detached' || dc === 'celchild:clone' ||
        dc.startsWith('dom:getElementById(') || dc.startsWith('dom:querySelector(')) {
      return true;
    }
    if (dc.startsWith('celchar:') ||
        (dc.startsWith('cel:') && !dc.startsWith('cel:ext:')) ||
        (dc.startsWith('celchild:cel:') && !dc.startsWith('celchild:cel:ext:'))) {
      const rootCid = dc.startsWith('celchild:') ? dc.slice('celchild:'.length) : dc;
      const rc = heap ? D.overlayGetRaw(heap, rootCid) : null;
      return !(rc && rc.meta && rc.meta.adoptedToExtDoc);
    }
    return false;
  }

  function refineEventParam(ctx, evVal, cb, heap) {
    if (!evVal || evVal.kind !== D.V.OPAQUE) return evVal;
    const tgt = cb.eventTarget;
    const evTypeVal = cb.eventTypeVal ||
      (cb.handlerContext && typeof cb.handlerContext.event === 'string' &&
        cb.handlerContext.event.length > 0
        ? D.concrete(cb.handlerContext.event, 'string', cb.registrationLoc)
        : null);
    if (!tgt && !evTypeVal) return evVal;
    const props = Object.assign(Object.create(null), evVal.refinedProps || null);
    if (evTypeVal && !hasOwn(props, 'type')) {
      props.type = evTypeVal;
    }
    if (tgt) {
      if (!hasOwn(props, 'currentTarget')) props.currentTarget = tgt;
      let canBubbleFromDescendant = false;
      const tVars = D.disjunctVariants(tgt);
      for (let vi = 0; vi < tVars.length; vi++) {
        const tv = tVars[vi];
        const tn = tv && tv.typeName;
        if (!tn || D.typeChainIncludes(ctx.typeDB, tn, 'Node') || tn === 'Window') {
          canBubbleFromDescendant = true;
          break;
        }
      }
      if (!canBubbleFromDescendant) {
        if (!hasOwn(props, 'target')) props.target = tgt;
        if (!hasOwn(props, 'srcElement')) props.srcElement = tgt;
      } else if (heap && tVars.length > 0) {
        // WHATWG DOM §2.9: an event dispatched to a Node in the main document
        // tree can only target an inclusive descendant Node in that same
        // document (or `document` itself for document listeners).
        const extCell = D.overlayGetRaw(heap, 'dom:__attrsDirty');
        const extAdopted = !!(extCell && extCell.fields && extCell.fields.extDocAdopted);
        if (!extAdopted && tVars.every(tv => isMainDocEventTargetNode(heap, tv) || (tv && tv.domCell === 'dom:global:window'))) {
          const includesWin = tVars.some(tv => tv && tv.domCell === 'dom:global:window');
          const includesDoc = includesWin || tVars.some(tv => tv && tv.domCell === 'dom:global:document');
          const mainNode = Object.freeze(Object.assign(
            {},
            D.opaque(evVal.assumptionIds || [], 'Node', cb.registrationLoc),
            { domMainDoc: true }
          ));
          let mainTgt = mainNode;
          if (includesDoc) {
            const parts = [
              D.withDomCell(D.opaque(evVal.assumptionIds || [], 'Document', cb.registrationLoc), 'dom:global:document'),
              mainNode,
            ];
            if (includesWin) {
              parts.push(D.withDomCell(D.opaque(evVal.assumptionIds || [], 'Window', cb.registrationLoc), 'dom:global:window'));
            }
            mainTgt = D.disjunct(parts, cb.registrationLoc, ctx.typeDB);
          }
          if (!hasOwn(props, 'target')) props.target = mainTgt;
          if (!hasOwn(props, 'srcElement')) props.srcElement = mainTgt;
        }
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
      const globalType = (ctx.typeDB && dbType(ctx.typeDB, 'NodeGlobal') && !dbType(ctx.typeDB, 'Window'))
        ? 'NodeGlobal' : 'Window';
      init = D.setReg(init, cb.fn.thisReg, cb.thisValue ||
        D.withDomCell(D.opaque([], globalType, cb.registrationLoc), 'dom:global:window'));
    }
    const params = cb.fn.params || [];
    const nBound = cb.boundArgs ? cb.boundArgs.length : 0;
    if (!ctx.walk.calledParamAssumptions) ctx.walk.calledParamAssumptions = new Set();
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
      const paramKey = cb.fn.id + ':' + paramReg + (cb.opaqueFallback ? ':opq' : '');
      let aId;
      if (cb.opaqueFallback && cb.opaqueCallAssumptionId != null) {
        aId = cb.opaqueCallAssumptionId;
      } else if (!ctx.walk.calledParamAssumptions.has(paramKey)) {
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
          : cb.opaqueFallback
            ? ctx.assumptions.raise(
              REASONS.OPAQUE_CALL,
              'callback argument is supplied by an unresolved/opaque callee — walking with an Opaque placeholder',
              cb.registrationLoc
            )
            : ctx.assumptions.raise(
              REASONS.UI_INTERACTION,
              'callback argument is supplied by the runtime — walking with an Opaque placeholder' +
                (typeName ? ' typed as ' + typeName : ''),
              cb.registrationLoc
            );
        aId = a.id;
        ctx.walk.calledParamAssumptions.add(paramKey);
        ctx.walk.calledParamAssumptionIds = ctx.walk.calledParamAssumptionIds || Object.create(null);
        ctx.walk.calledParamAssumptionIds[paramKey] = aId;
      } else {
        aId = (ctx.walk.calledParamAssumptionIds && ctx.walk.calledParamAssumptionIds[paramKey]) || null;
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
      if (pi === 0 && (cb.eventTypeVal || (cb.handlerContext && cb.handlerContext.event))) {
        pv = refineEventParam(ctx, pv, cb, persistedState && persistedState.heap);
      }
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
    const buildFirstArg = () => {
      const p0 = callbackFirstArg(cb);
      if (p0) return p0;
      let pv = D.opaque([], cb.firstParamType || null, cb.registrationLoc);
      if (cb.eventTypeVal || (cb.handlerContext && cb.handlerContext.event)) pv = refineEventParam(ctx, pv, cb);
      return pv;
    };
    if (cb.extraArgs && cb.extraArgs.length > 0) {
      for (let i = 0; i < cb.extraArgs.length; i++) {
        if (cb.extraArgs[i] != null) out.push(cb.extraArgs[i]);
        else if (i === 0) out.push(buildFirstArg());
        else out.push(D.concrete(undefined, undefined, cb.registrationLoc));
      }
      return out;
    }
    out.push(buildFirstArg());
    return out;
  }

  function buildCallbackTrigger(cb) {
    if (!cb) return null;
    const regSite = (cb.handlerContext && cb.handlerContext.registrationSite) || cb.registrationLoc || null;
    const calleeName = (cb.handlerContext && cb.handlerContext.calleeName) || cb.calleeName || null;
    if (cb.entryPoint) {
      return Object.freeze({
        phase: 'entry-point',
        kind: 'entry-point',
        name: typeof cb.entryPoint === 'string' ? cb.entryPoint : null,
        event: null,
        calleeName,
        registrationSite: regSite,
      });
    }
    if (cb.promiseBox || calleeName === 'Promise.then' || calleeName === 'Promise.catch' || calleeName === 'Promise.finally') {
      const pKind = calleeName === 'Promise.finally'
        ? 'promise-finally'
        : ((cb.promiseReject || calleeName === 'Promise.catch') ? 'promise-reject' : 'promise-fulfill');
      return Object.freeze({
        phase: 'promise',
        kind: pKind,
        name: null,
        event: null,
        calleeName: calleeName || (cb.promiseReject ? 'Promise.catch' : 'Promise.then'),
        registrationSite: regSite,
      });
    }
    if (cb.handlerContext && cb.handlerContext.event) {
      return Object.freeze({
        phase: 'event',
        kind: 'event',
        name: null,
        event: cb.handlerContext.event,
        calleeName,
        registrationSite: regSite,
      });
    }
    return Object.freeze({
      phase: 'callback',
      kind: cb.opaqueFallback ? 'opaque-callback' : 'callback',
      name: null,
      event: null,
      calleeName,
      registrationSite: regSite,
    });
  }

  // walkRegisteredCallback — walks one registered callback against
  // a supplied persisted state, returning the callback's exit
  // state (or null when recursion-guarded). Supports optional
  // `walkOpts = { sessionBox, slice }` for Tier 3 round-robin
  // cooperative slicing across multiple registered callbacks.
  async function walkRegisteredCallback(ctx, cb, persistedState, walkOpts) {
    if (cb.native) {
      // A native callable registered as a callback (a promise resolver
      // handed to a timer or used as an event handler): "calling" it
      // settles its promise with the runtime-supplied argument.
      let st = D.createStateSharingHeap(persistedState);
      if (cb.registrationPath) st = D.withPath(st, cb.registrationPath);
      const savedNativeFrame = pushFrameEnv(ctx, {
        activeForInKey: null,
        path: cb.registrationPath || null,
        handlerContext: cb.handlerContext || null,
        callbackTrigger: buildCallbackTrigger(cb),
        sameValRegPairs: null,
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
    const sessionBox = walkOpts && walkOpts.sessionBox ? walkOpts.sessionBox : null;
    const slice = walkOpts && walkOpts.slice ? walkOpts.slice : null;
    let init;
    let cbFramePatch;
    if (sessionBox && sessionBox.session) {
      init = sessionBox.init;
      cbFramePatch = sessionBox.framePatch;
    } else {
      init = buildCallbackInitState(ctx, cb, persistedState);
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
      cbFramePatch = {
        activeForInKey: null,
        thisValue: cbThis,
        handlerContext: cb.handlerContext || null,
        callbackTrigger: buildCallbackTrigger(cb),
        effectiveArgs: effArgs,
        argsIds: null,
        sameValRegPairs: null,
        unaliasedObjIds: new Set(),
      };
      if (sessionBox) {
        sessionBox.init = init;
        sessionBox.framePatch = cbFramePatch;
      }
    }
    const savedCbFrame = pushFrameEnv(ctx, cbFramePatch);
    let cbSliced = false;
    try {
      const analyse = getAnalyseFunction(ctx);
      const analyseOpts = (sessionBox || slice)
        ? { sessionBox, slice, isCallbackJob: true }
        : undefined;
      const result = await analyse(ctx.module, cb.fn, init, ctx, analyseOpts);
      if (result && result.sliced) {
        cbSliced = true;
        return result;
      }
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
      const cbUnaliased = ctx.frame.unaliasedObjIds;
      if (!cbSliced && cbUnaliased && cbUnaliased.size > 0 &&
          persistedState && persistedState.heap && persistedState.heap._readLog !== undefined) {
        const preRaw = D.overlayWithoutReadLog(persistedState.heap);
        for (const uoid of cbUnaliased) {
          if (D.overlayGetRaw(preRaw, uoid) !== undefined) {
            persistedState.heap._readLog._fullScan = true;
            break;
          }
        }
      }
      popFrameEnv(ctx, savedCbFrame);
    }
  }

  return {
    channelKeyForTarget,
    resolveCallableTargets,
    registerChannelListener,
    maybeRegisterOnEventHandler,
    walkCallbackArgs,
    defaultEventTypeFor,
    resolveCaptureValue,
    readLiveSlotFrame,
    lookupCallerLiveSlot,
    callerShadowsLiveSlot,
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
  };
}

module.exports = Object.freeze({
  createCallbackHelpers,
});

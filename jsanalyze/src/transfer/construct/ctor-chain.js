// transfer/construct/ctor-chain.js — constructor chain execution, constructor
// summary cache lookup/replay/storage, and explicit object-return resolution.
//
// Strictly iterative, zero catch clauses, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { REASONS } = require('../../assumptions.js');
const { pushFrameEnv, popFrameEnv } = require('../frame-env.js');
const { markEscapedArgsValue, findHeapCellMentioningObjId } = require('../primitives.js');
const { effectSummaryOf, snapshotEpochs, epochCacheTag } = require('../effects.js');
const { profilerRecordSummaryHit, profilerRecordSummaryMiss } = require('../../pipeline/context.js');
const { getSpreadTail } = require('./spread-args.js');

function computeCtorReturn(ctorFn, exitSt) {
  if (!ctorFn || !exitSt || !ctorFn.returns || ctorFn.returns.length === 0) return null;
  let nonPrimRet = null;
  let hasPrimRet = false;
  for (const retReg of ctorFn.returns) {
    const v = D.getReg(exitSt, retReg);
    if (!v || v.kind === D.V.BOTTOM) continue;
    for (const variant of D.disjunctVariants(v)) {
      if (!variant || variant.kind === D.V.BOTTOM) continue;
      if (variant.kind === D.V.OBJECT || variant.kind === D.V.CLOSURE) {
        nonPrimRet = nonPrimRet ? D.join(nonPrimRet, variant) : variant;
      } else {
        hasPrimRet = true;
      }
    }
  }
  return nonPrimRet ? { nonPrimRet, hasPrimRet } : null;
}

function createCtorChain(deps, helpers) {
  const {
    getAnalyseFunction, buildArgsFingerprint, resolveCaptureValue, readLiveSlotFrame,
    markMayThrow, markDefiniteThrow, writeHeapCell,
  } = deps;
  const { allocRestArray } = helpers;

  async function executeCtorChain(params) {
    let {
      ctx, state, newState, instr, loc, chainEntries, thisRef,
      effectiveNewTarget, effectiveArgs, mergedLiveSlots,
      existedBefore, useFreshInit, workObjId, finalizeFreshInitOnThrow,
    } = params;

    let lastExitState = null;
    let lastExitVariants = null;
    let lastFn = null;
    let lastCachedReturn = null;
    let anyThrownVal = null;
    const valHasRefinedPropsCtor = (root, entryMutCount) => {
      if (!root || !ctx.gens.hasRefinements) return false;
      const epMap = ctx.gens.refinementEpoch;
      const wantEp = entryMutCount != null ? entryMutCount : (ctx.epochs.mutCount || 0);
      if (root.refinedProps && epMap.get(root.refinedProps) === wantEp) return true;
      if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE) return false;
      const st = [root];
      const seen = new Set();
      while (st.length > 0) {
        const v = st.pop();
        if (!v || seen.has(v)) continue;
        seen.add(v);
        if (v.refinedProps && epMap.get(v.refinedProps) === wantEp) return true;
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = 0; i < v.variants.length; i++) st.push(v.variants[i]);
        } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
          for (let i = 0; i < v.captures.length; i++) {
            const cv = v.captures[i] && v.captures[i].value;
            if (cv) st.push(cv);
          }
        }
      }
      return false;
    };

    for (const entry of chainEntries) {
      const fn = entry.fn;
      const closure = entry.closure;
      if (!ctx.walk.invokedFns) ctx.walk.invokedFns = new Set();
      ctx.walk.invokedFns.add(fn.id);
      let calleeInit = D.createStateSharingHeap(newState);
      const closureCaptures = (closure && closure.captures) || fn.captures || [];
      for (const cap of closureCaptures) {
        if (!cap || cap.innerReg == null) continue;
        const val = resolveCaptureValue(ctx, state, instr, cap);
        if (val) {
          calleeInit = D.setReg(calleeInit, cap.innerReg, val);
        }
      }
      if (fn.selfReg != null && closure) {
        calleeInit = D.setReg(calleeInit, fn.selfReg, closure);
      }
      if (fn.thisReg != null) {
        calleeInit = D.setReg(calleeInit, fn.thisReg, thisRef);
      }
      if (fn.newTargetReg != null) {
        calleeInit = D.setReg(calleeInit, fn.newTargetReg, effectiveNewTarget || D.concrete(undefined, undefined, loc));
      }
      const spreadTail = getSpreadTail(effectiveArgs);
      const restIdx = fn.restParamIndex != null ? fn.restParamIndex : -1;
      const normalParamCount = restIdx >= 0 ? restIdx : fn.params.length;
      for (let i = 0; i < normalParamCount && i < fn.params.length; i++) {
        const paramReg = fn.params[i];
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
      if (restIdx >= 0 && restIdx < fn.params.length) {
        const restParamReg = fn.params[restIdx];
        const tailArgs = effectiveArgs.slice(restIdx);
        const restObj = allocRestArray(ctx, newState, instr, tailArgs, loc, spreadTail, restIdx);
        calleeInit = writeHeapCell(calleeInit, restObj.objId, restObj.cell);
        calleeInit = D.setReg(calleeInit, restParamReg, restObj.ref);
      }
      // Compute fingerprint AFTER binding params and captures into calleeInit!
      const ctorArgsFp = buildArgsFingerprint(fn, calleeInit, closureCaptures, thisRef, false, effectiveArgs, true);
      const activeForInKey = typeof ctx.frame.activeForInKey === 'string' ? ctx.frame.activeForInKey : null;
      const isRecursiveCtor = !!(newState.callStack && newState.callStack.some(f => f && f.funcId === fn.id && f.isConstruct));
      const ctorFrame = {
        funcId: fn.id,
        isConstruct: true,
        argsFp: ctorArgsFp,
        callSiteId: instr._id,
        forInKey: activeForInKey,
        isRecursive: isRecursiveCtor,
        thisVal: thisRef,
        usesThis: !!(effectSummaryOf(ctx, fn).usesThis),
      };
      if (D.callStackContains(newState, ctorFrame)) continue;
      const ctorCallerPath = ctx.frame.path || null;
      if (ctorCallerPath) calleeInit = D.withPath(calleeInit, ctorCallerPath);
      calleeInit = D.pushCallStack(calleeInit, ctorFrame);

      const parentReadLog = newState.heap ? newState.heap._readLog : undefined;
      const parentSlotReadLog = ctx.frame.slotReadLog || null;
      const rawPreCtorHeap = D.overlayWithoutReadLog(calleeInit.heap);
      const ctorCacheAllowed = !fn.isGenerator &&
        (ctx.accept == null || ctx.accept.has(REASONS.SUMMARY_REUSED));
      let inputsHaveRefProps = false;
      if (ctx.gens.hasRefinements) {
        if (valHasRefinedPropsCtor(thisRef) || valHasRefinedPropsCtor(effectiveNewTarget)) {
          inputsHaveRefProps = true;
        }
        if (!inputsHaveRefProps && effectiveArgs) {
          for (let ai = 0; ai < effectiveArgs.length; ai++) {
            if (valHasRefinedPropsCtor(effectiveArgs[ai])) { inputsHaveRefProps = true; break; }
          }
        }
        if (!inputsHaveRefProps && closureCaptures) {
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            if (valHasRefinedPropsCtor(closureCaptures[ci] && closureCaptures[ci].value)) {
              inputsHaveRefProps = true; break;
            }
          }
        }
      }
      const preEp = snapshotEpochs(ctx);
      const epochKey = epochCacheTag(preEp, inputsHaveRefProps);
      const pathKey = ctorCallerPath ? ctorCallerPath.expr : '';
      const ntTag = effectiveNewTarget ? ('|nt=' + D.valueFingerprint(effectiveNewTarget, true)) : '';
      const fkTag = activeForInKey ? ('|fk=' + activeForInKey) : '';
      const ctorFpKey = 'cfp=' + fn.id + '|a=' + ctorArgsFp + ntTag + '|p=' + pathKey + epochKey + '|cs=' + instr._id + fkTag;
      const ctorFpAnyPKey = 'cfp=' + fn.id + '|a=' + ctorArgsFp + ntTag + '|p=*' + epochKey + '|cs=' + instr._id + fkTag;

      const matchSlotSnap = (snap) => {
        if (!snap || snap.length === 0) return true;
        for (let si = 0; si < snap.length; si += 2) {
          const cur = readLiveSlotFrame(mergedLiveSlots, snap[si]);
          const prev = snap[si + 1];
          if (cur === prev) continue;
          if (!cur || !prev || !D.equals(cur, prev)) return false;
        }
        return true;
      };
      let ctorCacheHit = null;
      let ctorMissReason = null;
      const trackCtorMiss = !!(ctx && ctx.profiler);
      if (ctorCacheAllowed && fn._ctorSummaryCache) {
        if (trackCtorMiss && fn._ctorSummaryCache.size === 0) ctorMissReason = 'cold';
        let heapLookupCache = null;
        const readCellCached = (k) => {
          if (heapLookupCache) {
            const h = heapLookupCache.get(k);
            if (h !== undefined) return h === null ? undefined : h;
            const c = D.overlayGetRaw(rawPreCtorHeap, k);
            heapLookupCache.set(k, c === undefined ? null : c);
            return c;
          }
          return D.overlayGetRaw(rawPreCtorHeap, k);
        };
        const matchEntry = (ce) => {
          if (ce.requiredMutCount != null && ce.requiredMutCount !== preEp.mutCount) {
            if (trackCtorMiss) ctorMissReason = 'mutCountDiff';
            return false;
          }
          const snap = ce.readSnap;
          const hotIdx = ce._hotIdx || 0;
          if (hotIdx < snap.length) {
            const hc = readCellCached(snap[hotIdx]);
            const hCached = snap[hotIdx + 1];
            if (hc !== hCached && !D.cellsEquivalentForCache(hc, hCached)) {
              if (trackCtorMiss) ctorMissReason = 'heapCellDiff';
              return false;
            }
          }
          for (let si = 0; si < snap.length; si += 2) {
            if (si === hotIdx) continue;
            const curCell = readCellCached(snap[si]);
            const cachedCell = snap[si + 1];
            if (curCell !== cachedCell && !D.cellsEquivalentForCache(curCell, cachedCell)) {
              ce._hotIdx = si;
              if (trackCtorMiss) ctorMissReason = 'heapCellDiff';
              return false;
            }
          }
          if (!matchSlotSnap(ce.slotReadSnap)) {
            if (trackCtorMiss) ctorMissReason = 'slotDiff';
            return false;
          }
          if (ce.unaliasedObjIds && ce.unaliasedObjIds.length > 0) {
            for (let ui = 0; ui < ce.unaliasedObjIds.length; ui++) {
              const uoid = ce.unaliasedObjIds[ui];
              if (D.overlayGetRaw(rawPreCtorHeap, uoid) !== undefined &&
                  findHeapCellMentioningObjId(ctx, rawPreCtorHeap, uoid) !== null) {
                if (trackCtorMiss) ctorMissReason = 'unaliasedDiff';
                return false;
              }
            }
          }
          return true;
        };
        const matchBucket = (bKey) => {
          const bucket = fn._ctorSummaryCache.get(bKey);
          if (!bucket) return null;
          if (!heapLookupCache) heapLookupCache = new Map();
          if (bucket.byFirst) {
            for (const [firstId, fpMap] of bucket.byFirst) {
              const curCell = readCellCached(firstId);
              const list = fpMap.get(D.cellCacheFingerprint(curCell));
              if (!list) {
                if (trackCtorMiss && !ctorMissReason) ctorMissReason = 'heapCellDiff';
                continue;
              }
              for (let bi = list.length - 1; bi >= 0; bi--) {
                if (matchEntry(list[bi])) return list[bi];
              }
            }
          }
          if (bucket.empty) {
            for (let bi = bucket.empty.length - 1; bi >= 0; bi--) {
              const ce = bucket.empty[bi];
              if (ce.requiredMutCount != null && ce.requiredMutCount !== preEp.mutCount) {
                if (trackCtorMiss) ctorMissReason = 'mutCountDiff';
                continue;
              }
              if (!matchSlotSnap(ce.slotReadSnap)) {
                if (trackCtorMiss) ctorMissReason = 'slotDiff';
                continue;
              }
              if (ce.unaliasedObjIds && ce.unaliasedObjIds.length > 0) {
                let uOk = true;
                for (let ui = 0; ui < ce.unaliasedObjIds.length; ui++) {
                  const uoid = ce.unaliasedObjIds[ui];
                  if (D.overlayGetRaw(rawPreCtorHeap, uoid) !== undefined &&
                      findHeapCellMentioningObjId(ctx, rawPreCtorHeap, uoid) !== null) {
                    uOk = false;
                    break;
                  }
                }
                if (!uOk) {
                  if (trackCtorMiss) ctorMissReason = 'unaliasedDiff';
                  continue;
                }
              }
              return ce;
            }
          }
          return null;
        };
        ctorCacheHit = matchBucket(ctorFpKey) || matchBucket(ctorFpAnyPKey);
        if (!ctorCacheHit && trackCtorMiss && !ctorMissReason) ctorMissReason = 'argsOrPathMiss';
      } else if (trackCtorMiss) {
        ctorMissReason = ctorCacheAllowed ? 'cold' : 'ineligible';
      }

      if (ctx && ctx.profiler) {
        if (ctorCacheHit) profilerRecordSummaryHit(ctx.profiler, fn);
        else profilerRecordSummaryMiss(ctx.profiler, fn, ctorMissReason);
      }
      if (ctorCacheHit) {
        if (ctorCacheHit.mutatedRefinements && ctx.gens.hasRefinements) {
          ctx.epochs.mutCount = (ctx.epochs.mutCount || 0) + 1;
        }
        if (parentReadLog !== undefined && ctorCacheHit.readSnap) {
          for (let si = 0; si < ctorCacheHit.readSnap.length; si += 2) {
            const rk = ctorCacheHit.readSnap[si];
            parentReadLog.add(rk);
            if (parentReadLog._full) parentReadLog._full.add(rk);
          }
        }
        if (parentSlotReadLog && ctorCacheHit.slotReadSnap) {
          for (let si = 0; si < ctorCacheHit.slotReadSnap.length; si += 2) {
            parentSlotReadLog.add(ctorCacheHit.slotReadSnap[si]);
          }
        }
        if (ctorCacheHit.unaliasedObjIds && ctorCacheHit.unaliasedObjIds.length > 0) {
          if (!ctx.frame.unaliasedObjIds) ctx.frame.unaliasedObjIds = new Set();
          for (let ui = 0; ui < ctorCacheHit.unaliasedObjIds.length; ui++) {
            ctx.frame.unaliasedObjIds.add(ctorCacheHit.unaliasedObjIds[ui]);
          }
        }
        ctx.assumptions.raise(
          REASONS.SUMMARY_REUSED,
          'constructor call to `' + (fn.name || fn.id) + '` replayed from summary cache instead of walking fresh',
          loc
        );
        if (ctorCacheHit.writtenHeapKeys && ctx.alloc.singletonObjIds.size > 0) {
          for (let wi = 0; wi < ctorCacheHit.writtenHeapKeys.length; wi++) {
            const wk = ctorCacheHit.writtenHeapKeys[wi];
            if (D.overlayGetRaw(rawPreCtorHeap, wk)) {
              ctx.alloc.singletonObjIds.delete(wk);
              ctx.alloc.multiAllocObjIds.add(wk);
            }
          }
        }
        let nextHeap = rawPreCtorHeap;
        if (ctorCacheHit.writtenPatch && ctorCacheHit.writtenPatch.size > 0) {
          nextHeap = D.overlayMergeMap(nextHeap, ctorCacheHit.writtenPatch);
        }
        if (ctorCacheHit.deletedKeys) {
          for (let di = 0; di < ctorCacheHit.deletedKeys.length; di++) {
            nextHeap = D.overlayDelete(nextHeap, ctorCacheHit.deletedKeys[di]);
          }
        }
        if (parentReadLog !== undefined) nextHeap = D.overlayWithReadLog(nextHeap, parentReadLog);
        newState = D.withHeap(newState, nextHeap);
        lastExitState = null;
        lastExitVariants = null;
        lastFn = fn;
        lastCachedReturn = ctorCacheHit.ctorReturn;
        if (ctorCacheHit.thrownValue && ctorCacheHit.thrownValue.kind !== D.V.BOTTOM) {
          anyThrownVal = anyThrownVal ? D.join(anyThrownVal, ctorCacheHit.thrownValue) : ctorCacheHit.thrownValue;
          markEscapedArgsValue(ctx, ctorCacheHit.thrownValue, true);
          if (ctorCacheHit.alwaysThrows) {
            if (ctorCacheHit.thrownPatch && ctorCacheHit.thrownPatch.size > 0) {
              let th = D.overlayMergeMap(rawPreCtorHeap, ctorCacheHit.thrownPatch);
              if (parentReadLog !== undefined) th = D.overlayWithReadLog(th, parentReadLog);
              newState = D.withHeap(newState, th);
            }
            newState = finalizeFreshInitOnThrow(newState, ctorCacheHit.thrownValue);
            newState = markDefiniteThrow(ctx, newState, ctorCacheHit.thrownValue, loc);
            return { kind: 'throw', state: newState };
          }
          if (ctorCacheHit.thrownPatch && ctorCacheHit.thrownPatch.size > 0) {
            let heapUpdates = null;
            for (const [k, tc] of ctorCacheHit.thrownPatch) {
              if (!tc) continue;
              const pc = D.overlayGet(rawPreCtorHeap, k);
              if (tc === pc) continue;
              const sc = D.overlayGet(newState.heap, k);
              if (tc === sc) continue;
              if (!pc || !sc) {
                const merged = sc ? D.joinObject(sc, tc, null, null, { typeDB: ctx.typeDB }) : tc;
                if (merged !== sc) {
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
                const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
                if (!heapUpdates) heapUpdates = new Map();
                heapUpdates.set(k, updated);
              }
            }
            if (heapUpdates) {
              newState = D.withHeap(newState, D.overlayMergeMap(newState.heap, heapUpdates));
            }
          }
          newState = D.addPendingThrown(newState, ctorCacheHit.thrownValue);
        } else if (ctorCacheHit.mayThrow) {
          newState = markMayThrow(newState);
        }
        continue;
      }

      const ctorReadLog = (ctorCacheAllowed || parentReadLog !== undefined) ? D.createReadLog() : null;
      const ctorSlotReadLog = (ctorCacheAllowed || parentSlotReadLog) ? new Set() : null;
      if (ctorReadLog) {
        calleeInit = D.withHeap(calleeInit, D.overlayWithReadLog(rawPreCtorHeap, ctorReadLog));
      }
      const savedFrame = pushFrameEnv(ctx, {
        activeForInKey: null,
        thisValue: thisRef,
        newTarget: effectiveNewTarget || D.concrete(undefined, undefined, loc),
        liveSlots: mergedLiveSlots,
        slotReadLog: ctorSlotReadLog,
        effectiveArgs: effectiveArgs,
        argsIds: null,
        sameValRegPairs: null,
        unaliasedObjIds: null,
      });
      const flowsBefore = ctx.epochs.flowEmit || 0;
      const cbsBefore = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
      const pathObsBefore = ctx.epochs.pathObs || 0;
      let calleeResult;
      let ctorUnaliasedObjIds = null;
      try {
        const analyse = getAnalyseFunction(ctx);
        calleeResult = await analyse(ctx.module, fn, calleeInit, ctx);
      } finally {
        const usedUnaliased = ctx.frame.unaliasedObjIds;
        ctorUnaliasedObjIds = (usedUnaliased && usedUnaliased.size > 0) ? Array.from(usedUnaliased) : null;
        popFrameEnv(ctx, savedFrame);
        if (ctorUnaliasedObjIds && ctorUnaliasedObjIds.length > 0) {
          if (!ctx.frame.unaliasedObjIds) ctx.frame.unaliasedObjIds = new Set();
          for (let ui = 0; ui < ctorUnaliasedObjIds.length; ui++) {
            ctx.frame.unaliasedObjIds.add(ctorUnaliasedObjIds[ui]);
          }
        }
      }
      if ((calleeResult && calleeResult.sliced) || ctx.step.instrSliced) {
        ctx.step.instrSliced = true;
        return { kind: 'sliced', state };
      }
      if (ctorReadLog && parentReadLog !== undefined) {
        if (ctorReadLog._fullScan) {
          parentReadLog._fullScan = true;
        } else {
          for (const rk of ctorReadLog) {
            parentReadLog.add(rk);
            if (!parentReadLog._full) continue;
            if (!ctorReadLog._full || ctorReadLog._full.has(rk)) {
              parentReadLog._full.add(rk);
            } else if (!parentReadLog._full.has(rk)) {
              const srcFields = ctorReadLog._fields ? ctorReadLog._fields.get(rk) : null;
              if (srcFields) {
                let dstFields = parentReadLog._fields.get(rk);
                if (!dstFields) {
                  dstFields = new Set();
                  parentReadLog._fields.set(rk, dstFields);
                }
                for (const fnm of srcFields) dstFields.add(fnm);
              } else {
                // Struct-only read in ctor: ensure parent tracks struct-only read (empty field set).
                if (!parentReadLog._fields.has(rk)) parentReadLog._fields.set(rk, new Set());
              }
            }
          }
        }
      }
      if (ctorSlotReadLog && parentSlotReadLog && ctorSlotReadLog.size > 0) {
        for (const sk of ctorSlotReadLog) parentSlotReadLog.add(sk);
      }
      const rawExitHeap = (calleeResult && calleeResult.exitState)
        ? D.overlayWithoutReadLog(calleeResult.exitState.heap)
        : null;
      const rawThrownHeap = (calleeResult && calleeResult.thrownHeap)
        ? D.overlayWithoutReadLog(calleeResult.thrownHeap)
        : null;
      const ctorRet = (calleeResult && calleeResult.exitState)
        ? computeCtorReturn(fn, calleeResult.exitState)
        : null;
      const flowsAfter = ctx.epochs.flowEmit || 0;
      const cbsAfter = ctx.events.registeredCallbacks ? ctx.events.registeredCallbacks.length : 0;
      const postEp = snapshotEpochs(ctx);
      if (ctorCacheAllowed && calleeResult && calleeResult.exitState &&
          !calleeResult.partial && !calleeResult.sliced && !(ctx.budget && ctx.budget.exceeded) &&
          flowsAfter === flowsBefore && cbsAfter === cbsBefore &&
          ctorReadLog && !ctorReadLog._fullScan &&
          epochCacheTag(postEp, inputsHaveRefProps) === epochKey) {
        let hasShapeSplit = false;
        if (!existedBefore && !useFreshInit && !ctorRet && calleeResult.exitVariants && calleeResult.exitVariants.length > 1) {
          let firstSig = null;
          for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
            const vs = calleeResult.exitVariants[vi];
            const c = vs && vs.heap ? D.overlayGet(vs.heap, workObjId) : null;
            if (!c || !c.fields) { firstSig = null; break; }
            const sig = Object.keys(c.fields).sort().join('\0') + '\x01' +
              (c.maybeAbsentFields && c.maybeAbsentFields.size > 0 ? Array.from(c.maybeAbsentFields).sort().join('\0') : '');
            if (firstSig === null) firstSig = sig;
            else if (firstSig !== sig) { hasShapeSplit = true; break; }
          }
        }
        if (!hasShapeSplit) {
          let readCellHasRefProps = false;
          let slotReadSnap = null;
          if (ctorSlotReadLog && ctorSlotReadLog.size > 0) {
            slotReadSnap = new Array(ctorSlotReadLog.size * 2);
            let ssi = 0;
            for (const sk of ctorSlotReadLog) {
              const sv = readLiveSlotFrame(mergedLiveSlots, sk);
              if (!inputsHaveRefProps && ctx.gens.hasRefinements && sv && valHasRefinedPropsCtor(sv, preEp.mutCount)) {
                readCellHasRefProps = true;
              }
              slotReadSnap[ssi++] = sk;
              slotReadSnap[ssi++] = sv;
            }
          }
          const fpKeys = new Set(ctorReadLog);
          const writtenHeapKeys = rawExitHeap ? Array.from(D.overlaysDelta(rawPreCtorHeap, rawExitHeap).keys) : [];
          let writtenPatch = null;
          let deletedKeys = null;
          if (writtenHeapKeys.length > 0) {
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
          let thrownPatch = null;
          if (rawThrownHeap && rawThrownHeap !== rawPreCtorHeap) {
            const tKeys = Array.from(D.overlaysDelta(rawPreCtorHeap, rawThrownHeap).keys);
            if (tKeys.length > 0) {
              thrownPatch = new Map();
              for (let ti = 0; ti < tKeys.length; ti++) {
                const tk = tKeys[ti];
                fpKeys.add(tk);
                const tv = D.overlayGetRaw(rawThrownHeap, tk);
                if (tv !== undefined) thrownPatch.set(tk, tv);
              }
            }
          }
          const readSnap = new Array(fpKeys.size * 2);
          let si = 0;
          for (const rk of fpKeys) {
            const rc = D.overlayGetRaw(rawPreCtorHeap, rk);
            if (!inputsHaveRefProps && ctx.gens.hasRefinements && rc && rc.fields) {
              for (const fk in rc.fields) {
                if (valHasRefinedPropsCtor(rc.fields[fk], preEp.mutCount)) { readCellHasRefProps = true; break; }
              }
            }
            readSnap[si++] = rk;
            readSnap[si++] = rc;
          }
          const ctorHasThrown = !!(calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM);
          const pathInvariant = (ctx.epochs.pathObs || 0) === pathObsBefore && !ctorHasThrown;
          const ce = {
            writtenHeapKeys: writtenHeapKeys.length > 0 ? writtenHeapKeys : null,
            writtenPatch,
            deletedKeys,
            thrownPatch,
            readSnap,
            slotReadSnap,
            unaliasedObjIds: ctorUnaliasedObjIds,
            requiredMutCount: readCellHasRefProps ? preEp.mutCount : null,
            mutatedRefinements: postEp.mutCount !== preEp.mutCount,
            _hotIdx: 0,
            ctorReturn: ctorRet,
            thrownValue: calleeResult.thrownValue || null,
            alwaysThrows: !!calleeResult.alwaysThrows,
            mayThrow: !!calleeResult.mayThrow,
          };
          if (!fn._ctorSummaryCache) fn._ctorSummaryCache = new Map();
          const storeKey = pathInvariant ? ctorFpAnyPKey : ctorFpKey;
          let bucket = fn._ctorSummaryCache.get(storeKey);
          if (!bucket) {
            bucket = { byFirst: null, empty: null };
            fn._ctorSummaryCache.set(storeKey, bucket);
          }
          if (readSnap.length >= 2) {
            if (!bucket.byFirst) bucket.byFirst = new Map();
            const firstId = readSnap[0];
            let fpMap = bucket.byFirst.get(firstId);
            if (!fpMap) { fpMap = new Map(); bucket.byFirst.set(firstId, fpMap); }
            const firstFp = D.cellCacheFingerprint(readSnap[1]);
            let list = fpMap.get(firstFp);
            if (!list) { list = []; fpMap.set(firstFp, list); }
            list.push(ce);
          } else {
            if (!bucket.empty) bucket.empty = [];
            bucket.empty.push(ce);
          }
        }
      }
      const preCtorHeap = rawPreCtorHeap;
      if (rawExitHeap) {
        const nextHeap = parentReadLog !== undefined
          ? D.overlayWithReadLog(rawExitHeap, parentReadLog)
          : rawExitHeap;
        newState = D.withHeap(newState, nextHeap);
        lastExitState = calleeResult.exitState;
        lastExitVariants = calleeResult.exitVariants || null;
        lastFn = fn;
        lastCachedReturn = null;
      }
      if (calleeResult && calleeResult.thrownValue && calleeResult.thrownValue.kind !== D.V.BOTTOM) {
        anyThrownVal = anyThrownVal ? D.join(anyThrownVal, calleeResult.thrownValue) : calleeResult.thrownValue;
        markEscapedArgsValue(ctx, calleeResult.thrownValue, true);
        if (calleeResult.alwaysThrows) {
          if (rawThrownHeap) {
            const nextTh = parentReadLog !== undefined
              ? D.overlayWithReadLog(rawThrownHeap, parentReadLog)
              : rawThrownHeap;
            newState = D.withHeap(newState, nextTh);
          }
          newState = finalizeFreshInitOnThrow(newState, calleeResult.thrownValue);
          newState = markDefiniteThrow(ctx, newState, calleeResult.thrownValue, loc);
          return { kind: 'throw', state: newState };
        }
        if (rawThrownHeap && rawThrownHeap !== newState.heap) {
          const tDelta = D.overlaysDelta(rawThrownHeap, preCtorHeap);
          let heapUpdates = null;
          for (const k of tDelta.keys) {
            const tc = D.overlayGet(rawThrownHeap, k);
            if (!tc) continue;
            const pc = D.overlayGet(preCtorHeap, k);
            if (tc === pc) continue;
            const sc = D.overlayGet(newState.heap, k);
            if (tc === sc) continue;
            if (!pc || !sc) {
              const merged = sc ? D.joinObject(sc, tc, null, null, { typeDB: ctx.typeDB }) : tc;
              if (merged !== sc) {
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
              const updated = Object.freeze(Object.assign({}, sc, { fields: Object.freeze(nf) }));
              if (!heapUpdates) heapUpdates = new Map();
              heapUpdates.set(k, updated);
            }
          }
          if (heapUpdates) {
            newState = D.withHeap(newState, D.overlayMergeMap(newState.heap, heapUpdates));
          }
        }
        newState = D.addPendingThrown(newState, calleeResult.thrownValue);
      } else if (calleeResult && calleeResult.mayThrow) {
        newState = markMayThrow(newState);
      }
    }

    const effCtorReturn = lastCachedReturn || computeCtorReturn(lastFn, lastExitState);
    return {
      kind: 'ok',
      state: newState,
      lastExitState,
      lastExitVariants,
      effCtorReturn,
      anyThrownVal,
    };
  }

  return { executeCtorChain };
}

module.exports = Object.freeze({ createCtorChain });

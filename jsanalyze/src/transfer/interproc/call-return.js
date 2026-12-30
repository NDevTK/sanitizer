// transfer/interproc/call-return.js — materializes caller exit-split
// branches (cached and fresh) and normal-vs-throw post-call state
// projections for invokeUserFunction.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const GEN = require('../../generations.js');
const { addGuardFacts, refineForBranch, refineClosureCellIfRead, refineImplicitProtoKeyReads } = require('../../worklist/refine.js');
const {
  applyWrittenPatchMap,
  coalesceSplitsForCaller,
  isValidParamNarrowing,
  paramSplitFp,
  paramCallabilityTag,
} = require('./recursion-helpers.js');
const { reattachCallerKeyTags } = require('./param-remap.js');

function refreshReplayRefinedProps(ctx, val) {
  if (!ctx || !val) return val;
  if (val.refinedProps) {
    if (GEN.refinementLive(ctx, val.refinedProps)) return val;
    const cloned = Object.freeze(Object.assign(Object.create(null), val.refinedProps));
    GEN.noteRefinement(ctx, val, cloned);
    return Object.freeze(Object.assign({}, val, { refinedProps: cloned }));
  }
  if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
    let changed = false;
    const nextVars = new Array(val.variants.length);
    for (let i = 0; i < val.variants.length; i++) {
      const v = val.variants[i];
      if (v && v.refinedProps && !GEN.refinementLive(ctx, v.refinedProps)) {
        const cloned = Object.freeze(Object.assign(Object.create(null), v.refinedProps));
        GEN.noteRefinement(ctx, v, cloned);
        nextVars[i] = Object.freeze(Object.assign({}, v, { refinedProps: cloned }));
        changed = true;
      } else {
        nextVars[i] = v;
      }
    }
    if (changed) return D.joinMany(nextVars, ctx.typeDB);
  }
  return val;
}

function propagateCallerParamKeyExclusions(st, callerDefs, argReg, nv, origArg) {
  if (!callerDefs) return st;
  st = refineClosureCellIfRead(st, callerDefs, argReg, nv);
  let newlyExcl = null;
  const spKeys = ['__proto__', 'constructor', 'prototype'];
  for (let si = 0; si < spKeys.length; si++) {
    const sk = spKeys[si];
    const tok = '!' + sk;
    if (D.keyValueExcludesProp(nv, sk, tok) && !D.keyValueExcludesProp(origArg, sk, tok)) {
      if (!newlyExcl) newlyExcl = [];
      newlyExcl.push(tok);
    }
  }
  if (newlyExcl) {
    st = addGuardFacts(st, callerDefs, argReg, D.freezeSet(newlyExcl));
  } else if (nv && nv.sanitizedFor && nv.sanitizedFor.size > 0) {
    st = refineImplicitProtoKeyReads(st, callerDefs, argReg, nv.sanitizedFor);
  }
  return st;
}

function buildCallReturn(args) {
  let {
    getCapturedSlotKeySet, isEmptyOverlayOver, markEscapedArgsValue, markMayThrow, writeHeapCell, applyFieldDeltaMapToHeap, cacheHit, calleeEnvCellId, calleeExitPath, calleeFn, calleeInit, calleeMayThrow, calleeResult, calleeThisDynKey, calleeThrownPath, callerFn, callerPath, callerThisArgReg, callerThisDynKey, callerWantsExitSplits, closureCaptures, ctx, effectiveArgs, hasParamCallabilitySplit, hasParamSanPostCond, hasParamTruthPostCond, hasStrongerExitPath, hasThrownHeapWeakening, instr, isFpHit, loc, normalPostState, paramAddedSan, paramToCallerDyn, paramTruth, paramTruthArgMap, parentBranchTestSyms, parentReadLog, preCallHeap, preCallState, rebindDynIdx, reboundExitDyn, returnValue, splitChangedParamIndices, splitDiscPropPairs, state, thisObjIdForDyn, thisValue, thrownValue
  } = args;
  const finishNonCachedReturn = () => {
    return buildCallReturnNonCached(args);
  };
  if (cacheHit && callerWantsExitSplits && preCallState &&
      calleeResult && Array.isArray(calleeResult.splitSummaries) &&
      calleeResult.splitSummaries.length >= 2) {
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
    const splitCount = calleeResult.splitSummaries.length;
    const splitBPaths = new Array(splitCount);
    const splitDead = new Array(splitCount);
    let anyNeedSmt = false;
    const splitNeedSmt = ctx.solverCheckPathSat ? new Array(splitCount) : null;
    for (let bi = 0; bi < splitCount; bi++) {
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
        ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
        bPath = sb.absPath;
      }
      if (bPath && bPath.value && bPath.value.kind === 'bool') {
        if (bPath.value.val === false) {
          if (callerPath !== null) {
            ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
            if (callerPath.incompatible || (sb.pathDelta && sb.pathDelta.incompatible)) {
              ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
            }
          }
          splitDead[bi] = true;
          continue;
        }
        if (bPath.value.val === true) bPath = null;
      }
      splitDead[bi] = false;
      splitBPaths[bi] = bPath;
      if (splitNeedSmt && bPath && bPath !== callerPath &&
          SMT.hasSym(bPath) && !bPath.incompatible && !SMT.tryWitnessSat(bPath)) {
        splitNeedSmt[bi] = true;
        anyNeedSmt = true;
      }
    }
    const buildReplayedSplits = () => {
      const replayedSplits = [];
      for (let bi = 0; bi < splitCount; bi++) {
        if (splitDead[bi]) continue;
        const sb = calleeResult.splitSummaries[bi];
        const bPath = splitBPaths[bi];
        let vs = preCallState;
      const hasThrownPatch = !!((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
        (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0));
      const hasDistinctThrownPath = !!(calleeThrownPath && calleeThrownPath !== callerPath);
      const isolateThrowSplit = !calleeFn.isAsync &&
        (calleeMayThrow || (thrownValue && thrownValue.kind !== D.V.BOTTOM)) &&
        (hasThrownPatch || hasDistinctThrownPath);
      if ((sb.writtenPatch && sb.writtenPatch.size > 0) ||
          (sb.writtenFieldPatch && sb.writtenFieldPatch.size > 0) ||
          (sb.deletedKeys && sb.deletedKeys.length > 0)) {
        let nextVh = D.overlayWithoutReadLog(vs.heap);
        if (sb.writtenPatch && sb.writtenPatch.size > 0) {
          nextVh = applyWrittenPatchMap(
            nextVh, sb.writtenPatch, sb.freshWriteKeys,
            vs, ctx, calleeFn && calleeFn.id, calleeResult.deadGcObjIds
          );
        }
        if (sb.writtenFieldPatch && sb.writtenFieldPatch.size > 0) {
          nextVh = applyFieldDeltaMapToHeap(nextVh, sb.writtenFieldPatch);
        }
        if (sb.deletedKeys && sb.deletedKeys.length > 0) {
          for (let di = 0; di < sb.deletedKeys.length; di++) {
            nextVh = D.overlaySet(nextVh, sb.deletedKeys[di], undefined);
          }
        }
        if (parentReadLog !== undefined) nextVh = D.overlayWithReadLog(nextVh, parentReadLog);
        vs = D.withHeap(vs, nextVh);
      }
      if (sb.envSnapshot) {
        const existingEnv = D.overlayGet(vs.heap, calleeEnvCellId);
        const envFields = existingEnv && existingEnv.fields
          ? Object.assign(Object.create(null), existingEnv.fields)
          : Object.create(null);
        for (const sk in sb.envSnapshot) {
          const sv = sb.envSnapshot[sk];
          envFields[sk] = envFields[sk] ? D.join(envFields[sk], sv) : sv;
        }
        vs = writeHeapCell(vs, calleeEnvCellId, Object.freeze({
          kind: 'Env',
          fields: Object.freeze(envFields),
          typeName: null,
          origin: loc,
        }));
      }
      if (bPath !== vs.path) vs = D.withPath(vs, bPath);
      const preserveKeyFresh = !((sb.writtenPatch && sb.writtenPatch.size > 0) ||
        (sb.writtenFieldPatch && sb.writtenFieldPatch.size > 0) ||
        (sb.deletedKeys && sb.deletedKeys.length > 0));
      const applyNarrowToCallerReg = (targetReg, val, origVal) => {
        const candVal = refreshReplayRefinedProps(ctx, reattachCallerKeyTags(val, origVal, preserveKeyFresh));
        if (!isValidParamNarrowing(candVal, origVal, preCallState.heap, ctx.typeDB)) return;
        let nv = candVal;
        const origIds = [];
        const seenOid = new Set();
        const collectOrigIds = (v) => {
          if (!v) return;
          if (v.assumptionIds) {
            for (let i = 0; i < v.assumptionIds.length; i++) {
              const id = v.assumptionIds[i];
              if (!seenOid.has(id)) { seenOid.add(id); origIds.push(id); }
            }
          }
          if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
            for (let vi = 0; vi < v.variants.length; vi++) collectOrigIds(v.variants[vi]);
          }
        };
        collectOrigIds(origVal);
        if (origIds.length > 0) {
          const have = new Set(nv.assumptionIds || []);
          const add = origIds.filter(id => !have.has(id));
          if (add.length > 0) nv = D.withAssumptionIds(nv, (nv.assumptionIds || []).concat(add));
        }
        vs = D.setReg(vs, targetReg, nv);
        vs = propagateCallerParamKeyExclusions(vs, callerDefs, targetReg, nv, origVal);
      };
      if (canBindArgs && sb.paramNarrowings && sb.paramNarrowings.length > 0) {
        for (let ni = 0; ni < sb.paramNarrowings.length; ni++) {
          const { pi, val } = sb.paramNarrowings[ni];
          if (pi >= instr.args.length) continue;
          const argReg = instr.args[pi];
          if (argReg == null) continue;
          const origArg = effectiveArgs[pi];
          if (!origArg || D.getReg(preCallState, argReg) !== origArg) continue;
          applyNarrowToCallerReg(argReg, val, origArg);
        }
      }
      if (sb.capNarrowings && sb.capNarrowings.length > 0 && instr && instr.liveBindings &&
          Array.isArray(closureCaptures) && closureCaptures.length > 0) {
        for (let ni = 0; ni < sb.capNarrowings.length; ni++) {
          const { slotKey, val } = sb.capNarrowings[ni];
          const callerReg = instr.liveBindings[slotKey];
          if (callerReg == null) continue;
          const origCap = D.getReg(preCallState, callerReg);
          if (!origCap) continue;
          let matchedCap = false;
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            const cap = closureCaptures[ci];
            if (cap && cap.slotKey === slotKey && cap.value &&
                (cap.value === origCap || D.equals(cap.value, origCap))) {
              matchedCap = true;
              break;
            }
          }
          if (!matchedCap) continue;
          applyNarrowToCallerReg(callerReg, val, origCap);
        }
      }
      if (sb.exitDynIdx) {
        const sbDyn = rebindDynIdx(
          sb.exitDynIdx,
          calleeThisDynKey,
          callerThisDynKey,
          callerThisDynKey === 'this' ? null : callerThisArgReg,
          thisObjIdForDyn,
          paramToCallerDyn
        );
        if (sbDyn && sbDyn.length > 0) {
          for (let di = 0; di < sbDyn.length; di++) {
            vs = D.setDynIdx(vs, sbDyn[di].key, sbDyn[di].entry);
          }
        }
      }
      if (!calleeFn.isAsync && !isolateThrowSplit) {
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
    const needReplayThrowSplit = !calleeFn.isAsync &&
      (calleeMayThrow || (thrownValue && thrownValue.kind !== D.V.BOTTOM)) &&
      ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
       (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0) ||
       (calleeThrownPath && calleeThrownPath !== callerPath));
    if (needReplayThrowSplit) {
      let throwSplitState = preCallState;
      if ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
          (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0)) {
        let thH = D.overlayWithoutReadLog(throwSplitState.heap);
        if (calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) {
          thH = applyWrittenPatchMap(
            thH, calleeResult.thrownPatch, calleeResult.freshThrownWriteKeys,
            throwSplitState, ctx, calleeFn && calleeFn.id, calleeResult.deadGcObjIds
          );
        }
        if (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0) {
          thH = applyFieldDeltaMapToHeap(thH, calleeResult.thrownFieldPatch);
        }
        if (parentReadLog !== undefined) thH = D.overlayWithReadLog(thH, parentReadLog);
        throwSplitState = D.withHeap(throwSplitState, thH);
      }
      const effThrownPath = calleeThrownPath || callerPath || null;
      if (effThrownPath !== throwSplitState.path) throwSplitState = D.withPath(throwSplitState, effThrownPath);
      const effErr = (thrownValue && thrownValue.kind !== D.V.BOTTOM)
        ? thrownValue
        : D.opaque([], 'Error', loc);
      throwSplitState = D.setDefiniteThrow(D.addPendingThrown(throwSplitState, effErr, ctx.typeDB), true);
      replayedSplits.push({ state: throwSplitState, value: D.bottom(), param0: null });
    }
    const finalReplayed = coalesceSplitsForCaller(
      replayedSplits, callerFn, instr ? instr.dest : null, preCallState.heap, ctx.typeDB
    );
    if (finalReplayed.length >= 2) {
      return { state, value: returnValue, splitOutputs: finalReplayed };
    }
    if (finalReplayed.length === 1) {
      return { state: finalReplayed[0].state, value: finalReplayed[0].value };
    }
    return finishNonCachedReturn();
    };
    if (anyNeedSmt) {
      return (async () => {
        for (let bi = 0; bi < splitCount; bi++) {
          if (!splitNeedSmt[bi]) continue;
          const sb = calleeResult.splitSummaries[bi];
          const verdict = await ctx.solverCheckPathSat(splitBPaths[bi]);
          if (verdict === 'unsat') {
            if (callerPath !== null) {
              ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
              if (callerPath.incompatible || (sb.pathDelta && sb.pathDelta.incompatible)) {
                ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
              }
            }
            splitDead[bi] = true;
          }
        }
        return buildReplayedSplits();
      })();
    }
    return buildReplayedSplits();
  }
  return finishNonCachedReturn();
}

function buildCallReturnNonCached(args) {
  let {
    getCapturedSlotKeySet, isEmptyOverlayOver, markEscapedArgsValue, markMayThrow, writeHeapCell, applyFieldDeltaMapToHeap, cacheHit, calleeEnvCellId, calleeExitPath, calleeFn, calleeInit, calleeMayThrow, calleeResult, calleeThisDynKey, calleeThrownPath, callerFn, callerPath, callerThisArgReg, callerThisDynKey, callerWantsExitSplits, closureCaptures, ctx, effectiveArgs, hasParamCallabilitySplit, hasParamSanPostCond, hasParamTruthPostCond, hasStrongerExitPath, hasThrownHeapWeakening, instr, isFpHit, loc, normalPostState, paramAddedSan, paramToCallerDyn, paramTruth, paramTruthArgMap, parentBranchTestSyms, parentReadLog, preCallHeap, preCallState, rebindDynIdx, reboundExitDyn, returnValue, splitChangedParamIndices, splitDiscPropPairs, state, thisObjIdForDyn, thisValue, thrownValue
  } = args;
  if (callerWantsExitSplits && preCallState &&
      calleeResult && Array.isArray(calleeResult.exitVariants) &&
      Array.isArray(calleeResult.exitVariantReturns) &&
      calleeResult.exitVariants.length === calleeResult.exitVariantReturns.length) {
    const splitOutputs = [];
    const splitBucketMap = new Map();
    const capturedKeys = calleeFn._finalSlotRegs ? getCapturedSlotKeySet(ctx) : null;
    const coldHasThrownHeap = !!(calleeResult.thrownHeap && calleeResult.thrownHeap !== preCallHeap &&
      !isEmptyOverlayOver(calleeResult.thrownHeap, preCallHeap));
    const coldIsolateThrow = !calleeFn.isAsync &&
      (calleeMayThrow || (thrownValue && thrownValue.kind !== D.V.BOTTOM)) &&
      (coldHasThrownHeap || (calleeThrownPath && calleeThrownPath !== callerPath));
    const splitDiscKeyFor = (ev, vs, vv, evDyn, splitParam0) => {
      let retKey;
      if (!vv || vv.kind === D.V.BOTTOM) {
        retKey = 'B';
      } else if (vv.kind === D.V.CONCRETE) {
        retKey = 'C:' + typeof vv.value + ':' + String(vv.value);
      } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
        retKey = 'O:' + vv.values.map(x => typeof x + ':' + String(x)).sort().join(',');
      } else if (vv.kind === D.V.OBJECT && vv.objId && ev.heap) {
        const rc = D.overlayGetRaw(ev.heap, vv.objId);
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
          let pSan = '';
          if (pv && pv.sanitizedFor && pv.sanitizedFor.size > 0) {
            pSan = Array.from(pv.sanitizedFor).sort().join(',');
          } else if (pv && pv.kind === D.V.DISJUNCT && Array.isArray(pv.variants)) {
            const vs = [];
            for (let vi2 = 0; vi2 < pv.variants.length; vi2++) {
              const u = pv.variants[vi2];
              if (u && u.sanitizedFor && u.sanitizedFor.size > 0) {
                vs.push((u.typeName || u.kind) + ':' + Array.from(u.sanitizedFor).sort().join(','));
              }
            }
            if (vs.length > 0) pSan = vs.sort().join(';');
          }
          if (pLbl || pSan) pKey += '|s' + pi + '=' + pLbl + '/' + pSan;
        }
      }
      if (splitChangedParamIndices && calleeFn.params && splitChangedParamIndices.length > 1) {
        for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
          const pi = splitChangedParamIndices[ci];
          const pv = D.getReg(ev, calleeFn.params[pi]);
          pKey += '|' + pi + '=' + (pv ? paramSplitFp(pv) : '');
        }
      } else if (hasParamCallabilitySplit && splitChangedParamIndices && calleeFn.params) {
        for (let ci = 0; ci < splitChangedParamIndices.length; ci++) {
          const pi = splitChangedParamIndices[ci];
          const pv = D.getReg(ev, calleeFn.params[pi]);
          const ct = paramCallabilityTag(pv, ctx.typeDB);
          if (ct) pKey += '|pt' + pi + '=' + ct;
        }
      }
      if (Array.isArray(closureCaptures) && closureCaptures.length > 0 && calleeInit) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cap = closureCaptures[ci];
          if (!cap || cap.innerReg == null || !cap.slotKey) continue;
          const origCap = D.getReg(calleeInit, cap.innerReg);
          const evCap = D.getReg(ev, cap.innerReg);
          if (origCap && evCap && evCap !== origCap && isValidParamNarrowing(evCap, origCap, ev.heap, ctx.typeDB)) {
            pKey += '|c:' + cap.slotKey + '=' + paramSplitFp(evCap);
          }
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
      const callerDefs = callerFn && callerFn._defs;
      if (calleeFn.params && calleeFn.params.length > 0 && effectiveArgs &&
          instr && Array.isArray(instr.args) &&
          !(instr.spreadIndices && instr.spreadIndices.length > 0)) {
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
            vs = propagateCallerParamKeyExclusions(vs, callerDefs, argReg, nv, origArg);
          }
        }
      }
      if (Array.isArray(closureCaptures) && closureCaptures.length > 0 &&
          instr && instr.liveBindings && calleeInit) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cap = closureCaptures[ci];
          if (!cap || cap.innerReg == null || !cap.slotKey) continue;
          const callerReg = instr.liveBindings[cap.slotKey];
          if (callerReg == null) continue;
          const origCap = D.getReg(preCallState, callerReg);
          const initCap = D.getReg(calleeInit, cap.innerReg);
          if (!origCap || !initCap || (origCap !== initCap && !D.equals(origCap, initCap))) continue;
          const evCap = D.getReg(ev, cap.innerReg);
          if (isValidParamNarrowing(evCap, origCap, ev.heap, ctx.typeDB)) {
            let nv = evCap;
            if (origCap.assumptionIds && origCap.assumptionIds.length > 0) {
              const have = new Set(nv.assumptionIds || []);
              const add = origCap.assumptionIds.filter(id => !have.has(id));
              if (add.length > 0) nv = D.withAssumptionIds(nv, (nv.assumptionIds || []).concat(add));
            }
            vs = D.setReg(vs, callerReg, nv);
            vs = propagateCallerParamKeyExclusions(vs, callerDefs, callerReg, nv, origCap);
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
      if (!calleeFn.isAsync && !coldIsolateThrow) {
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
          D.overlayGetRaw(ev.heap, p0.objId) && D.overlayGetRaw(ev.heap, p0.objId).kind === 'ClosureCell');
        if (p0 && p0.kind !== D.V.BOTTOM && !isClosureCellRef &&
            (p0 === orig0 || isValidParamNarrowing(p0, orig0, ev.heap, ctx.typeDB))) {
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
      if (coldIsolateThrow) {
        let throwSplitState = preCallState;
        if (coldHasThrownHeap) {
          const nextThHeap = parentReadLog !== undefined
            ? D.overlayWithReadLog(calleeResult.thrownHeap, parentReadLog)
            : calleeResult.thrownHeap;
          throwSplitState = D.withHeap(throwSplitState, nextThHeap);
        }
        const effThrownPath = calleeThrownPath || callerPath || null;
        if (effThrownPath !== throwSplitState.path) throwSplitState = D.withPath(throwSplitState, effThrownPath);
        const effErr = (thrownValue && thrownValue.kind !== D.V.BOTTOM)
          ? thrownValue
          : D.opaque([], 'Error', loc);
        throwSplitState = D.setDefiniteThrow(D.addPendingThrown(throwSplitState, effErr, ctx.typeDB), true);
        splitOutputs.push({ state: throwSplitState, value: D.bottom(), param0: null });
      }
      const finalSplits = coalesceSplitsForCaller(
        splitOutputs, callerFn, instr ? instr.dest : null, preCallState.heap, ctx.typeDB
      );
      if (finalSplits.length >= 2) {
        return { state, value: returnValue, splitOutputs: finalSplits };
      }
      if (finalSplits.length === 1) {
        return { state: finalSplits[0].state, value: finalSplits[0].value };
      }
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
          if (callerFn && callerFn._defs) {
            out = addGuardFacts(out, callerFn._defs, argReg, added);
          } else {
            const merged = curVal.sanitizedFor && curVal.sanitizedFor.size > 0
              ? D.freezeSet([...curVal.sanitizedFor, ...added])
              : added;
            out = D.setReg(out, argReg, D.withSanitizedFor(curVal, merged));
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
                out._fromBlock || null, callerBlocks || null, ctx.frame.blockId || null, ctx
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
      if (isFpHit) {
        if ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
            (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0)) {
          let thH = throwSplitState.heap;
          if (calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) {
            thH = applyWrittenPatchMap(
              thH, calleeResult.thrownPatch, calleeResult.freshThrownWriteKeys,
              throwSplitState, ctx, calleeFn && calleeFn.id, calleeResult.deadGcObjIds
            );
          }
          if (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0) {
            thH = applyFieldDeltaMapToHeap(thH, calleeResult.thrownFieldPatch);
          }
          throwSplitState = D.withHeap(throwSplitState, thH);
        }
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

module.exports = Object.freeze({
  buildCallReturn,
});

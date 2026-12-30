// transfer/interproc/summary-key.js — state-correlated k-CFA function summary
// cache key assembly, entry dynIdx/key-owner/same-value provenance seeding,
// and epoch/path/flow-metadata predicate builders extracted from
// transfer/interproc.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const { OP } = require('../../ir.js');
const D = require('../../domain.js');
const { REASONS } = require('../../assumptions.js');
const GEN = require('../../generations.js');
const { effectSummaryOf, snapshotEpochs, epochCacheTag } = require('../effects.js');
const { getFunctionById } = require('../primitives.js');
const {
  valueHasLiveEpochRefinedProps,
  valueFlowMetaSig,
} = require('./recursion-helpers.js');
const { valHasKeyOwnerTokens } = require('./param-remap.js');
const {
  rebindDynIdx,
  projectPathKeyForSyms,
  createStructCanonGetter,
  createAlphaCanonBuilders,
} = require('./alpha-canon.js');
const {
  UNMAPPABLE,
  remapObjIdsInVal,
} = require('../construct/ctor-canon.js');

function valueHasHeapHandle(root) {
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
}

function createSummaryKeyBuilder(deps, hooks) {
  const {
    canonicalSregRoot, getCapturedSlotKeySet, resolveOwnKeyRefToken, resolveSummaryArrRegToken,
  } = deps;
  const {
    heapIdentityTag, lookupCallerLiveSlot,
  } = hooks;

  function buildCallSummaryMeta(args) {
    const {
      activeForInKey, callOpts, calleeFn, callerPath, closureCaptures, ctx,
      effectiveArgs, instr, isArgDeadForRec, isTrueRecursive, normalParamCount,
      origCallerEffectiveArgs, origCallerThisValue, recFp, recFpParts, state,
      thisValue,
    } = args;
    let calleeInit = args.calleeInit;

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
      if (ctx.tamper.accessorSlotKeysWildcard) {
        slotFilterKeys = null;
      } else if (ctx.tamper.accessorSlotKeys && ctx.tamper.accessorSlotKeys.size > 0) {
        const combined = new Set(slotFilterKeys);
        for (const sk of ctx.tamper.accessorSlotKeys) combined.add(sk);
        slotFilterKeys = combined;
      }
    }
    const prevLiveSlots = ctx.frame.liveSlots || null;
    const parentSlotReadLog = ctx.frame.slotReadLog || null;
    const callerLiveBindings = (instr && instr.liveBindings) || null;
    const callerFn = (ctx && ctx.module && ctx.step.currentFnId)
      ? getFunctionById(ctx.module, ctx.step.currentFnId)
      : null;
    const callerFinalSlots = (callerFn && callerFn._finalSlotRegs) || null;
    let _capturedKeysCache;
    const getCallerCapturedKeys = () => {
      if (_capturedKeysCache === undefined) {
        _capturedKeysCache = callerFinalSlots ? getCapturedSlotKeySet(ctx) : null;
      }
      return _capturedKeysCache;
    };
    const matchSlotReadSnap = (slotSnap, checkFlowMeta, canonOidMap) => {
      if (!slotSnap || slotSnap.length === 0) return true;
      const ck = getCallerCapturedKeys();
      let remapMemo = null;
      for (let si = 0; si < slotSnap.length; si += 2) {
        let curVal = lookupCallerLiveSlot(prevLiveSlots, state, callerLiveBindings, callerFinalSlots, ck, slotSnap[si]);
        const cachedVal = slotSnap[si + 1];
        if (canonOidMap && curVal) {
          if (!remapMemo) remapMemo = new Map();
          curVal = remapObjIdsInVal(curVal, canonOidMap, remapMemo);
          if (curVal === UNMAPPABLE) return false;
        }
        if (curVal !== cachedVal) {
          if (!(curVal && cachedVal && D.equals(curVal, cachedVal))) return false;
          if (checkFlowMeta && valueFlowMetaSig(curVal) !== valueFlowMetaSig(cachedVal)) return false;
        }
      }
      return true;
    };
    let heapIndependentInputs = !eff.readsGlobalHeap && !ctx.tamper.builtinProtoTouched &&
      (!eff.observesThis || !valueHasHeapHandle(thisValue));
    if (heapIndependentInputs && calleeFn.params) {
      for (let i = 0; i < calleeFn.params.length; i++) {
        if (isArgDeadForRec(i)) continue;
        if (valueHasHeapHandle(D.getReg(calleeInit, calleeFn.params[i]))) {
          heapIndependentInputs = false;
          break;
        }
      }
    }
    if (heapIndependentInputs && effectiveArgs) {
      for (let i = 0; i < effectiveArgs.length; i++) {
        if (isArgDeadForRec(i)) continue;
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
    if (callOpts && callOpts.arrElemAlias && !isTrueRecursive && calleeFn.params) {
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
      D.getReg(state, instr.thisArg) === origCallerThisValue) ? instr.thisArg : null;
    const callerThisDef = (callerThisArgReg != null && callerFn && callerFn._defs)
      ? callerFn._defs.get(callerThisArgReg) : null;
    const callerThisDynKey = (callerThisDef && callerThisDef.op === OP.GET_THIS && !callerThisDef.isNewTarget)
      ? 'this' : (callerThisArgReg != null ? String(callerThisArgReg) : null);
    const calleeThisDynKey = calleeFn.isArrow ? null : 'this';
    let callerToParamDyn = null;
    let paramToCallerDyn = null;
    let directArgRegs = null;
    if (instr && Array.isArray(instr.args) &&
        !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
        !(instr.op === OP.CALL && (instr.methodName === 'call' || instr.methodName === 'apply') && instr.args.length !== effectiveArgs.length) &&
        Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
      const nMap = Math.min(calleeFn.params.length, instr.args.length);
      for (let pi = 0; pi < nMap; pi++) {
        if (isArgDeadForRec(pi)) continue;
        const pReg = calleeFn.params[pi];
        const aReg = instr.args[pi];
        if (pReg == null || aReg == null) continue;
        if (D.getReg(state, aReg) !== origCallerEffectiveArgs[pi]) continue;
        if (!directArgRegs) directArgRegs = [];
        directArgRegs[pi] = aReg;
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
    if (instr && instr.op === OP.CALL && instr.dest != null && instr.callee != null &&
        !(instr.spreadIndices && instr.spreadIndices.length > 0) &&
        instr.methodName !== 'call' && instr.methodName !== 'apply') {
      const calleeRegVal = D.getReg(state, instr.callee);
      if (calleeRegVal && D.disjunctVariants(calleeRegVal).some(cv => cv && cv.kind === D.V.CLOSURE && cv.functionId === calleeFn.id)) {
        if (!paramToCallerDyn) paramToCallerDyn = new Map();
        paramToCallerDyn.set(D.DYN_IDX_RET_REG, { part: 'r:' + instr.dest, trackReg: instr.dest });
      }
    }
    let entryKeyOwnerRel = null;
    let entryKeyOwnerTag = '';
    let entryParamSregBindings = null;
    if (directArgRegs && effectiveArgs && Array.isArray(calleeFn.params) && calleeFn.params.length > 0) {
      if (!calleeFn.usesArguments && !calleeFn.hasDirectEval) {
        for (let pi = 0; pi < directArgRegs.length; pi++) {
          const aReg = directArgRegs[pi];
          const pReg = calleeFn.params[pi];
          if (aReg == null || pReg == null || pi === calleeFn.restParamIndex) continue;
          const callerSTok = resolveSummaryArrRegToken(ctx, aReg, state);
          if (!callerSTok) continue;
          if (!entryParamSregBindings) entryParamSregBindings = [];
          entryParamSregBindings.push([pReg, callerSTok]);
        }
      }
      let anyArgHasKO = false;
      const nCheck = Math.min(calleeFn.params.length, effectiveArgs.length);
      for (let ai = 0; ai < nCheck; ai++) {
        if (ai === calleeFn.restParamIndex || isArgDeadForRec(ai)) continue;
        if (valHasKeyOwnerTokens(effectiveArgs[ai])) { anyArgHasKO = true; break; }
      }
      if (anyArgHasKO) {
        const tokToParamIndices = new Map();
        const sregRootToParamIndices = new Map();
        for (let pi = 0; pi < directArgRegs.length; pi++) {
          if (directArgRegs[pi] == null || pi === calleeFn.restParamIndex) continue;
          const cTok = resolveOwnKeyRefToken(ctx, state, directArgRegs[pi], false);
          if (cTok) {
            let list = tokToParamIndices.get(cTok);
            if (!list) { list = []; tokToParamIndices.set(cTok, list); }
            list.push(pi);
          }
          const sTok = resolveSummaryArrRegToken(ctx, directArgRegs[pi], state);
          if (sTok) {
            const sRoot = canonicalSregRoot(ctx, sTok);
            if (sRoot) {
              let slist = sregRootToParamIndices.get(sRoot);
              if (!slist) { slist = []; sregRootToParamIndices.set(sRoot, slist); }
              slist.push(pi);
            }
          }
        }
        if (tokToParamIndices.size > 0 || sregRootToParamIndices.size > 0) {
          const tagParts = [];
          const matchedInBTokToParamIndices = new Map();
          for (let ai = 0; ai < nCheck; ai++) {
            if (ai === calleeFn.restParamIndex || isArgDeadForRec(ai)) continue;
            const av = effectiveArgs[ai];
            if (!valHasKeyOwnerTokens(av)) continue;
            const vs = D.disjunctVariants(av);
            const matchedOwn = new Set();
            const matchedForIn = new Set();
            const matchedInB = new Set();
            let inBVariantHits = 0;
            let nonBottomVariants = 0;
            let argMatched = false;
            for (let vi = 0; vi < vs.length; vi++) {
              const u = vs[vi];
              if (!u || u.kind === D.V.BOTTOM) continue;
              nonBottomVariants++;
              if (u.ownKeyOf) {
                for (const tok of u.ownKeyOf) {
                  const pis = tokToParamIndices.get(tok);
                  if (pis) {
                    argMatched = true;
                    for (let k = 0; k < pis.length; k++) matchedOwn.add(pis[k]);
                  }
                }
              }
              if (u.forInOf) {
                for (const tok of u.forInOf) {
                  const pis = tokToParamIndices.get(tok);
                  if (pis) {
                    argMatched = true;
                    for (let k = 0; k < pis.length; k++) matchedForIn.add(pis[k]);
                  }
                }
              }
              if (u.inBoundsOf && sregRootToParamIndices.size > 0) {
                let uHitInB = false;
                const curSeEp = (ctx && ctx.epochs.arrShrink) || 0;
                for (const rawTok of u.inBoundsOf) {
                  let tok = rawTok;
                  if (typeof rawTok === 'string') {
                    const seIdx = rawTok.indexOf('@se:');
                    if (seIdx !== -1) {
                      if (Number(rawTok.slice(seIdx + 4)) !== curSeEp) continue;
                      tok = rawTok.slice(0, seIdx);
                    }
                  }
                  const tRoot = canonicalSregRoot(ctx, tok);
                  const pis = tRoot ? sregRootToParamIndices.get(tRoot) : null;
                  if (pis) {
                    argMatched = true;
                    uHitInB = true;
                    let mlist = matchedInBTokToParamIndices.get(tok);
                    if (!mlist) { mlist = []; matchedInBTokToParamIndices.set(tok, mlist); }
                    for (let k = 0; k < pis.length; k++) {
                      matchedInB.add(pis[k]);
                      if (mlist.indexOf(pis[k]) === -1) mlist.push(pis[k]);
                    }
                  }
                }
                if (uHitInB) inBVariantHits++;
              }
            }
            if (argMatched) {
              if (!entryKeyOwnerRel) {
                entryKeyOwnerRel = { argIndices: [], tokToParamIndices, inBTokToParamIndices: matchedInBTokToParamIndices };
              }
              entryKeyOwnerRel.argIndices.push(ai);
              const sub = [];
              if (matchedOwn.size > 0) sub.push('o:' + Array.from(matchedOwn).sort((a, b) => a - b).join('+'));
              if (matchedForIn.size > 0) sub.push('f:' + Array.from(matchedForIn).sort((a, b) => a - b).join('+'));
              if (matchedInB.size > 0) {
                const allV = (nonBottomVariants > 0 && inBVariantHits === nonBottomVariants) ? '!' : '?';
                sub.push('ib' + allV + ':' + Array.from(matchedInB).sort((a, b) => a - b).join('+'));
              }
              tagParts.push(ai + ':' + sub.join(','));
            }
          }
          if (tagParts.length > 0) {
            entryKeyOwnerTag = '|ko=' + tagParts.join(';');
          }
        }
      }
    }
    const entryReboundDynIdx = (!isTrueRecursive && state.dynIdx)
      ? rebindDynIdx(state.dynIdx, callerThisDynKey, calleeThisDynKey, null, thisObjIdForDyn, callerToParamDyn)
      : null;
    let entryDynCellChecksByKey = null;
    let entryDynKeys = null;
    let entryDynEntryByKey = null;
    let entryDynSrcKeyByKey = null;
    if (entryReboundDynIdx && entryReboundDynIdx.length > 0) {
      entryDynKeys = new Set();
      entryDynEntryByKey = new Map();
      entryDynSrcKeyByKey = new Map();
      const extractPartCellChecks = (part) => {
        if (!part) return null;
        if (part.startsWith('c:')) return [{ cid: part.slice(2), prop: null }];
        if (part.startsWith('own:c:')) return [{ cid: part.slice(6), prop: null }];
        if (part.startsWith('cell:')) return [{ cid: part.slice(5), prop: null }];
        if (part.startsWith('p:')) {
          const lc = part.lastIndexOf(':');
          if (lc > 2) return [{ cid: part.slice(2, lc), prop: part.slice(lc + 1) }];
          return null;
        }
        if (part.startsWith('own:p:')) {
          const lc = part.lastIndexOf(':');
          if (lc > 6) return [{ cid: part.slice(6, lc), prop: part.slice(lc + 1) }];
          return null;
        }
        if (calleeThisDynKey && thisObjIdForDyn) {
          const rpPre = 'rp:' + calleeThisDynKey + ':';
          if (part.startsWith(rpPre)) {
            return [{ cid: thisObjIdForDyn, prop: part.slice(rpPre.length) }];
          }
          const ownRpPre = 'own:' + rpPre;
          if (part.startsWith(ownRpPre)) {
            return [{ cid: thisObjIdForDyn, prop: part.slice(ownRpPre.length) }];
          }
        }
        let regName = null;
        if (part.startsWith('r:')) regName = part.slice(2);
        else if (part.startsWith('own:r:')) regName = part.slice(6);
        if (regName) {
          const rv = D.getReg(calleeInit, regName);
          if (rv && rv.kind !== D.V.BOTTOM) {
            const vs = D.disjunctVariants(rv);
            const cids = [];
            let allObj = true;
            for (let vi = 0; vi < vs.length; vi++) {
              const vv = vs[vi];
              if (!vv || vv.kind === D.V.BOTTOM) continue;
              if (vv.kind !== D.V.OBJECT || !vv.objId) { allObj = false; break; }
              if (cids.indexOf(vv.objId) === -1) cids.push(vv.objId);
            }
            if (allObj && cids.length > 0) {
              return cids.map(cid => ({ cid, prop: null }));
            }
          }
        }
        return null;
      };
      for (let di = 0; di < entryReboundDynIdx.length; di++) {
        const item = entryReboundDynIdx[di];
        calleeInit = D.setDynIdx(calleeInit, item.key, item.entry);
        entryDynKeys.add(item.key);
        entryDynEntryByKey.set(item.key, item.entry);
        if (item.srcKey) entryDynSrcKeyByKey.set(item.key, item.srcKey);
        const sep = item.key.indexOf('\0');
        const ro = sep !== -1 ? item.key.slice(0, sep) : '';
        const rk = sep !== -1 ? item.key.slice(sep + 1) : '';
        // `specialOnly` / `sameValRegs` entries can match register-only
        // `areSameValueRegs` / `findSpecialStableDynKeys` scans without reading
        // any heap cell, so only direct lookup entries can be cell-guarded.
        const hasSameValScan = !!(item.entry && (item.entry.specialOnly ||
          (item.entry.sameValRegs && item.entry.sameValRegs.length > 0)));
        const roChecks = hasSameValScan ? null : extractPartCellChecks(ro);
        const rkChecks = hasSameValScan ? null : extractPartCellChecks(rk);
        if ((roChecks && roChecks.length > 0) || (rkChecks && rkChecks.length > 0)) {
          if (!entryDynCellChecksByKey) entryDynCellChecksByKey = new Map();
          entryDynCellChecksByKey.set(item.key, { roChecks, rkChecks });
        }
      }
    }
    let calleeSameValPairs = null;
    let entrySameValTag = '';
    if (directArgRegs && directArgRegs.length >= 2 && Array.isArray(calleeFn.params) &&
        !calleeFn.usesArguments && !calleeFn.hasDirectEval) {
      const svTags = [];
      const nSv = Math.min(directArgRegs.length, calleeFn.params.length);
      for (let i = 0; i < nSv; i++) {
        if (i === calleeFn.restParamIndex) continue;
        const ri = directArgRegs[i];
        const pi = calleeFn.params[i];
        if (ri == null || pi == null) continue;
        for (let j = i + 1; j < nSv; j++) {
          if (j === calleeFn.restParamIndex) continue;
          const rj = directArgRegs[j];
          const pj = calleeFn.params[j];
          if (rj == null || pj == null) continue;
          if (D.areSameValueRegs(ctx, state, ri, rj)) {
            if (!calleeSameValPairs) calleeSameValPairs = new Set();
            const pk = pi < pj ? (pi + '\0' + pj) : (pj + '\0' + pi);
            calleeSameValPairs.add(pk);
            svTags.push(i + '=' + j);
          }
        }
      }
      if (svTags.length > 0) entrySameValTag = '|sv=' + svTags.join(',');
    }
    const pathKey = ctx.frame.path ? ctx.frame.path.expr : '';
    let _heapTagCache = null;
    const getHeapTag = () => {
      if (_heapTagCache === null) _heapTagCache = heapIdentityTag(ctx, calleeInit.heap);
      return _heapTagCache;
    };
    // Use assumption-ID-free fingerprints (`recFp`) for summary cache lookup so
    // semantically identical calls whose inputs accumulated extra audit
    // `assumptionIds` across loop iterations still hit the summary cache; any
    // extra caller assumptionIds are merged back onto the cached return/state
    // upon hit so assumption provenance stays intact.
    const fluentReturnThis = !!(
      thisValue && eff.returnsOnlyThis && !eff.observesThis &&
      !calleeFn.hasDirectEval && !calleeFn.isArrow && !calleeFn.isAsync && !calleeFn.isGenerator &&
      calleeFn.thisReg == null && !calleeFn.hasExplicitSuper
    );
    const noThisSafe = (
      (!eff.usesThis || (!eff.observesThis && !eff.returnsThis) || fluentReturnThis) &&
      !calleeFn.hasDirectEval && !calleeFn.isArrow &&
      calleeFn.thisReg == null && !calleeFn.hasExplicitSuper
    );
    const cacheArgsBaseFp = (noThisSafe && thisValue) ? recFpParts.noThis : recFp;
    const extraArgsTag = (elemAliasTag || '') + entryKeyOwnerTag + entrySameValTag;
    const cacheArgsFp = extraArgsTag ? (cacheArgsBaseFp + extraArgsTag) : cacheArgsBaseFp;
    const pureArgsFp = (heapIndependentInputs && !extraArgsTag && noThisSafe && thisValue)
      ? recFpParts.noThis
      : cacheArgsFp;
    const canParamMask = !!(
      Array.isArray(calleeFn.params) && recFpParts.paramFps &&
      !calleeFn.usesArguments && !calleeFn.hasDirectEval &&
      calleeFn.restParamIndex == null && !calleeFn.isGenerator &&
      !calleeFn.isAsync && !elemAliasTag
    );
    const parseMaskStr = (maskStr) => {
      const bar1 = maskStr.indexOf('|');
      if (bar1 < 0) return { pBits: maskStr, thisUsed: true, cBits: null };
      const bar2 = maskStr.indexOf('|', bar1 + 1);
      return {
        pBits: maskStr.slice(0, bar1),
        thisUsed: maskStr[bar1 + 1] !== '0',
        cBits: bar2 >= 0 ? maskStr.slice(bar2 + 1) : null,
      };
    };
    const buildMaskedArgsFp = (maskStr) => {
      const { pBits, thisUsed, cBits } = parseMaskStr(maskStr);
      const pfs = recFpParts.paramFps;
      if (pBits.length !== pfs.length) return null;
      const parts = ['pm=', maskStr, '|p='];
      for (let i = 0; i < pfs.length; i++) {
        parts.push(pBits[i] === '1' ? pfs[i] : '*', ',');
      }
      if (cBits !== null) {
        const cfs = recFpParts.capFps;
        const nCaps = cfs ? cfs.length : 0;
        if (cBits.length !== nCaps) return null;
        if (nCaps > 0) {
          parts.push('|c=');
          for (let i = 0; i < nCaps; i++) {
            if (cfs[i] === null) continue;
            parts.push(cBits[i] === '1' ? cfs[i] : '*', ',');
          }
        }
      } else if (recFpParts.capsPart) {
        parts.push(recFpParts.capsPart);
      }
      if (!noThisSafe && thisUsed && recFpParts.thisPart) parts.push(recFpParts.thisPart);
      if (extraArgsTag) parts.push(extraArgsTag);
      return parts.join('');
    };
    // Structured snapshot of every non-heap side-channel mutation epoch on `ctx`.
    // `ctx.epochs.mutCount` is strictly the `refinedProps` liveness epoch; include it
    // in `epochKey` only when the call's inputs actually carry live `refinedProps`,
    // so unrelated opaque-property writes elsewhere in the program do not bust
    // every function summary cache. On cache hits whose cached walk bumped
    // `_mutCount`, bump `_mutCount` on replay so caller `refinedProps` stay sound.
    const valHasRefinedProps = (root, entryMutCount) => valueHasLiveEpochRefinedProps(ctx, root, entryMutCount);
    const liveRefPropsFp = (root) => {
      if (!root || !ctx.gens.hasRefinements) return '';
      const epMap = ctx.gens.refinementEpoch;
      if (root.kind !== D.V.DISJUNCT) {
        if (!root.refinedProps || !GEN.refinementLive(ctx, root.refinedProps)) return '';
        const ks = Object.keys(root.refinedProps).sort();
        if (ks.length === 0) return '';
        let s = (epMap.has(root.refinedProps) ? '*' : '!') + '{';
        for (let ki = 0; ki < ks.length; ki++) {
          if (ki > 0) s += ',';
          s += ks[ki] + '=' + D.valueFingerprint(root.refinedProps[ks[ki]], true);
        }
        return s + '}';
      }
      if (!root.refinedProps && Array.isArray(root.variants)) {
        let anyCandidate = false;
        const vs = root.variants;
        for (let i = 0; i < vs.length; i++) {
          const cv = vs[i];
          if (cv && (cv.refinedProps || cv.kind === D.V.DISJUNCT)) {
            anyCandidate = true;
            break;
          }
        }
        if (!anyCandidate) return '';
      }
      const parts = [];
      const st = [root];
      const seen = new Set();
      while (st.length > 0) {
        const v = st.pop();
        if (!v || seen.has(v)) continue;
        seen.add(v);
        if (v.refinedProps && GEN.refinementLive(ctx, v.refinedProps)) {
          const ks = Object.keys(v.refinedProps).sort();
          if (ks.length > 0) {
            const pfx = epMap.has(v.refinedProps) ? '*' : '!';
            let s = pfx + '{';
            for (let ki = 0; ki < ks.length; ki++) {
              if (ki > 0) s += ',';
              s += ks[ki] + '=' + D.valueFingerprint(v.refinedProps[ks[ki]], true);
            }
            s += '}';
            parts.push(s);
          }
        }
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let i = 0; i < v.variants.length; i++) st.push(v.variants[i]);
        }
      }
      return parts.length > 0 ? parts.join('+') : '';
    };
    const liveKeyDelFp = (root) => {
      if (!root || root.kind === D.V.BOTTOM) return '';
      if (root.kind !== D.V.DISJUNCT) {
        return root.keyFresh ? 'kf1' : '';
      }
      const vs = root.variants;
      if (!vs || vs.length === 0) return '';
      let has = false;
      let allFresh = true;
      for (let i = 0; i < vs.length; i++) {
        const v = vs[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.keyFresh) {
          has = true;
        } else if ((v.ownKeyOf && v.ownKeyOf.size > 0) || (v.forInOf && v.forInOf.size > 0)) {
          allFresh = false;
        }
      }
      return has ? (allFresh ? 'kf1' : 'kf0') : '';
    };
    const combineInputEpochFp = (root) => {
      const rp = ctx.gens.hasRefinements ? liveRefPropsFp(root) : '';
      const kd = liveKeyDelFp(root);
      if (rp && kd) return rp + '|' + kd;
      return rp || kd;
    };
    let liveRpTag = '';
    let rpThisPart = '';
    let rpArgParts = null;
    let rpCapParts = null;
    {
      const rpParts = [];
      const tRp = noThisSafe ? '' : combineInputEpochFp(thisValue);
      if (tRp) { rpThisPart = 't:' + tRp; rpParts.push(rpThisPart); }
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) {
          if (isArgDeadForRec(ai)) continue;
          const aRp = combineInputEpochFp(effectiveArgs[ai]);
          if (aRp) {
            const tok = 'a' + ai + ':' + aRp;
            rpParts.push(tok);
            if (!rpArgParts) rpArgParts = new Map();
            rpArgParts.set(ai, tok);
          }
        }
      }
      if (closureCaptures) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cRp = combineInputEpochFp(closureCaptures[ci] && closureCaptures[ci].value);
          if (cRp) {
            const tok = 'c' + ci + ':' + cRp;
            rpParts.push(tok);
            if (!rpCapParts) rpCapParts = new Map();
            rpCapParts.set(ci, tok);
          }
        }
      }
      if (rpParts.length > 0) liveRpTag = '|rp=' + rpParts.join(';');
    }
    const preEp = snapshotEpochs(ctx);
    const baseEpochKey = epochCacheTag(preEp, false);
    const epochKey = baseEpochKey + liveRpTag;
    const buildMaskedEpochKey = (maskStr) => {
      if (!liveRpTag) return baseEpochKey;
      const { pBits, thisUsed, cBits } = parseMaskStr(maskStr);
      const parts = [];
      if (rpThisPart && thisUsed) parts.push(rpThisPart);
      if (rpArgParts) {
        for (let ai = 0; ai < pBits.length; ai++) {
          if (pBits[ai] === '1') {
            const tok = rpArgParts.get(ai);
            if (tok) parts.push(tok);
          }
        }
      }
      if (rpCapParts) {
        for (const [ci, tok] of rpCapParts) {
          if (!cBits || cBits[ci] === '1') parts.push(tok);
        }
      }
      return parts.length > 0 ? (baseEpochKey + '|rp=' + parts.join(';')) : baseEpochKey;
    };
    const parentBranchTestSyms = ctx.frame.branchTestSyms || null;
    const pathProjOk = (entry) => {
      if (!entry || !entry.testedSyms || entry.testedSyms.size === 0) return true;
      const pk = projectPathKeyForSyms(callerPath, entry.testedSyms);
      return pk !== null && pk === entry.projPathKey;
    };
    const hasPureKeys = !!(heapIndependentInputs && !elemAliasTag);
    let _pureCacheKey = null;
    let _pureAnyPathKey = null;
    let _baseCacheKey = null;
    let _siteCacheKeyNoFk = null;
    let _siteCacheKey = null;
    let _fpBaseKey = null;
    let _fpSiteKeyNoFk = null;
    let _fpSiteKey = null;
    let _fpAnyPBaseKey = null;
    let _fpAnyPSiteKeyNoFk = null;
    let _fpAnyPSiteKey = null;
    const getPureCacheKey = () => {
      if (!hasPureKeys) return null;
      if (_pureCacheKey === null) _pureCacheKey = 'b=' + calleeFn.id + '|a=' + pureArgsFp + '|p=' + pathKey + epochKey;
      return _pureCacheKey;
    };
    const getPureAnyPathKey = () => {
      if (!hasPureKeys) return null;
      if (_pureAnyPathKey === null) _pureAnyPathKey = 'b=' + calleeFn.id + '|a=' + pureArgsFp + '|p=*' + epochKey;
      return _pureAnyPathKey;
    };
    const getBaseCacheKey = () => {
      if (_baseCacheKey === null) {
        _baseCacheKey = 'b=' + calleeFn.id + '|a=' + cacheArgsFp + '|h=' + getHeapTag() + '|p=' + pathKey + epochKey;
      }
      return _baseCacheKey;
    };
    const getSiteCacheKeyNoFk = () => {
      if (_siteCacheKeyNoFk === null) _siteCacheKeyNoFk = getBaseCacheKey() + '|cs=' + instr._id;
      return _siteCacheKeyNoFk;
    };
    const getSiteCacheKey = () => {
      if (_siteCacheKey === null) {
        const base = getSiteCacheKeyNoFk();
        _siteCacheKey = activeForInKey ? (base + '|fk=' + activeForInKey) : base;
      }
      return _siteCacheKey;
    };
    const getFpBaseKey = () => {
      if (_fpBaseKey === null) _fpBaseKey = 'fp=' + calleeFn.id + '|a=' + cacheArgsFp + '|p=' + pathKey + epochKey;
      return _fpBaseKey;
    };
    const getFpSiteKeyNoFk = () => {
      if (_fpSiteKeyNoFk === null) _fpSiteKeyNoFk = getFpBaseKey() + '|cs=' + instr._id;
      return _fpSiteKeyNoFk;
    };
    const getFpSiteKey = () => {
      if (_fpSiteKey === null) {
        const base = getFpSiteKeyNoFk();
        _fpSiteKey = activeForInKey ? (base + '|fk=' + activeForInKey) : base;
      }
      return _fpSiteKey;
    };
    const getFpAnyPBaseKey = () => {
      if (_fpAnyPBaseKey === null) _fpAnyPBaseKey = 'fp=' + calleeFn.id + '|a=' + cacheArgsFp + '|p=*' + epochKey;
      return _fpAnyPBaseKey;
    };
    const getFpAnyPSiteKeyNoFk = () => {
      if (_fpAnyPSiteKeyNoFk === null) _fpAnyPSiteKeyNoFk = getFpAnyPBaseKey() + '|cs=' + instr._id;
      return _fpAnyPSiteKeyNoFk;
    };
    const getFpAnyPSiteKey = () => {
      if (_fpAnyPSiteKey === null) {
        const base = getFpAnyPSiteKeyNoFk();
        _fpAnyPSiteKey = activeForInKey ? (base + '|fk=' + activeForInKey) : base;
      }
      return _fpAnyPSiteKey;
    };
    const parentReadLog = state.heap ? state.heap._readLog : undefined;
    const rawPreCallHeap = D.overlayWithoutReadLog(calleeInit.heap);

    let _structCanonGetter = null;
    const getStructCanon = () => {
      if (!_structCanonGetter) {
        _structCanonGetter = createStructCanonGetter({
          activeForInKey, cacheArgsFp, calleeFn, calleeInit, closureCaptures, ctx, eff, effectiveArgs, elemAliasTag, epochKey, extraArgsTag, heapIndependentInputs, instr, isArgDeadForRec, liveRpTag, noThisSafe, pathKey, rawPreCallHeap, recFpParts, thisValue,
        });
      }
      return _structCanonGetter();
    };
    let _alphaBuilders = null;
    const ensureAlphaBuilders = () => {
      if (!_alphaBuilders) {
        _alphaBuilders = createAlphaCanonBuilders({
          activeForInKey, calleeFn, calleeInit, callerPath, closureCaptures, ctx, effectiveArgs, epochKey, extraArgsTag, heapIndependentInputs, instr, isArgDeadForRec, noThisSafe, pathKey, recFpParts, thisValue,
        });
      }
      return _alphaBuilders;
    };
    const buildAlphaCanonFor = (maskStr, pureOk, epKey) => ensureAlphaBuilders().buildAlphaCanonFor(maskStr, pureOk, epKey);
    const getAlphaCanon = () => ensureAlphaBuilders().getAlphaCanon();

    let flowInputKeyCache = null;
    const getFlowInputKey = () => {
      if (flowInputKeyCache !== null) return flowInputKeyCache;
      const parts = [
        ctx.frame.handlerContext || '',
        (ctx.step.stateAssumptionIds && ctx.step.stateAssumptionIds.length > 0) ? ctx.step.stateAssumptionIds.join(',') : '',
        thisValue ? valueFlowMetaSig(thisValue) : '',
      ];
      if (effectiveArgs) {
        for (let ai = 0; ai < effectiveArgs.length; ai++) {
          if (isArgDeadForRec(ai)) continue;
          const s = valueFlowMetaSig(effectiveArgs[ai]);
          if (s) parts.push('a' + ai + '=' + s);
        }
      }
      if (closureCaptures) {
        for (let ci = 0; ci < closureCaptures.length; ci++) {
          const cv = closureCaptures[ci] && closureCaptures[ci].value;
          const s = cv ? valueFlowMetaSig(cv) : '';
          if (s) parts.push('c' + ci + '=' + s);
        }
      }
      flowInputKeyCache = parts.join('\x1f');
      return flowInputKeyCache;
    };
    const exactFlowOk = (e) => {
      if (!e || !e.exactFlowOnly) return true;
      if (e.exactFlowRollbackEpoch !== (ctx.epochs.recRollback || 0)) return false;
      if (e.exactFlowTaintArr !== ctx.taintFlows) return false;
      if (e.exactFlowTaintEnabled !== (ctx.taintEnabled !== false)) return false;
      return e.exactFlowInputKey === getFlowInputKey();
    };

    return {
      calleeInit,
      meta: {
        baseEpochKey,
        buildAlphaCanonFor,
        buildMaskedArgsFp,
        buildMaskedEpochKey,
        cacheAllowed,
        cacheArgsFp,
        calleeSameValPairs,
        calleeThisDynKey,
        callerFinalSlots,
        callerFn,
        callerLiveBindings,
        callerThisArgReg,
        callerThisDynKey,
        canParamMask,
        directArgRegs,
        eff,
        entryDynCellChecksByKey,
        entryDynEntryByKey,
        entryDynKeys,
        entryDynSrcKeyByKey,
        entryKeyOwnerRel,
        entryParamSregBindings,
        epochKey,
        exactFlowOk,
        extraArgsTag,
        getAlphaCanon,
        getBaseCacheKey,
        getCallerCapturedKeys,
        getFlowInputKey,
        getFpAnyPBaseKey,
        getFpAnyPSiteKey,
        getFpAnyPSiteKeyNoFk,
        getFpBaseKey,
        getFpSiteKey,
        getFpSiteKeyNoFk,
        getHeapTag,
        getPureAnyPathKey,
        getPureCacheKey,
        getSiteCacheKey,
        getSiteCacheKeyNoFk,
        getStructCanon,
        hasPureKeys,
        matchSlotReadSnap,
        noThisSafe,
        paramToCallerDyn,
        parentBranchTestSyms,
        parentReadLog,
        parentSlotReadLog,
        pathKey,
        pathProjOk,
        preEp,
        rawPreCallHeap,
        slotFilterKeys,
        thisObjIdForDyn,
        valHasRefinedProps,
        valueHasHeapHandle,
      },
    };
  }

  return {
    buildCallSummaryMeta,
  };
}

module.exports = Object.freeze({
  createSummaryKeyBuilder,
});

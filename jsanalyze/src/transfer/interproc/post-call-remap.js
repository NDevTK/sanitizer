// transfer/interproc/post-call-remap.js — post-call side-effect replay,
// canonical key-owner & valId remapping, heap-delta application, and
// recursive fixpoint thrown-heap weakening.
//
// Strictly iterative; zero catch clauses; zero circular requires.

'use strict';

const D = require('../../domain.js');
const GEN = require('../../generations.js');
const {
  applyWrittenPatchMap,
  getOrCreateSccObs,
  resolveEffectiveHeadRf,
} = require('./recursion-helpers.js');
const { recordRecPassObservation } = require('./rec-obs-widen.js');
const {
  remapCellKeyOwners,
  remapFieldDeltaKeyOwners,
  remapHeapDeltaKeyOwners,
  remapValIdInCell,
  remapValIdInFieldDelta,
  remapValIdInHeapKeys,
  remapValIdInVal,
  remapValKeyOwners,
} = require('./param-remap.js');
const { mergeJsonPropCallableKeysIntoCtx } = require('../props/json-closure.js');

function replayAndRemapCalleeResult(args) {
  let { applyFieldDeltaMapToHeap, cacheHit, calleeFn, calleeInit, calleeResult, closureCaptures, ctx, directArgRegs, effectiveArgs, enclosingSccHead, entryCanonToVid, entryValIdCellKeys, existingRecRoot, invalidateAllCelDomSubtreeHtml, isEmptyOverlayOver, isFpHit, origCallerClosureCaptures, origCallerEffectiveArgs, origCallerThisValue, parentReadLog, preCallHeap, preCallState, rawPreCallHeap, recMemberKey, resolveOwnKeyRefToken, resolveSummaryArrRegToken, state, thisValue } = args;
  if (cacheHit && calleeResult) {
    const se = calleeResult.ctxSideEffects;
    if (se) {
      if (se.bpTouched) ctx.tamper.builtinProtoTouched = true;
      if (se.opaqueMeta) ctx.opaque.metaMutated = true;
      if (se.opaqueIntegrity) ctx.opaque.integrityMutated = true;
      if (se.opaqueNonEnum) ctx.opaque.nonEnumMutated = true;
      if (se.opaqueToStringTag) ctx.opaque.toStringTagMutated = true;
      if (se.opaqueArrayNonIdx) ctx.opaque.arrayNonIdxMutated = true;
      if (se.opaqueArraySparse) ctx.opaque.arraySparseMutated = true;
      if (se.opaqueJsonPropDeleted) {
        ctx.opaque.jsonPropDeleted = true;
        ctx.opaque.jsonPropDeletedEpoch = (ctx.opaque.jsonPropDeletedEpoch || 0) + 1;
        state = D.stripKeyFreshFromState(state, true);
        if (preCallState) preCallState = D.stripKeyFreshFromState(preCallState, true);
      }
      if (se.opaqueJsonProp) ctx.opaque.jsonPropMutated = true;
      if (se.opaqueJsonPropCallable) ctx.opaque.jsonPropCallableWritten = true;
      if (se.opaqueJsonPropCallableKeys) mergeJsonPropCallableKeysIntoCtx(ctx, se.opaqueJsonPropCallableKeys);
      if (se.opaqueJsonTree) ctx.opaque.jsonTreeMutated = true;
      if (se.opaqueJsonOrProto) ctx.opaque.jsonOrProtoMutated = true;
      if (se.opaqueJsonOrProtoExotic) ctx.opaque.jsonOrProtoExoticWritten = true;
      if (se.domSubtreeInvalidated) {
        state = invalidateAllCelDomSubtreeHtml(state, ctx);
        if (preCallState) preCallState = invalidateAllCelDomSubtreeHtml(preCallState, null);
      }
      if (se.jsonEscDelta && se.jsonEscDelta.length > 0 && ctx.opaque.jsonEscapedObjIds) {
        const prevSz = ctx.opaque.jsonEscapedObjIds.size;
        for (let ji = 0; ji < se.jsonEscDelta.length; ji++) {
          const oid = se.jsonEscDelta[ji];
          ctx.opaque.jsonEscapedObjIds.add(oid);
          if (ctx.opaque.jsonEscapedLastCell) ctx.opaque.jsonEscapedLastCell.delete(oid);
        }
        if (ctx.opaque.jsonEscapedObjIds.size !== prevSz) ctx.opaque.jsonEscapedVer++;
      }
      if (se.jsonProtoEscDelta && se.jsonProtoEscDelta.length > 0 && ctx.opaque.jsonOrProtoEscapedObjIds) {
        const prevSz = ctx.opaque.jsonOrProtoEscapedObjIds.size;
        for (let ji = 0; ji < se.jsonProtoEscDelta.length; ji++) {
          const oid = se.jsonProtoEscDelta[ji];
          ctx.opaque.jsonOrProtoEscapedObjIds.add(oid);
          if (ctx.opaque.jsonOrProtoEscapedLastCell) ctx.opaque.jsonOrProtoEscapedLastCell.delete(oid);
        }
        if (ctx.opaque.jsonOrProtoEscapedObjIds.size !== prevSz) ctx.opaque.jsonOrProtoEscapedVer++;
      }
      if (se.pwDelta && se.pwDelta.length > 0) {
        if (!ctx.tamper.protoWrites) ctx.tamper.protoWrites = new Map();
        let anyAdded = false;
        for (let pi = 0; pi < se.pwDelta.length; pi++) {
          const [pk, entries] = se.pwDelta[pi];
          let list = ctx.tamper.protoWrites.get(pk);
          if (!list) { list = []; list._ver = 0; ctx.tamper.protoWrites.set(pk, list); }
          for (let ei = 0; ei < entries.length; ei++) {
            const ent = entries[ei];
            if (list.indexOf(ent) === -1) {
              list.push(ent);
              list._ver = (list._ver || 0) + 1;
              anyAdded = true;
            }
          }
        }
        if (anyAdded && ctx.tamper.protoReadCache) ctx.tamper.protoReadCache.clear();
      }
      if (se.skDelta && se.skDelta.length > 0) {
        for (let si = 0; si < se.skDelta.length; si++) {
          ctx.alloc.multiSingletonKeyIds.add(se.skDelta[si]);
        }
      }
      if (se.invDelta && se.invDelta.length > 0) {
        for (let ii = 0; ii < se.invDelta.length; ii++) {
          GEN.invalidateSource(ctx, se.invDelta[ii]);
        }
      }
    }
    if (calleeResult.writtenHeapKeys) {
      for (let wi = 0; wi < calleeResult.writtenHeapKeys.length; wi++) {
        const wk = calleeResult.writtenHeapKeys[wi];
        if (typeof wk === 'string' && wk.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
        if (ctx.alloc.singletonObjIds.size > 0 && D.overlayGetRaw(preCallHeap, wk)) {
          ctx.alloc.singletonObjIds.delete(wk);
          ctx.alloc.multiAllocObjIds.add(wk);
        }
      }
    }
    if (ctx.alloc.singletonFnCells.size > 0) {
      const dropFnCellsFromVal = (root) => {
        if (!root || root.kind === D.V.BOTTOM) return;
        const vs = D.disjunctVariants(root);
        for (let vi = 0; vi < vs.length; vi++) {
          const vv = vs[vi];
          if (vv && vv.kind === D.V.CLOSURE && vv.fnCell && ctx.alloc.singletonFnCells.has(vv.fnCell)) {
            ctx.alloc.singletonFnCells.delete(vv.fnCell);
            ctx.alloc.multiAllocFnCells.add(vv.fnCell);
          }
        }
      };
      if (calleeResult.returnValue) dropFnCellsFromVal(calleeResult.returnValue);
      if (calleeResult.thrownValue) dropFnCellsFromVal(calleeResult.thrownValue);
      if (calleeResult.splitSummaries) {
        for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
          const sb = calleeResult.splitSummaries[bi];
          dropFnCellsFromVal(sb.value);
          if (sb.exitDynIdx) {
            for (const dk in sb.exitDynIdx) {
              const de = sb.exitDynIdx[dk];
              if (de && de.val) dropFnCellsFromVal(de.val);
            }
          }
        }
      }
      if (calleeResult.writtenPatch) {
        for (const cell of calleeResult.writtenPatch.values()) {
          if (cell && cell.fields) {
            for (const fk in cell.fields) dropFnCellsFromVal(cell.fields[fk]);
          }
        }
      }
      if (calleeResult.writtenFieldPatch) {
        for (const delta of calleeResult.writtenFieldPatch.values()) {
          if (delta && delta.isRecencyJoinDelta && delta.summaryCell && delta.summaryCell.fields) {
            for (const fk in delta.summaryCell.fields) dropFnCellsFromVal(delta.summaryCell.fields[fk]);
          } else if (delta && delta.entries) {
            for (let ei = 0; ei < delta.entries.length; ei++) {
              if (delta.entries[ei].hasVal) dropFnCellsFromVal(delta.entries[ei].val);
            }
          }
        }
      }
    }
  } else if (calleeResult && calleeResult.hadOpaqueDelete) {
    state = D.stripKeyFreshFromState(state, false);
  }
  if (calleeResult && calleeResult.hasCanonKeyOwners) {
    if (ctx && ctx.epochs) {
      ctx.epochs.actKeyOwnerMint = (ctx.epochs.actKeyOwnerMint || 0) + 1;
      ctx.epochs.seTokMint = (ctx.epochs.seTokMint || 0) + 1;
    }
    const canonToCaller = new Map();
    if (directArgRegs && Array.isArray(calleeFn.params)) {
      for (let pi = 0; pi < directArgRegs.length; pi++) {
        const aReg = directArgRegs[pi];
        if (aReg == null || pi === calleeFn.restParamIndex) continue;
        const toks = [];
        const cTok = resolveOwnKeyRefToken(ctx, state, aReg, true);
        if (cTok) toks.push(cTok);
        const av = effectiveArgs && effectiveArgs[pi];
        if (av && av.kind === D.V.OBJECT && av.objId && state.heap) {
          const ac = D.overlayGet(state.heap, av.objId);
          if (!ac || !ac.isSummary) {
            if (toks.indexOf(av.objId) === -1) toks.push(av.objId);
          }
        }
        if (toks.length > 0) canonToCaller.set('p:' + pi, toks);
        const sToks = [];
        const csTok = resolveSummaryArrRegToken(ctx, aReg);
        if (csTok) sToks.push(csTok);
        if (av && av.kind === D.V.OBJECT && av.objId && state.heap) {
          const ac = D.overlayGet(state.heap, av.objId);
          if (!ac || !ac.isSummary) {
            if (sToks.indexOf(av.objId) === -1) sToks.push(av.objId);
          }
        }
        if (sToks.length > 0) canonToCaller.set('sp:' + pi, sToks);
      }
    }
    const hitSeOpt = { fromTag: 'EXIT', toEpoch: (ctx && ctx.epochs.arrShrink) || 0 };
    const remapPatchMap = (pm) => {
      if (!pm || pm.size === 0) return pm;
      let out = null;
      for (const [k, cell] of pm) {
        const nc = remapCellKeyOwners(cell, canonToCaller, 'p:', null, hitSeOpt);
        if (nc !== cell) {
          if (!out) out = new Map(pm);
          out.set(k, nc);
        }
      }
      return out || pm;
    };
    const remapFieldPatchMap = (fpm) => {
      if (!fpm || fpm.size === 0) return fpm;
      let out = null;
      for (const [k, delta] of fpm) {
        const nd = remapFieldDeltaKeyOwners(delta, canonToCaller, 'p:', null, hitSeOpt);
        if (nd !== delta) {
          if (!out) out = new Map(fpm);
          out.set(k, nd);
        }
      }
      return out || fpm;
    };
    const resPatch = {};
    let resChanged = false;
    const nRet = remapValKeyOwners(calleeResult.returnValue, canonToCaller, 'p:', null, hitSeOpt);
    if (nRet !== calleeResult.returnValue) { resPatch.returnValue = nRet; resChanged = true; }
    const nWP = remapPatchMap(calleeResult.writtenPatch);
    if (nWP !== calleeResult.writtenPatch) { resPatch.writtenPatch = nWP; resChanged = true; }
    const nWFP = remapFieldPatchMap(calleeResult.writtenFieldPatch);
    if (nWFP !== calleeResult.writtenFieldPatch) { resPatch.writtenFieldPatch = nWFP; resChanged = true; }
    const baseH = D.overlayWithoutReadLog(state.heap);
    if (calleeResult.exitHeap && !calleeResult.heapClean) {
      const dKeys = calleeResult.writtenHeapKeys || D.overlaysDelta(baseH, calleeResult.exitHeap).keys;
      const nEH = remapHeapDeltaKeyOwners(calleeResult.exitHeap, dKeys, canonToCaller, 'p:', null, hitSeOpt);
      if (nEH !== calleeResult.exitHeap) { resPatch.exitHeap = nEH; resChanged = true; }
    }
    const remapKoDynIdx = (di) => {
      if (!di) return di;
      let out = null;
      for (const dk in di) {
        const e = di[dk];
        if (!e || !e.val) continue;
        const nv = remapValKeyOwners(e.val, canonToCaller, 'p:', null, hitSeOpt);
        if (nv !== e.val) {
          if (!out) out = Object.assign(Object.create(null), di);
          out[dk] = Object.freeze(Object.assign({}, e, { val: nv }));
        }
      }
      return out ? Object.freeze(out) : di;
    };
    if (calleeResult.exitState) {
      let nEs = calleeResult.exitState;
      if (nEs.heap && !calleeResult.heapClean) {
        const rawSH = D.overlayWithoutReadLog(nEs.heap);
        const dKeys = calleeResult.writtenHeapKeys || D.overlaysDelta(baseH, rawSH).keys;
        const nSH = remapHeapDeltaKeyOwners(rawSH, dKeys, canonToCaller, 'p:', null, hitSeOpt);
        if (nSH !== rawSH) nEs = D.withHeap(nEs, nSH);
      }
      if (nEs.dynIdx) {
        const nDi = remapKoDynIdx(nEs.dynIdx);
        if (nDi !== nEs.dynIdx) nEs = Object.freeze(Object.assign({}, nEs, { dynIdx: nDi }));
      }
      if (nEs !== calleeResult.exitState) { resPatch.exitState = nEs; resChanged = true; }
    }
    if (calleeResult.exitDynIdx) {
      const nED = remapKoDynIdx(calleeResult.exitDynIdx);
      if (nED !== calleeResult.exitDynIdx) { resPatch.exitDynIdx = nED; resChanged = true; }
    }
    if (Array.isArray(calleeResult.splitSummaries) && calleeResult.splitSummaries.length > 0) {
      let nSplits = null;
      for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
        const sb = calleeResult.splitSummaries[bi];
        if (!sb) continue;
        const nv = remapValKeyOwners(sb.value, canonToCaller, 'p:', null, hitSeOpt);
        const nsp = remapPatchMap(sb.writtenPatch);
        const nsfp = remapFieldPatchMap(sb.writtenFieldPatch);
        let nsh = sb.heap;
        if (sb.heap) {
          const dKeys = D.overlaysDelta(baseH, sb.heap).keys;
          nsh = remapHeapDeltaKeyOwners(sb.heap, dKeys, canonToCaller, 'p:', null, hitSeOpt);
        }
        const nsed = sb.exitDynIdx ? remapKoDynIdx(sb.exitDynIdx) : sb.exitDynIdx;
        const np0 = sb.param0 ? remapValKeyOwners(sb.param0, canonToCaller, 'p:', null, hitSeOpt) : sb.param0;
        let npn = sb.paramNarrowings;
        if (Array.isArray(sb.paramNarrowings) && sb.paramNarrowings.length > 0) {
          let nextPN = null;
          for (let ni = 0; ni < sb.paramNarrowings.length; ni++) {
            const pn = sb.paramNarrowings[ni];
            const rpv = pn && pn.val ? remapValKeyOwners(pn.val, canonToCaller, 'p:', null, hitSeOpt) : (pn && pn.val);
            if (pn && rpv !== pn.val) {
              if (!nextPN) nextPN = sb.paramNarrowings.slice();
              nextPN[ni] = { pi: pn.pi, val: rpv };
            }
          }
          if (nextPN) npn = nextPN;
        }
        let ncn = sb.capNarrowings;
        if (Array.isArray(sb.capNarrowings) && sb.capNarrowings.length > 0) {
          let nextCN = null;
          for (let ni = 0; ni < sb.capNarrowings.length; ni++) {
            const cn = sb.capNarrowings[ni];
            const rcv = cn && cn.val ? remapValKeyOwners(cn.val, canonToCaller, 'p:', null, hitSeOpt) : (cn && cn.val);
            if (cn && rcv !== cn.val) {
              if (!nextCN) nextCN = sb.capNarrowings.slice();
              nextCN[ni] = { slotKey: cn.slotKey, val: rcv };
            }
          }
          if (nextCN) ncn = nextCN;
        }
        if (nv !== sb.value || nsp !== sb.writtenPatch || nsfp !== sb.writtenFieldPatch ||
            nsh !== sb.heap || nsed !== sb.exitDynIdx || np0 !== sb.param0 ||
            npn !== sb.paramNarrowings || ncn !== sb.capNarrowings) {
          if (!nSplits) nSplits = calleeResult.splitSummaries.slice();
          nSplits[bi] = Object.assign({}, sb, {
            value: nv,
            writtenPatch: nsp,
            writtenFieldPatch: nsfp,
            heap: nsh,
            exitDynIdx: nsed,
            param0: np0,
            paramNarrowings: npn,
            capNarrowings: ncn,
          });
        }
      }
      if (nSplits) { resPatch.splitSummaries = nSplits; resChanged = true; }
    }
    if (Array.isArray(calleeResult.exitVariants) && calleeResult.exitVariants.length > 0) {
      let nEvs = null;
      for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
        const ev = calleeResult.exitVariants[vi];
        if (!ev || !ev.heap) continue;
        const rawVh = D.overlayWithoutReadLog(ev.heap);
        const dKeys = D.overlaysDelta(baseH, rawVh).keys;
        const nVh = remapHeapDeltaKeyOwners(rawVh, dKeys, canonToCaller, 'p:', null, hitSeOpt);
        if (nVh !== rawVh) {
          if (!nEvs) nEvs = calleeResult.exitVariants.slice();
          nEvs[vi] = D.withHeap(ev, nVh);
        }
      }
      if (nEvs) { resPatch.exitVariants = nEvs; resChanged = true; }
    }
    if (Array.isArray(calleeResult.exitVariantReturns) && calleeResult.exitVariantReturns.length > 0) {
      let nEvRets = null;
      for (let vi = 0; vi < calleeResult.exitVariantReturns.length; vi++) {
        const rv = calleeResult.exitVariantReturns[vi];
        const nrv = remapValKeyOwners(rv, canonToCaller, 'p:', null, hitSeOpt);
        if (nrv !== rv) {
          if (!nEvRets) nEvRets = calleeResult.exitVariantReturns.slice();
          nEvRets[vi] = nrv;
        }
      }
      if (nEvRets) { resPatch.exitVariantReturns = nEvRets; resChanged = true; }
    }
    if (resChanged) {
      calleeResult = Object.assign({}, calleeResult, resPatch);
    }
  }
  if (entryCanonToVid && entryCanonToVid.length > 0) {
    thisValue = origCallerThisValue;
    effectiveArgs = origCallerEffectiveArgs;
    if (origCallerClosureCaptures !== undefined) closureCaptures = origCallerClosureCaptures;
  }
  if (calleeResult && entryCanonToVid && entryCanonToVid.length > 0) {
    const canonBackMap = new Map();
    for (let vi = 0; vi < entryCanonToVid.length; vi++) {
      canonBackMap.set('$v' + vi, entryCanonToVid[vi]);
    }
    const remapValMemo = new Map();
    const remapRawHeapMemo = new Map();
    const remapCellMemo = new Map();
    if (entryValIdCellKeys && entryValIdCellKeys.length > 0 && preCallHeap && rawPreCallHeap) {
      const rawOrigPreCallHeap = D.overlayWithoutReadLog(preCallHeap);
      for (let ei = 0; ei < entryValIdCellKeys.length; ei++) {
        const ek = entryValIdCellKeys[ei];
        const canonC = D.overlayGetRaw(rawPreCallHeap, ek);
        const origC = D.overlayGetRaw(rawOrigPreCallHeap, ek);
        if (canonC && origC && canonC !== origC) {
          remapCellMemo.set(canonC, origC);
        }
      }
    }
    const remapVidPatchMap = (pm) => {
      if (!pm || pm.size === 0) return pm;
      let out = null;
      for (const [k, cell] of pm) {
        let nc;
        if (remapCellMemo.has(cell)) {
          nc = remapCellMemo.get(cell);
        } else {
          nc = remapValIdInCell(cell, canonBackMap, null, remapValMemo);
          remapCellMemo.set(cell, nc);
        }
        if (nc !== cell) {
          if (!out) out = new Map(pm);
          out.set(k, nc);
        }
      }
      return out || pm;
    };
    const remapVidFieldPatchMap = (fpm) => {
      if (!fpm || fpm.size === 0) return fpm;
      let out = null;
      for (const [k, delta] of fpm) {
        const nd = remapValIdInFieldDelta(delta, canonBackMap, null, remapValMemo);
        if (nd !== delta) {
          if (!out) out = new Map(fpm);
          out.set(k, nd);
        }
      }
      return out || fpm;
    };
    const remapVidHeap = (h, knownKeys) => {
      if (!h) return h;
      const rl = h._readLog;
      const raw = D.overlayWithoutReadLog(h);
      if (remapRawHeapMemo.has(raw)) {
        const cachedRaw = remapRawHeapMemo.get(raw);
        if (cachedRaw === raw) return h;
        return rl !== undefined ? D.overlayWithReadLog(cachedRaw, rl) : cachedRaw;
      }
      let keysToRemap = null;
      if (entryValIdCellKeys && entryValIdCellKeys.length > 0) {
        keysToRemap = new Set(entryValIdCellKeys);
      }
      const dk = knownKeys || (raw !== rawPreCallHeap ? D.overlaysDelta(rawPreCallHeap, raw).keys : null);
      if (dk) {
        if (!keysToRemap) keysToRemap = dk;
        else { for (const k of dk) keysToRemap.add(k); }
      }
      if (!keysToRemap) {
        remapRawHeapMemo.set(raw, raw);
        return h;
      }
      const nextRaw = remapValIdInHeapKeys(raw, keysToRemap, canonBackMap, null, remapCellMemo, remapValMemo);
      remapRawHeapMemo.set(raw, nextRaw);
      if (nextRaw === raw) return h;
      return rl !== undefined ? D.overlayWithReadLog(nextRaw, rl) : nextRaw;
    };
    const remapVidDynIdx = (di) => {
      if (!di) return di;
      let out = null;
      for (const dk in di) {
        const e = di[dk];
        if (!e || !e.val) continue;
        const nv = remapValIdInVal(e.val, canonBackMap, null, remapValMemo);
        if (nv !== e.val) {
          if (!out) out = Object.assign(Object.create(null), di);
          out[dk] = Object.freeze(Object.assign({}, e, { val: nv }));
        }
      }
      return out ? Object.freeze(out) : di;
    };
    const remapVidExitState = (st, remapHeap) => {
      if (!st) return st;
      let cur = st;
      const origDynIdx = cur.dynIdx;
      if (remapHeap && cur.heap) {
        const nh = remapVidHeap(cur.heap, null);
        if (nh !== cur.heap) cur = D.withHeap(cur, nh);
      }
      if (calleeFn.params && calleeFn.params.length > 0) {
        for (let pi = 0; pi < calleeFn.params.length; pi++) {
          const pr = calleeFn.params[pi];
          const pv = D.getReg(cur, pr);
          if (!pv) continue;
          const npv = remapValIdInVal(pv, canonBackMap, null, remapValMemo);
          if (npv !== pv) cur = D.setReg(cur, pr, npv);
        }
      }
      if (Array.isArray(calleeFn.captures) && calleeFn.captures.length > 0) {
        for (let ci = 0; ci < calleeFn.captures.length; ci++) {
          const cap = calleeFn.captures[ci];
          if (!cap || cap.innerReg == null) continue;
          const cv = D.getReg(cur, cap.innerReg);
          if (!cv) continue;
          const ncv = remapValIdInVal(cv, canonBackMap, null, remapValMemo);
          if (ncv !== cv) cur = D.setReg(cur, cap.innerReg, ncv);
        }
      }
      if (calleeFn._finalSlotRegs) {
        for (const sk in calleeFn._finalSlotRegs) {
          const sr = calleeFn._finalSlotRegs[sk];
          const sv = D.getReg(cur, sr);
          if (!sv) continue;
          const nsv = remapValIdInVal(sv, canonBackMap, null, remapValMemo);
          if (nsv !== sv) cur = D.setReg(cur, sr, nsv);
        }
      }
      if (origDynIdx) {
        const ndi = remapVidDynIdx(origDynIdx);
        if (ndi !== cur.dynIdx) cur = D.deriveState(cur, { dynIdx: ndi });
      }
      return cur;
    };
    if (calleeInit) {
      calleeInit = remapVidExitState(calleeInit, false);
    }
    const vPatch = {};
    let vChanged = false;
    const nvRet = remapValIdInVal(calleeResult.returnValue, canonBackMap, null, remapValMemo);
    if (nvRet !== calleeResult.returnValue) { vPatch.returnValue = nvRet; vChanged = true; }
    if (calleeResult.thrownValue) {
      const nvThr = remapValIdInVal(calleeResult.thrownValue, canonBackMap, null, remapValMemo);
      if (nvThr !== calleeResult.thrownValue) { vPatch.thrownValue = nvThr; vChanged = true; }
    }
    const nvWP = remapVidPatchMap(calleeResult.writtenPatch);
    if (nvWP !== calleeResult.writtenPatch) { vPatch.writtenPatch = nvWP; vChanged = true; }
    const nvWFP = remapVidFieldPatchMap(calleeResult.writtenFieldPatch);
    if (nvWFP !== calleeResult.writtenFieldPatch) { vPatch.writtenFieldPatch = nvWFP; vChanged = true; }
    const nvTP = remapVidPatchMap(calleeResult.thrownPatch);
    if (nvTP !== calleeResult.thrownPatch) { vPatch.thrownPatch = nvTP; vChanged = true; }
    const nvTFP = remapVidFieldPatchMap(calleeResult.thrownFieldPatch);
    if (nvTFP !== calleeResult.thrownFieldPatch) { vPatch.thrownFieldPatch = nvTFP; vChanged = true; }
    if (calleeResult.exitHeap && !calleeResult.heapClean) {
      const nvEH = remapVidHeap(calleeResult.exitHeap, calleeResult.writtenHeapKeys);
      if (nvEH !== calleeResult.exitHeap) { vPatch.exitHeap = nvEH; vChanged = true; }
    }
    if (calleeResult.exitState) {
      const nvES = remapVidExitState(calleeResult.exitState, !calleeResult.heapClean);
      if (nvES !== calleeResult.exitState) { vPatch.exitState = nvES; vChanged = true; }
    }
    if (calleeResult.exitDynIdx) {
      const nvED = remapVidDynIdx(calleeResult.exitDynIdx);
      if (nvED !== calleeResult.exitDynIdx) { vPatch.exitDynIdx = nvED; vChanged = true; }
    }
    if (calleeResult.thrownHeap) {
      const nvTH = remapVidHeap(calleeResult.thrownHeap, null);
      if (nvTH !== calleeResult.thrownHeap) { vPatch.thrownHeap = nvTH; vChanged = true; }
    }
    if (calleeResult.thrownState && calleeResult.thrownState.heap) {
      const nvTSH = remapVidHeap(calleeResult.thrownState.heap, null);
      if (nvTSH !== calleeResult.thrownState.heap) { vPatch.thrownState = D.withHeap(calleeResult.thrownState, nvTSH); vChanged = true; }
    }
    const remapVidEnvSnap = (es) => {
      if (!es) return es;
      let nextEs = null;
      for (const sk in es) {
        const nv = remapValIdInVal(es[sk], canonBackMap, null, remapValMemo);
        if (nv !== es[sk]) {
          if (!nextEs) nextEs = Object.assign(Object.create(null), es);
          nextEs[sk] = nv;
        }
      }
      return nextEs || es;
    };
    if (calleeResult.envSnapshot) {
      const nvESnap = remapVidEnvSnap(calleeResult.envSnapshot);
      if (nvESnap !== calleeResult.envSnapshot) { vPatch.envSnapshot = nvESnap; vChanged = true; }
    }
    if (Array.isArray(calleeResult.splitSummaries) && calleeResult.splitSummaries.length > 0) {
      let nvSplits = null;
      for (let bi = 0; bi < calleeResult.splitSummaries.length; bi++) {
        const sb = calleeResult.splitSummaries[bi];
        if (!sb) continue;
        const nv = remapValIdInVal(sb.value, canonBackMap, null, remapValMemo);
        const nsp = remapVidPatchMap(sb.writtenPatch);
        const nsfp = remapVidFieldPatchMap(sb.writtenFieldPatch);
        const nsh = sb.heap ? remapVidHeap(sb.heap, null) : sb.heap;
        const np0 = sb.param0 ? remapValIdInVal(sb.param0, canonBackMap, null, remapValMemo) : sb.param0;
        const nes = sb.envSnapshot ? remapVidEnvSnap(sb.envSnapshot) : sb.envSnapshot;
        const nsed = sb.exitDynIdx ? remapVidDynIdx(sb.exitDynIdx) : sb.exitDynIdx;
        let npn = sb.paramNarrowings;
        if (Array.isArray(sb.paramNarrowings) && sb.paramNarrowings.length > 0) {
          let nextPN = null;
          for (let ni = 0; ni < sb.paramNarrowings.length; ni++) {
            const pn = sb.paramNarrowings[ni];
            const nnv = pn && pn.val ? remapValIdInVal(pn.val, canonBackMap, null, remapValMemo) : pn && pn.val;
            if (pn && nnv !== pn.val) {
              if (!nextPN) nextPN = sb.paramNarrowings.slice();
              nextPN[ni] = { pi: pn.pi, val: nnv };
            }
          }
          if (nextPN) npn = nextPN;
        }
        let ncn = sb.capNarrowings;
        if (Array.isArray(sb.capNarrowings) && sb.capNarrowings.length > 0) {
          let nextCN = null;
          for (let ni = 0; ni < sb.capNarrowings.length; ni++) {
            const cn = sb.capNarrowings[ni];
            const nnv = cn && cn.val ? remapValIdInVal(cn.val, canonBackMap, null, remapValMemo) : cn && cn.val;
            if (cn && nnv !== cn.val) {
              if (!nextCN) nextCN = sb.capNarrowings.slice();
              nextCN[ni] = { slotKey: cn.slotKey, val: nnv };
            }
          }
          if (nextCN) ncn = nextCN;
        }
        if (nv !== sb.value || nsp !== sb.writtenPatch || nsfp !== sb.writtenFieldPatch ||
            nsh !== sb.heap || np0 !== sb.param0 || npn !== sb.paramNarrowings ||
            ncn !== sb.capNarrowings || nes !== sb.envSnapshot || nsed !== sb.exitDynIdx) {
          if (!nvSplits) nvSplits = calleeResult.splitSummaries.slice();
          nvSplits[bi] = Object.assign({}, sb, {
            value: nv,
            writtenPatch: nsp,
            writtenFieldPatch: nsfp,
            heap: nsh,
            param0: np0,
            paramNarrowings: npn,
            capNarrowings: ncn,
            envSnapshot: nes,
            exitDynIdx: nsed,
          });
        }
      }
      if (nvSplits) { vPatch.splitSummaries = nvSplits; vChanged = true; }
    }
    if (Array.isArray(calleeResult.exitVariants) && calleeResult.exitVariants.length > 0) {
      let nvEvs = null;
      for (let vi = 0; vi < calleeResult.exitVariants.length; vi++) {
        const ev = calleeResult.exitVariants[vi];
        if (!ev) continue;
        const nev = remapVidExitState(ev, !calleeResult.heapClean);
        if (nev !== ev) {
          if (!nvEvs) nvEvs = calleeResult.exitVariants.slice();
          nvEvs[vi] = nev;
        }
      }
      if (nvEvs) { vPatch.exitVariants = nvEvs; vChanged = true; }
    }
    if (Array.isArray(calleeResult.exitVariantReturns) && calleeResult.exitVariantReturns.length > 0) {
      let nvEvR = null;
      for (let vi = 0; vi < calleeResult.exitVariantReturns.length; vi++) {
        const rv = calleeResult.exitVariantReturns[vi];
        const nrv = remapValIdInVal(rv, canonBackMap, null, remapValMemo);
        if (nrv !== rv) {
          if (!nvEvR) nvEvR = calleeResult.exitVariantReturns.slice();
          nvEvR[vi] = nrv;
        }
      }
      if (nvEvR) { vPatch.exitVariantReturns = nvEvR; vChanged = true; }
    }
    if (vChanged) {
      calleeResult = Object.assign({}, calleeResult, vPatch);
    }
  }
  if (calleeResult && !calleeResult.heapClean) {
    if (isFpHit) {
      if (calleeResult.writtenPatch || calleeResult.writtenFieldPatch || calleeResult.deletedKeys) {
        let patchedHeap = state.heap;
        const writtenKeys = state.dynIdx ? new Set() : null;
        if (calleeResult.writtenPatch && calleeResult.writtenPatch.size > 0) {
          patchedHeap = applyWrittenPatchMap(
            patchedHeap, calleeResult.writtenPatch, calleeResult.freshWriteKeys,
            state, ctx, calleeFn && calleeFn.id, calleeResult.deadGcObjIds
          );
          if (writtenKeys) {
            for (const wk of calleeResult.writtenPatch.keys()) writtenKeys.add(wk);
          }
        }
        if (calleeResult.writtenFieldPatch && calleeResult.writtenFieldPatch.size > 0) {
          patchedHeap = applyFieldDeltaMapToHeap(patchedHeap, calleeResult.writtenFieldPatch);
          if (writtenKeys) {
            for (const wk of calleeResult.writtenFieldPatch.keys()) writtenKeys.add(wk);
          }
        }
        if (calleeResult.deletedKeys) {
          for (let di = 0; di < calleeResult.deletedKeys.length; di++) {
            const dk = calleeResult.deletedKeys[di];
            patchedHeap = D.overlayDelete(patchedHeap, dk);
            if (writtenKeys) writtenKeys.add(dk);
          }
        }
        const nextDyn = state.dynIdx
          ? D.invalidateDynIdxForHeap(state.dynIdx, state.heap, patchedHeap, writtenKeys)
          : null;
        if (patchedHeap !== state.heap || nextDyn !== state.dynIdx) {
          state = D.deriveState(state, { heap: patchedHeap, dynIdx: nextDyn });
        }
      }
    } else {
      const calleeExitHeap = calleeResult.exitHeap || (calleeResult.exitState && calleeResult.exitState.heap) || null;
      if (calleeExitHeap && !isEmptyOverlayOver(calleeExitHeap, state.heap)) {
        const nextHeap = parentReadLog !== undefined
          ? D.overlayWithReadLog(calleeExitHeap, parentReadLog)
          : calleeExitHeap;
        let nextDyn = state.dynIdx;
        if (nextDyn) {
          const writtenKeys = calleeResult.writtenHeapKeys
            ? new Set(calleeResult.writtenHeapKeys)
            : D.overlaysDelta(state.heap, calleeExitHeap).keys;
          nextDyn = D.invalidateDynIdxForHeap(nextDyn, state.heap, nextHeap, writtenKeys);
        }
        state = nextDyn !== state.dynIdx
          ? D.deriveState(state, { heap: nextHeap, dynIdx: nextDyn })
          : D.withHeap(state, nextHeap);
      }
    }
  }
  if (cacheHit && calleeResult) {
    if (existingRecRoot && existingRecRoot.recFixpoint) {
      const effRf = resolveEffectiveHeadRf(existingRecRoot.recFixpoint);
      const targetObs = (effRf && effRf !== existingRecRoot.recFixpoint)
        ? getOrCreateSccObs(effRf, existingRecRoot.recFixpoint.delegatedMemberKey || recMemberKey)
        : (effRf && effRf.obs);
      if (effRf && targetObs) {
        recordRecPassObservation(
          targetObs,
          D.overlayWithoutReadLog(preCallHeap),
          D.overlayWithoutReadLog(state.heap),
          thisValue, effectiveArgs, calleeResult.returnValue,
          !!calleeResult.alwaysThrows, ctx.typeDB
        );
        effRf.obsCount = (effRf.obsCount || 0) + 1;
      }
    } else if (enclosingSccHead) {
      const effRf = resolveEffectiveHeadRf(enclosingSccHead);
      if (effRf) {
        recordRecPassObservation(
          getOrCreateSccObs(effRf, recMemberKey),
          D.overlayWithoutReadLog(preCallHeap),
          D.overlayWithoutReadLog(state.heap),
          thisValue, effectiveArgs, calleeResult.returnValue,
          !!calleeResult.alwaysThrows, ctx.typeDB
        );
        effRf.obsCount = (effRf.obsCount || 0) + 1;
      }
    }
  }
  return { calleeInit, calleeResult, closureCaptures, effectiveArgs, preCallState, state, thisValue };
}

function applyThrownHeapWeakening(args) {
  let { calleeResult, ctx, hasThrownHeapWeakening, isEmptyOverlayOver, isFpHit, preCallHeap, state } = args;
  if (calleeResult && isFpHit) {
    if ((calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) ||
        (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0)) {
      let heapUpdates = null;
      if (calleeResult.thrownPatch && calleeResult.thrownPatch.size > 0) {
        for (const [k, tc] of calleeResult.thrownPatch) {
          if (!tc) continue;
          const pc = D.overlayGetRaw(preCallHeap, k);
          if (tc === pc) continue;
          const sc = D.overlayGetRaw(state.heap, k);
          if (tc === sc) continue;
          if (!pc || !sc || (calleeResult.freshThrownWriteKeys && calleeResult.freshThrownWriteKeys.has(k))) {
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
      }
      if (calleeResult.thrownFieldPatch && calleeResult.thrownFieldPatch.size > 0) {
        for (const [k, delta] of calleeResult.thrownFieldPatch) {
          const sc = D.overlayGetRaw(state.heap, k);
          if (!sc && !delta.isUwDelta) continue;
          const res = D.applyThrownFieldDeltaPatch(sc, delta, ctx.typeDB);
          if (res.weakened) {
            hasThrownHeapWeakening = true;
            if (!heapUpdates) heapUpdates = new Map();
            heapUpdates.set(k, res.cell);
          }
        }
      }
      if (heapUpdates) state = D.withHeap(state, D.overlayMergeMap(state.heap, heapUpdates));
    }
  } else if (calleeResult && calleeResult.thrownHeap &&
      calleeResult.thrownHeap !== state.heap &&
      !isEmptyOverlayOver(calleeResult.thrownHeap, preCallHeap)) {
    const tDelta = D.overlaysDelta(calleeResult.thrownHeap, preCallHeap);
    let heapUpdates = null;
    for (const k of tDelta.keys) {
      const tc = D.overlayGetRaw(calleeResult.thrownHeap, k);
      if (!tc) continue;
      const pc = D.overlayGetRaw(preCallHeap, k);
      if (tc === pc) continue;
      const sc = D.overlayGetRaw(state.heap, k);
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
  return { hasThrownHeapWeakening, state };
}

module.exports = {
  replayAndRemapCalleeResult,
  applyThrownHeapWeakening,
};

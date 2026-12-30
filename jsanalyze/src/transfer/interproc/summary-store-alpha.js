// transfer/interproc/summary-store-alpha.js — alpha-canonical formula renaming
// and unread-parameter masked summary storage.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const GEN = require('../../generations.js');
const {
  renameValFormulas,
  renamePatchFormulas,
  renameFieldPatchFormulas,
} = require('./alpha-canon.js');

function tryStoreAlphaSummary(ctx, calleeFn, cacheEntry, ac, allowPure, allowFp, opts) {
  if (!ac || cacheEntry.exitDynIdx) return;
  if (Array.isArray(cacheEntry.splitSummaries)) {
    for (let bi = 0; bi < cacheEntry.splitSummaries.length; bi++) {
      if (cacheEntry.splitSummaries[bi] && cacheEntry.splitSummaries[bi].exitDynIdx) return;
    }
  }
  const {
    anyPathAllowed,
    siteFreeEntry,
    forInKeyFree,
    needListSlot,
    storeTargetMap,
    storeMapSlot,
    storeFpBucket,
  } = opts;
  const freshEnvSnapshot = cacheEntry.envSnapshot;
  const thrownPatch = cacheEntry.thrownPatch;
  const thrownFieldPatch = cacheEntry.thrownFieldPatch;
  const writtenPatch = cacheEntry.writtenPatch;
  const writtenFieldPatch = cacheEntry.writtenFieldPatch;
  const splitSummaries = cacheEntry.splitSummaries;
  const testedSymsForEntry = cacheEntry.testedSyms;
  const readSnap = cacheEntry.readSnap;

  const symTable = (ctx && ctx.symbols && ctx.symbols.table) || null;
  const depCache = new Map();
  const symDepAlpha = (sn) => {
    if (ac.symSet.has(sn)) return true;
    const hit = depCache.get(sn);
    if (hit !== undefined) return hit;
    let cur = sn;
    const guard = new Set();
    let dep = false;
    while (symTable && symTable[cur] && symTable[cur].parent && !guard.has(cur)) {
      guard.add(cur);
      cur = symTable[cur].parent;
      if (ac.symSet.has(cur)) { dep = true; break; }
    }
    depCache.set(sn, dep);
    return dep;
  };
  const formLeaksAlpha = (f) => {
    if (!f || !f.sorts) return false;
    for (const sn in f.sorts) {
      if (symDepAlpha(sn)) return true;
    }
    if (f._indexOfZero && (formLeaksAlpha(f._indexOfZero.haystack) || formLeaksAlpha(f._indexOfZero.needle))) return true;
    if (f._lastIndexOfZero && (formLeaksAlpha(f._lastIndexOfZero.haystack) || formLeaksAlpha(f._lastIndexOfZero.needle))) return true;
    return false;
  };
  const derivedBySym = new Map();
  const derivedSpecs = [];
  const resolveDerivedAlpha = (sn) => {
    if (!symTable || ac.symSet.has(sn)) return null;
    if (derivedBySym.has(sn)) return derivedBySym.get(sn);
    const revSteps = [];
    const guard = new Set();
    let cur = sn;
    while (cur && !ac.symSet.has(cur)) {
      if (guard.has(cur) || GEN.isInstance(ctx, cur) || GEN.isMutatedSym(ctx, cur)) {
        derivedBySym.set(sn, null);
        return null;
      }
      guard.add(cur);
      const meta = symTable[cur];
      if (!meta || typeof meta.parent !== 'string' || meta.prop === undefined || meta.prop === null ||
          meta.reGroupIndex !== undefined || meta.splitIndex !== undefined ||
          meta.splitRoot || meta.jsonRoot || meta.reRoot || meta.decodeKind ||
          meta.splitSourceExpr || meta.matchSourceExpr || meta.execSourceExpr ||
          meta.replaceSourceExpr || meta.jsonSourceExpr) {
        derivedBySym.set(sn, null);
        return null;
      }
      revSteps.push({ prop: meta.prop, jsonEncoded: !!meta.jsonEncoded });
      cur = meta.parent;
    }
    if (!cur || !ac.symToIdx.has(cur) || GEN.isInstance(ctx, cur) || GEN.isMutatedSym(ctx, cur)) {
      derivedBySym.set(sn, null);
      return null;
    }
    const spec = {
      placeholder: '$ALPHA_D_' + derivedSpecs.length + '$',
      rootIdx: ac.symToIdx.get(cur),
      steps: revSteps.reverse(),
    };
    derivedSpecs.push(spec);
    derivedBySym.set(sn, spec);
    return spec;
  };
  // Classify a Formula for alpha output substitution:
  //  0 = mentions no alpha-dependent symbol (no rename needed)
  //  1 = mentions alpha symbols (direct or pure field-derived children),
  //      with no foreign symbols mixed into the same formula
  // -1 = mentions non-field derived or mixed symbols that cannot be closed-renamed
  const classifyFormAlpha = (f) => {
    if (!f || !f.sorts) return 0;
    let hasDirect = false;
    let hasForeign = false;
    for (const sn in f.sorts) {
      if (ac.symSet.has(sn)) hasDirect = true;
      else if (symDepAlpha(sn)) {
        if (resolveDerivedAlpha(sn)) hasDirect = true;
        else return -1;
      } else hasForeign = true;
    }
    const sub = (pair) => {
      if (!pair) return 0;
      const rh = classifyFormAlpha(pair.haystack);
      if (rh === -1) return -1;
      const rn = classifyFormAlpha(pair.needle);
      if (rn === -1) return -1;
      return (rh === 1 || rn === 1) ? 1 : 0;
    };
    const s1 = sub(f._indexOfZero);
    if (s1 === -1) return -1;
    const s2 = sub(f._lastIndexOfZero);
    if (s2 === -1) return -1;
    if (hasDirect || s1 === 1 || s2 === 1) {
      return hasForeign ? -1 : 1;
    }
    return 0;
  };
  const seenVal = new Set();
  const valLeaksAlpha = (root) => {
    if (!root || root.kind === D.V.BOTTOM) return false;
    const st = [root];
    while (st.length > 0) {
      const v = st.pop();
      if (!v || v.kind === D.V.BOTTOM || seenVal.has(v)) continue;
      seenVal.add(v);
      if (v.formula && formLeaksAlpha(v.formula)) return true;
      if (v._keySourceSym && symDepAlpha(v._keySourceSym)) return true;
      if (v.refinedProps) {
        for (const rk in v.refinedProps) if (valLeaksAlpha(v.refinedProps[rk])) return true;
      }
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = 0; i < v.variants.length; i++) if (v.variants[i]) st.push(v.variants[i]);
      } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
        for (let i = 0; i < v.captures.length; i++) {
          const cv = v.captures[i] && v.captures[i].value;
          if (cv) st.push(cv);
        }
      } else if (v.kind === D.V.OPAQUE) {
        if (v.resolutionValue) st.push(v.resolutionValue);
        if (v.rejectionValue) st.push(v.rejectionValue);
      }
    }
    return false;
  };
  const classifyValAlpha = (root) => {
    if (!root || root.kind === D.V.BOTTOM) return 0;
    let status = 0;
    const seen = new Set();
    const st = [root];
    while (st.length > 0) {
      const v = st.pop();
      if (!v || v.kind === D.V.BOTTOM || seen.has(v)) continue;
      seen.add(v);
      if (v._keySourceSym && symDepAlpha(v._keySourceSym)) return -1;
      if (v.refinedProps) {
        for (const rk in v.refinedProps) {
          if (valLeaksAlpha(v.refinedProps[rk])) return -1;
        }
      }
      if (v.formula) {
        const fc = classifyFormAlpha(v.formula);
        if (fc === -1) return -1;
        if (fc === 1) status = 1;
      }
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let i = 0; i < v.variants.length; i++) if (v.variants[i]) st.push(v.variants[i]);
      } else if (v.kind === D.V.CLOSURE && Array.isArray(v.captures)) {
        for (let i = 0; i < v.captures.length; i++) {
          const cv = v.captures[i] && v.captures[i].value;
          if (cv && valLeaksAlpha(cv)) return -1;
        }
      } else if (v.kind === D.V.OPAQUE) {
        if (v.resolutionValue && valLeaksAlpha(v.resolutionValue)) return -1;
        if (v.rejectionValue && valLeaksAlpha(v.rejectionValue)) return -1;
      }
    }
    return status;
  };
  const classifyPatchAlpha = (patch) => {
    if (!patch) return 0;
    let status = 0;
    for (const cell of patch.values()) {
      if (!cell) continue;
      for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
        const m = cell[D.CELL_VALUE_MAPS[mi]];
        if (!m) continue;
        for (const fk in m) {
          const cs = classifyValAlpha(m[fk]);
          if (cs === -1) return -1;
          if (cs === 1) status = 1;
        }
      }
    }
    return status;
  };
  const classifyFieldPatchAlpha = (fPatch) => {
    if (!fPatch) return 0;
    let status = 0;
    for (const delta of fPatch.values()) {
      if (!delta) continue;
      if (delta.isRecencyJoinDelta && delta.summaryCell) {
        const cell = delta.summaryCell;
        for (let mi = 0; mi < D.CELL_VALUE_MAPS.length; mi++) {
          const m = cell[D.CELL_VALUE_MAPS[mi]];
          if (!m) continue;
          for (const fk in m) {
            const cs = classifyValAlpha(m[fk]);
            if (cs === -1) return -1;
            if (cs === 1) status = 1;
          }
        }
        continue;
      }
      if (!delta.entries) continue;
      for (let ei = 0; ei < delta.entries.length; ei++) {
        const ent = delta.entries[ei];
        if (ent.hasVal) {
          const cs = classifyValAlpha(ent.val);
          if (cs === -1) return -1;
          if (cs === 1) status = 1;
        }
        if (ent.keyMeta) {
          const ks = classifyValAlpha(ent.keyMeta);
          if (ks === -1) return -1;
          if (ks === 1) status = 1;
        }
      }
    }
    return status;
  };
  let blocked = formLeaksAlpha(cacheEntry.exitPath) ||
    formLeaksAlpha(cacheEntry.thrownPath) ||
    formLeaksAlpha(cacheEntry.thrownPathDelta);
  if (!blocked && freshEnvSnapshot) {
    for (const sk in freshEnvSnapshot) {
      if (valLeaksAlpha(freshEnvSnapshot[sk])) { blocked = true; break; }
    }
  }
  if (blocked) return;
  const tvStatus = classifyValAlpha(cacheEntry.thrownValue);
  if (tvStatus === -1) return;
  const tpStatus = classifyPatchAlpha(thrownPatch);
  if (tpStatus === -1) return;
  const tfpStatus = classifyFieldPatchAlpha(thrownFieldPatch);
  if (tfpStatus === -1) return;
  const thrownNeedRename = (tvStatus === 1 || tpStatus === 1 || tfpStatus === 1);
  const wpStatus = classifyPatchAlpha(writtenPatch);
  if (wpStatus === -1) return;
  const wfpStatus = classifyFieldPatchAlpha(writtenFieldPatch);
  if (wfpStatus === -1) return;
  let patchNeedRename = (wpStatus === 1 || wfpStatus === 1);
  const retStatus = classifyValAlpha(cacheEntry.returnValue);
  if (retStatus === -1) return;
  let splitNeedRename = false;
  if (splitSummaries) {
    for (let bi = 0; bi < splitSummaries.length; bi++) {
      const sb = splitSummaries[bi];
      const sbp = classifyPatchAlpha(sb.writtenPatch);
      if (sbp === -1) return;
      const sbfp = classifyFieldPatchAlpha(sb.writtenFieldPatch);
      if (sbfp === -1) return;
      if (sbp === 1 || sbfp === 1) patchNeedRename = true;
      if (!sb.hasCleanDelta && formLeaksAlpha(sb.absPath)) return;
      const sv = classifyValAlpha(sb.value);
      if (sv === -1) return;
      const sp0 = sb.param0 ? classifyValAlpha(sb.param0) : 0;
      if (sp0 === -1) return;
      const spd = sb.pathDelta ? classifyFormAlpha(sb.pathDelta) : 0;
      if (spd === -1) return;
      if (sv === 1 || sp0 === 1 || spd === 1) splitNeedRename = true;
      if (Array.isArray(sb.paramNarrowings)) {
        for (let pi = 0; pi < sb.paramNarrowings.length; pi++) {
          const spn = classifyValAlpha(sb.paramNarrowings[pi].val);
          if (spn === -1) return;
          if (spn === 1) splitNeedRename = true;
        }
      }
      if (Array.isArray(sb.capNarrowings)) {
        for (let ci = 0; ci < sb.capNarrowings.length; ci++) {
          const scn = classifyValAlpha(sb.capNarrowings[ci].val);
          if (scn === -1) return;
          if (scn === 1) splitNeedRename = true;
        }
      }
    }
  }
  let alphaTestedSyms = testedSymsForEntry;
  let testedAlphaIndices = null;
  if (testedSymsForEntry && testedSymsForEntry.size > 0) {
    let anyAlphaTested = false;
    for (const sn of testedSymsForEntry) {
      if (ac.symToIdx.has(sn)) { anyAlphaTested = true; break; }
    }
    if (anyAlphaTested) {
      const nonAlpha = new Set();
      testedAlphaIndices = [];
      for (const sn of testedSymsForEntry) {
        const aIdx = ac.symToIdx.get(sn);
        if (aIdx !== undefined) testedAlphaIndices.push(aIdx);
        else nonAlpha.add(sn);
      }
      alphaTestedSyms = nonAlpha.size > 0 ? nonAlpha : null;
    }
  }
  let nextRet = cacheEntry.returnValue;
  let nextWP = cacheEntry.writtenPatch;
  let nextWFP = cacheEntry.writtenFieldPatch;
  let nextTV = cacheEntry.thrownValue;
  let nextTP = cacheEntry.thrownPatch;
  let nextTFP = cacheEntry.thrownFieldPatch;
  let nextSplits = cacheEntry.splitSummaries;
  if (retStatus === 1 || splitNeedRename || patchNeedRename || thrownNeedRename) {
    const fwdMap = new Map();
    for (let ai = 0; ai < ac.idxToSym.length; ai++) {
      fwdMap.set(ac.idxToSym[ai], '$ALPHA_' + ai + '$');
    }
    for (const [sn, spec] of derivedBySym) {
      if (spec) fwdMap.set(sn, spec.placeholder);
    }
    if (retStatus === 1) nextRet = renameValFormulas(cacheEntry.returnValue, fwdMap, false, ctx.typeDB);
    if (patchNeedRename) {
      nextWP = renamePatchFormulas(cacheEntry.writtenPatch, fwdMap, ctx.typeDB);
      nextWFP = renameFieldPatchFormulas(cacheEntry.writtenFieldPatch, fwdMap, ctx.typeDB);
    }
    if (thrownNeedRename) {
      if (tvStatus === 1) nextTV = renameValFormulas(cacheEntry.thrownValue, fwdMap, false, ctx.typeDB);
      if (tpStatus === 1) nextTP = renamePatchFormulas(cacheEntry.thrownPatch, fwdMap, ctx.typeDB);
      if (tfpStatus === 1) nextTFP = renameFieldPatchFormulas(cacheEntry.thrownFieldPatch, fwdMap, ctx.typeDB);
    }
    if ((splitNeedRename || patchNeedRename) && Array.isArray(cacheEntry.splitSummaries)) {
      nextSplits = cacheEntry.splitSummaries.map((sb) => {
        let nextPn = sb.paramNarrowings;
        if (splitNeedRename && Array.isArray(sb.paramNarrowings)) {
          nextPn = sb.paramNarrowings.map(pn => ({ pi: pn.pi, val: renameValFormulas(pn.val, fwdMap, false, ctx.typeDB) }));
        }
        let nextCn = sb.capNarrowings;
        if (splitNeedRename && Array.isArray(sb.capNarrowings)) {
          nextCn = sb.capNarrowings.map(cn => ({ slotKey: cn.slotKey, val: renameValFormulas(cn.val, fwdMap, false, ctx.typeDB) }));
        }
        return Object.assign({}, sb, {
          value: splitNeedRename ? renameValFormulas(sb.value, fwdMap, false, ctx.typeDB) : sb.value,
          param0: (splitNeedRename && sb.param0) ? renameValFormulas(sb.param0, fwdMap, false, ctx.typeDB) : sb.param0,
          pathDelta: (splitNeedRename && sb.pathDelta) ? SMT.renameSymbols(sb.pathDelta, fwdMap) : sb.pathDelta,
          paramNarrowings: nextPn,
          capNarrowings: nextCn,
          writtenPatch: patchNeedRename ? renamePatchFormulas(sb.writtenPatch, fwdMap, ctx.typeDB) : sb.writtenPatch,
          writtenFieldPatch: patchNeedRename ? renameFieldPatchFormulas(sb.writtenFieldPatch, fwdMap, ctx.typeDB) : sb.writtenFieldPatch,
        });
      });
    }
  }
  const needClone = alphaTestedSyms !== testedSymsForEntry || !!testedAlphaIndices ||
    retStatus === 1 || splitNeedRename || patchNeedRename || thrownNeedRename;
  const alphaEntry = needClone
    ? Object.assign({}, cacheEntry, {
        returnValue: nextRet,
        writtenPatch: nextWP,
        writtenFieldPatch: nextWFP,
        thrownValue: nextTV,
        thrownPatch: nextTP,
        thrownFieldPatch: nextTFP,
        splitSummaries: nextSplits,
        alphaRetRenamed: retStatus === 1,
        alphaSplitRenamed: splitNeedRename,
        alphaPatchRenamed: patchNeedRename,
        alphaThrownRenamed: thrownNeedRename,
        alphaDerivedSpecs: derivedSpecs.length > 0 ? derivedSpecs : null,
        testedSyms: alphaTestedSyms,
        testedAlphaIndices,
      })
    : cacheEntry;
  if (allowPure && ac.pureKey) {
    const apk = (anyPathAllowed && ac.pureAnyPKey) ? ac.pureAnyPKey : ac.pureKey;
    storeMapSlot(storeTargetMap, apk, alphaEntry, !!(alphaTestedSyms || needListSlot));
  }
  if (allowFp && readSnap) {
    const afpKey = anyPathAllowed
      ? (siteFreeEntry ? ac.fpAnyPBaseKey : (forInKeyFree ? ac.fpAnyPSiteKeyNoFk : ac.fpAnyPSiteKey))
      : (siteFreeEntry ? ac.fpBaseKey : (forInKeyFree ? ac.fpSiteKeyNoFk : ac.fpSiteKey));
    storeFpBucket(storeTargetMap, afpKey, alphaEntry, readSnap);
  }
  if (!needClone && !cacheEntry.emittedFlows && ac.getNoFormKeys) {
    const nf = ac.getNoFormKeys();
    if (nf) {
      if (allowPure && nf.pureKey) {
        const npk = (anyPathAllowed && nf.pureAnyPKey) ? nf.pureAnyPKey : nf.pureKey;
        storeMapSlot(storeTargetMap, npk, cacheEntry, !!(alphaTestedSyms || needListSlot));
      }
      if (allowFp && readSnap && nf.fpBaseKey) {
        const nfpKey = anyPathAllowed
          ? (siteFreeEntry ? nf.fpAnyPBaseKey : (forInKeyFree ? nf.fpAnyPSiteKeyNoFk : nf.fpAnyPSiteKey))
          : (siteFreeEntry ? nf.fpBaseKey : (forInKeyFree ? nf.fpSiteKeyNoFk : nf.fpSiteKey));
        storeFpBucket(storeTargetMap, nfpKey, cacheEntry, readSnap);
      }
    }
  }
  calleeFn._hasAlphaCache = true;
}

function storeAlphaAndMaskedSummaries(args, opts) {
  const {
    activeForInKey,
    buildAlphaCanonFor,
    buildMaskedArgsFp,
    buildMaskedEpochKey,
    calleeFn,
    calleeInit,
    calleeResult,
    canParamMask,
    closureCaptures,
    ctx,
    eff,
    exactNoOpFlowReplay,
    extraArgsTag,
    freshEnvSnapshot,
    freshParamAddedSan,
    freshParamTruth,
    getAlphaCanon,
    instr,
    noThisSafe,
    pathKey,
    recFpParts,
    staticUsedParams,
    thisValue,
    valueHasHeapHandle,
  } = args;
  const {
    cacheEntry,
    isPureStore,
    canFpCache,
    effHeapClean,
    returnsObjRef,
    splitHasHeapOrSiteRef,
    anyPathAllowed,
    siteFreeEntry,
    forInKeyFree,
    needListSlot,
    storeTargetMap,
    storeMapSlot,
    storeFpBucket,
  } = opts;
  const readSnap = cacheEntry.readSnap;
  if (exactNoOpFlowReplay || cacheEntry.hasSideOutputs || cacheEntry.requiredEntryDynIdx || cacheEntry.requiredJobKey !== undefined || !(isPureStore || (canFpCache && readSnap))) return;

  const alphaOpts = {
    anyPathAllowed,
    siteFreeEntry,
    forInKeyFree,
    needListSlot,
    storeTargetMap,
    storeMapSlot,
    storeFpBucket,
  };
  const valHasAnySymFormula = (root) => {
    if (!root || typeof root !== 'object' || root.kind === D.V.BOTTOM) return false;
    if (root.formula) return true;
    if (root.kind !== D.V.DISJUNCT && root.kind !== D.V.CLOSURE && !root.resolutionValue && !root.rejectionValue) {
      return false;
    }
    const stk = [root];
    const seen = new Set();
    while (stk.length > 0) {
      const cur = stk.pop();
      if (!cur || typeof cur !== 'object' || seen.has(cur)) continue;
      seen.add(cur);
      if (cur.formula) return true;
      if (cur.kind === D.V.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = 0; i < cur.variants.length; i++) stk.push(cur.variants[i]);
      } else if (cur.kind === D.V.CLOSURE && Array.isArray(cur.captures)) {
        for (let i = 0; i < cur.captures.length; i++) {
          if (cur.captures[i] && cur.captures[i].value) stk.push(cur.captures[i].value);
        }
      }
      if (cur.resolutionValue) stk.push(cur.resolutionValue);
      if (cur.rejectionValue) stk.push(cur.rejectionValue);
    }
    return false;
  };
  let anyInputFormula = false;
  if (thisValue && valHasAnySymFormula(thisValue)) anyInputFormula = true;
  if (!anyInputFormula && Array.isArray(args.effectiveArgs)) {
    for (let ai = 0; ai < args.effectiveArgs.length; ai++) {
      if (valHasAnySymFormula(args.effectiveArgs[ai])) { anyInputFormula = true; break; }
    }
  }
  if (!anyInputFormula && Array.isArray(closureCaptures)) {
    for (let ci = 0; ci < closureCaptures.length; ci++) {
      const cap = closureCaptures[ci];
      const cv = cap && (cap.innerReg != null ? D.getReg(calleeInit, cap.innerReg) : cap.value);
      if (cv && valHasAnySymFormula(cv)) { anyInputFormula = true; break; }
    }
  }
  if (anyInputFormula) {
    tryStoreAlphaSummary(ctx, calleeFn, cacheEntry, getAlphaCanon(), isPureStore, !!(canFpCache && readSnap), alphaOpts);
  }

  // Dead / unread parameter masking: when reached blocks of this walk
  // never read one or more formal parameters (or extra trailing args)
  // and `arguments` / direct `eval` / rest params are absent, record
  // the exact used-parameter mask so subsequent calls differing only
  // in unread arguments hit this summary directly.
  if (canParamMask && calleeResult && !calleeResult.partial &&
      calleeResult.blockVariants && calleeFn._blockBodyUse) {
    const splitSummaries = cacheEntry.splitSummaries;
    const testedSymsForEntry = cacheEntry.testedSyms;
    const params = calleeFn.params;
    const nParams = params.length;
    const usedBits = new Uint8Array(nParams);
    const paramRegToIdx = new Map();
    for (let pi = 0; pi < nParams; pi++) {
      const pr = params[pi];
      if (typeof pr === 'string') paramRegToIdx.set(pr, pi);
      if ((freshParamTruth && freshParamTruth[pi] != null) ||
          (freshParamAddedSan && freshParamAddedSan[pi])) {
        usedBits[pi] = 1;
      }
    }
    if (Array.isArray(splitSummaries)) {
      for (let si = 0; si < splitSummaries.length; si++) {
        const sb = splitSummaries[si];
        if (!sb) continue;
        if (sb.param0 && nParams > 0) usedBits[0] = 1;
        if (Array.isArray(sb.paramNarrowings)) {
          for (let ni = 0; ni < sb.paramNarrowings.length; ni++) {
            const pn = sb.paramNarrowings[ni];
            if (pn && typeof pn.pi === 'number' && pn.pi >= 0 && pn.pi < nParams) {
              usedBits[pn.pi] = 1;
            }
          }
        }
      }
    }
    const nCaps = closureCaptures ? closureCaptures.length : 0;
    const usedCapBits = nCaps > 0 ? new Uint8Array(nCaps) : null;
    const capRegToIdx = nCaps > 0 ? new Map() : null;
    const capNarrowSlotKeys = new Set();
    if (nCaps > 0 && Array.isArray(splitSummaries)) {
      for (let si = 0; si < splitSummaries.length; si++) {
        const sb = splitSummaries[si];
        if (sb && Array.isArray(sb.capNarrowings)) {
          for (let ni = 0; ni < sb.capNarrowings.length; ni++) {
            const cn = sb.capNarrowings[ni];
            if (cn && cn.slotKey) capNarrowSlotKeys.add(cn.slotKey);
          }
        }
      }
    }
    const readKeys = cacheEntry.readKeysSet;
    const hasEnvLeakRisk = !!(returnsObjRef || !effHeapClean || cacheEntry.readLogFullScan);
    for (let ci = 0; ci < nCaps; ci++) {
      const c = closureCaptures[ci];
      if (!c || c.innerReg == null || cacheEntry.readLogFullScan ||
          (c.slotKey && capNarrowSlotKeys.has(c.slotKey))) {
        usedCapBits[ci] = 1;
        continue;
      }
      if (c.envCellId && (hasEnvLeakRisk || (readKeys && readKeys.has(c.envCellId)))) {
        usedCapBits[ci] = 1;
        continue;
      }
      if (c.envCellIds && c.envCellIds.size > 0) {
        if (hasEnvLeakRisk) {
          usedCapBits[ci] = 1;
          continue;
        }
        if (readKeys) {
          let hit = false;
          for (const eid of c.envCellIds) { if (readKeys.has(eid)) { hit = true; break; } }
          if (hit) { usedCapBits[ci] = 1; continue; }
        }
      }
      capRegToIdx.set(c.innerReg, ci);
    }
    let thisUsed = !!(noThisSafe || !recFpParts.thisPart || calleeFn.isArrow ||
      calleeFn.hasExplicitSuper || cacheEntry.readLogFullScan);
    let remainingUnused = thisUsed ? 0 : 1;
    for (let pi = 0; pi < nParams; pi++) if (!usedBits[pi]) remainingUnused++;
    if (usedCapBits) {
      for (let ci = 0; ci < nCaps; ci++) if (!usedCapBits[ci]) remainingUnused++;
    }
    const thisReg = calleeFn.thisReg;
    const markRegUsed = (reg) => {
      if (typeof reg !== 'string') return;
      const pi = paramRegToIdx.get(reg);
      if (pi !== undefined && !usedBits[pi]) { usedBits[pi] = 1; remainingUnused--; }
      if (!thisUsed && (reg === '__this__' || (thisReg != null && reg === thisReg))) {
        thisUsed = true;
        remainingUnused--;
      }
      if (capRegToIdx) {
        const ci = capRegToIdx.get(reg);
        if (ci !== undefined && !usedCapBits[ci]) { usedCapBits[ci] = 1; remainingUnused--; }
      }
    };
    if (remainingUnused > 0 && freshEnvSnapshot && calleeFn._finalSlotRegs) {
      for (const sk in freshEnvSnapshot) {
        markRegUsed(calleeFn._finalSlotRegs[sk]);
        if (remainingUnused === 0) break;
      }
    }
    if (remainingUnused > 0) {
      const bvMap = calleeResult.blockVariants;
      const takenEdges = calleeResult.takenEdges || null;
      const bodyUseMap = calleeFn._blockBodyUse;
      const blockPhisMap = calleeFn._blockPhis;
      for (const [bid, vars] of bvMap) {
        if (!vars || vars.length === 0) continue;
        const bu = bodyUseMap.get(bid);
        if (bu && bu.size > 0) {
          for (let pi = 0; pi < nParams; pi++) {
            if (!usedBits[pi] && bu.has(params[pi])) { usedBits[pi] = 1; remainingUnused--; }
          }
          if (!thisUsed && (bu.has('__this__') || (thisReg != null && bu.has(thisReg)))) {
            thisUsed = true;
            remainingUnused--;
          }
          if (usedCapBits) {
            for (let ci = 0; ci < nCaps; ci++) {
              if (!usedCapBits[ci] && bu.has(closureCaptures[ci].innerReg)) { usedCapBits[ci] = 1; remainingUnused--; }
            }
          }
          if (remainingUnused === 0) break;
        }
        const phis = blockPhisMap && blockPhisMap.get(bid);
        if (phis && phis.length > 0) {
          for (let fi = 0; fi < phis.length; fi++) {
            const incList = phis[fi].incoming;
            if (!incList) continue;
            for (let ii = 0; ii < incList.length; ii++) {
              const inc = incList[ii];
              const edgeTaken = takenEdges ? takenEdges.has(inc.pred + '\0' + bid) : bvMap.has(inc.pred);
              if (inc && typeof inc.value === 'string' && edgeTaken) {
                markRegUsed(inc.value);
                if (remainingUnused === 0) break;
              }
            }
            if (remainingUnused === 0) break;
          }
          if (remainingUnused === 0) break;
        }
      }
    }
    let paramBits = '';
    let hasNewZero = false;
    for (let pi = 0; pi < nParams; pi++) {
      if (usedBits[pi]) paramBits += '1';
      else {
        paramBits += '0';
        if (!(staticUsedParams && pi < staticUsedParams.length && !staticUsedParams[pi])) {
          hasNewZero = true;
        }
      }
    }
    let capBits = '';
    let hasCapZero = false;
    for (let ci = 0; ci < nCaps; ci++) {
      if (usedCapBits[ci]) capBits += '1';
      else { capBits += '0'; hasCapZero = true; }
    }
    const hasThisZero = !thisUsed && !noThisSafe && !!recFpParts.thisPart;
    const hasThisOrCapZero = hasThisZero || hasCapZero;
    const maskStr = hasThisOrCapZero
      ? (paramBits + '|' + (thisUsed ? '1' : '0') + '|' + capBits)
      : paramBits;
    if (hasNewZero || hasThisOrCapZero || recFpParts.extraArgsPart.length > 0) {
      const mArgsFp = buildMaskedArgsFp(maskStr);
      if (mArgsFp) {
        if (!calleeFn._usedParamMasks) calleeFn._usedParamMasks = new Set();
        calleeFn._usedParamMasks.add(maskStr);
        const mEp = buildMaskedEpochKey(maskStr);
        const hasHeapReads = !!(
          cacheEntry.readLogFullScan ||
          (cacheEntry.readSnap && cacheEntry.readSnap.length > 0) ||
          (cacheEntry.fieldReadSnap && cacheEntry.fieldReadSnap.length > 0) ||
          cacheEntry.uwReadSnap
        );
        let maskedPureOk = !cacheEntry.passMeta && !hasHeapReads && effHeapClean && !cacheEntry.exitDynIdx && !extraArgsTag && !returnsObjRef && !cacheEntry.slotReadSnap && !splitHasHeapOrSiteRef &&
          !eff.readsGlobalHeap && !ctx.tamper.builtinProtoTouched &&
          (noThisSafe || !thisUsed || !valueHasHeapHandle(thisValue));
        if (maskedPureOk) {
          for (let pi = 0; pi < nParams; pi++) {
            if (usedBits[pi] && valueHasHeapHandle(D.getReg(calleeInit, params[pi]))) {
              maskedPureOk = false;
              break;
            }
          }
        }
        if (maskedPureOk && closureCaptures) {
          for (let ci = 0; ci < closureCaptures.length; ci++) {
            if (usedCapBits && !usedCapBits[ci]) continue;
            const c = closureCaptures[ci];
            if (c && c.innerReg != null && valueHasHeapHandle(D.getReg(calleeInit, c.innerReg))) {
              maskedPureOk = false;
              break;
            }
          }
        }
        if (maskedPureOk) {
          const mpKey = anyPathAllowed
            ? ('mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp)
            : ('mb=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp);
          storeMapSlot(storeTargetMap, mpKey, cacheEntry, !!(testedSymsForEntry || needListSlot));
        } else if (canFpCache && readSnap) {
          const siteSfx = '|cs=' + instr._id + ((!forInKeyFree && activeForInKey) ? '|fk=' + activeForInKey : '');
          const mFpBase = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=' + pathKey + mEp;
          const mFpAnyP = 'mfp=' + calleeFn.id + '|a=' + mArgsFp + '|p=*' + mEp;
          const mFpKey = anyPathAllowed
            ? (siteFreeEntry ? mFpAnyP : (mFpAnyP + siteSfx))
            : (siteFreeEntry ? mFpBase : (mFpBase + siteSfx));
          storeFpBucket(storeTargetMap, mFpKey, cacheEntry, readSnap);
        }
        if (!hasThisOrCapZero) {
          tryStoreAlphaSummary(
            ctx,
            calleeFn,
            cacheEntry,
            buildAlphaCanonFor(maskStr, maskedPureOk, mEp),
            maskedPureOk,
            !maskedPureOk && !!(canFpCache && readSnap),
            alphaOpts
          );
        }
      }
    }
  }
}

module.exports = Object.freeze({
  storeAlphaAndMaskedSummaries,
});

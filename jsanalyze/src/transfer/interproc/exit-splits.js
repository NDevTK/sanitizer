// transfer/interproc/exit-splits.js — post-walk caller exit-split
// discrimination (caller-live mutated args, discriminated prop pairs,
// callability splits) and fresh per-parameter sanitizer / truthiness
// postcondition extraction.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const { OP } = require('../../ir.js');
const D = require('../../domain.js');
const { paramSplitFp, paramCallabilityTag } = require('./recursion-helpers.js');

function computeFreshExitSplits(args) {
  let {
    isEmptyOverlayOver, calleeFn, calleeInit, calleeResult, calleeThisDynKey, callerFn, callerThisArgReg, callerThisDynKey, closureCaptures, ctx, effectiveArgs, callerWantsExitSplits, getDeltaKeys, hasDiscriminatedExitSplits, hasParamCallabilitySplit, instr, isRecursive, origCallerEffectiveArgs, paramToCallerDyn, rawExitHeap, rawPreCallHeap, rawThrownHeap, rebindDynIdx, restEntryCell, restEntryObjId, splitChangedParamIndices, splitDiscPropPairs, spreadTail, state, thisObjIdForDyn
  } = args;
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
    if (origCallerEffectiveArgs && pi < origCallerEffectiveArgs.length &&
        D.getReg(state, argReg) !== origCallerEffectiveArgs[pi]) {
      return true;
    }
    const isCallerParamOrCap = (r) => {
      if (r == null) return false;
      if (callerFn.params && callerFn.params.indexOf(r) !== -1) return true;
      if (Array.isArray(callerFn.captures)) {
        for (let ci = 0; ci < callerFn.captures.length; ci++) {
          const cap = callerFn.captures[ci];
          if (cap && cap.innerReg === r) return true;
        }
      }
      return false;
    };
    const isParamOrDerivedAlias = (r) => {
      if ((!callerFn.params || callerFn.params.length === 0) &&
          (!Array.isArray(callerFn.captures) || callerFn.captures.length === 0)) {
        return false;
      }
      if (isCallerParamOrCap(r)) return true;
      if (!callerFn._defs) return false;
      const seen = new Set();
      const stack = [r];
      let reachedParam = false;
      while (stack.length > 0) {
        const cur = stack.pop();
        if (cur == null || seen.has(cur)) continue;
        seen.add(cur);
        if (isCallerParamOrCap(cur)) { reachedParam = true; continue; }
        const def = callerFn._defs.get(cur);
        if (!def) return false;
        if (def.op === OP.PHI && Array.isArray(def.incoming) && def.incoming.length > 0) {
          for (let ki = 0; ki < def.incoming.length; ki++) {
            stack.push(def.incoming[ki].value);
          }
        } else if (def.op === OP.CALL && Array.isArray(def.args) && def.args.length === 1) {
          const cDef = callerFn._defs.get(def.callee);
          if (cDef && cDef.op === OP.GET_GLOBAL && cDef.name === 'String') {
            stack.push(def.args[0]);
          } else {
            return false;
          }
        } else {
          return false;
        }
      }
      return reachedParam;
    };
    if (isParamOrDerivedAlias(argReg)) return true;
    const isRegLiveInSuccs = (r) => {
      if (r == null) return false;
      if (isCallerParamOrCap(r)) return true;
      const rDef = callerFn._defs && callerFn._defs.get(r);
      if (rDef && rDef.op === OP.LOAD_CELL) return true;
      const blkId0 = ctx.frame.blockId;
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
    const blkId = ctx.frame.blockId;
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
        if (typeof ci.fields.values === 'function') {
          for (const vReg of ci.fields.values()) {
            if (vReg === argReg) return true;
          }
        } else if (Array.isArray(ci.fields)) {
          for (let ki = 0; ki < ci.fields.length; ki++) {
            const pair = ci.fields[ki];
            if (Array.isArray(pair) && pair[1] === argReg) return true;
          }
        }
      }
      if (ci.getters && typeof ci.getters.values === 'function') {
        for (const vReg of ci.getters.values()) if (vReg === argReg) return true;
      }
      if (ci.setters && typeof ci.setters.values === 'function') {
        for (const vReg of ci.setters.values()) if (vReg === argReg) return true;
      }
      if (ci.meta && typeof ci.meta.values === 'function') {
        for (const vReg of ci.meta.values()) if (vReg === argReg) return true;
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
    if (calleeFn.isAsync || calleeFn.isGenerator) return false;
    const isHeapSemanticallyUnchanged = (exitH, preH) => {
      if (!exitH || isEmptyOverlayOver(exitH, preH)) return true;
      const dKeys = (getDeltaKeys && preH === rawPreCallHeap)
        ? getDeltaKeys(exitH)
        : D.overlaysDelta(exitH, preH).keys;
      if (!dKeys || dKeys.size === 0) return true;
      for (const k of dKeys) {
        const preC = D.overlayGetRaw(preH, k);
        const postC = D.overlayGetRaw(exitH, k);
        if (!preC || !postC || !D.cellsEquivalentForCache(preC, postC)) return false;
      }
      return true;
    };
    if ((isRecursive || ctx.walk.callbackFixpointWidening) &&
        !(isHeapSemanticallyUnchanged(rawExitHeap, rawPreCallHeap) &&
          (!rawThrownHeap || isHeapSemanticallyUnchanged(rawThrownHeap, rawPreCallHeap)))) {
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
    const effCtrlRegsForParam = (ctx.frame && ctx.frame.discardReturn && callerFn && callerFn._ctrlRegs)
      ? callerFn._ctrlRegs
      : (callerFn && callerFn._ctrlOrRetRegs);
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
        let paramSanChanged = false;
        let paramSanOrNarrow = false;
        for (let vi = 1; vi < evs.length; vi++) {
          const pvi = evs[vi] && D.getReg(evs[vi], pr);
          if (sanSig(pvi) !== pSig0) {
            hasSanOrTaintSplit = true;
            paramSanChanged = true;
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
            let argIsNonCtrlGetPropOnly = false;
            if (!paramSanChanged && callerFn && callerFn._defs && effCtrlRegsForParam &&
                instr && Array.isArray(instr.args) && pi < instr.args.length) {
              const aReg = instr.args[pi];
              const aDef = aReg != null ? callerFn._defs.get(aReg) : null;
              if (aDef && aDef.op === OP.GET_PROP && typeof aDef.propName === 'string' &&
                  !effCtrlRegsForParam.has(aReg) &&
                  !(callerFn._ctrlProps && callerFn._ctrlProps.has(aDef.propName))) {
                argIsNonCtrlGetPropOnly = true;
              }
            }
            let localCallabilitySplit = false;
            if (isEmptyOverlayOver(rawExitHeap, rawPreCallHeap)) {
              let sawObjP = false;
              let sawFnP = false;
              for (let vi = 0; vi < evs.length; vi++) {
                const ct = paramCallabilityTag(evs[vi] && D.getReg(evs[vi], pr), ctx.typeDB);
                if (ct === 'obj') sawObjP = true;
                else if (ct === 'fn') sawFnP = true;
              }
              if (sawObjP && sawFnP) {
                hasParamCallabilitySplit = true;
                localCallabilitySplit = true;
              }
            }
            if (!argIsNonCtrlGetPropOnly || localCallabilitySplit) {
              hasLiveParamSplit = true;
              if (paramSanOrNarrow) hasCallerSanOrTaintSplit = true;
              if (!splitChangedParamIndices) splitChangedParamIndices = [];
              splitChangedParamIndices.push(pi);
            }
          }
        }
      }
    }
    if (Array.isArray(closureCaptures) && closureCaptures.length > 0 && calleeInit) {
      for (let ci = 0; ci < closureCaptures.length; ci++) {
        const cap = closureCaptures[ci];
        if (!cap || cap.innerReg == null || !cap.slotKey) continue;
        const origCap = D.getReg(calleeInit, cap.innerReg);
        if (!origCap || origCap.kind === D.V.BOTTOM) continue;
        if (origCap.kind === D.V.OBJECT && origCap.objId && calleeInit.heap) {
          const cc = D.overlayGetRaw(calleeInit.heap, origCap.objId);
          if (cc && cc.kind === 'ClosureCell') continue;
        }
        const cv0 = evs[0] && D.getReg(evs[0], cap.innerReg);
        const cSig0 = sanSig(cv0);
        const cFp0 = cv0 ? paramSplitFp(cv0) : null;
        let capDiffered = false;
        let capSanOrNarrow = false;
        const isNarrowableCap = !!(origCap.kind === D.V.DISJUNCT ||
          origCap.kind === D.V.TOP || (origCap.kind === D.V.OPAQUE && !origCap.typeName));
        for (let vi = 1; vi < evs.length; vi++) {
          const cvi = evs[vi] && D.getReg(evs[vi], cap.innerReg);
          if (sanSig(cvi) !== cSig0) {
            hasSanOrTaintSplit = true;
            capSanOrNarrow = true;
            capDiffered = true;
            break;
          }
          if (cvi && (cv0 !== origCap || cvi !== origCap) && paramSplitFp(cvi) !== cFp0) {
            const propOrTypeRefined = !!((origCap.kind === D.V.OPAQUE || origCap.kind === D.V.OBJECT) &&
              ((cv0 && cv0.refinedProps) !== (cvi && cvi.refinedProps) ||
               (cv0 && cv0.typeName) !== (cvi && cvi.typeName)));
            if (isNarrowableCap || propOrTypeRefined) {
              hasSanOrTaintSplit = true;
              capSanOrNarrow = true;
            }
            capDiffered = true;
          }
        }
        if (capDiffered && instr && instr.liveBindings && instr.liveBindings[cap.slotKey] != null) {
          hasLiveParamSplit = true;
          if (capSanOrNarrow) hasCallerSanOrTaintSplit = true;
        }
      }
    }
    const valueTypeTag = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return null;
      if (v.kind === D.V.CONCRETE) return v.value === null ? 'null' : typeof v.value;
      if (v.kind === D.V.OBJECT) {
        return ((v.typeName && v.typeName.startsWith('class:')) || v.objId === 'builtin:Function.prototype') ? 'function' : 'object';
      }
      if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) return 'function';
      if (v.kind === D.V.INTERVAL) return 'number';
      if (v.kind === D.V.ONE_OF && v.typeName) return v.typeName;
      if (v.kind === D.V.OPAQUE && v.typeName && !(v.typeNames && v.typeNames.size > 1)) {
        if (v.typeName === 'Boolean') return 'boolean';
        if (v.typeName === 'Number') return 'number';
        if (v.typeName === 'String') return 'string';
        if (v.typeName === 'BigInt') return 'bigint';
        if (v.typeName === 'Symbol') return 'symbol';
        if (v.typeName === 'Function') return 'function';
      }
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
    let hasDiscriminator = hasParamCallabilitySplit;
    const finiteValsOf = (v) => {
      if (!v) return null;
      if (v.kind === D.V.CONCRETE) return [v.value];
      if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) return v.values;
      if (v.kind === D.V.OPAQUE && v.typeName === 'Boolean' && !(v.typeNames && v.typeNames.size > 1)) return [false, true];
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
          const rc = D.overlayGetRaw(evs[vi].heap, rv.objId);
          if (rc && rc.kind === 'Array' && rc.fields && rc.fields.length) {
            const lv = rc.fields.length;
            if (lv.kind === D.V.CONCRETE && lv.value === 0) sawZeroLen = true;
            else sawNonZeroLen = true;
          }
        }
      }
      if (sawZeroLen && sawNonZeroLen) hasDiscriminator = true;
    }
    // Distinct returned object-identity sets (e.g. `builtin:Object.prototype`
    // vs `Disj[O:a, O:oc, builtin:Object.prototype]` from `Object.getPrototypeOf`
    // wrappers) directly discriminate exits when a live caller parameter is narrowed.
    if (!hasDiscriminator && hasLiveParamSplit) {
      const objSetSig = (rv) => {
        if (!rv || rv.kind === D.V.BOTTOM) return null;
        const vs = D.disjunctVariants(rv);
        if (vs.length === 0) return null;
        const ids = [];
        for (let ii = 0; ii < vs.length; ii++) {
          const v = vs[ii];
          if (!v || v.kind === D.V.BOTTOM) continue;
          if (v.kind === D.V.OBJECT && v.objId) ids.push('o:' + v.objId);
          else if (v.kind === D.V.CONCRETE && v.value === null) ids.push('null');
          else return null;
        }
        if (ids.length === 0) return null;
        if (ids.length > 1) ids.sort();
        return ids.join('|');
      };
      let firstSig = null;
      for (let vi = 0; vi < ervs.length; vi++) {
        const sig = objSetSig(ervs[vi]);
        if (sig === null) continue;
        if (firstSig === null) firstSig = sig;
        else if (firstSig !== sig) { hasDiscriminator = true; break; }
      }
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
          const c = evs[vi] && evs[vi].heap ? D.overlayGetRaw(evs[vi].heap, oid) : null;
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
    const effCtrlRegs = (ctx.frame && ctx.frame.discardReturn && callerFn && callerFn._ctrlRegs)
      ? callerFn._ctrlRegs
      : (callerFn && callerFn._ctrlOrRetRegs);
    const calleeWants = ctx.walk.callbackFixpointWidening
      ? (hasSanOrTaintSplit && hasDiscriminator)
      : ((hasDistinctPath || hasSanOrTaintSplit) && hasDiscriminator);
    if (!calleeWants) return false;
    const callerRelevant = hasLiveParamSplit || hasDynSplit || hasArgObjSplit ||
      (hasCallerSanOrTaintSplit && hasDistinctPath) ||
      !callerFn || !effCtrlRegs ||
      (instr != null && instr.dest != null && effCtrlRegs.has(instr.dest));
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
              const rc = ev && ev.heap ? D.overlayGetRaw(ev.heap, restEntryObjId) : null;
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
          const pc = D.overlayGetRaw(ev.heap, pv.objId);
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
    const KEY_EXCLUSION_FACTS = new Set(['!__proto__', '!prototype', '!constructor']);
    const isPureToStringValue = (v, heap) => {
      if (!v || v.kind === D.V.BOTTOM) return true;
      const vars = D.disjunctVariants(v);
      for (let vi = 0; vi < vars.length; vi++) {
        const vv = vars[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind === D.V.CONCRETE || vv.kind === D.V.INTERVAL ||
            vv.kind === D.V.STR_PATTERN || vv.kind === D.V.ONE_OF) continue;
        if (vv.kind === D.V.OPAQUE) {
          if (vv.typeName === 'String' || vv.typeName === 'Number' ||
              vv.typeName === 'Boolean' || vv.typeName === 'BigInt' ||
              (vv.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)))) continue;
          return false;
        }
        if (vv.kind === D.V.OBJECT && vv.objId && heap) {
          const cell = D.overlayGet(heap, vv.objId);
          if (cell && (cell.kind === 'Array' || cell.kind === 'Object' || cell.kind === 'object') &&
              !cell.protoUnknown && !D.cellMeta(cell, 'hasAccessor') &&
              !D.cellMeta(cell, 'opaqueSource') && !D.cellMeta(cell, 'computedWrite') &&
              !(cell.fields && (Object.prototype.hasOwnProperty.call(cell.fields, 'toString') ||
                Object.prototype.hasOwnProperty.call(cell.fields, 'valueOf'))) &&
              !(cell.symbols && Object.prototype.hasOwnProperty.call(cell.symbols, 'Symbol.toPrimitive'))) {
            continue;
          }
          return false;
        }
        return false;
      }
      return true;
    };
    const collectParamPhiAliases = (paramReg, allowToStringCoercion) => {
      if (!bvMap || !calleeFn.cfg || !calleeFn.cfg.blocks) return null;
      const exactAliasSet = new Set([paramReg]);
      const coercedAliasSet = new Set();
      const isAnyAlias = (r) => exactAliasSet.has(r) || coercedAliasSet.has(r);
      let changed = true;
      while (changed) {
        changed = false;
        for (const [_bid, blk] of calleeFn.cfg.blocks) {
          const blkVars = bvMap.get(_bid);
          if (!blkVars || blkVars.length === 0) continue;
          const ins = blk.instructions;
          for (let ii = 0; ii < ins.length; ii++) {
            const inst = ins[ii];
            if (inst.op === OP.PHI) {
              if (inst.dest == null || isAnyAlias(inst.dest) || !Array.isArray(inst.incoming)) continue;
              let sawLive = false;
              let allExact = true;
              let allAny = true;
              for (let ki = 0; ki < inst.incoming.length; ki++) {
                const inc = inst.incoming[ki];
                const pVars = bvMap.get(inc.pred);
                if (!pVars || pVars.length === 0) continue;
                sawLive = true;
                if (!exactAliasSet.has(inc.value)) allExact = false;
                if (!isAnyAlias(inc.value)) { allAny = false; break; }
              }
              if (sawLive && allExact) {
                exactAliasSet.add(inst.dest);
                changed = true;
              } else if (sawLive && allAny && allowToStringCoercion) {
                coercedAliasSet.add(inst.dest);
                changed = true;
              }
            } else if (allowToStringCoercion && inst.op === OP.CALL &&
                inst.dest != null && !isAnyAlias(inst.dest) &&
                Array.isArray(inst.args) && inst.args.length === 1 &&
                isAnyAlias(inst.args[0]) && inst.callee != null) {
              // Recognize pure `String(alias)` calls whose callee is provably GlobalStringCtor.
              // Check `bvMap` on the block entry (when callee was defined in a dominator) OR
              // an intra-block `GetGlobal("String")` (when `String` is loaded in this block
              // and `globalThis.String` has not been shadowed on the heap).
              let isStringCtor = false;
              let allEntryStringCtor = true;
              for (let bi = 0; bi < blkVars.length; bi++) {
                const cv = D.getReg(blkVars[bi], inst.callee);
                if (!cv || cv.kind !== D.V.OPAQUE || cv.typeName !== 'GlobalStringCtor') {
                  allEntryStringCtor = false;
                  break;
                }
              }
              if (allEntryStringCtor) {
                isStringCtor = true;
              } else {
                const winCellStr = rawPreCallHeap && D.overlayGet(rawPreCallHeap, 'dom:global:window');
                const globalStrOverwritten = !!((rawPreCallHeap && D.overlayGet(rawPreCallHeap, 'dom:global:String')) ||
                  (winCellStr && ((winCellStr.fields && Object.prototype.hasOwnProperty.call(winCellStr.fields, 'String')) ||
                    D.cellMeta(winCellStr, 'any') || D.cellMeta(winCellStr, 'computedWrite'))));
                if (!globalStrOverwritten) {
                  for (let pj = ii - 1; pj >= 0; pj--) {
                    if (ins[pj].dest === inst.callee) {
                      if (ins[pj].op === OP.GET_GLOBAL && ins[pj].name === 'String') {
                        isStringCtor = true;
                      }
                      break;
                    }
                  }
                }
              }
              if (isStringCtor) {
                coercedAliasSet.add(inst.dest);
                changed = true;
              }
            }
          }
        }
      }
      if (exactAliasSet.size <= 1 && coercedAliasSet.size === 0) return null;
      return { exact: exactAliasSet, coerced: coercedAliasSet };
    };
    const extractEffectiveSanForVariant = (vv) => {
      if (!vv || vv.kind === D.V.BOTTOM) return null;
      const out = new Set();
      if (vv.sanitizedFor && vv.sanitizedFor.size > 0) {
        for (const f of vv.sanitizedFor) out.add(f);
      }
      // ECMA-262 §7.1.12.1 / §7.1.17: non-string primitives never stringify
      // to magic prototype keys, and concrete strings exclude any magic key
      // they do not equal.
      const opaqueAllNonStrPrim = (v) => {
        if (v.kind !== D.V.OPAQUE) return false;
        const isPrim = (tn) => tn === 'Number' || tn === 'Boolean' || tn === 'BigInt';
        if (v.typeNames && v.typeNames.size > 0) {
          for (const tn of v.typeNames) if (!isPrim(tn)) return false;
          return true;
        }
        return isPrim(v.typeName);
      };
      const opaqueDefNonStr = (v) => {
        if (v.kind !== D.V.OPAQUE) return false;
        if (v.typeNames && v.typeNames.size > 0) {
          for (const tn of v.typeNames) {
            if (!tn || tn === 'String' || tn === 'string') return false;
          }
          return true;
        }
        return !!(v.typeName && v.typeName !== 'String' && v.typeName !== 'string');
      };
      if (vv.kind === D.V.INTERVAL || opaqueAllNonStrPrim(vv)) {
        out.add('!__proto__'); out.add('!prototype'); out.add('!constructor');
        out.add('!str:__proto__'); out.add('!str:prototype'); out.add('!str:constructor');
      } else if (vv.kind === D.V.OBJECT || vv.kind === D.V.CLOSURE || vv.kind === D.V.BOUND_METHOD ||
          vv.kind === D.V.KEY_LIST || opaqueDefNonStr(vv)) {
        out.add('!str:__proto__'); out.add('!str:prototype'); out.add('!str:constructor');
      } else if (vv.kind === D.V.CONCRETE) {
        if (typeof vv.value === 'string') {
          if (vv.value !== '__proto__') { out.add('!__proto__'); out.add('!str:__proto__'); }
          if (vv.value !== 'prototype') { out.add('!prototype'); out.add('!str:prototype'); }
          if (vv.value !== 'constructor') { out.add('!constructor'); out.add('!str:constructor'); }
        } else if (typeof vv.value !== 'symbol') {
          out.add('!__proto__'); out.add('!prototype'); out.add('!constructor');
          out.add('!str:__proto__'); out.add('!str:prototype'); out.add('!str:constructor');
        } else {
          out.add('!str:__proto__'); out.add('!str:prototype'); out.add('!str:constructor');
        }
      } else if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0) {
        let hasProto = false, hasPrototype = false, hasCtor = false, hasSym = false;
        let hasStrProto = false, hasStrPrototype = false, hasStrCtor = false;
        for (let wi = 0; wi < vv.values.length; wi++) {
          const wv = vv.values[wi];
          if (typeof wv === 'symbol') { hasSym = true; continue; }
          if (wv === '__proto__') { hasProto = true; hasStrProto = true; }
          else if (wv === 'prototype') { hasPrototype = true; hasStrPrototype = true; }
          else if (wv === 'constructor') { hasCtor = true; hasStrCtor = true; }
        }
        if (!hasSym) {
          if (!hasProto) out.add('!__proto__');
          if (!hasPrototype) out.add('!prototype');
          if (!hasCtor) out.add('!constructor');
        }
        if (!hasStrProto) out.add('!str:__proto__');
        if (!hasStrPrototype) out.add('!str:prototype');
        if (!hasStrCtor) out.add('!str:constructor');
      }
      return out.size > 0 ? out : null;
    };
    const extractEffectiveSan = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return null;
      if (v.kind !== D.V.DISJUNCT) return extractEffectiveSanForVariant(v);
      if (!Array.isArray(v.variants) || v.variants.length === 0) return null;
      let common = null;
      for (let vi = 0; vi < v.variants.length; vi++) {
        const vv = v.variants[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        const vSan = extractEffectiveSanForVariant(vv);
        if (!vSan || vSan.size === 0) return null;
        if (common === null) common = new Set(vSan);
        else {
          for (const f of common) if (!vSan.has(f)) common.delete(f);
          if (common.size === 0) return null;
        }
      }
      return common && common.size > 0 ? common : null;
    };
    for (let pi = 0; pi < calleeFn.params.length; pi++) {
      if (pi === calleeFn.restParamIndex) continue;
      const origArg = effectiveArgs[pi];
      if (!origArg || !(origArg.labels && origArg.labels.size > 0)) continue;
      const origEffSan = extractEffectiveSan(origArg);
      const allowToStr = isPureToStringValue(origArg, rawPreCallHeap);
      const candidateRegs = [{ reg: calleeFn.params[pi], keyExclOnly: false }];
      const phiAliases = collectParamPhiAliases(calleeFn.params[pi], allowToStr);
      if (phiAliases) {
        for (const r of phiAliases.exact) {
          if (r !== calleeFn.params[pi]) candidateRegs.push({ reg: r, keyExclOnly: false });
        }
        for (const r of phiAliases.coerced) {
          if (r !== calleeFn.params[pi]) candidateRegs.push({ reg: r, keyExclOnly: true });
        }
      }
      let addedSet = null;
      for (let ci = 0; ci < candidateRegs.length; ci++) {
        const cReg = candidateRegs[ci].reg;
        const keyExclOnly = candidateRegs[ci].keyExclOnly;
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
          if (keyExclOnly && !KEY_EXCLUSION_FACTS.has(f)) continue;
          if (!origEffSan || !origEffSan.has(f)) {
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
  return {
    callerWantsExitSplits, hasDiscriminatedExitSplits, hasParamCallabilitySplit,
    splitChangedParamIndices, splitDiscPropPairs,
    freshExitPath, freshThrownPath, freshHasThrown, freshParamAddedSan, freshParamTruth,
  };
}

module.exports = Object.freeze({
  computeFreshExitSplits,
});

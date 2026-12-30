// worklist/variants.js — per-block multi-variant table insertion, coalescing,
// widening, and state-tagging helpers for the CFG worklist engine.
//
// Strictly acyclic: depends only on domain.js, smt.js, and bounds.js.

'use strict';

const D = require('../domain.js');
const SMT = require('../smt.js');
const BOUNDS = require('../bounds.js');

// Variant insertion rules:
//   * If an existing variant has the same (regs, heap) shape AND the same
//     `fromBlock`, we merge the newcomer's `path` and `assumptionIds` via
//     disjunction / union. If the merge does not change the existing variant,
//     `added` is false and no re-processing is required.
//   * If the newcomer is a back-edge arrival at a loop header
//     (`wideningJoin === true`), we widen it into any existing variant that
//     also arrived on a back edge in the same outer-exact bucket, collapsing
//     iteration-count differences at the lattice level so loops terminate.
//   * Otherwise the newcomer is appended (or coalesced once a bucket reaches
//     `BOUNDS.MAX_BLOCK_VARIANTS`) and `added` is true.
const _pathConjunctsMemo = new WeakMap();

function mergeStateIds(aIds, bIds) {
  if (!bIds || bIds.length === 0 || aIds === bIds) return aIds;
  if (!aIds || aIds.length === 0) return bIds;
  let merged = null;
  let seen = null;
  for (let i = 0; i < bIds.length; i++) {
    const id = bIds[i];
    if (!seen) {
      if (aIds.indexOf(id) !== -1) continue;
      seen = new Set(aIds);
      merged = aIds.slice();
    }
    if (!seen.has(id)) {
      seen.add(id);
      merged.push(id);
    }
  }
  return merged ? Object.freeze(merged) : aIds;
}

function mergeStateEffects(aEff, bEff) {
  if (!bEff || bEff.length === 0 || aEff === bEff) return aEff;
  if (!aEff || aEff.length === 0) return bEff;
  let merged = null;
  let seen = null;
  for (let i = 0; i < bEff.length; i++) {
    const e = bEff[i];
    if (!seen) {
      if (aEff.indexOf(e) !== -1) continue;
      seen = new Set(aEff);
      merged = aEff.slice();
    }
    if (!seen.has(e)) {
      seen.add(e);
      merged.push(e);
    }
  }
  return merged ? Object.freeze(merged) : aEff;
}

function pathConjunctsOf(p) {
  if (!p) return null;
  const hit = _pathConjunctsMemo.get(p);
  if (hit !== undefined) return hit;
  const ast = SMT.astOf(p);
  if (!ast) return null;
  const items = [];
  const stk = [ast];
  while (stk.length > 0) {
    const cur = stk.pop();
    if (!cur) continue;
    if (cur.op === 'and' && Array.isArray(cur.args)) {
      for (let i = cur.args.length - 1; i >= 0; i--) stk.push(cur.args[i]);
    } else {
      items.push({ ast: cur, hash: SMT.astHash(cur) });
    }
  }
  let byHash = null;
  if (items.length > 2) {
    byHash = new Map();
    for (let i = 0; i < items.length; i++) {
      const it = items[i];
      let arr = byHash.get(it.hash);
      if (!arr) { arr = []; byHash.set(it.hash, arr); }
      arr.push(it.ast);
    }
  }
  const entry = { items, byHash };
  if (Object.isFrozen(p)) _pathConjunctsMemo.set(p, entry);
  return entry;
}

// Syntactic entailment `stronger ⇒ weaker`: true iff `weaker` is unconditionally
// true (`null`), identical to `stronger`, or every top-level `and` conjunct of
// `weaker` appears syntactically in `stronger`. Never crosses incompatible paths.
function pathImplies(stronger, weaker) {
  if (stronger === weaker) return true;
  if (!weaker) return !(stronger && stronger.incompatible);
  if (!stronger) return false;
  if (!!stronger.incompatible !== !!weaker.incompatible) return false;
  const wcEntry = pathConjunctsOf(weaker);
  const scEntry = pathConjunctsOf(stronger);
  if (!wcEntry || !scEntry) return false;
  const wc = wcEntry.items;
  const sc = scEntry.items;
  if (sc.length < wc.length) return false;
  const sByHash = scEntry.byHash;
  if (sByHash) {
    for (let wi = 0; wi < wc.length; wi++) {
      const wItem = wc[wi];
      const bucket = sByHash.get(wItem.hash);
      if (!bucket) return false;
      let matched = false;
      for (let bi = 0; bi < bucket.length; bi++) {
        if (SMT.astEquals(bucket[bi], wItem.ast)) { matched = true; break; }
      }
      if (!matched) return false;
    }
    return true;
  }
  for (let wi = 0; wi < wc.length; wi++) {
    const wItem = wc[wi];
    let matched = false;
    for (let si = 0; si < sc.length; si++) {
      if (sc[si].hash === wItem.hash && SMT.astEquals(sc[si].ast, wItem.ast)) {
        matched = true;
        break;
      }
    }
    if (!matched) return false;
  }
  return true;
}

function stringShrinkMaxLen(v) {
  if (!v) return null;
  if (v.kind === D.V.CONCRETE && typeof v.value === 'string') return v.value.length;
  if (v.kind === D.V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values) && v.values.length > 0) {
    let maxLen = 0;
    for (let i = 0; i < v.values.length; i++) {
      const sv = v.values[i];
      if (typeof sv !== 'string') return null;
      if (sv.length > maxLen) maxLen = sv.length;
    }
    return maxLen;
  }
  return null;
}

function readShrinkMeasure(state, cand, trackRead) {
  if (!state || !cand) return null;
  if (cand.kind === 'reg') {
    return stringShrinkMaxLen(D.getReg(state, cand.reg));
  }
  if (cand.kind === 'field') {
    const c = state.heap
      ? (trackRead ? D.overlayGetField(state.heap, cand.objId, cand.prop) : D.overlayGetRaw(state.heap, cand.objId))
      : null;
    const v = c && c.fields ? c.fields[cand.prop] : null;
    return stringShrinkMaxLen(v);
  }
  return null;
}

function mergeWidenGen(gA, gB) {
  if (!gA || !gB) return null;
  if (gA === gB) return gA;
  let out = null;
  let sameAsA = true;
  let sameAsB = true;
  let aCount = 0;
  let outCount = 0;
  for (const k in gA) {
    aCount++;
    if (Object.prototype.hasOwnProperty.call(gB, k)) {
      const va = gA[k];
      const vb = gB[k];
      const vm = va >= vb ? va : vb;
      if (!out) out = Object.create(null);
      out[k] = vm;
      outCount++;
      if (vm !== va) sameAsA = false;
      if (vm !== vb) sameAsB = false;
    } else {
      sameAsA = false;
    }
  }
  if (!out) return null;
  if (sameAsA && outCount === aCount) return gA;
  let bCount = 0;
  for (const k in gB) bCount++;
  if (sameAsB && outCount === bCount) return gB;
  return Object.freeze(out);
}

function isGenStrictlySuperseded(exGen, newGen) {
  if (!exGen || !newGen || exGen === newGen) return false;
  let anyGreater = false;
  let exCount = 0;
  let newCount = 0;
  for (const k in newGen) {
    newCount++;
    if (!Object.prototype.hasOwnProperty.call(exGen, k)) return false;
    const nv = newGen[k];
    const ev = exGen[k];
    if (nv < ev) return false;
    if (nv > ev) anyGreater = true;
  }
  if (!anyGreater) return false;
  for (const k in exGen) exCount++;
  return exCount === newCount;
}

function tombstoneVariantSlot(list, idx, variantGenList, onTombstone, onTombstoneCtx) {
  list[idx] = null;
  if (variantGenList && idx < variantGenList.length) variantGenList[idx] = null;
  if (onTombstone) {
    if (onTombstoneCtx) onTombstone.call(onTombstoneCtx, idx);
    else onTombstone(idx);
  }
}

function outerExactBucketMatches(existing, candidate, outerShrinkCand, newOuterLen, noMergeRegs, ownLoopPhiRegs, liveRegs) {
  if (outerShrinkCand && newOuterLen !== null) {
    if (readShrinkMeasure(existing, outerShrinkCand) !== newOuterLen) return false;
  }
  if (noMergeRegs && noMergeRegs.size > 0) {
    for (const nmr of noMergeRegs) {
      if (ownLoopPhiRegs && ownLoopPhiRegs.has(nmr)) continue;
      if (liveRegs && !liveRegs.has(nmr)) continue;
      const va = D.getReg(existing, nmr);
      const vb = D.getReg(candidate, nmr);
      if (va === vb || D.equals(va, vb)) continue;
      // Only split buckets when at least one side is a concrete exact-loop
      // value (e.g. for-in cursor / bounded array index); widened intervals
      // collapse into one bucket so D14 finite termination always holds.
      const aConc = !!(va && va.kind === D.V.CONCRETE);
      const bConc = !!(vb && vb.kind === D.V.CONCRETE);
      if (aConc || bConc) return false;
    }
  }
  return true;
}

function computeNmTupleKey(st, nmRegs) {
  let k = '';
  for (let ri = 0; ri < nmRegs.length; ri++) {
    const v = D.getReg(st, nmRegs[ri]);
    if (!v || (v.labels && v.labels.size > 0)) return null;
    if (ri > 0) k += '\u0001';
    if (v.kind === D.V.CONCRETE) {
      k += D.canonKey(v.value);
    } else if (v.kind === D.V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values) && v.values.length > 0) {
      k += 'O:' + v.values.join('\u0002');
    } else {
      return null;
    }
  }
  return k;
}

function compactNmArray(list, arr) {
  if (!arr || arr.length === 0) return;
  let w = 0;
  for (let r = 0; r < arr.length; r++) {
    if (list[arr[r]]) arr[w++] = arr[r];
  }
  arr.length = w;
}

function pruneNmTombstones(list, useNmIndex, nmKey) {
  if (!useNmIndex) return;
  compactNmArray(list, list._nmWild);
  if (nmKey !== null) {
    const b = list._nmBuckets.get(nmKey);
    if (b) {
      compactNmArray(list, b);
      if (b.length === 0) list._nmBuckets.delete(nmKey);
    }
  } else {
    for (const [k, b] of list._nmBuckets) {
      compactNmArray(list, b);
      if (b.length === 0) list._nmBuckets.delete(k);
    }
  }
}

/**
 * Insert or merge a CFG block variant into `blockVariants.get(blockId)`.
 *
 * @param {Map<string, Array<object>>} blockVariants
 * @param {string} blockId
 * @param {object} newState
 * @param {object} [opts]
 * @returns {{ added: boolean, variantIdx: number, variantCapped?: boolean }}
 */
function insertVariant(blockVariants, blockId, newState, opts) {
  let list = blockVariants.get(blockId);
  if (!list || list.length === 0) {
    if (!list) {
      list = [newState];
      blockVariants.set(blockId, list);
    } else {
      list.push(newState);
    }
    if (opts) {
      if (opts.latchTailKey != null) {
        list._latchTailKeys = [opts.latchTailKey];
      }
      if (opts.bodyConcreteStep && !opts.wideningJoin && !opts.exactForInIdxReg &&
          !opts.exitJoin && !opts.latchJoin && !opts.exactLatchShrinkSpec &&
          !opts.exactShrinkSpec && !opts.exactConcreteStep) {
        list._concreteStepBuckets = new Map([[opts.bodyConcreteStep, [0]]]);
      }
      if (opts.variantGenList) opts.variantGenList[0] = opts.inWidenGen || null;
    }
    return { added: true, variantIdx: 0 };
  }
  const {
    wideningJoin = false,
    liveRegs = null,
    liveRegsHashed = null,
    keepDeadRegs = null,
    deadOnlyKeepHashed = null,
    exactForInIdxReg = null,
    exactLatchJoin = false,
    exactLatchShrinkSpec = null,
    noMergeRegs = null,
    typeDB = null,
    ctrlRegs = null,
    ctrlProps = null,
    singleUseReadRegs = null,
    branchOnlyRegs = null,
    latchJoin = false,
    latchTailKey = null,
    exitJoin = false,
    exactShrinkSpec = null,
    outerShrinkCand = null,
    ownLoopPhiRegs = null,
    entryHeap = null,
    ctrlLengthRegs = null,
    ctrlPropScope = null,
    diagOut = null,
    inLoopBlock = false,
    inExactLoop = false,
    allEnclosingExact = false,
    outerShrinkReg = null,
    thresholdsByReg = null,
    exactConcreteStep = null,
    bodyConcreteStep = null,
    heapReachCache = null,
    inWidenGen = null,
    variantGenList = null,
    onTombstone = null,
    onTombstoneCtx = null,
  } = opts || {};
  // Pure void-RETURN exit block under `discardReturn: true` (e.g. `forEach`
  // callbacks whose return value and exit splits are never inspected by the
  // caller): join all arriving states immediately into slot 0 via exact
  // `D.joinStates` / `D.joinPaths`, matching the caller's post-call join with
  // zero precision loss while avoiding N-way exit-variant heap diffing.
  if (exitJoin) {
    const existing = list.length > 0 ? list[0] : null;
    if (!existing) {
      list.push(newState);
      return { added: true, variantIdx: 0 };
    }
    const joined = D.joinStates(existing, newState, typeDB);
    const mergedPath = D.joinPaths(existing.path, newState.path);
    const nextFrom = existing._fromBlock === newState._fromBlock ? existing._fromBlock : null;
    const sameCore = joined.regs === existing.regs && joined.heap === existing.heap &&
      joined.throws === existing.throws && joined.mutationEpoch === existing.mutationEpoch &&
      joined.dynIdx === existing.dynIdx && joined.denseRel === existing.denseRel;
    const pcChanged = existing.path !== mergedPath &&
      !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
    const metaChanged = joined.assumptionIds !== existing.assumptionIds || joined.effects !== existing.effects;
    if (sameCore && !pcChanged && !metaChanged && existing._fromBlock === nextFrom) {
      return { added: false, variantIdx: 0 };
    }
    list[0] = D.deriveState(sameCore ? existing : joined, {
      regs: joined.regs,
      _fromBlock: nextFrom,
      path: mergedPath,
      assumptionIds: joined.assumptionIds,
      effects: joined.effects,
      _hasRefProps: !!(existing._hasRefProps || newState._hasRefProps),
    });
    if (pcChanged && list._pathBuckets) list._pathBuckets = null;
    return { added: !sameCore || pcChanged || metaChanged || existing._fromBlock !== nextFrom, variantIdx: 0 };
  }
  let _subDeadCtx = undefined;
  const getSubDeadCtx = () => {
    if (_subDeadCtx !== undefined) return _subDeadCtx;
    const widenWitness = (latchJoin || wideningJoin)
      ? (list._widenSubWitness || (list._widenSubWitness = { reg: null, cell: null, disjoint: false }))
      : null;
    if (entryHeap && keepDeadRegs !== true) {
      if (!list._reachCache || list._reachEntryHeap !== entryHeap ||
          list._reachLiveRegs !== liveRegs || list._reachKeepDeadRegs !== keepDeadRegs) {
        list._reachCache = new WeakMap();
        list._reachEntryHeap = entryHeap;
        list._reachLiveRegs = liveRegs;
        list._reachKeepDeadRegs = keepDeadRegs;
        list._mergeWitness = null;
      }
      _subDeadCtx = widenWitness
        ? { entryHeap, keepDeadRegs, liveRegsHashed, reachCache: list._reachCache, heapReachCache, subWitness: widenWitness }
        : { entryHeap, keepDeadRegs, liveRegsHashed, reachCache: list._reachCache, heapReachCache };
    } else if (widenWitness || liveRegsHashed) {
      _subDeadCtx = { entryHeap: null, keepDeadRegs, liveRegsHashed, reachCache: null, heapReachCache: null, subWitness: widenWitness };
    } else {
      _subDeadCtx = null;
    }
    return _subDeadCtx;
  };
  // Pure back-edge latch join (`continue`-merge block whose outgoing paths
  // all feed directly into a non-exact widening loop back-edge): collapse all
  // intra-iteration `continue` arrivals via widening into one variant before
  // hitting the loop header's widening edge, avoiding N separate back-edge
  // re-walks and preventing N-way `joinPaths` disjunction blowups.
  if (latchJoin) {
    const newOuterLen = outerShrinkCand ? readShrinkMeasure(newState, outerShrinkCand) : null;
    const newPrevMask = D.prevElemSpecialMask(newState.denseRel);
    const widenOpts = (liveRegs || typeDB || thresholdsByReg)
      ? { liveRegs: liveRegs || null, liveRegsHashed, typeDB: typeDB || null, thresholdsByReg }
      : undefined;
    const tailKeys = latchTailKey != null ? (list._latchTailKeys || null) : null;
    const latchDeadCtx = getSubDeadCtx();
    const latchWitness = latchDeadCtx && latchDeadCtx.subWitness;
    for (let i = 0; i < list.length; i++) {
      const existing = list[i];
      if (!existing) continue;
      if (latchTailKey != null) {
        if (!tailKeys || tailKeys[i] !== latchTailKey) continue;
        if (!!(existing.path && existing.path.incompatible) !== !!(newState.path && newState.path.incompatible)) {
          continue;
        }
      }
      if (!outerExactBucketMatches(existing, newState, outerShrinkCand, newOuterLen, noMergeRegs, ownLoopPhiRegs, liveRegs)) continue;
      if (D.prevElemSpecialMask(existing.denseRel) !== newPrevMask) continue;
      if (D.liveStateSubsumes(existing, newState, liveRegs, typeDB, false, true, true, latchDeadCtx)) {
        const mergedPath = D.widenPaths(existing.path, newState.path);
        const pcChanged = existing.path !== mergedPath &&
          !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
        const mergedIds = mergeStateIds(existing.assumptionIds, newState.assumptionIds);
        const mergedEffects = mergeStateEffects(existing.effects, newState.effects);
        if (!pcChanged && mergedIds === existing.assumptionIds && mergedEffects === existing.effects) {
          return { added: false, variantIdx: i };
        }
        list[i] = D.deriveState(existing, {
          _fromBlock: existing._fromBlock,
          path: mergedPath,
          assumptionIds: mergedIds,
          effects: mergedEffects,
        });
        if (pcChanged && list._pathBuckets) list._pathBuckets = null;
        return { added: pcChanged, variantIdx: i };
      }
      if (!(latchWitness && latchWitness.disjoint) &&
          D.liveStateSubsumes(newState, existing, liveRegs, typeDB, false, true, true, latchDeadCtx)) {
        const mergedPath = D.widenPaths(existing.path, newState.path);
        const mergedIds = mergeStateIds(existing.assumptionIds, newState.assumptionIds);
        const mergedEffects = mergeStateEffects(existing.effects, newState.effects);
        list[i] = D.deriveState(newState, {
          _fromBlock: existing._fromBlock,
          path: mergedPath,
          assumptionIds: mergedIds,
          effects: mergedEffects,
        });
        if (list._pathBuckets) list._pathBuckets = null;
        return { added: true, variantIdx: i };
      }
      const joined = D.widenStates(existing, newState, widenOpts);
      const sameCore = joined.regs === existing.regs && joined.heap === existing.heap &&
        joined.throws === existing.throws && joined.mutationEpoch === existing.mutationEpoch &&
        joined.dynIdx === existing.dynIdx && joined.denseRel === existing.denseRel;
      if (sameCore || D.liveStateSubsumes(existing, joined, liveRegs, typeDB, true, true, true, latchDeadCtx)) {
        const mergedPath = joined.path;
        const pcChanged = existing.path !== mergedPath &&
          !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
        if (sameCore && !pcChanged && joined.assumptionIds === existing.assumptionIds &&
            joined.effects === existing.effects) {
          return { added: false, variantIdx: i };
        }
        list[i] = D.deriveState(sameCore ? existing : joined, {
          _fromBlock: existing._fromBlock,
          path: mergedPath,
          assumptionIds: joined.assumptionIds,
          effects: joined.effects,
        });
        if (pcChanged && list._pathBuckets) list._pathBuckets = null;
        return { added: pcChanged, variantIdx: i };
      }
      list[i] = D.deriveState(joined, { _fromBlock: existing._fromBlock });
      if (list._pathBuckets) list._pathBuckets = null;
      return { added: true, variantIdx: i };
    }
    list.push(newState);
    if (latchTailKey != null) {
      if (!list._latchTailKeys) list._latchTailKeys = new Array(list.length);
      list._latchTailKeys[list.length - 1] = latchTailKey;
    }
    return { added: true, variantIdx: list.length - 1 };
  }
  // Exact structurally-finite `for (k in obj)` back-edge join: collapse
  // multiple intra-iteration branch variants that arrive at the header
  // with the SAME concrete key index `idx = k` into ONE joined variant
  // (preserving `idx = Concrete(k)` so each object key runs once in O(N)
  // rather than branching 2^N across N keys).
  if (exactForInIdxReg) {
    const newIdxV = D.getReg(newState, exactForInIdxReg);
    const newIdxNum = (newIdxV && newIdxV.kind === D.V.CONCRETE && typeof newIdxV.value === 'number')
      ? newIdxV.value : null;
    if (newIdxNum !== null) {
      if (list._exactIdxReg !== exactForInIdxReg || list._exactIdxLen !== list.length) {
        const buckets = new Map();
        for (let i = 0; i < list.length; i++) {
          const ex = list[i];
          if (!ex) continue;
          const exIdxV = D.getReg(ex, exactForInIdxReg);
          if (exIdxV && exIdxV.kind === D.V.CONCRETE && typeof exIdxV.value === 'number') {
            let b = buckets.get(exIdxV.value);
            if (!b) { b = []; buckets.set(exIdxV.value, b); }
            b.push(i);
          }
        }
        list._exactIdxReg = exactForInIdxReg;
        list._exactIdxBuckets = buckets;
        list._exactIdxLen = list.length;
      }
      const newOuterLen = outerShrinkCand ? readShrinkMeasure(newState, outerShrinkCand) : null;
      const bucket = list._exactIdxBuckets.get(newIdxNum);
      if (bucket) {
        for (let bi = 0; bi < bucket.length; bi++) {
          const i = bucket[bi];
          const existing = list[i];
          if (!existing || (!exactLatchJoin && existing._fromBlock !== newState._fromBlock)) continue;
          // Preserve enclosing outer exact-loop indices (`noMergeRegs`) and
          // enclosing concrete string-shrink measures in nested loops so
          // inner iteration `j` from outer step A never collapses with inner
          // `j` from outer step B and widens the outer loop.
          let outerIdxMatches = true;
          if (outerShrinkCand && newOuterLen !== null) {
            if (readShrinkMeasure(existing, outerShrinkCand) !== newOuterLen) outerIdxMatches = false;
          }
          if (outerIdxMatches && noMergeRegs) {
            for (const nmr of noMergeRegs) {
              if (nmr === exactForInIdxReg) continue;
              const va = D.getReg(existing, nmr);
              const vb = D.getReg(newState, nmr);
              if (va !== vb && !D.equals(va, vb)) { outerIdxMatches = false; break; }
            }
          }
          if (!outerIdxMatches) continue;
          let joined = D.joinStates(existing, newState, typeDB, liveRegs);
          let deadPropagate = false;
          if (keepDeadRegs) {
            const deadMerge = D.mergeDeadRegs(joined, newState, liveRegs, keepDeadRegs);
            if (deadMerge.changed) {
              joined = D.deriveState(joined, { regs: deadMerge.regs });
              deadPropagate = (keepDeadRegs instanceof Set);
            }
          }
          const sameCore = !deadPropagate &&
            joined.regs === existing.regs && joined.heap === existing.heap &&
            joined.throws === existing.throws && joined.mutationEpoch === existing.mutationEpoch &&
            joined.dynIdx === existing.dynIdx && joined.denseRel === existing.denseRel &&
            joined.path === existing.path;
          if (sameCore && joined.assumptionIds === existing.assumptionIds &&
              joined.effects === existing.effects) {
            return { added: false, variantIdx: i };
          }
          if (!deadPropagate && (sameCore || D.liveStateSubsumes(existing, joined, liveRegs, typeDB))) {
            if (joined.assumptionIds !== existing.assumptionIds || joined.effects !== existing.effects ||
                joined.regs !== existing.regs) {
              list[i] = D.deriveState(sameCore ? existing : joined, {
                _fromBlock: existing._fromBlock,
                regs: joined.regs,
                assumptionIds: joined.assumptionIds,
                effects: joined.effects,
              });
            }
            return { added: false, variantIdx: i };
          }
          list[i] = D.deriveState(joined, { _fromBlock: existing._fromBlock });
          if (list._pathBuckets) list._pathBuckets = null;
          return { added: true, variantIdx: i };
        }
      }
      const newIdx = list.length;
      list.push(newState);
      let b = list._exactIdxBuckets.get(newIdxNum);
      if (!b) { b = []; list._exactIdxBuckets.set(newIdxNum, b); }
      b.push(newIdx);
      list._exactIdxLen = list.length;
      return { added: true, variantIdx: newIdx };
    }
  }
  // Exact unconditional pure-latch join for well-founded concrete string-shrink
  // loops: collapse intra-iteration body branches arriving at the latch with
  // the SAME concrete shrink measure `len` via exact `D.joinStates` (no widen).
  if (exactLatchShrinkSpec) {
    const { cand, len } = exactLatchShrinkSpec;
    if (!list._exactLatchShrinkBuckets || list._exactLatchShrinkCand !== cand || list._exactLatchShrinkLen !== list.length) {
      const sb = new Map();
      for (let i = 0; i < list.length; i++) {
        const ex = list[i];
        if (!ex) continue;
        const m = readShrinkMeasure(ex, cand);
        if (m === null) continue;
        let arr = sb.get(m);
        if (!arr) { arr = []; sb.set(m, arr); }
        arr.push(i);
      }
      list._exactLatchShrinkBuckets = sb;
      list._exactLatchShrinkCand = cand;
      list._exactLatchShrinkLen = list.length;
    }
    const newOuterLen = outerShrinkCand ? readShrinkMeasure(newState, outerShrinkCand) : null;
    const sbArr = list._exactLatchShrinkBuckets.get(len);
    if (sbArr) {
      for (let bi = 0; bi < sbArr.length; bi++) {
        const i = sbArr[bi];
        const existing = list[i];
        if (!existing) continue;
        if (readShrinkMeasure(existing, cand) !== len) continue;
        let outerIdxMatches = true;
        if (outerShrinkCand && newOuterLen !== null) {
          if (readShrinkMeasure(existing, outerShrinkCand) !== newOuterLen) outerIdxMatches = false;
        }
        if (outerIdxMatches && noMergeRegs) {
          for (const nmr of noMergeRegs) {
            const va = D.getReg(existing, nmr);
            const vb = D.getReg(newState, nmr);
            if (va !== vb && !D.equals(va, vb)) { outerIdxMatches = false; break; }
          }
        }
        if (!outerIdxMatches) continue;
        let joined = D.joinStates(existing, newState, typeDB, liveRegs);
        let deadPropagate = false;
        if (keepDeadRegs) {
          const deadMerge = D.mergeDeadRegs(joined, newState, liveRegs, keepDeadRegs);
          if (deadMerge.changed) {
            joined = D.deriveState(joined, { regs: deadMerge.regs });
            deadPropagate = (keepDeadRegs instanceof Set);
          }
        }
        const sameCore = !deadPropagate &&
          joined.regs === existing.regs && joined.heap === existing.heap &&
          joined.throws === existing.throws && joined.mutationEpoch === existing.mutationEpoch &&
          joined.dynIdx === existing.dynIdx && joined.denseRel === existing.denseRel &&
          joined.path === existing.path;
        if (sameCore && joined.assumptionIds === existing.assumptionIds &&
            joined.effects === existing.effects) {
          return { added: false, variantIdx: i };
        }
        if (!deadPropagate && (sameCore || D.liveStateSubsumes(existing, joined, liveRegs, typeDB))) {
          if (joined.assumptionIds !== existing.assumptionIds || joined.effects !== existing.effects ||
              joined.regs !== existing.regs) {
            list[i] = D.deriveState(sameCore ? existing : joined, {
              _fromBlock: existing._fromBlock,
              regs: joined.regs,
              assumptionIds: joined.assumptionIds,
              effects: joined.effects,
            });
          }
          return { added: false, variantIdx: i };
        }
        list[i] = D.deriveState(joined, { _fromBlock: existing._fromBlock });
        if (list._pathBuckets) list._pathBuckets = null;
        return { added: true, variantIdx: i };
      }
    }
    const newIdx = list.length;
    list.push(newState);
    let arr = list._exactLatchShrinkBuckets.get(len);
    if (!arr) { arr = []; list._exactLatchShrinkBuckets.set(len, arr); }
    arr.push(newIdx);
    list._exactLatchShrinkLen = list.length;
    return { added: true, variantIdx: newIdx };
  }
  // Well-founded concrete string-shrink loop bucketing: at most `initLen`
  // buckets `0 <= len < initLen` (structurally bounded by the materialized
  // pre-header concrete string). Re-arrivals at the same bucket `len` widen
  // in place via `D.widenStates`, guaranteeing finite termination even for
  // oscillating loops while preserving exact precision on scanners/parsers.
  if (exactShrinkSpec) {
    const { cand, len } = exactShrinkSpec;
    const widenOpts = (liveRegs || typeDB) ? { liveRegs: liveRegs || null, typeDB: typeDB || null } : undefined;
    if (!list._exactShrinkBuckets || list._exactShrinkCand !== cand || list._exactShrinkLen !== list.length) {
      const sb = new Map();
      for (let i = 0; i < list.length; i++) {
        const ex = list[i];
        if (!ex) continue;
        const m = readShrinkMeasure(ex, cand);
        if (m === null) continue;
        const k = String(ex._fromBlock) + '\0' + m;
        let arr = sb.get(k);
        if (!arr) { arr = []; sb.set(k, arr); }
        arr.push(i);
      }
      list._exactShrinkBuckets = sb;
      list._exactShrinkCand = cand;
      list._exactShrinkLen = list.length;
    }
    const sk = String(newState._fromBlock) + '\0' + len;
    const sbArr = list._exactShrinkBuckets.get(sk);
    if (sbArr) {
      for (let bi = 0; bi < sbArr.length; bi++) {
        const i = sbArr[bi];
        const existing = list[i];
        if (!existing || existing._fromBlock !== newState._fromBlock) continue;
        if (readShrinkMeasure(existing, cand) !== len) continue;
        let outerIdxMatches = true;
        if (noMergeRegs) {
          for (const nmr of noMergeRegs) {
            const va = D.getReg(existing, nmr);
            const vb = D.getReg(newState, nmr);
            if (va !== vb && !D.equals(va, vb)) { outerIdxMatches = false; break; }
          }
        }
        if (!outerIdxMatches) continue;
        const joined = D.widenStates(existing, newState, widenOpts);
        const sameCore = joined.regs === existing.regs && joined.heap === existing.heap &&
          joined.throws === existing.throws && joined.mutationEpoch === existing.mutationEpoch &&
          joined.dynIdx === existing.dynIdx && joined.denseRel === existing.denseRel;
        if (sameCore || D.liveStateSubsumes(existing, joined, liveRegs, typeDB, true)) {
          const mergedPath = D.widenPaths(existing.path, newState.path);
          const pcChanged = existing.path !== mergedPath &&
            !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
          if (sameCore && !pcChanged && joined.assumptionIds === existing.assumptionIds &&
              joined.effects === existing.effects) {
            return { added: false, variantIdx: i };
          }
          list[i] = D.deriveState(sameCore ? existing : joined, {
            _fromBlock: existing._fromBlock,
            path: mergedPath,
            assumptionIds: joined.assumptionIds,
            effects: joined.effects,
          });
          if (pcChanged && list._pathBuckets) list._pathBuckets = null;
          return { added: pcChanged, variantIdx: i };
        }
        list[i] = D.deriveState(joined, { _fromBlock: existing._fromBlock });
        if (list._pathBuckets) list._pathBuckets = null;
        return { added: true, variantIdx: i };
      }
    }
    const newIdx = list.length;
    list.push(newState);
    let arr = list._exactShrinkBuckets.get(sk);
    if (!arr) { arr = []; list._exactShrinkBuckets.set(sk, arr); }
    arr.push(newIdx);
    list._exactShrinkLen = list.length;
    return { added: true, variantIdx: newIdx };
  }
  // Bounded deterministic concrete loop stepping (at most
  // BOUNDS.MAX_EXACT_LOOP_ITERATIONS distinct concrete steps on a
  // zero-branch-split loop). Re-arrivals identical to any prior step
  // (periodic concrete loops) reach fixpoint immediately without widening.
  if (exactConcreteStep) {
    let ecDeadCtx = list._exactSubDeadCtx;
    if (!ecDeadCtx) {
      ecDeadCtx = { entryHeap: null, keepDeadRegs: null, liveRegsHashed, reachCache: null, heapReachCache: null, subWitness: { reg: null, cell: null, disjoint: false } };
      list._exactSubDeadCtx = ecDeadCtx;
    } else {
      ecDeadCtx.liveRegsHashed = liveRegsHashed;
    }
    for (let i = 0; i < list.length; i++) {
      const existing = list[i];
      if (!existing) continue;
      if (D.liveStateSubsumes(existing, newState, liveRegs, typeDB, true, false, false, ecDeadCtx)) {
        return { added: false, variantIdx: i };
      }
    }
    list.push(newState);
    return { added: true, variantIdx: list.length - 1 };
  }
  // Loop-body arrival inside a bounded deterministic concrete loop step:
  // partition by `bodyConcreteStep` in O(1) so each exact concrete iteration
  // stays isolated from earlier completed iterations without hitting
  // MAX_BLOCK_VARIANTS (bounded by MAX_EXACT_LOOP_ITERATIONS at the header).
  if (bodyConcreteStep && !wideningJoin && !exactForInIdxReg) {
    if (!list._concreteStepBuckets) list._concreteStepBuckets = new Map();
    let b = list._concreteStepBuckets.get(bodyConcreteStep);
    if (b) {
      let bcDeadCtx = list._exactSubDeadCtx;
      if (!bcDeadCtx) {
        bcDeadCtx = { entryHeap: null, keepDeadRegs: null, liveRegsHashed, reachCache: null, heapReachCache: null, subWitness: { reg: null, cell: null, disjoint: false } };
        list._exactSubDeadCtx = bcDeadCtx;
      } else {
        bcDeadCtx.liveRegsHashed = liveRegsHashed;
      }
      for (let bi = 0; bi < b.length; bi++) {
        const i = b[bi];
        const existing = list[i];
        if (!existing) continue;
        if (D.liveStateSubsumes(existing, newState, liveRegs, typeDB, true, false, false, bcDeadCtx)) {
          return { added: false, variantIdx: i };
        }
      }
    } else {
      b = [];
      list._concreteStepBuckets.set(bodyConcreteStep, b);
    }
    const newIdx = list.length;
    list.push(newState);
    b.push(newIdx);
    return { added: true, variantIdx: newIdx };
  }
  // Back-edge widening: fold into any variant with the same
  // _fromBlock (and matching enclosing outer exact-loop bucket, when nested
  // inside an exact finite outer loop). Use the domain's widen operator
  // (D.widenStates), NOT join, so per-register values that grew along a
  // numeric axis extrapolate to ±Infinity in one step. That gives the
  // lattice finite height without any iteration cap / value-set cap /
  // cartesian-product cap. See D14.
  if (wideningJoin) {
    const newOuterLen = outerShrinkCand ? readShrinkMeasure(newState, outerShrinkCand) : null;
    const newPrevMask = D.prevElemSpecialMask(newState.denseRel);
    const widenOpts = (liveRegs || typeDB || thresholdsByReg)
      ? { liveRegs: liveRegs || null, typeDB: typeDB || null, thresholdsByReg }
      : undefined;
    if (!list._widenFromBuckets) {
      list._widenFromBuckets = new Map();
      list._widenIndexedLen = 0;
    }
    while (list._widenIndexedLen < list.length) {
      const idx = list._widenIndexedLen++;
      const ex = list[idx];
      if (!ex) continue;
      let wb = list._widenFromBuckets.get(ex._fromBlock);
      if (!wb) { wb = []; list._widenFromBuckets.set(ex._fromBlock, wb); }
      wb.push(idx);
    }
    const wbArr = list._widenFromBuckets.get(newState._fromBlock);
    if (wbArr) {
      for (let bi = 0; bi < wbArr.length; bi++) {
        const i = wbArr[bi];
        const existing = list[i];
        if (!existing || existing._fromBlock !== newState._fromBlock) continue;
        if (!outerExactBucketMatches(existing, newState, outerShrinkCand, newOuterLen, noMergeRegs, ownLoopPhiRegs, liveRegs)) continue;
        if (D.prevElemSpecialMask(existing.denseRel) !== newPrevMask) continue;
        if (D.liveStateSubsumes(existing, newState, liveRegs, typeDB, false, true, true, getSubDeadCtx())) {
          const mergedPath = D.widenPaths(existing.path, newState.path);
          const pcChanged = existing.path !== mergedPath &&
            !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
          const mergedIds = mergeStateIds(existing.assumptionIds, newState.assumptionIds);
          const mergedEffects = mergeStateEffects(existing.effects, newState.effects);
          if (!pcChanged && mergedIds === existing.assumptionIds && mergedEffects === existing.effects) {
            return { added: false, variantIdx: i };
          }
          list[i] = D.deriveState(existing, {
            _fromBlock: existing._fromBlock,
            path: mergedPath,
            assumptionIds: mergedIds,
            effects: mergedEffects,
          });
          if (pcChanged && list._pathBuckets) list._pathBuckets = null;
          return { added: pcChanged, variantIdx: i };
        }
        const joined = D.widenStates(existing, newState, widenOpts);
        const sameCore = joined.regs === existing.regs && joined.heap === existing.heap &&
          joined.throws === existing.throws && joined.mutationEpoch === existing.mutationEpoch &&
          joined.dynIdx === existing.dynIdx && joined.denseRel === existing.denseRel;
        if (sameCore || D.liveStateSubsumes(existing, joined, liveRegs, typeDB, true, true, true, getSubDeadCtx())) {
          // Widening is a no-op on every semantic facet of (liveRegs, heap):
          // retain merged assumptionIds and widened path in place, and only
          // re-enqueue if the path condition itself actually weakened.
          const mergedPath = joined.path;
          const pcChanged = existing.path !== mergedPath &&
            !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
          if (sameCore && !pcChanged && joined.assumptionIds === existing.assumptionIds &&
              joined.effects === existing.effects) {
            return { added: false, variantIdx: i };
          }
          list[i] = D.deriveState(sameCore ? existing : joined, {
            _fromBlock: existing._fromBlock,
            path: mergedPath,
            assumptionIds: joined.assumptionIds,
            effects: joined.effects,
          });
          if (pcChanged && list._pathBuckets) list._pathBuckets = null;
          return { added: pcChanged, variantIdx: i };
        }
        // Widening grew the variant — replace in place and
        // re-process. Preserve _fromBlock tag. Also tombstone any
        // pre-widening peer variants (both back-edge and pre-header forward
        // entries in the same outer exact-loop bucket) that are now strictly
        // subsumed by the widened state, folding their assumptions, tracked
        // dead regs, and outer widenGen so nothing is lost.
        let nextW = D.deriveState(joined, { _fromBlock: existing._fromBlock });
        let tombstoned = false;
        let foldedIds = nextW.assumptionIds;
        let foldedRegs = nextW.regs;
        let foldedDeadChanged = false;
        let foldedHasRefProps = !!nextW._hasRefProps;
        const subDeadCtx = getSubDeadCtx();
        for (let j = 0; j < list.length; j++) {
          if (j === i) continue;
          const peer = list[j];
          if (!peer) continue;
          if (!outerExactBucketMatches(peer, nextW, outerShrinkCand, newOuterLen, noMergeRegs, ownLoopPhiRegs, liveRegs)) continue;
          if (!pathImplies(peer.path, nextW.path)) continue;
          if (D.liveStateSubsumes(nextW, peer, liveRegs, typeDB, true, true, true, subDeadCtx)) {
            if (peer.assumptionIds && peer.assumptionIds.length > 0) {
              foldedIds = mergeStateIds(foldedIds, peer.assumptionIds);
            }
            if (keepDeadRegs) {
              const dm = D.mergeDeadRegs({ regs: foldedRegs }, peer, liveRegs, keepDeadRegs);
              if (dm.changed) { foldedRegs = dm.regs; foldedDeadChanged = true; }
            }
            if (peer._hasRefProps) foldedHasRefProps = true;
            if (variantGenList && i < variantGenList.length) {
              variantGenList[i] = mergeWidenGen(variantGenList[i], j < variantGenList.length ? variantGenList[j] : null);
            }
            tombstoneVariantSlot(list, j, variantGenList, onTombstone, onTombstoneCtx);
            tombstoned = true;
          }
        }
        if (foldedIds !== nextW.assumptionIds || foldedDeadChanged || foldedHasRefProps !== !!nextW._hasRefProps) {
          nextW = D.deriveState(nextW, {
            regs: foldedRegs,
            assumptionIds: foldedIds,
            _fromBlock: existing._fromBlock,
            _hasRefProps: foldedHasRefProps,
          });
        }
        list[i] = nextW;
        if (list._pathBuckets) list._pathBuckets = null;
        if (tombstoned && list._nmSig !== undefined) list._nmSig = undefined;
        return { added: true, variantIdx: i };
      }
    }
    // First back-edge arrival at this header: append as-is.
    const newIdx = list.length;
    list.push(newState);
    let wb = list._widenFromBuckets.get(newState._fromBlock);
    if (!wb) { wb = []; list._widenFromBuckets.set(newState._fromBlock, wb); }
    wb.push(newIdx);
    list._widenIndexedLen = list.length;
    return { added: true, variantIdx: newIdx };
  }
  // Forward / normal arrival: PHIs at `blockId` were ALREADY baked at
  // edge-enqueue time (`bakePhis`).
  //   1. Exact lattice subsumption: if an existing variant already subsumes
  //      `newState` (`newState ⊑ existing` on liveRegs + heap, same path),
  //      fold dead regs/assumptions and stop. Conversely, if `newState`
  //      subsumes one or more stale existing variants (e.g. a widened loop-
  //      exit state subsuming earlier 0-iter / 1-iter exit variants), replace
  //      the first subsumed slot in place and tombstone any additional ones.
  //   2. 0-diff / 1-diff exact merge (`tryMergeVariantStates`): collapses
  //      identical live states (even across paths) and independent 1-diff
  //      joins (`x = obj.p || fallback`) with zero correlation loss.
  //
  // Exact concrete `noMergeRegs` bucketing: inside exact finite loops
  // (`for-in` / `exactArrLoop`), every block in the loop body keeps each
  // iteration `i = 0..N-1` separate via `noMergeRegs`. Two variants whose
  // concrete untainted values on `noMergeRegs` differ can never subsume each
  // other or merge, so indexing exact concrete tuples in `list._nmBuckets`
  // (alongside `list._nmWild` for non-concrete entries) preserves 100% exact
  // semantics while avoiding O(N^2) pairwise scans.
  if (inWidenGen && list.length > 0) {
    let anySuperseded = false;
    if (variantGenList) {
      for (let si = 0; si < list.length; si++) {
        if (!list[si]) continue;
        const exG = si < variantGenList.length ? variantGenList[si] : null;
        if (exG && isGenStrictlySuperseded(exG, inWidenGen)) {
          tombstoneVariantSlot(list, si, variantGenList, onTombstone, onTombstoneCtx);
          anySuperseded = true;
        }
      }
    }
    if (list._concreteStepBuckets && list._concreteStepBuckets.size > 0) {
      let widenedHdrs = null;
      for (const hk in inWidenGen) {
        const colon = hk.indexOf(':');
        const hBid = colon >= 0 ? hk.slice(0, colon) : hk;
        if (!widenedHdrs) widenedHdrs = new Set();
        widenedHdrs.add(hBid);
      }
      if (widenedHdrs) {
        const np = newState.path;
        for (const [stepKey, idxs] of list._concreteStepBuckets) {
          const sc = stepKey.indexOf(':');
          if (sc < 0) continue;
          if (stepKey.slice(sc + 1) === '0') continue;
          if (!widenedHdrs.has(stepKey.slice(0, sc))) continue;
          let w = 0;
          for (let bi = 0; bi < idxs.length; bi++) {
            const si = idxs[bi];
            const ex = list[si];
            if (!ex) continue;
            if (pathImplies(ex.path, np) &&
                D.liveStateSubsumes(newState, ex, liveRegs, typeDB, true, true, inLoopBlock)) {
              tombstoneVariantSlot(list, si, variantGenList, onTombstone, onTombstoneCtx);
              anySuperseded = true;
            } else {
              idxs[w++] = si;
            }
          }
          idxs.length = w;
          if (w === 0) list._concreteStepBuckets.delete(stepKey);
        }
      }
    }
    if (anySuperseded) {
      if (list._pathBuckets) list._pathBuckets = null;
      if (list._nmSig !== undefined) list._nmSig = undefined;
      if (list._widenFromBuckets) list._widenFromBuckets = null;
    }
  }
  let candIndices = null;
  let nmKey = null;
  let useNmIndex = false;
  if (noMergeRegs && noMergeRegs.size > 0) {
    let nmRegs;
    let sig;
    if (list._nmNoMergeRef === noMergeRegs && list._nmLiveRef === liveRegs && list._nmOuterShrinkRef === outerShrinkReg) {
      nmRegs = list._nmCachedRegs;
      sig = list._nmCachedSig;
    } else {
      nmRegs = [];
      for (const r of noMergeRegs) {
        if (!liveRegs || liveRegs.has(r) || r === outerShrinkReg) nmRegs.push(r);
      }
      if (nmRegs.length > 1) nmRegs.sort();
      sig = nmRegs.length > 0 ? nmRegs.join('\0') : '';
      list._nmNoMergeRef = noMergeRegs;
      list._nmLiveRef = liveRegs;
      list._nmOuterShrinkRef = outerShrinkReg;
      list._nmCachedRegs = nmRegs;
      list._nmCachedSig = sig;
    }
    if (nmRegs.length > 0) {
      if (list._nmSig !== sig) {
        const buckets = new Map();
        const wild = [];
        for (let i = 0; i < list.length; i++) {
          const ex = list[i];
          if (!ex) continue;
          const ek = computeNmTupleKey(ex, nmRegs);
          if (ek === null) {
            wild.push(i);
          } else {
            let b = buckets.get(ek);
            if (!b) { b = []; buckets.set(ek, b); }
            b.push(i);
          }
        }
        list._nmSig = sig;
        list._nmBuckets = buckets;
        list._nmWild = wild;
      }
      useNmIndex = true;
      nmKey = computeNmTupleKey(newState, nmRegs);
      if (nmKey !== null) {
        const b = list._nmBuckets.get(nmKey);
        const w = list._nmWild;
        if (!b || b.length === 0) {
          candIndices = w;
        } else if (w.length === 0) {
          candIndices = b;
        } else {
          candIndices = b.concat(w);
        }
      }
    }
  }
  const candLen = candIndices ? candIndices.length : list.length;
  // Both `liveStateSubsumes(existing, newState)` and `liveStateSubsumes(newState, existing)`
  // require identical path ASTs; bucket by structural path AST hash when scanning
  // larger unindexed lists so non-matching paths skip subsumption in O(1).
  const newPath = newState.path;
  let newPathAst = undefined;
  let newPathHash = undefined;
  let subCandIndices = candIndices;
  let usePathBuckets = !candIndices && list.length > BOUNDS.MAX_BLOCK_VARIANTS * 2;
  if (usePathBuckets) {
    if (!list._pathBuckets) {
      list._pathBuckets = new Map();
      list._pathIndexedLen = 0;
    }
    while (list._pathIndexedLen < list.length) {
      const idx = list._pathIndexedLen++;
      const ex = list[idx];
      if (!ex) continue;
      let pk = -1;
      if (ex.path) {
        const ea = SMT.astOf(ex.path);
        pk = ea ? SMT.astHash(ea) : -2;
      }
      let pb = list._pathBuckets.get(pk);
      if (!pb) { pb = []; list._pathBuckets.set(pk, pb); }
      pb.push(idx);
    }
    let npk = -1;
    if (newPath) {
      newPathAst = SMT.astOf(newPath);
      newPathHash = newPathAst ? SMT.astHash(newPathAst) : -2;
      npk = newPathHash;
    }
    if (npk === -1) {
      subCandIndices = null;
      usePathBuckets = false;
    } else {
      const exactB = list._pathBuckets.get(npk) || null;
      const nullB = list._pathBuckets.get(-1) || null;
      if (exactB && nullB) {
        subCandIndices = exactB.concat(nullB);
      } else {
        subCandIndices = exactB || nullB || null;
      }
    }
  }
  const subCandLen = subCandIndices
    ? subCandIndices.length
    : (usePathBuckets ? 0 : candLen);
  let subWitness = list._subWitness;
  if (!subWitness) {
    subWitness = { reg: null, cell: null, disjoint: false };
    list._subWitness = subWitness;
  }
  let fwdDeadCtx = null;
  if (subCandLen > 0) {
    fwdDeadCtx = list._fwdDeadCtx;
    if (!fwdDeadCtx) {
      fwdDeadCtx = { entryHeap: null, keepDeadRegs: null, liveRegsHashed: null, reachCache: null, heapReachCache: null, subWitness };
      list._fwdDeadCtx = fwdDeadCtx;
    }
    fwdDeadCtx.subWitness = subWitness;
    fwdDeadCtx.liveRegsHashed = liveRegsHashed;
    fwdDeadCtx.keepDeadRegs = keepDeadRegs;
    if (entryHeap && keepDeadRegs !== true) {
      if (!list._reachCache || list._reachEntryHeap !== entryHeap ||
          list._reachLiveRegs !== liveRegs || list._reachKeepDeadRegs !== keepDeadRegs) {
        list._reachCache = new WeakMap();
        list._reachEntryHeap = entryHeap;
        list._reachLiveRegs = liveRegs;
        list._reachKeepDeadRegs = keepDeadRegs;
        list._mergeWitness = null;
      }
      fwdDeadCtx.entryHeap = entryHeap;
      fwdDeadCtx.reachCache = list._reachCache;
      fwdDeadCtx.heapReachCache = heapReachCache;
    } else {
      fwdDeadCtx.entryHeap = null;
      fwdDeadCtx.reachCache = null;
      fwdDeadCtx.heapReachCache = null;
    }
  }
  let newSubsumesMask = 0;
  let newSubsumesFlags = subCandLen > 30 ? new Uint8Array(subCandLen) : null;
  for (let ci = 0; ci < subCandLen; ci++) {
    const i = subCandIndices ? subCandIndices[ci] : ci;
    const existing = list[i];
    if (!existing) continue;
    const exPath = existing.path;
    let sameP = (exPath === newPath);
    if (!sameP && exPath && newPath) {
      if (newPathAst === undefined) {
        newPathAst = SMT.astOf(newPath);
        newPathHash = newPathAst ? SMT.astHash(newPathAst) : -2;
      }
      const exAst = newPathAst ? SMT.astOf(exPath) : null;
      sameP = !!(exAst && SMT.astHash(exAst) === newPathHash && SMT.astEquals(exAst, newPathAst));
    }
    const exCoversNewPath = sameP || (!exPath && !(newPath && newPath.incompatible)) || (!usePathBuckets && pathImplies(newPath, exPath));
    const newCoversExPath = sameP || (!newPath && !(exPath && exPath.incompatible)) || (!usePathBuckets && pathImplies(exPath, newPath));
    if (newCoversExPath) {
      if (newSubsumesFlags) newSubsumesFlags[ci] = sameP ? 1 : 2;
      else newSubsumesMask |= (1 << ci);
    }
    if (!exCoversNewPath) continue;
    if (D.liveStateSubsumes(existing, newState, liveRegs, typeDB, true, true, inLoopBlock, fwdDeadCtx)) {
      const mergedIds = mergeStateIds(existing.assumptionIds, newState.assumptionIds);
      const idsChanged = mergedIds !== existing.assumptionIds;
      const deadMerge = keepDeadRegs
        ? D.mergeDeadRegs(existing, newState, liveRegs, keepDeadRegs, deadOnlyKeepHashed)
        : { regs: existing.regs, changed: false };
      const nextFrom = existing._fromBlock === newState._fromBlock ? existing._fromBlock : null;
      const fromCleared = existing._fromBlock != null && nextFrom === null;
      if (idsChanged || deadMerge.changed || fromCleared) {
        list[i] = D.deriveState(existing, {
          regs: deadMerge.regs,
          assumptionIds: mergedIds,
          _fromBlock: nextFrom,
          _hasRefProps: !!(existing._hasRefProps || newState._hasRefProps),
        });
      }
      if (variantGenList) {
        variantGenList[i] = mergeWidenGen(i < variantGenList.length ? variantGenList[i] : null, inWidenGen);
      }
      const deadPropagate = (keepDeadRegs instanceof Set) && deadMerge.changed;
      // Re-enqueue when a register in an explicit `keepDeadRegs` Set
      // (`fn.params`, `_finalSlotRegs`, `_branchPhiRefRegs`, `_finalScope`)
      // grew so downstream `OP.RETURN` / `BRANCH` refinement blocks do not
      // retain a stale pre-merge value; ignore untracked dead temps and
      // audit assumptionId-only changes.
      return { added: fromCleared || deadPropagate, variantIdx: i };
    }
    if (subWitness.disjoint && newCoversExPath) {
      if (newSubsumesFlags) newSubsumesFlags[ci] = 0;
      else newSubsumesMask &= ~(1 << ci);
    }
  }
  let subsumedIdx = -1;
  let subsumedRegs = newState.regs;
  let subsumedIds = newState.assumptionIds;
  let subsumedFrom = newState._fromBlock;
  let subsumedHasRefProps = !!newState._hasRefProps;
  let subsumedGen = inWidenGen;
  let anySubsumedTombstoned = false;
  let anySubsumedPathChanged = false;
  if (newSubsumesFlags || newSubsumesMask !== 0) {
    for (let ci = 0; ci < subCandLen; ci++) {
      if (newSubsumesFlags ? !newSubsumesFlags[ci] : ((newSubsumesMask & (1 << ci)) === 0)) continue;
      const i = subCandIndices ? subCandIndices[ci] : ci;
      const existing = list[i];
      if (!existing) continue;
      if (D.liveStateSubsumes(newState, existing, liveRegs, typeDB, true, true, inLoopBlock, fwdDeadCtx)) {
        if (existing.path !== newPath) anySubsumedPathChanged = true;
        if (subsumedFrom !== existing._fromBlock) subsumedFrom = null;
        if (existing._hasRefProps) subsumedHasRefProps = true;
        if (variantGenList) {
          subsumedGen = mergeWidenGen(subsumedGen, i < variantGenList.length ? variantGenList[i] : null);
        }
        if (keepDeadRegs) {
          const deadMerge = D.mergeDeadRegs(
            { regs: subsumedRegs }, existing, liveRegs, keepDeadRegs, deadOnlyKeepHashed
          );
          subsumedRegs = deadMerge.regs;
        }
        subsumedIds = mergeStateIds(subsumedIds, existing.assumptionIds);
        if (subsumedIdx < 0) {
          subsumedIdx = i;
        } else {
          tombstoneVariantSlot(list, i, variantGenList, onTombstone, onTombstoneCtx);
          anySubsumedTombstoned = true;
        }
      }
    }
  }
  if (subsumedIdx >= 0) {
    if (anySubsumedPathChanged && list._pathBuckets) list._pathBuckets = null;
    list[subsumedIdx] = D.deriveState(newState, {
      regs: subsumedRegs,
      assumptionIds: subsumedIds,
      _fromBlock: subsumedFrom,
      _hasRefProps: subsumedHasRefProps,
    });
    if (variantGenList) variantGenList[subsumedIdx] = subsumedGen;
    if (anySubsumedTombstoned) pruneNmTombstones(list, useNmIndex, nmKey);
    if (useNmIndex && nmKey === null && list._nmWild.indexOf(subsumedIdx) < 0) {
      list._nmWild.push(subsumedIdx);
    }
    return { added: true, variantIdx: subsumedIdx };
  }
  if (candLen > 0) {
    if (!list._reachCache || list._reachEntryHeap !== entryHeap ||
        list._reachLiveRegs !== liveRegs || list._reachKeepDeadRegs !== keepDeadRegs) {
      list._reachCache = new WeakMap();
      list._reachEntryHeap = entryHeap;
      list._reachLiveRegs = liveRegs;
      list._reachKeepDeadRegs = keepDeadRegs;
      list._mergeWitness = null;
    }
    if (!list._mergeWitness) {
      list._mergeWitness = { cell: null, unmergeable: null };
    }
    let mergeOpts = list._mergeOpts;
    if (!mergeOpts) {
      mergeOpts = {
        liveRegs: null, liveRegsHashed: null, keepDeadRegs: null, deadOnlyKeepHashed: null,
        noMergeRegs: null, ctrlRegs: null, ctrlProps: null, singleUseReadRegs: null, branchOnlyRegs: null,
        entryHeap: null, ctrlLengthRegs: null, ctrlPropScope: null, diagOut: null, typeDB: null,
        inLoopBlock: false, reachCache: null, heapReachCache: null, mergeWitness: null,
      };
      list._mergeOpts = mergeOpts;
    }
    mergeOpts.liveRegs = liveRegs;
    mergeOpts.liveRegsHashed = liveRegsHashed;
    mergeOpts.keepDeadRegs = keepDeadRegs;
    mergeOpts.deadOnlyKeepHashed = deadOnlyKeepHashed;
    mergeOpts.noMergeRegs = noMergeRegs;
    mergeOpts.ctrlRegs = ctrlRegs;
    mergeOpts.ctrlProps = ctrlProps;
    mergeOpts.singleUseReadRegs = singleUseReadRegs;
    mergeOpts.branchOnlyRegs = branchOnlyRegs;
    mergeOpts.entryHeap = entryHeap;
    mergeOpts.ctrlLengthRegs = ctrlLengthRegs;
    mergeOpts.ctrlPropScope = ctrlPropScope;
    mergeOpts.diagOut = diagOut;
    mergeOpts.typeDB = typeDB;
    mergeOpts.inLoopBlock = inLoopBlock;
    mergeOpts.reachCache = list._reachCache;
    mergeOpts.heapReachCache = heapReachCache;
    mergeOpts.mergeWitness = list._mergeWitness;
    let cascadeMergeOpts = mergeOpts;
    if (diagOut) {
      cascadeMergeOpts = list._cascadeMergeOpts;
      if (!cascadeMergeOpts) {
        cascadeMergeOpts = Object.assign({}, mergeOpts, { diagOut: null });
        list._cascadeMergeOpts = cascadeMergeOpts;
      } else {
        Object.assign(cascadeMergeOpts, mergeOpts);
        cascadeMergeOpts.diagOut = null;
      }
    }
    for (let ci = 0; ci < candLen; ci++) {
      const i = candIndices ? candIndices[ci] : ci;
      const existing = list[i];
      if (!existing) continue;
      const merged = D.tryMergeVariantStates(existing, newState, mergeOpts);
      if (!merged) continue;
      if (diagOut) { diagOut.reason = null; diagOut.key = null; }
      const mergedPath = D.joinPaths(existing.path, newState.path);
      const pcChanged = existing.path !== mergedPath &&
        !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
      const mergedIds = mergeStateIds(existing.assumptionIds, newState.assumptionIds);
      const idsChanged = mergedIds !== existing.assumptionIds;
      const nextFrom = existing._fromBlock === newState._fromBlock ? existing._fromBlock : null;
      const fromCleared = existing._fromBlock != null && nextFrom === null;
      if (pcChanged || idsChanged || merged.changed || merged.deadChanged || fromCleared) {
        list[i] = D.deriveState(existing, {
          regs: merged.regs,
          heap: merged.heap,
          path: mergedPath,
          throws: merged.throws,
          mutationEpoch: merged.mutationEpoch,
          dynIdx: merged.dynIdx,
          denseRel: merged.denseRel,
          assumptionIds: mergedIds,
          _fromBlock: nextFrom,
          _hasRefProps: !!(existing._hasRefProps || newState._hasRefProps),
        });
      }
      if (variantGenList) {
        variantGenList[i] = mergeWidenGen(i < variantGenList.length ? variantGenList[i] : null, inWidenGen);
      }
      // When a complementary-path merge simplified `list[i].path` (e.g.
      // `(P ∧ C1 ∧ C2) ∨ (P ∧ C1 ∧ ¬C2) → P ∧ C1`), cascade against earlier
      // surviving variants (e.g. `P ∧ ¬C1`) so multi-way short-circuit diamonds
      // collapse to `P` regardless of branch arrival order.
      let activeIdx = i;
      const deadPropagate = (keepDeadRegs instanceof Set) && merged.deadChanged;
      let anyChanged = pcChanged || merged.changed || deadPropagate || fromCleared;
      let anyCascaded = false;
      if (pcChanged || (merged.changed && candLen <= BOUNDS.MAX_BLOCK_VARIANTS)) {
        if (pcChanged && list._pathBuckets) list._pathBuckets = null;
        let cascaded = true;
        while (cascaded) {
          cascaded = false;
          const cur = list[activeIdx];
          if (!cur) break;
          for (let cj = 0; cj < candLen; cj++) {
            const j = candIndices ? candIndices[cj] : cj;
            if (j === activeIdx) continue;
            const peer = list[j];
            if (!peer) continue;
            const cm = D.tryMergeVariantStates(peer, cur, cascadeMergeOpts);
            if (!cm) continue;
            const cPath = D.joinPaths(peer.path, cur.path);
            if (cPath !== peer.path && list._pathBuckets) list._pathBuckets = null;
            const cIds = mergeStateIds(peer.assumptionIds, cur.assumptionIds);
            const cFrom = peer._fromBlock === cur._fromBlock ? peer._fromBlock : null;
            list[j] = D.deriveState(peer, {
              regs: cm.regs,
              heap: cm.heap,
              path: cPath,
              throws: cm.throws,
              mutationEpoch: cm.mutationEpoch,
              dynIdx: cm.dynIdx,
              denseRel: cm.denseRel,
              assumptionIds: cIds,
              _fromBlock: cFrom,
              _hasRefProps: !!(peer._hasRefProps || cur._hasRefProps),
            });
            if (variantGenList) {
              variantGenList[j] = mergeWidenGen(
                j < variantGenList.length ? variantGenList[j] : null,
                activeIdx < variantGenList.length ? variantGenList[activeIdx] : null
              );
            }
            tombstoneVariantSlot(list, activeIdx, variantGenList, onTombstone, onTombstoneCtx);
            activeIdx = j;
            anyChanged = true;
            anyCascaded = true;
            cascaded = true;
            break;
          }
        }
      }
      if (anyCascaded) pruneNmTombstones(list, useNmIndex, nmKey);
      // Never re-enqueue a block solely because a DEAD register or audit
      // assumptionId list changed without changing any semantic value.
      return { added: anyChanged, variantIdx: activeIdx };
    }
  }
  // Cap non-exact path-partitioned variants per bucket at
  // `BOUNDS.MAX_BLOCK_VARIANTS` to prevent exponential 2^N blowups on
  // independent sequential branches (e.g. parser/tokenizer dispatchers).
  // When the current bucket is full, pick the closest live variant in the
  // same bucket and coalesce into it:
  //   - on acyclic merge blocks (`!inLoopBlock`), use `D.joinStates` / `D.joinPaths`
  //     to preserve tight numeric bounds and exact `OneOf` sets (no cycle can
  //     produce infinite ascending chains);
  //   - inside loops/cycles (`inLoopBlock`), use `D.widenStates` / `D.widenPaths`
  //     so cyclic convergence stays finite-height.
  const bucketScan = useNmIndex
    ? (nmKey !== null ? list._nmBuckets.get(nmKey) : list._nmWild)
    : null;
  const bucketLen = bucketScan ? bucketScan.length : (useNmIndex ? 0 : list.length);
  let bucketLiveCount = 0;
  for (let bi = 0; bi < bucketLen; bi++) {
    const idx = bucketScan ? bucketScan[bi] : bi;
    if (list[idx]) bucketLiveCount++;
  }
  let capTriggered = bucketLiveCount >= BOUNDS.MAX_BLOCK_VARIANTS;
  let capCrossBucket = false;
  if (!capTriggered && useNmIndex && (bucketLiveCount >= 2 || !inExactLoop)) {
    let totalLiveCount = 0;
    for (let li = 0; li < list.length; li++) {
      if (list[li]) totalLiveCount++;
    }
    if (totalLiveCount >= BOUNDS.MAX_BLOCK_VARIANTS) {
      capTriggered = true;
      if (bucketLiveCount === 0) capCrossBucket = true;
    }
  }
  if (capTriggered) {
    let capTargetIdx = -1;
    let capTargetScore = -Infinity;
    const scanArr = capCrossBucket ? null : bucketScan;
    const scanLen = scanArr ? scanArr.length : list.length;
    for (let bi = 0; bi < scanLen; bi++) {
      const idx = scanArr ? scanArr[bi] : bi;
      const ex = list[idx];
      if (!ex) continue;
      const score = (ex._fromBlock === newState._fromBlock ? 100 : 0) + 1 +
        D.scoreVariantSimilarity(ex, newState, liveRegs, liveRegsHashed);
      if (score >= capTargetScore) {
        capTargetScore = score;
        capTargetIdx = idx;
      }
    }
    if (capTargetIdx >= 0) {
      const existing = list[capTargetIdx];
      let coalesced;
      let mergedPath;
      if (inLoopBlock && !(allEnclosingExact && !capCrossBucket)) {
        const widenOpts = (liveRegs || typeDB || thresholdsByReg)
          ? { liveRegs: liveRegs || null, liveRegsHashed, typeDB: typeDB || null, thresholdsByReg }
          : undefined;
        coalesced = D.widenStates(existing, newState, widenOpts);
        mergedPath = D.widenPaths(existing.path, newState.path);
      } else {
        coalesced = D.joinStates(existing, newState, typeDB, liveRegs, liveRegsHashed);
        mergedPath = D.joinPaths(existing.path, newState.path);
      }
      const pcChanged = existing.path !== mergedPath &&
        !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
      const deadMerge = keepDeadRegs
        ? D.mergeDeadRegs({ regs: coalesced.regs }, newState, liveRegs, keepDeadRegs, deadOnlyKeepHashed)
        : { regs: coalesced.regs, changed: false };
      const nextFrom = existing._fromBlock === newState._fromBlock ? existing._fromBlock : null;
      const fromCleared = existing._fromBlock != null && nextFrom === null;
      const nextState = D.deriveState(coalesced, {
        regs: deadMerge.regs,
        path: mergedPath,
        _fromBlock: nextFrom,
        _hasRefProps: !!(existing._hasRefProps || newState._hasRefProps),
      });
      const deadPropagate = (keepDeadRegs instanceof Set) && deadMerge.changed;
      const sameCore = !pcChanged && !fromCleared && !deadPropagate &&
        nextState.regs === existing.regs &&
        nextState.heap === existing.heap &&
        nextState.throws === existing.throws &&
        nextState.mutationEpoch === existing.mutationEpoch &&
        nextState.dynIdx === existing.dynIdx &&
        nextState.denseRel === existing.denseRel;
      const added = pcChanged || fromCleared || deadPropagate ||
        (!sameCore && !D.liveStateSubsumes(existing, nextState, liveRegs, typeDB, true, true, inLoopBlock, getSubDeadCtx()));
      let finalState = nextState;
      let capGen = variantGenList
        ? mergeWidenGen(capTargetIdx < variantGenList.length ? variantGenList[capTargetIdx] : null, inWidenGen)
        : null;
      let capPrunedAny = false;
      if (added && scanLen <= BOUNDS.MAX_BLOCK_VARIANTS * 2) {
        let capRegs = finalState.regs;
        let capIds = finalState.assumptionIds;
        let capFrom = finalState._fromBlock;
        let capRefProps = !!finalState._hasRefProps;
        const capDeadCtx = getSubDeadCtx();
        for (let bi = 0; bi < scanLen; bi++) {
          const idx = scanArr ? scanArr[bi] : bi;
          if (idx === capTargetIdx) continue;
          const peer = list[idx];
          if (!peer) continue;
          if (!pathImplies(peer.path, finalState.path)) continue;
          if (!D.liveStateSubsumes(finalState, peer, liveRegs, typeDB, true, true, inLoopBlock, capDeadCtx)) continue;
          if (capFrom !== peer._fromBlock) capFrom = null;
          if (peer._hasRefProps) capRefProps = true;
          if (variantGenList) {
            capGen = mergeWidenGen(capGen, idx < variantGenList.length ? variantGenList[idx] : null);
          }
          if (keepDeadRegs) {
            const dm = D.mergeDeadRegs({ regs: capRegs }, peer, liveRegs, keepDeadRegs, deadOnlyKeepHashed);
            capRegs = dm.regs;
          }
          capIds = mergeStateIds(capIds, peer.assumptionIds);
          tombstoneVariantSlot(list, idx, variantGenList, onTombstone, onTombstoneCtx);
          capPrunedAny = true;
        }
        if (capPrunedAny) {
          finalState = D.deriveState(finalState, {
            regs: capRegs,
            assumptionIds: capIds,
            _fromBlock: capFrom,
            _hasRefProps: capRefProps,
          });
        }
      }
      list[capTargetIdx] = finalState;
      if (variantGenList) variantGenList[capTargetIdx] = capGen;
      if ((pcChanged || capPrunedAny) && list._pathBuckets) list._pathBuckets = null;
      if (capPrunedAny) pruneNmTombstones(list, useNmIndex, nmKey);
      if (capCrossBucket && list._nmSig !== undefined) list._nmSig = undefined;
      return {
        added,
        variantIdx: capTargetIdx,
        variantCapped: true,
      };
    }
  }
  let newIdx = -1;
  for (let fi = 0; fi < list.length; fi++) {
    if (!list[fi]) { newIdx = fi; break; }
  }
  if (newIdx >= 0) {
    list[newIdx] = newState;
    if (list._pathBuckets) list._pathBuckets = null;
    if (list._widenFromBuckets) list._widenFromBuckets = null;
    if (list._nmSig !== undefined) list._nmSig = undefined;
  } else {
    newIdx = list.length;
    list.push(newState);
    if (useNmIndex) {
      if (nmKey === null) {
        list._nmWild.push(newIdx);
      } else {
        let b = list._nmBuckets.get(nmKey);
        if (!b) { b = []; list._nmBuckets.set(nmKey, b); }
        b.push(newIdx);
      }
    } else if (list._nmSig !== undefined) {
      list._nmSig = undefined;
    }
  }
  if (variantGenList) variantGenList[newIdx] = inWidenGen;
  return { added: true, variantIdx: newIdx };
}

// Drop expired value-level refinements of object fields (`refinedProps`) from
// the registers of `state`. When `ctx` and `isLiveFn` are supplied, scoped
// refinements that remain live across the mutation are preserved.
function stripRefinedProps(state, ctx, isLiveFn) {
  if (!state || state._hasRefProps === false) return state;
  let hits = null;
  let keptAny = false;
  D.overlayForEach(state.regs, (value, reg) => {
    if (value && value.refinedProps) {
      if (ctx && isLiveFn && isLiveFn(ctx, value.refinedProps)) {
        keptAny = true;
      } else {
        if (!hits) hits = [];
        hits.push(reg, value);
      }
    }
  });
  let next = state;
  if (hits) {
    for (let i = 0; i < hits.length; i += 2) {
      const base = Object.assign({}, hits[i + 1]);
      delete base.refinedProps;
      next = D.setReg(next, hits[i], Object.freeze(base));
    }
  }
  if (keptAny) return next;
  if (!next._frozen) {
    next._hasRefProps = false;
    return next;
  }
  return D.deriveState(next, { _hasRefProps: false });
}

// True when a [[Set]] / [[Delete]] on `recv` could reach an object without a
// heap cell: any variant that is opaque / TOP / a bound or closure value
// without a tracked cell, or a Proxy cell (whose traps or target may be
// opaque). Primitives (no observable write, ECMA-262 §6.2.5.6 PutValue) and
// ordinary heap cells cannot.
function receiverMayBeNonOrdinary(state, recv) {
  if (!recv) return true;
  if (recv.kind === D.V.BOTTOM) return false;
  const isDisj = recv.kind === D.V.DISJUNCT && Array.isArray(recv.variants);
  const vs = isDisj ? recv.variants : null;
  const len = isDisj ? vs.length : 1;
  for (let i = 0; i < len; i++) {
    const v = isDisj ? vs[i] : recv;
    if (!v || v.kind === D.V.BOTTOM) continue;
    const vk = v.kind;
    if (vk === D.V.CONCRETE || vk === D.V.ONE_OF || vk === D.V.INTERVAL ||
        vk === D.V.STR_PATTERN) continue;
    if (vk === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) && (
        v.typeName === 'Boolean' || v.typeName === 'Number' || v.typeName === 'String' ||
        v.typeName === 'BigInt' || v.typeName === 'Symbol')) continue;
    if (vk === D.V.OBJECT && v.objId) {
      const c = state.heap ? D.overlayGetRaw(state.heap, v.objId) : null;
      if (c && c.kind !== 'Proxy') continue;
    }
    return true;
  }
  return false;
}

// Prune dead `refinedProps[p]` keys from register overlay `regs` according to
// `blockLiveRefProps` (`Map<reg, '*' | Set<string>>` from `computeBlockLiveRefProps`).
// Preserves epoch/scope invalidation metadata via `copyMetaFn` (`GEN.copyRefinementMeta`).
// Returns `{ regs, hasRefProps }`.
function pruneSingleValRefProps(v, need, ctx, copyMetaFn) {
  if (!v || !v.refinedProps) return { val: v, kept: false };
  if (need === '*') return { val: v, kept: true };
  if (!need) {
    const base = Object.assign({}, v);
    delete base.refinedProps;
    return { val: Object.freeze(base), kept: false };
  }
  const rp = v.refinedProps;
  let dropAny = false;
  let keepCount = 0;
  for (const k in rp) {
    if (!Object.prototype.hasOwnProperty.call(rp, k)) continue;
    if (need.has(k)) keepCount++;
    else dropAny = true;
  }
  if (!dropAny) return { val: v, kept: keepCount > 0 };
  if (keepCount === 0) {
    const base = Object.assign({}, v);
    delete base.refinedProps;
    return { val: Object.freeze(base), kept: false };
  }
  const nextRp = Object.create(null);
  for (const k in rp) {
    if (Object.prototype.hasOwnProperty.call(rp, k) && need.has(k)) {
      nextRp[k] = rp[k];
    }
  }
  const frozenRp = Object.freeze(nextRp);
  if (copyMetaFn) copyMetaFn(ctx, rp, frozenRp);
  return { val: Object.freeze(Object.assign({}, v, { refinedProps: frozenRp })), kept: true };
}

function pruneDeadRefProps(regs, blockLiveRefProps, ctx, copyMetaFn) {
  if (!regs || !blockLiveRefProps) return { regs, hasRefProps: true };
  let updates = null;
  let keptAny = false;
  D.overlayForEach(regs, (value, reg) => {
    if (!value) return;
    if (value.kind === D.V.DISJUNCT && Array.isArray(value.variants)) {
      const vs = value.variants;
      let anyVarHas = false;
      for (let i = 0; i < vs.length; i++) {
        if (vs[i] && vs[i].refinedProps) { anyVarHas = true; break; }
      }
      if (!anyVarHas) return;
      const need = blockLiveRefProps.get(reg);
      if (need === '*') { keptAny = true; return; }
      let changed = false;
      const nextVars = new Array(vs.length);
      for (let i = 0; i < vs.length; i++) {
        const res = pruneSingleValRefProps(vs[i], need, ctx, copyMetaFn);
        nextVars[i] = res.val;
        if (res.val !== vs[i]) changed = true;
        if (res.kept) keptAny = true;
      }
      if (changed) {
        if (!updates) updates = new Map();
        updates.set(reg, D.disjunct(nextVars, value.origin));
      }
      return;
    }
    if (!value.refinedProps) return;
    const need = blockLiveRefProps.get(reg);
    const res = pruneSingleValRefProps(value, need, ctx, copyMetaFn);
    if (res.kept) keptAny = true;
    if (res.val !== value) {
      if (!updates) updates = new Map();
      updates.set(reg, res.val);
    }
  });
  if (!updates) return { regs, hasRefProps: keptAny };
  let nextRegs = regs;
  for (const [r, nv] of updates) {
    nextRegs = D.overlaySet(nextRegs, r, nv);
  }
  return { regs: nextRegs, hasRefProps: keptAny };
}

module.exports = {
  stringShrinkMaxLen,
  readShrinkMeasure,
  mergeWidenGen,
  insertVariant,
  stripRefinedProps,
  pruneDeadRefProps,
  receiverMayBeNonOrdinary,
};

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
function readShrinkMeasure(state, cand, trackRead) {
  if (!state || !cand) return null;
  if (cand.kind === 'reg') {
    const v = D.getReg(state, cand.reg);
    return (v && v.kind === D.V.CONCRETE && typeof v.value === 'string') ? v.value.length : null;
  }
  if (cand.kind === 'field') {
    const c = state.heap
      ? (trackRead ? D.overlayGetField(state.heap, cand.objId, cand.prop) : D.overlayGetRaw(state.heap, cand.objId))
      : null;
    const v = c && c.fields ? c.fields[cand.prop] : null;
    return (v && v.kind === D.V.CONCRETE && typeof v.value === 'string') ? v.value.length : null;
  }
  return null;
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
  const {
    wideningJoin = false,
    liveRegs = null,
    keepDeadRegs = null,
    exactForInIdxReg = null,
    noMergeRegs = null,
    typeDB = null,
    ctrlRegs = null,
    ctrlProps = null,
    singleUseReadRegs = null,
    latchJoin = false,
    exactShrinkSpec = null,
    outerShrinkCand = null,
    ownLoopPhiRegs = null,
    entryHeap = null,
    ctrlLengthRegs = null,
    diagOut = null,
    inLoopBlock = false,
    inExactLoop = false,
    thresholdsByReg = null,
    exactConcreteStep = null,
    bodyConcreteStep = null,
    heapReachCache = null,
  } = opts || {};
  let list = blockVariants.get(blockId);
  if (!list) {
    list = [];
    blockVariants.set(blockId, list);
  }
  const outerExactBucketMatches = (existing, candidate, newOuterLen) => {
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
  };
  // Pure back-edge latch join (`continue`-merge block whose outgoing paths
  // all feed directly into a non-exact widening loop back-edge): collapse all
  // intra-iteration `continue` arrivals via widening into one variant before
  // hitting the loop header's widening edge, avoiding N separate back-edge
  // re-walks and preventing N-way `joinPaths` disjunction blowups.
  if (latchJoin) {
    const newOuterLen = outerShrinkCand ? readShrinkMeasure(newState, outerShrinkCand) : null;
    const widenOpts = (liveRegs || typeDB || thresholdsByReg)
      ? { liveRegs: liveRegs || null, typeDB: typeDB || null, thresholdsByReg }
      : undefined;
    for (let i = 0; i < list.length; i++) {
      const existing = list[i];
      if (!existing) continue;
      if (!outerExactBucketMatches(existing, newState, newOuterLen)) continue;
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
    list.push(newState);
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
      if (list._exactIdxReg !== exactForInIdxReg) {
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
      }
      const newOuterLen = outerShrinkCand ? readShrinkMeasure(newState, outerShrinkCand) : null;
      const bucket = list._exactIdxBuckets.get(newIdxNum);
      if (bucket) {
        for (let bi = 0; bi < bucket.length; bi++) {
          const i = bucket[bi];
          const existing = list[i];
          if (!existing || existing._fromBlock !== newState._fromBlock) continue;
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
      return { added: true, variantIdx: newIdx };
    }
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
    for (let i = 0; i < list.length; i++) {
      const existing = list[i];
      if (!existing) continue;
      if (D.liveStateSubsumes(existing, newState, liveRegs, typeDB, true)) {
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
      for (let bi = 0; bi < b.length; bi++) {
        const i = b[bi];
        const existing = list[i];
        if (!existing) continue;
        if (D.liveStateSubsumes(existing, newState, liveRegs, typeDB, true)) {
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
        if (!outerExactBucketMatches(existing, newState, newOuterLen)) continue;
        const joined = D.widenStates(existing, newState, widenOpts);
        const sameCore = joined.regs === existing.regs && joined.heap === existing.heap &&
          joined.throws === existing.throws && joined.mutationEpoch === existing.mutationEpoch &&
          joined.dynIdx === existing.dynIdx && joined.denseRel === existing.denseRel;
        if (sameCore || D.liveStateSubsumes(existing, joined, liveRegs, typeDB, true)) {
          // Widening is a no-op on every semantic facet of (liveRegs, heap):
          // retain merged assumptionIds and widened path in place, and only
          // re-enqueue if the path condition itself actually weakened.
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
        // Widening grew the variant — replace in place and
        // re-process. Preserve _fromBlock tag.
        list[i] = D.deriveState(joined, { _fromBlock: existing._fromBlock });
        if (list._pathBuckets) list._pathBuckets = null;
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
  let candIndices = null;
  let nmKey = null;
  let useNmIndex = false;
  if (noMergeRegs && noMergeRegs.size > 0) {
    const nmRegs = [];
    for (const r of noMergeRegs) {
      if (!liveRegs || liveRegs.has(r)) nmRegs.push(r);
    }
    if (nmRegs.length > 0) {
      if (nmRegs.length > 1) nmRegs.sort();
      const sig = nmRegs.join('\0');
      const keyForState = (st) => {
        let k = '';
        for (let ri = 0; ri < nmRegs.length; ri++) {
          const v = D.getReg(st, nmRegs[ri]);
          if (!v || v.kind !== D.V.CONCRETE || (v.labels && v.labels.size > 0)) return null;
          if (ri > 0) k += '\u0001';
          k += D.canonKey(v.value);
        }
        return k;
      };
      if (list._nmSig !== sig) {
        const buckets = new Map();
        const wild = [];
        for (let i = 0; i < list.length; i++) {
          const ex = list[i];
          if (!ex) continue;
          const ek = keyForState(ex);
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
      nmKey = keyForState(newState);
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
  const pruneNmTombstones = () => {
    if (!useNmIndex) return;
    const compact = (arr) => {
      if (!arr || arr.length === 0) return;
      let w = 0;
      for (let r = 0; r < arr.length; r++) {
        if (list[arr[r]]) arr[w++] = arr[r];
      }
      arr.length = w;
    };
    compact(list._nmWild);
    if (nmKey !== null) {
      const b = list._nmBuckets.get(nmKey);
      if (b) {
        compact(b);
        if (b.length === 0) list._nmBuckets.delete(nmKey);
      }
    } else {
      for (const [k, b] of list._nmBuckets) {
        compact(b);
        if (b.length === 0) list._nmBuckets.delete(k);
      }
    }
  };
  const candLen = candIndices ? candIndices.length : list.length;
  // Both `liveStateSubsumes(existing, newState)` and `liveStateSubsumes(newState, existing)`
  // require identical path ASTs; bucket by structural path AST hash when scanning
  // larger unindexed lists so non-matching paths skip subsumption in O(1).
  const newPath = newState.path;
  let newPathAst = undefined;
  let newPathHash = undefined;
  let subCandIndices = candIndices;
  if (!candIndices && list.length >= 8) {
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
    subCandIndices = list._pathBuckets.get(npk) || null;
  }
  const subCandLen = subCandIndices
    ? subCandIndices.length
    : (!candIndices && list.length >= 8 ? 0 : candLen);
  let samePathMask = 0;
  let samePathFlags = subCandLen > 30 ? new Uint8Array(subCandLen) : null;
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
    if (!sameP) continue;
    if (samePathFlags) samePathFlags[ci] = 1;
    else samePathMask |= (1 << ci);
    if (D.liveStateSubsumes(existing, newState, liveRegs, typeDB, true, true)) {
      const seen = new Set(existing.assumptionIds);
      const mergedIds = existing.assumptionIds.slice();
      let idsChanged = false;
      for (const id of newState.assumptionIds) {
        if (!seen.has(id)) { seen.add(id); mergedIds.push(id); idsChanged = true; }
      }
      const deadMerge = keepDeadRegs
        ? D.mergeDeadRegs(existing, newState, liveRegs, keepDeadRegs)
        : { regs: existing.regs, changed: false };
      const nextFrom = existing._fromBlock === newState._fromBlock ? existing._fromBlock : null;
      const fromCleared = existing._fromBlock != null && nextFrom === null;
      if (idsChanged || deadMerge.changed || fromCleared) {
        list[i] = D.deriveState(existing, {
          regs: deadMerge.regs,
          assumptionIds: Object.freeze(mergedIds),
          _fromBlock: nextFrom,
          _hasRefProps: !!(existing._hasRefProps || newState._hasRefProps),
        });
      }
      const deadPropagate = (keepDeadRegs instanceof Set) && deadMerge.changed;
      // Re-enqueue when a register in an explicit `keepDeadRegs` Set
      // (`fn.params`, `_finalSlotRegs`, `_branchPhiRefRegs`, `_finalScope`)
      // grew so downstream `OP.RETURN` / `BRANCH` refinement blocks do not
      // retain a stale pre-merge value; ignore untracked dead temps and
      // audit assumptionId-only changes.
      return { added: fromCleared || deadPropagate, variantIdx: i };
    }
  }
  let subsumedIdx = -1;
  let subsumedRegs = newState.regs;
  let subsumedIds = null;
  let subsumedFrom = newState._fromBlock;
  let subsumedHasRefProps = !!newState._hasRefProps;
  let anySubsumedTombstoned = false;
  if (samePathFlags || samePathMask !== 0) {
    for (let ci = 0; ci < subCandLen; ci++) {
      if (samePathFlags ? !samePathFlags[ci] : ((samePathMask & (1 << ci)) === 0)) continue;
      const i = subCandIndices ? subCandIndices[ci] : ci;
      const existing = list[i];
      if (!existing) continue;
      if (D.liveStateSubsumes(newState, existing, liveRegs, typeDB, true, true)) {
        if (subsumedFrom !== existing._fromBlock) subsumedFrom = null;
        if (existing._hasRefProps) subsumedHasRefProps = true;
        if (keepDeadRegs) {
          const deadMerge = D.mergeDeadRegs(
            { regs: subsumedRegs }, existing, liveRegs, keepDeadRegs
          );
          subsumedRegs = deadMerge.regs;
        }
        if (!subsumedIds) subsumedIds = new Set(newState.assumptionIds);
        for (const id of existing.assumptionIds) subsumedIds.add(id);
        if (subsumedIdx < 0) {
          subsumedIdx = i;
        } else {
          list[i] = null;
          anySubsumedTombstoned = true;
        }
      }
    }
  }
  if (subsumedIdx >= 0) {
    list[subsumedIdx] = D.deriveState(newState, {
      regs: subsumedRegs,
      assumptionIds: Object.freeze(Array.from(subsumedIds)),
      _fromBlock: subsumedFrom,
      _hasRefProps: subsumedHasRefProps,
    });
    if (anySubsumedTombstoned) pruneNmTombstones();
    if (useNmIndex && nmKey === null && list._nmWild.indexOf(subsumedIdx) < 0) {
      list._nmWild.push(subsumedIdx);
    }
    return { added: true, variantIdx: subsumedIdx };
  }
  if (!list._reachCache || list._reachEntryHeap !== entryHeap ||
      list._reachLiveRegs !== liveRegs || list._reachKeepDeadRegs !== keepDeadRegs) {
    list._reachCache = new WeakMap();
    list._reachEntryHeap = entryHeap;
    list._reachLiveRegs = liveRegs;
    list._reachKeepDeadRegs = keepDeadRegs;
  }
  const mergeOpts = {
    liveRegs, keepDeadRegs, noMergeRegs, ctrlRegs, ctrlProps,
    singleUseReadRegs, entryHeap, ctrlLengthRegs, diagOut, typeDB,
    reachCache: list._reachCache,
    heapReachCache,
  };
  const cascadeMergeOpts = diagOut ? Object.assign({}, mergeOpts, { diagOut: null }) : mergeOpts;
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
    const seen = new Set(existing.assumptionIds);
    const mergedIds = existing.assumptionIds.slice();
    let idsChanged = false;
    for (const id of newState.assumptionIds) {
      if (!seen.has(id)) { seen.add(id); mergedIds.push(id); idsChanged = true; }
    }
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
        assumptionIds: Object.freeze(mergedIds),
        _fromBlock: nextFrom,
        _hasRefProps: !!(existing._hasRefProps || newState._hasRefProps),
      });
    }
    // When a complementary-path merge simplified `list[i].path` (e.g.
    // `(P ∧ C1 ∧ C2) ∨ (P ∧ C1 ∧ ¬C2) → P ∧ C1`), cascade against earlier
    // surviving variants (e.g. `P ∧ ¬C1`) so multi-way short-circuit diamonds
    // collapse to `P` regardless of branch arrival order.
    let activeIdx = i;
    const deadPropagate = (keepDeadRegs instanceof Set) && merged.deadChanged;
    let anyChanged = pcChanged || merged.changed || deadPropagate || fromCleared;
    let anyCascaded = false;
    if (pcChanged) {
      if (list._pathBuckets) list._pathBuckets = null;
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
          const cSeen = new Set(peer.assumptionIds);
          const cIds = peer.assumptionIds.slice();
          for (const id of cur.assumptionIds) {
            if (!cSeen.has(id)) { cSeen.add(id); cIds.push(id); }
          }
          const cFrom = peer._fromBlock === cur._fromBlock ? peer._fromBlock : null;
          list[j] = D.deriveState(peer, {
            regs: cm.regs,
            heap: cm.heap,
            path: cPath,
            throws: cm.throws,
            mutationEpoch: cm.mutationEpoch,
            dynIdx: cm.dynIdx,
            denseRel: cm.denseRel,
            assumptionIds: Object.freeze(cIds),
            _fromBlock: cFrom,
            _hasRefProps: !!(peer._hasRefProps || cur._hasRefProps),
          });
          list[activeIdx] = null;
          activeIdx = j;
          anyChanged = true;
          anyCascaded = true;
          cascaded = true;
          break;
        }
      }
    }
    if (anyCascaded) pruneNmTombstones();
    // Never re-enqueue a block solely because a DEAD register or audit
    // assumptionId list changed without changing any semantic value.
    return { added: anyChanged, variantIdx: activeIdx };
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
  if (!capTriggered && useNmIndex && (bucketLiveCount >= 2 || (!inExactLoop && noMergeRegs && noMergeRegs.size >= 2))) {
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
    let capTargetScore = -1;
    const scanArr = capCrossBucket ? null : bucketScan;
    const scanLen = scanArr ? scanArr.length : list.length;
    for (let bi = 0; bi < scanLen; bi++) {
      const idx = scanArr ? scanArr[bi] : bi;
      const ex = list[idx];
      if (!ex) continue;
      const score = (ex._fromBlock === newState._fromBlock ? 100 : 0) + 1 +
        D.scoreVariantSimilarity(ex, newState, liveRegs);
      if (score >= capTargetScore) {
        capTargetScore = score;
        capTargetIdx = idx;
      }
    }
    if (capTargetIdx >= 0) {
      const existing = list[capTargetIdx];
      let coalesced;
      let mergedPath;
      if (inLoopBlock) {
        const widenOpts = (liveRegs || typeDB || thresholdsByReg)
          ? { liveRegs: liveRegs || null, typeDB: typeDB || null, thresholdsByReg }
          : undefined;
        coalesced = D.widenStates(existing, newState, widenOpts);
        mergedPath = D.widenPaths(existing.path, newState.path);
      } else {
        coalesced = D.joinStates(existing, newState, typeDB, liveRegs);
        mergedPath = D.joinPaths(existing.path, newState.path);
      }
      const pcChanged = existing.path !== mergedPath &&
        !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
      const deadMerge = keepDeadRegs
        ? D.mergeDeadRegs({ regs: coalesced.regs }, newState, liveRegs, keepDeadRegs)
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
        (!sameCore && !D.liveStateSubsumes(existing, nextState, liveRegs, typeDB, true, true));
      list[capTargetIdx] = nextState;
      if (pcChanged && list._pathBuckets) list._pathBuckets = null;
      if (capCrossBucket && list._nmSig !== undefined) list._nmSig = undefined;
      return {
        added,
        variantIdx: capTargetIdx,
        variantCapped: true,
      };
    }
  }
  const newIdx = list.length;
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
  return { added: true, variantIdx: newIdx };
}

// Tag a state with its arriving predecessor block so phi
// resolution at the target block can pick the correct incoming
// edge. `fromBlock` is null for the initial-state arrival at
// the function entry.
function withFromBlock(state, fromBlock) {
  return D.deriveState(state, { _fromBlock: fromBlock });
}

// Drop every value-level refinement of opaque-object fields
// (`refinedProps`) from the registers of `state`.
function stripRefinedProps(state) {
  if (!state || state._hasRefProps === false) return state;
  const hits = [];
  for (const [reg, value] of D.overlayEntries(state.regs)) {
    if (value && value.refinedProps) hits.push([reg, value]);
  }
  let next = state;
  for (let i = 0; i < hits.length; i++) {
    const base = Object.assign({}, hits[i][1]);
    delete base.refinedProps;
    next = D.setReg(next, hits[i][0], Object.freeze(base));
  }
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
  const vs = D.disjunctVariants(recv);
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL ||
        v.kind === D.V.STR_PATTERN) continue;
    if (v.kind === D.V.OPAQUE && !(v.typeNames && v.typeNames.size > 1) && (
        v.typeName === 'Boolean' || v.typeName === 'Number' || v.typeName === 'String' ||
        v.typeName === 'BigInt' || v.typeName === 'Symbol')) continue;
    if (v.kind === D.V.OBJECT && v.objId) {
      const c = state.heap ? D.overlayGetRaw(state.heap, v.objId) : null;
      if (c && c.kind !== 'Proxy') continue;
    }
    return true;
  }
  return false;
}

module.exports = {
  readShrinkMeasure,
  insertVariant,
  withFromBlock,
  stripRefinedProps,
  receiverMayBeNonOrdinary,
};

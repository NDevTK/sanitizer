// worklist.js — iterative fixpoint engine (Wave 10 / B4: multi-variant)
//
// The worklist algorithm drives a monotone fixpoint over the CFG
// of each function. Each block carries a SET of variants rather
// than a single joined state. A variant is a full State with its
// own `path`: the SMT formula describing the reachability
// condition for this variant (the conjunction of every branch
// outcome that had to hold for execution to reach this point).
//
// Multi-variant worklist (B4)
// ---------------------------
//
// Before B4, every block had one in-state produced by pointwise-
// joining the predecessor states. Pointwise join loses cross-
// register correlation: after `if (c) { x = 1; y = "a"; } else
// { x = 2; y = "b"; }`, the joined state has x = oneOf(1,2) and
// y = oneOf("a","b"), and the analyzer no longer knows that
// x=1 implies y="a". A later `if (x === 1)` refines x to 1 but
// CAN'T refine y, so a sink on y inside the true branch fires
// spuriously.
//
// B4 keeps the two branches as separate variants all the way
// through the join. The `if (x === 1)` true branch eliminates
// the x=2 variant via refinement; only the x=1 variant (with
// y="a") survives into the sink. The cross-register correlation
// is preserved because each variant is a complete state, not a
// pointwise abstraction.
//
// Variants and equivalence
// ------------------------
//
// Two variants are equivalent iff their (regs, heap) are equal
// under `stateEquals`. `path` and `assumptionIds` are NOT part
// of the equivalence check — they are merged disjunctively
// (path via SMT OR, assumptionIds via set union) when
// equivalent variants collide.
//
// This keeps the variant count per block bounded by the number
// of distinct (regs, heap) shapes reachable at that block,
// which is finite because the underlying Value lattice has
// finite height. Back-edges from loops eventually either add a
// new shape (monotonic growth, terminates) or hit an existing
// one (fixpoint).
//
// Per-variant transfer
// --------------------
//
// Transfer functions are unchanged: they still operate on a
// single State at a time. The worklist loop processes each
// variant independently, restoring `ctx.frame.path` per
// variant so emitTaintFlow can attach the correct per-variant
// pathFormula to any flow it emits.
//
// Per-variant branching
// ---------------------
//
// A BRANCH terminator splits its parent variant into up to two
// children — one for each successor — refined according to the
// branch outcome. The true child's path conjoins the branch
// formula; the false child's conjoins its negation. Children
// that collapse to a Bottom register (statically infeasible)
// are not enqueued.
//
// Branch reachability cascade (D6 — 5-layer)
// ------------------------------------------
//
// Every branch check runs through the 5-layer cascade from
// DESIGN-DECISIONS.md §D6:
//
//   1. structural          — JUMP / UNREACHABLE terminators,
//                            both successors inherit the variant
//                            (O(1)).
//   2. constant fold       — truthiness() on a Concrete/OneOf
//                            cond value returns true/false/null
//                            (O(1)).
//   3. value-set refutation — refineEq/refineNeq on the branch
//                            operand when one side is a literal;
//                            contradictions collapse to Bottom
//                            (O(value-set size)).
//   4. path-sensitive propagation — the conjunction of earlier
//                            refinements is what actually sits
//                            in each successor's `path` and in
//                            its register values (O(refined vars)).
//   5. SMT (Z3)            — if layers 1-4 leave both successors
//                            reachable, ask Z3 whether
//                            (path ∧ cond) is SAT and
//                            (path ∧ ¬cond) is SAT. Edges whose
//                            SAT check returns `unsat` are
//                            statically infeasible and dropped.
//
// The cascade is short-circuited at the earliest layer that can
// decide. Layer 5 is only called when layers 1-4 return unknown.
//
// Exit state
// ----------
//
// The function's exit is the list of variants that reach a
// RETURN terminator. Callers that want a single joined view
// (e.g. top-level trace projection) use `joinExitVariants`.
// Callers that want per-path precision (e.g. C3 summary cache)
// iterate the variants directly.
//
// Strictly iterative: no recursion. Deep call graphs cannot
// blow the JavaScript call stack. The call stack stored in
// Each state's `callStack` frame list handles interprocedural
// cycle detection per D7 (see domain.callStackContains).

'use strict';
"use strict";

const { OP } = require("./ir.js");
const D = require("./domain.js");
const { applyInstruction, flushPerIterationSlots } = require("./transfer.js");
const SMT = require("./smt.js");
const TF = require("./taint-facts.js");
const GEN = require("./generations.js");
const { REASONS } = require("./assumptions.js");
const BOUNDS = require("./bounds.js");
const { checkAborted, checkBudget, profilerEnterFn, profilerLeaveFn, profilerRecordStep, profilerRecordBlock } = require("./pipeline/context.js");
const {
  buildDefs,
  computeBlockLiveIn,
  computeControlRelevant,
  computeReversePostorder,
  computeSingleUseReadRegs,
  bakePhis,
} = require("./worklist/liveness.js");
const {
  refineForBranch,
  refineClosureCellIfRead,
  noteMethodTamper,
  refinementContradicts,
  resolveDynRef,
} = require("./worklist/refine.js");

// Cooperative cancellation. Every `await` inside the engine resolves
// through the microtask queue, so a timer (`setTimeout(() =>
// ac.abort(), ms)`, `AbortSignal.timeout(ms)`) — a macrotask — could
// not run before the whole analysis finished. When a signal is
// supplied, the worklist hands control back to the event loop once
// per `ABORT_YIELD_INTERVAL_MS` of wall-clock time so pending aborts
// are observed promptly. This is scheduling granularity only: it never
// changes what is analysed or the result.
const ABORT_YIELD_INTERVAL_MS = 25;

/**
 * True when `ctx` carries an AbortSignal and the last yield to the
 * event loop is at least `ABORT_YIELD_INTERVAL_MS` old.
 * @param {object} ctx
 * @returns {boolean}
 */
function abortYieldDue(ctx) {
  return !!(ctx && ctx.signal) && Date.now() - ctx.step.lastAbortYieldAt >= ABORT_YIELD_INTERVAL_MS;
}

/**
 * Yield to the macrotask queue, then throw `AbortError` if the signal
 * was aborted meanwhile.
 * @param {object} ctx
 * @returns {Promise<void>}
 */
async function yieldForAbort(ctx) {
  await new Promise((resolve) => {
    if (typeof setImmediate === 'function') setImmediate(resolve);
    else setTimeout(resolve, 0);
  });
  ctx.step.lastAbortYieldAt = Date.now();
  checkAborted(ctx.signal);
}
// for subsumption just to err toward precision.
//
//   * If an existing variant has the same (regs, heap) shape
//     AND the same `fromBlock`, we merge the newcomer's
//     `path` and assumptionIds via disjunction / union. If
//     the merge does not change the existing variant, `added`
//     is false and no re-processing is required.
//   * If the newcomer is a back-edge arrival at a loop header
//     (`wideningJoin === true`), we pointwise-join it with any
//     existing variant that also arrived on a back edge from
//     the same predecessor. This collapses iteration-count
//     differences into a single widening variant so loops
//     converge at the lattice level rather than spawning
//     per-iteration variants.
//   * Otherwise the newcomer is appended and `added` is true.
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

function insertVariant(blockVariants, blockId, newState, wideningJoin, liveRegs, keepDeadRegs, exactForInIdxReg, noMergeRegs, typeDB, ctrlRegs, ctrlProps, singleUseReadRegs, latchJoin, exactShrinkSpec, outerShrinkCand, ownLoopPhiRegs, entryHeap, ctrlLengthRegs, diagOut, extraOpts) {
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
  const thresholdsByReg = (extraOpts && extraOpts.thresholdsByReg) || null;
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
      if (D.liveStateSubsumes(existing, joined, liveRegs, typeDB, true)) {
        const mergedPath = D.widenPaths(existing.path, newState.path);
        const pcChanged = existing.path !== mergedPath &&
          !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
        list[i] = D.deriveState(joined, {
          _fromBlock: existing._fromBlock,
          path: mergedPath,
        });
        return { added: pcChanged, variantIdx: i };
      }
      list[i] = D.deriveState(joined, { _fromBlock: existing._fromBlock });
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
      const newOuterLen = outerShrinkCand ? readShrinkMeasure(newState, outerShrinkCand) : null;
      for (let i = 0; i < list.length; i++) {
        const existing = list[i];
        if (!existing || existing._fromBlock !== newState._fromBlock) continue;
        const exIdxV = D.getReg(existing, exactForInIdxReg);
        if (exIdxV && exIdxV.kind === D.V.CONCRETE && exIdxV.value === newIdxNum) {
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
          const joined = D.joinStates(existing, newState, typeDB);
          if (D.liveStateSubsumes(existing, joined, liveRegs, typeDB)) {
            return { added: false, variantIdx: i };
          }
          list[i] = D.deriveState(joined, { _fromBlock: existing._fromBlock });
          return { added: true, variantIdx: i };
        }
      }
      list.push(newState);
      return { added: true, variantIdx: list.length - 1 };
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
    for (let i = 0; i < list.length; i++) {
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
      if (D.liveStateSubsumes(existing, joined, liveRegs, typeDB, true)) {
        const mergedPath = D.widenPaths(existing.path, newState.path);
        const pcChanged = existing.path !== mergedPath &&
          !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
        list[i] = D.deriveState(joined, {
          _fromBlock: existing._fromBlock,
          path: mergedPath,
        });
        return { added: pcChanged, variantIdx: i };
      }
      list[i] = D.deriveState(joined, { _fromBlock: existing._fromBlock });
      return { added: true, variantIdx: i };
    }
    list.push(newState);
    return { added: true, variantIdx: list.length - 1 };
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
    for (let i = 0; i < list.length; i++) {
      const existing = list[i];
      if (!existing) continue;
      if (existing._fromBlock !== newState._fromBlock) continue;
      if (!outerExactBucketMatches(existing, newState, newOuterLen)) continue;
      const joined = D.widenStates(existing, newState, widenOpts);
      if (D.liveStateSubsumes(existing, joined, liveRegs, typeDB, true)) {
        // Widening is a no-op on every semantic facet of (liveRegs, heap):
        // retain merged assumptionIds and widened path in place, and only
        // re-enqueue if the path condition itself actually weakened.
        const mergedPath = D.widenPaths(existing.path, newState.path);
        const pcChanged = existing.path !== mergedPath &&
          !(existing.path && mergedPath && SMT.astEquals(SMT.astOf(existing.path), SMT.astOf(mergedPath)));
        list[i] = D.deriveState(joined, {
          _fromBlock: existing._fromBlock,
          path: mergedPath,
        });
        return { added: pcChanged, variantIdx: i };
      }
      // Widening grew the variant — replace in place and
      // re-process. Preserve _fromBlock tag.
      list[i] = D.deriveState(joined, { _fromBlock: existing._fromBlock });
      return { added: true, variantIdx: i };
    }
    // First back-edge arrival at this header: append as-is.
    list.push(newState);
    return { added: true, variantIdx: list.length - 1 };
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
  const candLen = candIndices ? candIndices.length : list.length;
  for (let ci = 0; ci < candLen; ci++) {
    const i = candIndices ? candIndices[ci] : ci;
    const existing = list[i];
    if (!existing) continue;
    if (D.liveStateSubsumes(existing, newState, liveRegs, typeDB, true)) {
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
  for (let ci = 0; ci < candLen; ci++) {
    const i = candIndices ? candIndices[ci] : ci;
    const existing = list[i];
    if (!existing) continue;
    if (D.liveStateSubsumes(newState, existing, liveRegs, typeDB, true)) {
      if (subsumedFrom !== existing._fromBlock) subsumedFrom = null;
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
      }
    }
  }
  if (subsumedIdx >= 0) {
    list[subsumedIdx] = D.deriveState(newState, {
      regs: subsumedRegs,
      assumptionIds: Object.freeze(Array.from(subsumedIds)),
      _fromBlock: subsumedFrom,
    });
    if (useNmIndex && nmKey === null && list._nmWild.indexOf(subsumedIdx) < 0) {
      list._nmWild.push(subsumedIdx);
    }
    return { added: true, variantIdx: subsumedIdx };
  }
  for (let ci = 0; ci < candLen; ci++) {
    const i = candIndices ? candIndices[ci] : ci;
    const existing = list[i];
    if (!existing) continue;
    const merged = D.tryMergeVariantStates(existing, newState, liveRegs, keepDeadRegs, noMergeRegs, ctrlRegs, ctrlProps, singleUseReadRegs, entryHeap, ctrlLengthRegs, diagOut, typeDB);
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
        assumptionIds: Object.freeze(mergedIds),
        _fromBlock: nextFrom,
      });
    }
    // When a complementary-path merge simplified `list[i].path` (e.g.
    // `(P ∧ C1 ∧ C2) ∨ (P ∧ C1 ∧ ¬C2) → P ∧ C1`), cascade against earlier
    // surviving variants (e.g. `P ∧ ¬C1`) so multi-way short-circuit diamonds
    // collapse to `P` regardless of branch arrival order.
    let activeIdx = i;
    const deadPropagate = (keepDeadRegs instanceof Set) && merged.deadChanged;
    let anyChanged = pcChanged || merged.changed || deadPropagate || fromCleared;
    if (pcChanged) {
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
          const cm = D.tryMergeVariantStates(peer, cur, liveRegs, keepDeadRegs, noMergeRegs, ctrlRegs, ctrlProps, singleUseReadRegs, entryHeap, ctrlLengthRegs, null, typeDB);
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
            assumptionIds: Object.freeze(cIds),
            _fromBlock: cFrom,
          });
          list[activeIdx] = null;
          activeIdx = j;
          anyChanged = true;
          cascaded = true;
          break;
        }
      }
    }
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
  if (!capTriggered && useNmIndex && bucketLiveCount >= 2) {
    let totalLiveCount = 0;
    for (let li = 0; li < list.length; li++) {
      if (list[li]) totalLiveCount++;
    }
    if (totalLiveCount >= BOUNDS.MAX_BLOCK_VARIANTS) capTriggered = true;
  }
  if (capTriggered) {
    let capTargetIdx = -1;
    let capTargetScore = -1;
    for (let bi = 0; bi < bucketLen; bi++) {
      const idx = bucketScan ? bucketScan[bi] : bi;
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
      const inLoopBlock = !!(extraOpts && extraOpts.inLoopBlock);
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
      });
      const subsumed = D.liveStateSubsumes(existing, nextState, liveRegs, typeDB, true);
      const deadPropagate = (keepDeadRegs instanceof Set) && deadMerge.changed;
      list[capTargetIdx] = nextState;
      return {
        added: !subsumed || pcChanged || fromCleared || deadPropagate,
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
  return next;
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
    if (v.kind === D.V.OBJECT && v.objId) {
      const c = state.heap ? D.overlayGet(state.heap, v.objId) : null;
      if (c && c.kind !== 'Proxy') continue;
    }
    return true;
  }
  return false;
}

async function analyseFunction(module, fn, initialState, ctx, opts) {
  if (ctx && !ctx.analyseFunction) ctx.analyseFunction = analyseFunction;
  if (ctx && ctx.budget && checkBudget(ctx.budget, fn, null, false)) {
    return {
      exitState: initialState,
      exitVariants: [initialState],
      thrownStates: [],
      blockVariants: new Map(),
      reachedBlocks: new Set(),
      returnValue: D.opaque([], null, (fn && fn.loc) || null),
    };
  }
  const cfg = fn.cfg;
  // Track the currently-walking function so transfer.js can
  // key 'call' scope on the containing handler. Save/restore
  // around the whole walk so recursive / interprocedural calls
  // restore the outer function's id on return.
  const _savedFnId = ctx.step.currentFnId;
  ctx.step.currentFnId = fn.id;
  // A walk that starts while no other function is being walked is a JOB:
  // the module top level, or one invocation of a registered callback.
  // Callback jobs see the values earlier invocations stored as distinct
  // "previous" instances of per-invocation symbols (src/generations.js).
  const depth = ctx.walk.walkDepth || 0;
  const isCallbackJob = depth === 0 && !!module && fn !== module.top;
  ctx.walk.walkDepth = depth + 1;
  if (!ctx.walk.fnStack) ctx.walk.fnStack = [];
  if (!ctx.walk.fnActStack) ctx.walk.fnActStack = [];
  const actId = (opts && opts.actId != null) ? opts.actId : (++ctx.epochs.fnAct);
  ctx.walk.fnStack.push(fn);
  ctx.walk.fnActStack.push(actId);
  const prof = (ctx && ctx.profiler) || null;
  if (prof) profilerEnterFn(prof, fn, depth + 1, initialState);
  const savedJobKey = ctx.gens.jobKey;
  const savedInvalidated = ctx.gens.jobInvalidated;
  if (depth === 0) GEN.beginJob(ctx, isCallbackJob ? 'cb:' + fn.id : null);
  let walkRes = null;
  try {
    if (!isCallbackJob) {
      walkRes = await _analyseFunctionBody(module, fn, cfg, initialState, ctx);
      if (walkRes && typeof walkRes === 'object') walkRes._actId = actId;
      return walkRes;
    }
    const entryState = GEN.enterJob(ctx, initialState);
    const result = await _analyseFunctionBody(module, fn, cfg, entryState, ctx);
    walkRes = GEN.leaveJobResult(ctx, entryState, result);
    if (walkRes && typeof walkRes === 'object') walkRes._actId = actId;
    return walkRes;
  } finally {
    if (prof) profilerLeaveFn(prof, walkRes && walkRes.exitVariants ? walkRes.exitVariants.length : 0);
    ctx.walk.fnStack.pop();
    ctx.walk.fnActStack.pop();
    if (depth === 0) {
      ctx.gens.jobKey = savedJobKey;
      ctx.gens.jobInvalidated = savedInvalidated;
    }
    ctx.walk.walkDepth = depth;
    ctx.step.currentFnId = _savedFnId;
  }
}

// Detect structurally-finite indexed loops over materialized concrete
// Array/Arguments heap objects — both count-up (`for (i = 0; i < arr.length; i++)`)
// and count-down (`for (i = arr.length - 1; i >= 0; --i)`, `for (i = arr.length; i-- > 0;)`),
// generalizing `_exactForInIdx`. Termination is structurally guaranteed because
// every element `0..len-1` is already materialized in `arr`'s heap cell (never
// unrolls numeric literals like `i < 1e6` or sparse `new Array(1e6)`).
function detectExactArrayLoops(cfg, backPreds, defs, liveAfterPhis) {
  const exactArrLoops = new Map(); // blockId -> { idxReg, lenReg, arrReg, countDown }
  const loopNoMergeRegs = new Map(); // blockId -> Set<Reg>
  for (const [bid, bPreds] of backPreds) {
    const blk = cfg.blocks.get(bid);
    if (!blk || blk._exactForInIdx) continue;
    const term0 = blk.terminator;
    if (!term0 || term0.op !== OP.BRANCH || !term0.cond) continue;

    // Helper: iteratively resolve `reg` to `{ arrReg, requireArrLenGeBound }`
    // when `reg` is derived from `GET_PROP(arrReg, 'length')` through `COPY`,
    // `UN_OP(+)`, `BIN_OP('-', _, posInt)`, or `PHI`s whose non-self branches
    // all resolve to the same `arrReg.length` (or non-negative integer constants,
    // which set `requireArrLenGeBound: true` so runtime verifies `arr.length >= maxLen`).
    const resolveLengthDef = (reg) => {
      const visited = new Set();
      const stack = [reg];
      let arrReg = null;
      let requireGe = false;
      while (stack.length > 0) {
        const r = stack.pop();
        if (!r || visited.has(r)) continue;
        visited.add(r);
        const d = defs.get(r);
        if (!d) return null;
        if (d.op === OP.GET_PROP && d.propName === 'length' && d.object) {
          if (arrReg === null) arrReg = d.object;
          else if (arrReg !== d.object) return null;
          continue;
        }
        if (d.op === OP.COPY && d.source) {
          stack.push(d.source);
          continue;
        }
        if (d.op === OP.UN_OP && d.operator === '+' && d.operand) {
          stack.push(d.operand);
          continue;
        }
        if (d.op === OP.BIN_OP && d.operator === '-' && d.left) {
          const rConst = defs.get(d.right);
          if (rConst && rConst.op === OP.CONST &&
              ((typeof rConst.value === 'number' && Number.isInteger(rConst.value) && rConst.value >= 1) ||
               (typeof rConst.value === 'bigint' && rConst.value >= 1n))) {
            stack.push(d.left);
            continue;
          }
          return null;
        }
        if (d.op === OP.CONST && typeof d.value === 'number' &&
            Number.isInteger(d.value) && d.value >= 0) {
          requireGe = true;
          continue;
        }
        if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
          let pushed = false;
          for (let ii = 0; ii < d.incoming.length; ii++) {
            const inc = d.incoming[ii];
            if (!inc || !inc.value) return null;
            if (bPreds.has(inc.pred) && inc.value === r) continue;
            if (inc.value === r) continue;
            stack.push(inc.value);
            pushed = true;
          }
          if (!pushed) return null;
          continue;
        }
        return null;
      }
      if (!arrReg) return null;
      return { object: arrReg, requireArrLenGeBound: requireGe };
    };

    const collectNaturalLoopBlocks = () => {
      const lb = new Set([bid]);
      const q = Array.from(bPreds);
      while (q.length > 0) {
        const cur = q.pop();
        if (lb.has(cur)) continue;
        lb.add(cur);
        const cb = cfg.blocks.get(cur);
        if (cb && cb.preds) {
          for (let pi = 0; pi < cb.preds.length; pi++) {
            const p = cb.preds[pi];
            if (!lb.has(p)) q.push(p);
          }
        }
      }
      return lb;
    };

    const findHeaderPhi = (reg) => {
      for (const ins of blk.instructions) {
        if (ins.op === OP.PHI && ins.dest === reg) return ins;
      }
      return null;
    };

    // True iff every SSA data-flow path from `reg` back to `idxReg` applies
    // one or more strict constant positive integer steps (`+ k` or `- k` with
    // `k >= 1`) through `BIN_OP`, `UN_OP(+)`, `COPY`, and `PHI` nodes (zero
    // resets or unknown steps). Guarantees finite termination within
    // `[minIdx, maxLen]` for concrete arrays and strings (e.g., stride-2 loops
    // and bytecode/parser loops that advance `i++` multiple times per step).
    const isExactStepByOne = (reg, idxReg, expectedOp) => {
      const isPosConst = (r) => {
        const c = defs.get(r);
        if (!c || c.op !== OP.CONST) return false;
        if (typeof c.value === 'number') return Number.isInteger(c.value) && c.value >= 1;
        if (typeof c.value === 'bigint') return c.value >= 1n;
        return false;
      };
      const memo = new Map(); // reg -> 'stepped' | 'zero' | 'no' | 'visiting'
      const stack = [{ r: reg, state: 0 }];
      while (stack.length > 0) {
        const top = stack[stack.length - 1];
        const r = top.r;
        if (r === idxReg) {
          memo.set(r, 'zero');
          stack.pop();
          continue;
        }
        const curMemo = memo.get(r);
        if (curMemo === 'stepped' || curMemo === 'zero' || curMemo === 'no') {
          stack.pop();
          continue;
        }
        const d = defs.get(r);
        if (!d) {
          memo.set(r, 'no');
          stack.pop();
          continue;
        }
        if (top.state === 0) {
          if (curMemo === 'visiting') {
            memo.set(r, 'no');
            stack.pop();
            continue;
          }
          memo.set(r, 'visiting');
          let deps = null;
          let addsStep = false;
          if (d.op === OP.COPY && d.source) {
            deps = [d.source];
          } else if (d.op === OP.UN_OP && d.operator === '+' && d.operand) {
            deps = [d.operand];
          } else if (d.op === OP.BIN_OP && d.operator === expectedOp) {
            if (isPosConst(d.right) && d.left) {
              deps = [d.left];
              addsStep = true;
            } else if (expectedOp === '+' && isPosConst(d.left) && d.right) {
              deps = [d.right];
              addsStep = true;
            }
          } else if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
            deps = [];
            for (let ii = 0; ii < d.incoming.length; ii++) {
              const iv = d.incoming[ii] && d.incoming[ii].value;
              if (!iv) { deps = null; break; }
              deps.push(iv);
            }
          }
          if (!deps || deps.length === 0) {
            memo.set(r, 'no');
            stack.pop();
            continue;
          }
          top.deps = deps;
          top.addsStep = addsStep;
          top.state = 1;
          for (let di = 0; di < deps.length; di++) {
            const dep = deps[di];
            if (dep !== idxReg && !memo.has(dep)) {
              stack.push({ r: dep, state: 0 });
            }
          }
          continue;
        }
        let allReach = true;
        let allStepped = true;
        for (let di = 0; di < top.deps.length; di++) {
          const dep = top.deps[di];
          const dr = dep === idxReg ? 'zero' : memo.get(dep);
          if (dr !== 'stepped' && dr !== 'zero') {
            allReach = false;
            break;
          }
          if (dr !== 'stepped') allStepped = false;
        }
        if (!allReach) memo.set(r, 'no');
        else memo.set(r, (top.addsStep || allStepped) ? 'stepped' : 'zero');
        stack.pop();
      }
      return memo.get(reg) === 'stepped';
    };

    // Unwrap IR BigInt dispatch diamond at loop header for `while (l--)`,
    // `while (--l)`, `for (; l-- > 0; )`, `while (i++ < len)`:
    //   blk:    Branch(typeof idxReg === 'bigint', bT, bF)
    //   bT/bF:  Jump(bMerge)
    //   bMerge: Phi(newIdx), Phi(oldIdx), Branch(loopCond)
    let testBlk = blk;
    let unwrapTestVal = (r) => r;
    const cond0 = defs.get(term0.cond);
    if (cond0 && cond0.op === OP.BIN_OP && cond0.operator === '===') {
      const lDef = defs.get(cond0.left);
      const rDef = defs.get(cond0.right);
      let typeofOperand = null;
      if (lDef && lDef.op === OP.UN_OP && lDef.operator === 'typeof' &&
          rDef && rDef.op === OP.CONST && rDef.value === 'bigint') {
        typeofOperand = lDef.operand;
      } else if (rDef && rDef.op === OP.UN_OP && rDef.operator === 'typeof' &&
          lDef && lDef.op === OP.CONST && lDef.value === 'bigint') {
        typeofOperand = rDef.operand;
      }
      if (typeofOperand && findHeaderPhi(typeofOperand)) {
        const bT = cfg.blocks.get(term0.trueTarget);
        const bF = cfg.blocks.get(term0.falseTarget);
        if (bT && bF && bT.terminator && bF.terminator &&
            bT.terminator.op === OP.JUMP && bF.terminator.op === OP.JUMP &&
            bT.terminator.target === bF.terminator.target) {
          const bMerge = cfg.blocks.get(bT.terminator.target);
          if (bMerge && bMerge.terminator && bMerge.terminator.op === OP.BRANCH && bMerge.terminator.cond) {
            testBlk = bMerge;
            const headerIdx = typeofOperand;
            unwrapTestVal = (r) => {
              if (r === headerIdx) return headerIdx;
              const d = defs.get(r);
              if (d && d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length === 2) {
                let allOld = true;
                for (const inc of d.incoming) {
                  const id = defs.get(inc.value);
                  const base = (id && id.op === OP.UN_OP && id.operator === '+') ? id.operand : inc.value;
                  if (base !== headerIdx) { allOld = false; break; }
                }
                if (allOld) return headerIdx;
                if (isExactStepByOne(r, headerIdx, '-') || isExactStepByOne(r, headerIdx, '+')) {
                  return headerIdx;
                }
              }
              return r;
            };
          }
        }
      }
    }

    const term = testBlk.terminator;
    if (!term || term.op !== OP.BRANCH || !term.cond) continue;
    const condDef = defs.get(term.cond);

    // Case A: count-up (`idx < len` or `len > idx` with back-edge `idx + 1`).
    let matchedMeta = null;
    let extraNoMergeRegs = null;
    if (condDef && condDef.op === OP.BIN_OP && (condDef.operator === '<' || condDef.operator === '>')) {
      const idxReg = unwrapTestVal(condDef.operator === '<' ? condDef.left : condDef.right);
      let lenReg = condDef.operator === '<' ? condDef.right : condDef.left;
      const idxPhi = findHeaderPhi(idxReg);
      let lenDef = idxPhi && Array.isArray(idxPhi.incoming) ? resolveLengthDef(lenReg) : null;
      if (!lenDef && idxPhi && Array.isArray(idxPhi.incoming)) {
        // Fallback: if `lenReg` is a computed bound (e.g. `Math.max(arr.length - t, 0)`
        // or a sliced arity parameter `t`), bind to a loop-invariant array/string
        // indexed inside the loop body via `arr[idx]` or `arr[offset + idx]`.
        // Runtime enforces `arr.length >= maxLen` + full materialization so
        // termination remains structurally bounded by an existing concrete cell (D14).
        const bodyBlocks = collectNaturalLoopBlocks();
        const bodyDefs = new Set();
        for (const lb of bodyBlocks) {
          const b = cfg.blocks.get(lb);
          if (!b) continue;
          for (let ii = 0; ii < b.instructions.length; ii++) {
            const ins = b.instructions[ii];
            if (ins && ins.dest != null) bodyDefs.add(ins.dest);
          }
        }
        const keyUsesIdx = (kr) => {
          if (!kr) return false;
          if (kr === idxReg || unwrapTestVal(kr) === idxReg) return true;
          const kd = defs.get(kr);
          if (kd && kd.op === OP.BIN_OP && kd.operator === '+') {
            return kd.left === idxReg || kd.right === idxReg ||
              unwrapTestVal(kd.left) === idxReg || unwrapTestVal(kd.right) === idxReg;
          }
          return false;
        };
        let foundArr = null;
        for (const lb of bodyBlocks) {
          const b = cfg.blocks.get(lb);
          if (!b) continue;
          for (let ii = 0; ii < b.instructions.length; ii++) {
            const ins = b.instructions[ii];
            if (ins && ins.op === OP.GET_INDEX && ins.object &&
                !bodyDefs.has(ins.object) && keyUsesIdx(ins.key)) {
              foundArr = ins.object;
              break;
            }
          }
          if (foundArr) break;
        }
        if (foundArr) {
          lenDef = { object: foundArr, requireArrLenGeBound: true };
        }
      }
      if (lenDef) {
        let backStepOk = false;
        let sawBack = false;
        for (const inc of idxPhi.incoming) {
          if (!bPreds.has(inc.pred)) continue;
          sawBack = true;
          if (isExactStepByOne(inc.value, idxReg, '+')) {
            backStepOk = true;
            if (inc.value !== idxReg) {
              if (!extraNoMergeRegs) extraNoMergeRegs = [];
              extraNoMergeRegs.push(inc.value);
            }
            continue;
          }
          backStepOk = false;
          break;
        }
        if (sawBack && backStepOk) {
          matchedMeta = {
            idxReg,
            lenReg,
            arrReg: lenDef.object,
            countDown: false,
            requireArrLenGeBound: !!lenDef.requireArrLenGeBound,
          };
        }
      }
    }

    // Case B: count-down (`idx >= 0`, `idx > 0`, `0 <= idx`, `0 < idx`, `idx !== 0`,
    // or truthiness `while (idx--)` / `while (--idx)` / `while (idx)`) where
    // `idx` starts at `arr.length` or `arr.length - 1` and decrements by `- 1`.
    if (!matchedMeta) {
      let idxReg = null;
      if (condDef && condDef.op === OP.BIN_OP &&
          (condDef.operator === '>=' || condDef.operator === '>' ||
           condDef.operator === '<=' || condDef.operator === '<' ||
           condDef.operator === '!==' || condDef.operator === '!=')) {
        const lConst = defs.get(condDef.left);
        const rConst = defs.get(condDef.right);
        if ((condDef.operator === '>=' || condDef.operator === '>' ||
             condDef.operator === '!==' || condDef.operator === '!=') &&
            rConst && rConst.op === OP.CONST && rConst.value === 0) {
          idxReg = unwrapTestVal(condDef.left);
        } else if ((condDef.operator === '<=' || condDef.operator === '<' ||
             condDef.operator === '!==' || condDef.operator === '!=') &&
            lConst && lConst.op === OP.CONST && lConst.value === 0) {
          idxReg = unwrapTestVal(condDef.right);
        }
      } else {
        const cand = unwrapTestVal(term.cond);
        if (cand && findHeaderPhi(cand)) idxReg = cand;
      }
      const idxPhi = idxReg ? findHeaderPhi(idxReg) : null;
      if (idxPhi && Array.isArray(idxPhi.incoming)) {
        let backDecOk = false;
        let sawBack = false;
        let initLenReg = null;
        let initLenDef = null;
        let allInitOk = true;
        extraNoMergeRegs = null;
        for (const inc of idxPhi.incoming) {
          if (bPreds.has(inc.pred)) {
            sawBack = true;
            if (isExactStepByOne(inc.value, idxReg, '-')) {
              backDecOk = true;
              if (inc.value !== idxReg) {
                if (!extraNoMergeRegs) extraNoMergeRegs = [];
                extraNoMergeRegs.push(inc.value);
              }
            } else {
              backDecOk = false;
              break;
            }
          } else {
            let candLenReg = inc.value;
            let ld = resolveLengthDef(candLenReg);
            if (!ld) {
              const initDef = defs.get(inc.value);
              const r1 = initDef && initDef.op === OP.BIN_OP && initDef.operator === '-'
                ? defs.get(initDef.right) : null;
              if (initDef && initDef.op === OP.BIN_OP && initDef.operator === '-' &&
                  r1 && r1.op === OP.CONST && r1.value === 1) {
                candLenReg = initDef.left;
                ld = resolveLengthDef(candLenReg);
              }
            }
            if (!ld) { allInitOk = false; break; }
            if (initLenReg === null) { initLenReg = candLenReg; initLenDef = ld; }
            else if (initLenReg !== candLenReg) { allInitOk = false; break; }
          }
        }
        if (sawBack && backDecOk && allInitOk && initLenDef) {
          matchedMeta = { idxReg, lenReg: initLenReg, arrReg: initLenDef.object, countDown: true };
        }
      }
    }

    if (matchedMeta) {
      exactArrLoops.set(bid, matchedMeta);
      // Keep `lenReg` and `arrReg` live AND `idxReg` unmerged ONLY on blocks
      // inside this natural loop (reverse-BFS from `bPreds` stopping at `bid`)
      // so inner `if/else` diamonds don't collapse `idx` into `OneOf` before
      // the back-edge, without polluting liveness or merging in unrelated blocks.
      const loopBlocks = new Set([bid]);
      const q = Array.from(bPreds);
      while (q.length > 0) {
        const cur = q.pop();
        if (loopBlocks.has(cur)) continue;
        loopBlocks.add(cur);
        const cb = cfg.blocks.get(cur);
        if (cb && cb.preds) {
          for (let pi = 0; pi < cb.preds.length; pi++) {
            const p = cb.preds[pi];
            if (!loopBlocks.has(p)) q.push(p);
          }
        }
      }
      for (const lb of loopBlocks) {
        const lset = liveAfterPhis.get(lb);
        if (lset) { lset.add(matchedMeta.lenReg); lset.add(matchedMeta.arrReg); }
        let nm = loopNoMergeRegs.get(lb);
        if (!nm) { nm = new Map(); loopNoMergeRegs.set(lb, nm); }
        nm.set(matchedMeta.idxReg, matchedMeta.lenReg);
        if (extraNoMergeRegs) {
          for (let ei = 0; ei < extraNoMergeRegs.length; ei++) {
            nm.set(extraNoMergeRegs[ei], matchedMeta.lenReg);
          }
        }
      }
    }
  }
  return { exactArrLoops, loopNoMergeRegs };
}

// D6: 5-layer reachability cascade for OP.BRANCH terminators. Every check goes
// through all 5 layers in order, stopping at the first layer that can decide.
async function handleBranchTerminator(module, cfg, blockId, inState, state, term, defs, ctx, enqueue) {
  const varPath = state.path;
  const cond = D.getReg(state, term.cond);
  // Layer 2 (constant fold): concrete truthiness decides
  // the branch unambiguously.
  const truthy = D.truthiness(cond);
  if (truthy === true) {
    let nextState = state;
    const condDef = defs && term.cond != null ? defs.get(term.cond) : null;
    const mayStampBounds = !!(
      (cond && (cond.kind === D.V.INTERVAL ||
        (cond.kind === D.V.CONCRETE && typeof cond.value === 'number') ||
        (cond.kind === D.V.ONE_OF && Array.isArray(cond.values) && cond.values.some(x => typeof x === 'number')))) ||
      (condDef && condDef.op === OP.BIN_OP &&
        (condDef.operator === '<' || condDef.operator === '<=' ||
         condDef.operator === '>' || condDef.operator === '>='))
    );
    if (mayStampBounds) {
      const effFromT = (inState._fromBlock && inState._fromBlock !== '__backedge__') ? inState._fromBlock : null;
      const refT = refineForBranch(state, term.cond, defs, true, ctx.typeDB, effFromT, cfg.blocks, blockId, ctx);
      if (refT && !refinementContradicts(state, refT)) nextState = refT;
    }
    enqueue(term.trueTarget, nextState, blockId);
    return;
  }
  if (truthy === false) {
    enqueue(term.falseTarget, state, blockId);
    return;
  }

  // Build the per-edge `path` formula: varPath ∧ cond for
  // the true edge, varPath ∧ ¬cond for the false edge.
  const condForm = (cond && cond.formula && !cond.formula.witnessOnly) ? cond.formula : null;
  let trueEdge = varPath, falseEdge = varPath;
  if (condForm) {
    const boolCond = SMT.toBoolFormula(condForm);
    trueEdge = varPath ? SMT.mkAnd(varPath, boolCond) : boolCond;
    const negCond = SMT.mkNot(condForm);
    falseEdge = varPath ? SMT.mkAnd(varPath, negCond) : negCond;
  }
  const isFormulaFalse = (f) => !!(f && f.value && f.value.kind === 'bool' && f.value.val === false);
  const isFormulaTrue = (f) => !!(f && f.value && f.value.kind === 'bool' && f.value.val === true);
  if (isFormulaTrue(trueEdge)) trueEdge = null;
  if (isFormulaTrue(falseEdge)) falseEdge = null;

  // Layers 3 + 4 (value-set refutation + path-sensitive
  // propagation): refineEq/refineNeq on the branch
  // operand when one side is a literal. Collapses
  // contradictory sides to Bottom.
  const effFrom = (inState._fromBlock && inState._fromBlock !== '__backedge__') ? inState._fromBlock : null;
  const trueState = refineForBranch(state, term.cond, defs, true, ctx.typeDB, effFrom, cfg.blocks, blockId, ctx);
  const falseState = refineForBranch(state, term.cond, defs, false, ctx.typeDB, effFrom, cfg.blocks, blockId, ctx);
  // A refinement may have strengthened the edge's path with a
  // constraint the condition value itself carries no formula for
  // (membership in a concrete allowlist).
  if (trueState.path && trueState.path !== varPath) {
    trueEdge = condForm ? SMT.mkAnd(trueState.path, condForm) : trueState.path;
    if (isFormulaTrue(trueEdge)) trueEdge = null;
  }
  if (falseState.path && falseState.path !== varPath) {
    falseEdge = condForm ? SMT.mkAnd(falseState.path, SMT.mkNot(condForm)) : falseState.path;
    if (isFormulaTrue(falseEdge)) falseEdge = null;
  }
  if (condForm || trueState.path !== varPath || falseState.path !== varPath) {
    ctx.epochs.pathObs = (ctx.epochs.pathObs || 0) + 1;
    const bts = ctx.frame.branchTestSyms;
    if (bts) {
      if (condForm && condForm.sorts) {
        for (const sn in condForm.sorts) bts.add(sn);
      }
      const addPathDeltaSyms = (p) => {
        if (!p || p === varPath) return;
        const dRes = SMT.extractPathDelta(varPath, p);
        const src = (dRes.ok && dRes.delta) ? dRes.delta : p;
        if (src && src.sorts) {
          for (const sn in src.sorts) bts.add(sn);
        }
      };
      addPathDeltaSyms(trueState.path);
      addPathDeltaSyms(falseState.path);
    }
  }
  const trueFormulaDead = isFormulaFalse(trueEdge);
  const falseFormulaDead = isFormulaFalse(falseEdge);
  const trueRefDead = refinementContradicts(state, trueState);
  const falseRefDead = refinementContradicts(state, falseState);
  let trueDead = trueFormulaDead || trueRefDead;
  let falseDead = falseFormulaDead || falseRefDead;
  let prunedByCallerPath = false;
  if (varPath !== null) {
    if (trueFormulaDead && !trueRefDead && !(condForm && isFormulaFalse(condForm))) prunedByCallerPath = true;
    if (falseFormulaDead && !falseRefDead && !(condForm && isFormulaTrue(condForm))) prunedByCallerPath = true;
  }

  // Layer 5 (SMT): if both sides are still reachable
  // after value-level refinement, ask Z3 whether each
  // edge's `path` is satisfiable. UNSAT edges are dead.
  //
  // Skipped entirely when the consumer has accepted
  // 'smt-skipped' (ctx.solverCheckPathSat is null in
  // that case — the index.js wiring only binds it
  // when smt-skipped is NOT in the accept set).
  // Skipped also when the cond value has no symbolic
  // formula (no SMT representation, so Z3 can't help).
  if ((!trueDead || !falseDead) &&
      condForm &&
      ctx.solverCheckPathSat) {
    const termLoc = (module.sourceMap && term._id != null && module.sourceMap.get(term._id)) ||
      { file: module.name, line: 0, col: 0, pos: 0 };
    if (!trueDead && SMT.hasSym(trueEdge) && !trueEdge.incompatible && !SMT.tryWitnessSat(trueEdge)) {
      const verdict = await ctx.solverCheckPathSat(trueEdge);
      if (verdict === 'unsat') {
        trueDead = true;
        if (varPath !== null) prunedByCallerPath = true;
      } else if (verdict === 'unknown' && ctx.assumptions) {
        ctx.assumptions.raise(
          REASONS.UNSOLVABLE_MATH,
          'Z3 returned unknown on branch true-edge feasibility — kept edge conservatively',
          termLoc
        );
      }
    }
    if (!falseDead && SMT.hasSym(falseEdge) && !falseEdge.incompatible && !SMT.tryWitnessSat(falseEdge)) {
      const verdict = await ctx.solverCheckPathSat(falseEdge);
      if (verdict === 'unsat') {
        falseDead = true;
        if (varPath !== null) prunedByCallerPath = true;
      } else if (verdict === 'unknown' && ctx.assumptions) {
        ctx.assumptions.raise(
          REASONS.UNSOLVABLE_MATH,
          'Z3 returned unknown on branch false-edge feasibility — kept edge conservatively',
          termLoc
        );
      }
    }
  }

  if (prunedByCallerPath) {
    ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
    if (varPath.incompatible || (condForm && condForm.incompatible)) {
      ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
    }
  }
  if (!trueDead) {
    enqueue(term.trueTarget, D.withPath(trueState, trueEdge), blockId);
  }
  if (!falseDead) {
    enqueue(term.falseTarget, D.withPath(falseState, falseEdge), blockId);
  }
}

// Return true iff `def` / `rv` is guaranteed to produce a boolean value
// whose branch refinement can expose predicate post-conditions (`e === '__proto__'`,
// `e !== 'constructor'`, `typeof x === 'string'`, `set.has(x)`, `!cond`, or a
// short-circuit boolean PHI).
function isBoolVal(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.CONCRETE) return typeof v.value === 'boolean';
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
      v.values.every(x => typeof x === 'boolean')) {
    return true;
  }
  if (v.typeName === 'Boolean' || v.typeName === 'boolean') return true;
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
    for (let i = 0; i < v.variants.length; i++) {
      if (!isBoolVal(v.variants[i])) return false;
    }
    return true;
  }
  return false;
}

function isRefinableBoolReturn(rv, def, s, defs) {
  if (!rv || rv.kind === D.V.BOTTOM || rv.kind === D.V.CONCRETE) return false;
  if (isBoolVal(rv)) return true;
  if (!def) return false;
  if (def.op === OP.UN_OP && def.operator === '!') return true;
  if (def.op === OP.BIN_OP) {
    const op = def.operator;
    return op === '===' || op === '!==' || op === '==' || op === '!=' ||
      op === '<' || op === '<=' || op === '>' || op === '>=' ||
      op === 'in' || op === 'instanceof';
  }
  if (def.op === OP.CALL && (def.methodName === 'has' || def.methodName === 'includes' ||
      def.methodName === 'isArray' || def.methodName === 'test' ||
      def.methodName === 'hasOwn' || def.methodName === 'hasOwnProperty')) {
    return true;
  }
  if (def.op === OP.CALL && def.methodName === 'call' && def.thisArg != null &&
      def.args && def.args.length >= 2) {
    const fnVal = s ? D.getReg(s, def.thisArg) : null;
    if (fnVal && fnVal.kind === D.V.BOUND_METHOD &&
        fnVal.ownerType === 'Object' && fnVal.methodName === 'hasOwnProperty') {
      return true;
    }
    const fnDef = defs ? defs.get(def.thisArg) : null;
    if (fnDef && fnDef.op === OP.GET_PROP && fnDef.propName === 'hasOwnProperty') {
      return true;
    }
  }
  if (def.op === OP.PHI && Array.isArray(def.incoming) && def.incoming.length === 2 &&
      D.truthiness(rv) === null) {
    for (let i = 0; i < def.incoming.length; i++) {
      const inc = def.incoming[i];
      if (!inc || inc.value == null) continue;
      const incDef = defs ? defs.get(inc.value) : null;
      const incVal = s ? D.getReg(s, inc.value) : null;
      if (isBoolVal(incVal) ||
          (incDef && incDef.op !== OP.PHI && isRefinableBoolReturn(incVal || D.opaque([], 'Boolean', null), incDef, s, defs))) {
        return true;
      }
    }
  }
  return false;
}

// Collect per-variant exit states, return value, uncaught throws, and
// named variable value sets (`ctx.walk.fnMayBe`) once the CFG worklist reaches fixpoint.
function collectFunctionExitSummary(
  module, fn, cfg, initialState, variantOutStates, variantOutFrom, uncaughtThrowStates, thrownStates, ctx, typeDB, defs
) {
  const isTopFn = !!(module && fn === module.top);
  // Exit state: collect every variant that reached a RETURN
  // terminator. Evaluate each RETURN site's value in its own
  // variant state BEFORE joining exitState so guard-clause
  // early returns (`if (safe) return s; return undefined;`)
  // never have their refined register polluted by other paths.
  const exitVariants = [];
  const exitVariantReturns = [];
  const eachOutState = (list, cb) => {
    if (!list) return;
    for (let i = 0; i < list.length; i++) {
      const entry = list[i];
      if (!entry) continue;
      if (Array.isArray(entry)) {
        for (let j = 0; j < entry.length; j++) if (entry[j]) cb(entry[j], i);
      } else {
        cb(entry, i);
      }
    }
  };
  const isFormulaFalse = (f) => !!(f && f.value && f.value.kind === 'bool' && f.value.val === false);
  const isFormulaTrue = (f) => !!(f && f.value && f.value.kind === 'bool' && f.value.val === true);
  const paramsChanged = (baseS, nextS) => {
    if (!fn.params || fn.params.length === 0) return false;
    for (let pi = 0; pi < fn.params.length; pi++) {
      const pr = fn.params[pi];
      if (D.getReg(nextS, pr) !== D.getReg(baseS, pr)) return true;
    }
    return false;
  };
  let returnValue = null;
  const pushExit = (s, rv) => {
    exitVariants.push(s);
    exitVariantReturns.push(rv);
    if (rv && rv.kind !== D.V.BOTTOM) {
      returnValue = returnValue ? D.join(returnValue, rv, typeDB) : rv;
    }
  };
  const canSplitBoolReturn = !isTopFn && !fn.isAsync && !fn.isGenerator && !!defs;
  for (const [blockId, block] of cfg.blocks) {
    const t = block.terminator;
    if (t && t.op === OP.RETURN) {
      const fromList = variantOutFrom ? variantOutFrom.get(blockId) : null;
      eachOutState(variantOutStates.get(blockId), (s, idx) => {
        const rv = t.value != null
          ? D.getReg(s, t.value)
          : D.concrete(undefined, undefined, null);
        if (canSplitBoolReturn && t.value != null && isRefinableBoolReturn(rv, defs.get(t.value), s, defs)) {
          const varPath = s.path || null;
          const condForm = (rv.formula && !rv.formula.witnessOnly) ? rv.formula : null;
          let tEdge = varPath;
          let fEdge = varPath;
          if (condForm) {
            tEdge = varPath ? SMT.mkAnd(varPath, condForm) : SMT.toBoolFormula(condForm);
            fEdge = varPath ? SMT.mkAnd(varPath, SMT.mkNot(condForm)) : SMT.mkNot(condForm);
          }
          if (isFormulaTrue(tEdge)) tEdge = null;
          if (isFormulaTrue(fEdge)) fEdge = null;
          const rawFrom = (fromList && fromList[idx]) || s._fromBlock || null;
          const effFrom = (rawFrom && rawFrom !== '__backedge__') ? rawFrom : null;
          const ts = refineForBranch(s, t.value, defs, true, typeDB, effFrom, cfg.blocks, blockId, ctx);
          const fs = refineForBranch(s, t.value, defs, false, typeDB, effFrom, cfg.blocks, blockId, ctx);
          if (ts.path && ts.path !== varPath) {
            tEdge = condForm ? SMT.mkAnd(ts.path, condForm) : ts.path;
            if (isFormulaTrue(tEdge)) tEdge = null;
          }
          if (fs.path && fs.path !== varPath) {
            fEdge = condForm ? SMT.mkAnd(fs.path, SMT.mkNot(condForm)) : fs.path;
            if (isFormulaTrue(fEdge)) fEdge = null;
          }
          const tFDead = isFormulaFalse(tEdge);
          const fFDead = isFormulaFalse(fEdge);
          const tRDead = refinementContradicts(s, ts);
          const fRDead = refinementContradicts(s, fs);
          const tDead = tFDead || tRDead;
          const fDead = fFDead || fRDead;
          const splitPrunedByCaller = varPath !== null && (
            (tFDead && !tRDead && !(condForm && isFormulaFalse(condForm))) ||
            (fFDead && !fRDead && !(condForm && isFormulaTrue(condForm)))
          );
          if (splitPrunedByCaller) {
            ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
            if (varPath.incompatible || (condForm && condForm.incompatible)) {
              ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
            }
          }
          if (ctx.frame.branchTestSyms && (condForm || ts.path !== varPath || fs.path !== varPath)) {
            const bts = ctx.frame.branchTestSyms;
            if (condForm && condForm.sorts) {
              for (const sn in condForm.sorts) bts.add(sn);
            }
            const addDelta = (p) => {
              if (!p || p === varPath) return;
              const dRes = SMT.extractPathDelta(varPath, p);
              const src = (dRes.ok && dRes.delta) ? dRes.delta : p;
              if (src && src.sorts) for (const sn in src.sorts) bts.add(sn);
            };
            addDelta(ts.path);
            addDelta(fs.path);
          }
          const refined = (tDead !== fDead) ||
            tEdge !== varPath || fEdge !== varPath ||
            ts.dynIdx !== s.dynIdx || fs.dynIdx !== s.dynIdx ||
            paramsChanged(s, ts) || paramsChanged(s, fs);
          if (refined && (!tDead || !fDead)) {
            const loc = (rv.provenance && rv.provenance[0]) || null;
            const strictBool = isBoolVal(rv);
            if (!tDead) {
              let tv;
              if (strictBool) {
                tv = D.concrete(true, 'boolean', loc, rv.labels);
                if (rv.assumptionIds && rv.assumptionIds.length > 0) tv = D.withAssumptionIds(tv, rv.assumptionIds);
              } else {
                const nt = D.getReg(ts, t.value);
                tv = (nt && nt.kind !== D.V.BOTTOM) ? nt : D.concrete(true, 'boolean', loc, rv.labels);
              }
              pushExit(D.withPath(ts, tEdge), tv);
            }
            if (!fDead) {
              let fv;
              if (strictBool) {
                fv = D.concrete(false, 'boolean', loc, rv.labels);
                if (rv.assumptionIds && rv.assumptionIds.length > 0) fv = D.withAssumptionIds(fv, rv.assumptionIds);
              } else {
                const nf = D.getReg(fs, t.value);
                fv = (nf && nf.kind !== D.V.BOTTOM) ? nf : D.concrete(false, 'boolean', loc, rv.labels);
              }
              pushExit(D.withPath(fs, fEdge), fv);
            }
            return;
          }
        }
        // ECMA-262 §13.5.3: `typeof x` returns one of at most 8 finite type-tag
        // strings. When a helper returns `typeof expr` with a multi-tag `OneOf`
        // and narrowing `expr` by each tag refines a parameter or `dynIdx` entry,
        // emit discriminated exit splits so callers branching on `getType() === "object"`
        // observe the narrowed type on each branch.
        if (canSplitBoolReturn && t.value != null &&
            rv && rv.kind === D.V.ONE_OF && rv.typeName === 'string' &&
            Array.isArray(rv.values) && rv.values.length >= 2) {
          const tDef = defs.get(t.value);
          if (tDef && tDef.op === OP.UN_OP && tDef.operator === 'typeof' && tDef.operand != null) {
            const innerReg = tDef.operand;
            const innerVal = D.getReg(s, innerReg);
            if (innerVal && innerVal.kind !== D.V.BOTTOM) {
              const loc = (rv.provenance && rv.provenance[0]) || null;
              const tagSplits = [];
              let anyRefined = false;
              for (let ti = 0; ti < rv.values.length; ti++) {
                const tag = rv.values[ti];
                if (typeof tag !== 'string') continue;
                const narrowed = D.refineByType(innerVal, tag, typeDB);
                if (!narrowed || narrowed.kind === D.V.BOTTOM) continue;
                let stTag = s;
                if (narrowed !== innerVal) {
                  stTag = D.setReg(stTag, innerReg, narrowed);
                  stTag = refineClosureCellIfRead(stTag, defs, innerReg, narrowed);
                }
                if (stTag.dynIdx !== s.dynIdx || paramsChanged(s, stTag)) anyRefined = true;
                let tv = D.concrete(tag, 'string', loc, rv.labels);
                if (rv.assumptionIds && rv.assumptionIds.length > 0) tv = D.withAssumptionIds(tv, rv.assumptionIds);
                tagSplits.push({ st: stTag, val: tv });
              }
              if (anyRefined && tagSplits.length >= 1) {
                for (let si = 0; si < tagSplits.length; si++) {
                  pushExit(tagSplits[si].st, tagSplits[si].val);
                }
                return;
              }
            }
          }
        }
        pushExit(s, rv);
      });
    }
  }
  // When every exit variant returns a concrete boolean (`true` / `false`),
  // collapse all `true` variants into one and all `false` variants into one so
  // chained predicates (`a || b || c`) always produce at most 2 exit variants.
  // Preserve strict parameter callability separation (`'obj'` vs `'fn'`) on
  // small predicates (`<= 2` params, e.g. `typeof x == 'object' || typeof x == 'function'`)
  // so callable functions and non-callable objects never cross-contaminate.
  if (exitVariants.length > 2) {
    let allBoolConc = true;
    for (let i = 0; i < exitVariantReturns.length; i++) {
      const r = exitVariantReturns[i];
      if (!(r && r.kind === D.V.CONCRETE && typeof r.value === 'boolean')) {
        allBoolConc = false;
        break;
      }
    }
    if (allBoolConc) {
      let splitParamIdx = -1;
      if (fn && Array.isArray(fn.params) && fn.params.length >= 1 && fn.params.length <= 2) {
        for (let pi = 0; pi < fn.params.length; pi++) {
          if (pi === fn.restParamIndex) continue;
          const pr = fn.params[pi];
          let tObj = false, tFn = false, fObj = false, fFn = false;
          for (let i = 0; i < exitVariants.length; i++) {
            const ct = D.valueCallabilityTag(D.getReg(exitVariants[i], pr), typeDB);
            if (!ct) continue;
            if (exitVariantReturns[i].value === true) {
              if (ct === 'obj') tObj = true;
              else if (ct === 'fn') tFn = true;
            } else {
              if (ct === 'obj') fObj = true;
              else if (ct === 'fn') fFn = true;
            }
          }
          if ((tObj && tFn) || (fObj && fFn)) {
            splitParamIdx = pi;
            break;
          }
        }
      }
      if (splitParamIdx >= 0) {
        const pr = fn.params[splitParamIdx];
        const bucketMap = new Map();
        const buckets = [];
        for (let i = 0; i < exitVariants.length; i++) {
          const bVal = exitVariantReturns[i].value === true ? 'T' : 'F';
          const ct = D.valueCallabilityTag(D.getReg(exitVariants[i], pr), typeDB);
          const bk = bVal + ':' + ct;
          let entry = bucketMap.get(bk);
          if (!entry) {
            entry = { st: exitVariants[i], ret: exitVariantReturns[i] };
            bucketMap.set(bk, entry);
            buckets.push(entry);
          } else {
            entry.st = D.joinStates(entry.st, exitVariants[i], typeDB);
            entry.ret = D.join(entry.ret, exitVariantReturns[i], typeDB);
          }
        }
        exitVariants.length = 0;
        exitVariantReturns.length = 0;
        for (let bi = 0; bi < buckets.length; bi++) {
          exitVariants.push(buckets[bi].st);
          exitVariantReturns.push(buckets[bi].ret);
        }
      } else {
        let tState = null;
        let tRet = null;
        let fState = null;
        let fRet = null;
        for (let i = 0; i < exitVariants.length; i++) {
          if (exitVariantReturns[i].value === true) {
            tState = tState ? D.joinStates(tState, exitVariants[i], typeDB) : exitVariants[i];
            tRet = tRet ? D.join(tRet, exitVariantReturns[i], typeDB) : exitVariantReturns[i];
          } else {
            fState = fState ? D.joinStates(fState, exitVariants[i], typeDB) : exitVariants[i];
            fRet = fRet ? D.join(fRet, exitVariantReturns[i], typeDB) : exitVariantReturns[i];
          }
        }
        exitVariants.length = 0;
        exitVariantReturns.length = 0;
        if (tState) { exitVariants.push(tState); exitVariantReturns.push(tRet); }
        if (fState) { exitVariants.push(fState); exitVariantReturns.push(fRet); }
      }
    }
  }
  // If the function has no explicit Return-terminated block
  // (void function), fall back to the exit block's variants.
  if (exitVariants.length === 0) {
    eachOutState(variantOutStates.get(cfg.exit), (s) => {
      exitVariants.push(s);
      exitVariantReturns.push(D.concrete(undefined, undefined, null));
    });
  }
  let exitLiveRegs = null;
  if (!isTopFn && exitVariants.length > 1) {
    if (fn._exitLiveRegs !== undefined) {
      exitLiveRegs = fn._exitLiveRegs;
    } else {
      const s = new Set();
      if (fn._finalSlotRegs) {
        for (const sk in fn._finalSlotRegs) {
          if (fn._finalSlotRegs[sk] != null) s.add(fn._finalSlotRegs[sk]);
        }
      }
      if (fn.returns) {
        for (let ri = 0; ri < fn.returns.length; ri++) {
          if (fn.returns[ri] != null) s.add(fn.returns[ri]);
        }
      }
      if (fn.params) {
        for (let pi = 0; pi < fn.params.length; pi++) {
          if (typeof fn.params[pi] === 'string') s.add(fn.params[pi]);
        }
      }
      if (fn.name && fn._finalScope) {
        for (const vn in fn._finalScope) {
          if (fn._finalScope[vn] != null) s.add(fn._finalScope[vn]);
        }
      }
      fn._exitLiveRegs = s;
      exitLiveRegs = s;
    }
  }
  let exitState = null;
  for (const s of exitVariants) {
    exitState = exitState ? D.joinStates(exitState, s, typeDB, exitLiveRegs) : s;
  }
  if (!exitState) exitState = initialState;

  // Uncaught throws leaving the function (used by async functions
  // to populate the returned Promise's `rejectionValue` and by
  // callers' enclosing try/catch handlers). Also retain
  // the throwing states' heap overlays (`thrownHeap`) so objects
  // allocated just before `throw` (like `new Error(tainted)`) remain
  // dereferenceable in the caller's exception handler.
  let thrownValue = null;
  let thrownHeap = null;
  const mergeThrownHeap = (h) => {
    if (!h) return;
    if (!thrownHeap) {
      thrownHeap = h;
    } else if (thrownHeap !== h) {
      thrownHeap = D.joinStates(
        D.withHeap(D.createState(), thrownHeap),
        D.withHeap(D.createState(), h),
        typeDB
      ).heap;
    }
  };
  let hasThrownPathSample = false;
  let thrownPath = null;
  const recordThrownPath = (p) => {
    if (!hasThrownPathSample) {
      hasThrownPathSample = true;
      thrownPath = p || null;
    } else {
      thrownPath = D.joinPaths(thrownPath, p || null);
    }
  };
  for (const [blockId, block] of cfg.blocks) {
    const t = block.terminator;
    if (t && t.op === OP.THROW && t.value != null) {
      eachOutState(variantOutStates.get(blockId), (s) => {
        const tv = D.getReg(s, t.value);
        if (tv && tv.kind !== D.V.BOTTOM) {
          thrownValue = thrownValue ? D.join(thrownValue, tv, typeDB) : tv;
          mergeThrownHeap(s.heap);
        }
        recordThrownPath(s.path);
        thrownStates.push(s);
      });
    }
  }
  for (const s of uncaughtThrowStates) {
    if (!s) continue;
    const pt = D.pendingThrown(s);
    const tv = pt || D.opaque([], 'Error', null);
    thrownValue = thrownValue ? D.join(thrownValue, tv, typeDB) : tv;
    mergeThrownHeap(s.heap);
    recordThrownPath(s.path);
  }
  let mayThrow = false;
  for (const s of exitVariants) {
    if (!s) continue;
    const pt = D.pendingThrown(s);
    if (pt) {
      thrownValue = thrownValue ? D.join(thrownValue, pt, typeDB) : pt;
      mergeThrownHeap(s.heap);
      recordThrownPath(s.path);
    }
    if (D.mayThrow(s)) {
      mayThrow = true;
      if (!pt) recordThrownPath(s.path);
    }
  }
  const alwaysThrows = exitVariants.length === 0 && !!(thrownValue && thrownValue.kind !== D.V.BOTTOM);

  // Record named variable value sets for `trace.mayBe` / `query.valueSetOf`.
  if (fn._finalScope && exitState && exitState.regs) {
    if (!ctx.walk.fnMayBe) ctx.walk.fnMayBe = Object.create(null);
    const prefix = !isTopFn && fn.name ? fn.name + '.' : '';
    for (const varName in fn._finalScope) {
      const reg = fn._finalScope[varName];
      let val = D.getReg(exitState, reg);
      if (!val || val.kind === D.V.BOTTOM) continue;
      if (val.kind === D.V.OBJECT && val.typeName === 'ClosureCell' && val.objId && exitState.heap) {
        const cc = D.overlayGet(exitState.heap, val.objId);
        if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v !== undefined) {
          val = cc.fields.v;
        }
      }
      if (!val || val.kind === D.V.BOTTOM) continue;
      const key = isTopFn ? varName : (prefix ? prefix + varName : null);
      if (!key) continue;
      ctx.walk.fnMayBe[key] = ctx.walk.fnMayBe[key] ? D.join(ctx.walk.fnMayBe[key], val, typeDB) : val;
    }
  }

  if (isTopFn && exitState) ctx.walk.liveTopState = exitState;

  return {
    exitState,
    exitVariants,
    exitVariantReturns,
    returnValue,
    thrownValue,
    thrownHeap,
    thrownPath,
    alwaysThrows,
    mayThrow,
  };
}

const _fnCfgAnalysisCache = new WeakMap();

function getFnCfgAnalysis(fn, cfg) {
  let cached = _fnCfgAnalysisCache.get(fn);
  if (cached && cached.cfg === cfg) return cached;
  const defs = buildDefs(fn);
  const liveAfterPhis = computeBlockLiveIn(fn, defs);
  const { ctrlAfterPhis, ctrlProps, ctrlOrRetRegs, ctrlLengthRegs } = computeControlRelevant(fn, defs);
  fn._ctrlOrRetRegs = ctrlOrRetRegs;
  fn._ctrlProps = ctrlProps;
  let noMergeRegs = null;
  for (const [, blk] of cfg.blocks) {
    if (blk._exactForInIdx && blk._exactForInIdx.idxReg) {
      if (!noMergeRegs) noMergeRegs = new Set();
      noMergeRegs.add(blk._exactForInIdx.idxReg);
    }
  }
  // Reverse postorder so blocks are processed in topological-
  // forward order on the first pass.
  const blockOrder = computeReversePostorder(cfg);

  // Identify loop-header blocks and their back-edge predecessors.
  // A predecessor `P` of block `L` is a back-edge predecessor iff
  // blockOrder(P) >= blockOrder(L) (under the reverse-postorder
  // numbering, forward edges point to strictly-higher-numbered
  // successors, so an equal-or-lower-numbered predecessor is
  // reached from a back edge).
  //
  // backPreds: Map<BlockId, Set<PredBlockId>>
  //
  // At loop headers we MUST widen variants that arrive via a
  // back edge — otherwise every loop iteration produces a new
  // variant with a slightly-different register value, and the
  // fixpoint never terminates in reasonable time (1000-iter
  // loops explode to 1000 variants → ~100s walks). Forward-
  // edge variants (from the loop pre-header) are still kept
  // distinct so cross-register correlation across the merge
  // of pre-loop and post-loop states is preserved.
  const backPreds = new Map();
  for (const [bid, blk] of cfg.blocks) {
    for (const pred of blk.preds || []) {
      const predOrder = blockOrder.get(pred);
      const selfOrder = blockOrder.get(bid);
      if (predOrder == null || selfOrder == null) continue;
      if (predOrder >= selfOrder) {
        if (!backPreds.has(bid)) backPreds.set(bid, new Set());
        backPreds.get(bid).add(pred);
      }
    }
  }
  const { exactArrLoops, loopNoMergeRegs } = detectExactArrayLoops(cfg, backPreds, defs, liveAfterPhis);
  // Map every block inside an exact non-`for-of` `for (k in obj)` natural loop
  // to its innermost enclosing loop's `{ keysReg, idxReg }` metadata so plain
  // 1-CFA allocations inside property-copy/deep-extend loops stay distinct per
  // concrete key `k` without changing heap finiteness.
  const exactForInLoopOfBlock = new Map();
  const exactForInLoopSize = new Map();
  const exactArrLoopOfBlock = new Map();
  const exactArrLoopSize = new Map();
  const collectNaturalLoopBlocks = (headerBid) => {
    const bPreds = backPreds.get(headerBid);
    if (!bPreds || bPreds.size === 0) return null;
    const loopBlocks = new Set([headerBid]);
    const q = Array.from(bPreds);
    while (q.length > 0) {
      const cur = q.pop();
      if (loopBlocks.has(cur)) continue;
      loopBlocks.add(cur);
      const cb = cfg.blocks.get(cur);
      if (cb && cb.preds) {
        for (let pi = 0; pi < cb.preds.length; pi++) {
          const p = cb.preds[pi];
          if (!loopBlocks.has(p)) q.push(p);
        }
      }
    }
    return loopBlocks;
  };
  for (const [bid, blk] of cfg.blocks) {
    if (!blk || !blk._exactForInIdx || blk._exactForInIdx.isForOf) continue;
    const loopBlocks = collectNaturalLoopBlocks(bid);
    if (!loopBlocks) continue;
    const sz = loopBlocks.size;
    for (const lb of loopBlocks) {
      const prevSz = exactForInLoopSize.get(lb);
      if (prevSz == null || sz < prevSz) {
        exactForInLoopSize.set(lb, sz);
        exactForInLoopOfBlock.set(lb, blk._exactForInIdx);
      }
    }
  }
  const shrinkLoopOfBlock = new Map();
  const shrinkLoopSize = new Map();
  const allLoopBlocks = new Set();
  for (const [bid] of backPreds) {
    const loopBlocks = collectNaturalLoopBlocks(bid);
    if (!loopBlocks) continue;
    for (const lb of loopBlocks) allLoopBlocks.add(lb);
    const blk = cfg.blocks.get(bid);
    if (!blk || blk._exactForInIdx || exactArrLoops.has(bid)) continue;
    const sz = loopBlocks.size;
    for (const lb of loopBlocks) {
      const prevSz = shrinkLoopSize.get(lb);
      if (prevSz == null || sz < prevSz) {
        shrinkLoopSize.set(lb, sz);
        shrinkLoopOfBlock.set(lb, bid);
      }
    }
  }
  // Per-loop-header widening thresholds (landmarks) extracted purely from
  // the loop's own exit-branch comparisons against static numeric constants
  // or loop-invariant bound registers. Guarantees finite-height termination
  // (fixed finite sorted set per loop header) while proving exact loop-exit
  // bounds on bounded ascending/descending/break loops in O(1) iterations.
  const CMP_OPS = new Set(['<', '<=', '>', '>=', '===', '!==', '==', '!=']);
  const FLIP_CMP = { '<': '>', '<=': '>=', '>': '<', '>=': '<=', '===': '===', '!==': '!==', '==': '==', '!=': '!=' };
  const addOpLandmarks = (set, op, c) => {
    if (typeof c !== 'number' || !Number.isFinite(c)) return;
    if (op === '<' || op === '>=') {
      set.add(c - 1);
      set.add(c);
    } else if (op === '<=' || op === '>') {
      set.add(c);
      set.add(c + 1);
    } else {
      set.add(c - 1);
      set.add(c);
      set.add(c + 1);
    }
    set.add(0);
  };
  const loopThresholds = new Map(); // hdrBid -> { staticSorted: Map<reg, number[]>, dynBounds: Map<reg, Array<{boundReg, op}>>|null }
  for (const [hdrBid, bPreds] of backPreds) {
    const loopBlocks = collectNaturalLoopBlocks(hdrBid);
    if (!loopBlocks) continue;
    const hdrBlk = cfg.blocks.get(hdrBid);
    if (!hdrBlk) continue;
    const definedInLoop = new Set();
    for (const lb of loopBlocks) {
      const b = cfg.blocks.get(lb);
      if (!b) continue;
      for (let ii = 0; ii < b.instructions.length; ii++) {
        const d = b.instructions[ii].dest;
        if (d != null) definedInLoop.add(d);
      }
    }
    const regToPhi = new Map();
    for (let pi = 0; pi < hdrBlk.instructions.length; pi++) {
      const ins = hdrBlk.instructions[pi];
      if (ins.op !== OP.PHI) break;
      if (ins.dest == null) continue;
      regToPhi.set(ins.dest, ins.dest);
      if (Array.isArray(ins.incoming)) {
        for (let ii = 0; ii < ins.incoming.length; ii++) {
          const inc = ins.incoming[ii];
          if (inc && bPreds.has(inc.pred) && inc.value != null) {
            if (!regToPhi.has(inc.value)) regToPhi.set(inc.value, ins.dest);
          }
        }
      }
    }
    if (regToPhi.size === 0) continue;
    const resolveToPhi = (reg) => {
      if (regToPhi.has(reg)) return regToPhi.get(reg);
      const d = defs.get(reg);
      if (!d) return null;
      if (d.op === OP.UN_OP && d.operator === '+' && regToPhi.has(d.operand)) {
        return regToPhi.get(d.operand);
      }
      if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
        let matched = null;
        for (let ii = 0; ii < d.incoming.length; ii++) {
          const v = d.incoming[ii] && d.incoming[ii].value;
          const vd = v != null ? defs.get(v) : null;
          const base = (vd && vd.op === OP.UN_OP && vd.operator === '+') ? vd.operand : v;
          const phi = regToPhi.get(base);
          if (!phi) return null;
          if (matched === null) matched = phi;
          else if (matched !== phi) return null;
        }
        return matched;
      }
      return null;
    };
    const staticSets = new Map();
    const dynMap = new Map();
    const recordCmp = (phiReg, boundReg, op) => {
      const bDef = defs.get(boundReg);
      if (bDef && bDef.op === OP.CONST && typeof bDef.value === 'number' && Number.isFinite(bDef.value)) {
        let s = staticSets.get(phiReg);
        if (!s) { s = new Set(); staticSets.set(phiReg, s); }
        addOpLandmarks(s, op, bDef.value);
      } else if (!definedInLoop.has(boundReg)) {
        let arr = dynMap.get(phiReg);
        if (!arr) { arr = []; dynMap.set(phiReg, arr); }
        arr.push({ boundReg, op });
      }
    };
    for (const lb of loopBlocks) {
      const b = cfg.blocks.get(lb);
      const term = b && b.terminator;
      if (!term || term.op !== OP.BRANCH || term.cond == null) continue;
      if (loopBlocks.has(term.trueTarget) === loopBlocks.has(term.falseTarget)) continue;
      let condReg = term.cond;
      let condDef = defs.get(condReg);
      for (let hops = 0; hops < 2 && condDef && condDef.op === OP.UN_OP && condDef.operator === '!'; hops++) {
        condReg = condDef.operand;
        condDef = defs.get(condReg);
      }
      if (!condDef || condDef.op !== OP.BIN_OP || !CMP_OPS.has(condDef.operator)) continue;
      const op = condDef.operator;
      const lPhi = resolveToPhi(condDef.left);
      if (lPhi) {
        recordCmp(lPhi, condDef.right, op);
      } else {
        const rPhi = resolveToPhi(condDef.right);
        if (rPhi) recordCmp(rPhi, condDef.left, FLIP_CMP[op] || op);
      }
    }
    if (staticSets.size > 0 || dynMap.size > 0) {
      const staticSorted = new Map();
      for (const [phiReg, set] of staticSets) {
        staticSorted.set(phiReg, Object.freeze(Array.from(set).sort((x, y) => x - y)));
      }
      // Also attach each header PHI's thresholds to its back-edge incoming
      // registers so `latchJoin` blocks feeding `hdrBid` apply the same landmarks.
      for (const [aliasReg, phiReg] of regToPhi) {
        if (aliasReg === phiReg) continue;
        if (staticSorted.has(phiReg) && !staticSorted.has(aliasReg)) {
          staticSorted.set(aliasReg, staticSorted.get(phiReg));
        }
        if (dynMap.has(phiReg) && !dynMap.has(aliasReg)) {
          dynMap.set(aliasReg, dynMap.get(phiReg));
        }
      }
      loopThresholds.set(hdrBid, {
        staticSorted,
        dynBounds: dynMap.size > 0 ? dynMap : null,
      });
    }
  }
  const resolveLoopThresholds = (hdrBid, state) => {
    const spec = loopThresholds.get(hdrBid);
    if (!spec) return null;
    if (!spec.dynBounds) return spec.staticSorted;
    const out = new Map(spec.staticSorted);
    for (const [phiReg, list] of spec.dynBounds) {
      const base = spec.staticSorted.get(phiReg);
      const set = base ? new Set(base) : new Set();
      let added = false;
      for (let i = 0; i < list.length; i++) {
        const { boundReg, op } = list[i];
        const bv = D.getReg(state, boundReg);
        if (!bv) continue;
        if (bv.kind === D.V.CONCRETE && typeof bv.value === 'number' && Number.isFinite(bv.value)) {
          addOpLandmarks(set, op, bv.value);
          added = true;
        } else if (bv.kind === D.V.INTERVAL) {
          if (Number.isFinite(bv.lo)) { addOpLandmarks(set, op, bv.lo); added = true; }
          if (Number.isFinite(bv.hi)) { addOpLandmarks(set, op, bv.hi); added = true; }
        }
      }
      if (added) out.set(phiReg, Array.from(set).sort((x, y) => x - y));
    }
    return out.size > 0 ? out : null;
  };
  const universalArrGuardLoops = new Map(); // hdrBid -> { idxReg, lenReg, arrReg, exitBid }
  const universalGuardLoopOfBlock = new Map(); // blockId -> hdrBid[]
  for (const [bid, meta] of exactArrLoops) {
    const loopBlocks = collectNaturalLoopBlocks(bid);
    if (!loopBlocks) continue;
    const sz = loopBlocks.size;
    for (const lb of loopBlocks) {
      const prevSz = exactArrLoopSize.get(lb);
      if (prevSz == null || sz < prevSz) {
        exactArrLoopSize.set(lb, sz);
        exactArrLoopOfBlock.set(lb, meta);
      }
    }
    // Universal array-validation loop candidate:
    //   `for (let i = 0; i < arr.length; ++i) { ... if (!P(arr[i])) return/throw; }`
    // Must count up by +1 from concrete 0, exit solely via `!(i < arr.length)`
    // (`exitBlk.preds` contains only `bid` — no `break` jumps into `exitBid`),
    // and contain no direct property/index mutations on back-edge-reaching blocks.
    if (!meta.countDown) {
      const hdrBlk = cfg.blocks.get(bid);
      const hTerm = hdrBlk && hdrBlk.terminator;
      const exitBid = (hTerm && hTerm.op === OP.BRANCH) ? hTerm.falseTarget : null;
      const exitBlk = exitBid != null ? cfg.blocks.get(exitBid) : null;
      const bPreds = backPreds.get(bid);
      if (exitBlk && Array.isArray(exitBlk.preds) && exitBlk.preds.length === 1 &&
          exitBlk.preds[0] === bid && bPreds && bPreds.size > 0) {
        const idxPhi = defs.get(meta.idxReg);
        const isOneConst = (r) => {
          const c = defs.get(r);
          return !!(c && c.op === OP.CONST && (c.value === 1 || c.value === 1n));
        };
        const isIdxOrUnaryPlus = (r) => {
          if (r === meta.idxReg) return true;
          const u = defs.get(r);
          return !!(u && u.op === OP.UN_OP && u.operator === '+' && u.operand === meta.idxReg);
        };
        const isDirectPlusOne = (r) => {
          const b = defs.get(r);
          if (!b || b.op !== OP.BIN_OP || b.operator !== '+') return false;
          return (isIdxOrUnaryPlus(b.left) && isOneConst(b.right)) ||
                 (isIdxOrUnaryPlus(b.right) && isOneConst(b.left));
        };
        const isStrictUnitIncrement = (r) => {
          if (isDirectPlusOne(r)) return true;
          // Handle `++i` / `i++` bigint-vs-number diamond Phi.
          const p = defs.get(r);
          if (!p || p.op !== OP.PHI || !Array.isArray(p.incoming) || p.incoming.length === 0) return false;
          for (let pi = 0; pi < p.incoming.length; pi++) {
            const iv = p.incoming[pi] && p.incoming[pi].value;
            if (!isDirectPlusOne(iv)) return false;
          }
          return true;
        };
        let initZero = !!(idxPhi && idxPhi.op === OP.PHI && Array.isArray(idxPhi.incoming));
        let sawInit = false;
        let sawBack = false;
        if (initZero) {
          for (let ii = 0; ii < idxPhi.incoming.length; ii++) {
            const inc = idxPhi.incoming[ii];
            if (bPreds.has(inc.pred)) {
              sawBack = true;
              if (!isStrictUnitIncrement(inc.value)) { initZero = false; break; }
              continue;
            }
            sawInit = true;
            const iv = defs.get(inc.value);
            if (!(iv && iv.op === OP.CONST && iv.value === 0)) { initZero = false; break; }
          }
        }
        if (initZero && sawInit && sawBack) {
          let noDirectMut = true;
          for (const lb of loopBlocks) {
            const lBlk = cfg.blocks.get(lb);
            const insList = lBlk && lBlk.instructions;
            if (!insList) continue;
            for (let ki = 0; ki < insList.length; ki++) {
              const op = insList[ki].op;
              if (op === OP.SET_PROP || op === OP.SET_INDEX ||
                  op === OP.DELETE_PROP || op === OP.DELETE_INDEX ||
                  op === OP.EVAL) {
                noDirectMut = false;
                break;
              }
            }
            if (!noDirectMut) break;
          }
          if (noDirectMut) {
            universalArrGuardLoops.set(bid, {
              idxReg: meta.idxReg,
              lenReg: meta.lenReg,
              arrReg: meta.arrReg,
              exitBid,
            });
            for (const lb of loopBlocks) {
              let hs = universalGuardLoopOfBlock.get(lb);
              if (!hs) { hs = []; universalGuardLoopOfBlock.set(lb, hs); }
              hs.push(bid);
            }
          }
        }
      }
    }
  }
  // Character-scanner flush-on-match loop detector:
  //   `for (e = start; e < a.length; e++) { switch (a.charCodeAt(e)) { ... default: continue; } s += a.substring(t, e) + r; t = e + 1; }`
  // Strictly verifies:
  //   - `e` starts at `0`, `re.exec(a).index`, or `a.search(re)`, steps strictly `+1`, exits solely at `!(e < a.length)`
  //   - `a` is invariant inside the loop
  //   - `t` starts at `0`, unchanged on skip paths, strictly `e + 1` on every flush path
  //   - `s` unchanged on skip paths, `s [+ a.substring/slice(t, e)] + r` on every flush path
  const charScannerLoops = new Map();       // hdrBid -> metadata
  const charScannerTailSlices = new Map();  // instrId -> { hdrBid, cursorReg }
  const charScannerEdgeMap = new Map();     // "from->to" -> Array<{ hdrBid, kind: 'skip'|'flush', replReg? }>
  const charScannerMatchBlocks = new Map(); // matchDefBid -> Array<{ hdrBid, reReg }>
  const regDefBlock = new Map();
  for (const [rbid, rblk] of cfg.blocks) {
    if (!rblk || !rblk.instructions) continue;
    for (let ii = 0; ii < rblk.instructions.length; ii++) {
      const ins = rblk.instructions[ii];
      if (ins && ins.dest != null) regDefBlock.set(ins.dest, rbid);
    }
  }
  for (const [bid, meta] of exactArrLoops) {
    if (meta.countDown) continue;
    const hdrBlk = cfg.blocks.get(bid);
    const hTerm = hdrBlk && hdrBlk.terminator;
    const exitBid = (hTerm && hTerm.op === OP.BRANCH) ? hTerm.falseTarget : null;
    const exitBlk = exitBid != null ? cfg.blocks.get(exitBid) : null;
    const bPreds = backPreds.get(bid);
    if (!exitBlk || !Array.isArray(exitBlk.preds) || exitBlk.preds.length !== 1 ||
        exitBlk.preds[0] !== bid || !bPreds || bPreds.size === 0) continue;
    // `strReg` must be invariant across the loop (not a header phi).
    const strDef = defs.get(meta.arrReg);
    if (strDef && strDef.op === OP.PHI && regDefBlock.get(meta.arrReg) === bid) continue;

    // Collect loop body blocks.
    const loopBlocks = new Set([bid]);
    const lbWork = Array.from(bPreds);
    while (lbWork.length > 0) {
      const cur = lbWork.pop();
      if (loopBlocks.has(cur)) continue;
      loopBlocks.add(cur);
      const cb = cfg.blocks.get(cur);
      if (cb && cb.preds) {
        for (let pi = 0; pi < cb.preds.length; pi++) {
          if (!loopBlocks.has(cb.preds[pi])) lbWork.push(cb.preds[pi]);
        }
      }
    }

    const isOneC = (r) => {
      const c = defs.get(r);
      return !!(c && c.op === OP.CONST && (c.value === 1 || c.value === 1n));
    };
    const isIdxRef = (r) => {
      if (r === meta.idxReg) return true;
      const u = defs.get(r);
      return !!(u && u.op === OP.UN_OP && u.operator === '+' && u.operand === meta.idxReg);
    };
    const isPlusOne = (r) => {
      const b = defs.get(r);
      if (!b || b.op !== OP.BIN_OP || b.operator !== '+') return false;
      return (isIdxRef(b.left) && isOneC(b.right)) || (isIdxRef(b.right) && isOneC(b.left));
    };
    const isUnitStep = (r) => {
      if (isPlusOne(r)) return true;
      const p = defs.get(r);
      if (!p || p.op !== OP.PHI || !Array.isArray(p.incoming) || p.incoming.length === 0) return false;
      for (let pi = 0; pi < p.incoming.length; pi++) {
        if (!isPlusOne(p.incoming[pi] && p.incoming[pi].value)) return false;
      }
      return true;
    };

    // Check `idxPhi`: strict +1 step on every back-edge, and every forward init
    // is either `0`, `re.exec(str).index`, or `str.search(re)`.
    const idxPhi = defs.get(meta.idxReg);
    if (!idxPhi || idxPhi.op !== OP.PHI || !Array.isArray(idxPhi.incoming)) continue;
    let initKind = null;
    let reReg = null;
    let matchDefBid = null;
    let idxOk = true;
    let sawFwd = false;
    let sawBack = false;
    for (let ii = 0; ii < idxPhi.incoming.length; ii++) {
      const inc = idxPhi.incoming[ii];
      if (bPreds.has(inc.pred)) {
        sawBack = true;
        if (!isUnitStep(inc.value)) { idxOk = false; break; }
        continue;
      }
      sawFwd = true;
      const iv = defs.get(inc.value);
      let k = null;
      let rr = null;
      let mb = null;
      if (iv && iv.op === OP.CONST && iv.value === 0) {
        k = 'zero';
      } else if (iv && iv.op === OP.GET_PROP && iv.propName === 'index' && iv.object != null) {
        const mDef = defs.get(iv.object);
        if (mDef && mDef.op === OP.CALL && mDef.methodName === 'exec' &&
            mDef.thisArg != null && Array.isArray(mDef.args) &&
            mDef.args.length === 1 && mDef.args[0] === meta.arrReg) {
          k = 'regexExec';
          rr = mDef.thisArg;
          mb = regDefBlock.get(iv.object) || null;
        }
      } else if (iv && iv.op === OP.CALL && iv.methodName === 'search' &&
          iv.thisArg === meta.arrReg && Array.isArray(iv.args) && iv.args.length === 1) {
        k = 'regexSearch';
        rr = iv.args[0];
        mb = regDefBlock.get(inc.value) || null;
      }
      if (!k) { idxOk = false; break; }
      if (initKind === null) { initKind = k; reReg = rr; matchDefBid = mb; }
      else if (initKind !== k || reReg !== rr) { idxOk = false; break; }
    }
    if (!idxOk || !sawFwd || !sawBack || !initKind) continue;

    // Locate the character inspection instruction `str.charCodeAt/codePointAt/charAt/at(idx)` or `str[idx]`.
    let charReg = null;
    for (const lb of loopBlocks) {
      const lBlk = cfg.blocks.get(lb);
      if (!lBlk || !lBlk.instructions) continue;
      for (let ii = 0; ii < lBlk.instructions.length; ii++) {
        const ins = lBlk.instructions[ii];
        if (!ins || ins.dest == null) continue;
        if (ins.op === OP.CALL && ins.thisArg === meta.arrReg &&
            (ins.methodName === 'charCodeAt' || ins.methodName === 'codePointAt' ||
             ins.methodName === 'charAt' || ins.methodName === 'at') &&
            Array.isArray(ins.args) && ins.args.length === 1 && ins.args[0] === meta.idxReg) {
          charReg = ins.dest;
          break;
        }
        if (ins.op === OP.GET_INDEX && ins.object === meta.arrReg && ins.index === meta.idxReg) {
          charReg = ins.dest;
          break;
        }
      }
      if (charReg) break;
    }
    if (!charReg) continue;

    // Gather header phis for candidate cursor `t` (init === 0) and accumulator `s`.
    const hdrPhis = [];
    for (let ii = 0; ii < hdrBlk.instructions.length; ii++) {
      const ins = hdrBlk.instructions[ii];
      if (ins.op === OP.PHI && ins.dest !== meta.idxReg) hdrPhis.push(ins);
    }
    const zeroInitPhis = [];
    for (let pi = 0; pi < hdrPhis.length; pi++) {
      const p = hdrPhis[pi];
      let allZero = true;
      let hadFwd = false;
      for (let ii = 0; ii < p.incoming.length; ii++) {
        const inc = p.incoming[ii];
        if (bPreds.has(inc.pred)) continue;
        hadFwd = true;
        const iv = defs.get(inc.value);
        if (!(iv && iv.op === OP.CONST && iv.value === 0)) { allZero = false; break; }
      }
      if (allZero && hadFwd) zeroInitPhis.push(p);
    }
    if (zeroInitPhis.length === 0) continue;

    let matchedScanner = null;
    for (let ci = 0; ci < zeroInitPhis.length && !matchedScanner; ci++) {
      const cursorPhi = zeroInitPhis[ci];
      const isTailSliceCall = (r) => {
        const d = defs.get(r);
        return !!(d && d.op === OP.CALL && d.thisArg === meta.arrReg &&
          (d.methodName === 'substring' || d.methodName === 'slice') &&
          Array.isArray(d.args) && d.args.length === 2 &&
          d.args[0] === cursorPhi.dest && d.args[1] === meta.idxReg);
      };
      for (let ai = 0; ai < hdrPhis.length && !matchedScanner; ai++) {
        const accPhi = hdrPhis[ai];
        if (accPhi === cursorPhi) continue;
        let initAccReg = null;
        let accFwdOk = true;
        for (let ii = 0; ii < accPhi.incoming.length; ii++) {
          const inc = accPhi.incoming[ii];
          if (bPreds.has(inc.pred)) continue;
          if (initAccReg === null) initAccReg = inc.value;
          else if (initAccReg !== inc.value) { accFwdOk = false; break; }
        }
        if (!accFwdOk || initAccReg == null) continue;

        const isPrefixAcc = (r) => {
          if (r === accPhi.dest) return true;
          const d = defs.get(r);
          if (!d) return false;
          if (d.op === OP.BIN_OP && d.operator === '+' && d.left === accPhi.dest && isTailSliceCall(d.right)) {
            return true;
          }
          if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
            for (let ki = 0; ki < d.incoming.length; ki++) {
              const iv = d.incoming[ki] && d.incoming[ki].value;
              if (iv === accPhi.dest) continue;
              const id = defs.get(iv);
              if (id && id.op === OP.BIN_OP && id.operator === '+' &&
                  id.left === accPhi.dest && isTailSliceCall(id.right)) continue;
              return false;
            }
            return true;
          }
          return false;
        };

        const extractFlushRepl = (r) => {
          const d = defs.get(r);
          if (!d || d.op !== OP.BIN_OP || d.operator !== '+') return null;
          if (isPrefixAcc(d.left)) return d.right;
          if (d.left === accPhi.dest) {
            const rd = defs.get(d.right);
            if (rd && rd.op === OP.BIN_OP && rd.operator === '+' && isTailSliceCall(rd.left)) {
              return rd.right;
            }
          }
          return null;
        };

        // Decompose back-edge (acc, cursor) phi merges into elementary skip / flush edges.
        const skipEdges = [];
        const flushEdges = [];
        const work = [];
        const seenState = new Set();
        let validPair = true;
        for (const bp of bPreds) {
          let aIn = null;
          let cIn = null;
          for (let ii = 0; ii < accPhi.incoming.length; ii++) {
            if (accPhi.incoming[ii].pred === bp) { aIn = accPhi.incoming[ii].value; break; }
          }
          for (let ii = 0; ii < cursorPhi.incoming.length; ii++) {
            if (cursorPhi.incoming[ii].pred === bp) { cIn = cursorPhi.incoming[ii].value; break; }
          }
          if (aIn == null || cIn == null) { validPair = false; break; }
          work.push({ accReg: aIn, curReg: cIn, fromBid: bp, toBid: bid });
        }
        while (validPair && work.length > 0) {
          const item = work.pop();
          const sk = item.accReg + '|' + item.curReg + '|' + item.fromBid + '|' + item.toBid;
          if (seenState.has(sk)) continue;
          seenState.add(sk);
          if (item.accReg === accPhi.dest && item.curReg === cursorPhi.dest) {
            skipEdges.push({ fromBid: item.fromBid, toBid: item.toBid });
            continue;
          }
          const replReg = isPlusOne(item.curReg) ? extractFlushRepl(item.accReg) : null;
          if (replReg != null) {
            flushEdges.push({ fromBid: item.fromBid, toBid: item.toBid, replReg });
            continue;
          }
          const aDef = defs.get(item.accReg);
          const cDef = defs.get(item.curReg);
          const aBlk = regDefBlock.get(item.accReg);
          const cBlk = regDefBlock.get(item.curReg);
          if (aDef && aDef.op === OP.PHI && aBlk && loopBlocks.has(aBlk) && aBlk !== bid &&
              cDef && cDef.op === OP.PHI && cBlk === aBlk) {
            const cMap = new Map();
            for (let ki = 0; ki < cDef.incoming.length; ki++) {
              cMap.set(cDef.incoming[ki].pred, cDef.incoming[ki].value);
            }
            for (let ki = 0; ki < aDef.incoming.length; ki++) {
              const pred = aDef.incoming[ki].pred;
              const cv = cMap.get(pred);
              if (cv == null) { validPair = false; break; }
              work.push({ accReg: aDef.incoming[ki].value, curReg: cv, fromBid: pred, toBid: aBlk });
            }
            continue;
          }
          validPair = false;
        }
        if (validPair && flushEdges.length > 0) {
          matchedScanner = {
            hdrBid: bid,
            exitBid,
            strReg: meta.arrReg,
            idxReg: meta.idxReg,
            charReg,
            accReg: accPhi.dest,
            cursorReg: cursorPhi.dest,
            initAccReg,
            initKind,
            reReg,
            matchDefBid,
            skipEdges,
            flushEdges,
          };
        }
      }
    }
    if (!matchedScanner) continue;
    charScannerLoops.set(bid, matchedScanner);

    // Keep `charReg` live in every intermediate skip block so branch-refined
    // char-exclusion facts survive into the skip edge.
    for (let si = 0; si < matchedScanner.skipEdges.length; si++) {
      const se = matchedScanner.skipEdges[si];
      const curLive = liveAfterPhis.get(se.fromBid);
      if (curLive && !curLive.has(matchedScanner.charReg)) {
        const nextLive = new Set(curLive);
        nextLive.add(matchedScanner.charReg);
        liveAfterPhis.set(se.fromBid, nextLive);
      }
      const ek = se.fromBid + '->' + se.toBid;
      let list = charScannerEdgeMap.get(ek);
      if (!list) { list = []; charScannerEdgeMap.set(ek, list); }
      list.push({ hdrBid: bid, kind: 'skip' });
    }
    for (let fi = 0; fi < matchedScanner.flushEdges.length; fi++) {
      const fe = matchedScanner.flushEdges[fi];
      const ek = fe.fromBid + '->' + fe.toBid;
      let list = charScannerEdgeMap.get(ek);
      if (!list) { list = []; charScannerEdgeMap.set(ek, list); }
      list.push({ hdrBid: bid, kind: 'flush', replReg: fe.replReg });
    }
    if (matchedScanner.matchDefBid && matchedScanner.reReg) {
      let ml = charScannerMatchBlocks.get(matchedScanner.matchDefBid);
      if (!ml) { ml = []; charScannerMatchBlocks.set(matchedScanner.matchDefBid, ml); }
      ml.push({ hdrBid: bid, reReg: matchedScanner.reReg });
    }
    // Locate post-exit tail slice calls `str.substring(t, e)` / `str.slice(t, e)`
    // / `str.substring(t)` / `str.slice(t)` reachable from `exitBid`.
    const postVisited = new Set();
    const postWork = [exitBid];
    while (postWork.length > 0) {
      const pb = postWork.pop();
      if (postVisited.has(pb) || loopBlocks.has(pb)) continue;
      postVisited.add(pb);
      const pBlk = cfg.blocks.get(pb);
      if (!pBlk) continue;
      if (pBlk.instructions) {
        for (let ii = 0; ii < pBlk.instructions.length; ii++) {
          const ins = pBlk.instructions[ii];
          if (ins && ins.op === OP.CALL && ins.thisArg === matchedScanner.strReg &&
              (ins.methodName === 'substring' || ins.methodName === 'slice') &&
              Array.isArray(ins.args) && ins.args.length >= 1 &&
              ins.args[0] === matchedScanner.cursorReg &&
              (ins.args.length === 1 || ins.args[1] === matchedScanner.idxReg)) {
            charScannerTailSlices.set(ins._id, { hdrBid: bid, cursorReg: matchedScanner.cursorReg });
          }
        }
      }
      if (pBlk.succs) {
        for (let si = 0; si < pBlk.succs.length; si++) postWork.push(pBlk.succs[si]);
      }
    }
  }
  // Identify pure latch blocks: Phi-only (or empty) blocks whose unconditional
  // jump chain leads directly into a loop back-edge `cur -> hdr`. At runtime,
  // whenever `hdr` is not executing an exact finite `for-in`/`exactArrLoop` step,
  // joining all arrivals at the latch before jumping to `hdr` prevents N-way
  // redundant back-edge re-walks without losing any precision.
  const isPureLatchBlock = (b) => {
    const ins = b && b.instructions;
    if (!ins) return true;
    for (let ii = 0; ii < ins.length; ii++) {
      const op = ins[ii].op;
      if (op !== OP.PHI && op !== OP.CONST && op !== OP.COPY && op !== OP.UN_OP && op !== OP.BIN_OP) {
        return false;
      }
    }
    return true;
  };
  const pureBackEdgeLatches = new Map(); // latchBid -> hdrBid
  {
    let changed = true;
    while (changed) {
      changed = false;
      for (const [bid, blk] of cfg.blocks) {
        if (pureBackEdgeLatches.has(bid)) continue;
        if (!blk || !blk.preds || blk.preds.length === 0) continue;
        if (!isPureLatchBlock(blk)) continue;
        const term = blk.terminator;
        if (!term) continue;
        let succs = null;
        if (term.op === OP.JUMP && term.target != null) {
          succs = [term.target];
        } else if (term.op === OP.BRANCH && term.trueTarget != null && term.falseTarget != null) {
          succs = [term.trueTarget, term.falseTarget];
        } else {
          continue;
        }
        let targetHdr = null;
        let allToSameHdr = true;
        for (let si = 0; si < succs.length; si++) {
          const next = succs[si];
          let h = null;
          if (backPreds.has(next) && backPreds.get(next).has(bid)) {
            h = next;
          } else if (pureBackEdgeLatches.has(next)) {
            h = pureBackEdgeLatches.get(next);
          }
          if (h === null || (targetHdr !== null && targetHdr !== h)) {
            allToSameHdr = false;
            break;
          }
          targetHdr = h;
        }
        if (allToSameHdr && targetHdr !== null) {
          pureBackEdgeLatches.set(bid, targetHdr);
          changed = true;
        }
      }
    }
  }
  const singleUseReadRegs = computeSingleUseReadRegs(cfg, fn);
  cached = {
    cfg,
    defs,
    liveAfterPhis,
    ctrlAfterPhis,
    ctrlProps,
    ctrlLengthRegs,
    noMergeRegs,
    blockOrder,
    backPreds,
    exactArrLoops,
    loopNoMergeRegs,
    exactForInLoopOfBlock,
    exactArrLoopOfBlock,
    shrinkLoopOfBlock,
    universalArrGuardLoops,
    universalGuardLoopOfBlock,
    charScannerLoops,
    charScannerTailSlices,
    charScannerEdgeMap,
    charScannerMatchBlocks,
    pureBackEdgeLatches,
    singleUseReadRegs,
    allLoopBlocks,
    resolveLoopThresholds,
  };
  _fnCfgAnalysisCache.set(fn, cached);
  return cached;
}

async function _analyseFunctionBody(module, fn, cfg, initialState, ctx) {
  const typeDB = ctx && ctx.typeDB;

  // Per-block in-state: each block holds a list of variants
  // merged from its predecessors. Equivalent shapes collapse;
  // distinct shapes stay separate so cross-register correlation
  // survives join points.
  const blockVariants = new Map();       // BlockId → Variant[]
  const takenEdges = new Set();          // `${pred}\0${target}` for executed CFG edges
  // Per-(block, variantIdx) out-state: the state produced after
  // running the block's instructions against that variant's
  // in-state. Used to resolve phis for successors and to collect
  // per-variant exit states for RETURN terminators.
  const variantOutStates = new Map();    // BlockId → Array<State>
  const variantOutFrom = new Map();      // BlockId → Array<BlockId | null>
  const shrinkLoopStates = new Map();    // HeaderBlockId -> { locked, cands }
  const exactArrInitLens = new Map();    // HeaderBlockId -> Map<objId | '__str__' | '__deferred__', number | true>
  const recordExactArrEntryLen = (hdrBid, arrVal, heap) => {
    let m = exactArrInitLens.get(hdrBid);
    if (!m) { m = new Map(); exactArrInitLens.set(hdrBid, m); }
    if (!arrVal || arrVal.kind === D.V.BOTTOM) {
      m.set('__deferred__', true);
      return;
    }
    let recorded = false;
    const vs = D.disjunctVariants(arrVal);
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v) continue;
      if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
        const prev = m.get('__str__');
        if (prev === undefined || v.value.length > prev) m.set('__str__', v.value.length);
        recorded = true;
      } else if (v.kind === D.V.OBJECT && v.objId && heap) {
        const ac = D.overlayGet(heap, v.objId);
        const lv = ac && ac.fields && ac.fields.length;
        if (lv && lv.kind === D.V.CONCRETE && typeof lv.value === 'number' &&
            Number.isInteger(lv.value) && lv.value >= 0) {
          const prev = m.get(v.objId);
          if (prev === undefined || lv.value > prev) m.set(v.objId, lv.value);
          recorded = true;
        }
      }
    }
    if (!recorded) m.set('__deferred__', true);
  };
  const checkExactArrInitBound = (hdrBid, key, maxLen) => {
    const m = exactArrInitLens.get(hdrBid);
    if (!m) return false;
    let initLen = m.get(key);
    if (initLen === undefined) {
      if (m.get('__deferred__') === true) {
        m.set(key, maxLen);
        initLen = maxLen;
      } else {
        return false;
      }
    }
    return maxLen <= initLen;
  };
  const {
    defs,
    liveAfterPhis,
    ctrlAfterPhis,
    ctrlProps,
    ctrlLengthRegs,
    noMergeRegs,
    blockOrder,
    backPreds,
    exactArrLoops,
    loopNoMergeRegs,
    exactForInLoopOfBlock,
    exactArrLoopOfBlock,
    shrinkLoopOfBlock,
    universalArrGuardLoops,
    universalGuardLoopOfBlock,
    charScannerLoops,
    charScannerTailSlices,
    charScannerEdgeMap,
    charScannerMatchBlocks,
    pureBackEdgeLatches,
    singleUseReadRegs,
    allLoopBlocks,
    resolveLoopThresholds,
  } = getFnCfgAnalysis(fn, cfg);
  defs._ctx = ctx;
  const isTopFn = !!(module && fn === module.top);
  let keepDeadRegs = false;
  if (isTopFn) {
    keepDeadRegs = true;
  } else {
    if (!fn._keepDeadRegs) {
      const s = new Set();
      if (Array.isArray(fn.params)) {
        for (let pi = 0; pi < fn.params.length; pi++) {
          if (typeof fn.params[pi] === 'string') s.add(fn.params[pi]);
        }
      }
      if (fn._finalSlotRegs) {
        for (const sk in fn._finalSlotRegs) {
          if (typeof fn._finalSlotRegs[sk] === 'string') s.add(fn._finalSlotRegs[sk]);
        }
      }
      if (fn.name && fn._finalScope) {
        for (const k in fn._finalScope) {
          if (typeof fn._finalScope[k] === 'string') s.add(fn._finalScope[k]);
        }
      }
      fn._keepDeadRegs = s;
    }
    keepDeadRegs = fn._keepDeadRegs.size > 0 ? fn._keepDeadRegs : false;
  }
  let blockPerIterSlots = null;
  if (fn._perIterationMutatedRegToSlot && fn._perIterationMutatedRegToSlot.size > 0) {
    if (!fn._blockPerIterSlots) {
      const m = new Map();
      for (const [bid, blk] of cfg.blocks) {
        let pairs = null;
        for (let ii = 0; ii < blk.instructions.length; ii++) {
          const ins = blk.instructions[ii];
          if (ins.dest == null) continue;
          const sks = fn._perIterationMutatedRegToSlot.get(ins.dest);
          if (!sks) continue;
          if (!pairs) pairs = [];
          for (let ki = 0; ki < sks.length; ki++) pairs.push([ins.dest, sks[ki]]);
        }
        if (pairs) m.set(bid, pairs);
      }
      fn._blockPerIterSlots = m;
    }
    blockPerIterSlots = fn._blockPerIterSlots;
  }

  // Binary min-heap priority queue of (blockId, variantIdx) pairs keyed by
  // Bourdoncle WTO `blockOrder` with deterministic FIFO tie-breaking (`seq`)
  // within the same block — O(log N) enqueue and dequeue even on large CFGs.
  const pending = [];
  const queuedKeys = new Set();    // dedup: "blockId:variantIdx"
  let enqueueSeq = 0;

  function makeKey(blockId, variantIdx) {
    return blockId + ':' + variantIdx;
  }

  function heapLess(a, b) {
    return a.order !== b.order ? a.order < b.order : a.seq < b.seq;
  }

  function enqueueVariant(blockId, variantIdx) {
    const key = makeKey(blockId, variantIdx);
    if (queuedKeys.has(key)) return;
    queuedKeys.add(key);
    const item = { blockId, variantIdx, order: blockOrder.get(blockId) || 0, seq: ++enqueueSeq };
    let i = pending.length;
    pending.push(item);
    while (i > 0) {
      const parent = (i - 1) >> 1;
      if (!heapLess(item, pending[parent])) break;
      pending[i] = pending[parent];
      i = parent;
    }
    pending[i] = item;
  }

  function dequeueVariant() {
    const top = pending[0];
    const last = pending.pop();
    if (pending.length > 0) {
      let i = 0;
      const len = pending.length;
      while (true) {
        const left = (i << 1) + 1;
        const right = left + 1;
        let smallest = i;
        if (left < len && heapLess(pending[left], last)) smallest = left;
        if (right < len && heapLess(pending[right], smallest === i ? last : pending[left])) smallest = right;
        if (smallest === i) break;
        pending[i] = pending[smallest];
        i = smallest;
      }
      pending[i] = last;
    }
    return top;
  }

  // Add a state to a block's variant list, re-enqueue if it's
  // a new or grown variant, and update the legacy pathConds
  // map from the merged block disjunction. `fromBlock`
  // identifies the predecessor block whose terminator is
  // enqueueing this edge — we eagerly resolve the target's
  // phis *here* at enqueue time, using the specific
  // predecessor's state, so each variant at `blockId` carries
  // its own correlated phi outputs rather than pulling from a
  // pooled predecessor out-state list. This is what preserves
  // cross-register correlation through nested join points.
  //
  // Back-edge widening: if the edge is a back edge (fromBlock
  // is a back-edge predecessor of blockId), the new variant
  // gets pointwise-joined with any existing variant that also
  // arrived via a back edge. This ensures loop iterations
  // converge to a single widening variant rather than producing
  // a fresh variant per iteration count. Forward edges from the
  // loop pre-header stay distinct.
  // Universal array-validation loop invariant state (per function activation):
  // tracks pre-loop Array cell identity, every reached back-edge state `bs`
  // (pre-Phi, so `bs.dynIdx[arr, idx]` carries the element guard proved on that
  // iteration), and whether any opaque/unknown call executed inside the loop.
  const loopBackEdgeStates = new Map(); // hdrBid -> State[]
  const loopEntryArrCells = new Map();  // hdrBid -> Map<objId, Set<Cell>>
  const loopHadOpaqueCall = new Set();  // hdrBid

  function extractLoopElemGuardSan(val) {
    if (!val || val.kind === D.V.BOTTOM) return null;
    const vs = D.disjunctVariants(val);
    if (vs.length === 0) return null;
    const addNonMagicTokens = (dst, strVal) => {
      if (strVal !== '__proto__') dst.add('!__proto__');
      if (strVal !== 'prototype') dst.add('!prototype');
      if (strVal !== 'constructor') dst.add('!constructor');
    };
    let common = null;
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      let vsan = v.sanitizedFor;
      if (v.kind === D.V.INTERVAL ||
          (v.kind === D.V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt'))) {
        const ns = new Set(['!__proto__', '!prototype', '!constructor']);
        if (vsan) for (const t of vsan) ns.add(t);
        vsan = ns;
      } else if (v.kind === D.V.CONCRETE) {
        const t = typeof v.value;
        if (v.value === null || t === 'undefined' || t === 'boolean' || t === 'number' || t === 'bigint' || t === 'string') {
          const ns = new Set();
          addNonMagicTokens(ns, String(v.value));
          if (vsan) for (const tk of vsan) ns.add(tk);
          vsan = ns;
        }
      } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
        let allPrim = true;
        let hasProto = false, hasPrototype = false, hasCtor = false;
        for (let oi = 0; oi < v.values.length; oi++) {
          const ov = v.values[oi];
          const ot = typeof ov;
          if (!(ov === null || ot === 'undefined' || ot === 'boolean' || ot === 'number' || ot === 'bigint' || ot === 'string')) {
            allPrim = false; break;
          }
          const os = String(ov);
          if (os === '__proto__') hasProto = true;
          if (os === 'prototype') hasPrototype = true;
          if (os === 'constructor') hasCtor = true;
        }
        if (allPrim) {
          const ns = new Set();
          if (!hasProto) ns.add('!__proto__');
          if (!hasPrototype) ns.add('!prototype');
          if (!hasCtor) ns.add('!constructor');
          if (vsan) for (const tk of vsan) ns.add(tk);
          vsan = ns;
        }
      }
      if (!vsan || vsan.size === 0) return null;
      if (common === null) {
        common = new Set(vsan);
      } else {
        for (const t of Array.from(common)) {
          if (!vsan.has(t)) common.delete(t);
        }
        if (common.size === 0) return null;
      }
    }
    return common && common.size > 0 ? common : null;
  }

  function narrowValidatedArrayOnExit(hdrBid, guardMeta, state) {
    if (ctx.tamper.builtinProtoTouched || loopHadOpaqueCall.has(hdrBid)) return state;
    const arrV = D.getReg(state, guardMeta.arrReg);
    if (!arrV || arrV.kind === D.V.BOTTOM || !state.heap) return state;
    const arrVars = D.disjunctVariants(arrV);
    if (arrVars.length === 0) return state;
    const targetIds = [];
    const targetCells = [];
    const seenTarget = new Set();
    for (let vi = 0; vi < arrVars.length; vi++) {
      const av = arrVars[vi];
      if (!av || av.kind !== D.V.OBJECT || !av.objId) return state;
      if (seenTarget.has(av.objId)) continue;
      const ac = D.overlayGet(state.heap, av.objId);
      if (!ac || ac.kind !== 'Array' || ac.getters || ac.protoUnknown ||
          D.cellMeta(ac, 'summary') || !ac.fields) {
        return state;
      }
      seenTarget.add(av.objId);
      targetIds.push(av.objId);
      targetCells.push(ac);
    }
    const idxV = D.getReg(state, guardMeta.idxReg);
    // Case 1: zero-iteration exit (`!(0 < arr.length)` -> `arr.length === 0`).
    // An ordinary Array with length 0 holds zero index elements.
    if (idxV && idxV.kind === D.V.CONCRETE && idxV.value === 0) {
      let nextHeap = state.heap;
      let anyChanged = false;
      for (let ti = 0; ti < targetIds.length; ti++) {
        const arrCell = targetCells[ti];
        const lenV = arrCell.fields.length;
        // Skip variants whose length is provably > 0 (only zero-length variants
        // can actually take the zero-iteration exit).
        if (lenV && ((lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' && lenV.value > 0) ||
            (lenV.kind === D.V.INTERVAL && typeof lenV.lo === 'number' && lenV.lo > 0))) {
          continue;
        }
        const nf = Object.create(null);
        for (const k in arrCell.fields) {
          if (/^\d+$/.test(k)) continue;
          nf[k] = arrCell.fields[k];
        }
        nf.length = D.concrete(0, 'number', arrCell.origin);
        let nextCell = Object.assign({}, arrCell, { fields: Object.freeze(nf) });
        if (nextCell.meta && Object.prototype.hasOwnProperty.call(nextCell.meta, 'any')) {
          const nm = Object.assign(Object.create(null), nextCell.meta);
          delete nm.any;
          if (Object.keys(nm).length > 0) nextCell.meta = Object.freeze(nm);
          else delete nextCell.meta;
        }
        delete nextCell.maybeAbsentFields;
        nextHeap = D.overlaySet(nextHeap, targetIds[ti], Object.freeze(nextCell));
        anyChanged = true;
      }
      if (!anyChanged) return state;
      return D.freezeState(Object.assign({}, state, { heap: nextHeap }));
    }
    // Case 2: post-loop exit (`i >= arr.length` after >=1 iterations).
    const entryMap = loopEntryArrCells.get(hdrBid);
    if (!entryMap) return state;
    for (let ti = 0; ti < targetIds.length; ti++) {
      if (!entryMap.has(targetIds[ti])) return state;
    }
    const backStates = loopBackEdgeStates.get(hdrBid);
    if (!backStates || backStates.length === 0) return state;
    const extractConcreteArrayElemSan = (heap, arrVarsList) => {
      let arrCommon = null;
      for (let avi = 0; avi < arrVarsList.length; avi++) {
        const av = arrVarsList[avi];
        if (!av || av.kind !== D.V.OBJECT || !av.objId) return null;
        const c = D.overlayGet(heap, av.objId);
        if (!c || c.kind !== 'Array' || c.getters || c.protoUnknown || !c.fields ||
            D.cellMeta(c, 'summary') || D.cellMeta(c, 'widened') || D.cellMeta(c, 'any')) {
          return null;
        }
        const lv = c.fields.length;
        if (!lv || lv.kind !== D.V.CONCRETE || typeof lv.value !== 'number' ||
            !Number.isInteger(lv.value) || lv.value < 0) {
          return null;
        }
        for (let idx = 0; idx < lv.value; idx++) {
          const ev = c.fields[String(idx)];
          const es = extractLoopElemGuardSan(ev !== undefined ? ev : D.concrete(undefined, undefined, c.origin));
          if (!es || es.size === 0) return null;
          if (arrCommon === null) {
            arrCommon = new Set(es);
          } else {
            for (const t of Array.from(arrCommon)) {
              if (!es.has(t)) arrCommon.delete(t);
            }
            if (arrCommon.size === 0) return null;
          }
        }
      }
      return arrCommon && arrCommon.size > 0 ? arrCommon : null;
    };
    let commonSan = null;
    let matchedBack = 0;
    for (let bi = 0; bi < backStates.length; bi++) {
      const bs = backStates[bi];
      if (!bs || !bs.heap) return state;
      const bArrV = D.getReg(bs, guardMeta.arrReg);
      const bArrVars = D.disjunctVariants(bArrV);
      if (bArrVars.length === 0) return state;
      let overlapsTarget = false;
      for (let bvi = 0; bvi < bArrVars.length; bvi++) {
        const bv = bArrVars[bvi];
        if (!bv || bv.kind !== D.V.OBJECT || !bv.objId || seenTarget.has(bv.objId)) {
          overlapsTarget = true;
          break;
        }
      }
      if (!overlapsTarget) continue;
      matchedBack++;
      for (let bvi = 0; bvi < bArrVars.length; bvi++) {
        const bv = bArrVars[bvi];
        if (!bv || bv.kind !== D.V.OBJECT || !bv.objId || !entryMap.has(bv.objId)) return state;
      }
      let bSan = null;
      if (bs.dynIdx) {
        const oRef = resolveDynRef(bs, defs, guardMeta.arrReg);
        const kRef = resolveDynRef(bs, defs, guardMeta.idxReg);
        if (oRef && kRef) {
          const dk = oRef.key + '\0' + kRef.key;
          const dEntry = Object.prototype.hasOwnProperty.call(bs.dynIdx, dk) ? bs.dynIdx[dk] : null;
          if (dEntry && ctx && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(dk)) {
            ctx.walk.entryDynIdxHit = true;
          }
          if (dEntry && !dEntry.partial && Array.isArray(dEntry.objIds)) {
            let coversAll = true;
            for (let bvi = 0; bvi < bArrVars.length; bvi++) {
              if (dEntry.objIds.indexOf(bArrVars[bvi].objId) === -1) { coversAll = false; break; }
            }
            if (coversAll) bSan = extractLoopElemGuardSan(dEntry.val);
          }
        }
      }
      if (!bSan || bSan.size === 0) {
        bSan = extractConcreteArrayElemSan(bs.heap, bArrVars);
      }
      if (!bSan || bSan.size === 0) return state;
      if (commonSan === null) {
        commonSan = new Set(bSan);
      } else {
        for (const t of Array.from(commonSan)) {
          if (!bSan.has(t)) commonSan.delete(t);
        }
        if (commonSan.size === 0) return state;
      }
    }
    if (matchedBack === 0 || !commonSan || commonSan.size === 0) return state;
    const addSanToElem = (ev) => {
      if (!ev || ev.kind === D.V.BOTTOM) return ev;
      const vs = D.disjunctVariants(ev);
      if (vs.length === 0) return ev;
      const mapped = [];
      let anyMod = false;
      for (let vi = 0; vi < vs.length; vi++) {
        const v = vs[vi];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE && v.value === undefined) {
          mapped.push(v);
          continue;
        }
        const merged = TF.unionFacts(v.sanitizedFor, commonSan);
        const nv = merged ? D.withSanitizedFor(v, merged) : v;
        if (nv !== v) anyMod = true;
        mapped.push(nv);
      }
      if (!anyMod) return ev;
      return mapped.length === 1 ? mapped[0] : D.joinMany(mapped, typeDB);
    };
    let nextHeap = state.heap;
    let anyCellChanged = false;
    for (let ti = 0; ti < targetIds.length; ti++) {
      const arrCell = targetCells[ti];
      const nf = Object.create(null);
      let changed = false;
      for (const k in arrCell.fields) {
        if (/^\d+$/.test(k)) {
          const nextV = addSanToElem(arrCell.fields[k]);
          nf[k] = nextV;
          if (nextV !== arrCell.fields[k]) changed = true;
        } else {
          nf[k] = arrCell.fields[k];
        }
      }
      let nextMeta = arrCell.meta;
      const curAny = D.cellMeta(arrCell, 'any');
      if (curAny) {
        const nextAny = addSanToElem(curAny);
        if (nextAny !== curAny) {
          changed = true;
          const nm = Object.assign(Object.create(null), arrCell.meta || null);
          nm.any = nextAny;
          nextMeta = Object.freeze(nm);
        }
      }
      if (changed) {
        const nextCellObj = Object.assign({}, arrCell, { fields: Object.freeze(nf) });
        if (nextMeta) nextCellObj.meta = nextMeta;
        nextHeap = D.overlaySet(nextHeap, targetIds[ti], Object.freeze(nextCellObj));
        anyCellChanged = true;
      }
    }
    if (!anyCellChanged) return state;
    return D.freezeState(Object.assign({}, state, { heap: nextHeap }));
  }

  let currentInFromBlock = null;
  const charScannerSkipVals = new Map();     // hdrBid -> Value[]
  const charScannerFlushRepls = new Map();   // hdrBid -> Value[]
  const charScannerInitAccs = new Map();     // hdrBid -> Value[]
  const charScannerRegexes = new Map();      // hdrBid -> Value[]
  const charScannerBackVisited = new Set();  // hdrBid

  function isPrimitiveStringValue(v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(v);
    if (vs.length === 0) return false;
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') continue;
      if (vv.kind === D.V.OPAQUE && vv.typeName === 'String') continue;
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
          vv.values.every(x => typeof x === 'string')) continue;
      return false;
    }
    return true;
  }

  function stringProtoScannerTampered(heap) {
    if (!heap) return false;
    const sp = D.overlayGet(heap, 'builtin:String.prototype');
    if (!sp || !sp.fields) return false;
    const methods = ['charCodeAt', 'codePointAt', 'charAt', 'at', 'substring', 'slice'];
    for (let i = 0; i < methods.length; i++) {
      if (Object.prototype.hasOwnProperty.call(sp.fields, methods[i])) return true;
    }
    return false;
  }

  function extractValueContentTokens(val) {
    if (!val || val.kind === D.V.BOTTOM) return null;
    const vs = D.disjunctVariants(val);
    if (vs.length === 0) return null;
    let common = null;
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      let toks = null;
      if (TF.isLabelled(v)) {
        const vf = TF.factsOfValue(v);
        if (vf && vf.size > 0 && vf.has(TF.T_ATOM)) toks = vf;
      } else if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
        toks = TF.factsFromLiterals([v.value]);
      } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
          v.values.every(x => typeof x === 'string')) {
        toks = TF.factsFromLiterals(v.values);
      } else {
        const sum = TF.trustedSummary(typeDB, v);
        if (sum && sum.built && sum.content && sum.content.size > 0) toks = sum.content;
      }
      if (!toks) return null;
      if (common === null) {
        common = new Set();
        for (const t of toks) if (TF.isContentToken(t)) common.add(t);
      } else {
        for (const t of Array.from(common)) {
          if (!toks.has(t)) common.delete(t);
        }
      }
      if (common.size === 0) return null;
    }
    return common && common.size > 0 ? common : null;
  }

  function narrowCharScannerOnExit(hdrBid, scMeta, state, isZeroIterExit) {
    if (!state || !state.regs) return state;
    if (stringProtoScannerTampered(state.heap)) return state;
    const strV = D.getReg(state, scMeta.strReg);
    if (!isPrimitiveStringValue(strV)) return state;

    // 1. Content tokens guaranteed absent in `a[0 .. e_0 - 1]`.
    let prefixChars = null;
    if (scMeta.initKind === 'zero') {
      prefixChars = new Set();
      for (let i = 0; i < TF.CHAR_TOKENS.length; i++) prefixChars.add(TF.charToken(TF.CHAR_TOKENS[i]));
      prefixChars.add(TF.T_WS);
    } else {
      const reVals = charScannerRegexes.get(hdrBid);
      if (!reVals || reVals.length === 0) return state;
      for (let ri = 0; ri < reVals.length; ri++) {
        const rv = reVals[ri];
        const rVars = D.disjunctVariants(rv);
        if (rVars.length === 0) return state;
        for (let vi = 0; vi < rVars.length; vi++) {
          const vv = rVars[vi];
          if (!vv || vv.kind !== D.V.CONCRETE || !vv.value || typeof vv.value !== 'object') return state;
          const nf = TF.factsFromNegatedRegexValue(vv.value);
          if (!nf || nf.size === 0) return state;
          if (prefixChars === null) {
            prefixChars = new Set();
            for (const t of nf) if (TF.isContentToken(t)) prefixChars.add(t);
          } else {
            for (const t of Array.from(prefixChars)) {
              if (!nf.has(t)) prefixChars.delete(t);
            }
          }
          if (prefixChars.size === 0) return state;
        }
      }
    }
    if (!prefixChars || prefixChars.size === 0) return state;

    const applyCursorFacts = (st, factsSet) => {
      const curT = D.getReg(st, scMeta.cursorReg);
      if (!curT || curT.kind === D.V.BOTTOM) return st;
      const merged = curT.sanitizedFor ? TF.unionFacts(factsSet, curT.sanitizedFor) : D.freezeSet(factsSet);
      return D.setReg(st, scMeta.cursorReg, D.withSanitizedFor(curT, merged));
    };

    // Zero-iteration exit (`e_0 >= a.length`): `s` is untouched `s_0`, and
    // `a[t .. e - 1]` is `a[0 .. e_0 - 1]`, which strictly satisfies `prefixChars`.
    if (isZeroIterExit) {
      return applyCursorFacts(state, prefixChars);
    }

    // Post-loop exit (`>= 1` iterations): require loop body back-edge & flush
    // observations, intersect `prefixChars` with every skip path's excluded
    // char tokens, and verify `initAcc` + every flush replacement string.
    if (!charScannerBackVisited.has(hdrBid)) return state;
    const charFacts = new Set(prefixChars);
    if (scMeta.skipEdges.length > 0) {
      const skipVals = charScannerSkipVals.get(hdrBid);
      if (skipVals && skipVals.length > 0) {
        for (let si = 0; si < skipVals.length; si++) {
          const sv = skipVals[si];
          const sVars = D.disjunctVariants(sv);
          if (sVars.length === 0) return state;
          for (let vi = 0; vi < sVars.length; vi++) {
            const vv = sVars[vi];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            if (!vv.sanitizedFor || vv.sanitizedFor.size === 0) return state;
            for (const t of Array.from(charFacts)) {
              if (!vv.sanitizedFor.has(t)) charFacts.delete(t);
            }
            if (charFacts.size === 0) return state;
          }
        }
      }
    }
    if (charFacts.size === 0) return state;

    const initAccVals = charScannerInitAccs.get(hdrBid);
    if (!initAccVals || initAccVals.length === 0) return state;
    let initAccFacts = null;
    for (let ii = 0; ii < initAccVals.length; ii++) {
      const itoks = extractValueContentTokens(initAccVals[ii]);
      if (!itoks) return state;
      if (initAccFacts === null) {
        initAccFacts = new Set(itoks);
      } else {
        for (const t of Array.from(initAccFacts)) {
          if (!itoks.has(t)) initAccFacts.delete(t);
        }
      }
      if (initAccFacts.size === 0) return state;
    }

    const flushRepls = charScannerFlushRepls.get(hdrBid);
    if (!flushRepls || flushRepls.length === 0) return state;
    const joinedRepl = flushRepls.length === 1 ? flushRepls[0] : D.joinMany(flushRepls, typeDB);
    let removedChars = '';
    for (let i = 0; i < TF.CHAR_TOKENS.length; i++) {
      const ch = TF.CHAR_TOKENS[i];
      if (charFacts.has(TF.charToken(ch))) removedChars += ch;
    }
    if (charFacts.has(TF.T_WS)) removedChars += '\t\n\f\r ';
    if (removedChars.length === 0) return state;
    const replFacts = TF.replaceCallbackFacts(typeDB, null, joinedRepl, removedChars, true);
    if (!replFacts || replFacts.size === 0) return state;

    const accTokens = new Set();
    for (const t of replFacts) {
      if (!TF.isContentToken(t)) continue;
      if (t === TF.T_ENT) {
        if (initAccFacts.has(TF.T_ENT) || initAccFacts.has(TF.charToken('&'))) accTokens.add(t);
      } else if (initAccFacts.has(t)) {
        accTokens.add(t);
      }
    }
    if (accTokens.size === 0) return state;
    const closedAccFacts = TF.closeAtom(accTokens);

    let nextState = applyCursorFacts(state, charFacts);
    const curAcc = D.getReg(nextState, scMeta.accReg);
    if (curAcc && curAcc.kind !== D.V.BOTTOM) {
      const updatedAcc = D.disjunctMap(curAcc, (vv) => {
        if (!vv || !TF.isLabelled(vv)) return vv;
        return D.withSanitizedFor(vv, TF.unionFacts(closedAccFacts, vv.sanitizedFor));
      });
      if (updatedAcc !== curAcc) {
        nextState = D.setReg(nextState, scMeta.accReg, updatedAcc);
      }
    }
    return nextState;
  }

  function enqueue(blockId, state, fromBlock) {
    if (fromBlock != null) takenEdges.add(fromBlock + '\0' + blockId);
    const target = cfg.blocks.get(blockId);
    let baked = state;
    if (target && fromBlock != null) {
      baked = bakePhis(target, state, fromBlock);
    }
    const isBackEdge = fromBlock != null && backPreds.has(blockId) &&
      backPreds.get(blockId).has(fromBlock);
    if (universalArrGuardLoops.has(blockId)) {
      const gm = universalArrGuardLoops.get(blockId);
      if (isBackEdge) {
        let bsList = loopBackEdgeStates.get(blockId);
        if (!bsList) { bsList = []; loopBackEdgeStates.set(blockId, bsList); }
        bsList.push(state);
      } else if (baked.heap) {
        const avs = D.disjunctVariants(D.getReg(baked, gm.arrReg));
        for (let avi = 0; avi < avs.length; avi++) {
          const av = avs[avi];
          if (av && av.kind === D.V.OBJECT && av.objId) {
            const ac = D.overlayGet(baked.heap, av.objId);
            if (ac) {
              let em = loopEntryArrCells.get(blockId);
              if (!em) { em = new Map(); loopEntryArrCells.set(blockId, em); }
              let cs = em.get(av.objId);
              if (!cs) { cs = new Set(); em.set(av.objId, cs); }
              cs.add(ac);
            }
          }
        }
      }
    }
    if (fromBlock != null && universalArrGuardLoops.has(fromBlock)) {
      const gm = universalArrGuardLoops.get(fromBlock);
      if (blockId === gm.exitBid) {
        baked = narrowValidatedArrayOnExit(fromBlock, gm, baked);
      }
    }
    if (fromBlock != null && charScannerEdgeMap.size > 0) {
      const hooks = charScannerEdgeMap.get(fromBlock + '->' + blockId);
      if (hooks) {
        for (let hi = 0; hi < hooks.length; hi++) {
          const hk = hooks[hi];
          const scMeta = charScannerLoops.get(hk.hdrBid);
          if (!scMeta) continue;
          if (hk.kind === 'skip') {
            const cv = D.getReg(state, scMeta.charReg);
            if (cv && cv.kind !== D.V.BOTTOM) {
              let list = charScannerSkipVals.get(hk.hdrBid);
              if (!list) { list = []; charScannerSkipVals.set(hk.hdrBid, list); }
              list.push(cv);
            }
          } else if (hk.kind === 'flush') {
            const rv = D.getReg(state, hk.replReg);
            if (rv && rv.kind !== D.V.BOTTOM) {
              let list = charScannerFlushRepls.get(hk.hdrBid);
              if (!list) { list = []; charScannerFlushRepls.set(hk.hdrBid, list); }
              list.push(rv);
            }
          }
        }
      }
    }
    if (charScannerLoops.has(blockId)) {
      const scMeta = charScannerLoops.get(blockId);
      if (isBackEdge) {
        charScannerBackVisited.add(blockId);
      } else {
        const initV = D.getReg(state, scMeta.initAccReg);
        if (initV && initV.kind !== D.V.BOTTOM) {
          let list = charScannerInitAccs.get(blockId);
          if (!list) { list = []; charScannerInitAccs.set(blockId, list); }
          list.push(initV);
        }
      }
    }
    if (fromBlock != null && charScannerLoops.has(fromBlock)) {
      const scMeta = charScannerLoops.get(fromBlock);
      if (blockId === scMeta.exitBid) {
        baked = narrowCharScannerOnExit(fromBlock, scMeta, baked, currentInFromBlock !== '__backedge__');
      }
    }
    // PHIs for `fromBlock` are already baked into `baked` above. Tag all
    // back-edge arrivals at a loop header with a single sentinel `'__backedge__'`
    // so loops with multiple `continue` statements widen into ONE back-edge
    // invariant instead of spawning N separate widening variants (one per `continue`),
    // while keeping forward pre-header entry distinct.
    let stamped = withFromBlock(baked, isBackEdge ? '__backedge__' : fromBlock);
    // Exact structurally-finite `for (k in obj)` iteration: when iterating
    // over a concrete object's own finite key array (`idx = 0, 1, ..., len`),
    // step through each concrete key index without widening `idx` so property-
    // copy loops (`for (k in src) dst[k] = src[k]`) preserve exact per-key
    // values. Termination is structurally guaranteed by `idx <= len`.
    let isExactFiniteForInStep = false;
    let exactLoopIdxReg = null;
    let exactLoopExceededBound = false;
    const MAX_EXACT_ITERS = BOUNDS.MAX_EXACT_LOOP_ITERATIONS;
    if (!isBackEdge) {
      if (target && target._exactForInIdx && target._exactForInIdx.isForOf && target._exactForInIdx.keysReg) {
        recordExactArrEntryLen(blockId, D.getReg(baked, target._exactForInIdx.keysReg), baked.heap);
      } else if (exactArrLoops.has(blockId)) {
        const meta = exactArrLoops.get(blockId);
        recordExactArrEntryLen(blockId, D.getReg(baked, meta.arrReg), baked.heap);
      }
    }
    if (isBackEdge && target && target._exactForInIdx) {
      const idxV = D.getReg(baked, target._exactForInIdx.idxReg);
      const lenV = D.getReg(baked, target._exactForInIdx.lenReg);
      const keysV = target._exactForInIdx.keysReg ? D.getReg(baked, target._exactForInIdx.keysReg) : null;
      let maxLen = -1;
      if (lenV && lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' &&
          Number.isInteger(lenV.value) && lenV.value >= 0) {
        maxLen = lenV.value;
      } else if (lenV && lenV.kind === D.V.ONE_OF && Array.isArray(lenV.values) && lenV.values.length > 0) {
        let allNonNegInt = true;
        let hi = -1;
        for (let li = 0; li < lenV.values.length; li++) {
          const lv = lenV.values[li];
          if (typeof lv !== 'number' || !Number.isInteger(lv) || lv < 0) { allNonNegInt = false; break; }
          if (lv > hi) hi = lv;
        }
        if (allNonNegInt) maxLen = hi;
      } else if (lenV && lenV.kind === D.V.INTERVAL && lenV.isInt &&
          Number.isInteger(lenV.lo) && Number.isInteger(lenV.hi) &&
          lenV.lo >= 0 && lenV.hi >= lenV.lo) {
        maxLen = lenV.hi;
      }
      if (maxLen > MAX_EXACT_ITERS) exactLoopExceededBound = true;
      const hasArrayKeyList = !!(keysV && D.disjunctVariants(keysV).some(kv => kv && kv.kind === D.V.KEY_LIST && kv.isArrayKeys));
      let exactOk = !hasArrayKeyList &&
        idxV && idxV.kind === D.V.CONCRETE && typeof idxV.value === 'number' &&
        Number.isInteger(idxV.value) && idxV.value >= 0 &&
        maxLen >= 0 && maxLen <= MAX_EXACT_ITERS && idxV.value <= maxLen;
      if (exactOk && target._exactForInIdx.isForOf) {
        exactOk = false;
        if (keysV && keysV.kind === D.V.OBJECT && keysV.objId &&
            checkExactArrInitBound(blockId, keysV.objId, maxLen)) {
          const ac = D.overlayGet(baked.heap, keysV.objId);
          if (ac && ac.fields && !D.cellMeta(ac, 'widened') && !D.cellMeta(ac, 'any') &&
              (ac.kind === 'Array' || ac.kind === 'Arguments' || keysV.typeName === 'Array')) {
            exactOk = true;
            for (let ki = 0; ki < maxLen; ki++) {
              if (!Object.prototype.hasOwnProperty.call(ac.fields, String(ki))) {
                exactOk = false;
                break;
              }
            }
          }
        }
      }
      if (exactOk) {
        isExactFiniteForInStep = true;
        exactLoopIdxReg = target._exactForInIdx.idxReg;
      }
    } else if (isBackEdge && exactArrLoops.has(blockId)) {
      const meta = exactArrLoops.get(blockId);
      const idxV = D.getReg(baked, meta.idxReg);
      const lenV = D.getReg(baked, meta.lenReg);
      const arrV = D.getReg(baked, meta.arrReg);
      const minIdx = meta.countDown ? -1 : 0;
      let maxLen = -1;
      if (lenV && lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' &&
          Number.isInteger(lenV.value) && lenV.value >= 0) {
        maxLen = lenV.value;
      } else if (lenV && lenV.kind === D.V.ONE_OF && Array.isArray(lenV.values) && lenV.values.length > 0) {
        let allNonNegInt = true;
        let hi = -1;
        for (let li = 0; li < lenV.values.length; li++) {
          const lv = lenV.values[li];
          if (typeof lv !== 'number' || !Number.isInteger(lv) || lv < 0) { allNonNegInt = false; break; }
          if (lv > hi) hi = lv;
        }
        if (allNonNegInt) maxLen = hi;
      } else if (lenV && lenV.kind === D.V.INTERVAL && lenV.isInt &&
          Number.isInteger(lenV.lo) && Number.isInteger(lenV.hi) &&
          lenV.lo >= 0 && lenV.hi >= lenV.lo) {
        maxLen = lenV.hi;
      }
      if (maxLen > MAX_EXACT_ITERS) exactLoopExceededBound = true;
      if (idxV && idxV.kind === D.V.CONCRETE && typeof idxV.value === 'number' &&
          Number.isInteger(idxV.value) && idxV.value >= minIdx &&
          maxLen >= 0 && maxLen <= MAX_EXACT_ITERS && idxV.value <= maxLen && arrV) {
        if (arrV.kind === D.V.CONCRETE && typeof arrV.value === 'string' &&
            arrV.value.length >= maxLen &&
            checkExactArrInitBound(blockId, '__str__', maxLen)) {
          isExactFiniteForInStep = true;
          exactLoopIdxReg = meta.idxReg;
        } else if (arrV.kind === D.V.OBJECT && arrV.objId &&
            checkExactArrInitBound(blockId, arrV.objId, maxLen)) {
          const ac = D.overlayGet(baked.heap, arrV.objId);
          if (ac && ac.fields && !D.cellMeta(ac, 'widened') && !D.cellMeta(ac, 'any') &&
              (ac.kind === 'Array' || ac.kind === 'Arguments' || arrV.typeName === 'Array')) {
            let matLen = maxLen;
            const curLenV = ac.fields.length;
            const hasConcreteCurLen = !!(curLenV && curLenV.kind === D.V.CONCRETE &&
              typeof curLenV.value === 'number' && Number.isInteger(curLenV.value) && curLenV.value >= 0);
            let lenBoundOk = true;
            if (meta.requireArrLenGeBound) {
              if (!hasConcreteCurLen || curLenV.value < maxLen) lenBoundOk = false;
            } else if (hasConcreteCurLen && curLenV.value < matLen) {
              matLen = curLenV.value;
            }
            let allMat = lenBoundOk;
            for (let ki = 0; allMat && ki < matLen; ki++) {
              if (!Object.prototype.hasOwnProperty.call(ac.fields, String(ki))) {
                allMat = false;
                break;
              }
            }
            if (allMat) {
              isExactFiniteForInStep = true;
              exactLoopIdxReg = meta.idxReg;
            }
          }
        }
      }
    }
    let exactShrinkSpec = null;
    if (!isBackEdge && target && backPreds.has(blockId) && !target._exactForInIdx && !exactArrLoops.has(blockId)) {
      let sls = shrinkLoopStates.get(blockId);
      if (!sls) {
        const cands = [];
        const seenField = new Set();
        const seenReg = new Set();
        for (let ii = 0; ii < target.instructions.length; ii++) {
          const ins = target.instructions[ii];
          if (!ins || ins.op !== OP.PHI || ins.dest == null) continue;
          const v = D.getReg(baked, ins.dest);
          if (v && v.kind === D.V.CONCRETE && typeof v.value === 'string' && v.value.length > 0 && !seenReg.has(ins.dest)) {
            seenReg.add(ins.dest);
            cands.push({ kind: 'reg', reg: ins.dest, objId: null, prop: null, initLen: v.value.length, dead: false });
          }
        }
        const liveSet = liveAfterPhis.get(blockId);
        if (liveSet) {
          for (const lr of liveSet) {
            const v = D.getReg(baked, lr);
            if (!v || v.kind !== D.V.OBJECT || typeof v.objId !== 'string' ||
                v.objId.startsWith('builtin:') || v.objId.startsWith('dom:')) continue;
            const c = baked.heap ? D.overlayGetRaw(baked.heap, v.objId) : null;
            if (!c || !c.fields || c.kind === 'Array' || D.cellMeta(c, 'widened') || D.cellMeta(c, 'any')) continue;
            for (const prop in c.fields) {
              if (prop === 'length') continue;
              const fv = c.fields[prop];
              if (fv && fv.kind === D.V.CONCRETE && typeof fv.value === 'string' && fv.value.length > 0) {
                const fk = v.objId + '\0' + prop;
                if (!seenField.has(fk)) {
                  seenField.add(fk);
                  cands.push({ kind: 'field', reg: null, objId: v.objId, prop, initLen: fv.value.length, dead: false });
                }
              }
            }
          }
        }
        if (cands.length > 0) {
          shrinkLoopStates.set(blockId, { locked: null, cands });
        }
      } else {
        for (let ci = 0; ci < sls.cands.length; ci++) {
          const c = sls.cands[ci];
          if (c.dead) continue;
          const curLen = readShrinkMeasure(baked, c);
          if (curLen === null) c.dead = true;
          else if (curLen > c.initLen) c.initLen = curLen;
        }
      }
    } else if (isBackEdge && !isExactFiniteForInStep && shrinkLoopStates.has(blockId)) {
      const sls = shrinkLoopStates.get(blockId);
      if (sls.locked) {
        if (!sls.locked.dead) {
          if (sls.locked.initLen > MAX_EXACT_ITERS) {
            exactLoopExceededBound = true;
          } else {
            const curLen = readShrinkMeasure(baked, sls.locked);
            if (curLen !== null && curLen >= 0 && curLen < sls.locked.initLen) {
              isExactFiniteForInStep = true;
              exactShrinkSpec = { cand: sls.locked, len: curLen };
            }
          }
        }
      } else {
        for (let ci = 0; ci < sls.cands.length; ci++) {
          const c = sls.cands[ci];
          if (c.dead) continue;
          if (c.initLen > MAX_EXACT_ITERS) {
            exactLoopExceededBound = true;
            continue;
          }
          const curLen = readShrinkMeasure(baked, c);
          if (curLen !== null && curLen >= 0 && curLen < c.initLen) {
            sls.locked = c;
            isExactFiniteForInStep = true;
            exactShrinkSpec = { cand: c, len: curLen };
            break;
          }
        }
      }
    }
    const widenAllowed = !isExactFiniteForInStep &&
      (ctx.accept == null || ctx.accept.has(REASONS.LOOP_WIDENING));
    if (isBackEdge && widenAllowed && ctx.assumptions) {
      const headerLoc = cfg.blocks.get(blockId) &&
        cfg.blocks.get(blockId).instructions[0] &&
        module.sourceMap.get(cfg.blocks.get(blockId).instructions[0]._id);
      const widenA = ctx.assumptions.raise(
        REASONS.LOOP_WIDENING,
        'loop header at block ' + blockId + ' widened back-edge variants into one' +
          (exactLoopExceededBound ? ' (exceeded MAX_EXACT_LOOP_ITERATIONS=' + MAX_EXACT_ITERS + ')' : '') +
          ' (widening is finite but may over-approximate per-iteration state)',
        headerLoc || { file: module.name || '<input>', line: 0, col: 0, pos: 0 }
      );
      // Attach the widening assumption id to the incoming
      // variant's state so every taint flow emitted from this
      // loop body (via emitTaintFlow's ctx.step.stateAssumptionIds
      // read) carries it in `flow.assumptionIds`. The finding
      // chips in the UI then show "loop-widening" next to
      // sinks whose value depends on the widened fixpoint.
      const existingIds = stamped.assumptionIds || [];
      if (existingIds.indexOf(widenA.id) < 0) {
        stamped = Object.freeze(Object.assign({}, stamped, {
          assumptionIds: Object.freeze(existingIds.concat([widenA.id])),
        }));
      }
    }
    const isBoundedLoopLen = (lv) => !!(lv && (
      (lv.kind === D.V.CONCRETE && typeof lv.value === 'number' && Number.isInteger(lv.value) && lv.value >= 0 && lv.value <= MAX_EXACT_ITERS) ||
      (lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0 &&
        lv.values.every(x => typeof x === 'number' && Number.isInteger(x) && x >= 0 && x <= MAX_EXACT_ITERS)) ||
      (lv.kind === D.V.INTERVAL && lv.isInt && Number.isInteger(lv.lo) && Number.isInteger(lv.hi) &&
        lv.lo >= 0 && lv.hi >= lv.lo && lv.hi <= MAX_EXACT_ITERS)
    ));
    const extraNoMerge = loopNoMergeRegs.get(blockId);
    let blockNoMerge = noMergeRegs;
    if (extraNoMerge || exactLoopIdxReg) {
      let addedExtra = false;
      if (extraNoMerge) {
        for (const [r, lReg] of extraNoMerge) {
          const rv = D.getReg(baked, r);
          const lv = lReg ? D.getReg(baked, lReg) : null;
          if (rv && rv.kind === D.V.CONCRETE && typeof rv.value === 'number' &&
              (!lReg || isBoundedLoopLen(lv))) {
            if (!addedExtra) {
              blockNoMerge = noMergeRegs ? new Set(noMergeRegs) : new Set();
              addedExtra = true;
            }
            blockNoMerge.add(r);
          }
        }
      }
      if (exactLoopIdxReg) {
        if (!addedExtra) blockNoMerge = noMergeRegs ? new Set(noMergeRegs) : new Set();
        blockNoMerge.add(exactLoopIdxReg);
      }
      if (isExactFiniteForInStep && target && target._exactForInIdx &&
          !target._exactForInIdx.isForOf && target._exactForInIdx.keysReg) {
        const kv = D.getReg(baked, target._exactForInIdx.keysReg);
        if (kv && kv.kind === D.V.KEY_LIST) {
          if (blockNoMerge === noMergeRegs) blockNoMerge = noMergeRegs ? new Set(noMergeRegs) : new Set();
          blockNoMerge.add(target._exactForInIdx.keysReg);
        }
      }
    }
    let latchJoin = false;
    let latchHdrBid = null;
    if (!isBackEdge && widenAllowed && pureBackEdgeLatches.has(blockId)) {
      const hdrBid = pureBackEdgeLatches.get(blockId);
      const hdrBlk = cfg.blocks.get(hdrBid);
      let hdrIsExactNow = false;
      if (hdrBlk && hdrBlk._exactForInIdx) {
        const iv = D.getReg(baked, hdrBlk._exactForInIdx.idxReg);
        const lv = hdrBlk._exactForInIdx.lenReg ? D.getReg(baked, hdrBlk._exactForInIdx.lenReg) : null;
        if (iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
            (!hdrBlk._exactForInIdx.lenReg || isBoundedLoopLen(lv))) {
          hdrIsExactNow = true;
        }
      } else if (exactArrLoops.has(hdrBid)) {
        const em = exactArrLoops.get(hdrBid);
        const iv = D.getReg(baked, em.idxReg);
        const lv = D.getReg(baked, em.lenReg);
        if (iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' && isBoundedLoopLen(lv)) {
          hdrIsExactNow = true;
        }
      } else if (shrinkLoopStates.has(hdrBid)) {
        const sls = shrinkLoopStates.get(hdrBid);
        if (sls.locked) {
          if (!sls.locked.dead && sls.locked.initLen <= MAX_EXACT_ITERS) {
            const cl = readShrinkMeasure(baked, sls.locked);
            if (cl !== null && cl >= 0 && cl < sls.locked.initLen) hdrIsExactNow = true;
          }
        } else {
          for (let ci = 0; ci < sls.cands.length; ci++) {
            const c = sls.cands[ci];
            if (c.dead || c.initLen > MAX_EXACT_ITERS) continue;
            const cl = readShrinkMeasure(baked, c);
            if (cl !== null && cl >= 0 && cl < c.initLen) { hdrIsExactNow = true; break; }
          }
        }
      }
      if (!hdrIsExactNow) {
        latchJoin = true;
        latchHdrBid = hdrBid;
      }
    }
    let blockKeepDead = keepDeadRegs;
    if (blockKeepDead !== true && fn._branchPhiRefRegs && fn._branchPhiRefRegs.has(blockId)) {
      const refRegs = fn._branchPhiRefRegs.get(blockId);
      if (!blockKeepDead) {
        blockKeepDead = refRegs;
      } else {
        if (!fn._blockKeepDeadCache) fn._blockKeepDeadCache = new Map();
        let combined = fn._blockKeepDeadCache.get(blockId);
        if (!combined) {
          combined = new Set(blockKeepDead);
          for (const rr of refRegs) combined.add(rr);
          fn._blockKeepDeadCache.set(blockId, combined);
        }
        blockKeepDead = combined;
      }
    }
    const isWideningJoin = isBackEdge && widenAllowed;
    let outerShrinkCand = null;
    if (exactLoopIdxReg || latchJoin || isWideningJoin) {
      const encHdr = shrinkLoopOfBlock.get(blockId);
      if (encHdr != null && encHdr !== blockId && (!latchJoin || encHdr !== latchHdrBid)) {
        const encSls = shrinkLoopStates.get(encHdr);
        if (encSls) {
          if (encSls.locked && !encSls.locked.dead) {
            outerShrinkCand = encSls.locked;
          } else if (!encSls.locked) {
            for (let ci = 0; ci < encSls.cands.length; ci++) {
              const c = encSls.cands[ci];
              if (c.dead) continue;
              const cl = readShrinkMeasure(baked, c);
              if (cl !== null && cl >= 0 && cl < c.initLen) { outerShrinkCand = c; break; }
            }
          }
        }
      }
    }
    let ownLoopPhiRegs = null;
    if ((latchJoin || isWideningJoin) && blockNoMerge && blockNoMerge.size > 0) {
      const loopHdrBlk = latchJoin ? cfg.blocks.get(latchHdrBid) : target;
      if (loopHdrBlk) {
        if (!loopHdrBlk._ownPhiRegSet) {
          const ps = new Set();
          for (let pi = 0; pi < loopHdrBlk.instructions.length; pi++) {
            const ins = loopHdrBlk.instructions[pi];
            if (ins.op !== OP.PHI) break;
            if (ins.dest != null) ps.add(ins.dest);
          }
          loopHdrBlk._ownPhiRegSet = ps;
        }
        ownLoopPhiRegs = loopHdrBlk._ownPhiRegSet;
      }
    }
    const profNow = (ctx && ctx.profiler) || null;
    const mergeDiag = profNow ? { reason: null, key: null } : null;
    const inLoopBlock = allLoopBlocks.has(blockId);
    let thresholdsByReg = null;
    if (isWideningJoin) {
      thresholdsByReg = resolveLoopThresholds(blockId, stamped);
    } else if (latchJoin && latchHdrBid != null) {
      thresholdsByReg = resolveLoopThresholds(latchHdrBid, stamped);
    }
    const { added, variantIdx, variantCapped } = insertVariant(
      blockVariants, blockId, stamped,
      isWideningJoin,
      liveAfterPhis.get(blockId),
      blockKeepDead,
      exactLoopIdxReg,
      blockNoMerge,
      ctx.typeDB,
      ctrlAfterPhis.get(blockId),
      ctrlProps,
      singleUseReadRegs,
      latchJoin,
      exactShrinkSpec,
      outerShrinkCand,
      ownLoopPhiRegs,
      initialState.heap,
      ctrlLengthRegs,
      mergeDiag,
      { inLoopBlock, thresholdsByReg }
    );

    if (variantCapped && ctx.assumptions) {
      const capBlk = cfg.blocks.get(blockId);
      const capLoc = (capBlk && capBlk.instructions[0] &&
        module.sourceMap.get(capBlk.instructions[0]._id)) ||
        { file: module.name || '<input>', line: 0, col: 0, pos: 0 };
      const capA = ctx.assumptions.raise(
        REASONS.LOOP_WIDENING,
        'block ' + blockId + ' reached MAX_BLOCK_VARIANTS (' + BOUNDS.MAX_BLOCK_VARIANTS +
          '); excess path-partitioned variants widened conservatively into one slot',
        capLoc
      );
      const capList = blockVariants.get(blockId);
      const capSt = capList && variantIdx >= 0 ? capList[variantIdx] : null;
      if (capSt && (!capSt.assumptionIds || capSt.assumptionIds.indexOf(capA.id) < 0)) {
        capList[variantIdx] = D.deriveState(capSt, {
          assumptionIds: Object.freeze((capSt.assumptionIds || []).concat([capA.id])),
        });
      }
    }

    if (profNow) {
      const vList = blockVariants.get(blockId);
      let liveCount = 0;
      if (vList) {
        for (let vi = 0; vi < vList.length; vi++) {
          if (vList[vi]) liveCount++;
        }
      }
      let maxDisjW = 0;
      let maxDisjReg = null;
      let maxDisjVal = null;
      const liveSetP = added ? liveAfterPhis.get(blockId) : null;
      const stCheck = (vList && variantIdx >= 0 && vList[variantIdx]) ? vList[variantIdx] : stamped;
      if (liveSetP && stCheck && stCheck.regs) {
        for (const rName of liveSetP) {
          const rv = D.getReg(stCheck, rName);
          if (rv && rv.kind === D.V.DISJUNCT && Array.isArray(rv.variants) && rv.variants.length > maxDisjW) {
            maxDisjW = rv.variants.length;
            maxDisjReg = rName;
            maxDisjVal = rv;
          }
        }
      }
      profilerRecordBlock(profNow, fn, blockId, liveCount, !!(isWideningJoin || latchJoin), mergeDiag, maxDisjW, maxDisjReg, maxDisjVal);
    }

    if (added) enqueueVariant(blockId, variantIdx);
  }

  // Uncaught definite throws that stopped a block mid-execution
  // outside any enclosing `try/catch` or `try/finally`.
  const uncaughtThrowStates = [];
  // Every state in which the function ends by an uncaught throw: the
  // ones above plus (filled in at exit collection) those that reached
  // a THROW terminator. Exposed as `thrownStates` so the driver can
  // keep what a job did before it threw.
  const thrownStates = [];

  // Entry block is reachable under whatever `path` the caller
  // passed in — null for the top-level (outermost) function, a
  // non-trivial formula for a callee walked from
  // transfer.applyCall (the caller seeds the callee's initial
  // `path` with its own current path so any flow fired inside
  // the callee inherits the full interprocedural path
  // condition). We preserve `initialState.path` instead of
  // forcing it to null.
  enqueue(cfg.entry, initialState, null);

  const prof = (ctx && ctx.profiler) || null;
  const budget = (ctx && ctx.budget) || null;

  // No built-in iteration cap (see D14). The value lattice has finite height
  // and the per-block variant set is bounded structurally; only an opt-in
  // caller `options.budget` can stop the worklist early (raising BUDGET_EXCEEDED).
  while (pending.length > 0) {
    if (ctx && ctx.signal) {
      checkAborted(ctx.signal);
      if (abortYieldDue(ctx)) await yieldForAbort(ctx);
    }
    const { blockId, variantIdx } = dequeueVariant();
    queuedKeys.delete(makeKey(blockId, variantIdx));
    if (budget && checkBudget(budget, fn, blockId, true)) break;
    if (prof) profilerRecordStep(prof, fn, blockId);

    const block = cfg.blocks.get(blockId);
    if (!block) continue;
    const variants = blockVariants.get(blockId);
    if (!variants || variantIdx >= variants.length) continue;
    const inState = variants[variantIdx];
    if (!inState) continue;
    currentInFromBlock = inState._fromBlock || null;

    // Phis were resolved eagerly at enqueue time (bakePhis).
    // For variants arriving via the initial-state entry where
    // fromBlock is null, there are no phis to resolve (the
    // function entry block has no predecessors in the CFG
    // sense, so its IR never contains phi instructions).
    let state = inState;

    // Expose the variant's path to the transfer functions so
    // sink emission attaches the correct per-variant pathFormula.
    // `ctx.frame.path` is a read-only side channel; transfer
    // functions must not mutate it.
    const currentPath = state.path;
    const prevPath = ctx.frame.path;
    const prevBlockId = ctx.frame.blockId;
    const prevFromBlock = ctx.frame.fromBlock;
    const prevInLoopBlock = ctx.step.inLoopBlock;
    const prevStateIds = ctx.step.stateAssumptionIds;
    const prevForInKey = ctx.frame.activeForInKey;
    let activeForInKey = null;
    const forInInfo = exactForInLoopOfBlock.get(blockId);
    if (forInInfo) {
      const kv = forInInfo.keysReg ? D.getReg(state, forInInfo.keysReg) : null;
      const iv = D.getReg(state, forInInfo.idxReg);
      if (kv && kv.kind === D.V.KEY_LIST && !kv.isArrayKeys &&
          iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
          Number.isInteger(iv.value) && iv.value >= 0 && iv.value < kv.keys.length &&
          typeof kv.keys[iv.value] === 'string') {
        activeForInKey = kv.keys[iv.value];
      }
    }
    if (activeForInKey === null) {
      const arrLoopInfo = exactArrLoopOfBlock.get(blockId);
      if (arrLoopInfo) {
        const av = arrLoopInfo.arrReg ? D.getReg(state, arrLoopInfo.arrReg) : null;
        const iv = D.getReg(state, arrLoopInfo.idxReg);
        if (av && av.kind === D.V.CONCRETE && typeof av.value === 'string' &&
            iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
            Number.isInteger(iv.value) && iv.value >= 0 && iv.value < av.value.length) {
          activeForInKey = av.value + ':' + iv.value;
        } else if (av && av.kind === D.V.OBJECT && av.objId &&
            iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
            Number.isInteger(iv.value) && iv.value >= 0) {
          const ac = D.overlayGet(state.heap, av.objId);
          const el = ac && ac.fields ? ac.fields[String(iv.value)] : null;
          if (el && el.kind === D.V.CONCRETE && typeof el.value === 'string') {
            activeForInKey = el.value;
          }
        }
      }
    }
    if (activeForInKey === null) {
      const shrinkHdr = shrinkLoopOfBlock.get(blockId);
      const sls = shrinkHdr != null ? shrinkLoopStates.get(shrinkHdr) : null;
      if (sls) {
        let picked = null;
        let pickedLen = null;
        if (sls.locked && !sls.locked.dead) {
          const cl = readShrinkMeasure(state, sls.locked);
          if (cl !== null && cl >= 0 && cl <= sls.locked.initLen) {
            picked = sls.locked;
            pickedLen = cl;
          }
        } else if (!sls.locked) {
          for (let ci = 0; ci < sls.cands.length; ci++) {
            const c = sls.cands[ci];
            if (c.dead) continue;
            const cl = readShrinkMeasure(state, c);
            if (cl !== null && cl >= 0 && cl < c.initLen) {
              picked = c;
              pickedLen = cl;
              break;
            }
          }
        }
        if (picked && pickedLen !== null) {
          activeForInKey = 'sl:' + shrinkHdr + ':' + pickedLen;
        }
      }
    }
    ctx.frame.path = currentPath;
    ctx.frame.blockId = blockId;
    ctx.frame.fromBlock = currentInFromBlock;
    ctx.step.inLoopBlock = allLoopBlocks.has(blockId);
    ctx.step.stateAssumptionIds = state.assumptionIds || [];
    ctx.frame.activeForInKey = activeForInKey;

    const curBlkList = blockVariants.get(blockId);
    let curBlkLive = 0;
    if (curBlkList) {
      for (let vi = 0; vi < curBlkList.length; vi++) if (curBlkList[vi]) curBlkLive++;
    }
    const maxIntraBlockSplits = Math.max(1, Math.floor(BOUNDS.MAX_BLOCK_VARIANTS / Math.max(1, curBlkLive)));
    let activeStates = [{ state, instrThrew: false, threwRoutedToCheck: false }];
    const prevCallSplitStates = ctx.step.callSplitStates;
    ctx.step.callSplitStates = null;
    try {
      activeStates[0].state = D.unfreezeState(activeStates[0].state);
      const instrs = block.instructions;
      const lastInstr = instrs.length > 0 ? instrs[instrs.length - 1] : null;
      const hasTrailingThrowCheck = !!(lastInstr && lastInstr.op === OP.OPAQUE &&
        (lastInstr.isTryThrowCheck || lastInstr.isFinallyThrowCheck) &&
        block.terminator && block.terminator.op === OP.BRANCH);
      for (let ii = 0; ii < instrs.length; ii++) {
        const instr = instrs[ii];
        if (instr.op === OP.PHI) continue;
        let nextActive = null;
        for (let ai = 0; ai < activeStates.length; ai++) {
          const entry = activeStates[ai];
          if (entry.instrThrew) {
            if (nextActive) nextActive.push(entry);
            continue;
          }
          let curState = entry.state;
          const wasDefiniteThrow = D.isDefiniteThrow(curState);
          ctx.frame.path = curState.path;
          ctx.step.stateAssumptionIds = curState.assumptionIds || [];
          if (isTopFn) ctx.walk.liveTopState = curState;
          ctx.step.instrThrew = false;
          ctx.step.callSplitStates = null;
          ctx.step.curInstrId = instr._id;
          const mutSeqBefore = ctx.epochs.mutSeq || 0;
          const mutCountBefore = ctx.epochs.mutCount || 0;
          let dropRefinements = false;
          if (instr.op === OP.CALL || instr.op === OP.NEW) {
            const calleeVal = D.getReg(curState, instr.op === OP.CALL ? instr.callee : instr.ctor);
            const opaqueCallee = !calleeVal || calleeVal.kind === D.V.TOP ||
              (calleeVal.kind === D.V.OPAQUE && !calleeVal.typeName && !calleeVal.boundCall);
            if (opaqueCallee) {
              if (universalGuardLoopOfBlock.has(blockId)) {
                const hdrs = universalGuardLoopOfBlock.get(blockId);
                for (let hi = 0; hi < hdrs.length; hi++) loopHadOpaqueCall.add(hdrs[hi]);
              }
              const inv = ctx.typeDB && ctx.typeDB.sourceInvalidation;
              if (inv && Array.isArray(inv.byOpaqueCall)) {
                for (let oi = 0; oi < inv.byOpaqueCall.length; oi++) GEN.invalidateSource(ctx, inv.byOpaqueCall[oi]);
              }
              if (instr.thisArg != null) GEN.markOpaqueMutated(ctx, D.getReg(curState, instr.thisArg));
              if (instr.args) for (let argi = 0; argi < instr.args.length; argi++) GEN.markOpaqueMutated(ctx, D.getReg(curState, instr.args[argi]));
            }
            let pureReadArgsOnly = false;
            const isAnalyzedOrPureReadCall = (() => {
              if (instr.op !== OP.CALL || !calleeVal) return false;
              const cvs = D.disjunctVariants(calleeVal);
              if (cvs.length === 0) return false;
              let mutatesOnlyThis = false;
              for (let ci = 0; ci < cvs.length; ci++) {
                const cv = cvs[ci];
                if (!cv) return false;
                if (cv.kind === D.V.CLOSURE) continue;
                if (cv.kind === D.V.BOUND_METHOD) {
                  const m = cv.methodName;
                  const o = cv.ownerType;
                  const ns = cv.namespaceName;
                  if ((m === 'isArray' && (o === 'GlobalArrayCtor' || o === 'Array' || ns === 'Array')) ||
                      (m === 'isView' && (o === 'GlobalArrayBufferCtor' || o === 'ArrayBuffer' || ns === 'ArrayBuffer')) ||
                      ((m === 'isNaN' || m === 'isFinite' || m === 'isInteger' || m === 'isSafeInteger') &&
                        (o === 'GlobalNumber' || o === 'Number' || ns === 'Number')) ||
                      ((m === 'toString' || m === 'valueOf' || m === 'hasOwnProperty' || m === 'propertyIsEnumerable' || m === 'isPrototypeOf') && o === 'Object') ||
                      ((m === 'getPrototypeOf' || m === 'keys' || m === 'getOwnPropertyNames' || m === 'getOwnPropertySymbols' ||
                        m === 'getOwnPropertyDescriptor' || m === 'getOwnPropertyDescriptors' ||
                        m === 'isFrozen' || m === 'isSealed' || m === 'isExtensible' || m === 'hasOwn' || m === 'is') &&
                        (o === 'GlobalObjectCtor' || o === 'Object' || ns === 'Object')) ||
                      ((m === 'get' || m === 'has') && (o === 'Map' || o === 'WeakMap')) ||
                      (m === 'has' && (o === 'Set' || o === 'WeakSet'))) {
                    continue;
                  }
                  if (((m === 'set' || m === 'delete' || m === 'clear') && (o === 'Map' || o === 'WeakMap')) ||
                      ((m === 'add' || m === 'delete' || m === 'clear') && (o === 'Set' || o === 'WeakSet'))) {
                    mutatesOnlyThis = true;
                    continue;
                  }
                  if (m === 'call' && o === 'Function' && instr.thisArg != null) {
                    const fnRecv = D.getReg(curState, instr.thisArg);
                    if (fnRecv && fnRecv.kind === D.V.BOUND_METHOD && fnRecv.ownerType === 'Object' &&
                        (fnRecv.methodName === 'toString' || fnRecv.methodName === 'valueOf' ||
                         fnRecv.methodName === 'hasOwnProperty' || fnRecv.methodName === 'propertyIsEnumerable')) {
                      continue;
                    }
                  }
                }
                return false;
              }
              if (mutatesOnlyThis) {
                pureReadArgsOnly = true;
                return false;
              }
              return true;
            })();
            if (!isAnalyzedOrPureReadCall && ctx.gens.hasRefinements) {
              if (!pureReadArgsOnly && instr.args) {
                for (let argi = 0; argi < instr.args.length; argi++) {
                  const av = D.getReg(curState, instr.args[argi]);
                  if (av && av.refinedProps) { dropRefinements = true; break; }
                }
              }
              const tv = instr.thisArg != null ? D.getReg(curState, instr.thisArg) : null;
              if (tv && tv.refinedProps) dropRefinements = true;
            }
          } else if (instr.op === OP.SET_PROP || instr.op === OP.SET_INDEX ||
                     instr.op === OP.DELETE_PROP || instr.op === OP.DELETE_INDEX) {
            if (instr.op === OP.SET_PROP) noteMethodTamper(ctx, curState, defs, instr);
            const recvVal = D.getReg(curState, instr.object);
            GEN.markOpaqueMutated(ctx, recvVal);
            if (recvVal && recvVal.refinedProps) dropRefinements = true;
          }
          // ECMA-262: opaque (JSON-decoded) objects have no heap cell, so a
          // `dynIdx` entry covering them is only valid until an instruction
          // may have written to one — any call / construction / resumption,
          // any analysed-code invocation (accessors, ToPrimitive, traps), or a
          // [[Set]] / [[Delete]] on a receiver that is not an ordinary heap
          // object (opaque, TOP, Proxy). Strictly pure zero-trap, zero-coercion
          // predicates without spread arguments (e.g. `Array.isArray`,
          // `ArrayBuffer.isView`, `Object.is`, `Number.isNaN/isFinite/isInteger/isSafeInteger`)
          // cannot observe or mutate any object property per ECMA-262.
          let isPureZeroTrapCall = false;
          if (instr.op === OP.CALL && !(instr.spreadIndices && instr.spreadIndices.length > 0)) {
            const cVal = D.getReg(curState, instr.callee);
            if (cVal && cVal.kind !== D.V.BOTTOM) {
              const cvs = D.disjunctVariants(cVal);
              if (cvs.length > 0) {
                isPureZeroTrapCall = true;
                for (let ci = 0; ci < cvs.length; ci++) {
                  const cv = cvs[ci];
                  if (!cv || cv.kind !== D.V.BOUND_METHOD) { isPureZeroTrapCall = false; break; }
                  const m = cv.methodName;
                  const o = cv.ownerType;
                  const ns = cv.namespaceName;
                  const okPure =
                    (m === 'isArray' && (o === 'GlobalArrayCtor' || o === 'Array' || ns === 'Array')) ||
                    (m === 'isView' && (o === 'GlobalArrayBufferCtor' || o === 'ArrayBuffer' || ns === 'ArrayBuffer')) ||
                    (m === 'is' && (o === 'GlobalObjectCtor' || o === 'Object' || ns === 'Object')) ||
                    ((m === 'isNaN' || m === 'isFinite' || m === 'isInteger' || m === 'isSafeInteger') &&
                      (o === 'GlobalNumber' || o === 'Number' || ns === 'Number'));
                  if (!okPure) { isPureZeroTrapCall = false; break; }
                }
              }
            }
          }
          let opaqueWriteRisk = (instr.op === OP.CALL && !isPureZeroTrapCall) || instr.op === OP.NEW || instr.op === OP.YIELD;
          if (!opaqueWriteRisk && curState.dynIdx &&
              (instr.op === OP.SET_PROP || instr.op === OP.SET_INDEX ||
               instr.op === OP.DELETE_PROP || instr.op === OP.DELETE_INDEX)) {
            opaqueWriteRisk = receiverMayBeNonOrdinary(curState, D.getReg(curState, instr.object));
          }
          const userInvokeBefore = ctx.epochs.userInvoke || 0;
          const prevHeap = curState.heap;
          ctx.step.preservedOpaqueDynKey = null;
          curState = await applyInstruction(ctx, curState, instr);
          const preservedOpaqueDynKey = ((ctx.epochs.userInvoke || 0) === userInvokeBefore)
            ? ctx.step.preservedOpaqueDynKey
            : null;
          ctx.step.preservedOpaqueDynKey = null;
          const splits = ctx.step.callSplitStates;
          ctx.step.callSplitStates = null;
          if (!dropRefinements && ctx.gens.refinedObj &&
              ((curState && curState.heap !== prevHeap) ||
               (splits && splits.some(s => s && s.heap !== prevHeap)))) {
            dropRefinements = true;
          }
          if (dropRefinements && (ctx.epochs.mutCount || 0) === mutCountBefore) ctx.epochs.mutCount = mutCountBefore + 1;
          const postMutated = (ctx.epochs.mutSeq || 0) !== mutSeqBefore || (ctx.epochs.mutCount || 0) !== mutCountBefore;
          const finalizeStep = (st) => {
            if (universalGuardLoopOfBlock.has(blockId) && st && st.heap !== prevHeap) {
              const hdrs = universalGuardLoopOfBlock.get(blockId);
              for (let hi = 0; hi < hdrs.length; hi++) {
                const h = hdrs[hi];
                if (loopHadOpaqueCall.has(h)) continue;
                const em = loopEntryArrCells.get(h);
                if (!em) continue;
                for (const oid of em.keys()) {
                  if (D.overlayGet(st.heap, oid) !== D.overlayGet(prevHeap, oid)) {
                    loopHadOpaqueCall.add(h);
                    break;
                  }
                }
              }
            }
            let out = st;
            if (out && out.dynIdx && (opaqueWriteRisk || (ctx.epochs.userInvoke || 0) !== userInvokeBefore)) {
              out = D.dropOpaqueDynIdx(out, preservedOpaqueDynKey);
            }
            if (charScannerTailSlices.size > 0 && instr.dest != null && charScannerTailSlices.has(instr._id)) {
              const tailInfo = charScannerTailSlices.get(instr._id);
              const curT = D.getReg(out, tailInfo.cursorReg);
              if (curT && curT.sanitizedFor && curT.sanitizedFor.size > 0) {
                const resV = D.getReg(out, instr.dest);
                if (resV && resV.kind !== D.V.BOTTOM) {
                  const tailFacts = TF.closeAtom(curT.sanitizedFor);
                  const updated = D.disjunctMap(resV, (vv) => {
                    if (!vv || !TF.isLabelled(vv)) return vv;
                    return D.withSanitizedFor(vv, TF.unionFacts(tailFacts, vv.sanitizedFor));
                  });
                  if (updated !== resV) out = D.setReg(out, instr.dest, updated);
                }
              }
            }
            if (postMutated) {
              if (ctx.gens.hasRefinements) out = stripRefinedProps(out);
              if ((ctx.epochs.mutSeq || 0) !== mutSeqBefore) {
                out = D.withMutationEpoch(out, instr._id);
              }
            }
            return out;
          };
          if (splits && splits.length >= 2) {
            ctx.step.instrThrew = false;
            const curLiveCount = (nextActive ? nextActive.length : ai) + (activeStates.length - ai - 1);
            if (curLiveCount + splits.length <= maxIntraBlockSplits) {
              if (!nextActive) nextActive = activeStates.slice(0, ai);
              for (let si = 0; si < splits.length; si++) {
                let sp = finalizeStep(splits[si]);
                const splitThrew = !wasDefiniteThrow && D.isDefiniteThrow(sp);
                let routedToCheck = false;
                if (splitThrew && hasTrailingThrowCheck && ii < instrs.length - 1) {
                  sp = await applyInstruction(ctx, sp, lastInstr);
                  routedToCheck = true;
                }
                nextActive.push({
                  state: D.unfreezeState(sp),
                  instrThrew: splitThrew,
                  threwRoutedToCheck: routedToCheck,
                });
              }
            } else {
              // Sequential splitting calls inside one basic block would otherwise
              // multiply `activeStates` as 2^K. Fold excess splits per throw-class
              // right at the call site and record the MAX_BLOCK_VARIANTS widening
              // assumption on the folded state(s).
              const classes = [null, null, null]; // 0: normal, 1: threwRouted, 2: threwUncaught
              const counts = [0, 0, 0];
              for (let si = 0; si < splits.length; si++) {
                let sp = finalizeStep(splits[si]);
                const splitThrew = !wasDefiniteThrow && D.isDefiniteThrow(sp);
                let routedToCheck = false;
                if (splitThrew && hasTrailingThrowCheck && ii < instrs.length - 1) {
                  sp = await applyInstruction(ctx, sp, lastInstr);
                  routedToCheck = true;
                }
                const fsp = D.freezeState(sp);
                const cls = !splitThrew ? 0 : (routedToCheck ? 1 : 2);
                counts[cls]++;
                if (!classes[cls]) {
                  classes[cls] = fsp;
                } else {
                  classes[cls] = ctx.step.inLoopBlock
                    ? D.widenStates(classes[cls], fsp, { typeDB })
                    : D.joinStates(classes[cls], fsp, typeDB);
                }
              }
              let foldAId = null;
              if ((counts[0] > 1 || counts[1] > 1 || counts[2] > 1) && ctx.assumptions) {
                const foldLoc = (instr && module.sourceMap.get(instr._id)) ||
                  { file: module.name || '<input>', line: 0, col: 0, pos: 0 };
                const foldA = ctx.assumptions.raise(
                  REASONS.LOOP_WIDENING,
                  'block ' + blockId + ' reached MAX_BLOCK_VARIANTS (' + BOUNDS.MAX_BLOCK_VARIANTS +
                    '); sequential call splits coalesced conservatively in place',
                  foldLoc
                );
                foldAId = foldA.id;
              }
              const foldedEntries = [];
              for (let cls = 0; cls < 3; cls++) {
                let st = classes[cls];
                if (!st) continue;
                if (counts[cls] > 1 && foldAId && (!st.assumptionIds || st.assumptionIds.indexOf(foldAId) < 0)) {
                  st = D.deriveState(st, {
                    assumptionIds: Object.freeze((st.assumptionIds || []).concat([foldAId])),
                  });
                }
                foldedEntries.push({
                  state: D.unfreezeState(st),
                  instrThrew: cls !== 0,
                  threwRoutedToCheck: cls === 1,
                });
              }
              if (foldedEntries.length === 1 && !nextActive) {
                entry.state = foldedEntries[0].state;
                entry.instrThrew = foldedEntries[0].instrThrew;
                entry.threwRoutedToCheck = foldedEntries[0].threwRoutedToCheck;
              } else {
                if (!nextActive) nextActive = activeStates.slice(0, ai);
                for (let fi = 0; fi < foldedEntries.length; fi++) {
                  nextActive.push(foldedEntries[fi]);
                }
              }
            }
          } else if (ctx.step.instrThrew) {
            ctx.step.instrThrew = false;
            curState = finalizeStep(curState);
            entry.instrThrew = true;
            if (hasTrailingThrowCheck && ii < instrs.length - 1) {
              curState = await applyInstruction(ctx, curState, lastInstr);
              entry.threwRoutedToCheck = true;
            }
            entry.state = curState;
            if (nextActive) nextActive.push(entry);
          } else {
            entry.state = finalizeStep(curState);
            if (nextActive) nextActive.push(entry);
          }
        }
        if (nextActive) activeStates = nextActive;
      }
      const matchHooks = charScannerMatchBlocks.size > 0 ? charScannerMatchBlocks.get(blockId) : null;
      const perIterPairs = blockPerIterSlots ? blockPerIterSlots.get(blockId) : null;
      for (let ai = 0; ai < activeStates.length; ai++) {
        if (matchHooks) {
          for (let mi = 0; mi < matchHooks.length; mi++) {
            const mh = matchHooks[mi];
            const rv = D.getReg(activeStates[ai].state, mh.reReg);
            if (rv && rv.kind !== D.V.BOTTOM) {
              let list = charScannerRegexes.get(mh.hdrBid);
              if (!list) { list = []; charScannerRegexes.set(mh.hdrBid, list); }
              list.push(rv);
            }
          }
        }
        if (perIterPairs) {
          activeStates[ai].state = flushPerIterationSlots(activeStates[ai].state, fn.id, perIterPairs, typeDB);
        }
        activeStates[ai].state = D.freezeState(activeStates[ai].state);
      }
    } finally {
      ctx.frame.path = prevPath;
      ctx.frame.blockId = prevBlockId;
      ctx.frame.fromBlock = prevFromBlock;
      ctx.step.inLoopBlock = prevInLoopBlock;
      ctx.step.stateAssumptionIds = prevStateIds;
      ctx.frame.activeForInKey = prevForInKey;
      ctx.step.instrThrew = false;
      ctx.step.callSplitStates = prevCallSplitStates;
    }

    const liveOut = [];
    for (let ai = 0; ai < activeStates.length; ai++) {
      const entry = activeStates[ai];
      if (entry.instrThrew && !entry.threwRoutedToCheck) {
        uncaughtThrowStates.push(entry.state);
        thrownStates.push(entry.state);
      } else {
        liveOut.push(entry.state);
      }
    }
    if (liveOut.length === 0) continue;

    // Stash the per-variant out-state(s) and entry predecessor tag for exit collection.
    let outList = variantOutStates.get(blockId);
    if (!outList) { outList = []; variantOutStates.set(blockId, outList); }
    outList[variantIdx] = liveOut.length === 1 ? liveOut[0] : liveOut;
    let fromList = variantOutFrom.get(blockId);
    if (inState._fromBlock) {
      if (!fromList) { fromList = []; variantOutFrom.set(blockId, fromList); }
      fromList[variantIdx] = inState._fromBlock;
    } else if (fromList) {
      fromList[variantIdx] = null;
    }

    // Handle the terminator for each live post-state.
    const term = block.terminator;
    if (!term) continue;

    for (let li = 0; li < liveOut.length; li++) {
      const outState = liveOut[li];
      switch (term.op) {
        case OP.JUMP: {
          enqueue(term.target, outState, blockId);
          break;
        }
        case OP.BRANCH: {
          await handleBranchTerminator(module, cfg, blockId, inState, outState, term, defs, ctx, enqueue);
          break;
        }
        case OP.RETURN: {
          break;
        }
        case OP.THROW: {
          break;
        }
        case OP.SWITCH: {
          for (const c of term.cases) enqueue(c.target, outState, blockId);
          if (term.default) enqueue(term.default, outState, blockId);
          break;
        }
        case OP.UNREACHABLE: break;
        default:
          throw new Error('worklist: unknown terminator ' + term.op);
      }
    }
  }

  // Compact variant lists and record reached blocks in O(|blocks|).
  if (!ctx.walk.reachedBlocks) ctx.walk.reachedBlocks = new Set();
  for (const [blockId, list] of blockVariants) {
    const liveList = list.filter(Boolean);
    blockVariants.set(blockId, liveList);
    if (liveList.length > 0) {
      ctx.walk.reachedBlocks.add(fn.id + ':' + blockId);
    }
  }

  const {
    exitState,
    exitVariants,
    exitVariantReturns,
    returnValue,
    thrownValue,
    thrownHeap,
    thrownPath,
    alwaysThrows,
    mayThrow,
  } = collectFunctionExitSummary(
    module, fn, cfg, initialState, variantOutStates, variantOutFrom, uncaughtThrowStates, thrownStates, ctx, typeDB, defs
  );

  return {
    exitState,
    exitVariants,
    exitVariantReturns,
    blockVariants,
    takenEdges,
    returnValue,
    thrownValue,
    thrownHeap,
    thrownPath,
    thrownStates,
    alwaysThrows,
    mayThrow,
  };
}

module.exports = {
  analyseFunction,
};

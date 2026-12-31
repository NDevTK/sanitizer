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

const { OP } = require('./ir.js');
const D = require('./domain.js');
const { applyInstruction, flushPerIterationSlots } = require('./transfer.js');
const SMT = require('./smt.js');
const TF = require('./taint-facts.js');
const GEN = require('./generations.js');
const { REASONS } = require('./assumptions.js');
const BOUNDS = require('./bounds.js');
const ValueView = require('./value-view.js');
const {
  checkAborted,
  checkBudget,
  summarizeProfileValue,
  profilerEnterFn,
  profilerLeaveFn,
  profilerRecordStep,
  profilerRecordBlock,
  profilerRecordOpaqueOrigin,
  matchProbes,
  recordProbeObservation,
} = require('./pipeline/context.js');
const { bakePhis, computeBlockLiveRefProps, computeBlockDynIdxRelevance } = require('./worklist/liveness.js');
const {
  refineForBranch,
  noteMethodTamper,
  refinementContradicts,
} = require('./worklist/refine.js');
const {
  stringShrinkMaxLen,
  readShrinkMeasure,
  mergeWidenGen,
  insertVariant,
  stripRefinedProps,
  pruneDeadRefProps,
  receiverMayBeNonOrdinary,
} = require('./worklist/variants.js');
const { getFnCfgAnalysis } = require('./worklist/cfg-analysis.js');
const { collectFunctionExitSummary } = require('./worklist/exit-summary.js');
const {
  narrowValidatedArrayOnExit,
  narrowCharScannerOnExit,
  narrowIndexOfReplaceOnExit,
  extractIndexOfTailFacts,
} = require('./worklist/loop-exit-narrow.js');
const {
  hasLabels,
  recordInstrTaintSite,
  recordTerminatorTaintSite,
  stampBlockControlTaint,
  computeControlDependentBlocks,
} = require('./taint-sites.js');

function valueHasUntaggedOpaque(val) {
  if (!val || val.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(val);
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v) continue;
    if (v.kind === D.V.TOP) return true;
    if (v.kind === D.V.OPAQUE && !v.typeName && !v.jsonDecoded && !v.jsonOrProto) return true;
  }
  return false;
}

function collectInstrInputEntries(state, instr) {
  const out = [];
  const pushReg = (label, reg) => {
    if (reg == null) return;
    out.push({ label, value: D.getReg(state, reg) });
  };
  pushReg('callee', instr.callee);
  pushReg('this', instr.thisArg);
  pushReg('obj', instr.object);
  pushReg('key', instr.key);
  pushReg('val', instr.value);
  pushReg('left', instr.left);
  pushReg('right', instr.right);
  pushReg('arg', instr.arg);
  pushReg('operand', instr.operand);
  pushReg('target', instr.target);
  pushReg('src', instr.src);
  pushReg('iter', instr.iterable);
  if (Array.isArray(instr.args)) {
    for (let i = 0; i < instr.args.length; i++) {
      pushReg('arg' + i, instr.args[i]);
    }
  }
  return out;
}

function summarizeInstrExtras(instr) {
  const parts = [];
  if (instr.propName != null) parts.push('prop=' + JSON.stringify(instr.propName));
  if (instr.methodName != null) parts.push('method=' + JSON.stringify(instr.methodName));
  if (instr.name != null) parts.push('name=' + JSON.stringify(instr.name));
  if (instr.operator != null) parts.push('op=' + JSON.stringify(instr.operator));
  return parts;
}

function isPrimitiveWorklistVal(v) {
  if (!v || v.kind === D.V.BOTTOM || v.kind === D.V.CONCRETE ||
      v.kind === D.V.INTERVAL || v.kind === D.V.REGEX || v.kind === D.V.SYMBOL) {
    return true;
  }
  if (v.kind === D.V.ONE_OF) return true;
  if (v.kind === D.V.OPAQUE && v.typeName &&
      (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean')) {
    return true;
  }
  if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
    for (let di = 0; di < v.variants.length; di++) {
      if (!isPrimitiveWorklistVal(v.variants[di])) return false;
    }
    return true;
  }
  return false;
}

function propOpMayInvokeUserCode(ctx, curState, recvVal, isWrite) {
  if (!recvVal || recvVal.kind === D.V.BOTTOM) return false;
  const bpTouched = !!(ctx.tamper && ctx.tamper.builtinProtoTouched);
  const isDisj = recvVal.kind === D.V.DISJUNCT && Array.isArray(recvVal.variants);
  const rvs = isDisj ? recvVal.variants : null;
  const len = isDisj ? rvs.length : 1;
  for (let ri = 0; ri < len; ri++) {
    const rv = isDisj ? rvs[ri] : recvVal;
    if (!rv || rv.kind === D.V.BOTTOM) continue;
    if (rv.kind === D.V.TOP) return true;
    if (rv.kind === D.V.OBJECT) {
      if (bpTouched) return true;
      let curId = rv.objId;
      let seen = null;
      let hops = 0;
      while (curId) {
        if (hops > 0) {
          if (!seen) seen = new Set([rv.objId]);
          if (seen.has(curId)) break;
          seen.add(curId);
        }
        hops++;
        const c = D.overlayGetRaw(curState.heap, curId);
        if (!c) return true;
        if (D.cellMeta(c, 'proxyTarget') || D.cellMeta(c, 'hasAccessor') ||
            D.cellMeta(c, 'protoOpaque') || c.protoUnknown) {
          return true;
        }
        if (isWrite ? (c.setters || c.symbolSetters) : (c.getters || c.symbolGetters)) {
          return true;
        }
        const p = c.proto;
        if (!p || p.kind === D.V.CONCRETE || p.kind === D.V.BOTTOM) break;
        if (p.kind === D.V.OBJECT && p.objId) {
          curId = p.objId;
        } else {
          return true;
        }
      }
      continue;
    }
    if (bpTouched) return true;
  }
  return false;
}

// Returns: 0 = may mutate args/this, 1 = analyzed or pure-read call, 2 = mutates only this (pure read args).
function classifyCallMutation(curState, instr, calleeVal) {
  if (instr.op !== OP.CALL || !calleeVal || calleeVal.kind === D.V.BOTTOM) return 0;
  const isDisj = calleeVal.kind === D.V.DISJUNCT && Array.isArray(calleeVal.variants);
  const cvs = isDisj ? calleeVal.variants : null;
  const len = isDisj ? cvs.length : 1;
  if (len === 0) return 0;
  let mutatesOnlyThis = false;
  for (let ci = 0; ci < len; ci++) {
    const cv = isDisj ? cvs[ci] : calleeVal;
    if (!cv) return 0;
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
    return 0;
  }
  return mutatesOnlyThis ? 2 : 1;
}

function isPureZeroTrapCallInstr(curState, instr) {
  if (instr.op !== OP.CALL || (instr.spreadIndices && instr.spreadIndices.length > 0)) return false;
  const cVal = D.getReg(curState, instr.callee);
  if (!cVal || cVal.kind === D.V.BOTTOM) return false;
  const isDisj = cVal.kind === D.V.DISJUNCT && Array.isArray(cVal.variants);
  const cvs = isDisj ? cVal.variants : null;
  const len = isDisj ? cvs.length : 1;
  if (len === 0) return false;
  for (let ci = 0; ci < len; ci++) {
    const cv = isDisj ? cvs[ci] : cVal;
    if (!cv || cv.kind !== D.V.BOUND_METHOD) return false;
    const m = cv.methodName;
    const o = cv.ownerType;
    const ns = cv.namespaceName;
    const okPure =
      (m === 'isArray' && (o === 'GlobalArrayCtor' || o === 'Array' || ns === 'Array')) ||
      (m === 'isView' && (o === 'GlobalArrayBufferCtor' || o === 'ArrayBuffer' || ns === 'ArrayBuffer')) ||
      (m === 'is' && (o === 'GlobalObjectCtor' || o === 'Object' || ns === 'Object')) ||
      ((m === 'isNaN' || m === 'isFinite' || m === 'isInteger' || m === 'isSafeInteger') &&
        (o === 'GlobalNumber' || o === 'Number' || ns === 'Number'));
    if (!okPure) return false;
  }
  return true;
}

function heapDiffersFromSnapshot(h, prevHeap) {
  if (!h || h === prevHeap) return false;
  if (prevHeap && prevHeap._mutable && (!prevHeap.own || prevHeap.own.size === 0) && h === prevHeap.parent) return false;
  return true;
}

// Cooperative cancellation. Every `await` inside the engine resolves
// through the microtask queue, so a timer (`setTimeout(() =>
// ac.abort(), ms)`, `AbortSignal.timeout(ms)`) — a macrotask — could
// not run before the whole analysis finished. When a signal is
// supplied, the worklist hands control back to the event loop once
// per `ABORT_YIELD_INTERVAL_MS` of wall-clock time so pending aborts
// are observed promptly. This is scheduling granularity only: it never
// changes what is analysed or the result.
const ABORT_YIELD_INTERVAL_MS = 25;

// Tier 1/2 worklist scheduling granularity constants (pure ordering/slicing:
// never approximate or drop states; full completion reaches the identical fixpoint).
const WTO_QUANTUM_PASSES = 3;
const WTO_QUANTUM_STEPS = 64;
const INITIAL_CALL_SLICE_STEPS = 128;
const INITIAL_CALL_SLICE_MS = 250;

function isSliceHit(slice) {
  let cur = slice;
  while (cur) {
    if (cur.hit) return true;
    cur = cur.parent;
  }
  return false;
}

function tickSlice(slice, ctx) {
  let cur = slice;
  let anyHit = false;
  const stepSeq = ctx && ctx.walk ? ctx.walk.stepSeq : 0;
  while (cur) {
    if (cur.hit) {
      anyHit = true;
      cur = cur.parent;
      continue;
    }
    if (cur.onlyWhenCallbacks && (!ctx || !ctx.events || !ctx.events.registeredCallbacks || ctx.events.registeredCallbacks.length === 0)) {
      cur = cur.parent;
      continue;
    }
    if (cur.remaining != null) {
      cur.remaining--;
      if (cur.remaining <= 0) {
        cur.hit = true;
        anyHit = true;
      }
    }
    if (!cur.hit && cur.totalStepLimit != null && ctx && ctx.budget && ctx.budget.steps >= cur.totalStepLimit) {
      cur.hit = true;
      anyHit = true;
    }
    if (!cur.hit && cur.deadlineMs != null && (stepSeq & 15) === 0 && Date.now() >= cur.deadlineMs) {
      cur.hit = true;
      anyHit = true;
    }
    cur = cur.parent;
  }
  return anyHit;
}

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

// Bounce through one microtask hop every 64 nested worklist walks so deep
// non-recursive call chains never overflow V8's JS call stack while normal
// call depths stay 100% synchronous without Promise allocations.
const SYNC_CALL_DEPTH_STRIDE = 64;

function analyseFunctionCore(module, fn, initialState, ctx, opts) {
  if (ctx && !ctx.analyseFunction) ctx.analyseFunction = analyseFunction;
  if (ctx && ctx.walk && ((ctx.walk.activeSlice && isSliceHit(ctx.walk.activeSlice)) || ctx.walk.yieldedForColdCallee)) {
    return {
      exitState: initialState,
      exitVariants: [],
      thrownStates: [],
      blockVariants: new Map(),
      takenEdges: new Set(),
      returnValue: D.bottom(),
      partial: false,
      sliced: true,
    };
  }
  if (ctx && ctx.budget && checkBudget(ctx.budget, fn, null, false)) {
    return {
      exitState: initialState,
      exitVariants: [initialState],
      thrownStates: [],
      blockVariants: new Map(),
      reachedBlocks: new Set(),
      takenEdges: new Set(),
      returnValue: D.opaque([], null, (fn && fn.loc) || null),
      partial: true,
      sliced: false,
    };
  }
  let sess;
  if (opts && opts.sessionBox) {
    if (!opts.sessionBox.session) {
      opts.sessionBox.session = createWorklistSession(module, fn, initialState, ctx, opts);
    }
    sess = opts.sessionBox.session;
  } else {
    sess = createWorklistSession(module, fn, initialState, ctx, opts);
  }
  return sess.step(opts && opts.slice ? opts.slice : null);
}

async function analyseFunctionAsync(module, fn, initialState, ctx, opts) {
  return await analyseFunctionCore(module, fn, initialState, ctx, opts);
}

function analyseFunction(module, fn, initialState, ctx, opts) {
  if (opts && opts.allowSync) return analyseFunctionCore(module, fn, initialState, ctx, opts);
  return analyseFunctionAsync(module, fn, initialState, ctx, opts);
}

function makeKey(blockId, variantIdx) {
  return blockId + ':' + variantIdx;
}

function heapLess(a, b) {
  if (a.wave !== b.wave) return a.wave < b.wave;
  const ka = a.key;
  const kb = b.key;
  const len = ka.length < kb.length ? ka.length : kb.length;
  for (let i = 0; i < len; i++) {
    if (ka[i] !== kb[i]) return ka[i] < kb[i];
  }
  if (ka.length !== kb.length) return ka.length < kb.length;
  return a.seq < b.seq;
}

function isBoundedLoopLen(lv) {
  const maxIters = BOUNDS.MAX_EXACT_LOOP_ITERATIONS;
  return !!(lv && (
    (lv.kind === D.V.CONCRETE && typeof lv.value === 'number' && Number.isInteger(lv.value) && lv.value >= 0 && lv.value <= maxIters) ||
    (lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0 &&
      lv.values.every(x => typeof x === 'number' && Number.isInteger(x) && x >= 0 && x <= maxIters)) ||
    (lv.kind === D.V.INTERVAL && lv.isInt && Number.isInteger(lv.lo) && Number.isInteger(lv.hi) &&
      lv.lo >= 0 && lv.hi >= lv.lo && lv.hi <= maxIters)
  ));
}

function isFormulaFalse(f) {
  return !!(f && f.value && f.value.kind === 'bool' && f.value.val === false);
}

function isFormulaTrue(f) {
  return !!(f && f.value && f.value.kind === 'bool' && f.value.val === true);
}

function recordBranchProbe(module, fn, blockId, ctx, term, cond, thenTaken, elseTaken) {
  if (!ctx || !ctx.probes) return;
  const termLoc = (module.sourceMap && term._id != null && module.sourceMap.get(term._id)) ||
    { file: module.name, line: 0, col: 0, pos: 0 };
  const hits = matchProbes(ctx.probes, termLoc, fn, OP.BRANCH);
  if (!hits) return;
  recordProbeObservation(ctx.probes, hits, ctx, termLoc, fn, blockId, {
    kind: 'branch',
    op: OP.BRANCH,
    cond: ValueView.projectValue(cond),
    condSummary: summarizeProfileValue(cond, 12),
    thenTaken: !!thenTaken,
    elseTaken: !!elseTaken,
  });
}

function finishBranchOutcome(sess, blockId, term, cond, trueState, falseState, trueEdge, falseEdge, trueDead, falseDead, prunedByCallerPath, varPath, condForm) {
  const ctx = sess.ctx;
  if (prunedByCallerPath) {
    ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
    if (varPath.incompatible || (condForm && condForm.incompatible)) {
      ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
    }
  }
  if (ctx && ctx.probes) {
    recordBranchProbe(sess.module, sess.fn, blockId, ctx, term, cond, !trueDead, !falseDead);
  }
  if (!trueDead && !falseDead) {
    sess.disableConcreteLoopsForBlock(blockId);
    if (hasLabels(cond)) sess.markTaintedCtrlSplit(blockId, cond.labels);
  }
  if (!trueDead) {
    sess.enqueue(term.trueTarget, D.withPath(trueState, trueEdge), blockId);
  }
  if (!falseDead) {
    sess.enqueue(term.falseTarget, D.withPath(falseState, falseEdge), blockId);
  }
}

function addPathDeltaSyms(bts, varPath, p) {
  if (!p || p === varPath) return;
  const dRes = SMT.extractPathDelta(varPath, p);
  const src = (dRes.ok && dRes.delta) ? dRes.delta : p;
  if (src && src.sorts) {
    for (const sn in src.sorts) bts.add(sn);
  }
}

// D6: 5-layer reachability cascade for OP.BRANCH terminators. Every check goes
// through all 5 layers in order, stopping at the first layer that can decide.
function handleBranchTerminator(sess, blockId, inState, state, term) {
  const module = sess.module;
  const fn = sess.fn;
  const cfg = sess.cfg;
  const defs = sess.defs;
  const ctx = sess.ctx;
  const varPath = state.path;
  const rawCond = term.cond ? D.overlayGet(state.regs, term.cond) : undefined;
  const cond = rawCond || D.bottom();
  if (rawCond && rawCond.kind === D.V.BOTTOM) {
    if (ctx && ctx.probes) recordBranchProbe(module, fn, blockId, ctx, term, cond, false, false);
    return;
  }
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
    if (ctx && ctx.probes) recordBranchProbe(module, fn, blockId, ctx, term, cond, true, false);
    sess.enqueue(term.trueTarget, nextState, blockId);
    return;
  }
  if (truthy === false) {
    if (ctx && ctx.probes) recordBranchProbe(module, fn, blockId, ctx, term, cond, false, true);
    sess.enqueue(term.falseTarget, state, blockId);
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
      addPathDeltaSyms(bts, varPath, trueState.path);
      addPathDeltaSyms(bts, varPath, falseState.path);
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
    const needTrueSmt = !trueDead && SMT.hasSym(trueEdge) && !trueEdge.incompatible && !SMT.tryWitnessSat(trueEdge);
    const needFalseSmt = !falseDead && SMT.hasSym(falseEdge) && !falseEdge.incompatible && !SMT.tryWitnessSat(falseEdge);
    if (needTrueSmt || needFalseSmt) {
      return (async () => {
        const termLoc = (module.sourceMap && term._id != null && module.sourceMap.get(term._id)) ||
          { file: module.name, line: 0, col: 0, pos: 0 };
        if (needTrueSmt) {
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
        if (needFalseSmt) {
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
        finishBranchOutcome(sess, blockId, term, cond, trueState, falseState, trueEdge, falseEdge, trueDead, falseDead, prunedByCallerPath, varPath, condForm);
      })();
    }
  }

  finishBranchOutcome(sess, blockId, term, cond, trueState, falseState, trueEdge, falseEdge, trueDead, falseDead, prunedByCallerPath, varPath, condForm);
}

function addDynKeepReg(keepSet, baseKeep, r) {
  if (typeof r === 'string' && !keepSet.has(r)) {
    if (keepSet === baseKeep) keepSet = new Set(baseKeep);
    keepSet.add(r);
  }
  return keepSet;
}

function ensureFnWorklistMeta(fn, cfg, isTopFn, cfgInfo) {
  if (fn._wlMeta && fn._wlMeta.isTopFn === isTopFn) return fn._wlMeta;
  const {
    liveAfterPhis,
    ctrlAfterPhis,
    backPreds,
    exactArrLoops,
    loopNoMergeRegs,
    exactForInLoopOfBlock,
    exactArrLoopOfBlock,
    shrinkLoopOfBlock,
    universalArrGuardLoops,
    universalGuardLoopOfBlock,
    charScannerLoops,
    charScannerMatchBlocks,
    indexOfReplaceLoops,
    pureBackEdgeLatches,
    straightLineLatchTails,
    allLoopBlocks,
    enclosingLoopHeaders,
    topoLevel,
    blockOrder,
    wtoFwdKey,
    wtoBackKey,
  } = cfgInfo;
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
    if (!fn._paramAliasRegs) {
      const pa = new Set();
      if (Array.isArray(fn.params) && fn.params.length > 0) {
        for (let pi = 0; pi < fn.params.length; pi++) {
          if (typeof fn.params[pi] === 'string') pa.add(fn.params[pi]);
        }
        if (pa.size > 0 && cfg && cfg.blocks) {
          let changed = true;
          while (changed) {
            changed = false;
            for (const [, blk] of cfg.blocks) {
              const ins = blk && blk.instructions;
              if (!ins) continue;
              for (let ii = 0; ii < ins.length; ii++) {
                const inst = ins[ii];
                if (!inst || inst.dest == null || pa.has(inst.dest)) continue;
                if (inst.op === OP.PHI && Array.isArray(inst.incoming)) {
                  for (let ki = 0; ki < inst.incoming.length; ki++) {
                    const inc = inst.incoming[ki];
                    if (inc && typeof inc.value === 'string' && pa.has(inc.value)) {
                      pa.add(inst.dest);
                      changed = true;
                      break;
                    }
                  }
                } else if (inst.op === OP.CALL && Array.isArray(inst.args) &&
                    inst.args.length === 1 && pa.has(inst.args[0]) &&
                    (inst.thisArg == null || inst.methodName === 'String')) {
                  pa.add(inst.dest);
                  changed = true;
                }
              }
            }
          }
        }
      }
      fn._paramAliasRegs = pa;
    }
  }
  let dynParamRegs = null;
  if (!isTopFn) {
    if (!fn._dynParamRegs) {
      const ds = new Set(['__this__']);
      if (Array.isArray(fn.params)) {
        for (let pi = 0; pi < fn.params.length; pi++) {
          if (typeof fn.params[pi] === 'string') ds.add(fn.params[pi]);
        }
      }
      fn._dynParamRegs = ds;
    }
    dynParamRegs = fn._dynParamRegs;
  }
  if (!fn._dynLiveAfterPhis) {
    const defs = fn._defs;
    const dynRefDep = new Map();
    if (defs) {
      const peelStatic = (reg) => {
        let cur = reg;
        const seen = new Set();
        while (cur != null && !seen.has(cur)) {
          seen.add(cur);
          const d = defs.get(cur);
          if (!d) break;
          if (d.op === OP.COPY && d.src != null) { cur = d.src; continue; }
          if (d.op === OP.UN_OP && d.operator === '+' && d.operand != null) { cur = d.operand; continue; }
          if (d.op === OP.GET_PROP && typeof d.propName === 'string' && !d.superProp && !d.propKind && d.object != null) {
            return d.object;
          }
          break;
        }
        return cur;
      };
      for (const [reg, d] of defs) {
        const base = peelStatic(reg);
        if (base != null && base !== reg) {
          dynRefDep.set(reg, base);
        } else if (d && d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
          let common = null;
          let uniform = true;
          for (let i = 0; i < d.incoming.length; i++) {
            const inc = d.incoming[i];
            if (!inc || inc.value == null) { uniform = false; break; }
            const sub = peelStatic(inc.value);
            if (common === null) common = sub;
            else if (common !== sub) { uniform = false; break; }
          }
          if (uniform && common != null && common !== reg) {
            dynRefDep.set(reg, common);
          }
        }
      }
    }
    if (dynRefDep.size === 0 && universalGuardLoopOfBlock.size === 0) {
      fn._dynLiveAfterPhis = liveAfterPhis;
    } else {
      const m = new Map();
      const addWithDeps = (baseSet, extRef, reg) => {
        if (reg == null) return extRef;
        let out = extRef;
        if (!baseSet.has(reg)) {
          if (!out) out = new Set(baseSet);
          out.add(reg);
        }
        let cur = dynRefDep.get(reg);
        if (cur == null) return out;
        let seenDep = null;
        while (cur != null) {
          if (!baseSet.has(cur)) {
            if (!out) out = new Set(baseSet);
            out.add(cur);
          }
          const nextCur = dynRefDep.get(cur);
          if (nextCur == null || nextCur === reg || nextCur === cur) break;
          if (!seenDep) seenDep = new Set([reg, cur]);
          else if (seenDep.has(nextCur)) break;
          else seenDep.add(nextCur);
          cur = nextCur;
        }
        return out;
      };
      for (const [bid, liveSet] of liveAfterPhis) {
        let ext = null;
        for (const r of liveSet) {
          ext = addWithDeps(liveSet, ext, r);
        }
        const guardHdrs = universalGuardLoopOfBlock.get(bid);
        if (guardHdrs) {
          for (let gi = 0; gi < guardHdrs.length; gi++) {
            const gm = universalArrGuardLoops.get(guardHdrs[gi]);
            if (!gm) continue;
            ext = addWithDeps(liveSet, ext, gm.arrReg);
            ext = addWithDeps(liveSet, ext, gm.idxReg);
          }
        }
        m.set(bid, ext || liveSet);
      }
      fn._dynLiveAfterPhis = m;
    }
  }
  const dynLiveAfterPhis = fn._dynLiveAfterPhis;
  const dynBlockRel = computeBlockDynIdxRelevance(fn, fn._defs, universalGuardLoopOfBlock, universalArrGuardLoops);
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
  const branchPhiRefRegs = fn._branchPhiRefRegs || null;
  const blockMeta = new Map();
  if (cfg && cfg.blocks) {
    for (const [bid, blk] of cfg.blocks) {
      const ins = blk && blk.instructions;
      const hasPhis = !!(ins && ins.length > 0 && ins[0].op === OP.PHI);
      const bp = backPreds.get(bid) || null;
      const pureLatchHdr = pureBackEdgeLatches.has(bid) ? pureBackEdgeLatches.get(bid) : null;
      const skipRedundantPureLatch = pureLatchHdr != null && Array.isArray(blk.preds) && blk.preds.length === 1 && (
        (pureBackEdgeLatches.get(blk.preds[0]) === pureLatchHdr &&
          (!blk.terminator || blk.terminator.op !== OP.BRANCH)) ||
        (blk.terminator && blk.terminator.op === OP.JUMP &&
          pureBackEdgeLatches.get(blk.terminator.target) === pureLatchHdr &&
          (!Array.isArray(ins) || ins.every(it => !it || it.op === OP.PHI)))
      );
      let blockKeepDead = keepDeadRegs;
      if (blockKeepDead !== true && branchPhiRefRegs && branchPhiRefRegs.has(bid)) {
        const refRegs = branchPhiRefRegs.get(bid);
        if (!blockKeepDead) {
          blockKeepDead = refRegs;
        } else {
          const combined = new Set(blockKeepDead);
          for (const rr of refRegs) combined.add(rr);
          blockKeepDead = combined;
        }
      }
      let isPureVoidReturn = false;
      if (blk && blk.terminator && blk.terminator.op === OP.RETURN) {
        let ok = true;
        let retIsUndef = blk.terminator.value == null;
        if (Array.isArray(ins)) {
          for (let ii = 0; ii < ins.length; ii++) {
            const it = ins[ii];
            if (!it) continue;
            if (it.op === OP.PHI) continue;
            if (it.op === OP.CONST) {
              if (!retIsUndef && it.dest === blk.terminator.value && it.value === undefined) {
                retIsUndef = true;
              }
              continue;
            }
            ok = false;
            break;
          }
        }
        if (ok && !retIsUndef && fn._defs) {
          const rd = fn._defs.get(blk.terminator.value);
          if (rd && rd.op === OP.CONST && rd.value === undefined) retIsUndef = true;
        }
        isPureVoidReturn = ok && retIsUndef;
      }
      let ownPhiRegSet = null;
      if (bp) {
        ownPhiRegSet = new Set();
        if (hasPhis) {
          for (let pi = 0; pi < ins.length; pi++) {
            const it = ins[pi];
            if (it.op !== OP.PHI) break;
            if (it.dest != null) ownPhiRegSet.add(it.dest);
          }
        }
      }
      let finiteSetIndexKey = null;
      if (blk && !allLoopBlocks.has(bid) &&
          blk.terminator && (blk.terminator.op === OP.JUMP || blk.terminator.op === OP.RETURN) &&
          Array.isArray(blk.instructions) && blk.instructions.length > 0) {
        let definedInBlk = null;
        for (let ii = 0; ii < blk.instructions.length; ii++) {
          const it = blk.instructions[ii];
          if (!it || it.op === OP.PHI) continue;
          if (it.dest != null) {
            if (!definedInBlk) definedInBlk = new Set();
            definedInBlk.add(it.dest);
          }
          if (it.op === OP.SET_INDEX && it.key != null && it.value != null &&
              !(definedInBlk && definedInBlk.has(it.key)) &&
              definedInBlk && definedInBlk.has(it.value)) {
            const needed = new Set([it.value]);
            for (let bi = ii - 1; bi >= 0; bi--) {
              const prev = blk.instructions[bi];
              if (!prev || prev.op === OP.PHI || prev.dest == null || !needed.has(prev.dest)) continue;
              if (typeof prev.left === 'string') needed.add(prev.left);
              if (typeof prev.right === 'string') needed.add(prev.right);
              if (typeof prev.operand === 'string') needed.add(prev.operand);
              if (typeof prev.object === 'string') needed.add(prev.object);
              if (typeof prev.key === 'string') needed.add(prev.key);
              if (typeof prev.value === 'string') needed.add(prev.value);
              if (typeof prev.callee === 'string') needed.add(prev.callee);
              if (typeof prev.thisArg === 'string') needed.add(prev.thisArg);
              if (typeof prev.ctor === 'string') needed.add(prev.ctor);
              if (typeof prev.source === 'string') needed.add(prev.source);
              if (Array.isArray(prev.args)) {
                for (let ai = 0; ai < prev.args.length; ai++) {
                  if (typeof prev.args[ai] === 'string') needed.add(prev.args[ai]);
                }
              }
              if (needed.has(it.key)) break;
            }
            if (needed.has(it.key)) {
              finiteSetIndexKey = it.key;
              break;
            }
          }
        }
      }
      let finiteGetIndexSplits = null;
      if (blk && Array.isArray(blk.instructions) && blk.instructions.length > 0) {
        const ins = blk.instructions;
        const regUsedInInstr = (inst, r) => {
          if (!inst) return false;
          if (inst.left === r || inst.right === r || inst.operand === r ||
              inst.object === r || inst.key === r || inst.value === r ||
              inst.callee === r || inst.thisArg === r || inst.ctor === r ||
              inst.source === r) return true;
          if (Array.isArray(inst.args)) {
            for (let ai = 0; ai < inst.args.length; ai++) {
              if (inst.args[ai] === r) return true;
            }
          }
          if (Array.isArray(inst.entries)) {
            for (let ei = 0; ei < inst.entries.length; ei++) {
              const e = inst.entries[ei];
              if (e && (e.valReg === r || e.keyReg === r || e.reg === r)) return true;
            }
          }
          return false;
        };
        const term = blk.terminator;
        for (let ii = 0; ii < ins.length; ii++) {
          const it = ins[ii];
          if (!it || it.op !== OP.GET_INDEX || it.key == null || it.dest == null) continue;
          const kReg = it.key;
          let usedAfter = !!(term && (term.cond === kReg || term.value === kReg));
          if (!usedAfter) {
            for (let jj = ii + 1; jj < ins.length; jj++) {
              if (regUsedInInstr(ins[jj], kReg)) { usedAfter = true; break; }
            }
          }
          if (usedAfter) {
            if (!finiteGetIndexSplits) finiteGetIndexSplits = new Set();
            finiteGetIndexSplits.add(ii);
          }
        }
      }
      const blkLive = liveAfterPhis.get(bid) || null;
      const liveRegsHashed = blkLive ? D.compileKeyList(blkLive) : null;
      let deadOnlyKeepHashed = null;
      if (blockKeepDead instanceof Set) {
        const deadKeys = [];
        for (const r of blockKeepDead) {
          if (!blkLive || !blkLive.has(r)) deadKeys.push(r);
        }
        const compiled = D.compileKeyList(deadKeys);
        deadOnlyKeepHashed = {
          keys: compiled.keys,
          hashes: compiled.hashes,
          set: deadKeys.length > 12 ? new Set(deadKeys) : null,
        };
      }
      let phiByPred = null;
      if (hasPhis) {
        phiByPred = new Map();
        for (let pi = 0; pi < ins.length; pi++) {
          const instr = ins[pi];
          if (instr.op !== OP.PHI) break;
          const incoming = instr.incoming;
          let seenPreds = null;
          for (let ii = 0; ii < incoming.length; ii++) {
            const inc = incoming[ii];
            const pred = inc.pred;
            let list = phiByPred.get(pred);
            if (!list) { list = []; phiByPred.set(pred, list); }
            let existing = seenPreds ? seenPreds.get(pred) : null;
            if (!existing) {
              existing = { dest: instr.dest, src: inc.value, srcs: null };
              list.push(existing);
              if (incoming.length > 1) {
                if (!seenPreds) seenPreds = new Map();
                seenPreds.set(pred, existing);
              }
            } else {
              if (!existing.srcs) {
                existing.srcs = [existing.src, inc.value];
                existing.src = null;
              } else {
                existing.srcs.push(inc.value);
              }
            }
          }
        }
      }
      const orderFallback = [0, blockOrder.get(bid) || 0];
      blockMeta.set(bid, Object.freeze({
        block: blk,
        hasPhis,
        phiByPred,
        isMultiPred: !!(blk && blk.preds && blk.preds.length > 1),
        exactForInIdx: (blk && blk._exactForInIdx) || null,
        backPreds: bp,
        exactArrLoop: exactArrLoops.get(bid) || null,
        loopNoMerge: loopNoMergeRegs.get(bid) || null,
        pureLatchHdr,
        skipRedundantPureLatch,
        latchTailSpec: (straightLineLatchTails && straightLineLatchTails.get(bid)) || null,
        shrinkLoopHdr: shrinkLoopOfBlock.has(bid) ? shrinkLoopOfBlock.get(bid) : null,
        inLoopBlock: allLoopBlocks.has(bid),
        exactForInLoop: exactForInLoopOfBlock.get(bid) || null,
        exactArrOfBlock: exactArrLoopOfBlock.get(bid) || null,
        liveRegs: blkLive,
        liveRegsHashed,
        dynLiveRegs: dynLiveAfterPhis.get(bid) || null,
        dynRel: (dynBlockRel && dynBlockRel.get(bid)) || null,
        ctrlRegs: ctrlAfterPhis.get(bid) || null,
        enclosingHdrs: enclosingLoopHeaders.get(bid) || null,
        universalGuard: universalArrGuardLoops.get(bid) || null,
        universalGuardOf: universalGuardLoopOfBlock.get(bid) || null,
        charScanner: charScannerLoops.get(bid) || null,
        charScannerMatch: (charScannerMatchBlocks && charScannerMatchBlocks.get(bid)) || null,
        indexOfReplace: indexOfReplaceLoops.get(bid) || null,
        perIterPairs: (blockPerIterSlots && blockPerIterSlots.get(bid)) || null,
        topoLevel: topoLevel.get(bid) || 0,
        wtoFwdKey: wtoFwdKey.get(bid) || orderFallback,
        wtoBackKey: wtoBackKey.get(bid) || orderFallback,
        blockKeepDead,
        deadOnlyKeepHashed,
        isPureVoidReturn,
        ownPhiRegSet,
        finiteSetIndexKey,
        finiteGetIndexSplits,
      }));
    }
  }
  const meta = { isTopFn, keepDeadRegs, dynParamRegs, dynLiveAfterPhis, dynBlockRel, blockPerIterSlots, blockMeta, blockPruneKeep: new Map(), blockPruneKeepHashed: new Map() };
  fn._wlMeta = meta;
  return meta;
}

function isPurePrimitiveKind(val, kind) {
  if (!val || typeof val !== 'object' || val.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(val);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v) return false;
    if (kind === 'string') {
      if (v.kind === D.V.CONCRETE) { if (typeof v.value !== 'string') return false; }
      else if (v.kind === D.V.STR_PATTERN) continue;
      else if (v.kind === D.V.ONE_OF) {
        if (!Array.isArray(v.values) || v.values.length === 0) return false;
        for (let j = 0; j < v.values.length; j++) if (typeof v.values[j] !== 'string') return false;
      } else if (v.kind === D.V.OPAQUE) {
        if (v.typeName !== 'String' || (v.typeNames && (v.typeNames.size !== 1 || !v.typeNames.has('String')))) return false;
      } else {
        return false;
      }
    } else if (kind === 'prim') {
      if (v.kind === D.V.CONCRETE) {
        const t = typeof v.value;
        if (t !== 'string' && t !== 'number' && t !== 'boolean') return false;
      } else if (v.kind === D.V.STR_PATTERN || v.kind === D.V.INTERVAL) {
        continue;
      } else if (v.kind === D.V.ONE_OF) {
        if (!Array.isArray(v.values) || v.values.length === 0) return false;
        for (let j = 0; j < v.values.length; j++) {
          const t = typeof v.values[j];
          if (t !== 'string' && t !== 'number' && t !== 'boolean') return false;
        }
      } else if (v.kind === D.V.OPAQUE) {
        const tn = v.typeName;
        if ((tn !== 'String' && tn !== 'Number' && tn !== 'Boolean') ||
            (v.typeNames && (v.typeNames.size !== 1 || !v.typeNames.has(tn)))) {
          return false;
        }
      } else {
        return false;
      }
    }
  }
  return true;
}

function isPlainTailCell(c, forWrite) {
  if (!c || c.isDomCell) return false;
  if (c.kind !== 'Object' && c.kind !== 'Array' && c.kind !== 'object' && c.kind !== 'ClosureCell') return false;
  if (c.proto !== undefined || c.protos || c.protoUnknown) return false;
  if (c.getters || D.cellMeta(c, 'proxy')) return false;
  if (forWrite && (c.setters || D.cellMeta(c, 'hasNonWritable'))) return false;
  return true;
}

function isProtoCleanForTail(heap, protoId, methodName) {
  const p = heap ? D.overlayGetRaw(heap, protoId) : null;
  if (!p) return true;
  if (D.cellMeta(p, 'computedWrite') || D.cellMeta(p, 'widened') ||
      D.cellMeta(p, 'any') || D.cellMeta(p, 'opaqueSource')) {
    return false;
  }
  if (methodName) {
    if (p.fields && Object.prototype.hasOwnProperty.call(p.fields, methodName)) return false;
    if (p.getters && Object.prototype.hasOwnProperty.call(p.getters, methodName)) return false;
    if (p.setters && Object.prototype.hasOwnProperty.call(p.setters, methodName)) return false;
  } else {
    if ((p.getters && Object.keys(p.getters).length > 0) ||
        (p.setters && Object.keys(p.setters).length > 0)) {
      return false;
    }
  }
  return true;
}

function computeTailLatchBucketKey(state, tailSpec) {
  if (!state || !state.heap || !tailSpec) return null;
  const heap = state.heap;
  if (!isProtoCleanForTail(heap, 'builtin:Object.prototype', null)) return null;
  const parts = [];
  const resolveChainLeaves = (reg, propChain) => {
    let cur = [D.getReg(state, reg)];
    for (let i = 0; i < propChain.length; i++) {
      const prop = propChain[i];
      const next = [];
      const stepOids = [];
      const stk = cur.slice();
      while (stk.length > 0) {
        const v = stk.pop();
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
          for (let vi = 0; vi < v.variants.length; vi++) stk.push(v.variants[vi]);
          continue;
        }
        if (v.kind !== D.V.OBJECT || !v.objId) return null;
        const c = D.overlayGetRaw(heap, v.objId);
        if (!isPlainTailCell(c, false) || !c.fields ||
            !Object.prototype.hasOwnProperty.call(c.fields, prop)) {
          return null;
        }
        stepOids.push(v.objId);
        next.push(c.fields[prop]);
      }
      if (next.length === 0) return null;
      if (stepOids.length > 1) stepOids.sort();
      parts.push(stepOids.join(','));
      cur = next;
    }
    const leaves = [];
    const stk = cur.slice();
    while (stk.length > 0) {
      const v = stk.pop();
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
        for (let vi = 0; vi < v.variants.length; vi++) stk.push(v.variants[vi]);
        continue;
      }
      leaves.push(v);
    }
    return leaves.length > 0 ? leaves : null;
  };
  for (let i = 0; i < tailSpec.calls.length; i++) {
    const tc = tailSpec.calls[i];
    const leaves = resolveChainLeaves(tc.reg, tc.propChain);
    if (!leaves) return null;
    if (tc.isArrayPush) {
      if (leaves.length !== 1) return null;
      const recv = leaves[0];
      if (recv.kind !== D.V.OBJECT || !recv.objId) return null;
      const c = D.overlayGetRaw(heap, recv.objId);
      if (!isPlainTailCell(c, true) || c.kind !== 'Array') return null;
      if (c.fields && Object.prototype.hasOwnProperty.call(c.fields, tc.method)) return null;
      if (!isProtoCleanForTail(heap, 'builtin:Array.prototype', tc.method)) return null;
      parts.push('A:' + recv.objId);
    } else {
      for (let li = 0; li < leaves.length; li++) {
        if (!isPurePrimitiveKind(leaves[li], 'string')) return null;
      }
      if (!isProtoCleanForTail(heap, 'builtin:String.prototype', tc.method)) return null;
      parts.push('S');
    }
  }
  for (let i = 0; i < tailSpec.setProps.length; i++) {
    const sp = tailSpec.setProps[i];
    const leaves = resolveChainLeaves(sp.reg, sp.propChain);
    if (!leaves || leaves.length !== 1) return null;
    const target = leaves[0];
    if (!target || target.kind !== D.V.OBJECT || !target.objId) return null;
    const c = D.overlayGetRaw(heap, target.objId);
    if (!isPlainTailCell(c, true)) return null;
    if (!isProtoCleanForTail(heap, 'builtin:Object.prototype', sp.propName)) return null;
    parts.push('W:' + target.objId);
  }
  for (let i = 0; i < tailSpec.getProps.length; i++) {
    const gp = tailSpec.getProps[i];
    const leaves = resolveChainLeaves(gp.reg, gp.propChain);
    if (!leaves) return null;
    const leafTags = [];
    for (let li = 0; li < leaves.length; li++) {
      const target = leaves[li];
      if (target.kind === D.V.OBJECT && target.objId) {
        const c = D.overlayGetRaw(heap, target.objId);
        if (!isPlainTailCell(c, false)) return null;
        leafTags.push('R:' + target.objId);
      } else if (isPurePrimitiveKind(target, 'prim')) {
        leafTags.push('P');
      } else {
        return null;
      }
    }
    if (leafTags.length > 1) leafTags.sort();
    parts.push(leafTags.join(','));
  }
  return parts.join('|');
}

class WorklistSession {
  constructor(module, fn, initialState, ctx, opts) {
    const cfg = fn.cfg;
    const typeDB = ctx && ctx.typeDB;
    const depthAtCreate = ctx.walk.walkDepth || 0;
    const isCallbackJob = !!(opts && opts.isCallbackJob) || (depthAtCreate === 0 && !!module && fn !== module.top);
    const actId = (opts && opts.actId != null) ? opts.actId : (++ctx.epochs.fnAct);
    const jobKey = isCallbackJob ? ('cb:' + fn.id) : null;
    const cfgInfo = getFnCfgAnalysis(fn, cfg);
    cfgInfo.defs._ctx = ctx;
    const isTopFn = !!(module && fn === module.top);
    const wlMeta = ensureFnWorklistMeta(fn, cfg, isTopFn, cfgInfo);
    const hasUniversalGuards = cfgInfo.universalArrGuardLoops.size > 0;
    const hasCharScanners = cfgInfo.charScannerLoops.size > 0;

    this.module = module;
    this.fn = fn;
    this.cfg = cfg;
    this.ctx = ctx;
    this.typeDB = typeDB;
    this.initialState = initialState;
    this.cfgInfo = cfgInfo;
    this.defs = cfgInfo.defs;
    this.isCallbackJob = isCallbackJob;
    this.actId = actId;
    this.jobKey = jobKey;
    this.isTopFn = isTopFn;
    this.keepDeadRegs = wlMeta.keepDeadRegs;
    this.dynParamRegs = wlMeta.dynParamRegs;
    this.dynLiveAfterPhis = wlMeta.dynLiveAfterPhis;
    this.dynBlockRel = wlMeta.dynBlockRel;
    this.blockPerIterSlots = wlMeta.blockPerIterSlots;
    this.blockMeta = wlMeta.blockMeta;
    this.blockPruneKeep = wlMeta.blockPruneKeep;
    this.blockPruneKeepHashed = wlMeta.blockPruneKeepHashed;

    this.sessJobStarted = false;
    this.sessJobInvalidated = null;
    this.sessEnqueued = false;
    this.entryState = initialState;
    this.latestState = initialState;
    this.done = false;
    this.finalResult = null;
    this.entryCtrlLabels = (ctx && ctx.step && ctx.step.activeCtrlTaintLabels && ctx.step.activeCtrlTaintLabels.size > 0)
      ? new Set(ctx.step.activeCtrlTaintLabels)
      : null;

    // Hot per-session containers.
    this.blockVariants = new Map();
    this.variantOutStates = new Map();
    this.pending = [];
    this.queuedItems = new Map();
    this.enqueueSeq = 0;
    this.uncaughtThrowStates = [];
    this.thrownStates = [];
    this.walkHeapReachCache = { enTrie: null, map: null };

    // Lazy containers — stay null on loop-free / single-block / clean calls.
    this.fnCtrlTaint = null;
    this.takenEdgesByPred = null;
    this.variantOutFrom = null;
    this.shrinkLoopStates = null;
    this.exactArrInitLens = null;
    this.concreteLoopStates = null;
    this.variantConcreteStep = null;
    this.headerWidenGen = null;
    this.variantWidenGen = null;
    this.loopQuantum = null;
    this.loopPendingCount = null;
    this.suspendedBlocks = null;
    this.blockSliceSteps = null;
    this.blockSliceMs = null;
    this.blockPruneTemplates = null;
    this.blockNoMergeCache = null;

    // Loop-narrowing containers — only allocated when the function has those loop shapes.
    this.loopBackEdgeStates = hasUniversalGuards ? new Map() : null;
    this.loopEntryArrCells = hasUniversalGuards ? new Map() : null;
    this.loopHadOpaqueCall = hasUniversalGuards ? new Set() : null;
    this.charScannerSkipVals = hasCharScanners ? new Map() : null;
    this.charScannerFlushRepls = hasCharScanners ? new Map() : null;
    this.charScannerInitAccs = hasCharScanners ? new Map() : null;
    this.charScannerRegexes = hasCharScanners ? new Map() : null;
    this.charScannerBackVisited = hasCharScanners ? new Set() : null;

    // Transient per-block / per-enqueue cursors.
    this.currentConcreteStep = null;
    this.currentWidenGen = null;
    this.currentInFromBlock = null;
    this.activeTombstoneBlockId = null;

    this._insertOpts = {
      wideningJoin: false,
      liveRegs: null,
      liveRegsHashed: null,
      keepDeadRegs: null,
      deadOnlyKeepHashed: null,
      exactForInIdxReg: null,
      exactLatchJoin: false,
      exactLatchShrinkSpec: null,
      noMergeRegs: null,
      typeDB: ctx.typeDB,
      ctrlRegs: null,
      ctrlProps: cfgInfo.ctrlProps,
      singleUseReadRegs: cfgInfo.singleUseReadRegs,
      branchOnlyRegs: cfgInfo.branchOnlyRegs,
      latchJoin: false,
      exitJoin: false,
      exactShrinkSpec: null,
      outerShrinkCand: null,
      ownLoopPhiRegs: null,
      entryHeap: initialState.heap,
      ctrlLengthRegs: cfgInfo.ctrlLengthRegs,
      ctrlPropScope: cfgInfo.ctrlPropScope,
      diagOut: null,
      inLoopBlock: false,
      inExactLoop: false,
      allEnclosingExact: false,
      outerShrinkReg: null,
      thresholdsByReg: null,
      exactConcreteStep: null,
      bodyConcreteStep: null,
      heapReachCache: this.walkHeapReachCache,
      inWidenGen: null,
      variantGenList: null,
      onTombstone: WorklistSession.prototype._onTombstone,
      onTombstoneCtx: this,
    };
  }

  getBlockCtrlLabels(bid) {
    const local = this.fnCtrlTaint ? this.fnCtrlTaint.get(bid) : null;
    const entryCtrlLabels = this.entryCtrlLabels;
    if (!entryCtrlLabels) return local || null;
    if (!local) return entryCtrlLabels;
    const merged = new Set(entryCtrlLabels);
    for (const l of local) merged.add(l);
    return merged;
  }

  markTaintedCtrlSplit(bid, labels) {
    const ctx = this.ctx;
    if (!labels || labels.size === 0 || (ctx && ctx.taintEnabled === false)) return;
    const depBlocks = computeControlDependentBlocks(this.cfg, bid);
    if (depBlocks.length === 0) return;
    let fnCtrlTaint = this.fnCtrlTaint;
    if (!fnCtrlTaint) {
      fnCtrlTaint = new Map();
      this.fnCtrlTaint = fnCtrlTaint;
    }
    for (let i = 0; i < depBlocks.length; i++) {
      const dbid = depBlocks[i];
      let set = fnCtrlTaint.get(dbid);
      if (!set) {
        set = new Set();
        fnCtrlTaint.set(dbid, set);
      }
      let added = false;
      for (const l of labels) {
        if (!set.has(l)) { set.add(l); added = true; }
      }
      if (added && this.blockVariants.has(dbid)) {
        stampBlockControlTaint(ctx, this.module, this.fn, dbid, labels);
      }
    }
  }

  buildTakenEdgesSet() {
    const out = new Set();
    const byPred = this.takenEdgesByPred;
    if (!byPred) return out;
    for (const [pred, tgts] of byPred) {
      if (typeof tgts === 'string') {
        out.add(pred + '\0' + tgts);
      } else {
        for (const tgt of tgts) out.add(pred + '\0' + tgt);
      }
    }
    return out;
  }

  recordExactArrEntryLen(hdrBid, arrVal, heap) {
    let exactArrInitLens = this.exactArrInitLens;
    if (!exactArrInitLens) {
      exactArrInitLens = new Map();
      this.exactArrInitLens = exactArrInitLens;
    }
    let m = exactArrInitLens.get(hdrBid);
    if (!m) { m = new Map(); exactArrInitLens.set(hdrBid, m); }
    if (!arrVal || arrVal.kind === D.V.BOTTOM) {
      m.set('__deferred__', true);
      return;
    }
    let recorded = false;
    const isDisj = arrVal.kind === D.V.DISJUNCT && Array.isArray(arrVal.variants);
    const vs = isDisj ? arrVal.variants : null;
    const len = isDisj ? vs.length : 1;
    for (let i = 0; i < len; i++) {
      const v = isDisj ? vs[i] : arrVal;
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
  }

  checkExactArrInitBound(hdrBid, key, maxLen) {
    const exactArrInitLens = this.exactArrInitLens;
    if (!exactArrInitLens) return false;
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
  }

  disableConcreteLoopsForBlock(bid) {
    const bm = this.blockMeta.get(bid);
    const hdrs = bm ? bm.enclosingHdrs : null;
    if (!hdrs) return;
    const clsMap = this.concreteLoopStates;
    for (let hi = 0; hi < hdrs.length; hi++) {
      const h = hdrs[hi];
      if (clsMap) {
        const cls = clsMap.get(h);
        if (cls) cls.disabled = true;
      }
      if (this.currentConcreteStep && this.currentConcreteStep.startsWith(h + ':')) {
        this.currentConcreteStep = null;
      }
    }
  }

  _onTombstone(idx) {
    const bid = this.activeTombstoneBlockId;
    if (this.suspendedBlocks && this.suspendedBlocks.size > 0) this.suspendedBlocks.delete(makeKey(bid, idx));
    const oList = this.variantOutStates.get(bid);
    if (oList && idx < oList.length) oList[idx] = null;
    if (this.variantOutFrom) {
      const fList = this.variantOutFrom.get(bid);
      if (fList && idx < fList.length) fList[idx] = null;
    }
    if (this.variantConcreteStep) {
      const sList = this.variantConcreteStep.get(bid);
      if (sList && idx < sList.length) sList[idx] = null;
    }
  }

  pushHeapItem(item) {
    this.queuedItems.set(item.keyStr, item);
    const bm = this.blockMeta.get(item.blockId);
    const hdrs = bm ? bm.enclosingHdrs : null;
    if (hdrs) {
      let lpc = this.loopPendingCount;
      if (!lpc) { lpc = new Map(); this.loopPendingCount = lpc; }
      for (let hi = 0; hi < hdrs.length; hi++) {
        const h = hdrs[hi];
        lpc.set(h, (lpc.get(h) || 0) + 1);
      }
    }
    const pending = this.pending;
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

  dequeueVariant() {
    const pending = this.pending;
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
    this.queuedItems.delete(top.keyStr);
    const bm = this.blockMeta.get(top.blockId);
    const hdrs = bm ? bm.enclosingHdrs : null;
    if (hdrs && this.loopPendingCount) {
      const lpc = this.loopPendingCount;
      for (let hi = 0; hi < hdrs.length; hi++) {
        const h = hdrs[hi];
        const nextC = (lpc.get(h) || 0) - 1;
        if (nextC > 0) lpc.set(h, nextC);
        else lpc.delete(h);
      }
    }
    return top;
  }

  repushItem(blockId, variantIdx, wave, wtoKey, waitLoopHdr, keepSeq) {
    const keyStr = makeKey(blockId, variantIdx);
    const existing = this.queuedItems.get(keyStr);
    if (existing) {
      if (waitLoopHdr === null && existing.waitLoopHdr !== null) {
        existing.waitLoopHdr = null;
      }
      return;
    }
    this.pushHeapItem({ keyStr, blockId, variantIdx, wave, key: wtoKey, seq: keepSeq != null ? keepSeq : ++this.enqueueSeq, waitLoopHdr });
  }

  // Advance a paused top-level session across a budget-sliced `<script>`
  // boundary straight to `targetBlockId` (the next script's post-boundary
  // merge block), preserving accumulated heap/global state while clearing
  // unfinished blocks from the sliced script and soundly seeding any
  // uninitialized PHI destinations on `targetBlockId`.
  advanceToBlock(targetBlockId, seedState) {
    this.pending.length = 0;
    this.queuedItems.clear();
    if (this.suspendedBlocks) this.suspendedBlocks.clear();
    if (this.loopPendingCount) this.loopPendingCount.clear();
    const target = this.cfg && this.cfg.blocks ? this.cfg.blocks.get(targetBlockId) : null;
    if (!target || !seedState) return false;
    let next = D.deriveState(D.clearThrows(seedState), { _fromBlock: null });
    const instrs = target.instructions || [];
    const loc = (this.module && this.module.name)
      ? { file: this.module.name, line: 0, col: 0, pos: 0 }
      : null;
    for (let i = 0; i < instrs.length; i++) {
      const ins = instrs[i];
      if (!ins || ins.op !== OP.PHI) break;
      if (ins.dest == null) continue;
      let joined = D.bottom();
      const inc = ins.incoming || [];
      for (let j = 0; j < inc.length; j++) {
        const iv = inc[j] && inc[j].value != null ? D.getReg(next, inc[j].value) : null;
        if (iv && iv.kind !== D.V.BOTTOM) {
          joined = joined.kind === D.V.BOTTOM ? iv : D.join(joined, iv, this.typeDB);
        }
      }
      if (joined.kind === D.V.BOTTOM) {
        joined = D.opaque([], null, loc);
      }
      next = D.setReg(next, ins.dest, joined);
    }
    const frozen = D.freezeState(next);
    this.latestState = frozen;
    this.enqueue(targetBlockId, frozen, null);
    return true;
  }

  hasPendingSibling(maxWave, maxTopoLevel, excludeLoopHdr, excludeBlockId) {
    const pending = this.pending;
    const blockMeta = this.blockMeta;
    for (let pi = 0; pi < pending.length; pi++) {
      const p = pending[pi];
      if (p.waitLoopHdr != null || p.wave > maxWave) continue;
      if (excludeBlockId != null && p.blockId === excludeBlockId) continue;
      const pbm = blockMeta.get(p.blockId);
      if ((pbm ? pbm.topoLevel : 0) > maxTopoLevel) continue;
      if (excludeLoopHdr != null) {
        const ph = pbm ? pbm.enclosingHdrs : null;
        if (ph && ph.indexOf(excludeLoopHdr) !== -1) continue;
      }
      return true;
    }
    return false;
  }

  enqueueVariant(blockId, variantIdx, isBackEdge, fromBlock) {
    const blockMeta = this.blockMeta;
    const bm = blockMeta.get(blockId);
    const keyStr = makeKey(blockId, variantIdx);
    // Outermost enclosing loop exited by `fromBlock -> blockId`, if any.
    let waitLoopHdr = null;
    const toHdrs = bm ? bm.enclosingHdrs : null;
    if (fromBlock != null) {
      const fbm = blockMeta.get(fromBlock);
      const fromHdrs = fbm ? fbm.enclosingHdrs : null;
      if (fromHdrs && fromHdrs.length > 0) {
        for (let hi = 0; hi < fromHdrs.length; hi++) {
          const h = fromHdrs[hi];
          if (!toHdrs || toHdrs.indexOf(h) === -1) {
            waitLoopHdr = h;
            break;
          }
        }
      }
    }
    const existing = this.queuedItems.get(keyStr);
    if (existing) {
      if (waitLoopHdr === null && existing.waitLoopHdr !== null) {
        existing.waitLoopHdr = null;
      }
      return;
    }
    let wave = 0;
    if (isBackEdge) {
      let lqMap = this.loopQuantum;
      if (!lqMap) { lqMap = new Map(); this.loopQuantum = lqMap; }
      let q = lqMap.get(blockId);
      if (!q) { q = { wave: 0, passes: 0, steps: 0 }; lqMap.set(blockId, q); }
      q.passes++;
      if ((q.passes >= WTO_QUANTUM_PASSES || q.steps >= WTO_QUANTUM_STEPS) &&
          this.hasPendingSibling(q.wave, bm ? bm.topoLevel : 0, blockId)) {
        q.wave++;
        q.passes = 0;
        q.steps = 0;
      }
    }
    const lqMap = this.loopQuantum;
    if (toHdrs && lqMap) {
      for (let hi = 0; hi < toHdrs.length; hi++) {
        const h = toHdrs[hi];
        const q = lqMap.get(h);
        if (q) {
          if (!isBackEdge && q.steps >= WTO_QUANTUM_STEPS) {
            const hbm = blockMeta.get(h);
            if (this.hasPendingSibling(q.wave, hbm ? hbm.topoLevel : 0, h)) {
              q.wave++;
              q.passes = 0;
              q.steps = 0;
            }
          }
          if (q.wave > wave) wave = q.wave;
        }
      }
    }
    if (waitLoopHdr != null && lqMap) {
      const lq = lqMap.get(waitLoopHdr);
      if (lq && lq.wave > wave) wave = lq.wave;
    }
    const wtoKey = bm
      ? (isBackEdge ? bm.wtoBackKey : bm.wtoFwdKey)
      : [0, 0];
    this.pushHeapItem({ keyStr, blockId, variantIdx, wave, key: wtoKey, seq: ++this.enqueueSeq, waitLoopHdr });
  }

  enqueue(blockId, state, fromBlock) {
    const module = this.module;
    const fn = this.fn;
    const cfg = this.cfg;
    const ctx = this.ctx;
    const typeDB = this.typeDB;
    const isTopFn = this.isTopFn;
    const dynParamRegs = this.dynParamRegs;
    const blockVariants = this.blockVariants;
    const blockMeta = this.blockMeta;
    const cfgInfo = this.cfgInfo;
    const {
      defs,
      noMergeRegs,
      exactArrLoops,
      charScannerLoops,
      charScannerEdgeMap,
      indexOfReplaceLoops,
      pureBackEdgeLatches,
      loopBlocksOfHeader,
      resolveLoopThresholds,
    } = cfgInfo;
    const MAX_EXACT_ITERS = BOUNDS.MAX_EXACT_LOOP_ITERATIONS;

    if (fromBlock != null) {
      let byPred = this.takenEdgesByPred;
      if (!byPred) { byPred = new Map(); this.takenEdgesByPred = byPred; }
      const prev = byPred.get(fromBlock);
      if (prev === undefined) {
        byPred.set(fromBlock, blockId);
      } else if (typeof prev === 'string') {
        if (prev !== blockId) byPred.set(fromBlock, new Set([prev, blockId]));
      } else {
        prev.add(blockId);
      }
    }
    const bm = blockMeta.get(blockId);
    const fbm = fromBlock != null ? blockMeta.get(fromBlock) : null;
    const target = bm ? bm.block : cfg.blocks.get(blockId);
    let baked = state;
    if (bm ? (bm.hasPhis && fromBlock != null) : (target && fromBlock != null && target.instructions.length > 0 && target.instructions[0].op === OP.PHI)) {
      baked = bakePhis(target, state, fromBlock, bm ? bm.phiByPred : null);
    }
    const backPredSet = bm ? bm.backPreds : null;
    const isBackEdge = !!(fromBlock != null && backPredSet && backPredSet.has(fromBlock));
    if (bm && bm.universalGuard) {
      const gm = bm.universalGuard;
      if (isBackEdge) {
        let bsList = this.loopBackEdgeStates.get(blockId);
        if (!bsList) { bsList = []; this.loopBackEdgeStates.set(blockId, bsList); }
        bsList.push(state);
      } else if (baked.heap) {
        const avs = D.disjunctVariants(D.getReg(baked, gm.arrReg));
        for (let avi = 0; avi < avs.length; avi++) {
          const av = avs[avi];
          if (av && av.kind === D.V.OBJECT && av.objId) {
            const ac = D.overlayGet(baked.heap, av.objId);
            if (ac) {
              let em = this.loopEntryArrCells.get(blockId);
              if (!em) { em = new Map(); this.loopEntryArrCells.set(blockId, em); }
              let cs = em.get(av.objId);
              if (!cs) { cs = new Set(); em.set(av.objId, cs); }
              cs.add(ac);
            }
          }
        }
      }
    }
    if (fbm && fbm.universalGuard && blockId === fbm.universalGuard.exitBid) {
      baked = narrowValidatedArrayOnExit(fromBlock, fbm.universalGuard, baked, {
        ctx, typeDB, defs,
        loopHadOpaqueCall: this.loopHadOpaqueCall,
        loopEntryArrCells: this.loopEntryArrCells,
        loopBackEdgeStates: this.loopBackEdgeStates,
      });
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
              let list = this.charScannerSkipVals.get(hk.hdrBid);
              if (!list) { list = []; this.charScannerSkipVals.set(hk.hdrBid, list); }
              list.push(cv);
            }
          } else if (hk.kind === 'flush') {
            const rv = D.getReg(state, hk.replReg);
            if (rv && rv.kind !== D.V.BOTTOM) {
              let list = this.charScannerFlushRepls.get(hk.hdrBid);
              if (!list) { list = []; this.charScannerFlushRepls.set(hk.hdrBid, list); }
              list.push(rv);
            }
          }
        }
      }
    }
    if (bm && bm.charScanner) {
      const scMeta = bm.charScanner;
      if (isBackEdge) {
        this.charScannerBackVisited.add(blockId);
      } else {
        const initV = D.getReg(state, scMeta.initAccReg);
        if (initV && initV.kind !== D.V.BOTTOM) {
          let list = this.charScannerInitAccs.get(blockId);
          if (!list) { list = []; this.charScannerInitAccs.set(blockId, list); }
          list.push(initV);
        }
      }
    }
    if (fbm && fbm.charScanner && blockId === fbm.charScanner.exitBid) {
      baked = narrowCharScannerOnExit(fromBlock, fbm.charScanner, baked, this.currentInFromBlock !== '__backedge__', {
        typeDB,
        charScannerRegexes: this.charScannerRegexes,
        charScannerBackVisited: this.charScannerBackVisited,
        charScannerSkipVals: this.charScannerSkipVals,
        charScannerInitAccs: this.charScannerInitAccs,
        charScannerFlushRepls: this.charScannerFlushRepls,
      });
    }
    if (fbm && fbm.indexOfReplace && blockId === fbm.indexOfReplace.exitBid) {
      baked = narrowIndexOfReplaceOnExit(fbm.indexOfReplace, baked, typeDB);
    }
    const blkLiveRegs = bm ? bm.liveRegs : null;
    const blkDynLiveRegs = bm ? bm.dynLiveRegs : null;
    let nextDynIdx = baked.dynIdx;
    if (nextDynIdx) {
      nextDynIdx = D.pruneDeadDynIdx(
        nextDynIdx,
        blkDynLiveRegs,
        dynParamRegs,
        bm ? bm.dynRel : null,
        baked.regs
      );
    }
    let nextDenseRel = baked.denseRel;
    if (nextDenseRel) {
      nextDenseRel = D.pruneDeadDenseRel(nextDenseRel, blkDynLiveRegs);
    }
    // PHIs for `fromBlock` are already baked into `baked` above. Tag all
    // back-edge arrivals at a loop header with a single sentinel `'__backedge__'`
    // so loops with multiple `continue` statements widen into ONE back-edge
    // invariant instead of spawning N separate widening variants (one per `continue`),
    // while keeping forward pre-header entry distinct.
    const targetFromBlock = isBackEdge ? '__backedge__' : fromBlock;
    // Exact structurally-finite `for (k in obj)` iteration: when iterating
    // over a concrete object's own finite key array (`idx = 0, 1, ..., len`),
    // step through each concrete key index without widening `idx` so property-
    // copy loops (`for (k in src) dst[k] = src[k]`) preserve exact per-key
    // values. Termination is structurally guaranteed by `idx <= len`.
    let isExactFiniteForInStep = false;
    let exactLoopIdxReg = null;
    let exactLoopExceededBound = false;
    const exactForInIdx = bm ? bm.exactForInIdx : (target && target._exactForInIdx);
    const exactArrMeta = bm ? bm.exactArrLoop : null;
    if (!isBackEdge) {
      if (exactForInIdx && exactForInIdx.isForOf && exactForInIdx.keysReg) {
        this.recordExactArrEntryLen(blockId, D.getReg(baked, exactForInIdx.keysReg), baked.heap);
      } else if (exactArrMeta) {
        this.recordExactArrEntryLen(blockId, D.getReg(baked, exactArrMeta.arrReg), baked.heap);
      }
    }
    if (isBackEdge && exactForInIdx) {
      const idxV = D.getReg(baked, exactForInIdx.idxReg);
      const lenV = D.getReg(baked, exactForInIdx.lenReg);
      const keysV = exactForInIdx.keysReg ? D.getReg(baked, exactForInIdx.keysReg) : null;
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
      const keyVars = keysV ? D.disjunctVariants(keysV) : null;
      const hasArrayKeyList = !!(keyVars && keyVars.some(kv => kv && kv.kind === D.V.KEY_LIST && kv.isArrayKeys));
      const isWideDisjunctForIn = !!(
        !exactForInIdx.isForOf &&
        maxLen > BOUNDS.MAX_BLOCK_VARIANTS &&
        ((keyVars && keyVars.length > 2) || (lenV && lenV.kind !== D.V.CONCRETE))
      );
      if (isWideDisjunctForIn) exactLoopExceededBound = true;
      let exactOk = !hasArrayKeyList && !isWideDisjunctForIn &&
        idxV && idxV.kind === D.V.CONCRETE && typeof idxV.value === 'number' &&
        Number.isInteger(idxV.value) && idxV.value >= 0 &&
        maxLen >= 0 && maxLen <= MAX_EXACT_ITERS && idxV.value <= maxLen;
      if (exactOk && exactForInIdx.isForOf) {
        exactOk = false;
        if (keysV && keysV.kind === D.V.OBJECT && keysV.objId &&
            this.checkExactArrInitBound(blockId, keysV.objId, maxLen)) {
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
        exactLoopIdxReg = exactForInIdx.idxReg;
      }
    } else if (isBackEdge && exactArrMeta) {
      const meta = exactArrMeta;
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
            this.checkExactArrInitBound(blockId, '__str__', maxLen)) {
          isExactFiniteForInStep = true;
          exactLoopIdxReg = meta.idxReg;
        } else if (arrV.kind === D.V.OBJECT && arrV.objId &&
            this.checkExactArrInitBound(blockId, arrV.objId, maxLen)) {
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
    if (!isBackEdge && target && backPredSet && !exactForInIdx && !exactArrMeta) {
      const sls = this.shrinkLoopStates ? this.shrinkLoopStates.get(blockId) : undefined;
      if (!sls) {
        const cands = [];
        const seenField = new Set();
        const seenReg = new Set();
        for (let ii = 0; ii < target.instructions.length; ii++) {
          const ins = target.instructions[ii];
          if (!ins || ins.op !== OP.PHI || ins.dest == null) continue;
          const v = D.getReg(baked, ins.dest);
          const vLen = stringShrinkMaxLen(v);
          if (vLen !== null && vLen > 0 && !seenReg.has(ins.dest)) {
            seenReg.add(ins.dest);
            cands.push({ kind: 'reg', reg: ins.dest, objId: null, prop: null, initLen: vLen, dead: false });
          }
        }
        const liveSet = blkLiveRegs;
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
              const fLen = stringShrinkMaxLen(fv);
              if (fLen !== null && fLen > 0) {
                const fk = v.objId + '\0' + prop;
                if (!seenField.has(fk)) {
                  seenField.add(fk);
                  cands.push({ kind: 'field', reg: null, objId: v.objId, prop, initLen: fLen, dead: false });
                }
              }
            }
          }
        }
        if (cands.length > 0) {
          if (!this.shrinkLoopStates) this.shrinkLoopStates = new Map();
          this.shrinkLoopStates.set(blockId, { locked: null, cands });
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
    } else if (isBackEdge && !isExactFiniteForInStep && this.shrinkLoopStates && this.shrinkLoopStates.has(blockId)) {
      const sls = this.shrinkLoopStates.get(blockId);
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
    // Bounded deterministic concrete loop stepping: when a general loop
    // (e.g. `for (;;)` LR parser / VM / state-machine loop without an explicit
    // `i < len` induction counter) executes with a single forward entry, zero
    // branch splits, and unchanged path condition, step concretely up to
    // BOUNDS.MAX_EXACT_LOOP_ITERATIONS before falling back to widening.
    let exactConcreteStep = null;
    let stepTag = this.currentConcreteStep;
    if (stepTag) {
      const sep = stepTag.indexOf(':');
      const tagHdr = sep >= 0 ? stepTag.slice(0, sep) : stepTag;
      const tagBody = loopBlocksOfHeader.get(tagHdr);
      const tagCls = this.concreteLoopStates ? this.concreteLoopStates.get(tagHdr) : null;
      if (!tagBody || !tagBody.has(blockId) || !tagCls || tagCls.disabled) {
        stepTag = null;
      }
    }
    if (!isBackEdge && backPredSet && target && !exactForInIdx && !exactArrMeta) {
      const prevCls = this.concreteLoopStates ? this.concreteLoopStates.get(blockId) : null;
      if (!prevCls) {
        let highBound = false;
        const thMap = resolveLoopThresholds(blockId, baked);
        if (thMap) {
          for (const arr of thMap.values()) {
            for (let ti = 0; ti < arr.length; ti++) {
              if (Number.isFinite(arr[ti]) && arr[ti] > MAX_EXACT_ITERS) {
                highBound = true;
                break;
              }
            }
            if (highBound) break;
          }
        }
        if (!this.concreteLoopStates) this.concreteLoopStates = new Map();
        this.concreteLoopStates.set(blockId, {
          entryPath: baked.path,
          steps: 0,
          disabled: highBound,
        });
        if (!highBound && !stepTag) {
          stepTag = blockId + ':0';
        }
      } else {
        prevCls.disabled = true;
        if (stepTag && stepTag.startsWith(blockId + ':')) stepTag = null;
      }
    } else if (isBackEdge && !isExactFiniteForInStep && !exactLoopExceededBound &&
        this.concreteLoopStates && this.concreteLoopStates.has(blockId)) {
      const cls = this.concreteLoopStates.get(blockId);
      if (cls && !cls.disabled && baked.path === cls.entryPath) {
        if (cls.steps < MAX_EXACT_ITERS) {
          cls.steps++;
          isExactFiniteForInStep = true;
          exactConcreteStep = blockId + ':' + cls.steps;
          stepTag = exactConcreteStep;
        } else {
          cls.disabled = true;
          exactLoopExceededBound = true;
          stepTag = null;
        }
      } else if (cls) {
        cls.disabled = true;
        if (stepTag && stepTag.startsWith(blockId + ':')) stepTag = null;
      }
    }
    const widenAllowed = !isExactFiniteForInStep &&
      (ctx.accept == null || ctx.accept.has(REASONS.LOOP_WIDENING));
    let nextAssumptionIds = baked.assumptionIds;
    if (isBackEdge && widenAllowed && ctx.assumptions) {
      const headerLoc = target && target.instructions[0] &&
        module.sourceMap.get(target.instructions[0]._id);
      const widenA = ctx.assumptions.raise(
        REASONS.LOOP_WIDENING,
        'loop header at block ' + blockId + ' widened back-edge variants into one' +
          (exactLoopExceededBound ? ' (exceeded MAX_EXACT_LOOP_ITERATIONS=' + MAX_EXACT_ITERS + ')' : '') +
          ' (widening is finite but may over-approximate per-iteration state)',
        headerLoc || { file: module.name || '<input>', line: 0, col: 0, pos: 0 }
      );
      const existingIds = nextAssumptionIds || [];
      if (existingIds.indexOf(widenA.id) < 0) {
        nextAssumptionIds = Object.freeze(existingIds.concat([widenA.id]));
      }
    }
    const extraNoMerge = bm ? bm.loopNoMerge : null;
    let blockNoMerge = noMergeRegs;
    let nmExtra1 = null;
    let nmExtraList = null;
    if (extraNoMerge || exactLoopIdxReg) {
      if (extraNoMerge) {
        for (const [r, lReg] of extraNoMerge) {
          const rv = D.getReg(baked, r);
          const lv = lReg ? D.getReg(baked, lReg) : null;
          if (rv && rv.kind === D.V.CONCRETE && typeof rv.value === 'number' &&
              (!lReg || isBoundedLoopLen(lv))) {
            if (!noMergeRegs || !noMergeRegs.has(r)) {
              if (nmExtra1 === null) nmExtra1 = r;
              else if (nmExtra1 !== r) {
                if (!nmExtraList) nmExtraList = [nmExtra1, r];
                else if (nmExtraList.indexOf(r) < 0) nmExtraList.push(r);
              }
            }
          }
        }
      }
      if (exactLoopIdxReg && (!noMergeRegs || !noMergeRegs.has(exactLoopIdxReg))) {
        if (nmExtra1 === null) nmExtra1 = exactLoopIdxReg;
        else if (nmExtra1 !== exactLoopIdxReg) {
          if (!nmExtraList) nmExtraList = [nmExtra1, exactLoopIdxReg];
          else if (nmExtraList.indexOf(exactLoopIdxReg) < 0) nmExtraList.push(exactLoopIdxReg);
        }
      }
      if (isExactFiniteForInStep && exactForInIdx &&
          !exactForInIdx.isForOf && exactForInIdx.keysReg) {
        const kv = D.getReg(baked, exactForInIdx.keysReg);
        if (kv && kv.kind === D.V.KEY_LIST && (!noMergeRegs || !noMergeRegs.has(exactForInIdx.keysReg))) {
          const kr = exactForInIdx.keysReg;
          if (nmExtra1 === null) nmExtra1 = kr;
          else if (nmExtra1 !== kr) {
            if (!nmExtraList) nmExtraList = [nmExtra1, kr];
            else if (nmExtraList.indexOf(kr) < 0) nmExtraList.push(kr);
          }
        }
      }
    }
    let latchJoin = false;
    let latchHdrBid = null;
    let latchTailKey = null;
    let exactLatchJoin = false;
    let exactLatchShrinkSpec = null;
    if (!isBackEdge && widenAllowed && bm && bm.pureLatchHdr != null) {
      if (!bm.skipRedundantPureLatch) {
      const hdrBid = bm.pureLatchHdr;
      const hdrBm = blockMeta.get(hdrBid);
      const hdrBlk = hdrBm ? hdrBm.block : cfg.blocks.get(hdrBid);
      let hdrIsExactNow = false;
      let hdrIdxReg = null;
      let hdrKeysReg = null;
      let hdrShrinkLock = null;
      let hdrShrinkLen = null;
      const hdrForInIdx = hdrBm ? hdrBm.exactForInIdx : (hdrBlk && hdrBlk._exactForInIdx);
      const hdrExactArr = hdrBm ? hdrBm.exactArrLoop : exactArrLoops.get(hdrBid);
      if (hdrForInIdx) {
        const iv = D.getReg(baked, hdrForInIdx.idxReg);
        const lv = hdrForInIdx.lenReg ? D.getReg(baked, hdrForInIdx.lenReg) : null;
        if (iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
            (!hdrForInIdx.lenReg || isBoundedLoopLen(lv))) {
          hdrIsExactNow = true;
          hdrIdxReg = hdrForInIdx.idxReg;
          if (!hdrForInIdx.isForOf && hdrForInIdx.keysReg) {
            const kv = D.getReg(baked, hdrForInIdx.keysReg);
            if (kv && kv.kind === D.V.KEY_LIST) hdrKeysReg = hdrForInIdx.keysReg;
          }
        }
      } else if (hdrExactArr) {
        const iv = D.getReg(baked, hdrExactArr.idxReg);
        const lv = D.getReg(baked, hdrExactArr.lenReg);
        if (iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' && isBoundedLoopLen(lv)) {
          hdrIsExactNow = true;
          hdrIdxReg = hdrExactArr.idxReg;
        }
      } else if (this.shrinkLoopStates && this.shrinkLoopStates.has(hdrBid)) {
        const sls = this.shrinkLoopStates.get(hdrBid);
        const resolveLatchShrink = (c) => {
          if (c.kind === 'field') {
            return { cand: c, len: readShrinkMeasure(baked, c) };
          }
          if (c.kind === 'reg' && target && target.terminator &&
              target.terminator.op === OP.JUMP && hdrBlk) {
            if (!c._latchCands) c._latchCands = new Map();
            let lc = c._latchCands.get(blockId);
            if (lc === undefined) {
              // Walk deterministic pure OP.JUMP latch chain `blockId -> ... -> hdrBid`
              // and trace `c.reg` backward through PHI nodes along the chain.
              const chain = [blockId];
              const seen = new Set([blockId]);
              let curId = blockId;
              let reached = false;
              while (true) {
                const cb = cfg.blocks.get(curId);
                if (!cb || !cb.terminator || cb.terminator.op !== OP.JUMP) break;
                const nxt = cb.terminator.target;
                if (nxt === hdrBid) { reached = true; break; }
                if (!pureBackEdgeLatches.has(nxt) || pureBackEdgeLatches.get(nxt) !== hdrBid || seen.has(nxt)) break;
                seen.add(nxt);
                chain.push(nxt);
                curId = nxt;
              }
              let backReg = null;
              if (reached) {
                let reg = c.reg;
                let nextBlk = hdrBlk;
                for (let ci = chain.length - 1; ci >= 0 && reg; ci--) {
                  const prevId = chain[ci];
                  let mapped = reg;
                  for (let pi = 0; pi < nextBlk.instructions.length; pi++) {
                    const pins = nextBlk.instructions[pi];
                    if (!pins || pins.op !== OP.PHI) break;
                    if (pins.dest === reg && Array.isArray(pins.incoming)) {
                      mapped = null;
                      for (let ei = 0; ei < pins.incoming.length; ei++) {
                        if (pins.incoming[ei].pred === prevId) { mapped = pins.incoming[ei].value; break; }
                      }
                      break;
                    }
                  }
                  reg = mapped;
                  nextBlk = cfg.blocks.get(prevId);
                }
                backReg = reg;
              }
              lc = backReg ? { kind: 'reg', reg: backReg } : null;
              c._latchCands.set(blockId, lc);
            }
            if (lc) {
              return { cand: lc, len: readShrinkMeasure(baked, lc) };
            }
          }
          return { cand: null, len: readShrinkMeasure(baked, c) };
        };
        if (sls.locked) {
          if (!sls.locked.dead && sls.locked.initLen <= MAX_EXACT_ITERS) {
            const res = resolveLatchShrink(sls.locked);
            if (res.len !== null && res.len >= 0 && res.len < sls.locked.initLen) {
              hdrIsExactNow = true;
              hdrShrinkLock = res.cand;
              hdrShrinkLen = res.len;
            }
          }
        } else {
          let shrinkHits = 0;
          let uniqCand = null;
          let uniqLen = null;
          for (let ci = 0; ci < sls.cands.length; ci++) {
            const c = sls.cands[ci];
            if (c.dead || c.initLen > MAX_EXACT_ITERS) continue;
            const res = resolveLatchShrink(c);
            if (res.len !== null && res.len >= 0 && res.len < c.initLen) {
              hdrIsExactNow = true;
              if (res.cand) {
                shrinkHits++;
                if (shrinkHits === 1) { uniqCand = res.cand; uniqLen = res.len; }
                if (res.cand.kind === 'reg' && (!noMergeRegs || !noMergeRegs.has(res.cand.reg))) {
                  const rr = res.cand.reg;
                  if (nmExtra1 === null) nmExtra1 = rr;
                  else if (nmExtra1 !== rr) {
                    if (!nmExtraList) nmExtraList = [nmExtra1, rr];
                    else if (nmExtraList.indexOf(rr) < 0) nmExtraList.push(rr);
                  }
                }
              }
            }
          }
          if (shrinkHits === 1 && uniqCand && uniqLen !== null) {
            hdrShrinkLock = uniqCand;
            hdrShrinkLen = uniqLen;
          }
        }
      }
      if (!hdrIsExactNow && this.concreteLoopStates && this.concreteLoopStates.has(hdrBid)) {
        const hcls = this.concreteLoopStates.get(hdrBid);
        if (hcls && !hcls.disabled && baked.path === hcls.entryPath) hdrIsExactNow = true;
      }
      if (!hdrIsExactNow) {
        latchJoin = true;
        latchHdrBid = hdrBid;
      } else if (target && target.terminator && target.terminator.op === OP.JUMP) {
        if (hdrIdxReg && !exactLoopIdxReg) {
          exactLoopIdxReg = hdrIdxReg;
          exactLatchJoin = true;
          if (!noMergeRegs || !noMergeRegs.has(hdrIdxReg)) {
            if (nmExtra1 === null) nmExtra1 = hdrIdxReg;
            else if (nmExtra1 !== hdrIdxReg) {
              if (!nmExtraList) nmExtraList = [nmExtra1, hdrIdxReg];
              else if (nmExtraList.indexOf(hdrIdxReg) < 0) nmExtraList.push(hdrIdxReg);
            }
          }
          if (hdrKeysReg && (!noMergeRegs || !noMergeRegs.has(hdrKeysReg))) {
            if (nmExtra1 === null) nmExtra1 = hdrKeysReg;
            else if (nmExtra1 !== hdrKeysReg) {
              if (!nmExtraList) nmExtraList = [nmExtra1, hdrKeysReg];
              else if (nmExtraList.indexOf(hdrKeysReg) < 0) nmExtraList.push(hdrKeysReg);
            }
          }
        } else if (hdrShrinkLock && hdrShrinkLen !== null && !exactShrinkSpec) {
          exactLatchShrinkSpec = { cand: hdrShrinkLock, len: hdrShrinkLen };
        }
      }
      }
    } else if (!isBackEdge && widenAllowed && bm && bm.latchTailSpec) {
      const tailSpec = bm.latchTailSpec;
      const hdrBid = tailSpec.hdrBid;
      const hdrBm = blockMeta.get(hdrBid);
      const hdrForInIdx = hdrBm ? hdrBm.exactForInIdx : null;
      const hdrExactArr = hdrBm ? hdrBm.exactArrLoop : exactArrLoops.get(hdrBid);
      let hdrIsExactNow = false;
      if (hdrForInIdx) {
        const iv = D.getReg(baked, hdrForInIdx.idxReg);
        const lv = hdrForInIdx.lenReg ? D.getReg(baked, hdrForInIdx.lenReg) : null;
        if (iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
            (!hdrForInIdx.lenReg || isBoundedLoopLen(lv))) {
          hdrIsExactNow = true;
        }
      } else if (hdrExactArr) {
        const iv = D.getReg(baked, hdrExactArr.idxReg);
        const lv = D.getReg(baked, hdrExactArr.lenReg);
        if (iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' && isBoundedLoopLen(lv)) {
          hdrIsExactNow = true;
        }
      } else if (this.shrinkLoopStates && this.shrinkLoopStates.has(hdrBid)) {
        const sls = this.shrinkLoopStates.get(hdrBid);
        const tailWritesProp = (prop) => {
          for (let si = 0; si < tailSpec.setProps.length; si++) {
            if (tailSpec.setProps[si].propName === prop) return true;
          }
          return false;
        };
        const tailHasConcreteStrRecv = (maxLen) => {
          for (let ci = 0; ci < tailSpec.calls.length; ci++) {
            const tc = tailSpec.calls[ci];
            if (tc.isArrayPush) continue;
            let rv = D.getReg(baked, tc.reg);
            for (let pi = 0; pi < tc.propChain.length && rv && rv.kind === D.V.OBJECT && rv.objId; pi++) {
              const rc = baked.heap ? D.overlayGetRaw(baked.heap, rv.objId) : null;
              rv = rc && rc.fields ? rc.fields[tc.propChain[pi]] : null;
            }
            if (rv && rv.kind === D.V.CONCRETE && typeof rv.value === 'string' && rv.value.length <= maxLen) {
              return true;
            }
          }
          return false;
        };
        const candStillExact = (c) => {
          if (!c || c.dead || c.initLen > MAX_EXACT_ITERS) return false;
          if (c.kind === 'field') {
            const curLen = readShrinkMeasure(baked, c);
            return curLen !== null && curLen >= 0 &&
              (curLen < c.initLen || (curLen <= c.initLen && tailWritesProp(c.prop)));
          }
          if (c.kind === 'reg') {
            const curLen = readShrinkMeasure(baked, c);
            if (curLen !== null && curLen >= 0 && curLen < c.initLen) return true;
            if (tailHasConcreteStrRecv(c.initLen)) return true;
            if (curLen !== null && curLen >= 0 && curLen <= c.initLen && tailSpec.calls.length > 0) return true;
            return false;
          }
          return false;
        };
        if (sls.locked) {
          if (candStillExact(sls.locked)) hdrIsExactNow = true;
        } else {
          for (let ci = 0; ci < sls.cands.length; ci++) {
            if (candStillExact(sls.cands[ci])) { hdrIsExactNow = true; break; }
          }
        }
      }
      if (!hdrIsExactNow && this.concreteLoopStates && this.concreteLoopStates.has(hdrBid)) {
        const hcls = this.concreteLoopStates.get(hdrBid);
        if (hcls && !hcls.disabled && baked.path === hcls.entryPath) hdrIsExactNow = true;
      }
      if (!hdrIsExactNow) {
        const bucketKey = computeTailLatchBucketKey(baked, tailSpec);
        if (bucketKey !== null) {
          latchJoin = true;
          latchHdrBid = hdrBid;
          latchTailKey = bucketKey;
        }
      }
    }
    const exitJoin = !!(bm && bm.isPureVoidReturn && !isBackEdge && !latchJoin && !isTopFn &&
      !fn.isAsync && !fn.isGenerator && ctx && ctx.frame && ctx.frame.discardReturn);
    const blockKeepDead = bm ? bm.blockKeepDead : this.keepDeadRegs;
    const isWideningJoin = isBackEdge && widenAllowed;
    let outerShrinkCand = null;
    let outerShrinkReg = null;
    let inExactShrinkBody = false;
    if (this.shrinkLoopStates) {
      const encHdr = bm ? bm.shrinkLoopHdr : null;
      if (encHdr != null && encHdr !== blockId) {
        const encSls = this.shrinkLoopStates.get(encHdr);
        if (encSls) {
          if (encSls.locked && !encSls.locked.dead) {
            if (encSls.locked.initLen <= MAX_EXACT_ITERS) {
              const ecl = readShrinkMeasure(baked, encSls.locked);
              if (ecl !== null && ecl >= 0 && ecl <= encSls.locked.initLen) {
                inExactShrinkBody = true;
                if (!latchJoin && !isWideningJoin && !exactLatchShrinkSpec && encSls.locked.kind === 'reg') {
                  const er = encSls.locked.reg;
                  outerShrinkReg = er;
                  if (!noMergeRegs || !noMergeRegs.has(er)) {
                    if (nmExtra1 === null) nmExtra1 = er;
                    else if (nmExtra1 !== er) {
                      if (!nmExtraList) nmExtraList = [nmExtra1, er];
                      else if (nmExtraList.indexOf(er) < 0) nmExtraList.push(er);
                    }
                  }
                }
              }
            }
            if ((exactLoopIdxReg || latchJoin || isWideningJoin) && (!latchJoin || encHdr !== latchHdrBid)) {
              outerShrinkCand = encSls.locked;
            }
          } else if (!encSls.locked && (exactLoopIdxReg || latchJoin || isWideningJoin) && (!latchJoin || encHdr !== latchHdrBid)) {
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
    if (nmExtra1 !== null) {
      const nmKeyStr = nmExtraList
        ? (nmExtraList.length > 2
            ? nmExtraList.sort().join('\0')
            : (nmExtraList[0] < nmExtraList[1] ? nmExtraList[0] + '\0' + nmExtraList[1] : nmExtraList[1] + '\0' + nmExtraList[0]))
        : nmExtra1;
      let cache = this.blockNoMergeCache;
      if (!cache) { cache = new Map(); this.blockNoMergeCache = cache; }
      let cachedSet = cache.get(nmKeyStr);
      if (!cachedSet) {
        cachedSet = noMergeRegs ? new Set(noMergeRegs) : new Set();
        if (nmExtraList) {
          for (let ei = 0; ei < nmExtraList.length; ei++) cachedSet.add(nmExtraList[ei]);
        } else {
          cachedSet.add(nmExtra1);
        }
        cache.set(nmKeyStr, cachedSet);
      }
      blockNoMerge = cachedSet;
    }
    let ownLoopPhiRegs = null;
    if ((latchJoin || isWideningJoin) && blockNoMerge && blockNoMerge.size > 0) {
      const loopHdrBm = latchJoin ? blockMeta.get(latchHdrBid) : bm;
      ownLoopPhiRegs = loopHdrBm ? loopHdrBm.ownPhiRegSet : null;
    }
    const profNow = (ctx && ctx.profiler) || null;
    const mergeDiag = profNow ? { reason: null, key: null } : null;
    const inLoopBlock = !!(bm && bm.inLoopBlock);
    let thresholdsByReg = null;
    if (isWideningJoin) {
      thresholdsByReg = resolveLoopThresholds(blockId, baked);
    } else if (latchJoin && latchHdrBid != null) {
      thresholdsByReg = resolveLoopThresholds(latchHdrBid, baked);
    }
    const bodyConcreteStep = (!exactConcreteStep && !isWideningJoin && !exactLoopIdxReg && !exactShrinkSpec)
      ? stepTag
      : null;
    const inExactLoop = !!((bm && (bm.exactForInLoop || bm.exactArrOfBlock)) ||
      inExactShrinkBody || (bodyConcreteStep != null) || (exactConcreteStep != null));
    let allEnclosingExact = false;
    if (inExactLoop && !isBackEdge && !isWideningJoin && !latchJoin && bm && bm.enclosingHdrs && bm.enclosingHdrs.length > 0) {
      allEnclosingExact = true;
      for (let ehi = 0; ehi < bm.enclosingHdrs.length; ehi++) {
        const eh = bm.enclosingHdrs[ehi];
        const ehBm = blockMeta.get(eh);
        let ehExact = false;
        if (ehBm && ehBm.exactForInIdx) {
          const iv = D.getReg(baked, ehBm.exactForInIdx.idxReg);
          const lv = ehBm.exactForInIdx.lenReg ? D.getReg(baked, ehBm.exactForInIdx.lenReg) : null;
          if (iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
              (!ehBm.exactForInIdx.lenReg || isBoundedLoopLen(lv))) {
            ehExact = true;
          }
        }
        if (!ehExact && ehBm && ehBm.exactArrLoop) {
          const iv = D.getReg(baked, ehBm.exactArrLoop.idxReg);
          const lv = D.getReg(baked, ehBm.exactArrLoop.lenReg);
          if (iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' && isBoundedLoopLen(lv)) {
            ehExact = true;
          }
        }
        if (!ehExact && this.shrinkLoopStates && this.shrinkLoopStates.has(eh)) {
          const sls = this.shrinkLoopStates.get(eh);
          if (sls.locked) {
            if (!sls.locked.dead && sls.locked.initLen <= MAX_EXACT_ITERS) {
              const cl = readShrinkMeasure(baked, sls.locked);
              if (cl !== null && cl >= 0 && cl <= sls.locked.initLen) ehExact = true;
            }
          } else if (sls.cands) {
            for (let ci = 0; ci < sls.cands.length; ci++) {
              const c = sls.cands[ci];
              if (!c.dead && c.initLen <= MAX_EXACT_ITERS) {
                const cl = readShrinkMeasure(baked, c);
                if (cl !== null && cl >= 0 && cl <= c.initLen) { ehExact = true; break; }
              }
            }
          }
        }
        if (!ehExact && this.concreteLoopStates && this.concreteLoopStates.has(eh)) {
          const cls = this.concreteLoopStates.get(eh);
          if (cls && !cls.disabled && baked.path === cls.entryPath && cls.steps < MAX_EXACT_ITERS) {
            ehExact = true;
          }
        }
        if (!ehExact) { allEnclosingExact = false; break; }
      }
    }
    const isJoinOrHeader = isBackEdge || !!(bm && bm.isMultiPred);
    let nextRegs = baked.regs;
    if (!isTopFn && !fn.hasDirectEval && charScannerLoops.size === 0 && indexOfReplaceLoops.size === 0 && baked.regs &&
        (isJoinOrHeader || D.overlaySize(baked.regs) > (blkLiveRegs ? blkLiveRegs.size : 0) * 2 + 16)) {
      let baseKeep = this.blockPruneKeep.get(blockId);
      if (!baseKeep) {
        baseKeep = new Set();
        if (blkLiveRegs) for (const r of blkLiveRegs) baseKeep.add(r);
        if (blkDynLiveRegs && blkDynLiveRegs !== blkLiveRegs) for (const r of blkDynLiveRegs) baseKeep.add(r);
        if (blockKeepDead instanceof Set) for (const r of blockKeepDead) baseKeep.add(r);
        if (dynParamRegs) for (const r of dynParamRegs) baseKeep.add(r);
        if (fn._paramAliasRegs) for (const r of fn._paramAliasRegs) baseKeep.add(r);
        if (Array.isArray(fn.returns)) {
          for (let ri = 0; ri < fn.returns.length; ri++) {
            if (typeof fn.returns[ri] === 'string') baseKeep.add(fn.returns[ri]);
          }
        }
        if (noMergeRegs) for (const r of noMergeRegs) baseKeep.add(r);
        if (extraNoMerge) {
          for (const [r, lReg] of extraNoMerge) {
            baseKeep.add(r);
            if (lReg) baseKeep.add(lReg);
          }
        }
        const fiBlk = bm ? bm.exactForInLoop : null;
        if (fiBlk) {
          if (fiBlk.keysReg) baseKeep.add(fiBlk.keysReg);
          if (fiBlk.idxReg) baseKeep.add(fiBlk.idxReg);
          if (fiBlk.lenReg) baseKeep.add(fiBlk.lenReg);
        }
        if (exactForInIdx) {
          if (exactForInIdx.keysReg) baseKeep.add(exactForInIdx.keysReg);
          if (exactForInIdx.idxReg) baseKeep.add(exactForInIdx.idxReg);
          if (exactForInIdx.lenReg) baseKeep.add(exactForInIdx.lenReg);
        }
        const eaBlk = bm ? bm.exactArrOfBlock : null;
        if (eaBlk) {
          if (eaBlk.arrReg) baseKeep.add(eaBlk.arrReg);
          if (eaBlk.idxReg) baseKeep.add(eaBlk.idxReg);
          if (eaBlk.lenReg) baseKeep.add(eaBlk.lenReg);
        }
        if (exactArrMeta) {
          if (exactArrMeta.arrReg) baseKeep.add(exactArrMeta.arrReg);
          if (exactArrMeta.idxReg) baseKeep.add(exactArrMeta.idxReg);
          if (exactArrMeta.lenReg) baseKeep.add(exactArrMeta.lenReg);
        }
        this.blockPruneKeep.set(blockId, baseKeep);
        this.blockPruneKeepHashed.set(blockId, D.compileKeyList(baseKeep));
      }
      let keepSet = baseKeep;
      if (exactLoopIdxReg) keepSet = addDynKeepReg(keepSet, baseKeep, exactLoopIdxReg);
      if (exactShrinkSpec && exactShrinkSpec.cand && exactShrinkSpec.cand.kind === 'reg') {
        keepSet = addDynKeepReg(keepSet, baseKeep, exactShrinkSpec.cand.reg);
      }
      if (exactLatchShrinkSpec && exactLatchShrinkSpec.cand && exactLatchShrinkSpec.cand.kind === 'reg') {
        keepSet = addDynKeepReg(keepSet, baseKeep, exactLatchShrinkSpec.cand.reg);
      }
      if (outerShrinkCand && outerShrinkCand.kind === 'reg') {
        keepSet = addDynKeepReg(keepSet, baseKeep, outerShrinkCand.reg);
      }
      if (this.shrinkLoopStates) {
        let shHdr = bm ? bm.shrinkLoopHdr : null;
        if (shHdr == null && this.shrinkLoopStates.has(blockId)) shHdr = blockId;
        const shSls = shHdr != null ? this.shrinkLoopStates.get(shHdr) : null;
        if (shSls) {
          if (shSls.locked && shSls.locked.kind === 'reg') {
            keepSet = addDynKeepReg(keepSet, baseKeep, shSls.locked.reg);
          } else if (!shSls.locked) {
            for (let ci = 0; ci < shSls.cands.length; ci++) {
              const c = shSls.cands[ci];
              if (c && !c.dead && c.kind === 'reg') keepSet = addDynKeepReg(keepSet, baseKeep, c.reg);
            }
          }
        }
      }
      if (nextDynIdx) {
        for (const dk in nextDynIdx) {
          const de = nextDynIdx[dk];
          if (!de) continue;
          if (de.regs) for (let ri = 0; ri < de.regs.length; ri++) keepSet = addDynKeepReg(keepSet, baseKeep, de.regs[ri]);
          if (de.aliasReg) keepSet = addDynKeepReg(keepSet, baseKeep, de.aliasReg);
          if (de.sameValRegs) for (let si = 0; si < de.sameValRegs.length; si++) keepSet = addDynKeepReg(keepSet, baseKeep, de.sameValRegs[si]);
        }
      }
      if (isJoinOrHeader || D.overlaySize(baked.regs) > keepSet.size * 2 + 16) {
        const useBaseTmpl = keepSet === baseKeep;
        const tmpl = (useBaseTmpl && this.blockPruneTemplates) ? this.blockPruneTemplates.get(blockId) : null;
        const keepHashed = useBaseTmpl ? (this.blockPruneKeepHashed.get(blockId) || null) : null;
        const prunedRegs = D.overlayPruneKeys(baked.regs, keepSet, tmpl || null, keepHashed);
        if (useBaseTmpl && !tmpl && prunedRegs) {
          if (!this.blockPruneTemplates) this.blockPruneTemplates = new Map();
          this.blockPruneTemplates.set(blockId, prunedRegs);
        }
        nextRegs = prunedRegs;
      }
    }
    let nextHasRefProps = !!baked._hasRefProps;
    if (nextHasRefProps && isJoinOrHeader && !isTopFn && !fn.hasDirectEval) {
      let liveRefProps = this.liveRefProps;
      if (!liveRefProps) {
        liveRefProps = computeBlockLiveRefProps(fn);
        this.liveRefProps = liveRefProps;
      }
      const blkRefMap = liveRefProps.get(blockId);
      if (blkRefMap) {
        const refPruned = pruneDeadRefProps(nextRegs, blkRefMap, this.ctx, GEN.copyRefinementMeta);
        nextRegs = refPruned.regs;
        nextHasRefProps = refPruned.hasRefProps;
      }
    }
    let stamped = baked;
    if (nextRegs !== baked.regs || nextDynIdx !== baked.dynIdx || nextDenseRel !== baked.denseRel ||
        baked._fromBlock !== targetFromBlock || nextAssumptionIds !== baked.assumptionIds ||
        nextHasRefProps !== !!baked._hasRefProps) {
      stamped = D.deriveState(baked, {
        regs: nextRegs,
        dynIdx: nextDynIdx,
        denseRel: nextDenseRel,
        _fromBlock: targetFromBlock,
        assumptionIds: nextAssumptionIds,
        _hasRefProps: nextHasRefProps,
      });
    }
    const curWidenGen = this.currentWidenGen;
    let wgList = this.variantWidenGen ? this.variantWidenGen.get(blockId) : undefined;
    if (!wgList && (curWidenGen || isWideningJoin)) {
      if (!this.variantWidenGen) this.variantWidenGen = new Map();
      wgList = [];
      this.variantWidenGen.set(blockId, wgList);
    }
    const isForwardInsert = !isWideningJoin && !latchJoin && !exitJoin && !exactLoopIdxReg && !exactShrinkSpec && !exactLatchShrinkSpec && !exactConcreteStep;
    this.activeTombstoneBlockId = blockId;
    const insertOpts = this._insertOpts;
    insertOpts.wideningJoin = isWideningJoin;
    insertOpts.liveRegs = blkLiveRegs;
    insertOpts.liveRegsHashed = (bm && blkLiveRegs === bm.liveRegs) ? bm.liveRegsHashed : null;
    insertOpts.keepDeadRegs = blockKeepDead;
    insertOpts.deadOnlyKeepHashed = (bm && blockKeepDead === bm.blockKeepDead && blkLiveRegs === bm.liveRegs) ? bm.deadOnlyKeepHashed : null;
    insertOpts.exactForInIdxReg = exactLoopIdxReg;
    insertOpts.exactLatchJoin = exactLatchJoin;
    insertOpts.exactLatchShrinkSpec = exactLatchShrinkSpec;
    insertOpts.noMergeRegs = blockNoMerge;
    insertOpts.ctrlRegs = bm ? bm.ctrlRegs : null;
    insertOpts.latchJoin = latchJoin;
    insertOpts.latchTailKey = latchTailKey;
    insertOpts.exitJoin = exitJoin;
    insertOpts.exactShrinkSpec = exactShrinkSpec;
    insertOpts.outerShrinkCand = outerShrinkCand;
    insertOpts.ownLoopPhiRegs = ownLoopPhiRegs;
    insertOpts.diagOut = mergeDiag;
    insertOpts.inLoopBlock = inLoopBlock;
    insertOpts.inExactLoop = inExactLoop;
    insertOpts.allEnclosingExact = allEnclosingExact;
    insertOpts.outerShrinkReg = outerShrinkReg;
    insertOpts.thresholdsByReg = thresholdsByReg;
    insertOpts.exactConcreteStep = exactConcreteStep;
    insertOpts.bodyConcreteStep = bodyConcreteStep;
    insertOpts.inWidenGen = isForwardInsert ? curWidenGen : null;
    insertOpts.variantGenList = isForwardInsert ? wgList : null;
    const { added, variantIdx, variantCapped } = insertVariant(blockVariants, blockId, stamped, insertOpts);
    this.activeTombstoneBlockId = null;
    if (!isForwardInsert && variantIdx >= 0) {
      if (isWideningJoin) {
        if (!wgList) {
          if (!this.variantWidenGen) this.variantWidenGen = new Map();
          wgList = [];
          this.variantWidenGen.set(blockId, wgList);
        }
        const hdrSlotKey = blockId + ':' + variantIdx;
        const prevWg = variantIdx < wgList.length ? wgList[variantIdx] : undefined;
        let hwg = this.headerWidenGen;
        if (!hwg && added) { hwg = new Map(); this.headerWidenGen = hwg; }
        const curG = hwg ? (hwg.get(hdrSlotKey) || 0) : 0;
        const nextG = added ? (curG + 1) : curG;
        if (added) hwg.set(hdrSlotKey, nextG);
        if (nextG > 0) {
          const encHdrs = bm ? bm.enclosingHdrs : null;
          const nextWg = Object.create(null);
          if (encHdrs && encHdrs.length > 1) {
            const baseEnc = prevWg === undefined ? curWidenGen : mergeWidenGen(prevWg, curWidenGen);
            if (baseEnc) {
              for (const ek in baseEnc) {
                const colon = ek.indexOf(':');
                const eh = colon >= 0 ? ek.slice(0, colon) : ek;
                if (eh !== blockId && encHdrs.indexOf(eh) !== -1) nextWg[ek] = baseEnc[ek];
              }
            }
          }
          nextWg[hdrSlotKey] = nextG;
          wgList[variantIdx] = Object.freeze(nextWg);
        }
      } else if (wgList) {
        const prevWg = variantIdx < wgList.length ? wgList[variantIdx] : undefined;
        wgList[variantIdx] = prevWg === undefined ? curWidenGen : mergeWidenGen(prevWg, curWidenGen);
      }
    }

    if (variantCapped && ctx.assumptions) {
      const capLoc = (target && target.instructions[0] &&
        module.sourceMap.get(target.instructions[0]._id)) ||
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
      const liveSetP = added ? blkLiveRegs : null;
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

    if (added) {
      if (this.suspendedBlocks && this.suspendedBlocks.size > 0) {
        this.suspendedBlocks.delete(makeKey(blockId, variantIdx));
      }
      if (stepTag) {
        let vcs = this.variantConcreteStep;
        if (!vcs) { vcs = new Map(); this.variantConcreteStep = vcs; }
        let sList = vcs.get(blockId);
        if (!sList) { sList = []; vcs.set(blockId, sList); }
        sList[variantIdx] = stepTag;
      } else if (this.variantConcreteStep) {
        const sList = this.variantConcreteStep.get(blockId);
        if (sList && variantIdx < sList.length) sList[variantIdx] = null;
      }
      this.enqueueVariant(blockId, variantIdx, isBackEdge, fromBlock);
    }
  }

  finalize(budgetHit) {
    if (this.finalResult && !budgetHit) return this.finalResult;
    const ctx = this.ctx;
    const fn = this.fn;
    // Compact variant lists and record reached blocks in O(|blocks|).
    if (!ctx.walk.reachedBlocks) ctx.walk.reachedBlocks = new Set();
    const outBlockVariants = new Map();
    for (const [blockId, list] of this.blockVariants) {
      const liveList = list.filter(Boolean);
      outBlockVariants.set(blockId, liveList);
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
      this.module, fn, this.cfg, this.entryState, this.variantOutStates, this.variantOutFrom,
      this.uncaughtThrowStates, this.thrownStates, ctx, this.typeDB, this.defs
    );
    let rawRes = {
      exitState,
      exitVariants,
      exitVariantReturns,
      blockVariants: outBlockVariants,
      takenEdges: this.buildTakenEdgesSet(),
      returnValue,
      thrownValue,
      thrownHeap,
      thrownPath,
      thrownStates: this.thrownStates,
      alwaysThrows,
      mayThrow,
      partial: !!budgetHit,
      sliced: false,
      done: !budgetHit,
    };
    if (this.isCallbackJob) {
      rawRes = GEN.leaveJobResult(ctx, this.entryState, rawRes);
    }
    rawRes._actId = this.actId;
    if (!budgetHit) {
      this.done = true;
      this.finalResult = rawRes;
    }
    return rawRes;
  }

  isDone() {
    return this.done;
  }

  getLatestState() {
    return this.latestState;
  }

  step(sliceOpts) {
    if (this.done && this.finalResult) return this.finalResult;
    const walkDepth = this.ctx.walk.walkDepth || 0;
    if (walkDepth && (walkDepth & (SYNC_CALL_DEPTH_STRIDE - 1)) === 0) {
      return Promise.resolve().then(() => this.stepInner(sliceOpts));
    }
    return this.stepInner(sliceOpts);
  }

  _cleanupStep(stepCtx) {
    const ctx = this.ctx;
    if (stepCtx.prof) {
      profilerLeaveFn(stepCtx.prof, stepCtx.walkRes && stepCtx.walkRes.exitVariants ? stepCtx.walkRes.exitVariants.length : 0);
    }
    ctx.walk.fnStack.pop();
    ctx.walk.fnActStack.pop();
    if (stepCtx.depth === 0) {
      ctx.gens.jobKey = stepCtx.savedJobKey;
      ctx.gens.jobInvalidated = stepCtx.savedInvalidated;
    }
    ctx.walk.walkDepth = stepCtx.depth;
    ctx.step.currentFnId = stepCtx.savedFnId;
    ctx.step.idxProtoDedup = stepCtx.savedIdxDedup;
    ctx.step.instrSliced = stepCtx.savedInstrSliced;
    ctx.walk.activeSlice = stepCtx.savedActiveSlice;
  }

  _restoreBlockFrame(prevPath, prevBlockId, prevFromBlock, prevInLoopBlock, prevStateIds, prevForInKey, prevCallSplitStates, prevCtrlTaint) {
    const ctx = this.ctx;
    ctx.frame.path = prevPath;
    ctx.frame.blockId = prevBlockId;
    ctx.frame.fromBlock = prevFromBlock;
    ctx.step.inLoopBlock = prevInLoopBlock;
    ctx.step.stateAssumptionIds = prevStateIds;
    ctx.frame.activeForInKey = prevForInKey;
    ctx.step.instrThrew = false;
    ctx.step.callSplitStates = prevCallSplitStates;
    ctx.step.activeCtrlTaintLabels = prevCtrlTaint;
  }

  _restoreBlockFrameObj(bc) {
    this._restoreBlockFrame(
      bc.prevPath, bc.prevBlockId, bc.prevFromBlock, bc.prevInLoopBlock,
      bc.prevStateIds, bc.prevForInKey, bc.prevCallSplitStates, bc.prevCtrlTaint
    );
  }

  _runSingleTerminator(blockId, inState, term, outState, blockCtrlLabels) {
    const ctx = this.ctx;
    if (ctx.taintEnabled !== false) {
      recordTerminatorTaintSite(ctx, this.module, this.fn.id, blockId, outState, term, blockCtrlLabels);
    }
    switch (term.op) {
      case OP.JUMP: {
        this.enqueue(term.target, outState, blockId);
        return null;
      }
      case OP.BRANCH: {
        const brRes = handleBranchTerminator(this, blockId, inState, outState, term);
        if (brRes && typeof brRes.then === 'function') {
          return {
            kind: 'branch',
            promise: brRes,
            blockId,
            inState,
            term,
            liveOut: [outState],
            blockCtrlLabels,
            nextLi: 1,
            widenGen: this.currentWidenGen,
          };
        }
        return null;
      }
      case OP.RETURN:
      case OP.THROW:
      case OP.UNREACHABLE:
        return null;
      case OP.SWITCH: {
        const branchCount = (term.cases ? term.cases.length : 0) + (term.default ? 1 : 0);
        if (branchCount >= 2) {
          this.disableConcreteLoopsForBlock(blockId);
          if (ctx.taintEnabled !== false && term.discriminant != null) {
            const discVal = D.getReg(outState, term.discriminant);
            if (hasLabels(discVal)) this.markTaintedCtrlSplit(blockId, discVal.labels);
          }
        }
        for (const c of term.cases) this.enqueue(c.target, outState, blockId);
        if (term.default) this.enqueue(term.default, outState, blockId);
        return null;
      }
      default:
        throw new Error('worklist: unknown terminator ' + term.op);
    }
  }

  _runTerminators(tBlockId, tInState, tTerm, tLiveOut, tBlockCtrlLabels, startLi) {
    const ctx = this.ctx;
    const module = this.module;
    const fnId = this.fn.id;
    for (let li = startLi; li < tLiveOut.length; li++) {
      const outState = tLiveOut[li];
      if (ctx.taintEnabled !== false) {
        recordTerminatorTaintSite(ctx, module, fnId, tBlockId, outState, tTerm, tBlockCtrlLabels);
      }
      switch (tTerm.op) {
        case OP.JUMP: {
          this.enqueue(tTerm.target, outState, tBlockId);
          break;
        }
        case OP.BRANCH: {
          const brRes = handleBranchTerminator(this, tBlockId, tInState, outState, tTerm);
          if (brRes && typeof brRes.then === 'function') {
            return {
              kind: 'branch',
              promise: brRes,
              blockId: tBlockId,
              inState: tInState,
              term: tTerm,
              liveOut: tLiveOut,
              blockCtrlLabels: tBlockCtrlLabels,
              nextLi: li + 1,
              widenGen: this.currentWidenGen,
            };
          }
          break;
        }
        case OP.RETURN:
        case OP.THROW:
        case OP.UNREACHABLE:
          break;
        case OP.SWITCH: {
          const branchCount = (tTerm.cases ? tTerm.cases.length : 0) + (tTerm.default ? 1 : 0);
          if (branchCount >= 2) {
            this.disableConcreteLoopsForBlock(tBlockId);
            if (ctx.taintEnabled !== false && tTerm.discriminant != null) {
              const discVal = D.getReg(outState, tTerm.discriminant);
              if (hasLabels(discVal)) this.markTaintedCtrlSplit(tBlockId, discVal.labels);
            }
          }
          for (const c of tTerm.cases) this.enqueue(c.target, outState, tBlockId);
          if (tTerm.default) this.enqueue(tTerm.default, outState, tBlockId);
          break;
        }
        default:
          throw new Error('worklist: unknown terminator ' + tTerm.op);
      }
    }
    return null;
  }

  _finalizeStep(st, blockId, instr, op, curState, prevHeap, opaqueWriteRisk, userInvokeBefore, preservedOpaqueDynKey, postMutated, mutSeqBefore) {
    const ctx = this.ctx;
    const cfgInfo = this.cfgInfo;
    if (cfgInfo.universalGuardLoopOfBlock.size > 0 && cfgInfo.universalGuardLoopOfBlock.has(blockId) &&
        st && heapDiffersFromSnapshot(st.heap, prevHeap)) {
      const hdrs = cfgInfo.universalGuardLoopOfBlock.get(blockId);
      const loopHadOpaqueCall = this.loopHadOpaqueCall;
      const loopEntryArrCells = this.loopEntryArrCells;
      for (let hi = 0; hi < hdrs.length; hi++) {
        const h = hdrs[hi];
        if (loopHadOpaqueCall.has(h)) continue;
        const em = loopEntryArrCells.get(h);
        if (!em) continue;
        for (const oid of em.keys()) {
          if (D.overlayGetRaw(st.heap, oid) !== D.overlayGetRaw(prevHeap, oid)) {
            loopHadOpaqueCall.add(h);
            break;
          }
        }
      }
    }
    let out = st;
    if (out && out.dynIdx) {
      const dynRisk = opaqueWriteRisk ||
        (ctx.epochs.userInvoke || 0) !== userInvokeBefore ||
        (!curState.dynIdx && (op === OP.NEW || op === OP.YIELD ||
          (op === OP.CALL && !isPureZeroTrapCallInstr(curState, instr))));
      if (dynRisk) out = D.dropOpaqueDynIdx(out, preservedOpaqueDynKey);
    }
    if (cfgInfo.charScannerTailSlices.size > 0 && instr.dest != null && cfgInfo.charScannerTailSlices.has(instr._id)) {
      const tailInfo = cfgInfo.charScannerTailSlices.get(instr._id);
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
    if (cfgInfo.indexOfReplaceTailSlices.size > 0 && instr.dest != null && cfgInfo.indexOfReplaceTailSlices.has(instr._id)) {
      const tailInfo = cfgInfo.indexOfReplaceTailSlices.get(instr._id);
      const curCar = D.getReg(out, tailInfo.carrierReg);
      const tailFacts = extractIndexOfTailFacts(curCar, tailInfo.mode);
      if (tailFacts && tailFacts.size > 0) {
        const resV = D.getReg(out, instr.dest);
        if (resV && resV.kind !== D.V.BOTTOM) {
          let untaintedEsc = null;
          if (tailFacts.has(TF.T_JS_BS_EVEN) || tailFacts.has(TF.T_JS_SQUOT_ESC) || tailFacts.has(TF.T_JS_DQUOT_ESC)) {
            const es = new Set();
            if (tailFacts.has(TF.T_JS_BS_EVEN)) es.add(TF.T_JS_BS_EVEN);
            if (tailFacts.has(TF.T_JS_SQUOT_ESC)) es.add(TF.T_JS_SQUOT_ESC);
            if (tailFacts.has(TF.T_JS_DQUOT_ESC)) es.add(TF.T_JS_DQUOT_ESC);
            untaintedEsc = D.freezeSet(es);
          }
          const updated = D.disjunctMap(resV, (vv) => {
            if (!vv || vv.kind === D.V.BOTTOM) return vv;
            if (TF.isLabelled(vv)) {
              return D.withSanitizedFor(vv, TF.unionFacts(tailFacts, vv.sanitizedFor));
            }
            if (untaintedEsc && vv.kind === D.V.OPAQUE && vv.typeName === 'String') {
              return D.withSanitizedFor(vv, TF.unionFacts(untaintedEsc, vv.sanitizedFor));
            }
            return vv;
          });
          if (updated !== resV) out = D.setReg(out, instr.dest, updated);
        }
      }
    }
    if (postMutated) {
      if (ctx.gens.hasRefinements) out = stripRefinedProps(out, ctx, GEN.refinementLive);
      if ((ctx.epochs.mutSeq || 0) !== mutSeqBefore) {
        out = D.withMutationEpoch(out, instr._id);
      }
    }
    return out;
  }

  _recordOpaqueOriginForState(st, blockId, instr) {
    if (!st) return;
    const resVal = D.getReg(st, instr.dest);
    if (!valueHasUntaggedOpaque(resVal)) return;
    const inEntries = collectInstrInputEntries(st, instr);
    for (let ei = 0; ei < inEntries.length; ei++) {
      if (valueHasUntaggedOpaque(inEntries[ei].value)) return;
    }
    const module = this.module;
    const oLoc = (module.sourceMap && instr._id != null && module.sourceMap.get(instr._id)) ||
      { file: module.name, line: 0, col: 0, pos: 0 };
    const summaries = summarizeInstrExtras(instr);
    for (let ei = 0; ei < inEntries.length; ei++) {
      summaries.push(inEntries[ei].label + '=' + summarizeProfileValue(inEntries[ei].value, 8));
    }
    profilerRecordOpaqueOrigin(this.ctx.profiler, oLoc, this.fn, blockId, instr.op, resVal, summaries);
  }

  stepInner(sliceOpts) {
    if (this.done && this.finalResult) return this.finalResult;
    const ctx = this.ctx;
    const fn = this.fn;
    const cfg = this.cfg;
    const savedFnId = ctx.step.currentFnId;
    const savedIdxDedup = ctx.step.idxProtoDedup;
    const savedInstrSliced = ctx.step.instrSliced;
    const savedActiveSlice = ctx.walk.activeSlice;
    ctx.step.currentFnId = fn.id;
    ctx.step.idxProtoDedup = null;
    ctx.step.instrSliced = false;
    const depth = ctx.walk.walkDepth || 0;
    ctx.walk.walkDepth = depth + 1;
    if (!ctx.walk.fnStack) ctx.walk.fnStack = [];
    if (!ctx.walk.fnActStack) ctx.walk.fnActStack = [];
    ctx.walk.fnStack.push(fn);
    ctx.walk.fnActStack.push(this.actId);
    const prof = (ctx && ctx.profiler) || null;
    const budget = (ctx && ctx.budget) || null;
    if (prof) profilerEnterFn(prof, fn, depth + 1, this.initialState, !!this.sessEnqueued);
    const savedJobKey = ctx.gens.jobKey;
    const savedInvalidated = ctx.gens.jobInvalidated;
    if (depth === 0) {
      if (!this.sessJobStarted) {
        GEN.beginJob(ctx, this.jobKey);
        this.sessJobInvalidated = ctx.gens.jobInvalidated;
        this.sessJobStarted = true;
      } else if (ctx.gens.jobKey !== this.jobKey || ctx.gens.jobInvalidated !== this.sessJobInvalidated) {
        ctx.gens.jobKey = this.jobKey;
        ctx.gens.jobInvalidated = this.sessJobInvalidated;
      }
    }
    if (!this.sessEnqueued) {
      let entryState = this.isCallbackJob ? GEN.enterJob(ctx, this.initialState) : this.initialState;
      const entryLive = this.cfgInfo.liveAfterPhis.get(cfg.entry);
      if (entryLive && entryLive.has('__this__')) {
        let initThis = (ctx && ctx.frame && ctx.frame.thisValue) ? ctx.frame.thisValue : null;
        if (!initThis) {
          const types = ctx && ctx.typeDB && ctx.typeDB.types;
          const globalType = (types && types.NodeGlobal && !types.Window) ? 'NodeGlobal' : 'Window';
          initThis = D.withDomCell(D.opaque([], globalType, (fn && fn.location) || null), 'dom:global:window');
        }
        entryState = D.setReg(entryState, '__this__', initThis);
      }
      this.entryState = entryState;
      this.latestState = entryState;
      this.enqueue(cfg.entry, entryState, null);
      this.sessEnqueued = true;
    }
    const ownSlice = sliceOpts
      ? {
          remaining: sliceOpts.maxSteps != null ? sliceOpts.maxSteps : null,
          hit: false,
          deadlineMs: sliceOpts.deadlineMs != null ? sliceOpts.deadlineMs : null,
          totalStepLimit: sliceOpts.totalStepLimit != null ? sliceOpts.totalStepLimit : null,
          onlyWhenCallbacks: !!sliceOpts.onlyWhenCallbacks,
          stopAtBlockId: sliceOpts.stopAtBlockId || null,
          parent: savedActiveSlice,
        }
      : savedActiveSlice;
    ctx.walk.activeSlice = ownSlice;
    const stepCtx = {
      depth,
      prof,
      budget,
      ownSlice,
      savedFnId,
      savedIdxDedup,
      savedInstrSliced,
      savedActiveSlice,
      savedJobKey,
      savedInvalidated,
      budgetHit: false,
      sliceHit: false,
      stoppedAtBlock: false,
      walkRes: null,
    };

    let handedOffAsync = false;
    try {
      const pause = this._driveSync(stepCtx, null);
      if (pause === null) return stepCtx.walkRes;
      handedOffAsync = true;
      return this._driveAsync(stepCtx, pause);
    } finally {
      if (!handedOffAsync) this._cleanupStep(stepCtx);
    }
  }

  _markCallArgRefinement(val) {
    if (!val || !val.refinedProps) return false;
    const isDisj = val.kind === D.V.DISJUNCT && Array.isArray(val.variants);
    const vs = isDisj ? val.variants : null;
    const len = isDisj ? vs.length : 1;
    for (let vi = 0; vi < len; vi++) {
      const v = isDisj ? vs[vi] : val;
      if (v && v.kind !== D.V.OPAQUE && v.kind !== D.V.TOP) return true;
    }
    GEN.markOpaqueMutated(this.ctx, val);
    return false;
  }

  _computeActiveForInKey(bm, state, curConcreteStep) {
    if (bm) {
      const forInInfo = bm.exactForInLoop;
      if (forInInfo) {
        const kv = forInInfo.keysReg ? D.getReg(state, forInInfo.keysReg) : null;
        const iv = D.getReg(state, forInInfo.idxReg);
        if (kv && kv.kind === D.V.KEY_LIST && !kv.isArrayKeys &&
            iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
            Number.isInteger(iv.value) && iv.value >= 0) {
          let baseFk = null;
          if (iv.value < kv.keys.length && typeof kv.keys[iv.value] === 'string') {
            baseFk = kv.keys[iv.value];
          } else if (kv.dynTailKeys && iv.value < kv.keys.length + kv.dynTailKeys.length) {
            const dt = kv.dynTailKeys[iv.value - kv.keys.length];
            if (dt && dt.singletonKeyId) baseFk = 'sk:' + dt.singletonKeyId;
          }
          if (baseFk !== null) {
            if (this.shrinkLoopStates && bm.shrinkLoopHdr != null) {
              const sls = this.shrinkLoopStates.get(bm.shrinkLoopHdr);
              if (sls && sls.locked && !sls.locked.dead && sls.locked.initLen <= BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
                const cl = readShrinkMeasure(state, sls.locked);
                if (cl !== null && cl >= 0 && cl < sls.locked.initLen) {
                  return baseFk + ':sl:' + bm.shrinkLoopHdr + ':' + cl;
                }
              }
            }
            return baseFk;
          }
        }
      }
      const arrLoopInfo = bm.exactArrOfBlock;
      if (arrLoopInfo) {
        const av = arrLoopInfo.arrReg ? D.getReg(state, arrLoopInfo.arrReg) : null;
        const iv = D.getReg(state, arrLoopInfo.idxReg);
        if (av && av.kind === D.V.CONCRETE && typeof av.value === 'string' &&
            iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
            Number.isInteger(iv.value) && iv.value >= 0 && iv.value < av.value.length) {
          return av.value + ':' + iv.value;
        }
        if (av && av.kind === D.V.OBJECT && av.objId &&
            iv && iv.kind === D.V.CONCRETE && typeof iv.value === 'number' &&
            Number.isInteger(iv.value) && iv.value >= 0) {
          const ac = D.overlayGet(state.heap, av.objId);
          const el = ac && ac.fields ? ac.fields[String(iv.value)] : null;
          if (el && el.kind === D.V.CONCRETE && typeof el.value === 'string') {
            let dup = false;
            for (let pj = 0; pj < iv.value; pj++) {
              const pel = ac.fields[String(pj)];
              if (pel && pel.kind === D.V.CONCRETE && pel.value === el.value) { dup = true; break; }
            }
            return dup ? (el.value + ':' + iv.value) : el.value;
          }
          if (el && el.kind !== D.V.OPAQUE && el.kind !== D.V.TOP &&
              !D.cellMeta(ac, 'any') && !D.cellMeta(ac, 'widened') &&
              iv.value < BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
            return 'ai:' + iv.value;
          }
        }
      }
      if (this.shrinkLoopStates && bm.shrinkLoopHdr != null) {
        const shrinkHdr = bm.shrinkLoopHdr;
        const sls = this.shrinkLoopStates.get(shrinkHdr);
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
            return 'sl:' + shrinkHdr + ':' + pickedLen;
          }
        }
      }
    }
    if (curConcreteStep) return 'cs:' + curConcreteStep;
    return null;
  }

  _armChildSlice(bKey, outerSliceNow, budget) {
    let childRemaining = null;
    let childDeadlineMs = null;
    let childInitLimit = null;
    if (outerSliceNow && outerSliceNow.remaining != null) {
      const initSteps = Math.max(INITIAL_CALL_SLICE_STEPS, Math.floor(outerSliceNow.remaining * 0.25));
      const baseSteps = (this.blockSliceSteps && this.blockSliceSteps.get(bKey)) || initSteps;
      childRemaining = Math.min(baseSteps, Math.max(32, outerSliceNow.remaining >> 1));
      childInitLimit = childRemaining;
    } else if (budget && budget.stepLimit != null) {
      const remSteps = Math.max(1, budget.stepLimit - (budget.steps || 0));
      const initSteps = Math.max(INITIAL_CALL_SLICE_STEPS, Math.floor(remSteps * 0.2));
      const baseSteps = (this.blockSliceSteps && this.blockSliceSteps.get(bKey)) || initSteps;
      childRemaining = Math.min(baseSteps, Math.max(32, Math.floor(remSteps * 0.35)));
      childInitLimit = childRemaining;
    } else if (budget && budget.deadlineMs != null) {
      const now = Date.now();
      const remMs = Math.max(1, budget.deadlineMs - now);
      const initMs = Math.max(INITIAL_CALL_SLICE_MS, Math.floor(remMs * 0.25));
      const baseMs = (this.blockSliceMs && this.blockSliceMs.get(bKey)) || initMs;
      const sliceMs = Math.min(baseMs, Math.max(INITIAL_CALL_SLICE_MS, Math.floor(remMs * 0.35)));
      childDeadlineMs = now + sliceMs;
      childInitLimit = sliceMs;
    }
    if (childRemaining == null && childDeadlineMs == null) return null;
    const childSlice = {
      remaining: childRemaining,
      hit: false,
      deadlineMs: childDeadlineMs,
      initLimit: childInitLimit,
      totalStepLimit: null,
      onlyWhenCallbacks: false,
      isChildSlice: true,
      parent: outerSliceNow,
    };
    this.ctx.walk.activeSlice = childSlice;
    return childSlice;
  }

  _handleInstrSliced(
    bKey, blockId, variantIdx, curWave, curItemKey, curSeq, curWaitLoopHdr, blkHdrs,
    ii, ai, activeStates, entry, nextActive, singleState, singleThrew, singleRouted,
    savedPreInstrState, outerSliceNow, childSlice, emittedResume, instr, userInvokeBefore
  ) {
    const ctx = this.ctx;
    ctx.step.instrSliced = false;
    ctx.step.instrThrew = false;
    ctx.step.callSplitStates = null;
    ctx.step.preservedOpaqueDynKey = null;
    if (!activeStates) {
      activeStates = [{
        state: savedPreInstrState || D.freezeState(singleState),
        instrThrew: singleThrew,
        threwRoutedToCheck: singleRouted,
      }];
    } else {
      entry.state = savedPreInstrState || D.freezeState(entry.state);
      for (let fi = 0; fi < activeStates.length; fi++) {
        if (activeStates[fi] && activeStates[fi].state) {
          activeStates[fi].state = D.freezeState(activeStates[fi].state);
        }
      }
    }
    if (nextActive) {
      for (let fi = 0; fi < nextActive.length; fi++) {
        if (nextActive[fi] && nextActive[fi].state) {
          nextActive[fi].state = D.freezeState(nextActive[fi].state);
        }
      }
    }
    const outerHit = isSliceHit(outerSliceNow) || !!(ctx.walk && ctx.walk.yieldedForColdCallee);
    const bumpedWave = !!(childSlice && childSlice.hit && !outerHit);
    if (bumpedWave) {
      if (childSlice.remaining != null) {
        if (!this.blockSliceSteps) this.blockSliceSteps = new Map();
        const prevLim = this.blockSliceSteps.get(bKey) || childSlice.initLimit || INITIAL_CALL_SLICE_STEPS;
        this.blockSliceSteps.set(bKey, Math.min(1 << 24, prevLim * 4));
      }
      if (childSlice.deadlineMs != null) {
        if (!this.blockSliceMs) this.blockSliceMs = new Map();
        const prevMs = this.blockSliceMs.get(bKey) || childSlice.initLimit || INITIAL_CALL_SLICE_MS;
        this.blockSliceMs.set(bKey, Math.min(1 << 24, prevMs * 4));
      }
    }
    const nextWave = bumpedWave ? (curWave + 1) : curWave;
    if (bumpedWave && blkHdrs) {
      if (!this.loopQuantum) this.loopQuantum = new Map();
      for (let hi = 0; hi < blkHdrs.length; hi++) {
        const h = blkHdrs[hi];
        let q = this.loopQuantum.get(h);
        if (!q) { q = { wave: 0, passes: 0, steps: 0 }; this.loopQuantum.set(h, q); }
        if (nextWave > q.wave) q.wave = nextWave;
      }
    }
    const rawPreSnapHeap = savedPreInstrState ? D.overlayWithoutReadLog(savedPreInstrState.heap) : null;
    const preSnapTrie = rawPreSnapHeap ? D.overlayFreeze(rawPreSnapHeap)._trie : undefined;
    const expectedResumeTrie = emittedResume
      ? (emittedResume.outerPreHeapTrie !== undefined ? emittedResume.outerPreHeapTrie : emittedResume.callerPreHeapTrie)
      : undefined;
    const canAttachResume = !!(
      emittedResume &&
      emittedResume.instrId === instr._id &&
      emittedResume.userInvokeStart === userInvokeBefore + 1 &&
      preSnapTrie !== undefined &&
      expectedResumeTrie === preSnapTrie
    );
    if (!this.suspendedBlocks) this.suspendedBlocks = new Map();
    this.suspendedBlocks.set(bKey, {
      ii, ai, activeStates, nextActive,
      nestedResume: canAttachResume ? emittedResume : null,
    });
    this.repushItem(blockId, variantIdx, nextWave, curItemKey, curWaitLoopHdr, bumpedWave ? null : curSeq);
    return activeStates;
  }

  _recordProbeHits(probeHits, probePreInputs, blockId, instr, splits, curState) {
    const ctx = this.ctx;
    const projInputs = Object.create(null);
    const inputSummaries = summarizeInstrExtras(instr);
    for (let ei = 0; ei < probePreInputs.entries.length; ei++) {
      const e = probePreInputs.entries[ei];
      projInputs[e.label] = ValueView.projectValue(e.value);
      inputSummaries.push(e.label + '=' + summarizeProfileValue(e.value, 10));
    }
    const resVal = instr.dest != null
      ? ((splits && splits.length >= 2)
        ? splits.reduce((acc, sp) => {
            const sv = sp ? D.getReg(sp, instr.dest) : null;
            return sv ? (acc ? D.join(acc, sv, ctx.typeDB) : sv) : acc;
          }, null)
        : (curState ? D.getReg(curState, instr.dest) : null))
      : null;
    recordProbeObservation(ctx.probes, probeHits, ctx, probePreInputs.loc, this.fn, blockId, {
      kind: 'instr',
      op: instr.op,
      inputs: Object.freeze(projInputs),
      inputSummaries: Object.freeze(inputSummaries),
      result: resVal ? ValueView.projectValue(resVal) : null,
      resultSummary: resVal ? summarizeProfileValue(resVal, 12) : null,
    });
  }

  _handleCallSplits(
    splits, blockId, instr, op, curState, prevHeap, opaqueWriteRisk, userInvokeBefore,
    preservedOpaqueDynKey, postMutated, mutSeqBefore, wasDefiniteThrow, hasTrailingThrowCheck,
    ii, instrsLen, lastInstr, maxIntraBlockSplits, activeStates, entry, nextActive, ai, nActive
  ) {
    const ctx = this.ctx;
    const module = this.module;
    const typeDB = this.typeDB;
    ctx.step.instrThrew = false;
    const curLiveCount = (nextActive ? nextActive.length : ai) + (nActive - ai - 1);
    if (curLiveCount + splits.length <= maxIntraBlockSplits) {
      if (!nextActive) nextActive = activeStates ? activeStates.slice(0, ai) : [];
      for (let si = 0; si < splits.length; si++) {
        let sp = this._finalizeStep(splits[si], blockId, instr, op, curState, prevHeap, opaqueWriteRisk, userInvokeBefore, preservedOpaqueDynKey, postMutated, mutSeqBefore);
        const splitThrew = !wasDefiniteThrow && D.isDefiniteThrow(sp);
        let routedToCheck = false;
        if (splitThrew && hasTrailingThrowCheck && ii < instrsLen - 1) {
          sp = applyInstruction(ctx, sp, lastInstr);
          routedToCheck = true;
        }
        nextActive.push({
          state: D.unfreezeState(sp),
          instrThrew: splitThrew,
          threwRoutedToCheck: routedToCheck,
        });
      }
      return { nextActive, singleUpdate: null };
    }
    const classes = [null, null, null];
    const counts = [0, 0, 0];
    for (let si = 0; si < splits.length; si++) {
      let sp = this._finalizeStep(splits[si], blockId, instr, op, curState, prevHeap, opaqueWriteRisk, userInvokeBefore, preservedOpaqueDynKey, postMutated, mutSeqBefore);
      const splitThrew = !wasDefiniteThrow && D.isDefiniteThrow(sp);
      let routedToCheck = false;
      if (splitThrew && hasTrailingThrowCheck && ii < instrsLen - 1) {
        sp = applyInstruction(ctx, sp, lastInstr);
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
      if (entry) {
        entry.state = foldedEntries[0].state;
        entry.instrThrew = foldedEntries[0].instrThrew;
        entry.threwRoutedToCheck = foldedEntries[0].threwRoutedToCheck;
        return { nextActive: null, singleUpdate: null };
      }
      return { nextActive: null, singleUpdate: foldedEntries[0] };
    }
    if (!nextActive) nextActive = activeStates ? activeStates.slice(0, ai) : [];
    for (let fi = 0; fi < foldedEntries.length; fi++) {
      nextActive.push(foldedEntries[fi]);
    }
    return { nextActive, singleUpdate: null };
  }

  _driveSync(stepCtx, resumePause) {
    const module = this.module;
    const fn = this.fn;
    const cfg = this.cfg;
    const ctx = this.ctx;
    const typeDB = this.typeDB;
    const isTopFn = this.isTopFn;
    const blockVariants = this.blockVariants;
    const variantOutStates = this.variantOutStates;
    const blockMeta = this.blockMeta;
    const pending = this.pending;
    const defs = this.defs;
    const prof = stepCtx.prof;
    const budget = stepCtx.budget;
    const ownSlice = stepCtx.ownSlice;

    // No built-in iteration cap (see D14). The value lattice has finite height
    // and the per-block variant set is bounded structurally; only an opt-in
    // caller `options.budget` (or fair-scheduling soft slice) pauses the worklist.
    while (true) {
      if (resumePause && resumePause.kind === 'branch') {
        const rp = resumePause;
        resumePause = null;
        this.currentWidenGen = rp.widenGen || null;
        const brPause = this._runTerminators(rp.blockId, rp.inState, rp.term, rp.liveOut, rp.blockCtrlLabels, rp.nextLi);
        if (brPause) return brPause;
        continue;
      }
      let blockId, bm, variantIdx, curWave, curItemKey, curSeq, curWaitLoopHdr, blkHdrs, block, inState;
      let prevPath, prevBlockId, prevFromBlock, prevInLoopBlock, prevStateIds, prevForInKey;
      let bKey, maxIntraBlockSplits, resumed, activeStates, singleState, singleThrew, singleRouted;
      let resumeIi, resumeAi, resumeNextActive, resumeNestedCall;
      let prevCallSplitStates, prevCtrlTaint, blockCtrlLabels;
      let resumingInstr = null;
      if (resumePause && resumePause.kind === 'instr') {
        resumingInstr = resumePause;
        resumePause = null;
        const bc = resumingInstr.bCtx;
        blockId = bc.blockId;
        bm = blockMeta.get(blockId);
        variantIdx = bc.variantIdx;
        curWave = bc.curWave;
        curItemKey = bc.curItemKey;
        curSeq = bc.curSeq;
        curWaitLoopHdr = bc.curWaitLoopHdr;
        blkHdrs = bc.blkHdrs;
        block = bc.block;
        inState = bc.inState;
        prevPath = bc.prevPath;
        prevBlockId = bc.prevBlockId;
        prevFromBlock = bc.prevFromBlock;
        prevInLoopBlock = bc.prevInLoopBlock;
        prevStateIds = bc.prevStateIds;
        prevForInKey = bc.prevForInKey;
        bKey = bc.bKey;
        maxIntraBlockSplits = bc.maxIntraBlockSplits;
        resumed = true;
        activeStates = bc.activeStates;
        singleState = null;
        singleThrew = false;
        singleRouted = false;
        resumeIi = resumingInstr.ii;
        resumeAi = resumingInstr.ai;
        resumeNextActive = resumingInstr.nextActive;
        resumeNestedCall = null;
        prevCallSplitStates = bc.prevCallSplitStates;
        prevCtrlTaint = bc.prevCtrlTaint;
        blockCtrlLabels = bc.blockCtrlLabels;
        this.currentWidenGen = bc.widenGen || null;
      } else {
        if (pending.length === 0) break;
        if (ctx && ctx.signal) {
          checkAborted(ctx.signal);
          if (abortYieldDue(ctx)) {
            return { kind: 'abort', promise: yieldForAbort(ctx) };
          }
        }
        if ((ownSlice && isSliceHit(ownSlice)) || (ctx && ctx.walk && ctx.walk.yieldedForColdCallee)) {
          stepCtx.sliceHit = true;
          break;
        }
        const item = this.dequeueVariant();
        if (ownSlice && ownSlice.stopAtBlockId && item.blockId === ownSlice.stopAtBlockId) {
          this.repushItem(item.blockId, item.variantIdx, item.wave, item.key, item.waitLoopHdr, item.seq);
          stepCtx.stoppedAtBlock = true;
          break;
        }
        blockId = item.blockId;
        variantIdx = item.variantIdx;
        curWave = item.wave;
        curItemKey = item.key;
        curSeq = item.seq;
        curWaitLoopHdr = item.waitLoopHdr;
        // Tier 1 wait-on-exited-loop guard: if this block exited a loop that
        // yielded to a higher wave and still has pending work inside it, defer
        // this post-loop exit behind the loop's new wave so loop-exit invariants
        // never run prematurely ahead of their enclosing loop.
        if (curWaitLoopHdr != null && this.loopPendingCount && (this.loopPendingCount.get(curWaitLoopHdr) || 0) > 0) {
          const lq = this.loopQuantum ? this.loopQuantum.get(curWaitLoopHdr) : null;
          const hw = lq ? lq.wave : 0;
          if (curWave < hw) {
            this.repushItem(blockId, variantIdx, hw, curItemKey, curWaitLoopHdr);
            continue;
          }
        }
        if (budget && checkBudget(budget, fn, blockId, true)) {
          stepCtx.budgetHit = true;
          break;
        }
        ctx.walk.stepSeq = (ctx.walk.stepSeq || 0) + 1;
        if (ownSlice) tickSlice(ownSlice, ctx);
        if (prof) profilerRecordStep(prof, fn, blockId);
        bm = blockMeta.get(blockId);
        blkHdrs = bm ? bm.enclosingHdrs : null;
        if (blkHdrs) {
          let lqMap = this.loopQuantum;
          if (!lqMap) { lqMap = new Map(); this.loopQuantum = lqMap; }
          for (let hi = 0; hi < blkHdrs.length; hi++) {
            const h = blkHdrs[hi];
            let q = lqMap.get(h);
            if (!q) { q = { wave: 0, passes: 0, steps: 0 }; lqMap.set(h, q); }
            q.steps++;
          }
        }

        block = bm ? bm.block : cfg.blocks.get(blockId);
        if (!block) continue;
        const variants = blockVariants.get(blockId);
        if (!variants || variantIdx >= variants.length) continue;
        inState = variants[variantIdx];
        if (!inState) continue;
        const wgList = this.variantWidenGen ? this.variantWidenGen.get(blockId) : null;
        const curWidenGen = (wgList && variantIdx < wgList.length) ? (wgList[variantIdx] || null) : null;
        this.currentWidenGen = curWidenGen;
        if (curWidenGen && blkHdrs && blkHdrs.length > 0) {
          const innerHdr = blkHdrs[blkHdrs.length - 1];
          if (innerHdr !== blockId) {
            const hwg = this.headerWidenGen;
            let staleInLoop = false;
            for (const hk in curWidenGen) {
              const colon = hk.indexOf(':');
              const hBid = colon >= 0 ? hk.slice(0, colon) : hk;
              if (hBid === innerHdr && curWidenGen[hk] < (hwg ? (hwg.get(hk) || 0) : 0)) {
                staleInLoop = true;
                break;
              }
            }
            if (staleInLoop) {
              if (this.suspendedBlocks && this.suspendedBlocks.size > 0) {
                this.suspendedBlocks.delete(makeKey(blockId, variantIdx));
              }
              continue;
            }
          }
        }
        this.latestState = inState;
        const inFromBlock = inState._fromBlock || null;
        this.currentInFromBlock = inFromBlock;
        const stepList = this.variantConcreteStep ? this.variantConcreteStep.get(blockId) : null;
        const curConcreteStep = (stepList && variantIdx < stepList.length) ? (stepList[variantIdx] || null) : null;
        this.currentConcreteStep = curConcreteStep;

        const state = inState;
        const currentPath = state.path;
        prevPath = ctx.frame.path;
        prevBlockId = ctx.frame.blockId;
        prevFromBlock = ctx.frame.fromBlock;
        prevInLoopBlock = ctx.step.inLoopBlock;
        prevStateIds = ctx.step.stateAssumptionIds;
        prevForInKey = ctx.frame.activeForInKey;
        let activeForInKey = ((bm && (bm.exactForInLoop || bm.exactArrOfBlock || (this.shrinkLoopStates && bm.shrinkLoopHdr != null))) || curConcreteStep)
          ? this._computeActiveForInKey(bm, state, curConcreteStep)
          : null;
        if (activeForInKey && activeForInKey.startsWith('ai:') &&
            state && state.callStack && state.callStack.length > 0) {
          if (ctx && ctx.epochs) ctx.epochs.forInKeyUsed = (ctx.epochs.forInKeyUsed || 0) + 1;
          const topF = state.callStack[state.callStack.length - 1];
          const outerFk = topF && typeof topF.forInKey === 'string' ? topF.forInKey : null;
          if (outerFk && outerFk.startsWith('ai:') && outerFk.indexOf('.') === -1) {
            activeForInKey = outerFk + '.' + activeForInKey.slice(3);
          }
        }
        ctx.frame.path = currentPath;
        ctx.frame.blockId = blockId;
        ctx.frame.fromBlock = inFromBlock;
        ctx.step.inLoopBlock = !!(bm && bm.inLoopBlock);
        ctx.step.stateAssumptionIds = state.assumptionIds || [];
        ctx.frame.activeForInKey = activeForInKey;
        ctx.frame.blockStrongOverwritten = null;

        bKey = makeKey(blockId, variantIdx);
        let curBlkLive = 0;
        for (let vi = 0; vi < variants.length; vi++) if (variants[vi]) curBlkLive++;
        maxIntraBlockSplits = Math.max(1, Math.floor(BOUNDS.MAX_BLOCK_VARIANTS / Math.max(1, curBlkLive)));
        resumed = (this.suspendedBlocks && this.suspendedBlocks.size > 0) ? (this.suspendedBlocks.get(bKey) || null) : null;
        if (resumed) {
          this.suspendedBlocks.delete(bKey);
          activeStates = resumed.activeStates;
          singleState = null;
          singleThrew = false;
          singleRouted = false;
          resumeIi = resumed.ii;
          resumeAi = resumed.ai;
          resumeNextActive = resumed.nextActive;
          resumeNestedCall = resumed.nestedResume || null;
        } else {
          const fKeyReg = (bm && bm.finiteSetIndexKey && maxIntraBlockSplits >= 2) ? bm.finiteSetIndexKey : null;
          const fKeyVal = fKeyReg ? D.getReg(state, fKeyReg) : null;
          if (fKeyVal && fKeyVal.kind === D.V.ONE_OF && Array.isArray(fKeyVal.values) &&
              fKeyVal.values.length >= 2 && fKeyVal.values.length <= maxIntraBlockSplits &&
              fKeyVal.values.every(x => typeof x === 'string' || typeof x === 'number')) {
            activeStates = [];
            for (let vi = 0; vi < fKeyVal.values.length; vi++) {
              const x = fKeyVal.values[vi];
              let cv = D.concrete(x, typeof x, fKeyVal.provenance, fKeyVal.labels);
              if (D.preserveValueMeta) cv = D.preserveValueMeta(fKeyVal, cv);
              activeStates.push({
                state: D.unfreezeState(D.refineReg(state, fKeyReg, cv)),
                instrThrew: false,
                threwRoutedToCheck: false,
              });
            }
            singleState = null;
          } else {
            activeStates = null;
            singleState = D.unfreezeState(state);
          }
          singleThrew = false;
          singleRouted = false;
          resumeIi = 0;
          resumeAi = 0;
          resumeNextActive = null;
          resumeNestedCall = null;
        }
        prevCallSplitStates = ctx.step.callSplitStates;
        prevCtrlTaint = ctx.step.activeCtrlTaintLabels;
        blockCtrlLabels = this.getBlockCtrlLabels(blockId);
        ctx.step.callSplitStates = null;
        ctx.step.activeCtrlTaintLabels = blockCtrlLabels;
      }

      let blockSuspended = false;
      let bHandedOff = false;
      try {
        const instrs = block.instructions;
        const lastInstr = instrs.length > 0 ? instrs[instrs.length - 1] : null;
        const hasTrailingThrowCheck = !!(lastInstr && lastInstr.op === OP.OPAQUE &&
          (lastInstr.isTryThrowCheck || lastInstr.isFinallyThrowCheck) &&
          block.terminator && block.terminator.op === OP.BRANCH);
        for (let ii = resumeIi; ii < instrs.length; ii++) {
          const instr = instrs[ii];
          if (instr.op === OP.PHI) continue;
          if ((ii > resumeIi || (!resumeNextActive && resumeAi === 0 && !resumingInstr)) &&
              bm && bm.finiteGetIndexSplits && bm.finiteGetIndexSplits.has(ii) && maxIntraBlockSplits >= 2) {
            const kReg = instr.key;
            if (activeStates) {
              let canExpand = false;
              let projected = 0;
              for (let ei = 0; ei < activeStates.length; ei++) {
                const ent = activeStates[ei];
                const kv = (!ent.instrThrew && ent.state) ? D.getReg(ent.state, kReg) : null;
                if (kv && kv.kind === D.V.ONE_OF && Array.isArray(kv.values) &&
                    kv.values.length >= 2 && kv.values.length <= maxIntraBlockSplits &&
                    kv.values.every(x => typeof x === 'string' || typeof x === 'number')) {
                  canExpand = true;
                  projected += kv.values.length;
                } else {
                  projected += 1;
                }
              }
              if (canExpand && projected <= maxIntraBlockSplits) {
                const expanded = [];
                for (let ei = 0; ei < activeStates.length; ei++) {
                  const ent = activeStates[ei];
                  const kv = (!ent.instrThrew && ent.state) ? D.getReg(ent.state, kReg) : null;
                  if (kv && kv.kind === D.V.ONE_OF && Array.isArray(kv.values) &&
                      kv.values.length >= 2 && kv.values.length <= maxIntraBlockSplits &&
                      kv.values.every(x => typeof x === 'string' || typeof x === 'number')) {
                    for (let vi = 0; vi < kv.values.length; vi++) {
                      const x = kv.values[vi];
                      let cv = D.concrete(x, typeof x, kv.provenance, kv.labels);
                      if (D.preserveValueMeta) cv = D.preserveValueMeta(kv, cv);
                      expanded.push({
                        state: D.unfreezeState(D.refineReg(ent.state, kReg, cv)),
                        instrThrew: false,
                        threwRoutedToCheck: false,
                      });
                    }
                  } else {
                    expanded.push(ent);
                  }
                }
                activeStates = expanded;
              }
            } else if (!singleThrew && singleState) {
              const kv = D.getReg(singleState, kReg);
              if (kv && kv.kind === D.V.ONE_OF && Array.isArray(kv.values) &&
                  kv.values.length >= 2 && kv.values.length <= maxIntraBlockSplits &&
                  kv.values.every(x => typeof x === 'string' || typeof x === 'number')) {
                activeStates = [];
                for (let vi = 0; vi < kv.values.length; vi++) {
                  const x = kv.values[vi];
                  let cv = D.concrete(x, typeof x, kv.provenance, kv.labels);
                  if (D.preserveValueMeta) cv = D.preserveValueMeta(kv, cv);
                  activeStates.push({
                    state: D.unfreezeState(D.refineReg(singleState, kReg, cv)),
                    instrThrew: false,
                    threwRoutedToCheck: false,
                  });
                }
                singleState = null;
              }
            }
          }
          let nextActive = (ii === resumeIi && resumeNextActive) ? resumeNextActive : null;
          const startAi = (ii === resumeIi) ? resumeAi : 0;
          const nActive = activeStates ? activeStates.length : 1;
          for (let ai = startAi; ai < nActive; ai++) {
            const entry = activeStates ? activeStates[ai] : null;
            if (!resumingInstr && (entry ? entry.instrThrew : singleThrew)) {
              if (nextActive) nextActive.push(entry);
              else if (!entry) break;
              continue;
            }
            let curState, wasDefiniteThrow, mutSeqBefore, mutCountBefore, dropRefinements;
            let outerSliceNow, op, opaqueWriteRisk, userInvokeBefore;
            let probeHits, probePreInputs, savedPreInstrState, childSlice, prevHeap, emittedResume;
            if (resumingInstr) {
              const ri = resumingInstr;
              resumingInstr = null;
              curState = ri.resolved;
              wasDefiniteThrow = ri.wasDefiniteThrow;
              mutSeqBefore = ri.mutSeqBefore;
              mutCountBefore = ri.mutCountBefore;
              dropRefinements = ri.dropRefinements;
              outerSliceNow = ri.outerSliceNow;
              op = ri.op;
              opaqueWriteRisk = ri.opaqueWriteRisk;
              userInvokeBefore = ri.userInvokeBefore;
              probeHits = ri.probeHits;
              probePreInputs = ri.probePreInputs;
              savedPreInstrState = ri.savedPreInstrState;
              childSlice = ri.childSlice;
              prevHeap = ri.prevHeap;
              emittedResume = ri.emittedResume;
            } else {
              const rawEntryState = entry ? entry.state : singleState;
              curState = rawEntryState._frozen ? D.unfreezeState(rawEntryState) : rawEntryState;
              wasDefiniteThrow = D.isDefiniteThrow(curState);
              ctx.frame.path = curState.path;
              ctx.step.stateAssumptionIds = curState.assumptionIds || [];
              if (isTopFn) {
                ctx.walk.liveTopState = curState;
                const iloc = module.sourceMap && instr._id != null ? module.sourceMap.get(instr._id) : null;
                if (iloc && iloc.file) ctx.walk.activeTopScriptFile = iloc.file;
              }
              ctx.step.instrThrew = false;
              ctx.step.instrSliced = false;
              ctx.step.callSplitStates = null;
              ctx.step.curInstrId = instr._id;
              mutSeqBefore = ctx.epochs.mutSeq || 0;
              mutCountBefore = ctx.epochs.mutCount || 0;
              dropRefinements = false;
              op = instr.op;
              if (ctx.frame.blockStrongOverwritten &&
                  (activeStates !== null ||
                   (op !== OP.GET_PROP && op !== OP.SET_PROP && op !== OP.GET_INDEX &&
                    op !== OP.CONST && op !== OP.UN_OP && op !== OP.BIN_OP &&
                    op !== OP.GET_THIS && op !== OP.GET_GLOBAL && op !== OP.ALLOC &&
                    op !== OP.FUNC && op !== OP.CALL))) {
                ctx.frame.blockStrongOverwritten = null;
              }
              if (op === OP.CALL || op === OP.NEW) {
                const calleeVal = D.getReg(curState, op === OP.CALL ? instr.callee : instr.ctor);
                const opaqueCallee = !calleeVal || calleeVal.kind === D.V.TOP ||
                  (calleeVal.kind === D.V.OPAQUE && !calleeVal.typeName && !calleeVal.boundCall);
                if (opaqueCallee) {
                  if (bm && bm.universalGuardOf) {
                    const hdrs = bm.universalGuardOf;
                    for (let hi = 0; hi < hdrs.length; hi++) this.loopHadOpaqueCall.add(hdrs[hi]);
                  }
                  const inv = ctx.typeDB && ctx.typeDB.sourceInvalidation;
                  if (inv && Array.isArray(inv.byOpaqueCall)) {
                    for (let oi = 0; oi < inv.byOpaqueCall.length; oi++) GEN.invalidateSource(ctx, inv.byOpaqueCall[oi]);
                  }
                  if (instr.thisArg != null) GEN.markOpaqueMutated(ctx, D.getReg(curState, instr.thisArg));
                  if (instr.args) for (let argi = 0; argi < instr.args.length; argi++) GEN.markOpaqueMutated(ctx, D.getReg(curState, instr.args[argi]));
                }
                if (ctx.gens.hasRefinements) {
                  const callMutKind = classifyCallMutation(curState, instr, calleeVal);
                  if (callMutKind !== 1) {
                    if (callMutKind === 0 && instr.args) {
                      for (let argi = 0; argi < instr.args.length; argi++) {
                        if (this._markCallArgRefinement(D.getReg(curState, instr.args[argi]))) dropRefinements = true;
                      }
                    }
                    if (instr.thisArg != null && this._markCallArgRefinement(D.getReg(curState, instr.thisArg))) {
                      dropRefinements = true;
                    }
                  }
                }
              } else if (op === OP.SET_PROP || op === OP.SET_INDEX ||
                         op === OP.DELETE_PROP || op === OP.DELETE_INDEX) {
                if (op === OP.SET_PROP) noteMethodTamper(ctx, curState, defs, instr);
                const recvVal = D.getReg(curState, instr.object);
                GEN.markOpaqueMutated(ctx, recvVal);
                if (recvVal && recvVal.refinedProps) {
                  const isDisj = recvVal.kind === D.V.DISJUNCT && Array.isArray(recvVal.variants);
                  const vs = isDisj ? recvVal.variants : null;
                  const len = isDisj ? vs.length : 1;
                  for (let vi = 0; vi < len; vi++) {
                    const vv = isDisj ? vs[vi] : recvVal;
                    if (vv && vv.kind !== D.V.OPAQUE && vv.kind !== D.V.TOP) {
                      dropRefinements = true;
                      break;
                    }
                  }
                }
              }
              outerSliceNow = ctx.walk.activeSlice;
              const hasOuterSlice = !!outerSliceNow;
              const mayHaveSliceBudget = hasOuterSlice || (ctx.walk.inRecPass1 === 0 && budget !== null);
              let pureZeroTrapChecked = false;
              let isPureZeroTrapCall = false;
              opaqueWriteRisk = false;
              if (curState.dynIdx) {
                if (op === OP.CALL) {
                  pureZeroTrapChecked = true;
                  isPureZeroTrapCall = isPureZeroTrapCallInstr(curState, instr);
                  opaqueWriteRisk = !isPureZeroTrapCall;
                } else if (op === OP.NEW || op === OP.YIELD) {
                  opaqueWriteRisk = true;
                } else if (op === OP.SET_PROP || op === OP.SET_INDEX ||
                           op === OP.DELETE_PROP || op === OP.DELETE_INDEX) {
                  opaqueWriteRisk = receiverMayBeNonOrdinary(curState, D.getReg(curState, instr.object));
                }
              }
              userInvokeBefore = ctx.epochs.userInvoke || 0;
              probeHits = null;
              probePreInputs = null;
              if (ctx.probes) {
                const pLoc = (module.sourceMap && instr._id != null && module.sourceMap.get(instr._id)) ||
                  { file: module.name, line: 0, col: 0, pos: 0 };
                probeHits = matchProbes(ctx.probes, pLoc, fn, op);
                if (probeHits) {
                  probePreInputs = { loc: pLoc, entries: collectInstrInputEntries(curState, instr) };
                }
              }
              ctx.step.preservedOpaqueDynKey = null;
              let canInvoke = false;
              if (mayHaveSliceBudget) {
                if (op === OP.CALL) {
                  if (!pureZeroTrapChecked) {
                    isPureZeroTrapCall = isPureZeroTrapCallInstr(curState, instr);
                  }
                  canInvoke = !isPureZeroTrapCall;
                } else if (op === OP.NEW || op === OP.EVAL || op === OP.AWAIT ||
                    op === OP.FOR_OF_INIT || op === OP.FOR_OF_NEXT || op === OP.SPREAD) {
                  canInvoke = true;
                } else if (op === OP.GET_PROP || op === OP.GET_INDEX) {
                  canInvoke = propOpMayInvokeUserCode(ctx, curState, D.getReg(curState, instr.object), false);
                } else if (op === OP.SET_PROP || op === OP.SET_INDEX ||
                    op === OP.DELETE_PROP || op === OP.DELETE_INDEX) {
                  canInvoke = propOpMayInvokeUserCode(ctx, curState, D.getReg(curState, instr.object), true);
                } else if (op === OP.BIN_OP) {
                  const binOp = instr.operator;
                  if (binOp !== '===' && binOp !== '!==' && binOp !== '&&' && binOp !== '||' && binOp !== '??') {
                    canInvoke = !isPrimitiveWorklistVal(D.getReg(curState, instr.left)) ||
                      !isPrimitiveWorklistVal(D.getReg(curState, instr.right));
                  }
                } else if (op === OP.UN_OP) {
                  const unOp = instr.operator;
                  if (unOp !== 'typeof' && unOp !== '!' && unOp !== 'void') {
                    canInvoke = !isPrimitiveWorklistVal(D.getReg(curState, instr.operand));
                  }
                } else if (op === OP.IN || op === OP.INSTANCEOF) {
                  canInvoke = true;
                }
              }
              let canArmChild = false;
              if (canInvoke && ctx.walk.inRecPass1 === 0 && pending.length > 0 && !(outerSliceNow && outerSliceNow.isChildSlice)) {
                let outerSliceActive = false;
                if (outerSliceNow) {
                  const hasCbs = !!(ctx.events && ctx.events.registeredCallbacks && ctx.events.registeredCallbacks.length > 0);
                  for (let sc = outerSliceNow; sc; sc = sc.parent) {
                    if (!sc.onlyWhenCallbacks || hasCbs) { outerSliceActive = true; break; }
                  }
                }
                if ((outerSliceActive || budget !== null) &&
                    this.hasPendingSibling(curWave, bm ? bm.topoLevel : 0, null, blockId)) {
                  canArmChild = true;
                }
              }
              const shouldArmChild = canInvoke && canArmChild;
              const needPreSnap = canInvoke && (hasOuterSlice || shouldArmChild);
              savedPreInstrState = null;
              childSlice = null;
              if (needPreSnap) {
                savedPreInstrState = D.freezeState(curState);
                curState = D.unfreezeState(savedPreInstrState);
              }
              prevHeap = curState.heap;
              if (shouldArmChild) {
                childSlice = this._armChildSlice(bKey, outerSliceNow, budget);
              }
              const savedResumeIn = ctx.walk.resumeCallIn;
              const savedResumeOut = ctx.walk.resumeCallOut;
              ctx.walk.resumeCallIn = (ii === resumeIi && ai === resumeAi && resumeNestedCall) ? resumeNestedCall : null;
              ctx.walk.resumeCallOut = null;
              emittedResume = null;
              let stepRes;
              let iHandedOff = false;
              try {
                stepRes = applyInstruction(ctx, curState, instr);
                if (stepRes && typeof stepRes.then === 'function') {
                  iHandedOff = true;
                  bHandedOff = true;
                  if (!activeStates) {
                    activeStates = [{ state: curState, instrThrew: singleThrew, threwRoutedToCheck: singleRouted }];
                  }
                  return {
                    kind: 'instr',
                    promise: stepRes,
                    resolved: null,
                    emittedResume: null,
                    savedResumeIn,
                    savedResumeOut,
                    bCtx: {
                      blockId, variantIdx, curWave, curItemKey, curSeq, curWaitLoopHdr, blkHdrs, block, inState,
                      prevPath, prevBlockId, prevFromBlock, prevInLoopBlock, prevStateIds, prevForInKey,
                      bKey, maxIntraBlockSplits, activeStates, prevCallSplitStates, prevCtrlTaint, blockCtrlLabels,
                      widenGen: this.currentWidenGen,
                    },
                    ii, ai, nextActive,
                    wasDefiniteThrow, mutSeqBefore, mutCountBefore, dropRefinements,
                    outerSliceNow, op, opaqueWriteRisk, userInvokeBefore,
                    probeHits, probePreInputs, savedPreInstrState, childSlice, prevHeap,
                  };
                }
                curState = stepRes;
              } finally {
                if (!iHandedOff) {
                  emittedResume = ctx.walk.resumeCallOut;
                  ctx.walk.resumeCallIn = savedResumeIn;
                  ctx.walk.resumeCallOut = savedResumeOut;
                  if (childSlice) ctx.walk.activeSlice = outerSliceNow;
                }
              }
            }

            if (ctx.step.instrSliced) {
              activeStates = this._handleInstrSliced(
                bKey, blockId, variantIdx, curWave, curItemKey, curSeq, curWaitLoopHdr, blkHdrs,
                ii, ai, activeStates, entry, nextActive, singleState, singleThrew, singleRouted,
                savedPreInstrState, outerSliceNow, childSlice, emittedResume, instr, userInvokeBefore
              );
              blockSuspended = true;
              break;
            }

            const preservedOpaqueDynKey = ((ctx.epochs.userInvoke || 0) === userInvokeBefore)
              ? ctx.step.preservedOpaqueDynKey
              : null;
            ctx.step.preservedOpaqueDynKey = null;
            const splits = ctx.step.callSplitStates;
            ctx.step.callSplitStates = null;
            if (ctx.frame.blockStrongOverwritten &&
                (op === OP.CALL || op === OP.NEW || (ctx.epochs.userInvoke || 0) !== userInvokeBefore ||
                 (splits && splits.length >= 2) || activeStates !== null)) {
              ctx.frame.blockStrongOverwritten = null;
            }
            if (ctx.taintEnabled !== false) {
              if (splits && splits.length >= 2) {
                for (let si = 0; si < splits.length; si++) {
                  recordInstrTaintSite(ctx, module, fn.id, blockId, splits[si], instr, blockCtrlLabels);
                }
              } else {
                recordInstrTaintSite(ctx, module, fn.id, blockId, curState, instr, blockCtrlLabels);
              }
            }
            if (ctx.profiler && instr.dest != null) {
              if (splits && splits.length >= 2) {
                for (let si = 0; si < splits.length; si++) this._recordOpaqueOriginForState(splits[si], blockId, instr);
              } else {
                this._recordOpaqueOriginForState(curState, blockId, instr);
              }
            }
            if (probeHits && probePreInputs) {
              this._recordProbeHits(probeHits, probePreInputs, blockId, instr, splits, curState);
            }
            let dropObjOnly = false;
            if (!dropRefinements && ctx.gens.refinedObj &&
                ((curState && heapDiffersFromSnapshot(curState.heap, prevHeap)) ||
                 (splits && splits.some(s => s && heapDiffersFromSnapshot(s.heap, prevHeap))))) {
              dropObjOnly = true;
            }
            if (dropRefinements && (ctx.epochs.mutCount || 0) === mutCountBefore) {
              ctx.epochs.mutCount = mutCountBefore + 1;
            } else if (dropObjOnly && (ctx.epochs.mutCount || 0) === mutCountBefore) {
              GEN.markObjHeapMutated(ctx);
            }
            const postMutated = (ctx.epochs.mutSeq || 0) !== mutSeqBefore || (ctx.epochs.mutCount || 0) !== mutCountBefore;

            if (splits && splits.length >= 2) {
              const splitRes = this._handleCallSplits(
                splits, blockId, instr, op, curState, prevHeap, opaqueWriteRisk, userInvokeBefore,
                preservedOpaqueDynKey, postMutated, mutSeqBefore, wasDefiniteThrow, hasTrailingThrowCheck,
                ii, instrs.length, lastInstr, maxIntraBlockSplits, activeStates, entry, nextActive, ai, nActive
              );
              nextActive = splitRes.nextActive;
              if (splitRes.singleUpdate) {
                singleState = splitRes.singleUpdate.state;
                singleThrew = splitRes.singleUpdate.instrThrew;
                singleRouted = splitRes.singleUpdate.threwRoutedToCheck;
              }
            } else if (ctx.step.instrThrew) {
              ctx.step.instrThrew = false;
              curState = this._finalizeStep(curState, blockId, instr, op, curState, prevHeap, opaqueWriteRisk, userInvokeBefore, preservedOpaqueDynKey, postMutated, mutSeqBefore);
              let routed = false;
              if (hasTrailingThrowCheck && ii < instrs.length - 1) {
                curState = applyInstruction(ctx, curState, lastInstr);
                routed = true;
              }
              if (entry) {
                entry.instrThrew = true;
                if (routed) entry.threwRoutedToCheck = true;
                entry.state = curState;
                if (nextActive) nextActive.push(entry);
              } else {
                singleThrew = true;
                singleRouted = routed;
                singleState = curState;
              }
            } else {
              const finState = this._finalizeStep(curState, blockId, instr, op, curState, prevHeap, opaqueWriteRisk, userInvokeBefore, preservedOpaqueDynKey, postMutated, mutSeqBefore);
              if (entry) {
                entry.state = finState;
                if (nextActive) nextActive.push(entry);
              } else {
                singleState = finState;
              }
            }
          }
          if (blockSuspended) break;
          if (nextActive) activeStates = nextActive;
          else if (!activeStates && singleThrew) break;
        }
        if (!blockSuspended) {
          const matchHooks = bm ? bm.charScannerMatch : null;
          const perIterPairs = bm ? bm.perIterPairs : null;
          if (!activeStates) {
            if (matchHooks) {
              for (let mi = 0; mi < matchHooks.length; mi++) {
                const mh = matchHooks[mi];
                const rv = D.getReg(singleState, mh.reReg);
                if (rv && rv.kind !== D.V.BOTTOM) {
                  let list = this.charScannerRegexes.get(mh.hdrBid);
                  if (!list) { list = []; this.charScannerRegexes.set(mh.hdrBid, list); }
                  list.push(rv);
                }
              }
            }
            if (perIterPairs) {
              singleState = flushPerIterationSlots(singleState, fn.id, perIterPairs, typeDB, ctx);
            }
            singleState = D.freezeState(singleState);
          } else {
            for (let ai = 0; ai < activeStates.length; ai++) {
              if (matchHooks) {
                for (let mi = 0; mi < matchHooks.length; mi++) {
                  const mh = matchHooks[mi];
                  const rv = D.getReg(activeStates[ai].state, mh.reReg);
                  if (rv && rv.kind !== D.V.BOTTOM) {
                    let list = this.charScannerRegexes.get(mh.hdrBid);
                    if (!list) { list = []; this.charScannerRegexes.set(mh.hdrBid, list); }
                    list.push(rv);
                  }
                }
              }
              if (perIterPairs) {
                activeStates[ai].state = flushPerIterationSlots(activeStates[ai].state, fn.id, perIterPairs, typeDB, ctx);
              }
              activeStates[ai].state = D.freezeState(activeStates[ai].state);
            }
          }
        }
      } finally {
        if (!bHandedOff) {
          this._restoreBlockFrame(prevPath, prevBlockId, prevFromBlock, prevInLoopBlock, prevStateIds, prevForInKey, prevCallSplitStates, prevCtrlTaint);
        }
      }

      if (blockSuspended) continue;

      if (!activeStates) {
        if (singleThrew && !singleRouted) {
          this.uncaughtThrowStates.push(singleState);
          this.thrownStates.push(singleState);
          continue;
        }
        this.latestState = singleState;
        if (isTopFn) ctx.walk.liveTopState = singleState;
        let outList = variantOutStates.get(blockId);
        if (!outList) { outList = []; variantOutStates.set(blockId, outList); }
        outList[variantIdx] = singleState;
        if (inState._fromBlock) {
          if (!this.variantOutFrom) this.variantOutFrom = new Map();
          let fromList = this.variantOutFrom.get(blockId);
          if (!fromList) { fromList = []; this.variantOutFrom.set(blockId, fromList); }
          fromList[variantIdx] = inState._fromBlock;
        } else if (this.variantOutFrom) {
          const fromList = this.variantOutFrom.get(blockId);
          if (fromList) fromList[variantIdx] = null;
        }
        const term = block.terminator;
        if (!term) continue;
        const brPause = this._runSingleTerminator(blockId, inState, term, singleState, blockCtrlLabels);
        if (brPause) return brPause;
        continue;
      }

      const liveOut = [];
      for (let ai = 0; ai < activeStates.length; ai++) {
        const entry = activeStates[ai];
        if (entry.instrThrew && !entry.threwRoutedToCheck) {
          this.uncaughtThrowStates.push(entry.state);
          this.thrownStates.push(entry.state);
        } else {
          liveOut.push(entry.state);
        }
      }
      if (liveOut.length === 0) continue;
      this.latestState = liveOut[liveOut.length - 1];
      if (isTopFn) ctx.walk.liveTopState = this.latestState;

      // Stash the per-variant out-state(s) and entry predecessor tag for exit collection.
      let outList = variantOutStates.get(blockId);
      if (!outList) { outList = []; variantOutStates.set(blockId, outList); }
      outList[variantIdx] = liveOut.length === 1 ? liveOut[0] : liveOut;
      if (inState._fromBlock) {
        if (!this.variantOutFrom) this.variantOutFrom = new Map();
        let fromList = this.variantOutFrom.get(blockId);
        if (!fromList) { fromList = []; this.variantOutFrom.set(blockId, fromList); }
        fromList[variantIdx] = inState._fromBlock;
      } else if (this.variantOutFrom) {
        const fromList = this.variantOutFrom.get(blockId);
        if (fromList) fromList[variantIdx] = null;
      }

      // Handle the terminator for each live post-state.
      const term = block.terminator;
      if (!term) continue;

      if (liveOut.length >= 2) this.disableConcreteLoopsForBlock(blockId);
      const brPause = this._runTerminators(blockId, inState, term, liveOut, blockCtrlLabels, 0);
      if (brPause) return brPause;
    }

    if ((stepCtx.sliceHit || stepCtx.stoppedAtBlock) && !stepCtx.budgetHit && pending.length > 0) {
      stepCtx.walkRes = {
        exitState: this.entryState,
        exitVariants: [],
        thrownStates: [],
        blockVariants,
        takenEdges: this.buildTakenEdgesSet(),
        returnValue: D.bottom(),
        partial: false,
        sliced: !!stepCtx.sliceHit,
        stoppedAtBlock: !!stepCtx.stoppedAtBlock,
        done: false,
        liveState: this.latestState,
        _actId: this.actId,
      };
      return null;
    }
    stepCtx.walkRes = this.finalize(stepCtx.budgetHit);
    return null;
  }

  async _driveAsync(stepCtx, pause) {
    const ctx = this.ctx;
    try {
      while (pause !== null) {
        if (pause.kind === 'abort') {
          await pause.promise;
          pause = this._driveSync(stepCtx, null);
        } else if (pause.kind === 'instr') {
          let resolved;
          let settledOk = false;
          try {
            resolved = await pause.promise;
            settledOk = true;
          } finally {
            pause.emittedResume = ctx.walk.resumeCallOut;
            ctx.walk.resumeCallIn = pause.savedResumeIn;
            ctx.walk.resumeCallOut = pause.savedResumeOut;
            if (pause.childSlice) ctx.walk.activeSlice = pause.outerSliceNow;
            if (!settledOk) this._restoreBlockFrameObj(pause.bCtx);
          }
          pause.resolved = resolved;
          pause = this._driveSync(stepCtx, pause);
        } else if (pause.kind === 'branch') {
          await pause.promise;
          pause = this._driveSync(stepCtx, pause);
        }
      }
      return stepCtx.walkRes;
    } finally {
      this._cleanupStep(stepCtx);
    }
  }
}

function createWorklistSession(module, fn, initialState, ctx, opts) {
  return new WorklistSession(module, fn, initialState, ctx, opts);
}

async function stepWorklistSession(session, sliceOpts) {
  return await session.step(sliceOpts);
}

module.exports = {
  analyseFunction,
  createWorklistSession,
  stepWorklistSession,
};

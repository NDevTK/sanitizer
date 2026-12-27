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
const { bakePhis, computeBlockDynIdxRelevance } = require('./worklist/liveness.js');
const {
  refineForBranch,
  noteMethodTamper,
  refinementContradicts,
} = require('./worklist/refine.js');
const {
  readShrinkMeasure,
  mergeWidenGen,
  insertVariant,
  withFromBlock,
  stripRefinedProps,
  receiverMayBeNonOrdinary,
} = require('./worklist/variants.js');
const { getFnCfgAnalysis } = require('./worklist/cfg-analysis.js');
const { collectFunctionExitSummary } = require('./worklist/exit-summary.js');
const {
  narrowValidatedArrayOnExit,
  narrowCharScannerOnExit,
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
  const rvs = D.disjunctVariants(recvVal);
  for (let ri = 0; ri < rvs.length; ri++) {
    const rv = rvs[ri];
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
  if (instr.op !== OP.CALL || !calleeVal) return 0;
  const cvs = D.disjunctVariants(calleeVal);
  if (cvs.length === 0) return 0;
  let mutatesOnlyThis = false;
  for (let ci = 0; ci < cvs.length; ci++) {
    const cv = cvs[ci];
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
  const cvs = D.disjunctVariants(cVal);
  if (cvs.length === 0) return false;
  for (let ci = 0; ci < cvs.length; ci++) {
    const cv = cvs[ci];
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
  if (ctx && ctx.walk && ctx.walk.activeSlice && isSliceHit(ctx.walk.activeSlice)) {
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

// D6: 5-layer reachability cascade for OP.BRANCH terminators. Every check goes
// through all 5 layers in order, stopping at the first layer that can decide.
function handleBranchTerminator(module, fn, cfg, blockId, inState, state, term, defs, ctx, enqueue, onBranchSplit, onTaintedBranchSplit) {
  const varPath = state.path;
  const rawCond = term.cond ? D.overlayGet(state.regs, term.cond) : undefined;
  const cond = rawCond || D.bottom();
  const recordBranchProbe = (thenTaken, elseTaken) => {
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
  };
  if (rawCond && rawCond.kind === D.V.BOTTOM) {
    recordBranchProbe(false, false);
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
    recordBranchProbe(true, false);
    enqueue(term.trueTarget, nextState, blockId);
    return;
  }
  if (truthy === false) {
    recordBranchProbe(false, true);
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

  const finishBranch = () => {
    if (prunedByCallerPath) {
      ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
      if (varPath.incompatible || (condForm && condForm.incompatible)) {
        ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
      }
    }
    recordBranchProbe(!trueDead, !falseDead);
    if (!trueDead && !falseDead) {
      if (onBranchSplit) onBranchSplit();
      if (onTaintedBranchSplit && hasLabels(cond)) onTaintedBranchSplit(cond.labels);
    }
    if (!trueDead) {
      enqueue(term.trueTarget, D.withPath(trueState, trueEdge), blockId);
    }
    if (!falseDead) {
      enqueue(term.falseTarget, D.withPath(falseState, falseEdge), blockId);
    }
  };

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
        finishBranch();
      })();
    }
  }

  finishBranch();
}

function createWorklistSession(module, fn, initialState, ctx, opts) {
  const cfg = fn.cfg;
  const typeDB = ctx && ctx.typeDB;
  const depthAtCreate = ctx.walk.walkDepth || 0;
  const isCallbackJob = !!(opts && opts.isCallbackJob) || (depthAtCreate === 0 && !!module && fn !== module.top);
  const actId = (opts && opts.actId != null) ? opts.actId : (++ctx.epochs.fnAct);
  const jobKey = isCallbackJob ? ('cb:' + fn.id) : null;
  let sessJobStarted = false;
  let sessJobInvalidated = null;
  let sessEnqueued = false;
  let entryState = initialState;
  let latestState = initialState;
  let done = false;
  let finalResult = null;
  const entryCtrlLabels = (ctx && ctx.step && ctx.step.activeCtrlTaintLabels && ctx.step.activeCtrlTaintLabels.size > 0)
    ? new Set(ctx.step.activeCtrlTaintLabels)
    : null;
  const fnCtrlTaint = new Map();
  const getBlockCtrlLabels = (bid) => {
    const local = fnCtrlTaint.get(bid);
    if (!entryCtrlLabels) return local || null;
    if (!local) return entryCtrlLabels;
    const merged = new Set(entryCtrlLabels);
    for (const l of local) merged.add(l);
    return merged;
  };
  const markTaintedCtrlSplit = (bid, labels) => {
    if (!labels || labels.size === 0 || (ctx && ctx.taintEnabled === false)) return;
    const depBlocks = computeControlDependentBlocks(cfg, bid);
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
      if (added && blockVariants.has(dbid)) {
        stampBlockControlTaint(ctx, module, fn, dbid, labels);
      }
    }
  };

  // Per-block in-state: each block holds a list of variants
  // merged from its predecessors. Equivalent shapes collapse;
  // distinct shapes stay separate so cross-register correlation
  // survives join points.
  const blockVariants = new Map();       // BlockId → Variant[]
  const walkHeapReachCache = { enTrie: null, map: new WeakMap() };
  const takenEdgesByPred = new Map();    // pred BlockId → Set<target BlockId>
  const buildTakenEdgesSet = () => {
    const out = new Set();
    for (const [pred, tgts] of takenEdgesByPred) {
      for (const tgt of tgts) out.add(pred + '\0' + tgt);
    }
    return out;
  };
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
    topoLevel,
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
    loopBlocksOfHeader,
    enclosingLoopHeaders,
    resolveLoopThresholds,
    wtoFwdKey,
    wtoBackKey,
  } = getFnCfgAnalysis(fn, cfg);
  const concreteLoopStates = new Map(); // hdrBid -> { entryPath, steps, disabled }
  const variantConcreteStep = new Map(); // blockId -> Array<string | null>
  let currentConcreteStep = null;
  const headerWidenGen = new Map(); // 'hdrBid:vIdx' -> monotonic widening generation
  const variantWidenGen = new Map(); // blockId -> Array<Record<string, number> | null>
  let currentWidenGen = null;
  const disableConcreteLoopsForBlock = (bid) => {
    const hdrs = enclosingLoopHeaders.get(bid);
    if (!hdrs) return;
    for (let hi = 0; hi < hdrs.length; hi++) {
      const h = hdrs[hi];
      const cls = concreteLoopStates.get(h);
      if (cls) cls.disabled = true;
      if (currentConcreteStep && currentConcreteStep.startsWith(h + ':')) {
        currentConcreteStep = null;
      }
    }
  };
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

  // Binary min-heap priority queue of (blockId, variantIdx) pairs keyed by
  // `(wave, wtoKey, seq)` — Tier 1 Topo-BFS + bounded-quantum WTO wave
  // demotion keeps sibling branches advancing fairly without letting post-loop
  // continuations run prematurely ahead of their enclosing loop.
  const pending = [];
  const queuedItems = new Map();       // "blockId:variantIdx" -> heap item
  const loopQuantum = new Map();       // hdrBid -> { wave, passes, steps }
  const loopPendingCount = new Map();  // hdrBid -> count of items in `pending` inside hdrBid
  const suspendedBlocks = new Map();   // "blockId:variantIdx" -> { ii, ai, activeStates, nextActive }
  const blockSliceSteps = new Map();   // "blockId:variantIdx" -> current soft-slice step limit
  const blockSliceMs = new Map();      // "blockId:variantIdx" -> current soft-slice wall-clock ms limit
  let enqueueSeq = 0;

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

  function pushHeapItem(item) {
    queuedItems.set(item.keyStr, item);
    const hdrs = enclosingLoopHeaders.get(item.blockId);
    if (hdrs) {
      for (let hi = 0; hi < hdrs.length; hi++) {
        const h = hdrs[hi];
        loopPendingCount.set(h, (loopPendingCount.get(h) || 0) + 1);
      }
    }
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
    queuedItems.delete(top.keyStr);
    const hdrs = enclosingLoopHeaders.get(top.blockId);
    if (hdrs) {
      for (let hi = 0; hi < hdrs.length; hi++) {
        const h = hdrs[hi];
        const nextC = (loopPendingCount.get(h) || 0) - 1;
        if (nextC > 0) loopPendingCount.set(h, nextC);
        else loopPendingCount.delete(h);
      }
    }
    return top;
  }

  function repushItem(blockId, variantIdx, wave, wtoKey, waitLoopHdr, keepSeq) {
    const keyStr = makeKey(blockId, variantIdx);
    const existing = queuedItems.get(keyStr);
    if (existing) {
      if (waitLoopHdr === null && existing.waitLoopHdr !== null) {
        existing.waitLoopHdr = null;
      }
      return;
    }
    pushHeapItem({ keyStr, blockId, variantIdx, wave, key: wtoKey, seq: keepSeq != null ? keepSeq : ++enqueueSeq, waitLoopHdr });
  }

  function hasPendingSibling(maxWave, maxTopoLevel, excludeLoopHdr, excludeBlockId) {
    for (let pi = 0; pi < pending.length; pi++) {
      const p = pending[pi];
      if (p.waitLoopHdr != null || p.wave > maxWave) continue;
      if (excludeBlockId != null && p.blockId === excludeBlockId) continue;
      if ((topoLevel.get(p.blockId) || 0) > maxTopoLevel) continue;
      if (excludeLoopHdr != null) {
        const ph = enclosingLoopHeaders.get(p.blockId);
        if (ph && ph.indexOf(excludeLoopHdr) !== -1) continue;
      }
      return true;
    }
    return false;
  }

  function enqueueVariant(blockId, variantIdx, isBackEdge, fromBlock) {
    const keyStr = makeKey(blockId, variantIdx);
    // Outermost enclosing loop exited by `fromBlock -> blockId`, if any.
    let waitLoopHdr = null;
    const toHdrs = enclosingLoopHeaders.get(blockId);
    if (fromBlock != null) {
      const fromHdrs = enclosingLoopHeaders.get(fromBlock);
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
    const existing = queuedItems.get(keyStr);
    if (existing) {
      if (waitLoopHdr === null && existing.waitLoopHdr !== null) {
        existing.waitLoopHdr = null;
      }
      return;
    }
    let wave = 0;
    if (isBackEdge) {
      let q = loopQuantum.get(blockId);
      if (!q) { q = { wave: 0, passes: 0, steps: 0 }; loopQuantum.set(blockId, q); }
      q.passes++;
      if ((q.passes >= WTO_QUANTUM_PASSES || q.steps >= WTO_QUANTUM_STEPS) &&
          hasPendingSibling(q.wave, topoLevel.get(blockId) || 0, blockId)) {
        q.wave++;
        q.passes = 0;
        q.steps = 0;
      }
    }
    if (toHdrs) {
      for (let hi = 0; hi < toHdrs.length; hi++) {
        const h = toHdrs[hi];
        const q = loopQuantum.get(h);
        if (q) {
          if (!isBackEdge && q.steps >= WTO_QUANTUM_STEPS &&
              hasPendingSibling(q.wave, topoLevel.get(h) || 0, h)) {
            q.wave++;
            q.passes = 0;
            q.steps = 0;
          }
          if (q.wave > wave) wave = q.wave;
        }
      }
    }
    if (waitLoopHdr != null) {
      const lq = loopQuantum.get(waitLoopHdr);
      if (lq && lq.wave > wave) wave = lq.wave;
    }
    const wtoKey = isBackEdge
      ? (wtoBackKey.get(blockId) || [0, blockOrder.get(blockId) || 0])
      : (wtoFwdKey.get(blockId) || [0, blockOrder.get(blockId) || 0]);
    pushHeapItem({ keyStr, blockId, variantIdx, wave, key: wtoKey, seq: ++enqueueSeq, waitLoopHdr });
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


  let currentInFromBlock = null;
  const charScannerSkipVals = new Map();     // hdrBid -> Value[]
  const charScannerFlushRepls = new Map();   // hdrBid -> Value[]
  const charScannerInitAccs = new Map();     // hdrBid -> Value[]
  const charScannerRegexes = new Map();      // hdrBid -> Value[]
  const charScannerBackVisited = new Set();  // hdrBid
  const MAX_EXACT_ITERS = BOUNDS.MAX_EXACT_LOOP_ITERATIONS;
  const isBoundedLoopLen = (lv) => !!(lv && (
    (lv.kind === D.V.CONCRETE && typeof lv.value === 'number' && Number.isInteger(lv.value) && lv.value >= 0 && lv.value <= MAX_EXACT_ITERS) ||
    (lv.kind === D.V.ONE_OF && Array.isArray(lv.values) && lv.values.length > 0 &&
      lv.values.every(x => typeof x === 'number' && Number.isInteger(x) && x >= 0 && x <= MAX_EXACT_ITERS)) ||
    (lv.kind === D.V.INTERVAL && lv.isInt && Number.isInteger(lv.lo) && Number.isInteger(lv.hi) &&
      lv.lo >= 0 && lv.hi >= lv.lo && lv.hi <= MAX_EXACT_ITERS)
  ));
  let activeTombstoneBlockId = null;
  const onTombstone = (idx) => {
    const bid = activeTombstoneBlockId;
    if (suspendedBlocks.size > 0) suspendedBlocks.delete(makeKey(bid, idx));
    const oList = variantOutStates.get(bid);
    if (oList && idx < oList.length) oList[idx] = null;
    const fList = variantOutFrom.get(bid);
    if (fList && idx < fList.length) fList[idx] = null;
    const sList = variantConcreteStep.get(bid);
    if (sList && idx < sList.length) sList[idx] = null;
  };
  const insertOpts = {
    wideningJoin: false,
    liveRegs: null,
    keepDeadRegs: null,
    exactForInIdxReg: null,
    noMergeRegs: null,
    typeDB: ctx.typeDB,
    ctrlRegs: null,
    ctrlProps,
    singleUseReadRegs,
    latchJoin: false,
    exactShrinkSpec: null,
    outerShrinkCand: null,
    ownLoopPhiRegs: null,
    entryHeap: entryState.heap,
    ctrlLengthRegs,
    diagOut: null,
    inLoopBlock: false,
    inExactLoop: false,
    thresholdsByReg: null,
    exactConcreteStep: null,
    bodyConcreteStep: null,
    heapReachCache: walkHeapReachCache,
    inWidenGen: null,
    variantGenList: null,
    onTombstone,
  };


  function enqueue(blockId, state, fromBlock) {
    if (fromBlock != null) {
      let tgts = takenEdgesByPred.get(fromBlock);
      if (!tgts) { tgts = new Set(); takenEdgesByPred.set(fromBlock, tgts); }
      tgts.add(blockId);
    }
    const target = cfg.blocks.get(blockId);
    let baked = state;
    if (target && fromBlock != null && target.instructions.length > 0 && target.instructions[0].op === OP.PHI) {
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
        baked = narrowValidatedArrayOnExit(fromBlock, gm, baked, { ctx, typeDB, defs, loopHadOpaqueCall, loopEntryArrCells, loopBackEdgeStates });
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
        baked = narrowCharScannerOnExit(fromBlock, scMeta, baked, currentInFromBlock !== '__backedge__', { typeDB, charScannerRegexes, charScannerBackVisited, charScannerSkipVals, charScannerInitAccs, charScannerFlushRepls });
      }
    }
    if (baked.dynIdx) {
      const prunedDyn = D.pruneDeadDynIdx(
        baked.dynIdx,
        dynLiveAfterPhis.get(blockId),
        dynParamRegs,
        dynBlockRel ? dynBlockRel.get(blockId) : null,
        baked.regs
      );
      if (prunedDyn !== baked.dynIdx) {
        baked = D.deriveState(baked, { dynIdx: prunedDyn });
      }
    }
    if (baked.denseRel) {
      const prunedDense = D.pruneDeadDenseRel(baked.denseRel, dynLiveAfterPhis.get(blockId));
      if (prunedDense !== baked.denseRel) {
        baked = D.deriveState(baked, { denseRel: prunedDense });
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
    // Bounded deterministic concrete loop stepping: when a general loop
    // (e.g. `for (;;)` LR parser / VM / state-machine loop without an explicit
    // `i < len` induction counter) executes with a single forward entry, zero
    // branch splits, and unchanged path condition, step concretely up to
    // BOUNDS.MAX_EXACT_LOOP_ITERATIONS before falling back to widening.
    let exactConcreteStep = null;
    let stepTag = currentConcreteStep;
    if (stepTag) {
      const sep = stepTag.indexOf(':');
      const tagHdr = sep >= 0 ? stepTag.slice(0, sep) : stepTag;
      const tagBody = loopBlocksOfHeader.get(tagHdr);
      const tagCls = concreteLoopStates.get(tagHdr);
      if (!tagBody || !tagBody.has(blockId) || !tagCls || tagCls.disabled) {
        stepTag = null;
      }
    }
    if (!isBackEdge && backPreds.has(blockId) && target &&
        !target._exactForInIdx && !exactArrLoops.has(blockId)) {
      const prevCls = concreteLoopStates.get(blockId);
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
        concreteLoopStates.set(blockId, {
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
        concreteLoopStates.has(blockId)) {
      const cls = concreteLoopStates.get(blockId);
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
      if (!hdrIsExactNow && concreteLoopStates.has(hdrBid)) {
        const hcls = concreteLoopStates.get(hdrBid);
        if (hcls && !hcls.disabled && baked.path === hcls.entryPath) hdrIsExactNow = true;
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
    const bodyConcreteStep = (!exactConcreteStep && !isWideningJoin && !exactLoopIdxReg && !exactShrinkSpec)
      ? stepTag
      : null;
    const inExactLoop = !!(exactForInLoopOfBlock.has(blockId) || exactArrLoopOfBlock.has(blockId) ||
      (bodyConcreteStep != null) || (exactConcreteStep != null));
    if (!isTopFn && !fn.hasDirectEval && charScannerLoops.size === 0 && stamped.regs) {
      let baseKeep = fn._blockPruneKeep && fn._blockPruneKeep.get(blockId);
      if (!baseKeep) {
        if (!fn._blockPruneKeep) fn._blockPruneKeep = new Map();
        baseKeep = new Set();
        const lSet = liveAfterPhis.get(blockId);
        if (lSet) for (const r of lSet) baseKeep.add(r);
        const dlSet = dynLiveAfterPhis.get(blockId);
        if (dlSet && dlSet !== lSet) for (const r of dlSet) baseKeep.add(r);
        if (blockKeepDead instanceof Set) for (const r of blockKeepDead) baseKeep.add(r);
        if (dynParamRegs) for (const r of dynParamRegs) baseKeep.add(r);
        if (fn._paramAliasRegs) for (const r of fn._paramAliasRegs) baseKeep.add(r);
        if (Array.isArray(fn.returns)) {
          for (let ri = 0; ri < fn.returns.length; ri++) {
            if (typeof fn.returns[ri] === 'string') baseKeep.add(fn.returns[ri]);
          }
        }
        if (noMergeRegs) for (const r of noMergeRegs) baseKeep.add(r);
        const exNM = loopNoMergeRegs.get(blockId);
        if (exNM) {
          for (const [r, lReg] of exNM) {
            baseKeep.add(r);
            if (lReg) baseKeep.add(lReg);
          }
        }
        const fiBlk = exactForInLoopOfBlock.get(blockId);
        if (fiBlk) {
          if (fiBlk.keysReg) baseKeep.add(fiBlk.keysReg);
          if (fiBlk.idxReg) baseKeep.add(fiBlk.idxReg);
          if (fiBlk.lenReg) baseKeep.add(fiBlk.lenReg);
        }
        if (target && target._exactForInIdx) {
          if (target._exactForInIdx.keysReg) baseKeep.add(target._exactForInIdx.keysReg);
          if (target._exactForInIdx.idxReg) baseKeep.add(target._exactForInIdx.idxReg);
          if (target._exactForInIdx.lenReg) baseKeep.add(target._exactForInIdx.lenReg);
        }
        const eaBlk = exactArrLoopOfBlock.get(blockId);
        if (eaBlk) {
          if (eaBlk.arrReg) baseKeep.add(eaBlk.arrReg);
          if (eaBlk.idxReg) baseKeep.add(eaBlk.idxReg);
          if (eaBlk.lenReg) baseKeep.add(eaBlk.lenReg);
        }
        const eaHdr = exactArrLoops.get(blockId);
        if (eaHdr) {
          if (eaHdr.arrReg) baseKeep.add(eaHdr.arrReg);
          if (eaHdr.idxReg) baseKeep.add(eaHdr.idxReg);
          if (eaHdr.lenReg) baseKeep.add(eaHdr.lenReg);
        }
        fn._blockPruneKeep.set(blockId, baseKeep);
      }
      let keepSet = baseKeep;
      const addDyn = (r) => {
        if (typeof r === 'string' && !keepSet.has(r)) {
          if (keepSet === baseKeep) keepSet = new Set(baseKeep);
          keepSet.add(r);
        }
      };
      if (exactLoopIdxReg) addDyn(exactLoopIdxReg);
      if (exactShrinkSpec && exactShrinkSpec.cand && exactShrinkSpec.cand.kind === 'reg') {
        addDyn(exactShrinkSpec.cand.reg);
      }
      if (outerShrinkCand && outerShrinkCand.kind === 'reg') {
        addDyn(outerShrinkCand.reg);
      }
      let shHdr = shrinkLoopOfBlock.get(blockId);
      if (shHdr == null && shrinkLoopStates.has(blockId)) shHdr = blockId;
      const shSls = shHdr != null ? shrinkLoopStates.get(shHdr) : null;
      if (shSls) {
        if (shSls.locked && shSls.locked.kind === 'reg') addDyn(shSls.locked.reg);
        else if (!shSls.locked) {
          for (let ci = 0; ci < shSls.cands.length; ci++) {
            const c = shSls.cands[ci];
            if (c && !c.dead && c.kind === 'reg') addDyn(c.reg);
          }
        }
      }
      if (stamped.dynIdx) {
        for (const dk in stamped.dynIdx) {
          const de = stamped.dynIdx[dk];
          if (!de) continue;
          if (de.regs) for (let ri = 0; ri < de.regs.length; ri++) addDyn(de.regs[ri]);
          if (de.aliasReg) addDyn(de.aliasReg);
          if (de.sameValRegs) for (let si = 0; si < de.sameValRegs.length; si++) addDyn(de.sameValRegs[si]);
        }
      }
      const isJoinOrHeader = isBackEdge || !!(target && target.preds && target.preds.length > 1);
      if (isJoinOrHeader || D.overlaySize(stamped.regs) > keepSet.size * 2 + 16) {
        const prunedRegs = D.overlayPruneKeys(stamped.regs, keepSet);
        if (prunedRegs !== stamped.regs) {
          stamped = D.deriveState(stamped, { regs: prunedRegs });
        }
      }
    }
    let wgList = variantWidenGen.get(blockId);
    if (!wgList && (currentWidenGen || isWideningJoin)) {
      wgList = [];
      variantWidenGen.set(blockId, wgList);
    }
    const isForwardInsert = !isWideningJoin && !latchJoin && !exactLoopIdxReg && !exactShrinkSpec && !exactConcreteStep;
    activeTombstoneBlockId = blockId;
    insertOpts.wideningJoin = isWideningJoin;
    insertOpts.liveRegs = liveAfterPhis.get(blockId);
    insertOpts.keepDeadRegs = blockKeepDead;
    insertOpts.exactForInIdxReg = exactLoopIdxReg;
    insertOpts.noMergeRegs = blockNoMerge;
    insertOpts.ctrlRegs = ctrlAfterPhis.get(blockId);
    insertOpts.latchJoin = latchJoin;
    insertOpts.exactShrinkSpec = exactShrinkSpec;
    insertOpts.outerShrinkCand = outerShrinkCand;
    insertOpts.ownLoopPhiRegs = ownLoopPhiRegs;
    insertOpts.diagOut = mergeDiag;
    insertOpts.inLoopBlock = inLoopBlock;
    insertOpts.inExactLoop = inExactLoop;
    insertOpts.thresholdsByReg = thresholdsByReg;
    insertOpts.exactConcreteStep = exactConcreteStep;
    insertOpts.bodyConcreteStep = bodyConcreteStep;
    insertOpts.inWidenGen = isForwardInsert ? currentWidenGen : null;
    insertOpts.variantGenList = isForwardInsert ? wgList : null;
    const { added, variantIdx, variantCapped } = insertVariant(blockVariants, blockId, stamped, insertOpts);
    activeTombstoneBlockId = null;
    if (!isForwardInsert && variantIdx >= 0) {
      if (isWideningJoin) {
        if (!wgList) { wgList = []; variantWidenGen.set(blockId, wgList); }
        const hdrSlotKey = blockId + ':' + variantIdx;
        const prevWg = variantIdx < wgList.length ? wgList[variantIdx] : undefined;
        const nextG = added
          ? ((headerWidenGen.get(hdrSlotKey) || 0) + 1)
          : (headerWidenGen.get(hdrSlotKey) || 0);
        if (added) headerWidenGen.set(hdrSlotKey, nextG);
        if (nextG > 0) {
          const encHdrs = enclosingLoopHeaders.get(blockId);
          const nextWg = Object.create(null);
          if (encHdrs && encHdrs.length > 1) {
            const baseEnc = prevWg === undefined ? currentWidenGen : mergeWidenGen(prevWg, currentWidenGen);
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
        wgList[variantIdx] = prevWg === undefined ? currentWidenGen : mergeWidenGen(prevWg, currentWidenGen);
      }
    }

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

    if (added) {
      if (suspendedBlocks.size > 0) suspendedBlocks.delete(makeKey(blockId, variantIdx));
      if (stepTag) {
        let sList = variantConcreteStep.get(blockId);
        if (!sList) { sList = []; variantConcreteStep.set(blockId, sList); }
        sList[variantIdx] = stepTag;
      } else {
        const sList = variantConcreteStep.get(blockId);
        if (sList && variantIdx < sList.length) sList[variantIdx] = null;
      }
      enqueueVariant(blockId, variantIdx, isBackEdge, fromBlock);
    }
  }

  // Uncaught definite throws that stopped a block mid-execution
  // outside any enclosing `try/catch` or `try/finally`.
  const uncaughtThrowStates = [];
  // Every state in which the function ends by an uncaught throw: the
  // ones above plus (filled in at exit collection) those that reached
  // a THROW terminator. Exposed as `thrownStates` so the driver can
  // keep what a job did before it threw.
  const thrownStates = [];

  // Entry block is enqueued on the first `step()` right after `GEN.beginJob`
  // so callback jobs run `GEN.enterJob` under the newly-started job context
  // and preserve `entryState.path` (interprocedural caller path condition).

  function finalize(budgetHit) {
    if (finalResult && !budgetHit) return finalResult;
    // Compact variant lists and record reached blocks in O(|blocks|).
    if (!ctx.walk.reachedBlocks) ctx.walk.reachedBlocks = new Set();
    const outBlockVariants = new Map();
    for (const [blockId, list] of blockVariants) {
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
      module, fn, cfg, entryState, variantOutStates, variantOutFrom, uncaughtThrowStates, thrownStates, ctx, typeDB, defs
    );
    let rawRes = {
      exitState,
      exitVariants,
      exitVariantReturns,
      blockVariants: outBlockVariants,
      takenEdges: buildTakenEdgesSet(),
      returnValue,
      thrownValue,
      thrownHeap,
      thrownPath,
      thrownStates,
      alwaysThrows,
      mayThrow,
      partial: !!budgetHit,
      sliced: false,
      done: !budgetHit,
    };
    if (isCallbackJob) {
      rawRes = GEN.leaveJobResult(ctx, entryState, rawRes);
    }
    rawRes._actId = actId;
    if (!budgetHit) {
      done = true;
      finalResult = rawRes;
    }
    return rawRes;
  }

  function step(sliceOpts) {
    if (done && finalResult) return finalResult;
    const walkDepth = ctx.walk.walkDepth || 0;
    if (walkDepth && (walkDepth & (SYNC_CALL_DEPTH_STRIDE - 1)) === 0) {
      return Promise.resolve().then(() => stepInner(sliceOpts));
    }
    return stepInner(sliceOpts);
  }

  function stepInner(sliceOpts) {
    if (done && finalResult) return finalResult;
    const _savedFnId = ctx.step.currentFnId;
    const _savedIdxDedup = ctx.step.idxProtoDedup;
    const _savedInstrSliced = ctx.step.instrSliced;
    const _savedActiveSlice = ctx.walk.activeSlice;
    ctx.step.currentFnId = fn.id;
    ctx.step.idxProtoDedup = null;
    ctx.step.instrSliced = false;
    const depth = ctx.walk.walkDepth || 0;
    ctx.walk.walkDepth = depth + 1;
    if (!ctx.walk.fnStack) ctx.walk.fnStack = [];
    if (!ctx.walk.fnActStack) ctx.walk.fnActStack = [];
    ctx.walk.fnStack.push(fn);
    ctx.walk.fnActStack.push(actId);
    const prof = (ctx && ctx.profiler) || null;
    const budget = (ctx && ctx.budget) || null;
    if (prof) profilerEnterFn(prof, fn, depth + 1, initialState);
    const savedJobKey = ctx.gens.jobKey;
    const savedInvalidated = ctx.gens.jobInvalidated;
    if (depth === 0) {
      if (!sessJobStarted) {
        GEN.beginJob(ctx, jobKey);
        sessJobInvalidated = ctx.gens.jobInvalidated;
        sessJobStarted = true;
      } else if (ctx.gens.jobKey !== jobKey || ctx.gens.jobInvalidated !== sessJobInvalidated) {
        for (const sfn of ctx.gens.jobSensitiveFns) {
          if (sfn._summaryCache && sfn._summaryCache.size > 0) sfn._summaryCache.clear();
        }
        ctx.gens.jobKey = jobKey;
        ctx.gens.jobInvalidated = sessJobInvalidated;
      }
    }
    if (!sessEnqueued) {
      entryState = isCallbackJob ? GEN.enterJob(ctx, initialState) : initialState;
      const entryLive = liveAfterPhis.get(cfg.entry);
      if (entryLive && entryLive.has('__this__')) {
        let initThis = (ctx && ctx.frame && ctx.frame.thisValue) ? ctx.frame.thisValue : null;
        if (!initThis) {
          const types = ctx && ctx.typeDB && ctx.typeDB.types;
          const globalType = (types && types.NodeGlobal && !types.Window) ? 'NodeGlobal' : 'Window';
          initThis = D.withDomCell(D.opaque([], globalType, (fn && fn.location) || null), 'dom:global:window');
        }
        entryState = D.setReg(entryState, '__this__', initThis);
      }
      latestState = entryState;
      enqueue(cfg.entry, entryState, null);
      sessEnqueued = true;
    }
    const ownSlice = sliceOpts
      ? {
          remaining: sliceOpts.maxSteps != null ? sliceOpts.maxSteps : null,
          hit: false,
          deadlineMs: sliceOpts.deadlineMs != null ? sliceOpts.deadlineMs : null,
          totalStepLimit: sliceOpts.totalStepLimit != null ? sliceOpts.totalStepLimit : null,
          onlyWhenCallbacks: !!sliceOpts.onlyWhenCallbacks,
          parent: _savedActiveSlice,
        }
      : _savedActiveSlice;
    ctx.walk.activeSlice = ownSlice;
    let budgetHit = false;
    let sliceHit = false;
    let walkRes = null;

    const cleanupStep = () => {
      if (prof) profilerLeaveFn(prof, walkRes && walkRes.exitVariants ? walkRes.exitVariants.length : 0);
      ctx.walk.fnStack.pop();
      ctx.walk.fnActStack.pop();
      if (depth === 0) {
        ctx.gens.jobKey = savedJobKey;
        ctx.gens.jobInvalidated = savedInvalidated;
      }
      ctx.walk.walkDepth = depth;
      ctx.step.currentFnId = _savedFnId;
      ctx.step.idxProtoDedup = _savedIdxDedup;
      ctx.step.instrSliced = _savedInstrSliced;
      ctx.walk.activeSlice = _savedActiveSlice;
    };

    const runTerminators = (tBlockId, tInState, tTerm, tLiveOut, tBlockCtrlLabels, startLi) => {
      for (let li = startLi; li < tLiveOut.length; li++) {
        const outState = tLiveOut[li];
        if (ctx.taintEnabled !== false) {
          recordTerminatorTaintSite(ctx, module, fn.id, tBlockId, outState, tTerm, tBlockCtrlLabels);
        }
        switch (tTerm.op) {
          case OP.JUMP: {
            enqueue(tTerm.target, outState, tBlockId);
            break;
          }
          case OP.BRANCH: {
            const brRes = handleBranchTerminator(
              module, fn, cfg, tBlockId, tInState, outState, tTerm, defs, ctx, enqueue,
              () => disableConcreteLoopsForBlock(tBlockId),
              (condLabels) => markTaintedCtrlSplit(tBlockId, condLabels)
            );
            if (brRes && typeof brRes.then === 'function') {
              return {
                done: false,
                kind: 'branch',
                promise: brRes,
                blockId: tBlockId,
                inState: tInState,
                term: tTerm,
                liveOut: tLiveOut,
                blockCtrlLabels: tBlockCtrlLabels,
                nextLi: li + 1,
                widenGen: currentWidenGen,
              };
            }
            break;
          }
          case OP.RETURN: {
            break;
          }
          case OP.THROW: {
            break;
          }
          case OP.SWITCH: {
            const branchCount = (tTerm.cases ? tTerm.cases.length : 0) + (tTerm.default ? 1 : 0);
            if (branchCount >= 2) {
              disableConcreteLoopsForBlock(tBlockId);
              if (ctx.taintEnabled !== false && tTerm.discriminant != null) {
                const discVal = D.getReg(outState, tTerm.discriminant);
                if (hasLabels(discVal)) markTaintedCtrlSplit(tBlockId, discVal.labels);
              }
            }
            for (const c of tTerm.cases) enqueue(c.target, outState, tBlockId);
            if (tTerm.default) enqueue(tTerm.default, outState, tBlockId);
            break;
          }
          case OP.UNREACHABLE: break;
          default:
            throw new Error('worklist: unknown terminator ' + tTerm.op);
        }
      }
      return null;
    };

    const driveSync = (resumePause) => {
      // No built-in iteration cap (see D14). The value lattice has finite height
      // and the per-block variant set is bounded structurally; only an opt-in
      // caller `options.budget` (or fair-scheduling soft slice) pauses the worklist.
      while (true) {
        if (resumePause && resumePause.kind === 'branch') {
          const rp = resumePause;
          resumePause = null;
          currentWidenGen = rp.widenGen || null;
          const brPause = runTerminators(rp.blockId, rp.inState, rp.term, rp.liveOut, rp.blockCtrlLabels, rp.nextLi);
          if (brPause) return brPause;
          continue;
        }
        let blockId, variantIdx, curWave, curItemKey, curSeq, curWaitLoopHdr, blkHdrs, block, inState;
        let prevPath, prevBlockId, prevFromBlock, prevInLoopBlock, prevStateIds, prevForInKey;
        let bKey, maxIntraBlockSplits, resumed, activeStates, resumeIi, resumeAi, resumeNextActive, resumeNestedCall;
        let prevCallSplitStates, prevCtrlTaint, blockCtrlLabels;
        let resumingInstr = null;
        if (resumePause && resumePause.kind === 'instr') {
          resumingInstr = resumePause;
          resumePause = null;
          const bc = resumingInstr.bCtx;
          blockId = bc.blockId;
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
          resumeIi = resumingInstr.ii;
          resumeAi = resumingInstr.ai;
          resumeNextActive = resumingInstr.nextActive;
          resumeNestedCall = null;
          prevCallSplitStates = bc.prevCallSplitStates;
          prevCtrlTaint = bc.prevCtrlTaint;
          blockCtrlLabels = bc.blockCtrlLabels;
          currentWidenGen = bc.widenGen || null;
        } else {
        if (pending.length === 0) break;
        if (ctx && ctx.signal) {
          checkAborted(ctx.signal);
          if (abortYieldDue(ctx)) {
            return { done: false, kind: 'abort', promise: yieldForAbort(ctx) };
          }
        }
        if (ownSlice && isSliceHit(ownSlice)) {
          sliceHit = true;
          break;
        }
        const item = dequeueVariant();
        ({ blockId, variantIdx, wave: curWave, key: curItemKey, seq: curSeq, waitLoopHdr: curWaitLoopHdr } = item);
        // Tier 1 wait-on-exited-loop guard: if this block exited a loop that
        // yielded to a higher wave and still has pending work inside it, defer
        // this post-loop exit behind the loop's new wave so loop-exit invariants
        // never run prematurely ahead of their enclosing loop.
        if (curWaitLoopHdr != null && (loopPendingCount.get(curWaitLoopHdr) || 0) > 0) {
          const lq = loopQuantum.get(curWaitLoopHdr);
          const hw = lq ? lq.wave : 0;
          if (curWave < hw) {
            repushItem(blockId, variantIdx, hw, curItemKey, curWaitLoopHdr);
            continue;
          }
        }
        if (budget && checkBudget(budget, fn, blockId, true)) {
          budgetHit = true;
          break;
        }
        ctx.walk.stepSeq = (ctx.walk.stepSeq || 0) + 1;
        if (ownSlice) tickSlice(ownSlice, ctx);
        if (prof) profilerRecordStep(prof, fn, blockId);
        blkHdrs = enclosingLoopHeaders.get(blockId);
        if (blkHdrs) {
          for (let hi = 0; hi < blkHdrs.length; hi++) {
            const h = blkHdrs[hi];
            let q = loopQuantum.get(h);
            if (!q) { q = { wave: 0, passes: 0, steps: 0 }; loopQuantum.set(h, q); }
            q.steps++;
          }
        }

        block = cfg.blocks.get(blockId);
        if (!block) continue;
        const variants = blockVariants.get(blockId);
        if (!variants || variantIdx >= variants.length) continue;
        inState = variants[variantIdx];
        if (!inState) continue;
        const wgList = variantWidenGen.get(blockId);
        currentWidenGen = (wgList && variantIdx < wgList.length) ? (wgList[variantIdx] || null) : null;
        if (currentWidenGen && blkHdrs && blkHdrs.length > 0) {
          const innerHdr = blkHdrs[blkHdrs.length - 1];
          if (innerHdr !== blockId) {
            let staleInLoop = false;
            for (const hk in currentWidenGen) {
              const colon = hk.indexOf(':');
              const hBid = colon >= 0 ? hk.slice(0, colon) : hk;
              if (hBid === innerHdr && currentWidenGen[hk] < (headerWidenGen.get(hk) || 0)) {
                staleInLoop = true;
                break;
              }
            }
            if (staleInLoop) {
              suspendedBlocks.delete(makeKey(blockId, variantIdx));
              continue;
            }
          }
        }
        latestState = inState;
        currentInFromBlock = inState._fromBlock || null;
        const stepList = variantConcreteStep.get(blockId);
        currentConcreteStep = (stepList && variantIdx < stepList.length) ? (stepList[variantIdx] || null) : null;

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
        prevPath = ctx.frame.path;
        prevBlockId = ctx.frame.blockId;
        prevFromBlock = ctx.frame.fromBlock;
        prevInLoopBlock = ctx.step.inLoopBlock;
        prevStateIds = ctx.step.stateAssumptionIds;
        prevForInKey = ctx.frame.activeForInKey;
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
                let dup = false;
                for (let pj = 0; pj < iv.value; pj++) {
                  const pel = ac.fields[String(pj)];
                  if (pel && pel.kind === D.V.CONCRETE && pel.value === el.value) { dup = true; break; }
                }
                activeForInKey = dup ? (el.value + ':' + iv.value) : el.value;
              } else if (el && el.kind !== D.V.OPAQUE && el.kind !== D.V.TOP &&
                  !D.cellMeta(ac, 'any') && !D.cellMeta(ac, 'widened') &&
                  iv.value < BOUNDS.MAX_EXACT_LOOP_ITERATIONS) {
                activeForInKey = 'ai:' + iv.value;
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
        if (activeForInKey === null && currentConcreteStep) {
          activeForInKey = 'cs:' + currentConcreteStep;
        }
        ctx.frame.path = currentPath;
        ctx.frame.blockId = blockId;
        ctx.frame.fromBlock = currentInFromBlock;
        ctx.step.inLoopBlock = allLoopBlocks.has(blockId);
        ctx.step.stateAssumptionIds = state.assumptionIds || [];
        ctx.frame.activeForInKey = activeForInKey;

        bKey = makeKey(blockId, variantIdx);
        const curBlkList = blockVariants.get(blockId);
        let curBlkLive = 0;
        if (curBlkList) {
          for (let vi = 0; vi < curBlkList.length; vi++) if (curBlkList[vi]) curBlkLive++;
        }
        maxIntraBlockSplits = Math.max(1, Math.floor(BOUNDS.MAX_BLOCK_VARIANTS / Math.max(1, curBlkLive)));
        resumed = suspendedBlocks.size > 0 ? (suspendedBlocks.get(bKey) || null) : null;
        if (resumed) suspendedBlocks.delete(bKey);
        activeStates = resumed ? resumed.activeStates : [{ state, instrThrew: false, threwRoutedToCheck: false }];
        resumeIi = resumed ? resumed.ii : 0;
        resumeAi = resumed ? resumed.ai : 0;
        resumeNextActive = resumed ? resumed.nextActive : null;
        resumeNestedCall = resumed ? (resumed.nestedResume || null) : null;
        prevCallSplitStates = ctx.step.callSplitStates;
        prevCtrlTaint = ctx.step.activeCtrlTaintLabels;
        blockCtrlLabels = getBlockCtrlLabels(blockId);
        ctx.step.callSplitStates = null;
        ctx.step.activeCtrlTaintLabels = blockCtrlLabels;
        }
        const restoreBlockFrame = () => {
          ctx.frame.path = prevPath;
          ctx.frame.blockId = prevBlockId;
          ctx.frame.fromBlock = prevFromBlock;
          ctx.step.inLoopBlock = prevInLoopBlock;
          ctx.step.stateAssumptionIds = prevStateIds;
          ctx.frame.activeForInKey = prevForInKey;
          ctx.step.instrThrew = false;
          ctx.step.callSplitStates = prevCallSplitStates;
          ctx.step.activeCtrlTaintLabels = prevCtrlTaint;
        };
        let blockSuspended = false;
        let bHandedOff = false;
        try {
          if (!resumed) activeStates[0].state = D.unfreezeState(activeStates[0].state);
          const instrs = block.instructions;
          const lastInstr = instrs.length > 0 ? instrs[instrs.length - 1] : null;
          const hasTrailingThrowCheck = !!(lastInstr && lastInstr.op === OP.OPAQUE &&
            (lastInstr.isTryThrowCheck || lastInstr.isFinallyThrowCheck) &&
            block.terminator && block.terminator.op === OP.BRANCH);
          for (let ii = resumeIi; ii < instrs.length; ii++) {
            const instr = instrs[ii];
            if (instr.op === OP.PHI) continue;
            let nextActive = (ii === resumeIi && resumeNextActive) ? resumeNextActive : null;
            const startAi = (ii === resumeIi) ? resumeAi : 0;
            for (let ai = startAi; ai < activeStates.length; ai++) {
              const entry = activeStates[ai];
              if (!resumingInstr && entry.instrThrew) {
                if (nextActive) nextActive.push(entry);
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
              curState = entry.state._frozen ? D.unfreezeState(entry.state) : entry.state;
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
            if (ctx.gens.hasRefinements) {
              const callMutKind = classifyCallMutation(curState, instr, calleeVal);
              if (callMutKind !== 1) {
                if (callMutKind === 0 && instr.args) {
                  for (let argi = 0; argi < instr.args.length; argi++) {
                    const av = D.getReg(curState, instr.args[argi]);
                    if (av && av.refinedProps) { dropRefinements = true; break; }
                  }
                }
                const tv = instr.thisArg != null ? D.getReg(curState, instr.thisArg) : null;
                if (tv && tv.refinedProps) dropRefinements = true;
              }
            }
          } else if (instr.op === OP.SET_PROP || instr.op === OP.SET_INDEX ||
                     instr.op === OP.DELETE_PROP || instr.op === OP.DELETE_INDEX) {
            if (instr.op === OP.SET_PROP) noteMethodTamper(ctx, curState, defs, instr);
            const recvVal = D.getReg(curState, instr.object);
            GEN.markOpaqueMutated(ctx, recvVal);
            if (recvVal && recvVal.refinedProps) dropRefinements = true;
          }
          outerSliceNow = ctx.walk.activeSlice;
          const hasOuterSlice = !!outerSliceNow;
          const mayHaveSliceBudget = hasOuterSlice || (ctx.walk.inRecPass1 === 0 && budget !== null);
          // ECMA-262: opaque (JSON-decoded) objects have no heap cell, so a
          // `dynIdx` entry covering them is only valid until an instruction
          // may have written to one — any call / construction / resumption,
          // any analysed-code invocation (accessors, ToPrimitive, traps), or a
          // [[Set]] / [[Delete]] on a receiver that is not an ordinary heap
          // object (opaque, TOP, Proxy). Strictly pure zero-trap, zero-coercion
          // predicates without spread arguments (e.g. `Array.isArray`,
          // `ArrayBuffer.isView`, `Object.is`, `Number.isNaN/isFinite/isInteger/isSafeInteger`)
          // cannot observe or mutate any object property per ECMA-262.
          op = instr.op;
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
                hasPendingSibling(curWave, topoLevel.get(blockId) || 0, null, blockId)) {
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
            let childRemaining = null;
            let childDeadlineMs = null;
            let childInitLimit = null;
            if (outerSliceNow && outerSliceNow.remaining != null) {
              const initSteps = Math.max(INITIAL_CALL_SLICE_STEPS, Math.floor(outerSliceNow.remaining * 0.25));
              const baseSteps = blockSliceSteps.get(bKey) || initSteps;
              childRemaining = Math.min(baseSteps, Math.max(32, outerSliceNow.remaining >> 1));
              childInitLimit = childRemaining;
            } else if (budget && budget.stepLimit != null) {
              const remSteps = Math.max(1, budget.stepLimit - (budget.steps || 0));
              const initSteps = Math.max(INITIAL_CALL_SLICE_STEPS, Math.floor(remSteps * 0.2));
              const baseSteps = blockSliceSteps.get(bKey) || initSteps;
              childRemaining = Math.min(baseSteps, Math.max(32, Math.floor(remSteps * 0.35)));
              childInitLimit = childRemaining;
            } else if (budget && budget.deadlineMs != null) {
              const now = Date.now();
              const remMs = Math.max(1, budget.deadlineMs - now);
              const initMs = Math.max(INITIAL_CALL_SLICE_MS, Math.floor(remMs * 0.25));
              const baseMs = blockSliceMs.get(bKey) || initMs;
              const sliceMs = Math.min(baseMs, Math.max(INITIAL_CALL_SLICE_MS, Math.floor(remMs * 0.35)));
              childDeadlineMs = now + sliceMs;
              childInitLimit = sliceMs;
            }
            if (childRemaining != null || childDeadlineMs != null) {
              childSlice = {
                remaining: childRemaining,
                hit: false,
                deadlineMs: childDeadlineMs,
                initLimit: childInitLimit,
                totalStepLimit: null,
                onlyWhenCallbacks: false,
                isChildSlice: true,
                parent: outerSliceNow,
              };
              ctx.walk.activeSlice = childSlice;
            }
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
              const pauseObj = {
                done: false,
                kind: 'instr',
                promise: stepRes,
                resolved: null,
                emittedResume: null,
                finishApplyFinally: () => {
                  pauseObj.emittedResume = ctx.walk.resumeCallOut;
                  ctx.walk.resumeCallIn = savedResumeIn;
                  ctx.walk.resumeCallOut = savedResumeOut;
                  if (childSlice) ctx.walk.activeSlice = outerSliceNow;
                },
                restoreBlockFrame,
                bCtx: {
                  blockId, variantIdx, curWave, curItemKey, curSeq, curWaitLoopHdr, blkHdrs, block, inState,
                  prevPath, prevBlockId, prevFromBlock, prevInLoopBlock, prevStateIds, prevForInKey,
                  bKey, maxIntraBlockSplits, activeStates, prevCallSplitStates, prevCtrlTaint, blockCtrlLabels,
                  widenGen: currentWidenGen,
                },
                ii, ai, nextActive,
                wasDefiniteThrow, mutSeqBefore, mutCountBefore, dropRefinements,
                outerSliceNow, op, opaqueWriteRisk, userInvokeBefore,
                probeHits, probePreInputs, savedPreInstrState, childSlice, prevHeap,
              };
              return pauseObj;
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
            ctx.step.instrSliced = false;
            ctx.step.instrThrew = false;
            ctx.step.callSplitStates = null;
            ctx.step.preservedOpaqueDynKey = null;
            entry.state = savedPreInstrState || D.freezeState(entry.state);
            for (let fi = 0; fi < activeStates.length; fi++) {
              if (activeStates[fi] && activeStates[fi].state) {
                activeStates[fi].state = D.freezeState(activeStates[fi].state);
              }
            }
            if (nextActive) {
              for (let fi = 0; fi < nextActive.length; fi++) {
                if (nextActive[fi] && nextActive[fi].state) {
                  nextActive[fi].state = D.freezeState(nextActive[fi].state);
                }
              }
            }
            const outerHit = isSliceHit(outerSliceNow);
            const bumpedWave = !!(childSlice && childSlice.hit && !outerHit);
            if (bumpedWave) {
              if (childSlice.remaining != null) {
                const prevLim = blockSliceSteps.get(bKey) || childSlice.initLimit || INITIAL_CALL_SLICE_STEPS;
                blockSliceSteps.set(bKey, Math.min(1 << 24, prevLim * 4));
              }
              if (childSlice.deadlineMs != null) {
                const prevMs = blockSliceMs.get(bKey) || childSlice.initLimit || INITIAL_CALL_SLICE_MS;
                blockSliceMs.set(bKey, Math.min(1 << 24, prevMs * 4));
              }
            }
            const nextWave = bumpedWave ? (curWave + 1) : curWave;
            if (bumpedWave && blkHdrs) {
              for (let hi = 0; hi < blkHdrs.length; hi++) {
                const h = blkHdrs[hi];
                let q = loopQuantum.get(h);
                if (!q) { q = { wave: 0, passes: 0, steps: 0 }; loopQuantum.set(h, q); }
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
            suspendedBlocks.set(bKey, {
              ii, ai, activeStates, nextActive,
              nestedResume: canAttachResume ? emittedResume : null,
            });
            repushItem(blockId, variantIdx, nextWave, curItemKey, curWaitLoopHdr, bumpedWave ? null : curSeq);
            blockSuspended = true;
            break;
          }
          const preservedOpaqueDynKey = ((ctx.epochs.userInvoke || 0) === userInvokeBefore)
            ? ctx.step.preservedOpaqueDynKey
            : null;
          ctx.step.preservedOpaqueDynKey = null;
          const splits = ctx.step.callSplitStates;
          ctx.step.callSplitStates = null;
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
            const checkOriginState = (st) => {
              if (!st) return;
              const resVal = D.getReg(st, instr.dest);
              if (!valueHasUntaggedOpaque(resVal)) return;
              const inEntries = collectInstrInputEntries(st, instr);
              for (let ei = 0; ei < inEntries.length; ei++) {
                if (valueHasUntaggedOpaque(inEntries[ei].value)) return;
              }
              const oLoc = (module.sourceMap && instr._id != null && module.sourceMap.get(instr._id)) ||
                { file: module.name, line: 0, col: 0, pos: 0 };
              const summaries = summarizeInstrExtras(instr);
              for (let ei = 0; ei < inEntries.length; ei++) {
                summaries.push(inEntries[ei].label + '=' + summarizeProfileValue(inEntries[ei].value, 8));
              }
              profilerRecordOpaqueOrigin(ctx.profiler, oLoc, fn, blockId, instr.op, resVal, summaries);
            };
            if (splits && splits.length >= 2) {
              for (let si = 0; si < splits.length; si++) checkOriginState(splits[si]);
            } else {
              checkOriginState(curState);
            }
          }
          if (probeHits && probePreInputs) {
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
            recordProbeObservation(ctx.probes, probeHits, ctx, probePreInputs.loc, fn, blockId, {
              kind: 'instr',
              op: instr.op,
              inputs: Object.freeze(projInputs),
              inputSummaries: Object.freeze(inputSummaries),
              result: resVal ? ValueView.projectValue(resVal) : null,
              resultSummary: resVal ? summarizeProfileValue(resVal, 12) : null,
            });
          }
          if (!dropRefinements && ctx.gens.refinedObj &&
              ((curState && heapDiffersFromSnapshot(curState.heap, prevHeap)) ||
               (splits && splits.some(s => s && heapDiffersFromSnapshot(s.heap, prevHeap))))) {
            dropRefinements = true;
          }
          if (dropRefinements && (ctx.epochs.mutCount || 0) === mutCountBefore) ctx.epochs.mutCount = mutCountBefore + 1;
          const postMutated = (ctx.epochs.mutSeq || 0) !== mutSeqBefore || (ctx.epochs.mutCount || 0) !== mutCountBefore;
          const finalizeStep = (st) => {
            if (universalGuardLoopOfBlock.has(blockId) && st && heapDiffersFromSnapshot(st.heap, prevHeap)) {
              const hdrs = universalGuardLoopOfBlock.get(blockId);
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
                  sp = applyInstruction(ctx, sp, lastInstr);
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
              curState = applyInstruction(ctx, curState, lastInstr);
              entry.threwRoutedToCheck = true;
            }
            entry.state = curState;
            if (nextActive) nextActive.push(entry);
          } else {
            entry.state = finalizeStep(curState);
            if (nextActive) nextActive.push(entry);
          }
        }
        if (blockSuspended) break;
        if (nextActive) activeStates = nextActive;
      }
      if (!blockSuspended) {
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
            activeStates[ai].state = flushPerIterationSlots(activeStates[ai].state, fn.id, perIterPairs, typeDB, ctx);
          }
          activeStates[ai].state = D.freezeState(activeStates[ai].state);
        }
      }
    } finally {
      if (!bHandedOff) restoreBlockFrame();
    }

    if (blockSuspended) continue;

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
    latestState = liveOut[liveOut.length - 1];
    if (isTopFn) ctx.walk.liveTopState = latestState;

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

    if (liveOut.length >= 2) disableConcreteLoopsForBlock(blockId);
    const brPause = runTerminators(blockId, inState, term, liveOut, blockCtrlLabels, 0);
    if (brPause) return brPause;
      }

      if (sliceHit && !budgetHit && pending.length > 0) {
        walkRes = {
          exitState: entryState,
          exitVariants: [],
          thrownStates: [],
          blockVariants,
          takenEdges: buildTakenEdgesSet(),
          returnValue: D.bottom(),
          partial: false,
          sliced: true,
          done: false,
          liveState: latestState,
          _actId: actId,
        };
        return { done: true, result: walkRes };
      }
      walkRes = finalize(budgetHit);
      return { done: true, result: walkRes };
    };

    const driveAsync = async (pause) => {
      try {
        while (!pause.done) {
          if (pause.kind === 'abort') {
            await pause.promise;
            pause = driveSync(null);
          } else if (pause.kind === 'instr') {
            let resolved;
            let settledOk = false;
            try {
              resolved = await pause.promise;
              settledOk = true;
            } finally {
              pause.finishApplyFinally();
              if (!settledOk) pause.restoreBlockFrame();
            }
            pause.resolved = resolved;
            pause = driveSync(pause);
          } else if (pause.kind === 'branch') {
            await pause.promise;
            pause = driveSync(pause);
          }
        }
        return pause.result;
      } finally {
        cleanupStep();
      }
    };

    let handedOffAsync = false;
    try {
      const syncOut = driveSync(null);
      if (syncOut.done) return syncOut.result;
      handedOffAsync = true;
      return driveAsync(syncOut);
    } finally {
      if (!handedOffAsync) cleanupStep();
    }
  }

  return {
    step,
    finalize,
    isDone: () => done,
    getLatestState: () => latestState,
  };
}

async function stepWorklistSession(session, sliceOpts) {
  return await session.step(sliceOpts);
}

module.exports = {
  analyseFunction,
  createWorklistSession,
  stepWorklistSession,
};

// bounds.js — every numeric bound of the guard / sanitizer / solver
// layer, named and documented in ONE place.
//
// DESIGN-DECISIONS §D14 forbids hidden thresholds: an analysis result
// must never silently depend on a tuned constant. The bounds below are
// the ones that are genuinely required — to keep a backtracking regex
// matcher, a concrete string fold, an SMT disjunction or a witness
// search from consuming unbounded host time or memory. Each one obeys
// the same contract:
//
//   * hitting it falls back to the CONSERVATIVE result (the value /
//     branch is treated as unknown, taint and flows are kept);
//   * hitting it during analysis is VISIBLE: the engine raises an
//     assumption whose `details` name the constant (bounds that only
//     affect PoC witness synthesis surface as an `unknown` solver
//     status instead — no flow is ever dropped because of them);
//   * the value lives here and nowhere else
//     (test/guard-sanitizer-soundness.test.js checks that the files of
//     this layer contain no other numeric caps).

'use strict';

module.exports = Object.freeze({
  // Upper bound on the estimated number of backtracking steps for which
  // a program-supplied regex is run with the host RegExp engine on a
  // concrete string (src/regex.js `executionProfile` /
  // `estimatedSteps`). The structural ReDoS check comes first; this
  // budget only limits patterns already proven polynomial.
  NATIVE_REGEX_STEP_BUDGET: 5e7,

  // Upper bound on bytecode steps executed by the engine's own iterative
  // ECMA-262 §22.2.2 regex VM (`src/regex.js#createBoundedMatcher`) when a
  // program regex is not cleared for the host RegExp engine. Calibrated for
  // an interpreted JS VM so benign concrete inputs complete in microseconds
  // while catastrophic inputs abort in milliseconds and fall back to unknown.
  REGEX_VM_STEP_BUDGET: 5e4,

  // Maximum number of strings a finite regex language is expanded into
  // when it becomes an SMT disjunction (`re.test` path predicate), an
  // exact capture-group value set, or an excluded-character list.
  REGEX_FINITE_LANGUAGE_LIMIT: 64,

  // Maximum length of a string the engine materialises when folding
  // `repeat` / `padStart` / `padEnd` on concrete operands.
  CONCRETE_STRING_FOLD_LIMIT: 4096,

  // Number of leading pieces of `tainted.split(sep)` that get their own
  // SMT symbol (so a PoC can address `parts[0]` … `parts[N-1]`). Later
  // pieces are still tainted array elements, just without a symbol.
  SPLIT_SYMBOLIC_PIECES: 6,

  // Maximum nesting of symbolic decoders (`atob(decodeURIComponent(…))`)
  // and of virtual decoder roots (split / regex / JSON pieces of pieces)
  // the WITNESS solver peels when synthesising a PoC input. Deeper
  // formulas are solved as-is and may come back `unknown`.
  WITNESS_DECODER_NESTING_LIMIT: 4,

  // Maximum Cartesian product size (`left.values.length * right.values.length`)
  // expanded when folding a binary operator over two `ONE_OF` value sets.
  // Exceeding this falls back conservatively (preserving labels, types,
  // and coarse bounds) and raises an `unsolvable-math` assumption.
  ONEOF_PRODUCT_LIMIT: 1024,

  // Maximum number of reachable mutable heap cells traversed when propagating
  // an `opaque-call` assumption into objects passed to an unresolved callee.
  // Exceeding this raises an explicit `heap-escape` assumption naming the bound.
  OPAQUE_ARG_MUTATION_CELL_LIMIT: 64,

  // Default wall-clock safety-net timeout (ms) applied when `options.budget`
  // is omitted (`undefined`). Pass `budget: null` or `budget: false` to run
  // without a budget, or `{ timeoutMs, worklistSteps }` to override. Exceeding
  // the budget degrades cleanly to `trace.partial = true` with a soundness
  // `budget-exceeded` assumption.
  DEFAULT_ANALYSIS_TIMEOUT_MS: 30000,

  // Maximum number of simultaneous non-exact path-partitioned variants kept
  // per CFG block bucket in `worklist/variants.js#insertVariant` before coalescing
  // into the closest neighbor (`D.joinStates` on acyclic merge blocks to
  // preserve tight bounds/OneOf sets; `D.widenStates` inside cycles).
  // Prevents 2^N blowup on independent sequential branches and raises a
  // `loop-widening` assumption naming the bound.
  MAX_BLOCK_VARIANTS: 16,

  // Finite-height lattice bound for the `jsonDepth` product-domain facet
  // (`src/domain/product.js`). Depths strictly above this widen conservatively
  // to `Infinity`.
  JSON_DEPTH_MAX: 5,

  // Maximum number of reachable heap cells traversed by prototype-pollution
  // `_via` provenance propagation in `src/transfer/builtins.js`. Exceeding
  // this raises an explicit `heap-escape` assumption naming the bound.
  VIA_HEAP_TRAVERSAL_LIMIT: 32,

  // Maximum unwrapping steps performed by `extractPromiseOutcomes` when
  // resolving nested promises / thenables in `src/transfer/builtins/core.js`.
  // Exceeding this folds all remaining queued values conservatively (keeping
  // every label) and raises an `unimplemented` assumption naming the bound.
  PROMISE_UNWRAP_STEP_LIMIT: 32,

  // Maximum concrete iteration count unrolled exactly by `for-in`, bounded
  // array/string `for`, and shrinking-string loops in `src/worklist.js`.
  // Loops above this bound (e.g. iterating over a 300-property namespace
  // object or a long concrete string) widen conservatively on the back edge
  // and raise a `loop-widening` assumption naming the bound.
  MAX_EXACT_LOOP_ITERATIONS: 64,

  // Maximum heap nodes visited by `serializeConcreteHeapJson` when folding
  // `JSON.stringify` on acyclic concrete objects/arrays (`transfer/builtins/core.js`).
  // Exceeding this falls back to symbolic `String` (keeping all labels) and
  // raises an `unsolvable-math` assumption naming the bound.
  CONCRETE_JSON_NODE_LIMIT: 256,

  // Maximum object/array nesting depth folded by `serializeConcreteHeapJson`
  // (`transfer/builtins/core.js`). Exceeding this falls back to symbolic
  // `String` (keeping all labels) and raises an `unsolvable-math` assumption.
  CONCRETE_JSON_DEPTH_LIMIT: 16,

  // Maximum outer fixpoint passes for recursive function summaries in
  // `transfer/interproc/{callee-walk,recursion-cutoff}.js` before falling
  // back to the conservative top summary (raising `unimplemented`).
  RECURSION_FIXPOINT_MAX_PASSES: 6,

  // Finite-height lattice bound for tracked mutation-epoch sets in
  // `domain/state.js`. Sets exceeding this bound widen conservatively to
  // `EPOCH_TOP` (may-have-changed).
  MAX_EPOCH_SET: 16,

  // Uniform helper for raising a visible assumption whenever any named bound
  // in `bounds.js` is hit. Always includes the constant name and its value so
  // consumers and tests can audit every bounded approximation deterministically.
  bounded(ctx, reason, boundName, detail, loc, extra) {
    if (!ctx || !ctx.assumptions) return null;
    const limit = this[boundName];
    const effLoc = loc || { file: (ctx.module && ctx.module.name) || '<input>', line: 0, col: 0, pos: 0 };
    const msg = detail.indexOf(boundName) !== -1
      ? detail
      : detail + ' (' + boundName + '=' + limit + ')';
    return ctx.assumptions.raise(reason, msg, effLoc, extra);
  },
});


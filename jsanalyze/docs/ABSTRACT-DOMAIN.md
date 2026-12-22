# Abstract domain

This document defines the abstract domain jsanalyze operates over:
the lattice of abstract values, the abstract state at each program
point, the transfer functions per IR instruction, and the worklist
fixpoint algorithm.

## No hidden caps

The engine contains **zero hidden arbitrary numeric thresholds**.
Every approximation is either:

1. a principled lattice operation (Concrete → OneOf → Top, with
   joins computing the exact least upper bound and back-edge
   interval widening via `widen()` in `src/domain.js`), or
2. a visible `Assumption` record with a reason code, consumable
   via `query.assumptions(trace)`.

Every numeric bound genuinely required to keep host time and memory finite
lives in one canonical module, `src/bounds.js` (13 named constants; see
`DESIGN-DECISIONS.md` §D25): `NATIVE_REGEX_STEP_BUDGET`, `REGEX_VM_STEP_BUDGET`,
`REGEX_FINITE_LANGUAGE_LIMIT`, `CONCRETE_STRING_FOLD_LIMIT`,
`SPLIT_SYMBOLIC_PIECES`, `WITNESS_DECODER_NESTING_LIMIT`,
`ONEOF_PRODUCT_LIMIT`, `OPAQUE_ARG_MUTATION_CELL_LIMIT`,
`DEFAULT_ANALYSIS_TIMEOUT_MS` (30s default safety-net timeout; disable with
`budget: null` or `budget: false`), `MAX_BLOCK_VARIANTS` (per-block variant
coalescing preventing $2^N$ path blowup), `JSON_DEPTH_MAX`,
`VIA_HEAP_TRAVERSAL_LIMIT`, and `PROMISE_UNWRAP_STEP_LIMIT`. Hitting any
analysis-time bound falls back conservatively and surfaces visibly via an
`Assumption` naming the constant (or `unknown` solver status for PoC witness
synthesis, without ever dropping a flow).

The only exceptions the engine catches are the **three**
analysis-boundary catches in `src/index.js` — parse/IR build,
module-top worklist walk, and per-callback fixpoint walk — and each
sets `trace.partial = true`, records a warning in `trace.warnings`,
and raises an explicit `unimplemented` soundness `Assumption`
(enforced structurally by `test/no-caps.test.js`).

## Abstract values

```
Value ::=
  ⊥                                -- unreachable / no value
  Concrete(prim | ObjRef)          -- single known primitive or heap ref
  OneOf(Set<Concrete>)             -- finite disjunction of concretes
  Interval(lo, hi)                 -- numeric range [lo, hi]
  StrPattern({prefix?, suffix?,
              contains?,
              length?})            -- structural string refinement
  Type(TypeName)                    -- runtime type only (no value content)
  Closure(FuncId, env)             -- function closure + captured env
  Opaque(assumptionIds[])           -- unknown; records why
  ⊤                                -- any value
```

### Lattice order

Values form a lattice with `⊥ ⊑ every value ⊑ ⊤`. Between the
extremes:

- `Concrete(v)` is below `OneOf({v, w, ...})` containing it
- `Concrete(n)` where `n` is a number is below `Interval(lo, hi)` if `lo ≤ n ≤ hi`
- `Concrete(s)` where `s` is a string is below `StrPattern` if the pattern matches `s`
- Any of the refinements is below `Type(t)` for its corresponding type
- `Type(t)` is below `⊤`

The join `⊔_Value` computes the least upper bound:
- `Concrete(a) ⊔ Concrete(a) = Concrete(a)`
- `Concrete(a) ⊔ Concrete(b) = OneOf({a, b})` when `a ≠ b`
- `OneOf(S) ⊔ OneOf(T) = OneOf(S ∪ T)`
- `Interval(a, b) ⊔ Interval(c, d) = Interval(min(a,c), max(b,d))`
- Any mismatch (string vs number, concrete vs interval, …) is joined at `Type` if a common type exists, else `⊤`.

**Principled widening (no iteration cap).** The may-be lattice has
no artificial cardinality or iteration cap. To guarantee fixpoint
termination on unbounded numeric loops without a magic iteration
limit, back-edge arrivals at loop headers apply the widening
operator `widen()` (`widenStates` in `src/domain.js`, see §D14):
growing interval bounds extrapolate to `±Infinity` in one step
(leaving four finite meta-states `[lo, hi]`, `[-∞, hi]`,
`[lo, +∞]`, `[-∞, +∞]`), raising a `loop-widening` assumption.
Subsequent branch refinement (`refineNumericRange`) narrows the
widened interval back to a finite bound whenever the loop guard
is concrete, and callers that reject `'loop-widening'` in
`options.accept` opt into exact per-iteration walking.

### Reduced-product semantic facets & covariant nominal types

Implementation is modularized under `src/domain/`:
- `src/domain/hamt.js` — 32-way bitmap-indexed HAMT overlays (`O(log_32 N)` lookup/update/delete/diff/equality); persistent and frozen across branch/merge boundaries, with transient in-place mutation (`_mutable: true` + `_ver` counter) inside single-step basic-block transfers before `freezeState()` to avoid per-instruction allocation churn
- `src/domain/product.js` — declarative `SEMANTIC_FACETS` registry (`labels`, `assumptionIds`, `provenance`, `sanitizedFor`, `formula`, `strPattern`, `typeNames`, `jsonDepth`, `_via`, etc.), uniform `mergeProductFacets` / `productFacetsLeq`, and covariant nominal type sets (`allTypeNames`, `withTypeNames`, `mergeTypeNames`)
- `src/domain/value.js` — value lattice, constructors, refiners, join/widen/leq, and Merkle SHA-256 `valueFingerprint`
- `src/domain/heap.js` — field-sensitive heap cells with disjoint compartments and multi-prototype sets
- `src/domain/state.js` — `State` lattice (with first-class `throws`, `mutationEpoch`, and `dynIdx`), path algebra, variant merging, and `liveStateSubsumes`
- `src/domain.js` — public domain facade and value lattice operators

Every semantic facet on `Value` declares its own join/subsumption semantics in `SEMANTIC_FACETS` rather than scattering ad-hoc side-channel copying across lattice arms. Nominal TypeDB types accumulate covariantly in `typeNames` (queried via `allTypeNames(v)`), so joining or widening distinct subtypes (e.g. `HTMLAnchorElement` and `HTMLScriptElement`) retains both subtype sink obligations instead of silently erasing them to a supertype. All `join`, `widen`, `leq`, `joinStates`, and `gather*States` operations thread the active `typeDB` explicitly (with `taint-facts.js` caching attribute-sink indices in a `WeakMap` keyed by `typeDB`) so concurrent `createAnalyzer({ typeDB })` instances never share mutable global TypeDB state or mutate frozen caller TypeDBs.

## Heap model

```
Heap ::= HAMT<ObjId, HeapCell>
HeapCell ::= {
  kind,
  fields: Map<string, Value>,       // own string-keyed page JS properties ONLY
  meta?: Map<string, Value>,        // engine metadata (ctor, parent, proxyTarget, tainted, any, ...)
  getters?: Map<string, Value>,     // own string-keyed getter closures
  setters?: Map<string, Value>,     // own string-keyed setter closures
  symbols?: Map<string, Value>,     // own Symbol-keyed data properties (+ symbolGetters/symbolSetters)
  privates?: Map<string, Value>,    // own #private fields/methods (+ privateGetters/privateSetters)
  protoFields?: Map<string, Value>, // class prototype members (+ protoGetters/Setters/Symbols/Privates)
  entries?: Map<string, Value>,     // Map/Set/Generator/Headers/FormData/URLSearchParams entries
  typeName: Type,
  origin: Location,
}
```

Every `HeapCell` keeps real page JavaScript properties (`fields`) strictly
disjoint from analyzer metadata (`meta`), accessors, symbol properties, private
members, class prototype tables, and collection/web-pair entries. No page JS
property name (such as `__tainted__`, `__any__`, `__proto_m`, or `"#x"`) can
collide with or overwrite analyzer internals.

Every allocation (`Alloc`, `Func`, `New`) produces a fresh `ObjId`
at a specific source location. The ObjId is stable — distinct
allocations have distinct ids even if they allocate the same
shape. This gives full **field sensitivity** (distinct objects
track distinct field values) and **flow sensitivity** (field
values may change over time within the same object).

Heap writes are point-wise:
```
writeField(heap, objId, key, value):
  heap'[objId] = heap[objId] with fields[key] := value
```

Heap reads consult the current abstract object:
```
readField(heap, objId, key):
  return heap[objId].fields[key] or ⊤ if missing
```

### Aliasing

Values that hold the same `ObjId` are aliases. Writing through
any alias updates the shared heap cell. Two different allocations
at different source locations produce different `ObjId`s even if
they syntactically construct the same shape — they are not
aliased.

### Escape tracking & per-value opaque-call linkage

When an `ObjId` flows into an opaque call, external module, or dynamic dispatch
target, it is marked as **escaped** (`ctx.alloc.escapedObjIds`). For calls to
unresolved/opaque callees, the engine links the call's `opaque-call` assumption
ID directly onto:
- the returned abstract value,
- reachable mutable heap cells of object-typed arguments (up to
  `OPAQUE_ARG_MUTATION_CELL_LIMIT`, raising `heap-escape` if truncated), so
  subsequent property reads on mutated argument objects carry the assumption ID
  rather than projecting as exact constants, and
- callbacks passed to opaque callees (e.g. `lib.on('message', fn)`), so
  callback parameters carry `opaque-call` alongside any precision assumption.

## Abstract state

```
State ::= {
  regs: HAMT<Register, Value>,        -- SSA register values (32-way HAMT; transient inside blocks, frozen at edges)
  heap: Heap,                         -- current heap snapshot (32-way HAMT)
  path: Formula,                      -- accumulated path condition (SMT-LIB AST)
  throws: ThrowState,                 -- first-class pending/definite/may exception state
  mutationEpoch: number,              -- opaque-object refinement invalidation counter
  dynIdx: Map<string, DynIdxEntry>,   -- dynamic-index / own-property refinement table
  effects: List<Effect>,              -- writes made on this path
  assumptions: Set<AssumptionId>,     -- assumptions accumulated on this path
  callStack: List<(FuncId, ArgsFingerprint)>,  -- for recursion detection
}
```

The state lattice joins component-wise:
- `regs`: point-wise `⊔_Value` per register, missing registers default to `⊥`
- `heap`: point-wise per ObjId, missing objects default to `⊥`
- `path`: disjunction (`∨`) — both paths may be possible at a merge
- `throws`: component-wise join (`pending`, `definite`, `may`)
- `effects`: set union
- `assumptions`: set union
- `callStack`: must match exactly (different call contexts = different states)

## Transfer functions

Each IR instruction has a transfer function `⟦instr⟧ : State → State` executed
with a per-run `AnalysisContext` (`src/pipeline/context.js`) whose whole-program
bookkeeping is organized into frozen `config`/`outputs` views and sealed
subsystems (`dedup`, `gens`, `events`, `cjs`, `symbols`, `alloc`, `opaque`,
`tamper`, `epochs`, `caches`, `walk`) plus `FrameEnv` push/pop (`frame-env.js`).

### Const

```
⟦Const(dest, lit)⟧ state = state[regs[dest] := Concrete(lit)]
```

### BinOp

```
⟦BinOp(dest, op, left, right)⟧ state =
  let l = state.regs[left]
      r = state.regs[right]
      v = applyBinOp(op, l, r)
  in state[regs[dest] := v]
```

`applyBinOp` cascades:
1. If both operands are `Concrete` with matching types, compute the concrete result.
2. If one is `Interval`, compute an interval result (e.g. `Interval(a,b) + Concrete(c) = Interval(a+c, b+c)`).
3. If both are `StrPattern` and the op is `+`, concatenate the patterns.
4. Otherwise, the result is `Type(inferResultType(op, l, r))` or `⊤`.

### GetProp / SetProp

```
⟦GetProp(dest, obj, prop)⟧ state =
  let v = state.regs[obj]
  in case v of
       Concrete(objRef) → state[regs[dest] := readField(state.heap, objRef, prop)]
       OneOf({o1,...}) → state[regs[dest] := ⊔ readField(heap, oi, prop)]
       Opaque(ids)    → state[regs[dest] := Opaque(ids)]
       _              → state[regs[dest] := ⊤]

⟦SetProp(obj, prop, val)⟧ state =
  let v = state.regs[obj]
      w = state.regs[val]
  in case v of
       Concrete(objRef) → state[heap := writeField(state.heap, objRef, prop, w)]
       OneOf({o1,...}) → weak update: heap := ⊔ writeField(heap, oi, prop, w)
       Opaque(ids)    → state[assumptions := assumptions ∪ ids]  // write lost
       _              → state[...assumption: heap-escape]
```

### Phi

```
⟦Phi(dest, incoming)⟧ state =
  -- incoming is processed at block-entry time; the Phi collects
  -- the source values from each predecessor block's exit state
  -- and joins them.
  let vs = [predExitState(b).regs[r] | (b, r) ∈ incoming,
                                       b is reachable]
  in state[regs[dest] := ⊔ vs]
```

### Branch

```
⟦Branch(cond, T, F)⟧ state =
  let c = state.regs[cond]
      reach_T = isReachable(c, T) under state.path
      reach_F = isReachable(¬c, F) under state.path
  in if reach_T: queue T with state[path := path ∧ c]
     if reach_F: queue F with state[path := path ∧ ¬c]
```

`isReachable` is the cascaded reachability check (see next
section).

### Call

```
⟦Call(dest, callee, args, thisArg)⟧ state =
  let c = state.regs[callee]
  in case c of
       Closure(fnId, env) → instantiate(fnId, env, args, thisArg, state)
       Concrete(typeRef)  → lookup TypeDB method descriptor
       OneOf({c1, c2, ...}) → ⊔ over each callee target
       Opaque(ids)  → link opaque-call onto return, mutated args & callbacks
       _            → state[regs[dest] := ⊤ with opaque-call assumption]

instantiate(fnId, env, args, thisArg, state) =
  -- Re-entry onto an active recursive frame (direct or mutual-recursion SCC)
  -- delegates to the Tarski least-fixpoint solver (`recFixpoint` in
  -- `src/transfer/interproc/`), widening argument/heap summaries across passes
  -- until post-call heap and return values converge.
  -- Non-recursive calls check the field-granular summary cache first, else
  -- push a FrameEnv and run the worklist on the callee's CFG.
```

### Function summary caching

Once a function has been walked with a specific abstract input state, its
summary is stored with a **field-granular heap footprint**:
- `fieldReadSnap` records only the specific `(objId, field)` / cell-structure
  reads observed during the walk (tracked via `readLog` / `overlayGetField` /
  `overlayGetStruct`), plus transitive `EffectSummary` epoch tags and
  caller-rebindable `dynIdx` entries.
- `writtenFieldPatch` / `thrownFieldPatch` replays only the fields actually
  written or deleted by the callee, so untouched caller fields are never
  clobbered and unrelated caller mutations do not invalidate the summary.
- When `options.accept` excludes `'summary-reused'`, caching is bypassed and
  every call walks fresh.

## Reachability cascade

At each branch, the analyser determines reachability of the true
and false successors via a cascade of increasingly expensive
checks:

### Layer 1: structural

- If the block has no predecessors and is not the entry: unreachable.
- If the block follows an unconditional `Return`, `Throw`, or
  `Unreachable` terminator: unreachable.

Complexity: O(1). No calls.

### Layer 2: constant folding

- If `cond` is `Concrete(bool)` or a constant arithmetic result,
  the branch is decided by the constant.
- If `cond` is `Concrete(n)` for a non-bool, apply JS truthiness
  rules to fold.

Complexity: O(1). No calls.

### Layer 3: value-set refutation

- If `cond` is `OneOf({…})`, intersect with the truthy set and
  the falsy set. If one side is empty, that branch is unreachable.
- If `cond` is `Interval(lo, hi)`, intersect with `>0` and `≤0`
  (for numbers) or analogous checks for other types.
- If `cond` is an equality `left == right` and both sides are
  `OneOf`, compute the set intersection; empty means unreachable.

Complexity: O(|value set|). No solver calls.

### Layer 4: path-sensitive propagation

- Refine the enclosing state's register values using the branch
  condition. `if (x === "admin")` refines `x` to `Concrete("admin")`
  in the true branch, and `x ∈ knownSet - {"admin"}` in the false.
- If any register becomes `⊥` after refinement, the branch is
  unreachable.

Complexity: O(refined registers). No solver calls.

### Layer 5: SMT

- Encode the accumulated path condition + the branch condition
  as an SMT-LIB formula and ask Z3 whether the conjunction is
  satisfiable.
- Unsat → unreachable.
- Sat → reachable.
- Unknown → record `unsolvable-math` assumption and treat as
  reachable.

Complexity: one Z3 call per unresolved branch. Heavily cached.

### Layer 6: sound over-approximation

If Layer 5 returned unknown, the branch is treated as reachable
with the assumption attached. Findings on this branch are still
sound; they may over-report.

## Worklist algorithm (multi-variant / B4)

Each block carries a SET of variants rather than a single
joined state. A variant is a full State (including its own
`path`, `effects`, `assumptionIds`, `callStack`). Equivalent
variants — same `(regs, heap)` — merge disjunctively,
unioning their `effects`, OR-ing their `path`, unioning their
`assumptionIds`. Distinct variants stay separate so cross-
register correlation survives merges: after

    if (c) { x = 1; y = "a"; } else { x = 2; y = "b"; }

the join block holds two variants, `{x=1, y="a"}` and
`{x=2, y="b"}`, rather than the pointwise join `{x=oneOf{1,2},
y=oneOf{"a","b"}}`. A later `if (x === 1)` refines x to 1 on
variant 1 and to ⊥ on variant 2 — the dead variant drops out,
and any sink on `y` inside the true branch sees only `y="a"`.

```
function analyse(module, initialState):
  wtoOrder = computeBourdoncleWTO(cfg)      -- iterative Bourdoncle WTO
  blockVariants = Map<BlockId, Variant[]>   -- per-block variant list
  pending = MinHeap of (wtoOrder, enqueueSeq, blockId, variantIdx)

  enqueue(cfg.entry, initialState, fromBlock=null)

  while pending not empty:
    (block, variantIdx) = pending.popMin()
    variant = blockVariants[block][variantIdx]
    outState = transfer(block, variant)
    blockVariants[block][variantIdx].out = outState

    for (succ, succState) in reachableSuccessors(block, outState):
      -- reachableSuccessors runs the 5-layer cascade; Z3 is
      -- Layer 5, called only when layers 1-4 return unknown
      enqueue(succ, succState, fromBlock=block)

  return blockVariants
```

Variant merging at a block obeys three rules:

1. **Structural subsumption**: when a variant arrives with live
   `(regs, heap)` subsumed by an existing variant for the same
   `fromBlock`, merge the two — OR their paths, union their
   assumptionIds and effects. If neither grew, no re-processing
   is needed.

2. **Loop-header widening**: when a variant arrives via a
   back-edge (a WTO cycle edge), merge it with any existing
   back-edge variant for the same `fromBlock` using `widenStates`
   (D14 interval widening + per-loop threshold widening when
   `'loop-widening'` is accepted). This collapses per-iteration
   variants into a single widened variant so loops converge at
   the value lattice level without an iteration cap rather than
   spawning a fresh variant per iteration count. Forward-edge
   variants stay distinct.

3. **Bounded exact unrolling & path-partition coalescing (`MAX_EXACT_LOOP_ITERATIONS`, `MAX_BLOCK_VARIANTS`)**:
   structurally finite exact loops (`for..in`, exact array/string
   loops, shrinking-string loops) unroll up to
   `MAX_EXACT_LOOP_ITERATIONS` before switching to widening (raising
   `loop-widening`), and when a non-exact block bucket reaches
   `MAX_BLOCK_VARIANTS` simultaneous variants (preventing $2^N$
   explosion across independent sequential branches), the incoming
   variant is coalesced into its closest neighbor (`joinStates` on
   acyclic merge blocks to preserve tight intervals/OneOf sets;
   `widenStates` inside cycles) and raises an explicit
   `loop-widening` assumption naming `MAX_BLOCK_VARIANTS`.

Phi instructions are **eagerly resolved at enqueue time**: when
a variant arrives at a target block, its `fromBlock` identifies
which incoming of each phi to read, and the phi's dest register
is written into the target variant's regs as a side effect of
enqueueing. Each variant at the target then carries its own
correlated phi outputs rather than pulling from a pooled
predecessor out-state.

Iteration order & termination: CFG blocks are ordered by iterative
**Bourdoncle Weak Topological Ordering (WTO)** and popped from an
$O(\log N)$ binary min-heap so inner loops stabilize before outer
exits. Per-block variant counts are bounded by `MAX_BLOCK_VARIANTS`,
exact loop unrolling is bounded by `MAX_EXACT_LOOP_ITERATIONS`,
loop back-edges widen to finite height, promise/callback fixpoints
widen across outer passes, and `DEFAULT_ANALYSIS_TIMEOUT_MS`
(configurable or disableable via `options.budget`) provides an
explicit wall-clock safety net surfacing `budget-exceeded` +
`trace.partial = true`.

## Context sensitivity

Each function call frame stores `(FunctionId, ArgsFingerprint)`
on the call stack (with Merkle SHA-256 `valueFingerprint`
compression for deep closure DAGs). The summary cache is keyed by
normalized input fingerprints plus field-granular heap read
footprints (`fieldReadSnap`), giving context sensitivity proportional
to the distinct abstract inputs observed at call sites.

Direct and mutually recursive calls are solved by **Tarski
least-fixpoint iteration** (`recFixpoint` with joint product-lattice
SCC coordination across mutually recursive functions, widening
arguments and heap cells across passes until return values and heap
effects stabilize).

## Soundness theorem (informal)

**Claim.** For every concrete execution trace τ of the analysed
program that propagates a value with label ℓ from a TypeDB-
declared source to a TypeDB-declared sink, either:

1. The analyser emits a finding at the sink location with ℓ in
   the source set, OR
2. The analyser emits at least one `Assumption` with `severity:
   soundness` on the path from source to sink.

In other words: if you audit all `soundness` assumptions in a
trace, you have a complete record of where the analyser's
guarantee breaks down. Absence of `soundness` assumptions implies
absence of missed flows.

This theorem is the **design target** of the library. The current
implementation is being built toward it; unimplemented features
raise `soundness`-class assumptions so downstream consumers
always know where the floor is.

## References

- Cousot & Cousot, *Abstract Interpretation: A Unified Lattice Model for Static Analysis of Programs*. POPL 1977.
- Kam & Ullman, *Monotone Data Flow Analysis Frameworks*. Acta Informatica 1977.
- Sharir & Pnueli, *Two Approaches to Interprocedural Data Flow Analysis*. 1981.
- Reps, Horwitz & Sagiv, *Precise Interprocedural Dataflow Analysis via Graph Reachability*. POPL 1995.
- Jensen, Møller, Thiemann, *Type Analysis for JavaScript* (TAJS). SAS 2009.

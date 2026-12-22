# Design decisions

This document records the architectural decisions made at the
start of the full build-out. Future commits are held to these;
when a decision turns out wrong, the correct response is to
amend this document *and* the implementation in the same
commit, not silently drift.

## Scope

The core library (`src/index.js`, package entry `jsanalyze/core`) provides
consumer-agnostic whole-program static analysis (`analyze`, `createAnalyzer`,
`createZ3Solver`, `parse`, `ast`, `query` including `query.deadCode`, `html`,
`smt`, `z3`, `external`, `defaultTypeDB`, and opt-in `nodeTypeDB` for
`platform: 'node'`). Security consumers live under `consumers/`, import strictly
the public core API, and are exposed under `api.security` (`jsanalyze/security`):

1. **Single-pass audit (`audit.js` / `security.audit`)** — runs `analyze()`
   once and projects taint, dead-code, CSP, network, and optional DOM-convert
   outputs over the shared `Trace`.
2. **DOM conversion (`dom-convert.js`)** — rewrite `innerHTML` /
   `outerHTML` / `document.write` and unsafe URL/code sinks into safe
   `createElement` / `appendChild` / allowlist runtime helpers while preserving
   loops, branches, and function boundaries.
3. **Taint report + PoC synthesis (`taint-report.js`)** — group taint
   flows for a human reader, surface core `query.deadCode(trace)` findings, and
   invoke Z3 via `trace.solveWitness()` with the accumulated path condition +
   a sink-specific exploitability constraint to produce a concrete attacker
   input that triggers the sink. Sink-specific exploit shapes live in the
   consumer, not the engine (see D11.1).
4. **Network endpoint tracing (`fetch-trace.js`)** — extract resolved
   HTTP requests (`fetch`, `XMLHttpRequest`, `sendBeacon`, WebSocket,
   EventSource, etc.) from semantic effect records.
5. **CSP policy derivation (`csp-derive.js`)** — derive minimal
   Content-Security-Policy directives (plus `tainted-csp-directive` warnings
   when attacker-controlled taint forces permissive sources) from semantic
   effects, DOM mutations, `innerHTML` assignments, and static HTML/CSS
   resources.

The library is integrated into `analyzer/index.html` (Monaco editor +
sidebar + findings panel, shipping 318 curated presets). The old
`htmldom/jsanalyze.js` prototype has been removed and `jsanalyze/` +
`analyzer/` are the sole implementation and UI entry point.

## Architectural decisions (fixed before implementation)

### D1. TypeDB is pure data with no code

The TypeDB is a plain JavaScript object matching the schema
documented in `src/default-typedb.js` (the default browser DB
serves as the canonical schema reference). No functions, no
classes, no behaviour. The engine applies the TypeDB through a single set
of lookup helpers (`_lookupProp`, `_lookupMethod`,
`_resolveReturnType`, `_classifySink`). This makes it trivial
to replace the default DB with a custom one for Node APIs,
Web Worker APIs, or a custom runtime.

The default browser TypeDB was ported wholesale from the
original engine's `DEFAULT_TYPE_DB` block (~1500 lines of
declarative data) and now lives at
`jsanalyze/src/default-typedb.js`. It was not rewritten —
the original DB is the source of truth for browser semantics
and has been validated against 1000+ tests.

**Rationale.** Rewriting the TypeDB risks losing accumulated
knowledge about DOM edge cases that took years to surface.
Porting preserves them verbatim.

### D2. IR uses SSA with explicit phi nodes, not a def-use chain

Every register is written exactly once. Merges at control
flow introduce explicit `Phi` instructions at the top of the
merge block. Transfer functions dispatch on instruction kind;
there is no def-use chain API.

**Rationale.** SSA is the simplest form that supports
path-sensitive analysis. Def-use chains duplicate information
already present in the IR. Standard compiler infrastructure.

### D3. Abstract state uses persistent 32-way HAMT overlays without a depth cap

State maps (`regs`, `heap`) are backed by persistent 32-way bitmap-indexed
Hash Array Mapped Tries (HAMT) in `src/domain/hamt.js` (iteratively
implemented with FNV-1a hashing, max depth 7, `O(log_32 N)` lookup/update/
delete/diff/equality). No flattening threshold and no depth cap.

**Rationale.** A depth cap is an arbitrary soundness/precision assumption,
and linear linked overlay chains degrade to `O(depth)` on long straight-line
blocks or deep call stacks. A persistent 32-way HAMT gives bounded
`O(log_32 N)` operations with structural sharing, full branch immutability,
and exact equality/diff without ever capping state history.

### D4. Path conditions are SMT-LIB AST fragments, not strings

Every branch pushes an SMT formula (built via
`smt.and/or/not/cmp/str_concat`) onto the state's path
condition stack. Formulas are represented as small records
with `expr` (s-expression string), `sorts` (symbol → sort
declarations needed), and `incompatible` (set iff the formula
can't be translated soundly to SMT-LIB).

The reachability cascade consumes these formulas directly:
Layer 4 (Z3) asks `(check-sat)` on the conjunction.

**Rationale.** The legacy engine stores path conditions as
both SMT ASTs and human-readable strings. The new engine
stores only the SMT AST — the string form can always be
derived from `expr` when needed for display. One source of
truth.

### D5. SMT integration uses instance-scoped Z3 (`createZ3Solver`) via vendored `z3-solver` WASM

Z3 is vendored as a real copy (not a symlink) under
`jsanalyze/vendor/z3-solver/`. The directory is a verbatim
copy of the `z3-solver` npm package's build output:
`z3-built.js` + `z3-built.wasm` (the emscripten WASM module
and its loader), `node.js` + `browser.js` (the Node and
browser entry points), and the TypeScript high-level / low-
level wrappers. The tree is checked into git so the engine
has a self-contained copy that doesn't depend on `node_modules`
at any consumer's level.

`src/z3.js` exposes `createZ3Solver(options?)` returning an
isolated `SmtSolver` instance with its own Z3 `Context`,
FIFO mutex, LRU formula cache, and `release()` lifecycle hook
(sharing only the underlying WASM runtime). Callers may pass
any `SmtSolver` (validated by `isSolverInterface`) via
`options.solver` or bind defaults via `createAnalyzer({ solver })`,
routing Layer 5 path-sat checks, post-pass `refuteTrace`,
`trace.solveWitness()`, and consumer PoC synthesis through that
instance. All WHATWG URL property axioms (`protocol`, `origin`,
`host`, `hostname`) share one unified `buildUrlOpAxioms` builder.
Legacy top-level `z3.*` functions delegate to a default singleton
instance for backwards compatibility.

The Node path deliberately uses the vendored `node.js` entry
directly (`vendor/z3-solver/node.js`) rather than
`require('z3-solver')`, so the engine's behaviour is
independent of whatever happens to sit in `node_modules` at
the consumer's level. The vendor directory is the sole source
of truth for the Z3 binary.

**Rationale.** A real vendor copy (vs a symlink into the
legacy engine's tree) means `jsanalyze/` is self-contained
and moveable. Instance-scoped solvers eliminate cross-analysis
cache/context coupling and make solver mocking and concurrent
pipelines clean without global state. Z3 is heavy (33 MB WASM)
but the engine would need to ship its own copy for the browser
bundle (D12) anyway, so duplication is inevitable — checking it
in once avoids a
build-time copy step and makes `git clone` enough to run the
tests. Requiring Z3 (no optional fallback) means the "proper
interprocedural, path-sensitive, state-correlated" contract
holds in every deployment; consumers never silently downgrade
to a weaker analysis because their install is incomplete.

### D6. Reachability is a 5-layer cascade with no layer skipped

Every branch check goes through all 5 layers in order:
structural (O(1)) → constant fold (O(1)) → value-set
refutation (O(value-set size)) → path-sensitive propagation
(O(refined vars)) → SMT (one Z3 call). A branch is decided at
the earliest layer that can decide it. SMT is only called
when layers 1-4 return unknown.

**Rationale.** SMT calls dominate analysis wall time on
realistic inputs. Cheap layers must run first. The cascade
ordering is fixed in code, not configurable — if a consumer
wants to skip SMT, they add `'smt-skipped'` to
`options.accept` which gates the Layer 5 invocation and
the post-pass refutation on the accept set — the SAME axis
that controls `loop-widening` / `summary-reused`. There is
no parallel `options.precision` knob: a single
`options.accept` set is the source of truth for every
precision / performance / soundness trade-off.

### D7. Interprocedural analysis uses context-sensitive field-granular summaries and Tarski fixpoint recursion

Function calls are walked with the callee's CFG and bound arguments.
Results are cached by normalized `(callee, argument fingerprint, this
fingerprint, capture fingerprint)` guarded by explicit transitive
`EffectSummary` epochs, caller-rebindable `dynIdx` entries, and
field-granular heap read/write footprints (`fieldReadSnap` +
`writtenFieldPatch`) so untouched caller fields are never clobbered
and repeated calls replay without re-walking. Recursion and mutual
recursion are solved by least-fixpoint iteration (`recFixpoint` with
widened argument/heap summaries, allocation-site/intrinsic/scalar
cutoff guards, and joint product-lattice SCC coordination for mutual
recursion; see D94–D97) rather than returning opaque on re-entry.

Closures capture their outer environment explicitly at creation time:
the `Func` instruction lists every outer register/slot the body
references (with boxed-slot cells for mutated captures), and
`invokeUserFunction` binds live values into each activation frame.

**Rationale.** Context sensitivity without full-program path
explosion; field-granular footprints maximize summary reuse while
staying sound under aliasing; least-fixpoint recursion preserves
dataflow through real recursive library traversals and parsers.

### D8. Taint labels are a separate concept from abstract values

A `Value` carries an optional `labels: Set<Label>` where
`Label` is a string like `url`, `cookie`, `network`,
`persistent-state`. The label propagates through every
operation (concat, binop, prop read, call result) via a
simple union rule. Sinks consume labels; numeric / boolean
casts clear them. String sanitizers and guards do NOT clear
labels: they attach facts about the string, and a flow is
dropped only when those facts prove the value inert in the
context it reaches (D22).

**Rationale.** Taint tracking is orthogonal to value
tracking. A value can be simultaneously `Concrete("foo")` and
tainted; the concreteness tells the engine what the string
looks like, the label tells it who controls it.

### D9. TaintFlow records are emitted eagerly at sink sites

When the engine sees a sink operation (e.g.
`SetProp(el, 'innerHTML', value)` where `value` has
`labels: {url}`), it immediately emits a `TaintFlow` record
into the trace. The record contains:
- source: every label with its origin location
- sink: kind, prop, location
- pathFormula: canonical SMT reachability formula (and `valueFormula` for the sink value)
- assumptionIds: every assumption on the path

**Rationale.** The consumer reads flows from `trace.taintFlows`
without re-walking. The path condition is captured at the
exact moment the flow is seen, which is when the information
is available.

### D10. The HTML parser is a library-local WHATWG HTML5 implementation, not a dependency

For DOM conversion, HTML resource inventory, and HTML-context
exploitability checks, a dedicated iterative HTML5 tokenizer, entity
decoder, serializer, and WHATWG tree construction state machine live
under `src/html/` (`entities.js`, `tokenizer.js`, `tree-builder.js`,
`serialize.js`). It implements the WHATWG tokenization states, named
and numeric character references, stack of open elements, active
formatting elements, adoption agency, foster parenting, table
insertion modes, void/rawtext/RCDATA/script elements, and foreign
SVG/MathML integration points (verified by `test/html-conformance.test.js`).

**Rationale.** HTML parsing is on the hot path for both DOM
conversion and HTML-context taint checks. Keeping a self-contained,
zero-dependency, strictly iterative WHATWG implementation avoids
bundling external dependencies (like parse5) into `browser-bundle.js`
and guarantees deterministic, catch-free behaviour.

### D11. Consumers live under `jsanalyze/consumers/`

Each consumer is a standalone module that imports `jsanalyze` via its
public API (`analyze`, `query`, `parse`, `html`). Consumers never
reach into engine internals. The directory contains four first-class
consumers:

- `dom-convert.js` — `innerHTML` / `outerHTML` / `document.write` →
  safe DOM API rewriter
- `taint-report.js` — human-readable findings + SMT-based PoC
  witness synthesis for every surviving flow
- `fetch-trace.js` — HTTP endpoint discovery
- `csp-derive.js` — CSP policy derivation

**Rationale.** Separation of concerns: the engine is generic,
consumers are domain-specific. A new consumer is a new file,
not a patch to the engine.

#### D11.1 What belongs in the engine vs in consumers

This is load-bearing for the "library vs consumer" split —
every piece of logic has a definite home, and drift between
the two is a design bug (enforced by `test/architecture-boundary.test.js`).

**In the engine (`src/`):**

Anything that computes consumer-agnostic KNOWLEDGE about the
program — its values, its shapes, its reachability, its
semantic effects, its interprocedural dataflow. Every semantic
observation consumers need is produced here and lands on the
`Trace` (or is exposed via the public `src/index.js` facade).

Specifically:
  * Parsing JS source → AST → IR → CFG (`src/lex.js`,
    `src/parse.js`, `src/ir.js`), exposed publicly as `parse`.
  * Abstract interpretation over the value lattice.
  * Taint tracking (source → sink) and declarative semantic
    effects (`trace.calls[].resolved.effect`, queryable via
    `query.effects()`).
  * Interprocedural walking, path sensitivity, state
    correlation (B4), summary caching (C3) driven by explicit
    transitive per-function `EffectSummary` (`src/transfer/effects.js`)
    and structured `snapshotEpochs(ctx)` snapshots.
  * Exhaustive public `ValueView` query layer (`src/value-view.js`,
    exported as `query.value`) and `projectValue`
    stripping private engine keys (`INTERNAL_VALUE_KEYS`) from every
    projected `Trace` value.
  * Z3 refutation (Layer 5 of the branch cascade + post-pass)
    and engine-owned witness solving (`trace.solveWitness()`),
    routed through instance-scoped `SmtSolver` (`createZ3Solver` /
    `options.solver` / `createAnalyzer`).
  * HTML parsing and serialization (`src/html/`, exposed
    publicly as `html`), static HTML/CSS resource inventory
    (`trace.htmlResources`), evaluated `innerHtmlAssignments`
    and `walkedHtmlSites` (so consumers know which HTML sinks
    were reached vs plain-object receivers).
  * Interprocedural callback walking (`addEventListener`,
    `setTimeout`, promises, observers, channels, etc.). Sinks
    inside callbacks appear on the trace via callback walking,
    not via per-consumer AST detection.
  * Multi-file project analysis (`options.project`) with
    shared top-level scope and ES module linking so cross-file
    references resolve.

**In consumers (`consumers/`):**

Anything that EMITS consumer-specific output — source-to-source
DOM rewrites, taint/PoC reports, CSP directives, network call
inventories. Consumers (including nested `consumers/dom-convert/*.js`,
checked recursively by `test/architecture-boundary.test.js`) import ONLY
`src/index.js`, query abstract values through `query.value`, never
duplicate engine parsers or solvers, and never re-run abstract
interpretation.

Specifically:
  * Format conversion & PoC synthesis: `taint-report.js`
    (+ `poc-oracle.js`) reshapes `trace.taintFlows` and
    synthesizes concrete exploit witnesses via
    `trace.solveWitness()` (or `options.solver`).
  * Consumer-side structured HTML-template extraction and
    composable hierarchical source-range rewriting: `dom-convert.js`
    + `consumers/dom-convert/{edit-tree,runtime-helpers,html-markup,
    js-emit,security-rewrites}.js` + `consumers/html-templates.js` run
    over the public `parse` + `html` + `query.value` + `Trace` APIs
    with strict allowlist runtime HTML/URL helpers (`runtime-helpers.js`) and
    bottom-up `EditTree` composition (`edit-tree.js`) to rewrite every
    syntactically-present DOM sink — including dead branches and
    uncalled functions (see D20). Keeping `html-templates.js` in
    `consumers/` keeps rewrite-specific AST/span plumbing out of the
    consumer-agnostic core `Trace`.
  * Semantic-effect querying: `fetch-trace.js` reads
    `query.effects(trace, 'network-request')` and clean
    `.entries` snapshots; `csp-derive.js` derives minimal CSP
    directives purely from `query.effects(trace)`,
    `trace.domMutations`, `trace.innerHtmlAssignments`, and
    `trace.htmlResources` (with zero HTML re-tokenization).

**The rule.** Consumers import only the public `src/index.js`
API and never duplicate engine analysis or solver logic. Pure
semantic facts belong on `Trace` in `src/`; source-to-source
refactoring machinery (like `consumers/html-templates.js`) and
exploit shaping (like `consumers/poc-oracle.js`) belong in
`consumers/`.

### D12. Browser integration uses plain `<script>` tags and a self-contained bundle

The target is `analyzer/index.html`. After `analyzer/coi-register.js`
registers `coi-serviceworker.js` (for cross-origin isolation /
`SharedArrayBuffer`), `analyzer/monaco-init.js` loads the engine
in three plain `<script>` tags:

```html
<script src="jsanalyze-z3-browser.js"></script>
<script src="../jsanalyze/browser-bundle.js"></script>
<script src="jsanalyze-bridge.js"></script>
```

1. `analyzer/jsanalyze-z3-browser.js` exposes `JsanalyzeZ3Browser.init`
   (registered with `Jsanalyze.z3.setZ3Init(...)` by `jsanalyze-bridge.js`)
   to load vendored `jsanalyze/vendor/z3-solver/z3-built.js` (with a `blob:`
   pthread worker shim under COEP) and `browser.esm.js`.
2. `jsanalyze/browser-bundle.js` is built by
   `jsanalyze/scripts/build-bundle.js` from `src/**` and
   `consumers/**` into a single self-contained IIFE exposing
   `globalThis.Jsanalyze` (with `Jsanalyze.security` attached
   for the browser UI). CommonJS `require()` calls are wired
   into a minimal module table at bundle time.
3. `analyzer/jsanalyze-bridge.js` adapts `globalThis.Jsanalyze`
   to the Monaco UI via `Jsanalyze.security.audit()`, exposing
   `globalThis.HtmldomConvert`, `globalThis.__runAllConsumers`,
   `globalThis.__buildAcceptSet`, and `globalThis.__assumptionCatalog`.

**Rationale.** Plain `<script>` tags keep the static analyzer
page deployable without a runtime module bundler or build step
at serving time, while sharing one canonical `browser-bundle.js`
artifact across the UI and E2E tests.

### D13. No silent exception catches anywhere in the engine

The only `try`/`catch` sites in `src/` are the **three**
analysis-boundary catches in `src/index.js`:

1. the parse / IR-build boundary (per compilation unit),
2. the module-top worklist walk boundary, and
3. the per-callback boundary inside the whole-program fixpoint
   loop (so one failing callback cannot abort fixpoint
   convergence over the remaining registered callbacks).

Every other file under `src/` has zero `catch` clauses. Each
boundary catch marks `trace.partial = true`, appends an error
to `trace.warnings`, and raises an explicit `unimplemented`
soundness `Assumption`. The `test/no-caps.test.js` regression
guard enforces this structurally (greps the source tree). New
code added under `src/` must not introduce new catches.

**Rationale.** Already committed as a principle (commit
`ce90ac7`). Restated here to prevent drift.

### D14. No arbitrary numeric thresholds

No maxIterations, maxOverlayDepth, maxLatticeSize, maxPathDepth,
maxRecursionDepth, maxCartesianProduct, maxStringLength,
maxOneOfSize, maxIntervalWidth. All bounds are either
structural (given by the input) or decided structurally
(SMT yes/no). Performance characteristics are documented as
complexity classes, not hidden behind tuned constants.

**Rationale.** Already committed. Same reason as D13.

**Named bounds.** A few bounds are genuinely required to keep host time
and memory finite (running a program regex natively, materialising a
concrete string, expanding a finite regex language into an SMT
disjunction). They are not hidden: each is a named constant in
`src/bounds.js`, hitting one falls back to the conservative result and
raises an assumption naming it. See D25.

**How loop fixpoints terminate without a cap.** The lattice
has finite height under the widening operator `widen()`
defined in `src/domain.js`. Back-edge arrivals at loop
headers call `widenStates` instead of `joinStates`; the
per-register widening extrapolates growing bounds to
±Infinity in one step (classical interval widening). The
resulting Interval has four meta-states — [lo, hi],
[-∞, hi], [lo, +∞], [-∞, +∞] — so further back-edges
cannot grow it. Refinement on the next branch (e.g.
`refineNumericRange` against `i < N`) pulls the widened
bound back to a finite value when the loop bound is
concrete. When the bound is opaque, the ∞ interval
persists and downstream reads (like `applyGetIndex`)
narrow structurally by the heap cell's actual field set,
not by a numeric cap.

**How computed index reads avoid a field-enumeration cap.**
`applyGetIndex` with a non-concrete numeric key iterates
the heap cell's EXISTING numeric fields (not the interval's
index range) and filters by "is this field key inside the
interval". Cost is bounded by the number of fields the
cell actually holds, which is a structural property of
the heap at that program point. No magic cap.

### D15. Assumption catalog is closed

The 19 reason codes defined in `src/assumptions.js` are the
complete public set (10 theoretical-floor + 3 environmental +
2 engineering-gap + 4 performance/budget controls, including
`budget-exceeded`). Adding a new code
is a minor schema bump; removing or repurposing one is a major
bump. If a new situation arises that doesn't fit any existing
code, the correct response is to add a new code to the catalog
in `src/assumptions.js` AND document it in `docs/ASSUMPTIONS.md`
in the same commit.

**Rationale.** The catalog is part of the stable public API.
Consumers filter on reason codes; unstable codes break them.

### D16. Tests are additive, not rewritten

Every commit lands tests for every feature it adds. Existing
tests are not rewritten when a feature replaces a stub; the
stub tests are deleted, the new tests are added. The test
count only grows, except where a feature removal explicitly
deletes tests for the removed feature.

**Rationale.** Test churn hides regressions. A feature that
replaces a stub must pass the stub's tests (unchanged) and
add new ones for its new capabilities.

### D19. Worklist is multi-variant (trace partitioning)

Each block in `worklist.analyseFunction` carries a SET of
variants rather than a single joined state. A variant is a
full State (regs + heap + path + effects + assumptionIds +
callStack). Equivalent variants — same `(regs, heap)` — merge
disjunctively (OR their paths, union their assumptionIds and
effects). Distinct variants stay separate through joins so
**cross-register correlation survives merges**.

Without this, a pointwise join at
```
  if (c) { x = 1; y = "a"; } else { x = 2; y = "b"; }
```
loses the `x=1 ⇔ y="a"` correlation: `x` becomes `oneOf{1,2}`,
`y` becomes `oneOf{"a","b"}`, and a later `if (x === 1)` refines
`x` but can't refine `y`. A sink on `y` inside the true branch
then fires with a joined-in `"b"` the true path can never
actually see. Multi-variant keeps `{x=1, y="a"}` and
`{x=2, y="b"}` as separate variants; `if (x === 1)` eliminates
the second variant entirely and the false positive disappears.

Loop handling: back-edge arrivals at a loop header pointwise-
join with any existing back-edge variant for the same
predecessor. Forward edges stay distinct. This collapses per-
iteration variants at loop heads (otherwise a 1000-iter
counter loop spawns 1000 variants) while preserving
pre-loop/post-loop correlation.

Phi resolution: phis are eagerly resolved at enqueue time,
using the specific predecessor variant's state. This is what
makes cross-register correlation survive nested join points —
a variant arriving from predecessor B carries the correlated
values of predecessor B, not a pool over all predecessors.

**Rationale.** Wave 10 / B4. Trace partitioning is the
standard technique for recovering cross-register correlation
in a forward dataflow analysis. The alternative — staying with
pointwise joins and doing per-path reasoning purely at the SMT
layer — makes every sink emission a Z3 call, which is orders
of magnitude slower and depends on Z3 understanding every
abstract value kind (it doesn't). Trace partitioning handles
the correlation at the lattice level and reserves Z3 for the
residual cases where only symbolic reasoning helps.

### D17. Documentation stays in sync with code

Every commit that changes a public API updates the
corresponding doc (`docs/API.md`, `docs/ASSUMPTIONS.md`,
`docs/IR.md`, `docs/ABSTRACT-DOMAIN.md`) in the same commit.
Docs drift is a soundness bug against consumers.

**Rationale.** Consumers read the docs, not the source.

### D20. Conversion is complete, taint is precise

The two primary consumers have DIFFERENT soundness rules.

**DOM conversion** is a source-to-source rewrite whose
output must be safe to run. It therefore MUST handle every
syntactically-present sink, regardless of whether the
engine's reachability analysis walked the block that
contains it. Skipping an unreachable-per-analysis sink
leaves an unpatched security hole the moment the runtime
takes a path the analysis ruled out. Refutation is sound
w.r.t. the model, not the world, so the rewriter commits
to a literal source transformation and doesn't consult
`checkPathSat`.

Mechanically: `consumers/dom-convert.js` enumerates sites
via `consumers/html-templates.js:findAllAssignments` (built over the
public `parse` + `html` APIs from `src/index.js`), which
walks the AST and returns every `innerHTML` / `outerHTML` /
`insertAdjacentHTML` / `document.write` / `document.writeln`
occurrence — including ones inside dead branches, never-
called functions, and nested closures. The template
extractor runs on each site, consulting only source-level
structure. The trace's `innerHtmlAssignments` entries are
merged in where the walker also reached the site, so the
rewriter gets richer lattice-derived templates (taint
labels, accumulator shapes) when available without
depending on them for site discovery.

The one exception is "walked plain-object receiver". The
engine records every syntactic innerHTML / outerHTML
SetProp it executed in `trace.walkedHtmlSites`, DOM or
plain-object. When the AST walker finds a site that's in
`walkedHtmlSites` but NOT in `innerHtmlAssignments`, the
receiver is a non-DOM object and the rewrite is skipped —
converting it would turn a harmless field write into a
broken `createElement` call. Dead-branch sites are absent
from `walkedHtmlSites` entirely and fall through to the
structural rewrite path.

**Taint tracking**, by contrast, is reachability-gated.
The engine's job is to tell the user "this flow is
actually exploitable", and false positives under
infeasible path conditions erode the signal. Flows behind
an SMT-refuted branch are killed at Layer 5 during the
walk (the block isn't enqueued past the refuted edge, so
`applySetProp` never fires at the sink). Flows that survive
walk-time with a non-trivial `pathFormula` go through the
post-pass `z3.refuteTrace`, which conjoins `pathFormula`
with Z3 and drops any flow returning UNSAT (moving them
to `trace.refutedFlows` for audit). A consumer that
accepts `smt-skipped` loses both passes and has to live
with the extra noise.

**The two rules coexist**: taint is precise because
refutation is sound over the analysed model, conversion
is complete because it refuses to trust the refutation
for a source-level transform. One trace feeds both
consumers without either compromising the other.

**Tests**: `dom-convert.test.js` has explicit regression
cases for dead-branch rewriting (`if (1 === 2) { … }`),
uncalled-function rewriting (`function render() { … }`),
nested dead-branch rewriting inside a function body, and
an infeasible-path taint-gate case that confirms the flow
list is empty while conversion continues to run cleanly.

### D18. Every commit ends with `test/run.js` passing

No half-finished commits. If the feature doesn't fit in one
commit, it's split across multiple commits each of which
leaves the tree green.

**Rationale.** Bisection works only on green trees. Breaking
the build for a commit "to be fixed later" is forbidden.

### D21. One regex front end; guard facts come from the AST

Every piece of the engine that reasons about a regular expression taken
from the analysed program goes through `src/regex.js`: a real parser for
ECMAScript regex syntax (alternation, capturing / named / non-capturing
groups, lookaround, classes with ranges, negation and `\d \w \s` /
`\xHH` / `\uHHHH` / `\u{…}` / `\cX` / legacy-octal escapes, quantifiers
incl. lazy, anchors, `\b`, backreferences, dot, flags `d g i m s u v y`)
producing an AST, plus semantic queries over it. There are no string
scanners over pattern text anywhere else (the two diverged copies that
used to live in `worklist.js` and `transfer/selectors.js` are gone).

**The parser fails closed.** A pattern it does not model (`v`-mode set
operations, inline modifiers, duplicate group names, malformed input)
parses to `{ ok: false }`; a `\p{…}` class is an *unknown* character
set. Every client treats both as "no fact, do not evaluate".

**What a successful `re.test(s)` / `s.match(re)` / `re.exec(s)` proves.**
`guardSummary` decomposes the pattern into its top-level alternatives and
asks, for each, whether it is anchored at the start and at the end of
input. `/^a|b$/` is `(^a)|(b$)`: one alternative is only start-anchored,
the other only end-anchored, so nothing is known about the whole string.
Only when EVERY alternative is anchored at both ends — and the regex is
not multiline, where `^`/`$` match at line breaks — is the subject as a
whole in the pattern's language. The facts are then derived
semantically: the *alphabet* (a superset of the characters any match can
contain, closed under `/i`) gives the character-absence facts, and an
abstract run of the URL-prefix automaton over the pattern's NFA gives the
URL facts (D22). A merely start-anchored regex yields no fact; its exact
meaning is carried by the branch's SMT path condition, built from the
same alternatives (equality / prefix / suffix / containment per
alternative according to its anchoring). A `g`/`y` regex resumes at
`lastIndex`: facts are only drawn from start-anchored patterns, and a
non-multiline `^` can only match at index 0, so a successful match still
covered the whole string; the SMT predicate is omitted for stateful
regexes because `test` returning false no longer means "does not match".

**Program regexes are only run natively when provably non-catastrophic.**
The engine folds `"…".replace(/re/, …)`, `re.test("…")`, `match`,
`matchAll`, `split` on concrete strings with the host RegExp engine,
which backtracks. `executionProfile` gates that structurally: no
backreferences; every repetition that can iterate more than once has a
*deterministic* body (a fixed-length sequence of characters / known
classes, or an alternation of such sequences with pairwise disjoint
first sets) with no inner repetition and no optional part; lookarounds
contain no repetition. That rejects `(a+)+$`, `(a|aa)+$`, `(.*a){20}`,
`^(\w+\s?)*$`, `(x+x+)+y`. What remains is polynomial; the worst case is
bounded by `branchFactor · n^costDegree` and compared against
`NATIVE_REGEX_STEP_BUDGET`. When the gate says no, the operation's result
is unknown (taint preserved) and an `unsolvable-math` assumption records
why. The engine never calls `new RegExp` on a pattern its own parser
rejected, so a host `SyntaxError` cannot escape.

### D22. Sanitization is a set of facts about a string, checked against the context it lands in

A tainted value may carry `sanitizedFor`: a set of FACT TOKENS. Each
token is a true statement about the value; the lattice joins token sets
by intersection and never interprets them. `src/taint-facts.js` is the
only module that gives them meaning.

* **Content facts** hold for every attacker-derived character: `!<`,
  `!>`, `!"`, `!'`, `!&`, `` !` ``, `!=`, `!:`, `!/`, `!\`, `!ws` (the
  character does not occur), `num` (inert number / boolean text), `&ent`
  (every `&` starts a reference an escaper wrote).
* **Shape facts**: `atom` (one uninterrupted attacker-derived string),
  `markup` (sanitizer-produced safe markup), `U:st:<s>` (state of the
  URL-prefix automaton after the whole value), `H:end:<s>` (HTML
  tokenizer state after the whole value).
* **Sink-class facts**: `html`, `url` / `navigation`, `url-origin`,
  `code`, `css`, `exploit:<shape>` — "the whole value is inert at a sink
  of this class". The sink check (`isInertAtSink`) looks only at these.

*Producers state what they prove, not which sinks they are "safe for".*
A five-character escaper yields `!< !> !" !' &ent`; `encodeURIComponent`
yields its output alphabet (which contains `'`, `(`, `)`); a fully
anchored regex yields its alphabet; `startsWith('https://')` yields the
URL state "scheme decided, origin attacker-chosen"; DOMPurify yields
`markup`. `closeAtom` derives the class facts an atom has on its own.

*Every string-building path re-derives the class facts.* `+`, `+=`,
template literals, `String.prototype.concat`, `Array.prototype.join`,
`String.raw` and the padding methods all go through `concatFacts`, which
runs a WHATWG-style HTML tokenizer and the URL-prefix automaton over the
trusted literal text and checks each tainted atom against the context it
lands in:

| context | requirement on the atom |
|---|---|
| element text, RCDATA | `!<` `!>` `!"` (see below), or `markup` in the data state |
| double- / single-quoted plain attribute value | `!"` / `!'` |
| unquoted attribute value | no whitespace, `>`, quotes, `=`, `<`, `` ` `` |
| URL attribute value (per the TypeDB sink of that element property) | the quoting requirement AND a safe result from the URL automaton *after* character-reference decoding (`!:` only counts together with `!&` or `&ent`) |
| event-handler / `style` / `srcdoc` attribute, script or style body, attribute name, tag name, comment, unknown | only `num` |

The verdict is stored as the `html` / `url` / … facts plus the two end
states, so it survives joins and loop widening (`out += '<li>' + esc(x)
+ '</li>'` converges on `html` + `H:end:data`); an unknown-length `join`
keeps a fact only if every piece and the separator satisfy it. Checking
at build time rather than at the sink is deliberate: at the sink the
structure of a loop-built string is gone, while the summary is not.

*Untainted pieces are never skipped.* An untainted string is not a
finding, but the text in front of a tainted piece decides where that
piece lands, so the walk accounts for every piece:

* A literal is tokenized.
* An untainted string the engine BUILT but no longer knows the text of
  (`'<a title="' + cfg.t`, a loop accumulator, a prefix returned by a
  helper) carries a summary of itself in `sanitizedFor` — the tokenizer
  and URL end states it has when it starts a string (`H:end:` / `U:st:`)
  and which of `<` `>` `"` `'` and whitespace its known text is free of.
  This is the one case where an untainted value has `sanitizedFor`. The
  domain cannot interpret tokens, so `taint-facts.js` registers the merge
  and the order of these summaries with it
  (`D.registerPositionalFacts`): summaries that agree are kept, ones that
  disagree merge to the UNKNOWN state (never to "no information"), and a
  literal is compared through the summary of its text. A tainted value
  merged with untainted text keeps an end state only if that text shares
  it.
* An untainted value with unknown content and no summary
  (`document.title`, a config value, a call result) is ASSUMED
  WELL-FORMED FOR ITS SLOT: element text or a complete fragment in the
  data state; a value that does not close the attribute it is put in; inert
  text in a raw-text element or comment. The tokenizer continues in the
  same state, so `'<a title="' + t + '" href="' + esc(h)` is still an
  `href` (reported) and `'<p>' + t + '</p><p>' + esc(h)` is still text
  (dropped). No assumption is raised for this: it is the same trust the
  engine places in untainted values everywhere.
* Where the slot does not determine what follows — tag-open, tag name,
  attribute name, between attributes, after a closing quote, a half-read
  token — or where a built string with markup of its own is appended
  anywhere but the plain data state, the state becomes UNKNOWN. In the
  unknown state no sanitizer is sufficient: every later tainted piece is
  reported (only inert number / boolean text is not).

*Two different URL risks.* The URL automaton distinguishes "the scheme is
safe" (`S`: `https://` + anything, `/` + anything — which may be
`//evil.example`) from "the origin is not attacker-chosen" (`O`:
`https://cdn.example/` + anything, `/app/` + anything, `?…`, `#…`). A
script-scheme sink (`location`, `a.href`, `iframe.src`, `window.open`, …;
TypeDB exploit `url-javascript-scheme`) needs `url`; a remote-code-load
sink (`script.src`, `import()`, `importScripts`, `Worker`; TypeDB exploit
`url-script`) needs `url-origin`. A scheme fact never satisfies an origin
requirement. A fact proven by PARSING the value (`new URL(h).protocol
=== 'https:'`) holds for that whole value only (`W` / `Wo`) and is lost
as soon as text is appended.

*Default drop.* A string operation keeps facts only if it is allowlisted
as preserving them: TypeDB method descriptors declare `facts: 'identity'
| 'case' | 'substring'` (`propagate`); `replace` / `replaceAll` /
`split().join()` go through `replaceFacts`, which removes every content
fact the replacement text violates (so `.replace(/&lt;/g, '<')` loses
`!<`) and adds one only for characters a GLOBAL, non-sticky pattern
provably removes; a replacement callback is invoked with an unknown
offset and the subject, so an offset-dependent callback is not an
escaper. Everything else — `normalize`, decoders, `fromCharCode`, DOM
read-backs, unknown calls — drops all facts.

*Text-context threshold.* Markup needs a `<`, so "no `<`" alone makes
text inert. The engine nevertheless drops a flow in element text only
for a value that also lacks `>` and `"`: anything less is a partial
escaper — inert here, exploitable once reused in an attribute — and
stays a reported flow, which the taint-report consumer's HTML-context
oracle classifies (`unsolvable` in text context). This keeps the
long-standing contract of the consumer tests.

### D23. Message-origin trust is a path fact

There is no "trusted event" flag. `ev.origin` is a symbolic string; a
comparison constrains it on the branch edges like any other string
equality; and at the sink, message data is dropped only if the path
condition ENTAILS that the origin of the very event the data came from
equals the page's own origin (`location.origin` / `window.origin`).
Entailment is structural over the path AST: a conjunction entails it if
some conjunct does, a disjunction only if every disjunct does. So
`if (ev.origin !== location.origin) { log(); }` without `return`,
`ev.origin === location.origin || ev.data.debug`, a ternary or `switch`
whose result does not guard the sink all keep the flow, and
`indexOf` / `includes` / `startsWith` / `endsWith` / unanchored-regex
tests never produce the required equality. Data is linked to its event
through symbols: per-invocation sources are keyed by the identity of the
event object (the callback-argument assumption), so `ev.data` read in the
handler, in a helper it passes `ev` to, or in a continuation that
captured `ev` is the same event, while a value stored by an earlier
message is a *previous instance* (D24) and never trusted.

Membership in a concrete allowlist is recorded in the path condition as
a disjunction of equalities, so it is visible to the same check.
`originChecks.trustConcreteOrigins` in the TypeDB decides whether
equality with a concrete origin literal / allowlist member counts as
trusted. It is OFF by default: a message from a named third-party origin
is still input from another party, and the flow is reported with the
origin constraint in its path condition (the PoC consumer states which
origin the exploit must be served from).

### D24. A source read denotes "the value now"; stored values are earlier values

`src/generations.js`. The whole-program fixpoint walks each registered
callback as a JOB. A per-invocation SMT symbol appears in two roles: the
read happening in the job being walked, and a value an earlier
invocation computed from its read and left in a global, a closure cell
or the heap. Identifying the two made `if (location.hash !== last)` and
`if (prev !== e.data)` unsatisfiable.

* **Symbol keys.** A page-scoped source read (`location.*`, a storage
  key, the cookie jar, `window.name`) is keyed by the job it happens in
  (module top level, or the root callback of the walk); a per-invocation
  event source (`e.data`, `e.origin`) by the event object's identity.
  Two reads in one job are the same symbol only while the job has not
  possibly mutated the source in between — an assignment to the source
  property, a TypeDB-declared mutator (`history.pushState`,
  `localStorage.setItem`, `invalidatesSource`), or, for the labels listed
  in `sourceInvalidation.byOpaqueCall`, a call the engine cannot resolve.
  After that each read site gets its own symbol.
* **Instances.** When a callback job starts, every per-invocation symbol
  `X` found in a heap cell that some callback has written is renamed to
  `X@prev:<cell>.<field>` — "the value an earlier invocation stored
  there". The job's fresh reads keep the name `X`; values stored in
  different locations are independent of each other (they may stem from
  different invocations); two reads of one location in one job agree.
  When the job ends, instances are renamed back to their base name in
  its exit state, so the persisted state only ever holds base names and
  the fixpoint converges on a finite name set.
* **Cross-handler prerequisites keep working.** A constraint handler A
  establishes on stored state is still carried into handler B's path
  condition — over the stored value's instance symbol, which has a
  `symbolTable` entry copied from its base (`generation: 'previous'`,
  `instanceOf`) with parent/child links mirrored, so a consumer maps a
  witness to deliveries exactly as before.
* **Summaries.** A function whose walk read a mutable source (or
  invalidated one) has its call-summary cache cleared when the next job
  starts: a summary computed in one job would otherwise hand that job's
  symbol to another.

The same module versions the fields of opaque objects (G7): `d.k` for
`d = JSON.parse(…)` is a child symbol meaning "the field's value". Once
the object may have been mutated — a property write or delete through
it, passing it to an unresolvable callee, a TypeDB `mutatesArgs` builtin
— every later field read gets a fresh symbol per read site, and the
state is stamped so loop bodies are re-walked with the new versions.
Two reads of `d.a` made after `d` was written are two symbols that may
still denote one object, so field symbols are grouped by access path
from the root symbol (read-site versions ignored) and marking one member
of a group marks all of them. Value-level refinements (`refinedProps`,
"on this branch `d.k` is `'a'`") are tied to a mutation counter: a write
through an object that carries a refinement, or whose alias group does,
advances it, and a refinement made before the last advance is dead
wherever the value carrying it has travelled (a register, a callee
parameter, a heap cell). Writes to unrelated objects (`el.textContent =
…`) do not advance it. What is NOT modelled: an unresolvable callee that
was not handed the object (it could reach it through a global); that
case is covered by the existing `opaque-call` soundness assumption.

### D25. Named bounds

D14 stands: no hidden thresholds. The bounds that are genuinely needed
to keep host time and memory finite live in `src/bounds.js`, each with
the same contract — hitting it falls back to the conservative result
(unknown value, flow kept) and is visible:

| constant | bounds | on hit |
|---|---|---|
| `NATIVE_REGEX_STEP_BUDGET` | estimated backtracking steps for natively running a (structurally safe) program regex on a concrete string | result unknown; `unsolvable-math` assumption naming it |
| `REGEX_VM_STEP_BUDGET` | bytecode steps for the engine's iterative §22.2.2 regex VM fallback on concrete strings not cleared for native execution | result unknown; `unsolvable-math` assumption naming it |
| `REGEX_FINITE_LANGUAGE_LIMIT` | strings a finite regex language is expanded into (SMT disjunction, capture value set, excluded-character list) | no formula / no value set; assumption naming it for path predicates |
| `CONCRETE_STRING_FOLD_LIMIT` | length of a string materialised by concrete `repeat` / `padStart` / `padEnd` | symbolic result; assumption naming it |
| `SPLIT_SYMBOLIC_PIECES` | leading `split` pieces that get their own SMT symbol | later pieces are tainted elements without a symbol |
| `WITNESS_DECODER_NESTING_LIMIT` | decoder / virtual-root nesting peeled by the PoC witness solver | witness status `unknown`; never affects which flows are reported |
| `ONEOF_PRODUCT_LIMIT` | cardinality of a `OneOf × OneOf` cartesian product in binary operators (`transfer/operators.js`) | conservative fallback (preserving labels/types/bounds); `unsolvable-math` assumption naming it |
| `OPAQUE_ARG_MUTATION_CELL_LIMIT` | reachable mutable heap cells traversed when propagating an `opaque-call` assumption into argument objects (`transfer/cells.js`) | deeper cells left unmarked; `heap-escape` assumption naming it |
| `DEFAULT_ANALYSIS_TIMEOUT_MS` | default wall-clock safety-net timeout (ms) when `options.budget` is omitted (disable with `budget: null` or `budget: false`) | clean partial degradation (`trace.partial = true`); soundness `budget-exceeded` assumption naming it |
| `MAX_BLOCK_VARIANTS` | simultaneous non-exact path-partitioned variants retained per CFG block bucket (`worklist.js#insertVariant`) | incoming variant widened soundly into an existing bucket slot; `loop-widening` assumption naming it |
| `MAX_EXACT_LOOP_ITERATIONS` | maximum exact unrolled iterations for bounded array / `for-in` / `for-of` loops (`worklist.js`) | loop falls back to sound interval/element widening; `loop-widening` assumption naming it |
| `JSON_DEPTH_MAX` | finite-height lattice cap for the `jsonDepth` reduced-product facet (`domain/product.js`) | deeper intervals widen conservatively to `Infinity` |
| `VIA_HEAP_TRAVERSAL_LIMIT` | reachable heap cells scanned during prototype-pollution `_via` provenance propagation (`transfer/builtins.js`) | deeper cells left unscanned (preserving ancestor `_via` on truncated nodes); `heap-escape` assumption naming it |
| `PROMISE_UNWRAP_STEP_LIMIT` | unwrapping iterations over nested promises/thenables in `extractPromiseOutcomes` (`transfer/builtins/core.js`) | remaining queued values folded conservatively with all labels preserved; `unimplemented` assumption naming it |
| `CONCRETE_JSON_NODE_LIMIT` | heap nodes visited when concretely folding `JSON.stringify` (`transfer/builtins/core.js`) | falls back to symbolic `String` with all labels preserved; `unsolvable-math` assumption naming it |
| `CONCRETE_JSON_DEPTH_LIMIT` | object/array nesting depth folded by concrete `JSON.stringify` (`transfer/builtins/core.js`) | falls back to symbolic `String` with all labels preserved; `unsolvable-math` assumption naming it |
| `RECURSION_FIXPOINT_MAX_PASSES` | outer fixpoint passes for recursive function summaries (`transfer/interproc/{callee-walk,recursion-cutoff}.js`) | falls back to conservative top summary; `unimplemented` assumption naming it |
| `MAX_EPOCH_SET` | finite-height lattice cap for tracked mutation-epoch sets (`domain/state.js`) | sets above bound widen conservatively to `EPOCH_TOP` (`*`) |

Every runtime cap raises its assumption through the shared `BOUNDS.bounded(...)` helper in `src/bounds.js` so hitting any bound always emits a visible assumption naming the constant.

Branch refinement of `&&` / `||` chains has no nesting cap any more: it
is driven by an explicit stack.

### D26. Isolation, pipeline staging, TransferRegistry, and FrameEnv

To keep `jsanalyze` safe under concurrent multi-tenant / custom-TypeDB
workloads and eliminate large monolithic files and manual DI boilerplate:

- **Zero mutable process-global engine state.** `src/taint-facts.js` no
  longer caches a module-global `_lastDb` or mutates caller `typeDB`
  objects with `Object.defineProperty`; attribute-sink indices live in a
  `WeakMap` keyed by `typeDB`, and `typeDB` is threaded explicitly through
  `domain` joins/widens/subsumption. `src/ir/scope.js` allocates fallback
  frame ids from a per-root-scope counter rather than a module global.
- **3-stage pipeline (`src/pipeline/{prepare,schedule,finalize}.js`).**
  `src/index.js` is a compact public facade that owns the engine's exact
  three fault-isolation `catch` boundaries (`buildUnit`, `runUnitWalk`,
  `makeCallbackBoundary`) while delegating input/HTML/ES-graph preparation,
  whole-program callback fixpoint scheduling, and trace projection/Z3
  finalization to dedicated catch-free stage modules.
- **Frozen `TransferRegistry` & explicit `FrameEnv`.** `src/transfer.js`
  replaces hand-written arity-sensitive lazy forwarders and per-module
  dependency bags with a single load-time-verified, frozen
  `TransferRegistry` (`Proxy` view for cyclic edges, verified non-undefined
  at boot), and `src/transfer/frame-env.js` (`pushFrameEnv` / `popFrameEnv`
  / `withFrameEnv`) centralizes all per-frame dynamic context state and
  `arguments` refcount cleanup across `interproc.js` and `construct.js`.
- **Consumer modularity & deep `EditTree` composition.** `ValueView`
  exposes `prop(v, name)` and `props(v, opts)` so consumers never read raw
  `.props || .fields` shapes; `consumers/html-templates.js` and
  `consumers/dom-convert/js-emit.js` are decomposed into acyclic submodules;
  and wrapper security rewrites in `dom-convert/security-rewrites.js` attach
  structural `EditTree` `compose` callbacks so nested DOM rewrites compose
  strictly bottom-up.

### D27. Acyclic static `require()` graph, audited runtime SCCs in `ScopedRegistry`, immutable TypeDB & complete Trace projection

- **Strictly acyclic static `require()` graph (0 CommonJS cycles across `src/` + `consumers/`) + audited runtime callback SCCs.**
  `src/domain/value.js` owns the Value lattice directly below `heap.js` and
  `state.js` (eliminating `bindLattice` and circular `domain.js` back-edges);
  `src/worklist.js` splits into `worklist/{liveness,refine}.js` with canonical
  heap-key helpers in `domain/heap.js`, and injects `_analyseFunction` onto
  `ctx` so `src/transfer.js` never requires `src/worklist.js`. At runtime,
  `src/registry.js#finalize()` runs iterative Tarjan SCC detection and enforces
  exact `expectedCycles`: the lower transfer layers (`primitives`, `selectors`,
  `sinks`, `cells`, `typedb-calls`) and `cast` remain strictly acyclic, while
  the mutually recursive JavaScript evaluation core
  (`alloc <-> builtins <-> construct <-> construct-es <-> construct-web <-> eval-ops <-> interproc <-> props`)
  and the 4-module AST lowering core
  (`classes-modules <-> control-flow <-> expr <-> scope`) are explicitly
  audited runtime callback SCCs exported as `transferModuleCycles` and
  `irModuleCycles`.
- **Canonical context schema & capability-scoped `TransferRegistry`.**
  `src/pipeline/context.js` explicitly initializes every `AnalysisContext` slot
  with frozen `config` and `outputs` views; pure `attributeTaintSources`
  replaces the `Object.create(ctx)` shim in `recordTaintEscape`; `alloc.js`
  and `cast.js` are split out of `transfer.js`; and every transfer submodule
  receives a `scopedView(name, declaredDeps)` Proxy that enforces declared
  dependencies and publishes frozen `transferModuleGraph` and
  `transferModuleCycles`.
- **Zero remaining engine singletons & immutable `defaultTypeDB`.**
  `src/inline-code.js` accepts per-call `{ enabled, stats }` options instead of
  mutating a global session; `default-typedb.js` installs ES built-ins and
  deep-freezes `DEFAULT_TYPE_DB` at boot (with `WeakMap` reverse-tag memoization
  in `sinks.js`); `extendTypeDB` / `createTypeDB` build immutable custom DBs;
  and `consumers/taint-report.js` never falls back to global `Z3` when a custom
  `options.solver` omits optional methods.
- **Complete public contract & packaging.** `pipeline/finalize.js` applies deep
  iterative `ValueView.projectValue` to every Value-bearing `Trace` field
  (`bindings`, `mayBe`, `calls`, `domMutations`, `innerHtmlAssignments`);
  `query.js` delegates value helpers to `ValueView` and indexes `reachability`
  in O(1) via `WeakMap`; `src/ast-scope.js` (`api.ast`) eliminates duplicated
  AST/scope code in `consumers/html-templates/scopes.js`; `types.d.ts` aligns
  with runtime contracts; `package.json` adds a formal `"exports"` map; and
  `scripts/build-bundle.js` supports `--core-only`.

### D28. Strict AnalyzeOptions validation, cooperative cancellation, pure `smt-guards.js` & iterative polish

- **Strict `AnalyzeOptions` contracts & cooperative `AbortSignal`.**
  `src/index.js` eagerly validates `options.solver`, `options.signal`,
  `options.sourceType`, and `options.inputType` (failing loudly with
  `TypeError`), honors `options.sourceType` during `buildModule` /
  `buildProjectModule` lowering, maps `options.z3 === false` onto
  `REASONS.SMT_SKIPPED` without triggering rejected assumptions, and checks
  `options.signal` cooperatively across `index.js`, `pipeline/schedule.js`,
  `pipeline/finalize.js`, and `worklist.js` — re-throwing `AbortError` through
  all three fault-isolation boundaries so cancellation never turns into a
  warning.
- **Pure SMT guards split & clean public namespaces.** Pure Z3-WASM-free
  axiom builders, custom-JS-op lowering, and symbol-graph utilities live in
  `src/smt-guards.js`, re-exported on frozen `api.smt` (and on `api.z3` for
  backwards compatibility). Private `_internals` and `_initZ3` hooks are
  stripped from public `api.smt` and `api.z3`; `consumers/taint-report.js`
  calls pure helpers through `api.smt`; and `types.d.ts` fully types
  `SmtUtilities`, `HtmlUtilities`, and `ExternalUtilities`.
- **Transfer primitives, worklist cohesion & iterative `scopes.js`.**
  Bottom-layer transfer constants and helpers (including an iterative
  `receiverNullishThrowKind`) live in `src/transfer/primitives.js` below
  `transfer.js` (`TransferRegistry` registers `'primitives'` independently of
  `'core'`); `src/worklist.js` extracts `detectExactArrayLoops`,
  `handleBranchTerminator`, and `collectFunctionExitSummary` out of
  `_analyseFunctionBody`; and `consumers/html-templates/scopes.js` replaces
  all depth-capped recursive helpers (`isKnownStringExpr`, `isKnownArrayExpr`,
  `isKnownLengthNumericExpr`, `staticArrayElements`, `staticValue`,
  `isNumericBinding`) with strictly iterative loops and an explicit frame
  stack with local cycle sets.

### D29. First-class `State` throw/epoch fields, lossless `Trace` JSON, iterative consumers & decomposed `src/html/`

- **Zero `state.regs` bookkeeping slots.** Exception state (`pending`,
  `definite`, `may`) and opaque-object mutation epochs are first-class typed
  lattice fields (`State.throws`, `State.mutationEpoch`) in
  `src/domain/state.js` with dedicated helpers (`addPendingThrown`,
  `setDefiniteThrow`, `setMayThrow`, `clearThrows`, `withMutationEpoch`,
  `deriveState`), completely removing the legacy `__pendingThrown__`,
  `__definiteThrow__`, `__mayThrow__`, and `__mutationEpoch__` pseudo-registers
  from `state.regs`, liveness analysis, worklist merging, and `trace.bindings`.
- **Lossless `Trace` JSON serialization & packaging hygiene.** `Trace` carries
  a non-enumerable `toJSON()` backed by iterative, cycle-safe
  `query.serializeTrace(trace)` (`reachability` `Map` → sorted
  `{ location, status }[]`, `Set` → sorted array, `Formula.sorts` `Map` →
  sorted object, functions omitted), and `query.reachability` accepts both live
  and deserialized forms. `createAnalyzer(defaults)` validates options eagerly,
  `api.z3` is frozen like every other public namespace, and all six
  `./consumers/*` entries in `package.json` declare dedicated `.d.ts` files.
- **Complete `AnalysisContext` schema & acyclic `sinks`.** `src/pipeline/context.js`
  initializes `_activeArgsCount` as a `Map` and declares all nine
  `src/generations.js` fields; `extractStringCandidates` lives in
  `transfer/primitives.js` so `sinks` depends only on `primitives` and
  `selectors` (zero `sinks <-> typedb-calls` cycle).
- **End-to-end iterative safety & decomposed `src/html/`.** Remaining
  arbitrary-depth recursions in `src/` (`ast-scope.js#usesFunctionContext`,
  `transfer/sinks.js#snapshotCallArg`/`joinCallArgWithProps`,
  `transfer/builtins/core.js#deepCloneValue`, `transfer/builtins/array.js#flatten`)
  and `consumers/` (`dom-convert/html-plan.js`, `dom-convert/js-emit.js`,
  `dom-convert/security-rewrites.js`, `poc-oracle.js`, `csp-derive.js`) use
  explicit heap stacks/queues. Monolithic HTML parsing is split into strictly
  acyclic `src/html/{entities,tokenizer,tree-builder,serialize}.js` (imported
  directly by `src/index.js` without an empty barrel file).

### D30. Zero backwards-compatibility shims & disjoint `HeapCell` compartments

- **No empty barrel files or legacy shims.** Deleted the empty `src/html.js`
  re-export barrel, the `api.value` alias (use `api.query.value`),
  `publicZ3.resolveVirtualDecoderRoots`, the legacy 3-argument `solveWitness`
  overload, the 8 duplicated `smt-guards` re-exports on `api.z3` (live solely
  on `api.smt`), the HAMT `{ own, parent }` compat branch, legacy
  `TaintFlow.pathConditions` / `worklist.js` `pathConds`, and
  `ValueView.props`'s `includeInternal` filter.
- **Disjoint `HeapCell` compartments — zero page-JS key collisions.** Every
  `HeapCell` separates real own string-keyed page JavaScript properties
  (`fields`) from 19 disjoint internal Value-map compartments (`meta`,
  `getters`, `setters`, `symbols`, `symbolGetters`, `symbolSetters`,
  `privates`, `privateGetters`, `privateSetters`, `protoFields`,
  `protoGetters`, `protoSetters`, `protoSymbols`, `protoSymbolGetters`,
  `protoSymbolSetters`, `protoPrivates`, `protoPrivateGetters`,
  `protoPrivateSetters`, and `entries`), with `INTERNAL_FIELD_KEYS`,
  `isInternalFieldKey`, `ACCESSOR_KEYS`, and `accessorFieldKey` deleted.
- **Non-colliding IR & parser representations.** `parse.js` keeps quoted /
  numeric class member keys as `Literal` AST nodes (so `"#x"` never collides
  with private `#x`); `src/ir/*.js` emits explicit `propKind` tags on
  `OP.GET_PROP`/`OP.SET_PROP`, non-identifier synthetic scope names
  (`<lexical_this>`, `<lexical_new_target>`, `<import.meta>`, `<super_class_*>`,
  `<class_expr_*>`, `<class_field_key_*>`), and a unique JS `Symbol`
  (`IMPLICIT_ERR_SENTINEL`) for implicit catch edges. As a result, arbitrary
  page JS property or variable names (`__tainted__`, `__any__`, `__proto_m`,
  `h:Authorization`, `"#x"`, `__lexical_this__`, `__import_meta__`,
  `"__JSANALYZE_IMPLICIT_ERR__"`) can never collide with or override analyzer
  internals.

### D31. True immutability, zero global hooks/sentinels, ESTree conformance, decoupled registries & pure-JS honesty

- **Truly immutable exports & isolated `FrozenSet`.** Because JavaScript's
  `Object.freeze(new Set(...))` leaves `[[SetData]]` mutable via `.add()` /
  `.delete()` / `.clear()`, `src/immutable.js` provides `FrozenSet` and
  `freezeSet(iterable, fresh)` across all lattice Sets and public constants
  (`DEFAULT_ACCEPT`, `api.html.*_ELEMENTS`, `api.query.value.INTERNAL_VALUE_KEYS`,
  `poc-oracle` exploit sets). Public sets are allocated as fresh isolated copies
  so even reflective `Set.prototype.clear.call(...)` cannot corrupt engine
  internals; every public module export object (`src/index.js`, `src/ast-scope.js`,
  `src/query.js`, `src/value-view.js`, `src/assumptions.js`, and all 6
  consumers) is `Object.freeze()`d.
- **Zero global hooks & zero magic sentinel keys.** Extracted
  `src/domain/kinds.js` (`V` enum) and `src/domain/positional-facts.js` so
  `domain/product.js` imports positional merges statically (deleting
  `registerPositionalFacts` / `_positionalFacts` and lazy `_defaultDb`).
  Removed `Formula.sorts.__conflict` (`mergeSorts` returns `{ sorts, conflict }`,
  making `Formula.incompatible` the sole conflict flag), moved
  `TaintFlow._hadUnconstrainedValue` to an internal `WeakSet` on
  `AnalysisContext`, replaced `globalThis.__htmldomZ3Init` /
  `globalThis.__jsanalyzeResetZ3` with explicit `z3.setZ3Init(initFn)` and lazy
  `defaultSolver` creation, and folded virtual decoder-root resolution into
  `solveWitness(formula, { witness, symbolTable, timeoutMs, signal })`.
- **Cooperative `AbortSignal` through Z3 & `taint-report`, safe `__proto__`
  serialization, and iterative `poc-oracle`.** Threaded `AbortSignal` checks
  across all Z3 solver operations (`refuteTrace`, `checkPathSat`,
  `getModelWithStatus`, `solveWitness`) and `consumers/taint-report.js`
  (`analyze`, `synthesisePocs`), preserving `AbortError` across `catch`
  boundaries. `query.serializeTrace` uses `Object.defineProperty` on non-array
  objects so own `__proto__` keys serialize losslessly without prototype
  mutation. `consumers/poc-oracle.js#jsCodePocExecutes` unwraps nested
  `eval`/`Function` bodies iteratively on an explicit work stack with no depth
  cap. `consumers/html-templates.js` drops duplicate `api.ast` re-exports.
- **Standard ESTree `TaggedTemplateExpression` & frozen AST hygiene.**
  `src/parse.js` emits standard ESTree `TaggedTemplateExpression` nodes (`tag`,
  `quasi`, `cooked: null` on invalid escapes) instead of synthetic
  `CallExpression` + `_templateRaw`; `src/ir/expr.js` lowers them directly and
  passes `isObjectMethod` on its iterative work-stack frame instead of mutating
  AST nodes (verified by deep-freezing synthetic `with` AST templates).
- **Decoupled `TransferRegistry` (`cells.js`) & verified `IrRegistry`.**
  Extracted 29 pure lower-layer heap/collection/DOM-pool helpers into
  `src/transfer/cells.js`, moved `invokeAccessor` into `src/transfer/interproc.js`
  (deleting `'core'`), eliminated the mutable `shared` forwarder bag in
  `src/transfer/builtins.js`, made `typedb-calls` strictly acyclic over lower
  layers, and replaced the untyped `hooks` object in `src/ir.js` with a
  capability-scoped, load-time-verified, frozen `IrRegistry` exposing
  `irModuleGraph`.
- **Pure-JS zero-dependency honesty (no unenforced TypeScript).** Because
  `jsanalyze` strictly carries zero npm runtime or dev dependencies (no `tsc`
  in CI or local tests), unenforced hand-written `.d.ts` files and
  `jsconfig.json` were removed and `package.json` `"exports"` maps directly to
  pure `.js` entry points, guarded by a boundary test forbidding unchecked
  `.ts`/`.d.ts`/`tsconfig*`/`jsconfig*` files outside `vendor/`.

### D32. Cycle-safe Proxy & `opaqueSource` forwarding, TypeDB-agnostic domain, strict API validation & shared registry/IR schemas

- **Cycle-safe Proxy & `opaqueSource` forwarding (`transfer/cells.js#resolveProxyChain`).**
  Allocation-site merging can connect a loop-allocated Proxy's `meta.proxyTarget`
  back to its own `objId`, or connect a spread-loop cell's `meta.opaqueSource`
  back to itself. Centralizing all Proxy chain traversal in a single strictly
  iterative, `seenProxies`-guarded helper (`resolveProxyChain`) in `src/transfer/cells.js`
  fixes stack overflows (`writePropCore`) and infinite async hangs (`invokeCalleeValue`)
  across all 15+ Proxy call sites (`props.js`, `interproc.js`, `construct.js`,
  `eval-ops.js`, `builtins/object.js`, `transfer.js`), removes the `construct → props`
  edge in `TransferRegistry`, and pairs with a `seenOpaque` cycle guard on
  `opaqueSource` forwarding in `props.js`.
- **Complete `analyze()` validation & end-to-end `AbortSignal` / iterative Z3.**
  `src/index.js` validates `input` (string or plain file map) and every
  `AnalyzeOptions` field (`accept` rejecting bare strings that would split
  character-by-character, `z3`, `smtTimeoutMs`, `project`, `typeDB`, `watchers.*`,
  `onCall`, `logger`, `solver`, `signal`, `sourceType`, `inputType`) with
  `TypeError`, and forwards `{ signal }` into Layer 5 `checkPathSat`.
  `src/z3.js` checks `AbortSignal` throughout `checkPathSatRaw`, URL-axiom,
  and normalizer paths, and eliminates all direct recursion by replacing
  `_solveWithDecoderReduction` and `_resolveVirtualDecoderRoots` with explicit
  iterative work stacks/loops.
- **TypeDB-agnostic domain layer (`src/domain/positional-facts.js`).**
  Removed the inverted `domain/positional-facts.js → default-typedb.js` import.
  Without a TypeDB, non-event attributes classify conservatively as `'?'`
  (unclassified) with an explicit partial order (`htmlStateLeq`) and sound LUB
  in `mergeSummaries`, resolving safely once `valueClassFor(db, s)` receives a
  TypeDB; `src/taint-facts.js` owns the browser-default `DEFAULT_TYPEDB`
  fallback on its public facade.
- **Shared `src/registry.js`, schematized `IrBuilderContext` & consumer cleanup.**
  Extracted `createScopedRegistry` into `src/registry.js` (deduplicating
  `TransferRegistry` and `IrRegistry`), pruned all dead declared dependencies,
  and added canonical `createIrContext` in `src/ir/ops.js` declaring every
  `ctx._*` field across `src/ir/` (removing dead `ctx._classExprResult`).
  Rewrote all five recursive `Value` walkers in `consumers/fetch-trace.js` as
  flat single-variant helpers over `V.variants()`, removed duplicated `api.smt`
  aliases (`parseSmtTree`, `evalSmtString`) from `consumers/poc-oracle.js`, and
  removed the legacy `/* older signature */` catch shim and stale `src/html.js`
  comment from `consumers/dom-convert/html-plan.js`.

### D33. Multi-prototype `HeapCell` sets, bound constructors, end-to-end `AbortSignal`, factory validation & bounded caches

- **Multi-prototype `HeapCell` lattice (`domain/heap.js#cellProtos`/`applyProtoSet`).**
  Previously `HeapCell.proto` stored a single scalar `objId`, causing joins of
  differing prototypes, `Disjunct` arguments to `Object.create` /
  `Object.setPrototypeOf` / `{ __proto__ }`, and loop-allocated `Object.create(o)`
  cycles to drop prototype targets and miss inherited taint. `HeapCell` now
  retains a fast scalar `proto` for cardinality ≤ 1 and promotes to a frozen
  `protos: FrozenSet<string | null>` on cardinality ≥ 2, with sound monotone
  `joinObject` / `objectCellLeq` / `cellProtosEqual` and cycle-safe multi-prototype
  DAG worklists across `props.js`, `eval-ops.js`, `builtins/object.js`,
  `alloc.js`, `primitives.js`, `cells.js`, `schedule.js`, and `refine.js`.
- **Sound bound constructors (`transfer/construct.js`).** `applyConstructCore`
  now unwraps `boundCall` chains (and `Disjunct`s containing bound functions)
  via `unwrapBoundCall`, prepending bound arguments and discarding bound
  `thisArg` per ECMAScript `[[Construct]]` on bound exotic functions.
- **Complete `AbortSignal` & `AnalyzeOptions` forwarding.** `src/external.js`
  links `options.signal` to per-request `AbortController`s, aborts in-flight
  `fetch()` requests and stream readers, passes `signal` to `loadExternal`, and
  re-throws `AbortError` instead of converting cancellation into `fetch-failed`.
  All four consumers (`taint-report`, `csp-derive`, `fetch-trace`, `dom-convert`)
  forward the full `AnalyzeOptions` surface (including `signal`, `z3`,
  `sourceType`, `inputType`, `typeDB`, `watchers`, and `logger`).
- **Strict factory validation, bounded `_litMemo` & zero plain `Object.freeze(set)`.**
  `createAnalyzer`, `analyzer.analyze`, `createZ3Solver`, `extendTypeDB`, and
  `createTypeDB` reject malformed arguments eagerly with `TypeError` and freeze
  returned handles. `domain/positional-facts.js#_litMemo` is bounded at 4,096
  entries per TypeDB to prevent process-lifetime memory leaks, and all
  remaining `Object.freeze(setVar)` calls (`heap.js`, `product.js`, `value.js`,
  `props.js`) use `freezeSet(...)`, enforced by `architecture-boundary.test.js`.

### D34. Zero global Z3 timeout side-channel, frozen `Trace` + pure `taint-report`, `__proto__` setter, Annex B accessors, `Reflect` MOP, `Symbol.hasInstance` & `Array.fromAsync`

- **Per-runtime Z3 timeout callback (`src/z3.js` + `analyzer/jsanalyze-z3-browser.js`).**
  Removed the last `globalThis` side-channel (`globalThis.__jsanalyzeZ3TimeoutMs`),
  which also raced under concurrent analyses with distinct timeouts. Custom `initZ3`
  providers may instead return an optional `onSetTimeout(timeoutMs)` hook invoked
  inside `withRuntimeLock` before each `solver.check()`. Enforced by
  `architecture-boundary.test.js`.
- **Immutable `Trace` & pure `taint-report.synthesisePocs`.** Added `FrozenMap` /
  `freezeMap` in `src/immutable.js` and froze the returned `Trace` (top-level
  object, collections, flow/call/warning records, and `reachability` `FrozenMap`)
  in `src/pipeline/finalize.js`, with `z3.refuteTrace` returning a frozen copy
  when invoked on an already-frozen `Trace`. `consumers/taint-report.js#synthesisePocs`
  now returns a new frozen `Trace` with enriched flow copies instead of mutating
  `trace.taintFlows[i].poc` in place, guaranteeing shared `Trace` instances stay
  pure across consumers.
- **ECMAScript MOP & ES2025 soundness closures.** Modeled `o.__proto__ = p`
  (invoking `Object.prototype.__proto__` setter / `Proxy.setPrototypeOf` while
  still creating an own data property on `Object.create(null)`), Annex B
  `__defineGetter__` / `__defineSetter__` / `__lookupGetter__` / `__lookupSetter__`,
  `Reflect.get(target, k, receiver)` (invoking own and inherited getters with
  `receiver`), `Reflect.set(target, k, v, receiver)` (passing `receiver` to
  setters, `Proxy.set`, and non-setter data writes), `Reflect.construct`
  `newTarget.prototype` resolution, custom `[Symbol.hasInstance]` hooks on
  `instanceof`, and ES2025 `Array.fromAsync`.

### D35. Zero leaked `_` internals, deep-frozen `Trace` & `Formula`, Proxy trap completeness & iterative helpers

- **Zero private `_` leaks on public handles (`src/z3.js` + `src/index.js`).**
  `createZ3Solver()` previously exposed `_initZ3` directly on its public
  `SmtSolver` handle, and `createAnalyzer({ isolatedSolver: false })` exposed
  the raw `src/z3.js` module (including `_initZ3` and `_internals`) on
  `analyzer.solver`. `acquireZ3` now lives in a module-private `WeakMap` inside
  `src/z3.js`, and `createAnalyzer` exposes `publicZ3` when sharing the default
  solver. Enforced recursively across all public APIs, factory handles, and
  consumers in `architecture-boundary.test.js`.
- **Deeply frozen `Trace` & closure-memoized `Formula` (`src/immutable.js` + `src/smt.js` + `src/pipeline/finalize.js`).**
  `smt.js#_mkFormula` now freezes `Formula` records and `sorts` maps while
  caching lazy `.expr` serialization in a closure variable (so reading `.expr`
  never mutates the `Formula`), and `immutable.js#deepFreeze` iteratively
  freezes the entire `Trace` graph (including nested `source`/`sink`/`location`
  records, `calls[].args`, `Formula.ast`, and `reachability` `FrozenMap` keys).
- **Proxy trap & ES2023 completeness + iterative helpers.** Wired Proxy
  `deleteProperty` traps on dynamic computed keys (`delete p[k]`), Proxy
  `ownKeys` + `get` traps in `Object.values` / `Object.entries`, Proxy
  `ownKeys` + `getOwnPropertyDescriptor` traps in `Object.getOwnPropertyDescriptors`,
  Proxy `ownKeys` trap in `for..in` (`CAST('forInKeys')`), and `compareFn`
  invocation in `Array.prototype.toSorted(compareFn)`. Converted
  `taint-facts.js#describeOperand`, `worklist/refine.js#isStringReceiver`, and
  `transfer/sinks.js#allocChildSym` from self-recursive to strictly iterative.

### D36. Topological ES module ordering in `options.project`, `query.domMutations` & zero unused internal exports

- **Topological ES module ordering for `options.project` (`src/pipeline/prepare.js`).**
  Extracted shared `topoSortModuleDeps` and applied it when `options.project`
  contains static ES module `import` / `export ... from` edges, so callers
  listing entry files first (e.g. `project: ['main.js', 'lib.js']`) resolve
  cross-file exports, re-exports, and namespaces reliably while classic-script
  projects with no static module edges preserve exact caller order.
- **Complete `api.query` facade (`src/query.js#domMutations`).** Added
  `query.domMutations(trace, filter?)` supporting `{ kind, category, targetType,
  file, site }` filtering so every `Trace` collection has a uniform pure query
  helper.
- **Minimal internal module surfaces & dead-code removal.** Pruned 110 unused
  internal `module.exports` entries across 24 `src/` modules and deleted three
  dead internal symbols (`domain/heap.js#objectCellEquivalentForMerge`,
  `ir/scope.js#enclosingWithChain`, `ir.js#irRegistry`), enforced going forward
  by `architecture-boundary.test.js`.

### D37. Zero duplicate export aliases, strict consumer option validation & complete Proxy MOP for spread, assign, iteration, JSON & Promise combinators

- **Zero duplicate export aliases & pruned consumer-submodule surfaces.**
  Removed duplicate HAMT overlay export aliases (`createEmptyOverlay` /
  `freezeOverlay`) in `src/domain/hamt.js` and `src/domain.js` (unifying on
  canonical `overlayEmpty` / `overlayFreeze`), pruned all 33 unused internal
  `module.exports` entries across `consumers/dom-convert/*` and
  `consumers/html-templates/ast-utils.js`, and extended
  `architecture-boundary.test.js` to enforce both zero duplicate export aliases
  across `src/` + `consumers/` and zero unused internal exports across consumer
  submodules.
- **Strict consumer `options` validation.** All four built-in consumers
  (`csp-derive.js`, `fetch-trace.js`, `taint-report.js`, `dom-convert.js` +
  `dom-convert/security-rewrites.js`) now reject non-plain-object `options`
  (`null`, primitives, arrays) eagerly with `TypeError`, matching core
  `createAnalyzer` / `analyze` contracts.
- **Complete Proxy MOP for `Object.assign`, `{ ...proxy }`, `JSON.stringify`,
  iteration, `Promise` combinators & `Array.isArray`.**
  `transfer/alloc.js#enumerableOwnEntries` now dispatches Proxy `ownKeys`,
  `getOwnPropertyDescriptor`, and `get` traps (and propagates transparent
  target `opaqueSources`), automatically covering `{ ...proxy }`,
  `Object.assign({}, proxy)`, and `JSON.stringify(proxy)` (with
  `builtins/core.js#applyJsonStringifyHooks` preserving Proxy and getter taint).
  `transfer/cells.js` excludes `Proxy` cells from `isArrayCell` / `isMapCell` /
  `isSetCell` / `isGeneratorCell` so mirrored `typeName` never short-circuits
  traps, `builtins/array.js` unwraps Proxy chains in `Array.isArray` (throwing
  `TypeError` on revoked Proxies), `transfer/operators.js` folds well-known
  `Symbol` identity and `Symbol`-vs-concrete comparisons, and
  `transfer/eval-ops.js#materializeCustomIterable` dispatches Proxy `get` traps
  for `[Symbol.iterator]` / `[Symbol.asyncIterator]` / `next` / `done` / `value`
  plus Proxy-wrapped built-in iterables across `for..of`, `[...proxy]`,
  `Array.from`, `new Set`, `new Map`, and `Promise.all` / `allSettled` /
  `race` / `any`.

### D38. Strict core API validation, unified Proxy/iterable protocol & HTML `<script type="importmap">` resolution

- **Uniform fail-loud public validation (`src/index.js`, `src/typedb.js`).**
  `validateAnalyzeInput` eagerly verifies every `{ [filename]: source }` map
  value is a string, `validateAnalyzeOptions` rejects `null` (matching
  `createAnalyzer`, `createZ3Solver`, and all four consumers) and validates
  `onFlow`, `contextUrl`, `loadExternal`, `fetchExternal`,
  `includeUncalledFunctions`, and `htmlSchemaSources`, and `createTypeDB` /
  `extendTypeDB` reject `null` with `TypeError`.
- **Complete ECMAScript Proxy & iterable protocol unification.**
  `transfer/props.js` and `transfer/eval-ops.js` coerce concrete non-Symbol
  keys via `ToPropertyKey` (`String(k)`) before invoking Proxy `get` and `has`
  traps; `transfer/alloc.js` uses `enumerableOwnEntries` for object rest
  destructuring (`const { a, ...rest } = proxy`); `builtins/object.js` and
  `interproc.js` dispatch Proxy `getOwnPropertyDescriptor` traps in both
  `Object.hasOwn` and `Object.prototype.hasOwnProperty`; `builtins/core.js`
  recognizes callable Proxies in `Function.prototype.call` / `apply` / `bind`;
  `ir/expr.js` + `transfer/cast.js` lower `ArrayPattern` destructuring through
  `OP.CAST('iterItems')` (materializing `Set`/`Map`/`Generator`/custom
  iterables/`Proxy` while passing plain Arrays and `Opaque` regex/split values
  through without losing per-index SMT formulas); `construct.js#expandSpreadArgs`
  is async and invokes `materializeCustomIterable` across call/new/apply/Reflect
  spreads; and `Object.fromEntries`, `Object.groupBy`, `Map.groupBy`, and
  `new Blob`/`new File` all materialize custom and Proxy iterables.
- **HTML `<script type="importmap">` resolution & shared catch-free JSON parser.**
  Extracted the strictly iterative, catch-free RFC 8259 JSON parser into
  `src/json-safe.js` (eliminating duplication between `JSON.parse` and HTML
  import maps). `src/pipeline/prepare.js` parses `<script type="importmap">`
  `imports` and `scopes` relative to the HTML document / `<base href>` and
  threads the frozen `importMap` into `resolveRelativeModulePath` across static
  imports/re-exports (`ir/classes-modules.js`), module dependency ordering
  (`pipeline/prepare.js`, `pipeline/schedule.js`), and dynamic `import()`
  (`builtins/core.js`).

### D39. ECMA-262 `Reflect.set` receiver semantics, Proxy-wrapped Array MOP, remote importmap loading, live Web APIs & AST dead-import guards

- **`OrdinarySetWithOwnDescriptor` (`Receiver.[[DefineOwnProperty]]`) in `transfer/props.js`.**
  When `Reflect.set(target, k, v, receiver)` (or a transparent Proxy forwarding
  to its target) finds no setter on `target` and `receiver !== target`,
  `writePropCore` now dispatches through `defineOwnDataPropOnReceiver`
  (ECMA-262 §10.1.9.2 step 2.e) — invoking `defineProperty` traps on Proxy
  receivers or writing directly as an own data property (`defineOwnOnly: true`)
  without re-entering `set` traps. Idiomatic Proxy `set(t, k, v, r) { return Reflect.set(t, k, v, r); }`
  now forwards writes cleanly for both string and symbol keys.
- **Proxy-wrapped `Array.prototype` methods (`builtins/array.js`, `builtins/collections.js`).**
  Added `materializeProxyArray` reading `length` and `0..length-1` through the
  Proxy `get` trap chain (matching ECMA-262 indexed array reads without
  requiring `Symbol.iterator`) and wired both read/functional methods (`map`,
  `filter`, `forEach`, `reduce`, `join`, `slice`, `concat`, `flat`, `flatMap`,
  `find*`, `some`, `every`, `includes`, `indexOf`, `at`, `toReversed`,
  `toSorted`, `toSpliced`, `with`, `values`/`keys`/`entries`) and mutating
  methods (`push`, `pop`, `shift`, `unshift`, `splice`, `reverse`, `sort`,
  `fill`, `copyWithin`, routing `push` through `set` traps when present) plus
  Proxy-wrapped Array arguments/elements inside `concat`, `flat`, and `flatMap`.
- **Importmap remote URL resolution (`ir/classes-modules.js`, `pipeline/prepare.js`).**
  Exported `applyImportMap` through `src/ir.js` and applied it before calling
  `externalLoader.resolveAndLoad(...)` for static ES imports so bare specifiers
  mapped to remote `https://` URLs via `<script type="importmap">` load through
  `fetchExternal` / `loadExternal` and link seamlessly.
- **Live `AbortController` / `AbortSignal` & `Request` / `Response` body models (`transfer/construct.js`, `builtins/web.js`).**
  Modeled `new AbortController()`, `controller.abort(reason)`,
  `AbortSignal.abort(reason)`, `AbortSignal.any(signals)`, and
  `signal.throwIfAborted()`, plus live `Request` and `new Response(body, init)` /
  `Response.json(data)` body readers (`text()`, `json()`, `blob()`,
  `arrayBuffer()`, `formData()`, `bytes()`) — preserving exact constructor body
  taint while avoiding spurious `network` taint on constant `new Response(...)`
  strings (opaque `fetch()` responses keep `network` taint).
- **Zero dead `require()` and factory `deps` bindings (`test/architecture-boundary.test.js`).**
  Pruned 150+ unused destructured `deps` bindings across `transfer/builtins/*.js`,
  `transfer/builtins.js` (removing dead `hexNibble` and redundant `coreDeps`),
  `transfer/alloc.js`, and `transfer.js`, pruned all unused top-level `require()`
  bindings across `src/` + `consumers/` and 8 cascading unused internal exports
  (`smt-guards.js`, `domain/positional-facts.js`, `domain/product.js`), and
  locked both invariants permanently with iterative AST checks in
  `test/architecture-boundary.test.js`.

### D40. Complete Proxy integrity/Web/RegExp traps, well-known Symbol protocols, dynamic RegExp, `CookieStore` & `URLPattern`, and full `AnalysisContext` schema guards

- **Remaining Proxy MOP traps & target unwrapping (`builtins/object.js`, `builtins/web.js`, `builtins/string-regexp.js`, `transfer/construct.js`).**
  `Object.freeze` / `Object.seal` / `Object.preventExtensions` / `Reflect.preventExtensions`
  now dispatch Proxy `preventExtensions` traps (forwarding revoked-Proxy `TypeError`
  throws); `Object.isExtensible` / `Object.isSealed` / `Object.isFrozen` /
  `Reflect.isExtensible` dispatch Proxy `isExtensible` traps; `Reflect.deleteProperty`
  invokes Proxy `deleteProperty` traps even for dynamic/symbolic keys; `builtins/web.js`
  and `builtins/string-regexp.js` unwrap Proxy-wrapped live Web API cells (`URL`,
  `URLSearchParams`, `Headers`, `FormData`, `Request`, `Response`, `AbortController`,
  `AbortSignal`, `TrustedTypePolicy`) and `RegExp` instances (`exec`/`test`);
  `new Headers(init)` and `new URLSearchParams(init)` materialize Proxy and custom
  pair iterables via `materializeCustomIterable` (using `isArrayCell` so Proxy-wrapped
  Arrays never short-circuit on empty Proxy fields); and `new RegExp(pattern, flags)`
  allocates a live `RegExp` cell preserving `.source` / `.flags` taint on dynamic
  patterns (e.g. `new RegExp(RegExp.escape(tainted)).source`).
- **ECMA-262 well-known Symbol protocols (`builtins/string-regexp.js`, `builtins/array.js`, `transfer/interproc.js`).**
  `String.prototype.replace` / `replaceAll` / `match` / `matchAll` / `split` / `search`
  dispatch custom `[Symbol.replace]` / `[Symbol.match]` / `[Symbol.matchAll]` /
  `[Symbol.split]` / `[Symbol.search]` methods (including through Proxy `get` traps);
  `Array.prototype.concat` honours `[Symbol.isConcatSpreadable]` (both suppressing
  array spreading on `false` and spreading array-like objects/Proxies on `true`); and
  `Object.prototype.toString` reads `[Symbol.toStringTag]` (preserving concrete and
  tainted string tags).
- **Modern Web APIs (`default-typedb.js`).**
  Added `CookieStore` / `CookieListItem` (`cookieStore.get` / `getAll` with `cookie`
  source and `set` / `delete` invalidation), `URLPattern` / `URLPatternResult` /
  `URLPatternComponentResult` (`test()` and `exec()` preserving input taint across
  matched component `.groups`), and `History.props` (`length`, `scrollRestoration`,
  `state`).
- **Full-`src/` `AnalysisContext` & `IrBuilderContext` schema enforcement (`test/architecture-boundary.test.js`).**
  Extended the `ctx._*` schema guard from `src/generations.js`-only to all of `src/`
  and asserted zero unused declared `ctx._*` fields in both `src/pipeline/context.js`
  and `src/ir/ops.js#createIrContext`.

### D41. CSP static ES import & importmap `script-src`, Proxy descriptors, `Object.prototype` MOP, `NavigationHistoryEntry` & ECMA-402 `Intl`

- **CSP derivation for external ES imports & import maps (`consumers/csp-derive.js`).**
  `csp-derive` now consumes `trace.htmlResources.scripts` entries with
  `kind === 'es-import'` using `s.resolvedUrl || s.url`, so both direct static
  `import "https://..."` specifiers and bare specifiers mapped to remote URLs
  via `<script type="importmap">` contribute their origins to `script-src`.
- **Proxy property descriptors & `Object.prototype` MOP (`builtins/object.js`).**
  `definePropertyOnTarget` now reads `value` / `get` / `set` / `enumerable` /
  `writable` through Proxy `get` traps (and throws `TypeError` on revoked Proxy
  descriptors); `Object.create(proto, props)` and `Object.defineProperties(target, props)`
  read Proxy `props` maps through `enumerableOwnEntries`; and
  `Object.prototype.propertyIsEnumerable` + `Object.prototype.isPrototypeOf`
  now dispatch Proxy `getOwnPropertyDescriptor` and `getPrototypeOf` traps (with
  full prototype-chain traversal and `nonEnum` checks on ordinary objects).
- **`NavigationHistoryEntry` & ECMA-402 `Intl` (`default-typedb.js`, `domain/product.js`).**
  Added `NavigationHistoryEntry` (`url` as `'url'` source) on `Navigation.currentEntry` /
  `entries()`, plus `GlobalIntl` (`typeof Intl === 'object'`) and standard
  ECMA-402 formatters/segmenters (`ListFormat`, `DateTimeFormat`, `NumberFormat`,
  `Collator`, `PluralRules`, `RelativeTimeFormat`, `DisplayNames`, `Segmenter`)
  preserving reachable taint across `format` / `formatToParts` / `segment`.

### D42. `<link rel="modulepreload">` / preload CSP, `Array.prototype.lastIndexOf`, `Error.isError`, `Map`/`WeakMap` `getOrInsert`/`getOrInsertComputed` & zero dead local functions

- **Static HTML `<link>` CSP resource extraction (`src/pipeline/prepare.js`).**
  Added `<link rel="modulepreload" href="...">` (`script-src`) plus `<link rel="preload" as="fetch"|"worker"|"audio"|"video"|"track">` (`connect-src` / `worker-src` / `media-src`) to HTML directive scanning, matching dynamic DOM link rules in `consumers/csp-derive.js`.
- **Precision builtins (`builtins/array.js`, `builtins/core.js`, `builtins/collections.js`, `default-typedb.js`, `typedb-es-builtins.js`).**
  Implemented `Array.prototype.lastIndexOf` (concrete reverse search with `fromIndex` and hole skipping, symbolic SMT ITE formulas, and Proxy-wrapped Array support), ES2025 `Error.isError` (checking internal `[[ErrorData]]` without unwrapping Proxies, folding definite `true`/`false` branches), and `Map`/`WeakMap` `getOrInsert` + `getOrInsertComputed` (invoking the callback only when the key is not definitely present and persisting inserted values in the heap cell).
- **Zero dead local functions guard (`consumers/csp-derive.js`, `consumers/html-templates/accumulators.js`, `test/architecture-boundary.test.js`).**
  Removed the last two dead local functions (`isDefinitelyCallableValue`, `getSingleStringWrite`) and added a permanent iterative AST check in `test/architecture-boundary.test.js` forbidding dead module-level and factory-level `FunctionDeclaration`s across all of `src/` and `consumers/`.

### D43. `Blob`/`File`/`Response` `.bytes()` & `.arrayBuffer()`, `FileList` typing, `Object.defineProperty` on Arrays, `JSON.stringify` `PropertyList` & `TextEncoder.prototype.encodeInto`

- **Binary body readers & `FileList` typing (`builtins/array.js`, `builtins/web.js`, `construct.js`, `default-typedb.js`).**
  Modeled `Blob.prototype.bytes()` and `Blob.prototype.arrayBuffer()` directly on live `Blob`/`File` heap cells (returning live `Uint8Array` / `ArrayBuffer` cells carrying exact UTF-8 byte lengths, formulas, and content labels — eliminating false positives on `new Blob(['safe']).arrayBuffer()` and preserving true source labels on tainted blobs), propagated reachable heap taint from `TypedArray`/`ArrayBuffer` parts in `new Blob(parts)`, added `bytes` to `Blob`, `Response`, and `staticDataUrl` `Response` readers, and declared `files: { readType: 'FileList' }` on `HTMLInputElement` and `DataTransfer`.
- **ECMA-262 §10.4.2.1 Array exotic `[[DefineOwnProperty]]` (`builtins/object.js`).**
  `definePropertyOnTarget` now updates `.length` when defining an integer index `>= length` (respecting non-writable `length`), truncates elements/accessors/descriptor flags at indices `>= newLength` on `length` definition (including numeric strings), and clears stale `splitSource`/`splitSep` metadata across `Object.defineProperty`, `Object.defineProperties`, and `Reflect.defineProperty`.
- **ECMA-262 §25.5.2 `JSON.stringify` `PropertyList`, non-enumerable, and Symbol semantics (`builtins/core.js`).**
  Added `extractJsonReplacerWhitelist` (supporting exact concrete Arrays and Proxy-wrapped Arrays, falling back soundly whenever length or any element is symbolic) and `collectJsonReachableTaint`, threading `PropertyList` through `applyJsonStringifyHooks`, `serializeConcreteHeapJson`, and fallback reachability collection (leaving Array elements unfiltered while filtering non-Array objects and Proxy targets, and skipping non-enumerable and Symbol properties on plain objects when no `PropertyList` is active).
- **`TextEncoder.prototype.encodeInto` (`builtins/web.js`, `default-typedb.js`).**
  Propagates reachable taint from the encoded source string into both the destination `TypedArray` cell and its backing `ArrayBuffer`, and returns a `{ read, written }` object cell (computing exact UTF-16 code-unit / UTF-8 byte counts for concrete inputs).

### D44. `Blob`/`Headers` call snapshots, Stage A/C `EditTree` composition, `Reflect.construct` `newTarget`, `Cache`/`ReadableStream`, & `lastIndexOf` SMT/allowlists

- **Projected `Blob` bodies & branched `Headers` entries (`transfer/sinks.js`, `value-view.js`, `pipeline/finalize.js`, `consumers/fetch-trace.js`).**
  `snapshotCallArg` now snapshots `cell.meta.blobContent` onto a disjoint `blobContent` projection field (never polluting page-JS `props`), `ValueView.projectValue` projects it and exposes `ValueView.blobContent(v)`, `fetch-trace.js` reads `V.blobContent(bv)` instead of the non-existent `V.prop(bv, 'content')`, and `joinCallArgWithProps` + `joinSnappedValue` merge both `entries` and `blobContent` across branches so branched `Headers`/`FormData`/`URLSearchParams`/`Blob` arguments retain every branch's entries.
- **Complete bottom-up `EditTree` `compose` coverage (`consumers/dom-convert/security-rewrites.js`).**
  Added `compose` callbacks to all remaining Stage A security wrapper rewrites (Priority 1 dynamic/guarded `setAttribute`/`setAttributeNS`, navigation calls, URL assignments, and Priority 2/3 `setAttribute('style', ...)` with an `AST.isPureExpr` guard before concrete-style inlining), ensuring nested Stage C `innerHTML`/HTML-sink rewrites compose cleanly bottom-up without surviving raw sinks or `nested-in-rewritten-code` downgrades.
- **ECMA-262 §10.2.2 `Reflect.construct(target, args, newTarget)` (`transfer/construct.js`).**
  Separated constructor execution and private-slot installation (`target`) from `[[Prototype]]` / `classChain` / public prototype-method installation (`newTarget`), so `Reflect.construct(A, args, B)` exposes `B.prototype`, evaluates `instanceof B === true` and `instanceof A === false`, and handles both class and function `newTarget`s.
- **Cache API & Streams API typing (`default-typedb.js`).**
  Declared `Cache`, `Promise<Response>` / `Promise<Cache>` inner types on `CacheStorage`, `ReadableStream` `iteratesType: 'Uint8Array'` + label-preserving `getReader` / `pipeThrough` / `tee`, `ReadableStreamDefaultReader` / `ReadableStreamReadResult`, and global `TextEncoderStream` / `TextDecoderStream` / `CompressionStream` / `DecompressionStream` constructors.
- **`lastIndexOf` SMT presence lowering & collection allowlist refinement (`smt.js`, `transfer/operators.js`, `worklist/refine.js`, `default-typedb.js`).**
  Added `SMT.mkLastIndexOf` with `_lastIndexOfZero` (marked `incompatible: true` so non-presence position comparisons like `=== 2` remain soundly opaque while exact presence checks `=== -1` / `!== -1` / `< 0` / `>= 0` lower to `(not (str.contains h n))` / `(str.contains h n)`), and extended `worklist/refine.js` collection allowlist refinements to accept `Array.prototype.lastIndexOf` alongside `indexOf` while guarding against `any`/`widened` arrays.
- **Bridge cleanup (`analyzer/jsanalyze-bridge.js`).**
  Removed the unused backwards-compatibility `__traceTaint` global alias and dead `all` variable in `__buildAcceptSet`.

### D45. `String.replace` named capture groups, `URLSearchParams.size`, DOM attribute/`dataset` delete & sync, `ArrayBuffer` cross-view aliasing, & zero unresolved free identifiers

- **Zero unresolved free identifiers across `src/` + `consumers/` (`consumers/dom-convert/html-markup.js`, `test/architecture-boundary.test.js`).**
  Imported the missing `parse` binding in `html-markup.js` (previously throwing `ReferenceError` on every HTML page with inline `<script>` and silently degrading to a raw identifier regex that matched string literals/comments), and added a permanent AST scope guard in `test/architecture-boundary.test.js` (`AST.analyzeScopes(ast).unresolved`) prohibiting undeclared free identifiers across all of `src/` and `consumers/`.
- **ECMA-262 `String.prototype.replace` / `replaceAll` callback arity & named capture `groups` (`builtins/string-regexp.js`).**
  Replaced the hardcoded 4-argument callback invocation with exact ECMA-262 `(match, p1..pN, offset, string[, groups])` construction driven by `RX.captureGroups(patParsed.ast)` + per-capture `TF.factsFromRegexNode` taint facts and a live `groups` heap cell whenever named captures are present.
- **`URLSearchParams.prototype.size` (`construct.js`, `builtins/web.js`, `transfer/props.js`, `default-typedb.js`).**
  Declared `size: { readType: 'Number' }` on `URLSearchParams`, tracked exact pair counts (with SMT constants) and `meta.dupKeys` across `new URLSearchParams(...)`, `new URL(...).searchParams`, `.append()`, `.set()`, `.delete()`, and reset `.size` conservatively when `url.href` / `url.search` is mutated.
- **DOM `removeAttribute` / `delete el.dataset.x` & bidirectional attribute/`dataset` coherence (`transfer/cells.js`, `transfer/typedb-calls.js`, `transfer/props.js`, `transfer/sinks.js`, `default-typedb.js`).**
  Added `domStateDelete` on `removeAttribute` / `removeAttributeNS`, `getAttributeNS`, HTML-spec ASCII case-insensitive attribute normalization in `domStateField`, bidirectional `setAttribute` <-> `dataset` sync (`domCellSyncAttrWrite`, `domCellSyncDatasetWrite`), and `removeAttribute` / `delete el.dataset[k]` clearing (`domCellDeleteAttr`, `domCellDeleteDatasetKey`).
- **`ArrayBuffer` cross-view aliasing, `DataView`, & ES2025 `Uint8Array` base64/hex (`builtins/array.js`, `builtins/web.js`, `transfer/construct.js`, `transfer/props.js`).**
  Propagated writes from `TypedArray` numeric indices, `.set()`, `.fill()`, `.setFromBase64()`, `.setFromHex()`, `DataView.prototype.set*`, and `TextEncoder.prototype.encodeInto` into the backing `ArrayBuffer` cell's `meta.any` + `meta.writer` so sibling `TypedArray`/`DataView` views, `TextDecoder.decode(ab)`, `ArrayBuffer.prototype.slice`, and `toBase64`/`toHex` preserve taint without losing single-view element precision.

### D46. Declarative Shadow DOM & inert `<template>`, `<meta http-equiv="refresh">`, static CSP resources, `Object.toString`/`Arguments`, `ArrayBuffer.transfer`, & `for-of` `IteratorClose`

- **Declarative Shadow DOM, inert `<template>`, `<meta http-equiv="refresh">`, & static HTML CSP (`src/pipeline/prepare.js`, `consumers/csp-derive.js`, `consumers/dom-convert/html-markup.js`).**
  `collectHtmlResources` now skips `tok.ignored || tok.inert` (eliminating false-positive `'unsafe-inline'` on inert `<template>` while still inspecting live `<template shadowrootmode="open"|"closed">`) and collects `<picture><source srcset>`, `<link rel="preload" as="image" imagesrcset>`, `<link rel="preload" as="document"|"object"|"embed">`, and `<link rel="manifest">` (`manifest-src` in `csp-derive`). `dom-convert/html-markup.js` blocks dangerous `<meta http-equiv="refresh">` URLs and uses shadow-root-aware template stacks so Declarative Shadow DOM templates extract inline `<script>`/`<style>` in place and strip live `on*`/`javascript:`/`style` attributes.
- **ECMA-262 `Object.prototype.toString` & true `Arguments` cells (`transfer/interproc.js`, `transfer.js`, `transfer/construct.js`, `transfer/props.js`, `builtins/array.js`, `builtins/core.js`).**
  Completed `objectToStringTagSingle` for `Promise` (before promise unwrapping), `TypedArray`, `ArrayBuffer`/`SharedArrayBuffer`, `DataView`, `BigInt`, `Symbol`, `Arguments`, `Class`, `Proxy`, and live ES/Web heap cells; changed `applyGetArgs` to emit `kind: 'Arguments', typeName: 'Object', nonEnum: ['length']` (so `Array.isArray(arguments) === false`, `Object.prototype.toString.call(arguments) === '[object Arguments]'`, and `Object.keys(arguments)` skips `length`), and extended `arrayLikeView`, `expandSpreadArgs`, `Array.from`, and `Promise` combinators for `Arguments`/`TypedArray`.
- **ES2024 `ArrayBuffer` `transfer`/`transferToFixedLength`/`resize` & `TypedArray` `copyWithin`/`with`/`reverse`/`toReversed`/`sort`/`toSorted` (`builtins/array.js`).**
  Modeled buffer transfer (preserving `meta.any` + detaching source buffer to `byteLength: 0, detached: true`), buffer resize, and in-place/copying TypedArray mutations with backing-buffer propagation.
- **ECMA-262 §7.4.6 `for-of` `IteratorClose` & dead IR cleanup (`src/ir.js`, `src/ir/control-flow.js`, `src/transfer/eval-ops.js`, `src/transfer/cast.js`).**
  Preserved live `iterObj` in `meta.iteratorObj` during `forOfItems`, emitted `OP.CAST(closeIterator)` in `startAbruptUnwind`/`abruptStep` whenever `break`/`continue`/`return`/`throw` exits a `for-of` loop (interleaved with `using` disposal and `finally`), and removed four unreachable legacy `finishAbrupt*Step` handlers.

### D47. Heap `RegExp` `lastIndex`/`exec` soundness, `WebTransport`, `CookieStore` delivery/`cookieKey` PoCs, `URLSearchParams.toString()` facts, & empty-result string folding

- **Heap-allocated `new RegExp(dyn, flags)` `lastIndex` & `exec` soundness (`src/transfer/construct.js`, `src/transfer/builtins/string-regexp.js`, `src/default-typedb.js`).**
  Fixed three false negatives on dynamically constructed regexes: (1) `new RegExp(dyn, 'g'|'y')` previously left `fields.lastIndex` frozen at concrete `0` across `.test()`, `.exec()`, `String.prototype.match()`, and `String.prototype.replace()`/`replaceAll()`, unsoundly pruning reachable `r.lastIndex > 0` branches; (2) `RegExp.prototype.exec()` on dynamic regexes lacked `preservesLabelsFromArg: 0` and dropped argument taint; and (3) concrete flag booleans (`global`, `ignoreCase`, `multiline`, `dotAll`, `unicode`, `unicodeSets`, `sticky`, `hasIndices`) are now populated on heap `RegExp` cells and declared on `RegExp.props`.
- **`WebTransport` network-request modeling (`src/default-typedb.js`, `consumers/fetch-trace.js`).**
  Added `WebTransport`, `GlobalWebTransportCtor` (with `effect: { kind: 'network-request', transport: 'WebTransport', urlArg: 0 }`), `Window.props.WebTransport`, and global root `WebTransport` so both `csp-derive` (`connect-src`) and `fetch-trace` (`api: 'WebTransport'`) automatically discover `new WebTransport(url)` sites.
- **`CookieStore` delivery fix, per-cookie `cookieKey` attribution, & TypeDB-delivery coverage guard (`src/default-typedb.js`, `src/transfer/typedb-calls.js`, `src/transfer/props.js`, `src/transfer/sinks.js`, `consumers/taint-report.js`, `test/architecture-boundary.test.js`).**
  Fixed `CookieListItem`/`CookieStore` `delivery: 'document-cookie'` -> canonical `'cookie'`, propagated `cookieKey` (and `storageKey`) across `recordSourceDelivery`, `attributeTaintSources`, `CookieListItem` property reads (with distinct per-cookie SMT discriminators), and `taint-report.js#buildDirectBindings`, fixed stale `'GlobalFunction'` -> `'GlobalFunctionCtor'` in `taint-report.js`, and added a permanent AST guard in `test/architecture-boundary.test.js` asserting every TypeDB `delivery` code has an emitter in `consumers/taint-report.js`.
- **WHATWG `URLSearchParams.prototype.toString()` taint facts (`src/taint-facts.js`, `src/transfer/eval-ops.js`, `src/transfer/builtins/web.js`).**
  Added `URL_SEARCH_PARAMS_SET` (`[A-Za-z0-9_*-+.%&=]`) and `TF.NAMED_FACTS.urlSearchParams` and attached it to non-concrete tainted `URLSearchParams.toString()` outputs, eliminating false positives in HTML/attribute/URL sinks while keeping code (`eval`/`<script>`), CSS, event-handler, and post-`decodeURIComponent` flows reported.
- **Empty-result `String.prototype` folding & analyzer UI CSP sync (`src/transfer/builtins/string-regexp.js`, `analyzer/monaco-init.js`).**
  Folded mathematically guaranteed-empty calls (`repeat(0)`/`repeat()`, `slice(s, e)` with `e===0` or same-sign `s>=e`, `substring(a, b)` with equal clamped endpoints, `substr(s, len<=0)`) on non-concrete strings to untainted `""`, and updated `analyzer/monaco-init.js` to render `manifest-src` and any future array-valued CSP directives dynamically.

### D48. `HeapCell.nonConfig` & exact `delete` semantics, `URL` mutation precision, `padStart`/`padEnd` no-ops, `NavigateEvent`, `CSS.escape`/`Worklet`, & `Response.redirect`

- **`HeapCell.nonConfig` & exact `delete` boolean/throw semantics (`src/domain/heap.js`, `src/ir/expr.js`, `src/worklist/liveness.js`, `src/transfer/props.js`, `src/transfer/builtins/object.js`).**
  Added `HeapCell.nonConfig` across `definePropOnCell` (defaulting `configurable: false` on new properties per ECMA-262 and guarding invalid redefinitions of non-configurable properties), `buildDescriptorObj`, `Reflect.deleteProperty`, `joinObject`, and `objectCellLeq`. Replaced the hardcoded `OP.CONST true` after `OP.DELETE_PROP` / `OP.DELETE_INDEX` across all four IR emission sites with a `dest` register + `emitTryThrowCheck` (and `hoistedCaptureRegs` liveness for `deleteProperty` Proxy traps), fixing false negatives on `delete` of frozen/sealed/non-configurable properties, `deleteProperty` traps returning `false`, and strict-mode `delete` `TypeError` catches.
- **Strong `URL` component mutation & origin/scheme fact preservation (`src/transfer/props.js`).**
  Replaced weak-joining `writeHeapCell` on `URL` mutations with `replaceHeapCell(..., useWeak)` (fixing strong concrete updates like `u.pathname = '/b'`), folded concrete non-throwing `pathname`/`search`/`hash`/`username`/`password` mutations via `new URL`, and preserved `O` + `strPattern` prefix on `pathname`/`search`/`hash` mutations and `S` (scheme-only) on `host`/`hostname`/`port`/`username`/`password` mutations while leaving `u.protocol = tainted` unsanitized.
- **`String.prototype.padStart`/`padEnd` no-op precision (`src/transfer/builtins/string-regexp.js`, `src/default-typedb.js`).**
  Short-circuited no-op `padStart`/`padEnd` calls (`targetLength <= receiver.length` on concrete strings, `targetLength <= 0` on non-concrete strings, or `padString === ""`) without leaking `padArg` taint, and typed `Document.title` and standard read-only `Document` string/boolean properties.
- **`NavigateEvent`, `CSS` / `Worklet`, `Response.redirect`, & `HTMLAreaElement.protocol` (`src/default-typedb.js`, `src/taint-facts.js`).**
  Added `NavigateEvent`, `NavigationDestination`, `NavigationCurrentEntryChangeEvent` + `Navigation.eventTypes`; added `Worklet` (`addModule` `url-script` sink + `resource-load` `'script'` CSP effect), `GlobalCSS` (`paintWorklet`/`layoutWorklet`/`animationWorklet`, `escape` with CSS-only `TF.NAMED_FACTS.cssEscape` + `C_CSS` concat propagation, `supports`), and `AudioContext.audioWorklet`; added `navigation` sink on `Response.redirect`; and completed `HTMLAnchorElement` / `HTMLAreaElement` hyperlink properties (including `HTMLAreaElement.protocol`).

### D49. `HeapCell` must/may key presence & split-provenance lattice, web-pair/`Proxy` collection iterables, `WeakSet`, `charCodeAt` `@number`, `Object.is`, & `Symbol.for`/`keyFor`

- **Must/may key presence lattice (`src/domain/heap.js`, `src/domain/state.js`, `src/transfer/cells.js`, `src/transfer/props.js`, `src/transfer/eval-ops.js`, `src/transfer/builtins/{collections,web,core,object}.js`).**
  Previously, `objectCellLeq` treated absent own fields/entries as `bottom`, causing an empty cell `{}` to be wrongly subsumed by `{ k: 1 }` and pruning reachable `!m.has('k')`, `!('k' in o)`, `o.k === undefined`, `m.get('k') === undefined`, and `m.getOrInsert(...)` paths after conditional writes/deletes/clears. Added `HeapCell.maybeAbsentFields` (on non-DOM `Object`/`object`/`Array` cells; DOM caches tagged `isDomCell: true`) and `HeapCell.maybeAbsentEntries` (on `Map`/`WeakMap`/`WeakSet`/`URLSearchParams`/`Headers`/`FormData`) with exact join/subsumption lattice order, `tryMergeVariant` shape preservation, prototype/undefined fallback joining in `propLookupForVariant`, and guards across `evalObjectHasKey`, `Map`/`WeakMap`/`WeakSet`/`URLSearchParams`/`Headers`/`FormData` `.has`/`.get`/`.getOrInsert`/`.delete`/iterators, `Object.keys`/`values`/`entries`, `JSON.stringify`, and `URLSearchParams.toString()`. Also fixed `URLSearchParams.get`/`getAll` to read `meta.any` on dynamic-key writes, and fixed four `writeHeapCell`-over-mutated-cell bugs (`construct.js` class instance init, `props.js` accessor replacement and `splitSource`/`splitSep` invalidation on array writes, and `string-regexp.js` split metadata attach), plus enforced must-provenance intersection/order for `meta.splitSource`/`splitSep` in `joinObject` & `objectCellLeq`.
- **Web-pair/`Proxy`/`Generator`/`Set` iterables & `WeakSet` (`src/transfer/construct.js`, `src/transfer/cells.js`, `src/transfer/props.js`, `src/transfer/eval-ops.js`, `src/transfer/builtins/collections.js`, `src/transfer.js`).**
  Extended `new Map`/`new WeakMap`/`new Set`, `collectIterableItems`, `DEFAULT_ITERATOR_METHOD` (`[Symbol.iterator]`), and `materializeCustomIterable` Proxy target unwrapping to handle `URLSearchParams`, `Headers`, `FormData`, `Set`, `Generator`/`Iterator`, and `Proxy`-wrapped iterables/pair elements. Modeled `new WeakSet(iter?)` (`kind: 'WeakSet'`) and `WeakSet.prototype.{add,has,delete}` (keyed via `weakKeyForValue` with `maybeAbsentEntries` soundness and `TypeError` on primitive/registered-symbol `.add()`).
- **`charCodeAt`/`codePointAt` `@number` precision, `Object.is`, & `Symbol.for`/`keyFor`/`description` (`src/typedb-es-builtins.js`, `src/transfer/builtins/{object,core}.js`, `src/transfer/props.js`).**
  Annotated `String.prototype.{charCodeAt,codePointAt}` with `sanitizer: true, sanitizes: ['@number']` while keeping receiver taint labels so direct stringification (`String(h.charCodeAt(0))`) produces zero false positives while `String.fromCharCode`/`fromCodePoint` roundtrips remain tainted. Implemented ECMA-262 §7.2.10 `Object.is(a, b)` (exact `SameValue` + SMT equality preservation) and `Symbol.for(key)` / `Symbol.keyFor(sym)` / `Symbol.prototype.description` using a `'for:'` registry namespace disjoint from well-known symbols.

### D50. `meta-refresh` sink soundness, Symbol `assign`/spread/rest, `Set.delete`/dedup, `Map.size`/dynamic `delete`, `TypedArray.from`/`of`, concrete `sort`/`toSorted`, & `strPattern` `startsWith(pos)`

- **`HTMLMetaElement.content` (`meta-refresh`) soundness (`src/taint-facts.js`).**
  `meta-refresh` sinks (`m.content = "0;url=" + location.hash`) previously fell through `requiredClass` as plain `'url'` sinks, where the `"0;url="` prefix falsely triggered scheme-fixed `S`/`C_URL` suppression (`got=0 want=1`). Split `exploit === 'meta-refresh'` in `requiredClass` (requiring `charToken(':')`) and `isInertAtSink` (accepting only safe `http(s)://...` or relative-path prefixes after `url=` on `strPattern.prefix`), restoring detection of `"0;url=" + h` while preserving 0-FP precision on `"0;url=" + encodeURIComponent(h)` and `"0;url=https://example.com/" + h`.
- **Enumerable own Symbol copying (`src/transfer/alloc.js`, `src/transfer/builtins/object.js`).**
  Extended `readPlainCellOwnEntries`, `enumerableOwnEntries` (plain cells, transparent Proxies, and `ownKeys`/`getOwnPropertyDescriptor`/`get` traps), `applyObjectSpreadIntoFields`, `applyAlloc` (both spread and object rest destructuring), and `Object.assign` to copy enumerable own Symbol properties per ECMA-262 `CopyDataProperties` / `Object.assign`, closing three false negatives on `{ ...a }[sym]`, `Object.assign({}, a)[sym]`, and `const { x, ...rest } = a; rest[sym]`.
- **`Set.prototype.delete`, SameValueZero dedup, `Map.prototype.size`, & dynamic `delete`/weak `clear` soundness (`src/transfer/cells.js`, `src/transfer/construct.js`, `src/transfer/builtins/collections.js`, `src/transfer.js`).**
  Added shared `isConcretePrim`, `sameValueZero`, `dedupPushSetItem`, `computeSetSize`, and `computeMapSize` helpers in `transfer/cells.js`. Implemented `Set.prototype.delete(v)` (exact concrete primitive removal + reindexing with `SMT.mkConst` booleans, and sound widening preserving `meta.any` taint on dynamic/weak deletes), SameValueZero concrete primitive deduplication across `new Set` (with Unicode code-point string iteration), `Set.prototype.add`, and set-algebra results (computing sound `[max(1, concCount), len]` intervals when non-concrete elements may alias), exact/sound `Map.prototype.size` across `new Map`, `Map.groupBy`, `set`, `getOrInsert`/`getOrInsertComputed`, `delete`, and `clear` (omitted on `WeakMap`), dynamic-key `maybeAbsentEntries` marking in `Map.delete` and `WeakSet.delete`, untainted opaque `new Map` initialization soundness, and weak-receiver `replaceHeapCell` propagation in `Map.clear` and `Set.clear`.
- **`TypedArray.from`/`of`, concrete `Array.prototype.sort`/`toSorted`, & `strPattern` `startsWith(needle, pos)` (`src/default-typedb.js`, `src/transfer/builtins/array.js`, `src/transfer/builtins/string-regexp.js`).**
  Added static `from`/`of` signatures across all 11 `Global*ArrayCtor` TypeDB entries and implemented `TypedArray.from(source, mapFn?, thisArg?)` and `TypedArray.of(...items)` (plus exact plain array-like support and code-point string iteration in `Array.from`), allocating live `TypedArray` + backing `ArrayBuffer` cells preserving byte values and taint for `TextDecoder.decode`. Added exact ECMA-262 default UTF-16 lexicographic folding in `Array.prototype.sort` and `toSorted` for concrete primitive arrays without a comparator, and extended `strPattern` `startsWith` folding to support concrete numeric `position` arguments within the known prefix.

### D51. RegExp match metadata & stateful/non-global semantics, `Iterator` cell unification, sound array spreads, `split(sep, 0)`, `Array`/`TypedArray` throws & numeric sort, `nonEnumSymbols`, `normalize`, `Date.parse`/`UTC`, & `BigInt.asUintN`/`asIntN`

- **RegExp `match`/`exec`/`matchAll`/`replace`/`replaceAll` soundness & precision (`src/transfer/builtins/string-regexp.js`).**
  Populated `.index`, `.input`, and `/d` `.indices` (including `.indices.groups`) on concrete match result arrays, and `.index = interval(0, Infinity)` + `.input = strVal` on symbolic and cookie-extraction match results (closing FNs on `m.input` taint and FPs on `m.index`/`m.indices`). Guarded concrete folding against sticky non-global (`/y`) and tampered/`lastIndex`-mutated RegExps (recording stateful `test`/`exec` calls on `ctx._mutatedLastIndexRegexes`, kept distinct from method-tampering `ctx._tamperedReceivers`), enforced ECMA-262 `TypeError` throws on non-global `replaceAll` and `matchAll` (for both concrete and heap `RegExp` values), returned live `Iterator` cells (`kind: 'Iterator'`, `meta.genCursor: 0`) from `matchAll`, folded concrete `String.prototype.split(sep, 0)` (ToUint32 `=== 0`) to exact empty arrays, and folded concrete `String.prototype.normalize(form?)` (throwing `RangeError` on invalid forms).
- **`Iterator` cell unification & exact/sound array spreads (`src/transfer/cast.js`, `src/transfer/props.js`, `src/transfer/eval-ops.js`, `src/transfer/interproc.js`, `src/transfer/alloc.js`).**
  Fixed four `kind === 'Generator'` checks that omitted `kind === 'Iterator'` (`cast.js` widened `for..of`, `props.js` fallback index read, `eval-ops.js#materializeCustomIterable`, and `interproc.js#Object.prototype.toString`), restoring `for (const x of Iterator.from(...))` and custom iterables returning `.values()`/`matchAll()`. Updated array spread lowering in `transfer/alloc.js` to expand concrete string spreads by code point (`[..."abc"]`) and set `length = interval(0, Infinity)` + `meta.widened`/`meta.any` whenever any spread source is opaque, multi-variant, or non-exact (closing FNs on `[...opaque].length > 1`).
- **`Array`/`TypedArray` exception semantics & numeric `TypedArray.sort` (`src/transfer/builtins/array.js`).**
  Added ECMA-262 `TypeError` throws on empty `Array.prototype.reduce`/`reduceRight` without `initialValue`, `RangeError` throws on out-of-bounds concrete indices in `Array.prototype.with` and `TypedArray.prototype.with`, and exact ECMA-262 ascending numerical folding (`-0 < +0`, `NaN` last, and `BigInt` order) in `TypedArray.prototype.sort` and `toSorted`.
- **`HeapCell.nonEnumSymbols`, `Date.parse`/`UTC`, & `BigInt.asUintN`/`asIntN` (`src/domain/heap.js`, `src/transfer/props.js`, `src/transfer/alloc.js`, `src/transfer/builtins/{object,core}.js`, `src/default-typedb.js`).**
  Added `HeapCell.nonEnumSymbols` across `definePropOnCell`, `buildDescriptorObj`, `propertyIsEnumerable`, `readPlainCellOwnEntries`, `deletePropFromObjectCellResult`, `joinObject`, and `objectCellLeq` so non-enumerable Symbol descriptors are excluded by `Object.assign` and `{ ...o }`. Added concrete folding for `Date.parse`, `Date.UTC`, and `BigInt.asUintN`/`BigInt.asIntN` (with `GlobalBigInt.methods` in TypeDB and `RangeError` on negative/non-finite bit widths).

### D52. `URLSearchParams` sibling precision & 2-arg `has`/`delete`, `Headers`/`FormData` dynamic `delete` & `getAll` duplicates, exact `for..in` strings, & `Object.keys`/`values`/`entries`/`getOwnPropertyNames`

- **`URLSearchParams` precision & WHATWG 2-arg `has`/`delete` (`src/transfer/builtins/web.js`).**
  Removed spurious `meta.any` sibling-key pollution on concrete-key `URLSearchParams.set`/`append` (eliminating false positives when reading unrelated safe or missing keys), implemented WHATWG 2-argument `URLSearchParams.has(name, value?)` and `delete(name, value?)` (exact concrete match/mismatch, sound `maybeAbsentEntries` + widened `size` on dynamic/duplicate values, dynamic-key `delete` marking all existing entries in `maybeAbsentEntries`, and `ownerUrl` `href`/`search` invalidation on delete), honored `meta.dupKeys` in `getAll` (and on `append`/weak-`set` against tainted instances), allowed empty-string `""` keys, and handled dynamic-key `get`/`getAll` directly on live `URLSearchParams` heap cells.
- **`Headers` & `FormData` dynamic-key `delete` & `FormData.getAll` duplicates (`src/transfer/builtins/web.js`).**
  Marked existing entries in `maybeAbsentEntries` on dynamic-key `Headers.delete`/`FormData.delete` (closing FNs on `!h.has(...)` / `!fd.has(...)`), recorded `meta.dupKeys` on `FormData.append` for existing keys so `FormData.getAll` widens its result array length (closing FNs on `fd.getAll('k')[1]`), and deleted an unreachable dead `URLSearchParams.toString` branch inside the `Headers`/`FormData` block.
- **Exact `for..in` over concrete strings & `Object.keys`/`values`/`entries`/`getOwnPropertyNames` (`src/transfer/eval-ops.js`, `src/transfer/builtins/object.js`).**
  Updated `extractExactOwnObjectKeys` so short concrete strings (`<= 64` chars) unroll cleanly in `for..in` (instead of setting `isArray: true`), added ECMA-262 `TypeError` throws on `null`/`undefined` and exact primitive handling (empty `[]` for numbers/booleans/bigints, UTF-16 index arrays/chars/pairs + `'length'` for `getOwnPropertyNames` on concrete strings `<= 256` chars) in `Object.keys`/`values`/`entries`/`getOwnPropertyNames`, and treated untainted `meta.opaqueSource`/`meta.any`/`meta.computedWrite`/`meta.widened` cells as having unknown dynamic keys (`exactLen = null`), closing FNs on `Object.keys({ ...window.unk }).length > 0` and `o[window.k] = 1; Object.keys(o).length > 0`.

### D53. Unified engine HTML/dynamic-write CSP extraction, `fetch-trace` disjunct XHR, Web/JSON/codec semantics & `meta.computedWrite` propagation

- **Unified HTML5 & dynamic HTML write resource extraction (`src/html/serialize.js`, `src/index.js`, `src/pipeline/{prepare,finalize}.js`, `src/default-typedb.js`, `consumers/csp-derive.js`).**
  Added canonical WHATWG `parseSrcsetUrls` to `src/html/serialize.js` (exported on `api.html.parseSrcsetUrls`), upgraded `prepare.js#collectHtmlResources` to handle fragment vs document parsing (`isFragment`, nested `srcdoc`, `javascript:` URLs on `iframe`/`embed`/`object`/SVG `a`, SVG `<image>`/`<feimage>`, `<input type="image">`, and `<link rel="preload" as="sharedworker">`), and added `finalize.js#collectDynamicHtmlWriteResources` so concrete and dynamic `innerHTML`/`outerHTML`, `document.write`/`insertAdjacentHTML`/`setHTMLUnsafe`, and `iframe.srcdoc` writes populate `trace.htmlResources` (including `hasDynamicHtmlWrite`) directly in the engine. Added `GlobalAudioCtor` and `GlobalFontFaceCtor`/`FontFace` resource-load effects to `default-typedb.js` and removed both regex HTML scanning and raw-`calleeName` fallbacks from `consumers/csp-derive.js` (zero `HTML.tokenize` calls in consumers).
- **Disjunct XHR correlation & multi-variant builtin throw propagation (`consumers/fetch-trace.js`, `src/transfer/builtins.js`).**
  `fetch-trace.js` now correlates `XMLHttpRequest` `open`/`setRequestHeader`/`send` epochs across all `V.variants(c.thisArg)`, and `applyBuiltinMethodCall` propagates `threw`, `thrownValue`, and `mayThrow` when dispatching across multi-variant receivers.
- **Web API & core JS/codec soundness (`src/transfer/builtins/{web,core}.js`, `src/transfer/construct.js`).**
  Populated concrete `URL` `port`/`username`/`password`, added definite/possible `TypeError` throws on `new URL(...)`, `D.disjunct([urlRef, null])` on non-concrete `URL.parse(...)`, and `SMT.mkConst` on `URL.canParse(...)`; added non-concrete `mayThrow` on `AbortSignal.throwIfAborted` and widened-list checks on `AbortSignal.any`; attached nominal `TrustedHTML`/`TrustedScript`/`TrustedScriptURL` types and missing-callback `TypeError` throws in `TrustedTypePolicy` + disjunct-aware `trustedTypes.isHTML`/`isScript`/`isScriptURL`; honored `init` in `Response.json` and disjunct `init` in `new Request`/`new Response`; hardened `new Headers(init)` (case-insensitive merging, `nonEnum`, dynamic metadata, `maybeAbsentEntries`) and `new URLSearchParams(init)`; fixed `JSON.stringify` `PropertyList` prototype walking, `undefined`/function/Symbol returns, and `BigInt` throws; added definite `SyntaxError` throws in `JSON.parse(undefined|NaN|Infinity)`, exact UTF-16 surrogate checks + `URIError` in `encodeURI`/`encodeURIComponent`, `DOMException` on non-Latin1 `btoa`, and concrete `undefined`/`null`/`bigint`/`INTERVAL` folding in `Number.isNaN`/`isFinite`/`isInteger`/`isSafeInteger`.
- **End-to-end `meta.computedWrite` soundness (`src/transfer/props.js`, `src/transfer/alloc.js`, `src/transfer/builtins/{object,core}.js`).**
  Always record `meta.computedWrite` on dynamic plain-object writes (even on non-empty objects) and `meta.any` + widened `length` on dynamic array writes in `applySetIndex`; consult `meta.computedWrite` (respecting `restOmit`) on static property misses in `propLookupForVariant`; and propagate `computedWrite` across `enumerableOwnEntries`, object spread, object rest destructuring, `Object.assign`, and `JSON.stringify`.

### D54. Branch/allowlist refinement soundness, `dom-convert` HTML/srcdoc security fixes, `taint-report` frozen-PoC/trace purity & iterative `poc-oracle`

- **Branch, discriminated-union, and allowlist refinement soundness (`src/worklist/refine.js`).**
  Guarded `if (!cache[k])` memoization exclusion and discriminated-union narrowing (`if (x.type === lit)`) against `Proxy` cells, `getters`, `maybeAbsentFields`, `computedWrite`, and `widened` cells; guarded `extractExactConcreteCollectionValues` against `Proxy` cells (closing a false negative on `new Proxy(new Map(...))`), `getters`, custom Array prototypes, and non-concrete/opaque `Map.meta.keys`; included own and inherited `getters`/`setters` in `extractExactConcreteObjectKeys` and stopped `maybeAbsentFields` from shadowing inherited prototype keys; added `{ coerceToString: true }` to `refineByConcreteAllowlist` for JS property-key checks (`GET_INDEX`, `in`, `hasOwn`/`hasOwnProperty`) so numeric keys are never falsely pruned to `Bottom`; checked `builtinMethodTampered` on `indexOf`/`lastIndexOf` allowlist guards; passed `parsed.flags` into `RX.enumerateLanguage` in `isSafeUrlProtocolRegex`; and restricted `refineClosureCellIfRead` plain-object updates to definite non-widened own data properties (eliminating phantom own properties on `Object.create(...)` branches).
- **`dom-convert` HTML/JS security & WHATWG conformance (`consumers/dom-convert/{html-markup,runtime-helpers,security-rewrites}.js`).**
  Cleared inline fallback `<script>` bodies whenever an unsafe `src`/`href`/`xlink:href` attribute is stripped (preventing `<script src="javascript:alert(1)">alert(2)</script>` from promoting dead fallback text into live inline XSS), updated `extractMetaRefreshUrl` to parse WHATWG `;`, `,`, and whitespace delimiters (`content="0, url=javascript:..."`, `content="0 url=javascript:..."`), replaced duplicate `extractJsSchemeBody`/`decodeJsUrlBody` with canonical `api.html.javascriptUrlBody` (stripping `#fragment` cleanly), skipped inert `<template>` contents in `collectPageElements`, and blocked static `iframe.srcdoc = ...` property-set DOM mutations in `security-rewrites.js` consistently with `setAttribute("srcdoc")` and static HTML `srcdoc`.
- **`taint-report`, `poc-oracle`, & browser-bridge polish (`consumers/taint-report.js`, `consumers/poc-oracle.js`, `analyzer/jsanalyze-bridge.js`).**
  Made `taintReport.buildReproducer` safe on frozen `flow.poc` records, returned `enrichedTrace` when `options.includeTrace` is set, moved `queryParam` encoding into `DEFAULT_DELIVERY_EMITTERS['location-search']` so custom `deliveryEmitters` can override it, guarded `render()` `groupBy` and `emitters` against `Object.prototype` keys, forwarded `AbortSignal` to `baseReGuards` Z3 checks and through `analyzer/jsanalyze-bridge.js` (alongside `z3`), converted recursive `poc-oracle.js#nodeToSmt` and nested De Morgan `or` peeling to strictly iterative stacks, removed dead `AUTO_ERROR_TAGS`, and modeled `<script src onerror>` in `document.write` mode.

### D55. Operator/RegExp/BigInt/Symbol soundness, prototype & `ToPrimitive` precision, iteration/rest-spread/`WeakMap` semantics, & `try/catch` CFG throw edges

- **Operators, RegExp literal freshness, `BigInt`/`Symbol` throws, & numeric property keys (`src/transfer/operators.js`, `src/transfer/builtins/object.js`, `src/transfer/cells.js`, `src/transfer/primitives.js`).**
  Stopped folding `===`/`!==`/`==`/`!=`, `Object.is`, and `Map` key identity across shared concrete `RegExp` literal instances (each JS literal evaluation creates a fresh object); generalized `binOpThrowInfo` iteratively across `Disjunct`/`OneOf`/`Opaque` operands for `in` (recognizing concrete `RegExp` objects as non-throwing), `instanceof`, and `BigInt` mixed arithmetic / `>>>`; preserved unhandled non-throwing `ONE_OF` binary arms; tagged `BigInt` arithmetic results with `typeName: 'BigInt'` and added definite `TypeError` checks for `+`/`-`/`~` on `Symbol` and `+` on `BigInt`; extended `collectMapEntries` to decode `null`/`undefined`/`bigint`/`sym` keys; and updated `extractStringCandidates` to coerce all primitive `CONCRETE`/`ONE_OF` values via `String(x)` per ECMA-262 `ToPropertyKey`.
- **Prototype chains, Symbol keys, `in`/`hasOwn`/`for..in`/`instanceof`, & `ToPrimitive` (`src/transfer/eval-ops.js`).**
  Fixed `evalObjectHasKey` to include non-enumerable own properties (`{ includeNonEnum: true }`), check own/inherited Symbol properties and built-in prototypes instead of always returning `false`, honor `protoUnknown` and mutated `builtin:Object.prototype` properties, and suppress closed SMT disjunctions when built-in or unknown prototypes may match. Fixed `forInKeys` to bail on `protoUnknown` and include mutated built-in prototype keys. Hardened `evalProtoInstanceof` to unwrap `Proxy` (`getPrototypeOf` trap), match both class IDs and `<id>:proto` cells (`Object.create(Foo.prototype) instanceof Foo`), detect mutated/opaque `Fn.prototype`, and distinguish unknown external prototypes from lazy unallocated `:proto` cells. Updated `coerceObjectToPrimitive` to dispatch Proxy `get` traps, check user `toString`/`valueOf` overrides before built-in `Error`/`URL`/`URLSearchParams` fast paths, and coerce both exact nested-object arrays and widened dynamic-length arrays; generalized `==`/`!=` `ToPrimitive` coercion to all non-nullish primitive operand kinds.
- **Iteration, rest/spread, `{ __proto__ }`, widened `push`, & `WeakMap`/`WeakSet` (`src/transfer/cast.js`, `src/transfer/alloc.js`, `src/transfer/builtins/{array,collections}.js`).**
  Added `TypeError` throws on nullish iterables in `iterItems`/`forOfItems`, unified `forOfItems`/`iterItems`/multi-variant Array spread across `Disjunct` iterables, `URLSearchParams`/`FormData`/`Headers` pairs, `Set`/`Map`/`Generator`/`Iterator`/`Proxy`/custom iterables, numeric Array `getters`, and widened `for await` rejected Promises; preserved `meta.any` + `meta.widened` in widened `Array.prototype.push` and Array rest destructuring; distinguished `{ __proto__: expr }` (`protoUnknown` on opaque, no-op on primitives per Annex B.3.1) from shorthand/method `{ __proto__ }` own properties; and enforced ECMA-262 `WeakMap`/`WeakSet` invalid-key `TypeError`s while allowing concrete non-null objects like `RegExp`.
- **Complete `try/catch` CFG throw edges (`src/ir/ops.js`, `src/ir/control-flow.js`, `src/ir/expr.js`).**
  Expanded `instrMayThrowAtRuntime` to cover unary `+`/`-`/`~`, throwing `OP.CAST` kinds (`await`, `forOfItems`, `forInKeys`, `iterItems`, `withScope`, `closeIterator`), spread/rest `OP.ALLOC`, and coercing relational/equality `OP.BIN_OP`s, and added missing `emitTryThrowCheck` flushes before `BRANCH`/`JUMP` transitions in `while`/`for`/`do-while`/`for-in`/`for-of`/`switch`, ternary/logical/optional-chain merges, numeric updates, and `with` lookups.

### D56. SMT/Z3 & `NaN` soundness, `js.urlHref`/WHATWG URLs, SVG/meta sinks, dynamic Web-pair keys, class fields & `[[HomeObject]]` `super`, widened spread tails, built-in ctors, & zero synthetic `state.regs`

- **SMT/Z3 formula & IEEE-754 `NaN` soundness (`src/smt.js`, `src/transfer/operators.js`, `src/worklist/refine.js`).**
  Fixed `mkReplaceAll` concrete empty-needle expansion (`"ab".replaceAll("", "X") === "XaXbX"`) and marked symbolic/empty-needle `str.replace_all` incompatible; guarded `pathForbidsPayloadSubstr`'s `toLowerCase` shortcut against Greek sigma (`Σ`/`ς`/`σ`); required provable integer operands (`isGuaranteedIntValue`) before emitting SMT `Int` arithmetic/ordering (`+`/`-`/`*`/`<`/`<=`/`>`/`>=`) so floats (`0 < x && x < 1`, `x * 2 === 1`) and `NaN` trichotomy (`!(x < 0) && !(x >= 0)`) are never falsely refuted; required matching primitive types (`sameExactPrimitiveType`) for loose `==`/`!=` and non-NaN operands (`isGuaranteedNonNaN`) for strict `===`/`!==`; required `isStringSide` on `replace` first args so untyped RegExp operands aren't coerced to String; and refined strict self-inequality (`x !== x` or identical SMT symbol) to `Concrete(NaN)` with `TF.NUM_ATOM` in `worklist/refine.js` so `if (x !== x) eval(location.hash)` stays sound while `if (a !== e.data) innerHTML = a` remains precisely inert.
- **`js.urlHref`, WHATWG URL backslash resolution, SVG `<script href>`, & meta refresh (`src/smt.js`, `src/smt-guards.js`, `src/z3.js`, `src/transfer/builtins/web.js`, `src/default-typedb.js`, `src/taint-facts.js`).**
  Modeled `URL.href` as `(js.urlHref resolvedF)` — unconstrained in refutation mode (preventing false refutation of `u.href !== raw` and case/trailing-slash/backslash normalization) while asserting canonical fixed-point `(= |__uhref_k| inner)` in witness synthesis (falling back to `unknown` rather than false `unsat`); handled WHATWG backslash protocol/root-relative resolution (`/\`, `\/`, `\\`, `\`) in `new URL(rel, base)` and tightened `safePrefixScheme` and `SAFE_META_REFRESH_PREFIX_RE` to exclude C0/whitespace (`\x00-\x20`); and added `href` / `xlink:href` (`url-script`) to `HTMLScriptElement.props` so SVG `<script href>` / `<script xlink:href>` enforce origin-sensitive `url-script` checks.
- **Dynamic Web-pair keys, `.forEach` `thisArg`, class fields & `[[HomeObject]]` `super` (`src/transfer/builtins/web.js`, `src/transfer/{alloc,cast,eval-ops,props,interproc}.js`, `src/ir/{classes-modules,expr}.js`).**
  Recorded `meta.keys` on dynamic-key `URLSearchParams`/`Headers`/`FormData` writes and constructors and propagated `meta.keys` across `.keys()`, `.entries()`, `.forEach()`, `.toString()`, `for..of`, spread, and dynamic indexing; honored `.forEach(cb, thisArg)` across `Array`/`Map`/`Set`/`NodeList`/Web-pair collections; marked class instance/static field initializers with `isDefineField: true` so `writePropCore` defines own data properties (clearing shadowed own accessors instead of invoking inherited setters); and bound a `ClosureCell` `[[HomeObject]]` box for object-literal methods/accessors that reference `super` so `super` resolves via `HomeObject.__proto__` rather than `this.__proto__`.
- **Widened spread tails, built-in constructor validation, & zero synthetic `state.regs` (`src/transfer/{construct,transfer,interproc,props,selectors}.js`, `src/transfer/builtins/{core,object}.js`).**
  Split `applyConstructValue(...) -> { state, value }` out of `applyConstructCore` and eliminated the last two synthetic `state.regs` slots (`%builtinBase:*` in `adoptBuiltinInstance` and `%entry:*` in `registerEntryClass`) while preserving `nonEnumSymbols`/`protos`/`protoUnknown`/`maybeAbsent*` in `adoptBuiltinInstance`. Attached WeakMap spread-tail metadata (`withSpreadTail`/`getSpreadTail`) in `expandSpreadArgs` (supporting Unicode code-point string spreads, Web-pair stores, numeric Array getters, mixed-length Disjuncts, nullish/primitive `TypeError`s, and `{ arrayLike: true }` for `Function.prototype.apply`/`Reflect.apply`/`Reflect.construct`) and consumed it across formal-parameter binding, `allocRestArray`, `applyGetArgs` (`Arguments` `meta.any` + `Interval` length), `unwrapBoundCall`, and `Function.prototype.call`. Added ECMA-262 constructor validation/throws across `ArrayBuffer`/`SharedArrayBuffer`, `TypedArray`, `DataView`, `Array` (1-arg length vs non-numeric precision), `Map`/`WeakMap`/`Set`/`WeakSet` (using `weakKeyForValue` and allowing concrete `RegExp` weak keys), and `RegExp` (validating via `src/regex.js` in `selectors.js` and recording `SyntaxError` via `addPendingThrown` + `markMayThrow`).

### D57. Crash & XSS sanitizer-bypass fixes, HTML5/mXSS & `parseSrcsetUrls`, `dom-convert`/`html-templates` security, CSP & `fetch-trace` soundness, & Analyzer UI hardening

- **Uncaught crash & XSS sanitizer-bypass fixes (`src/transfer/builtins/{core,string-regexp,array}.js`, `src/transfer/props.js`, `src/{lex,parse,regex}.js`).**
  Guarded `isNaN`/`isFinite`/`parseInt`/`parseFloat`/`Number` against `BigInt`/`Symbol` coercions (returning definite `TypeError` instead of crashing the catch-free worklist on `isNaN(1n)`/`isFinite(1n)` or folding `parseInt("10", 10n)`); made `tryParse` strictly non-throwing on malformed RegExp literals by passing `compileRegExp: false, validateRegExp: true` validated catch-free via `src/regex.js` (distinguishing definite ASCII invalid group names like `/(?<)/` from unsupported non-ASCII/escaped names); preserved capturing-group counts and named groups through `singleCharSetOf` so Branch B `replace(/([<>&"'])/g, cb)` passes exact capture args and null-proto `groups` (closing a sanitizer bypass where `offset` was passed as `p1`) and iterates UTF-16 code units for non-`/u` regexes; and invalidated `meta.splitSource`/`meta.splitSep` across all Array mutations (`push`, `pop`, `shift`, `unshift`, `reverse`, dynamic `applySetIndex`, `deletePropFromObjectCellResult`, and dynamic `applyDeleteIndex`), closing a `split`/`push`/`join` XSS sanitizer bypass.
- **HTML5 serializer mXSS sync & WHATWG `parseSrcsetUrls` (`src/html/serialize.js`).**
  Synchronized `tagMatchesSource` (symmetric `wantSelf !== !!tag.selfClosing`), `writeStartTag` (`tok.type === TOK_SELF || !!tok.selfClosing`), and the shadow `TreeBuilder` so foreign `<svg><style/>` self-closing syntax can never desync; and implemented exact WHATWG HTML §4.8.4.3.6 `parseSrcsetUrls` with ASCII-only whitespace (including `\f`, excluding NBSP `\u00A0`) and the parenthesized-descriptor state machine.
- **`dom-convert` & `html-templates` security and soundness (`consumers/dom-convert/*`, `consumers/html-templates/*`).**
  Replaced manual `advanceNsStack`/`svgDepth` tracking in `html-markup.js` and `dom-convert.js` with the HTML5 tree builder's `tok.ns` and `tok.inert` (catching foreign-content breakouts like `<svg><meta http-equiv="refresh" ...></svg>` and `<svg><p><script>...</script></svg>`); skipped inert `<template>` and foreign `<svg>/<math>` anchors for injected handler and early-recorder `<script>` tags; CSS-escaped `[data-handler=...]` selectors; moved `event`/`__r` outside the `with (document) { with (this.form || {}) { with (this) ... } }` chain in `inlineHandlerLines` by returning the closure from an IIFE; added `srcset`/`poster`/`ping`/`background` URL validation and SVG `<animate>`/`<set>`/`<animateTransform>` attribute guards across static HTML, `security-rewrites.js`, `__jsaHtml`, `__jsaSetAttr`, and `emitAccumOuter`; added `+=` compound-assignment handling in `security-rewrites.js`; handled `<template>.content`, `wrapTbody`, hoisted receiver for assumed `<tbody>`, `parenthesizeForSlot(..., 'member')`, null-coercion on hoisted temps, MathML integration points + foreign namespace context in `parseInChain`, outer-scope `var` reference checks via `fc.scopes`, strict `parseOuterWrapperPair` across all loop accumulators, `parseReduceCall` default-param `acc` guards, conditional hoisted `var` dominance checks, and numeric-key checks on `staticArrayElements`.
- **CSP derivation, `fetch-trace`, & Analyzer UI hardening (`src/{default-typedb,pipeline/prepare}.js`, `consumers/{csp-derive,fetch-trace}.js`, `analyzer/{monaco-init,jsanalyze-bridge}.js`).**
  Added `WebAssembly` (`'wasm-unsafe-eval'`), `SVGUseElement` (`img-src`), `<a/area ping>` (`connect-src`), DOM `input.src` (`img-src`), `<link preload>` `audioworklet`/`paintworklet`/`serviceworker`/`iframe`/dynamic `as`, CSS `image-set(...)` / `filter` / `clip-path`, and sound dynamic CSS origin widening across `style.textContent`, `replaceSync("body { " + css + " }")`, `style.cssText`, `setAttribute('style')`, and `appendChild(createTextNode(...))`. Updated `fetch-trace.js` to report `<dynamic>` HTTP methods instead of `'GET'`, strip `#fragment` before searching `?` in `extractQueryKeys`, let explicit `{ headers: {} }` clear inherited `Request.headers`, and merge mutually exclusive XHR `setRequestHeader` branches with ` | `. Hardened `analyzer/monaco-init.js#buildCurlCommand` to use `--form-string` (blocking `-F` `@`/`<` local file reads), `--` before URLs (blocking leading-`-` option injection), skip `WebTransport`, and handle disjunct methods/URLs; preserved pre-bundle edits, refreshed active output files on re-analysis, excluded `warnings` from CSP tab counts, fixed `commitNewFile` backslash order and `.css` comments, handled null `sink.prop`, and forwarded `z3` + rethrew `AbortError` in `analyzer/jsanalyze-bridge.js`.

### D58. Builtins soundness sweep & `witnessOnly` under-approximate SMT formulas

- **String & RegExp soundness (`src/transfer/builtins/string-regexp.js`, `src/transfer/props.js`).**
  Hardened Symbol protocol dispatch (`Symbol.replace`/`match`/`split`/`search`) across `Disjunct`s and closures, `concreteToString` for `RegExp`/`Symbol`, `String.prototype.at(NaN)` (coerced to `0`), `padStart`/`padEnd`/`slice`/`substr` argument coercion before short-circuits, `split(sep, 0)`/`split(sep, -1)` and `maybeAbsentFields` on symbolic `split` pieces `1..N-1` (paired with `props.js#lookupAfterOwn(skipOwnNumericSummary)` so absent own indices on non-widened arrays fall through cleanly to `undefined` without smearing unrelated indices), anchored-prefix non-matching `replace` coercion and `/iu`/`/iv` Unicode case folding, `replace(pat, cb)` optional capture groups + converging fixpoint + return coercion, `String.raw` coercion, and `document.cookie.match(/.../g)` global-flag guards.
- **Array & TypedArray soundness (`src/transfer/builtins/array.js`).**
  Fixed `NaN` index normalization across `ArrayBuffer`/`TypedArray`/`Array`, `TypedArray.fill`/`sort`/`toSorted`/`with`, `Array.prototype.join`/`toString` coercion & reachable heap taint, `concat` `Symbol.isConcatSpreadable` + disjuncts + holes, `slice`/`splice`/`copyWithin`/`flat` sparse holes & depth, `sort`/`toSorted` non-callable `TypeError` + comparator state reload, `forEach`..`every`/`reduce`/`reduceRight` non-callable throws + sparse holes on `find*` + short-circuit + converging fixpoint on imprecise/opaque iterators, `includes`/`indexOf`/`lastIndexOf` `maybeAbsentFields` & `lastIndexOf(x, undefined)`, `Array.isArray` without promise unwrapping + `Array.prototype`, and `Array.from`/`fromAsync` nullish/non-callable checks + rejecting all `fromAsync` errors.
- **Core, `structuredClone`, `Promise`, `Object`/`Reflect`, & `Map.groupBy` soundness (`src/transfer/builtins/{core,object,collections}.js`, `src/transfer/operators.js`).**
  Upgraded `deepCloneValue` to an iterative async `structuredClone` that throws `DOMException` on non-cloneable values (`Closure`/`BoundMethod`/`Symbol`/`Proxy`/`WeakMap`/`WeakSet`/`Promise`/`Generator`), skips non-enumerables, invokes own enumerable getters, and strips integrity/prototype/accessor metadata; enforced `coerceToStringArg` and WebIDL 0-arg `TypeError` on `atob`/`btoa`/`decodeURI*`/`encodeURI*`/`Symbol.for`; wired `JSON.stringify` definite/may throw hooks and `JSON.parse` coercion + `-0` normalization; fixed `Math.*` `isInt` arg position and `operators.js` `D.interval` `assumptionIds` arg position; fixed `Promise.prototype.finally` rejection propagation, `Promise.try` non-callable rejection & thenable adoption, and `Promise.all`/`allSettled`/`race`/`any` (including `AggregateError.errors` and `_promiseBox.rejected`). Hardened `Object.assign`/`keys`/`values`/`entries`/`getOwnPropertyNames`/`fromEntries`/`getPrototypeOf`/`setPrototypeOf`/`create`/`defineProperty`/`defineProperties`/`freeze`/`seal`/`preventExtensions`/`isFrozen`/`isSealed`/`isExtensible`/`groupBy`, `Map.groupBy`, `propertyIsEnumerable`/`isPrototypeOf`, and `Reflect.*` (non-object `TypeError`, user classes in `Reflect.construct`, Proxy trap truthiness, and `reflectMode` boolean returns).
- **`witnessOnly` under-approximate SMT formulas (`src/smt.js`, `src/worklist.js`, `src/z3.js`, `src/transfer/sinks.js`, `src/domain/{product,value}.js`, `src/transfer/builtins/array.js`, `consumers/taint-report.js`).**
  Added `SMT.mkWitnessOnly(f)` with automatic `witnessOnly` propagation across all SMT constructors. Witness-only formulas (attached to 1-element witnesses of unknown-length `Array.prototype.join`, `reduce`, and `forEach`-mutated `ClosureCell`/object fields after fixpoint convergence) remain usable by `taint-report` for exact browser-executable PoC synthesis, while `worklist.js` `BRANCH`, `z3.js#checkPathSat`, `sinks.js#isFromTrustedOrigin`, and `taint-report.js` infeasibility verdicts strictly refuse to prune branches, prove origin trust, or declare flows infeasible from a `witnessOnly` formula.

### D59. Analysis-cost precision: singleton keys & identity, for-in allocation separation, summary recency, short-circuit operand soundness, & cooperative abort

Driven by a real page (jQuery 4.1 + `$.ajax` click handler): every change below is a precision or soundness fix that also removes spurious analysis work; none is a cap.

- **Singleton keys & identity (`src/domain/{product,value,heap}.js`, `src/transfer/{eval-ops,operators,props}.js`).**
  `freshRandom` / `freshExpando` facets mark strings built from a fresh unknown (`'x' + Math.random()`, jQuery's `expando`); a write under such a key records a must-meta `sk:<id>` so the matching read is exact, `delete el[k]` / `delete el.prop` on a DOM cell clears the overlapping `sk:*` entries, and `singletonKeyId` survives `+` only for `freshExpando` results. Allocation-site singletons compare by identity (`e === np`). `numericKeyCouldMatchProp` lets a numeric dynamic key (Interval / Opaque Number / concrete) read numeric-string fields.
- **Exact for-in allocation separation (`src/worklist.js`, `src/transfer/{primitives,interproc,construct,frame-env}.js`, `src/pipeline/context.js`).**
  Inside the innermost exact for-in loop (`KEY_LIST` with concrete index) the current key qualifies object-literal allocation sites (`O:a:<site>#k:<key>`) and interprocedural cache keys (`|fk=<key>`), one call deep: callees and callbacks reset `_activeForInKey` (a `FRAME_ENV_KEYS` slot). A deep `extend(true, ...)` clone therefore keeps per-key sub-objects apart instead of joining every nested object into one `Disjunct`. A `Disjunct` whose variants share an identical exact key list iterates those keys exactly.
- **Summary recency (`src/domain/heap.js`, `src/transfer/{cells,alloc,construct}.js`, `src/worklist/refine.js`).**
  A cell re-allocated at the same site (non-strong rejoin, reused constructor cell, weak replace) is marked `isSummary`; `joinObject` propagates it and `objectCellLeq` orders summary above non-summary. `refineOwnFieldPresenceByTruthiness` narrows `if (o.f)` / `if (a[0])` (field value, `maybeAbsentFields`, Array `OneOf` lengths) only on non-summary plain Objects/Arrays.
- **Arrays (`src/transfer/{cells,builtins/array,builtins/object}.js`).**
  `inspectArrayCell` / `Object.fromEntries` count only canonical array indices as elements (an expando like `delegateCount` is not an element). `shift` / `slice(s)` keep exact `maybeAbsentFields` and stay exact over bounded `OneOf` lengths.
- **Short-circuit operand soundness (`src/worklist/refine.js`).**
  Truthiness narrowing now covers `OneOf` / `Disjunct` / typed Opaque condition registers. The operand registers of a short-circuit PHI are path-specific — liveness drops the `lhs` of `a && b` on the rhs path — so their joined value at the join does not describe the rhs paths; operand sub-refinements (`sub`) never narrow a register to Bottom. Infeasibility is decided by the PHI register itself. (Without this, `if (a == 4 && b == 200)` inside a function refuted its true edge.)
- **SMT, liveness & platform defaults (`src/smt.js`, `src/worklist/liveness.js`, `src/transfer/construct.js`, `src/default-typedb.js`).**
  `SMT.mkOr` folds `P ∨ ¬P` to `true`, so complementary branches re-join without a tautological path condition. `computeSingleUseReadRegs` allows `tryMergeVariantStates` to merge single-use property-read object receivers into a `Disjunct`. `new XMLHttpRequest()` starts with `responseType: ''`, `withCredentials: false`, `timeout: 0`; Document invariants (`parentNode: null`, `defaultView`) are modelled.
- **Cooperative abort (`src/pipeline/context.js`, `src/worklist.js`).**
  Every engine `await` resolves through the microtask queue, so a timer-driven abort (`AbortSignal.timeout(ms)`) could not run until the analysis finished. With a signal supplied, the worklist yields to the macrotask queue every `ABORT_YIELD_INTERVAL_MS` of wall-clock time (`abortYieldDue` / `yieldForAbort`); scheduling granularity only, never a change in what is analysed.

### D60. Soundness hardening of D59 mechanisms

- **Constructor shape-splitting & `writtenHeapKeys` `overlaysDelta` fixes (`src/transfer/construct.js`, `src/transfer/interproc.js`, `src/transfer/eval-ops.js`).**
  Iterated `D.overlaysDelta(...).keys` (a `Set`, not an array) in both `construct.js` escape detection (preventing deletion of escaped `this` heap cells) and `interproc.js` cache-hit singleton invalidation; fixed `D.joinObject(prev, c, null, null, { typeDB: ctx.typeDB })` argument positions; and threaded `cap.envCellIds` through `eval-ops.js` and `interproc.js#nextEnvCells`.
- **Complete dynamic DOM/expando write tracking (`src/transfer/props.js`, `src/transfer/builtins/object.js`, `src/pipeline/context.js`).**
  Extracted `recordDynamicOpaqueWrite` (storing untracked non-`domCell` dynamic writes monotonically in `state.heap` under `'dom:__untracked_writes__'` instead of side-tables on `ctx`), guarded the `sk:` fast-path against untracked alias writes, and wired `Object.defineProperty`, `Reflect.defineProperty`, `Reflect.set`, and `Object.assign` on dynamic/DOM targets so `window[expando]` / `el[expando]` reads stay sound.
- **Accessor-safe `usedSlotKeys`, prototype-safe `readExactVariantProp`, `-0` truthiness & summary Array mutators (`src/transfer/effects.js`, `src/transfer/interproc.js`, `src/transfer/alloc.js`, `src/worklist/refine.js`, `src/domain/value.js`, `src/transfer/builtins/array.js`, `src/smt.js`).**
  Tracked `eff.accessesProps` and installed getter/setter/Proxy closure slot keys (`noteAccessorClosures`) so property-reading helpers preserve live outer lexical slots across getters and summary cache keys; guarded `readExactVariantProp` against non-plain `c.kind` (`Array`/built-ins) and mutated `builtin:Object.prototype`; distinguished `-0` in `canonKey`, `refineEq`, and `FALSY_NUMBERS`/`FALSY_PRIMITIVES`; used `weak || !!cell.isSummary` across in-place `Array.prototype` mutators (`push`/`pop`/`shift`/`unshift`/`reverse`/`splice`/`fill`/`sort`/`copyWithin`); and preserved `witnessOnly` on empty `SMT.mkOr`.

### D61. `Opaque('Function').call`/`.apply` `thisArg` isolation, 0-param callback deduplication & non-callback global effect precision

- **Prevent `thisArg` from escaping as an opaque callback (`src/transfer/builtins/core.js`, `src/transfer.js`, `src/transfer/interproc.js`).**
  Previously `isCallableValue` returned `false` for `Opaque(typeName: 'Function')`, causing `l.call(e, cb1, cb2)` (jQuery `Deferred.then`'s thenable probe) to fall through to the unresolved-call fallback and register `effectiveArgs[0]` (`e`, i.e., `jQuery` itself) as an `opaqueFallback` callback — invoking `jQuery(OPAQUE, OPAQUE)` across the entire library. `handleFunctionAndPromise` now handles `.call`/`.apply`/`.bind` on `Opaque('Function')` receivers, `invokeCalleeValue` walks only true callback arguments (`effArgs`, never `effThis`), and `applyCall`'s unresolved `.call`/`.apply` fallback starts scanning callback arguments at index `1`.
- **Exact 0-parameter callback deduplication & non-callback global effects (`src/transfer/interproc.js`, `src/transfer/effects.js`).**
  Callbacks with 0 formal parameters, no `restParam`, no `OP.GET_ARGS`, and no `firstParamValue`/`extraArgs`/`promiseBox` (such as jQuery's `o.onabort = o.onerror = o.ontimeout = t("error")`) deduplicate exact capture/path/binding matches across event names instead of walking identical closures 3× per fixpoint round. `effects.js` recognizes non-callback static global built-ins (`Object.defineProperty`, `Array.isArray`, `Math.*`, `Number.*`, `Date.*`, guarded by `!setGlobalNames.has(...)`) so setters like jQuery's `T.event.addProp` do not trigger `_accessorSlotKeysWildcard`.

### D62. Read-footprint summary & callback caching, write-only `builtinProtoTouched`, & hot-path V8 optimizations

- **Per-summary & per-callback heap read-footprint tracking (`src/domain/{hamt,state}.js`, `src/domain.js`, `src/generations.js`, `src/transfer/interproc.js`, `src/pipeline/schedule.js`).**
  Added per-overlay `_readLog` instrumentation (`overlayWithReadLog` / `overlayWithoutReadLog` / `overlayGetRaw`, zero global state) that records the exact set of heap keys read by a callee or callback walk. `invokeUserFunction` caches summaries under `'fp='` read-footprint buckets inside `calleeFn._summaryCache` (matching across unrelated heap mutations whenever every read/written key still points to the identical frozen `HeapCell`, and patching `writtenPatch` / `deletedKeys` directly onto the caller's heap). `schedule.js` skips re-walking callbacks whose read footprint and epochs are unchanged, and `walkCallback` widens re-registered callback captures on `iter > 1` (`ctx._callbackFixpointWidening`) while only flagging `_dirty` on actual lattice growth.
- **Write-only `_builtinProtoTouched` & non-widening summary preservation (`src/transfer/builtins/{object,array}.js`, `src/transfer/props.js`, `src/domain/heap.js`).**
  Stopped read-only `Object.getPrototypeOf` and `Ctor.prototype` lookups from setting `ctx._builtinProtoTouched = true` (setting it only on actual writes to `builtin:*` cells), restoring `pureCacheKey` hits across libraries that never mutate built-in prototypes; removed spurious `|| isWidening` from `joinObject`'s `isSummary` propagation so single-allocation arrays mutated in loops aren't falsely treated as multi-instance summary cells; and kept `push`/`unshift` on `exactLen !== null` summary cells exact-joined rather than prematurely widening to `Interval(0, Infinity)`.
- **V8 hot-path eliminations (`src/transfer/sinks.js`, `src/domain/value.js`, `src/smt.js`, `src/pipeline/context.js`).**
  Fast-pathed `recordCallSite` argument/receiver joining with `===` and `D.leq` before `D.join` (bypassing `joinCallArgWithProps` when no heap snapshot exists); deduplicated `ctx.domMutations` (keyed by site, category, targetType, kind, and concrete `args[0]`) and `ctx.stringLiterals`; WeakMap-memoized `variantKey` and eliminated redundant `variantKey` recomputation inside `disjunct`'s `sort()`; avoided allocating `new Map()` inside `leq`/`join` for non-closure `Disjunct`s; and pre-interned immutable constant formulas in `SMT.mkConst`.

### D63. Full convergence & precision on real-world jQuery 4.1.0 AJAX pages and `dom-convert` trace coordinate remapping

- **Complete browser HTML UMD global precision (`src/pipeline/prepare.js`, `src/transfer.js`).**
  Tracks `htmlDomIndex.isHtmlDocument` and `hasUnloadedExternalScripts` during preparation; when analyzing a complete browser HTML document with all external scripts loaded, undeclared `module` / `exports` / `define` resolve to `undefined` instead of opaque `Top` globals, eliminating dead CommonJS/AMD UMD branches (halving jQuery 4.1.0 boot time).
- **`dom-convert` trace coordinate remapping (`consumers/dom-convert/html-markup.js`, `consumers/dom-convert.js`).**
  Records `origin` coordinates on extracted inline `<script>` assets and remaps pre-computed `options.trace` locations (`taintFlows`, `calls`, `domMutations`, `stringLiterals`, `symbolTable`) onto both extracted inline scripts and vendored external script paths so `convertProject` reuses the shared trace in ~0.6s instead of triggering a second full `analyze()` pass.
- **Interval/Top truthiness narrowing, unary/binary numeric precision & primitive `Opaque` lattice closure (`src/worklist/refine.js`, `src/transfer/eval-ops.js`, `src/transfer/operators.js`, `src/domain/{value,product,heap}.js`).**
  Added `D.V.INTERVAL` and `D.V.TOP` narrowing to `narrowSingleByTruthiness` so falsy `Interval(0, Infinity)` narrows to `OneOf([0, -0])` on short-circuit `while (u.length && ...)` guards (preventing unreachable `ajaxHandleResponses` / `DOMParser.parseFromString` / `globalEval` cascades); added exact `Interval` / `OneOf` handling and `'Number'` fallback for unary `+`/`-`/`~` in `applyUnOp` and pointwise numeric `+` distribution in `computeBinOp` so widened counters (`++l`, `++depth`) never collapse to `Top`; completed `String`/`Boolean`/`Number` plain-opaque `leq` + `widenPrimitiveBucket` closure and `Array.length >= 0` clamping; and preserved string-typed `Opaque('Array', innerType: 'String')` on `KEY_LIST` merges.
- **Exact bounded `OneOf` loops, `OneOf` `split`/`unshift`/`includes`, structural cache cell equivalence, callback widening & expando key-pattern precision (`src/worklist.js`, `src/transfer/{primitives,interproc,props}.js`, `src/transfer/builtins/{array,string-regexp}.js`, `src/pipeline/{schedule,context}.js`, `src/smt-guards.js`).**
  Extended `exactArrLoops` and `_exactForInIdx` to bounded non-negative integer `OneOf` lengths with `KEY_LIST` `blockNoMerge` separation and `#k:<fk>` allocation tags on `spl`/`rm`; added exact `OneOf` support to `String.prototype.split` and `Array.prototype.unshift` plus provable-miss decisions on widened `Array.prototype.includes`/`indexOf`/`lastIndexOf`; preserved pointer identity in `cellWithMap`/`joinValueMap` and added `cellsEquivalentForCache` structural matching in `interproc.js` (`matchFpBucket`) and `schedule.js` (callback skip); added `baseSiteKey` widening fallback in `registerCallback` so formula-divergent re-registrations widen in place; added key-pattern filtering on `dom:__untracked_writes__` while keeping `isFreshKey` free of `fallbackVal` pollution; and added `http(s)://` browser source invariants for `location.href` / `document.URL` in `smt-guards.js`.

### D64. Full jQuery 4.1.0 DOM manipulation (`.html()` / `.attr()`) precision, cross-type `===` SMT sort safety, & live external-script UI presets

- **Standard DOM `Node` / `DocumentFragment` / `Element.matches` TypeDB models & `htmlDomIndex` tag resolution (`src/default-typedb.js`, `src/transfer/props.js`).**
  Added `cloneNode`, `contains`, `hasChildNodes`, `isSameNode`, `isEqualNode`, `compareDocumentPosition`, `normalize`, `childNodes`, and `returnType: 'Node'` on `Node` tree mutators, `DocumentFragment` ParentNode query methods (`querySelector`, `querySelectorAll`, `getElementById`, `children`), and `returnType: 'Boolean'` on `Element.prototype.matches`. Extended `props.js` `nodeName`/`tagName`/`localName` inference to consult `ctx.htmlDomIndex.byId` for `dom:getElementById(<id>)` cells so jQuery's `manipulationTarget` (`C(e, "table")`) proves `<div id="...">` is `"DIV"` without invoking Sizzle's fallback selector compiler.
- **Numeric-vs-`strPattern` expando disjointness & cross-type strict equality SMT safety (`src/transfer/props.js`, `src/transfer/operators.js`).**
  Added `keyDisjointFromPattern` so purely numeric index reads (`Interval`, `Number`) never alias non-numeric expando patterns (e.g., `"jQuery410..."`) in `dom:__untracked_writes__` or `dcell.meta.computedWrite`. Added `exactJsTypeTag` strict equality folding in `computeBinOp` and filtered `cmp.incompatible` in `buildBinOpFormula` so guards like jQuery `attr()`'s `value === false` on a `String` symbol fold cleanly to `Concrete(false)` (`SMT.mkConst(false)`) instead of emitting ill-sorted `(= false |sym|)` predicates that made Z3 PoC synthesis return `INCOMPATIBLE`.
- **Curated live external-library UI presets (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added `jquery-ajax` (`External: jQuery 4.1.0 AJAX (Safe .text() + CSP/Fetch)`) and `jquery-dom-xss` (`External: jQuery 4.1.0 DOM XSS (.html/.attr vs .text)`) presets referencing live `https://code.jquery.com/jquery-4.1.0.min.js` with `fetchExternal: true` auto-enabling `#fetchExternalScripts` in `loadDemoPreset()`.

### D65. Whole-URL `location.href` scheme safety, multi-element `domCell` / `for-in` precision, & POST `bodyFields` extraction

- **Whole-URL scheme safety (`U:st:W`) on browser page-URL properties (`src/transfer/props.js`).**
  Tagged `Location.href`, `Location.origin`, `Document.URL`, `Document.documentURI`, and `Document.baseURI` reads with `TF.closeAtom([TF.U_PREFIX + 'W'])` (whole-value scheme-safe without `url-origin`, transitioning immediately to unsafe `'B'` upon concatenation or substring). This eliminates jQuery 4.1.0 boot's `nh.href = location.href` URL-parser false positive (`0` findings on safe jQuery AJAX pages) while preserving flows on `location.href += hash`, `location.href.slice(...)`, `innerHTML = location.href`, and `script.src = location.href`.
- **Distinct `domCell` preservation, per-target callback keying, & `Disjunct` `for-in` `KEY_LIST`s (`src/domain/value.js`, `src/transfer/interproc.js`, `src/transfer/eval-ops.js`, `src/transfer/cast.js`, `src/transfer/props.js`).**
  Preserved distinct `domCell` identities in `D.join(Opaque, Opaque)` via `Disjunct` (matching `entityId`) and keyed `registerCallback`'s `baseSiteKey` by `eventTarget.domCell` so multi-button pages sharing a library event dispatcher (`$("#b1").on("click", ...); $("#b2").on("click", ...)`) never drop `domCell` or lose either handler. Extended `forInKeys` / `cast.js` / `applyGetIndex` to emit exact `Disjunct`s of `KEY_LIST`s for `for (k in objOrUndef)` (and string-typed `Opaque('Array', innerType: 'String')` on opaque fallback) so `T.cleanData`'s `for (r in t.events)` iterates exact event names without widening to `O:?`.
- **POST `bodyFields` & per-header XHR correlation (`src/transfer/sinks.js`, `src/pipeline/finalize.js`, `consumers/fetch-trace.js`, `analyzer/monaco-init.js`, `analyzer/index.html`).**
  Keyed `recordCallSite` and `finalize.js` on `XMLHttpRequest.setRequestHeader` by concrete lowercase header name (`|hdr=`) so looped `setRequestHeader` calls stay correlated per header; extended `fetch-trace` to extract structured `bodyFields` from `application/x-www-form-urlencoded`, JSON object, and `strPattern` POST bodies; updated `renderFetch()` to display `fields: k=v | ...` alongside `body:`; and added the `jquery-ajax-post` live CDN preset (`External: jQuery 4.1.0 AJAX POST (Form Keys/Values + CSP/Fetch)`).

### D66. Full convergence & consumer precision on live Axios 1.7.9

- **Intrinsic function properties, `Object(v)` identity, & concrete `replace(pat, fn)` (`src/transfer/builtins/{object,core,string-regexp}.js`, `src/transfer/construct.js`).**
  Preserved intrinsic `Fn.prototype`, `name`, and `length` when `Object.defineProperty(Fn, 'prototype', { writable: false })` (Babel `_createClass`) omits `value`; implemented ECMA-262 §20.1.1.1 identity return on `Object(val)` and `new Object(val)` for existing objects; and added exact ECMA-262 §22.1.3.18 function-replacer evaluation on concrete strings in `String.prototype.replace` / `replaceAll` (enabling Axios `toCamelCase` to define `getContentType` / `setContentType` / `hasContentType` concretely).
- **Per-key array/`forEach` separation, argument-disjoint allocation, & case-folding refinement (`src/worklist.js`, `src/worklist/refine.js`, `src/transfer/{primitives,interproc}.js`, `src/transfer/builtins/array.js`).**
  Extended `#k:<key>` allocation and closure-env separation (`currentEnvCellId`) from `for-in` loops to exact indexed string-array loops (`exactArrLoopOfBlock`) and `Array.prototype.forEach`, and propagated `forInKey` across nested helper frames so `ye.reduceDescriptors` keeps per-method `{ get, set }` descriptors disjoint. Added bounded non-recursive argument-disjoint 2-slot allocation (`~1` parity flip in `siteObjId` when `baseId` collides with `topFrame.argObjIds`/`thisVal`), deferred recursive scalar widening to genuine `f.isRecursive` frames, and added `toLowerCase`/`toUpperCase`/`trim*` equality narrowing on finite string sets in `refineEq`.
- **Built-in `instanceof`, closed intrinsic constructors & `Error.prototype`, bounded dense `Object.keys`, & WHATWG `Request` effect (`src/transfer/{eval-ops,props,cells}.js`, `src/transfer.js`, `src/transfer/builtins/object.js`, `src/domain/heap.js`, `src/worklist/refine.js`, `src/default-typedb.js`, `analyzer/{index.html,monaco-init.js}`).**
  Extended `evalProtoInstanceof` to built-in TypeDB constructors (`{} instanceof FormData === false`, `/x/ instanceof RegExp === true`, `A instanceof Function === true`); added `KNOWN_BUILTIN_CTOR_PROPS` so absent static members on spec-closed intrinsic constructors (`Object.isBuffer`) resolve to `undefined`; closed `Error.prototype` in `isClosedShapeCell` and opaque Error reads (`CustomError.response === undefined`); represented `Object.keys`/`values`/`entries` over objects with conditional keys using exact positional sets, `denseBounded` arrays with bounded integer `Interval[defCount, total]` lengths, and path-sensitive `i < n` lower-bound refinement in `refineCompare`; removed the non-spec `network-request` effect from standalone `new Request(...)` (retaining full `Request` unwrapping at `fetch(req)`); and added the curated live CDN `axios-api` UI preset (`External: Axios 1.7.9 POST (JSON Body, Headers, CSP & DOM XSS)`).

### D67. Pure platform TypeDB, O(N) SMT AST hashing, path-invariant & thrown-patch summary caching, & live Marked 15.0.7 convergence

- **Pure platform TypeDB & WHATWG DOM traversal interfaces (`src/default-typedb.js`, `src/typedb.js`, `src/transfer/props.js`, `test/architecture-boundary.test.js`).**
  Removed the legacy `DOMPurify` library shortcut from `default-typedb.js` (adding an `architecture-boundary.test.js` guard verifying no third-party libraries appear in `DEFAULT_TYPE_DB`; custom sanitizers remain supported via `TDB.extendTypeDB`). Added standard WHATWG DOM traversal & template interfaces (`NodeIterator`, `TreeWalker`, `NamedNodeMap`, `Attr`, `HTMLTemplateElement`, `Document.createNodeIterator`/`createTreeWalker`/`importNode`/`adoptNode`/`createComment`, `Node.nodeName`/`nodeType`/`nodeValue`, `Element.attributes`/`namespaceURI`/`tagName`/`localName`/`hasAttribute`/`getAttributeNames`/`remove`) while prioritizing concrete `nodeType`/`nodeName` inference ahead of generic TypeDB property types.
- **O(N) SMT AST hashing & AST-native path algebra (`src/smt.js`, `src/domain/{state,heap}.js`, `src/worklist/refine.js`, `src/transfer/builtins/string-regexp.js`).**
  Added WeakMap-memoized structural `SMT.astHash` + `SMT.mkOrMany`, eliminating O(N³) blowups in `SMT.mkOr`/`SMT.mkAnd` over large regex/allowlist disjunctions (such as DOMPurify's 200+ attribute/tag allowlists). Rewrote `joinPaths`, `widenPaths`, `liveStateSubsumes`, `valuePreservesSymFormula`, and `valueEquivalentForMerge` to operate directly on SMT AST nodes instead of serializing and reparsing SMT-LIB strings on every CFG merge.
- **Multi-`continue` loop-latch widening, path-invariant & `thrownPatch` summary caching, & recursive parser termination (`src/worklist.js`, `src/domain/{product,value,heap,state}.js`, `src/transfer/{interproc,effects,sinks}.js`, `analyzer/{index.html,monaco-init.js}`).**
  Unified loop back-edge variants across multiple `continue` edges (`__backedge__`) and added widening `pureBackEdgeLatches` for non-exact loops (gated on bounded `loopNoMergeRegs` lengths so unbounded `split("\n")` loops collapse cleanly). Extended summary caching to: (a) key by assumption-ID-free fingerprints (`recFp`) and ignore audit-only `assumptionIds` during worklist subsumption while re-attaching caller assumption chains on hit; (b) isolate `ctx._mutCount` (`refinedProps` epoch) to calls that actually carry or read `refinedProps`; (c) record `thrownPatch` deltas in read-footprint cache entries; and (d) cache provably path-invariant callees (`ctx._pathObsSeq` unchanged: zero symbolic branches, sinks, DOM mutations, effects, or callbacks) across arbitrary caller paths. Updated `callStackContains` to treat freshly allocated empty/widened output accumulators as non-decreasing under opaque recursion (soundly widening truncated empty `Array` accumulators), skipped uncalled external CDN globals in `registerEntryPoints` on complete HTML documents, and added the curated live CDN `marked-xss` UI preset (`External: Marked 15.0.7 Markdown XSS (marked.parse -> innerHTML)`).

### D68. O(N log N) batch joins, lazy live-slot read-footprint caching, ECMA-262 reflection & callback sanitizer precision, & live ESM/UMD CDN demos

- **O(N log N) `D.joinMany`, lazy array element joins, deferred call-site joins, & fast product-domain combinators (`src/domain/{value,product,positional-facts}.js`, `src/domain.js`, `src/transfer/{cells,props,sinks}.js`, `src/pipeline/finalize.js`).**
  Added `D.joinMany(values, db)` + `mergeProvenanceMany`, switched `inspectArrayCell(cell).joinedElems` to a lazy memoized getter, and replaced O(N²) sequential `D.join` loops in `indexLookupForVariant` and `recordCallSite` (deferred accumulator flushed once via `D.joinMany` in `finalize.js`) — eliminating >60s synchronous hangs on 2,000+ entry tables (`markdown-it`, `he`). Memoized `trustedSummary(db, v)` per `(db, frozenValue)` with top-saturation short-circuiting, added zero-allocation sorted `unionAssumptionIds` / `withAssumptionIds` fast paths, partitioned `SEMANTIC_FACETS` into core vs optional facets in `mergeProductFacets` / `attachProductFacets`, and reordered `leq()` to fail fast on structural mismatches before `sanitizedForLeq` while avoiding duplicate universal facet checks (`skipUniversal`).
- **Exact concrete `noMergeRegs` bucketing & O(1) lazy linked live-slot read-footprint caching (`src/worklist.js`, `src/transfer/{interproc,frame-env}.js`, `src/pipeline/context.js`).**
  Bucketed forward arrivals in `insertVariant` by exact concrete `noMergeRegs` keys to eliminate O(N²) pairwise `liveStateSubsumes`/`tryMergeVariantStates` scans across finite loops. Replaced eager O(|UMD scope|) `effLiveSlotsKey` fingerprinting and `Object.assign` copying in `buildMergedLiveSlots` with O(1) lazy linked live-slot frames plus exact `_slotReadLog` / `slotReadSnap` read-footprint caching (and `_hotIdx` / `heapLookupCache` in `matchFpBucket`) so callees inside large UMD bundles cache soundly on the exact outer lexical slots they actually read.
- **ECMA-262 built-in reflection, `String.prototype.search`, concrete weak `URL.href`, `replaceCallbackFacts`, & `dom-convert` ESM trace reuse (`src/default-typedb.js`, `src/transfer/{interproc,props,eval-ops}.js`, `src/transfer/builtins/{object,string-regexp}.js`, `src/taint-facts.js`, `consumers/dom-convert.js`, `analyzer/{index.html,monaco-init.js}`).**
  Completed `GlobalFunctionCtor` (`builtinName: 'Function'`, `returnType: 'Function'`) and detached `Function.prototype.{call,apply,bind}` dispatch, ECMA-262 §13.10.1 `in` checks on `builtin:*` prototypes, ECMA-262 §20.1.2.8 `Object.getOwnPropertyDescriptor` for own built-in methods on built-in prototypes and `Global*` namespaces, and ECMA-262 §22.1.3.20 `String.prototype.search(regexp)` concrete folding + `Interval(-1, Infinity)` fallback. Parsed concrete URL strings on weak `URL.href` writes (avoiding redundant Z3 URL-axiom queries on constant URLs), added sound `TF.replaceCallbackFacts` to preserve character-exclusion facts across multi-pass `String.prototype.replace(pat, callback)` encoders (proving `he.encode` safe with 0 false positives while preserving flows for unsafe callbacks and `he.decode`), added `specEdits` coordinate remapping + pre-rewrite trace reuse in `dom-convert.js` (cutting ESM `convertProject` on `ofetch` from 5.5s to ~60ms), and added 6 curated live CDN demo presets (`ky-esm-api`, `redaxios-esm-api`, `d3-dom-xss`, `he-entity-encode`, `js-cookie-xss`, `mitt-event-bus`).

### D69. Platform Promise passthrough, ESM hoisted-var captures, positional collection/destructuring semantics, prefix-aware RegExp & `strPattern` lattice widening, & 8 live CDN demos

- **Platform `Promise<T>` passthrough & ESM hoisted-`var` capture resolution (`src/transfer/builtins/core.js`, `src/transfer/interproc.js`).**
  Fixed ECMA-262 §27.2.5.{1,3,4} `Promise.prototype.{then,catch,finally}` fulfillment passthrough on platform `Promise<T>` (such as `fetch()` where `resolutionValue` is `null` and `innerType` is `'Response'`) by forwarding `resolvedParam` instead of `null`, eliminating false negatives through `.catch(rethrow).then(r => r.json())` chains (such as `wretch`). Fixed `resolveCaptureValue` for hoisted `var` bindings in imported ES modules (`var T; function f() { ... T ... } T = ...; export { f };`) by consulting `curFn._finalSlotRegs[c.slotKey]` after `module_exit` pops the module frame, preventing spurious hoist-time `undefined` `TypeError`s in direct cross-module calls.
- **Positional destructuring, numeric-index-only array iteration, multi-variant `Object.entries`, `denseBounded` `reduce`, & weak `Array.prototype.splice` (`src/transfer/cast.js`, `src/transfer/builtins/{object,array}.js`).**
  Upgraded `iterItems` over `Disjunct` dense arrays/strings to join element-by-element per index (preserving `[key, value]` separation without cross-contaminating slot 0 and slot 1) and restricted `%ArrayIteratorPrototype%` fallback iteration (ECMA-262 §23.1.5.2.1) to canonical array-index keys so RegExp match metadata (`.index`, `.input`, `.groups`) never leaks into destructured slots. Extended `Object.{keys,getOwnPropertyNames,values,entries}` over multi-variant `Disjunct` heap cells with Kahn topological order checking to emit sound `denseBounded` arrays with `maybeAbsentFields`, extended `Array.prototype.{reduce,reduceRight}` to walk `denseBounded` arrays positionally, and removed the spurious `!weak` guard on exact `Array.prototype.splice` (preserving `maybeAbsentFields` while weak-updating the receiver cell).
- **Prefix-aware `RegExp` & `OneOf`/`Disjunct` string precision, `strPattern` lattice widening, & 8 live CDN demos (`src/regex.js`, `src/transfer/builtins/string-regexp.js`, `src/transfer/operators.js`, `src/domain/{product,value}.js`, `src/domain.js`, `src/transfer/interproc.js`, `analyzer/{index.html,monaco-init.js}`).**
  Added sound Thompson-NFA prefix refutation (`RX.prefixTestRefuted`), suffix-insensitivity classification (`RX.isSuffixInsensitive`), and prefix-locked capture analysis (`RX.analyzePrefixLockedExec`) for non-global/non-sticky/non-multiline regexes on `Opaque('String')` values carrying `strPattern.prefix`, rejecting end anchors, lookarounds, backreferences, and suffix-ambiguous quantifiers. Extended `String.prototype.{replace,replaceAll}` to transform `strPattern` across global literal and single-char-class replacements, added `D.V.ONE_OF` string support to `replace`/`replaceAll`/`test`/`match`/`exec`, and distributed stateless `RegExp.prototype.test` across `D.V.DISJUNCT` subjects. Preserved tainted `Concrete`/`OneOf` folding in `operators.js` `mkFolded`, computed longest common prefix/suffix (`commonAffix`) in `+`, and fixed `isStringLikeValue` for all-string `Disjunct`s. Upgraded `domain/value.js` (`widen`, `widenPrimitiveBucket`, `leq`), `domain/product.js` (`strPatternLeq`), and recursive string argument widening in `interproc.js` so widening growing string sets retains their longest common prefix/suffix `strPattern` while maintaining finite ascending chains and stability (`b ⊑ a ⇒ a ∇ b = a`), enabling tight `connect-src: ["'self'", "https://api.example.com"]` across transitive multi-module ESM (`ofetch` -> `ufo` + `destr`). Added 8 curated live CDN demo presets (`zod-esm-validation`, `zustand-esm-store`, `nanostores-esm`, `wretch-esm-api`, `ofetch-esm-api`, `jwt-decode-esm`, `snarkdown-esm`, `cash-dom-xss`).

### D70. Generic WebIDL `Array.prototype.slice`, discriminated multi-variant callee exit splits, native SMT-LIB `str.in_re` + concrete-witness SAT fast-path, exact concrete-string/monotonic loops, & 10 live CDN demos

- **Generic `Array.prototype.slice` on opaque WebIDL collections (`src/transfer/builtins/array.js`).**
  Implemented ECMA-262 §23.1.3.26 generic `Array.prototype.slice` over opaque array-like WebIDL collections (`NodeList`, `HTMLCollection`, `NamedNodeMap`, `FileList`, `DOMTokenList`, typed `Opaque('Array')`) via `iteratedElementTypeForValue`, preserving `innerType`, taint labels, and `jsonDecoded` metadata instead of falling back to an untyped `Opaque('Array')` (eliminating false negatives in libraries such as Umbrella JS that wrap `[].slice.call(document.querySelectorAll(...))`).
- **Discriminated multi-variant callee exit propagation (`src/worklist.js`, `src/transfer.js`, `src/transfer/interproc.js`, `src/pipeline/context.js`).**
  Collected per-exit return values (`exitVariantReturns`) alongside `exitVariants` in `collectFunctionExitSummary` and propagated discriminated `splitOutputs` via `ctx._callSplitStates` when a non-async/non-generator/non-recursive/non-throwing callee produces exit variants differing on BOTH a semantic path/sanitizer/taint split AND a caller-observable field-presence, truthiness, or concrete return discriminator. Callers fan out remaining block instructions and terminators per split, allowing validator patterns like Valibot's `v.picklist` (`if (dataset.issues) throw`) and user-defined boolean predicate helpers to prune invalid branches soundly (preserving caught exception flows inside `try/catch`) with zero false positives.
- **Native SMT-LIB 2.6 `(str.in_re ...)` regex lowering & sound concrete-witness SAT fast-path (`src/regex.js`, `src/smt.js`, `src/transfer/builtins/string-regexp.js`, `src/worklist.js`).**
  Tagged explicit range/shorthand character-class AST nodes (`hasRange`) in `parseRegex`, added strictly iterative fail-closed `RX.regexToSmtReAst` + `SMT.mkInRe`, and lowered finite-language range-class regexes (such as `/^[a-z]:/i`, replacing 52 `str.prefixof` Skolem equations with one compact DFA) and whole-string single-class allowlist guards (`^[a-z0-9_-]+$`, `^\d+$`) directly to `(str.in_re ...)`, keeping compact literal classes (`[<>&"']`, `/^https?:\/\//i`) on `str.contains`/`str.prefixof` and leaving giant multi-clause parser grammar regexes out of path conditions. Added `SMT.tryWitnessSat` (strict standard SMT-LIB 2.6 evaluator with safe-integer checks and unit-equality/affix hints) ahead of Layer 5 `solverCheckPathSat` in `handleBranchTerminator`, proving trivially satisfiable branches (such as unconstrained `if (str)` and nested `str.replace_all` truthiness) in microseconds without invoking Z3 WASM.
- **Exact finite concrete-string loops, monotonic positive step chains, pre-existing heap tree recursion, & 10 live CDN demos (`src/worklist.js`, `src/domain/state.js`, `src/transfer/interproc.js`, `analyzer/{index.html,monaco-init.js}`).**
  Extended `exactArrLoops` and `#k:<key>` allocation separation to exact finite loops over concrete `String` values and generalized `detectExactArrayLoops` step verification (`isExactStepByOne`) to arbitrary strictly monotonic constant-positive integer step chains (`+ k` / `- k`, `k >= 1`) across `BIN_OP`/`UN_OP(+)`/`COPY`/`PHI` (covering stride-k and multi-`u++` parser/bytecode loops with zero magic caps while rejecting conditional resets). Recorded an O(1) frozen `rootHeap` reference on outermost `recursionFrame` entries so `callStackContains` permits cycle-free recursive traversal over finite non-widened pre-existing heap trees (when not driven by opaque scalar recursion), enabling full end-to-end compilation and execution of `htm@3.1.1` tagged templates in ~260ms with exact single-parameter `?bio=` PoC synthesis. Added 10 curated live CDN demo presets (`valibot-esm-validation`, `htm-esm-templates`, `graphql-request-esm`, `immer-esm-proxy`, `umbrella-dom-xss`, `superstruct-esm`, `url-parse-esm`, `query-string-esm`, `eventemitter3-esm`, `clsx-esm`).

### D71. ECMA-262 class prototype chains, closure-converted CPS recursion, §7.2.14 loose nullish equality, interprocedural assertion post-conditions, & 11 live CDN demos

- **ECMA-262 §15.7 class prototype chain resolution (`src/transfer/{primitives,props,eval-ops}.js`, `src/transfer/builtins/object.js`, `src/transfer.js`).**
  Added `classProtoParentId(state, protoObjId)` so unmaterialized `:proto` cells owned by ES6 `Class` definitions resolve class-body methods, getters, setters, and symbol properties (`protoFields`/`protoSymbols`/`protoGetters`/`protoSetters`) and walk the superclass `extends` chain (`Sub.prototype` -> `Base.prototype` -> `builtin:Object.prototype`, or `null` for `class C extends null`) across `lookupInProtoChain`, `accessorClosures`, `evalProtoInstanceof`, and `Object.getPrototypeOf`. Eliminated false-negative method-lookup failures on `Object.create(Object.getPrototypeOf(this))` class cloning patterns (such as `yup@1.6.1` `Schema.prototype.clone()`).
- **Closure-converted CPS recursion progress (`src/transfer/interproc.js`, `src/domain/state.js`).**
  Collected syntactic closure `functionId`s from explicit arguments (`argFnIds`) and captured environments (`capFnIds`, including direct closures, `ClosureCell` payloads, and 1-hop non-widened captured objects) on `recursionFrame`, updating `callStackContains` to treat a genuinely fresh syntactic closure function (strictly bounded by the finite module function set) as structural progress rather than a recursion cycle. Unblocked nested continuation-passing pipelines (`yup`'s `runTests` / `createValidation` / `finish`) while guaranteeing finite termination on cyclic continuations.
- **ECMA-262 §7.2.14 loose nullish equality (`==` / `!=`) folding (`src/transfer/operators.js`).**
  Folded `x == null`, `x != null`, `x == undefined`, and `x != undefined` to definite booleans whenever operands are provably nullish or provably non-nullish (primitives, closures, non-`Proxy`/non-`HTMLAllCollection` heap objects, and homogeneous/mixed `Disjunct`s thereof), eliminating spurious nullish branches across esbuild/Rollup/Babel optional-chaining/nullish-coalescing lowering and validator guards (`w = n => n == null`) while keeping nullable values (`URLSearchParams.get`) sound.
- **Indirect `.call`/`.apply` exit splitting, interprocedural assertion post-condition propagation with sound `try/catch` separation, `SMT.mkOr` tautology collapse, & 11 live CDN demos (`src/smt.js`, `src/worklist.js`, `src/transfer.js`, `src/transfer/interproc.js`, `analyzer/{index.html,monaco-init.js}`).**
  Collapsed structural complements `P ∨ ¬P → true` in `SMT.mkOr` prior to disjunct flattening; forwarded `splitOutputs` from `builtinRes`/`bmRes` (`Function.prototype.call`/`.apply`) in `applyCall`; extended `hasDiscriminatedExitSplits` with uniform `valueTypeTag` across `Disjunct`s and allowed `mayThrow` callees when carrying a direct return-value discriminator (such as `true | ValidationError`). Tracked `thrownPath` in `collectFunctionExitSummary`, cached `exitPath`/`thrownPath` (disabling `p=*` reuse on path-strengthening callees), and propagated strictly stronger normal-return post-conditions from throwing synchronous callees back to callers by splitting normal continuation (`calleeExitPath`, pre-call throws) from the throwing outcome (`thrownPath`, `definiteThrow`) routed by `worklist.js` into enclosing `catch` handlers or `uncaughtThrowStates` — enabling Z3 to prove `yup.string().oneOf(["light", "dark"]).validateSync(theme)` infeasible while keeping `catch` sinks and unconstrained `bio` flows exploitable. Added 11 curated live CDN demo presets (`yup-esm-validation`, `validator-esm`, `unfetch-esm-api`, `klona-esm`, `defu-esm`, `dot-prop-esm`, `ms-esm`, `nanoid-esm`, `dayjs-esm`, `cookie-esm`, `destr-esm`).

### D72. ECMA-262 prototype pollution (`__proto__` & `constructor.prototype`), intrinsic recursion progress, boolean predicate return splitting, parameter refinement propagation, & 19 live CDN demos (incl. 12 Known Insecure Libraries)

- **ECMA-262 §B.2.2.1 (`Object.prototype.__proto__`) & §20.1.3.1 / §20.1.2.15 (`Object.prototype.constructor` → `%Object%.prototype`) dynamic property resolution (`src/transfer/props.js`, `src/worklist/refine.js`).**
  Modeled dynamic property reads on plain objects inheriting from `Object.prototype` (excluding `Object.create(null)` and objects with own shadowing properties) when an unguarded attacker-controlled string key can match `'__proto__'` (resolving the object's `[[Prototype]]`, defaulting to `builtin:Object.prototype`) or `'constructor'` (resolving `GlobalObjectCtor`), and dynamic reads on `GlobalObjectCtor` when an unguarded key can match `'prototype'` (resolving `builtin:Object.prototype`). Materialized unmaterialized `builtin:*.prototype` cells on dynamic `applySetIndex` writes (`computedWrite`), propagated `computedWrite` across `lookupInProtoChain` and `lookupUserBuiltinProto` while strictly respecting WebIDL/ECMA-262 shadowing (`!hasSpecMember`, so `Document.body` and `Document.getElementById` remain intact after `Object.prototype` pollution), and recorded `!__proto__` / `!constructor` / `!prototype` guard facts in `refine.js` on `!==`/`!=`, negated `Set.has`/`Array.includes`/`Map.has`/`indexOf`, and `Object.hasOwn`/`hasOwnProperty` (automatically dropped on string concatenation and intersected across joins).
- **Well-known intrinsic recursion progress (`src/transfer/interproc.js`, `src/domain/state.js`).**
  Included `builtin:*` intrinsic singletons in `baseObjSite` (and excluded them from `isEmptyOrWidenedContainer`) and tracked reachable intrinsic targets (`builtin:*`, `type:GlobalObjectCtor`) across `thisValue` and call arguments on `recursionFrame.argIntrinsicIds`. Updated `callStackContains` to permit strictly finite transitions introducing a fresh intrinsic target across the same recursive call site, enabling mutually recursive deep-merge routines (such as `assign-deep@0.4.6` and `mixin-deep@1.3.1`) to reach `Object.prototype` and terminate cleanly in at most two steps.
- **Boolean predicate return splitting & interprocedural parameter refinement (`src/worklist.js`, `src/transfer/interproc.js`).**
  In `collectFunctionExitSummary`, split non-concrete boolean predicate returns (`===`, `!==`, `&&`/`||` short-circuit PHIs, `!`, `has`/`includes`/`test`/`isArray`/`hasOwn`) via `refineForBranch` into exact `true`/`false` exit variants (collapsing chained concrete-boolean returns into at most 2 variants) and returned `thrownPath` from `analyseFunction`. Extended `hasDiscriminatedExitSplits` to detect parameter sanitization splits, propagated refined parameter values (`D.leq(evParam, origArg)`) back onto aligned caller argument registers across `splitOutputs`, and cached/propagated newly added parameter sanitization facts (`paramAddedSan`) from single-exit throwing assertion helpers on normal continuations (keeping `catch` handlers unrefined via normal/throw splitting). Together these cleanly distinguish **10/10** real-world vulnerable vs. patched prototype-pollution CDN pairs with zero library shortcuts (`dot-prop@4.2.0` vs `9.0.0`, `set-value@2.0.0` vs `4.1.0`, `mixin-deep@1.3.1` vs `2.0.1`, `assign-deep@0.4.6` vs `1.0.1`, `dset@2.0.0` vs `3.1.4`), and eliminate false positives statically on boolean validators such as `uuid@11.1.0` `validate(reqId)` and user-defined allowlist helpers.
- **19 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added a dedicated **Known Insecure Libraries & Unsafe Usage (Live CDN)** preset group with 12 real-world flagged demos (`cve-dot-prop-proto-pollution`, `cve-set-value-proto-pollution`, `cve-mixin-deep-proto-pollution`, `cve-assign-deep-proto-pollution`, `cve-dset-proto-pollution`, `cve-dot-template-rce`, `cve-underscore-template-rce`, `cve-eta-template-rce`, `cve-xss-filters-context`, `cve-url-parse-redirect`, `cve-marked-0319-sanitize`, `cve-jquery-341-html`) plus 7 Wave 5 external library demos (`redux-esm`, `nanoevents-esm`, `uuid-esm`, `radash-esm`, `ufo-esm-api`, `jose-decode-esm`, `jotai-esm`), all verified end-to-end across all four consumers with synthesised exploit PoCs and `partial=false`.

### D73. Multi-level closure boxing, negated stateless `re.test()`, minified predicate return splitting, intrinsic identity & short-circuit refinement, OOP/scalar-to-Array recursion progress, & 7 live CDN demos

- **ECMA-262 §9.1 multi-level captured binding boxing (`src/ir/scope.js`).**
  Tracked `initialized`, `capturedDeep` (`b.fnDepth + 2 <= curDepth`), and `mutated` across scope analysis so outer bindings captured two or more function levels deep are boxed into heap cells whenever forward-captured prior to initialization (e.g. Rollup/TypeScript sibling-`var` IIFE chains such as RxJS `Subject` → `AnonymousSubject`) or mutated in an enclosing scope (`let x = 'safe'; const g = (() => () => x)(); x = tainted;`).
- **ECMA-262 §22.2.5.13 negated stateless `re.test(s)` character-exclusion facts (`src/taint-facts.js`, `src/worklist/refine.js`).**
  Added `factsFromNegatedRegexTest(parsed)` for stateless (`!RX.isStateful(parsed.flags)`), unanchored regexes (`!alt.start && !alt.end`): when `re.test(s)` returns `false`, derives exact single-character exclusion facts (`!<`, `!>`, `!"`, `!'`, `!&`, `!ws`, …) and exact special-key exclusions (`!__proto__`, `!constructor`, `!prototype`) while soundly refusing stateful (`/g`, `/y`) and anchored (`/^[...]/`) regexes. Proves `lodash-es@4.17.21/escape.js` (`q.test(t) ? t.replace(d, p) : t`) 100% HTML-safe with 0 false positives.
- **ECMA-262 §23.1.2.2 `Array.isArray`, §20.1.3.6 `Object.prototype.toString.call`, §13.5.3 untyped `OPAQUE` `typeof`, & §9.3 / §7.2.15 Realm singleton intrinsic identity (`src/worklist/refine.js`, `src/domain/value.js`, `src/transfer/operators.js`).**
  Added `Disjunct` narrowing on `Array.isArray(x)` and `Object.prototype.toString.call(x) ===/!== '[object Tag]'` (checking `Object.prototype` and prototype-chain `Symbol.toStringTag` plus async/generator function tags); refined untyped `V.OPAQUE` values under positive `typeof` checks (`undefined`, `String`, `Number`, `Boolean`, `BigInt`, `Symbol`, `Function`); evaluated Realm singleton constructor equality (`self.Object === Object`, `Global*Ctor === Global*Ctor`) and narrowed `Disjunct` operands against `builtin:*` prototypes (`o === Reflect.getPrototypeOf({})`, `o !== Object.prototype`) and `Global*Ctor` constructors.
- **Compiler-level short-circuit & minified boolean-return precision (`src/worklist.js`, `src/worklist/liveness.js`, `src/worklist/refine.js`).**
  Fixed `handleBranchTerminator` reading `inState._fromBlock` (with sound `_fromBlock` clearing on multi-predecessor merges and PHI predecessor step-back updating `curBlockId = fromBlock; fromBlock = null`), fixed `if (!param)` narrowing on unboxed parameters (`if (!d) break;`), preserved short-circuit PHI operand registers (`_branchPhiRefRegs`) across merges for both `OP.BRANCH` and single-expression boolean `OP.RETURN` predicates (`isRefinableBoolReturn` extended to boolean `OneOf` and `Disjunct` returns), and refuted impossible ECMA-262 §13.13 short-circuit `||` / `&&` edges (`!(a || truthy)` and `a && falsy`). Together these cleanly distinguish **16/16** vulnerable vs. patched prototype-pollution CDN pairs with zero library shortcuts — adding real minified 88 KB `jquery@3.3.1` (`$.extend(true, ...)`, CVE-2019-11358, `flows=1`) vs. `jquery@3.4.1` (`flows=0`), `merge@1.2.1` (CVE-2018-16469, `flows=1`) vs. `merge@2.1.1` (`flows=0`), and `nested-property@0.0.5` (CVE-2020-7715, `flows=1`) vs. `nested-property@4.0.0` (`flows=0`) — and eliminate false `unsafe-eval` CSP warnings on `freeGlobal || freeSelf || Function('return this')()` shims in `lodash-es`.
- **OOP receiver delegation & scalar-to-`Array` normalization recursion progress (`src/transfer/interproc.js`, `src/domain/state.js`).**
  Included `thisValue` in `collectArgIdentity` for OOP delegation chains (`RxJS` `OperatorSubscriber.next → SafeSubscriber.next`), extended `hasDiscriminatedExitSplits` for narrowed `Disjunct` parameters and definite-vs-unknown boolean discriminators, and tracked finite first-step `string|number → Array` parameter normalization (`argPrimArrRoles`, D14 Set-based with zero numeric caps) so recursive entry wrappers (`typeof path === 'string' → fn(obj, path.split('.'))`, e.g. `object-path@0.11.4` CVE-2020-15256) enter their array worker cleanly without widening blowup.
- **7 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 4 verified known-insecure library demos (`cve-jquery-331-extend-pp`, `cve-merge-proto-pollution`, `cve-nested-property-proto-pollution`, `cve-he-decode-context-xss`) plus 3 Wave 6 external library demos (`rxjs-esm`, `lodash-es-escape`, `dequal-dlv-esm`), bringing the analyzer to 80 curated presets all verified end-to-end across all four consumers.

### D74. Sound formula-less value handling, may-throw constructor & callee heap separation, partial-receiver `dynIdx`, activation-scoped `ownKeyOf`, `Array.prototype.filter` length narrowing, & 12 live CDN demos

- **Elimination of unsound page-scoped symbol fabrication (`src/transfer/{typedb-calls,sinks,eval-ops}.js`, `src/transfer.js`).**
  Removed synthetic shared `'page'`-scoped symbol fabrication from `formulaForValue` (which previously aliased distinct formula-less tainted values such as regex-split pieces to the same `|url_N|` symbol, causing both unsound Z3 contradictions and 11x–68x solver slowdowns) and switched `applyUnOp('!')` to `extractValueFormula` with a scalar-only guard. Speedups on real CDN libraries: `ini@1.3.5` `19.6s → 512ms` (38x), `ini@1.3.8` `23.6s → 382ms` (62x), `urijs@1.19.1` `>12s timeout → 541ms` (>22x), `flat@5.0.2` `3.36s → 236ms` (14x), `change-case@5.4.4` `5.2s → 116ms` (45x), `bytes@3.1.2` `278ms → 25ms` (11x), `blueimp-tmpl@3.20.0` `952ms → 233ms` (4x).
- **ECMA-262 §6.2.4 / §13.3.5 may-throw constructor & synchronous callee heap separation (`src/transfer/construct.js`, `src/transfer/interproc.js`).**
  Fixed `applyNew` so a may-throw constructor no longer clobbers `calleeResult.exitState.heap` with `calleeResult.thrownHeap` (preserving post-throw-check instance writes such as `this._deferred_build = true` in `urijs@1.19.1`, jumping `new URI(next).toString()` from 0 to exact 1 flow with 0 FP on static URIs, while merging pre-throw mutations relative to `calleeInit.heap` for `catch` blocks). Extended `invokeUserFunction` with `hasThrownHeapWeakening` normal/throw continuation splitting whenever merging `thrownHeap` into `normalPostState.heap` would weaken an existing normal-exit cell (e.g. a narrowed return array after a throw guard), keeping `catch` blocks unrefined while preventing throw-path heap state from weakening the normal return heap.
- **First-class partial-receiver `state.dynIdx`, ECMA-262 §10.4.2.4 `Array.length`, §20.1.3.2 `hasOwn`, & activation-scoped `ownKeyOf` (`src/domain/{state,product,value}.js`, `src/domain.js`, `src/pipeline/context.js`, `src/transfer/{cells,alloc,props}.js`, `src/transfer/builtins/object.js`, `src/worklist.js`, `src/worklist/refine.js`).**
  Added first-class computed-index refinement map `state.dynIdx` with partial-receiver `coveredObjIds` tracking (ordinary extensible `Object`/`Array` receivers with pure primitive keys and `!ctx._builtinProtoTouched` retain precise computed-index refinements while non-ordinary `Opaque`/Proxy/getter variants always re-evaluate fresh; auto-invalidated on writes/aliases/reassignments and intersected on joins), ECMA-262 §10.4.2.4 `ArraySetLength` uint32 `Interval(0, 0xFFFFFFFF)` coercion modeling (with prior non-number `prevDynVal` proof), aliased `Object.prototype.hasOwnProperty.call` own-property narrowing (`collectOwnObjectValues`), and `ownKeyOf` in `SEMANTIC_FACETS` carrying both non-summary `objId`s and per-activation/unmutated-`ClosureCell` receiver tokens (`resolveOwnKeyRefToken` + `ctx._fnActStack`, invalidated on `delete`, reassignment, distinct receivers, and recursive activations). Added relational `typeof x < "u"` / `> "u"` narrowing, exact ECMA-262 §7.2.14 (+ Annex B `HTMLAllCollection`) loose nullish `x == null` narrowing on untyped `Opaque`, singleton `toString` contradiction, and nested short-circuit `||`/`&&` dead-operand elimination.
- **RegExp alternation captures, `Array.prototype.filter` length-equality narrowing, `split.join.split`, & `JSON.parse(OneOf)` (`src/transfer/builtins/{string-regexp,array,core}.js`, `src/transfer/interproc.js`, `src/worklist/refine.js`).**
  Fixed `optionalCaptureGroupIndices` AST traversal (`n.alts`, `n.type === 'look'`, `n.negate`), added sound typed-element fallback for non-formula `String.prototype.split` and structural `Array | null` fallback for `String.prototype.match`/`RegExp.prototype.exec`, folded `JSON.parse` over finite primitive/string `OneOf` sets, propagated narrowed `param0` on discriminated `splitOutputs` into `Array.prototype.{filter,find,findLast}`, added pointer-identity-guarded `t.filter(pred).length === t.length` narrowing (`ctx._filterMeta`, invalidated by any intervening mutation of `t`), and preserved element `sanitizedFor` across unmutated `split(sep).join(sep).split(sep)` (`ctx._joinedSplitMeta`). Together these distinguish **22/22** (11/11) real-world runnable vulnerable vs. patched prototype-pollution CDN pairs with zero library shortcuts — adding `flat@5.0.0` (`169ms, flows=1`) vs. `flat@5.0.2` (`183ms, flows=0`), `undefsafe@2.0.2` (`360ms, flows=1`) vs. `undefsafe@2.0.5` (`88ms, flows=0`), and `dot-object@2.1.2` (`209ms, flows=1`) vs. `dot-object@2.1.4` (`92ms, flows=0`) — plus positive-control normal-property taint verification on every patched version.
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 8 verified known-insecure library demos (`cve-flat-proto-pollution`, `cve-defaults-deep-proto-pollution`, `cve-undefsafe-proto-pollution`, `cve-dot-object-proto-pollution`, `cve-ejs-316-template-rce`, `cve-squirrelly-750-template-rce`, `cve-blueimp-tmpl-rce`, `cve-urijs-1191-open-redirect`) plus 4 Wave 7 external library demos (`change-case-esm`, `bytes-esm`, `tiny-emitter-esm`, `slugify-esm`), bringing the analyzer to 92 curated presets all verified end-to-end across all four consumers with synthesised PoCs and `partial=false`.

### D75. Recursive multi-level capture resolution, closure-captured intrinsics, JSON.parse `instanceof` soundness, SSA `Phi` parameter-guard refinement, O(1) memoized cell cache fingerprints, unbounded `Array` recursion termination, regex `replace` exact-exclusion preservation, & 11 live CDN demos

- **ECMA-262 §9.1 recursive 2-level capture resolution & closure-captured builtin intrinsics (`src/transfer/interproc.js`, `src/domain/state.js`).**
  Fixed `resolveCaptureValue` for transitive captures inside recursive nested closures (`F2 → F3 → F4 → F2`): checked the current declaring/forwarding activation's `instr.liveBindings` and `curFn._finalSlotRegs[c.slotKey]` (guarded by `c.envCellId === currentEnvCellId(state, declFnId)`) before walking ancestor `ctx._liveSlots`, and matched `c.envCellId` on ancestor frames so inner recursive activations never read stale outer frames while escaped outer closures preserve their own activation binding. Fixed `ClosureCell` field reads (`cell.fields.v` instead of `cell.fields.value`) in `collectFnIdsFromValue` and `collectIntrinsicIds`, collected builtin intrinsics (`builtin:*`, `GlobalObjectCtor`) from `closureCaptures`, and deferred `sameRecFp` cycle cutoff in `callStackContains` until after `hasFreshIntrinsic` (strictly terminating over the finite builtin intrinsic set), fixing false negatives on recursive `.forEach` deep-merge routines such as `deep-extend@0.5.0` (CVE-2018-3750).
- **ECMA-262 §25.5.1 `JSON.parse` `instanceof` & §B.2.2.1.2 prototype-mutation soundness (`src/transfer/eval-ops.js`, `src/transfer/props.js`).**
  In `evalInstanceOf`, folded `jsonDecoded` `Opaque` values (when `!ctx._opaqueMetaMutated`) to `false` against non-`Object`/non-`Array` builtin constructors (`Date`, `RegExp`, `Map`, `Set`, …) and user constructors whose `.prototype` is neither `Object.prototype` nor `Array.prototype`. Propagated `jsonDecoded: true` onto non-formula own-property and own-index reads when `!ctx._opaqueMetaMutated`, and guarded `ctx._opaqueMetaMutated = true` on `Opaque.__proto__` writes via `valueCanIntroduceCustomProto` so plain-object/primitive/`jsonDecoded` writes do not spuriously invalidate `jsonDecoded` while custom prototype mutations (`d.__proto__ = new Date()`) soundly do. Speedups: `deep-extend@0.5.0` `7.0s → 2.4s` (`flows=1`), `deep-extend@0.6.0` `6.6s → 319ms` (`flows=0`, 20.7x faster, pos-ctrl `flows=1`).
- **Single-live-incoming SSA `Phi` parameter-guard propagation (`src/transfer/interproc.js`).**
  Extended `freshParamAddedSan` with `collectParamPhiAliases(paramReg)` using reached `calleeResult.blockVariants` (following only live `phi.incoming` edges) and verified every normal exit in `calleeResult.exitVariants` defines the alias and proves the fact (blocking early-return bypass adversaries), while `extractEffectiveSan` intersects facts across `Disjunct` variants treating numeric `Interval`/`Number` variants as satisfying `!__proto__`/`!prototype`/`!constructor` per ECMA-262 §7.1.12.1. Distinguishes `object-path@0.11.4` (`withInheritedProps.set()`, CVE-2020-15256, `94ms, flows=1`) vs. `0.11.8` (`83ms, flows=0`, pos-ctrl `39ms, flows=1`).
- **WeakMap-memoized O(1) `cellCacheFingerprint` & unbounded `[0, +Inf]` `Array` recursion termination (`src/domain/heap.js`, `src/domain.js`, `src/domain/state.js`, `src/transfer/interproc.js`).**
  Replaced O(N) summary-cache `valueMapEquivalentForCache` scans with WeakMap-memoized canonical `cellCacheFingerprint(c)` (isomorphic to `cellsEquivalentForCache`, including WeakMap IDs for `classChain`) and indexed read-footprint cache buckets (`matchFpBucket` / `fpStoreKey`). Ordered the `Array` unbounded/zero-length check before `meta.any` in `isEmptyOrWidenedContainer` and excluded unbounded `[0, +Inf]` arrays from `preExistingTreeStep` in `callStackContains`, dropping `query-string@9.1.1` (4 ESM deps) from `>12s timeout` to `1.76s (flows=1, fetch=1, partial=false)` and `decode-uri-component@0.4.1` from `1.17s` to `487ms`.
- **ECMA-262 §22.1.3.18 formal-language exact-exclusion preservation on `String.prototype.replace` (`src/regex.js`, `src/transfer/builtins/string-regexp.js`).**
  Exported `RX.lengthRange` and added `preserveExactExclusionsOnReplace` for non-tampered concrete clean replacement strings: preserves `!__proto__`/`!prototype`/`!constructor` across `replace`/`replaceAll` iff every evaluation of `GetSubstitution` is guaranteed to emit at least one character disjoint from the excluded magic string — either a literal character outside `$` substitution sequences or a mandatory non-empty capture group (`!optionalCaptureGroupIndices`, `RX.lengthRange(body).min >= 1`) whose `RX.alphabet` is disjoint from the magic string — while soundly dropping the exclusion for wildcards (`(.)`), optional/alternation/star groups, empty replacements, or in-magic characters. Brings verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **34/34 (17/17)** with positive-control verification on every patched release — adding `deep-extend@0.5.0` vs `0.6.0`, `object-path@0.11.4` vs `0.11.8`, `ini@1.3.5` vs `4.1.1`, `just-extend@4.0.0` vs `4.2.1`, `pathval@1.1.0` vs `1.1.1`, and `keyget@2.2.0` vs `2.3.0`.
- **11 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 8 verified known-insecure library demos (`cve-deep-extend-proto-pollution`, `cve-object-path-proto-pollution`, `cve-ini-135-proto-pollution`, `cve-just-extend-proto-pollution`, `cve-pathval-proto-pollution`, `cve-keyget-proto-pollution`, `cve-lodash-set-proto-pollution`, `cve-serialize-js-unsafe-xss`) plus 3 Wave 8 external library demos (`lru-cache-esm`, `rfdc-esm`, `scule-esm`), bringing the analyzer to 103 curated presets (32 known insecure libraries & unsafe usages + 57 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with synthesised PoCs and `partial=false`.

### D76. Unknown-length `Array` `meta.any` & bounds soundness, dynamic `Object.getOwnPropertyDescriptor`, built-in prototype `hasOwn`, 2-CFA `@p` heap isolation, numeric unary `+` `resolveDynRef`, universal `0..arr.length-1` validation loop invariant, & 12 live CDN demos

- **Unknown-length `Array` `meta.any` & ECMA-262 §22.2.5.8 global `match()` length (`src/transfer/cells.js`, `src/transfer/builtins/string-regexp.js`, `src/transfer/props.js`).**
  Fixed a soundness gap across unknown-length non-`denseBounded` array producers (`allocArrayFromValues`): when `exactLen == null && !opts.denseBounded && lenMayExceedValues`, `cellObj.meta.any` now carries the joined element value (and non-null global `String.prototype.match(re)` sets `length = Interval(1, Infinity)`), so `parts[1]` and `parts[Interval(1, +Inf)]` retain element taint instead of evaluating to `undefined`. In `propLookupForVariant`, guarded `meta.any` numeric fallbacks against `skipOwnNumericSummary` on non-widened cells (preserving exact `maybeAbsentFields` `undefined` fallthrough on symbolic `split()[1]`) and joined `undefined` whenever the numeric index is not provably `< length`. Fixes false negative on `property-expr@2.0.2` (CVE-2020-7707, `flows=0 → 1`).
- **ECMA-262 §20.1.2.8 sound dynamic-key `Object.getOwnPropertyDescriptor` (`src/transfer/builtins/object.js`).**
  Replaced untainted `Opaque('Object')` fallback on non-concrete keys with sound per-variant descriptor construction across `D.disjunctVariants(arg)` for `jsonDecoded` `Opaque`, heap `Object` cells (joining own `fields`, `computedWrite`, `meta.any`, `opaqueSource`, and `getters`/`setters`), `Proxy` traps, and general tainted `Opaque` values. Detects `putil-merge@3.0.0` (CVE-2020-28498, `flows=1`) and incomplete patch `putil-merge@3.2.0` (`flows=1`, confirmed vulnerable in Node.js) while proving `putil-merge@3.8.0` safe (`flows=0`, pos-ctrl `flows=1`).
- **ECMA-262 §20.1.3.2 own built-in prototype methods in `hasOwn`/`hasOwnProperty` & `delete` soundness (`src/transfer/eval-ops.js`, `src/transfer/builtins/object.js`, `src/transfer/props.js`).**
  Passed `ctx.typeDB` into `evalObjectHasKey` for `Object.prototype.hasOwnProperty`, folded `hasOwn`/`hasOwnProperty` on `builtin:<T>.prototype` for own TypeDB methods and `'constructor'` to `true` when `!hasDeletedProp`, and recorded `hasDeletedProp` + `ctx._builtinProtoTouched = true` on `delete` of `builtin:*` cells (`deletePropWithProxy` and `applyDeleteIndex`), proving `isPlainObject({}) === true` cleanly while remaining sound if `delete Object.prototype.isPrototypeOf` executes.
- **2-CFA non-recursive parent call site `@p` heap isolation & iterative numeric unary `+` / uniform `Phi` `resolveDynRef` (`src/transfer/primitives.js`, `src/transfer/props.js`, `src/worklist/refine.js`).**
  Included the immediate non-recursive parent call site `@p<parentCs>` in `siteContextSuffix`, separating distinct `new Cache() → this.clear()` instances inside enclosing module wrapper IIFEs. Added strictly iterative `peelSimpleDynRef` in `props.js` and `worklist/refine.js` unwrapping `ClosureCell.v`, numeric-identity unary `+` (`d.operand`), and non-loop uniform-ref `Phi` merges (`parts[n++]`), cleanly distinguishing `property-expr@2.0.2` (CVE-2020-7707, `flows=1`) vs. `2.0.5` (`flows=0`, pos-ctrl `flows=1`).
- **Universal `0..arr.length-1` array-validation loop invariant (`src/worklist.js`, `src/worklist/refine.js`).**
  Added `universalArrGuardLoops` detection for single-exit count-up loops (`for (let i = 0; i < arr.length; ++i)`) enforcing concrete `0` start, strict unit `+1` increment (`isStrictUnitIncrement`, rejecting `i += 2` and double `i++`), single header exit predecessor (`exitBlk.preds` = `[hdrBid]`, rejecting `break`), zero direct mutations, zero opaque calls, and exact per-instruction heap immutability of every tracked array `objId` across `loopBlocks` (rejecting mutating helpers like `mutate(arr)`). On zero-iteration exit (`i === 0`), narrows zero-possible ordinary `Array` variants to `length: 0`; on post-loop exit (`i >= arr.length`), intersects `extractLoopElemGuardSan` across every overlapping back-edge's `bs.dynIdx[arr, idx]` (with exact concrete-array element fallback when concrete comparisons fold without writing `dynIdx`, still rejecting `continue` bypasses and partial guards) and attaches the proven common `sanitizedFor` tokens to numeric fields and `meta.any`. Brings verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **42/42 (21/21)** with Node.js + positive-control verification on every patched release — adding `putil-merge@3.0.0` vs `3.8.0`, `property-expr@2.0.2` vs `2.0.5`, `mpath@0.5.0` vs `0.8.4`, and `dot-notes@3.2.0` vs `3.2.1`.
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure library demos (`cve-putil-merge-proto-pollution`, `cve-property-expr-proto-pollution`, `cve-mpath-proto-pollution`, `cve-dot-notes-proto-pollution`, `cve-shvl-proto-pollution`, `cve-merge-objects-proto-pollution`) plus 6 Wave 9 external modern library demos (`p-limit-esm`, `pathe-esm`, `ohash-esm`, `dedent-esm`, `fast-deep-equal-esm`, `microdiff-esm`), bringing the analyzer to 115 curated presets (38 known insecure libraries & unsafe usages + 63 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D77. `Object.prototype.__proto__` accessor descriptor & prototype-method preservation, interprocedural `paramTruth` assertion narrowing, negated stateless `RegExp.exec`, `variantOutFrom` ternary `Phi` return splitting, Array iterator `(arr, idx) <-> elem` `dynIdx` aliasing, & 12 live CDN demos

- **ECMA-262 §B.2.2.1 `Object.prototype.__proto__` own accessor descriptor & built-in prototype method preservation (`src/transfer/builtins/object.js`, `src/transfer/eval-ops.js`, `src/transfer/props.js`).**
  Fixed swapped arguments in `D.boundMethod` for built-in descriptor values, modeled `Object.getOwnPropertyDescriptor(Object.prototype, '__proto__')` (for both concrete `'__proto__'` and dynamic keys capable of matching `'__proto__'`, respecting `!hasDeletedProp`) returning `{ get: BoundMethod('Object', '__getProto__'), set: BoundMethod('Object', '__setProto__'), enumerable: false, configurable: true }` with `__getProto__`/`__setProto__` dispatched to `Object.getPrototypeOf`/`Object.setPrototypeOf`, and added `(protoType === 'Object' && ks0 === '__proto__')` in `evalObjectHasKey`. Fixed a pre-existing bug in `lookupInProtoChain` / `propLookupForVariant` where materializing `builtin:Object.prototype` via `Object.getPrototypeOf({})` set `endsAtNullProto = true` on `builtin:Object.prototype` itself (and `Object.create(Object.prototype)`), wiping out `Object.prototype.hasOwnProperty` / `toString` / `valueOf` / `isPrototypeOf`. Cleanly detects both **Immer CVE-2020-28477** (`immer@8.0.0`, `flows=1`) and **Immer CVE-2021-23436** (`immer@9.0.5` array-wrapped type-confusion bypass `[[seg], key]`, `flows=1`) while proving `immer@9.0.6` safe (`flows=0`, pos-ctrl `flows=1`).
- **Interprocedural truthy/falsy assertion parameter refinement (`paramTruth`), unwrapped `!cond` narrowing, & concrete-key `GET_INDEX` heap refinement (`src/transfer/interproc.js`, `src/worklist/refine.js`).**
  Applied `narrowValByTruthiness(curVal, curTaken)` onto unwrapped `curReg` after peeling `UN_OP('!')` / `PHI` in `refineStep`, propagated concrete-key `GET_INDEX(obj, concreteKey)` refinements onto definite non-summary, non-widened, non-getter, non-`maybeAbsentFields` own `Object`/`Array` fields in `refineClosureCellIfRead`, and computed/cached `paramTruth` (`true | false | null` per unboxed SSA parameter when every normal exit agrees on definite truthiness while the caller argument was unknown) in `invokeUserFunction`, applying `refineForBranch` strictly on normal continuations (leaving `catch` / `throwSplitState` completely unrefined). Cleanly distinguishes `set-in@2.0.0` (CVE-2020-28273, `flows=1`) vs. `set-in@2.0.1` (`assert.ok(f[a] !== '__proto__')`, `flows=0`, pos-ctrl `flows=1`).
- **ECMA-262 §22.2.5.2 negated stateless unanchored `RegExp.prototype.exec(s)` & `variantOutFrom` ternary `Phi` predicate return splitting (`src/worklist/refine.js`, `src/worklist.js`).**
  Extended negated stateless unanchored regex character/key exclusion refinement from `test` to `test || exec` (preserving soundness for stateful `/g`/`/y` and anchored regexes). Added `variantOutFrom` parallel to `variantOutStates` in `worklist.js` so `collectFunctionExitSummary` preserves each variant's entry `_fromBlock` across `D.unfreezeState`/`D.freezeState`, enabling Terser-minified ternary `Phi` boolean predicate returns (`return typeof Array.isArray === 'function' ? Array.isArray(r) : ...`) to split into discriminated `true`/`false` exits. Eliminates timeout on `extend@3.0.1` (CVE-2018-16492, `>5s timeout → 1.77s, flows=1`) vs. `extend@3.0.2` (`331ms, flows=0`, pos-ctrl `330ms, flows=1`).
- **ECMA-262 §23.1.3 Array iterator `(arr, idx) <-> elem` `dynIdx` aliasing (`src/domain/state.js`, `src/transfer/builtins/array.js`, `src/transfer/interproc.js`, `src/worklist/refine.js`).**
  Added lattice-monotonic `aliasReg` support to `state.dynIdx` entries and seeded `(arr, idx) <-> elem` entries (covering both the `arr` parameter and any captured closure variable referencing the same ordinary non-getter `Array` cell, keyed into `cacheArgsFp` for summary-cache isolation) when invoking callbacks from `Array.prototype.{reduce,reduceRight,forEach,map,filter,flatMap,some,every,find,findIndex,findLast,findLastIndex}`. In `refineClosureCellIfRead`, refining `GET_INDEX(arr, idx)` propagates onto uninvalidated `aliasReg` while any array mutation, closure-cell reassignment, or index/element reassignment automatically invalidates the entry. Cleanly distinguishes `safe-flat@2.0.0` (CVE-2021-25927, `333ms, flows=1`) vs. `safe-flat@2.0.2` (`109ms, flows=0`, pos-ctrl `89ms, flows=1`) and `object-path-set@1.0.0` (`51ms, flows=1`) vs. `1.0.1` (`48ms, flows=0`, pos-ctrl `296ms, flows=1`), bringing verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **52/52 (26/26)** with Node.js + positive-control verification.
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure library demos (`cve-immer-905-type-confusion-pp`, `cve-extend-301-proto-pollution`, `cve-set-in-proto-pollution`, `cve-safe-flat-proto-pollution`, `cve-object-path-set-proto-pollution`, `cve-field-proto-pollution`) plus 6 Wave 10 external modern library demos (`colorette-esm`, `escape-string-regexp-esm`, `fast-safe-stringify-esm`, `deepmerge-esm`, `tinycolor2-esm`, `pretty-bytes-esm`), bringing the analyzer to 127 curated presets (44 known insecure libraries & unsafe usages + 69 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D78. Exact-length `strPattern` narrowing, `Global*` persistence & `Disjunct` closure dispatch, ECMA-262 primitive/`BoundMethod` indexing, loose equality (`==`/`!=`), `Array.prototype.{some,every,includes}` refinement, prototype-chain index walk, per-iteration `for (let)` captures, & 12 live CDN demos

- **Exact-length `strPattern` strict-equality narrowing, `Disjunct === ObjectRef` folding, numeric relational bounds, & singleton `Interval` exact key resolution (`src/domain/value.js`, `src/transfer/{primitives,operators,props}.js`, `src/worklist/refine.js`).**
  Included `exactLength`/`minLength`/`maxLength` in `strPatternKey` (`value.js`) and `strPatternOfKey`/`strPatternMatches` (`props.js`), narrowed untainted strict equalities to `Concrete(lit)` while keeping tainted string equalities as `Opaque('String')` with `{ prefix: lit, suffix: '', exactLength: lit.length }` so property lookups (`exactStrKey`, also recognizing singleton integer `Interval(n, n)`) and strict comparisons (`operators.js`) know the exact key without dropping taint at sinks. Added `Disjunct === ObjectRef` disjointness folding, numeric-bound `<`/`<=`/`>`/`>=` folding and narrowing across `Interval`/`OneOf`/`Disjunct`, and `cwKeyCouldMatchProp` filtering for disjoint `computedWriteKey` entries.
- **ECMA-262 §6.1 / §6.2.5.6 / §10.3 / §10.1.8 primitive, `BoundMethod`, `Global*`, & prototype-chain property semantics (`src/transfer/{props,builtins}.js`, `src/transfer/builtins/array.js`).**
  Scoped primitive property-write guards and dynamic indexing (`primIndexLookup`) strictly to `PRIMITIVE_OPAQUE_TYPES` (`String`, `Number`, `Boolean`, `BigInt`, `Symbol` — excluding `Error`), added `boundMethodIndexLookup` (built-in methods have no `.prototype`), persisted writes/reads on global constructors (`Global*`) in `dom:global:<builtinName>` with `_builtinProtoTouched` / `_opaqueMetaMutated` tracking, bailed out of `applyBuiltinMethodCall` when a `Disjunct` callee contains a user `CLOSURE`/`boundCall`, guarded non-iterable built-in `TypeError` in `handleOpaqueIter`, and iteratively walked custom and built-in `[[Prototype]]` chains during opaque dynamic `obj[k]` lookups per ECMA-262 §10.1.8 (`Object.create(proto)[k]` and polluted prototypes). Together these eliminate the timeout on `minimist` and cleanly distinguish `minimist@1.2.0` (CVE-2020-7598, `flows=1`) vs. `minimist@1.2.6` (`flows=0`, pos-ctrl `flows=1`).
- **ECMA-262 §7.2.14 loose equality (`==`/`!=`), `mustContain` negated collection soundness, `Array.prototype.{some,every,includes,indexOf,slice}` refinement, & global built-in callable dispatch (`src/transfer/builtins/array.js`, `src/transfer/interproc.js`, `src/worklist/refine.js`, `src/ir/{scope,control-flow}.js`).**
  Delegated same-type loose equality (`==`/`!=`) to strict refinement and applied sound `refineNeq` + negative key facts on negated non-NaN loose checks; added a `mustContain` guard to `extractExactConcreteCollectionValues` (requiring exact concrete size, no `maybeAbsentEntries`/`maybeAbsentFields`, no summary cells, and 1-arg array calls on negated `!has`/`!includes`/`indexOf === -1`) alongside `refineArrayElementsExclude` for `!arr.includes(lit)` / `arr.indexOf(lit) === -1`; added bounded `slice` length, `includes`/`indexOf`/`lastIndexOf` disjointness and bounded `Interval(-1, maxLen - 1)`, `some`/`every` predicate refinement with 2-way `splitOutputs` and zero-vs-nonzero returned `Array` exit discrimination (`hasDiscriminatedExitSplits`), `jsonDecoded` `Object.prototype.toString` tags (invalidated by `[Symbol.toStringTag]` mutations), global built-in callback dispatch in `invokeCalleeValue` (`arr.filter(Boolean)`, `arr.map(Number)`), and ECMA-262 §14.7.4.3 per-iteration `for (let/const)` phi exclusion from `_finalSlotRegs` (`recordDyingFrameSlots`). Brings verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **64/64 (32/32)** with Node.js + positive-control verification — adding `minimist@1.2.0` vs `1.2.6` (CVE-2020-7598), `merge-options@1.0.0` vs `1.0.1` (CVE-2018-3752), `set-or-get@1.2.10` vs `1.2.11` (CVE-2021-25913), `getobject@0.1.0` vs `1.0.2` (CVE-2020-28282), `ts-dot-prop@1.4.0` vs `1.5.0` (CWE-1321), and `dot-prop@5.1.0` vs `5.1.1` (CVE-2020-8116 bypass).
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure library demos (`cve-minimist-120-proto-pollution`, `cve-merge-options-100-proto-pollution`, `cve-set-or-get-proto-pollution`, `cve-getobject-proto-pollution`, `cve-ts-dot-prop-proto-pollution`, `cve-dot-prop-510-bypass-pp`) plus 6 Wave 11 external modern library demos (`picocolors-esm`, `fast-json-stable-stringify-esm`, `quick-lru-esm`, `copy-anything-esm`, `strip-ansi-esm`, `merge-anything-esm`), bringing the analyzer to 139 curated presets (50 known insecure libraries & unsafe usages + 75 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D79. Nested boolean merge liveness, per-iteration loop-body lexical captures, computed-key `for..in`/`Object.keys` taint, character-scanner flush-on-match invariant, `typeof` `varReg`/`OneOf` & accessor-free proto `dynIdx`, indexed `Disjunct` `leq`, & 12 live CDN demos

- **Nested boolean merge liveness, `ArrayBuffer.isView`, dead-`dest` strong overwrite, per-iteration loop-body lexical captures, & computed property key taint (`src/worklist/liveness.js`, `src/transfer/builtins/array.js`, `src/transfer/{primitives,cells,alloc,cast,interproc}.js`, `src/transfer.js`, `src/ir.js`, `src/ir/{scope,control-flow}.js`, `src/worklist.js`).**
  Iteratively propagated `branchPhiRefRegs` across intermediate boolean merge blocks (`a && b && (c || d)`), fixing `js-base64@3.7.7` (`flows=1, 3014ms, partial=false`, `0` FP on `Base64.encode("hello")`). Added ECMA-262 §25.1.3.1 `ArrayBuffer.isView`. Excluded dead `instr.dest` from `stateRegsMentionObjId` when `!inRecReentry` (checked via `state.callStack`) and `!ctx._escapedObjIds.has(objId)`, enabling strong overwrite on `semver@7.6.3` (`semver.valid(v)` `0` FP on `#safe`, `#unsafe` flagged with Z3 PoC in `1175ms`). Fixed ECMA-262 §14.2.15 / §14.7.4.3 per-iteration loop-body `const`/`let` closure capture soundness by flushing per-iteration mutated slots into `Env` heap cells rather than letting `_finalSlotRegs` clobber earlier iterations. Fixed computed property key taint loss on `for..in`, `Object.keys`, object spread, and object rest (`{ [k]: 1 }`, `{ ...{ [k]: 1 } }`) by propagating `computedWriteKey` and walking object + prototype chain key metadata in `forInKeys`.
- **General character-scanner flush-on-match loop invariant & `charCodeAt` / single-char inequality facts (`src/worklist.js`, `src/worklist/refine.js`, `src/taint-facts.js`).**
  Added pure-ECMAScript character-scanner loop detection and verification (`for (e = 0 | re.exec(a).index | a.search(re); e < a.length; e++)` with strict `+1` step, cursor `t` updated strictly to `e + 1` on flush paths, `s += [a.substring/slice(t, e)] + r`, and post-exit tail slice `a.substring/slice(t, e)`), single-char (`a[i]`/`charAt`/`at`) and `charCodeAt`/`codePointAt` inequality exclusion facts, untainted `Concrete`/`OneOf` handling in `replaceCallbackFacts`, and `closeAtom` re-closure in `unionFacts`. Real `escape-html@1.0.3` CDN bundle runs in `887ms, partial=false` with `0` FP on `<p title="esc">esc</p>` while flagging `a.href = esc` (`javascript:alert(1)`) and raw `innerHTML` (`<img src=x onerror=alert(1)>`).
- **Indexed `Disjunct` `leq`/`join`, ECMA-262 §13.5.3/§25.5.1 `typeof` `OneOf` & `varReg` refinement, lossless `splitOutputs` quotienting, accessor-free prototype `dynIdx`, & returned-parameter recursive truncation (`src/domain/{value,heap,state}.js`, `src/transfer/{eval-ops,props,interproc}.js`, `src/worklist/refine.js`).**
  Added lazy indexed `Disjunct` lookup (`_getDisjunctIndex`) turning `Disjunct` `leq` from $O(|a|\cdot|b|)$ to $O(|a|)$ alongside top-level frozen `WeakMap` `leq` memoization and O(1) exact-membership fast-paths in `join`. Returned exact ECMA-262 §13.5.3/§25.5.1 `typeof` `OneOf` string sets for `jsonDecoded` and untyped `Opaque`/`Top` values (`eval-ops.js`), refined `varReg` alongside `innerReg` in equality and relational `typeof` checks (`refine.js`), narrowed untyped `Opaque` to `Array` on `Array.isArray(x)` true branches, quotiented `splitOutputs` losslessly by exact caller-state equivalence while gating callback-widening heap-clean splits on `hasSanOrTaintSplit` (`interproc.js`), preserved `jsonDecoded` on own-key lookups (`Object.keys` narrowed to `'__proto__'`), ignored primitives in `Object.prototype.__proto__` setter per §B.2.2.1.2, allowed read-only `dynIdx` across accessor-free custom/JSON prototype chains with automatic invalidation on any prototype or untracked opaque mutation (`heap.js`, `state.js`), and preserved unmodified returned-parameter identity on recursive call-stack truncation while soundly tainting fresh empty `Object` accumulators (`interproc.js`). Cleanly distinguishes `deap@1.0.0` (CVE-2018-3749, `flows=1`) vs. `deap@1.0.1` (`207ms, flows=0`, pos-ctrl `208ms, flows=1`), `bmoor@0.8.11` (CVE-2020-7736, `flows=1`) & `bmoor@0.8.12` (CVE-2021-23558 `constructor.prototype` bypass, `flows=1`) vs. `bmoor@0.10.1` (`flows=0`, pos-ctrl `flows=1`), plus `flatnest@1.0.1` (CVE-2023-26135 `[Circular (__proto__)]` bypass), `object-collider@1.0.3` (CVE-2021-25914), and `lutils-merge@0.1.3` (GHSA-f7qw-5pvg-mmwp) with `flows=0` safe controls — bringing verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **70/70 (35/35)** with Node.js + positive-control verification.
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure library demos (`cve-bmoor-0811-proto-pollution`, `cve-bmoor-0812-bypass-pp`, `cve-deap-proto-pollution`, `cve-flatnest-proto-pollution`, `cve-object-collider-proto-pollution`, `cve-lutils-merge-proto-pollution`) plus 6 Wave 12 external modern library demos (`escape-html-esm`, `semver-esm`, `js-base64-esm`, `classnames-esm`, `kleur-esm`, `just-clone-esm`), bringing the analyzer to 151 curated presets (56 known insecure libraries & unsafe usages + 81 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D80. `Window` global root resolution, `Opaque` own-property shadowing of built-in prototypes, mixed-key `defineProperty` soundness, `Object.defineProperty`/`GlobalObjectCtor` `dynIdx`, sibling PHI sync, rest-param `_returnSpec`, & 12 live CDN demos

- **ECMA-262 §9.3.1 / HTML `Window` global root resolution (`src/default-typedb.js`, `src/transfer/props.js`).**
  Added `Function: { readType: 'GlobalFunctionCtor' }` to `Window.props` and added `dbRoot(db, instr.propName)` fallback for `obj.typeName === 'Window'` in `propLookupForVariant` so `window.Function.prototype.toString` and `globalThis.<Global>` resolve their actual global constructor instead of `BoundMethod('Window', 'Function')` (which previously threw a spurious definite `TypeError` on `.prototype`) while preserving `code`-sink detection for `window.Function(h)`, `new window.Function(h)`, and detached aliases.
- **ECMA-262 §10.1.8.1 `Opaque` own-property precedence over built-in prototypes (`src/transfer/props.js`).**
  Fixed a soundness bug in `propLookupForVariant` where `lookupUserBuiltinProto` short-circuited and discarded an `Opaque` receiver's own property (and taint) whenever `Object.prototype` had a user or computed write. Proven own keys (`instr.isOwnKey`, forwarded on `jsonDecoded` index lookups as well as concrete keys) now skip `lookupUserBuiltinProto`, and `Opaque` receivers that may hold unknown own properties (`jsonDecoded`, `Object`, indexed `Array`/`String`, or tainted non-primitive objects) join `opaqueOwnFallback()` with any inherited prototype value (likewise joining numeric `String` indices on non-concrete `StrPattern` values). Fixes the false negative on `arr-flatten-unflatten@1.1.4` (`CVE-2020-7713`, `flows=0 -> 1` in `182ms`, safe literal control `flows=0`).
- **Mixed concrete+opaque `Object.defineProperty`/`Reflect.defineProperty` key soundness, `defineOwnOnly` + per-cell `dynIdx` + `GlobalObjectCtor` coverage, & sibling PHI sync (`src/domain/state.js`, `src/transfer/{props,builtins/object,builtins/array}.js`, `src/transfer.js`, `src/worklist/refine.js`).**
  Fixed a soundness gap in `Object.defineProperty` and `Reflect.defineProperty` where mixed `Disjunct(Concrete, Opaque('String'))` keys ran only concrete candidates and dropped dynamic writes; tracked `exactDataDesc` / `exactWritableDataDesc` and per-cell `hasAccessor` / `hasNonWritable` metadata on heap and `dom:global:*` cells so `dynIdxKeyAndMeta` uses per-cell accessor/writability checks (rather than a global `_builtinProtoTouched` kill-switch) and covers `GlobalObjectCtor` for pure reads and `Object.defineProperty` (`defineOwnOnly = true`, strictly excluding sloppy assignment). Added `Array.isArray(Opaque('Array')) -> Concrete(true)` and iterative `syncSiblingPhis` in `refineForBranch` so local variables assigned inside short-circuit `&&`/`||` chains (`(b = Array.isArray(r[s])) !== Array.isArray(e[s])`) propagate post-refinement incoming values along proven predecessor edges.
- **Iterative rest-parameter `_returnSpec`, built-in constructor numeric indexing, & dense `jsonDecoded` array `forEach` `ownKeyOf` (`src/transfer/{interproc,props,builtins/array}.js`).**
  Generalized recursive-truncation return analysis from single direct parameter returns (`_returnsParamIndex`) to strictly iterative `_returnSpec` supporting direct parameters, unmutated rest-parameter constant indexing (`...t` -> `t[0]` verified clean via backwards CFG reachability), and constant primitive returns (`!1`, `null`, `undefined`), added ECMA-262 §20.1.2 numeric-index modeling on closed built-in constructors (`Object[i]`), and tagged dense `jsonDecoded` array iterator elements/indices as own properties per §25.5.1/§23.1.3.12. Eliminates the timeout on `deep-override@1.0.1` (`CVE-2021-25941`, `>8s timeout -> 998ms, flows=1`) vs. `deep-override@1.0.2` (`376ms, flows=0`, pos-ctrl `468ms, flows=1`), bringing verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **78/78 (39/39)** with Node.js + positive-control verification — adding `dotty@0.1.0` vs `0.1.2` (CVE-2021-25912), `json-pointer@0.6.0` vs `0.6.1` (CVE-2020-7709), `json8-merge-patch@1.0.1` vs `1.0.3` (CVE-2020-8268), and `deep-override@1.0.1` vs `1.0.2` (CVE-2021-25941), alongside `arr-flatten-unflatten@1.1.4` (CVE-2020-7713) and `@braintree/sanitize-url@5.0.2` (CVE-2021-23648).
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure library demos (`cve-dotty-proto-pollution`, `cve-json-pointer-proto-pollution`, `cve-json8-merge-patch-proto-pollution`, `cve-arr-flatten-unflatten-proto-pollution`, `cve-deep-override-proto-pollution`, `cve-braintree-sanitize-url-xss`) plus 6 Wave 13 external modern library demos (`mem-esm`, `just-pick-esm`, `just-safe-set-esm`, `just-camel-case-esm`, `p-timeout-esm`, `cva-esm`), bringing the analyzer to 163 curated presets (62 known insecure libraries & unsafe usages + 87 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D81. $O(N)$ `OneOf`/`mkFolded` & large-array `sort` soundness, dual must-throw exception lattice & `Disjunct` callee isolation, well-founded string-shrink stepping, generator/async intrinsic prototypes, primitive-string `toString`/`valueOf` peeling, & 12 live CDN demos

- **$O(N^2) \to O(N)$ `OneOf`/`mkFolded` & large-map memoization (`src/domain/{value,heap,state}.js`, `src/transfer/{operators,props}.js`).**
  Replaced $O(N^2)$ `uniq.some(Object.is)` in `mkFolded` (`operators.js`) with an $O(N)$ `Set` plus `hasNegZero` boolean preserving exact `Object.is(-0, +0)` semantics; added lazy `WeakMap`-cached membership tables (`_oneOfLookupCache`) for `OneOf` `leq`, `join`, and `widen` (`value.js`); and memoized repeated `(va, vb)` field-pair comparisons/joins in `joinValueMap` / `valueMapLeq` (`heap.js`), `liveStateSubsumes` (`state.js`), and batched `OneOf` `applySetIndex` writes (`props.js`).
- **Large-array `Array.prototype.sort` `meta.any` deduplication & `exactLen` soundness (`src/transfer/builtins/array.js`, `src/transfer/cells.js`, `src/worklist.js`).**
  When `Array.prototype.sort` summarizes large arrays (`exactLen === null || exactLen > 256`) into `meta.any`, redundant numeric keys are cleared (preserving `length`, non-numeric own properties, and `nf['0']`, matching `toSorted`), while `inspectArrayCell` and exact array loops (`for-of` / `exactArrLoops`) guard against `meta.any` alongside `meta.widened` so element-enumerating built-ins always take the sound summarized-element path.
- **Dual must-throw exception lattice & `Disjunct`/`Proxy` callee `_instrThrew` isolation (`src/domain/state.js`, `src/transfer/interproc.js`).**
  Fixed the inverted `joinThrows` (`definite = !!(ta.definite && tb.definite)`, `may = !!(ta.may || tb.may || (ta.definite !== tb.definite))`) and aligned `throwsLeq`/`throwsSubsume` with the 3-element diamond lattice (`{throw} ⊑ {normal, throw}`, `{normal} ⊑ {normal, throw}`), and isolated per-variant `ctx._instrThrew` inside `invokeCalleeValue`'s `DISJUNCT` and `Proxy` fan-outs (marking definite throw only when every variant definitely throws, and propagating `gRes.threw`/`gRes.mayThrow` from `applyBuiltinMethodCall`). Eliminates false negatives whenever a polymorphic callee set mixes a throwing sentinel (e.g., `get-intrinsic` / `call-bind` `_e`) with valid callables.
- **Well-founded concrete string-shrink loop stepping (`src/worklist.js`).**
  Added structurally bounded `exactShrinkSpec` loop bucketing (`readShrinkMeasure`, `shrinkLoopOfBlock`, `shrinkLoopStates`) for loops stepping a pre-header materialized concrete string monotonically downward (`0 <= len < initLen` — bounded solely by the input string length with zero arbitrary caps per D14, widening on same-bucket re-arrival for guaranteed termination even on oscillating loops), with per-step `activeForInKey` allocation separation and `outerShrinkCand` preservation inside nested exact loops. Unlocks exact tokenization of real `mustache@4.2.0` templates (`Mustache.parse` 100% concrete tokens, `{{name}}` proved `0` flows while `{{{bio}}}` and URL-context `<iframe src="{{embed}}">` are flagged with Z3 PoCs).
- **ECMA-262 §27.5–27.7 generator & async intrinsic prototypes and §22.1.3.28/§22.1.3.34/§22.1.1.1 primitive-string identity peeling (`src/transfer/builtins/object.js`, `src/transfer/props.js`, `src/worklist/refine.js`, `src/transfer/interproc.js`).**
  Modeled `[[Prototype]]`, `.prototype`, and `isPrototypeOf` across `%AsyncFunction.prototype%`, `%GeneratorFunction.prototype%`, `%AsyncGeneratorFunction.prototype%`, `%GeneratorPrototype%`, `%AsyncGeneratorPrototype%`, `%IteratorPrototype%`, and `%AsyncIteratorPrototype%` (including `(async function(){}).prototype === undefined`), unblocking `esm.sh`'s `unenv` polyfills. Added `peelStringIdentityReg` in `refine.js` to propagate guard facts and concrete exclusions/equalities iteratively through untampered primitive-string `.toString()`, `.valueOf()`, and `String(s)` calls (strictly refusing objects, `Opaque(null)`, tampered prototypes, and shadowed `String`), plus `refineClosureCellIfRead` in `applyParamAddedSan`. Cleanly separates `libnested@1.5.0` (CVE-2020-28283, `flows=1`) vs. patched `libnested@1.5.2` (`flows=0`) and `deep-get-set@1.1.0` (CVE-2020-7715, `flows=1`) vs. patched `1.1.1` (`flows=0`), bringing verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **82/82 (41/41)**.
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure / unsafe-usage demos (`cve-mustache-unsafe-templates`, `cve-deep-get-set-proto-pollution`, `cve-libnested-proto-pollution`, `cve-deep-set-proto-pollution`, `cve-set-deep-prop-proto-pollution`, `cve-patchmerge-proto-pollution`) plus 6 Wave 14 external modern CDN library demos (`tiny-invariant-esm`, `flatted-esm`, `html-escaper-esm`, `ulid-esm`, `colord-esm`, `big-js-esm`), bringing the analyzer to 175 curated presets (68 known insecure libraries & unsafe usages + 93 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D82. Closure-cell scalar recursion widening, `this`-property `dynIdx` & `typeof` return splitting, $O(N \log N)$ bulk `joinMany`/`Object.keys`/`concatFacts`, $O(1)$ incremental cell hashing, primitive `hasOwnProperty` own-values, & 12 live CDN demos

- **Closure-cell scalar recursion progress & back-edge widening (`src/transfer/interproc.js`, `src/domain/state.js`).**
  Added `capScalarMap` / `hasFreshCapScalar` tracking and `widenScalarPair` across recursive `callStack` back-edges (`callStackContains` guarded by `!frame.hasFreshCapScalar`) so recursive synchronous/async closure workers stepping a captured scalar cell (`done = true`, `i++`) execute their first updated recursive step exactly and widen changed scalar cells into finite lattice height (`Interval` / `Opaque('Boolean'|'String')`) on subsequent re-entries for guaranteed finite termination with zero arbitrary caps (D14). Unlocks real `p-map@7.0.3` CDN analysis (`#safe` `0` flows vs `#unsafe` `1` flow in `223ms, partial=false`, previously a silent false negative).
- **Plain-object & `this`-property `dynIdx`, interprocedural `rebindDynIdx`, & ECMA-262 §13.5.3 `typeof` return splitting (`src/worklist/refine.js`, `src/transfer/props.js`, `src/domain/state.js`, `src/worklist.js`, `src/transfer/interproc.js`).**
  Extended `peelSimpleDynRef` to resolve own non-getter plain-object field reads (`p:<objId>:<prop>`, `rp:this:<prop>` for `OP.GET_THIS && !isNewTarget`, and `rp:<reg>:<prop>`, including `Disjunct` of plain heap objects with full multi-cell `cellIds` invalidation in `dynIdxKeyAndMeta`), added interprocedural `rebindDynIdx` across call entry, `hasDiscriminatedExitSplits`, exit adoption, and `splitOutputs` (bypassing summary cache when `dynIdx` flows in or out), and added finite ECMA-262 §13.5.3 `typeof` return splitting (`UN_OP('typeof', innerReg)` returning a 2–8 tag `OneOf` that narrows `dynIdx` or a parameter). Cleanly separates `deepref@1.1.1` (`CVE-2020-28274`, `flows=1`) vs. patched `deepref@1.2.2` (`158ms, flows=0`, pos-ctrl `flows=1`).
- **$O(N \log N)$ bulk `joinMany`, $O(1)$ incremental value-map hashing, & elimination of $O(N^3)$/cartesian blowups (`src/domain/{value,heap}.js`, `src/transfer/{cells,interproc,builtins/object,builtins/string-regexp}.js`, `src/taint-facts.js`).**
  Extended `joinMany` to batch all `Concrete`/`OneOf` primitives by type regardless of `formula`/`labels`/`sanitizedFor`/`assumptionIds` while preserving exact product-facet and single-value formula semantics; added order-independent 64-bit `_valueMapHashMemo` hashes updated in $O(1)$ across `cellWithMap`/`cellDeleteMap` paired with collision-safe `matchEntrySnap(..., 0)` and exact structural `cellsEquivalentForCache`; replaced the $O(N^3 \log N)$ `maybeAbsent` key-shift loop in `Object.keys`/`values`/`entries` with structural `defCount === 0` `meta.any` summarization and monotone two-pointer `D.joinMany`; switched `OneOf<string>` pointwise dispatch in `string-regexp.js` to bulk `D.joinMany`; and deduplicated left-operand literal descriptors by exact finite HTML/URL/content equivalence class in `taint-facts.js` `concatFacts`. Drops `ansi-to-html@0.7.2` (with 2,125-entry `entities` table) from a >60s synchronous hang to `2.8s, partial=false`.
- **ECMA-262 §6.1 / §10.4.3 / §20.1.3.2 primitive own-property handling in `collectOwnObjectValues` & `!forWrite` `dynIdxKeyAndMeta` (`src/domain/state.js`, `src/transfer/props.js`).**
  Modeled `String` own properties (1-char indices preserving taint + `length`) and empty non-string primitive own properties in `collectOwnObjectValues` and covered pure (`!forWrite`) primitive variants in `dynIdxKeyAndMeta` / `dynCovId` (invalidated on any `<Prim>.prototype` mutation) while faithfully preserving ECMA-262 Annex B §B.2.2.1.2 step 3 (`prim["__proto__"] = {}` silent no-op even in strict mode, which surfaced a real `String.prototype` / `Number.prototype` pollution bypass in `flattenizer@1.1.1`).
- **12 new curated live CDN demos & CVE parity (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure library demos (`cve-deepref-proto-pollution` CVE-2020-28274 vs `1.2.2`, `cve-extend2-proto-pollution` CVE-2021-23568 vs `1.0.1`, `cve-confinit-proto-pollution` CVE-2020-7638 vs `0.4.0`, `cve-y18n-proto-pollution` CVE-2020-7774 vs `4.0.1`, `cve-set-object-value-proto-pollution` CVE-2020-28281 vs `0.0.6`, and `cve-flattenizer-proto-pollution` CVE-2020-28279) — bringing verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **92/92 (46/46)** — plus 6 Wave 15 external modern CDN demos (`p-map-esm`, `p-retry-esm`, `camelcase-esm`, `decimal-js-light-esm`, `tiny-lru-esm`, `escape-goat-esm`) and corrected `cve-dot-notes-proto-pollution`'s label to `CVE-2020-7717`, bringing the analyzer to 187 curated presets (74 known insecure libraries & unsafe usages + 99 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D83. Regex NFA special-key exclusion & `globalRemovedCharSet`, transitive nested-closure lexical slots, CSS `style` / `endtagwait` / `exactWrap`, non-global `replace` 0-match & `WeakMap` Promise-key soundness, closure-capture recursion intrinsics, inherited-key & `hasOwnProperty.call` `dynIdx`, function `fnCell` accessors, & 12 live CDN demos

- **Global regex removed-character proofs, $O(|s|\cdot|NFA|)$ `nfaMayAccept`, non-global `replace` 0-match soundness, & compact case-insensitive SMT DFA (`src/regex.js`, `src/taint-facts.js`, `src/transfer/builtins/string-regexp.js`).**
  Added `globalRemovedCharSet(ast, flags)` (ECMA-262 §22.2.5.8: requires `!flags.y` and `lengthRange(ast).min >= 1` so no zero-width match skips characters via `AdvanceStringIndex`, stripping UTF-16 surrogates under `/u`/`/v`) and $O(|str|\cdot|NFA|)$ sound over-approximate `nfaMayAccept(nfa, str, flags)` to prove `!__proto__`/`!constructor`/`!prototype` on regex guards, `replace` callback `matchArg`, and `match`/`exec` results. Fixed a real soundness bug in non-global `String.prototype.replace(pat, fn)` where `curState = r.state` discarded the 0-match branch (now joins `D.joinStates(curState, r.state, ctx.typeDB)`), allowed `Disjunct` primitive/string arguments in `String.prototype.concat`, and lowered finite case-insensitive regex guards directly to SMT-LIB 2.6 `str.in_re` DFAs (eliminating Z3 WASM timeouts on `/^https?:\/\//i`).
- **Transitive nested-closure lexical slot identity & exact-array loop offset/shrink handling (`src/ir/scope.js`, `src/transfer/interproc.js`, `src/worklist.js`).**
  Propagated root lexical binding identity (`originSlotKey`, `originFn`) across arbitrary transitive closure nesting depths (`init -> wrap -> inner`), tracked `_mutatedOrHoistedSlots` on the declaring function (`recordDyingFrameSlots` / `runCaptureFixup`), and resolved late-initialized/hoisted outer bindings in `resolveCaptureValue` and `buildCallbackInitState` (fixing both `entities@2.2.0` `encodeXML` precision and missed XSS through 2-level nested hoisted closures). Extended `detectExactArrayLoops` to peel positive integer offsets (`i < arr.length - k`) and handle concrete shrunk arrays (`splice`).
- **WHATWG HTML §13.2.5.7 `endtagwait`, CSS `style` attribute class `'s'`, & exact single-hole `exactWrap` concatenation associativity (`src/domain/positional-facts.js`, `src/domain/product.js`, `src/transfer/operators.js`, `src/taint-facts.js`).**
  Separated `style="..."` attributes as class `'s'` requiring `quoteOk && C_CSS && !&` (certifying numeric hex colors while still flagging `escapeHtml` CSS injection and `CSS.escape` quote breakout), added sound `endtagwait` state for untainted closing tags `"</" + trustedTag + ">"` (returning to `data` only on immediate `>`), and added `exactWrap: true` on single-hole `StrPattern` wrappers to associate nested template concatenations cleanly. Unlocks `ansi-to-html@0.7.2` (`CVE-2026-55437` pattern) distinguishing safe `new Convert({ escapeXML: true }).toHtml(raw)` (`0` flows) from unsafe default `new Convert().toHtml(raw)` (`1` flow with Z3 PoC) in the same file (`3.7s, partial=false`).
- **Closure-capture intrinsic discovery, ECMA-262 §B.2.2.1/§20.1.3.1 inherited-key & `hasOwnProperty.call` `dynIdx`, function `fnCell` accessors, `WeakMap`/`WeakSet` Promise keys, & primitive scalar WebIDL properties (`src/transfer/{interproc,primitives,props,builtins/collections}.js`, `src/worklist.js`, `src/worklist/refine.js`).**
  Extended `collectIntrinsicIds` to inspect closure `captures` across higher-order mutual recursion (`merge -> each -> cb -> merge`), fixing the false negative on `predefine@0.1.2` (`CVE-2020-28280`, `377ms, flows=1` vs. patched `0.1.3` `88ms, flows=0`). Added `refineKeyNotInheritedSpecial` (proving `!__proto__`/`!constructor` when `obj[k]` is falsy/`undefined`/`null` on untampered non-builtin plain objects/Arrays inheriting strictly from `Object.prototype`/`Array.prototype`), generalized `hasOwn` `ownAbsent` across disjunctive plain objects with safe `computedWriteKey`, split `Object.prototype.hasOwnProperty.call(o, k)` boolean returns (`isRefinableBoolReturn` + `dynIdx` diff check), and reordered `ev.dynIdx` / `reboundExitDyn` rebinding AFTER parameter register narrowing so `D.setReg` no longer invalidates rebound caller `dynIdx` entries — cleanly separating `@eivifj/dot@1.0.2` (`CVE-2020-7639`, `164ms, flows=1`) vs. patched `1.0.3` (`102ms, flows=0`, pos-ctrl `flows=1`), bringing verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **96/96 (48/48)**. Fixed `accessorClosures` in `primitives.js` to walk function `fnCell` and `Function.prototype` accessors per §10.2/§10.1.8 (fixing a false negative on `smart-extend@1.7.4`), stopped unwrapping `Promise` keys in `WeakMap`/`WeakSet` per §24.3.3.5/§24.4.3.1 (fixing a false negative on `delay@6.0.0`), and attached `TF.NUM_ATOM` to labeled primitive `Number`/`Boolean`/`BigInt` WebIDL/built-in property reads (`Response.status`).
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure / unsafe-usage demos (`cve-ansi-to-html-unsafe-default` CVE-2026-55437 safe vs. default XSS, `cve-predefine-proto-pollution` CVE-2020-28280 vs `0.1.3`, `cve-eivifj-dot-proto-pollution` CVE-2020-7639 vs `1.0.3`, `cve-fun-map-proto-pollution` CVE-2020-7644, `cve-node-extend-proto-pollution` CVE-2018-16491, `cve-mout-deepmixin-proto-pollution` CVE-2020-7792) plus 6 Wave 16 external modern CDN demos (`delay-esm`, `filesize-esm`, `ipaddr-js-esm`, `nanoclone-esm`, `p-waterfall-esm`, `p-series-esm`), bringing the analyzer to 199 curated presets (80 known insecure libraries & unsafe usages + 105 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D84. Built-in prototype dynamic accessors & integrity (`Object.freeze`), frozen-state `Disjunct` callee/constructor fan-out, `~nonspecial` concat fact, negated `hasOwnProperty` (`absentOwn`) & dynamic `__proto__` setter, recursive-allocation non-witness, & 12 live CDN demos

- **ECMA-262 §10.1.6.3 / §10.1.8.1 built-in prototype accessor walk & dynamic accessor tracking (`src/transfer/primitives.js`, `src/transfer/builtins/object.js`, `src/transfer/props.js`).**
  Extended `accessorClosures` to walk implicit built-in prototypes (`builtin:Object.prototype`, `builtin:Array.prototype`, `builtin:RegExp.prototype`, `builtin:Map.prototype`, `builtin:Set.prototype`, `builtin:Promise.prototype`, `builtin:Error.prototype`, `builtin:Function.prototype`) and `Class:proto -> builtin:Object.prototype`, respecting `absentOwn`/`maybeAbsentFields` and collecting `dynamicGetter`/`dynamicSetter` (marking `foundClosures.mayMiss = true` whenever accessors may miss so `applyGetProp`/`applyGetIndex`/`writePropCore` soundly join fallback lookups and writes). Updated `defineDynamicPropOnTargets` to materialize cells for untouched `builtin:*`/`*:proto` prototype targets, enforce `frozen`/`nonExtensible`, and store `meta.dynamicGetter`/`meta.dynamicSetter`. Fixes the false negative on `set-getter@0.1.0` (`CVE-2021-25949`, `209ms, flows=1`).
- **ECMA-262 §7.3.15 / §20.1.2.6 / §28.1.10 untouched built-in prototype integrity & dynamic write enforcement (`src/transfer/builtins/object.js`, `src/transfer/props.js`).**
  Materialized initial cells for untouched `builtin:*`/`*:proto` targets in `Object.freeze`/`seal`/`preventExtensions` and `Reflect.preventExtensions` instead of no-oping, and enforced `cell.frozen` (no-op + `markMayThrow`) and `cell.nonExtensible` (update matching existing writable fields only, no new `computedWrite`/`any`/array growth) in `applySetIndex`. Cleanly separates `objutil@2.17.3` (`CWE-1321`, `1163ms, flows=1`) vs. patched `objutil@2.17.4` (`Object.freeze(i.__proto__)`, `618ms, flows=0`, pos-ctrl `flows=1`).
- **ECMA-262 §13.3.6.1 / §13.3.5.1.1 frozen-state `Disjunct` callee & constructor fan-out (`src/transfer.js`, `src/transfer/interproc.js`, `src/transfer/construct.js`).**
  Wired `isDefinitelyNotCallable` into `invokeCalleeValue`, generalized `applyConstructValue` `Disjunct` constructor fan-out beyond `boundCall` to all `Disjunct` constructors (marking definite `TypeError` on non-constructible primitives both singly and inside `Disjunct`s, and forwarding `newTarget`), and called `state = D.freezeState(state)` prior to `Disjunct`/Proxy fan-out loops so a throwing variant never mutates `state.throws` in place for sibling variants. Eliminates the false positive on `crc-32@1.2.2` (`String(CRC32.str(raw))` `0` FP vs. raw `1` flow in `266ms`) and fixes silent false negatives on polymorphic `new (cond ? A : B)()` constructors.
- **Concatenation-closed `~nonspecial` key character fact (`src/taint-facts.js`).**
  Added `T_NONSPECIAL = '~nonspecial'` (monotone under left/right concatenation) whenever either operand definitely contains a character outside the `__proto__`/`constructor`/`prototype` alphabet (`{_, c, e, n, o, p, r, s, t, u, y}`), emitting `!__proto__`, `!constructor`, and `!prototype` while remaining 100% sound on `"__pro" + "to__"`. Proves patched `set-getter@0.1.1` safe (`167ms, flows=0`, pos-ctrl `flows=1`).
- **ECMA-262 §20.1.3.2 negated `hasOwn`/`hasOwnProperty` refinement (`absentOwn` & prototype-only `dynIdx`), §B.2.2.1.2 dynamic `o[k] = protoObj` `__proto__` setter, & known default built-in prototype join/`leq` (`src/domain/{heap,state}.js`, `src/worklist/refine.js`, `src/transfer/props.js`).**
  Added monotone `absentOwn` (`FrozenSet<string>`) to heap cells (cleared on field/accessor/summary writes, intersected on join, hashed in cache fingerprints) and prototype-only `dynIdx` refinement on negated `hasOwn`/`hasOwnProperty` checks (handling both singleton and `Disjunct`/summary receivers); in `applySetIndex`, when `!defineOwnOnly && keyCouldBeSpecial(key, '__proto__', '!__proto__')` on a plain object inheriting `Object.prototype`, weakly joins object/`null` variants of `val` into `cell.protos`; materialized known default built-in prototypes (`builtin:Object.prototype` / `builtin:Array.prototype`) in `joinObject` & `objectCellLeq` instead of degrading to `protoUnknown`, and allowed `defineOwnOnly` (`Object.defineProperty`) `dynIdx` on accessor-free custom-prototype chains per §10.1.6.3. Cleanly separates `dottie@2.0.6` (`CVE-2026-27837` incomplete-fix bypass of `CVE-2023-26132`, `309ms, flows=1`) vs. patched `dottie@2.0.7` (`173ms, flows=0`, pos-ctrl `flows=1`), alongside `just-safe-set@2.2.1` (`CVE-2021-25952`, `124ms, flows=1`) vs. `2.2.2` (`56ms, flows=0`, pos-ctrl `flows=1`), bringing verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **104/104 (52/52)**.
- **Recursive-allocation non-witness & `proto:Object.prototype` intrinsic tracking (`src/transfer/interproc.js`).**
  Excluded fresh objects allocated inside an already-recursive activation from counting as decreasing tree witnesses in `isEmptyOrWidenedContainer` while recording `'proto:Object.prototype'` in `collectIntrinsicIds` for non-nullProto plain objects (preserving soundness when an `Object.create(null)` root nests a plain `{}` child). Cuts `@phun-ky/defaults-deep@2.0.4` from `11.0s` to `6.4s` (`partial=false, flows=1`).
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure library demos (`cve-dottie-206-proto-bypass` CVE-2026-27837 vs `2.0.7`, `cve-set-getter-proto-pollution` CVE-2021-25949 vs `0.1.1`, `cve-objutil-proto-pollution` CWE-1321 vs `2.17.4`, `cve-just-safe-set-proto-pollution` CVE-2021-25952 vs `2.2.2`, `cve-dot-access-proto-pollution` CVE-2026-107701, `cve-record-like-deep-assign-pp` CVE-2021-23402) plus 6 Wave 17 external modern CDN demos (`p-pipe-esm`, `just-kebab-case-esm`, `just-flatten-it-esm`, `yocto-queue-esm`, `fnv1a-esm`, `crc-32-esm`), bringing the analyzer to 211 curated presets (86 known insecure libraries & unsafe usages + 111 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D85. Boxed `new String` & `JSON.parse` reviver fixpoint, strict-equality key-guard soundness & `Array.prototype.every` `elemTypes` narrowing, `Object.assign` `protoOpaque` vs. spread `restOmit`, `Array()` / `Function.length` / structural `exactArrLoops`, `replace` non-substring special-key preservation, & 12 live CDN demos

- **ECMA-262 §22.1.1.1 boxed `new String` objects, §25.5.1 `JSON.parse` reviver fixpoint, `Disjunct` non-callable pruning, & destructured `Object.keys` (`src/transfer/{construct,eval-ops,props,typedb-calls,builtins,interproc}.js`, `src/transfer/builtins/{core,string-regexp,array,object}.js`, `src/domain/{heap,value}.js`, `src/worklist/refine.js`).**
  Modeled `new String(val?)` as a boxed String Exotic Object (`builtinBase: 'String'`, `proto: 'builtin:String.prototype'`, `meta.primitiveValue`, numeric index reads per §10.4.3.5, unboxing in `coerceObjectToPrimitive`, `handlePrimitives`, and `string-regexp.js`), preserved `builtinBase` in `joinObject`/`objectCellLeq`, and distinguished primitive `Opaque('String')` from boxed `Object('String')` in `refineInstanceof`/`refineNotInstanceof`. Upgraded `applyJsonReviver` to populate summary revived `Object`/`Array` cells during its fixpoint, added `TypeError` pruning for the 12 standard `Array` iteration methods on primitive/boxed-primitive receivers (preserving the E1 `opaque-call` contract on arbitrary unknown methods) and for `null`/`undefined`/provably-non-callable `Disjunct` receiver variants, exposed `Array.__proto__`/`Array.constructor` on non-numeric dynamic reads while keeping numeric reads clean, and forwarded `args`/`spreadAt` in `dispatchBuiltinBoundMethod` so destructured `const { keys } = Object; keys(t)` preserves `ownKeyOf`. Cleanly separates `flatted@3.4.1` (`CVE-2026-33228`, CVSS 9.8, 1-char `n[l]` -> `n[+l]` patch; `880ms, flows=1`) vs. patched `3.4.2` (`308ms, flows=0`, pos-ctrl `264ms, flows=1`).
- **ECMA-262 §7.2.15 vs. §7.1.19 strict key-guard soundness, `elemTypes` lattice facet & `Array.prototype.every` narrowing, & rest-spread `paramTruth` propagation (`src/worklist/refine.js`, `src/worklist.js`, `src/domain/{product,value}.js`, `src/transfer/{props,frame-env,interproc,builtins/array}.js`).**
  Fixed a critical soundness bug in `refine.js`: strict `k !== '__proto__'`/`'prototype'`/`'constructor'` now attaches `SPECIAL_KEY_FACT_SETS` only when `isDefinitelyPrimitiveKey(refined)` holds, so an untyped JSON array element `["__proto__"]` (which passes strict `!== "__proto__"` yet coerces via `ToPropertyKey` to `"__proto__"`) is soundly caught. Added the `elemTypes` identity facet on `Opaque('Array')` (honored on numeric element reads in `props.js`), emitted heap-pure `splitOutputs` narrowing `elemTypes` from `Array.prototype.every`/`some` predicates (and recognized boolean `OneOf` in `worklist.js#isBoolVal`), and propagated `paramTruth` across untouched rest-spread assertion wrappers (`function check(...e) { ok(...e); }` via `_currentRestEntry` in `FRAME_ENV_KEYS` and `instr.spreadAt`). Cleanly separates `set-in@2.0.1` (`CVE-2026-26021`, CVSS 9.4, `[["__proto__"], "banner"]` bypass; `1780ms, flows=1`) vs. patched `2.0.5` (`224ms, flows=0`, pos-ctrl `261ms, flows=1`).
- **ECMA-262 §20.1.2.1 `Object.assign` `protoOpaque` vs. `{ ...r }` + `Object.keys` `restOmit`, & §25.5.1 JSON Symbol absence (`src/transfer/builtins/object.js`, `src/transfer/{props,eval-ops}.js`).**
  Recorded `meta.protoOpaque` on `Object.assign` targets inheriting `Object.prototype` when copying opaque/JSON sources that may carry own `"__proto__"` (triggering the `Object.prototype.__proto__` setter, unlike object spread `CreateDataPropertyOrThrow`), ignored `restOmit` on prototype-walking reads when `protoOpaque` is present, intersected `restOmit` across dynamic `Object.keys`/`getOwnPropertyNames` cells (also recording deleted own keys in `deletePropFromObjectCellResult` and pruning overwritten keys in `applySetIndex`), and proved Symbol keys absent on untampered plain JSON objects in `evalObjectHasKey`. Cleanly separates `defu@6.1.4` (`CVE-2026-35209` / `GHSA-737v-mqg7-c878`, `1740ms, flows=1`) vs. patched `6.1.5` (`2200ms, flows=0`, pos-ctrl `2089ms, flows=1`).
- **ECMA-262 §23.1.1.1 `Array(...)` call, §15.2.4 `Function.length` (`ExpectedArgumentCount`), structural `exactArrLoops` bounds, & O(diff) `mergeDeadRegs` / same-formula 1-diff merging (`src/transfer/builtins/core.js`, `src/transfer/props.js`, `src/worklist.js`, `src/domain/state.js`).**
  Delegated global `Array(...)` calls without `new` to `applyConstructValue` per §23.1.1.1; modeled exact own `Function.length` (`ExpectedArgumentCount` stopping at the first `AssignmentPattern`/`RestElement`) and explicit `Function.name` on closures in `props.js`; generalized `detectExactArrayLoops` to resolve pre-loop length PHIs and loop-body indexed arrays (`arr[idx]` / `arr[offset + idx]`) while enforcing `curLen >= maxLen` + full materialization at runtime (strictly D14 cap-free); switched `mergeDeadRegs` to `trieForEachDiff` for large `deadFilter` sets; and allowed lossless 1-diff variant merging in `tryMergeVariantStates` when both sides carry the identical symbolic formula AST preserved by `join`. Cuts `lodash.template@4.5.0` (`CVE-2021-23337`) from ~45s to `2.0s` (`partial=false, flows=2` on `variable` -> `Function()` RCE; `0.7s, flows=0` on tainted data with static `variable`).
- **Exact non-substring special-key exclusion preservation in `String.prototype.replace`/`replaceAll` (`src/taint-facts.js`).**
  Extended `replaceFacts` (for `$`-free literal replacements) and `replaceCallbackFacts` (for concrete/finite primitive callback outputs) to preserve `!__proto__`, `!constructor`, and `!prototype` (and `~nonspecial`) when every possible replacement string `r` is non-empty and not a substring of the excluded key `K` (since 0 matches leaves `x !== K` unchanged and `>= 1` matches embeds `r` into the output; adversarial replacements like `"_"` or `""` still drop the exclusion and flag pollution). Cleanly separates `jsonpointer@4.1.0` (`CVE-2021-23807`, `477ms, flows=1`) vs. patched `5.0.0` (`199ms, flows=0`, pos-ctrl `245ms, flows=1`), bringing verified runnable vulnerable-vs-patched prototype-pollution CDN pairs to **112/112 (56/56)**.
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure / unsafe-usage demos (`cve-flatted-341-proto-leak` CVE-2026-33228 vs `3.4.2`, `cve-set-in-201-array-proto-bypass` CVE-2026-26021 vs `2.0.5`, `cve-defu-614-proto-shadowing` CVE-2026-35209 vs `6.1.5`, `cve-lodash-template-450-rce` CVE-2021-23337, `cve-hogan-302-template-rce` CWE-94, `cve-jsonpointer-410-proto-pollution` CVE-2021-23807 vs `5.0.0`) plus 6 Wave 18 external modern CDN demos (`radix3-esm` with live `fetch()` trace + `connect-src`, `strnum-esm`, `pretty-ms-esm`, `strip-json-comments-esm`, `p-reflect-esm`, `just-map-values-esm`), bringing the analyzer to 223 curated presets (92 known insecure libraries & unsafe usages + 117 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D86. $O(V+E)$ cyclic `ToPrimitive` & bulk `Disjunct` joins, nested-loop `latchJoin`, `jsonDecoded` non-callability, Unicode case-folding preimages, Annex B `hasOwnProperty`/`definedOwnProto` + `applySetIndex` transient `prevDynEntry` snapshot, & 12 live CDN demos

- **Iterative $O(V+E)$ cyclic array `ToPrimitive`, bulk `joinMany` batching, & nested-loop `latchJoin` (`src/transfer/eval-ops.js`, `src/domain/value.js`, `src/transfer/props.js`, `src/worklist.js`).**
  Replaced the factorial $O(V!)$ recursive `absorb` traversal in widened/dynamic-length `Array.prototype.toString` coercion with an iterative `seenObjs` worklist preserving every nested taint label, deduplicated assumption ID, getter, Proxy, boxed primitive, and custom `Symbol.toPrimitive`/`toString`/`valueOf` side effect; batched `Disjunct` membership fast-paths and `joinMany` bulk construction in `value.js` and `props.js`; and enabled `latchJoin` for non-exact inner loops nested inside outer exact loops (bucketing by enclosing live `noMergeRegs` and `outerShrinkCand` so outer-loop exactness is preserved). Unlocks `nested-object-assign@1.0.3` (`CVE-2021-23329`, >10s timeout -> `6.1s, flows=1`) vs. patched `1.0.4` (`603ms, flows=0`, pos-ctrl `550ms, flows=1`).
- **ECMA-262 §25.5.1 `jsonDecoded` non-callability & `KNOWN_JSON_PROTO_PROPS` guard (`src/transfer/typedb-calls.js`, `src/transfer/props.js`, `src/domain/value.js`).**
  Marked `jsonDecoded` `Opaque` values non-callable in `isNonCallableValue` and pruned impossible `typeof x === 'function' | 'symbol' | 'bigint'` and `x instanceof Function` branches to `BOTTOM`, while guarding inherited prototype property reads (`KNOWN_JSON_PROTO_PROPS`, e.g. `JSON.parse(s).slice`) so inherited methods never erroneously receive `jsonDecoded: true`.
- **Exact Unicode case-folding preimages & non-atom URL `concatPair` transitions (`src/worklist/refine.js`, `src/taint-facts.js`).**
  Added exact Unicode case-folding preimage refinement for `toLowerCase()`/`toUpperCase()` on `Opaque` Strings (exhaustively verified over all 1,114,112 code points `U+0000..U+10FFFF`: only `U+212A` under `toLowerCase()`, and `U+00DF`/`U+0131`/`U+017F`/`U+FB00..FB06` under `toUpperCase()`, fold non-ASCII to ASCII), pruning unsatisfiable case targets, preserving case-insensitive URL DFA states (`U:st:x:http`/`U:st:x:https`) when pure-ASCII preimage holds, and propagating negative special-key facts on `!wantMatch`; updated `concatPair` to advance decided URL prefix states via `urlAfterArbitrary` across non-atom tainted concatenations. Cleanly separates `valid-url@1.0.9` safe `isWebUri()` (`0` flows) vs. unsafe `isUri()` (`1` flow with Z3 PoC `javascript:alert(1)`).
- **ECMA-262 §20.1.3.2 / §7.1.19 / §6.2.5.6 / Annex B §B.2.2.1.2 `hasOwnProperty` + `definedOwnProto` + `dynIdx` `PutValue` preservation & `applySetIndex` transient `prevDynEntry` fix (`src/worklist/refine.js`, `src/domain/state.js`, `src/transfer/props.js`, `src/transfer/builtins/{core,object}.js`).**
  Fixed three interlocking soundness/precision gaps: (1) enforced `ToPropertyKey` coercion (`coerceObjectToPrimitive`) on object keys in `Object.hasOwn` and `Object.prototype.hasOwnProperty` and gated concrete allowlist narrowing on `hasOwnKeyIsPrim` so stateful `toString()` bypass keys are soundly caught; (2) marked `CreateDataProperty` writers (`JSON.parse` reviver, `Object.fromEntries`, `Reflect.set` with receiver, `Object.assign` propagation) with `definedOwnProto` and respected Annex B §B.2.2.1.2 + §7.1.18/§10.4.3 boxed-primitive own-property absence in `hasOwnProperty` special-key exclusion; (3) snapshotted `prevDynEntry` at the top of `applySetIndex` BEFORE transient (`!state._frozen`) in-place heap writes clear `state.dynIdx`, walked custom prototype chains in `dynIdxKeyAndMeta` for writes (verifying no Proxy, unknown proto, accessors, or non-writable properties per §10.1.9.1), and preserved `prim:<Prim>` coverage across `PutValue` writes per §6.2.5.6. Cleanly separates `madlib-object-utils@0.1.6` (`CVE-2020-7701`, `761ms, flows=1`) vs. patched `0.1.8` (`78ms, flows=0`, pos-ctrl `112ms, flows=1`) and `nestie@1.0.1` (`CVE-2021-25947` incomplete-patch `constructor.prototype` bypass, `169ms, flows=1`) vs. patched `1.0.3` (`318ms, flows=0`, pos-ctrl `117ms, flows=1`).
- **12 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 6 verified known-insecure / unsafe-usage demos (`cve-nested-object-assign-103-proto-pollution` CVE-2021-23329 vs `1.0.4`, `cve-madlib-object-utils-016-proto-pollution` CVE-2020-7701 vs `0.1.8`, `cve-nestie-101-constructor-bypass-pp` CVE-2021-25947 incomplete-patch bypass vs `1.0.3`, `cve-eta-1123-varname-rce` CVE-2022-25967, `cve-tmpl-104-template-rce` CWE-94, `cve-valid-url-109-javascript-uri` CWE-79 `isWebUri` vs `isUri`) plus 6 Wave 19 external modern CDN demos (`filter-obj-esm`, `split-on-first-esm`, `decamelize-esm`, `strip-bom-esm`, `onetime-esm` with live `fetch()` trace + `connect-src`, `just-unique-esm`), bringing the analyzer to 235 curated presets (98 known insecure libraries & unsafe usages + 123 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with Z3 PoC synthesis and `partial=false`.

### D87. Opt-in `budget` & `profile` (`trace.stats`) API, contravariant `implicitProtoKey` provenance & own-truthy key exclusion, `for..in` enumerable key exclusions, `Disjunct !==` & Promise `in` soundness, projected-path `splitSummaries`, & 6 live CDN demos

- **Opt-in caller-configured `options.budget` (`{ timeoutMs?, worklistSteps? }`) & `options.profile: true` (`trace.stats`) (`src/index.js`, `src/assumptions.js`, `src/pipeline/{context,schedule,finalize}.js`, `src/worklist.js`, `src/transfer/interproc.js`, `src/query.js`).**
  Added strictly opt-in `options.budget` (zero hidden caps when omitted, preserving D14) that degrades cleanly to `trace.partial = true` + `REASONS.BUDGET_EXCEEDED` (`soundness`, with exact `file:line` location) instead of throwing or hanging, and `options.profile: true` populating a deeply-frozen, JSON-serializable `trace.stats` (`durationMs`, `stages`, `worklist`, `budgetExceeded`, and sorted per-function `hotspots` with `file:line`, `steps`, `selfMs`, `calls`, `summaryHits`, `widenings`, `maxVariants`). Strictly validated with `TypeError` on malformed inputs.
- **ECMA-262 §10.1.8 contravariant `implicitProtoKey` provenance facet & §13.3.2/§7.1.2 `refineKeyNotInheritedSpecial` own definitely-truthy key exclusion (`src/domain/{product,value}.js`, `src/transfer/props.js`, `src/worklist/refine.js`, `src/transfer/interproc.js`).**
  Registered contravariant `implicitProtoKey` (`'__proto__' | 'constructor' | 'prototype'`) in `SEMANTIC_FACETS` and tagged implicit prototype/constructor lookup variants in `props.js` ONLY for primitive property keys (dropped on join with own-field `Object.prototype` and skipped for stateful object keys), plus `refineImplicitProtoKeyReads` so retrospective guards (`y = t[n]; if (notKeys[n]) continue;`) soundly drop unreachable implicit prototype variants while still flagging own `{ normal: Object.prototype }` and stateful `toString()` keys. Generalized `refineKeyNotInheritedSpecial` to exclude special keys whenever every target object variant holds an own definite truthy field (including `Object.create(null)` lookup tables) or inherits it from untampered `Object.prototype`/`Array.prototype`. Cuts `smart-extend@1.7.4` `extend.deep.notKeys(...)` / `extend.deep.filter(...)` from `10.6s (FP)` to `~0.6s (0 FP)` while flagging `extend.deep` (`flows=1`) and positive controls (`flows=1`).
- **ECMA-262 §14.7.5.6 `for..in` enumerable key exclusions, `evalObjectHasKey` closed built-in `in` & Promise non-unwrapping soundness, `operators.js` `Disjunct !==` soundness, & `jsonDecoded` / `_opaqueMetaMutated` / `refinedProps` precision (`src/transfer/{eval-ops,operators,props,builtins/object,interproc}.js`, `src/domain/{heap,state}.js`, `src/worklist/refine.js`).**
  Tracked enumerable key exclusions on `for..in` (`forInOf`, invalidated on `delete`/enumerable `__proto__`/polluted `Object.prototype`); added closed built-in constructor/bound-method `in` pruning (checking target/prototype mutations and untracked writes) and fixed a soundness bug where `evalObjectHasKey` unwrapped `Promise` instances to their fulfilled value (so `'then' in Promise.resolve(1)` and mutated `Promise.prototype` properties stay reachable); fixed a soundness bug in `operators.js#buildBinOpFormula` where `Disjunct([sym, const]) !== '__proto__'` collapsed to constant `F[true]` via `mkOr(..., true)` and pruned `catch` blocks; added `notNull`/`notArray`/`jsonOrProto`, `Opaque(Number)` relational narrowing + `refinedProps` mutation invalidation, `jsonDecoded` `Array.constructor` (invalidated on `Array.prototype.constructor` mutation), scoped `_opaqueMetaMutated`, `SMT.extractPathDelta`/`diffPathPrefix`, projected-path `splitSummaries` + single-param same-return bucket collapsing + `OP.GET_INDEX` live-receiver+key liveness in `isCallerArgLiveAfterCall`, and same-path path-unconstrained formula merging (preserving complementary-path concrete-primitive guards on entry-existing shared cells). Cuts `json-schema@0.4.0` HTML to `0.6s–2.3s (0 PP FP)` and `json-schema@0.3.0` (`CVE-2021-3918`) to `1.8s–6.3s (flows=1)`, and cleanly analyzes `fast-json-patch@2.2.1` (`CVE-2021-25945`) & `3.1.1` (`copy /constructor` bypass, `181ms, flows=1`).
- **6 new curated live CDN demos (`analyzer/index.html`, `analyzer/monaco-init.js`).**
  Added 4 verified known-insecure prototype-pollution demos (`cve-smart-extend-174-proto-pollution` CWE-1321, `cve-json-schema-030-proto-pollution` CVE-2021-3918, `cve-fast-json-patch-221-proto-pollution` CVE-2021-25945, `cve-fast-json-patch-311-copy-bypass` CWE-1321) plus 2 safe-control counterparts (`smart-extend-174-safe-esm`, `json-schema-040-esm`), bringing the analyzer to 241 curated presets (102 known insecure libraries & unsafe usages + 125 external modern CDN libraries + 14 built-in demos), all verified end-to-end across all four consumers with `partial=false`.

### D88. Indirect-channel `TaintFlow.via` provenance, executable prototype-pollution PoC synthesis, `createAnalyzer({ cacheModules })`, `dom-convert` multi-HTML / same-line trace reuse, & modular analyzer presets

- **Structured indirect-channel provenance `flow.via: ViaStep[]` (`src/domain/{product,value}.js`, `src/value-view.js`, `src/pipeline/{context,prepare}.js`, `src/transfer/{props,builtins,builtins/object,builtins/array,builtins/core,cast,operators,sinks}.js`, `src/worklist/refine.js`).**
  Registered meta-only provenance facets (`_via`, `_protoPath`, `_keySourceSym`) in `SEMANTIC_FACETS` (never affecting `leq`, fingerprints, or SMT formulas, and stripped from projected `ValueView`s). Whenever tainted data mutates a built-in prototype cell (`builtin:Object.prototype`, `builtin:Array.prototype`, …) via direct/computed assignment, `Object.defineProperty`, or `Object.assign`, the write records its exact traversal `keyPath` (`['__proto__']` vs `['constructor', 'prototype']` vs direct `['Object.prototype']`), `writeLoc`, and originating `writeKeySymbol` (preserving positive `Array.prototype.slice(k)` start offsets on split arrays per ECMA-262 §23.1.3.26, and originating object symbols on `for..in`/`Object.keys`). Inherited prototype gadget reads tag the value with frozen `ViaStep` records propagated through operators, string/array builtins, and inline HTML location remapping, and projected onto `TaintFlow.via` (always an array; `[]` for direct flows).
- **Executable prototype-pollution PoC synthesis & `via` rendering (`consumers/taint-report.js`).**
  Using strictly engine-produced `flow.via`, `trace.symbolTable`, `trace.sourceSchema`, and Z3 witnesses (zero hardcoded library/CVE knowledge), `taint-report` synthesizes genuinely executable PP payloads: JSON/structured deep-merge objects using `Object.defineProperty` (and `JSON.parse(...)` in structured `postMessage`/`history.state` reproducers so own `"__proto__"` keys survive JS object-literal semantics), `constructor.prototype` payloads when `__proto__` is blocked, concrete Z3 guard preservation (`{"mode":"apply","data":{"__proto__":{"banner":"..."}}}`), and delimiter-joined key paths (`__proto__.polluted`, `/__proto__/banner`) for split-based path setters. Both `buildReproducer` and `render()` display the `via` chain.
- **Analyzer-scoped IR module & external-fetch caching (`src/index.js`, `src/external.js`, `src/pipeline/{context,prepare}.js`).**
  Added opt-in `createAnalyzer({ cacheModules: true })`, reusing lowered IR modules (clearing the 3 per-run summary caches `_summaryCache`, `_ctorSummaryCache`, `_hasStructCache` while preserving pure CFG/liveness caches, with concurrency-safe busy guards) and successfully fetched external modules (keyed by loader/origin/header configuration). Exposed frozen `trace.stats.cache` (`moduleHits`, `moduleMisses`, `externalHits`, `externalMisses`) under `profile: true`, cleared by `analyzer.resetCache()` / `release()`.
- **`dom-convert` multi-HTML & same-line `<script>` trace reuse (`consumers/dom-convert.js`).**
  Matched inline `<script>` locations by exact byte-offset span `[posOffset, posOffset + bodyLen]` before line-range fallback, remapped `flow.via` locations, and removed the `htmlPaths.length <= 1` and same-line blockers so multi-page projects and minified single-line multi-`<script>` HTML pages reuse precomputed `options.trace` without redundant `analyze()` walks.
- **Modular `analyzer/presets/*` registry, live searchable preset picker, & Taint dock `flow.via` display (`analyzer/presets/{external,insecure,index}.js`, `analyzer/index.html`, `analyzer/monaco-init.js`, `analyzer/jsanalyze-bridge.js`, `analyzer/main.css`).**
  Extracted the 227 CDN presets (125 external + 102 known-insecure, exact 1:1 HTML `<optgroup>` parity) out of `analyzer/monaco-init.js` (shrinking it from 11,323 lines / 548KB to ~3,100 lines / ~128KB while keeping the 14 offline built-in demos in `DEMO_PRESETS` for 100% test compatibility), added a live multi-token `#presetSearch` filter over all 241 demos under strict `script-src 'self'`, and rendered clickable `flow.via` write/read site chips in the Taint dock (strictly DOM APIs, zero `.innerHTML =`).

### D89. Complete Function `[[Prototype]]` & dynamic index semantics, immutable `%Object.prototype%` / Proxy `instanceof` soundness, opaque-JSON `dynIdx` refinement & invalidation, multi-`typeNames` soundness, diagnostic `trace.stats` & JSON-array key-coercion PoCs, & 6 live CDN demos

- **ECMA-262 §10.4.7.1 immutable `%Object.prototype%`, §13.10.2 `Proxy` / custom-`[[Prototype]]` `instanceof` soundness, & §10.2 Function (`V.CLOSURE` / `boundCall` `fnCell`) `[[Prototype]]` & dynamic index semantics (`src/transfer/builtins/object.js`, `src/transfer/{props,eval-ops}.js`, `src/worklist/refine.js`).**
  Modeled `Object.getPrototypeOf`, `Object.setPrototypeOf`, `Reflect.setPrototypeOf`, `Object.prototype.isPrototypeOf`, `__proto__` reads/writes (static and dynamic), and dynamic `GET_INDEX`/`SET_INDEX` uniformly on `V.CLOSURE` and `boundCall` `fnCell`s (lazily materializing default `Function.prototype` / subclass prototypes and honoring `frozen`/`nonWritable`/`nonExtensible`/`nullProto`); enforced `%Object.prototype%` immutable-prototype exotic semantics (`Object.setPrototypeOf` and `__proto__ = <non-null obj>` definitely throw `TypeError`; `Reflect.setPrototypeOf(Object.prototype, x)` returns `true` iff `x === null`); and guarded `instanceof` evaluation and branch narrowing against `Proxy` cells (`getPrototypeOf` trap), custom `[[Prototype]]` chains (including `fnCell`), and custom `Symbol.hasInstance`.
- **ECMA-262 §25.5.1 JSON `typeof` narrowing, opaque-JSON `dynIdx` re-read refinement (`OPAQUE_JSON_COV_ID`) + mutation invalidation (`_userInvokeSeq` / `dropOpaqueDynIdx`), & multi-`typeNames` soundness (`src/domain/{value,product,state}.js`, `src/transfer/{props,interproc,builtins/object}.js`, `src/worklist.js`, `src/worklist/refine.js`).**
  Allowed `typeof j[k] !== 'object'` guards on untampered `jsonDecoded` containers to narrow re-reads of `j[k]` via `dynIdx` (`OPAQUE_JSON_COV_ID`) while dropping opaque `dynIdx` entries on every call (`dropOpaqueDynIdx`), user-function invocation (`_userInvokeSeq`), `j[k] = ...`, `Object.assign`, `Object.defineProperty`, or Proxy trap, and skipping `OPAQUE_JSON_COV_ID` during interprocedural `rebindDynIdx` so summary caching stays clean. Fixed a soundness bug where untyped `Opaque` (`typeName: null`) absorbing a typed `Opaque` (`O:String`) during widening treated covariant `typeNames` as exhaustive in `refineByTypeCore`/`refineInstanceof`/`refineNotInstanceof`; restricted `isPlainPrimitiveOpaque`/`isStringPatternOpaque` and checked `allTypeNames(v)` in `jsonOrProto`/`valueStaysInJsonClosure`/`noteDefinedOpaqueProp`. Added `_exitLiveRegs` filtering in `collectFunctionExitSummary` so exit-variant joins skip dead local SSA temps.
- **Deep `trace.stats` profiling diagnostics, consumer `budget`/`profile` forwarding, & JSON-array key-coercion PoC synthesis (`src/pipeline/{context,finalize}.js`, `consumers/{taint-report,csp-derive,fetch-trace,dom-convert}.js`).**
  Expanded opt-in `trace.stats` with `summaryMisses`, `summaryMissReasons`, `summaryStoreSkips`, `recFixpoints`, `maxDisjunctWidth`/`maxDisjunctSample`, `assumptionsByReason`, `precisionEvents`, `opaqueCalls`, `hotBlocks`, and per-function `inclMs`/`maxExitVariants`/`maxDepth`/`sampleMissDiff`; forwarded `options.budget` and `options.profile` across all four consumers; and added `taint-report` Case 1b JSON-array key-path synthesis using `flow.via[].keyCoercedNonString` to automatically produce executable nested-array bypass payloads (`[["__proto__"], "banner"]` / `[["constructor"], ["prototype"], "banner"]`).
- **6 new curated live CDN demos (`analyzer/presets/{insecure,external}.js`, `analyzer/index.html`).**
  Added 2 verified known-insecure array-key guard-bypass demos (`cve-set-value-301-array-bypass` CVE-2021-23440, `1.1s, flows=1`, executable PoC verified in Node; `cve-object-path-0115-array-bypass` CVE-2021-3805, `7.5s, flows=1`, executable PoC verified in Node) plus 4 patched safe controls with direct positive controls (`set-value-401-safe-esm` `0.66s`, `object-path-0118-safe-esm` `0.23s`, `lodash-merge-462-safe-esm` `0.73s`, `lodash-defaultsdeep-461-safe-esm` `0.73s` — all `0` prototype-pollution flows, `1` direct positive-control flow), bringing the analyzer to 247 curated presets (104 known insecure libraries & unsafe usages + 129 external modern CDN libraries + 14 built-in demos), verified across all four consumers with `partial=false`.

### D90. LiveSlotFrame snapshot & constructor soundness, dead fresh-local reclamation & zero-delta canonicalization, TypedArray/Map/Set intrinsics, transitive `__proto__` `dynIdx` & `!sub:*` substring exclusion, transitive closure-capture recursion, builtin fixpoint budgets, & 8 live CDN demos

- **LiveSlotFrame snapshot soundness, `exactNoOpFlowReplay` caching, epoch/cyclic-root memoization, & builtin fixpoint budget guards (`src/transfer/{interproc,construct,effects,sinks,eval-ops}.js`, `src/transfer.js`, `src/pipeline/context.js`, `src/domain/value.js`, `src/transfer/builtins/{array,string-regexp,core}.js`).**
  Fixed `slotReadSnap` / `matchSlotSnap` in both ordinary and constructor calls to read `LIVE_SLOT_FRAME_TAG` frames via `readLiveSlotFrame` (eliminating false `slotDiff` misses and fixing constructor summary cache invalidation when captured live slots mutate); tracked `_flowChangedCount` / `_recRollbackEpoch` so `exactNoOpFlowReplay` safely caches site+path+flowMeta-matching calls that emit only unchanged flows; memoized frozen `snapshotEpochs` / `epochCacheTag` per `ctx` via `WeakMap` and cyclic-root `valueFingerprint` outputs via root-only `WeakMap`s; and added `checkBudget(ctx.budget, null, null, false)` guards to all 8 builtin/iterator `while (true)` fixpoint loops (`array.js` × 5, `string-regexp.js` × 1, `core.js` × 1, `eval-ops.js` × 1) and polymorphic disjunct dispatch in `invokeCalleeValue` so tight caller budgets always terminate cleanly with `partial: true`.
- **Dead frame-local `Arguments` & unreachable fresh-local heap cell reclamation + zero-delta overlay canonicalization (`src/transfer/interproc.js`).**
  Reclaims unreachable frame-local `Arguments` and fresh-local (`preVal === undefined`) heap cells on callee exit via full transitive reachability BFS (preserving caller-supplied `thisValue`/`effectiveArgs`/`closureCaptures`, bidirectional implicit `:proto` sibling cells, `classChain`, `objId`/`fnCell`/`domCell`/`boundCall`, `_escapedObjIds`, and non-empty event/channel/generator roots), and canonicalizes zero-delta overlays back to `rawPreCallHeap` so pure helpers allocating local temporaries achieve `effHeapClean` / `siteFreeEntry` and converge on pass 2 (cutting `siteDiff` 15–36× and `heapCellDiff` 4–5× on real-world libraries).
- **ECMA-262 §10.4.5.11 / §10.4.5.15 / §23-25 `TypedArray`, `ArrayBuffer`, `DataView`, `Map`, `Set` semantics (`src/transfer/{alloc,construct,props,builtins/object}.js`).**
  Excluded prototype-inherited getter-only/non-writable intrinsic properties (`TypedArray.{length,byteLength,byteOffset,buffer,BYTES_PER_ELEMENT}`, `ArrayBuffer.byteLength`, `DataView.{buffer,byteLength,byteOffset}`, `Map`/`Set.size`) from `readPlainCellOwnEntries` while emitting exact `0..length-1` integer-index own entries for bounded-length `TypedArray`s; initialized `new TypedArray(arrayBuffer)` and BigInt TypedArrays with ECMA-262 zero elements (`0`/`0n`); protected getter-only intrinsic fields from ordinary `[[Set]]` overwrites (`markMayThrow`, no overwrite); enforced `IntegerIndexedElementSet` numeric coercion (`coerceTypedArrayWriteVal`) across named, computed, and `ONE_OF` writes (guarding the `ONE_OF` fast path against `TypedArray`/`ArrayBuffer`/`DataView`/`Map`/`Set`, `builtin:*` prototypes, and `__proto__`).
- **ECMA-262 §7.1.2 / §13.5.3 / §22.1.3 / §25.5.1 / Annex B §B.2.2.1 narrowing, `!sub:*` substring exclusion, transitive `__proto__` `dynIdx`, & transitive closure-capture recursion (`src/domain/{product,state,value}.js`, `src/taint-facts.js`, `src/worklist/refine.js`, `src/transfer/{interproc,builtins/string-regexp}.js`).**
  Removed the stale `!v.formula` blocker in `narrowSingleByTruthiness`, narrowed `jsonOrProto` under `typeof !== 'object'`, and relaxed multi-variant merges (`sameTopFormula`, `Array` in `plainDataObjectRefsMergeable`, De Morgan `computedWriteKey` key-exclusion preservation, `thrownSafeForSplit`, `argSymMutated`). Upgraded `isPlainObjectInheritingObjProto` to BFS over transitive plain-object prototype chains while rejecting own `'__proto__'` / `definedOwnProto` / accessors / `opaqueSource` and tracking `writeVal`'s cells in `dynIdx` `objIds` for full post-write invalidation. Added `!sub:__proto__` / `!sub:constructor` / `!sub:prototype` tokens established by primitive-string `indexOf`/`lastIndexOf`/`includes` (with no offset arg) and propagated through `TF.propagate('substring', ...)` (`split`, `slice`, `substring`, `trim`). Fixed a soundness bug in `collectIntrinsicIds` (`interproc.js`) by walking nested `CLOSURE` captures and `ClosureCell`s with cycle guards so recursive wrappers capturing inner helpers (`wrap -> f -> n`) do not prematurely cut off when an intrinsic target (`Object.prototype`) reaches an inner capture.
- **8 new curated live CDN demos (`analyzer/presets/{insecure,external}.js`, `analyzer/index.html`).**
  Added 3 verified known-insecure demos (`cve-merge-recursive-003-proto-pollution` CVE-2020-28460, `0.58s, flows=1, via=1`; `cve-keyd-134-proto-pollution` CVE-2020-28274, `0.33s, flows=1, via=2`; `cve-ansi-up-404-osc-xss` CVE-2021-3377 OSC 8 quote-breakout XSS, `2.25s, flows=1`) plus 5 safe/patched controls with direct positive controls (`merge-recursive-003-shallow-safe-esm` `0.61s`, `deephas-107-safe-esm` `0.10s`, `supermixer-103-mixin-safe-esm` `0.42s`, `defu-615-safe-esm` `0.69s`, `set-in-205-safe-esm` `1.58s` — all `0` prototype-pollution flows, `1` direct positive-control flow), bringing the analyzer to 255 curated presets (107 known insecure libraries & unsafe usages + 134 external modern CDN libraries + 14 built-in demos), all verified in real Node and across all four consumers with Z3 PoC synthesis and `partial=false`.

### D91. Anonymous-function `keepDeadRegs` & summary `ctxSideEffects` soundness, unknown-length `Array` mutators, JSON-escaped heap-cell tracking & `jsonDecoded` `dynIdx` writes, iterative §22.2.2 regex VM, intrinsic constructor hierarchy, & 9 live CDN demos

- **Anonymous-function `keepDeadRegs` & summary-cache `ctxSideEffects` replay (`src/worklist.js`, `src/transfer/interproc.js`, `src/domain/value.js`).**
  Fixed a critical interprocedural soundness bug where `keepDeadRegs` was previously enabled only for named functions with `_finalScope`, allowing intermediate merges in anonymous helpers (e.g. `kind-of` exported as `function(e) { ... }`) to retain stale parameter registers (`null`) that `interproc.js` then read at `OP.RETURN` to unsoundly narrow the caller's argument. Every non-top function now builds `fn._keepDeadRegs` (`fn.params` + `fn._finalSlotRegs` + `_finalScope`) and re-enqueues on explicit-`Set` dead-register growth in `insertVariant`. Also fixed a second critical soundness bug where `rollbackCtxForRecPass` cleared `_builtinProtoTouched` / `_protoWrites` before Pass 2 of recursive fixpoint and subsequent cached summary hits replayed polluted `builtin:*` cells without replaying `ctx` side-effect latches or `_protoWrites` deltas; summary entries now record and replay `ctxSideEffects` (`bpTouched`, opaque latches, `_protoWrites` delta, and JSON-escaped object IDs). Fixed lattice soundness in `leq()` (`typeNamesLeq` + `isPrimSubsumingOpaque`) so $b \sqsubseteq \text{widen}(a, b)$ holds for multi-`typeNames` and primitive-subsuming opaques, fixed `disjunct()` `KEY_EXCL_TOKS` reflexivity and `strPattern` subsumption, and added widening passes 2–5 before `pass6TopFallback`.
- **ECMA-262 §23.1.3 unknown-length `Array` mutators, §20.1.2.11 `Object.getOwnPropertySymbols`, §22.2.2 iterative regex VM, & intrinsic constructor hierarchy (`src/transfer/builtins/{array,object,string-regexp}.js`, `src/regex.js`, `src/default-typedb.js`, `src/transfer/{primitives,construct,typedb-calls,eval-ops,props,alloc}.js`).**
  Fixed `Array.prototype.shift`, `pop`, `unshift`, and `splice` on unknown-length (`exactLen === null`) arrays to update `maybeAbsentFields` and fold shifted indices into `meta.any` with finite lattice height (eliminating dead-code loop exits after `split().shift()` while preserving termination on unbounded `unshift()` loops), and added summary-array iteration coalescing (`coalesceSummaryIterVariants`) for polymorphic array receivers. Fixed `Object.getOwnPropertySymbols` to throw `TypeError` on nullish receivers, return exact `[]` (`length: 0`) for JSON-decoded / boxed-primitive / symbol-free heap objects, and `Symbol`-typed elements for opaque objects. Replaced recursive JS regex backtracking with a strictly iterative, step-bounded ECMA-262 §22.2.2 regex VM (`src/regex.js`). Fixed codebase-wide `GlobalNumber`/`GlobalBoolean`/`GlobalBigInt` TypeDB naming across 5 modules, completed intrinsic constructor/prototype inheritance (`Error` subclasses, `TypedArray` subclasses, `Map`/`Set`/etc.), isolated disjunct-receiver `definiteThrow`, and preserved `dynIdx` across fresh ordinary `{}`/`[]` summary allocations (`alloc.js`).
- **JSON-escaped heap-cell tracking, `jsonDecoded` `dynIdx` writes & `dropOpaqueDynIdx(state, keepKey)`, relational `typeof x < "u"`, & `arrProtoChanged` separation (`src/transfer/{props,builtins/object,builtins/array,typedb-calls}.js`, `src/transfer.js`, `src/domain/state.js`, `src/worklist.js`, `src/worklist/refine.js`, `src/pipeline/context.js`).**
  Extended `valueStaysInJsonClosure` to admit plain accessor-free writable heap `{}`/`[]` objects into pure JSON closure while tracking their `objId`s in `ctx._jsonEscapedObjIds` / `ctx._jsonOrProtoEscapedObjIds` and verifying any mutated tracked cell after every instruction (`verifyJsonEscapedHeapCells`, closing a pre-existing soundness gap on deferred mutation of objects stored into JSON values). Separated `arrProtoChanged` (`arr.__proto__ = {}`) onto `_opaqueArrayNonIdxMutated` (checked by `Object.getPrototypeOf`, opaque `Array` iteration, and `Symbol` `in` refinement) instead of falsely flipping `_opaqueMetaMutated`. Decomposed `.constructor`, dynamic-index, and `protoOpaqueAcc` reads on clean `jsonDecoded` receivers, added `forWrite` coverage for `jsonDecoded` receivers and pure-JSON `protoUnknown` chains in `dynIdxKeyAndMeta`, preserved the freshly-written `OP.SET_INDEX` key across `dropOpaqueDynIdx(out, keepKey)` when no user function ran, and mirrored `refineKeyNotInheritedSpecial` onto relational `typeof x < "u"` / `typeof x > "u"`. Unlocks `0` prototype-pollution flows / `0` opaque calls on `flat@5.0.2` (`0.52s`, 8× faster), `assign-deep@0.4.8` (`0.18s`), and `minimist@1.2.6` (`1.17s`), while catching `assign-deep@0.4.6`, `flat@5.0.0`, `lodash.merge@4.6.1`, and `lodash.mergewith@4.6.1` cleanly with `partial=false`.
- **9 new curated live CDN demos (`analyzer/presets/{insecure,external}.js`, `analyzer/index.html`).**
  Added 2 verified known-insecure CVE-2019-10744 demos (`cve-lodash-merge-461-proto-pollution` `7.34s`, `cve-lodash-mergewith-461-proto-pollution` `6.49s` — both `flows=1, via=Object.prototype:constructor.prototype, opq=0, partial=false` with Z3 PoCs) plus 7 patched safe controls with direct positive controls (`lodash-mergewith-462-safe-esm` `1.17s`, `flat-502-safe-esm` `0.52s`, `assign-deep-048-safe-esm` `0.18s`, `merge-211-safe-esm` `0.14s`, `dset-312-safe-esm` `0.10s`, `dot-prop-511-safe-esm` `0.33s`, `minimist-126-safe-esm` `1.17s` — all `0` PP flows, `1` direct positive-control flow, `partial=false`), bringing the analyzer to 263 curated presets (109 known insecure + 141 external CDN + 13 built-in), all verified in real Node and across all four consumers (`taint-report`, `csp-derive`, `fetch-trace`, `dom-convert`).

### D92. Merkle SHA-256 `valueFingerprint` & $O(V)$ closure-DAG fixes, §20.2.1.1.1 `FormalParameters` vs `FunctionBody`, §13.3.6.1 Disjunct-receiver split, §10.4.2.4 `ArraySetLength` null-proto, §20.1.2.17 `Object.keys`, `nodeLiteralAffixes`/`execMatchPrefix`/`notMatchRe`/`sliceExcl` reduced-product, & 10 live CDN demos

- **Merkle SHA-256 `valueFingerprint`, $O(V)$ closure-DAG traversals, & hot-path heap/key optimizations (`src/domain/{value,state}.js`, `src/transfer/{interproc,construct,props}.js`, `src/worklist/refine.js`).**
  Eliminated exponential blowup on deep diamond closure DAGs (such as `lodash` and `deep-defaults`, dropping `deep-defaults@1.0.5` from a 102.8s stall back to exact budget and increasing `lodash@4.17.21` throughput 2.8×): (1) added pure-JS FIPS 180-4 `sha256B64` Merkle compression for any `valueFingerprint` node > 96 chars (`'#H:' + sha256B64(out)`), keeping every fingerprint bounded while preserving leaf distinguishability; (2) added WeakMap-memoized `valueReachableFnIds`, shared `seen` sets across `isDeadLocalHeapCell#addVal`, `collectIds`, `collectIntrinsicIds`, `pushValOids`, and `valRefsObj`, plus `_widenCache` and all-depth `_joinCache`/`_leqCache` (guarding disjunct `widen` fast-path against un-absorbed prim+opaque pairs and `_via`/`_protoPath`/`_keySourceSym`); (3) restricted dead fresh-local BFS reclamation in `interproc.js` to skip unmodified pre-call cells while preserving lazily-materializable `O:fn:`/`O:bfn:`/`O:cls:`/`:proto` cells and scanning caller argument/capture handles; and (4) batched dynamic/interval field writes in `props.js#applySetIndex` into a single `D.cellPatchMaps` call and cached single-pass `coercePropertyKeyForMeta`.
- **ECMA-262 §20.2.1.1.1 `CreateDynamicFunction` `FormalParameters` vs `FunctionBody` (`src/regex.js`, `src/domain/positional-facts.js`, `src/taint-facts.js`, `src/transfer/sinks.js`).**
  Distinguished non-final fixed-arity `Function(...)` `FormalParameters` arguments (`formalParam: true` requiring `C_CODE_PARAM = 'code-param'`) from the final `FunctionBody` argument (`C_CODE`), adding `CS_SPACE` and `T_IDENT_WS = 'ident-ws'` so identifier-validated parameter names (`/^[$_a-zA-Z][$\w]*$/`, with optional surrounding whitespace) are provably safe in `new Function(v, body)` while single-arg `new Function(v)`, last-arg `new Function('a', v)`, unguarded params, and concatenated bypasses (`v + '=alert(1)'`) remain flagged. Unlocks exact separation between vulnerable `underscore@1.12.0` (`CVE-2021-23358`, `Function.arg0`) and patched `underscore@1.12.1` (0 RCE FPs).
- **ECMA-262 §25.5.1 `jsonDecoded` completeness, §13.3.6.1 Disjunct-receiver throwing-variant splitting, §23.1.2.2 zero-trap pure predicates, & §10.4.2.4 `ArraySetLength` null-proto (`src/transfer/builtins/core.js`, `src/transfer/builtins.js`, `src/transfer.js`, `src/worklist.js`, `src/domain/{product,state}.js`, `src/worklist/refine.js`).**
  Attached `jsonDecoded` uniformly to reviver-free opaque `JSON.parse()` outputs and untampered `jsonDecoded.slice(...)` returns, collected own values via `hasOwnProperty` (`collectOwnObjectValues`), admitted clean `jsonDecoded` keys for read-only `dynIdx` checks (`!forWrite`) with `@opaqueJsonKey` + `Object.prototype`/`Array.prototype` invalidation, preserved opaque `dynIdx` across non-spread zero-trap pure predicates (`Array.isArray`, `ArrayBuffer.isView`, `Object.is`, `Number.isNaN`/`isFinite`/`isInteger`/`isSafeInteger`), extended `isPlainNonArrayObject` to admit `Object.create(null)` per §10.4.2.4 / §7.1.1.1, and split multi-variant builtin method calls (`builtins.js#applyBuiltinMethodCall`) into frozen normal (`survivingThis`) and throwing (`throwingThis`) continuations in `splitOutputs` without mutably aliasing `worklist.js`'s transiently-unfrozen state or leaking `ctx._instrThrew`.
- **ECMA-262 §20.1.2.17 `Object.keys` mixed-variant classification & §22.2.2/§22.1.3 regex/slice reduced-product (`src/regex.js`, `src/domain/{product,value}.js`, `src/worklist/refine.js`, `src/transfer/builtins/{object,string-regexp}.js`).**
  Classified mixed `Disjunct` receivers in `Object.keys`/`values`/`entries`/`getOwnPropertyNames` per variant (`null`/`undefined` throws, zero-own-property primitives, untampered `BOUND_METHOD`/`Global*Ctor`, integer-indexed `String`, `Array` `meta.any`, and checked `CONCRETE`/`ONE_OF` keys inside `computedWriteKey` soundly). Added iterative `RX.nodeLiteralAffixes` and `RX.flagsToString`, `execMatchPrefix` on `match.index` (`s.slice(m.index)` prefix + `s.slice(0, m.index)` `notMatchRe`), negated stateless anchor/lookahead-free `re.test`/`re.exec` -> `notMatchRe`, `charAt(0)`/`at(0)`/`charAt(s.length - 1)`/`at(-1)` `strPattern` narrowing, and contravariant `sliceExcl` with exact `strPattern + notMatchRe` reduced-product implication in `SEMANTIC_FACETS.sliceExcl` (`merge` + `leq`). Unlocks `qs@6.14.0` (`4.71s`, `partial=false`, `opq=0`, 0 PP FPs + 1 direct flow).
- **10 new curated live CDN demos (`analyzer/presets/{insecure,external}.js`, `analyzer/index.html`).**
  Added 2 verified known-insecure CVE demos (`cve-underscore-1120-variable-rce` CVE-2021-23358 `2.44s, flows=1, Function.arg0`; `cve-lodash-zipobjectdeep-411-proto-pollution` CVE-2020-8203 `1.22s, flows=1, pp=1`) plus 8 patched/safe controls with direct positive controls (`underscore-1121-template-safe-esm` `1.61s`, `ini-413-safe-esm` `0.44s`, `immer-906-patches-safe-esm` `5.55s`, `qs-6140-safe-esm` `4.71s`, `dot-object-214-safe-esm` `0.45s`, `deep-extend-060-safe-esm` `0.65s`, `just-extend-421-safe-esm` `0.16s`, `json-ptr-210-safe-esm` `0.95s` — all `0` PP/RCE FPs, `1` direct positive-control flow, `partial=false, opq=0`, Z3 PoC synthesised), bringing the analyzer to 274 presets (111 known insecure + 149 external CDN + 14 built-in), all verified in real Node and across all four consumers.

### D93. Method-tamper & §10.2.5 `:proto` own-key/delete semantics, `dynIdx`-aware summary caching & dead-local/liveness speedups, capture-slot-scoped recursion, §23.1.3 `%Array.prototype%` unscopables/toStringTag, §7.1.2 JSON falsy & lattice widening soundness, & full `lodash@4.17.11`/`4.17.21` + `deep-defaults` demos

- **ECMA-262 §22.2.6 method-tamper precision & §10.2.5 `MakeConstructor` `:proto` own-key/delete semantics (`src/worklist/refine.js`, `src/transfer/eval-ops.js`, `src/transfer/builtins/object.js`, `src/transfer/props.js`).**
  Restricted `noteMethodTamper` so `re.lastIndex = ...` on concrete `RegExp` records into `ctx._mutatedLastIndexRegexes` (for `g`/`y` stateful regexes) or is ignored (stateless §22.2.5.2.2) without bumping `_tamperEpoch`, and writes onto user constructor `:proto` cells no longer pollute `ctx._tamperedMethodNames` (incrementing `_tamperEpoch` only on genuinely new receiver/method entries). Modeled unmaterialized and materialized user constructor `:proto` cells uniformly across `extractExactOwnObjectKeys`, `Object.keys`/`values`/`entries`/`getOwnPropertyNames` (also fixing the `c.nonEnumerable` -> `c.nonEnum` typo in `isCleanZeroEnumCell`), `deletePropFromObjectCellResult`, and dynamic `applyDeleteIndex` so fresh `Fn.prototype` has exact own keys `[]` (enumerable) and `['constructor']` (non-enumerable), while `delete Fn.prototype.constructor` or `delete Fn.prototype[k]` materializes the `:proto` cell with `hasDeletedProp` (and fails when frozen/sealed/non-configurable).
- **`dynIdx`-aware summary caching, dead-local heap reclamation, lossless 1-diff `throws.pending` merge, & $O(N)$ integer-indexed liveness (`src/transfer/{interproc,props,builtins/object}.js`, `src/worklist.js`, `src/worklist/{liveness,refine}.js`, `src/domain/state.js`).**
  Validated caller-rebound cell-backed `dynIdx` entries via `dynIdxSafeHit` instead of bypassing summary caches, tracked `ctx._entryDynIdxKeys`/`ctx._entryDynIdxHit` across all `state.dynIdx` read sites, and invalidated caller `state.dynIdx` on summary replay for mutated/deleted cells. Removed the spurious `_escapedObjIds` exclusion on fresh local cells absent from `rawPreCallHeap` during dead-local heap reclamation while hardening live-root scanning (`throws.pending`, exit variant `throws.pending`/param regs, `dynIdx` `objIds`/`coveredObjIds`/`cells`), removed `hasObjectRefRec` rejection on lossless 1-diff `samePath` `throws.pending` merges in `tryMergeVariantStates`, and sped up `computeBlockLiveIn` by deduplicating `hoistedCaptureRegs` additions and replacing string-`Set`/`Map` `branchPhiRefRegs` BFS with integer-indexed `succIdx`/`predIdx`, `Uint32Array` stamps, and `Int32Array` queues.
- **Capture-slot-scoped `argIntrinsicIds`, §23.1.3.37 `%Array.prototype%[@@unscopables]` & symbol status, §7.1.2/§25.5.1 JSON falsy narrowing, Annex B §B.2.2.1.2 `__proto__` guard, & lattice widening/fixpoint convergence (`src/transfer/{interproc,props,eval-ops}.js`, `src/worklist/refine.js`, `src/domain/{value,product,state}.js`).**
  Scoped closure captures in `collectIntrinsicIds` with `cap[slotKey]:` (reading live `cap.envCellId` slots with `closureDepth = 1` while keeping direct-argument intrinsic IDs and `proto:Object.prototype` unprefixed), preventing static module-scope `var P = g.Object` captures from masking callback-captured `Object.prototype` pollution while preserving transitive `wrap -> f -> n` reachability without cubic blowup. Tagged untampered `%Array.prototype%[@@unscopables]` with `{ notArray: true, jsonOrProto: true }`, recognized `builtin:Array.prototype` as an Array exotic object in `cellHasSymbolStatus` (so indexed `meta.any` writes do not falsely flip `Symbol.toStringTag in arr`), excluded unmutated `jsonOrProto` from `keyMayBeSymbol`, aligned `cellViolatesOpaqueMeta` with the bounded `protoOpaque` invariant, added `FALSY_JSON_*` / `FALSY_PRIMITIVES_NONNULL` so falsy refinement of `jsonDecoded`/`jsonOrProto` excludes `0n`/`undefined`, and guarded `__proto__` writes to `_opaqueToStringTagMutated` with `valueCanIntroduceCustomProto`. Restored $b \sqsubseteq (a \nabla b)$ in `isPrimSubsumingOpaque` (`value.js`) and `productFacetsLeq` (`product.js`) for `notMatchRe`/`jsonDecoded`/`jsonOrProto` and multi-`typeNames` opaques, and fixed `recCellSubsumes`/`widenRecSummary` to subsume widened `meta.any` array indices and persist `~1` peer seeds instead of looping into `pass6TopFallback`.
- **6 new curated live CDN demos (`analyzer/presets/{insecure,external}.js`, `analyzer/index.html`).**
  Unlocks full 74 KB unbundled `lodash@4.17.11` & `4.17.21` end-to-end with `partial=false, opq=0, pocs=1` across all four consumers (`taint-report`, `csp-derive`, `fetch-trace`, `dom-convert`): added 3 verified known-insecure CVE demos (`cve-lodash-41711-defaultsdeep-proto-pollution` CVE-2019-10744 `20.85s, flows=1, pp=1`; `cve-lodash-41711-zipobjectdeep-proto-pollution` CVE-2020-8203 `5.05s, flows=1, pp=1`; `cve-deep-defaults-105-proto-pollution` CVE-2020-28270 `4.16s, flows=1, pp=1`) paired with 3 patched `lodash@4.17.21` safe controls with direct positive controls (`lodash-41721-defaultsdeep-safe-esm` `5.74s`, `lodash-41721-zipobjectdeep-safe-esm` `4.51s`, `lodash-41721-merge-safe-esm` `4.14s` — all `0` PP FPs, `1` direct positive-control flow, `partial=false, opq=0`, Z3 PoC synthesised), bringing the analyzer to 280 curated presets in `#demoPreset` (114 known insecure + 152 external CDN + 14 built-in), all verified in real Node and across all four consumers.

### D94. Field-granular summary footprints & throwing-split isolation, exact `disjunct()`/`leq()`/`throws.pending` compaction, §13.15.3 binary `+`, §23.2.5.1.3 TypedArray coercion, §23.1.3.1 opaque `concat`/`slice`, §7.2.15 singleton closures, §10.4.3.5/§23.1.3.13 `StringOwnPropertyKeys` + allowlist narrowing, §7.1.19 Symbol index writes, & 14 live CDN demos

- **Field-granular summary read/write footprints, `readLog` hygiene, & throwing split isolation (`src/domain/{hamt,heap}.js`, `src/domain.js`, `src/transfer/{interproc,construct,props,primitives,cells,eval-ops}.js`, `src/worklist.js`, `src/worklist/refine.js`).**
  Added structured `createReadLog()`, `overlayGetField()`, `overlayGetStruct()`, `overlayMarkFullRead()`, `cellStructCacheFingerprint()`, `cellFieldsCacheFingerprint()`, `buildCellFieldDeltaPatch()`, `applyCellFieldDeltaPatch()`, and `applyThrownFieldDeltaPatch()` so interprocedural summaries record per-field read footprints (`fieldReadSnap` + O(1) `byFirstField` indexing) and replay only written/deleted field deltas (`writtenFieldPatch`/`thrownFieldPatch`) without clobbering untouched caller fields. Hardened `readLog` propagation across `ctorReadLog`/`ctorCacheHit`, cached `protoCellStaysInJsonClosure` hits (`overlayMarkFullRead`), struct-only reads (`if (srcFields)`), recursion/worklist bookkeeping (`overlayGetRaw`), and `evalProtoInstanceof` (`overlayGetStruct`); isolated throwing split exits across `splitSummaries` replay and cold-walk `splitOutputs`, eliminated dead `freshEnvSnapshot` skips (`0` `split:envSnapshot` skips), and added field-granular `p:<cid>:<prop>`/`own:p:<cid>:<prop>` `dynIdxSafeHit` validation (`0` `dynIdxBypass` skips).
- **Exact `disjunct()` compaction, `leq()` transitivity, `throws.pending` subsumption merge, & §7.1.19 Symbol index writes (`src/domain/{product,value,state}.js`, `src/transfer/props.js`).**
  Tightened `SEMANTIC_FACETS.jsonDecoded`/`jsonOrProto` to inspect `allTypeNames(v)` and reject `Symbol`/`BigInt` per ECMA-262 §25.5.1; added exact `disjunct()` pure-Opaque subsumption (preserving `_via`, `jsonDecoded`, `jsonOrProto`), `Interval` trimming of pure `OneOf`, OneOf-gated union, and `Concrete` dedup alongside `leq(OneOf, Disjunct)` multi-variant fallback and untyped `Opaque(null)` subsumption; allowed same-path subsumed `throws.pending` merges in `canJoinPendingThrows`; tracked `unbounded` Proxy chains in `dynamicProtoChainIds`; and unified ECMA-262 §7.1.19 `indexKeyCouldBeSymbol` across both `applyGetIndex` and `applySetIndex` (partitioning `Symbol` variants in `Disjunct` keys and weakly writing `symbols`/`anySymbol` whenever `indexKeyCouldBeSymbol` holds).
- **ECMA-262 §13.15.3 binary `+`, §23.2.5.1.3 TypedArray element coercion, §23.1.3.1 opaque `concat`/`slice`, §7.2.15 verified singleton closures, & §10.4.3.5 / §23.1.3.13 `StringOwnPropertyKeys` + strict allowlist narrowing (`src/transfer/{operators,construct,alloc,interproc}.js`, `src/transfer/builtins/{array,object}.js`, `src/transfer.js`, `src/pipeline/context.js`, `src/domain/value.js`, `src/worklist/refine.js`).**
  Restricted ECMA-262 §13.15.3 binary `+` fallback to `String | Number` (or `String | Number | BigInt` when BigInt is possible), never untyped `Opaque(null)`/`TOP`; coerced elements via `coerceTypedArrayWriteVal` in `new TypedArray(arr)` and `TypedArray.from`/`of` (preventing raw `Object`/string storage inside TypedArray cells and cutting `esm.sh/hoek@4.2.0` `wt` steps 3×); modeled opaque `Array.prototype.concat`/`slice` preserving `jsonOrProto` and skipping definite-throw/`BOTTOM` callback splits; tracked single-activation non-loop `fnCell` identity on `AnalysisContext` (`_singletonFnCells`, `_multiAllocFnCells`, `_fnCellOwnerFrame`) for §7.2.15 verified singleton `Closure`/`Object` equality narrowing; fixed §10.1.8.1 own-property shadowing and §10.4.5 TypedArray non-index `meta.any` isolation in `readExactVariantProp`; materialized exact §10.4.3.5 `StringOwnPropertyKeys` (for concrete strings ≤ 32 chars) and attached `!__proto__/!constructor/!prototype` facts onto non-concrete string `dynSrc` keys; and extended `extractExactConcreteCollectionValues`, `refineEq`, and `refineByConcreteAllowlist` to narrow `Opaque`/`StrPattern`/`Interval`/`Disjunct` targets strictly against finite primitive allowlists while filtering out entries contradicting `sanitizedFor`/`typeName`/`Interval`/`StrPattern` — fixing real-world FPs on `undefsafe@2.0.5` (`0.62s, pp=0`) and `json-pointer@0.6.2` (`0.35s, pp=0`) and speeding up `deepmerge@4.3.1` **470×** (`122.50s → 0.26s, pp=0`).
- **14 new curated live CDN demos (`analyzer/presets/{insecure,external}.js`, `analyzer/index.html`).**
  Added 1 newly discovered live real-world incomplete-patch bypass CVE demo (`cve-shvl-203-regex-bypass-pp` — `shvl@2.0.3` whole-string regex anchor `!/^(__proto__|constructor|prototype)$/.test(t)` bypassed by `__proto__.banner`, `1.26s, flows=1, pp=1`, confirmed in real Node) paired with 13 patched/safe controls each carrying a direct positive control (`shvl-302-safe-esm` `0.16s`, `undefsafe-205-safe-esm` `0.62s`, `pathval-111-safe-esm` `0.29s`, `mpath-084-safe-esm` `0.34s`, `mixin-deep-201-safe-esm` `0.08s`, `extend-302-safe-esm` `0.80s`, `merge-options-304-safe-esm` `0.13s`, `keyget-230-safe-esm` `0.14s`, `dottie-207-safe-esm` `0.12s`, `putil-merge-380-safe-esm` `0.41s`, `json-pointer-062-safe-esm` `0.35s`, `set-getter-011-safe-esm` `0.50s`, `deepmerge-431-safe-esm` `0.26s` — all `0` PP FPs, `1` direct positive-control flow, `partial=false, opq=0`, Z3 PoC synthesised), bringing the analyzer to 294 curated presets in `#demoPreset` (115 known insecure + 165 external CDN + 14 built-in), all verified in real Node and across all four consumers (`taint-report`, `csp-derive`, `fetch-trace`, `dom-convert`).

### D95. ECMA-262 prototype/shrink/valId/dead-param/readLog soundness, upgraded `profile: true` diagnostics API, & standalone `lodash.defaultsdeep@4.6.0` CVE-2019-10744 demo

- **ECMA-262 §10.1.2.1/§10.1.8.1/§20.1.3.6/§14.7.5.9/§B.2.2.1.2 prototype & enumerable-key semantics, §7.2.3 non-callable definite throws, & shrink-epoch `inBoundsOf` soundness (`src/domain/{heap,product,state,value}.js`, `src/transfer/{alloc,builtins/array,interproc,operators,primitives,props,typedb-calls}.js`, `src/worklist.js`, `src/worklist/refine.js`).**
  Hardened lattice soundness (`undefined ⊑ O:?:JD`, `forInOf`/`ownKeyOf`/`inBoundsOf` must-flag preservation, `-1` sentinel vs `inBoundsOf` join + bounded compaction), `JSON_DEPTH_MAX = 5` acyclicity, ECMA-262 §20.1.3.6 `Object.prototype.toString` `notArray`/`Object`/`Array` narrowing (respecting `@@toStringTag`), built-in prototype method exclusion & `stableProps`, §10.1.2.1 prototype cycle detection & SameValue no-op on `__proto__`, `lookupInProtoChain` built-in fallback soundness + `Array`/`TypedArray`/`Arguments` prototype `meta.any` isolation & intrinsic default-prototype resolution in `constructor` BFS, §7.2.3/§13.3.6.1 definite `TypeError` for non-`undefined` non-callable values (`valueMayBeMissingMethod`), §14.7.5.9 + §B.2.2.1.2 enumerable special-key receiver narrowing (`narrowObjByEnumerableSpecialKey` + `hadProtoReplaced` in `applyProtoSet`), shrink-epoch `inBoundsOf` tracking (`pop()` `OneOf` length, `splice()` finite bounds, truthy-branch relational refinement), and `stackHasObjId` peer allocation with `stackAllocObjIds` summary guards.
- **ECMA-262 §7.2.15 untyped opaque `valId` minting, §9.1 recursive dead `freshEnvSnapshot` drop, edge-aware static/dynamic unused-parameter masking, & post-walk `readLog` hygiene (`src/transfer/{interproc,operators,primitives}.js`, `src/worklist.js`, `src/worklist/liveness.js`).**
  Enabled activation-parameter `valId` minting on untyped `OPAQUE` parameters (preserving non-`NaN` enforcement in `definiteNonNaNValId` so `NaN === NaN` remains soundly unknown while `Stack.delete(n)` proves `n === n`), dropped dead non-escaping `freshEnvSnapshot` on recursive activations with full escape scanning (`boundCall`, `refinedProps`, `_promiseBox`), separated `keepParamsAtReturn` pins from `fn._blockBodyUse` in `liveness.js`, fixed PHI edge reachability (`takenEdges`) across both `computeStaticUsedParams` (including unboxed immutable closure captures) and `canParamMask` (supporting `extraArgsTag` when `!elemAliasTag`, plus `extraArgsTag` inclusion in `buildAlphaCanonFor`), applied `staticUsedParams` uniformly across `buildArgsFingerprintParts`, `entryCanonToVid`, `directArgRegs`, `entryKeyOwnerRel`, `mintParamIndices`, `heapIndependentInputs`, `liveRpTag`, `getStructCanon`, `getAlphaScan`, and `getFlowInputKey`, and switched post-walk/pre-walk summary bookkeeping reads in `interproc.js` from `D.overlayGet` to `D.overlayGetRaw` so untouched object arguments never pollute `calleeReadLog`.
- **Upgraded `profile: true` trace diagnostics API (`src/pipeline/context.js`, `src/domain/state.js`, `src/transfer/interproc.js`, `src/worklist.js`, `src/index.js`).**
  Added zero-overhead-when-disabled `profile: true` telemetry in `trace.stats`: `worklist.timeoutStack` (live call-stack snapshot on budget abort with `blockId`, `elapsedMs`, `recPass`, clipped `argsFp`), `worklist.recNonCutoffReasons` & per-hotspot `recNonCutoffReasons` (exact `callStackContains` guard keeping recursion open), `worklist.summaryHitKinds` & per-hotspot `hitKinds`, top-level `callEdges` & per-hotspot `callers` (plus `caller` on `recFixpoints`), split `mutCountOk` guard failures into `mutCountDiff`/`deadGcDiff`/`stackAllocDiff`, and per-hotspot lazy sample diffs (`sampleHeapCellDiff` via `describeCellDiffForProfile`, `samplePassMetaDiff`, `sampleDynIdxBypass`, `sampleGuardDiff`).
- **Curated standalone `lodash.defaultsdeep@4.6.0` live CDN demo (`analyzer/presets/insecure.js`, `analyzer/index.html`).**
  Added `cve-lodash-defaultsdeep-460-proto-pollution` (CVE-2019-10744, `10.06s`, `partial=false, opq=0, errs=0, flows=1, pp=1, innerHTML`, Z3 PoC synthesised) paired with existing `lodash-defaultsdeep-461-safe-esm` (`2.55s`, `partial=false, opq=0, errs=0, flows=1, pp=0, innerHTML`, Z3 PoC synthesised), bringing the analyzer to 295 curated presets in `#demoPreset` (116 known insecure + 165 external CDN + 14 built-in), verified in real same-realm Node and across all four consumers (`taint-report`, `csp-derive`, `fetch-trace`, `dom-convert`).

### D96. §20.2.1.1.1 concrete `CreateDynamicFunction` compilation, `hasOwnProperty` `dynIdx` key precision, `Global*Ctor.prototype` & `Object.keys` enumerable/non-empty semantics, exact 3-state `stackAllocMask` / rebindable `exitDynIdx` / pure-scalar recursion cutoff, & 13 live CDN demos

- **ECMA-262 §20.2.1.1.1 concrete `CreateDynamicFunction` compilation (`src/ir.js`, `src/pipeline/context.js`, `src/transfer/{primitives,typedb-calls,builtins/core,construct}.js`, `src/transfer.js`).**
  Added catch-free `compileDynamicFunction` in `ir.js` (two-step `tryParse` validation matching §20.2.1.1.1 so parameter-escape inputs throw `SyntaxError` instead of compiling, lowering into disjoint module IDs with `dynFn.name = 'anonymous'`), cached on `ctx._dynamicFnCache` with dynamic `getFunctionById` refresh, and dispatched through `tryCompileDynamicFunction` in both `applyBuiltinGlobalCall` and `applyNew` for concrete `Function` / `AsyncFunction` / `GeneratorFunction` / `AsyncGeneratorFunction` calls (while non-concrete/tainted calls continue emitting `code-eval` + `code-from-data`). Unlocks `get-intrinsic` / `call-bind` / `side-channel` / `qs@6.10.2` end-to-end with `0` `opaque-call` assumptions.
- **`hasOwnProperty` `dynIdx` concrete-key precision, `Global*Ctor.prototype` descriptors, & `Object.keys` / `Global*Ctor` enumerable & non-empty refinement (`src/domain/state.js`, `src/worklist/refine.js`, `src/transfer/{eval-ops,props,builtins/object}.js`, `src/transfer.js`).**
  Restricted `collectOwnObjectValues` (called by `refine.js` on `hasOwnProperty(obj, k)`) to keys matching `keyVal` when `keyVal` is `CONCRETE`/`ONE_OF` so `hasOwnProperty(A, "x")` on a `maybeAbsent` key never joins sibling fields of `A` into `state.dynIdx`. Modeled non-writable, non-enumerable, non-configurable own `.prototype` on `Global*` constructors in `evalObjectHasKey` and `Object.getOwnPropertyDescriptor` (respecting materialized `dom:global:<Name>` overrides and `noPrototype`). Fixed `Object.keys` `allNoOwnProto` to treat unmaterialized `builtin:*.prototype` cells as chaining to `Object.prototype` (guarding redefined `__proto__` getters/setters/`definedOwnProto`), preserved `sameRefTok` (`ownKeyOf`/`forInOf`) on `Object.keys(x)` even when `x` includes `String` primitive variants, gated non-enumerable `.prototype` / inherited `__proto__` / built-in statics on closed `Global*Ctor` dynamic index lookups under `forInOf`/`ownKeyOf`, and added `refineObjectKeysArgNonEmpty` (with read-only PHI/COPY-aware IR use verification `isRegReadOnlyArrayUse`) to drop zero-enumerable-key variants (`null`/`undefined`, primitives, `""`, unmaterialized `Global*Ctor`/`builtin:*.prototype`/`BOUND_METHOD`) when an unmutated `Object.keys`/`values`/`entries` array is proven non-empty — eliminating the `compact()` FP on `qs@6.10.2 { allowPrototypes: true }` (`4.01s, opq=0, pp=0, flows=1`).
- **Exact 3-state `stackAllocMask`, synchronous builtin fast-path, live epoch-bound `requiredMutCount`, cached rebindable `exitDynIdx`, & unbounded-interval / pure-scalar recursion cutoff (`src/transfer/{primitives,builtins,interproc,construct}.js`, `src/domain/state.js`).**
  Collapsed equivalent outer-stack `~1` states (`2` & `3`) in `stackAllocMask`, bypassed microtask `await` suspension on synchronous `applyBuiltinOnVariant` handlers, added `valueHasLiveEpochRefinedProps` so permanent/expired refinements no longer pin `requiredMutCount`, cached caller-independent rebindable `exitDynIdx` entries on `cacheEntry` (replaying via `rebindDynIdx`), and extended `inspectArgForRec`/`callStackContains`/`intrinsicAtFixpoint` with unbounded-interval `hasOpaqueArg` and pure-scalar subsumption cutoff.
- **13 new curated live CDN demos (`analyzer/presets/{insecure,external}.js`, `analyzer/index.html`).**
  Added 3 verified CVE-2020-8203 known-insecure demos (`cve-lodash-setwith-432-proto-pollution` `3.52s, flows=1, pp=1`; `cve-lodash-es-41715-update-proto-pollution` `6.67s, flows=1, pp=1`; `cve-lodash-es-41715-updatewith-proto-pollution` `2.47s, flows=1, pp=1`) paired with 10 patched/safe controls each carrying a direct positive control (`lodash-es-41721-set-safe-esm` `0.66s`, `lodash-es-41721-setwith-safe-esm` `0.63s`, `lodash-es-41721-update-safe-esm` `1.48s`, `lodash-es-41721-updatewith-safe-esm` `1.25s`, `jsonpointer-500-safe-esm` `0.38s`, `nestie-102-safe-esm` `0.51s`, `property-expr-205-safe-esm` `0.11s`, `safe-flat-202-safe-esm` `0.10s`, `json8-merge-patch-103-safe-esm` `0.34s`, `qs-6102-allowprototypes-safe-esm` `3.75s` — all `0` PP FPs, `1` direct positive-control flow, `partial=false, opq=0, errs=0`, Z3 PoC synthesised), bringing the analyzer to 308 curated presets in `#demoPreset` (119 known insecure + 175 external CDN + 14 built-in), all verified in real same-realm Node and across all four consumers (`taint-report`, `csp-derive`, `fetch-trace`, `dom-convert`).

### D97. Nested-object/array PP `via` propagation, built-in `dynIdx` & §10.1.8 dynamic getters, demand-driven `splitOutputs` coalescing, order-independent `collapseBucketToOpaque`, iterative Bourdoncle WTO + min-heap worklist, cell-dependency callback wakeup, joint mutual-recursion SCC fixpoint, & 10 live CDN demos

- **Nested-object & nested-array prototype-pollution `via` propagation (`src/domain.js`, `src/domain/value.js`, `src/transfer/{props,eval-ops,sinks,operators,alloc,construct,builtins}.js`).**
  Added `collectTaintedVia` and `attachViaIfFlowCarrier` so `_via` provenance survives nested object/array writes onto built-in prototypes (`recordProtoPollutionWrite` admitting `hasDirectLabels || hasObjRef`) and flows through `applyGetProp`, `applyGetIndex`, `propLookupForVariant` `opaqueSource` reads (enabling `{ ...(({}).theme || {}) }.banner`), `coerceObjectToPrimitive` (preserving `val._via` and nested `elemVia`), `enumerableOwnEntries` + array spread `[...arr]` + `expandSpreadArgs`, and bounded-BFS `propagateBuiltinVia` (`visited < 32` with label-overlap gating) — while switching `sinks.js` and `operators.js` to `collectTaintedVia` so untainted fields or clean `V.OBJECT` variants in mixed `Disjunct`s never fabricate prototype-pollution `via`.
- **Pure `dynIdx` coverage for built-in heap cells & ECMA-262 §10.1.8 dynamic-key getter invocation (`src/domain/state.js`, `src/transfer/props.js`).**
  Extended `dynIdxKeyAndMeta` to cover pure reads on `TypedArray`, `ArrayBuffer`, `DataView`, `Date`, `RegExp`, `Map`, `Set`, `Error`, and `Arguments`, tracking backing `ArrayBuffer` and default built-in prototypes plus unmaterialized `builtin:*` prototypes along custom prototype chains. Updated `indexLookupForVariant` to invoke matching own `cell.getters[gk]` and unshadowed inherited `pc.getters[pk]` via `invokeAccessor` with weak state join, saving/restoring `ctx._instrThrew` so a throwing sibling getter preserves pre-throw heap mutations and marks `mayThrow` without killing non-throwing sibling keys, while bypassing `objDedup` on getter-bearing prototypes.
- **Demand-driven `splitOutputs` coalescing, `disjunct()` constrained-`Opaque` subsumption, & order-independent `collapseBucketToOpaque` (`src/transfer/interproc.js`, `src/domain/value.js`).**
  Added `getDestEqTestedLiterals` + `coalesceSplitsForCaller` across all three `splitOutputs` return sites to preserve caller-tested literals and heap-mutating branches while coalescing untested pure primitive splits. Added `isSubsumableByPureOpaque` in `disjunct()` to subsume constrained same-type/label/`sanitizedFor` `Opaque` primitives under unconstrained pure `Opaque`. Replaced order-dependent pairwise folding in `widenPrimitiveBucket` with `collapseBucketToOpaque`, verifying candidate key-exclusion tokens (`!__proto__`, `!prototype`, `!constructor`, `!str:*`, `!sub:*`) across every original bucket member via `valueExcludesKey` so concrete siblings preceding a guarded `Opaque` never wipe shared exclusions (unlocking `dot-prop@7.2.0` at `0.35s, pp=0, flows=1`).
- **True iterative Bourdoncle WTO + $O(\log N)$ binary min-heap CFG worklist, cell-dependency callback wakeup + delta-gated GC, & joint product-lattice Tarski fixpoint for mutual recursion (`src/worklist/liveness.js`, `src/worklist.js`, `src/pipeline/schedule.js`, `src/transfer/interproc.js`).**
  Upgraded `computeReversePostorder` from single-level Tarjan SCC to true iterative Bourdoncle Weak Topological Ordering (explicit LIFO decomposition of `comp \ {header}` into nested sub-SCCs with forward root iteration) and replaced $O(N)$ `pending.splice`/`pending.shift` in `_analyseFunctionBody` with an $O(\log N)$ binary min-heap keyed by `(wtoOrder, enqueueSeq)`. Added pre-loop dead-temporary pruning, delta-gated `pruneUnreachableHeapCells` (skipping GC when a callback allocates no new heap cell keys), and a reverse `cellWatchers: Map<cellKey, Set<cb>>` + `globalWatchers` index in `runUnitFixpoint` so callback passes 2+ wake only handlers reading mutated cells. Added dynamic mutual-recursion SCC delegation (`resolveEffectiveHeadRf`, `getOrCreateSccObs`, `findEnclosingSccHead`, `delegateSccMember`, `findMutualRecHeadForCutoff`) plus `passCache` SCC summary validation and `intrinsicAtFixpoint` opaque-closure / common-`!str:*` refinement, eliminating nested fixpoint explosions on mutually recursive call graphs and unlocking live `nested-property@4.0.0` end-to-end.
- **10 new curated live CDN demos (`analyzer/presets/{insecure,external}.js`, `analyzer/index.html`).**
  Added 6 verified known-insecure demos — including two real-world incomplete-patch bypasses on live latest `nested-property@4.0.0` (`cve-nested-property-400-fn-proto-pollution` `Function.prototype` `7.39s, flows=1, pp=1`; `cve-nested-property-400-arr-proto-pollution` `Array.prototype` `6.64s, flows=1, pp=1`), `cve-rfc6902-402-proto-pollution` (`1.01s, flows=1, pp=1`), `cve-lodash-es-41715-set-proto-pollution` (CVE-2020-8203 `5.28s, flows=1, pp=1`), `cve-dset-200-nested-obj-spread-pp` (`0.61s, flows=1, pp=1`), and `cve-dset-200-nested-arr-join-pp` (`0.44s, flows=1, pp=1`) — paired with 4 safe controls each carrying a direct positive control (`nested-property-400-safe-esm` `5.86s`, `rfc6902-511-safe-esm` `0.24s`, `dot-prop-720-safe-esm` `0.35s`, `dot-prop-immutable-210-safe-esm` `0.47s` — all `0` PP FPs, `1` direct positive-control flow, `partial=false, opq=0, errs=0`, Z3 PoC synthesised), bringing the analyzer to 318 curated presets in `#demoPreset` (125 known insecure + 179 external CDN + 14 built-in), all verified in real same-realm Node and across all four consumers (`taint-report`, `csp-derive`, `fetch-trace`, `dom-convert`).

### D98. Design-review security hardening, unified `api.security` & `query.deadCode`, opt-in Node.js platform (`node_modules` / `#imports` / ESM-CJS / path & command facts), sealed `AnalysisContext`, flat engine decomposition, & labelled precision/recall benchmark gate

- **Security consumer & per-value audit hardening (`consumers/dom-convert/runtime-helpers.js`, `consumers/csp-derive.js`, `src/transfer/cells.js`, `src/transfer/interproc/callbacks.js`).**
  Converted `dom-convert`'s runtime fallback sanitizer (`__jsaHtml` and `__safeUrl`) from a blocklist to a strict allowlist (matching `__safeNav`), added `tainted-csp-directive` warnings to `csp-derive` whenever attacker-controlled taint drives permissive directives (`*`, `data:`, `blob:`, etc. in `script-src`/`object-src`/`base-uri`), and linked `opaque-call` assumption IDs directly onto mutated object arguments (up to `OPAQUE_ARG_MUTATION_CELL_LIMIT`) and callbacks passed to opaque callees so every affected sink value carries its assumption ID. Deduplicated consumer HTML/SVG tables through `api.html` and marked `browser-bundle.js` `linguist-generated -diff` in `.gitattributes`.
- **Termination hardening, default safety-net budget, & centralized `src/bounds.js` (`src/bounds.js`, `src/worklist.js`, `src/pipeline/{context,schedule}.js`, `src/domain/product.js`).**
  Unified all 14 engine/solver bounds in `src/bounds.js`, enabled `DEFAULT_ANALYSIS_TIMEOUT_MS` (30s) as a default safety-net budget (disableable via `budget: null | false`, surfacing `budget-exceeded` + `trace.partial = true`), bounded non-exact block variants with `MAX_BLOCK_VARIANTS` (using join-first coalescing on acyclic merges and widening inside cycles, raising `loop-widening`), bounded exact loop unrolling with `MAX_EXACT_LOOP_ITERATIONS`, added per-loop threshold widening and outer callback-fixpoint widening for promises/callbacks, eliminated the remaining process-global counters (`_rootHeapIdSeq`, `_nextHeapId`, `_nextClassChainId`), and isolated `createAnalyzer({ cacheModules: true })` caches by active `typeDB` and `platform`.
- **Unified core API (`api.security`, `query.deadCode`, `trace.units`, multi-file `ast.*`) & opt-in Node.js platform (`src/dead-code.js`, `src/ast-scope.js`, `src/node-typedb.js`, `src/external.js`, `src/pipeline/prepare.js`, `src/ir/classes-modules.js`, `src/domain/positional-facts.js`, `src/taint-facts.js`, `security.js`, `consumers/audit.js`).**
  Moved assumption-aware dead-code analysis into shared core (`query.deadCode(trace)` over `trace.units`), unified security consumers under `api.security` (`audit`, `taintReport`, `cspDerive`, `domConvert`, `fetchTrace`, `htmlTemplates`, `pocOracle`), and shared one canonical parser, HTML extractor (`ast.prepareUnits`), specifier scanner (`ast.scanModuleSpecifiers`), and path resolver (`ast.resolveModulePath`) across core, multi-file `ast.*` queries (`findPropertyAccesses`, `findUnusedBindings`, `declarationGraph`), and consumers. Added opt-in `platform: 'node'` with `nodeTypeDB`, authentic CommonJS `require()` / `module.exports` / `exports` / `.json` / circular requires / top-level `return`, `node_modules/` resolution (`package.json` `exports` / `imports` `#subpath` / `main` / `module`, scoped & nested `node_modules`), ESM-importing-CJS interop, static disk `fetchExternal` (`rootDir`-confined, `.node` native addon boundary) and `loadExternal`, plus principled `path-seg` -> `path` and `shell-safe` -> `command` taint facts.
- **Sealed `AnalysisContext` (zero flat `ctx._*` fields) & flat engine decomposition (`src/pipeline/context.js`, `src/transfer/{frame-env,interproc,props,builtins,construct}*.js`, `src/worklist/*.js`, `src/domain/*.js`).**
  Eliminated all 170+ flat `ctx._*` side-channel slots from `AnalysisContext` and `src/` (outside `src/ir/`): `createAnalysisContext()` now returns an `Object.seal()`ed context containing frozen `config`/`outputs` views and 13 `Object.seal()`ed per-run subsystems (`dedup`, `gens`, `events`, `cjs`, `symbols`, `alloc`, `opaque`, `tamper`, `epochs`, `caches`, `walk`, `step`, `frame` aligned 1-to-1 with `FRAME_ENV_KEYS`), enforced by `test/architecture-boundary.test.js`. Decomposed every large monolithic engine file into strictly acyclic flat peer modules with zero wrapper facades (leaving no engine file over 3.3k lines): `transfer/interproc.js` (13.5k → focused submodules), `transfer/props.js` (10k → 5-file acyclic DAG), `worklist.js` (4.5k → 1.7k + `liveness`, `cfg-analysis`, `variants`, `exit-summary`, `loop-exit-narrow`, `refine/*`, refactoring `insertVariant` from 20 positional params to a structured `opts` object), `domain/state.js` (4.8k → `dyn-idx.js` + `state.js` + `state-merge.js`, refactoring `tryMergeVariantStates` to structured `opts`), `domain/value.js` (4.7k → `value-core.js` + `value-order.js` + `value.js` + `value-refine.js`), `transfer/builtins/object.js` (5k → 4 flat peer modules), `transfer/builtins/array.js` (4.4k → 5 flat peer modules), `transfer/builtins/string-regexp.js` (3.2k → 4 flat peer modules), and `transfer/construct.js` (3.8k → flat `construct.js` + `construct-es.js` + `construct-web.js`).
- **Constructor recency abstraction, unified HTML `<script src>` entry filtering, RegExp `lastIndex`/`/g` precision, & O(1) recursion snapshots (`src/transfer/construct.js`, `src/transfer/primitives.js`, `src/pipeline/prepare.js`, `src/transfer/interproc/callbacks.js`, `src/worklist/refine/closure-and-guards.js`, `src/transfer/builtins/string-match.js`, `src/transfer/interproc/recursion-helpers.js`, `src/transfer.js`, `src/worklist.js`).**
  Added dead-cell strong-overwrite and bounded construct-into-fresh recency abstraction (`objId + '#init'`) in `construct.js` so repeated `new Ctor()` allocations in loops begin with a fresh empty `this` per ECMA-262 §10.2.2 and fold soundly back into the site summary cell when unescaped (or retain `#init` when escaped/thrown), eliminating loop-induced `length` widening and bringing real minified jQuery 3.7.1 `$("#out").html(location.hash.slice(1))` from partial timeout to `FULL` convergence (~18.5s). Unified local and remote loaded `<script src>` filtering via `htmlDomIndex.loadedScriptFiles` in `prepare.js` and `isExternalLibraryGlobalEntry` in `callbacks.js` so complete HTML documents never fabricate external entry calls into uncalled library exports (while incomplete HTML documents and standalone JS still walk global entry points soundly). Fixed `noteMethodTamper` in `closure-and-guards.js` to recognize wrapped RegExp literal descriptors via `RX.regexSourceOf(v.value)` on `lastIndex` writes, folded definite non-matches for global non-sticky `/g` RegExps to `false`/`null` per ECMA-262 §22.2.7.2.1 in `string-match.js`, replaced O(N) Set/Map clones in recursion snapshots with O(1) size markers + insertion-order truncation, and added a synchronous fast path in `applyInstruction`.
- **Labelled precision/recall benchmark gate, 13-case `--corpus` minified-library suite, & deterministic test hardening (`scripts/benchmark-precision-recall.js`, `test/*.test.js`, `test/run.js`, `.github/workflows/`).**
  Added a 53-case labelled TP/TN benchmark across `dom-xss`, `language`, `proto-pollution`, `async-events`, and `node` plus 4 opaque-call linkage audit checks and 3 consumer security contract checks (enforced at 100.0% precision / 100.0% recall / 0 partial in CI); expanded `--corpus` to 13 multi-file HTML `<script src>` bootstrap projects across 5 real minified libraries (Lodash 4.17.21, jQuery 3.7.1, D3 v7, Moment.js 2, and Vue 3 production), all converging `FULL` at 100.0% P/R/F1 with strict non-vacuous reachability checks; upgraded `test/run.js` with order-insensitive structural `deepEqual`, per-test timeouts (`--timeout`), `--name`, and `--slow`; and replaced tight wall-clock timing assertions across 9 test files with deterministic worklist-step budgets, oracle short-circuit checks, and structural complexity invariants.

## What's explicitly out of scope

- Unmodeled host runtimes and native binary extensions — the engine
  targets broad, spec-faithful ECMAScript (ES2024+) semantics plus
  standard browser/WHATWG DOM & Web APIs (`default-typedb.js`), opt-in
  Node.js runtime & built-in modules (`node-typedb.js`, tracing JS
  libraries in `node_modules/` until native built-ins or `.node` addons),
  and custom runtimes via `extendTypeDB` / `createTypeDB`. Native C++
  `.node` addons, proprietary browser extensions, and any remaining
  edge-case ECMAScript/Annex B corners are never silently faked; they
  surface explicitly as `unimplemented`, `external-module`, or
  `opaque-call` assumptions.
- Machine-checked formal verification of the soundness theorem — the
  theorem is stated in `docs/ABSTRACT-DOMAIN.md` as a design target
  backed by adversarial soundness tests and the labelled precision/recall
  benchmark, not a Coq/Lean proof. Every remaining `unimplemented` /
  `soundness` assumption is a visible gap against it.
- Cross-process persistent incremental caching (reusing a serialized
  trace across edits) — the library is a pure function from input to
  Trace (with opt-in in-process IR/external caching via
  `createAnalyzer({ cacheModules: true })`). Persistent cross-process
  incremental analysis is a future optimization, not a core feature.
- Untrusted-input OS-level DoS sandboxing — `DEFAULT_ANALYSIS_TIMEOUT_MS`,
  caller `options.budget` (`timeoutMs`, `worklistSteps`), and `AbortSignal`
  bound analysis time and report `budget-exceeded` cleanly, while OS
  process/memory isolation against hostile inputs remains the caller's
  deployment responsibility.

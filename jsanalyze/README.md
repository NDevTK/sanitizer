# jsanalyze

A self-contained, whole-program static analysis library for JavaScript and
browser HTML/DOM projects, built from first principles for **path-sensitive
precision**, **explicit soundness tracking**, and **strictly iterative
execution that never overflows the call stack**.

`jsanalyze` ships its own iterative ES2025 lexer and ESTree parser (zero
external JS parser dependencies), lowers code into typed SSA IR, runs a
path-sensitive abstract-interpretation fixpoint backed by vendored Z3 5.5.0
WASM, and returns a single consumer-agnostic `Trace`.

Everything under `consumers/` is a **reference example usage** layered strictly
over the public API (`require('./jsanalyze')`) — demonstrating how to build
taint/PoC reporting, Content-Security-Policy derivation, network endpoint
tracing, and safe DOM source-to-source conversion without ever touching engine
internals.

---

## Architecture

```
Source (JS / HTML / CSS / multi-file project)
  │
  ▼
src/index.js + src/pipeline/     Public facade + 3 explicit catch boundaries:
  │  ├── pipeline/prepare.js      HTML/script extraction, external loader, ES graph
  │  ├── pipeline/context.js      Canonical `AnalysisContext` schema & factory
  │  ├── pipeline/schedule.js     Whole-program callback fixpoint + heap GC
  │  └── pipeline/finalize.js     Complete Trace projection, Z3 post-pass, filter
  ▼
src/lex.js + src/parse.js        Self-contained iterative ES2025 lexer & parser
  │  + src/ast-scope.js           Canonical ESTree walker, scope & purity (`api.ast`)
  ▼
src/ir.js + src/ir/              Typed SSA IR + CFG (`ops`, `scope`, `control-flow`,
  │                               `classes-modules`, `expr`)
  ▼
src/worklist.js + src/worklist/  Iterative B4 multi-variant fixpoint (`liveness`,
  │  → src/transfer.js            `refine`) → capability-scoped `TransferRegistry`:
  │    ├── transfer/primitives.js Bottom-layer TypeDB, Promise, throw & escape helpers
  │    ├── transfer/frame-env.js  Explicit per-frame dynamic state (push/pop)
  │    ├── transfer/effects.js    Transitive EffectSummary + epoch snapshots
  │    ├── transfer/operators.js  Pure JS/abstract/SMT operators
  │    ├── transfer/eval-ops.js   Key enumeration, ToPrimitive, instanceof, BinOp/UnOp
  │    ├── transfer/typedb-calls.js TypeDB call returns, writes & taint escapes
  │    ├── transfer/props.js      Property/index/global reads, writes & DOM cells
  │    ├── transfer/interproc.js  Calls, k-CFA summary cache, promises & callbacks
  │    ├── transfer/alloc.js      Object/array/class/closure allocation & spread
  │    ├── transfer/cast.js       `await`, iteration, `forInKeys` & coercion casts
  │    ├── transfer/selectors.js  CSS selector TypeDB resolver, regex & MIME
  │    ├── transfer/sinks.js      Pure source attribution, TaintFlow & trace recorders
  │    ├── transfer/construct.js  `new` & Web-API constructor models
  │    └── transfer/builtins.js   Dispatcher over per-domain handlers:
  │        └── builtins/{core,array,object,collections,web,string-regexp}.js
  │  → src/domain.js + src/domain/ Acyclic stack: `hamt` → `product` → `value` →
  │                                `heap` → `state` (zero dependency cycles)
  │  → src/default-typedb.js      Deep-frozen TypeDB + `extendTypeDB` / `createTypeDB`
  │  → src/smt.js + src/smt-guards.js + src/z3.js
  │                               AST-first SMT formulas, pure axiom/symbol-graph
  │                               builders (`api.smt`), and instance-scoped Z3 WASM
  │                               (`createZ3Solver` / `createAnalyzer`)
  ▼
Trace + query.value (src/value-view.js)
  ├── taintFlows                  Reachable source→sink flows + SMT formulas
  ├── calls                       Call sites + `resolved.effect` semantic facts
  ├── domMutations                Element property writes & `setAttribute*`
  ├── innerHtmlAssignments        Evaluated `innerHTML`/`outerHTML` writes
  ├── htmlResources               Static HTML & CSS resource/inline inventory
  ├── assumptions                 Explicit ledger of every approximation
  └── solveWitness(formula, opts) Engine-owned Z3 witness solver
  │
  ▼
consumers/  (example usages — import ONLY public API)
  ├── taint-report.js (+ poc-oracle.js)      Exploit PoC synthesis & reproducers
  ├── csp-derive.js                          Minimal Content-Security-Policy
  ├── fetch-trace.js                         Network request & parameter discovery
  └── dom-convert.js                         Unsafe HTML/sink → safe DOM rewriter:
      ├── dom-convert/{edit-tree,runtime-helpers,html-markup,html-plan,js-emit,security-rewrites}.js
      └── html-templates.js + html-templates/{scopes,ast-utils,accumulators}.js
```

---

## Design Principles

1. **Zero external JS parser dependencies.** Lexing (`src/lex.js`) and parsing
   (`src/parse.js`) are both hand-written and strictly iterative — no
   recursive-descent parser, no `acorn`, no call-stack crashes on deeply nested
   expressions. Every AST node carries exact `{ start, end, loc }` spans.

2. **Strictly iterative & catch-free engine.** All walkers, worklists, SMT AST
   rewriters, and HTML tokenizers use explicit heap stacks. Only three explicit
   boundary `catch` handlers exist in `src/index.js` (parse boundary, module
   walk boundary, per-callback fixpoint boundary), each recording an
   `Assumption`. Enforced automatically by `test/no-caps.test.js`.

3. **Whole-program fixpoint across entry points.** Module top-level code plus
   registered callbacks (`addEventListener`, `on*`, timers, `Promise.then`,
   `MutationObserver`, `BroadcastChannel`, `MessageChannel`, exported
   functions) are walked to fixpoint. Cross-handler state propagates through
   module globals, selective `ClosureCell` boxing, symbolic `ite` heap joins,
   and DOM-identity cells (`getElementById("x").dataset`, `setAttribute` /
   `getAttribute`).

4. **Consumer-agnostic semantic effects.** `src/default-typedb.js` declares
   sources, sinks, sanitizers, return types, and **semantic effects**
   (`network-request`, `resource-load`, `code-eval`, `html-write`,
   `dom-attr-write`, `css-rule-write`, `trusted-types-policy`) projected onto
   `trace.calls[].resolved.effect` and queryable via `query.effects(trace, ...)`.
   Shadowed locals (`function fetch()`, `function eval()`, `function setTimeout()`)
   and plain JS objects with DOM-named methods (`{ setAttribute(){}, innerHTML: '' }`)
   produce zero false positives.

5. **AST-first SMT & Z3 5.5.0 WASM.** `src/smt.js` builds immutable structural
   AST nodes (`.ast`) with lazy, memoized `.expr` serialization, iterative
   bottom-up rewriters, a concrete evaluator, and catch-free JS codecs.
   `src/z3.js` runs vendored Z3 `5.5.0` WASM with explicit `Solver.release()`
   and `Model.release()`, solving standard theories plus exact JS operators
   (`js.toLowerCase`, `js.toUpperCase`, `js.trim*`, `js.urlProtocol`/
   `urlOrigin`/`urlHostname`/`urlHost`, `js.atob`, `js.decodeURI*`,
   `js.encodeURI*`, `js.jsonStringifyInner`) in both Layer 5 refutation and
   `trace.solveWitness()`.

6. **Single precision axis: `options.accept`.** Every approximation raises an
   `Assumption` record with a reason code and source location. Trade-offs are
   controlled uniformly via the `accept` set (e.g. adding `'smt-skipped'` for
   fast mode, removing `'summary-reused'` for full context sensitivity).

7. **Pure core engine, example consumers outside `src/`.** Consumer-specific
   machinery (such as `consumers/html-templates.js` for DOM refactoring and
   `consumers/poc-oracle.js` for PoC execution verification) lives in
   `consumers/`, built strictly over the public `analyze` / `parse` / `query` /
   `html` APIs.

---

## Core Library API (`require('./jsanalyze')`)

```js
const {
  analyze,          // (input, options?) => Promise<Trace>
  parse,            // (source, filename?) => ESTree Program
  query,            // Pure Trace queries: taintFlows, effects, calls, assumptions, pathTo, ...
  resetCache,       // Hard-reset Z3 solver cache & shared instance
  AssumptionTracker,
  REASONS,
  DEFAULT_ACCEPT,
  // Canonical engine utilities exposed through the public entry point:
  smt,              // AST-first SMT constructors, astOf, rewriters, codecs & evaluator
  z3,               // checkPathSat, getModelWithStatus, solveWitness, refuteTrace
  html,             // HTML tokenizer, parser & source-preserving serializer
  defaultTypeDB,    // Default browser/DOM TypeDB
} = require('./jsanalyze');
```

### Analyzing a single file or HTML document

```js
const { analyze, query } = require('./jsanalyze');

const trace = await analyze(
  'const h = location.hash.slice(1); document.getElementById("out").innerHTML = h;'
);

for (const flow of query.taintFlows(trace)) {
  console.log(
    flow.sink.targetType + '.' + flow.sink.prop,
    '<-',
    flow.source.map(s => s.label).join(', ')
  );
}
```

### Analyzing a multi-file project

```js
const trace = await analyze(
  {
    'index.html': '<!doctype html><div id="out"></div><script src="store.js"></script><script src="app.js"></script>',
    'store.js':   'var items = []; function add(x) { items.push(x); }',
    'app.js':     'add(location.hash); document.getElementById("out").innerHTML = items.join("");',
  },
  { project: ['store.js', 'app.js'] }
);
```

HTML files in multi-file inputs are tokenized once by the engine: inline
`<script>` blocks, `on*` handlers, `javascript:` URLs, and `<iframe srcdoc>`
documents are analyzed automatically, DOM `id`/`class`/`name` tags narrow
`getElementById`/`querySelector` element types, and static HTML/CSS origins
populate `trace.htmlResources`.

### Writing your own consumer

Because every semantic fact lives on `Trace` and `query`, writing a custom
analysis tool takes only a few lines:

```js
const { analyze, query } = require('./jsanalyze');

async function findDynamicCodeExecution(files) {
  const trace = await analyze(files);
  return query.effects(trace, 'code-eval').map(c => ({
    form: c.resolved.effect.form,
    site: c.site,
    arg0: c.args[0],
  }));
}
```

---

## Example Usages (`consumers/`)

Everything in `jsanalyze/consumers/` is a reference example consumer layered
strictly over the public API (enforced by `test/architecture-boundary.test.js`).
Each accepts raw source/files or a precomputed `{ trace }` so one `analyze()`
call can drive all of them together.

### 1. Taint Report & PoC Synthesis (`consumers/taint-report.js`)

Combines `trace.taintFlows` with declarative exploit shapes from
`defaultTypeDB.exploits`, solves attacker inputs through `z3` /
`trace.solveWitness()`, verifies rendered HTML/JS execution via
`consumers/poc-oracle.js`, and emits runnable browser reproducers (including
cross-handler `prerequisites`):

```js
const taintReport = require('./jsanalyze/consumers/taint-report.js');

const report = await taintReport.analyze(
  'const h = location.hash.slice(1); if (h.startsWith("go:")) document.body.innerHTML = h.slice(3);',
  { contextUrl: 'https://victim.example/app' }
);

for (const flow of report.flows) {
  if (flow.poc && flow.poc.verdict === 'synthesised') {
    console.log(flow.poc.reproducer);
  }
}
```

### 2. CSP Derivation (`consumers/csp-derive.js`)

Derives a minimal Content-Security-Policy purely from `query.effects(trace)`,
`trace.domMutations`, `trace.innerHtmlAssignments`, and `trace.htmlResources`
— with zero HTML re-tokenization (`await csp.derive(null, { trace })` works):

```js
const csp = require('./jsanalyze/consumers/csp-derive.js');

const policy = await csp.derive({
  'index.html': '<script src="https://cdn.example/app.js"></script>',
  'app.js':     'fetch("https://api.example/v1/user");',
});
// policy['script-src']  -> ["'self'", "https://cdn.example"]
// policy['connect-src'] -> ["'self'", "https://api.example"]
```

### 3. Network Endpoint Discovery (`consumers/fetch-trace.js`)

Extracts HTTP/WebSocket/EventSource/Beacon/XHR endpoints, methods, headers,
body fields, query parameter keys, and URL taint labels via
`query.effects(trace, 'network-request')` and clean `.entries` snapshots:

```js
const fetchTrace = require('./jsanalyze/consumers/fetch-trace.js');

const requests = await fetchTrace.trace(
  'const h = new Headers({ Authorization: "Bearer tok" }); fetch("https://api.example/items?page=1", { method: "POST", headers: h });'
);
```

### 4. Safe DOM Rewriter (`consumers/dom-convert.js`)

Rewrites inline HTML handlers/styles/scripts (`convertHtmlMarkup`) and unsafe
JS DOM sinks (`innerHTML`, `outerHTML`, `insertAdjacentHTML`, `setHTMLUnsafe`,
`createContextualFragment`, `document.write`/`writeln`, tainted navigation,
dynamic `eval`/`Function`/string timers, unsafe `setAttribute*`) into safe
`createElement` / `createElementNS` / `createTextNode` / `__safeNav` code
using the consumer-side `consumers/html-templates.js` helper over public
`parse` + `html` + `Trace`:

```js
const { convertProject } = require('./jsanalyze/consumers/dom-convert.js');

const rewritten = await convertProject({
  'app.js': 'document.body.innerHTML = "<p>" + location.hash + "</p>";',
});
```

---

## Layout

```
jsanalyze/
├── index.js                   Public package entry (`require('./jsanalyze')`)
├── src/
│   ├── immutable.js           Genuinely immutable `FrozenSet` & `freezeSet`
│   ├── registry.js            Shared capability-scoped module registry (`TransferRegistry` & `IrRegistry`)
│   ├── lex.js                 Self-contained iterative ES2025 lexer
│   ├── parse.js               Self-contained iterative ESTree parser (standard `TaggedTemplateExpression`)
│   ├── ast-scope.js           Canonical iterative ESTree walker, scope & purity (`api.ast`)
│   ├── ir.js                  Typed SSA IR, multi-file builder & capability-scoped `IrRegistry`
│   ├── ir/
│   │   ├── ops.js             `OP`/`TERM` enums, `IMPLICIT_ERR_SENTINEL`, `createIrContext`, CFG/SSA builder
│   │   ├── scope.js           Lexical scopes, hoisting, captures & phi insertion
│   │   ├── control-flow.js    Statements, loops, try/catch/finally, switch, generators
│   │   ├── classes-modules.js Classes, private fields, destructuring & ES module linking
│   │   └── expr.js            Iterative expression, call & operator lowering
│   ├── domain.js              Pure acyclic abstract-domain facade
│   ├── domain/
│   │   ├── kinds.js           Leaf `V` value-kind enum
│   │   ├── positional-facts.js Pure positional HTML/URL summary merge & lattice order
│   │   ├── hamt.js            Persistent 32-way bitmap-indexed HAMT overlays (`O(log_32 N)`)
│   │   ├── product.js         Declarative 29-facet `SEMANTIC_FACETS` + covariant `typeNames`
│   │   ├── value.js           Value lattice, constructors, refiners, join/widen/leq
│   │   ├── heap.js            Field-sensitive heap cells with disjoint compartments & denotation
│   │   └── state.js           `State` lattice, path algebra, `dynIdx` & `liveStateSubsumes`
│   ├── pipeline/
│   │   ├── prepare.js         Input normalization, HTML extraction, external & ES import plan
│   │   ├── context.js         Canonical `AnalysisContext` schema & factory
│   │   ├── schedule.js        Whole-program callback fixpoint & heap GC
│   │   └── finalize.js        Complete `ValueView.projectValue` projection & Z3 post-pass
│   ├── transfer.js            Core IR instruction dispatcher & scoped `TransferRegistry`
│   ├── transfer/
│   │   ├── primitives.js      Bottom-layer TypeDB, Promise, throw & escape helpers
│   │   ├── cells.js           Lower-layer heap cell writers, collection predicates & DOM pool
│   │   ├── frame-env.js       Explicit per-frame dynamic state push/pop (`withFrameEnv`)
│   │   ├── effects.js         Transitive per-function `EffectSummary` & `snapshotEpochs`
│   │   ├── eval-ops.js        Key enumeration, ToPrimitive, instanceof, BinOp/UnOp
│   │   ├── typedb-calls.js    TypeDB call returns, writes & taint escapes
│   │   ├── props.js           Property/index read/write/delete, Proxy traps & DOM mirroring
│   │   ├── interproc.js       Call dispatch, k-CFA summary cache, Promises & callbacks
│   │   ├── alloc.js           Object/array/class/closure allocation & spread expansion
│   │   ├── cast.js            `await`, iteration, `forInKeys` & coercion casts
│   │   ├── operators.js       JS/abstract/SMT binary & string/array operators
│   │   ├── selectors.js       CSS selector TypeDB resolver, regex & MIME
│   │   ├── sinks.js           Pure source attribution, TaintFlow & trace recorders
│   │   ├── construct.js       `new` & Web-API constructor models
│   │   ├── builtins.js        Domain handler dispatcher for JS/Web builtins
│   │   └── builtins/
│   │       ├── core.js        Function, Promise, JSON, Math, Number, globals
│   │       ├── array.js       Array, Blob, WeakRef, Error & opaque iteration
│   │       ├── object.js      Object.*, Reflect.*, Proxy.revocable, hasOwn
│   │       ├── collections.js Map, WeakMap, Set, WeakSet, Generator
│   │       ├── web.js         URL, URLSearchParams, Headers, FormData, DOMParser, Channels
│   │       └── string-regexp.js String.prototype, String.raw, RegExp.prototype
│   ├── value-view.js          Exhaustive public `ValueView` (`query.value`) & `projectValue`
│   ├── worklist.js            Iterative B4 multi-variant fixpoint driver
│   ├── worklist/
│   │   ├── liveness.js        SSA defs, backwards liveness, control-relevance, RPO & phi baking
│   │   └── refine.js          Branch condition refinement, allowlist & sanitizer guards
│   ├── typedb.js              TypeDB schema, lookup & immutable `extendTypeDB`/`createTypeDB`
│   ├── default-typedb.js      Deep-frozen browser/DOM TypeDB with semantic `effect` descriptors
│   ├── smt.js                 AST-first SMT formulas, rewriters, evaluator & codecs
│   ├── smt-guards.js          Pure SMT-LIB axiom, URL-op & symbol-graph builders (`api.smt`)
│   ├── z3.js                  Instance-scoped Z3 5.5.0 WASM (`createZ3Solver`, `setZ3Init`) & solver bridge
│   ├── html/
│   │   ├── entities.js        Element classes, ASCII helpers & WHATWG character references
│   │   ├── tokenizer.js       Tag scanning, DOCTYPE/quirks, context resolution & streaming driver
│   │   ├── tree-builder.js    HTML5 tree construction state machine (`tokenize`, `parse`, `endState`)
│   │   └── serialize.js       URL helpers, token/tree serializers & HTML input sniffer
│   ├── assumptions.js         Assumption tracker, reason codes & frozen `DEFAULT_ACCEPT`
│   ├── query.js               Pure query helpers over Trace (`effects`, `domMutations`, `value`, `serializeTrace`, O(1) `reachability`, ...)
│   └── index.js               Core entry point (`analyze`, `createAnalyzer`, `extendTypeDB`, `ast`)
├── consumers/                 Reference example usages (import only public API)
│   ├── taint-report.js        Taint report + Z3 PoC synthesis & reproducers
│   ├── poc-oracle.js          Iterative HTML & JS execution context oracle
│   ├── csp-derive.js          Content-Security-Policy derivation
│   ├── fetch-trace.js         Network endpoint & header/query discovery
│   ├── dom-convert.js         Safe DOM / CSP source-to-source converter facade
│   ├── dom-convert/
│   │   ├── edit-tree.js       Composable hierarchical `EditTree` & `parenthesizeForSlot`
│   │   ├── runtime-helpers.js Single canonical URL blocklist & injected runtime helpers
│   │   ├── html-markup.js     HTML-side CSP conversion & CSS style parser
│   │   ├── html-plan.js       Declarative HTML/fragment planning & expression slicing
│   │   ├── js-emit.js         DOM fragment codegen, helper twins & accumulators
│   │   └── security-rewrites.js Per-file JS security rewrites & EditTree orchestration
│   ├── html-templates.js      HTML accumulator template facade for dom-convert
│   └── html-templates/
│       ├── scopes.js          Iterative static value & markup-freedom inference (reuses `api.ast`)
│       ├── ast-utils.js       HTML sink & syntax-span extractors
│       └── accumulators.js    Loop/branch/switch/map-join/push-join template extraction
├── vendor/
│   ├── async-mutex/           Vendored runtime dependency for z3-solver
│   └── z3-solver/             Vendored Z3 5.5.0 WASM + self-contained browser.esm.js
├── scripts/
│   └── build-bundle.js        Bundles src/ (+ consumers/, or `--core-only`) into browser IIFE
├── browser-bundle.js          Self-contained browser IIFE (`globalThis.Jsanalyze`)
├── test/
│   ├── run.js                 Zero-dependency test runner (84 suites, 1,472 tests)
│   ├── no-caps.test.js        Enforces catch-free, cap-free engine invariants
│   ├── architecture-boundary.test.js  Enforces D11.1 boundary, acyclic graph, exports & modularity
│   ├── architecture-design.test.js    Verifies HAMT, ValueView, EffectSummary, SmtSolver, TypeDB, EditTree, immutability
│   └── *.test.js              Unit, integration, precision & browser-bridge E2E tests
└── docs/
    ├── API.md
    ├── DESIGN-DECISIONS.md
    ├── IR.md
    ├── ABSTRACT-DOMAIN.md
    └── ASSUMPTIONS.md
```

---

## Browser Bundle & Web UI

`jsanalyze/scripts/build-bundle.js` recursively bundles every module under
`src/` and `consumers/` into `jsanalyze/browser-bundle.js`,
exposing `globalThis.Jsanalyze` (with `Jsanalyze.consumers` attached for the
`/analyzer` browser UI). Pass `--core-only` to emit a smaller engine-only
bundle (`browser-bundle.core.js`) without consumers.

The `/analyzer` web UI loads only:
1. `analyzer/jsanalyze-z3-browser.js` (Z3 5.5.0 WASM bootstrap)
2. `jsanalyze/browser-bundle.js` (`globalThis.Jsanalyze`)
3. `analyzer/jsanalyze-bridge.js`

No external JS parser script is required.

---

## Development & Testing

```sh
# Run the full test suite (84 test files, 1,472 tests; no npm install required)
node jsanalyze/test/run.js

# Rebuild the browser bundle after editing src/ or consumers/
node jsanalyze/scripts/build-bundle.js
```

See `docs/DESIGN-DECISIONS.md` for detailed architectural rationale.

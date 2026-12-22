# jsanalyze

A self-contained, whole-program static analysis library for JavaScript and
browser HTML/DOM projects, built from first principles for **path-sensitive
precision**, **explicit soundness tracking**, and **strictly iterative
execution that never overflows the call stack**.

`jsanalyze` ships its own iterative ES2025 lexer and ESTree parser (zero
external JS parser dependencies), lowers code into typed SSA IR, runs a
path-sensitive abstract-interpretation fixpoint backed by vendored Z3 5.5.0
WASM, and returns a single consumer-agnostic `Trace`.

Everything under `consumers/` is layered strictly over the public core API
(`require('./jsanalyze/core')`) and exposed through the `api.security`
namespace (`require('./jsanalyze').security` / `require('./jsanalyze/security')`
/ `globalThis.Jsanalyze.security`):
`audit` (single-pass multi-consumer orchestrator), `taintReport`, `cspDerive`,
`domConvert`, `fetchTrace`, `htmlTemplates`, and `pocOracle`.
Assumption-aware dead-code analysis lives directly in shared core as
`api.query.deadCode(trace, options?)` over `trace.units` (and is automatically
surfaced on `taintReport.analyze()` and `security.audit()`).

---

## Architecture

```
Source (JS / HTML / CSS / multi-file project + optional external scripts)
  │
  ▼
src/index.js + src/pipeline/     Public core facade + 3 explicit catch boundaries:
  │  ├── pipeline/prepare.js      HTML/script extraction, external loader, ES graph, `trace.units`
  │  ├── pipeline/context.js      Canonical `AnalysisContext` schema & factory
  │  ├── pipeline/schedule.js     Whole-program callback fixpoint + heap GC
  │  └── pipeline/finalize.js     Complete Trace projection, Z3 post-pass, filter
  ▼
src/lex.js + src/parse.js        Self-contained iterative ES2025 lexer & parser
  │  + src/ast-scope.js           Canonical ESTree walker, scope, region & SCC graph (`api.ast`)
  ▼
src/ir.js + src/ir/              Typed SSA IR + CFG (`ops`, `scope`, `control-flow`,
  │                               `classes-modules`, `expr`)
  ▼
src/worklist.js + src/worklist/  Iterative B4 multi-variant fixpoint (`liveness`,
  │  ├── cfg-analysis, variants, exit-summary, loop-exit-narrow
  │  └── worklist/refine/*        6-file strictly acyclic refinement DAG
  │  → src/transfer.js            Capability-scoped `TransferRegistry` (audited SCCs):
  │    ├── transfer/primitives.js Bottom-layer TypeDB, Promise, throw & escape helpers
  │    ├── transfer/frame-env.js  Explicit per-frame dynamic state on sealed `ctx.frame` (push/pop)
  │    ├── transfer/effects.js    Transitive EffectSummary + epoch snapshots
  │    ├── transfer/operators.js  Pure JS/abstract/SMT operators
  │    ├── transfer/eval-ops.js   Key enumeration, ToPrimitive, instanceof, BinOp/UnOp
  │    ├── transfer/typedb-calls.js TypeDB call returns, writes & taint escapes
  │    ├── transfer/props.js      Property/index/global facade over `transfer/props/*` (5-file DAG)
  │    ├── transfer/interproc.js  Calls, k-CFA summaries, promises & callbacks (`transfer/interproc/*`)
  │    ├── transfer/alloc.js      Object/array/class/closure allocation & spread
  │    ├── transfer/cast.js       `await`, iteration, `forInKeys` & coercion casts
  │    ├── transfer/selectors.js  CSS selector TypeDB resolver, regex & MIME
  │    ├── transfer/sinks.js      Pure source attribution, TaintFlow & trace recorders
  │    ├── transfer/construct.js  `new`, user class/closure ctors & spread expansion
  │    ├── transfer/construct-es.js ECMAScript built-in constructors (TypedArray/Map/Set/Promise/Proxy/Error)
  │    ├── transfer/construct-web.js Web-API built-in constructors (Blob/URL/Request/Response/Headers/FormData)
  │    └── transfer/builtins.js   Dispatcher over flat per-domain handlers:
  │        └── builtins/{core,array-*,object-*,collections,web,string-*}.js
  │  → src/domain.js + src/domain/ Acyclic stack: `hamt` → `product` → `value-{core,order,*,refine}` →
  │                                `heap` → `dyn-idx` → `state` → `state-merge` (zero cycles)
  │  → src/default-typedb.js + src/node-typedb.js
  │                                Deep-frozen browser & opt-in Node.js TypeDBs + `extendTypeDB` / `createTypeDB`
  │  → src/smt.js + src/smt-guards.js + src/z3.js
  │                                AST-first SMT formulas, pure axiom/symbol-graph
  │                                builders (`api.smt`), and instance-scoped Z3 WASM
  │                                (`createZ3Solver` / `createAnalyzer`)
  ▼
Trace + query (`src/query.js`, `src/dead-code.js`, `src/value-view.js`)
  ├── units                       Pre-normalized analyzed JS units (files, inline scripts, externals)
  ├── taintFlows                  Reachable source→sink flows + SMT formulas
  ├── calls                       Call sites + `resolved.effect` semantic facts
  ├── domMutations                Element property writes & `setAttribute*`
  ├── innerHtmlAssignments        Evaluated `innerHTML`/`outerHTML` writes
  ├── htmlResources               Static HTML & CSS resource/inline inventory
  ├── reachability                Per-block instruction & terminator reachability
  ├── assumptions                 Explicit ledger of every approximation
  ├── query.deadCode(trace, opts) Assumption-aware semantic & lexical dead-code query
  └── solveWitness(formula, opts) Engine-owned Z3 witness solver
  │
  ▼
api.security  (security.js / jsanalyze/security — import ONLY public core API `src/index.js`)
  ├── audit                       Single-pass orchestrator over one shared Trace
  ├── taintReport (+ pocOracle)   Exploit PoC synthesis, taint reports & dead-code summary
  ├── cspDerive                   Minimal CSP (`derive` / sync `fromTrace`) + taint warnings
  ├── fetchTrace                  Network endpoint discovery (`trace` / sync `fromTrace`)
  ├── domConvert                  Unsafe HTML/sink → safe DOM rewriter (allowlist runtime)
  │   └── dom-convert/{edit-tree,runtime-helpers,html-markup,html-plan,js-emit,security-rewrites}.js
  └── htmlTemplates               HTML accumulator templates (`html-templates/*`)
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

7. **Pure core engine, `api.security` outside `src/`.** Core engine code
   under `src/` (`jsanalyze/core`) never imports consumer code. Security and
   reporting tools live under `consumers/` and are exported via `api.security`,
   built strictly over the public core API (`analyze`, `ast`, `query`, `html`,
   `smt`, `z3`).

---

## Core Library API (`require('./jsanalyze')` / `require('./jsanalyze/core')`)

```js
const {
  analyze,          // (input, options?) => Promise<Trace>
  createAnalyzer,   // (defaults?) => isolated AnalyzerInstance
  createZ3Solver,   // (options?) => isolated SmtSolver
  extendTypeDB,     // (patch | base, patch) => frozen TypeDB
  createTypeDB,     // (spec?) => frozen standalone TypeDB
  parse,            // (source, filename?) => ESTree Program
  ast,              // parse, traverse, analyzeScopes, analyzeRegion, declarationGraph, findUnusedBindings, findPropertyAccesses, ...
  query,            // Pure Trace queries: taintFlows, effects, calls, assumptions, pathTo, ...
  resetCache,       // Hard-reset Z3 solver cache & shared instance
  AssumptionTracker,
  REASONS,
  DEFAULT_ACCEPT,
  // Canonical engine utilities exposed through the public entry point:
  smt,              // AST-first SMT constructors, astOf, rewriters, codecs & evaluator
  z3,               // checkPathSat, getModelWithStatus, solveWitness, refuteTrace
  html,             // HTML tokenizer, parser, script classifiers & source-preserving serializer
  external,         // Opt-in external script/module URL resolution & loader
  defaultTypeDB,    // Default browser/DOM TypeDB
  nodeTypeDB,       // Opt-in Node.js runtime & built-in modules TypeDB
  // Security & reporting namespace (on root `jsanalyze`, omitted on `jsanalyze/core`):
  security,         // { audit, taintReport, cspDerive, domConvert, fetchTrace, htmlTemplates, pocOracle }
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

// Assumption-aware dead-code query over the exact same Trace (multi-file, HTML, external scripts):
const dead = query.deadCode(trace);
```

### Analyzing a multi-file project (browser, ESM, or opt-in Node.js/CommonJS)

```js
const trace = await analyze(
  {
    'index.html': '<!doctype html><div id="out"></div><script src="store.js"></script><script src="app.js"></script>',
    'store.js':   'var items = []; function add(x) { items.push(x); }',
    'app.js':     'add(location.hash); document.getElementById("out").innerHTML = items.join("");',
  },
  { project: ['store.js', 'app.js'] }
);

// Opt-in Node.js platform (`platform: 'node'`): links CommonJS `require()` /
// `module.exports` / `.json` modules, Node built-in modules (`fs`, `child_process`,
// `http`, `vm`, ...), and defaults `typeDB` to `nodeTypeDB`:
const nodeTrace = await analyze(
  {
    'app.js':    'const { run } = require("./runner"); run(process.argv[2]);',
    'runner.js': 'const cp = require("node:child_process"); exports.run = (c) => cp.exec(c);',
  },
  { platform: 'node' }
);
```

HTML files in multi-file inputs are tokenized once by the engine: inline
`<script>` blocks, `on*` handlers, `javascript:` URLs, and `<iframe srcdoc>`
documents are analyzed automatically, normalized JS units are recorded on
`trace.units`, DOM `id`/`class`/`name` tags narrow `getElementById`/
`querySelector` element types, and static HTML/CSS origins populate
`trace.htmlResources`. Multi-file `ast.*` queries (`ast.findPropertyAccesses`,
`ast.findUnusedBindings`, `ast.declarationGraph`) share the exact same unit
preparation and parser, accepting a single AST, a `Trace`, or a multi-file map.

### Writing your own consumer

Because every semantic fact lives on `Trace` and `query`, writing a custom
analysis tool takes only a few lines:

```js
const { analyze, query } = require('./jsanalyze/core');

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

## Security API (`api.security` / `jsanalyze/security`)

Everything in `jsanalyze/consumers/` is layered strictly over the public core
API (`jsanalyze/core`, enforced by `test/architecture-boundary.test.js`) and
re-exported under `api.security`. Every consumer accepts either raw source/files
or an already-computed `Trace` directly, and `api.security.audit()` runs
`analyze()` **once** to project all security outputs together with per-pass
fault isolation.

### 0. Single-Pass Security Audit (`api.security.audit`)

```js
const { security } = require('./jsanalyze');

const res = await security.audit(
  {
    'index.html': '<script src="app.js"></script>',
    'app.js':     'fetch("https://api.example/v1"); document.body.innerHTML = location.hash.slice(1);',
  },
  { convert: true, contextUrl: 'https://victim.example/' }
);
// res.taint, res.deadCode, res.csp, res.fetches, res.converted, res.assumptions, res.partial
```

### 1. Taint Report & PoC Synthesis (`api.security.taintReport`)

Combines `trace.taintFlows` with declarative exploit shapes from
`defaultTypeDB.exploits`, solves attacker inputs through `z3` /
`trace.solveWitness()`, verifies rendered HTML/JS execution via
`pocOracle`, attaches core `query.deadCode(trace)` (`report.deadCode`, opt out
with `{ deadCode: false }`), and emits runnable browser reproducers (including
cross-handler `prerequisites`):

```js
const { taintReport } = require('./jsanalyze/security');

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

### 2. CSP Derivation (`api.security.cspDerive`)

Derives a minimal Content-Security-Policy (plus taint-derived policy warnings)
purely from `query.effects(trace)`, `trace.domMutations`,
`trace.innerHtmlAssignments`, and `trace.htmlResources` — with zero HTML
re-tokenization (`cspDerive.fromTrace(trace)` is synchronous):

```js
const { cspDerive } = require('./jsanalyze/security');

const policy = await cspDerive.derive({
  'index.html': '<script src="https://cdn.example/app.js"></script>',
  'app.js':     'fetch("https://api.example/v1/user");',
});
// policy['script-src']  -> ["'self'", "https://cdn.example"]
// policy['connect-src'] -> ["'self'", "https://api.example"]
```

### 3. Network Endpoint Discovery (`api.security.fetchTrace`)

Extracts HTTP/WebSocket/EventSource/Beacon/XHR endpoints, methods, headers,
body fields, query parameter keys, and URL taint labels via
`query.effects(trace, 'network-request')` (`fetchTrace.fromTrace(trace)` is
synchronous):

```js
const { fetchTrace } = require('./jsanalyze/security');

const requests = await fetchTrace.trace(
  'const h = new Headers({ Authorization: "Bearer tok" }); fetch("https://api.example/items?page=1", { method: "POST", headers: h });'
);
```

### 4. Safe DOM Rewriter (`api.security.domConvert`)

Rewrites inline HTML handlers/styles/scripts (`convertHtmlMarkup`) and unsafe
JS DOM sinks (`innerHTML`, `outerHTML`, `insertAdjacentHTML`, `setHTMLUnsafe`,
`createContextualFragment`, `document.write`/`writeln`, tainted navigation,
dynamic `eval`/`Function`/string timers, unsafe `setAttribute*`) into safe
`createElement` / `createElementNS` / `createTextNode` / `__safeNav` code
(with an allowlist runtime fragment fallback) using `htmlTemplates` over public
`parse` + `html` + `Trace`:

```js
const { domConvert } = require('./jsanalyze/security');

const rewritten = await domConvert.convertProject({
  'app.js': 'document.body.innerHTML = "<p>" + location.hash + "</p>";',
});
```

---

## Layout

```
jsanalyze/
├── index.js                   Public root entry (`require('./jsanalyze')` -> core + `security`)
├── security.js                Security namespace entry (`require('./jsanalyze/security')`)
├── src/
│   ├── immutable.js           Genuinely immutable `FrozenSet` & `freezeSet`
│   ├── registry.js            Shared capability-scoped module registry (`TransferRegistry` & `IrRegistry`)
│   ├── lex.js                 Self-contained iterative ES2025 lexer
│   ├── parse.js               Self-contained iterative ESTree parser (standard `TaggedTemplateExpression`)
│   ├── ast-scope.js           Canonical iterative ESTree walker, scope, region & SCC graph (`api.ast`)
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
│   │   ├── value-core.js      Value constructors, metadata, fingerprinting & truthiness
│   │   ├── value-order.js     Value partial order (`leq`) & equivalence (`equals`)
│   │   ├── value.js           Value lattice combinators (`disjunct`, `join`, `widen`)
│   │   ├── value-refine.js    Value-level branch & type refinement
│   │   ├── heap.js            Field-sensitive heap cells with disjoint compartments & denotation
│   │   ├── dyn-idx.js         Dynamic computed-index (`state.dynIdx`) stability & lattice ops
│   │   ├── state.js           `State` construction, mutators, path algebra & state join/widen/leq
│   │   └── state-merge.js     Precision-preserving variant merging, `liveStateSubsumes` & similarity
│   ├── pipeline/
│   │   ├── prepare.js         Input normalization, HTML extraction, external & ES import plan, `trace.units`
│   │   ├── context.js         Sealed `AnalysisContext` factory (frozen `config`/`outputs`, 13 sealed subsystems)
│   │   ├── schedule.js        Whole-program callback fixpoint & heap GC
│   │   └── finalize.js        Complete `ValueView.projectValue` projection & Z3 post-pass
│   ├── transfer.js            Core IR instruction dispatcher & scoped `TransferRegistry`
│   ├── transfer/
│   │   ├── primitives.js      Bottom-layer TypeDB, Promise, throw & escape helpers
│   │   ├── cells.js           Lower-layer heap cell writers, collection predicates & DOM pool
│   │   ├── frame-env.js       Explicit per-frame dynamic state push/pop over sealed `ctx.frame`
│   │   ├── effects.js         Transitive per-function `EffectSummary` & `snapshotEpochs`
│   │   ├── eval-ops.js        Key enumeration, ToPrimitive, instanceof, BinOp/UnOp
│   │   ├── typedb-calls.js    TypeDB call returns, writes & taint escapes
│   │   ├── props.js           Property/index/global facade over `transfer/props/*` (5-file DAG)
│   │   ├── interproc.js       Call dispatch, k-CFA summary cache, Promises & callbacks (`transfer/interproc/*`)
│   │   ├── alloc.js           Object/array/class/closure allocation & spread expansion
│   │   ├── cast.js            `await`, iteration, `forInKeys` & coercion casts
│   │   ├── operators.js       JS/abstract/SMT binary & string/array operators
│   │   ├── selectors.js       CSS selector TypeDB resolver, regex & MIME
│   │   ├── sinks.js           Pure source attribution, TaintFlow & trace recorders
│   │   ├── construct.js       `new`, user class/closure constructors, summary cache & spread expansion
│   │   ├── construct-es.js    ECMAScript built-in constructors (TypedArray, Map, Set, Promise, Proxy, Error)
│   │   ├── construct-web.js   Web-API built-in constructors (Blob, URL, Request, Response, Headers, FormData)
│   │   ├── builtins.js        Domain handler dispatcher for JS/Web builtins
│   │   └── builtins/
│   │       ├── core.js        Function, Promise, JSON, Math, Number, globals, CJS `require()`
│   │       ├── array-{helpers,binary,methods,iter,statics}.js
│   │       │                  Array, Blob, ArrayBuffer, TypedArray, DataView, WeakRef, Error & opaque iteration
│   │       ├── object-{descriptors,keys,proto,reflect}.js
│   │       │                  Object.*, Reflect.*, Proxy.revocable, Object.prototype.*
│   │       ├── collections.js Map, WeakMap, Set, WeakSet, Generator
│   │       ├── web.js         URL, URLSearchParams, Headers, FormData, DOMParser, Channels
│   │       └── string-{regexp-helpers,replace,match,regexp}.js
│   │                          String.prototype, String.raw & RegExp.prototype handlers
│   ├── value-view.js          Exhaustive public `ValueView` (`query.value`) & `projectValue`
│   ├── worklist.js            Iterative B4 multi-variant Bourdoncle-WTO fixpoint driver
│   ├── worklist/
│   │   ├── liveness.js        SSA defs, backwards liveness, control-relevance, Bourdoncle WTO & phi baking
│   │   ├── cfg-analysis.js    Static per-function CFG analysis, exact-array loops, guards & thresholds
│   │   ├── variants.js        Per-block variant insertion, coalescing, widening & state tagging
│   │   ├── exit-summary.js    Exit-variant collection, boolean predicate splits & `fnMayBe`
│   │   ├── loop-exit-narrow.js Post-loop narrowing for array-validation & char-scanner loops
│   │   └── refine.js          Branch condition refinement facade over `worklist/refine/*` (6-file DAG)
│   ├── bounds.js              Single canonical home of all 14 named analysis/solver bounds
│   ├── external.js            Shared browser fetch + Node `node_modules`/`package.json#imports` external loader
│   ├── json-safe.js           Catch-free iterative RFC 8259 JSON parser
│   ├── typedb.js              TypeDB schema, lookup & immutable `extendTypeDB`/`createTypeDB`
│   ├── default-typedb.js      Deep-frozen browser/DOM TypeDB with semantic `effect` descriptors
│   ├── node-typedb.js         Deep-frozen opt-in Node.js runtime & built-in modules TypeDB
│   ├── smt.js                 AST-first SMT formulas, rewriters, evaluator & codecs
│   ├── smt-guards.js          Pure SMT-LIB axiom, URL-op & symbol-graph builders (`api.smt`)
│   ├── z3.js                  Instance-scoped Z3 5.5.0 WASM (`createZ3Solver`, `setZ3Init`) & solver bridge
│   ├── html/
│   │   ├── entities.js        Element classes, ASCII helpers & WHATWG character references
│   │   ├── tokenizer.js       Tag scanning, DOCTYPE/quirks, context resolution & streaming driver
│   │   ├── tree-builder.js    HTML5 tree construction state machine (`tokenize`, `parse`, `endState`)
│   │   └── serialize.js       URL helpers, token/tree serializers & HTML input sniffer
│   ├── assumptions.js         Assumption tracker, reason codes & frozen `DEFAULT_ACCEPT`
│   ├── dead-code.js           Assumption-aware semantic & lexical dead-code query (`query.deadCode`)
│   ├── query.js               Pure query helpers over Trace (`deadCode`, `effects`, `domMutations`, `value`, `serializeTrace`, ...)
│   └── index.js               Core entry point (`jsanalyze/core` — zero consumers loaded)
├── consumers/                 Security consumers (import ONLY public core API `../src/index.js`)
│   ├── shared.js              Shared Trace resolution, option extraction & AbortSignal helpers
│   ├── audit.js               Single-pass `security.audit()` orchestrator over one shared Trace
│   ├── taint-report.js        Taint report + Z3 PoC synthesis, reproducers & dead-code summary
│   ├── poc-oracle.js          Iterative HTML & JS execution context oracle
│   ├── csp-derive.js          Content-Security-Policy derivation + taint-derived warnings
│   ├── fetch-trace.js         Network endpoint & header/query discovery
│   ├── dom-convert.js         Safe DOM / CSP source-to-source converter facade
│   ├── dom-convert/
│   │   ├── edit-tree.js       Composable hierarchical `EditTree` & `parenthesizeForSlot`
│   │   ├── runtime-helpers.js Allowlist runtime HTML fragment sanitizer & URL guard helpers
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
│   ├── build-bundle.js        Bundles src/ (+ consumers/, or `--core-only`) into browser IIFE
│   ├── benchmark-precision-recall.js Labelled DOM-XSS / security benchmark gate (`--corpus` for real libraries)
│   └── check-corpus.js        Real-world JS corpus parser validation
├── browser-bundle.js          Self-contained browser IIFE (`globalThis.Jsanalyze`)
├── test/
│   ├── run.js                 Zero-dependency test runner (1,500+ tests)
│   ├── no-caps.test.js        Enforces catch-free, cap-free engine invariants
│   ├── architecture-boundary.test.js  Enforces D11.1 boundary, acyclic graph, sealed `ctx`, exports & modularity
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
exposing `globalThis.Jsanalyze` (with `Jsanalyze.security` attached for the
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
# Run the full test suite (no npm install required)
node jsanalyze/test/run.js

# Run the precision/recall security benchmark gate (+ real-library HTML bootstrap corpus)
node jsanalyze/scripts/benchmark-precision-recall.js
node jsanalyze/scripts/benchmark-precision-recall.js --corpus

# Rebuild the browser bundle after editing src/ or consumers/
node jsanalyze/scripts/build-bundle.js
```

See `docs/DESIGN-DECISIONS.md` for detailed architectural rationale.

// architecture-design.test.js — direct verification of structural design
// invariants across jsanalyze:
//   1. Persistent 32-way HAMT overlays + reduced-product Value facets + covariant typeNames
//   2. Exhaustive public ValueView (`query.value`) + real `projectValue` stripping
//   3. Transitive per-function `EffectSummary` + structured `snapshotEpochs`
//   4. Instance-scoped pluggable `SmtSolver` (`createZ3Solver`) & `createAnalyzer()`
//   5. Composable hierarchical `EditTree` + single canonical URL blocklist
//   6. Formal pure-JS `package.json` exports boundary & zero unenforced TS declarations

'use strict';

const fs = require('fs');
const path = require('path');
const api = require('../src/index.js');
const D = require('../src/domain.js');
const { buildModule } = require('../src/ir.js');
const T = require('../src/transfer.js');
const domConvert = require('../consumers/dom-convert.js');
const cspDerive = require('../consumers/csp-derive.js');
const fetchTrace = require('../consumers/fetch-trace.js');
const taintReport = require('../consumers/taint-report.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'design 1a: persistent 32-way HAMT overlays scale O(log_32 N) with full immutability',
    fn() {
      let base = D.overlayEmpty();
      for (let i = 0; i < 10000; i++) {
        base = D.overlaySet(base, 'k' + i, i);
      }
      let sum = 0;
      for (let i = 0; i < 10000; i++) {
        sum += D.overlayGet(base, 'k' + i);
      }
      assertEqual(sum, 49995000, 'all 10,000 HAMT entries must round-trip accurately');
      assertEqual(D.overlaySize(base), 10000, 'HAMT overlaySize must equal 10,000');
      const hamtDepth = (node) => {
        if (!node || typeof node !== 'object') return 0;
        if (Array.isArray(node.children)) {
          let maxD = 0;
          for (let ci = 0; ci < node.children.length; ci++) {
            const d = hamtDepth(node.children[ci]);
            if (d > maxD) maxD = d;
          }
          return 1 + maxD;
        }
        return 1;
      };
      const depth = hamtDepth(base._trie);
      assert(depth >= 2 && depth <= 7, '32-way HAMT depth for 10,000 keys must be O(log_32 N) <= 7, got ' + depth);

      // Branch immutability + deletion + equality + delta
      const branchA = D.overlaySet(base, 'k42', 'branchA');
      const branchB = D.overlayDelete(base, 'k42');
      assertEqual(D.overlayGet(base, 'k42'), 42, 'base overlay must stay immutable');
      assertEqual(D.overlayGet(branchA, 'k42'), 'branchA');
      assertEqual(D.overlayGet(branchB, 'k42'), undefined);
      assert(!D.overlayEqual(branchA, branchB));

      const branchA2 = D.overlaySet(D.overlaySet(base, 'k42', 999), 'k42', 'branchA');
      assert(D.overlayEqual(branchA, branchA2), 'structural HAMT equality must hold across distinct edit histories');

      const delta = D.overlaysDelta(branchA, base);
      assert(delta.keys.has('k42'), 'overlaysDelta must report changed key k42');
    },
  },
  {
    name: 'design 1b: reduced-product SEMANTIC_FACETS and covariant typeNames preserve subtype sinks across join/widen',
    async fn() {
      assert(D.SEMANTIC_FACETS && typeof D.SEMANTIC_FACETS === 'object',
        'domain must expose declarative SEMANTIC_FACETS registry');
      const facetNames = Object.keys(D.SEMANTIC_FACETS);
      assert(facetNames.length >= 20, 'SEMANTIC_FACETS must cover all reduced-product facets');
      assert(facetNames.includes('labels'), 'SEMANTIC_FACETS must include labels');
      assert(facetNames.includes('formula'), 'SEMANTIC_FACETS must include formula');
      assert(facetNames.includes('typeNames'), 'SEMANTIC_FACETS must include covariant typeNames');

      // Covariant typeNames survive join and widening and prevent unsound subsumption.
      const loc = { file: 'cov.js', line: 1, col: 0, pos: 0 };
      const anchor = D.opaque([], 'HTMLAnchorElement', loc);
      const script = D.opaque([], 'HTMLScriptElement', loc);
      const widened = D.widen(anchor, script);
      const tnSet = D.allTypeNames(widened);
      assert(tnSet.has('HTMLAnchorElement'), 'widened value must retain HTMLAnchorElement in allTypeNames');
      assert(tnSet.has('HTMLScriptElement'), 'widened value must retain HTMLScriptElement in allTypeNames');

      // liveStateSubsumes(bigger, smaller, liveRegs) must reject subsumption when smaller carries an extra subtype!
      const liveRegs = new Set(['%r1']);
      const sAnchor = D.setReg(D.createState(), '%r1', anchor);
      const sWidened = D.setReg(D.createState(), '%r1', widened);
      assert(!D.liveStateSubsumes(sAnchor, sWidened, liveRegs),
        'state with only HTMLAnchorElement must NOT subsume state with {HTMLAnchorElement, HTMLScriptElement}');
      assert(D.liveStateSubsumes(sWidened, sAnchor, liveRegs),
        'state with {HTMLAnchorElement, HTMLScriptElement} must subsume state with only HTMLAnchorElement');

      // End-to-end: loop widening elements of different tag types must still catch subtype sinks.
      const code = `
        let el = document.createElement('a');
        const n = window.outerWidth;
        for (let i = 0; i < n; i++) {
          if (i % 3 === 0) el = document.createElement('script');
          else if (i % 3 === 1) el = document.createElement('iframe');
          else el = document.createElement('div');
        }
        el.src = location.hash;
        el.href = location.hash;
      `;
      const trace = await api.analyze(code);
      const props = new Set(trace.taintFlows.map(f => f.sink.prop));
      assert(props.has('src'), 'widened element must still report .src sink flow');
      assert(props.has('href'), 'widened element must still report .href sink flow');
    },
  },
  {
    name: 'design 2: exhaustive query.value (ValueView) API and projectValue internal-field stripping',
    async fn() {
      const V = api.query.value;
      assertEqual(api.value, undefined, 'api.value alias must not exist');

      // Iterative flattening + concrete helpers
      const nestedDisj = {
        kind: 'disjunct',
        variants: [
          { kind: 'concrete', value: 'a', labels: new Set(['url']) },
          {
            kind: 'disjunct',
            variants: [
              { kind: 'oneOf', values: ['b', 'c'] },
              { kind: 'bottom' },
            ],
          },
        ],
      };
      assertEqual(V.variants(nestedDisj).length, 2, 'variants() must flatten nested disjuncts and skip bottom');
      const strs = V.concreteStrings(nestedDisj);
      assertEqual(strs.complete, true);
      assertEqual(strs.values.join(','), 'a,b,c');
      assertEqual(V.isTainted(nestedDisj), true);
      assertEqual(V.labels(nestedDisj).join(','), 'url');

      // hasType walks TypeDB extends chain
      const anchorVal = { kind: 'opaque', typeName: 'HTMLAnchorElement' };
      assertEqual(V.hasType(anchorVal, 'HTMLAnchorElement', api.defaultTypeDB), true);
      assertEqual(V.hasType(anchorVal, 'HTMLElement', api.defaultTypeDB), true);
      assertEqual(V.hasType(anchorVal, 'Element', api.defaultTypeDB), true);
      assertEqual(V.hasType(anchorVal, 'HTMLScriptElement', api.defaultTypeDB), false);

      // isAlwaysCallable and mayBeStringCode
      const fnVal = { kind: 'closure', functionId: 'F2' };
      const mixedTimer = { kind: 'disjunct', variants: [fnVal, { kind: 'opaque', typeName: null }] };
      assertEqual(V.isAlwaysCallable(fnVal), true);
      assertEqual(V.mayBeStringCode(fnVal), false);
      assertEqual(V.isAlwaysCallable(mixedTimer), false);
      assertEqual(V.mayBeStringCode(mixedTimer), true);
      assertEqual(V.mayBeStringCode(mixedTimer, { includeUnknown: false }), false);
      assertEqual(V.mayBeStringCode({ kind: 'concrete', value: 'alert(1)' }, { includeUnknown: false }), true);

      // Exhaustive match throws loudly when a Value kind is unhandled
      assertEqual(V.match({ kind: 'concrete', value: 7 }, { concrete: (x) => x.value * 2 }), 14);
      let threw = false;
      try {
        V.match({ kind: 'opaque' }, { concrete: () => 1 });
      } catch (e) {
        threw = /unhandled Value kind/.test(e.message);
      }
      assert(threw, 'ValueView.match must throw on unhandled Value kind without `_` fallback');

      // projectValue strips all INTERNAL_VALUE_KEYS (top-level & inside disjunct.variants)
      const dirty = {
        kind: 'disjunct',
        _refinementEpoch: 5,
        variants: [
          { kind: 'closure', functionId: 'F1', fnCell: 'O:fn:1', _promiseBox: { id: 1 } },
          { kind: 'opaque', typeName: 'String', _protoCell: 'P:1', _proxyRevokeTarget: 'O:2' },
        ],
      };
      const clean = V.projectValue(dirty);
      assertEqual(clean._refinementEpoch, undefined);
      assertEqual(clean.variants[0].fnCell, undefined);
      assertEqual(clean.variants[0]._promiseBox, undefined);
      assertEqual(clean.variants[1]._protoCell, undefined);
      assertEqual(clean.variants[1]._proxyRevokeTarget, undefined);
      assertEqual(dirty._refinementEpoch, 5, 'projectValue must not mutate input');

      // Real Trace must not leak any INTERNAL_VALUE_KEYS on projected values
      const trace = await api.analyze(`
        async function f(x) { return x; }
        const p = f(location.hash);
        fetch('/api/' + location.hash);
        document.body.innerHTML = '<b>' + location.hash + '</b>';
      `);
      const checkClean = (val, where) => {
        if (!val || typeof val !== 'object') return;
        for (const k of V.INTERNAL_VALUE_KEYS) {
          assert(!(k in val), 'leaked internal key ' + k + ' in ' + where);
        }
        if (Array.isArray(val.variants)) {
          for (const vr of val.variants) checkClean(vr, where + '.variant');
        }
      };
      for (const c of trace.calls) {
        for (const a of c.args || []) checkClean(a, 'trace.calls.args');
        checkClean(c.thisArg, 'trace.calls.thisArg');
      }
      for (const ih of trace.innerHtmlAssignments) checkClean(ih.value, 'trace.innerHtmlAssignments');
    },
  },
  {
    name: 'design 3: transitive EffectSummary and structured snapshotEpochs drive caching and callback purity',
    async fn() {
      const mod = buildModule(`
        let counter = 0;
        function pureLeaf(c) { return ({ '<': '&lt;' })[c]; }
        function pureCaller(c) { return pureLeaf(c); }
        function readsGlobal(c) { return someGlobal + c; }
        function callsReadsGlobal(c) { return readsGlobal(c); }
        function mutatesClosure(c) { counter++; return c; }
        function callsMutatesClosure(c) { return mutatesClosure(c); }
        function reassigned(c) { return c; }
        function callsReassigned(c) { return reassigned(c); }
        reassigned = function(c) { globalSide = 1; return c; };
      `, 'eff.js');
      const summaries = T.computeModuleEffectSummaries(mod);
      const byName = new Map();
      for (const fn of mod.functions) {
        if (fn.name) byName.set(fn.name, summaries.get(fn.id));
      }

      assertEqual(byName.get('pureLeaf').pure, true);
      assertEqual(byName.get('pureCaller').pure, true, 'static pure helper chain must stay pure');
      assertEqual(byName.get('pureCaller').readsGlobalHeap, false);
      assertEqual(byName.get('readsGlobal').readsGlobalHeap, true);
      assertEqual(byName.get('callsReadsGlobal').readsGlobalHeap, true, 'global read must propagate transitively');
      assertEqual(byName.get('callsReadsGlobal').pure, false);
      assertEqual(byName.get('mutatesClosure').writesClosureSlots, true);
      assertEqual(byName.get('callsMutatesClosure').writesClosureSlots, true, 'closure mutation must propagate transitively');
      assertEqual(byName.get('callsReassigned').invokesDynamic, true, 'reassigned binding must fall back to dynamic call');
      assertEqual(byName.get('callsReassigned').pure, false);

      // snapshotEpochs / epochsChanged tracks every non-heap side-channel epoch uniformly
      const mockCtx = {
        epochs: { mutSeq: 1, mutCount: 0, promise: 2, flowEmit: 0 },
        events: { promiseResolveBoxes: new Map([['p1', {}]]) },
        tamper: { epoch: 0, builtinProtoTouched: false, methodNames: new Set() },
        gens: { jobInvalidated: new Set() },
      };
      const ep0 = T.snapshotEpochs(mockCtx);
      assertEqual(T.epochsChanged(ep0, T.snapshotEpochs(mockCtx)), false);
      mockCtx.epochs.flowEmit = 1;
      assertEqual(T.epochsChanged(ep0, T.snapshotEpochs(mockCtx)), false, 'flowEmitCount ignored unless includeFlows:true');
      assertEqual(T.epochsChanged(ep0, T.snapshotEpochs(mockCtx), { includeFlows: true }), true);
      mockCtx.tamper.methodNames.add('replace');
      assertEqual(T.epochsChanged(ep0, T.snapshotEpochs(mockCtx)), true);

      // End-to-end: stateful .replace callback mutating a captured variable must NOT certify sanitization,
      // while a pure lookup-table .replace callback MUST certify sanitization.
      const statefulTrace = await api.analyze(`
        let n = 0;
        const safe = location.hash.replace(/[<>"'&]/g, c => {
          n++;
          return n === 1 ? '&lt;' : c;
        });
        document.body.innerHTML = safe;
      `);
      assert(statefulTrace.taintFlows.length >= 1,
        'stateful .replace callback mutating closure slot must not be certified as a pure escaper');

      const pureTrace = await api.analyze(`
        const map = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
        const safe = location.hash.replace(/[&<>"']/g, c => map[c]);
        document.body.innerHTML = safe;
      `);
      assertEqual(pureTrace.taintFlows.length, 0,
        'pure per-character .replace lookup callback must certify HTML escaping');
    },
  },
  {
    name: 'design 4: instance-scoped pluggable SmtSolver (createZ3Solver) and createAnalyzer()',
    async fn() {
      // Independent solver instances have isolated caches and lifecycle
      const s1 = api.createZ3Solver();
      const s2 = api.createZ3Solver();
      assert(api.z3.isSolverInterface(s1), 'createZ3Solver() must satisfy isSolverInterface');
      assert(s1 !== s2, 'createZ3Solver() must return distinct instances');
      s1.resetCache();
      s1.release();
      s2.release();

      // Custom mock SmtSolver routed through Layer 5, refuteTrace, trace.solveWitness, and all consumers
      const counts = { checkPathSat: 0, getModelWithStatus: 0, solveWitness: 0, refuteTrace: 0 };
      const mockSolver = {
        async checkPathSat(formula) {
          counts.checkPathSat++;
          return 'sat';
        },
        async getModelWithStatus(formula) {
          counts.getModelWithStatus++;
          return { status: 'sat', model: { __mock__: 'ok' } };
        },
        async solveWitness(formula) {
          counts.solveWitness++;
          return { status: 'sat', model: { __mock__: 'witness' } };
        },
        async refuteTrace(trace) {
          counts.refuteTrace++;
          return { refuted: 0, kept: (trace.taintFlows || []).length, skipped: 0, timedOut: 0, refutedFlows: [] };
        },
      };
      assert(api.z3.isSolverInterface(mockSolver), 'minimal custom mockSolver must satisfy isSolverInterface');

      const analyzer = api.createAnalyzer({ solver: mockSolver });
      const trace = await analyzer.analyze(`
        const h = location.hash;
        if (h.length > 0) {
          document.body.innerHTML = h;
        }
      `);
      assertEqual(trace.taintFlows.length, 1);
      assert(counts.refuteTrace >= 1, 'createAnalyzer({ solver }) must route refuteTrace through custom solver');

      const witness = await trace.solveWitness(trace.taintFlows[0].valueFormula);
      assertEqual(witness.status, 'sat');
      assertEqual(witness.model.__mock__, 'witness');
      assertEqual(counts.solveWitness, 1, 'trace.solveWitness() must route through custom solver');

      // Consumers accept and forward options.solver cleanly
      const beforeRefute = counts.refuteTrace;
      await cspDerive.derive('fetch("https://api.example/v1");', { solver: mockSolver });
      await fetchTrace.trace('fetch("https://api.example/v1");', { solver: mockSolver });
      await domConvert.convertProject({ 'app.js': 'document.body.innerHTML = "<b>hi</b>";' }, { solver: mockSolver });
      await taintReport.analyze('document.body.innerHTML = location.hash;', { solver: mockSolver });
      assert(counts.refuteTrace > beforeRefute, 'consumers must forward options.solver to analyze()');
      assert(counts.getModelWithStatus >= 1, 'taint-report must route PoC solving through options.solver');

      // Unified URL op axiom builder supports all 4 URL property modes
      const sampleOps = [{ sym: 'u1', argExpr: '|x|' }];
      for (const mode of ['protocol', 'origin', 'host', 'hostname']) {
        const ax = api.smt.buildUrlOpAxioms(sampleOps, mode);
        assert(ax && typeof ax === 'object', 'buildUrlOpAxioms must handle mode=' + mode);
      }
    },
  },
  {
    name: 'design 5: composable EditTree bottom-up nesting, blocksAll supersession, and single canonical URL blocklist',
    fn() {
      const { EditTree, isDangerousStaticUrl, RUNTIME_HELPERS } = domConvert;
      assert(EditTree && typeof EditTree.applyEditTree === 'function');

      // 3-level bottom-up nested composition:
      // source: "outer(mid(inner(x)))"
      //          01234567890123456789
      const src = 'outer(mid(inner(x)))';
      const edits = [
        {
          start: 0,
          end: 20,
          compose: (_kids, slice) => 'OUTER[' + slice(6, 19) + ']',
        },
        {
          start: 6,
          end: 19,
          compose: (_kids, slice) => 'MID<' + slice(10, 18) + '>',
        },
        {
          start: 10,
          end: 18,
          replacement: 'INNER(y)',
        },
      ];
      const composed = EditTree.applyEditTree(src, edits);
      assertEqual(composed.code, 'OUTER[MID<INNER(y)>]',
        '3-level nested EditTree compose edits must render strictly bottom-up');

      // blocksAll supersedes nested edits via onSupersededByBlock (not onPruned)
      const superseded = [];
      const pruned = [];
      const blocked = EditTree.applyEditTree('eval(location.href = x)', [
        { start: 0, end: 23, replacement: 'void 0', blocksAll: true, id: 'outer' },
        { start: 5, end: 22, replacement: '__safeNav(x)', id: 'inner' },
      ], {
        onSupersededByBlock: (inner) => superseded.push(inner.id),
        onPruned: (inner) => pruned.push(inner.id),
      });
      assertEqual(blocked.code, 'void 0');
      assertEqual(superseded.join(','), 'inner', 'blocksAll outer edit must supersede inner edit');
      assertEqual(pruned.length, 0, 'blocksAll must not trigger onPruned');

      // Crossing partial overlaps isolated into conflicts
      const conflicts = [];
      const partial = EditTree.applyEditTree('0123456789', [
        { start: 0, end: 6, replacement: 'A', id: 'first' },
        { start: 4, end: 9, replacement: 'B', id: 'crossing' },
      ], {
        onConflict: (c) => conflicts.push(c.id),
      });
      assertEqual(partial.code, 'A6789');
      assertEqual(conflicts.join(','), 'crossing', 'crossing overlap must be isolated into conflicts');

      // Centralized parenthesizeForSlot
      assertEqual(EditTree.parenthesizeForSlot({ type: 'SequenceExpression' }, 'a, b', 'seq'), '(a, b)');
      assertEqual(EditTree.parenthesizeForSlot({ type: 'BinaryExpression' }, 'a + b', 'seq'), 'a + b');
      assertEqual(EditTree.parenthesizeForSlot({ type: 'BinaryExpression' }, 'a + b', 'expr'), '(a + b)');
      assertEqual(EditTree.parenthesizeForSlot({ type: 'UnaryExpression' }, '!a', 'member'), '(!a)');
      assertEqual(EditTree.parenthesizeForSlot({ type: 'Identifier' }, 'x', 'member'), 'x');

      // Single canonical URL policy agrees between static check and injected runtime __safeUrl helper
      const safeUrlFn = new Function('return ' + RUNTIME_HELPERS.url.code.replace(/%NAME%/g, '__safeUrl'))();
      const testUrls = [
        ['javascript:alert(1)', true],
        ['  java\tscript:alert(1)', true],
        ['vbscript:msgbox(1)', true],
        ['blob:https://example.com/uuid', true],
        ['file:///etc/passwd', true],
        ['custom-scheme:payload', true],
        ['data:text/html,<script>alert(1)</script>', true],
        ['data:image/svg+xml,<svg onload=alert(1)>', true],
        ['data:image/png;base64,iVBORw0KGgo=', false],
        ['https://example.com/page', false],
        ['mailto:user@example.com', false],
        ['/relative/path?x=1', false],
      ];
      const origWarn = console.warn;
      console.warn = () => {};
      try {
        for (const [u, shouldBlock] of testUrls) {
          assertEqual(isDangerousStaticUrl(u), shouldBlock, 'static URL policy mismatch for ' + u);
          const rtResult = safeUrlFn(u);
          assertEqual(rtResult === undefined, shouldBlock, 'runtime __safeUrl mismatch for ' + u);
        }
      } finally {
        console.warn = origWarn;
      }
    },
  },
  {
    name: 'design 6: pure-JS package.json exports boundary, frozen public namespaces, and zero unenforced TypeScript files',
    fn() {
      const rootDir = path.join(__dirname, '..');
      const pkg = JSON.parse(fs.readFileSync(path.join(rootDir, 'package.json'), 'utf8'));
      assertEqual(pkg.types, undefined, 'zero-dependency pure-JS package must not declare unenforced "types"');
      assert(!fs.existsSync(path.join(rootDir, 'types.d.ts')), 'unenforced types.d.ts must be removed');
      assert(!fs.existsSync(path.join(rootDir, 'jsconfig.json')), 'unenforced jsconfig.json must be removed');
      assert(pkg.exports && pkg.exports['.'] === './index.js', 'package.json must export "." -> "./index.js"');

      // Every declared subpath resolves to an existing pure-JS module with frozen exports.
      const htmlTemplates = require('../consumers/html-templates.js');
      const pocOracle = require('../consumers/poc-oracle.js');
      const consumerModules = [
        ['dom-convert', domConvert],
        ['csp-derive', cspDerive],
        ['fetch-trace', fetchTrace],
        ['taint-report', taintReport],
        ['html-templates', htmlTemplates],
        ['poc-oracle', pocOracle],
      ];
      assertEqual(pkg.exports['./core'], './src/index.js');
      assertEqual(pkg.exports['./security'], './security.js');
      assert(Object.isFrozen(require('..').security), 'root.security namespace must be frozen');
      for (const [sub, modObj] of consumerModules) {
        assertEqual(pkg.exports['./security/' + sub], './consumers/' + sub + '.js');
        assert(!fs.existsSync(path.join(rootDir, 'consumers', sub + '.d.ts')),
          'unenforced consumers/' + sub + '.d.ts must be removed');
        assert(Object.isFrozen(modObj), 'consumers/' + sub + '.js exports must be frozen');
      }
      assert(Object.isFrozen(api), 'src/index.js exports must be frozen');
      assert(Object.isFrozen(api.ast), 'api.ast must be frozen');
      assert(Object.isFrozen(api.query), 'api.query must be frozen');
      assert(Object.isFrozen(api.query.value), 'api.query.value must be frozen');
      assert(Object.isFrozen(api.smt), 'api.smt must be frozen');
      assert(Object.isFrozen(api.z3), 'api.z3 must be frozen');
      assert(Object.isFrozen(api.html), 'api.html must be frozen');
      assert(Object.isFrozen(api.external), 'api.external must be frozen');
      assert(Object.isFrozen(api.REASONS), 'api.REASONS must be frozen');
      assert(Object.isFrozen(domConvert.EditTree), 'domConvert.EditTree must be frozen');
    },
  },
  {
    name: 'design 7: zero module-global TypeDB/IR state — concurrent frozen custom TypeDBs stay isolated and unmutated',
    async fn() {
      const TDB = require('../src/typedb.js');
      const baseDb = api.defaultTypeDB;
      // Clone and freeze two distinct custom TypeDBs where only dbA treats
      // `CustomWidget.danger` as an HTML sink, while dbB treats it as safe.
      const makeFrozenDb = (isSink) => {
        const types = Object.assign(Object.create(null), baseDb.types, {
          CustomWidget: Object.freeze({
            props: Object.freeze({
              danger: Object.freeze(isSink
                ? { sink: 'html', severity: 'high', exploit: 'xss' }
                : { type: 'String' }),
            }),
            methods: Object.freeze({}),
          }),
        });
        const roots = Object.assign(Object.create(null), baseDb.roots, {
          widget: 'CustomWidget',
        });
        return Object.freeze(Object.assign(Object.create(null), baseDb, {
          types: Object.freeze(types),
          roots: Object.freeze(roots),
        }));
      };
      const dbA = makeFrozenDb(true);
      const dbB = makeFrozenDb(false);
      assert(TDB.lookupProp(dbA, 'CustomWidget', 'danger').sink === 'html');
      assert(!TDB.lookupProp(dbB, 'CustomWidget', 'danger').sink);

      const analyzerA = api.createAnalyzer({ typeDB: dbA });
      const analyzerB = api.createAnalyzer({ typeDB: dbB });
      const code = `
        var x = location.hash;
        var y = x.replace(/</g, '&lt;');
        widget.danger = location.search ? x : y;
        document.body.innerHTML = y;
      `;
      try {
        const [trA, trB] = await Promise.all([
          analyzerA.analyze(code),
          analyzerB.analyze(code),
        ]);
        assertEqual(trA.partial, false, 'frozen custom dbA must analyze without TypeError mutation crash');
        assertEqual(trB.partial, false, 'frozen custom dbB must analyze without TypeError mutation crash');
        assert(!Object.prototype.hasOwnProperty.call(dbA, '_attrSinkIndex'),
          'engine must store _attrSinkIndex in a WeakMap, never mutating caller TypeDB');
        assert(!Object.prototype.hasOwnProperty.call(dbB, '_attrSinkIndex'),
          'engine must store _attrSinkIndex in a WeakMap, never mutating caller TypeDB');
        const widgetFlowsA = trA.taintFlows.filter(f => f.sink && f.sink.prop === 'danger');
        const widgetFlowsB = trB.taintFlows.filter(f => f.sink && f.sink.prop === 'danger');
        assert(widgetFlowsA.length >= 1, 'dbA must report CustomWidget.danger sink flow');
        assertEqual(widgetFlowsB.length, 0, 'dbB must report 0 CustomWidget.danger sink flows');
      } finally {
        analyzerA.release();
        analyzerB.release();
      }
    },
  },
  {
    name: 'design 8: ValueView.prop/props, FrameEnv isolation, and frozen TransferRegistry',
    async fn() {
      const V = api.query.value;
      const { FRAME_ENV_KEYS, pushFrameEnv, popFrameEnv, withFrameEnv } = require('../src/transfer/frame-env.js');

      // ValueView.prop & ValueView.props across single and disjunct objects
      const obj1 = {
        kind: 'object',
        objId: 'O:1',
        props: {
          method: { kind: 'concrete', value: 'POST' },
          url: { kind: 'concrete', value: 'https://a.example' },
          __internal__: { kind: 'concrete', value: 'hidden' },
        },
      };
      const obj2 = {
        kind: 'object',
        objId: 'O:2',
        props: {
          method: { kind: 'concrete', value: 'PUT' },
          body: { kind: 'concrete', value: 'hi' },
        },
      };
      const disjObj = { kind: 'disjunct', variants: [obj1, obj2] };

      assertEqual(V.asConcrete(V.prop(obj1, 'method')), 'POST');
      assertEqual(V.prop(obj1, 'missing'), null);
      assertEqual(V.concreteStrings(V.prop(disjObj, 'method')).values.join(','), 'POST,PUT');
      assertEqual(V.asConcrete(V.prop(disjObj, 'body')), 'hi');

      const pubProps = V.props(disjObj);
      assertEqual(V.asConcrete(pubProps.__internal__), 'hidden',
        'V.props() must preserve all real page properties including __-prefixed keys');
      assertEqual(V.concreteStrings(pubProps.method).values.join(','), 'POST,PUT');
      assertEqual(V.asConcrete(pubProps.body), 'hi');
      assertEqual(V.props({ kind: 'concrete', value: 'not-an-obj' }), null);

      // FrameEnv push/pop & activeArgsCount cleanup across normal and throwing frames
      const ctx = {
        frame: Object.seal({
          path: 'P0',
          blockId: 'B0',
          fromBlock: null,
          activeForInKey: null,
          thisValue: 'T0',
          newTarget: 'NT0',
          liveSlots: { a: 1 },
          slotReadLog: null,
          branchTestSyms: null,
          calleeCalledFns: null,
          calleeCalledMemberKeys: null,
          calleeCalledUnknownMemberFns: null,
          ancRootHeapUsedFns: null,
          ancRecFpUsedFns: null,
          ancNonCutoffStructFps: null,
          ancExtraAncNeededFns: null,
          envCells: { F0: 'E0' },
          effectiveArgs: ['a0'],
          argsIds: ['args:outer'],
          generatorYields: null,
          handlerContext: 'H0',
          callbackTrigger: null,
          restEntry: null,
          sameValRegPairs: null,
          deadGcObjIds: null,
          unaliasedObjIds: null,
          stackAllocObjIds: null,
          recvAllocObjIds: null,
          usedRecvAllowDeepFalse: false,
          siteAllocDepthFns: null,
          siteCtxFlags: 0,
          usedEnvCellFns: null,
          taintReachChecks: null,
          shrunkArrLength: false,
          lenReadShrinkEpoch: null,
          recencyPreHeap: null,
          recencyAllocs: null,
          recencyCleanHeaps: null,
          rolledOverRecencyIds: null,
          discardReturn: false,
          saveOnlyRegOrigin: null,
          blockStrongOverwritten: null,
          observedPromiseBox: false,
          observedSingletonId: false,
          emittedFlows: null,
          emittedFlowCalls: 0,
        }),
        walk: Object.seal({ activeArgsCount: new Map([['args:outer', 1]]) }),
      };
      const snap = pushFrameEnv(ctx, {
        thisValue: 'T1',
        argsIds: null,
        handlerContext: 'H1',
      });
      assertEqual(ctx.frame.thisValue, 'T1');
      assertEqual(ctx.frame.handlerContext, 'H1');
      ctx.frame.argsIds = ['args:inner'];
      ctx.walk.activeArgsCount.set('args:inner', 1);
      ctx.frame.blockId = 'B99';
      popFrameEnv(ctx, snap);
      assertEqual(ctx.frame.thisValue, 'T0');
      assertEqual(ctx.frame.handlerContext, 'H0');
      assertEqual(ctx.frame.blockId, 'B0');
      assertEqual(ctx.walk.activeArgsCount.has('args:inner'), false, 'popFrameEnv must release popped frame args count');
      assertEqual(ctx.walk.activeArgsCount.get('args:outer'), 1, 'popFrameEnv must preserve outer frame args count');
      assertEqual(FRAME_ENV_KEYS.length, Object.keys(ctx.frame).length);

      let typoRejected = false;
      try {
        pushFrameEnv(ctx, { unknownFrameSlot: 123 });
      } catch (e) {
        typoRejected = e instanceof TypeError;
      }
      assert(typoRejected, 'sealed ctx.frame must reject unknown keys in pushFrameEnv');

      let threw = false;
      try {
        await withFrameEnv(ctx, { thisValue: 'T2' }, async () => {
          assertEqual(ctx.frame.thisValue, 'T2');
          throw new Error('boom');
        });
      } catch (e) {
        threw = e.message === 'boom';
      }
      assert(threw, 'withFrameEnv must rethrow error');
      assertEqual(ctx.frame.thisValue, 'T0', 'withFrameEnv must restore frame even on throw');

      // Frozen TransferRegistry completeness check
      assert(T.transferRegistry && Object.isFrozen(T.transferRegistry),
        'transferRegistry must be frozen after module initialization');
      const regKeys = Object.keys(T.transferRegistry);
      assert(regKeys.length >= 180, 'expected complete TransferRegistry, got ' + regKeys.length);
      for (const k of regKeys) {
        assert(T.transferRegistry[k] !== undefined, 'TransferRegistry entry `' + k + '` must not be undefined');
      }
    },
  },
  {
    name: 'design 9: EditTree deep bottom-up composition on security wrapper rewrites in dom-convert',
    async fn() {
      // A timer with uncertain first arg (`maybeFn || (() => { el.innerHTML = ... })`)
      // triggers Stage A timer-function-guard AND Stage C innerHTML->DOM conversion
      // inside the callback. EditTree.compose must preserve BOTH rewrites cleanly.
      const code = `
        var maybeFn = window.cb;
        setTimeout(maybeFn || function () { document.body.innerHTML = '<b>ok</b>'; }, 10);
      `;
      const out = await domConvert.convertProject({ 'app.js': code });
      const converted = out['app.js'];
      assert(typeof converted === 'string', 'expected converted app.js');
      assert(converted.includes('typeof ') && converted.includes('==="function"'),
        'outer timer-function-guard rewrite must be present');
      assert(converted.includes('createElement("b")') && !converted.includes('.innerHTML'),
        'inner HTML->DOM conversion must compose cleanly inside outer timer guard via EditTree.compose');
    },
  },
  {
    name: 'design 10: deep-frozen defaultTypeDB and immutable extendTypeDB / createTypeDB builders',
    async fn() {
      const base = api.defaultTypeDB;
      assert(Object.isFrozen(base), 'defaultTypeDB must be frozen at root');
      assert(Object.isFrozen(base.types), 'defaultTypeDB.types must be frozen');
      assert(Object.isFrozen(base.types.Element.props), 'defaultTypeDB nested props must be frozen');
      assert(Object.isFrozen(base.tagMap), 'defaultTypeDB.tagMap must be frozen');

      // Extending defaultTypeDB with a custom global source, tag, and sink must not mutate base.
      const custom = api.extendTypeDB({
        roots: { customSinkApi: 'CustomSinkApi' },
        tagMap: { 'x-danger': 'CustomDangerElement' },
        types: {
          CustomSinkApi: {
            methods: {
              run: { args: [{ sink: 'custom-code', severity: 'high' }] },
            },
          },
          CustomDangerElement: {
            extends: 'HTMLElement',
            props: {
              rawCode: { sink: 'custom-code', severity: 'high' },
            },
          },
        },
      });
      assert(Object.isFrozen(custom) && Object.isFrozen(custom.types.CustomSinkApi),
        'extendTypeDB must return a deep-frozen TypeDB');
      assertEqual(base.roots.customSinkApi, undefined, 'extendTypeDB must not mutate defaultTypeDB');
      assertEqual(custom.types.Document.methods.createElement.returnType.map['x-danger'], 'CustomDangerElement',
        'extendTypeDB must re-sync Document.createElement tagMap entries');

      const code = `
        customSinkApi.run(location.hash);
        const x = document.createElement('x-danger');
        x.rawCode = location.search;
      `;
      const [tCustom, tBase] = await Promise.all([
        api.analyze(code, { typeDB: custom }),
        api.analyze(code),
      ]);
      assertEqual(tCustom.warnings.length, 0);
      assertEqual(tBase.warnings.length, 0);
      assert(tCustom.taintFlows.some(f => f.sink.kind === 'custom-code' && f.sink.prop === 'run.arg0'),
        'custom TypeDB must detect custom method sink');
      assert(tCustom.taintFlows.some(f => f.sink.kind === 'custom-code' && f.sink.prop === 'rawCode' && f.sink.elementTag === 'x-danger'),
        'custom TypeDB must detect custom tag element property sink with elementTag');
      assert(!tBase.taintFlows.some(f => f.sink.kind === 'custom-code'),
        'defaultTypeDB must stay completely isolated from custom TypeDB');

      const mini = api.createTypeDB({
        roots: { src: 'MiniSrc', dst: 'MiniDst' },
        types: {
          MiniSrc: { props: { data: { source: 'mini', readType: 'String' } } },
          MiniDst: { props: { out: { sink: 'mini-sink', severity: 'high' } } },
        },
      });
      assert(Object.isFrozen(mini), 'createTypeDB must return a frozen TypeDB');
      const tMini = await api.analyze('dst.out = src.data;', { typeDB: mini });
      assertEqual(tMini.taintFlows.length, 1, 'createTypeDB standalone DB must track source -> sink');
    },
  },
  {
    name: 'design 11: complete Trace ValueView.projectValue, query.value parity, O(1) reachability, and runtime Trace contract',
    async fn() {
      const V = api.query.value;
      const trace = await api.analyze(`
        async function load(flag) {
          const p = Promise.resolve(flag ? 'a' : 'b');
          const el = document.createElement('div');
          el.innerHTML = '<b>ok</b>';
          fetch('https://api.example/' + (flag ? 'x' : 'y'), { method: 'POST', body: p });
          unknownExternal(location.hash);
          document.body.innerHTML = location.hash;
        }
        load(location.search.length > 0);
      `);

      // Verify ZERO internal engine keys leak anywhere inside Trace Values.
      const internalKeys = V.INTERNAL_VALUE_KEYS;
      const roots = [];
      for (const k of Object.keys(trace.bindings)) roots.push(trace.bindings[k]);
      for (const k of Object.keys(trace.mayBe)) roots.push(trace.mayBe[k]);
      for (const ih of trace.innerHtmlAssignments) roots.push(ih.value);
      for (const c of trace.calls) {
        for (const a of c.args || []) roots.push(a);
        if (c.thisArg) roots.push(c.thisArg);
        if (c.callee && c.callee.value) roots.push(c.callee.value);
      }
      for (const d of trace.domMutations) {
        if (d.value) roots.push(d.value);
        if (d.target) roots.push(d.target);
        for (const a of d.args || []) roots.push(a);
      }
      const seen = new WeakSet();
      const stack = roots.slice();
      while (stack.length > 0) {
        const cur = stack.pop();
        if (!cur || typeof cur !== 'object' || seen.has(cur)) continue;
        seen.add(cur);
        for (const ik of internalKeys) {
          assert(!Object.prototype.hasOwnProperty.call(cur, ik),
            'internal engine key `' + ik + '` must not leak onto public Trace');
        }
        if (Array.isArray(cur.variants)) for (const x of cur.variants) stack.push(x);
        if (cur.props && typeof cur.props === 'object') {
          for (const k of Object.keys(cur.props)) stack.push(cur.props[k]);
        }
        if (Array.isArray(cur.entries)) for (const e of cur.entries) if (e) stack.push(e.value);
        if (cur.resolutionValue) stack.push(cur.resolutionValue);
        if (cur.rejectionValue) stack.push(cur.rejectionValue);
      }

      // query.asConcrete / query.enumerate / query.typeName parity with ValueView
      const oneElem = D.oneOf(['only']);
      const disjConcrete = D.disjunct([D.concrete('a'), D.concrete('b')]);
      const typedMulti = D.withTypeNames(D.opaque([], null), new Set(['HTMLScriptElement']));
      assertEqual(api.query.asConcrete(oneElem), 'only', 'query.asConcrete must handle single-element oneOf');
      assertEqual(api.query.enumerate(disjConcrete).join(','), 'a,b', 'query.enumerate must handle disjunct of concretes');
      assertEqual(api.query.typeName(typedMulti), 'HTMLScriptElement', 'query.typeName must consult covariant typeNames');

      // Runtime contract checks: Trace shape, query.pathTo, TaintEscape, warnings
      assertEqual(typeof trace.schemaVersion, 'string', 'Trace.schemaVersion must be string');
      assert(Array.isArray(trace.refutedFlows), 'Trace.refutedFlows must always be initialized as an array');
      assert(trace.reachability instanceof Map, 'Trace.reachability must be a Map');
      assert(trace.callGraph && Array.isArray(trace.callGraph.nodes) && Array.isArray(trace.callGraph.edges));
      assert(Array.isArray(trace.rejectedAssumptions));
      assert(Array.isArray(trace.walkedHtmlSites));
      assert(trace.taintFlows.length >= 1, 'expected innerHTML taint flow');
      const pInfo = api.query.pathTo(trace, trace.taintFlows[0]);
      assert(pInfo && typeof pInfo === 'object' && Array.isArray(pInfo.steps) && Array.isArray(pInfo.sources),
        'query.pathTo must return structured PathToResult');
      assert(trace.taintEscapes.length >= 1, 'expected unknownExternal taint escape');
      const esc = trace.taintEscapes[0];
      assert(Array.isArray(esc.source) && esc.site && typeof esc.site.file === 'string' && Array.isArray(esc.assumptionIds),
        'TaintEscape must match { source, site, assumptionIds, expression }');

      // Warning object shape on parse failure
      const badTrace = await api.analyze('function ( { broken');
      assert(badTrace.warnings.length >= 1 && typeof badTrace.warnings[0] === 'object' &&
        typeof badTrace.warnings[0].message === 'string' && typeof badTrace.warnings[0].severity === 'string',
        'Trace.warnings entries must be structured TraceWarning objects');

      // O(1) indexed query.reachability lattice precedence
      const synthMap = new Map([
        [{ file: 'a.js', pos: 10, line: 1, col: 10 }, 'unreachable'],
        [{ file: 'a.js', pos: 10, line: 1, col: 10 }, 'reachable'],
        [{ file: 'a.js', pos: 20, line: 2, col: 0 }, 'unreachable'],
      ]);
      const synthTrace = { reachability: synthMap };
      assertEqual(api.query.reachability(synthTrace, { file: 'a.js', pos: 10 }), 'reachable');
      assertEqual(api.query.reachability(synthTrace, { file: 'a.js', line: 2, col: 0 }), 'unreachable');
      assertEqual(api.query.reachability(synthTrace, 10, 'a.js'), 'reachable');
    },
  },
  {
    name: 'design 12: scoped transferModuleGraph & irModuleGraph, custom solver isolation in taint-report, and canonical api.ast',
    async fn() {
      const taintReport = require('../consumers/taint-report.js');
      const htmlTemplates = require('../consumers/html-templates.js');
      const IR = require('../src/ir.js');

      // Scoped transferModuleGraph must be frozen, include cells, omit core, and list all 11 submodules.
      assert(T.transferModuleGraph && Object.isFrozen(T.transferModuleGraph),
        'transferModuleGraph must be frozen');
      assertEqual(T.transferModuleGraph.core, undefined, 'legacy core module must be removed from transferModuleGraph');
      for (const mod of ['selectors', 'sinks', 'cells', 'eval-ops', 'typedb-calls', 'props', 'interproc', 'alloc', 'cast', 'builtins', 'construct']) {
        assert(Array.isArray(T.transferModuleGraph[mod]),
          'transferModuleGraph must include `' + mod + '`');
      }
      assertEqual(T.transferModuleGraph.selectors.join(','), 'primitives',
        'selectors must only depend on primitives');
      assertEqual(T.transferModuleGraph.cells.join(','), 'primitives,sinks',
        'cells must only depend on primitives and sinks');
      assert(IR.irModuleGraph && Object.isFrozen(IR.irModuleGraph),
        'irModuleGraph must be frozen');

      // Minimal custom SmtSolver drives taint-report without touching global Z3 or resolveVirtualDecoderRoots.
      const Z3Internal = require('../src/z3.js');
      assertEqual(Z3Internal.resolveVirtualDecoderRoots, undefined,
        'resolveVirtualDecoderRoots must be folded into solveWitness, not exported separately');
      assertEqual(api.z3.resolveVirtualDecoderRoots, undefined,
        'api.z3 must not expose resolveVirtualDecoderRoots');
      let modelCalls = 0;
      let witnessCalls = 0;
      const minimalSolver = {
        async checkPathSat() { return 'sat'; },
        async getModelWithStatus() {
          modelCalls++;
          return { status: 'sat', model: { sym_0: '<img src=x onerror=alert(1)>' } };
        },
        async solveWitness() {
          witnessCalls++;
          return { status: 'sat', model: { sym_0: '<img src=x onerror=alert(1)>' } };
        },
        async refuteTrace() { return { refuted: 0, kept: 0, skipped: 0, timedOut: 0, refutedFlows: [] }; },
      };
      const rep = await taintReport.analyze(
        'const s = location.hash; if (s.length > 3) { document.body.innerHTML = s; }',
        { solver: minimalSolver }
      );
      assert((modelCalls >= 1 || witnessCalls >= 1) && rep.flows.length >= 1,
        'custom minimal solver must drive taint-report PoC synthesis');

      // Canonical AST utilities live exclusively on api.ast (not duplicated on html-templates).
      assertEqual(htmlTemplates.traverse, undefined, 'html-templates must not duplicate api.ast.traverse');
      assertEqual(htmlTemplates.analyzeScopes, undefined, 'html-templates must not duplicate api.ast.analyzeScopes');
      const parsed = api.parse('const x = 1; function f(a) { return x + a; }', 'demo.js');
      const scopes = api.ast.analyzeScopes(parsed);
      assert(scopes && scopes.allNames.has('x') && scopes.allNames.has('f') && scopes.allNames.has('a'),
        'api.ast.analyzeScopes must resolve declarations across scopes');
    },
  },
  {
    name: 'design 13: strict AnalyzeOptions validation, sourceType/z3/inputType, and cooperative AbortSignal cancellation',
    async fn() {
      // Strict TypeError validation on malformed solver, signal, sourceType, inputType.
      const badCases = [
        { solver: { checkPathSat() {} } },
        { signal: { aborted: 'yes' } },
        { sourceType: 'commonjs' },
        { inputType: 'xml' },
      ];
      for (const opts of badCases) {
        let caught = null;
        try {
          await api.analyze('var x = 1;', opts);
        } catch (err) {
          caught = err;
        }
        assert(caught instanceof TypeError,
          'malformed options ' + JSON.stringify(opts) + ' must throw TypeError, got ' + caught);
      }

      // options.sourceType: 'module' enables top-level await on bare string input.
      const modTrace = await api.analyze(
        'const data = await Promise.resolve(location.hash); document.body.innerHTML = data;',
        { sourceType: 'module', z3: false }
      );
      assertEqual(modTrace.warnings.length, 0, 'sourceType: module must parse top-level await with zero warnings');
      assertEqual(modTrace.rejectedAssumptions.length, 0, 'z3: false must skip Z3 without rejecting smt-skipped');
      assert(modTrace.taintFlows.length >= 1, 'top-level await taint flow must propagate in module mode');

      // options.z3: false skips custom solver calls completely.
      let z3Calls = 0;
      const countingSolver = {
        async checkPathSat() { z3Calls++; return 'sat'; },
        async getModelWithStatus() { z3Calls++; return { status: 'sat', model: {} }; },
        async solveWitness() { z3Calls++; return { status: 'sat', model: {} }; },
        async refuteTrace() { z3Calls++; return { refuted: 0, kept: 0, skipped: 0, timedOut: 0, refutedFlows: [] }; },
      };
      const noZ3Trace = await api.analyze(
        'const s = location.hash; if (s.length > 2) { document.body.innerHTML = s; }',
        { solver: countingSolver, z3: false }
      );
      assertEqual(z3Calls, 0, 'z3: false must never invoke solver methods');
      assertEqual(noZ3Trace.rejectedAssumptions.length, 0);

      // options.inputType: 'html' parses HTML even without leading markup tag.
      const htmlTrace = await api.analyze(
        'Hello <script>document.body.innerHTML = location.hash;</script>',
        { inputType: 'html', z3: false }
      );
      assert(htmlTrace.taintFlows.length >= 1, 'inputType: html must analyze inline script in text-prefixed HTML');

      // Cooperative AbortSignal: pre-aborted rejects immediately with AbortError.
      const preAc = new AbortController();
      preAc.abort('pre-cancelled');
      let preErr = null;
      try {
        await api.analyze('var x = 1;', { signal: preAc.signal });
      } catch (err) {
        preErr = err;
      }
      assert(preErr && preErr.name === 'AbortError' && preErr.code === 'ABORT_ERR',
        'pre-aborted signal must reject with AbortError');

      // Mid-analysis AbortSignal inside watchers.onCall must propagate through catch boundaries.
      const midAc = new AbortController();
      let midErr = null;
      try {
        await api.analyze(
          'function step(n) { document.body.title = n; } step("a"); step("b"); step("c");',
          {
            signal: midAc.signal,
            z3: false,
            watchers: {
              onCall() { midAc.abort('stop-now'); },
            },
          }
        );
      } catch (err) {
        midErr = err;
      }
      assert(midErr && midErr.name === 'AbortError' && midErr.code === 'ABORT_ERR',
        'mid-walk AbortSignal must propagate AbortError out of all catch boundaries');
    },
  },
  {
    name: 'design 14: clean public namespaces, pure smt-guards, and strictly iterative scopes.js & receiverNullishThrowKind',
    fn() {
      const PRIM = require('../src/transfer/primitives.js');
      const scopesMod = require('../consumers/html-templates/scopes.js');

      // Pure SMT guards work directly via api.smt without touching Z3 WASM.
      const smtGuards = [];
      api.smt.addSplitDelimiterGuards(
        smtGuards,
        '(str.++ |x| "a")',
        new Map([['x', 'String']]),
        { x: { source: 'url', prop: 'hash' } }
      );
      assert(Array.isArray(smtGuards), 'api.smt.addSplitDelimiterGuards must run purely without Z3');
      assertEqual(api.smt._internals, undefined);
      assertEqual(api.z3._internals, undefined);
      assertEqual(api.z3._initZ3, undefined);

      // Iterative receiverNullishThrowKind on a 500-deep nested Disjunct chain (no recursion).
      let deepDisj = D.concrete(null);
      for (let i = 0; i < 500; i++) {
        deepDisj = { kind: D.V.DISJUNCT, variants: [deepDisj, D.concrete(undefined)] };
      }
      assertEqual(PRIM.receiverNullishThrowKind(deepDisj), 'definite',
        'iterative receiverNullishThrowKind must classify deep nullish Disjunct chain as definite');
      const mixedDisj = { kind: D.V.DISJUNCT, variants: [deepDisj, D.concrete('ok')] };
      assertEqual(PRIM.receiverNullishThrowKind(mixedDisj), 'may',
        'iterative receiverNullishThrowKind must classify mixed Disjunct chain as may');

      // Iterative staticValue on a 300-deep left-nested '+' expression (no call-stack recursion, no depth>12 cliff).
      const parts = [];
      for (let i = 0; i < 300; i++) parts.push('"a"');
      const deepSrc = 'const deep = ' + parts.join(' + ') + ';';
      const deepAst = api.parse(deepSrc, 'deep.js');
      const deepScopes = api.ast.analyzeScopes(deepAst);
      const initExpr = deepAst.body[0].declarations[0].init;
      const sv = scopesMod.staticValue(initExpr, { scopes: deepScopes, budget: 20000 });
      assert(sv && sv.values && sv.values.length === 1 && sv.values[0] === 'a'.repeat(300),
        'iterative staticValue must fold a 300-deep + chain without overflowing the stack');

      // Cyclic single-assignment bindings must terminate cleanly with null (no infinite loop).
      const cycAst = api.parse('var a = b; var b = a; a;', 'cyc.js');
      const cycScopes = api.ast.analyzeScopes(cycAst);
      const cycSv = scopesMod.staticValue(cycAst.body[2].expression, { scopes: cycScopes, budget: 500 });
      assertEqual(cycSv, null, 'iterative staticValue must guard cyclic bindings cleanly');

      // Counter-style numeric binding co-induction works without mutating scope binding objects.
      const cntAst = api.parse('let i = 0; i = i + 1; i;', 'cnt.js');
      const cntScopes = api.ast.analyzeScopes(cntAst);
      const cntSv = scopesMod.staticValue(cntAst.body[2].expression, { scopes: cntScopes, budget: 500 });
      assert(cntSv && cntSv.plain === true && cntSv.type === 'number',
        'iterative staticValue must preserve co-inductive numeric counter inference');
      const iBinding = cntScopes.resolve(cntAst.body[2].expression);
      assertEqual(iBinding._numericBusy, undefined,
        'iterative staticValue must not mutate scope binding objects with _numericBusy');
    },
  },
  {
    name: 'design 15: first-class State.throws/mutationEpoch, lossless Trace JSON, eager createAnalyzer validation, and iterative stress',
    async fn() {
      const htmlPlan = require('../consumers/dom-convert/html-plan.js');
      const pocOracle = require('../consumers/poc-oracle.js');

      // 1. First-class State.throws & State.mutationEpoch lattice ops (zero state.regs bookkeeping keys).
      const s0 = D.createState();
      assertEqual(D.overlaySize(s0.regs), 0, 'fresh State must have empty regs');
      assertEqual(D.mayThrow(s0), false);
      assertEqual(D.isDefiniteThrow(s0), false);
      assertEqual(D.pendingThrown(s0), null);
      assertEqual(s0.mutationEpoch, null);

      const s1 = D.setMayThrow(D.addPendingThrown(s0, D.concrete('err1')), true);
      const s2 = D.setDefiniteThrow(D.withMutationEpoch(s0, 'e1'), true);
      assertEqual(D.overlaySize(s1.regs), 0, 'throw state updates must never pollute state.regs');
      assertEqual(D.overlaySize(s2.regs), 0, 'mutationEpoch updates must never pollute state.regs');
      assertEqual(D.mayThrow(s1), true);
      assertEqual(D.isDefiniteThrow(s2), true);
      assertEqual(D.stateLeq(s0, s1), true, 's0 <= s1 when s1 adds throws');
      assertEqual(D.stateLeq(s1, s0), false, 's1 !<= s0 when s1 has throws');
      const sj = D.joinStates(s1, s2);
      assertEqual(D.stateLeq(s1, sj), true, 's1 <= join(s1, s2)');
      assertEqual(D.stateLeq(s2, sj), true, 's2 <= join(s1, s2)');
      assertEqual(D.isDefiniteThrow(sj), false, 'definiteThrow is a must-throw property (true && false === false)');
      assertEqual(D.isDefiniteThrow(D.joinStates(s2, D.setDefiniteThrow(s0, true))), true, 'definiteThrow join stays true when both paths definitely throw');
      assertEqual(D.mayThrow(sj), true, 'mayThrow join is disjunction');
      assertEqual(sj.mutationEpoch, 'e1', 'mutationEpoch join preserves epoch');
      const sc = D.clearThrows(sj);
      assertEqual(D.mayThrow(sc), false);
      assertEqual(D.pendingThrown(sc), null);
      assertEqual(sc.mutationEpoch, 'e1', 'clearThrows must preserve mutationEpoch');

      // 2. Lossless JSON.stringify(trace) / query.serializeTrace(trace) round-trip + clean bindings.
      const trace = await api.analyze(
        'const h = location.hash; if (h.length > 1) { document.body.innerHTML = h; }',
        { z3: false }
      );
      for (const k of Object.keys(trace.bindings)) {
        assert(!/^__.*__$/.test(k), 'trace.bindings must not contain bookkeeping key `' + k + '`');
      }
      const jsonText = JSON.stringify(trace);
      const parsed = JSON.parse(jsonText);
      assert(Array.isArray(parsed.reachability) && parsed.reachability.length > 0,
        'serialized trace.reachability must be a non-empty array of { location, status }');
      const sampleEntry = parsed.reachability.find(e => e.status === 'reachable');
      assert(sampleEntry, 'serialized reachability must include a reachable location');
      assertEqual(api.query.reachability(parsed, sampleEntry.location), 'reachable',
        'query.reachability must work directly on JSON-parsed Trace');
      assertEqual(parsed.solveWitness, undefined, 'serialized Trace must omit solveWitness function');
      assert(parsed.taintFlows.length >= 1, 'serialized Trace must preserve taintFlows');
      assertEqual(parsed.taintFlows[0].pathConditions, undefined, 'legacy TaintFlow.pathConditions must be removed');
      assert(parsed.innerHtmlAssignments.length >= 1, 'serialized Trace must preserve innerHtmlAssignments');
      const flowVal = parsed.innerHtmlAssignments[0].value;
      assert(Array.isArray(flowVal.labels) && flowVal.labels.includes('url'),
        'serialized Value.labels must preserve taint labels as sorted arrays');
      assert(api.query.value.labels(flowVal).includes('url'),
        'query.value.labels must work on JSON-parsed Value');

      // 3. Eager option validation in createAnalyzer(defaults).
      for (const bad of [{ solver: {} }, { sourceType: 'bad' }, { inputType: 'xml' }, { signal: {} }]) {
        let caught = null;
        try {
          api.createAnalyzer(bad);
        } catch (err) {
          caught = err;
        }
        assert(caught instanceof TypeError,
          'createAnalyzer(' + JSON.stringify(bad) + ') must throw TypeError eagerly, got ' + caught);
      }

      // 4. Deep iterative stress tests (zero JS call-stack overflow).
      // 4a. 500-nested arrow functions in api.ast.usesFunctionContext
      const arrowSrc = 'const f = ' + '() => '.repeat(500) + 'this;';
      const arrowAst = api.parse(arrowSrc, 'arrows.js');
      const fnCtx = api.ast.usesFunctionContext(arrowAst.body[0].declarations[0].init);
      assertEqual(fnCtx.this, true, 'iterative usesFunctionContext must see `this` through 500 nested arrows');
      assertEqual(fnCtx.await, false);

      // 4b. 300-deep nested object structuredClone (deepCloneValue) & snapshotCallArg
      const cloneLines = ['let o = { v: location.hash };'];
      for (let i = 0; i < 300; i++) cloneLines.push('o = { n: o };');
      cloneLines.push('const c = structuredClone(o); fetch("https://api.example/x", { body: c });');
      const cloneTrace = await api.analyze(cloneLines.join('\n'), { z3: false });
      assertEqual(cloneTrace.partial, false, '300-deep structuredClone + snapshotCallArg must complete cleanly');
      assert(cloneTrace.calls.length >= 1);

      // 4c. 250-deep nested ternary & concat in dom-convert html-plan.js
      const condExpr = 'c ? "<b>" : '.repeat(250) + '"<i>"';
      const condSrc = 'el.innerHTML = ' + condExpr + ';';
      const fc = htmlPlan.createFileContext(condSrc, 'cond.js', null, {}, { blacklist: new Set() });
      const rhs = fc.ast.body[0].expression.right;
      assertEqual(htmlPlan.isStringExpr(fc, rhs), true,
        'iterative isStringExpr must resolve 250-deep ConditionalExpression without stack overflow');
      const flat = htmlPlan.flattenHtmlExpr(fc, rhs, { mode: 'value' });
      assert(Array.isArray(flat) && flat.length === 1 && flat[0].k === 'cond',
        'iterative flattenHtmlExpr must flatten 250-deep ConditionalExpression without stack overflow');

      // 4d. 300-deep nested SMT concat / replace + unary `!` in poc-oracle.js
      let deepSmt = '|sym_0|';
      for (let i = 0; i < 300; i++) deepSmt = '(str.++ "a" ' + deepSmt + ')';
      const segs = pocOracle.viableOpaqueSegments(deepSmt, '<img src=x onerror=alert(1)>', null);
      assertEqual(segs.length, 1, 'iterative viableOpaqueSegments must handle 300-deep str.++ without stack overflow');
      const ctxs = pocOracle.classifyHtmlContexts(deepSmt);
      assert(Array.isArray(ctxs) && ctxs.length >= 1,
        'iterative classifyHtmlContexts must handle 300-deep str.++ without stack overflow');
      const deepNotJs = 'if (' + '!'.repeat(300) + 'true) { alert(1); }';
      assertEqual(pocOracle.jsCodePocExecutes(deepNotJs), true,
        'iterative constTruthiness must handle 300-deep `!` chain without stack overflow');
    },
  },
  {
    name: 'design 16: disjoint HeapCell compartments — page JS names never collide with analyzer internals',
    async fn() {
      const V = api.query.value;

      // 1. Plain objects with legacy internal key names behave as normal JS properties
      //    and never strip taint or disappear from Object.keys / ValueView.props().
      const plainTrace = await api.analyze(`
        const obj = {
          __tainted__: location.hash,
          __any__: "page-any",
          __opaqueSource__: "page-opaque",
          __parent__: "page-parent",
          __ctor__: "page-ctor",
          __keys__: "page-keys",
          __proxyTarget__: "page-proxy",
          "__get:x__": "page-get",
          "__set:x__": "page-set",
          "__sym:iterator": "page-sym",
          "__priv_c1_#x": "page-priv",
        };
        if (obj.__any__ === "page-any" && obj["__get:x__"] === "page-get" &&
            obj["__sym:iterator"] === "page-sym" && Object.keys(obj).includes("__tainted__")) {
          document.body.innerHTML = obj.__tainted__;
        }
        fetch("https://api.example/plain", { headers: obj });
      `, { z3: false });
      assertEqual(api.query.taintFlows(plainTrace).length, 1,
        'plain object __tainted__ property must flow cleanly and remain in Object.keys');
      const plainCall = api.query.effects(plainTrace, 'network-request')[0];
      const hdrProps = V.props(V.prop(plainCall.args[1], 'headers'));
      assert(hdrProps && hdrProps.__tainted__ && hdrProps.__any__,
        'ValueView.props() must expose page-defined __tainted__ and __any__ properties');
      assertEqual(V.asConcrete(hdrProps.__any__), 'page-any');

      // 2. Classes: static __proto_* / __parent__ / __ctor__ and string-literal "#x"
      //    never collide with prototype methods, inheritance, constructor, or private #x.
      const clsTrace = await api.analyze(`
        class Base {
          baseMethod() { return location.hash; }
        }
        class Sub extends Base {
          #x = location.hash;
          "#x" = "public-safe";
          static __proto_m = "static-safe";
          static __parent__ = "page-parent";
          static __ctor__ = "page-ctor";
          m() { return this.#x; }
          hasPriv() { return #x in this; }
          readSuper() { return super.baseMethod(); }
        }
        const inst = new Sub();
        if (Sub.__proto_m === "static-safe" && Sub.__parent__ === "page-parent" &&
            Sub.__ctor__ === "page-ctor" && inst["#x"] === "public-safe" &&
            inst.hasPriv() === true && !("c1:#x" in inst) && !("__priv_c1_#x" in inst)) {
          document.body.innerHTML = inst.m();
          document.body.outerHTML = inst.readSuper();
        }
      `, { z3: false });
      assertEqual(api.query.taintFlows(clsTrace).length, 2,
        'class static/public properties with legacy internal spellings must not collide with #x, super, or methods');

      const clsSafeTrace = await api.analyze(`
        class C {
          #x = location.hash;
          "#x" = "safe";
        }
        const c = new C();
        document.body.innerHTML = c["#x"];
      `, { z3: false });
      assertEqual(api.query.taintFlows(clsSafeTrace).length, 0,
        'public string-literal field "#x" must stay completely disjoint from private #x');

      // 3. Headers, FormData, URLSearchParams, Map, Set expando properties never
      //    collide with collection entries or taint metadata.
      const colTrace = await api.analyze(`
        const h = new Headers();
        h.set("Authorization", location.hash);
        h["h:Authorization"] = "safe-h";
        h.__tainted__ = false;
        if (h["h:Authorization"] === "safe-h") {
          document.body.innerHTML = h.get("Authorization");
        }

        const p = new URLSearchParams();
        p.set("q", location.hash);
        p["p:q"] = "safe-p";
        p.__tainted__ = false;
        if (p["p:q"] === "safe-p") {
          document.body.outerHTML = p.get("q");
        }

        const m = new Map();
        m.set("a", location.hash);
        m["k:string:a"] = "safe-m1";
        m["string:a"] = "safe-m2";
        if (m["k:string:a"] === "safe-m1" && m["string:a"] === "safe-m2") {
          const d = document.createElement("div");
          d.innerHTML = m.get("a");
        }

        const s = new Set();
        s.add(location.hash);
        s["0"] = "safe-s";
        if (s["0"] === "safe-s") {
          for (const v of s) {
            const sp = document.createElement("span");
            sp.innerHTML = v;
          }
        }
      `, { z3: false });
      assertEqual(api.query.taintFlows(colTrace).length, 4,
        'Headers, URLSearchParams, Map, and Set entries must stay disjoint from expando fields');

      const colExpandoSafe = await api.analyze(`
        const h = new Headers();
        h.set("X", location.hash);
        h["h:X"] = "clean";
        document.body.innerHTML = h["h:X"];
      `, { z3: false });
      assertEqual(api.query.taintFlows(colExpandoSafe).length, 0,
        'reading expando h["h:X"] must return clean expando value, not tainted header entry');

      // 4. Lexical & module page variables `__lexical_this__` and `__import_meta__`
      //    never collide with arrow `this` or `import.meta`.
      const lexTrace = await api.analyze(`
        const holder = {
          v: location.hash,
          run() {
            const __lexical_this__ = "page-local";
            return (() => (__lexical_this__ === "page-local" ? this.v : "wrong"))();
          }
        };
        document.body.innerHTML = holder.run();
      `, { z3: false });
      assertEqual(api.query.taintFlows(lexTrace).length, 1,
        'page variable __lexical_this__ must not shadow arrow lexical this');

      const metaTrace = await api.analyze({
        'app.mjs': `
          const __import_meta__ = { url: "shadowed" };
          if (__import_meta__.url === "shadowed" && import.meta.url === "app.mjs") {
            document.body.innerHTML = location.hash;
          }
        `,
      }, { sourceType: 'module', z3: false });
      assertEqual(api.query.taintFlows(metaTrace).length, 1,
        'page variable __import_meta__ must not shadow import.meta');

      // 5. Throwing literal "__JSANALYZE_IMPLICIT_ERR__" is preserved verbatim, not stripped.
      const errSentinelTrace = await api.analyze(`
        try {
          throw "__JSANALYZE_IMPLICIT_ERR__";
        } catch (e) {
          if (e === "__JSANALYZE_IMPLICIT_ERR__") {
            document.body.innerHTML = location.hash;
          }
        }
      `, { z3: false });
      assertEqual(api.query.taintFlows(errSentinelTrace).length, 1,
        'literal "__JSANALYZE_IMPLICIT_ERR__" thrown by page JS must not collide with implicit catch sentinel');

      // 6. Proxy target owning __revoked__ / __proxyTarget__ / __proxyHandler__ never corrupts Proxy metadata.
      const proxyTrace = await api.analyze(`
        const target = { __revoked__: true, __proxyTarget__: "fake", payload: location.hash };
        const p = new Proxy(target, {});
        if (p.__revoked__ === true && p.__proxyTarget__ === "fake") {
          document.body.innerHTML = p.payload;
        }
      `, { z3: false });
      assertEqual(api.query.taintFlows(proxyTrace).length, 1,
        'Proxy target properties __revoked__/__proxyTarget__ must not collide with Proxy cell metadata');
    },
  },
  {
    name: 'design 17: FrozenSet immutability, zero magic keys/global hooks, __proto__ serializeTrace, Z3 AbortSignal, ESTree TaggedTemplateExpression & iterative poc-oracle',
    async fn() {
      const pocOracle = require('../consumers/poc-oracle.js');

      // 1. FrozenSet rejects .add/.delete/.clear with TypeError, and isolated engine copies survive Set.prototype.clear.call.
      const frozenSets = [
        ['api.DEFAULT_ACCEPT', api.DEFAULT_ACCEPT],
        ['api.html.VOID_ELEMENTS', api.html.VOID_ELEMENTS],
        ['api.html.RCDATA_ELEMENTS', api.html.RCDATA_ELEMENTS],
        ['api.html.RAWTEXT_ELEMENTS', api.html.RAWTEXT_ELEMENTS],
        ['api.html.RAW_TEXT_ELEMENTS', api.html.RAW_TEXT_ELEMENTS],
        ['api.query.value.INTERNAL_VALUE_KEYS', api.query.value.INTERNAL_VALUE_KEYS],
        ['pocOracle.HTML_ORACLE_EXPLOITS', pocOracle.HTML_ORACLE_EXPLOITS],
        ['pocOracle.JS_ORACLE_EXPLOITS', pocOracle.JS_ORACLE_EXPLOITS],
      ];
      for (const [label, s] of frozenSets) {
        assert(s instanceof Set && Object.isFrozen(s), label + ' must be a frozen Set');
        for (const method of ['add', 'delete', 'clear']) {
          let threw = false;
          try {
            if (method === 'clear') s.clear();
            else s[method]('__mut__');
          } catch (e) {
            threw = e instanceof TypeError;
          }
          assert(threw, label + '.' + method + '() must throw TypeError');
        }
      }
      assert(Object.isFrozen(api.html.NAMED_ENTITIES), 'api.html.NAMED_ENTITIES must be frozen');

      // Even reflective Set.prototype.clear.call on public FrozenSets must not affect engine internals.
      const origVoidSize = api.html.VOID_ELEMENTS.size;
      const origAcceptSize = api.DEFAULT_ACCEPT.size;
      const savedVoid = Array.from(api.html.VOID_ELEMENTS);
      const savedAccept = Array.from(api.DEFAULT_ACCEPT);
      try {
        Set.prototype.clear.call(api.html.VOID_ELEMENTS);
        Set.prototype.clear.call(api.DEFAULT_ACCEPT);
        assertEqual(api.html.VOID_ELEMENTS.size, 0);
        // Engine HTML parsing & default analyze must still use their isolated internal sets.
        const parsedDoc = api.html.parse('<img src=x><p>ok</p>');
        assert(parsedDoc.children.length >= 2, 'engine HTML parser must keep internal VOID_ELEMENTS intact');
        const isoTrace = await api.analyze('document.body.innerHTML = location.hash;', { z3: false });
        assertEqual(isoTrace.taintFlows.length, 1, 'engine analyze must keep internal DEFAULT_ACCEPT intact');
      } finally {
        for (const v of savedVoid) Set.prototype.add.call(api.html.VOID_ELEMENTS, v);
        for (const v of savedAccept) Set.prototype.add.call(api.DEFAULT_ACCEPT, v);
        assertEqual(api.html.VOID_ELEMENTS.size, origVoidSize);
        assertEqual(api.DEFAULT_ACCEPT.size, origAcceptSize);
      }

      // 2. Zero leaked _hadUnconstrainedValue on TaintFlow and zero __conflict magic key in Formula.sorts.
      const flowTrace = await api.analyze('document.body.innerHTML = location.hash;', { z3: false });
      assertEqual(flowTrace.taintFlows.length, 1);
      assert(!Object.prototype.hasOwnProperty.call(flowTrace.taintFlows[0], '_hadUnconstrainedValue'),
        'TaintFlow must not leak _hadUnconstrainedValue');
      assert(!JSON.stringify(flowTrace).includes('_hadUnconstrainedValue'),
        'serialized Trace must not contain _hadUnconstrainedValue');

      const conflictFormula = api.smt.mkCmp('===', api.smt.mkSym('x', 'String'), api.smt.mkConst(1));
      assertEqual(conflictFormula.incompatible, true, 'sort mismatch must mark Formula.incompatible');
      assert(!Object.prototype.hasOwnProperty.call(conflictFormula.sorts, '__conflict'),
        'Formula.sorts must not carry a __conflict sentinel key');

      // 3. serializeTrace + JSON.stringify preserve own __proto__ keys without mutating prototypes.
      const protoObj = Object.create(null);
      protoObj['__proto__'] = { polluted: 1 };
      protoObj.normal = 2;
      const ser = api.query.serializeTrace({ bindings: protoObj });
      assert(Object.prototype.hasOwnProperty.call(ser.bindings, '__proto__'),
        'serializeTrace must preserve __proto__ as an own data property');
      assertEqual(ser.bindings['__proto__'].polluted, 1);
      assertEqual(Object.getPrototypeOf(ser.bindings), Object.prototype);
      assertEqual(({}).polluted, undefined, 'serializeTrace must never pollute Object.prototype');
      assert(JSON.stringify(ser).includes('"__proto__"'), 'JSON.stringify must include own __proto__ key');

      // 4. Cooperative AbortSignal cancels during z3.refuteTrace and taint-report.synthesisePocs.
      const ac = new AbortController();
      ac.abort();
      let z3AbortErr = null;
      try {
        await api.z3.refuteTrace(flowTrace, { signal: ac.signal });
      } catch (err) {
        z3AbortErr = err;
      }
      assert(z3AbortErr && z3AbortErr.name === 'AbortError',
        'z3.refuteTrace must reject with AbortError when signal is aborted');

      let trAbortErr = null;
      try {
        await taintReport.synthesisePocs(flowTrace, { signal: ac.signal });
      } catch (err) {
        trAbortErr = err;
      }
      assert(trAbortErr && trAbortErr.name === 'AbortError',
        'taintReport.synthesisePocs must reject with AbortError when signal is aborted');

      // 5. Standard ESTree TaggedTemplateExpression AST + String.raw lowering without _templateRaw.
      const tagAst = api.parse('String.raw`a\\nb${x}\\unicode`', 'tag.js');
      const tagged = tagAst.body[0].expression;
      assertEqual(tagged.type, 'TaggedTemplateExpression', 'parser must emit standard ESTree TaggedTemplateExpression');
      assertEqual(tagged.tag.type, 'MemberExpression');
      assertEqual(tagged.quasi.type, 'TemplateLiteral');
      assertEqual(tagged.quasi.quasis[0].value.raw, 'a\\nb');
      assertEqual(tagged.quasi.quasis[1].value.raw, '\\unicode');
      assertEqual(tagged.quasi.quasis[1].value.cooked, null, 'invalid tagged escape must have cooked: null');

      const rawTrace = await api.analyze(
        'const s = String.raw`<b>\\n${location.hash}</b>`; document.body.innerHTML = s;',
        { z3: false }
      );
      assertEqual(rawTrace.taintFlows.length, 1, 'TaggedTemplateExpression String.raw must preserve taint flow');

      // 6. Iterative poc-oracle.jsCodePocExecutes handles deeply nested eval() chains without recursion.
      let nested = 'alert(1)';
      for (let i = 0; i < 12; i++) nested = 'eval(' + JSON.stringify(nested) + ')';
      assertEqual(pocOracle.jsCodePocExecutes(nested), true,
        'iterative jsCodePocExecutes must unwrap nested eval chains');

      // 7. z3.setZ3Init replaces process-global __htmldomZ3Init / __jsanalyzeResetZ3 hooks.
      assertEqual(globalThis.__htmldomZ3Init, undefined, 'globalThis.__htmldomZ3Init must not be set');
      assertEqual(globalThis.__jsanalyzeResetZ3, undefined, 'globalThis.__jsanalyzeResetZ3 must not be set');
      let badInitErr = null;
      try {
        api.z3.setZ3Init('not-a-function');
      } catch (err) {
        badInitErr = err;
      }
      assert(badInitErr instanceof TypeError, 'z3.setZ3Init must reject non-function values with TypeError');
    },
  },
  {
    name: 'design 18: cycle-safe Proxy/opaqueSource forwarding, strict analyze() validation, Layer 5 signal forwarding, shared registry & zero self-recursion in z3/fetch-trace',
    async fn() {
      const fs = require('fs');
      const path = require('path');
      const { createScopedRegistry } = require('../src/registry.js');
      const PF = require('../src/domain/positional-facts.js');

      // 1. Cyclic loop-allocated Proxy & spread operations must never hang or overflow the stack.
      const cyclicCases = [
        ['write', `let p = { x: 1 }; for (let i = 0; i < 3; i++) p = new Proxy(p, {}); p.x = location.hash; document.body.innerHTML = p.x;`, 1],
        ['read', `let p = { x: location.hash }; for (let i = 0; i < 3; i++) p = new Proxy(p, {}); document.body.innerHTML = p.x;`, 1],
        ['delete', `let p = { x: location.hash, y: location.search }; for (let i = 0; i < 3; i++) p = new Proxy(p, {}); delete p.x; document.body.innerHTML = p.y;`, 1],
        ['keys', `let p = { x: location.hash }; for (let i = 0; i < 3; i++) p = new Proxy(p, {}); const ks = Object.keys(p); document.body.innerHTML = p[ks[0]];`, 1],
        ['proto', `let p = { x: location.hash }; for (let i = 0; i < 3; i++) p = new Proxy(p, {}); Object.getPrototypeOf(p); document.body.innerHTML = p.x;`, 1],
        ['define', `let p = {}; for (let i = 0; i < 3; i++) p = new Proxy(p, {}); Object.defineProperty(p, 'x', { value: location.hash }); document.body.innerHTML = p.x;`, 1],
        ['call', `let f = (v) => v; for (let i = 0; i < 3; i++) f = new Proxy(f, {}); document.body.innerHTML = f(location.hash);`, 1],
        ['new', `let C = function(v) { this.v = v; }; for (let i = 0; i < 3; i++) C = new Proxy(C, {}); document.body.innerHTML = (new C(location.hash)).v;`, 1],
        ['typeof', `let p = () => 1; for (let i = 0; i < 3; i++) p = new Proxy(p, {}); if (typeof p === 'function') document.body.innerHTML = location.hash;`, 1],
        ['in', `let p = { a: location.hash }; for (let i = 0; i < 3; i++) p = new Proxy(p, {}); if ('a' in p) document.body.innerHTML = p.a;`, 1],
        ['index', `let p = { k: location.hash }; for (let i = 0; i < 3; i++) p = new Proxy(p, {}); const k = 'k'; document.body.innerHTML = p[k];`, 1],
        ['spread', `let o = JSON.parse(location.hash); for (let i = 0; i < 3; i++) o = { ...o }; document.body.innerHTML = o.x;`, 1],
      ];
      for (const [label, code, minFlows] of cyclicCases) {
        const t = await api.analyze(code, { z3: false });
        assertEqual(t.partial, false, 'cyclic Proxy/spread `' + label + '` must complete cleanly without partial');
        assertEqual(t.warnings.length, 0, 'cyclic Proxy/spread `' + label + '` must emit 0 warnings');
        assert(t.taintFlows.length >= minFlows,
          'cyclic Proxy/spread `' + label + '` must preserve taint flow (got ' + t.taintFlows.length + ')');
      }

      // 2. Strict analyze() input and option validation rejects every malformed argument with TypeError.
      const badInputs = [null, undefined, 123, true, ['a.js']];
      for (const inp of badInputs) {
        let err = null;
        try { await api.analyze(inp); } catch (e) { err = e; }
        assert(err instanceof TypeError, 'analyze(' + JSON.stringify(inp) + ') must throw TypeError, got ' + err);
      }
      const badOpts = [
        'not-an-object',
        [],
        { accept: 'smt-skipped' },
        { accept: 42 },
        { smtTimeoutMs: -1 },
        { smtTimeoutMs: NaN },
        { smtTimeoutMs: '5000' },
        { z3: 'false' },
        { project: 'a.js' },
        { project: [123] },
        { typeDB: {} },
        { onCall: 123 },
        { logger: 123 },
        { watchers: 'bad' },
        { watchers: { onCall: 123 } },
      ];
      for (const opts of badOpts) {
        let err = null;
        try { await api.analyze('var x = 1;', opts); } catch (e) { err = e; }
        assert(err instanceof TypeError,
          'analyze(code, ' + JSON.stringify(opts) + ') must throw TypeError, got ' + err);
      }

      // 3. Layer 5 checkPathSat forwards cooperative AbortSignal from analyze(..., { signal, solver }).
      const ac = new AbortController();
      const seenSignals = [];
      const spySolver = {
        async checkPathSat(formula, timeoutMs, opts) {
          seenSignals.push(opts && opts.signal);
          return 'sat';
        },
        async getModelWithStatus() { return { status: 'sat', model: {} }; },
        async solveWitness() { return { status: 'sat', model: {} }; },
        async refuteTrace() { return { refuted: 0, kept: 0, skipped: 0, timedOut: 0, refutedFlows: [] }; },
      };
      await api.analyze(
        'const h = location.hash; if (h.indexOf("a") > 0 && h.indexOf("b") > 0) { document.body.innerHTML = h; }',
        { solver: spySolver, signal: ac.signal }
      );
      assert(seenSignals.length >= 1 && seenSignals.every(s => s === ac.signal),
        'Layer 5 checkPathSat must receive { signal } from analyze()');

      // 4. Shared createScopedRegistry enforces declared deps, unique owners, and forward-ref resolution.
      const reg = createScopedRegistry('TestRegistry');
      const viewA = reg.scopedView('a', ['fnB']);
      let undeclaredErr = null;
      try { void viewA.secret; } catch (e) { undeclaredErr = e; }
      assert(undeclaredErr instanceof Error && /undeclared dependency/.test(undeclaredErr.message),
        'createScopedRegistry must reject undeclared dependency access');
      reg.register('a', { fnA: () => viewA.fnB() + 1 });
      let dupErr = null;
      try { reg.register('b', { fnA: () => 2 }); } catch (e) { dupErr = e; }
      assert(dupErr instanceof Error && /duplicate symbol/.test(dupErr.message),
        'createScopedRegistry must reject duplicate symbol registration');
      reg.register('b', { fnB: () => 41 });
      const { registry, moduleGraph } = reg.finalize();
      assertEqual(registry.fnA(), 42, 'forward reference in createScopedRegistry must resolve after registration');
      assertEqual(moduleGraph.a.join(','), 'b', 'createScopedRegistry must compute verified moduleGraph');

      const broken = createScopedRegistry('BrokenRegistry');
      const bv = broken.scopedView('x', ['missingFn']);
      void bv.missingFn;
      let unresolvedErr = null;
      try { broken.finalize(); } catch (e) { unresolvedErr = e; }
      assert(unresolvedErr instanceof Error && /unresolved forward reference/.test(unresolvedErr.message),
        'createScopedRegistry.finalize() must reject unresolved forward references');

      // 5. TypeDB-free positional-facts stays sound when db is omitted and refines accurately once db is supplied.
      const noDbMerged = D.join(D.concrete('<a href="https://a.com/'), D.concrete('<a href="https://b.com/'));
      const noDbState = PF.trustedSummary(null, noDbMerged);
      assertEqual(noDbState.h.k, 'val');
      assertEqual(noDbState.h.ac, '?', 'missing db must produce conservative unclassified ? attrClass');
      const resolvedUrlState = PF.valueClassFor(api.defaultTypeDB, noDbState.h);
      assertEqual(resolvedUrlState.ac, 'u');
      assertEqual(resolvedUrlState.u, 'B', 'resolving unclassified URL attr must stay conservatively unsafe (B)');
      assertEqual(PF.leqPositional(D.concrete('<a href="https://a.com/'), noDbMerged, api.defaultTypeDB), true,
        'resolved URL attribute state must be <= unclassified ? attribute state in positional lattice');

      // 6. AST verification: zero direct self-recursion in src/z3.js and consumers/fetch-trace.js.
      const rootDir = path.join(__dirname, '..');
      for (const rel of ['src/z3.js', 'consumers/fetch-trace.js']) {
        const src = fs.readFileSync(path.join(rootDir, rel), 'utf8');
        const ast = api.parse(src, rel);
        const selfRecursive = [];
        api.ast.traverse(ast, (node) => {
          if (node.type !== 'FunctionDeclaration' || !node.id) return;
          const fnName = node.id.name;
          api.ast.traverse(node.body, (inner) => {
            if (inner.type === 'CallExpression' && inner.callee &&
                inner.callee.type === 'Identifier' && inner.callee.name === fnName) {
              selfRecursive.push(fnName);
            }
          });
        });
        assertEqual(selfRecursive.length, 0,
          rel + ' must contain zero direct self-recursive functions, found: ' + JSON.stringify(selfRecursive));
      }
    },
  },
  {
    name: 'design 19: multi-prototype HeapCell lattice, bound constructors, external/consumer AbortSignal, strict factory validation & bounded _litMemo',
    async fn() {
      const csp = require('../consumers/csp-derive.js');
      const fetchTrace = require('../consumers/fetch-trace.js');
      const domConvert = require('../consumers/dom-convert.js');
      const PF = require('../src/domain/positional-facts.js');

      // 1. Multi-prototype HeapCell lattice soundness (zero false negatives on Disjunct/joined/loop prototypes).
      const protoCases = [
        ['Object.create(disjunct)', `const a = { x: location.hash }; const b = { y: 1 }; const arr = [a, b]; const o = Object.create(arr[Math.floor(Math.random() * 2)]); document.body.innerHTML = o.x;`],
        ['setPrototypeOf-joined', `const a = { x: location.hash }; const b = { y: 1 }; const o = {}; for (let i = 0; i < 4; i++) { if (Math.random() > 0.5) Object.setPrototypeOf(o, a); else Object.setPrototypeOf(o, b); } document.body.innerHTML = o.x;`],
        ['setPrototypeOf(disjunct)', `const a = { x: location.hash }; const b = { y: 1 }; const o = {}; const arr = [a, b]; Object.setPrototypeOf(o, arr[Math.floor(Math.random() * 2)]); document.body.innerHTML = o.x;`],
        ['Object.create-loop', `let o = { x: location.hash }; for (let i = 0; i < 3; i++) o = Object.create(o); document.body.innerHTML = o.x;`],
        ['cyclic-proto-forIn', `let o = { a: location.hash }; for (let i = 0; i < 3; i++) o = Object.create(o); for (const k in o) document.body.innerHTML = o[k];`],
        ['getPrototypeOf-disjunct', `const a = { x: location.hash }; const b = { y: 1 }; const arr = [a, b]; const o = Object.create(arr[Math.floor(Math.random() * 2)]); const gp = Object.getPrototypeOf(o); document.body.innerHTML = gp.x;`],
        ['proto-literal-disjunct', `const a = { x: location.hash }; const b = { y: 1 }; const arr = [a, b]; const o = { __proto__: arr[Math.floor(Math.random() * 2)] }; document.body.innerHTML = o.x;`],
      ];
      for (const [label, code] of protoCases) {
        const t = await api.analyze(code, { z3: false });
        assertEqual(t.partial, false, label + ' must complete without partial');
        assertEqual(t.warnings.length, 0, label + ' must emit 0 warnings');
        assert(t.taintFlows.length >= 1, label + ' must preserve prototype taint flow');
      }

      // 2. Bound constructors (`new (C.bind(...))(...)`, including prefixed args and loop-bound).
      const boundCtorCases = [
        ['new-bound', `function C(v) { this.v = v; } const B = C.bind(null); document.body.innerHTML = (new B(location.hash)).v;`],
        ['new-bound-prefixed', `function C(a, b) { this.v = a; } const B = C.bind(null, location.hash); document.body.innerHTML = (new B()).v;`],
        ['new-bound-loop', `let C = function(v) { this.v = v; }; for (let i = 0; i < 3; i++) C = C.bind(null); document.body.innerHTML = (new C(location.hash)).v;`],
      ];
      for (const [label, code] of boundCtorCases) {
        const t = await api.analyze(code, { z3: false });
        assertEqual(t.partial, false, label + ' must complete without partial');
        assertEqual(t.warnings.length, 0, label + ' must emit 0 warnings');
        assert(t.taintFlows.length >= 1, label + ' must preserve bound constructor taint flow');
      }

      // 3. End-to-end AbortSignal across external.js (fetchExternal + loadExternal) and ALL 4 consumers.
      const preAc = new AbortController();
      preAc.abort('stop');
      for (const [label, run] of [
        ['csp-derive', () => csp.derive('fetch("https://a.example");', { signal: preAc.signal, z3: false })],
        ['fetch-trace', () => fetchTrace.trace('fetch("https://a.example");', { signal: preAc.signal, z3: false })],
        ['dom-convert', () => domConvert.convertProject({ 'a.js': 'document.body.innerHTML = "<b>x</b>";' }, { signal: preAc.signal, z3: false })],
        ['taint-report', () => taintReport.analyze('document.body.innerHTML = location.hash;', { signal: preAc.signal, z3: false })],
      ]) {
        let err = null;
        try { await run(); } catch (e) { err = e; }
        assert(err && err.name === 'AbortError' && err.code === 'ABORT_ERR',
          label + ' must reject with AbortError when signal is aborted, got ' + err);
      }

      // Mid-flight external fetch cancellation aborts the fetch signal and propagates AbortError (never fetch-failed).
      const extAc = new AbortController();
      let sawFetchSignalAborted = false;
      let extErr = null;
      try {
        await api.analyze('<script src="https://cdn.example/app.js"></script>', {
          z3: false,
          signal: extAc.signal,
          fetchExternal: {
            fetch(url, init) {
              return new Promise((resolve, reject) => {
                init.signal.addEventListener('abort', () => {
                  sawFetchSignalAborted = true;
                  const e = new Error('aborted');
                  e.name = 'AbortError';
                  reject(e);
                });
                extAc.abort('user-cancel');
              });
            },
          },
        });
      } catch (e) {
        extErr = e;
      }
      assertEqual(sawFetchSignalAborted, true, 'external.js must abort in-flight fetch signal when analyze() signal aborts');
      assert(extErr && extErr.name === 'AbortError', 'aborted external fetch must reject with AbortError, got ' + extErr);

      // 4. Strict validation and frozen handles on createAnalyzer, extendTypeDB, createTypeDB, and createZ3Solver.
      for (const [label, fn] of [
        ['createAnalyzer(string)', () => api.createAnalyzer('bad')],
        ['createAnalyzer(array)', () => api.createAnalyzer([])],
        ['createAnalyzer(isolatedSolver)', () => api.createAnalyzer({ isolatedSolver: 'no' })],
        ['createAnalyzer(solverOptions)', () => api.createAnalyzer({ solverOptions: 'bad' })],
        ['extendTypeDB(string)', () => api.extendTypeDB('bad')],
        ['extendTypeDB(base, array)', () => api.extendTypeDB(api.defaultTypeDB, [])],
        ['createTypeDB(number)', () => api.createTypeDB(123)],
        ['createZ3Solver(string)', () => api.createZ3Solver('bad')],
        ['createZ3Solver(cacheLimit)', () => api.createZ3Solver({ cacheLimit: -1 })],
        ['createZ3Solver(initZ3)', () => api.createZ3Solver({ initZ3: 42 })],
      ]) {
        let err = null;
        try { fn(); } catch (e) { err = e; }
        assert(err instanceof TypeError, label + ' must throw TypeError, got ' + err);
      }
      const analyzer = api.createAnalyzer({ z3: false, isolatedSolver: false });
      assert(Object.isFrozen(analyzer), 'createAnalyzer() handle must be frozen');
      let badOverrideErr = null;
      try { await analyzer.analyze('var x = 1;', 'bad'); } catch (e) { badOverrideErr = e; }
      assert(badOverrideErr instanceof TypeError, 'analyzer.analyze(input, nonObject) must reject with TypeError');
      const solverInst = api.createZ3Solver({ cacheLimit: 4 });
      assert(Object.isFrozen(solverInst), 'createZ3Solver() handle must be frozen');
      solverInst.release();

      // 5. True FrozenSet on joined HeapCell sets & Disjunct labels, plus bounded _litMemo cache.
      const cA = Object.freeze({ kind: 'object', fields: Object.freeze({ a: D.concrete(1) }), nonEnum: D.freezeSet(['a']), nonWritable: D.freezeSet(['a']) });
      const cB = Object.freeze({ kind: 'object', fields: Object.freeze({ a: D.concrete(2) }), nonEnum: D.freezeSet(['a']), nonWritable: D.freezeSet(['a']) });
      const cJ = D.joinObject(cA, cB);
      let mutSetErr = null;
      try { cJ.nonEnum.add('x'); } catch (e) { mutSetErr = e; }
      assert(mutSetErr instanceof TypeError, 'joined HeapCell.nonEnum must be a true FrozenSet');
      const disj = D.disjunct([D.opaque([], 'String', null, ['url']), D.concrete('ok', 'string', null, ['storage'])]);
      let mutLabErr = null;
      try { disj.labels.add('evil'); } catch (e) { mutLabErr = e; }
      assert(mutLabErr instanceof TypeError, 'Disjunct.labels must be a true FrozenSet');

      // Exercise _litMemo past its 4096-entry bound without error or unbounded retention.
      for (let i = 0; i < 4200; i++) {
        const s = PF.litSummary(null, 'lit_' + i);
        assertEqual(s.built, true);
      }
    },
  },
  {
    name: 'design 20: zero globalThis Z3 timeout hook, frozen Trace + pure taint-report, __proto__ setter, Annex B accessors, Reflect MOP, Symbol.hasInstance & Array.fromAsync',
    async fn() {
      // 1. Custom Z3 initZ3 receives per-runtime `onSetTimeout(ms)` without touching globalThis.__jsanalyzeZ3TimeoutMs.
      delete globalThis.__jsanalyzeZ3TimeoutMs;
      const seenTimeouts = [];
      const customSolver = api.createZ3Solver({
        initZ3: async () => ({
          Solver: function MockSolver() {
            this.set = () => {};
            this.push = () => {};
            this.pop = () => {};
            this.fromString = () => {};
            this.check = async () => 'sat';
            this.release = () => {};
          },
          onSetTimeout: (ms) => { seenTimeouts.push(ms); },
        }),
      });
      const sat = await customSolver.checkPathSat(api.smt.mkCmp('===', api.smt.mkSym('s', 'String'), api.smt.mkConst('x')), 3210);
      customSolver.release();
      assertEqual(sat, 'sat', 'mock solver returns sat');
      assert(seenTimeouts.includes(3210), 'custom initZ3 must receive onSetTimeout(3210)');
      assertEqual('__jsanalyzeZ3TimeoutMs' in globalThis, false, 'src/z3.js must never pollute globalThis.__jsanalyzeZ3TimeoutMs');

      // 2. Returned Trace is frozen (including FrozenMap reachability) and taint-report is strictly pure.
      const tr = await api.analyze('document.body.innerHTML = location.hash;', { z3: false });
      assert(Object.isFrozen(tr), 'Trace must be frozen');
      assert(Object.isFrozen(tr.taintFlows), 'Trace.taintFlows must be frozen');
      assert(Object.isFrozen(tr.taintFlows[0]), 'Trace.taintFlows[0] must be frozen');
      assert(tr.reachability instanceof Map, 'Trace.reachability must be a Map');
      let mapMutErr = null;
      try { tr.reachability.set({ file: 'x', pos: 0 }, 'reachable'); } catch (e) { mapMutErr = e; }
      assert(mapMutErr instanceof TypeError, 'Trace.reachability must be a FrozenMap rejecting .set()');
      const enriched = await taintReport.synthesisePocs(tr, { z3: false });
      assertEqual('poc' in tr.taintFlows[0], false, 'synthesisePocs must not mutate caller Trace');
      assert(enriched !== tr && Object.isFrozen(enriched), 'synthesisePocs must return a new frozen Trace');
      assert(enriched.taintFlows[0].poc && enriched.taintFlows[0].poc.verdict, 'enriched flow carries poc');
      const report = await taintReport.analyze('document.body.innerHTML = location.hash;', { trace: tr, z3: false });
      assertEqual('poc' in tr.taintFlows[0], false, 'taintReport.analyze({ trace }) must not mutate caller Trace');
      assert(report.flows[0] && report.flows[0].poc, 'taintReport.analyze report includes poc');
      const refutedCopy = await api.z3.refuteTrace(tr, { timeoutMs: 1000 });
      assert(Object.isFrozen(refutedCopy), 'z3.refuteTrace(frozenTrace) returns a frozen Trace without throwing');

      // 3. __proto__ setter (ordinary + disjunct + Proxy setPrototypeOf + null-proto own property) & Annex B accessors.
      const protoAndAnnexCases = [
        ['proto-assign', 'const o = {}; o.__proto__ = { x: location.hash }; document.body.innerHTML = o.x;'],
        ['proto-assign-disj', 'const a = { x: location.hash }, b = { y: 1 }; const o = {}; o.__proto__ = Math.random() > 0.5 ? a : b; document.body.innerHTML = o.x;'],
        ['proto-assign-nullproto', 'const o = Object.create(null); o.__proto__ = location.hash; document.body.innerHTML = o.__proto__;'],
        ['proxy-proto-assign', 'let saved; const p = new Proxy({}, { setPrototypeOf(t, pr) { saved = pr; return true; } }); p.__proto__ = { x: location.hash }; document.body.innerHTML = saved.x;'],
        ['defineGetter', 'const o = {}; o.__defineGetter__("x", () => location.hash); document.body.innerHTML = o.x;'],
        ['defineSetter', 'const o = {}; o.__defineSetter__("x", v => { document.body.innerHTML = v; }); o.x = location.hash;'],
        ['lookupGetter', 'const o = { get x() { return location.hash; } }; const g = o.__lookupGetter__("x"); document.body.innerHTML = g();'],
        ['lookupSetter', 'let out = ""; const o = { set x(v) { out = v; } }; const s = o.__lookupSetter__("x"); s(location.hash); document.body.innerHTML = out;'],
      ];
      // 4. Reflect.get/set receiver & inherited getter + Reflect.construct newTarget + Symbol.hasInstance + Array.fromAsync.
      const mopAndEs2025Cases = [
        ['Reflect.get-receiver', 'const p = { get x() { return this.y; } }; const r = { y: location.hash }; document.body.innerHTML = Reflect.get(p, "x", r);'],
        ['Reflect.get-proto-getter', 'const p = { get x() { return this.y; } }; const o = Object.create(p); o.y = location.hash; document.body.innerHTML = Reflect.get(o, "x");'],
        ['Reflect.set-receiver', 'const p = { set x(v) { this.y = v; } }; const r = {}; Reflect.set(p, "x", location.hash, r); document.body.innerHTML = r.y;'],
        ['Reflect.set-data-receiver', 'const p = {}; const r = {}; Reflect.set(p, "y", location.hash, r); document.body.innerHTML = r.y;'],
        ['Reflect.construct-newTarget', 'function A() {} A.prototype.x = location.hash; function B() {} const o = Reflect.construct(B, [], A); document.body.innerHTML = o.x;'],
        ['Symbol.hasInstance', 'const C = { [Symbol.hasInstance](x) { document.body.innerHTML = x; return true; } }; location.hash instanceof C;'],
        ['Array.fromAsync', 'async function main() { const a = await Array.fromAsync([Promise.resolve(location.hash)]); document.body.innerHTML = a[0]; } main();'],
        ['Array.fromAsync-mapper', 'async function main() { const a = await Array.fromAsync([1], async () => location.hash); document.body.innerHTML = a[0]; } main();'],
      ];
      for (const [label, code] of protoAndAnnexCases.concat(mopAndEs2025Cases)) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }
    },
  },
  {
    name: 'design 21: zero private _ leaks on public handles, deep-frozen Trace & Formula, Proxy traps (delete/values/entries/descriptors/for-in) & Array.toSorted comparator',
    async fn() {
      // 1. Public factory handles expose zero `_`-prefixed internals.
      const solver = api.createZ3Solver();
      assertEqual(solver._initZ3, undefined, 'createZ3Solver() must not leak _initZ3');
      solver.release();
      const sharedAn = api.createAnalyzer({ z3: false, isolatedSolver: false });
      assertEqual(sharedAn.solver._initZ3, undefined, 'createAnalyzer shared solver must not leak _initZ3');
      assertEqual(sharedAn.solver._internals, undefined, 'createAnalyzer shared solver must not leak _internals');

      // 2. Trace is deeply frozen (including nested source/sink/location/args/Formula/AST/sorts/FrozenMap keys)
      //    while lazy Formula.expr and query.serializeTrace() continue working cleanly.
      const tr = await api.analyze(
        'const x = location.hash; fetch("https://a.example/" + x); document.body.innerHTML = x;',
        { z3: false }
      );
      const unfrozen = [];
      const seen = new WeakSet();
      const stack = [[tr, 'trace']];
      while (stack.length > 0) {
        const [v, p] = stack.pop();
        if (!v || typeof v !== 'object' || seen.has(v)) continue;
        seen.add(v);
        if (!Object.isFrozen(v)) unfrozen.push(p);
        if (v instanceof Map) {
          for (const [mk, mv] of v) { stack.push([mk, p + '.<key>']); stack.push([mv, p + '.<val>']); }
          continue;
        }
        if (v instanceof Set) {
          for (const item of v) stack.push([item, p + '.<item>']);
          continue;
        }
        for (const k of Object.keys(v)) {
          const d = Object.getOwnPropertyDescriptor(v, k);
          if (!d || d.get || d.set) continue;
          stack.push([d.value, p + '.' + k]);
        }
      }
      assertEqual(unfrozen.length, 0, 'Trace must be deeply frozen, found unfrozen: ' + unfrozen.slice(0, 10).join(', '));
      assert(typeof tr.taintFlows[0].valueFormula.expr === 'string' && tr.taintFlows[0].valueFormula.expr.length > 0,
        'lazy Formula.expr must remain readable on a frozen Formula');
      const json = JSON.stringify(api.query.serializeTrace(tr));
      assert(typeof json === 'string' && json.includes('innerHTML'), 'serializeTrace must serialize deep-frozen Trace');

      // 3. Proxy traps (dynamic deleteProperty, Object.values/entries, getOwnPropertyDescriptors, for..in)
      //    and Array.prototype.toSorted(compareFn).
      const cases = [
        ['Proxy-deleteProp', 'let seen; const p = new Proxy({}, { deleteProperty(t, k) { seen = k; return true; } }); delete p[location.hash]; document.body.innerHTML = seen;'],
        ['Proxy-Object-values', 'const p = new Proxy({}, { ownKeys() { return ["x"]; }, getOwnPropertyDescriptor() { return { enumerable: true, configurable: true }; }, get() { return location.hash; } }); document.body.innerHTML = Object.values(p)[0];'],
        ['Proxy-Object-entries', 'const p = new Proxy({}, { ownKeys() { return ["x"]; }, getOwnPropertyDescriptor() { return { enumerable: true, configurable: true }; }, get() { return location.hash; } }); document.body.innerHTML = Object.entries(p)[0][1];'],
        ['Proxy-Object-values-get-only', 'const p = new Proxy({ a: 1 }, { get() { return location.hash; } }); document.body.innerHTML = Object.values(p)[0];'],
        ['Proxy-for-in', 'const p = new Proxy({}, { ownKeys() { return [location.hash]; }, getOwnPropertyDescriptor() { return { enumerable: true, configurable: true }; } }); for (const k in p) document.body.innerHTML = k;'],
        ['Object-getOwnPropDescs-proxy', 'const p = new Proxy({}, { ownKeys() { return ["x"]; }, getOwnPropertyDescriptor() { return { value: location.hash, enumerable: true, configurable: true }; } }); document.body.innerHTML = Object.getOwnPropertyDescriptors(p).x.value;'],
        ['Array-toSorted-cmp', 'let out = ""; [location.hash, "a"].toSorted((a, b) => { out = a; return 0; }); document.body.innerHTML = out;'],
      ];
      for (const [label, code] of cases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }
    },
  },
  {
    name: 'design 22: topological ES module ordering inside options.project & query.domMutations filtering',
    async fn() {
      // 1. Entry-first `options.project` still topologically orders static ES module dependencies.
      const esmCases = [
        ['esm-project-rev', {
          'b.js': 'export const x = location.hash;',
          'main.js': 'import { x } from "./b.js"; document.body.innerHTML = x;',
        }, { project: ['main.js', 'b.js'] }],
        ['esm-reexport-project-rev', {
          'a.js': 'export { x as y } from "./b.js";',
          'b.js': 'export const x = location.hash;',
          'main.js': 'import { y } from "./a.js"; document.body.innerHTML = y;',
        }, { project: ['main.js', 'a.js', 'b.js'] }],
        ['esm-star-project-rev', {
          'a.js': 'export * from "./b.js";',
          'b.js': 'export const x = location.hash;',
          'main.js': 'import { x } from "./a.js"; document.body.innerHTML = x;',
        }, { project: ['main.js', 'a.js', 'b.js'] }],
      ];
      for (const [label, files, opts] of esmCases) {
        const res = await api.analyze(files, Object.assign({ z3: false }, opts));
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must resolve cross-file ES module bindings regardless of project array order');
      }

      // Classic script `options.project` with no static ES module edges preserves explicit caller order.
      const classicRes = await api.analyze({
        'first.js': 'var shared = location.hash;',
        'second.js': 'document.body.innerHTML = shared;',
      }, { project: ['first.js', 'second.js'], z3: false });
      assertEqual(classicRes.taintFlows.length, 1, 'classic script project order preserved');

      // 2. query.domMutations(trace, filter?) filters cleanly and handles null safely.
      assertEqual(api.query.domMutations(null).length, 0, 'query.domMutations(null) returns []');
      const domTrace = await api.analyze({
        'ui.js': 'const a = document.createElement("a"); a.setAttribute("href", "https://x.example"); a.textContent = "hi";',
      }, { z3: false });
      const allMuts = api.query.domMutations(domTrace);
      const attrMuts = api.query.domMutations(domTrace, { kind: 'setAttribute', category: 'method', file: 'ui.js' });
      const propMuts = api.query.domMutations(domTrace, { kind: 'textContent', category: 'property-set', targetType: 'HTMLAnchorElement' });
      const noneMuts = api.query.domMutations(domTrace, { file: 'other.js' });
      assert(allMuts.length >= 2, 'query.domMutations returns observed DOM mutations');
      assertEqual(attrMuts.length, 1, 'filter by kind + category + file matches setAttribute');
      assertEqual(propMuts.length, 1, 'filter by kind + category + targetType matches textContent');
      assertEqual(noneMuts.length, 0, 'non-matching file filter returns []');
    },
  },
  {
    name: 'design 23: zero duplicate overlay aliases, strict consumer options validation & Proxy MOP assign/spread/iteration/JSON/Promise/Array.isArray',
    async fn() {
      // 1. Canonical overlay helpers exist and legacy aliases are removed.
      assertEqual(typeof D.overlayEmpty, 'function', 'D.overlayEmpty must exist');
      assertEqual(typeof D.overlayFreeze, 'function', 'D.overlayFreeze must exist');
      assertEqual(D.createEmptyOverlay, undefined, 'D.createEmptyOverlay duplicate alias must be removed');
      assertEqual(D.freezeOverlay, undefined, 'D.freezeOverlay duplicate alias must be removed');

      // 2. All 4 built-in consumers strictly reject non-plain-object options with TypeError.
      const badOpts = ['bad', null, 123, []];
      const baseTrace = await api.analyze('var x = 1;', { z3: false });
      const baseReport = await taintReport.analyze('var x = 1;', { trace: baseTrace, z3: false });
      for (const bad of badOpts) {
        const asyncChecks = [
          ['cspDerive.derive', () => cspDerive.derive('var x = 1;', bad)],
          ['fetchTrace.trace', () => fetchTrace.trace('var x = 1;', bad)],
          ['taintReport.analyze', () => taintReport.analyze('var x = 1;', bad)],
          ['taintReport.synthesisePocs', () => taintReport.synthesisePocs(baseTrace, bad)],
          ['domConvert.convertProject', () => domConvert.convertProject({ 'a.js': 'var x = 1;' }, bad)],
          ['domConvert.convertProjectDetailed', () => domConvert.convertProjectDetailed({ 'a.js': 'var x = 1;' }, bad)],
        ];
        for (const [label, call] of asyncChecks) {
          let err = null;
          try { await call(); } catch (e) { err = e; }
          assert(err instanceof TypeError, label + ' must reject invalid options (' + JSON.stringify(bad) + ') with TypeError');
        }
        const syncChecks = [
          ['taintReport.render', () => taintReport.render(baseReport, bad)],
          ['taintReport.buildReproducer', () => taintReport.buildReproducer({}, { payload: 'x' }, api.defaultTypeDB, bad)],
          ['domConvert.convertJsFile', () => domConvert.convertJsFile('var x = 1;', baseTrace, 'a.js', bad)],
          ['domConvert.convertJsFileDetailed', () => domConvert.convertJsFileDetailed('var x = 1;', baseTrace, 'a.js', bad)],
        ];
        for (const [label, call] of syncChecks) {
          let err = null;
          try { call(); } catch (e) { err = e; }
          assert(err instanceof TypeError, label + ' must throw TypeError on invalid options (' + JSON.stringify(bad) + ')');
        }
      }

      // 3. Proxy MOP coverage across Object.assign, object spread, JSON.stringify,
      //    for-of, array spread, Array.from, new Set, new Map, Promise.all & Array.isArray.
      const proxyCases = [
        ['assign-ownKeys-get', `
          const p = new Proxy({}, {
            ownKeys() { return ['x']; },
            getOwnPropertyDescriptor() { return { enumerable: true, configurable: true }; },
            get(t, k) { return k === 'x' ? location.hash : ''; },
          });
          document.body.innerHTML = Object.assign({}, p).x;
        `, true],
        ['assign-get-only', `
          const p = new Proxy({ x: 'safe' }, { get(t, k) { return k === 'x' ? location.hash : t[k]; } });
          document.body.innerHTML = Object.assign({}, p).x;
        `, true],
        ['assign-transparent', `
          const p = new Proxy({ x: location.hash }, {});
          document.body.innerHTML = Object.assign({}, p).x;
        `, true],
        ['spread-ownKeys-get', `
          const p = new Proxy({}, {
            ownKeys() { return ['x']; },
            getOwnPropertyDescriptor() { return { enumerable: true, configurable: true }; },
            get(t, k) { return k === 'x' ? location.hash : ''; },
          });
          document.body.innerHTML = ({ ...p }).x;
        `, true],
        ['spread-non-enumerable', `
          const p = new Proxy({}, {
            ownKeys() { return ['x']; },
            getOwnPropertyDescriptor() { return { enumerable: false, configurable: true }; },
            get() { return location.hash; },
          });
          document.body.innerHTML = ({ ...p }).x;
        `, false],
        ['json-stringify-proxy', `
          const p = new Proxy({ x: 'safe' }, { get(t, k) { return k === 'x' ? location.hash : t[k]; } });
          document.body.innerHTML = JSON.stringify(p);
        `, true],
        ['for-of-sym-iter-trap', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield location.hash; }; } });
          for (const x of p) document.body.innerHTML = x;
        `, true],
        ['array-spread-sym-iter-trap', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield location.hash; }; } });
          document.body.innerHTML = ([...p])[0];
        `, true],
        ['array-from-sym-iter-trap', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield location.hash; }; } });
          document.body.innerHTML = Array.from(p)[0];
        `, true],
        ['new-set-sym-iter-trap', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield location.hash; }; } });
          for (const x of new Set(p)) document.body.innerHTML = x;
        `, true],
        ['new-map-sym-iter-trap', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield ['k', location.hash]; }; } });
          document.body.innerHTML = new Map(p).get('k');
        `, true],
        ['for-of-proxy-wrapped-array-trap', `
          const p = new Proxy(['safe'], { get(t, k) { return k === '0' ? location.hash : t[k]; } });
          for (const x of p) document.body.innerHTML = x;
        `, true],
        ['array-spread-transparent-array-proxy', `
          const p = new Proxy([location.hash], {});
          document.body.innerHTML = ([...p])[0];
        `, true],
        ['promise-all-proxy', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield Promise.resolve(location.hash); }; } });
          Promise.all(p).then(vals => { document.body.innerHTML = vals[0]; });
        `, true],
        ['array-isArray-proxy', `
          if (Array.isArray(new Proxy([], {}))) document.body.innerHTML = location.hash;
        `, true],
        ['array-isArray-revoked', `
          const r = Proxy.revocable([], {});
          r.revoke();
          try { Array.isArray(r.proxy); } catch (e) { document.body.innerHTML = location.hash; }
        `, true],
      ];
      for (const [label, code, expectFlow] of proxyCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assertEqual(res.taintFlows.length >= 1, expectFlow,
          label + ' expected flow=' + expectFlow + ', got ' + res.taintFlows.length);
      }
    },
  },
  {
    name: 'design 24: strict core API validation, unified Proxy/iterable protocol (spread, destructuring, fromEntries, groupBy, Blob, call/apply/bind, hasOwn) & HTML importmap resolution',
    async fn() {
      // 1. Strict core API validation across analyze(), createTypeDB(), extendTypeDB().
      const asyncInvalid = [
        ['analyze(src, null)', () => api.analyze('var x = 1;', null)],
        ['analyze({ a: 123 })', () => api.analyze({ 'a.js': 123 })],
        ['analyze(src, { onFlow: 123 })', () => api.analyze('var x = 1;', { onFlow: 123 })],
        ['analyze(src, { contextUrl: 123 })', () => api.analyze('var x = 1;', { contextUrl: 123 })],
        ['analyze(src, { loadExternal: 123 })', () => api.analyze('var x = 1;', { loadExternal: 123 })],
        ['analyze(src, { fetchExternal: "bad" })', () => api.analyze('var x = 1;', { fetchExternal: 'bad' })],
        ['analyze(src, { includeUncalledFunctions: 123 })', () => api.analyze('var x = 1;', { includeUncalledFunctions: 123 })],
        ['analyze(src, { htmlSchemaSources: [123] })', () => api.analyze('var x = 1;', { htmlSchemaSources: [123] })],
      ];
      for (const [label, fn] of asyncInvalid) {
        let err = null;
        try { await fn(); } catch (e) { err = e; }
        assert(err instanceof TypeError, label + ' must reject with TypeError');
      }
      for (const [label, fn] of [
        ['createTypeDB(null)', () => api.createTypeDB(null)],
        ['extendTypeDB(null)', () => api.extendTypeDB(null)],
      ]) {
        let err = null;
        try { fn(); } catch (e) { err = e; }
        assert(err instanceof TypeError, label + ' must throw TypeError');
      }

      // 2. Unified iterable & Proxy MOP semantics across call spread, destructuring,
      //    object rest, Object.fromEntries, Object/Map.groupBy, Blob, call/apply/bind & hasOwn.
      const jsCases = [
        ['fn-spread-proxy', `
          function sink(a) { document.body.innerHTML = a; }
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield location.hash; }; } });
          sink(...p);
        `],
        ['fn-spread-custom-iter', `
          function sink(a) { document.body.innerHTML = a; }
          const it = { [Symbol.iterator]() { return { i: 0, next() { return this.i++ === 0 ? { value: location.hash, done: false } : { done: true }; } }; } };
          sink(...it);
        `],
        ['fn-spread-proxy-array', `
          function sink(a) { document.body.innerHTML = a; }
          const p = new Proxy(['safe'], { get(t, k) { return k === '0' ? location.hash : t[k]; } });
          sink(...p);
        `],
        ['array-destructure-proxy', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield location.hash; }; } });
          const [a] = p;
          document.body.innerHTML = a;
        `],
        ['array-destructure-proxy-array', `
          const p = new Proxy(['safe'], { get(t, k) { return k === '0' ? location.hash : t[k]; } });
          const [a] = p;
          document.body.innerHTML = a;
        `],
        ['array-destructure-set-rest', `
          const [a, ...rest] = new Set(['safe', location.hash]);
          document.body.innerHTML = rest[0];
        `],
        ['object-rest-proxy', `
          const p = new Proxy({}, {
            ownKeys() { return ['keep', 'x']; },
            getOwnPropertyDescriptor() { return { enumerable: true, configurable: true }; },
            get(t, k) { return k === 'x' ? location.hash : 'ok'; },
          });
          const { keep, ...rest } = p;
          document.body.innerHTML = rest.x;
        `],
        ['object-fromEntries-proxy', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield ['x', location.hash]; }; } });
          document.body.innerHTML = Object.fromEntries(p).x;
        `],
        ['object-groupBy-proxy', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield location.hash; }; } });
          document.body.innerHTML = Object.groupBy(p, () => 'k').k[0];
        `],
        ['map-groupBy-proxy', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield location.hash; }; } });
          document.body.innerHTML = Map.groupBy(p, () => 'k').get('k')[0];
        `],
        ['proxy-apply-call', `
          const p = new Proxy(function(){}, { apply(t, thisArg, args) { return args[0]; } });
          document.body.innerHTML = p.call(null, location.hash);
        `],
        ['proxy-apply-apply', `
          const p = new Proxy(function(){}, { apply(t, thisArg, args) { return args[0]; } });
          document.body.innerHTML = p.apply(null, [location.hash]);
        `],
        ['proxy-apply-bind', `
          const p = new Proxy(function(){}, { apply(t, thisArg, args) { return args[0]; } });
          const b = p.bind(null, location.hash);
          document.body.innerHTML = b();
        `],
        ['object-hasOwn-proxy-trap', `
          let seen = '';
          const p = new Proxy({}, { getOwnPropertyDescriptor(t, k) { seen = k; return { enumerable: true, configurable: true, value: 1 }; } });
          Object.hasOwn(p, location.hash);
          document.body.innerHTML = seen;
        `],
        ['hasOwnProperty-call-proxy-trap', `
          let seen = '';
          const p = new Proxy({}, { getOwnPropertyDescriptor(t, k) { seen = k; return { enumerable: true, configurable: true, value: 1 }; } });
          Object.prototype.hasOwnProperty.call(p, location.hash);
          document.body.innerHTML = seen;
        `],
        ['new-blob-proxy', `
          const p = new Proxy({}, { get(t, k) { if (k === Symbol.iterator) return function* () { yield location.hash; }; } });
          new Blob(p).text().then(t => { document.body.innerHTML = t; });
        `],
      ];
      for (const [label, code] of jsCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }

      // 3. HTML <script type="importmap"> resolution (exact, trailing-/, scoped, inline module, dynamic import, malformed JSON).
      const importMapCases = [
        ['importmap-exact', {
          'index.html': '<script type="importmap">{"imports":{"mylib":"./lib.js"}}</script><script type="module" src="./main.js"></script>',
          'lib.js': 'export const val = location.hash;',
          'main.js': 'import { val } from "mylib"; document.body.innerHTML = val;',
        }],
        ['importmap-prefix', {
          'index.html': '<script type="importmap">{"imports":{"@app/":"./src/utils/"}}</script><script type="module" src="./main.js"></script>',
          'src/utils/taint.js': 'export const x = location.hash;',
          'main.js': 'import { x } from "@app/taint.js"; document.body.innerHTML = x;',
        }],
        ['importmap-scoped', {
          'index.html': '<script type="importmap">{"imports":{"dep":"./safe.js"},"scopes":{"./sub/":{"dep":"./evil.js"}}}</script><script type="module" src="./sub/app.js"></script>',
          'safe.js': 'export const v = "ok";',
          'evil.js': 'export const v = location.hash;',
          'sub/app.js': 'import { v } from "dep"; document.body.innerHTML = v;',
        }],
        ['importmap-inline-module', {
          'index.html': '<script type="importmap">{"imports":{"src":"./lib.js"}}</script><script type="module">import { v } from "src"; document.body.innerHTML = v;</script>',
          'lib.js': 'export const v = location.hash;',
        }],
        ['importmap-dynamic-import', {
          'index.html': '<script type="importmap">{"imports":{"mylib":"./lib.js"}}</script><script type="module" src="./main.js"></script>',
          'lib.js': 'export const v = location.hash;',
          'main.js': 'import("mylib").then(m => { document.body.innerHTML = m.v; });',
        }],
        ['importmap-malformed-no-crash', {
          'index.html': '<script type="importmap">{bad json</script><script>document.body.innerHTML = location.hash;</script>',
        }],
      ];
      for (const [label, files] of importMapCases) {
        const res = await api.analyze(files, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must resolve importmap and preserve taint flow');
      }
    },
  },
  {
    name: 'design 25: Reflect.set Proxy forwarding, Proxy-wrapped Array methods, importmap remote loading, AbortController/AbortSignal & live Request/Response bodies',
    async fn() {
      const api = require('../src/index.js');

      const taintCases = [
        ['reflect-set-forward', `
          const target = {};
          const p = new Proxy(target, { set(t, k, v, r) { return Reflect.set(t, k, v, r); } });
          p.x = location.hash;
          document.body.innerHTML = target.x;
        `],
        ['reflect-set-defineProperty-trap', `
          const target = {};
          const p = new Proxy(target, {
            set(t, k, v, r) { return Reflect.set(t, k, v, r); },
            defineProperty(t, k, d) { document.body.innerHTML = d.value; return Reflect.defineProperty(t, k, d); },
          });
          p.x = location.hash;
        `],
        ['proxy-array-map-transparent', `
          const p = new Proxy([location.hash], {});
          document.body.innerHTML = p.map(x => x)[0];
        `],
        ['proxy-array-map-trapped', `
          const p = new Proxy(['safe'], { get(t, k) { return k === '0' ? location.hash : t[k]; } });
          document.body.innerHTML = p.map(x => x)[0];
        `],
        ['proxy-array-join', `
          const p = new Proxy([location.hash], {});
          document.body.innerHTML = p.join('');
        `],
        ['proxy-array-slice', `
          const p = new Proxy([location.hash], {});
          document.body.innerHTML = p.slice(0)[0];
        `],
        ['proxy-array-forEach', `
          const p = new Proxy([location.hash], {});
          p.forEach(x => { document.body.innerHTML = x; });
        `],
        ['proxy-array-reduce', `
          const p = new Proxy([location.hash], {});
          document.body.innerHTML = p.reduce((a, b) => a + b, '');
        `],
        ['proxy-array-filter', `
          const p = new Proxy([location.hash], {});
          document.body.innerHTML = p.filter(Boolean)[0];
        `],
        ['proxy-array-concat', `
          const p = new Proxy([location.hash], {});
          document.body.innerHTML = [].concat(p)[0];
        `],
        ['proxy-array-flat', `
          const p = new Proxy([[location.hash]], {});
          document.body.innerHTML = p.flat()[0];
        `],
        ['proxy-array-nested-flat', `
          const p = new Proxy([location.hash], {});
          document.body.innerHTML = [p].flat()[0];
        `],
        ['proxy-array-push', `
          const arr = [];
          const p = new Proxy(arr, {});
          p.push(location.hash);
          document.body.innerHTML = arr[0];
        `],
        ['proxy-array-push-set-trap', `
          const arr = [];
          const p = new Proxy(arr, { set(t, k, v, r) { return Reflect.set(t, k, v, r); } });
          p.push(location.hash);
          document.body.innerHTML = arr[0];
        `],
        ['proxy-array-values', `
          const p = new Proxy([location.hash], {});
          for (const x of p.values()) document.body.innerHTML = x;
        `],
        ['abort-controller-reason', `
          const ac = new AbortController();
          ac.abort(location.hash);
          document.body.innerHTML = ac.signal.reason;
        `],
        ['abort-signal-abort', `
          const s = AbortSignal.abort(location.hash);
          document.body.innerHTML = s.reason;
        `],
        ['abort-signal-throwIfAborted', `
          const s = AbortSignal.abort(location.hash);
          try { s.throwIfAborted(); } catch (e) { document.body.innerHTML = e; }
        `],
        ['abort-signal-any', `
          const s = AbortSignal.any([AbortSignal.abort(location.hash)]);
          document.body.innerHTML = s.reason;
        `],
        ['request-body-text', `
          new Request('https://a.example', { method: 'POST', body: location.hash })
            .text().then(t => { document.body.innerHTML = t; });
        `],
        ['request-body-blob-text', `
          new Request('https://a.example', { method: 'POST', body: location.hash })
            .blob().then(b => b.text()).then(t => { document.body.innerHTML = t; });
        `],
        ['response-body-tainted', `
          new Response(location.hash).text().then(t => { document.body.innerHTML = t; });
        `],
        ['response-json-tainted', `
          Response.json({ x: location.hash }).text().then(t => { document.body.innerHTML = t; });
        `],
      ];
      for (const [label, code] of taintCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }

      // Constant `new Response('safe').text()` must NOT emit a false-positive network taint flow.
      const safeRes = await api.analyze(
        "new Response('hello').text().then(t => { document.body.innerHTML = t; });",
        { z3: false }
      );
      assertEqual(safeRes.partial, false, 'safe new Response must not be partial');
      assertEqual(safeRes.warnings.length, 0, 'safe new Response must emit 0 warnings');
      assertEqual(safeRes.taintFlows.length, 0, 'constant new Response body must not emit spurious network taint');

      // HTML <script type="importmap"> mapped to a remote URL must invoke loadExternal with the mapped URL.
      const seenUrls = [];
      const remoteHtml =
        '<script type="importmap">{"imports":{"remotePkg":"https://cdn.example/pkg.js"}}</script>' +
        '<script type="module">import { go } from "remotePkg"; go(location.hash);</script>';
      const impRes = await api.analyze(remoteHtml, {
        z3: false,
        loadExternal: async (url) => {
          seenUrls.push(url);
          return url === 'https://cdn.example/pkg.js'
            ? 'export function go(v) { document.body.innerHTML = v; }'
            : null;
        },
      });
      assertEqual(impRes.partial, false, 'importmap remote load must not be partial');
      assertEqual(impRes.warnings.length, 0, 'importmap remote load must emit 0 warnings');
      assert(seenUrls.includes('https://cdn.example/pkg.js'),
        'loadExternal must receive the importmap-mapped URL, saw: ' + JSON.stringify(seenUrls));
      assert(impRes.taintFlows.length >= 1, 'importmap remote module must preserve taint flow');
    },
  },
  {
    name: 'design 26: Proxy MOP integrity/delete/Web/RegExp traps, well-known Symbols (replace/match/split/search/isConcatSpreadable/toStringTag), dynamic RegExp, CookieStore & URLPattern',
    async fn() {
      const api = require('../src/index.js');

      const cases = [
        ['proxy-usp-get', `
          const sp = new URLSearchParams({ a: location.hash });
          const p = new Proxy(sp, {});
          document.body.innerHTML = p.get('a');
        `],
        ['proxy-regexp-exec', `
          const r = /(.*)/;
          const p = new Proxy(r, {});
          document.body.innerHTML = p.exec(location.hash)[1];
        `],
        ['reflect-delete-dynamic-trap', `
          const p = new Proxy({}, { deleteProperty(t, k) { document.body.innerHTML = k; return true; } });
          Reflect.deleteProperty(p, location.hash);
        `],
        ['object-isExtensible-trap', `
          const p = new Proxy({}, { isExtensible(t) { document.body.innerHTML = location.hash; return true; } });
          Object.isExtensible(p);
        `],
        ['reflect-isExtensible-trap', `
          const p = new Proxy({}, { isExtensible(t) { document.body.innerHTML = location.hash; return true; } });
          Reflect.isExtensible(p);
        `],
        ['object-preventExtensions-trap', `
          const p = new Proxy({}, { preventExtensions(t) { document.body.innerHTML = location.hash; return false; } });
          Object.preventExtensions(p);
        `],
        ['reflect-preventExtensions-trap', `
          const p = new Proxy({}, { preventExtensions(t) { document.body.innerHTML = location.hash; return false; } });
          Reflect.preventExtensions(p);
        `],
        ['object-freeze-proxy-trap', `
          const p = new Proxy({}, { preventExtensions(t) { document.body.innerHTML = location.hash; return false; } });
          Object.freeze(p);
        `],
        ['object-seal-proxy-trap', `
          const p = new Proxy({}, { preventExtensions(t) { document.body.innerHTML = location.hash; return false; } });
          Object.seal(p);
        `],
        ['symbol-isConcatSpreadable-true', `
          const a = { 0: location.hash, length: 1, [Symbol.isConcatSpreadable]: true };
          document.body.innerHTML = [].concat(a)[0];
        `],
        ['symbol-isConcatSpreadable-false', `
          const a = [location.hash];
          a[Symbol.isConcatSpreadable] = false;
          document.body.innerHTML = [].concat(a)[0][0];
        `],
        ['symbol-toStringTag', `
          const o = { [Symbol.toStringTag]: location.hash };
          document.body.innerHTML = Object.prototype.toString.call(o);
        `],
        ['symbol-replace', `
          const r = { [Symbol.replace](s, rep) { return location.hash; } };
          document.body.innerHTML = 'ok'.replace(r, 'x');
        `],
        ['symbol-match', `
          const r = { [Symbol.match](s) { return [location.hash]; } };
          document.body.innerHTML = 'ok'.match(r)[0];
        `],
        ['symbol-split', `
          const r = { [Symbol.split](s) { return [location.hash]; } };
          document.body.innerHTML = 'ok'.split(r)[0];
        `],
        ['symbol-search', `
          const r = { [Symbol.search](s) { document.body.innerHTML = s; return 0; } };
          location.hash.search(r);
        `],
        ['headers-from-proxy-iterable', `
          const p = new Proxy([['x-a', location.hash]], {});
          const h = new Headers(p);
          document.body.innerHTML = h.get('x-a');
        `],
        ['usp-from-proxy-iterable', `
          const p = new Proxy([['a', location.hash]], {});
          const sp = new URLSearchParams(p);
          document.body.innerHTML = sp.get('a');
        `],
        ['regexp-escape-source', `
          const r = new RegExp(RegExp.escape(location.hash));
          document.body.innerHTML = r.source;
        `],
        ['url-pattern-exec', `
          const up = new URLPattern({ pathname: '/users/:id' });
          const m = up.exec(location.href);
          document.body.innerHTML = m.pathname.groups.id;
        `],
        ['url-pattern-test', `
          const up = new URLPattern({ pathname: '/a' });
          if (up.test(location.href)) document.body.innerHTML = location.hash;
        `],
        ['cookie-store-get', `
          cookieStore.get('sid').then(c => { document.body.innerHTML = c.value; });
        `],
        ['cookie-store-getAll', `
          cookieStore.getAll().then(list => { document.body.innerHTML = list[0].value; });
        `],
      ];
      for (const [label, code] of cases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }
    },
  },
  {
    name: 'design 27: csp-derive ES import & importmap script-src, Proxy descriptors/props, Object.prototype isPrototypeOf/propertyIsEnumerable, NavigationHistoryEntry & Intl',
    async fn() {
      const api = require('../src/index.js');
      const cspDerive = require('../consumers/csp-derive.js');

      const cases = [
        ['defineProperty-proxy-desc', `
          const o = {};
          const d = new Proxy({ value: location.hash, enumerable: true, configurable: true, writable: true }, {});
          Object.defineProperty(o, 'x', d);
          document.body.innerHTML = o.x;
        `],
        ['defineProperty-proxy-desc-trap', `
          const o = {};
          const d = new Proxy({}, {
            get(t, k) {
              if (k === 'value') return location.hash;
              if (k === 'enumerable' || k === 'configurable' || k === 'writable') return true;
            },
          });
          Object.defineProperty(o, 'x', d);
          document.body.innerHTML = o.x;
        `],
        ['defineProperties-proxy-props', `
          const o = {};
          const ps = new Proxy({ x: { value: location.hash, enumerable: true } }, {});
          Object.defineProperties(o, ps);
          document.body.innerHTML = o.x;
        `],
        ['object-create-proxy-props', `
          const ps = new Proxy({ x: { value: location.hash, enumerable: true } }, {});
          const o = Object.create(null, ps);
          document.body.innerHTML = o.x;
        `],
        ['isPrototypeOf-proxy-trap', `
          const p = new Proxy({}, { getPrototypeOf(t) { document.body.innerHTML = location.hash; return Object.prototype; } });
          Object.prototype.isPrototypeOf(p);
        `],
        ['propertyIsEnumerable-proxy', `
          const p = new Proxy({}, { getOwnPropertyDescriptor(t, k) { document.body.innerHTML = k; return { enumerable: true, configurable: true }; } });
          p.propertyIsEnumerable(location.hash);
        `],
        ['navigation-currentEntry-url', `
          document.body.innerHTML = navigation.currentEntry.url;
        `],
        ['intl-listFormat', `
          const lf = new Intl.ListFormat('en');
          document.body.innerHTML = lf.format([location.hash, 'ok']);
        `],
        ['intl-segmenter', `
          const seg = new Intl.Segmenter('en');
          for (const s of seg.segment(location.hash)) document.body.innerHTML = s.segment;
        `],
        ['intl-typeof', `
          if (typeof Intl === 'object') document.body.innerHTML = location.hash;
        `],
      ];
      for (const [label, code] of cases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }

      // csp-derive must include external ES imports and importmap-resolved remote URLs in script-src.
      const cspImp = await cspDerive.derive(
        '<script type="importmap">{"imports":{"m":"https://cdn.example/m.js"}}</script>' +
        '<script type="module">import "m";</script>'
      );
      assert(cspImp['script-src'].includes('https://cdn.example'),
        'csp-derive must include importmap remote origin in script-src: ' + JSON.stringify(cspImp['script-src']));

      const cspEsm = await cspDerive.derive(
        '<script type="module">import "https://esm.example/lib.js";</script>'
      );
      assert(cspEsm['script-src'].includes('https://esm.example'),
        'csp-derive must include static external ES import origin in script-src: ' + JSON.stringify(cspEsm['script-src']));
    },
  },
  {
    name: 'design 28: Array.prototype.lastIndexOf, Error.isError, Map/WeakMap getOrInsert/getOrInsertComputed & HTML link modulepreload/preload CSP',
    async fn() {
      const api = require('../src/index.js');
      const cspDerive = require('../consumers/csp-derive.js');

      const positiveCases = [
        ['array-lastIndexOf-true', `
          const a = ['x', 'y', 'x'];
          if (a.lastIndexOf('x') === 2) document.body.innerHTML = location.hash;
        `],
        ['array-lastIndexOf-fromIndex', `
          const a = ['x', 'y', 'x'];
          if (a.lastIndexOf('x', 1) === 0) document.body.innerHTML = location.hash;
        `],
        ['array-lastIndexOf-proxy', `
          const p = new Proxy(['x', 'y', 'x'], {});
          if (p.lastIndexOf('x') === 2) document.body.innerHTML = location.hash;
        `],
        ['error-isError-true', `
          if (Error.isError(new TypeError('bad'))) document.body.innerHTML = location.hash;
        `],
        ['map-getOrInsert-taint', `
          const m = new Map();
          const v = m.getOrInsert('k', location.hash);
          document.body.innerHTML = v;
        `],
        ['map-getOrInsertComputed-taint', `
          const m = new Map();
          const v = m.getOrInsertComputed('k', () => location.hash);
          document.body.innerHTML = v;
        `],
        ['map-getOrInsertComputed-persisted', `
          const m = new Map();
          m.getOrInsertComputed('k', () => location.hash);
          document.body.innerHTML = m.get('k');
        `],
        ['weakmap-getOrInsertComputed-taint', `
          const k = {};
          const wm = new WeakMap();
          const v = wm.getOrInsertComputed(k, () => location.hash);
          document.body.innerHTML = v;
        `],
      ];
      for (const [label, code] of positiveCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }

      const deadBranchCases = [
        ['array-lastIndexOf-false-branch', `
          const a = ['x', 'y'];
          if (a.lastIndexOf('x') === 1) document.body.innerHTML = location.hash;
        `],
        ['error-isError-plain-object-false', `
          if (Error.isError({})) document.body.innerHTML = location.hash;
        `],
        ['error-isError-proxy-false', `
          if (Error.isError(new Proxy(new Error('e'), {}))) document.body.innerHTML = location.hash;
        `],
        ['map-getOrInsertComputed-existing-skips-cb', `
          const m = new Map([['k', 'safe']]);
          const v = m.getOrInsertComputed('k', () => location.hash);
          document.body.innerHTML = v;
        `],
      ];
      for (const [label, code] of deadBranchCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assertEqual(res.taintFlows.length, 0, label + ' must prune dead/safe path with 0 flows');
      }

      // HTML <link rel="modulepreload"> and <link rel="preload" as="fetch|worker|audio"> CSP directives.
      const cspLink = await cspDerive.derive(
        '<link rel="modulepreload" href="https://mod.example/a.js">' +
        '<link rel="preload" as="fetch" href="https://api.example/d.json">' +
        '<link rel="preload" as="worker" href="https://wrk.example/w.js">' +
        '<link rel="preload" as="audio" href="https://med.example/s.mp3">'
      );
      assert(cspLink['script-src'].includes('https://mod.example'),
        'modulepreload must populate script-src: ' + JSON.stringify(cspLink['script-src']));
      assert(cspLink['connect-src'].includes('https://api.example'),
        'preload as=fetch must populate connect-src: ' + JSON.stringify(cspLink['connect-src']));
      assert(cspLink['worker-src'].includes('https://wrk.example'),
        'preload as=worker must populate worker-src: ' + JSON.stringify(cspLink['worker-src']));
      assert(cspLink['media-src'].includes('https://med.example'),
        'preload as=audio must populate media-src: ' + JSON.stringify(cspLink['media-src']));
    },
  },
  {
    name: 'design 29: Blob/File/Response bytes & arrayBuffer, HTMLInputElement/DataTransfer FileList, Array defineProperty, JSON.stringify PropertyList & TextEncoder.encodeInto',
    async fn() {
      const api = require('../src/index.js');

      const positiveCases = [
        ['blob-bytes-tainted', 'url', `
          const b = new Blob([location.hash]);
          b.bytes().then(u8 => { document.body.innerHTML = new TextDecoder().decode(u8); });
        `],
        ['file-bytes-tainted', 'url', `
          const f = new File([location.hash], 'a.txt');
          f.bytes().then(u8 => { document.body.innerHTML = new TextDecoder().decode(u8); });
        `],
        ['blob-arrayBuffer-preserves-source-label', 'url', `
          const b = new Blob([location.hash]);
          b.arrayBuffer().then(ab => { document.body.innerHTML = new TextDecoder().decode(ab); });
        `],
        ['input-files-bytes', 'file', `
          const inp = document.querySelector('input');
          inp.files[0].bytes().then(u8 => { document.body.innerHTML = new TextDecoder().decode(u8); });
        `],
        ['drop-files-bytes', 'file', `
          document.addEventListener('drop', e => {
            e.dataTransfer.files[0].bytes().then(u8 => { document.body.innerHTML = new TextDecoder().decode(u8); });
          });
        `],
        ['fetch-response-bytes', 'network', `
          fetch('https://api.example/d').then(r => r.bytes()).then(u8 => {
            document.body.innerHTML = new TextDecoder().decode(u8);
          });
        `],
        ['defineProperty-array-index-grows-length', 'url', `
          const a = [];
          Object.defineProperty(a, '0', { value: location.hash, enumerable: true, writable: true, configurable: true });
          document.body.innerHTML = a.join('');
        `],
        ['reflect-defineProperty-array-index', 'url', `
          const a = [];
          Reflect.defineProperty(a, '0', { value: location.hash });
          document.body.innerHTML = a.join('');
        `],
        ['json-stringify-replacer-array-selected', 'url', `
          document.body.innerHTML = JSON.stringify({ a: location.hash, b: 'safe' }, ['a']);
        `],
        ['json-stringify-replacer-array-dynamic-sound', 'url', `
          const k = location.search;
          document.body.innerHTML = JSON.stringify({ a: location.hash, b: 'safe' }, [k]);
        `],
        ['textEncoder-encodeInto-u8', 'url', `
          const buf = new Uint8Array(64);
          new TextEncoder().encodeInto(location.hash, buf);
          document.body.innerHTML = new TextDecoder().decode(buf);
        `],
        ['textEncoder-encodeInto-backing-ab', 'url', `
          const ab = new ArrayBuffer(64);
          const buf = new Uint8Array(ab);
          new TextEncoder().encodeInto(location.hash, buf);
          document.body.innerHTML = new TextDecoder().decode(ab);
        `],
        ['blob-from-encodeInto-u8', 'url', `
          const buf = new Uint8Array(64);
          new TextEncoder().encodeInto(location.hash, buf);
          new Blob([buf]).text().then(t => { document.body.innerHTML = t; });
        `],
      ];
      for (const [label, wantSrc, code] of positiveCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
        const gotLabels = res.taintFlows.flatMap(f => f.source.map(s => s.label));
        assert(gotLabels.includes(wantSrc),
          label + ' must carry source label ' + wantSrc + ', got ' + JSON.stringify(gotLabels));
      }

      const safeCases = [
        ['blob-safe-arrayBuffer', `
          new Blob(['safe']).arrayBuffer().then(ab => { document.body.innerHTML = new TextDecoder().decode(ab); });
        `],
        ['blob-safe-bytes', `
          new Blob(['safe']).bytes().then(u8 => { document.body.innerHTML = new TextDecoder().decode(u8); });
        `],
        ['static-data-response-bytes', `
          fetch('data:text/plain,hello').then(r => r.bytes()).then(u8 => { document.body.innerHTML = new TextDecoder().decode(u8); });
        `],
        ['defineProperty-array-length-truncates', `
          const a = [location.hash];
          Object.defineProperty(a, 'length', { value: 0 });
          document.body.innerHTML = a.join('');
        `],
        ['defineProperty-array-length-string-truncates', `
          const a = [location.hash];
          Object.defineProperty(a, 'length', { value: '0' });
          document.body.innerHTML = a.join('');
        `],
        ['json-stringify-replacer-array-excludes', `
          document.body.innerHTML = JSON.stringify({ a: location.hash, b: 'safe' }, ['b']);
        `],
        ['json-stringify-replacer-array-nested', `
          document.body.innerHTML = JSON.stringify({ nested: { a: location.hash, b: 'safe' } }, ['nested', 'b']);
        `],
        ['json-stringify-replacer-array-of-objects', `
          document.body.innerHTML = JSON.stringify([{ a: location.hash, b: 'safe' }], ['b']);
        `],
        ['json-stringify-replacer-array-proxy-target', `
          const p = new Proxy({ a: location.hash, b: 'safe' }, { get(t, k) { return t[k]; } });
          document.body.innerHTML = JSON.stringify(p, ['b']);
        `],
        ['json-stringify-replacer-array-proxy-list', `
          document.body.innerHTML = JSON.stringify({ a: location.hash, b: 'safe' }, new Proxy(['b'], {}));
        `],
        ['json-stringify-replacer-array-concrete-fold', `
          const s = JSON.stringify({ a: 'x', b: 'safe' }, ['b']);
          if (s !== '{"b":"safe"}') document.body.innerHTML = location.hash;
        `],
        ['json-stringify-nonEnum-and-symbol-excluded', `
          const sym = Symbol('s');
          const o = { [sym]: location.hash, b: 'safe' };
          Object.defineProperty(o, 'a', { value: location.hash, enumerable: false });
          document.body.innerHTML = JSON.stringify(o);
        `],
        ['textEncoder-encodeInto-safe-and-counts', `
          const buf = new Uint8Array(4);
          const res = new TextEncoder().encodeInto('hello', buf);
          document.body.innerHTML = new TextDecoder().decode(buf);
          if (res.read !== 4 || res.written !== 4) document.body.innerHTML = location.hash;
        `],
      ];
      for (const [label, code] of safeCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assertEqual(res.taintFlows.length, 0, label + ' must report 0 flows');
      }
    },
  },
  {
    name: 'design 30: Blob/Headers fetch-trace snapshots, Stage A/C EditTree compose, Reflect.construct newTarget, Cache/ReadableStream & lastIndexOf SMT/allowlist',
    async fn() {
      const api = require('../src/index.js');
      const dc = require('../consumers/dom-convert.js');
      const ft = require('../consumers/fetch-trace.js');
      const tr = require('../consumers/taint-report.js');

      // 1. Blob body snapshot projection & branched Headers entry merging in fetch-trace.
      const blobSites = await ft.trace(
        'fetch("https://api.example/u", { method: "POST", body: new Blob([JSON.stringify({ a: 1 })], { type: "application/json" }) });',
        { z3: false }
      );
      assertEqual(blobSites.length, 1, 'fetch-trace must find Blob POST call');
      assertEqual(blobSites[0].body, '{"a":1}', 'fetch-trace must extract concrete Blob body via ValueView.blobContent');

      const hdrSites = await ft.trace(
        'const h = new Headers(); if (location.hash) h.set("X-A", "1"); else h.set("X-B", "2"); fetch("https://api.example/u", { headers: h });',
        { z3: false }
      );
      assertEqual(hdrSites.length, 1, 'fetch-trace must merge branched fetch call');
      assert(hdrSites[0].headers && hdrSites[0].headers['X-A'] === '1' && hdrSites[0].headers['X-B'] === '2',
        'branched Headers entries must merge without dropping either branch: ' + JSON.stringify(hdrSites[0].headers));

      // 2. dom-convert Stage C innerHTML nested inside all Stage A security wrapper rewrites.
      const nestedCases = [
        ['assign-nested-innerHTML', 'const a = document.createElement("a"); a.href = (document.body.innerHTML = "<b>x</b>", location.search);'],
        ['nav-call-nested-innerHTML', 'location.assign((document.body.innerHTML = "<b>x</b>", location.search));'],
        ['setattr-nested-innerHTML', 'const a = document.createElement("a"); a.setAttribute("href", (document.body.innerHTML = "<b>x</b>", location.search));'],
        ['dyn-setattr-nested-innerHTML', 'const a = document.createElement("a"); const k = location.search ? "href" : "title"; a.setAttribute(k, (document.body.innerHTML = "<b>x</b>", location.hash));'],
        ['style-setattr-nested-innerHTML', 'const d = document.createElement("div"); d.setAttribute("style", (document.body.innerHTML = "<b>x</b>", "color:red"));'],
      ];
      for (const [label, code] of nestedCases) {
        const trace = await api.analyze({ 'a.js': code }, { z3: false });
        const out = dc.convertJsFileDetailed(code, trace, 'a.js');
        assert(!/\.innerHTML\s*=/.test(out.code), label + ' must compose inner innerHTML rewrite without leaving raw innerHTML');
        assert(/createElement\(['"]b['"]\)/.test(out.code), label + ' must preserve composed DOM creation');
        assert(!out.diagnostics.some(d => d.code === 'nested-in-rewritten-code'),
          label + ' must not downgrade inner edit to nested-in-rewritten-code');
      }

      // 3. Reflect.construct(target, args, newTarget) prototype & classChain (`instanceof`).
      const rcPos = [
        ['rc-class-B-proto', 'class A { constructor(x) { this.x = x; } } class B { getX() { return this.x; } } const o = Reflect.construct(A, [location.hash], B); if (o instanceof B) document.body.innerHTML = o.getX();'],
        ['rc-fn-B-newTarget', 'class A { constructor(x) { if (new.target === B) this.x = x; } } function B() {} const o = Reflect.construct(A, [location.hash], B); if (o instanceof B) document.body.innerHTML = o.x;'],
        ['rc-fn-A-class-B', 'function A(x) { this.x = x; } class B {} const o = Reflect.construct(A, [location.hash], B); if (o instanceof B) document.body.innerHTML = o.x;'],
      ];
      for (const [label, code] of rcPos) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }
      const rcNeg = [
        ['rc-not-instanceof-A', 'class A { constructor(x) { this.x = x; } } class B {} const o = Reflect.construct(A, [location.hash], B); if (o instanceof A) document.body.innerHTML = o.x;'],
        ['rc-fn-B-not-instanceof-A', 'class A { constructor(x) { this.x = x; } } function B() {} const o = Reflect.construct(A, [location.hash], B); if (o instanceof A) document.body.innerHTML = o.x;'],
      ];
      for (const [label, code] of rcNeg) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.taintFlows.length, 0, label + ' must fold false instanceof branch');
      }

      // 4. CacheStorage / Cache and ReadableStream reader / pipeThrough / for-await.
      const webApiCases = [
        ['caches-match', 'caches.match("/api").then(r => r.text()).then(t => { document.body.innerHTML = t; });'],
        ['caches-open-match', 'caches.open("v1").then(c => c.match("/api")).then(r => r.text()).then(t => { document.body.innerHTML = t; });'],
        ['stream-getReader-read', 'fetch("/api").then(r => r.body.getReader().read()).then(ch => { document.body.innerHTML = new TextDecoder().decode(ch.value); });'],
        ['stream-pipeThrough', 'fetch("/api").then(r => r.body.pipeThrough(new TextDecoderStream()).getReader().read()).then(ch => { document.body.innerHTML = ch.value; });'],
        ['stream-for-await', 'async function run() { const r = await fetch("/api"); for await (const ch of r.body) { document.body.innerHTML = new TextDecoder().decode(ch); } } run();'],
      ];
      for (const [label, code] of webApiCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assert(res.taintFlows.length >= 1, label + ' must propagate taint');
      }

      // 5. Array.prototype.lastIndexOf allowlist refinement & String.prototype.lastIndexOf SMT presence.
      for (const [label, code] of [
        ['arr-lastIndexOf-neq', 'const x = location.hash; if (["home", "about"].lastIndexOf(x) !== -1) document.body.innerHTML = x;'],
        ['arr-lastIndexOf-ge', 'const x = location.hash; if (["home", "about"].lastIndexOf(x) >= 0) document.body.innerHTML = x;'],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.taintFlows.length, 0, label + ' must refine allowlist to 0 flows');
      }

      const lioRep = await tr.analyze(
        'const x = location.hash; if (x.lastIndexOf("<") === -1) { document.body.innerHTML = "<div>" + x + "</div>"; }',
        { z3: true }
      );
      assertEqual(lioRep.flows.length, 1, 'lastIndexOf("<") === -1 reaches sink');
      assert(lioRep.flows[0].pathFormula && lioRep.flows[0].pathFormula.expr.includes('str.contains'),
        'lastIndexOf("<") === -1 must lower to str.contains pathFormula');
      assertEqual(lioRep.flows[0].poc && lioRep.flows[0].poc.verdict, 'unsolvable',
        'lastIndexOf("<") === -1 inside <div> must be proved unsolvable by Z3');

      const lioPos = await api.analyze(
        'const x = location.hash; if (x.lastIndexOf("a") === 2) { document.body.innerHTML = x; }',
        { z3: true }
      );
      assertEqual(lioPos.taintFlows.length, 1, 'non-presence lastIndexOf("a") === 2 must stay soundly opaque');
    },
  },
  {
    name: 'design 31: String.replace named capture groups, URLSearchParams.size, DOM attr/dataset delete+sync, ArrayBuffer cross-view aliasing/DataView/setFromBase64 & html-markup AST scope',
    async fn() {
      const api = require('../src/index.js');
      const dc = require('../consumers/dom-convert.js');

      // 1. String.prototype.replace / replaceAll exact callback arity & named capture `groups`.
      for (const [label, code, want] of [
        ['replace-named-group', 'const s = location.hash.replace(/(?<v>.+)/, (m, p1, off, str, groups) => groups.v); document.body.innerHTML = s;', 1],
        ['replace-named-digits-safe', 'let out = ""; location.hash.replace(/(?<n>\\d+)/, (m, p1, off, str, groups) => { out = groups.n; return ""; }); document.body.innerHTML = out;', 0],
        ['replaceAll-named-group', 'const s = location.hash.replaceAll(/(?<k>[^=]+)=(?<v>[^&]+)/g, (m, k, v, off, str, groups) => groups.v); document.body.innerHTML = s;', 1],
        ['replace-zero-captures-str', 'const s = location.hash.replace(/foo/, (m, off, str) => str); document.body.innerHTML = s;', 1],
        ['replace-2-captures-offset-safe', 'let out = ""; location.hash.replace(/(a)(b)/, (m, p1, p2, off, str) => { out = String(off); return ""; }); document.body.innerHTML = out;', 0],
        ['replace-2-captures-p1-safe', 'let a = ""; location.hash.replace(/(\\d+)(.+)/, (m, p1, p2) => { a = p1; return ""; }); document.body.innerHTML = a;', 0],
        ['replace-2-captures-p2-unsafe', 'let b = ""; location.hash.replace(/(\\d+)(.+)/, (m, p1, p2) => { b = p2; return ""; }); document.body.innerHTML = b;', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }

      // 2. URLSearchParams.size across ctor, URL.searchParams, append, set, delete.
      for (const [label, code, want] of [
        ['usp-ctor-size', 'const p = new URLSearchParams({ a: "1", b: "2" }); if (p.size !== 2) document.body.innerHTML = location.hash;', 0],
        ['usp-mutations-size', 'const p = new URLSearchParams("a=1"); p.append("b", "2"); p.set("c", "3"); p.delete("a"); if (p.size !== 2) document.body.innerHTML = location.hash;', 0],
        ['usp-dup-keys-size', 'const p = new URLSearchParams("a=1&a=2"); if (p.size !== 2) document.body.innerHTML = location.hash;', 0],
        ['url-searchParams-size', 'const u = new URL("https://example.com/?x=1&y=2"); if (u.searchParams.size !== 2) document.body.innerHTML = location.hash;', 0],
        ['usp-tainted-size', 'const p = new URLSearchParams(location.search); if (p.size !== 2) document.body.innerHTML = location.hash;', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }

      // 3. DOM removeAttribute / delete dataset / bidirectional sync / HTML case-insensitivity.
      for (const [label, code, want] of [
        ['removeAttr-clears-getAttr', 'const d = document.createElement("div"); d.setAttribute("data-x", location.hash); d.removeAttribute("data-x"); document.body.innerHTML = d.getAttribute("data-x") || "";', 0],
        ['removeAttr-clears-dataset', 'const d = document.createElement("div"); d.dataset.x = location.hash; d.removeAttribute("data-x"); document.body.innerHTML = d.dataset.x || "";', 0],
        ['delete-dataset-clears-dataset', 'const d = document.createElement("div"); d.dataset.x = location.hash; delete d.dataset.x; document.body.innerHTML = d.dataset.x || "";', 0],
        ['delete-dataset-clears-getAttr', 'const d = document.createElement("div"); d.setAttribute("data-x", location.hash); delete d.dataset.x; document.body.innerHTML = d.getAttribute("data-x") || "";', 0],
        ['delete-dataset-bracket', 'const d = document.createElement("div"); d.setAttribute("data-foo-bar", location.hash); delete d.dataset["fooBar"]; document.body.innerHTML = d.getAttribute("data-foo-bar") || "";', 0],
        ['setAttr-overwrites-dataset', 'const d = document.createElement("div"); d.dataset.x = location.hash; d.setAttribute("data-x", "safe"); document.body.innerHTML = d.dataset.x;', 0],
        ['dataset-overwrites-setAttr', 'const d = document.createElement("div"); d.setAttribute("data-x", location.hash); d.dataset.x = "safe"; document.body.innerHTML = d.getAttribute("data-x");', 0],
        ['case-insensitive-attr-remove', 'const d = document.createElement("div"); d.setAttribute("DATA-X", location.hash); d.removeAttribute("data-x"); document.body.innerHTML = d.getAttribute("Data-X") || "";', 0],
        ['attr-to-dataset-flows', 'const d = document.createElement("div"); d.setAttribute("data-x", location.hash); document.body.innerHTML = d.dataset.x;', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }

      // 4. Binary buffer / ArrayBuffer cross-view aliasing, DataView, & ES2025 setFromBase64/setFromHex.
      for (const [label, code, want] of [
        ['setFromBase64-decode', 'const u = new Uint8Array(32); u.setFromBase64(location.hash); document.body.innerHTML = new TextDecoder().decode(u);', 1],
        ['setFromHex-decode', 'const u = new Uint8Array(32); u.setFromHex(location.hash); document.body.innerHTML = new TextDecoder().decode(u);', 1],
        ['setFromBase64-toBase64', 'const u = new Uint8Array(32); u.setFromBase64(location.hash); document.body.innerHTML = u.toBase64();', 1],
        ['dataview-set-decode', 'const ab = new ArrayBuffer(8); new DataView(ab).setUint8(0, location.hash.charCodeAt(0)); document.body.innerHTML = new TextDecoder().decode(ab);', 1],
        ['dataview-set-get', 'const ab = new ArrayBuffer(8); const dv = new DataView(ab); dv.setUint8(0, location.hash.charCodeAt(0)); document.body.innerHTML = String.fromCharCode(dv.getUint8(0));', 1],
        ['ta-index-to-ab-decode', 'const ab = new ArrayBuffer(8); const u = new Uint8Array(ab); u[0] = location.hash.charCodeAt(0); document.body.innerHTML = new TextDecoder().decode(ab);', 1],
        ['ta-set-to-ab-decode', 'const ab = new ArrayBuffer(8); const u = new Uint8Array(ab); u.set([location.hash.charCodeAt(0)]); document.body.innerHTML = new TextDecoder().decode(ab);', 1],
        ['ta-fill-to-ab-decode', 'const ab = new ArrayBuffer(8); const u = new Uint8Array(ab); u.fill(location.hash.charCodeAt(0)); document.body.innerHTML = new TextDecoder().decode(ab);', 1],
        ['cross-view-u1-to-u2', 'const ab = new ArrayBuffer(8); const u1 = new Uint8Array(ab); const u2 = new Uint8Array(ab); u1[0] = location.hash.charCodeAt(0); document.body.innerHTML = String.fromCharCode(u2[0]);', 1],
        ['cross-view-overwrites-u2', 'const ab = new ArrayBuffer(8); const u1 = new Uint8Array(ab); const u2 = new Uint8Array(ab); u2[0] = 0; u1[0] = location.hash.charCodeAt(0); document.body.innerHTML = String.fromCharCode(u2[0]);', 1],
        ['single-view-clean-slot', 'const u = new Uint8Array(8); u[0] = location.hash.charCodeAt(0); u[1] = 65; document.body.innerHTML = String.fromCharCode(u[1]);', 0],
        ['ab-slice-preserves-taint', 'const ab = new ArrayBuffer(8); const u = new Uint8Array(ab); u[0] = location.hash.charCodeAt(0); document.body.innerHTML = new TextDecoder().decode(ab.slice(0));', 1],
        ['ta-ctor-array-to-buffer', 'const u = new Uint8Array([location.hash.charCodeAt(0)]); document.body.innerHTML = new TextDecoder().decode(u.buffer);', 1],
        ['safe-dataview-clean', 'const ab = new ArrayBuffer(8); new DataView(ab).setUint8(0, 65); document.body.innerHTML = new TextDecoder().decode(ab);', 0],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }

      // 5. html-markup.js inline-script AST scope analysis (no ReferenceError fallback to raw regex).
      const mStr = dc.convertHtmlMarkup(
        '<html><body><script>const msg = "el";</script><button onclick="alert(1)" onmouseover="alert(2)">Go</button></body></html>',
        'index.html', null
      );
      assert(mStr.handlers && /var el = document\.querySelector/.test(mStr.handlers.content),
        'string literal "el" in inline script must not falsely reserve identifier el');
      const mId = dc.convertHtmlMarkup(
        '<html><body><script>const el = 1;</script><button onclick="alert(1)" onmouseover="alert(2)">Go</button></body></html>',
        'index.html', null
      );
      assert(mId.handlers && /var __jsaEl = document\.querySelector/.test(mId.handlers.content),
        'real identifier el in inline script must still trigger __jsaEl renaming');
    },
  },
  {
    name: 'design 32: Declarative Shadow DOM & inert template CSP/dom-convert, meta refresh, manifest/srcset CSP, Object.toString/Arguments, ArrayBuffer.transfer, TypedArray copyWithin/with, & for-of IteratorClose',
    async fn() {
      const api = require('../src/index.js');
      const csp = require('../consumers/csp-derive.js');
      const dc = require('../consumers/dom-convert.js');

      // 1. Inert <template> vs live Declarative Shadow DOM in CSP & dom-convert.
      const inertCsp = await csp.derive(
        '<html><body><template><script>alert(1)</script><button onclick="x()">hi</button></template></body></html>',
        { z3: false }
      );
      assertEqual(inertCsp['report-unsafe-inline'], false, 'inert <template> must not trigger unsafe-inline in CSP');

      const dsdCsp = await csp.derive(
        '<html><body><div><template shadowrootmode="open"><script>alert(1)</script></template></div></body></html>',
        { z3: false }
      );
      assertEqual(dsdCsp['report-unsafe-inline'], true, 'declarative shadow root inline script must trigger unsafe-inline');

      const dsdConv = dc.convertHtmlMarkup(
        '<html><body><div id="host"><template shadowrootmode="open"><script>alert(1)</script><style>p{color:red}</style><img src=x onerror="alert(2)"><a href="javascript:alert(3)">x</a></template></div></body></html>',
        'index.html', null
      );
      assertEqual(dsdConv.extractedScripts.length, 1, 'DSD inline script must be extracted');
      assertEqual(dsdConv.extractedStyles.length, 1, 'DSD inline style must be extracted');
      assert(!/onerror|javascript:/i.test(dsdConv.html), 'DSD inline handler and javascript: URL must be stripped: ' + dsdConv.html);

      const inertConv = dc.convertHtmlMarkup(
        '<html><body><template><script>alert(1)</script><button onclick="x()">hi</button></template></body></html>',
        'index.html', null
      );
      assertEqual(inertConv.extractedScripts.length, 0, 'inert <template> script must remain untouched');

      // 2. <meta http-equiv="refresh"> defense-in-depth stripping in dom-convert (while HTML5 analyze keeps 0 flows).
      const metaConv = dc.convertHtmlMarkup(
        '<html><head><meta http-equiv="refresh" content="0;url=javascript:alert(1)"><meta http-equiv="refresh" content="5;url=https://example.com"></head><body></body></html>',
        'index.html', null
      );
      assert(!/javascript:/i.test(metaConv.html), 'dom-convert must strip javascript: meta refresh');
      assert(/https:\/\/example\.com/.test(metaConv.html), 'dom-convert must preserve benign https meta refresh');

      const metaTrace = await api.analyze(
        '<html><head><meta http-equiv="refresh" content="0;url=javascript:document.body.innerHTML=location.hash"></head><body></body></html>',
        { z3: false }
      );
      assertEqual(metaTrace.taintFlows.length, 0, 'HTML5 meta refresh javascript: does not execute in modern browsers');

      // 3. Static HTML CSP resources: picture/source srcset, link imagesrcset, preload document, manifest-src.
      const resCsp = await csp.derive(
        '<html><head><link rel="preload" as="image" imagesrcset="https://img1.example/a.webp 1x, https://img2.example/b.webp 2x">' +
        '<link rel="preload" as="document" href="https://doc.example/p.html">' +
        '<link rel="manifest" href="https://app.example/manifest.json"></head>' +
        '<body><picture><source srcset="https://pic.example/hero.avif 1x"><img src="https://fallback.example/hero.jpg"></picture></body></html>',
        { z3: false }
      );
      assert(resCsp['img-src'].includes('https://img1.example') &&
             resCsp['img-src'].includes('https://img2.example') &&
             resCsp['img-src'].includes('https://pic.example'),
        'link imagesrcset and picture source srcset must populate img-src');
      assert(resCsp['frame-src'].includes('https://doc.example'), 'link preload as=document must populate frame-src');
      assert(Array.isArray(resCsp['manifest-src']) && resCsp['manifest-src'].includes('https://app.example'),
        'link rel=manifest must populate manifest-src');
      assert(csp.format(resCsp).includes('manifest-src '), 'csp.format must include manifest-src');

      // 4. Object.prototype.toString tags, true Arguments cells, ArrayBuffer.transfer, TypedArray mutations, & for-of IteratorClose.
      for (const [label, code, want] of [
        ['toString-Uint8Array', 'if (Object.prototype.toString.call(new Uint8Array(1)) !== "[object Uint8Array]") document.body.innerHTML = location.hash;', 0],
        ['toString-Int32Array', 'if (Object.prototype.toString.call(new Int32Array(1)) !== "[object Int32Array]") document.body.innerHTML = location.hash;', 0],
        ['toString-ArrayBuffer', 'if (Object.prototype.toString.call(new ArrayBuffer(1)) !== "[object ArrayBuffer]") document.body.innerHTML = location.hash;', 0],
        ['toString-DataView', 'if (Object.prototype.toString.call(new DataView(new ArrayBuffer(1))) !== "[object DataView]") document.body.innerHTML = location.hash;', 0],
        ['toString-Promise', 'if (Object.prototype.toString.call(Promise.resolve(1)) !== "[object Promise]") document.body.innerHTML = location.hash;', 0],
        ['toString-Blob', 'if (Object.prototype.toString.call(new Blob([])) !== "[object Blob]") document.body.innerHTML = location.hash;', 0],
        ['toString-URL', 'if (Object.prototype.toString.call(new URL("https://example.com")) !== "[object URL]") document.body.innerHTML = location.hash;', 0],
        ['toString-Arguments', 'function f() { if (Object.prototype.toString.call(arguments) !== "[object Arguments]") document.body.innerHTML = location.hash; } f();', 0],
        ['isArray-Arguments-false', 'function f() { if (Array.isArray(arguments)) document.body.innerHTML = location.hash; } f();', 0],
        ['slice-call-Arguments', 'function f() { const a = Array.prototype.slice.call(arguments); document.body.innerHTML = a[0]; } f(location.hash);', 1],
        ['slice-call-TypedArray', 'const u = new Uint8Array([location.hash.charCodeAt(0)]); const a = Array.prototype.slice.call(u); document.body.innerHTML = String.fromCharCode(a[0]);', 1],
        ['ab-transfer-taint', 'const ab = new ArrayBuffer(8); new Uint8Array(ab)[0] = location.hash.charCodeAt(0); const ab2 = ab.transfer(); document.body.innerHTML = new TextDecoder().decode(ab2);', 1],
        ['ab-transfer-detaches', 'const ab = new ArrayBuffer(8); new Uint8Array(ab)[0] = location.hash.charCodeAt(0); ab.transfer(); if (!ab.detached || ab.byteLength !== 0) document.body.innerHTML = location.hash;', 0],
        ['ab-transferToFixedLength', 'const ab = new ArrayBuffer(8); new Uint8Array(ab)[0] = location.hash.charCodeAt(0); const ab2 = ab.transferToFixedLength(); document.body.innerHTML = new TextDecoder().decode(ab2);', 1],
        ['ta-copyWithin-taint', 'const u = new Uint8Array([location.hash.charCodeAt(0), 65]); u.copyWithin(1, 0, 1); document.body.innerHTML = String.fromCharCode(u[1]);', 1],
        ['ta-copyWithin-overwrite', 'const u = new Uint8Array([location.hash.charCodeAt(0), 65]); u.copyWithin(0, 1, 2); document.body.innerHTML = String.fromCharCode(u[0]);', 0],
        ['ta-with-taint', 'const u = new Uint8Array(4).with(0, location.hash.charCodeAt(0)); document.body.innerHTML = new TextDecoder().decode(u);', 1],
        ['ta-toReversed-taint', 'const u = new Uint8Array([location.hash.charCodeAt(0), 65]).toReversed(); document.body.innerHTML = String.fromCharCode(u[1]);', 1],
        ['for-of-break-return', 'let leaked = ""; const it = { [Symbol.iterator]() { return { next() { return { value: 1, done: false }; }, return() { leaked = location.hash; return { done: true }; } }; } }; for (const x of it) { break; } document.body.innerHTML = leaked;', 1],
        ['for-of-return-return', 'let leaked = ""; function f() { const it = { [Symbol.iterator]() { return { next() { return { value: 1, done: false }; }, return() { leaked = location.hash; return { done: true }; } }; } }; for (const x of it) { return 1; } } f(); document.body.innerHTML = leaked;', 1],
        ['for-of-throw-return', 'let leaked = ""; const it = { [Symbol.iterator]() { return { next() { return { value: 1, done: false }; }, return() { leaked = location.hash; return { done: true }; } }; } }; try { for (const x of it) { throw new Error("x"); } } catch (e) {} document.body.innerHTML = leaked;', 1],
        ['for-of-normal-no-return', 'let leaked = ""; let n = 0; const it = { [Symbol.iterator]() { return { next() { return n++ < 1 ? { value: 1, done: false } : { done: true }; }, return() { leaked = location.hash; return { done: true }; } }; } }; for (const x of it) {} document.body.innerHTML = leaked;', 0],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }
    },
  },
  {
    name: 'design 33: heap RegExp lastIndex/exec soundness, WebTransport CSP/fetch-trace, CookieStore delivery/cookieKey PoCs, URLSearchParams.toString facts, & empty-result string folding',
    async fn() {
      const api = require('../src/index.js');
      const csp = require('../consumers/csp-derive.js');
      const ft = require('../consumers/fetch-trace.js');
      const tr = require('../consumers/taint-report.js');

      // 1. Heap RegExp lastIndex mutation, flag properties, and exec taint soundness.
      // 2. URLSearchParams.toString() WHATWG form-urlencoded taint facts.
      // 3. Guaranteed-empty String.prototype repeat/slice/substring/substr folding.
      for (const [label, code, want] of [
        ['re-dyn-g-test-lastIndex', 'const r = new RegExp(window.name, "g"); r.test("abc"); if (r.lastIndex > 0) document.body.innerHTML = location.hash;', 1],
        ['re-dyn-i-test-lastIndex', 'const r = new RegExp(window.name, "i"); r.test("abc"); if (r.lastIndex > 0) document.body.innerHTML = location.hash;', 0],
        ['re-dyn-g-exec-lastIndex', 'const r = new RegExp(window.name, "g"); r.exec("abc"); if (r.lastIndex > 0) document.body.innerHTML = location.hash;', 1],
        ['re-dyn-g-match-resets', 'const r = new RegExp(window.name, "g"); r.lastIndex = 5; "abc".match(r); if (r.lastIndex !== 0) document.body.innerHTML = location.hash;', 0],
        ['re-dyn-y-match-advances', 'const r = new RegExp(window.name, "y"); "abc".match(r); if (r.lastIndex > 0) document.body.innerHTML = location.hash;', 1],
        ['re-dyn-y-replace-advances', 'const r = new RegExp(window.name, "y"); "abc".replace(r, "x"); if (r.lastIndex > 0) document.body.innerHTML = location.hash;', 1],
        ['re-dyn-exec-taint', 'const r = new RegExp(window.name); const m = r.exec(location.hash); document.body.innerHTML = m[1];', 1],
        ['re-dyn-flags-prop', 'const r = new RegExp(window.name, "gi"); if (!r.global || !r.ignoreCase || r.sticky) document.body.innerHTML = location.hash;', 0],
        ['usp-toString-html', 'document.body.innerHTML = new URLSearchParams({ a: location.hash }).toString();', 0],
        ['usp-toString-attr-dq', 'document.body.innerHTML = \'<div title="\' + new URLSearchParams({ a: location.hash }).toString() + \'"></div>\';', 0],
        ['usp-toString-attr-sq', 'document.body.innerHTML = "<div title=\'" + new URLSearchParams({ a: location.hash }).toString() + "\'></div>";', 0],
        ['usp-toString-url', 'location.href = new URLSearchParams({ a: location.hash }).toString();', 0],
        ['usp-toString-eval-still-vuln', 'eval(new URLSearchParams({ a: location.hash }).toString());', 1],
        ['usp-toString-script-still-vuln', 'const s = document.createElement("script"); s.textContent = new URLSearchParams({ a: location.hash }).toString();', 1],
        ['usp-toString-decode-still-vuln', 'document.body.innerHTML = decodeURIComponent(new URLSearchParams({ a: location.hash }).toString());', 1],
        ['usp-search-toString-html', 'document.body.innerHTML = new URLSearchParams(location.search).toString();', 0],
        ['str-repeat-0', 'document.body.innerHTML = location.hash.repeat(0);', 0],
        ['str-repeat-empty', 'document.body.innerHTML = location.hash.repeat();', 0],
        ['str-slice-0-0', 'document.body.innerHTML = location.hash.slice(0, 0);', 0],
        ['str-slice-5-2', 'document.body.innerHTML = location.hash.slice(5, 2);', 0],
        ['str-slice-neg-2-neg-5', 'document.body.innerHTML = location.hash.slice(-2, -5);', 0],
        ['str-slice-neg-5-0', 'document.body.innerHTML = location.hash.slice(-5, 0);', 0],
        ['str-slice-2-5-still-tainted', 'document.body.innerHTML = location.hash.slice(2, 5);', 1],
        ['str-substring-3-3', 'document.body.innerHTML = location.hash.substring(3, 3);', 0],
        ['str-substr-0', 'document.body.innerHTML = location.hash.substr(2, 0);', 0],
        ['str-substr-neg', 'document.body.innerHTML = location.hash.substr(2, -1);', 0],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }

      // 4. WebTransport CSP connect-src and fetch-trace network-request tracking.
      const wtCsp = await csp.derive('new WebTransport("https://wt.example/stream");', { z3: false });
      assert(wtCsp['connect-src'].includes('https://wt.example'), 'WebTransport must populate CSP connect-src');
      const wtFt = await ft.trace('new WebTransport("https://wt.example/stream");', { z3: false });
      assertEqual(wtFt.length, 1, 'fetch-trace must discover WebTransport site');
      assertEqual(wtFt[0].api, 'WebTransport', 'fetch-trace transport api must be WebTransport');
      assertEqual(wtFt[0].url, 'https://wt.example/stream', 'fetch-trace must capture WebTransport URL');

      // 5. CookieStore canonical `cookie` delivery, cookieKey attribution, and distinct per-cookie SMT symbols.
      const cs1 = await tr.synthesisePocs(await api.analyze('cookieStore.get("sid").then(c => { document.body.innerHTML = c.value; });'));
      assert(cs1.taintFlows[0].poc.reproducer.includes('document.cookie = "sid='),
        'cookieStore.get("sid") PoC must emit document.cookie for sid: ' + cs1.taintFlows[0].poc.reproducer);
      const cs2 = await tr.synthesisePocs(await api.analyze('cookieStore.get({ name: "tok" }).then(c => { document.body.innerHTML = c.value; });'));
      assert(cs2.taintFlows[0].poc.reproducer.includes('document.cookie = "tok='),
        'cookieStore.get({ name: "tok" }) PoC must emit document.cookie for tok: ' + cs2.taintFlows[0].poc.reproducer);
      const csDiff = await api.analyze('async function f() { const a = await cookieStore.get("a"); const b = await cookieStore.get("b"); if (a.value === "ok" && b.value === "bad") document.body.innerHTML = b.value; } f();');
      assertEqual(csDiff.taintFlows.length, 1, 'distinct cookies a and b must get distinct SMT symbols');
      const csSame = await api.analyze('async function f() { const a = await cookieStore.get("a"); const b = await cookieStore.get("a"); if (a.value === "ok" && b.value === "bad") document.body.innerHTML = b.value; } f();');
      assertEqual(csSame.taintFlows.length, 0, 'same cookie read twice must share SMT symbol and refute contradiction');
    },
  },
  {
    name: 'design 34: HeapCell.nonConfig & exact delete semantics, URL component mutation precision, padStart/padEnd no-op folding, NavigateEvent, CSS.escape/Worklet & Response.redirect',
    async fn() {
      const api = require('../src/index.js');
      const csp = require('../consumers/csp-derive.js');

      for (const [label, code, want] of [
        ['nonconfigurable-delete-rejected', 'const o = {}; Object.defineProperty(o, "x", { value: location.hash, configurable: false, writable: true }); delete o.x; document.body.innerHTML = o.x;', 1],
        ['nonconfigurable-default-delete-rejected', 'const o = {}; Object.defineProperty(o, "x", { value: location.hash }); delete o.x; document.body.innerHTML = o.x;', 1],
        ['configurable-true-delete-succeeds', 'const o = {}; Object.defineProperty(o, "x", { value: location.hash, configurable: true }); delete o.x; document.body.innerHTML = o.x;', 0],
        ['delete-frozen-returns-false', 'const o = Object.freeze({ x: 1 }); if (!delete o.x) document.body.innerHTML = location.hash;', 1],
        ['delete-nonconfig-returns-false', 'const o = {}; Object.defineProperty(o, "x", { value: 1 }); if (!delete o.x) document.body.innerHTML = location.hash;', 1],
        ['delete-normal-returns-true', 'const o = { x: 1 }; if (!delete o.x) document.body.innerHTML = location.hash;', 0],
        ['delete-proxy-trap-false', 'const p = new Proxy({}, { deleteProperty() { return false; } }); if (!delete p.x) document.body.innerHTML = location.hash;', 1],
        ['delete-proxy-trap-true', 'const p = new Proxy({}, { deleteProperty() { return true; } }); if (!delete p.x) document.body.innerHTML = location.hash;', 0],
        ['delete-strict-frozen-catch', '"use strict"; const o = Object.freeze({ x: 1 }); try { delete o.x; } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['delete-strict-nonconfig-catch', '"use strict"; const o = {}; Object.defineProperty(o, "x", { value: 1 }); try { delete o.x; } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['reflect-delete-nonconfig-false', 'const o = {}; Object.defineProperty(o, "x", { value: 1 }); if (Reflect.deleteProperty(o, "x")) document.body.innerHTML = location.hash;', 0],
        ['getOwnPropDesc-nonconfig-false', 'const o = {}; Object.defineProperty(o, "x", { value: 1 }); if (Object.getOwnPropertyDescriptor(o, "x").configurable) document.body.innerHTML = location.hash;', 0],
        ['defineProp-nonconfig-redefine-rejected', 'const o = {}; Object.defineProperty(o, "x", { value: location.hash, writable: false, configurable: false }); Object.defineProperty(o, "x", { value: "safe" }); document.body.innerHTML = o.x;', 1],
        ['url-mutate-pathname-safe-nav', 'const u = new URL("https://example.com/p"); u.pathname = location.hash; location.href = u.href;', 0],
        ['url-mutate-search-safe-script', 'const u = new URL("https://example.com/p"); u.search = location.hash; const s = document.createElement("script"); s.src = u.href;', 0],
        ['url-mutate-hash-safe-nav', 'const u = new URL("https://example.com/p"); u.hash = location.hash; location.href = u.href;', 0],
        ['url-mutate-hostname-safe-nav', 'const u = new URL("https://example.com/p"); u.hostname = location.hash; location.href = u.href;', 0],
        ['url-mutate-hostname-vuln-script', 'const u = new URL("https://example.com/p"); u.hostname = location.hash; const s = document.createElement("script"); s.src = u.href;', 1],
        ['url-mutate-protocol-vuln-nav', 'const u = new URL("https://example.com/p"); u.protocol = location.hash; location.href = u.href;', 1],
        ['url-mutate-concrete-pathname', 'const u = new URL("https://example.com/a"); u.pathname = "/b"; if (u.href !== "https://example.com/b") document.body.innerHTML = location.hash;', 0],
        ['padStart-noop-clean-str', 'document.body.innerHTML = "hello".padStart(3, location.hash);', 0],
        ['padEnd-noop-clean-str', 'document.body.innerHTML = "hello".padEnd(5, location.hash);', 0],
        ['padStart-empty-pad-noop', 'document.body.innerHTML = "hi".padStart(10, "");', 0],
        ['padStart-0-nonconcrete', 'const s = document.title; document.body.innerHTML = s.padStart(0, location.hash);', 0],
        ['padStart-tainted-adds', 'document.body.innerHTML = "hi".padStart(5, location.hash);', 1],
        ['navigation-navigate-event', 'navigation.addEventListener("navigate", e => { document.body.innerHTML = e.destination.url; });', 1],
        ['navigation-currententrychange', 'navigation.addEventListener("currententrychange", e => { document.body.innerHTML = e.from.url; });', 1],
        ['css-escape-cssText-safe', 'document.body.style.cssText = "content: " + CSS.escape(location.hash);', 0],
        ['css-escape-style-el-safe', 'const s = document.createElement("style"); s.textContent = "." + CSS.escape(location.hash) + " { color: red }";', 0],
        ['css-escape-html-VULN', 'document.body.innerHTML = CSS.escape(location.hash);', 1],
        ['css-escape-eval-VULN', 'eval(CSS.escape(location.hash));', 1],
        ['css-paintWorklet-sink', 'CSS.paintWorklet.addModule(location.hash);', 1],
        ['audioWorklet-sink', 'new AudioContext().audioWorklet.addModule(location.hash);', 1],
        ['response-redirect-sink', 'Response.redirect(location.hash);', 1],
        ['area-protocol-sink', 'const a = document.createElement("area"); a.protocol = location.hash;', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }

      const workletCsp = await csp.derive(
        'CSS.paintWorklet.addModule("https://worklet.example/p.js"); ' +
        'new AudioContext().audioWorklet.addModule("https://audio.example/w.js"); ' +
        'const u = new URL("https://api.example/v1"); u.pathname = "/u/" + location.hash; fetch(u);',
        { z3: false }
      );
      assert(workletCsp['script-src'].includes('https://worklet.example'), 'CSS.paintWorklet.addModule must populate script-src');
      assert(workletCsp['script-src'].includes('https://audio.example'), 'AudioContext.audioWorklet.addModule must populate script-src');
      assert(workletCsp['connect-src'].includes('https://api.example'), 'mutated URL fetch must retain static origin in connect-src');
    },
  },
  {
    name: 'design 35: HeapCell must/may presence & split-provenance lattice, web-pair/Proxy Map/Set iterables, WeakSet, charCodeAt @number, Object.is & Symbol.for/keyFor',
    async fn() {
      const api = require('../src/index.js');
      const D = require('../src/domain.js');

      // 1. Direct lattice-law checks for maybeAbsentFields, maybeAbsentEntries, and must-provenance splitSource.
      const emptyObj = Object.freeze({ kind: 'object', fields: Object.freeze(Object.create(null)), typeName: null, origin: null });
      const withK = Object.freeze({ kind: 'object', fields: Object.freeze({ k: D.concrete(1, 'number') }), typeName: null, origin: null });
      assertEqual(D.objectCellLeq(emptyObj, withK), false, 'absent field cell must NOT be <= must-present field cell');
      const joinedObj = D.joinObject(emptyObj, withK);
      assert(joinedObj.maybeAbsentFields && joinedObj.maybeAbsentFields.has('k'), 'joining absent and present field must mark k maybeAbsent');
      assertEqual(D.objectCellLeq(emptyObj, joinedObj), true, 'absent field cell <= joined may-present cell');
      assertEqual(D.objectCellLeq(withK, joinedObj), true, 'must-present field cell <= joined may-present cell');
      assertEqual(D.objectCellLeq(joinedObj, withK), false, 'may-present field cell must NOT be <= must-present cell');

      const emptyMap = Object.freeze({ kind: 'Map', fields: Object.freeze(Object.create(null)), typeName: 'Map', origin: null });
      const mapWithK = Object.freeze({ kind: 'Map', fields: Object.freeze(Object.create(null)), entries: Object.freeze({ 'string:k': D.concrete(1, 'number') }), typeName: 'Map', origin: null });
      assertEqual(D.objectCellLeq(emptyMap, mapWithK), false, 'empty Map must NOT be <= Map with must-present entry');
      const joinedMap = D.joinObject(emptyMap, mapWithK);
      assert(joinedMap.maybeAbsentEntries && joinedMap.maybeAbsentEntries.has('string:k'), 'joined Map must mark k maybeAbsentEntries');
      assertEqual(D.objectCellLeq(emptyMap, joinedMap), true, 'empty Map <= joined Map');
      assertEqual(D.objectCellLeq(mapWithK, joinedMap), true, 'must-present Map <= joined Map');

      const splitArr = Object.freeze({
        kind: 'Array',
        fields: Object.freeze({ length: D.opaque([], 'Number') }),
        meta: Object.freeze({ splitSource: D.opaque([], 'String'), splitSep: D.concrete('<', 'string') }),
        typeName: 'Array',
        origin: null,
      });
      const mutArr = D.cellDeleteMeta(splitArr, 'splitSource', 'splitSep');
      assertEqual(D.objectCellLeq(mutArr, splitArr), false, 'mutated split array must NOT be <= unmutated split array');
      assertEqual(D.objectCellLeq(splitArr, mutArr), true, 'unmutated split array <= mutated array');
      const joinedArr = D.joinObject(splitArr, mutArr);
      assertEqual(D.cellMeta(joinedArr, 'splitSource'), undefined, 'joining unmutated and mutated split array must drop splitSource');

      // 2. End-to-end soundness and precision assertions across all D49 features.
      for (const [label, code, want] of [
        ['map-cond-set-not-has', 'const m = new Map(); if (window.cond) m.set("k", 1); if (!m.has("k")) document.body.innerHTML = location.hash;', 1],
        ['map-cond-delete-not-has', 'const m = new Map([["k", 1]]); if (window.cond) m.delete("k"); if (!m.has("k")) document.body.innerHTML = location.hash;', 1],
        ['map-cond-clear-not-has', 'const m = new Map([["k", 1]]); if (window.cond) m.clear(); if (!m.has("k")) document.body.innerHTML = location.hash;', 1],
        ['map-cond-set-get-undef', 'const m = new Map(); if (window.cond) m.set("k", 1); if (m.get("k") === undefined) document.body.innerHTML = location.hash;', 1],
        ['map-getOrInsert-cond-set', 'const m = new Map(); if (window.cond) m.set("k", "safe"); document.body.innerHTML = m.getOrInsert("k", location.hash);', 1],
        ['weakmap-cond-set-not-has', 'const m = new WeakMap(); const k = {}; if (window.cond) m.set(k, 1); if (!m.has(k)) document.body.innerHTML = location.hash;', 1],
        ['weakset-cond-add-not-has', 'const ws = new WeakSet(); const k = {}; if (window.cond) ws.add(k); if (!ws.has(k)) document.body.innerHTML = location.hash;', 1],
        ['obj-cond-prop-not-in', 'const o = {}; if (window.cond) o.k = 1; if (!("k" in o)) document.body.innerHTML = location.hash;', 1],
        ['obj-cond-prop-eq-undef', 'const o = {}; if (window.cond) o.k = 1; if (o.k === undefined) document.body.innerHTML = location.hash;', 1],
        ['obj-cond-delete-not-in', 'const o = { k: 1 }; if (window.cond) delete o.k; if (!("k" in o)) document.body.innerHTML = location.hash;', 1],
        ['obj-cond-delete-eq-undef', 'const o = { k: 1 }; if (window.cond) delete o.k; if (o.k === undefined) document.body.innerHTML = location.hash;', 1],
        ['headers-cond-set-not-has', 'const h = new Headers(); if (window.cond) h.set("x", "1"); if (!h.has("x")) document.body.innerHTML = location.hash;', 1],
        ['usp-cond-set-not-has', 'const p = new URLSearchParams(); if (window.cond) p.set("a", "1"); if (!p.has("a")) document.body.innerHTML = location.hash;', 1],
        ['usp-dyn-set-get', 'const p = new URLSearchParams(); p.set(window.k, location.hash); document.body.innerHTML = p.get("foo");', 1],
        ['split-join-mutated-vuln', 'let s = location.hash.replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/>/g, "&gt;"); const p = s.split("<"); p[0] = location.hash; document.body.innerHTML = p.join("&lt;");', 1],
        ['split-join-unmutated-safe', 'let s = location.hash.replace(/&/g, "&amp;").replace(/"/g, "&quot;").replace(/>/g, "&gt;"); const p = s.split("<"); document.body.innerHTML = p.join("&lt;");', 0],
        ['new-map-usp', 'const m = new Map(new URLSearchParams({ a: location.hash })); document.body.innerHTML = m.get("a");', 1],
        ['new-map-headers', 'const m = new Map(new Headers([["x-a", location.hash]])); document.body.innerHTML = m.get("x-a");', 1],
        ['new-map-formdata', 'const fd = new FormData(); fd.append("a", location.hash); const m = new Map(fd); document.body.innerHTML = m.get("a");', 1],
        ['new-map-proxy-usp', 'const p = new Proxy(new URLSearchParams({ a: location.hash }), {}); const m = new Map(p); document.body.innerHTML = m.get("a");', 1],
        ['new-map-generator', 'function* g() { yield ["a", location.hash]; } const m = new Map(g()); document.body.innerHTML = m.get("a");', 1],
        ['new-map-set', 'const s = new Set([["a", location.hash]]); const m = new Map(s); document.body.innerHTML = m.get("a");', 1],
        ['iterator-from-usp', 'const arr = Iterator.from(new URLSearchParams({ a: location.hash })).toArray(); document.body.innerHTML = arr[0][1];', 1],
        ['charCodeAt-string-safe', 'document.body.innerHTML = String(location.hash.charCodeAt(0));', 0],
        ['codePointAt-string-safe', 'document.body.innerHTML = String(location.hash.codePointAt(0));', 0],
        ['fromCharCode-charCodeAt-vuln', 'document.body.innerHTML = String.fromCharCode(location.hash.charCodeAt(0));', 1],
        ['fromCodePoint-codePointAt-vuln', 'document.body.innerHTML = String.fromCodePoint(location.hash.codePointAt(0));', 1],
        ['object-is-nan-true', 'if (!Object.is(NaN, NaN)) document.body.innerHTML = location.hash;', 0],
        ['object-is-zero-sign-false', 'if (Object.is(+0, -0)) document.body.innerHTML = location.hash;', 0],
        ['object-is-smt-guard', 'const h = location.hash; if (Object.is(h, "ok")) { if (h !== "ok") document.body.innerHTML = h; }', 0],
        ['symbol-for-same', 'if (Symbol.for("k") !== Symbol.for("k")) document.body.innerHTML = location.hash;', 0],
        ['symbol-for-diff', 'if (Symbol.for("a") === Symbol.for("b")) document.body.innerHTML = location.hash;', 0],
        ['symbol-for-vs-wellknown', 'if (Symbol.for("iterator") === Symbol.iterator) document.body.innerHTML = location.hash;', 0],
        ['symbol-keyFor-registered', 'if (Symbol.keyFor(Symbol.for("abc")) !== "abc") document.body.innerHTML = location.hash;', 0],
        ['symbol-keyFor-wellknown', 'if (Symbol.keyFor(Symbol.iterator) !== undefined) document.body.innerHTML = location.hash;', 0],
        ['symbol-for-description', 'if (Symbol.for("xyz").description !== "xyz") document.body.innerHTML = location.hash;', 0],
        ['weakset-add-has-delete', 'const ws = new WeakSet(); const k = {}; const k2 = {}; ws.add(k); if (!ws.has(k) || ws.has(k2)) document.body.innerHTML = location.hash; ws.delete(k); if (ws.has(k)) document.body.innerHTML = location.hash;', 0],
        ['weakset-ctor-array', 'const k = {}; const ws = new WeakSet([k]); if (!ws.has(k)) document.body.innerHTML = location.hash;', 0],
        ['weakset-add-prim-throws', 'const ws = new WeakSet(); try { ws.add(1); } catch (e) { document.body.innerHTML = location.hash; }', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }
    },
  },
  {
    name: 'design 36: meta-refresh sink soundness, Symbol assign/spread/rest, Set.delete & dedup, Map.size & dynamic delete, TypedArray.from/of, Array.sort/toSorted & strPattern startsWith(pos)',
    async fn() {
      const api = require('../src/index.js');
      for (const [label, code, want] of [
        // 1. HTMLMetaElement.content (meta-refresh) soundness & precision.
        ['meta-refresh-vuln', 'const m = document.createElement("meta"); m.httpEquiv = "refresh"; m.content = "0;url=" + location.hash;', 1],
        ['meta-refresh-encoded-safe', 'const m = document.createElement("meta"); m.httpEquiv = "refresh"; m.content = "0;url=" + encodeURIComponent(location.hash);', 0],
        ['meta-refresh-https-prefix-safe', 'const m = document.createElement("meta"); m.httpEquiv = "refresh"; m.content = "0;url=https://example.com/" + location.hash;', 0],
        // 2. Enumerable own Symbol properties across Object.assign, spread, and rest destructuring.
        ['symbol-object-assign', 'const s = Symbol.for("k"); const a = { [s]: location.hash }; document.body.innerHTML = Object.assign({}, a)[s];', 1],
        ['symbol-object-spread', 'const s = Symbol.for("k"); const a = { [s]: location.hash }; document.body.innerHTML = ({ ...a })[s];', 1],
        ['symbol-object-rest', 'const s = Symbol.for("k"); const a = { x: 1, [s]: location.hash }; const { x, ...rest } = a; document.body.innerHTML = rest[s];', 1],
        // 3. Set.delete, Set dedup, and weak clear soundness.
        ['set-delete-removes', 'const s = new Set(["a"]); s.delete("a"); if (!s.has("a")) document.body.innerHTML = location.hash;', 1],
        ['set-delete-size', 'const s = new Set(["a", "b"]); s.delete("a"); if (s.size === 1) document.body.innerHTML = location.hash;', 1],
        ['set-delete-conditional', 'const s = new Set(["a"]); if (window.cond) s.delete("a"); if (!s.has("a")) document.body.innerHTML = location.hash;', 1],
        ['set-delete-nonexistent-false', 'const s = new Set(["a"]); if (s.delete("nope")) document.body.innerHTML = location.hash;', 0],
        ['set-delete-existing-true', 'const s = new Set(["a"]); if (!s.delete("a")) document.body.innerHTML = location.hash;', 0],
        ['set-delete-dynamic-sound', 'const s = new Set(["a"]); s.delete(window.k); if (!s.has("a")) document.body.innerHTML = location.hash;', 1],
        ['set-dedup-ctor', 'const s = new Set(["a", "a"]); if (s.size !== 1) document.body.innerHTML = location.hash;', 0],
        ['set-dedup-string', 'const s = new Set("aba"); if (s.size !== 2) document.body.innerHTML = location.hash;', 0],
        ['set-dedup-add', 'const s = new Set(["a"]); s.add("a"); if (s.size !== 1) document.body.innerHTML = location.hash;', 0],
        ['set-nonconcrete-size-sound', 'const s = new Set(["a", location.hash]); if (s.size === 1) document.body.innerHTML = location.hash;', 1],
        ['set-weak-clear-sound', 'const s1 = new Set(["a"]), s2 = new Set(["b"]); (window.c ? s1 : s2).clear(); if (!s1.has("a")) document.body.innerHTML = location.hash;', 1],
        // 4. Map.size precision, dynamic delete, opaque init, and weak clear soundness.
        ['map-size-empty', 'const m = new Map(); if (m.size !== 0) document.body.innerHTML = location.hash;', 0],
        ['map-size-set-two', 'const m = new Map(); m.set("a", 1); m.set("b", 2); if (m.size !== 2) document.body.innerHTML = location.hash;', 0],
        ['map-size-overwrite', 'const m = new Map(); m.set("a", 1); m.set("a", 2); if (m.size !== 1) document.body.innerHTML = location.hash;', 0],
        ['map-size-delete', 'const m = new Map([["a", 1], ["b", 2]]); m.delete("a"); if (m.size !== 1) document.body.innerHTML = location.hash;', 0],
        ['map-size-clear', 'const m = new Map([["a", 1]]); m.clear(); if (m.size !== 0) document.body.innerHTML = location.hash;', 0],
        ['map-size-cond-set-sound', 'const m = new Map(); if (window.cond) m.set("a", 1); if (m.size === 0) document.body.innerHTML = location.hash;', 1],
        ['map-delete-dynamic-sound', 'const m = new Map([["a", 1]]); m.delete(window.k); if (!m.has("a")) document.body.innerHTML = location.hash;', 1],
        ['map-opaque-init-sound', 'const m = new Map(window.unk); if (m.size > 0) document.body.innerHTML = location.hash;', 1],
        ['map-weak-clear-sound', 'const m1 = new Map([["a", 1]]), m2 = new Map([["b", 2]]); (window.c ? m1 : m2).clear(); if (!m1.has("a")) document.body.innerHTML = location.hash;', 1],
        // 5. TypedArray.from & TypedArray.of.
        ['uint8array-from-taint', 'const u = Uint8Array.from([location.hash.charCodeAt(0)]); document.body.innerHTML = new TextDecoder().decode(u);', 1],
        ['uint8array-of-taint', 'const u = Uint8Array.of(location.hash.charCodeAt(0)); document.body.innerHTML = new TextDecoder().decode(u);', 1],
        ['int16array-from-mapfn-taint', 'const u = Int16Array.from([location.hash], s => s.charCodeAt(0)); document.body.innerHTML = new TextDecoder().decode(u);', 1],
        // 6. Array.prototype.sort / toSorted concrete default UTF-16 lexicographic sort.
        ['array-sort-concrete', 'const a = ["b", "a"]; a.sort(); if (a[0] !== "a") document.body.innerHTML = location.hash;', 0],
        ['array-tosorted-concrete', 'const a = [10, 2, 1].toSorted(); if (a[1] !== 10) document.body.innerHTML = location.hash;', 0],
        // 7. strPattern startsWith concrete position argument.
        ['strpattern-startswith-pos-true', 'if (!("https://example.com/" + location.hash).startsWith("example.com", 8)) document.body.innerHTML = location.hash;', 0],
        ['strpattern-startswith-pos-false', 'if (("https://example.com/" + location.hash).startsWith("evil.com", 8)) document.body.innerHTML = location.hash;', 0],
        ['strpattern-startswith-pos-boundary-sound', 'if (("https://example.com/" + location.hash).startsWith("com/x", 16)) document.body.innerHTML = location.hash;', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }
    },
  },
  {
    name: 'design 37: RegExp match/exec/matchAll metadata & Iterator/sticky/non-global semantics, Iterator for-of/spread, split(sep,0), Array/TypedArray throws & numeric sort, nonEnumSymbols, normalize, Date.parse/UTC & BigInt.asUintN/asIntN',
    async fn() {
      const api = require('../src/index.js');
      for (const [label, code, want] of [
        // 1. RegExp match/exec/matchAll .index, .input, /d .indices, sticky /y, non-global throws, and Iterator protocol.
        ['match-concrete-index', 'const m = "abc".match(/b/); if (m.index !== 1) document.body.innerHTML = location.hash;', 0],
        ['match-concrete-input', 'const m = "abc".match(/b/); if (m.input !== "abc") document.body.innerHTML = location.hash;', 0],
        ['match-d-indices', 'const m = "abc".match(/(b)/d); if (m.indices[1][0] !== 1 || m.indices[1][1] !== 2) document.body.innerHTML = location.hash;', 0],
        ['match-d-indices-groups', 'const m = "abc".match(/(?<x>b)/d); if (m.indices.groups.x[0] !== 1 || m.indices.groups.x[1] !== 2) document.body.innerHTML = location.hash;', 0],
        ['match-symbolic-input-taint', 'const m = location.hash.match(/x=(.+)/); if (m) document.body.innerHTML = m.input;', 1],
        ['match-symbolic-index-nonneg', 'const m = location.hash.match(/x=(.+)/); if (m && m.index < 0) document.body.innerHTML = m[1];', 0],
        ['cookie-match-input-taint', 'const m = document.cookie.match(/sid=([^;]+)/); if (m) document.body.innerHTML = m.input;', 1],
        ['match-sticky-y-sound', 'const r = /a/y; r.lastIndex = 1; if ("ba".match(r)) document.body.innerHTML = location.hash;', 1],
        ['replace-sticky-y-sound', 'const r = /a/y; r.lastIndex = 1; if ("ba".replace(r, "X") === "bX") document.body.innerHTML = location.hash;', 1],
        ['replaceAll-nonglobal-throws', 'try { "x".replaceAll(/a/, "b"); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['matchAll-nonglobal-throws', 'try { "x".matchAll(/a/); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['matchAll-concrete-next', 'const it = "aba".matchAll(/a/g); const a = it.next().value; const b = it.next().value; if (a.index !== 0 || b.index !== 2 || !it.next().done) document.body.innerHTML = location.hash;', 0],
        ['matchAll-symbolic-next', 'const it = location.hash.matchAll(/x=(.+)/g); const n = it.next(); if (!n.done) document.body.innerHTML = n.value[1];', 1],
        ['matchAll-mutated-lastIndex-sound', 'const r = /a/g; r.lastIndex = 2; if ([..."aba".matchAll(r)].length === 1) document.body.innerHTML = location.hash;', 1],
        ['matchAll-post-test-lastIndex-sound', 'const r = /a/g; r.test("a"); if ([..."aba".matchAll(r)].length === 1) document.body.innerHTML = location.hash;', 1],
        // 2. Iterator cell for-of/custom-iterable soundness & array spread exactness/soundness.
        ['iterator-from-for-of', 'for (const x of Iterator.from(location.hash)) document.body.innerHTML = x;', 1],
        ['custom-iter-returning-values', 'const o = { [Symbol.iterator]() { return [location.hash].values(); } }; document.body.innerHTML = [...o][0];', 1],
        ['spread-concrete-string', 'const a = [..."abc"]; if (a.length !== 3 || a[1] !== "b") document.body.innerHTML = location.hash;', 0],
        ['spread-opaque-length-sound', 'const a = [...location.hash]; if (a.length > 1) document.body.innerHTML = location.hash;', 1],
        // 3. String.prototype.split(sep, 0) & String.prototype.normalize.
        ['split-limit-0-empty', 'const a = location.hash.split(",", 0); if (a.length > 0) document.body.innerHTML = location.hash;', 0],
        ['split-limit-0-safe-elem', 'const a = location.hash.split(",", 0); document.body.innerHTML = a[0];', 0],
        ['string-normalize-concrete', 'if ("\\u00e9".normalize("NFD").length !== 2) document.body.innerHTML = location.hash;', 0],
        ['string-normalize-invalid-throws', 'try { "a".normalize("BAD"); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        // 4. Array reduce/reduceRight/with throws & TypedArray numeric sort/with.
        ['array-reduce-empty-throws', 'try { [].reduce((a, b) => a + b); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['array-reduceRight-empty-throws', 'try { [].reduceRight((a, b) => a + b); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['array-with-oob-throws', 'try { [1].with(5, 9); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['typedarray-with-oob-throws', 'try { new Uint8Array([1]).with(5, 9); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['typedarray-sort-numeric', 'const u = new Uint8Array([10, 2, 1]); u.sort(); if (u[0] !== 1 || u[1] !== 2 || u[2] !== 10) document.body.innerHTML = location.hash;', 0],
        ['typedarray-toSorted-numeric', 'const u = new Uint8Array([10, 2, 1]).toSorted(); if (u[1] !== 2) document.body.innerHTML = location.hash;', 0],
        // 5. HeapCell.nonEnumSymbols, Date.parse/UTC, & BigInt.asUintN/asIntN.
        ['symbol-non-enum-assign', 'const s = Symbol.for("k"); const o = {}; Object.defineProperty(o, s, { value: location.hash, enumerable: false }); document.body.innerHTML = Object.assign({}, o)[s];', 0],
        ['symbol-non-enum-spread', 'const s = Symbol.for("k"); const o = {}; Object.defineProperty(o, s, { value: location.hash, enumerable: false }); document.body.innerHTML = ({ ...o })[s];', 0],
        ['symbol-non-enum-propIsEnum', 'const s = Symbol.for("k"); const o = {}; Object.defineProperty(o, s, { value: 1, enumerable: false }); if (o.propertyIsEnumerable(s)) document.body.innerHTML = location.hash;', 0],
        ['date-parse-concrete', 'if (Date.parse("1970-01-01T00:00:00.000Z") !== 0) document.body.innerHTML = location.hash;', 0],
        ['date-utc-concrete', 'if (Date.UTC(1970, 0, 1) !== 0) document.body.innerHTML = location.hash;', 0],
        ['bigint-asUintN-concrete', 'if (BigInt.asUintN(8, 257n) !== 1n) document.body.innerHTML = location.hash;', 0],
        ['bigint-asIntN-concrete', 'if (BigInt.asIntN(8, 255n) !== -1n) document.body.innerHTML = location.hash;', 0],
        ['bigint-asUintN-neg-throws', 'try { BigInt.asUintN(-1, 1n); } catch (e) { document.body.innerHTML = location.hash; }', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }
    },
  },
  {
    name: 'design 38: URLSearchParams sibling precision, 2-arg has/delete & ownerUrl sync, Headers/FormData dynamic delete & dupKeys getAll, for-in strings, and Object.keys/values/entries/getOwnPropertyNames',
    async fn() {
      const api = require('../src/index.js');
      for (const [label, code, want] of [
        // 1. URLSearchParams sibling precision, dynamic/empty keys, 2-arg has/delete, ownerUrl delete, & dupKeys getAll.
        ['usp-sibling-safe', 'const p = new URLSearchParams(); p.set("safe", "1"); p.set("evil", location.hash); document.body.innerHTML = p.get("safe");', 0],
        ['usp-missing-null', 'const p = new URLSearchParams(); p.set("evil", location.hash); document.body.innerHTML = p.get("missing") || "ok";', 0],
        ['usp-same-key-taint', 'const p = new URLSearchParams(); p.set("safe", "1"); p.set("evil", location.hash); document.body.innerHTML = p.get("evil");', 1],
        ['usp-dyn-set-get', 'const p = new URLSearchParams(); p.set(window.k, location.hash); document.body.innerHTML = p.get("any");', 1],
        ['usp-dyn-get', 'const p = new URLSearchParams(); p.set("a", location.hash); document.body.innerHTML = p.get(window.k);', 1],
        ['usp-empty-key', 'const p = new URLSearchParams(); p.set("", location.hash); document.body.innerHTML = p.get("");', 1],
        ['usp-has-2arg-match', 'const p = new URLSearchParams("a=1"); if (p.has("a", "1")) document.body.innerHTML = location.hash;', 1],
        ['usp-has-2arg-mismatch', 'const p = new URLSearchParams("a=1"); if (p.has("a", "2")) document.body.innerHTML = location.hash;', 0],
        ['usp-delete-2arg-match', 'const p = new URLSearchParams("a=1"); p.delete("a", "1"); if (!p.has("a")) document.body.innerHTML = location.hash;', 1],
        ['usp-delete-2arg-mismatch', 'const p = new URLSearchParams("a=1"); p.delete("a", "2"); if (!p.has("a")) document.body.innerHTML = location.hash;', 0],
        ['usp-delete-2arg-dynval', 'const p = new URLSearchParams("a=1"); p.delete("a", window.v); if (!p.has("a")) document.body.innerHTML = location.hash;', 1],
        ['usp-delete-dynkey', 'const p = new URLSearchParams("a=1"); p.delete(window.k); if (!p.has("a")) document.body.innerHTML = location.hash;', 1],
        ['usp-ownerurl-delete', 'const u = new URL("https://example.com/?a=1"); u.searchParams.delete("a"); if (u.search === "") document.body.innerHTML = location.hash;', 1],
        ['usp-append-getall', 'const p = new URLSearchParams(); p.append("k", "safe"); p.append("k", location.hash); document.body.innerHTML = p.getAll("k")[1];', 1],
        ['usp-tainted-append-getall', 'const p = new URLSearchParams(location.search); p.append("k", "safe"); document.body.innerHTML = p.getAll("k")[1];', 1],
        // 2. Headers & FormData dynamic-key delete & FormData dupKeys getAll.
        ['headers-delete-dynkey', 'const h = new Headers({ a: "1" }); h.delete(window.k); if (!h.has("a")) document.body.innerHTML = location.hash;', 1],
        ['formdata-delete-dynkey', 'const fd = new FormData(); fd.set("a", "1"); fd.delete(window.k); if (!fd.has("a")) document.body.innerHTML = location.hash;', 1],
        ['formdata-append-getall', 'const fd = new FormData(); fd.append("k", "safe"); fd.append("k", location.hash); document.body.innerHTML = fd.getAll("k")[1];', 1],
        // 3. Exact for..in over concrete strings.
        ['forin-string-exact', 'let out = ""; for (const k in "ab") out += k; if (out !== "01") document.body.innerHTML = location.hash;', 0],
        ['forin-string-count', 'let n = 0; for (const k in "ab") n++; if (n !== 2) document.body.innerHTML = location.hash;', 0],
        // 4. Object.keys / values / entries / getOwnPropertyNames primitives, throws, & untainted dynamic keys.
        ['obj-keys-null-throw', 'try { Object.keys(null); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['obj-values-undef-throw', 'try { Object.values(undefined); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['obj-entries-null-throw', 'try { Object.entries(null); } catch (e) { document.body.innerHTML = location.hash; }', 1],
        ['obj-keys-number-empty', 'if (Object.keys(42).length !== 0) document.body.innerHTML = location.hash;', 0],
        ['obj-keys-bool-empty', 'if (Object.keys(true).length !== 0) document.body.innerHTML = location.hash;', 0],
        ['obj-keys-str-exact', 'const ks = Object.keys("ab"); if (ks.length !== 2 || ks[0] !== "0" || ks[1] !== "1") document.body.innerHTML = location.hash;', 0],
        ['obj-values-str-exact', 'const vs = Object.values("ab"); if (vs.length !== 2 || vs[0] !== "a" || vs[1] !== "b") document.body.innerHTML = location.hash;', 0],
        ['obj-entries-str-exact', 'const es = Object.entries("ab"); if (es.length !== 2 || es[0][0] !== "0" || es[0][1] !== "a" || es[1][0] !== "1" || es[1][1] !== "b") document.body.innerHTML = location.hash;', 0],
        ['obj-gopn-str-exact', 'const ns = Object.getOwnPropertyNames("ab"); if (ns.length !== 3 || ns[2] !== "length") document.body.innerHTML = location.hash;', 0],
        ['obj-keys-spread-unk', 'const o = { ...window.unk }; if (Object.keys(o).length > 0) document.body.innerHTML = location.hash;', 1],
        ['obj-keys-dyn-write', 'const o = {}; o[window.k] = 1; if (Object.keys(o).length > 0) document.body.innerHTML = location.hash;', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }
    },
  },
  {
    name: 'design 39: unified engine HTML/dynamic-write CSP extraction, fetch-trace disjunct XHR, URL/AbortSignal/TrustedTypes/Headers/Response.json, JSON/encoding precision & computedWrite propagation',
    async fn() {
      const api = require('../src/index.js');
      const csp = require('../consumers/csp-derive.js');
      const ft = require('../consumers/fetch-trace.js');

      // 1. Unified HTML5 tokenization & dynamic HTML write resource extraction (prepare.js + finalize.js -> csp-derive.js).
      {
        const rPlain = await csp.derive('document.body.innerHTML = "<div>hello <!-- <script>alert(1)</script> --></div>";');
        assertEqual(rPlain['report-unsafe-inline-script'], false, 'HTML comment inside innerHTML must not flag unsafe-inline-script');
        assertEqual(rPlain['report-unsafe-inline-style'], false, 'plain markup in innerHTML must not flag unsafe-inline-style');

        const rDyn = await csp.derive(
          'document.body.innerHTML = "<a href=\\"&#106;avascript:alert(1)\\">x</a><img src=\\"https://img.example/a.png\\"><iframe src=\\"https://frame.example/b\\"></iframe><style>@import url(https://css.example/s.css);</style>";'
        );
        assertEqual(rDyn['report-unsafe-inline-script'], true, 'entity-encoded javascript: URL in innerHTML must flag unsafe-inline-script');
        assertEqual(rDyn['report-unsafe-inline-style'], true, '<style> in innerHTML must flag unsafe-inline-style');
        assert((rDyn['img-src'] || []).includes('https://img.example'), 'innerHTML img-src origin extracted');
        assert((rDyn['frame-src'] || []).includes('https://frame.example'), 'innerHTML frame-src origin extracted');
        assert((rDyn['style-src'] || []).includes('https://css.example'), 'innerHTML @import style-src origin extracted');

        const rDocWrite = await csp.derive('document.write("<script src=\\"https://cdn.example/app.js\\"></script>");');
        assert((rDocWrite['script-src'] || []).includes('https://cdn.example'), 'document.write external script extracted');

        const rSrcdoc = await csp.derive('const f = document.createElement("iframe"); f.srcdoc = "<style>body{color:red}</style><img src=\\"https://sd.example/p.png\\"><script>1</script>";');
        assert((rSrcdoc['img-src'] || []).includes('https://sd.example'), 'srcdoc img-src origin extracted');
        assertEqual(rSrcdoc['report-unsafe-inline-style'], true, 'srcdoc style flags unsafe-inline-style');
        assertEqual(rSrcdoc['report-unsafe-inline-script'], true, 'srcdoc script flags unsafe-inline-script');

        const rCtor = await csp.derive(
          'const FF = FontFace; new FF("F", "url(https://fonts.example/a.woff2)"); const A = Audio; new A("https://media.example/a.mp3"); const a2 = new Audio(); a2.src = "https://media2.example/b.mp3";'
        );
        assert((rCtor['font-src'] || []).includes('https://fonts.example'), 'aliased FontFace font-src extracted');
        assert((rCtor['media-src'] || []).includes('https://media.example'), 'aliased Audio constructor media-src extracted');
        assert((rCtor['media-src'] || []).includes('https://media2.example'), 'new Audio().src media-src extracted');

        const rHtml = await csp.derive({
          'index.html':
            '<img srcset="https://cdn.example/a,b.png 1x, https://cdn2.example/c,d.png 2x">' +
            '<iframe src="javascript:alert(1)"></iframe>' +
            '<svg><image href="https://svg.example/i.png"></image></svg>' +
            '<input type="image" src="https://inp.example/btn.png">' +
            '<link rel="preload" as="sharedworker" href="https://sw.example/w.js">',
        });
        assert((rHtml['img-src'] || []).includes('https://cdn.example'), 'comma-containing srcset URL 1 extracted');
        assert((rHtml['img-src'] || []).includes('https://cdn2.example'), 'comma-containing srcset URL 2 extracted');
        assert((rHtml['img-src'] || []).includes('https://svg.example'), 'SVG <image href> extracted');
        assert((rHtml['img-src'] || []).includes('https://inp.example'), '<input type="image" src> extracted');
        assert((rHtml['worker-src'] || []).includes('https://sw.example'), 'preload as="sharedworker" routed to worker-src');
        assertEqual(rHtml['report-unsafe-inline-script'], true, '<iframe src="javascript:..."> flags unsafe-inline-script');

        const dynTrace = await api.analyze('document.body.innerHTML = location.hash;', { z3: false });
        assertEqual(dynTrace.htmlResources.hasDynamicHtmlWrite, true, 'non-concrete innerHTML sets htmlResources.hasDynamicHtmlWrite');
        const rPrecomputed = await csp.derive(null, { trace: dynTrace });
        assertEqual(rPrecomputed['report-unsafe-inline-script'], true, 'precomputed trace dynamic HTML write flags unsafe-inline-script');
        assertEqual(rPrecomputed['report-unsafe-inline-style'], true, 'precomputed trace dynamic HTML write flags unsafe-inline-style');
      }

      // 2. fetch-trace disjunct XMLHttpRequest receiver correlation.
      {
        const reqs = await ft.trace(
          'const x = cond ? new XMLHttpRequest() : new XMLHttpRequest(); x.open("POST", "https://api.example/x"); x.setRequestHeader("X-Tok", "abc"); x.send("body1");',
          { z3: false }
        );
        assertEqual(reqs.length, 1, 'disjunct XHR emits 1 request');
        assertEqual(reqs[0].headers['X-Tok'], 'abc', 'disjunct XHR preserves request header');
        assertEqual(reqs[0].body, 'body1', 'disjunct XHR preserves request body');
      }

      // 3. Engine soundness & precision: URL, AbortSignal, TrustedTypes, Headers/USP/Response.json, JSON/codecs, computedWrite.
      for (const [label, code, want] of [
        ['url-invalid-definite-throw', 'try { new URL("not-a-url"); eval(location.hash); } catch (e) { eval(e.name + location.hash); }', 1],
        ['url-nonconcrete-maythrow', 'try { new URL(location.hash); } catch (e) { eval(location.hash); }', 1],
        ['url-parse-nonconcrete-null', 'const u = URL.parse(location.hash); if (u === null) eval(location.hash);', 1],
        ['url-concrete-port-user-pass', 'const u = new URL("https://alice:secret@example.com:8443/p"); if (u.port === "8443" && u.username === "alice" && u.password === "secret") eval(location.hash);', 1],
        ['url-canParse-concrete', 'if (URL.canParse("https://example.com")) eval(location.hash);', 1],
        ['abortsignal-throwIfAborted-cond', 'const c = new AbortController(); if (cond) c.abort("boom"); try { c.signal.throwIfAborted(); } catch (e) { eval(location.hash); }', 1],
        ['abortsignal-any-widened-list', 'const list = [new AbortController().signal]; list[idx] = AbortSignal.abort(); const s = AbortSignal.any(list); if (s.aborted) eval(location.hash);', 1],
        ['trustedtypes-nominal-isHTML', 'const p = trustedTypes.createPolicy("p", { createHTML: s => s }); const v = p.createHTML(location.hash); if (trustedTypes.isHTML(v) && !trustedTypes.isScript(v)) eval(location.hash);', 1],
        ['trustedtypes-missing-cb-throw', 'const p = trustedTypes.createPolicy("p", { createHTML: s => s }); try { p.createScript("x"); eval(location.hash); } catch (e) { eval(location.hash); }', 1],
        ['headers-ci-merge', 'const h = new Headers({ "X-A": "1", "x-a": "2" }); if (h.get("X-A") === "1, 2") eval(location.hash);', 1],
        ['headers-ctor-computedWrite', 'const o = {}; o[window.k] = location.hash; const h = new Headers(o); eval(h.get("x"));', 1],
        ['usp-ctor-computedWrite', 'const o = {}; o[window.k] = location.hash; const sp = new URLSearchParams(o); eval(sp.get("x"));', 1],
        ['usp-clone-maybeAbsent', 'const sp = new URLSearchParams("a=1"); sp.delete(window.k); const sp2 = new URLSearchParams(sp); if (sp2.get("a") === null) eval(location.hash);', 1],
        ['response-json-init', 'const r = Response.json({ a: 1 }, { status: 201, statusText: "Created" }); if (r.status === 201 && r.statusText === "Created") eval(location.hash);', 1],
        ['json-stringify-proto-whitelist', 'const proto = { a: location.hash }; const o = Object.create(proto); eval(JSON.stringify(o, ["a"]));', 1],
        ['json-stringify-undef-fn', 'if (JSON.stringify(undefined) === undefined && JSON.stringify(() => {}) === undefined) eval(location.hash);', 1],
        ['json-stringify-bigint-throw', 'try { JSON.stringify(1n); eval(location.hash); } catch (e) { eval(location.hash); }', 1],
        ['json-parse-undef-throw', 'try { JSON.parse(undefined); eval(location.hash); } catch (e) { eval(location.hash); }', 1],
        ['btoa-nonlatin1-throw', 'try { btoa("\\u2603"); eval(location.hash); } catch (e) { eval(location.hash); }', 1],
        ['encodeURIComponent-lone-surrogate', 'try { encodeURIComponent("\\uD800"); eval(location.hash); } catch (e) { eval(location.hash); }', 1],
        ['encodeURIComponent-surrogate-pair-and-num', 'if (encodeURIComponent("😀") === "%F0%9F%98%80" && !Number.isNaN(undefined) && !Number.isInteger(null)) eval(location.hash);', 1],
        ['computedWrite-nonempty-obj', 'const o = { b: 1 }; o[window.k] = location.hash; eval(o.a);', 1],
        ['computedWrite-literal-key', 'const o = { [window.k]: location.hash }; eval(o.a);', 1],
        ['computedWrite-array-dyn', 'const a = [1, 2]; a[window.i] = location.hash; eval(a[1]);', 1],
        ['computedWrite-spread', 'const o = {}; o[window.k] = location.hash; const c = { ...o }; eval(c.a);', 1],
        ['computedWrite-assign', 'const o = {}; o[window.k] = location.hash; const t = Object.assign({}, o); eval(t.a);', 1],
        ['computedWrite-rest-non-omitted', 'const o = {}; o[window.k] = location.hash; const { omit, ...rest } = o; eval(rest.a);', 1],
        ['computedWrite-rest-omitted-safe', 'const o = {}; o[window.k] = location.hash; const { omit, ...rest } = o; eval(rest.omit);', 0],
        ['computedWrite-json-whitelist', 'const o = {}; o[window.k] = location.hash; eval(JSON.stringify(o, ["a"]));', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }
    },
  },
  {
    name: 'design 40: refine.js allowlist/discriminated-union/phantom-ownProp soundness, dom-convert script-fallback/meta-refresh/static-srcdoc fixes, taint-report frozen-PoC/includeTrace & iterative poc-oracle',
    async fn() {
      const api = require('../src/index.js');
      const domConvert = require('../consumers/dom-convert.js');
      const taintReport = require('../consumers/taint-report.js');
      const pocOracle = require('../consumers/poc-oracle.js');

      // 1. dom-convert HTML security & static iframe.srcdoc property blocking.
      {
        const r1 = domConvert.convertHtmlMarkup('<script src="javascript:alert(1)">alert(2)</script>', 'index.html');
        assertEqual(r1.html, '', 'stripping unsafe <script src> must remove fallback body so dead text never becomes live inline script');
        const r2 = domConvert.convertHtmlMarkup('<script id="s" src="javascript:alert(1)">alert(2)</script>', 'index.html');
        assert(!r2.html.includes('alert(2)'), 'id <script> with stripped unsafe src must still clear fallback body');
        const r3 = domConvert.convertHtmlMarkup('<meta http-equiv="refresh" content="0, url=javascript:alert(1)">', 'index.html');
        assertEqual(r3.html, '', 'comma-delimited meta refresh javascript: URL must be blocked');
        const r3b = domConvert.convertHtmlMarkup('<meta http-equiv="refresh" content="0 url=javascript:alert(1)">', 'index.html');
        assertEqual(r3b.html, '', 'whitespace-delimited meta refresh javascript: URL must be blocked');
        const r4 = domConvert.convertHtmlMarkup('<a href="javascript:alert(1)#frag">go</a>', 'index.html');
        assert(r4.html.includes('href="#"') && r4.handlers && r4.handlers.content.includes('alert(1)'),
          'javascript: URL with #fragment must strip fragment and convert cleanly');
        const r5 = await domConvert.convertProjectDetailed({
          'a.js': 'var f = document.createElement("iframe"); f.srcdoc = "<script>alert(1)</script>";',
        });
        assert(r5.files['a.js'] && r5.files['a.js'].includes('blocked: unsafe dynamic srcdoc'),
          'static iframe.srcdoc property write must be blocked');
      }

      // 2. taint-report includeTrace enrichment, frozen pocRecord safety, custom location-search emitter, prototype-safe groupBy.
      {
        const rep = await taintReport.analyze('document.body.innerHTML = location.hash;', {
          includeTrace: true,
          accept: ['smt-skipped'],
        });
        assertEqual(rep.trace.taintFlows[0].poc, rep.flows[0].poc, 'includeTrace must return enriched trace with poc');
        const rep2 = await taintReport.analyze('document.body.innerHTML = location.hash;');
        const repro = taintReport.buildReproducer(rep2.flows[0], rep2.flows[0].poc, api.defaultTypeDB, {
          contextUrl: 'https://target.test/',
        });
        assert(repro.includes('https://target.test/'), 'buildReproducer must succeed on frozen flow.poc');
        const rendered = taintReport.render(rep2, { groupBy: 'toString' });
        assert(rendered.includes('taint report:'), 'render must guard Object.prototype groupBy names');
        const customRepro = taintReport.buildReproducer(
          { source: [{ label: 'url', delivery: 'location-search' }], sink: { prop: 'innerHTML' } },
          { payload: 'x', deliveries: [{ label: 'url', delivery: 'location-search', queryParam: 'q', value: 'v' }] },
          api.defaultTypeDB,
          { deliveryEmitters: { 'location-search': (v, ctx) => ({ urlSearch: 'custom_' + ctx.queryParam + '=' + v }) } }
        );
        assert(customRepro.includes('custom_q=v'), 'custom location-search deliveryEmitter must override queryParam formatting');
      }

      // 3. poc-oracle strictly iterative nodeToSmt & document.write <script src onerror>.
      {
        assertEqual(pocOracle.htmlPocExecutes('<script src="x" onerror="alert(1)"></script>', 'html-document-write'), true,
          'document.write <script src onerror> executes');
        assertEqual(pocOracle.htmlPocExecutes('<script src="x" onerror="alert(1)"></script>', 'html-innerHTML'), false,
          'innerHTML <script src onerror> does not execute');
        let deep = '|x|';
        for (let i = 0; i < 3000; i++) deep = '(str.replace ' + deep + ' "a" "b")';
        assertEqual(pocOracle.singleReplaceSegments(deep).length, 1, 'iterative nodeToSmt must handle 3000-deep SMT AST');
      }

      // 4. refine.js branch, discriminated-union, allowlist, tampered indexOf & phantom own-property soundness.
      for (const [label, code, want] of [
        ['disc-union-computedWrite-missing-field', 'const o1 = { p: location.hash }; o1[window.k] = "b"; const o2 = { type: "b", p: "safe" }; const x = [o1, o2][window.i]; if (x.type === "b") document.body.innerHTML = x.p;', 1],
        ['disc-union-maybeAbsent-joined', 'const o1 = { p: location.hash }; for (let i = 0; i < window.n; i++) { if (i === 1) o1.type = "a"; } const o2 = { type: "b", p: "safe" }; const x = [o1, o2][window.i]; if (x.type === undefined) document.body.innerHTML = x.p;', 1],
        ['disc-union-getter-joined', 'const o1 = { get type() { return "a"; }, p: location.hash }; const o2 = { type: "b", p: "safe" }; const x = [o1, o2][window.i]; if (x.type === "a") document.body.innerHTML = x.p;', 1],
        ['disc-union-proxy-joined', 'const o1 = new Proxy({ p: location.hash }, { get(t, k) { return k === "type" ? "a" : t[k]; } }); const o2 = { type: "b", p: "safe" }; const x = [o1, o2][window.i]; if (x.type === "a") document.body.innerHTML = x.p;', 1],
        ['proxy-map-has-empty', 'const h = location.hash; const p = new Proxy(new Map([["safe", 1]]), { get(t, k) { return window.fn; } }); if (p.has(h)) document.body.innerHTML = h;', 1],
        ['dict-getter-in-h', 'const h = location.hash; const OK = { safe: 1, get "<img src=x onerror=alert(1)>"() { return 1; } }; if (h in OK) document.body.innerHTML = h;', 1],
        ['dict-getter-hasOwn-h', 'const h = location.hash; const OK = { safe: 1, get "<img src=x onerror=alert(1)>"() { return 1; } }; if (Object.hasOwn(OK, h)) document.body.innerHTML = h;', 1],
        ['dict-getter-idx-h', 'const h = location.hash; const OK = { safe: 1, get "<img src=x onerror=alert(1)>"() { return true; } }; if (OK[h]) document.body.innerHTML = h;', 1],
        ['dict-maybeAbsent-proto-joined', 'const h = location.hash; const p = { "<img src=x onerror=alert(1)>": true }; const o = Object.create(p); o.safe = true; for (let i = 0; i < window.n; i++) { if (i === 1) o["<img src=x onerror=alert(1)>"] = false; } if (o[h]) document.body.innerHTML = h;', 1],
        ['dict-numeric-key-hasOwn-var', 'const OK = { 0: true, 1: true }; const k = cond ? 0 : 1; if (Object.hasOwn(OK, k)) document.body.innerHTML = location.hash;', 1],
        ['dict-numeric-key-in-var', 'const OK = { 0: true, 1: true }; const k = cond ? 0 : 1; if (k in OK) document.body.innerHTML = location.hash;', 1],
        ['indexOf-tampered-nonclosure', 'const h = location.hash; Array.prototype.indexOf = window.fn; if (["safe"].indexOf(h) >= 0) document.body.innerHTML = h;', 1],
        ['indexOf-neq-tampered-nonclosure', 'const h = location.hash; Array.prototype.indexOf = window.fn; if (["safe"].indexOf(h) !== -1) document.body.innerHTML = h;', 1],
        ['lastIndexOf-tampered-nonclosure', 'const h = location.hash; Array.prototype.lastIndexOf = window.fn; if (["safe"].lastIndexOf(h) !== -1) document.body.innerHTML = h;', 1],
        ['refineClosureCell-ownProp-phantom', 'const o = Object.create({ x: cond ? "a" : "b" }); if (o.x === "a") { if (Object.hasOwn(o, "x")) eval(location.hash); }', 0],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }
    },
  },
  {
    name: 'design 41: RegExp identity, in/instanceof/BigInt/Symbol throws, prototype/Symbol hasOwn & for-in, ToPrimitive Proxy/Array, iteration/rest-spread/WeakMap, & try/catch CFG edges',
    async fn() {
      const api = require('../src/index.js');

      for (const [label, code, want] of [
        // 1. Operators, RegExp literal identity, BigInt/Symbol/in/instanceof throws.
        ['in-disjunct-regexp-num-throws', 'const x = window.c ? /a/ : 1; try { "a" in x; } catch (e) { eval(location.hash); }', 1],
        ['in-disjunct-regexp-obj-no-throw', 'const x = window.c ? /a/ : {}; try { "a" in x; } catch (e) { eval(location.hash); }', 0],
        ['regexp-literal-fresh-identity-neq', 'function mk() { return /a/; } if (mk() !== mk()) eval(location.hash);', 1],
        ['regexp-literal-fresh-identity-object-is', 'function mk() { return /a/; } if (!Object.is(mk(), mk())) eval(location.hash);', 1],
        ['regexp-literal-map-distinct-keys', 'const m = new Map(); m.set(/a/, "safe"); const v = m.get(/a/); if (v === undefined) eval(location.hash);', 1],
        ['instanceof-oneof-prim-throws', 'const fn = window.c ? 1 : Error; try { ({}) instanceof fn; } catch (e) { eval(location.hash); }', 1],
        ['instanceof-disjunct-null-throws', 'const fn = window.c ? null : Error; try { ({}) instanceof fn; } catch (e) { eval(location.hash); }', 1],
        ['instanceof-opaque-string-throws', 'const s = String(window.x); try { ({}) instanceof s; } catch (e) { eval(location.hash); }', 1],
        ['bigint-oneof-mixed-add-throws', 'const x = window.c ? 1n : 2; try { const r = x + 1n; } catch (e) { eval(location.hash); }', 1],
        ['bigint-opaque-unary-plus-throws', 'try { const r = +(BigInt(1) + BigInt(window.x)); } catch (e) { eval(location.hash); }', 1],
        ['symbol-unary-plus-throws', 'try { const r = +Symbol("x"); } catch (e) { eval(location.hash); }', 1],

        // 2. Symbol keys, non-enumerable props, prototypes, for-in, and instanceof.
        ['symbol-in-own', 'const s = Symbol.for("k"); const o = { [s]: 1 }; if (s in o) eval(location.hash);', 1],
        ['symbol-hasOwn-present', 'const s = Symbol.for("k"); const o = { [s]: 1 }; if (Object.hasOwn(o, s)) eval(location.hash);', 1],
        ['symbol-hasOwn-absent-precise', 'const s1 = Symbol.for("a"), s2 = Symbol.for("b"); const o = { [s1]: 1 }; if (Object.hasOwn(o, s2)) eval(location.hash);', 0],
        ['non-enum-hasOwn', 'const o = {}; Object.defineProperty(o, "secret", { value: 1, enumerable: false }); if (Object.hasOwn(o, "secret")) eval(location.hash);', 1],
        ['non-enum-symbolic-in', 'const o = {}; Object.defineProperty(o, "<img onerror=1>", { value: 1, enumerable: false }); const k = location.hash; if (k in o) document.body.innerHTML = k;', 1],
        ['array-builtin-proto-symbolic-in', 'const k = location.hash; if (k in [] && k === "map") eval(location.search);', 1],
        ['protoUnknown-in', 'const o = Object.create(window.proto); if ("x" in o) eval(location.hash);', 1],
        ['protoUnknown-for-in', 'const o = Object.create(window.proto); for (const k in o) { eval(location.hash); }', 1],
        ['mutated-object-proto-for-in', 'Object.prototype.extra = 1; const o = {}; for (const k in o) { if (k === "extra") eval(location.hash); }', 1],
        ['object-create-class-proto-instanceof', 'class Foo {} const o = Object.create(Foo.prototype); if (o instanceof Foo) eval(location.hash);', 1],
        ['distinct-class-instanceof-precise', 'class Foo {} class Bar {} if (new Bar() instanceof Foo) eval(location.hash);', 0],
        ['mutated-fn-proto-instanceof', 'function Foo() {} Foo.prototype = window.p; if (({}) instanceof Foo) eval(location.hash);', 1],
        ['proxy-getPrototypeOf-instanceof', 'class Foo {} const p = new Proxy({}, { getPrototypeOf() { return Foo.prototype; } }); if (p instanceof Foo) eval(location.hash);', 1],

        // 3. ToPrimitive, Array.prototype.toString, Proxy traps, Error override, loose ==.
        ['widened-array-toString-taint', 'const a = []; for (let i = 0; i < window.n; i++) a.push(location.hash); eval("" + a);', 1],
        ['nested-elem-array-toString-taint', 'const a = [{ toString() { return location.hash; } }]; eval("" + a);', 1],
        ['proxy-passthrough-toPrimitive', 'const p = new Proxy({ [Symbol.toPrimitive]() { return location.hash; } }, {}); eval("" + p);', 1],
        ['proxy-get-trap-toPrimitive', 'const p = new Proxy({}, { get(t, k) { if (k === Symbol.toPrimitive) return () => location.hash; } }); eval("" + p);', 1],
        ['error-own-toString-override', 'const e = new Error("safe"); e.toString = () => location.hash; eval("" + e);', 1],
        ['loose-eq-opaque-string-toPrimitive', 'let leaked = ""; const o = { toString() { leaked = location.hash; return "x"; } }; if (o == String(window.s)) {} eval(leaked);', 1],

        // 4. Iteration, numeric property keys, rest/spread, __proto__, WeakMap/WeakSet.
        ['destructure-urlsearchparams-pairs', 'const [[k, v]] = new URLSearchParams(location.search); eval(v);', 1],
        ['for-of-disjunct-set-array', 'const src = window.c ? new Set([location.hash]) : ["safe"]; for (const x of src) eval(x);', 1],
        ['for-await-widened-rejected-promise', 'async function f() { const a = []; for (let i = 0; i < window.n; i++) a.push(Promise.reject(location.hash)); try { for await (const x of a) {} } catch (e) { eval(e); } } f();', 1],
        ['for-of-array-numeric-getter', 'const a = [1]; Object.defineProperty(a, 0, { get() { return location.hash; } }); for (const x of a) eval(x);', 1],
        ['array-rest-widened-push', 'const a = []; for (let i = 0; i < window.n; i++) a.push(location.hash); const [x, y, ...rest] = a; eval(rest[0]);', 1],
        ['array-rest-opaque-nodelist', 'const [first, ...rest] = document.querySelectorAll("div"); if (rest.length > 0) eval(location.hash);', 1],
        ['array-spread-disjunct-set', 'const src = window.c ? new Set([location.hash]) : ["safe"]; const arr = [...src]; eval(arr[0]);', 1],
        ['proto-shorthand-own-prop', 'const __proto__ = location.hash; const o = { __proto__ }; eval(o.__proto__);', 1],
        ['proto-prim-setter-noop-precise', 'const o = { __proto__: 42 }; if (Object.hasOwn(o, "__proto__")) eval(location.hash);', 0],
        ['proto-opaque-setter-protoUnknown', 'const o = { __proto__: window.p }; if ("x" in o) eval(location.hash);', 1],
        ['weakmap-prim-key-throws', 'const wm = new WeakMap(); try { wm.set(1, "x"); } catch (e) { eval(location.hash); }', 1],
        ['weakset-regexp-key-no-throw', 'const ws = new WeakSet(); try { ws.add(/a/); } catch (e) { eval(location.hash); }', 0],

        // 5. Try/catch throw checks across control flow, short-circuit, with, and spread.
        ['try-while-cond-throw', 'try { while (window.g()) {} } catch (e) { eval(location.hash); }', 1],
        ['try-for-init-throw', 'try { for (let i = window.init(); i < 1; i++) {} } catch (e) { eval(location.hash); }', 1],
        ['try-for-update-throw', 'try { for (let i = 0; i < 1; i += window.step()) {} } catch (e) { eval(location.hash); }', 1],
        ['try-do-while-cond-throw', 'try { do {} while (window.g()); } catch (e) { eval(location.hash); }', 1],
        ['try-for-of-null-throw', 'try { for (const x of null) {} } catch (e) { eval(location.hash); }', 1],
        ['try-switch-case-throw', 'try { switch (1) { case window.g(): break; } } catch (e) { eval(location.hash); }', 1],
        ['try-ternary-branch-throw', 'try { const r = window.c ? window.a() : "ok"; } catch (e) { eval(location.hash); }', 1],
        ['try-logical-and-throw', 'try { const r = window.c && window.a(); } catch (e) { eval(location.hash); }', 1],
        ['try-opt-chain-throw', 'try { const a = window.c ? { b: null } : null; const r = a?.b.c; } catch (e) { eval(location.hash); }', 1],
        ['try-with-getter-throw', 'const o = { get x() { throw location.hash; } }; try { with (o) { x; } } catch (e) { eval(e); }', 1],
        ['try-object-spread-getter-throw', 'const o = { get x() { throw location.hash; } }; try { const c = { ...o }; } catch (e) { eval(e); }', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }
    },
  },
  {
    name: 'design 42: SMT/Z3 soundness, js.urlHref/WHATWG URLs, SVG/meta sinks, dynamic web keys, class fields & HomeObject super, widened spread tails, builtin ctors, & zero synthetic state.regs',
    fn: async () => {
      // 0. Zero synthetic `%...` register slots remain anywhere in src/ (only IR SSA `%r` in ir/ops.js).
      const srcDir = path.join(__dirname, '..', 'src');
      const walkStack = [srcDir];
      const synthHits = [];
      while (walkStack.length > 0) {
        const dir = walkStack.pop();
        for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
          const full = path.join(dir, ent.name);
          if (ent.isDirectory()) { walkStack.push(full); continue; }
          if (!ent.name.endsWith('.js')) continue;
          const rel = path.relative(srcDir, full);
          if (rel === path.join('ir', 'ops.js')) continue;
          const text = fs.readFileSync(full, 'utf8');
          if (/['"]%[a-zA-Z]/.test(text)) synthHits.push(rel);
        }
      }
      assertEqual(synthHits.length, 0, 'unexpected synthetic % register slot(s) in: ' + synthHits.join(', '));

      // 1. SMT/Z3 soundness & URL normalization/backslash resolution (with Z3 enabled).
      for (const [label, code, want] of [
        ['smt-replaceAll-empty-concrete', 'const s = "ab".replaceAll("", "X"); if (s === "XaXbX") eval(location.hash);', 1],
        ['smt-replaceAll-empty-symbolic', 'const h = location.hash; if (h.replaceAll("", "x").length > h.length) eval(h);', 1],
        ['smt-div-non-int-concrete', 'const x = 5 / 2; if (x === 2.5) eval(location.hash);', 1],
        ['smt-sigma-lower', 'const h = location.hash; if (h.toLowerCase().includes("\\u03c3")) eval(h);', 1],
        ['smt-loose-eq-str-num', 'window.addEventListener("message", e => { const x = e.data; if (x == "5" && x !== "5") eval(location.hash); });', 1],
        ['smt-loose-eq-zero', 'window.addEventListener("message", e => { const x = e.data; if (x == 0 && x !== 0) eval(location.hash); });', 1],
        ['smt-loose-eq-true', 'window.addEventListener("message", e => { const x = e.data; if (x == true && x !== true) eval(location.hash); });', 1],
        ['smt-float-between-0-1', 'window.addEventListener("message", e => { const x = e.data; if (x > 0 && x < 1) eval(location.hash); });', 1],
        ['smt-float-mul', 'window.addEventListener("message", e => { const x = e.data; if (x * 2 === 1) eval(location.hash); });', 1],
        ['smt-nan-self-neq', 'window.addEventListener("message", e => { const x = e.data; if (x !== x) eval(location.hash); });', 1],
        ['smt-nan-self-neq-inert-prec', 'window.addEventListener("message", e => { const a = e.data; if (a !== e.data) document.body.innerHTML = a; });', 0],
        ['smt-nan-self-neq-typeof-str-prec', 'window.addEventListener("message", e => { const x = e.data; if (x !== x && typeof x === "string") eval(location.hash); });', 0],
        ['smt-nan-trichotomy', 'window.addEventListener("message", e => { const x = e.data; if (!(x < 0) && !(x >= 0)) eval(location.hash); });', 1],
        ['smt-replace-regexp-sym', 'window.addEventListener("message", e => { if ("aa".replace(e.data, "b") === "bb") eval(location.hash); });', 1],
        ['smt-prec-str-contradict', 'window.addEventListener("message", e => { if (e.data === "a" && e.data === "b") eval(location.hash); });', 0],
        ['smt-prec-len-contradict', 'const s = location.hash; if (s.length > 5 && s.length < 3) eval(s);', 0],
        ['smt-prec-int-len-add', 'const s = location.hash; if (s.length + 1 === 0) eval(s);', 0],
        ['url-href-neq-raw', 'const raw = location.hash.slice(1); const u = new URL(raw); if (u.href !== raw) eval(raw);', 1],
        ['url-href-case-norm', 'const raw = location.hash.slice(1); const u = new URL(raw); if (raw.startsWith("HTTP://") && u.href.startsWith("http://")) eval(raw);', 1],
        ['url-backslash-proto-rel', 'const u = new URL("/\\\\" + location.hash.slice(1), "https://trusted.example/"); location.href = u.href;', 1],
        ['url-backslash-double', 'const u = new URL("\\\\\\\\" + location.hash.slice(1), "https://trusted.example/"); location.href = u.href;', 1],
        ['url-safe-rel-path-prec', 'const u = new URL("/api/" + encodeURIComponent(location.hash.slice(1)), "https://trusted.example/"); location.href = u.href;', 0],
      ]) {
        const res = await api.analyze(code, { z3: true });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }

      // 2. SVG script href/xlink:href, meta refresh, web pair dynamic keys, forEach thisArg,
      //    class fields DefineOwnProperty, object-method super [[HomeObject]], widened spread tails,
      //    and built-in constructor validation.
      for (const [label, code, want] of [
        ['svg-script-href', 'const s = document.createElementNS("http://www.w3.org/2000/svg", "script"); s.setAttribute("href", location.hash.slice(1));', 1],
        ['svg-script-xlink-href', 'const s = document.createElementNS("http://www.w3.org/2000/svg", "script"); s.setAttribute("xlink:href", "https://" + location.hash.slice(1));', 1],
        ['meta-refresh-tab-slash', 'const m = document.createElement("meta"); m.setAttribute("http-equiv", "refresh"); m.setAttribute("content", "0;url=/\\t" + location.hash.slice(1));', 1],
        ['usp-dyn-key-foreach', 'const p = new URLSearchParams(); p.set(location.hash, "safe"); p.forEach((v, k) => eval(k));', 1],
        ['usp-dyn-key-keys', 'const p = new URLSearchParams(); p.set(location.hash, "safe"); for (const k of p.keys()) eval(k);', 1],
        ['usp-dyn-key-tostring', 'const p = new URLSearchParams(); p.set(location.hash, "safe"); eval(p.toString());', 1],
        ['usp-ctor-dyn-key', 'const p = new URLSearchParams([[location.hash, "safe"]]); for (const [k, v] of p) eval(k);', 1],
        ['headers-dyn-key-foreach', 'const h = new Headers(); h.set(location.hash, "safe"); h.forEach((v, k) => eval(k));', 1],
        ['headers-dyn-key-keys', 'const h = new Headers(); h.set(location.hash, "safe"); for (const k of h.keys()) eval(k);', 1],
        ['fd-dyn-key-foreach', 'const fd = new FormData(); fd.set(location.hash, "safe"); fd.forEach((v, k) => eval(k));', 1],
        ['foreach-thisarg', 'const obj = { x: location.hash }; [1].forEach(function() { eval(this.x); }, obj);', 1],
        ['nodelist-foreach-thisarg', 'const obj = { x: location.hash }; document.querySelectorAll("div").forEach(function() { eval(this.x); }, obj);', 1],
        ['class-field-no-setter', 'class Base { set x(v) { eval(v); } } class Sub extends Base { x = location.hash; } new Sub();', 0],
        ['class-field-shadows-own-getter', 'class A { get x() { return location.hash; } x = "safe"; } eval(new A().x);', 0],
        ['obj-method-super-grandchild', 'const gp = { f() { return location.hash; } }; const p = { __proto__: gp, f() { return super.f(); } }; const c = { __proto__: p }; eval(c.f());', 1],
        ['obj-method-super-home-prec', 'const gp = { f() { return "safe"; } }; const p = { __proto__: gp, f() { return super.f(); } }; const c = { __proto__: p, f() { return location.hash; } }; eval(p.f.call(c));', 0],
        ['spread-null-throws', 'function f() {} try { f(...null); } catch (e) { eval(location.hash); }', 1],
        ['spread-num-throws', 'function f() {} try { f(...123); } catch (e) { eval(location.hash); }', 1],
        ['spread-emoji-cp', 'function f(a, b) { if (a === "\\uD83D\\uDE00" && b === undefined) eval(location.hash); } f(..."\\uD83D\\uDE00");', 1],
        ['spread-usp-pairs', 'const p = new URLSearchParams("a=1"); p.set("b", location.hash); function f(x, y) { eval(y[1]); } f(...p);', 1],
        ['spread-array-getter', 'const a = [0]; Object.defineProperty(a, 0, { get() { return location.hash; } }); function f(x) { eval(x); } f(...a);', 1],
        ['spread-widened-param2', 'const a = []; for (let i = 0; i < window.n; i++) a.push(location.hash); function f(x, y) { eval(y); } f(...a);', 1],
        ['spread-widened-rest', 'const a = []; for (let i = 0; i < window.n; i++) a.push(location.hash); function f(...r) { eval(r[1]); } f(...a);', 1],
        ['spread-widened-args-len', 'const a = []; for (let i = 0; i < window.n; i++) a.push(location.hash); function f() { if (arguments.length === 2) eval(arguments[1]); } f(...a);', 1],
        ['spread-disjunct-diff-len', 'const a = window.c ? ["safe"] : ["safe", location.hash]; function f(x, y) { eval(y); } f(...a);', 1],
        ['spread-bind-widened', 'const a = []; for (let i = 0; i < window.n; i++) a.push(location.hash); function f(p, q, r) { eval(r); } f.bind(null, "ok")(...a);', 1],
        ['ab-neg-throws', 'try { new ArrayBuffer(-1); } catch (e) { eval(location.hash); }', 1],
        ['ab-inf-throws', 'try { new ArrayBuffer(Infinity); } catch (e) { eval(location.hash); }', 1],
        ['ab-dyn-maythrow', 'try { new ArrayBuffer(window.n); } catch (e) { eval(location.hash); }', 1],
        ['ta-neg-throws', 'try { new Uint8Array(-1); } catch (e) { eval(location.hash); }', 1],
        ['ta-bigint-throws', 'try { new Uint8Array(1n); } catch (e) { eval(location.hash); }', 1],
        ['ta-unaligned-throws', 'try { new Int32Array(new ArrayBuffer(8), 2); } catch (e) { eval(location.hash); }', 1],
        ['dv-non-ab-throws', 'try { new DataView({}); } catch (e) { eval(location.hash); }', 1],
        ['dv-prim-throws', 'try { new DataView(123); } catch (e) { eval(location.hash); }', 1],
        ['dv-neg-off-throws', 'try { new DataView(new ArrayBuffer(8), -1); } catch (e) { eval(location.hash); }', 1],
        ['arr-neg-throws', 'try { new Array(-1); } catch (e) { eval(location.hash); }', 1],
        ['arr-float-throws', 'try { new Array(1.5); } catch (e) { eval(location.hash); }', 1],
        ['arr-nan-throws', 'try { new Array(NaN); } catch (e) { eval(location.hash); }', 1],
        ['arr-dyn-maythrow', 'try { new Array(window.n); } catch (e) { eval(location.hash); }', 1],
        ['arr-str-prec-len', 'const a = new Array("abc"); if (a.length !== 1) eval(location.hash);', 0],
        ['arr-str-prec-nothrow', 'try { new Array("abc"); } catch (e) { eval(location.hash); }', 0],
        ['map-prim-throws', 'try { new Map(123); } catch (e) { eval(location.hash); }', 1],
        ['map-str-throws', 'try { new Map("ab"); } catch (e) { eval(location.hash); }', 1],
        ['map-empty-str-nothrow', 'try { new Map(""); } catch (e) { eval(location.hash); }', 0],
        ['set-prim-throws', 'try { new Set(123); } catch (e) { eval(location.hash); }', 1],
        ['wm-prim-key-throws', 'try { new WeakMap([[1, "x"]]); } catch (e) { eval(location.hash); }', 1],
        ['wm-disj-key-maythrow', 'try { new WeakMap([[window.c ? {} : 1, "x"]]); } catch (e) { eval(location.hash); }', 1],
        ['ws-prim-throws', 'try { new WeakSet(123); } catch (e) { eval(location.hash); }', 1],
        ['ws-regexp-nothrow', 'try { new WeakSet([/a/]); } catch (e) { eval(location.hash); }', 0],
        ['re-bad-pat-throws', 'try { new RegExp("["); } catch (e) { eval(location.hash); }', 1],
        ['re-bad-flag-throws', 'try { new RegExp("a", "z"); } catch (e) { eval(location.hash); }', 1],
        ['re-uv-flag-throws', 'try { new RegExp("a", "uv"); } catch (e) { eval(location.hash); }', 1],
        ['re-dyn-maythrow', 'try { new RegExp(window.p); } catch (e) { eval(location.hash); }', 1],
        ['re-valid-nothrow', 'try { new RegExp("^[a-z]+$", "i"); } catch (e) { eval(location.hash); }', 0],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }
    },
  },
  {
    name: 'design 43: D57 crashes, XSS sanitizer bypasses, HTML5/srcset, dom-convert, html-templates, CSP, fetch-trace, & analyzer UI',
    async fn() {
      const api = require('../src/index.js');
      const { tryParse } = require('../src/parse.js');
      const domConvert = require('../consumers/dom-convert.js');
      const cspDerive = require('../consumers/csp-derive.js');
      const fetchTrace = require('../consumers/fetch-trace.js');

      // 1. Uncaught crashes & XSS sanitizer bypasses in engine builtins + tryParse.
      assertEqual(tryParse('/(?<)/', '<test>.js'), null, 'tryParse must return null without throwing on malformed regex');
      for (const [label, code, want] of [
        ['isnan-bigint-throws', 'try { isNaN(1n); } catch (e) { eval(location.hash); }', 1],
        ['isfinite-bigint-throws', 'try { isFinite(1n); } catch (e) { eval(location.hash); }', 1],
        ['parseint-bigint-radix-throws', 'try { parseInt("10", 10n); } catch (e) { eval(location.hash); }', 1],
        ['eval-bad-regex-no-crash', 'eval("/(?<)/");', 0],
        ['replace-capture-group-bypass', 'document.body.innerHTML = location.hash.replace(/([<>&"\'])/g, (m, g1) => typeof g1 === "string" ? m : "X");', 1],
        ['replace-named-group-bypass', 'document.body.innerHTML = location.hash.replace(/(?<c>[<>&"\'])/g, (m, g1, off, s, g) => g && g.c === m ? m : "X");', 1],
        ['replace-capture-group-safe', 'document.body.innerHTML = location.hash.replace(/([<>&"\'])/g, (m, g1) => typeof g1 === "string" ? "X" : m);', 0],
        ['split-join-safe', 'const p = location.hash.replace(/[&>"\']/g, "").split("<"); document.body.innerHTML = p.join("&lt;");', 0],
        ['split-push-xss-bypass', 'const p = location.hash.replace(/[&>"\']/g, "").split("<"); p.push(location.hash); document.body.innerHTML = p.join("&lt;");', 1],
        ['split-unshift-xss-bypass', 'const p = location.hash.replace(/[&>"\']/g, "").split("<"); p.unshift(location.hash); document.body.innerHTML = p.join("&lt;");', 1],
        ['split-dyn-idx-xss-bypass', 'const p = location.hash.replace(/[&>"\']/g, "").split("<"); p[window.i] = location.hash; document.body.innerHTML = p.join("&lt;");', 1],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assertEqual(res.taintFlows.length, want, label + ' expected ' + want + ' flows');
      }

      // 2. HTML5 serializer selfClosing sync & WHATWG parseSrcsetUrls.
      assertEqual(
        JSON.stringify(api.html.parseSrcsetUrls('a.jpg (foo,bar) 1x, b.jpg 2x')),
        JSON.stringify(['a.jpg', 'b.jpg']),
        'parseSrcsetUrls must ignore commas inside parenthesized descriptors'
      );
      assertEqual(
        JSON.stringify(api.html.parseSrcsetUrls('a.jpg,\fb.jpg')),
        JSON.stringify(['a.jpg', 'b.jpg']),
        'parseSrcsetUrls must treat form feed U+000C as ASCII whitespace'
      );
      assertEqual(
        JSON.stringify(api.html.parseSrcsetUrls('a.jpg\u00A0b.jpg 1x')),
        JSON.stringify(['a.jpg\u00A0b.jpg']),
        'parseSrcsetUrls must not split on non-ASCII NBSP'
      );
      const serOut = api.html.serializeTokens([
        { type: 'start', tagName: 'svg', attrs: [] },
        { type: 'start', tagName: 'style', selfClosing: true, attrs: [] },
        { type: 'text', value: '<img src=x>' },
        { type: 'end', tagName: 'svg' },
      ]);
      assert(serOut.includes('<style />'), 'serializeTokens must emit /> when selfClosing is true: ' + serOut);
      assert(serOut.includes('&lt;img src=x&gt;'), 'serializeTokens shadow builder must stay synced with emitted />: ' + serOut);

      // 3. dom-convert & html-templates security & soundness.
      const svgMetaOut = await domConvert.convertProject({
        'index.html': '<svg><meta http-equiv="refresh" content="0;url=javascript:alert(1)"></svg>',
      });
      assert(!svgMetaOut['index.html'].includes('javascript:'), 'foreign-breakout <svg><meta refresh> must be blocked: ' + svgMetaOut['index.html']);

      const svgBreakScript = await domConvert.convertProject({
        'index.html': '<svg><p><script>window.x = 1;</script></svg>',
      });
      assert(/<script\s+src="/.test(svgBreakScript['index.html']), 'HTML breakout <svg><p><script> must use src=, not href=: ' + svgBreakScript['index.html']);

      const formShadowOut = await domConvert.convertProject({
        'index.html': '<form><input name="event"><input name="__r"><button id="b" onclick="return event.type === \'click\'">Go</button></form>',
      });
      const hJs = formShadowOut['index.handlers.js'] || '';
      assert(hJs.includes('return function(event)'), 'inlineHandlerLines must return closure from with() chain: ' + hJs);
      assert(!/with\s*\([^)]*\)\s*\{[^}]*__r\s*=/.test(hJs), '__r must stay outside with() blocks: ' + hJs);

      const plusAssignOut = await domConvert.convertProject({
        'app.js': 'location.href += location.hash; const sc = document.createElement("script"); sc.textContent += location.hash;',
      });
      assert(plusAssignOut['app.js'].includes('__safeNav'), 'location.href += tainted must be guarded: ' + plusAssignOut['app.js']);
      assert(plusAssignOut['app.js'].includes('blocked: unsafe dynamic script body'), 'script.textContent += tainted must be blocked: ' + plusAssignOut['app.js']);

      const animSetAttrOut = await domConvert.convertProject({
        'app.js': 'const a = document.createElementNS("http://www.w3.org/2000/svg", "animate"); a.setAttribute("attributeName", "href");',
      });
      assert(animSetAttrOut['app.js'].includes('blocked: unsafe setAttribute SVG animation'), 'SVG animate setAttribute(attributeName, href) must be blocked: ' + animSetAttrOut['app.js']);

      const hoistedVarOut = await domConvert.convertProject({
        'app.js': 'function f(c, xs) { if (c) { var h = "<ul>"; for (const x of xs) h += "<li>" + x + "</li>"; h += "</ul>"; document.body.innerHTML = h; } console.log(h); }',
      });
      assert(hoistedVarOut['app.js'].includes('var h ='), 'accumulator var referenced outside block must not be deleted: ' + hoistedVarOut['app.js']);

      const headerFooterOut = await domConvert.convertProject({
        'app.js': 'function f(xs) { var h = "<h1>Title</h1><ul>"; for (const x of xs) h += "<li>" + x + "</li>"; h += "</ul><footer>End</footer>"; document.body.innerHTML = h; }',
      });
      assert(headerFooterOut['app.js'].includes('Title') && headerFooterOut['app.js'].includes('End'),
        'header/footer markup in openLit/closeLit must not be dropped by loop accumulator: ' + headerFooterOut['app.js']);

      // 4. CSP derivation & prepare.js completeness.
      const csp1 = await cspDerive.derive(
        'const st = document.createElement("style"); st.textContent = location.hash; ' +
        'const sh = new CSSStyleSheet(); sh.replaceSync("body { " + location.hash + " }"); ' +
        'document.body.style.filter = "url(https://flt.example/f.svg#x)"; ' +
        'WebAssembly.instantiate(new Uint8Array(4)); ' +
        'const inp = document.createElement("input"); inp.type = "image"; inp.src = "https://inp.example/i.png";'
      );
      assert(csp1['img-src'].includes('*') && csp1['style-src'].includes('*') && csp1['font-src'].includes('*'),
        'dynamic style.textContent / replaceSync must widen img-src, style-src, and font-src to *');
      assert(csp1['img-src'].includes('https://flt.example'), 'style.filter url() must populate img-src');
      assert(csp1['img-src'].includes('https://inp.example'), 'DOM input.src must populate img-src');
      assert(csp1['script-src'].includes("'wasm-unsafe-eval'"), 'WebAssembly.instantiate must add wasm-unsafe-eval to script-src');

      const csp2 = await cspDerive.derive(
        '<style>.a { background-image: image-set("https://is1.example/a.png" 1x, "https://is2.example/b.avif" type("image/avif") 2x); }</style>' +
        '<a href="/go" ping="https://ping.example/p">go</a>' +
        '<svg><use href="https://use.example/s.svg#icon"></use></svg>' +
        '<link rel="preload" as="audioworklet" href="https://aw.example/w.js">'
      );
      assert(csp2['img-src'].includes('https://is1.example') && csp2['img-src'].includes('https://is2.example'),
        'CSS image-set() bare string URLs must populate img-src');
      assert(csp2['connect-src'].includes('https://ping.example'), '<a ping> must populate connect-src');
      assert(csp2['img-src'].includes('https://use.example'), 'SVG <use href> must populate img-src');
      assert(csp2['script-src'].includes('https://aw.example'), '<link preload as=audioworklet> must populate script-src');

      // 5. fetch-trace.js fixes.
      const ft1 = await fetchTrace.trace(
        'const x = new XMLHttpRequest(); x.open(window.m, "https://api.example/x#frag?fake=1"); ' +
        'if (location.hash === "#a") x.setRequestHeader("X-Mode", "a"); else x.setRequestHeader("X-Mode", "b"); x.send(); ' +
        'const req = new Request("https://api.example/y", { headers: { "X-Old": "1" } }); fetch(req, { headers: {} });'
      );
      const xhrReq = ft1.find(r => r.api === 'XMLHttpRequest');
      const fetchReq = ft1.find(r => r.api === 'fetch');
      assert(xhrReq && fetchReq, 'expected XMLHttpRequest and fetch records');
      assertEqual(xhrReq.method, '<dynamic>', 'dynamic XHR method must report <dynamic>, not GET');
      assertEqual(JSON.stringify(xhrReq.queryKeys), '[]', '#fragment must be stripped before searching for ?');
      assertEqual(xhrReq.headers['X-Mode'], 'a | b', 'mutually exclusive XHR header branches must merge with |');
      assertEqual(fetchReq.headers, null, 'fetch(req, { headers: {} }) must clear inherited Request headers');

      // 6. Analyzer UI security hardening checks (monaco-init.js & jsanalyze-bridge.js).
      const monacoSrc = fs.readFileSync(path.join(__dirname, '..', '..', 'analyzer', 'monaco-init.js'), 'utf8');
      const bridgeSrc = fs.readFileSync(path.join(__dirname, '..', '..', 'analyzer', 'jsanalyze-bridge.js'), 'utf8');
      assert(monacoSrc.includes("'--form-string'") && !monacoSrc.includes("push('-F'"), 'buildCurlCommand must use --form-string, never -F');
      assert(monacoSrc.includes("['--', shellSingleQuote(urls[ui])]"), 'buildCurlCommand must place -- before URLs');
      assert(monacoSrc.includes("req.api === 'WebTransport'"), 'buildCurlCommand must skip WebTransport');
      assert(monacoSrc.includes("k !== 'warnings'"), 'CSP tab count must exclude warnings array');
      assert(bridgeSrc.includes("e.name === 'AbortError'"), 'jsanalyze-bridge must rethrow AbortError');
    },
  },
  {
    name: 'design 44: D58 builtins soundness (string/regexp, array, core/Promise/structuredClone, object/Reflect, Map.groupBy) & witnessOnly SMT formulas',
    async fn() {
      const api = require('../src/index.js');
      const taintReport = require('../consumers/taint-report.js');

      const positiveCases = [
        ['string-at-NaN', `
          if ('abc'.at(NaN) === 'a') document.body.innerHTML = location.hash;
        `],
        ['string-split-zero-limit', `
          if ('a,b'.split(',', 0).length === 0) document.body.innerHTML = location.hash;
        `],
        ['string-split-maybeAbsent-undef', `
          const parts = location.hash.slice(1).split(':');
          if (parts[1] === undefined) document.body.innerHTML = parts[0];
        `],
        ['array-isArray-prototype', `
          if (Array.isArray(Array.prototype)) document.body.innerHTML = location.hash;
        `],
        ['array-fromAsync-rejects-throw', `
          Array.fromAsync(null).catch(() => { document.body.innerHTML = location.hash; });
        `],
        ['array-lastIndexOf-undef-fromIndex', `
          const a = ['x', 'y', 'x'];
          if (a.lastIndexOf('x', undefined) === 0) document.body.innerHTML = location.hash;
        `],
        ['atob-zero-arg-throws', `
          try { atob(); } catch (e) { document.body.innerHTML = location.hash; }
        `],
        ['structuredClone-fn-throws', `
          try { structuredClone(() => {}); } catch (e) { document.body.innerHTML = location.hash; }
        `],
        ['structuredClone-strips-frozen', `
          const o = Object.freeze({ a: location.hash });
          const c = structuredClone(o);
          if (!Object.isFrozen(c)) document.body.innerHTML = c.a;
        `],
        ['promise-try-non-callable-rejects', `
          Promise.try(123).catch(() => { document.body.innerHTML = location.hash; });
        `],
        ['promise-any-aggregate-errors', `
          Promise.any([Promise.reject(location.hash)]).catch(e => {
            document.body.innerHTML = e.errors[0];
          });
        `],
        ['promise-finally-rejected-propagation', `
          Promise.resolve('safe').finally(() => Promise.reject(location.hash))
            .catch(e => { document.body.innerHTML = e; });
        `],
        ['object-keys-zero-arg-throws', `
          try { Object.keys(); } catch (e) { document.body.innerHTML = location.hash; }
        `],
        ['object-groupBy-nullProto-and-dynamic', `
          const g = Object.groupBy([location.hash, 'safe'], (v) => v === 'safe' ? 'ok' : window.dynKey);
          if (Object.getPrototypeOf(g) === null) document.body.innerHTML = g.ok[0];
        `],
        ['map-groupBy-string-iterable', `
          const m = Map.groupBy('ab', ch => ch);
          if (m.get('a')[0] === 'a') document.body.innerHTML = location.hash;
        `],
        ['reflect-non-object-throws', `
          try { Reflect.get(1, 'a'); } catch (e) { document.body.innerHTML = location.hash; }
        `],
        ['reflect-construct-user-class', `
          class Box { constructor(v) { this.v = v; } }
          const b = Reflect.construct(Box, [location.hash]);
          document.body.innerHTML = b.v;
        `],
        ['witnessOnly-no-false-refutation-join', `
          const items = JSON.parse(location.hash.slice(1));
          const s = items.map(x => x.a).join(',');
          if (s === 'x,y') document.body.innerHTML = location.hash;
        `],
        ['witnessOnly-no-false-refutation-forEach', `
          const items = JSON.parse(location.hash.slice(1));
          let h = '<ul>';
          items.forEach(x => { h += '<li>' + x.name + '</li>'; });
          if (h === '<ul>') document.body.innerHTML = location.hash;
        `],
      ];
      for (const [label, code] of positiveCases) {
        const res = await api.analyze(code, { z3: true });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }

      // Witness-only formula must still synthesize exact valid JSON PoC while
      // never classifying a failed witness-only attempt as `infeasible`.
      const pocRes = await taintReport.analyze(`
        const items = JSON.parse(location.hash.slice(1));
        document.body.innerHTML = items.map(x => '<b>' + x.v + '</b>').join('');
      `, { contextUrl: 'https://example.com/' });
      assertEqual(pocRes.flows.length, 1);
      assertEqual(pocRes.flows[0].poc.verdict, 'synthesised');
      const parsed = JSON.parse(pocRes.flows[0].poc.bindings.url.slice(1));
      assert(Array.isArray(parsed) && parsed[0] && parsed[0].v.includes('alert(1)'),
        'witnessOnly join must synthesize valid JSON array PoC');
    },
  },
  {
    name: 'design 45: D59 short-circuit operand refinement, for-in key allocation separation, summary recency, canonical array indices, bounded OneOf shift/slice, expando singleton keys, XHR defaults, tautology folding & cooperative abort',
    fn: async () => {
      // Every program here holds a real flow; none may be lost.
      const positiveCases = [
        // Short-circuit operand registers are dead on the rhs path, so the
        // joined lhs value must never refute the `&&` true edge.
        ['shortcircuit-and-callback', `window.addEventListener('message', function (e) { var a = e.data; if (a == 4 && a == 4) document.body.innerHTML = location.hash; });`],
        ['shortcircuit-xhr-this', `var el = document.getElementById('o'); var xhr = new XMLHttpRequest(); xhr.onreadystatechange = function () { if (this.readyState == 4 && this.status == 200) el.innerHTML = this.responseText; }; xhr.open('GET', '/x'); xhr.send();`],
        ['shortcircuit-not-or', `function f(o) { if (!(o.k !== 4 || o.m !== 2)) document.body.innerHTML = location.hash; } f({ k: Math.random() > 0.5 ? 4 : 5, m: 2 });`],
        // Fresh expando keys are tracked as singleton keys; delete clears them.
        ['expando-dynkey', `const el = document.createElement('div'); const k = 'x' + Math.random(); el[k] = location.hash; document.body.innerHTML = el[k];`],
        ['delete-expando-singleton', `const el = document.createElement('div'); const k = 'y' + Math.random(); el[k] = 'safe'; delete el[k]; el[k] = location.hash; document.body.innerHTML = el[k];`],
        // Exact for-in keys qualify allocation sites: a deep clone keeps the
        // per-key sub-objects apart without losing the tainted one.
        ['forin-deep-clone-per-key', `
          function ext(dst, src) { for (const k in src) { const v = src[k]; if (v && typeof v === 'object') { dst[k] = ext(dst[k] || {}, v); } else dst[k] = v; } return dst; }
          const o = ext({}, { a: { s: 'safe' }, b: { t: location.hash } });
          document.body.innerHTML = o.b.t;`],
        // A re-allocated (summary) cell must not be narrowed by truthiness.
        ['loop-realloc-array-no-narrow', `
          let keep = []; const n = Number(location.search) || 3; for (let i = 0; i < n; i++) { const a = []; if (i || Math.random() > 0.5) a.push(location.hash); keep.push(a); }
          if (keep[0][0]) document.body.innerHTML = keep[0][0];`],
        ['ctor-reused-summary', `function B(v) { this.v = v; } const xs = []; const n = Number(location.search) || 2; for (let i = 0; i < n; i++) xs.push(new B((i || Math.random() > 0.5) ? location.hash : 'safe')); document.body.innerHTML = xs[0].v;`],
        // A numeric dynamic key may name a numeric-string field.
        ['numeric-dyn-read', `const o = { 0: 'safe', 1: location.hash }; const i = Math.floor(Math.random() * 2); document.body.innerHTML = o[i];`],
        // Bounded OneOf lengths stay exact through shift/slice.
        ['shift-oneof', `const a = Math.random() > 0.5 ? ['s'] : ['s', location.hash]; a.shift(); if (a[0]) document.body.innerHTML = a[0];`],
        ['slice-oneof', `const a = Math.random() > 0.5 ? ['s'] : ['s', location.hash]; const b = a.slice(1); if (b[0]) document.body.innerHTML = b[0];`],
      ];
      for (const [label, code] of positiveCases) {
        const res = await api.analyze(code);
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }

      // Precision: none of these can reach a sink with attacker data.
      const negativeCases = [
        ['shortcircuit-and-contradiction', `function f(o) { if (o.k === 5 && o.m === 2) document.body.innerHTML = location.hash; } f({ k: 4, m: 2 });`],
        ['forin-clone-safe-key', `
          function ext(dst, src) { for (const k in src) { const v = src[k]; if (v && typeof v === 'object') { dst[k] = ext(dst[k] || {}, v); } else dst[k] = v; } return dst; }
          const o = ext({}, { a: { s: 'safe' }, b: { t: location.hash } });
          document.body.innerHTML = o.a.s;`],
        // Expando properties of an array are not elements.
        ['array-expando-not-element', `const a = ['safe']; a.extra = location.hash; for (let i = 0; i < a.length; i++) document.body.innerHTML = a[i];`],
        ['xhr-defaults', `const x = new XMLHttpRequest(); if (x.responseType !== '' || x.withCredentials || x.timeout !== 0) document.body.innerHTML = location.hash;`],
        ['tautology-fold', `const h = location.hash; let s = 'a'; if (h === 'x') s = 'b'; else s = 'c'; document.body.innerHTML = s;`],
      ];
      for (const [label, code] of negativeCases) {
        const res = await api.analyze(code);
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.taintFlows.length, 0, label + ' must report 0 flows');
      }

      // Cooperative cancellation: a timer-driven abort is observed while
      // the worklist runs (the engine yields to the macrotask queue).
      const heavy = 'var s = 0;\n' + Array.from({ length: 1500 }, (_, i) =>
        'function f' + i + '(x) { return x + ' + i + '; } s = f' + i + '(s);').join('\n');
      let abortName = null;
      try {
        await api.analyze(heavy, { signal: AbortSignal.timeout(1) });
      } catch (e) {
        abortName = e.name;
      }
      assertEqual(abortName, 'AbortError', 'AbortSignal.timeout must interrupt a running analysis');
    },
  },
  {
    name: 'design 46: D60 soundness fixes (overlaysDelta shape-split & writtenHeapKeys, expando defineProperty/Reflect.set/Object.assign/untracked-alias, accessor liveSlots, readExactVariantProp prototypes, -0 truthiness, summary Array mutators)',
    fn: async () => {
      const positiveCases = [
        // construct.js shape-splitting escape check must iterate `overlaysDelta().keys`
        // so escaped `this` cells are never deleted from the heap.
        ['ctor-escape-multi-shape', `
          let leaked;
          function Box(flag, v) { leaked = this; if (flag) { this.a = v; } else { this.b = 'safe'; } }
          new Box(Math.random() > 0.5, location.hash);
          document.body.innerHTML = leaked.a;`],
        // Untracked DOM alias write must invalidate `sk:` fast-path and propagate value.
        ['sk-untracked-alias-write', `
          const el = document.getElementById('x');
          const k = 'x' + Math.random();
          el[k] = { v: 'safe' };
          window.addEventListener('click', (ev) => {
            ev.target[k] = { v: location.hash };
            document.body.innerHTML = el[k].v;
          });`],
        // Dynamic expando keys via Object.defineProperty, Reflect.defineProperty, Reflect.set, Object.assign.
        ['defineProperty-expando-dom', `
          const el = document.getElementById('x');
          const k = 'x' + Math.random();
          Object.defineProperty(el, k, { value: { p: location.hash }, configurable: true });
          document.body.innerHTML = el[k].p;`],
        ['defineProperty-expando-window', `
          const k = 'jQuery' + Math.random();
          Object.defineProperty(window, k, { value: { payload: location.hash }, configurable: true });
          document.body.innerHTML = window[k].payload;`],
        ['reflect-defineProperty-expando-dom', `
          const el = document.getElementById('x');
          const k = 'x' + Math.random();
          Reflect.defineProperty(el, k, { value: { p: location.hash }, configurable: true });
          document.body.innerHTML = el[k].p;`],
        ['reflect-set-expando-dom', `
          const el = document.getElementById('x');
          const k = 'x' + Math.random();
          Reflect.set(el, k, { v: location.hash });
          document.body.innerHTML = el[k].v;`],
        ['object-assign-expando-dom', `
          const el = document.getElementById('x');
          const k = 'x' + Math.random();
          const src = {}; src[k] = { v: location.hash };
          Object.assign(el, src);
          document.body.innerHTML = el[k].v;`],
        // Helper reading a property with a getter must preserve outer liveSlots (including across repeated calls).
        ['getter-liveSlots-across-helper', `
          function outer() {
            var x = 'safe';
            var o = { get p() { return x; } };
            function readP(obj) { return obj.p; }
            readP(o);
            x = location.hash;
            document.body.innerHTML = readP(o);
          }
          outer();`],
        // readExactVariantProp must not treat Array built-in methods or mutated Object.prototype as undefined.
        ['readExactVariantProp-array-builtin', `
          const pool = [[location.hash], { push: 1 }];
          const x = pool[Math.floor(Math.random() * 2)];
          if (x.push !== undefined) {
            if (Array.isArray(x)) document.body.innerHTML = x[0];
          }`],
        ['readExactVariantProp-mutated-obj-proto', `
          Object.prototype.magic = 1;
          const pool = [{ val: location.hash }, { magic: 2, val: 'safe' }];
          const x = pool[Math.floor(Math.random() * 2)];
          if (x.magic === 1) document.body.innerHTML = x.val;`],
        // Falsy Number narrowing must keep -0.
        ['falsy-number-neg-zero-object-is', `
          const n = window.innerWidth;
          if (n) {} else { if (Object.is(n, -0)) document.body.innerHTML = location.hash; }`],
        ['falsy-number-neg-zero-div', `
          const n = window.innerWidth;
          if (n) {} else { if (1 / n === -Infinity) document.body.innerHTML = location.hash; }`],
        // Summary Array cell mutators must perform weak updates so sibling instances retain their elements.
        ['summary-array-shift-preserves-sibling', `
          const arrs = [];
          for (let i = 0; i < 2; i++) {
            const a = [location.hash, 'safe'];
            arrs.push(a);
          }
          arrs[0].shift();
          document.body.innerHTML = arrs[1][0];`],
      ];
      for (const [label, code] of positiveCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assert(res.taintFlows.length >= 1, label + ' must preserve taint flow');
      }
    },
  },
  {
    name: 'design 47: D61 Opaque(Function).call/apply thisArg isolation & 0-param callback deduplication',
    fn: async () => {
      // `fn.call(thisArg, cb)` where `fn` is Opaque('Function') must NOT treat
      // `thisArg` (arg 0) as a callback invoked with opaque arguments, while
      // still walking real callback arguments (arg 1+).
      const noThisInvoke = `
        function neverCalledWithSink(x) { if (x === 'secret') document.body.innerHTML = location.hash; }
        const ext = window.unknownFn;
        if (typeof ext === 'function') {
          ext.call(neverCalledWithSink, 123);
        }
      `;
      const rNo = await api.analyze(noThisInvoke, { z3: false });
      assertEqual(rNo.partial, false, 'Opaque(Function).call must complete');
      assertEqual(rNo.taintFlows.length, 0, 'Opaque(Function).call must not invoke thisArg as callback');

      const realCbArg = `
        const ext = window.unknownFn;
        if (typeof ext === 'function') {
          ext.call({}, function () { document.body.innerHTML = location.hash; });
        }
      `;
      const rCb = await api.analyze(realCbArg, { z3: false });
      assertEqual(rCb.partial, false, 'Opaque(Function).call with callback arg must complete');
      assert(rCb.taintFlows.length >= 1, 'Opaque(Function).call must still walk callback arg 1+');

      // Identical 0-param closure assigned to multiple XHR handlers still finds
      // sinks inside the handler while deduplicating redundant registrations.
      const dedupXhr = `
        const xhr = new XMLHttpRequest();
        const h = function () { document.body.innerHTML = xhr.responseText; };
        xhr.onload = h;
        xhr.onerror = h;
        xhr.onabort = h;
        xhr.ontimeout = h;
        xhr.open('GET', 'https://example.com');
        xhr.send();
      `;
      const rXhr = await api.analyze(dedupXhr, { z3: false });
      assertEqual(rXhr.partial, false, 'dedup XHR 0-param handler must complete');
      assert(rXhr.taintFlows.length >= 1, 'dedup XHR 0-param handler must preserve taint flow');
    },
  },
  {
    name: 'design 48: D62 read-footprint summary caching, getPrototypeOf builtinProtoTouched precision, domMutations/stringLiterals dedup, callback dirty tracking & pre-interned SMT constants',
    fn: async () => {
      // 1. Read-footprint summary cache invalidation soundness: mutating a cell
      //    read by `readBox` must miss the cached summary and observe the new taint,
      //    while mutating an unrelated object hits the footprint summary cache.
      const fpSound = `
        const box = { v: 'safe' };
        const other = { n: 0 };
        function readBox(b) { return b.v; }
        const r1 = readBox(box);
        other.n = 1;
        const r2 = readBox(box);
        box.v = location.hash;
        const r3 = readBox(box);
        document.body.innerHTML = r3;
      `;
      const rFp = await api.analyze(fpSound, { z3: false });
      assertEqual(rFp.partial, false, 'footprint cache invalidation must complete');
      assert(rFp.taintFlows.length >= 1, 'mutating read-footprint cell must invalidate cached summary');

      // 2. Read-footprint mutating callee soundness: a mutating helper cached by
      //    read-footprint must still apply its writes onto the caller's updated heap
      //    without clobbering unrelated writes.
      const fpMut = `
        const target = { x: 'init' };
        const side = { y: 'safe' };
        function touch(o, v) { o.x = v; return o.x; }
        touch(target, 'safe');
        side.y = location.hash;
        touch(target, 'safe');
        document.body.innerHTML = side.y;
      `;
      const rFpMut = await api.analyze(fpMut, { z3: false });
      assertEqual(rFpMut.partial, false, 'footprint mutating callee must complete');
      assert(rFpMut.taintFlows.length >= 1, 'replayed mutating summary must preserve unrelated caller heap writes');

      // 3. Object.getPrototypeOf alone must not poison builtinProtoTouched,
      //    while a real mutation to Object.prototype still propagates.
      const protoMut = `
        const p = Object.getPrototypeOf({});
        p.injected = location.hash;
        const fresh = {};
        document.body.innerHTML = fresh.injected;
      `;
      const rProto = await api.analyze(protoMut, { z3: false });
      assertEqual(rProto.partial, false, 'mutated prototype via getPrototypeOf must complete');
      assert(rProto.taintFlows.length >= 1, 'mutating Object.prototype via getPrototypeOf must still propagate taint');

      // 4. domMutations deduplication keeps distinct setAttribute attribute names separate
      //    while collapsing repeated identical calls in loops.
      const domDedup = `
        const el = document.createElement('a');
        function setA(k, v) { el.setAttribute(k, v); }
        for (let i = 0; i < 5; i++) {
          setA('id', 'x');
          setA('href', 'https://example.com');
        }
      `;
      const rDom = await api.analyze(domDedup, { z3: false });
      const setAttrs = rDom.domMutations.filter(m => m.kind === 'setAttribute');
      assertEqual(setAttrs.length, 2, 'setAttribute with distinct concrete attr names must stay separate and dedup loop repeats');

      // 5. Pre-interned SMT constants are frozen and structurally equal.
      assert(Object.isFrozen(api.smt.mkConst(true)), 'mkConst(true) must be frozen');
      assertEqual(api.smt.mkConst(0), api.smt.mkConst(0), 'mkConst(0) must return pre-interned singleton');
      assertEqual(api.smt.mkConst(0).expr, '0', 'mkConst(0).expr must serialize to 0');
    },
  },
  {
    name: 'design 49: D63 browser HTML UMD globals, Interval/Top truthiness & UnOp/BinOp precision, OneOf split/unshift/exact-loops, primitive Opaque lattice, cellsEquivalentForCache, & expando key-pattern precision',
    fn: async () => {
      const D = require('../src/domain.js');
      const { computeBinOp } = require('../src/transfer/operators.js');
      const taintReport = require('../consumers/taint-report.js');

      // 1. Complete browser HTML resolves undeclared UMD module/exports/define to undefined;
      //    standalone JS and HTML with unloaded external scripts keep them opaque.
      const htmlComplete = '<!doctype html><html><body><script>var a = typeof module; var b = typeof exports; var c = typeof define; if (typeof module === "object" && module.exports) { document.body.innerHTML = location.hash; }</script></body></html>';
      const rHtml = await api.analyze({ 'index.html': htmlComplete }, { z3: false });
      assertEqual(rHtml.mayBe.a && rHtml.mayBe.a.value, 'undefined', 'complete HTML typeof module must be undefined');
      assertEqual(rHtml.mayBe.b && rHtml.mayBe.b.value, 'undefined', 'complete HTML typeof exports must be undefined');
      assertEqual(rHtml.mayBe.c && rHtml.mayBe.c.value, 'undefined', 'complete HTML typeof define must be undefined');
      assertEqual(rHtml.taintFlows.length, 0, 'dead CJS UMD branch in complete HTML must not emit flows');

      const rStandalone = await api.analyze('if (typeof module === "object" && module.exports) { document.body.innerHTML = location.hash; }', { z3: false });
      assert(rStandalone.taintFlows.length >= 1, 'standalone JS must still treat module as opaque');

      const htmlUnloaded = '<!doctype html><html><head><script src="https://cdn.example/umd.js"></script></head><body><script>if (typeof define === "function") { document.body.innerHTML = location.hash; }</script></body></html>';
      const rUnloaded = await api.analyze({ 'index.html': htmlUnloaded }, { z3: false });
      assert(rUnloaded.taintFlows.length >= 1, 'HTML with unloaded external script must keep define opaque');

      // 2. Interval truthiness narrowing on short-circuit `while (arr.length && arr[0] === "*")`:
      //    after `arr.length` widens to Interval(0, Infinity), falsy `arr.length` narrows to 0
      //    and must NOT enter the loop body when elements are provably disjoint from "*".
      const rShortCircuit = await api.analyze(`
        const arr = ['html'];
        for (let i = 0; i < (window.n || 0); i++) arr.unshift('text');
        let hit = false;
        while (arr.length && arr[0] === '*') {
          hit = true;
          arr.shift();
        }
        if (hit) document.body.innerHTML = location.hash;
        const hasScript = arr.includes('script');
        if (hasScript) document.body.innerHTML = location.search;
      `, { z3: false });
      assertEqual(rShortCircuit.taintFlows.length, 0,
        'Interval falsy narrowing + widened includes provable-miss must prevent unreachable sink');

      // 3. Unary + / - / ~ on widened Intervals & OneOf never collapse to Top;
      //    numeric `+` with Disjunct stays numeric; OneOf(string).split preserves exact parts.
      const rCounter = await api.analyze(`
        let n = 0;
        for (let i = 0; i < (window.m || 0); i++) { ++n; }
        const t = typeof n;
        const k = (window.f ? 'text html' : 'text json').split(' ');
        const second = k[1];
        if (second === 'script') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rCounter.mayBe.t && rCounter.mayBe.t.value, 'number', '++n on widened counter must stay number (not Top)');
      assertEqual(rCounter.taintFlows.length, 0, 'OneOf(string).split must keep exact element set and refute "script"');

      const dPlus = computeBinOp('+', D.join(D.interval(0, Infinity), D.opaque([], 'Number')), D.concrete(1, 'number'));
      assert(dPlus.kind !== D.V.TOP, 'Disjunct(Interval | Number) + 1 must not collapse to Top');

      // 4. Primitive Opaque lattice consistency (leq + widen) & KEY_LIST string-typed array join.
      const opqStr = D.opaque([], 'String');
      const opqBool = D.opaque([], 'Boolean');
      const opqNum = D.opaque([], 'Number');
      assertEqual(D.leq(D.concrete('abc', 'string'), opqStr), true, 'Concrete(string) <= plain Opaque(String)');
      assertEqual(D.leq(D.oneOf(['a', 'b'], 'string'), opqStr), true, 'OneOf(string) <= plain Opaque(String)');
      assertEqual(D.leq(D.concrete(false, 'boolean'), opqBool), true, 'Concrete(boolean) <= plain Opaque(Boolean)');
      assertEqual(D.leq(D.interval(0, Infinity), opqNum), true, 'Interval <= plain Opaque(Number)');
      const wStr = D.widen(D.join(opqStr, D.concrete('a', 'string')), D.concrete('b', 'string'));
      assertEqual(wStr.kind, D.V.OPAQUE);
      assertEqual(wStr.typeName, 'String');
      const klJoin = D.join(D.keyList(['a'], false), D.keyList(['b'], false));
      assertEqual(klJoin.kind, D.V.OPAQUE);
      assertEqual(klJoin.typeName, 'Array');
      assertEqual(klJoin.innerType, 'String');

      // 5. Structural HeapCell equivalence for cache & fresh expando non-pollution.
      const c1 = Object.freeze({ kind: 'Object', fields: Object.freeze({ a: D.concrete('x', 'string') }), typeName: 'Object', origin: null });
      const c2 = Object.freeze({ kind: 'Object', fields: Object.freeze({ a: D.concrete('x', 'string') }), typeName: 'Object', origin: null });
      assertEqual(D.cellsEquivalentForCache(c1, c2), true, 'independently-allocated identical HeapCells must be cache-equivalent');

      // 6. Browser source invariant for location.href produces realistic https:// PoC on innerHTML.
      const rHref = await api.analyze('document.body.innerHTML = location.href;');
      const eHref = await taintReport.synthesisePocs(rHref);
      assertEqual(eHref.taintFlows.length, 1);
      assert(eHref.taintFlows[0].poc && eHref.taintFlows[0].poc.exploitUrl &&
        /^https?:\/\//.test(eHref.taintFlows[0].poc.exploitUrl),
        'location.href innerHTML PoC should carry http(s):// prefix');
    },
  },
  {
    name: 'design 50: D64 Node/DocumentFragment/Element.matches TypeDB, htmlDomIndex nodeName resolution, numeric-vs-strPattern expando disjointness, & cross-type strict equality SMT folding',
    fn: async () => {
      const taintReport = require('../consumers/taint-report.js');

      // 1. Node.cloneNode, DocumentFragment.querySelectorAll, Element.matches return typed values.
      const rDom = await api.analyze(`
        const frag = document.createDocumentFragment();
        const cloned = frag.cloneNode(true);
        const list = frag.querySelectorAll('span');
        const m = document.body.matches('body');
        const tM = typeof m;
      `, { z3: false });
      assertEqual(rDom.mayBe.tM && rDom.mayBe.tM.value, 'boolean', 'Element.matches must return Boolean');
      const clonedOpaques = rDom.assumptions.filter(a => a.reason === 'opaque-call');
      assertEqual(clonedOpaques.length, 0, 'cloneNode / DocumentFragment.querySelectorAll / matches must resolve in TypeDB without opaque-call');

      // 2. htmlDomIndex.byId narrows element.nodeName / tagName / localName to exact HTML tag.
      const rTag = await api.analyze({
        'index.html': '<!doctype html><html><body><div id="box"></div><script>var el = document.getElementById("box"); var nn = el.nodeName; var ln = el.localName; if (nn === "TABLE") { document.body.innerHTML = location.hash; }</script></body></html>',
      }, { z3: false });
      assertEqual(rTag.mayBe.nn && rTag.mayBe.nn.value, 'DIV', 'div#box.nodeName must resolve to DIV');
      assertEqual(rTag.mayBe.ln && rTag.mayBe.ln.value, 'div', 'div#box.localName must resolve to div');
      assertEqual(rTag.taintFlows.length, 0, 'unreachable TABLE branch on <div id="box"> must not emit flows');

      // 3. Cross-type strict equality (`false === strSym`) folds to false without emitting
      //    ill-sorted SMT `(= false |str|)` so downstream Z3 PoC synthesis succeeds.
      const rAttr = await api.analyze(`
        const next = new URLSearchParams(location.search).get('next') || '/';
        const a = document.createElement('a');
        if (next === false) {
          a.removeAttribute('href');
        } else {
          a.setAttribute('href', next);
        }
      `);
      const eAttr = await taintReport.synthesisePocs(rAttr, { contextUrl: 'https://example.com/' });
      assertEqual(eAttr.taintFlows.length, 1, 'setAttribute(href, next) must emit flow');
      assertEqual(eAttr.taintFlows[0].poc && eAttr.taintFlows[0].poc.verdict, 'synthesised',
        'false === next guard must not poison pathFormula with Bool/String sort mismatch');
      assert(eAttr.taintFlows[0].poc.exploitUrl &&
        eAttr.taintFlows[0].poc.exploitUrl.includes('next=javascript%3Aalert(1)'),
        'synthesized exploit URL must carry javascript: payload: ' + eAttr.taintFlows[0].poc.exploitUrl);

      // 4. Numeric index on untracked opaque object does not pull non-numeric strPattern expando writes.
      const rExp = await api.analyze(`
        const k = 'jQuery410' + Math.random();
        const u = window.unknownNode;
        u[k] = { evil: location.hash };
        const arr = window.unknownList;
        let v;
        for (let i = 0; i < (window.n || 0); i++) { v = arr[i]; }
        if (v && v.evil) document.body.innerHTML = v.evil;
      `, { z3: false });
      assertEqual(rExp.taintFlows.length, 0,
        'numeric index read must not match non-numeric "jQuery410..." expando pattern in dom:__untracked_writes__');
    },
  },
  {
    name: 'design 51: D65 whole-URL location.href scheme safety (W), multi-domCell preservation & callback target separation, Disjunct for-in KEY_LISTs, & XHR setRequestHeader / string POST bodyFields',
    fn: async () => {
      const D = require('../src/domain.js');
      const fetchTrace = require('../consumers/fetch-trace.js');

      // 1. Direct whole-URL location.href into a.href is scheme-safe ('W' -> 0 flows),
      //    while concatenation (location.href += hash), slice, innerHTML, and script.src still emit flows.
      const rDirect = await api.analyze('var a = document.createElement("a"); a.href = location.href;', { z3: false });
      assertEqual(rDirect.taintFlows.length, 0, 'direct a.href = location.href must not report javascript: XSS');
      const rHtml = await api.analyze('document.body.innerHTML = location.href;', { z3: false });
      assertEqual(rHtml.taintFlows.length, 1, 'innerHTML = location.href must still emit flow');
      const rSlice = await api.analyze('var a = document.createElement("a"); a.href = location.href.slice(1);', { z3: false });
      assertEqual(rSlice.taintFlows.length, 1, 'a.href = location.href.slice(1) must still emit flow');
      const rScript = await api.analyze('var s = document.createElement("script"); s.src = location.href;', { z3: false });
      assertEqual(rScript.taintFlows.length, 1, 'script.src = location.href must still emit flow');

      // 2. D.join preserves distinct domCell identities in Disjunct and registerCallback keeps
      //    per-element listeners separate so shared dispatchers reach every registered element.
      const d1 = D.withDomCell(D.opaque([], 'HTMLButtonElement'), 'dom:getElementById(b1)');
      const d2 = D.withDomCell(D.opaque([], 'HTMLButtonElement'), 'dom:getElementById(b2)');
      const dj = D.join(d1, d2);
      assertEqual(dj.kind, D.V.DISJUNCT, 'joining two distinct domCells must preserve both in Disjunct');
      assertEqual(dj.variants.length, 2);

      const rMultiBtn = await api.analyze({
        'index.html': [
          '<!doctype html><html><body>',
          '<button id="b1"></button><button id="b2"></button>',
          '<script>',
          '  var exp = "k_" + Math.random();',
          '  function bind(id, fn) {',
          '    var el = document.getElementById(id);',
          '    el[exp] = fn;',
          '    el.addEventListener("click", function () { el[exp](); });',
          '  }',
          '  bind("b1", function () { document.body.innerHTML = location.hash; });',
          '  bind("b2", function () { document.body.innerHTML = location.search; });',
          '</script></body></html>',
        ].join('\n'),
      }, { z3: false });
      assertEqual(rMultiBtn.taintFlows.length, 2,
        'shared addEventListener helper across two distinct elements must reach both handlers');

      // 3. Disjunct for-in over object | undefined preserves exact string keys without O:? or undefined.
      const rForIn = await api.analyze(`
        const map = window.flag ? { click: 1, load: 2 } : undefined;
        for (const k in map) {
          if (k === undefined || typeof k !== 'string' || k === 'script') {
            document.body.innerHTML = location.hash;
          }
        }
      `, { z3: false });
      assertEqual(rForIn.taintFlows.length, 0,
        'for-in over Disjunct(exactObj | undefined) must iterate only exact own keys');

      // 4. fetch-trace parses form-urlencoded, JSON, and strPattern POST bodyFields and keeps
      //    looped XMLHttpRequest.setRequestHeader calls correlated per header name.
      const fetches = await fetchTrace.trace(`
        const x1 = new XMLHttpRequest();
        x1.open('POST', 'https://api.example/form');
        const hdrs = { 'Content-Type': 'application/x-www-form-urlencoded', 'X-Mode': 'strict' };
        for (const h in hdrs) x1.setRequestHeader(h, hdrs[h]);
        x1.send('username=alice&role=viewer');

        fetch('https://api.example/json', {
          method: 'POST',
          headers: { 'Content-Type': 'application/json' },
          body: JSON.stringify({ user: 'bob', active: true }),
        });

        fetch('https://api.example/dyn', {
          method: 'POST',
          body: 'user=carol&note=' + location.hash,
        });
      `, { z3: false });
      assertEqual(fetches.length, 3);
      assertEqual(fetches[0].headers['Content-Type'], 'application/x-www-form-urlencoded');
      assertEqual(fetches[0].headers['X-Mode'], 'strict');
      assertEqual(fetches[0].bodyFields.username, 'alice');
      assertEqual(fetches[0].bodyFields.role, 'viewer');
      assertEqual(fetches[1].bodyFields.user, 'bob');
      assertEqual(fetches[1].bodyFields.active, 'true');
      assertEqual(fetches[2].bodyFields.user, 'carol');
      assert(String(fetches[2].bodyFields.note).includes('tainted'),
        'dynamic strPattern POST field must surface tainted tag: ' + JSON.stringify(fetches[2].bodyFields));
    },
  },
  {
    name: 'design 52: D66 ECMAScript semantics & precision (defineProperty prototype preservation, Object(v) identity, per-key array/forEach separation, arg-disjoint allocation, case-folding refinement, concrete replace(pat, fn), builtin instanceof/closed ctors/Error.prototype, bounded Object.keys, & standalone Request)',
    fn: async () => {
      const cspDerive = require('../consumers/csp-derive.js');
      const fetchTrace = require('../consumers/fetch-trace.js');

      // 1. Babel `_createClass` pattern: `Object.defineProperty(Fn, 'prototype', { writable: false })`
      //    must preserve `Fn.prototype` (and `Fn.name`/`Fn.length`) instead of overwriting with `undefined`.
      const rProto = await api.analyze(`
        function Box(v) { this.v = v; }
        Box.prototype.get = function () { return this.v; };
        Object.defineProperty(Box, 'prototype', { writable: false });
        var b = new Box('ok');
        if (b.get() !== 'ok') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rProto.taintFlows.length, 0, 'defineProperty(Fn, "prototype", { writable: false }) must preserve Fn.prototype');

      // 2. ECMA-262 §20.1.1.1: `Object(obj) === obj` and `new Object(obj) === obj` for existing objects.
      const rObjId = await api.analyze(`
        var x = { a: 1 };
        if (Object(x) !== x || new Object(x) !== x) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rObjId.taintFlows.length, 0, 'Object(x) and new Object(x) must return x itself');

      // 3. Per-key allocation & closure-env separation in indexed array loops / forEach
      //    (e.g. `reduceDescriptors` wrapping prototype methods in distinct getters).
      const rDesc = await api.analyze(`
        var proto = { a: function () { return 'A'; }, b: function () { return 'B'; } };
        var descs = Object.getOwnPropertyDescriptors(proto);
        var ks = Object.keys(descs);
        for (var i = 0; i < ks.length; i++) {
          var k = ks[i];
          (function (desc, key) {
            var fn = desc.value;
            descs[key] = { get: function () { return fn; } };
          })(descs[k], k);
        }
        Object.defineProperties(proto, descs);
        if (proto.a() !== 'A' || proto.b() !== 'B') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rDesc.taintFlows.length, 0, 'per-key descriptor getters in indexed array loops must stay separated');

      // 4. Non-recursive argument-disjoint allocation prevents destination/source aliasing
      //    across sequential wrapper calls (`step2 = wrap(defaults, wrap(user, {}))`).
      const rMerge = await api.analyze(`
        function merge() {
          var out = {};
          for (var i = 0; i < arguments.length; i++) {
            var src = arguments[i];
            if (!src) continue;
            var ks = Object.keys(src);
            for (var j = 0; j < ks.length; j++) out[ks[j]] = src[ks[j]];
          }
          return out;
        }
        function wrap(a, b) { return merge(a, b); }
        var step1 = wrap({ x: 'user' }, {});
        var step2 = wrap({ d: 'def' }, step1);
        if (step1.d !== undefined || step2.d !== 'def' || step2.x !== 'user') {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rMerge.taintFlows.length, 0, 'sequential merge(defaults, merge(user, {})) must not alias destination with argument');

      // 5. Case-folding equality refinement on finite OneOf string sets.
      const rCase = await api.analyze(`
        var k = location.hash ? 'X-Client' : 'Accept';
        if (k.toLowerCase() === 'x-client') {
          if (k !== 'X-Client') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rCase.taintFlows.length, 0, 'k.toLowerCase() === "x-client" must narrow OneOf to "X-Client"');

      // 6. Concrete `String.prototype.replace(pat, fn)` / `replaceAll(pat, fn)` folds exact strings.
      const rRepl = await api.analyze(`
        function toCamel(s) {
          return s.toLowerCase().replace(/[-_\\s]([a-z\\d])(\\w*)/g, function (_, a, b) {
            return a.toUpperCase() + b;
          });
        }
        var o = {};
        Object.defineProperty(o, 'get' + toCamel(' Content-Type'), { value: function () { return 'application/json'; } });
        if (o.getContentType() !== 'application/json') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rRepl.taintFlows.length, 0, 'concrete String.prototype.replace with function replacer must fold exact result');

      // 7. Built-in constructor `instanceof`, closed intrinsic ctor statics (`Object.isBuffer`),
      //    and spec-closed `Error.prototype` (`CustomError.response === undefined`).
      const rBuiltin = await api.analyze(`
        var plain = { a: 1 };
        function CustomErr(msg) { this.message = msg; }
        CustomErr.prototype = Object.create(Error.prototype);
        var ce = new CustomErr('boom');
        if (plain instanceof FormData) document.body.innerHTML = location.hash;
        if (typeof plain.constructor.isBuffer === 'function') document.body.innerHTML = location.hash;
        if (ce.response) document.body.innerHTML = location.hash;
        if (!(/abc/ instanceof RegExp)) document.body.innerHTML = location.hash;
        if (!(new FormData() instanceof FormData)) document.body.innerHTML = location.hash;
        if (Object.create(null) instanceof Object) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rBuiltin.taintFlows.length, 0, 'builtin instanceof, closed Object statics, and closed Error.prototype must prune false branches');

      // 8. Bounded dense `Object.keys` with conditional key + `i < n` length refinement
      //    keeps every loop iteration free of spurious `undefined` / `computedWrite` smearing.
      const rKeys = await api.analyze(`
        var hdrs = { Accept: 'json', 'X-Client': 'web' };
        if (location.hash) hdrs['X-CSRF'] = 'tok';
        var out = Object.create(null);
        var ks = Object.keys(hdrs);
        for (var i = 0, n = ks.length; i < n; i++) {
          var k = ks[i];
          if (typeof k !== 'string') document.body.innerHTML = location.hash;
          out[k] = hdrs[k];
        }
        if (out.Accept !== 'json' || out['X-Client'] !== 'web') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rKeys.taintFlows.length, 0, 'bounded dense Object.keys loop must preserve exact per-header values');

      // 9. WHATWG Fetch: standalone `new Request(url, init)` does not issue a network request
      //    or add CSP `connect-src` until passed to `fetch(req)`.
      const standaloneCode = `
        var probe = new Request('http://localhost/feature-detect', { method: 'POST' });
        var hasCt = probe.headers.has('Content-Type');
      `;
      const ftStandalone = await fetchTrace.trace(standaloneCode, { z3: false });
      assertEqual(ftStandalone.length, 0, 'standalone new Request() without fetch() must produce 0 fetch-trace entries');
      const cspStandalone = await cspDerive.derive(standaloneCode, { z3: false });
      assert(!cspStandalone['connect-src'].includes('http://localhost'),
        'standalone new Request() without fetch() must not pollute CSP connect-src');
    },
  },
  {
    name: 'design 53: D67 O(N) SMT astHash/mkOrMany & AST-native path joins, WHATWG DOM traversal TypeDB, multi-continue latch widening, path-invariant & thrownPatch summary caching, & recursive accumulator termination',
    fn: async () => {
      const SMT = require('../src/smt.js');
      const D = require('../src/domain.js');

      // 1. SMT.mkOrMany deduplicates large disjunctions in O(N) via astHash and folds P ∨ ¬P to true.
      const sym = SMT.mkSym('tag_1', 'String');
      const eqs = [];
      for (let i = 0; i < 200; i++) {
        eqs.push(SMT.mkCmp('===', sym, SMT.mkConst('attr' + (i % 100))));
      }
      const bigOr = SMT.mkOrMany(eqs);
      assert(bigOr && !bigOr.value, 'big disjunction must stay symbolic');
      const orOps = (bigOr.expr.match(/\(or /g) || []).length;
      assertEqual(orOps, 99, 'SMT.mkOrMany(200) must deduplicate 200 inputs to 100 unique clauses (99 or ops), got ' + orOps);
      const taut = SMT.mkOrMany([eqs[0], eqs[1], SMT.mkNot(eqs[0])]);
      assert(taut && taut.value && taut.value.val === true, 'mkOrMany must fold P ∨ ¬P to true');

      // 2. AST-native joinPaths / widenPaths preserve shared conjuncts without string reparsing.
      const cA = SMT.mkCmp('===', sym, SMT.mkConst('a'));
      const cB = SMT.mkCmp('===', sym, SMT.mkConst('b'));
      const p1 = SMT.mkAnd(cA, cB);
      const p2 = SMT.mkAnd(cA, SMT.mkNot(cB));
      const jp = D.joinPaths(p1, p2);
      assert(jp && SMT.astEquals(SMT.astOf(jp), SMT.astOf(cA)), 'joinPaths((A∧B), (A∧¬B)) must simplify to A');
      const wp = D.widenPaths(p1, p2);
      assert(wp && SMT.astEquals(SMT.astOf(wp), SMT.astOf(cA)), 'widenPaths((A∧B), (A∧¬B)) must intersect to A');

      // 3. WHATWG DOM traversal & template TypeDB interfaces (`NodeIterator`, `NamedNodeMap`, `Attr`, `HTMLTemplateElement`).
      const rDom = await api.analyze(`
        const tpl = document.createElement('template');
        const doc = document.implementation.createHTMLDocument('');
        const it = doc.createNodeIterator(tpl.content, 1);
        const node = it.nextNode();
        if (tpl.nodeType !== 1 || tpl.nodeName !== 'TEMPLATE' || tpl.content.nodeType !== 11 || doc.nodeType !== 9) {
          document.body.innerHTML = location.hash;
        }
        if (node && typeof node.nodeType !== 'number') {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rDom.taintFlows.length, 0, 'WHATWG NodeIterator / HTMLTemplateElement / Document metadata must resolve precisely');

      // 4. Soundness of path-invariant summary caching:
      //    (a) A helper whose sink was suppressed by `e.origin === location.origin` MUST NOT reuse
      //        that summary when called later outside the origin guard.
      const rOriginSound = await api.analyze(`
        function render(v) { document.body.innerHTML = v; }
        window.addEventListener('message', function (e) {
          if (e.origin === location.origin) render(e.data);
          render(e.data);
        });
      `);
      assertEqual(rOriginSound.taintFlows.length, 1,
        'path-suppressed origin-guarded sink must not pollute summary cache for unguarded call');

      //    (b) A helper whose branch was pruned by Z3 under a caller guard MUST NOT reuse
      //        that summary when called later without the guard.
      const rZ3Sound = await api.analyze(`
        function check(s) {
          if (s === 'evil') document.body.innerHTML = s;
        }
        const h = location.hash.slice(1);
        if (h === 'safe') check(h);
        check(h);
      `);
      assertEqual(rZ3Sound.taintFlows.length, 1,
        'Z3-pruned symbolic branch inside helper must not pollute path-invariant summary cache');

      // 5. Mutually recursive parser with empty Array accumulator + opaque string converges
      //    quickly and preserves taint into the output array.
      const rRec = await api.analyze(`
        function parseBlocks(src, out) {
          for (var i = 0; i < src.length; i++) {
            if (src[i] === '>') {
              var sub = [];
              parseQuote(src.slice(i + 1), sub);
              out.push(sub.join(''));
              continue;
            }
            if (src[i] === '-') {
              var items = [];
              parseList(src.slice(i + 1), items);
              out.push(items.join(''));
              continue;
            }
            out.push(src);
          }
          return out;
        }
        function parseQuote(s, r) { return parseBlocks(s, r); }
        function parseList(s, r) { return parseBlocks(s, r); }
        var res = parseBlocks(location.hash.slice(1), []);
        document.body.innerHTML = res.join('');
      `, { z3: false });
      assertEqual(rRec.partial, false, 'mutually recursive parser must converge without partial');
      assertEqual(rRec.taintFlows.length, 1, 'mutually recursive parser must preserve taint through output accumulator');
    },
  },
  {
    name: 'design 54: D68 O(N log N) joinMany & deferred call-site joins, lazy live-slot read-footprint caching, ECMA-262 search/in/getOwnPropertyDescriptor/Function.prototype.bind, replaceCallbackFacts, weak concrete URL.href, & dom-convert ESM specEdits trace reuse',
    async fn() {
      const api = require('../src/index.js');
      const D = require('../src/domain.js');
      const domConvert = require('../consumers/dom-convert.js');
      const { parseModule } = require('../src/parse.js');

      // 1. D.joinMany matches sequential D.join across large primitive collections + labels.
      const strVals = [];
      for (let i = 0; i < 150; i++) strVals.push(D.concrete('ent_' + i, 'string'));
      const manyStr = D.joinMany(strVals, api.defaultTypeDB);
      assertEqual(manyStr.kind, D.V.ONE_OF, 'joinMany of 150 strings produces OneOf');
      assertEqual(manyStr.values.length, 150, 'joinMany preserves all 150 distinct strings');
      const mixed = D.joinMany([
        D.concrete('a', 'string'),
        D.concrete('b', 'string', null, new Set(['url'])),
        D.concrete(1, 'number'),
      ], api.defaultTypeDB);
      assert(mixed.labels && mixed.labels.has('url'), 'joinMany preserves taint labels');
      const withIds = D.withAssumptionIds(D.concrete('x', 'string'), [2, 5]);
      assertEqual(D.withAssumptionIds(withIds, [2]), withIds, 'withAssumptionIds subset returns identical reference');

      // 2. Lazy live-slot frames + exact _slotReadLog read-footprint caching soundness:
      //    Mutating a captured outer binding between calls MUST NOT reuse the stale safe summary.
      const rSlotSound = await api.analyze(`
        (function () {
          var shared = 'safe';
          var unrelated = 0;
          function emit() { document.getElementById('out').innerHTML = shared; }
          function wrapper(n) { unrelated = n; return emit(); }
          wrapper(1);
          wrapper(2);
          shared = location.hash.slice(1);
          wrapper(3);
        })();
      `, { z3: false });
      assertEqual(rSlotSound.partial, false, 'live-slot soundness test must complete cleanly');
      assertEqual(rSlotSound.taintFlows.length, 1,
        'mutating captured outer slot between calls must invalidate cached summary and report flow');

      // 3. Deferred batch D.joinMany in recordCallSite preserves exact joined args & leaks zero internals.
      const rBatchCalls = await api.analyze(`
        var xs = ['k0', 'k1', 'k2', 'k3', 'k4', 'k5', 'k6', 'k7'];
        function seen(v) { return v; }
        xs.forEach(function (item) { seen(item); });
      `, { z3: false });
      const seenCall = rBatchCalls.calls.find(c => c.callee && c.callee.calleeName === 'seen');
      assert(seenCall && seenCall.args && seenCall.args[0], 'seen() call must be recorded in trace.calls');
      assertEqual(seenCall.args[0].kind, D.V.ONE_OF, 'deferred joinMany must fold all 8 strings into OneOf');
      assertEqual(seenCall.args[0].values.length, 8, 'deferred joinMany must preserve all 8 distinct string args');
      assertEqual(seenCall._argAcc, undefined, 'internal _argAcc must not leak onto trace.calls');
      assertEqual(seenCall._thisAcc, undefined, 'internal _thisAcc must not leak onto trace.calls');

      // 4. Pure ECMA-262 built-in semantics: String.prototype.search, `in` on builtin prototypes,
      //    Object.getOwnPropertyDescriptor on builtin prototypes/globals, & detached Function.prototype.bind.
      const rEcma = await api.analyze(`
        var idx1 = '<p>{{name}}</p>'.search(/\\{\\{/);
        var idx2 = 'abc'.search();
        var idx3 = 'abc'.search(/xyz/);
        if (idx1 !== 3 || idx2 !== 0 || idx3 !== -1) document.body.innerHTML = location.hash;
        var dynIdx = location.hash.search(/foo/);
        if (dynIdx < -1) document.body.innerHTML = location.hash;

        if (!('call' in Function.prototype)) document.body.innerHTML = location.hash;
        if (!('slice' in Array.prototype)) document.body.innerHTML = location.hash;

        var dCall = Object.getOwnPropertyDescriptor(Function.prototype, 'call');
        var dApply = Object.getOwnPropertyDescriptor(Reflect, 'apply');
        var dPlain = Object.getOwnPropertyDescriptor({}, 'hasOwnProperty');
        if (!dCall || typeof dCall.value !== 'function' || dCall.enumerable !== false || dCall.writable !== true) {
          document.body.innerHTML = location.hash;
        }
        if (!dApply || typeof dApply.value !== 'function') {
          document.body.innerHTML = location.hash;
        }
        if (dPlain !== undefined) {
          document.body.innerHTML = location.hash;
        }

        var uncurrySlice = Reflect.apply(Function.prototype.bind, Function.prototype.call, [String.prototype.slice]);
        if (uncurrySlice('hello', 1, 3) !== 'el') {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rEcma.partial, false, 'ECMA-262 built-in semantics test must complete cleanly');
      assertEqual(rEcma.taintFlows.length, 0,
        'all ECMA-262 search/in/getOwnPropertyDescriptor/detached-bind assertions must fold cleanly with 0 flows');

      // 5. Concrete weak URL.href assignment parses protocol cleanly without opaque fallback.
      const rWeakUrl = await api.analyze(`
        var u = new URL('https://base.example/');
        if (Math.random() > 0.5) {
          u.href = 'https://a.example/one';
        } else {
          u.href = 'https://b.example/two';
        }
        if (u.protocol !== 'https:') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rWeakUrl.taintFlows.length, 0, 'weak concrete URL.href writes must preserve protocol https:');

      // 6. Sound TF.replaceCallbackFacts across multi-pass regex-callback encoders:
      //    Safe hex-entity pass preserves HTML sanitization; unsafe callback re-introducing `<` reports flow.
      const rCbSafe = await api.analyze(`
        var h = location.hash.slice(1);
        var hexEscape = function (cp) { return '&#x' + cp.toString(16).toUpperCase() + ';'; };
        var s = h
          .replace(/["&'<>\\x60]/g, function (c) { return hexEscape(c.charCodeAt(0)); })
          .replace(/[\\uD800-\\uDBFF][\\uDC00-\\uDFFF]/g, function (pair) {
            var cp = (pair.charCodeAt(0) - 0xD800) * 0x400 + pair.charCodeAt(1) - 0xDC00 + 0x10000;
            return hexEscape(cp);
          })
          .replace(/[^\\x20-\\x7E]/g, function (c) { return hexEscape(c.charCodeAt(0)); });
        document.getElementById('safe').innerHTML = '<p>' + s + '</p>';
      `, { z3: true });
      assertEqual(rCbSafe.taintFlows.length, 0,
        'multi-pass safe regex-callback HTML encoder must preserve sanitization (0 flows)');

      const rCbUnsafe = await api.analyze(`
        var h = location.hash.slice(1);
        var s = h
          .replace(/["&'<>\\x60]/g, function (c) { return '&#x' + c.charCodeAt(0).toString(16) + ';'; })
          .replace(/[^\\x20-\\x7E]/g, function (c) { return '<x>' + c.charCodeAt(0) + '</x>'; });
        document.getElementById('unsafe').innerHTML = '<p>' + s + '</p>';
      `, { z3: true });
      assertEqual(rCbUnsafe.taintFlows.length, 1,
        'regex callback returning markup characters must NOT preserve HTML sanitization (soundness)');

      // 7. dom-convert ESM specifier rewrite coordinate remapping + trace reuse:
      //    When options.trace is pre-computed, rewriting a remote ES module import shifts
      //    downstream innerHTML coordinates cleanly and converts the sink without re-analyzing.
      const mockFetch = async (url) => ({
        ok: true,
        status: 200,
        url,
        headers: { get: () => 'application/javascript' },
        text: async () => 'export function wrap(s) { return s; }',
      });
      const esmHtml = [
        '<!DOCTYPE html>',
        '<html><body><div id="out"></div>',
        '<script type="module">',
        'import { wrap } from "https://cdn.example.test/pkg@1.0.0/index.js";',
        'const q = wrap(new URLSearchParams(location.search).get("q") || "");',
        'document.getElementById("out").innerHTML = "<span class=\\"hi\\">" + q + "</span>";',
        '</script></body></html>',
      ].join('\n');
      const preTrace = await api.analyze({ 'index.html': esmHtml }, {
        contextUrl: 'https://example.com/',
        fetchExternal: { fetch: mockFetch },
        z3: false,
      });
      const converted = await domConvert.convertProject({ 'index.html': esmHtml }, {
        trace: preTrace,
        contextUrl: 'https://example.com/',
        fetchExternal: { fetch: mockFetch },
      });
      assert(converted['index.js'], 'ESM dom-convert must extract index.js');
      assert(converted['index.js'].includes('./external/cdn.example.test/pkg_1.0.0/index.js'),
        'ESM dom-convert must rewrite remote specifier to vendored local path');
      assert(!/\.innerHTML\b/.test(converted['index.js']),
        'ESM dom-convert must convert downstream innerHTML sink using specEdit-shifted trace coordinates:\n' + converted['index.js']);
      parseModule(converted['index.js'], 'index.js');
    },
  },
  {
    name: 'design 55: D69 Promise passthrough on platform Promise<T>, ESM hoisted-var captures, positional iterItems/splice/reduce/Object.entries, strPattern widening lattice laws, and prefix-aware RegExp/OneOf/Disjunct soundness',
    async fn() {
      const api = require('../src/index.js');
      const D = require('../src/domain.js');
      const RX = require('../src/regex.js');
      const cspDerive = require('../consumers/csp-derive.js');

      // 1. ECMA-262 §27.2.5.{1,3,4} Promise.prototype.{catch,then,finally} passthrough
      //    on platform Promise<T> (fetch() where resolutionValue is null and innerType is 'Response').
      const promiseCases = [
        ['promise-catch-passthrough', `
          fetch('https://api.example.com/v1/a')
            .catch(e => { throw e; })
            .then(r => r.json())
            .then(d => { document.body.innerHTML = d.html; });
        `],
        ['promise-finally-passthrough', `
          fetch('https://api.example.com/v1/b')
            .finally(() => {})
            .then(r => r.text())
            .then(t => { document.body.innerHTML = t; });
        `],
        ['promise-then-null-onfulfilled', `
          fetch('https://api.example.com/v1/c')
            .then(null, e => { throw e; })
            .then(r => r.json())
            .then(d => { document.body.innerHTML = d.html; });
        `],
      ];
      for (const [label, code] of promiseCases) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must complete without partial');
        assertEqual(res.warnings.length, 0, label + ' must emit 0 warnings');
        assertEqual(res.taintFlows.length, 1, label + ' must preserve network taint flow');
        assert(res.taintFlows[0].source.some(s => s.label === 'network'),
          label + ' must attribute flow to network source');
      }

      // 2. ESM hoisted `var` capture across direct import calls after `module_exit`.
      const esmHoistRes = await api.analyze({
        'm.js': `
          var S;
          export function tail() { return S.call(arguments, 1); }
          S = [].slice;
        `,
        'index.js': `
          import { tail } from './m.js';
          const out = tail('safe', location.hash.slice(1));
          document.getElementById('safe').innerHTML = out[0] ? '' : '';
          document.getElementById('unsafe').innerHTML = out[0];
        `,
      }, { z3: false });
      assertEqual(esmHoistRes.partial, false, 'ESM hoisted var capture must not be partial');
      assertEqual(esmHoistRes.warnings.length, 0, 'ESM hoisted var capture must emit 0 warnings');
      assertEqual(esmHoistRes.taintFlows.length, 1,
        'ESM hoisted var initialized after function decl must resolve in direct cross-module calls');

      // 3. Positional iterItems destructuring over Disjunct tuples + numeric-index-only Array iteration.
      const rTuple = await api.analyze(`
        const pair = Math.random() > 0.5
          ? ['X-Client', 'safe-val']
          : ['Content-Type', location.hash.slice(1)];
        const [k, v] = pair;
        document.getElementById('k').innerHTML = k;
        document.getElementById('v').innerHTML = v;
      `, { z3: false });
      assertEqual(rTuple.taintFlows.length, 1,
        'positional iterItems must isolate index 0 (safe keys) from index 1 (tainted value)');
      assertEqual(rTuple.taintFlows[0].sink.prop, 'innerHTML', 'tainted flow must be on v -> innerHTML');

      const rMatchIter = await api.analyze(`
        const m = (Math.random() > 0.5 ? 'ab' : 'cd').match(/(.)(.)/);
        const [full, g1] = m;
        if (typeof g1 === 'number' || typeof full === 'number') {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rMatchIter.taintFlows.length, 0,
        'RegExp match array iteration must never leak numeric .index property into destructured slots');

      // 4. Multi-variant consistent-order Object.entries + denseBounded Array.prototype.reduce + weak Array.prototype.splice.
      const rReduce = await api.analyze(`
        const obj = Math.random() > 0.5 ? { a: '1', b: '2' } : { a: '1' };
        const s = Object.entries(obj).reduce((acc, [k, v]) => acc + k + '=' + v + ';', '');
        if (!s.startsWith('a=1;')) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rReduce.taintFlows.length, 0,
        'consistent-order multi-variant Object.entries + denseBounded reduce must preserve a=1; prefix');

      const rWeakSplice = await api.analyze(`
        const arr = Math.random() > 0.5
          ? ['full1', 'safe-a', location.hash.slice(1)]
          : ['full2', 'safe-b', 'ok'];
        const [p, q] = arr.splice(1);
        document.getElementById('safe').innerHTML = p;
        document.getElementById('unsafe').innerHTML = q;
      `, { z3: false });
      assertEqual(rWeakSplice.taintFlows.length, 1,
        'weak-dispatch Array.prototype.splice must keep removed slots positional (0 FP on p, 1 flow on q)');

      // 5. strPattern widening lattice laws + Concrete/OneOf <= Opaque(strPattern) + Disjunct stability.
      const o1 = D.oneOf(['https://api.example.com/v1', 'https://api.example.com/v1?'], 'string');
      const c1 = D.concrete('https://api.example.com/v1?q=1', 'string');
      const wStr = D.widen(o1, c1, api.defaultTypeDB);
      assertEqual(wStr.kind, D.V.OPAQUE, 'widening growing string OneOf produces Opaque');
      assert(wStr.strPattern && wStr.strPattern.prefix === 'https://api.example.com/v1',
        'widened string Opaque must preserve longest common prefix');
      assertEqual(D.leq(o1, wStr, api.defaultTypeDB), true, 'OneOf <= widened Opaque(strPattern)');
      assertEqual(D.leq(c1, wStr, api.defaultTypeDB), true, 'Concrete <= widened Opaque(strPattern)');
      assertEqual(D.leq(D.concrete('https://evil.example/v1', 'string'), wStr, api.defaultTypeDB), false,
        'mismatched Concrete must NOT be <= Opaque(strPattern)');
      const subDisj = D.disjunct([D.concrete('https://api.example.com/v1', 'string'), o1, c1]);
      assertEqual(D.leq(subDisj, wStr, api.defaultTypeDB), true, 'subsumed Disjunct <= Opaque(strPattern)');
      assertEqual(D.widen(wStr, subDisj, api.defaultTypeDB), wStr,
        'widening Opaque(strPattern) with subsumed Disjunct must stabilize identically');

      // widenPrimitiveBucket stability when bAcc <= aAcc with differing assumptionIds.
      const aBuck = D.disjunct([
        D.withAssumptionIds(D.concrete('a', 'string'), [1]),
        D.concrete(1, 'number'),
      ]);
      const bBuck = D.disjunct([
        D.withAssumptionIds(D.concrete('a', 'string'), [2]),
        D.concrete(1, 'number'),
      ]);
      const wBuck = D.widen(aBuck, bBuck, api.defaultTypeDB);
      assert(D.disjunctVariants(wBuck).some(v => v.kind === D.V.CONCRETE && v.value === 'a'),
        'widenPrimitiveBucket must preserve Concrete("a") when bAcc <= aAcc ignoring assumptionIds');

      // 6. Prefix-aware RegExp & string/operator precision + tight CSP connect-src + negative soundness checks.
      const ufoStyleCode = `
        const q = new URLSearchParams(location.search).get('q') || 'demo';
        const raw = 'https://api.example.com/v1/items?q=' + encodeURIComponent(q);
        const reScheme = /^[\\s\\0]*(blob:|data:|javascript:|vbscript:)(.*)/i;
        const reProto = /^[\\s\\w\\0+.-]{2,}:([/\\\\]{2})?/;
        if (reScheme.test(raw)) document.body.innerHTML = location.hash;
        if (!reProto.test(raw)) document.body.innerHTML = location.hash;
        const [, proto = '', auth, rest = ''] = raw.replace(/\\\\/g, '/').match(/^[\\s\\0]*([\\w+.-]{2,}:)?\\/\\/([^/@]+@)?(.*)/) || [];
        const [, host = '', tail = ''] = rest.match(/([^#/?]*)(.*)?/) || [];
        const [path = '', search = ''] = (tail.match(/([^#?]*)(\\?[^#]*)?(#.*)?/) || []).splice(1);
        const rebuilt = proto + '//' + host + path + search;
        fetch(rebuilt);
      `;
      const rUrl = await api.analyze(ufoStyleCode, { z3: false });
      assertEqual(rUrl.taintFlows.length, 0,
        'prefix-aware RegExp test/replace/match must refute dead scheme/protocol branches');
      const cspUrl = await cspDerive.derive(ufoStyleCode, { z3: false });
      assert(cspUrl['connect-src'].includes('https://api.example.com') && !cspUrl['connect-src'].includes('*'),
        'reassembled URL via prefix-locked match + splice must yield tight connect-src without "*", got: ' +
        JSON.stringify(cspUrl['connect-src']));

      // Negative soundness checks on RX prefix analyzers: must NEVER over-claim on
      // end anchors, overlapping quantifiers, lookarounds, missing delimiters, or /m.
      const pEnd = RX.parseRegex('^https:\\/\\/a$', '');
      assertEqual(RX.isSuffixInsensitive(pEnd.ast), false, 'end-anchored regex is NOT suffix-insensitive');
      assertEqual(RX.analyzePrefixLockedExec(pEnd, 'https://a'), null,
        'end-anchored regex must NOT lock on prefix alone');

      const pOverlap = RX.parseRegex('^(a+)(a)', '');
      assertEqual(RX.analyzePrefixLockedExec(pOverlap, 'aa'), null,
        'overlapping greedy quantifier ^(a+)(a) must NOT lock on "aa" (suffix "a" shifts group 1)');

      const pNoSlash = RX.parseRegex('^[\\s\\0]*([\\w+.-]{2,}:)?\\/\\/([^/@]+@)?(.*)', '');
      assertEqual(RX.analyzePrefixLockedExec(pNoSlash, 'https://api.example.com'), null,
        'URL regex without trailing / must NOT lock optional auth group (suffix "@evil" changes match)');

      const pLook = RX.parseRegex('^foo(?!bar)', '');
      assertEqual(RX.isSuffixInsensitive(pLook.ast), false, 'lookahead regex is NOT suffix-insensitive');
      assertEqual(RX.analyzePrefixLockedExec(pLook, 'foo'), null, 'lookahead regex must NOT lock on prefix');

      const rMultiline = await api.analyze(`
        const s = 'prefix-' + location.hash.slice(1);
        if (/^evil/m.test(s)) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rMultiline.taintFlows.length, 1,
        'multiline /^evil/m must NOT be refuted by prefix "prefix-" (suffix could start with "\\nevil")');

      // All-string Disjunct `+` must stay String (never degrade to Top).
      const rStrDisj = await api.analyze(`
        const a = Math.random() > 0.5 ? 'https://a.example/' : ('https://a.example/' + location.hash.slice(1));
        const b = Math.random() > 0.5 ? 'x' : location.hash.slice(1);
        const c = a + b;
        if (typeof c !== 'string') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rStrDisj.taintFlows.length, 0,
        'all-string Disjunct concatenation must preserve String type (never fall to Top)');
    },
  },
  {
    name: 'design 56: generic Array.prototype.slice on WebIDL collections, discriminated callee exit splits, SMT str.in_re + tryWitnessSat, & exact concrete-string/monotonic loops',
    async fn() {
      const RX = require('../src/regex.js');
      const SMT = require('../src/smt.js');

      // 1. Generic Array.prototype.slice on opaque NodeList preserves innerType & sinks (Umbrella JS pattern).
      const rSlice = await api.analyze(`
        const params = new URLSearchParams(location.search);
        const msg = params.get('msg') || '';
        const url = params.get('url') || '/';
        const divs = [].slice.call(document.querySelectorAll('div'));
        divs.forEach((el) => { el.textContent = msg; });
        divs.forEach((el) => { el.innerHTML = msg; });
        const links = Array.prototype.slice.call(document.querySelectorAll('a'));
        links.forEach((a) => { a.setAttribute('href', url); });
      `, { z3: false });
      assertEqual(rSlice.taintFlows.length, 2,
        'generic Array.prototype.slice on NodeList must preserve element types (0 FP on textContent, 2 flows on innerHTML + href)');
      assert(rSlice.taintFlows.some(f => f.sink.prop === 'innerHTML'), 'innerHTML sink preserved across NodeList slice');
      assert(rSlice.taintFlows.some(f => f.sink.prop === 'setAttribute(href)' && f.sink.targetType === 'HTMLAnchorElement'),
        'HTMLAnchorElement innerType preserved across NodeList slice');

      // 2. Discriminated multi-variant callee exit propagation (Valibot / Result / boolean guard helpers) + try/catch soundness.
      const rPicklist = await api.analyze(`
        function runPicklist(opts, e) {
          if (opts.includes(e.value)) { e.typed = true; } else { e.issues = ['bad']; }
          return e;
        }
        function parse(opts, input) {
          const i = runPicklist(opts, { value: input });
          if (i.issues) throw new Error('invalid');
          return i.value;
        }
        const params = new URLSearchParams(location.search);
        const t1 = parse(['light', 'dark'], params.get('t1'));
        const t2 = parse(['light', 'dark'], params.get('t2') || 'light');
        document.getElementById('a').innerHTML = t1;
        document.getElementById('b').innerHTML = t2;
      `, { z3: false });
      assertEqual(rPicklist.taintFlows.length, 0,
        'discriminated callee exit splits must kill the invalid branch on `if (i.issues) throw` (0 FP)');

      // Negative soundness check: caught throw path must STILL report taint on raw input in `catch`.
      const rTryCatch = await api.analyze(`
        function runPicklist(opts, e) {
          if (opts.includes(e.value)) { e.typed = true; } else { e.issues = ['bad']; }
          return e;
        }
        function parse(opts, input) {
          const i = runPicklist(opts, { value: input });
          if (i.issues) throw new Error('invalid');
          return i.value;
        }
        const raw = new URLSearchParams(location.search).get('x');
        try {
          const t = parse(['light', 'dark'], raw);
          document.getElementById('safe').innerHTML = t;
        } catch (err) {
          document.getElementById('unsafe').innerHTML = raw;
        }
      `, { z3: false });
      assertEqual(rTryCatch.taintFlows.length, 1,
        'try/catch around throwing validator must keep 0 FP in try and 1 flow in catch');

      // Boolean validator predicate helper propagates exact correlated path formula into caller branches.
      const rPred = await api.analyze(`
        function isAllowed(v) {
          if (['light', 'dark'].includes(v)) return true;
          return false;
        }
        const raw = new URLSearchParams(location.search).get('theme');
        if (isAllowed(raw)) {
          document.getElementById('safe').innerHTML = raw;
        } else {
          document.getElementById('unsafe').innerHTML = raw;
        }
      `);
      const pocPred = await taintReport.synthesisePocs(rPred);
      const satPocs = (pocPred.taintFlows || []).filter(f => f.poc && f.poc.verdict === 'synthesised');
      assertEqual(rPred.taintFlows.length, 1,
        'boolean predicate helper must eliminate safe allowlist branch statically (1 total flow)');
      assertEqual(satPocs.length, 1,
        'boolean predicate helper must leave else branch exploitable (verdict === synthesised)');
      assertEqual(satPocs[0].sink.location.line, 10,
        'remaining exploitable flow must be the unsafe else branch (line 10), not the safe branch (line 8)');

      // 3. SMT-LIB 2.6 str.in_re lowering for range-class & whole-string allowlist regexes + fail-closed checks.
      assertEqual(RX.hasRangeClass(RX.parseRegex('^[a-z]:', 'i').ast), true, '[a-z] hasRangeClass === true');
      assertEqual(RX.hasRangeClass(RX.parseRegex('\\d+', '').ast), true, '\\d hasRangeClass === true');
      assertEqual(RX.hasRangeClass(RX.parseRegex('[^<>]', '').ast), true, 'negated class hasRangeClass === true');
      assertEqual(RX.hasRangeClass(RX.parseRegex('^https?:\\/\\/', 'i').ast), false, 'literal alternation hasRangeClass === false');
      assertEqual(RX.hasRangeClass(RX.parseRegex('[<>&"\']', '').ast), false, 'small explicit char set hasRangeClass === false');

      const driveRe = RX.regexToSmtReAst(RX.parseRegex('^[a-z]:', 'i'));
      assert(driveRe !== null, '^[a-z]:/i compiles to SMT-LIB str.in_re AST');
      const driveFormula = SMT.mkInRe(SMT.mkSym('u', 'String'), driveRe);
      assert(driveFormula.expr.includes('(str.in_re |u|'), 'SMT formula uses native str.in_re');
      const driveJsConflict = SMT.mkAnd(driveFormula, SMT.mkPrefixOf(SMT.mkConst('javascript:'), SMT.mkSym('u', 'String')));
      assertEqual(await api.z3.checkPathSat(driveJsConflict, 2000), 'unsat',
        'Z3 proves ^[a-z]:/i ∧ prefixof("javascript:") unsat via str.in_re DFA');

      // Fail-closed checks on non-regular / unsupported regex constructs.
      assertEqual(RX.regexToSmtReAst(RX.parseRegex('a(?=b)', '')), null, 'lookahead fails closed');
      assertEqual(RX.regexToSmtReAst(RX.parseRegex('(a)\\1', '')), null, 'backreference fails closed');
      assertEqual(RX.regexToSmtReAst(RX.parseRegex('^foo', 'm')), null, 'multiline flag fails closed');
      assertEqual(RX.regexToSmtReAst(RX.parseRegex('.', 'u')), null, 'unicode wildcard fails closed');

      // Whole-string single-class allowlist guard refutes HTML injection via Z3 str.in_re.
      const rSlug = await api.analyze(`
        const slug = new URLSearchParams(location.search).get('slug') || '';
        if (/^[a-z0-9_-]+$/i.test(slug)) {
          document.getElementById('out').innerHTML = slug;
        }
      `);
      assertEqual(rSlug.taintFlows.length, 0,
        '^[a-z0-9_-]+$/i allowlist guard must refute HTML injection flow (0 flows)');

      // 4. Sound concrete-witness SAT fast-path (SMT.tryWitnessSat): positive & negative soundness checks.
      const sU = SMT.mkSym('u', 'String');
      const sP = SMT.mkSym('p', 'String');
      assertEqual(SMT.tryWitnessSat(sU), true, 'bare String symbol truthiness is witness-SAT');
      assertEqual(SMT.tryWitnessSat(SMT.mkAnd(
        SMT.mkCmp('===', sP, SMT.mkConst('blob:')),
        SMT.mkNot(SMT.mkCmp('===', sU, SMT.mkConst('')))
      )), true, 'unit equality + disjoint non-empty string is witness-SAT');
      assertEqual(SMT.tryWitnessSat(
        SMT.mkReplaceAll(SMT.mkReplaceAll(sU, SMT.mkConst('\t'), SMT.mkConst('')), SMT.mkConst('\n'), SMT.mkConst(''))
      ), true, 'nested str.replace_all truthiness on unconstrained symbol is witness-SAT');
      // Negative soundness: contradictions, custom js.* ops, and str.in_re must return false (defer to Z3).
      assertEqual(SMT.tryWitnessSat(SMT.mkAnd(
        SMT.mkCmp('===', sU, SMT.mkConst('a')),
        SMT.mkCmp('===', sU, SMT.mkConst('b'))
      )), false, 'contradiction must NOT return true from tryWitnessSat');
      assertEqual(SMT.tryWitnessSat(SMT.mkAnd(
        SMT.mkPrefixOf(SMT.mkConst('https://'), sU),
        SMT.mkPrefixOf(SMT.mkConst('javascript:'), sU)
      )), false, 'prefix contradiction must NOT return true from tryWitnessSat');
      assertEqual(SMT.tryWitnessSat(SMT.mkCmp('===', SMT.mkApp('js.toLowerCase', [sU], { stringResult: true }), SMT.mkConst('a'))), false,
        'custom js.* op must defer to Z3 (strictStandard=true)');
      assertEqual(SMT.tryWitnessSat(driveFormula), false, 'str.in_re must defer to Z3');

      // 5. Exact finite concrete-string loops, monotonic positive step chains, & pre-existing heap tree recursion.
      const rMiniHtm = await api.analyze(`
        function compile(str) {
          const root = [0];
          let cur = root;
          let tag = '';
          for (let i = 0; i < str.length; i++) {
            const ch = str[i];
            if (ch === '<') { cur = [cur]; tag = ''; }
            else if (ch === '>') { cur.push(1, tag); const p = cur[0]; p.push(2, cur); cur = p; }
            else { tag += ch; }
          }
          return root;
        }
        function walk(node, bio, name) {
          for (let u = 1; u < node.length; u++) {
            const op = node[u++];
            const arg = node[u];
            if (op === 2) walk(arg, bio, name);
            else if (op === 1 && arg === 'div') document.getElementById('unsafe').innerHTML = bio;
            else if (op === 1 && arg === 'p') document.getElementById('safe').textContent = name;
          }
        }
        const params = new URLSearchParams(location.search);
        const tree = compile('<div><p>');
        walk(tree, params.get('bio') || '', params.get('name') || '');
      `, { z3: false });
      assertEqual(rMiniHtm.taintFlows.length, 1,
        'exact concrete-string loop + stride-2 bytecode loop + pre-existing tree recursion yields exact 1 flow');

      // Negative termination soundness: loop with conditional reset + cyclic pre-existing heap graph must converge cleanly.
      const rTerm = await api.analyze(`
        const s = 'abc';
        let acc = '';
        for (let i = 0; i < s.length; i++) {
          if (Math.random() > 0.5) { i = 0; }
          acc += s[i];
        }
        const a = { v: 1 };
        const b = { v: 2, next: a };
        a.next = b;
        function traverse(n) { return n.next ? traverse(n.next) : n.v; }
        traverse(a);
        if (acc) document.getElementById('out').textContent = acc;
      `, { z3: false });
      assertEqual(rTerm.partial, false, 'conditional reset loop and cyclic pre-existing heap graph must terminate cleanly');
      assertEqual(rTerm.taintFlows.length, 0, 'safe textContent write produces 0 flows');
    },
  },
  {
    name: 'design 57: ECMA-262 class prototype chain (Object.create(getPrototypeOf)), closure-converted CPS recursion, §7.2.14 == null folding, & interprocedural post-condition propagation with try/catch soundness (D71)',
    async fn() {
      // 1. ECMA-262 §15.7 class prototype chain via Object.create(Object.getPrototypeOf(this)).
      const rCls = await api.analyze(`
        const sym = Symbol('tag');
        class Base {
          clone() {
            const copy = Object.create(Object.getPrototypeOf(this));
            copy._val = this._val;
            return copy;
          }
          get label() { return this._val; }
          [sym]() { return this._val; }
          baseOnly(x) { return 'b:' + x; }
        }
        class Sub extends Base {
          constructor(v) { super(); this._val = v; }
          subMethod(x) { return this.baseOnly(x); }
        }
        class NullBase extends null {
          constructor() { return Object.create(new.target.prototype); }
          ownFn() { return 'ok'; }
        }
        const bio = new URLSearchParams(location.search).get('bio') || '';
        const orig = new Sub(bio);
        const copy = orig.clone();
        const safeCopy = new Sub('safe').clone();
        // Prototype inheritance, getters, symbols, instanceof, and Object.getPrototypeOf(Sub.prototype)
        if (copy instanceof Base && Object.getPrototypeOf(Sub.prototype) === Base.prototype) {
          document.getElementById('m1').innerHTML = copy.subMethod(copy.label);
          document.getElementById('m2').innerHTML = copy[sym]();
          document.getElementById('safe').innerHTML = safeCopy.subMethod(safeCopy.label);
        }
        // Negative soundness: class extending null has Object.getPrototypeOf(NullBase.prototype) === null
        if (Object.getPrototypeOf(NullBase.prototype) !== null) {
          document.getElementById('bad-null-proto').innerHTML = bio;
        }
      `, { z3: false });
      assertEqual(rCls.partial, false, 'class prototype chain analysis completes cleanly');
      assertEqual(rCls.taintFlows.length, 2,
        'Object.create(Object.getPrototypeOf(new Sub())) must inherit methods/getters/symbols (2 flows on m1/m2, 0 on safe, 0 on extends-null negative check)');

      // 2. Closure-converted CPS recursion progress (`capFnIds` / `argFnIds`) + termination check.
      const rCps = await api.analyze(`
        function runTests(tests, onDone) {
          let settled = false;
          const finish = (errs) => { if (!settled) { settled = true; onDone(errs); } };
          if (!tests.length) return finish([]);
          let rem = tests.length;
          const errs = [];
          for (let i = 0; i < tests.length; i++) {
            tests[i](() => { if (--rem <= 0) finish(errs); });
          }
        }
        function validate(val) {
          let out;
          runTests([(cb) => cb(), (cb) => cb()], (e1) => {
            if (e1.length) throw new Error('bad');
            runTests([], (e2) => {
              if (e2.length) throw new Error('bad');
              out = val;
            });
          });
          return out;
        }
        // Negative termination check: cyclic CPS calling the same continuation must terminate cleanly.
        function spin(cb) { spin(cb); }
        const raw = new URLSearchParams(location.search).get('bio') || '';
        const res = validate(raw);
        document.getElementById('out').innerHTML = res;
        if (raw === '__never__') spin(() => {});
      `, { z3: false });
      assertEqual(rCps.partial, false, 'CPS continuation chain and cyclic recursion must terminate cleanly');
      assertEqual(rCps.taintFlows.length, 1,
        'nested CPS invocations with distinct captured continuations must propagate tainted return value (1 flow)');

      // 3. ECMA-262 §7.2.14 loose equality (== / !=) against null/undefined: positive & negative soundness.
      const rEq = await api.analyze(`
        const params = new URLSearchParams(location.search);
        const nonNullStr = params.get('bio') || '';
        const nullableStr = params.get('opt');
        // Provably non-nullish String is never == null -> dead branch pruned (0 flows)
        if (nonNullStr == null) {
          document.getElementById('dead').innerHTML = nonNullStr;
        }
        if (nonNullStr != null) {
          document.getElementById('live').innerHTML = nonNullStr;
        }
        // Negative soundness: nullable params.get('opt') CAN be null -> both branches reachable
        if (nullableStr == null) {
          document.getElementById('null-branch').innerHTML = nonNullStr;
        }
      `, { z3: false });
      assertEqual(rEq.taintFlows.length, 2,
        '== null must prune provably non-nullish String branch while keeping nullable branch reachable (2 flows)');

      // 4. Indirect fn.call() discriminated exit splitting + interprocedural assertion post-condition
      //    propagation + try/catch negative soundness check.
      const rAssert = await api.analyze(`
        class Err extends Error {
          constructor(m) {
            super(m);
            this.name = 'ValidationError';
          }
        }
        function makeErr(x) {
          if (x === '__throw__') throw new Error('boom');
          return x === '__plain__' ? { name: 'ValidationError', message: 'bad' } : new Err('bad');
        }
        function checkOneOf(s) {
          return ['light', 'dark'].includes(s) ? true : makeErr(s);
        }
        function assertTheme(raw) {
          const res = checkOneOf.call(null, raw);
          if (res && res.name === 'ValidationError') throw res;
          return raw;
        }
        const params = new URLSearchParams(location.search);
        const theme = params.get('theme') || 'light';
        const bio = params.get('bio') || '';
        try {
          const ok = assertTheme(theme);
          // Safe normal continuation: path constrained to theme === 'light' || theme === 'dark' -> infeasible
          document.getElementById('safe').innerHTML = '<div class="' + ok + '">OK</div>';
          // Vulnerable sibling sink: still exploitable alongside theme constraint
          document.getElementById('unsafe').innerHTML = bio;
        } catch (e) {
          // Negative soundness: catch handler MUST NOT inherit the happy-path guard -> exploitable!
          document.getElementById('err').innerHTML = theme;
        }
      `);
      const pocAssert = await taintReport.synthesisePocs(rAssert);
      const verdicts = (pocAssert.taintFlows || []).map(f => f.poc && f.poc.verdict);
      const infeasibleCount = verdicts.filter(v => v === 'infeasible').length;
      const synthCount = verdicts.filter(v => v === 'synthesised').length;
      assertEqual(infeasibleCount, 1,
        'normal continuation after throwing allowlist assertion via fn.call must be refuted (1 infeasible flow)');
      assertEqual(synthCount, 2,
        'unconstrained bio sink AND catch-block theme sink must both remain exploitable (2 synthesised flows)');
      const errFlow = (pocAssert.taintFlows || []).find(f =>
        f.poc && f.poc.verdict === 'synthesised' && f.poc.exploitUrl && f.poc.exploitUrl.includes('theme=%3C'));
      assert(!!errFlow, 'catch-block sink must synthesize a theme XSS PoC without false happy-path constraint');
    },
  },
  {
    name: 'design 58: ECMA-262 prototype pollution (__proto__ & constructor.prototype), intrinsic recursion progress, & boolean predicate parameter refinement',
    fn: async () => {
      // 1. ECMA-262 §B.2.2.1 dynamic `__proto__` prototype pollution + WebIDL shadowing soundness.
      const rProto = await api.analyze(`
        const params = new URLSearchParams(location.search);
        const k1 = params.get('k1') || 'theme';
        const k2 = params.get('k2') || 'val';
        const val = params.get('val') || '';
        const target = {};
        const sub = target[k1];
        if (sub && typeof sub === 'object') {
          sub[k2] = val;
        }
        // WebIDL Document.body & Document.getElementById must NOT be shadowed by Object.prototype pollution!
        const out = document.getElementById('out');
        const body = document.body;
        const unrelated = {};
        if (unrelated.template) {
          out.innerHTML = unrelated.template;
        }
        body.textContent = 'ok';
      `);
      assertEqual(rProto.taintFlows.length, 1,
        'unguarded dynamic __proto__ pollution must flow into unrelated ({}).template -> innerHTML (1 flow)');
      const pocProto = await taintReport.synthesisePocs(rProto);
      assertEqual(pocProto.taintFlows[0].poc && pocProto.taintFlows[0].poc.verdict, 'synthesised',
        'prototype pollution flow must synthesize an HTML XSS PoC');

      // 2. ECMA-262 §20.1.3.1 + §20.1.2.15 `constructor.prototype` bypass even when `__proto__` is blocked!
      const rCtorBypass = await api.analyze(`
        const params = new URLSearchParams(location.search);
        const k1 = params.get('k1') || '';
        const k2 = params.get('k2') || '';
        const k3 = params.get('k3') || '';
        const val = params.get('val') || '';
        const target = {};
        if (k1 !== '__proto__') {
          const a = target[k1];
          if (typeof a === 'object' || typeof a === 'function') {
            const b = a[k2];
            if (typeof b === 'object' || typeof b === 'function') {
              b[k3] = val;
            }
          }
        }
        const widget = {};
        if (widget.template) {
          document.getElementById('out').innerHTML = widget.template;
        }
      `, { z3: false });
      assertEqual(rCtorBypass.taintFlows.length, 1,
        'incomplete __proto__-only guard must still flag constructor.prototype pollution bypass (1 flow)');

      // 3. Mutual recursion over well-known ECMAScript intrinsics (assign-deep / mixin-deep shape).
      const rMutual = await api.analyze(`
        function merge(dst, src) {
          mergeProps(dst, src);
          return dst;
        }
        function mergeProps(dst, src) {
          for (var k in src) {
            if (Object.prototype.hasOwnProperty.call(src, k)) {
              var v = src[k];
              if (typeof v === 'object' && v !== null) {
                dst[k] = merge(dst[k] || {}, v);
              } else {
                dst[k] = v;
              }
            }
          }
        }
        const parsed = JSON.parse(new URLSearchParams(location.search).get('p') || '{}');
        merge({}, parsed);
        document.getElementById('out').innerHTML = ({}).template || '';
      `, { z3: false });
      assertEqual(rMutual.taintFlows.length, 1,
        'mutually recursive deep-merge passing Object.prototype across same call site must flag pollution (1 flow)');

      // 4. Negative soundness & false-positive prevention for prototype guards.
      const rSafeGuards = await api.analyze(`
        const params = new URLSearchParams(location.search);
        const k1 = params.get('k1') || '';
        const k2 = params.get('k2') || '';
        const val = params.get('val') || '';
        // (a) Direct triple-key comparison guard
        const a = {};
        if (k1 !== '__proto__' && k1 !== 'constructor' && k1 !== 'prototype') {
          const sub = a[k1];
          if (sub) sub[k2] = val;
        }
        // (b) Exact Set blocklist guard
        const blocked = new Set(['__proto__', 'constructor', 'prototype']);
        const b = {};
        if (!blocked.has(k1)) {
          const sub = b[k1];
          if (sub) sub[k2] = val;
        }
        // (c) Null-prototype target (Object.create(null))
        const c = Object.create(null);
        const subC = c[k1];
        if (subC) subC[k2] = val;
        // (d) Boolean predicate helper (&& chain split into true/false exit variants)
        const isSafeKey = (k) => k !== '__proto__' && k !== 'constructor' && k !== 'prototype';
        const d = {};
        if (isSafeKey(k1)) {
          const subD = d[k1];
          if (subD) subD[k2] = val;
        }
        document.getElementById('out').innerHTML = ({}).template || '';
      `, { z3: false });
      assertEqual(rSafeGuards.taintFlows.length, 0,
        'guarded triple-key checks, Set blocklist, Object.create(null), and boolean predicate helper must prove 0 flows');

      // 5. Concatenation after guard MUST drop `!__proto__` (soundness check).
      const rConcatDrop = await api.analyze(`
        const params = new URLSearchParams(location.search);
        const k = params.get('k') || '';
        const k2 = params.get('k2') || '';
        const val = params.get('val') || '';
        if (k !== '__proto__') {
          const constructed = k + 'to__';
          const obj = {};
          const sub = obj[constructed];
          if (sub) sub[k2] = val;
        }
        document.getElementById('out').innerHTML = ({}).template || '';
      `, { z3: false });
      assertEqual(rConcatDrop.taintFlows.length, 1,
        'string concatenation after !== __proto__ guard must drop !__proto__ and still flag pollution (1 flow)');

      // 6. Throwing assertion helper (`if (isUnsafe(k)) throw ...`) propagates !__proto__/!constructor/!prototype
      //    on normal continuation while keeping `catch` block unrefined (sound try/catch separation).
      const rAssertProto = await api.analyze(`
        const isUnsafe = (e) => e === '__proto__' || e === 'constructor' || e === 'prototype';
        const assertSafe = (e) => {
          if (isUnsafe(e)) throw new Error('unsafe key');
        };
        const params = new URLSearchParams(location.search);
        const k1 = params.get('k1') || '';
        const k2 = params.get('k2') || '';
        const val = params.get('val') || '';
        try {
          assertSafe(k1);
          const safeObj = {};
          const sub = safeObj[k1];
          if (sub) sub[k2] = val;
        } catch (err) {
          // Inside catch, k1 was NOT proven safe!
          const catchObj = {};
          const subCatch = catchObj[k1];
          if (subCatch) subCatch[k2] = val;
        }
        document.getElementById('out').innerHTML = ({}).template || '';
      `, { z3: false });
      assertEqual(rAssertProto.taintFlows.length, 1,
        'catch block after throwing assertSafe(k1) must stay unrefined and flag pollution (1 flow)');

      const rAssertNormalSafe = await api.analyze(`
        const isUnsafe = (e) => e === '__proto__' || e === 'constructor' || e === 'prototype';
        const assertSafe = (e) => {
          if (isUnsafe(e)) throw new Error('unsafe key');
        };
        const params = new URLSearchParams(location.search);
        const k1 = params.get('k1') || '';
        const k2 = params.get('k2') || '';
        const val = params.get('val') || '';
        assertSafe(k1);
        const safeObj = {};
        const sub = safeObj[k1];
        if (sub) sub[k2] = val;
        document.getElementById('out').innerHTML = ({}).template || '';
      `, { z3: false });
      assertEqual(rAssertNormalSafe.taintFlows.length, 0,
        'normal continuation after throwing assertSafe(k1) must propagate !__proto__/!constructor/!prototype (0 flows)');
    },
  },
  {
    name: 'design 59: D73 deep-capture boxing, negated stateless re.test(), minified boolean-return & toString/isArray/singleton narrowing, short-circuit contradiction & scalar-to-Array recursion',
    async fn() {
      const api = require('../src/index.js');
      const cspDerive = require('../consumers/csp-derive.js');

      // 1a. Multi-level captured binding boxing (outer reassign read 2 function levels deep).
      const rDeepReassign = await api.analyze(`
        let x = 'safe';
        const getter = (() => () => x)();
        x = new URLSearchParams(location.search).get('bio') || '';
        document.getElementById('out').innerHTML = getter();
      `, { z3: false });
      assertEqual(rDeepReassign.taintFlows.length, 1,
        '2-level nested closure must see outer reassignment via boxed cell (1 flow)');

      // 1b. Rollup/TypeScript sibling-var forward capture + OOP receiver delegation chain.
      const rSiblingOop = await api.analyze(`
        var Sub = (function () {
          function Sub(dest) { this.dest = dest; }
          Sub.prototype.next = function (v) { this.dest.next(v); };
          Sub.prototype.lift = function (fn) { return new OpSub(this, fn); };
          return Sub;
        })(),
        OpSub = (function () {
          function OpSub(dest, fn) { this.dest = dest; this.fn = fn; }
          OpSub.prototype.next = function (v) { this.dest.next(this.fn(v)); };
          return OpSub;
        })();
        const bio = new URLSearchParams(location.search).get('bio') || '';
        const safeSink = { next(v) { document.getElementById('safe').innerHTML = v; } };
        const badSink = { next(v) { document.getElementById('bad').innerHTML = v; } };
        const s1 = new Sub(safeSink).lift((x) => 'ok:' + x);
        const s2 = new Sub(badSink).lift((x) => '<p>' + x + '</p>');
        s1.next('ready');
        s2.next(bio);
      `, { z3: false });
      assertEqual(rSiblingOop.taintFlows.length, 1,
        'sibling-var forward-captured constructor + OOP receiver delegation must propagate bio flow with 0 FP on safeSink');

      // 2a. Negated stateless re.test(s) fast-path guard (lodash escape pattern) -> 0 flows.
      const rNegRegexSafe = await api.analyze(`
        const bio = new URLSearchParams(location.search).get('bio') || '';
        const reHas = /[&<>"']/;
        const map = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
        const escaped = bio && reHas.test(bio)
          ? bio.replace(/[&<>"']/g, (ch) => map[ch])
          : bio;
        document.getElementById('out').innerHTML = '<p>' + escaped + '</p>';
      `, { z3: false });
      assertEqual(rNegRegexSafe.taintFlows.length, 0,
        'stateless unanchored !/[&<>"\']/.test(bio) fast-path + replace must prove 0 flows');

      // 2b. Negative soundness: stateful /g regex MUST NOT derive negated exclusion facts.
      const rNegRegexStateful = await api.analyze(`
        const bio = new URLSearchParams(location.search).get('bio') || '';
        const reStateful = /[&<>"']/g;
        if (!reStateful.test(bio)) {
          document.getElementById('out').innerHTML = bio;
        }
      `, { z3: false });
      assertEqual(rNegRegexStateful.taintFlows.length, 1,
        'stateful /g regex !re.test(bio) must NOT suppress XSS flow (lastIndex may be non-zero)');

      // 2c. Negative soundness: anchored /^[&<>"']/ MUST NOT derive whole-string exclusion facts.
      const rNegRegexAnchored = await api.analyze(`
        const bio = new URLSearchParams(location.search).get('bio') || '';
        if (!/^[&<>"']/.test(bio)) {
          document.getElementById('out').innerHTML = bio;
        }
      `, { z3: false });
      assertEqual(rNegRegexAnchored.taintFlows.length, 1,
        'anchored !/^[&<>"\']/.test(bio) only constrains index 0 and must still flag XSS flow');

      // 3. Minified single-expression boolean predicate (`!(!e || "[object Object]" !== o.call(e)) && ...`)
      //    + Array.isArray + _fromBlock + branchPhiRefRegs distinguishes guarded vs unguarded deep extend.
      const mkDeepExtend = (guardProto) => `
        var o = Object.prototype.toString;
        var r = Object.getPrototypeOf;
        var v = Object.prototype.hasOwnProperty;
        var a = v.toString;
        var l = a.call(Object);
        var k = {
          isPlainObject: function (e) {
            var t, n;
            return !(!e || "[object Object]" !== o.call(e)) &&
              (!(t = r(e)) || "function" == typeof (n = v.call(t, "constructor") && t.constructor) && a.call(n) === l);
          }
        };
        function ext() {
          var e, t, n, rv, i, ob, dst = arguments[0] || {}, s = 1, u = arguments.length, deep = false;
          "boolean" == typeof dst && (deep = dst, dst = arguments[s] || {}, s++);
          "object" == typeof dst || "function" == typeof dst || (dst = {});
          for (; s < u; s++) {
            if (null != (e = arguments[s])) {
              for (t in e) {
                rv = e[t];
                if (${guardProto ? '"__proto__" !== t && ' : ''}dst !== rv) {
                  if (deep && rv && (k.isPlainObject(rv) || (i = Array.isArray(rv)))) {
                    n = dst[t];
                    ob = i && !Array.isArray(n) ? [] : i || k.isPlainObject(n) ? n : {};
                    i = false;
                    dst[t] = ext(deep, ob, rv);
                  } else if (void 0 !== rv) {
                    dst[t] = rv;
                  }
                }
              }
            }
          }
          return dst;
        }
        var raw = new URLSearchParams(location.search).get("p") || "{}";
        ext(true, {}, JSON.parse(raw));
        document.getElementById("out").innerHTML = ({}).polluted || "";
      `;
      const rExtVuln = await api.analyze(mkDeepExtend(false), { z3: false });
      assertEqual(rExtVuln.taintFlows.length, 1,
        'unguarded deep extend must flag prototype pollution (1 flow)');
      const rExtSafe = await api.analyze(mkDeepExtend(true), { z3: false });
      assertEqual(rExtSafe.taintFlows.length, 0,
        '__proto__-guarded deep extend with minified single-expression isPlainObject must prove 0 flows');

      // 4. Singleton intrinsic identity (`o === Reflect.getPrototypeOf({})` throw guard) -> 0 flows.
      const rReflectGuard = await api.analyze(`
        const key1 = new URLSearchParams(location.search).get('k1') || 'a';
        const key2 = new URLSearchParams(location.search).get('k2') || 'b';
        const val = new URLSearchParams(location.search).get('val') || '';
        const root = {};
        const step = root[key1];
        if (step && typeof step === 'object') {
          if (step === Reflect.getPrototypeOf({})) throw new Error('blocked');
          step[key2] = val;
        }
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rReflectGuard.taintFlows.length, 0,
        'singleton Reflect.getPrototypeOf({}) identity throw guard must prove 0 flows');

      // 5. Realm Global*Ctor equality (`self.Object === Object`) + short-circuit `||` contradiction
      //    eliminates unreachable `Function("return this")()` from CSP unsafe-eval.
      const cspRoot = await cspDerive.derive(`
        var freeGlobal = typeof global == 'object' && global && global.Object === Object && global;
        var freeSelf = typeof self == 'object' && self && self.Object === Object && self;
        var root = freeGlobal || freeSelf || Function('return this')();
        document.getElementById('out').textContent = typeof root;
      `);
      assertEqual(cspRoot['report-unsafe-eval'], false,
        'freeGlobal || freeSelf || Function("return this")() must prove Function() dead and keep report-unsafe-eval false');

      // 6. Scalar-to-Array normalization self-recursion (`typeof path === "string" -> set(obj, path.split("."), val)`).
      const rNormRec = await api.analyze(`
        function setPath(obj, path, val) {
          if (typeof path === 'string') return setPath(obj, path.split('.'), val);
          const head = path[0];
          if (path.length === 1) { obj[head] = val; return; }
          if (obj[head] === undefined) obj[head] = {};
          return setPath(obj[head], path.slice(1), val);
        }
        const p = new URLSearchParams(location.search);
        setPath({}, p.get('path') || 'a.b', p.get('val') || '');
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rNormRec.taintFlows.length, 1,
        'scalar-to-Array normalizing recursive setPath must enter array worker and flag prototype pollution (1 flow)');
    },
  },
  {
    name: 'design 60: D74 sound formulaForValue/!unop, may-throw applyNew & callee heap split, partial-receiver dynIdx, Array.length uint32, hasOwn/ownKeyOf activation identity, filter-length narrowing & JSON.parse OneOf folding',
    async fn() {
      const api = require('../src/index.js');

      // 1. Formula-less tainted values MUST NOT alias via a shared page-scoped symbol in Z3,
      //    and `!(...)` on non-formula values must not fabricate contradictory symbols.
      const rNoAlias = await api.analyze(`
        const raw = new URLSearchParams(location.search).get('s') || '';
        const parts = raw.split(/[\\r\\n]+/);
        const a = parts[0] || '';
        const b = parts[1] || '';
        if (a.trim() === '"' && b.trim() !== '"') {
          document.getElementById('out').innerHTML = a;
        }
      `, { z3: true });
      assertEqual(rNoAlias.partial, false, 'distinct formula-less split pieces must not partial');
      assertEqual(rNoAlias.taintFlows.length, 1,
        'distinct formula-less split pieces must not alias in Z3 (1 reachable flow)');

      // 2. applyNew may-throw constructor preserves post-throw-check writes on normal path
      //    AND propagates pre-throw mutations into enclosing catch block.
      const rCtorNormal = await api.analyze(`
        function Box(v) {
          if (v === null) throw new Error('null');
          this.val = v;
        }
        const q = new URLSearchParams(location.search).get('q');
        const b = new Box(q);
        document.getElementById('out').innerHTML = b.val;
      `, { z3: false });
      assertEqual(rCtorNormal.taintFlows.length, 1,
        'may-throw constructor must preserve this.val written after throw check on normal path (1 flow)');

      const rCtorCatch = await api.analyze(`
        const log = {};
        function Box(v) {
          log.seen = v;
          if (v) throw new Error('boom');
        }
        const q = new URLSearchParams(location.search).get('q') || '';
        try { new Box(q); } catch (e) { document.getElementById('out').innerHTML = log.seen; }
      `, { z3: false });
      assertEqual(rCtorCatch.taintFlows.length, 1,
        'may-throw constructor must preserve pre-throw mutations visible in catch block (1 flow)');

      // 3a. state.dynIdx positive: guarded write + read excludes Object.prototype / GlobalObjectCtor.
      const rDynIdxSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k1 = p.get('k1') || 'a';
        const k2 = p.get('k2') || 'b';
        const val = p.get('val') || '';
        const root = {};
        if (k1 !== '__proto__') {
          if (!root[k1] || typeof root[k1] !== 'object') root[k1] = {};
          const next = root[k1];
          next[k2] = val;
        }
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rDynIdxSafe.taintFlows.length, 0,
        'dynIdx guarded write + read must exclude GlobalObjectCtor and prove 0 pollution flows');

      // 3b. state.dynIdx negative soundness: alias mutation invalidates dynIdx.
      const rDynIdxAlias = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'a';
        const obj = { a: 'safe' };
        const alias = obj;
        if (obj[k] === 'safe') {
          alias[k] = p.get('evil') || '';
          document.getElementById('out').innerHTML = obj[k];
        }
      `, { z3: false });
      assertEqual(rDynIdxAlias.taintFlows.length, 1,
        'alias write alias[k] = evil must invalidate dynIdx and flag XSS (1 flow)');

      // 3c. Partial-receiver dynIdx negative soundness: stateful getter variant inside Disjunct re-evaluates fresh.
      const rDynIdxGetter = await api.analyze(`
        let n = 0;
        const evil = { get x() { return n++ === 0 ? {} : location.hash; } };
        const o = Math.random() > 0.5 ? {} : evil;
        const k = 'x';
        if (typeof o[k] === 'object') {
          document.getElementById('out').innerHTML = o[k];
        }
      `, { z3: false });
      assertEqual(rDynIdxGetter.taintFlows.length, 1,
        'partial coveredObjIds dynIdx must still invoke uncovered stateful getter fresh (1 flow)');

      // 3d. ECMA-262 §10.4.2.4 ArraySetLength negative soundness: arr[k] = [] keeps uint32 number reachable.
      const rArrLenSound = await api.analyze(`
        const arr = [];
        const k = new URLSearchParams(location.search).get('k') || '0';
        arr[k] = [location.hash];
        if (typeof arr[k] === 'number') {
          document.getElementById('out').innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rArrLenSound.taintFlows.length, 1,
        'arr[k] = [] with k potentially "length" must keep uint32 number reachable per ECMA-262 §10.4.2.4 (1 flow)');

      // 4. Aliased Object.prototype.hasOwnProperty.call narrowing (positive + negative).
      const rHasOwnSafe = await api.analyze(`
        const hasOwn = Object.prototype.hasOwnProperty;
        const p = new URLSearchParams(location.search);
        const k1 = p.get('k1') || 'a';
        const k2 = p.get('k2') || 'b';
        const val = p.get('val') || '';
        const o = { a: { b: 'ok' } };
        if (hasOwn.call(o, k1)) {
          const sub = o[k1];
          if (sub && typeof sub === 'object') sub[k2] = val;
        }
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rHasOwnSafe.taintFlows.length, 0,
        'aliased Object.prototype.hasOwnProperty.call(o, k1) must narrow o[k1] to own properties (0 flows)');

      const rHasOwnTainted = await api.analyze(`
        const hasOwn = Object.prototype.hasOwnProperty;
        const p = new URLSearchParams(location.search);
        const o = { a: p.get('bio') || '' };
        const k = p.get('k') || 'a';
        if (hasOwn.call(o, k)) {
          document.getElementById('out').innerHTML = o[k];
        }
      `, { z3: false });
      assertEqual(rHasOwnTainted.taintFlows.length, 1,
        'hasOwn narrowing must preserve tainted own-property values (1 flow)');

      // 5. Object.keys ownKeyOf positive + 4 negative-soundness cases (delete, diff obj, recursion, ClosureCell reassign).
      const rOwnKeysSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k2 = p.get('k2') || 'b';
        const val = p.get('val') || '';
        const src = { a: { x: 1 } };
        Object.keys(src).forEach((k) => {
          const sub = src[k];
          if (sub && typeof sub === 'object') sub[k2] = val;
        });
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rOwnKeysSafe.taintFlows.length, 0,
        'Object.keys(src) ownKeyOf must exclude inherited Object.prototype/GlobalObjectCtor (0 flows)');

      const rOwnKeysDelDefProp = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'a';
        const v = p.get('v') || '';
        const o = {};
        Object.defineProperty(o, k, { value: 'x', enumerable: true, configurable: true });
        const ks = Object.keys(o);
        delete o[k];
        const sub = o[ks[0]];
        if (sub && typeof sub === 'object') sub.polluted = v;
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rOwnKeysDelDefProp.taintFlows.length, 1,
        'Object.defineProperty(o, k) + delete o[k] must invalidate ownKeyOf and flag __proto__ read (1 flow)');

      const rOwnKeysDelCtor = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'a';
        const v = p.get('v') || '';
        const o = {};
        o[k] = 'x';
        const ks = Object.keys(o);
        delete o[k];
        const sub = o[ks[0]];
        if (sub && sub.prototype) sub.prototype.polluted = v;
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rOwnKeysDelCtor.taintFlows.length, 1,
        'o[k]="x" + delete o[k] must invalidate ownKeyOf and flag inherited constructor.prototype pollution (1 flow)');

      const rOwnKeysTaintedKey = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const o = {};
        o[k] = 'safe';
        document.getElementById('out').innerHTML = Object.keys(o)[0];
      `, { z3: false });
      assertEqual(rOwnKeysTaintedKey.taintFlows.length, 1,
        'Object.keys(o) must preserve key taint from computedWriteKey even when values are untainted (1 flow)');

      const rOwnKeysDiffObj = await api.analyze(`
        const o1 = {};
        const raw = JSON.parse(new URLSearchParams(location.search).get('p') || '{}');
        const arg = Math.random() > 0.5 ? o1 : raw;
        const ks = Object.keys(arg);
        const sub = o1[ks[0]];
        if (sub && typeof sub === 'object') sub.polluted = new URLSearchParams(location.search).get('v') || '';
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rOwnKeysDiffObj.taintFlows.length, 1,
        'same-receiver ownKeyOf token from arg must NOT suppress inherited read on distinct object o1 (1 flow)');

      const rOwnKeysRec = await api.analyze(`
        function f(e, depth) {
          if (depth === 0) return Object.keys(e)[0];
          const k = f(JSON.parse(new URLSearchParams(location.search).get('p') || '{}'), 0);
          const sub = e[k];
          if (sub && typeof sub === 'object') sub.polluted = new URLSearchParams(location.search).get('v') || '';
        }
        f({}, 1);
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rOwnKeysRec.taintFlows.length, 1,
        'recursive inner activation ownKeyOf token must NOT match outer activation receiver (1 flow)');

      const rOwnKeysReassign = await api.analyze(`
        let e = JSON.parse(new URLSearchParams(location.search).get('p') || '{}');
        const ks = Object.keys(e);
        const swap = () => { e = {}; };
        swap();
        const sub = e[ks[0]];
        if (sub && typeof sub === 'object') sub.polluted = new URLSearchParams(location.search).get('v') || '';
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rOwnKeysReassign.taintFlows.length, 1,
        'reassigning captured ClosureCell e after Object.keys(e) must invalidate ownKeyOf (1 flow)');

      // 6. Nested short-circuit dead-operand elimination + relational `typeof x < "u"` + loose nullish narrowing.
      const rRelTypeof = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k1 = p.get('k1') || 'a';
        const k2 = p.get('k2') || 'b';
        const val = p.get('val') || '';
        const l = false;
        const o = {};
        if (k1 !== '__proto__') {
          const d = Object.prototype.toString.call(o[k1]);
          const a = d === '[object Object]' || d === '[object Array]';
          if (!l && !a && typeof o[k1] < 'u') throw new Error('blocked');
          if (o[k1] == null) o[k1] = {};
          o[k1][k2] = val;
        }
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rRelTypeof.taintFlows.length, 0,
        'nested short-circuit + relational typeof o[k1] < "u" + loose o[k1] == null must prove 0 pollution flows');

      // 7. RegExp alternation optionalCaptureGroupIndices + non-formula match fallback.
      const rAltMatch = await api.analyze(`
        const s = (new URLSearchParams(location.search).get('s') || '').split(/[\\r\\n]+/)[0] || '';
        const m = s.match(/(foo)|(bar)/);
        if (m && m[1] === undefined) {
          document.getElementById('out').innerHTML = s;
        }
      `, { z3: false });
      assertEqual(rAltMatch.taintFlows.length, 1,
        'alternation capture group (foo)|(bar) must be optional (m[1] === undefined reachable -> 1 flow)');

      // 8a. Array.prototype.filter + length-equality narrowing + split.join.split + normal/throw heap split (positive).
      const rFilterSafe = await api.analyze(`
        const blocked = ['__proto__', 'prototype', 'constructor'];
        const isSafe = (seg) => blocked.indexOf(seg) === -1;
        function checkPath(e, sep) {
          const t = e.split(sep);
          const n = t.filter(isSafe);
          if (n.length !== t.length) throw new Error('blocked');
          return t;
        }
        const p = new URLSearchParams(location.search);
        const path = p.get('path') || 'a.b';
        const val = p.get('val') || '';
        const segs = checkPath(path, '.').join('.').split('.');
        const o = {};
        const sub = o[segs[0]];
        if (sub && typeof sub === 'object') sub[segs[1]] = val;
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rFilterSafe.taintFlows.length, 0,
        'filter + n.length !== t.length throw guard + split/join/split must prove 0 pollution flows');

      // 8b. Array.prototype.filter length narrowing negative soundness: mutating source array invalidates _filterMeta.
      const rFilterMutated = await api.analyze(`
        const blocked = ['__proto__', 'prototype', 'constructor'];
        const isSafe = (seg) => blocked.indexOf(seg) === -1;
        const p = new URLSearchParams(location.search);
        const path = p.get('path') || 'a.b';
        const val = p.get('val') || '';
        const t = path.split('.');
        const n = t.filter(isSafe);
        t[0] = p.get('raw') || '__proto__';
        if (n.length !== t.length) throw new Error('blocked');
        const o = {};
        const sub = o[t[0]];
        if (sub && typeof sub === 'object') sub[t[1]] = val;
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rFilterMutated.taintFlows.length, 1,
        'mutating t between t.filter() and n.length !== t.length must invalidate _filterMeta and flag pollution (1 flow)');

      // 8c. Normal/throw heap split negative soundness: catch block still observes un-narrowed pre-throw state.
      const rThrowHeapCatch = await api.analyze(`
        let escaped;
        const blocked = ['__proto__', 'prototype', 'constructor'];
        const isSafe = (seg) => blocked.indexOf(seg) === -1;
        function checkPath(e) {
          const t = e.split('.');
          escaped = t;
          const n = t.filter(isSafe);
          if (n.length !== t.length) throw new Error('blocked');
          return t;
        }
        const p = new URLSearchParams(location.search);
        try {
          checkPath(p.get('path') || 'a.b');
        } catch (err) {
          const o = {};
          const sub = o[escaped[0]];
          if (sub && typeof sub === 'object') sub[escaped[1]] = p.get('val') || '';
        }
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rThrowHeapCatch.taintFlows.length, 1,
        'catch block after throwing checkPath must still observe un-narrowed escaped array and flag pollution (1 flow)');

      // 9. JSON.parse(OneOf) exact folding + invalid-variant mayThrow soundness.
      const rJsonOneOf = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const u = k === 'a' ? 'true' : (k === 'b' ? 'false' : 'null');
        const parsed = JSON.parse(u);
        if (typeof parsed === 'object' && parsed !== null) {
          document.getElementById('out').innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rJsonOneOf.taintFlows.length, 0,
        'JSON.parse over OneOf("true", "false", "null") must fold to exact primitives (non-null object unreachable -> 0 flows)');

      const rJsonOneOfThrow = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const u = k === 'a' ? 'true' : 'not-json';
        try {
          JSON.parse(u);
        } catch (err) {
          document.getElementById('out').innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rJsonOneOfThrow.taintFlows.length, 1,
        'JSON.parse over OneOf containing invalid JSON must preserve mayThrow catch reachability (1 flow)');
    },
  },
  {
    name: 'design 61: recursive 2-level capture resolution, closure-captured intrinsics, JSON.parse instanceof & proto-mutation soundness, Phi param guard soundness, cellCacheFingerprint, unbounded Array slice recursion & regex replace exact-exclusion preservation',
    async fn() {
      const api = require('../src/index.js');
      const D = require('../src/domain.js');

      // 1a. Recursive 2-level nested closure capture + closure-captured builtin intrinsics (deep-extend pattern).
      const rRecCaptureVuln = await api.analyze(`
        function merge(target, src) {
          Object.keys(src).forEach(function(key) {
            const val = src[key];
            if (val && typeof val === 'object') {
              const prev = target[key];
              target[key] = merge(prev && typeof prev === 'object' ? prev : {}, val);
            } else {
              target[key] = val;
            }
          });
          return target;
        }
        const data = JSON.parse(new URLSearchParams(location.search).get('p') || '{}');
        merge({}, data);
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rRecCaptureVuln.partial, false, 'recursive 2-level closure merge must not be partial');
      assert(rRecCaptureVuln.taintFlows.length >= 1,
        'recursive 2-level closure merge without __proto__ guard must flag prototype pollution (>= 1 flow)');

      const rRecCaptureSafe = await api.analyze(`
        function merge(target, src) {
          Object.keys(src).forEach(function(key) {
            if (key === '__proto__' || key === 'constructor' || key === 'prototype') return;
            const val = src[key];
            if (val && typeof val === 'object') {
              const prev = target[key];
              target[key] = merge(prev && typeof prev === 'object' ? prev : {}, val);
            } else {
              target[key] = val;
            }
          });
          return target;
        }
        const data = JSON.parse(new URLSearchParams(location.search).get('p') || '{}');
        merge({}, data);
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rRecCaptureSafe.taintFlows.length, 0,
        'recursive 2-level closure merge with magic-key guard must prove 0 pollution flows');

      const rRecCapturePosCtrl = await api.analyze(`
        function merge(target, src) {
          Object.keys(src).forEach(function(key) {
            if (key === '__proto__' || key === 'constructor' || key === 'prototype') return;
            const val = src[key];
            if (val && typeof val === 'object') {
              const prev = target[key];
              target[key] = merge(prev && typeof prev === 'object' ? prev : {}, val);
            } else {
              target[key] = val;
            }
          });
          return target;
        }
        const data = JSON.parse(new URLSearchParams(location.search).get('p') || '{}');
        const out = merge({}, data);
        document.getElementById('out').innerHTML = out.a.b || '';
      `, { z3: false });
      assert(rRecCapturePosCtrl.taintFlows.length >= 1,
        'guarded recursive 2-level merge positive control must still copy depth-2 nested taint (>= 1 flow)');

      // 1b. Escaped closure envCellId isolation across recursive activations.
      const rRecEscape = await api.analyze(`
        let saved;
        function f(x, depth) {
          if (depth === 0) {
            saved = function() { return x; };
            f('safe', 1);
          }
        }
        f(new URLSearchParams(location.search).get('q') || '', 0);
        document.getElementById('out').innerHTML = saved();
      `, { z3: false });
      assert(rRecEscape.taintFlows.length >= 1,
        'escaped closure from outer recursive activation must keep outer activation binding (>= 1 flow)');

      // 2a. ECMA-262 §25.5.1 jsonDecoded instanceof (Date/RegExp/user ctor) + non-formula child propagation.
      const rJsonInstSafe = await api.analyze(`
        class Custom {}
        const raw = new URLSearchParams(location.search).get('p') || '{}';
        const d = JSON.parse(raw);
        if (d instanceof Date || d.nested instanceof RegExp || d.nested instanceof Custom) {
          document.getElementById('out').innerHTML = raw;
        }
      `, { z3: false });
      assertEqual(rJsonInstSafe.taintFlows.length, 0,
        'JSON.parse values and nested properties cannot be Date/RegExp/Custom instances (0 flows)');

      // 2b. Plain-object __proto__ write must NOT spuriously invalidate jsonDecoded instanceof.
      const rJsonPlainProto = await api.analyze(`
        const raw = new URLSearchParams(location.search).get('p') || '{}';
        const d = JSON.parse(raw);
        d.__proto__ = {};
        if (d instanceof Date) {
          document.getElementById('out').innerHTML = raw;
        }
      `, { z3: false });
      assertEqual(rJsonPlainProto.taintFlows.length, 0,
        'setting __proto__ to a plain object must not falsely make JSON.parse value instanceof Date (0 flows)');

      // 2c. Negative soundness: mutating __proto__ to new Date() MUST invalidate jsonDecoded instanceof.
      const rJsonMutProto = await api.analyze(`
        const raw = new URLSearchParams(location.search).get('p') || '{}';
        const d = JSON.parse(raw);
        d.__proto__ = new Date();
        if (d instanceof Date) {
          document.getElementById('out').innerHTML = raw;
        }
      `, { z3: false });
      assert(rJsonMutProto.taintFlows.length >= 1,
        'mutating __proto__ to new Date() must invalidate jsonDecoded instanceof and reach sink (>= 1 flow)');

      // 3a. Single-live-incoming SSA Phi parameter guard + Disjunct(Interval, String) in freshParamAddedSan.
      const rPhiGuardSafe = await api.analyze(`
        function assertSafeKey(k) {
          if (typeof k !== 'string' && typeof k !== 'number') k = String(k);
          if (k === '__proto__' || k === 'prototype' || k === 'constructor') throw new Error('blocked');
        }
        const p = new URLSearchParams(location.search);
        const k = p.get('n') ? Number(p.get('n')) : (p.get('k') || 'a');
        assertSafeKey(k);
        const o = {};
        const sub = o[k] || (o[k] = {});
        sub.polluted = p.get('v') || '';
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rPhiGuardSafe.taintFlows.length, 0,
        'guard with dead coercion Phi and Disjunct(Number, String) must prove 0 pollution flows');

      // 3b. Negative soundness: early-return bypass before guard must NOT add !__proto__.
      const rPhiGuardBypass = await api.analyze(`
        function leakyGuard(k, skip) {
          if (skip) return;
          if (k === '__proto__' || k === 'prototype' || k === 'constructor') throw new Error('blocked');
        }
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'a';
        leakyGuard(k, Boolean(p.get('skip')));
        const o = {};
        const sub = o[k] || (o[k] = {});
        sub.polluted = p.get('v') || '';
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rPhiGuardBypass.taintFlows.length >= 1,
        'guard with early-return bypass exit must NOT propagate !__proto__ to caller (>= 1 flow)');

      // 4. WeakMap-memoized cellCacheFingerprint exact equivalence with cell contents.
      const cA = Object.freeze({ kind: 'Object', fields: Object.freeze({ a: D.concrete(1, 'number') }), proto: 'builtin:Object.prototype', typeName: 'Object' });
      const cA2 = Object.freeze({ kind: 'Object', fields: Object.freeze({ a: D.concrete(1, 'number') }), proto: 'builtin:Object.prototype', typeName: 'Object' });
      const cDiffField = Object.freeze({ kind: 'Object', fields: Object.freeze({ a: D.concrete(2, 'number') }), proto: 'builtin:Object.prototype', typeName: 'Object' });
      const cDiffProto = Object.freeze({ kind: 'Object', fields: Object.freeze({ a: D.concrete(1, 'number') }), proto: null, typeName: 'Object' });
      const cClass1 = Object.freeze({ kind: 'Object', fields: Object.freeze({}), proto: 'builtin:Object.prototype', typeName: 'Object', classChain: Object.freeze(['A']) });
      const cClass2 = Object.freeze({ kind: 'Object', fields: Object.freeze({}), proto: 'builtin:Object.prototype', typeName: 'Object', classChain: Object.freeze(['B']) });
      assertEqual(D.cellCacheFingerprint(cA), D.cellCacheFingerprint(cA2), 'structurally identical cells must share fingerprint');
      assert(D.cellCacheFingerprint(cA) !== D.cellCacheFingerprint(cDiffField), 'distinct field values must produce distinct fingerprints');
      assert(D.cellCacheFingerprint(cA) !== D.cellCacheFingerprint(cDiffProto), 'distinct prototypes must produce distinct fingerprints');
      assert(D.cellCacheFingerprint(cClass1) !== D.cellCacheFingerprint(cClass2), 'distinct classChain arrays must produce distinct fingerprints');

      // 5. Unbounded [0, +Inf] Array slice recursion terminates cleanly with taint preserved.
      const rSliceRec = await api.analyze(`
        function joinTail(arr) {
          if (arr.length === 0) return '';
          if (arr.length === 1) return arr[0];
          const mid = Math.floor(arr.length / 2);
          return joinTail(arr.slice(0, mid)) + joinTail(arr.slice(mid));
        }
        const parts = (new URLSearchParams(location.search).get('q') || '').split(',');
        document.getElementById('out').innerHTML = joinTail(parts);
      `, { z3: false });
      assertEqual(rSliceRec.partial, false, 'divide-and-conquer slice recursion over split() must terminate cleanly');
      assert(rSliceRec.taintFlows.length >= 1, 'divide-and-conquer slice recursion must preserve taint (>= 1 flow)');

      // 6. Sound formal-language preservation of !__proto__/!prototype/!constructor on String.prototype.replace.
      const mkReplaceProg = (expr) => `
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'a';
        const v = p.get('v') || '';
        if (k !== '__proto__' && k !== 'prototype' && k !== 'constructor') {
          const clean = ${expr};
          const o = {};
          const sub = o[clean] || (o[clean] = {});
          sub.polluted = v;
        }
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `;
      for (const [label, expr, wantZero] of [
        ['replace-disjoint-group', 'k.replace(/\\\\([.[\\]])/g, "$1")', true],
        ['replace-literal-dot', 'k.replace(/foo/g, ".")', true],
        ['replace-literal-dollar', 'k.replace(/foo/g, "$$")', true],
        ['replace-dot-group-unsafe', 'k.replace(/\\\\(.)/g, "$1")', false],
        ['replace-opt-alt-group-unsafe', 'k.replace(/(a)|([.])/g, "$2")', false],
        ['replace-star-group-unsafe', 'k.replace(/x([.]*)/g, "$1")', false],
        ['replace-empty-unsafe', 'k.replace(/x/g, "")', false],
        ['replace-magic-char-unsafe', 'k.replace(/x/g, "o")', false],
      ]) {
        const res = await api.analyze(mkReplaceProg(expr), { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        if (wantZero) {
          assertEqual(res.taintFlows.length, 0, label + ' must preserve !__proto__ (0 flows)');
        } else {
          assert(res.taintFlows.length >= 1, label + ' must NOT preserve !__proto__ (>= 1 flow)');
        }
      }
    },
  },
  {
    name: 'design 62: unknown-length Array meta.any, dynamic Object.getOwnPropertyDescriptor, built-in prototype hasOwn, 2-CFA @p isolation, numeric unary + resolveDynRef, & universal 0..length array-validation loop invariant',
    async fn() {
      const api = require('../src/index.js');

      // 1. Unknown-length Array meta.any soundness + global match() length [1, +Inf].
      const rMatchIdx1 = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const raw = p.get('path') || 'a.b';
        const parts = raw.match(/[^.]+/g);
        if (parts) {
          document.getElementById('out').innerHTML = parts[1] || '';
        }
      `, { z3: false });
      assertEqual(rMatchIdx1.partial, false, 'global match()[1] must not be partial');
      assert(rMatchIdx1.taintFlows.length >= 1, 'unknown-length global match()[1] must preserve taint via meta.any (>= 1 flow)');

      const rMatchLoopPP = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const parts = (p.get('path') || 'a.b').match(/[^.]+/g) || [];
        let cur = {};
        for (let i = 0; i < parts.length - 1; i++) {
          cur = cur[parts[i]] || (cur[parts[i]] = {});
        }
        cur[parts[parts.length - 1]] = p.get('v') || '';
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rMatchLoopPP.partial, false, 'global match() prototype pollution must not be partial');
      assert(rMatchLoopPP.taintFlows.length >= 1, 'global match() multi-segment walk must detect prototype pollution (>= 1 flow)');

      // 2. ECMA-262 §20.1.2.8 sound dynamic-key Object.getOwnPropertyDescriptor.
      const rGopdJson = await api.analyze(`
        const src = JSON.parse(new URLSearchParams(location.search).get('p') || '{}');
        const dst = {};
        for (const k of Object.keys(src)) {
          const d = Object.getOwnPropertyDescriptor(src, k);
          if (d && d.value && typeof d.value === 'object') {
            const target = dst[k] || (dst[k] = {});
            for (const k2 of Object.keys(d.value)) {
              const d2 = Object.getOwnPropertyDescriptor(d.value, k2);
              if (d2) target[k2] = d2.value;
            }
          }
        }
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rGopdJson.partial, false, 'dynamic getOwnPropertyDescriptor JSON merge must not be partial');
      assert(rGopdJson.taintFlows.length >= 1, 'dynamic Object.getOwnPropertyDescriptor must preserve jsonDecoded & taint (>= 1 flow)');

      const rGopdHeapGetter = await api.analyze(`
        const q = new URLSearchParams(location.search).get('q') || '';
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const o = { get a() { return q; }, b: 'safe' };
        const d = Object.getOwnPropertyDescriptor(o, k);
        if (d && d.get) document.getElementById('out').innerHTML = d.get();
      `, { z3: false });
      assertEqual(rGopdHeapGetter.partial, false, 'dynamic getOwnPropertyDescriptor getter must not be partial');
      assert(rGopdHeapGetter.taintFlows.length >= 1, 'dynamic Object.getOwnPropertyDescriptor must preserve own getter closures (>= 1 flow)');

      // 3. ECMA-262 §20.1.3.2 own built-in prototype methods in hasOwn/hasOwnProperty + delete soundness.
      const rIsPlainTrue = await api.analyze(`
        const o = { x: 1 };
        const proto = Object.getPrototypeOf(o);
        const isPlain = !!(proto && proto.hasOwnProperty('isPrototypeOf'));
        if (!isPlain) document.getElementById('out').innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rIsPlainTrue.partial, false, 'isPlainObject check must not be partial');
      assertEqual(rIsPlainTrue.taintFlows.length, 0, 'Object.prototype.hasOwnProperty("isPrototypeOf") must fold to true (0 flows)');

      const rIsPlainDeleted = await api.analyze(`
        delete Object.prototype.isPrototypeOf;
        const proto = Object.getPrototypeOf({});
        const isPlain = !!(proto && proto.hasOwnProperty('isPrototypeOf'));
        if (!isPlain) document.getElementById('out').innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rIsPlainDeleted.partial, false, 'deleted builtin prototype method check must not be partial');
      assert(rIsPlainDeleted.taintFlows.length >= 1, 'deleting Object.prototype.isPrototypeOf must disable true-folding (>= 1 flow)');

      // 4. 2-CFA non-recursive parent call site @p heap isolation inside module wrapper IIFEs.
      const r2Cfa = await api.analyze(`
        (function() {
          function Cache() { this.clear(); }
          Cache.prototype.clear = function() { this._values = Object.create(null); };
          Cache.prototype.set = function(k, v) { this._values[k] = v; };
          Cache.prototype.get = function(k) { return this._values[k]; };
          const safeCache = new Cache();
          const taintedCache = new Cache();
          safeCache.set('msg', 'hello');
          taintedCache.set('msg', new URLSearchParams(location.search).get('q') || '');
          document.getElementById('safe').innerHTML = safeCache.get('msg');
          document.getElementById('unsafe').innerHTML = taintedCache.get('msg');
        })();
      `, { z3: false });
      assertEqual(r2Cfa.partial, false, '2-CFA Cache instances must not be partial');
      assertEqual(r2Cfa.taintFlows.length, 1, 'distinct Cache instances inside wrapper IIFE must not alias _values (exact 1 flow)');

      // 5. Iterative resolveDynRef unwrapping numeric-identity unary + and uniform-ref postfix Phi.
      const rUnaryPlusGuard = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const parts = (p.get('path') || 'a.b').split('.');
        let cur = {};
        let n = 0;
        while (n < parts.length) {
          const seg = parts[n];
          if (seg === '__proto__' || seg === 'prototype' || seg === 'constructor') {
            throw new Error('blocked');
          }
          const next = parts[n++];
          cur = cur[next] || (cur[next] = {});
        }
        cur.polluted = p.get('v') || '';
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rUnaryPlusGuard.partial, false, 'postfix n++ guard must not be partial');
      assertEqual(rUnaryPlusGuard.taintFlows.length, 0, 'resolveDynRef must unwrap numeric unary + / postfix Phi and prove 0 pollution flows');

      // 6. Universal 0..arr.length-1 array-validation loop invariant + adversarial negative controls.
      const rLoopSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const parts = (p.get('path') || 'a.b').split('.');
        for (let i = 0; i < parts.length; ++i) {
          if (parts[i] === '__proto__' || parts[i] === 'prototype' || parts[i] === 'constructor') {
            throw new Error('blocked');
          }
        }
        let cur = {};
        for (let j = 0; j < parts.length; ++j) {
          cur = cur[parts[j]] || (cur[parts[j]] = {});
        }
        cur.polluted = p.get('v') || '';
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rLoopSafe.partial, false, 'universal validation loop must not be partial');
      assertEqual(rLoopSafe.taintFlows.length, 0, 'universal 0..length-1 validation loop must prove 0 pollution flows');

      const rLoopPosCtrl = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const parts = ['a', 'b'];
        for (let i = 0; i < parts.length; ++i) {
          if (parts[i] === '__proto__' || parts[i] === 'prototype' || parts[i] === 'constructor') {
            throw new Error('blocked');
          }
        }
        const dst = {};
        let cur = dst;
        for (let j = 0; j < parts.length; ++j) {
          cur = cur[parts[j]] || (cur[parts[j]] = {});
        }
        cur.val = p.get('v') || '';
        document.getElementById('out').innerHTML = dst.a.b.val || '';
      `, { z3: false });
      assert(rLoopPosCtrl.taintFlows.length >= 1, 'universal validation loop positive control must preserve normal taint (>= 1 flow)');

      for (const [label, loopBody] of [
        ['neg-continue-bypass', 'for (let i = 0; i < parts.length; ++i) { if (i === 0) continue; if (parts[i] === "__proto__" || parts[i] === "prototype" || parts[i] === "constructor") throw new Error("b"); }'],
        ['neg-break-early', 'for (let i = 0; i < parts.length; ++i) { if (i === 0) break; if (parts[i] === "__proto__" || parts[i] === "prototype" || parts[i] === "constructor") throw new Error("b"); }'],
        ['neg-stride-2', 'for (let i = 0; i < parts.length; i += 2) { if (parts[i] === "__proto__" || parts[i] === "prototype" || parts[i] === "constructor") throw new Error("b"); }'],
        ['neg-start-1', 'for (let i = 1; i < parts.length; ++i) { if (parts[i] === "__proto__" || parts[i] === "prototype" || parts[i] === "constructor") throw new Error("b"); }'],
        ['neg-double-inc', 'for (let i = 0; i < parts.length; ++i) { if (parts[i] === "__proto__" || parts[i] === "prototype" || parts[i] === "constructor") throw new Error("b"); i++; }'],
        ['neg-mutating-helper', 'function mutate(a) { a[0] = "__proto__"; } for (let i = 0; i < parts.length; ++i) { if (parts[i] === "__proto__" || parts[i] === "prototype" || parts[i] === "constructor") throw new Error("b"); mutate(parts); }'],
        ['neg-partial-guard-missing-constructor', 'for (let i = 0; i < parts.length; ++i) { if (parts[i] === "__proto__") throw new Error("b"); }'],
      ]) {
        const res = await api.analyze(`
          const p = new URLSearchParams(location.search);
          const parts = (p.get('path') || 'a.b').split('.');
          ${loopBody}
          let cur = {};
          for (let j = 0; j < parts.length; ++j) {
            cur = cur[parts[j]] || (cur[parts[j]] = {});
          }
          cur.polluted = p.get('v') || '';
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assert(res.taintFlows.length >= 1, label + ' adversarial negative control MUST still report pollution (>= 1 flow)');
      }
    },
  },
  {
    name: 'design 63: D77 Object.prototype.__proto__ accessor descriptor & Object.prototype method preservation, interprocedural paramTruth assertion narrowing, negated stateless RegExp.exec, variantOutFrom ternary Phi return splitting, and Array iterator (arr, idx) <-> elem dynIdx aliasing',
    async fn() {
      const api = require('../src/index.js');

      // 1. ECMA-262 §B.2.2.1 Object.getOwnPropertyDescriptor(Object.prototype, '__proto__')
      //    + Object.prototype method preservation after Object.getPrototypeOf({}).
      const rProtoDesc = await api.analyze(`
        const h = location.hash.slice(1);
        const proto = Object.getPrototypeOf({});
        // Materializing builtin:Object.prototype must NOT wipe Object.prototype.hasOwnProperty!
        const hasOwnOk = Object.prototype.hasOwnProperty.call({ a: 1 }, 'a');
        const createdOk = typeof Object.create(Object.prototype).hasOwnProperty === 'function';
        const nullProtoOk = typeof Object.create(null).hasOwnProperty === 'undefined';
        const desc = Object.getOwnPropertyDescriptor(proto, '__proto__');
        const hasDescGet = !!(desc && typeof desc.get === 'function' && desc.value === undefined);
        const hasOwnProto = Object.prototype.hasOwnProperty.call(Object.prototype, '__proto__');
        if (!hasOwnOk || !createdOk || !nullProtoOk || !hasDescGet || !hasOwnProto) {
          document.getElementById('safe').innerHTML = h;
        }
        // Calling desc.get.call(proxy) invokes the Proxy getPrototypeOf trap.
        let trapTaint = '';
        const p = new Proxy({}, { getPrototypeOf() { trapTaint = h; return Object.prototype; } });
        desc.get.call(p);
        document.getElementById('trap').innerHTML = trapTaint;
      `, { z3: false });
      assertEqual(rProtoDesc.partial, false, 'proto descriptor test must not be partial');
      assertEqual(rProtoDesc.taintFlows.length, 1,
        'Object.prototype.__proto__ descriptor & hasOwnProperty preservation must prune impossible branch and fire Proxy getPrototypeOf trap');

      // 2. Interprocedural truthy/falsy assertion narrowing (paramTruth) + unwrapped !cond
      //    + concrete-key GET_INDEX heap refinement + adversarial negative controls.
      const rAssertSafe = await api.analyze(`
        function ok(cond) { if (!cond) throw new Error('assertion failed'); }
        const p = new URLSearchParams(location.search);
        const arr = [p.get('k1') || 'a', p.get('k2') || 'b'];
        const val = p.get('v') || '';
        ok(arr[0] !== '__proto__' && arr[0] !== 'constructor' && arr[1] !== 'prototype');
        const dst = {};
        const sub = dst[arr[0]] || (dst[arr[0]] = {});
        sub[arr[1]] = val;
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rAssertSafe.partial, false, 'assert ok safe test must not be partial');
      assertEqual(rAssertSafe.taintFlows.length, 0,
        'interprocedural assert ok(cond) must refine caller argument and concrete array slot (0 pollution flows)');

      const rAssertPosCtrl = await api.analyze(`
        function ok(cond) { if (!cond) throw new Error('assertion failed'); }
        const p = new URLSearchParams(location.search);
        const arr = [p.get('k1') || 'a', p.get('k2') || 'b'];
        const val = p.get('v') || '';
        ok(arr[0] !== '__proto__' && arr[0] !== 'constructor' && arr[1] !== 'prototype');
        const dst = {};
        const sub = dst[arr[0]] || (dst[arr[0]] = {});
        sub[arr[1]] = val;
        document.getElementById('out').innerHTML = (dst.a && dst.a.b) || '';
      `, { z3: false });
      assert(rAssertPosCtrl.taintFlows.length >= 1, 'assert ok positive control must preserve normal taint (>= 1 flow)');

      for (const [label, code] of [
        ['neg-assert-early-return', `
          function ok(cond) { if (Math.random() > 0.5) return; if (!cond) throw new Error('fail'); }
          const p = new URLSearchParams(location.search);
          const k = p.get('k') || 'a';
          ok(k !== '__proto__');
          const sub = ({})[k] || {};
          sub.polluted = p.get('v') || '';
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['neg-assert-param-reassign', `
          function ok(cond) { cond = true; if (!cond) throw new Error('fail'); }
          const p = new URLSearchParams(location.search);
          const k = p.get('k') || 'a';
          ok(k !== '__proto__');
          const sub = ({})[k] || {};
          sub.polluted = p.get('v') || '';
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['neg-assert-catch-unrefined', `
          function ok(cond) { if (!cond) throw new Error('fail'); }
          const p = new URLSearchParams(location.search);
          const k = p.get('k') || 'a';
          try { ok(k !== '__proto__'); } catch (e) {
            const sub = ({})[k] || {};
            sub.polluted = p.get('v') || '';
          }
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assert(res.taintFlows.length >= 1, label + ' adversarial negative control MUST still report pollution (>= 1 flow)');
      }

      // 3. ECMA-262 §22.2.5.2 negated stateless unanchored RegExp.prototype.exec(s)
      //    + adversarial stateful /g and anchored /^.../ negative controls.
      const rExecSafe = await api.analyze(`
        const s = location.hash.slice(1);
        if (!/["'&<>]/.exec(s)) {
          document.getElementById('safe').innerHTML = '<p>' + s + '</p>';
        }
      `, { z3: false });
      assertEqual(rExecSafe.taintFlows.length, 0,
        'negated stateless unanchored RegExp.exec rejecting HTML metacharacters must prove 0 flows');

      for (const [label, reLit] of [
        ['neg-exec-global-stateful', '/["\'&<>]/g'],
        ['neg-exec-anchored', '/^["\'&<>]/'],
      ]) {
        const res = await api.analyze(`
          const s = location.hash.slice(1);
          const re = ${reLit};
          re.exec('<');
          if (!re.exec(s)) {
            document.getElementById('out').innerHTML = '<p>' + s + '</p>';
          }
        `, { z3: false });
        assert(res.taintFlows.length >= 1, label + ' MUST NOT sanitize HTML (>= 1 flow)');
      }

      // 4. variantOutFrom ternary Phi boolean predicate RETURN splitting (`extend` isArray pattern).
      const rTernaryPred = await api.analyze(`
        function isArr(v) {
          return typeof Array.isArray === 'function' ? Array.isArray(v) : false;
        }
        const raw = location.hash.slice(1);
        const x = Math.random() > 0.5 ? [raw] : { a: 'safe' };
        if (!isArr(x)) {
          document.getElementById('safe').innerHTML = x.a || '';
        }
      `, { z3: false });
      assertEqual(rTernaryPred.partial, false, 'ternary predicate return must not be partial');
      assertEqual(rTernaryPred.taintFlows.length, 0,
        'variantOutFrom must preserve _fromBlock across block execution so ternary Phi predicate splits true/false exits');

      // 5. ECMA-262 §23.1.3 Array iterator (arr, idx) <-> elem dynIdx aliasing
      //    (`safe-flat@2.0.2` pattern) + 5 adversarial soundness controls.
      const rIterSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const parts = (p.get('path') || 'a.b').split('.');
        const val = p.get('v') || '';
        const blocked = ['__proto__', 'constructor', 'prototype'];
        parts.reduce((acc, elem, idx) =>
          blocked.includes(parts[idx])
            ? acc
            : (acc[elem] || (acc[elem] = idx === parts.length - 1 ? val : {})), {});
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rIterSafe.partial, false, 'array reduce alias guard must not be partial');
      assertEqual(rIterSafe.taintFlows.length, 0,
        'Array.prototype.reduce (parts, idx) <-> elem dynIdx alias must prove 0 pollution flows');

      const rIterPosCtrl = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const parts = (p.get('path') || 'a.b').split('.');
        const val = p.get('v') || '';
        const blocked = ['__proto__', 'constructor', 'prototype'];
        const root = {};
        parts.reduce((acc, elem, idx) =>
          blocked.includes(parts[idx])
            ? acc
            : (acc[elem] || (acc[elem] = idx === parts.length - 1 ? val : {})), root);
        document.getElementById('out').innerHTML = (root.a && root.a.b) || '';
      `, { z3: false });
      assert(rIterPosCtrl.taintFlows.length >= 1, 'array reduce alias positive control must preserve normal taint (>= 1 flow)');

      for (const [label, code] of [
        ['neg-iter-mutate-arr', `
          const p = new URLSearchParams(location.search);
          const n = (p.get('path') || 'a.b').split('.');
          const v = p.get('v') || '';
          const l = ['__proto__', 'constructor', 'prototype'];
          n.reduce((t, o, u) => { n[u] = 'safe'; return l.includes(n[u]) ? t : (t[o] || (t[o] = u === n.length - 1 ? v : {})); }, {});
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['neg-iter-reassign-arr', `
          const p = new URLSearchParams(location.search);
          let n = (p.get('path') || 'a.b').split('.');
          const v = p.get('v') || '';
          const l = ['__proto__', 'constructor', 'prototype'];
          n.reduce((t, o, u) => { n = ['safe', 'safe']; return l.includes(n[u]) ? t : (t[o] || (t[o] = u === n.length - 1 ? v : {})); }, {});
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['neg-iter-reassign-idx', `
          const p = new URLSearchParams(location.search);
          const n = [p.get('k1') || 'a', p.get('k2') || 'b', 'safe'];
          const v = p.get('v') || '';
          const l = ['__proto__', 'constructor', 'prototype'];
          n.reduce((t, o, u) => { u = 2; return l.includes(n[u]) ? t : (t[o] || (t[o] = v)); }, {});
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['neg-iter-reassign-elem', `
          const p = new URLSearchParams(location.search);
          const n = (p.get('path') || 'a.b').split('.');
          const v = p.get('v') || '';
          const raw = p.get('k') || 'x';
          const l = ['__proto__', 'constructor', 'prototype'];
          n.reduce((t, o, u) => { if (l.includes(n[u])) return t; o = raw; return t[o] || (t[o] = v); }, {});
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['neg-iter-direct-call-cache-isolation', `
          const p = new URLSearchParams(location.search);
          const n = ['safe', 'safe'];
          const raw = p.get('k') || 'x';
          const v = p.get('v') || '';
          const l = ['__proto__', 'constructor', 'prototype'];
          const cb = (t, o, u) => l.includes(n[u]) ? t : (t[o] || (t[o] = {}));
          n.reduce(cb, {});
          const dst = cb({}, raw, 0);
          dst.polluted = v;
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
      ]) {
        const res = await api.analyze(code, { z3: false });
        assertEqual(res.partial, false, label + ' must not be partial');
        assert(res.taintFlows.length >= 1, label + ' adversarial negative control MUST still report pollution (>= 1 flow)');
      }
    },
  },
  {
    name: 'design 64: exact-length strPattern narrowing, Global* persistence, primitive/BoundMethod indexing, loose equality, Array some/every/includes refinement, prototype-chain index walk, & per-iteration for(let) capture (D78)',
    fn: async () => {
      // 1. Exact-length strPattern strict-equality narrowing + adversarial overridden constructor.
      const rExactSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'a';
        const v = p.get('v') || '';
        const o = {};
        function blocked(obj, key) {
          return (key === 'constructor' && typeof obj[key] === 'function') || key === '__proto__';
        }
        if (!blocked(o, k)) {
          const sub = o[k] || (o[k] = {});
          sub.polluted = v;
        }
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rExactSafe.partial, false, 'exact-length strPattern guard must not be partial');
      assertEqual(rExactSafe.taintFlows.length, 0,
        'k === "constructor" && typeof o[k] === "function" must prove 0 pollution flows');

      const rExactAdv = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'a';
        const v = p.get('v') || '';
        const o = { constructor: 1 };
        function blocked(obj, key) {
          return (key === 'constructor' && typeof obj[key] === 'function') || key === '__proto__';
        }
        if (!blocked(o, k)) {
          o[k] = v;
        }
        document.getElementById('out').innerHTML = o.constructor;
      `, { z3: false });
      assert(rExactAdv.taintFlows.length >= 1,
        'overridden { constructor: 1 } fails typeof === "function" guard and must report flow (>= 1)');

      const rExactTaintKeep = await api.analyze(`
        const s = location.hash.slice(1);
        if (s === 'evil') document.body.innerHTML = s;
      `, { z3: false });
      assert(rExactTaintKeep.taintFlows.length >= 1,
        'tainted exact-length strPattern narrowing must preserve taint at innerHTML sink (>= 1)');

      // 2. Global* constructor write/read persistence & Disjunct closure dispatch.
      const rGlobalClean = await api.analyze(`
        const c = {};
        const k = location.hash.slice(1);
        (c[k] || []).forEach(v => { document.body.innerHTML = v; });
      `, { z3: false });
      assertEqual(rGlobalClean.taintFlows.length, 0,
        'clean (c[k] || []).forEach must prove 0 flows when Object.forEach is undefined');

      const rGlobalAdv = await api.analyze(`
        Object.forEach = function(cb) { cb(location.hash); };
        const c = {};
        const k = location.search.slice(1);
        (c[k] || []).forEach(v => { document.body.innerHTML = v; });
      `, { z3: false });
      assert(rGlobalAdv.taintFlows.length >= 1,
        'adversarial Object.forEach assignment must be dispatched through Disjunct callee (>= 1)');

      const rProtoForEachAdv = await api.analyze(`
        Object.prototype.forEach = function(cb) { cb(location.hash); };
        const c = {};
        const k = location.search.slice(1);
        (c[k] || []).forEach(v => { document.body.innerHTML = v; });
      `, { z3: false });
      assert(rProtoForEachAdv.taintFlows.length >= 1,
        'adversarial Object.prototype.forEach assignment must be dispatched (>= 1)');

      // 3. Primitive & BoundMethod dynamic indexing / writes + Error exclusion from PRIMITIVE_OPAQUE_TYPES.
      const rPrimSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const n = Number(p.get('n') || '1');
        const k = p.get('k') || 'a';
        const v = p.get('v') || '';
        if (k !== '__proto__' && k !== 'constructor') {
          try { n[k] = v; } catch (e) {}
        }
        try { n.forEach(() => { document.body.innerHTML = v; }); } catch (e) {}
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rPrimSafe.taintFlows.length, 0,
        'primitive property write and non-iterable Number.forEach must produce 0 flows');

      const rPrimProtoAdv = await api.analyze(`
        Number.prototype.pwn = location.hash;
        const n = Number(location.search);
        document.body.innerHTML = n[location.search.slice(1)];
      `, { z3: false });
      assert(rPrimProtoAdv.taintFlows.length >= 1,
        'polluted Number.prototype read via dynamic index must report flow (>= 1)');

      const rErrProp = await api.analyze(`
        const e = new Error('boom');
        e.msg = location.hash;
        document.body.innerHTML = e.msg;
      `, { z3: false });
      assert(rErrProp.taintFlows.length >= 1,
        'Error instances are objects (not primitives) and must retain written property taint (>= 1)');

      // 4. Disjunct === ObjectRef folding, numeric relational bounds, & singleton Interval exact key.
      const rDisjObjSafe = await api.analyze(`
        const flag = Boolean(location.search);
        const x = flag ? 1 : 'a';
        if (x === Object.prototype) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rDisjObjSafe.taintFlows.length, 0,
        'Disjunct of primitives === Object.prototype must fold to false (0 flows)');

      const rDisjObjAdv = await api.analyze(`
        const flag = Boolean(location.search);
        const x = flag ? Object.prototype : 'a';
        if (x === Object.prototype) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rDisjObjAdv.taintFlows.length >= 1,
        'Disjunct containing Object.prototype === Object.prototype must stay reachable (>= 1)');

      const rSingletonIdx = await api.analyze(`
        const arr = [location.hash, 'safe'];
        for (let j = 0; j < arr.length; j++) {
          if (j === 1) document.body.innerHTML = arr[j];
        }
      `, { z3: false });
      assertEqual(rSingletonIdx.taintFlows.length, 0,
        'singleton Interval(1, 1) exact array index lookup must read only "safe" (0 flows)');

      // 5. ECMA-262 §7.2.14 loose equality (== / !=) soundness.
      const rLooseSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'a';
        const v = p.get('v') || '';
        if (k != '__proto__' && k != 'constructor' && k != 'prototype') {
          const o = {};
          const sub = o[k] || (o[k] = {});
          sub.polluted = v;
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rLooseSafe.taintFlows.length, 0,
        'loose != guard covering __proto__/constructor/prototype must prove 0 flows');

      const rLooseCoerceAdv = await api.analyze(`
        const x = location.search ? '1' : '2';
        if (x == 1) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rLooseCoerceAdv.taintFlows.length >= 1,
        'loose "1" == 1 coercion must NOT be unsoundly refuted (>= 1)');

      // 6. Array !includes(lit) / indexOf(lit) === -1 element exclusion + mustContain soundness.
      const rIncSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const parts = (p.get('path') || 'a.b').split('.');
        const v = p.get('v') || '';
        if (!parts.includes('__proto__') && !parts.includes('constructor') && !parts.includes('prototype')) {
          let cur = {};
          for (let i = 0; i < parts.length - 1; i++) cur = cur[parts[i]] || (cur[parts[i]] = {});
          cur[parts[parts.length - 1]] = v;
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rIncSafe.taintFlows.length, 0,
        '!parts.includes(magic) element exclusion must prove 0 pollution flows');

      const rIncFromIdxAdv = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const parts = (p.get('path') || 'a.b').split('.');
        const v = p.get('v') || '';
        if (!parts.includes('__proto__', 1) && !parts.includes('constructor', 1) && !parts.includes('prototype', 1)) {
          let cur = {};
          for (let i = 0; i < parts.length - 1; i++) cur = cur[parts[i]] || (cur[parts[i]] = {});
          cur[parts[parts.length - 1]] = v;
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rIncFromIdxAdv.taintFlows.length >= 1,
        '2-arg !parts.includes(magic, 1) skips index 0 and MUST still report pollution (>= 1)');

      const rMapDeleteAdv = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const m = new Map([['__proto__', 1], ['constructor', 1], ['prototype', 1]]);
        m.delete(p.get('del') || '');
        const k = p.get('k') || 'a';
        if (!m.has(k)) {
          const o = {};
          const sub = o[k] || (o[k] = {});
          sub.polluted = p.get('v') || '';
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rMapDeleteAdv.taintFlows.length >= 1,
        'Map after dynamic m.delete() is not must-contain and MUST still report pollution (>= 1)');

      // 7. Array.prototype.some / every predicate refinement + zero-vs-nonzero Array exit split.
      const rEverySafe = await api.analyze(`
        const parts = (new URLSearchParams(location.search).get('q') || '').split('-');
        if (parts.every(s => /^[a-z0-9]+$/.test(s))) {
          document.body.innerHTML = parts.join('-');
        }
      `, { z3: false });
      assertEqual(rEverySafe.taintFlows.length, 0,
        'parts.every(s => /^[a-z0-9]+$/.test(s)) -> parts.join("-") must prove 0 XSS flows');

      const rEveryNegAdv = await api.analyze(`
        const parts = (new URLSearchParams(location.search).get('q') || '').split('-');
        if (!parts.every(s => /^[a-z0-9]+$/.test(s))) {
          document.body.innerHTML = parts.join('-');
        }
      `, { z3: false });
      assert(rEveryNegAdv.taintFlows.length >= 1,
        'negated !parts.every(...) branch must still report XSS (>= 1)');

      const rEveryMutAdv = await api.analyze(`
        const parts = (new URLSearchParams(location.search).get('q') || '').split('-');
        if (parts.every((s, idx) => { if (idx === 0) parts.push(location.hash); return /^[a-z0-9]+$/.test(s); })) {
          document.body.innerHTML = parts.join('-');
        }
      `, { z3: false });
      assert(rEveryMutAdv.taintFlows.length >= 1,
        'parts.every callback that mutates parts must NOT unsoundly certify parts safe (>= 1)');

      const rSomeExitSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const blocked = ['__proto__', 'constructor', 'prototype'];
        function safeSplit(path) {
          const a = path.split('.');
          if (a.some(s => blocked.includes(s))) return [];
          return a;
        }
        const segs = safeSplit(p.get('path') || 'a.b');
        let cur = {};
        for (let i = 0; i < segs.length - 1; i++) cur = cur[segs[i]] || (cur[segs[i]] = {});
        if (segs.length > 0) cur[segs[segs.length - 1]] = p.get('v') || '';
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rSomeExitSafe.taintFlows.length, 0,
        'some() guard returning [] vs safe array must prove 0 pollution flows via exit split');

      // 8. Global builtin callbacks, jsonDecoded toStringTag, dynamic Object.create walk, & per-iteration for(let).
      const rBuiltinCb = await api.analyze(`
        const a = [undefined].filter(Boolean);
        if (a.length > 0) document.body.innerHTML = location.hash;
        const nums = [location.hash].map(Number);
        document.body.innerHTML = String(nums[0]);
      `, { z3: false });
      assertEqual(rBuiltinCb.taintFlows.length, 0,
        'filter(Boolean) on [undefined] and map(Number) must prove 0 flows');

      const rJsonTagSafe = await api.analyze(`
        const raw = new URLSearchParams(location.search).get('p') || '{}';
        const d = JSON.parse(raw);
        if (Object.prototype.toString.call(d) === '[object Date]') {
          document.body.innerHTML = raw;
        }
      `, { z3: false });
      assertEqual(rJsonTagSafe.taintFlows.length, 0,
        'JSON.parse value Object.prototype.toString cannot be [object Date] (0 flows)');

      const rJsonTagAdv = await api.analyze(`
        const raw = new URLSearchParams(location.search).get('p') || '{}';
        const d = JSON.parse(raw);
        d[Symbol.toStringTag] = 'Date';
        if (Object.prototype.toString.call(d) === '[object Date]') {
          document.body.innerHTML = raw;
        }
      `, { z3: false });
      assert(rJsonTagAdv.taintFlows.length >= 1,
        'mutating Symbol.toStringTag on JSON.parse object must invalidate tag narrowing (>= 1)');

      const rProtoWalkAdv = await api.analyze(`
        const OK = Object.create({ '<img src=x onerror=alert(1)>': true });
        const k = location.hash.slice(1);
        if (OK[k] === true) document.body.innerHTML = k;
      `, { z3: false });
      assert(rProtoWalkAdv.taintFlows.length >= 1,
        'dynamic index read on Object.create(proto) must walk prototype fields (>= 1)');

      const rPerIterLet = await api.analyze(`
        var fs = [];
        for (let i = 0; i < 2; i++) {
          fs.push(function() { return i === 1 ? location.hash : 's'; });
        }
        fs.forEach(function(fn) { document.body.innerHTML = fn(); });
      `, { z3: false });
      assert(rPerIterLet.taintFlows.length >= 1,
        'escaped closure capturing for(let) loop variable must retain per-iteration value (>= 1)');
    },
  },
  {
    name: 'design 65: nested boolean liveness, ArrayBuffer.isView, dead-dest overwrite, loop-body lexical captures, computed-key taint, char-scanner flush invariant, typeof varReg/OneOf, accessor-free proto dynIdx, & returned-param recursion (D79)',
    async fn() {
      // 1. Nested boolean merge liveness (`a && b && (c || d)`): tainted branch must survive.
      const rNestedBool = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const a = p.get('a') !== null;
        const b = p.get('b') !== null;
        const c = p.get('c') !== null;
        const d = p.get('d') !== null;
        const ok = a && b && (c || d);
        if (ok) document.body.innerHTML = p.get('x') || '';
      `, { z3: false });
      assert(rNestedBool.taintFlows.length >= 1,
        'nested boolean merge a && b && (c || d) must preserve live operands and report flow (>= 1)');

      // 2. ArrayBuffer.isView (ECMA-262 §25.1.3.1).
      const rIsView = await api.analyze(`
        const ab = new ArrayBuffer(4);
        const u8 = new Uint8Array(ab);
        if (ArrayBuffer.isView(ab)) document.body.innerHTML = location.hash;
        if (!ArrayBuffer.isView(u8)) document.body.innerHTML = location.hash;
        if (ArrayBuffer.isView({})) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rIsView.taintFlows.length, 0,
        'ArrayBuffer.isView must fold true for Uint8Array and false for ArrayBuffer/{} (0 flows)');

      // 3. Dead instr.dest strong overwrite + adversarial recursive-reentry soundness.
      const rStrongSplit = await api.analyze(`
        let s = '1.2.3';
        const parts = s.split('.');
        s = parts.join('-');
        document.body.innerHTML = s;
      `, { z3: false });
      assertEqual(rStrongSplit.taintFlows.length, 0,
        'static split().join() strong overwrite must remain untainted (0 flows)');

      const rRecAlias = await api.analyze(`
        function build(n) {
          let child = null;
          if (n > 0) child = build(n - 1);
          const arr = [n === 0 ? location.hash : 'safe'];
          return child ? child : arr;
        }
        const out = build(1);
        document.body.innerHTML = out[0];
      `, { z3: false });
      assert(rRecAlias.taintFlows.length >= 1,
        'recursive reentry allocating at same site must not drop inner tainted element via strong overwrite (>= 1)');

      // 4. Per-iteration loop-body lexical captures (ECMA-262 §14.2.15 / §14.7.4.3).
      const rLoopBodyConst = await api.analyze(`
        const xs = [location.hash, 'safe'];
        const fns = [];
        for (let i = 0; i < xs.length; i++) {
          const a = xs[i];
          fns.push(() => a);
        }
        document.body.innerHTML = fns[0]();
      `, { z3: false });
      assert(rLoopBodyConst.taintFlows.length >= 1,
        'loop-body const captured by closure must retain earlier iteration taint (>= 1)');

      const rLoopBodyMutLet = await api.analyze(`
        const xs = [location.hash, 'safe'];
        const fns = [];
        for (let i = 0; i < xs.length; i++) {
          let a = 'init';
          fns.push(() => a);
          a = xs[i];
          if (i === 0) break;
        }
        document.body.innerHTML = fns[0]();
      `, { z3: false });
      assert(rLoopBodyMutLet.taintFlows.length >= 1,
        'loop-body let mutated after capture with early break must retain taint (>= 1)');

      const rLoopBodySafe = await api.analyze(`
        const xs = ['a', 'b'];
        const fns = [];
        for (let i = 0; i < xs.length; i++) {
          const a = xs[i];
          fns.push(() => a);
        }
        document.body.innerHTML = fns[0]();
      `, { z3: false });
      assertEqual(rLoopBodySafe.taintFlows.length, 0,
        'untainted loop-body const closure capture must stay safe (0 flows)');

      // 5. Computed property key taint on for..in, Object.keys, spread, and rest.
      const rCompKeys = await api.analyze(`
        const k = location.hash.slice(1);
        const o1 = { [k]: 1 };
        for (const p in o1) document.body.innerHTML = p;
      `, { z3: false });
      assert(rCompKeys.taintFlows.length >= 1,
        'for..in over object with computed tainted key must report flow (>= 1)');

      const rSpreadKeys = await api.analyze(`
        const k = location.hash.slice(1);
        const o2 = { ...{ [k]: 1 } };
        const ks = Object.keys(o2);
        document.body.innerHTML = ks[0];
      `, { z3: false });
      assert(rSpreadKeys.taintFlows.length >= 1,
        'Object.keys over spread of computed tainted key must report flow (>= 1)');

      const rSafeKeys = await api.analyze(`
        const o3 = { ...{ safeKey: 1 } };
        for (const p in o3) document.body.innerHTML = p;
      `, { z3: false });
      assertEqual(rSafeKeys.taintFlows.length, 0,
        'for..in over spread of static literal keys must report 0 flows');

      // 6. Character-scanner flush-on-match loop invariant + adversarial negative controls.
      const rScannerOk = await api.analyze(`
        const re = /["'&<>]/;
        function escHtml(input) {
          const a = '' + input;
          const m = re.exec(a);
          if (!m) return a;
          let r, s = '', e = 0, t = 0;
          for (e = m.index; e < a.length; e++) {
            switch (a.charCodeAt(e)) {
              case 34: r = '&quot;'; break;
              case 38: r = '&amp;'; break;
              case 39: r = '&#39;'; break;
              case 60: r = '&lt;'; break;
              case 62: r = '&gt;'; break;
              default: continue;
            }
            if (t !== e) s += a.substring(t, e);
            t = e + 1;
            s += r;
          }
          return t !== e ? s + a.substring(t, e) : s;
        }
        const raw = new URLSearchParams(location.search).get('q') || '';
        const out = escHtml(raw);
        document.body.innerHTML = '<p title="' + out + '">' + out + '</p>';
      `, { z3: false });
      assertEqual(rScannerOk.taintFlows.length, 0,
        'complete flush-on-match HTML character scanner must prove 0 flows in HTML text and quoted attr');

      const rScannerHref = await api.analyze(`
        const re = /["'&<>]/;
        function escHtml(input) {
          const a = '' + input;
          const m = re.exec(a);
          if (!m) return a;
          let r, s = '', e = 0, t = 0;
          for (e = m.index; e < a.length; e++) {
            switch (a.charCodeAt(e)) {
              case 34: r = '&quot;'; break;
              case 38: r = '&amp;'; break;
              case 39: r = '&#39;'; break;
              case 60: r = '&lt;'; break;
              case 62: r = '&gt;'; break;
              default: continue;
            }
            if (t !== e) s += a.substring(t, e);
            t = e + 1;
            s += r;
          }
          return t !== e ? s + a.substring(t, e) : s;
        }
        const raw = new URLSearchParams(location.search).get('q') || '';
        const link = document.createElement('a');
        link.href = escHtml(raw);
      `, { z3: false });
      assert(rScannerHref.taintFlows.length >= 1,
        'HTML entity scanner must NOT neutralize javascript: URL scheme on a.href (>= 1)');

      // Adversarial scanner bugs that MUST remain flagged:
      const scannerBugs = [
        ['missing case 60', `
          const re = /["'&<>]/;
          function f(input) {
            const a = '' + input, m = re.exec(a); if (!m) return a;
            let r, s = '', e = 0, t = 0;
            for (e = m.index; e < a.length; e++) {
              switch (a.charCodeAt(e)) {
                case 34: r = '&quot;'; break; case 38: r = '&amp;'; break;
                case 39: r = '&#39;'; break; case 62: r = '&gt;'; break;
                default: continue;
              }
              if (t !== e) s += a.substring(t, e); t = e + 1; s += r;
            }
            return t !== e ? s + a.substring(t, e) : s;
          }
          document.body.innerHTML = '<p>' + f(location.hash) + '</p>';
        `],
        ['cursor bug t = e', `
          const re = /["'&<>]/;
          function f(input) {
            const a = '' + input, m = re.exec(a); if (!m) return a;
            let r, s = '', e = 0, t = 0;
            for (e = m.index; e < a.length; e++) {
              switch (a.charCodeAt(e)) {
                case 34: r = '&quot;'; break; case 38: r = '&amp;'; break;
                case 39: r = '&#39;'; break; case 60: r = '&lt;'; break; case 62: r = '&gt;'; break;
                default: continue;
              }
              if (t !== e) s += a.substring(t, e); t = e; s += r;
            }
            return t !== e ? s + a.substring(t, e) : s;
          }
          document.body.innerHTML = '<p>' + f(location.hash) + '</p>';
        `],
        ['step bug e += 2', `
          const re = /["'&<>]/;
          function f(input) {
            const a = '' + input, m = re.exec(a); if (!m) return a;
            let r, s = '', e = 0, t = 0;
            for (e = m.index; e < a.length; e += 2) {
              switch (a.charCodeAt(e)) {
                case 34: r = '&quot;'; break; case 38: r = '&amp;'; break;
                case 39: r = '&#39;'; break; case 60: r = '&lt;'; break; case 62: r = '&gt;'; break;
                default: continue;
              }
              if (t !== e) s += a.substring(t, e); t = e + 1; s += r;
            }
            return t !== e ? s + a.substring(t, e) : s;
          }
          document.body.innerHTML = '<p>' + f(location.hash) + '</p>';
        `],
        ['unsafe replacement <bad>', `
          const re = /["'&<>]/;
          function f(input) {
            const a = '' + input, m = re.exec(a); if (!m) return a;
            let r, s = '', e = 0, t = 0;
            for (e = m.index; e < a.length; e++) {
              switch (a.charCodeAt(e)) {
                case 34: r = '&quot;'; break; case 38: r = '&amp;'; break;
                case 39: r = '&#39;'; break; case 60: r = '<bad>'; break; case 62: r = '&gt;'; break;
                default: continue;
              }
              if (t !== e) s += a.substring(t, e); t = e + 1; s += r;
            }
            return t !== e ? s + a.substring(t, e) : s;
          }
          document.body.innerHTML = '<p>' + f(location.hash) + '</p>';
        `],
        ['unsafe onclick context', `
          const re = /["'&<>]/;
          function f(input) {
            const a = '' + input, m = re.exec(a); if (!m) return a;
            let r, s = '', e = 0, t = 0;
            for (e = m.index; e < a.length; e++) {
              switch (a.charCodeAt(e)) {
                case 34: r = '&quot;'; break; case 38: r = '&amp;'; break;
                case 39: r = '&#39;'; break; case 60: r = '&lt;'; break; case 62: r = '&gt;'; break;
                default: continue;
              }
              if (t !== e) s += a.substring(t, e); t = e + 1; s += r;
            }
            return t !== e ? s + a.substring(t, e) : s;
          }
          document.body.innerHTML = '<div onclick="' + f(location.hash) + '">x</div>';
        `],
      ];
      for (const [label, src] of scannerBugs) {
        const rr = await api.analyze(src, { z3: false });
        assert(rr.taintFlows.length >= 1,
          'adversarial character-scanner bug (' + label + ') must report flow (>= 1)');
      }

      // 7. typeof varReg + OneOf, splitOutputs quotienting, accessor-free proto dynIdx,
      //    Array.isArray Opaque narrowing, & returned-param recursive truncation.
      const rDeapSafe = await api.analyze(`
        function typeOf(e) {
          var a = typeof e;
          if (a !== 'object') return a;
          if (e === null) return 'null';
          switch (e.constructor) {
            case Array: return 'array';
            case Date: return 'date';
          }
          return 'object';
        }
        function safeGet(o, k) { return k === '__proto__' ? void 0 : o[k]; }
        function extend(e, u) {
          Object.keys(u).forEach(function(r) {
            typeOf(safeGet(u, r)) === 'object' && typeOf(e[r]) === 'object'
              ? extend(e[r], u[r])
              : (e[r] = u[r]);
          });
          return e;
        }
        const target = { a: 1 };
        extend(target, JSON.parse(location.hash.slice(1)));
        document.body.innerHTML = ({}).polluted || 'ok';
      `, { z3: false });
      assertEqual(rDeapSafe.taintFlows.length, 0,
        'patched deap-style extend with typeOf + safeGet must prove 0 prototype-pollution flows');

      const rDeapVuln = await api.analyze(`
        function typeOf(e) {
          var a = typeof e;
          if (a !== 'object') return a;
          if (e === null) return 'null';
          return 'object';
        }
        function extend(e, u) {
          Object.keys(u).forEach(function(r) {
            typeOf(u[r]) === 'object' && typeOf(e[r]) === 'object'
              ? extend(e[r], u[r])
              : (e[r] = u[r]);
          });
          return e;
        }
        const target = { a: 1 };
        extend(target, JSON.parse(location.hash.slice(1)));
        document.body.innerHTML = ({}).polluted || 'ok';
      `, { z3: false });
      assert(rDeapVuln.taintFlows.length >= 1,
        'unguarded deap-style extend must flag prototype pollution (>= 1)');

      const rAdvProtoGetter = await api.analyze(`
        let calls = 0;
        const proto = { get x() { return calls++ ? location.hash : 'safe'; } };
        const o = Object.create(proto);
        const k = location.search ? 'x' : 'y';
        if (typeof o[k] === 'string' && o[k] === 'safe') {
          document.body.innerHTML = o[k];
        }
      `, { z3: false });
      assert(rAdvProtoGetter.taintFlows.length >= 1,
        'stateful getter on custom prototype must NOT use stale dynIdx (>= 1)');

      const rAdvProtoMut = await api.analyze(`
        const proto = { x: 'safe' };
        const o = Object.create(proto);
        const k = location.search ? 'x' : 'y';
        if (o[k] === 'safe') {
          proto.x = location.hash;
          document.body.innerHTML = o[k];
        }
      `, { z3: false });
      assert(rAdvProtoMut.taintFlows.length >= 1,
        'mutating custom prototype between dynamic index reads must invalidate dynIdx (>= 1)');

      const rRecRetParamTaint = await api.analyze(`
        function deepCopy(dst, src, depth) {
          if (depth > 0) return deepCopy({}, src, depth - 1);
          dst.v = src;
          return dst;
        }
        const out = deepCopy({}, location.hash, 5);
        document.body.innerHTML = out.v;
      `, { z3: false });
      assert(rRecRetParamTaint.taintFlows.length >= 1,
        'truncated recursive mutator returning fresh empty {} must still propagate reachable taint (>= 1)');
    },
  },
  {
    name: 'design 66: Window.Function & dbRoot fallback, Opaque own-property shadowing, mixed defineProperty keys, GlobalObjectCtor dynIdx, sibling PHI sync, & rest-param _returnSpec',
    async fn() {
      const api = require('../src/index.js');

      // 1. ECMA-262 §9.3.1 / HTML Window: window.Function / globalThis.Function
      //    resolve GlobalFunctionCtor (with .prototype) without breaking code-sink tracking.
      const winFnCases = [
        ['window-Function-prototype-toString', `
          const s = window.Function.prototype.toString.call(Object);
          if (typeof s === 'string') document.body.innerHTML = location.hash;
        `],
        ['globalThis-Function-prototype-toString', `
          const s = globalThis.Function.prototype.toString.call(Object);
          if (typeof s === 'string') document.body.innerHTML = location.hash;
        `],
        ['window-Function-call-sink', `window.Function(location.hash);`],
        ['new-window-Function-sink', `new window.Function(location.hash);`],
        ['aliased-window-Function-sink', `const F = window.Function; F(location.hash);`],
      ];
      for (const [label, src] of winFnCases) {
        const r = await api.analyze(src, { z3: false });
        assertEqual(r.partial, false, label + ' must not be partial');
        assert(r.taintFlows.length >= 1, label + ' must report flow (>= 1)');
      }

      // 2. ECMA-262 §10.1.8.1: Opaque own properties must shadow Object.prototype
      //    user/computed writes rather than silently dropping own taint.
      const ownShadowCases = [
        ['arr-flatten-unflatten-post-loop-read', `
          const e = /\\.?([^.\\[\\]]+)|\\[(\\d+)\\]/g;
          const t = {};
          const n = JSON.parse(location.hash.slice(1));
          const u = Object.keys(n)[0];
          let r = t, l = '', f = {};
          for (; f = e.exec(u); ) {
            r = r[l] || (r[l] = f[2] ? [] : {});
            l = f[2] || f[1];
          }
          r[l] = n[u];
          document.body.innerHTML = ({}).polluted || 'ok';
        `],
        ['json-own-shadows-Object-prototype', `
          Object.prototype.x = 'safe';
          const n = JSON.parse(location.hash.slice(1));
          document.body.innerHTML = n.x;
        `],
        ['string-index-shadows-Object-prototype', `
          Object.prototype[0] = 'safe';
          document.body.innerHTML = location.hash[0];
        `],
        ['Object-prototype-pollution-still-reaches-clean-obj', `
          Object.prototype.polluted = location.hash;
          document.body.innerHTML = JSON.parse('{}').polluted || 'ok';
        `],
      ];
      for (const [label, src] of ownShadowCases) {
        const r = await api.analyze(src, { z3: false });
        assertEqual(r.partial, false, label + ' must not be partial');
        assert(r.taintFlows.length >= 1, label + ' must preserve own/inherited taint (>= 1)');
      }

      // 3. Mixed concrete+opaque key disjuncts in Object.defineProperty & Reflect.defineProperty.
      for (const [label, src] of [
        ['Object-defineProperty-mixed-key', `
          const o = {};
          const k = Math.random() > 0.5 ? 'a' : location.hash.slice(1);
          Object.defineProperty(o, k, { value: location.hash });
          document.body.innerHTML = o.b || 'ok';
        `],
        ['Reflect-defineProperty-mixed-key', `
          const o = {};
          const k = Math.random() > 0.5 ? 'a' : location.hash.slice(1);
          Reflect.defineProperty(o, k, { value: location.hash });
          document.body.innerHTML = o.b || 'ok';
        `],
      ]) {
        const r = await api.analyze(src, { z3: false });
        assertEqual(r.partial, false, label + ' must not be partial');
        assert(r.taintFlows.length >= 1, label + ' must not drop dynamic key variant (>= 1)');
      }

      // 4. Object.defineProperty dynIdx (defineOwnOnly) + GlobalObjectCtor coverage
      //    vs adversarial sloppy assignment & Object getter controls.
      //
      //    Non-recursive variant: the guarded child walk only performs
      //    typeof-narrowed primitive writes, so the analysis must prove 0.
      const rDefPropGuardedFlat = await api.analyze(`
        function leaf(e, r) {
          const u = Object.getOwnPropertyNames(r);
          for (let y = 0; y < u.length; y++) {
            const s = u[y];
            if (typeof r[s] !== 'object' || r[s] === null) e[s] = r[s];
          }
        }
        function merge(e, r) {
          const u = Object.getOwnPropertyNames(r);
          for (let y = 0; y < u.length; y++) {
            const s = u[y];
            if (typeof r[s] !== 'object' || r[s] === null) {
              e[s] = r[s];
            } else {
              if (e[s] === Object.prototype) {
                delete e[s];
                Object.defineProperty(e, s, { enumerable: true, writable: true, value: {} });
              }
              leaf(e[s], r[s]);
            }
          }
        }
        merge({}, JSON.parse(location.hash.slice(1)));
        document.body.innerHTML = ({}).polluted || 'ok';
      `, { z3: false });
      assertEqual(rDefPropGuardedFlat.partial, false, 'flat guarded merge must not be partial');
      assertEqual(rDefPropGuardedFlat.taintFlows.length, 0,
        'Object.defineProperty Object.prototype guard (non-recursive) must prove 0 prototype-pollution flows');

      //    Recursive variant (D89): at depth >= 3 the receiver is a member of a
      //    standard built-in function (e.g. `Object.assign`), modelled as an
      //    untyped `jsonOrProto` Opaque; `Object.defineProperty` on it must
      //    conservatively break the pure JSON closure (ECMA-262 §10.1.6.3), so
      //    the typeof guard can no longer prove the `__proto__` value
      //    primitive. Earlier waves reported 0 only because builtin prototype
      //    chains were not materialized (unsound); the analysis must stay
      //    complete and report at most this one conservative flow.
      const rDefPropGuarded = await api.analyze(`
        function merge(e, r) {
          const u = Object.getOwnPropertyNames(r);
          for (let y = 0; y < u.length; y++) {
            const s = u[y];
            if (typeof r[s] !== 'object' || r[s] === null) {
              e[s] = r[s];
            } else {
              if (e[s] === Object.prototype) {
                delete e[s];
                Object.defineProperty(e, s, { enumerable: true, writable: true, value: {} });
              }
              e[s] = merge(e[s], r[s]);
            }
          }
          return e;
        }
        merge({}, JSON.parse(location.hash.slice(1)));
        document.body.innerHTML = ({}).polluted || 'ok';
      `, { z3: false });
      assertEqual(rDefPropGuarded.partial, false, 'recursive guarded merge must not be partial');
      assert(rDefPropGuarded.taintFlows.length <= 1,
        'recursive Object.defineProperty guard must report at most the single conservative flow');

      const rAdvSloppyGuard = await api.analyze(`
        function badGuard(e, r) {
          const u = Object.getOwnPropertyNames(r);
          for (let y = 0; y < u.length; y++) {
            const s = u[y];
            if (typeof r[s] !== 'object' || r[s] === null) e[s] = r[s];
            else {
              if (e[s] === Object.prototype) e[s] = {};
              badGuard(e[s], r[s]);
            }
          }
        }
        badGuard({}, JSON.parse(location.hash.slice(1)));
        document.body.innerHTML = ({}).polluted || 'ok';
      `, { z3: false });
      assert(rAdvSloppyGuard.taintFlows.length >= 1,
        'sloppy assignment Object[s] = {} silently fails on non-writable Object.prototype and must flag (>= 1)');

      const rAdvObjGetter = await api.analyze(`
        let flips = 0;
        Object.defineProperty(Object, 'evil', {
          get() { return flips++ === 0 ? {} : Object.prototype; }
        });
        const s = location.hash.slice(1);
        if (Object[s] !== Object.prototype) {
          Object[s].polluted = location.hash;
        }
        document.body.innerHTML = ({}).polluted || 'ok';
      `, { z3: false });
      assert(rAdvObjGetter.taintFlows.length >= 1,
        'stateful getter defined on Object must disable GlobalObjectCtor dynIdx (>= 1)');

      // 5. Sibling PHI synchronization along proven short-circuit &&/|| edges
      //    + Array.isArray(Opaque('Array')) folding.
      const rSiblingPhiDead = await api.analyze(`
        const r = JSON.parse(location.hash.slice(1));
        const e = {};
        const s = Object.getOwnPropertyNames(r)[0];
        let b;
        if (typeof r[s] !== 'object' || r[s] === null || (b = Array.isArray(r[s])) !== Array.isArray(e[s])) {
        } else if (b) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rSiblingPhiDead.taintFlows.length, 0,
        'sibling PHI b assigned inside || RHS must refine to false on else branch (0 flows)');

      const rAdvSiblingPhiLive = await api.analyze(`
        const r = JSON.parse(location.hash.slice(1));
        let b = true;
        if (r === null || (b = Array.isArray(r)) !== true) {
          if (b) document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rAdvSiblingPhiLive.taintFlows.length >= 1,
        'sibling PHI b on || true-join branch can still be true via LHS short-circuit (>= 1)');

      const rIsArrayOpaque = await api.analyze(`
        const x = JSON.parse(location.hash.slice(1));
        if (Array.isArray(x)) {
          if (!Array.isArray(x)) document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rIsArrayOpaque.taintFlows.length, 0,
        'Array.isArray on narrowed Opaque(Array) must fold to true (0 flows)');

      // 6. Generalized iterative recursive-truncation _returnSpec (restParam[0] + const !1)
      //    & dense jsonDecoded array forEach index ownKeyOf.
      const rRestMergeVuln = await api.analyze(`
        function merge(...t) {
          if (t.length < 1 || typeof t[0] !== 'object') return !1;
          if (t.length < 2) return t[0];
          const e = t[0], o = Array.prototype.slice.call(t, 1);
          o.forEach(a => {
            if (typeof a === 'object' && a !== null) {
              if (Array.isArray(a)) {
                a.forEach((c, p) => {
                  const u = a[p], h = e[p];
                  if (typeof u !== 'object' || u === null) e[p] = u;
                  else if (u instanceof Date || u instanceof RegExp) e[p] = u;
                  else e[p] = typeof h === 'object' && h !== null ? merge(h, u) : merge(Array.isArray(u) ? [] : {}, u);
                });
              } else {
                Object.keys(a).forEach(k => {
                  const u = a[k], h = e[k];
                  if (typeof u !== 'object' || u === null) e[k] = u;
                  else if (u instanceof Date || u instanceof RegExp) e[k] = u;
                  else e[k] = typeof h === 'object' && h !== null ? merge(h, u) : merge(Array.isArray(u) ? [] : {}, u);
                });
              }
            }
          });
          return e;
        }
        merge({}, JSON.parse(location.hash.slice(1)));
        document.body.innerHTML = ({}).polluted || 'ok';
      `, { z3: false });
      assertEqual(rRestMergeVuln.partial, false, 'variadic rest-param merge must complete without partial');
      assert(rRestMergeVuln.taintFlows.length >= 1,
        'unguarded variadic rest-param merge must flag prototype pollution (>= 1)');

      const rRestMergeSafe = await api.analyze(`
        function merge(...t) {
          if (t.length < 1 || typeof t[0] !== 'object') return !1;
          if (t.length < 2) return t[0];
          const e = t[0], o = Array.prototype.slice.call(t, 1);
          o.forEach(a => {
            if (typeof a === 'object' && a !== null && !Array.isArray(a)) {
              Object.keys(a).forEach(k => {
                if (k === '__proto__' || k === 'constructor' || k === 'prototype') return;
                const u = a[k], h = e[k];
                if (typeof u !== 'object' || u === null) e[k] = u;
                else e[k] = typeof h === 'object' && h !== null ? merge(h, u) : merge({}, u);
              });
            }
          });
          return e;
        }
        merge({}, JSON.parse(location.hash.slice(1)));
        document.body.innerHTML = ({}).polluted || 'ok';
      `, { z3: false });
      assertEqual(rRestMergeSafe.taintFlows.length, 0,
        'guarded variadic rest-param merge must prove 0 prototype-pollution flows');
    },
  },
  {
    name: 'design 67: O(N) OneOf/mkFolded, large-array sort meta.any soundness, dual must-throw exception lattice & Disjunct callee isolation, well-founded string-shrink stepping, generator/async intrinsic prototypes, & primitive-string toString/valueOf peeling (D81)',
    async fn() {
      const api = require('../src/index.js');
      const D = require('../src/domain.js');

      // 1. Exact Object.is(-0, +0) preservation in O(N) mkFolded & OneOf WeakMap leq/join/widen
      const rNegZero = await api.analyze(`
        const k = location.hash ? 0 : -0;
        if (Object.is(k, -0)) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rNegZero.partial, false, 'mkFolded -0/+0 test must complete without partial');
      assert(rNegZero.taintFlows.length >= 1, 'mkFolded must preserve -0 distinct from +0 under Object.is');
      const oSmall = D.oneOf(['a', 'b'], 'string');
      const oBig = D.oneOf(['a', 'b', 'c', 'd'], 'string');
      assert(D.leq(oSmall, oBig), 'OneOf WeakMap leq must prove subset <= superset');
      assert(!D.leq(oBig, oSmall), 'OneOf WeakMap leq must reject superset <= subset');
      assert(D.widen(oBig, oSmall) === oBig, 'OneOf WeakMap widen must return existing superset by reference');
      assertEqual(D.join(oBig, oSmall).values.join(','), 'a,b,c,d', 'OneOf join must preserve superset values');

      // 2. Large-array Array.prototype.sort (>256 elements) meta.any deduplication & exactLen soundness
      const rLargeSort = await api.analyze(`
        const arr = [];
        for (let i = 0; i < 300; i++) arr.push('item' + i);
        arr.push(location.hash);
        arr.sort();
        document.body.innerHTML = arr.join(',');
      `, { z3: false });
      assertEqual(rLargeSort.partial, false, 'large-array sort must complete without partial');
      assert(rLargeSort.taintFlows.length >= 1,
        'large-array sort summarized into meta.any must preserve element taint through join()');
      const rLargeSortForOf = await api.analyze(`
        const arr = [];
        for (let i = 0; i < 270; i++) arr.push('safe');
        arr.push(location.hash);
        arr.sort();
        let out = '';
        for (const item of arr) out += item;
        document.body.innerHTML = out;
      `, { z3: false });
      assert(rLargeSortForOf.taintFlows.length >= 1,
        'large-array sort summarized into meta.any must preserve element taint through for-of');

      // 3. Dual must-throw exception lattice (joinThrows) & Disjunct callee _instrThrew isolation
      const rMixedDisjThrow = await api.analyze(`
        const fns = [
          () => { throw new TypeError('nope'); },
          (x) => x,
        ];
        const idx = location.search ? 0 : 1;
        const fn = fns[idx];
        const v = fn(location.hash);
        document.body.innerHTML = v;
      `, { z3: false });
      assertEqual(rMixedDisjThrow.partial, false, 'mixed throwing/returning Disjunct callee must complete');
      assert(rMixedDisjThrow.taintFlows.length >= 1,
        'Disjunct callee with one throwing variant and one returning variant must NOT kill the surviving normal path');

      const rAllDisjThrow = await api.analyze(`
        const fns = [
          () => { throw new TypeError('a'); },
          () => { throw new RangeError('b'); },
        ];
        const idx = location.search ? 0 : 1;
        fns[idx]();
        document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rAllDisjThrow.taintFlows.length, 0,
        'Disjunct callee where EVERY variant definitely throws must mark post-call sink unreachable (0 flows)');

      // 4. Well-founded concrete string-shrink loop stepping (template parser + oscillating termination)
      const rShrinkSafeVsUnsafe = await api.analyze(`
        function esc(s) {
          return String(s).replace(/[&<>"']/g, c => ({ '&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;' }[c]));
        }
        function render(tpl, view) {
          let tail = tpl;
          let out = '';
          while (tail.length > 0) {
            const idx = tail.indexOf('{{');
            if (idx === -1) { out += tail; break; }
            out += tail.slice(0, idx);
            tail = tail.slice(idx + 2);
            if (tail.startsWith('{')) {
              const end = tail.indexOf('}}}');
              const key = tail.slice(1, end);
              out += view[key];
              tail = tail.slice(end + 3);
            } else {
              const end = tail.indexOf('}}');
              const key = tail.slice(0, end);
              out += esc(view[key]);
              tail = tail.slice(end + 2);
            }
          }
          return out;
        }
        const p = new URLSearchParams(location.search);
        const safeOut = render('<p>{{name}}</p>', { name: p.get('name') || '' });
        const rawOut = render('<p>{{{bio}}}</p>', { bio: p.get('bio') || '' });
        document.getElementById('a').innerHTML = safeOut;
        document.getElementById('b').innerHTML = rawOut;
      `, { z3: false });
      assertEqual(rShrinkSafeVsUnsafe.partial, false, 'well-founded string-shrink tokenizer must complete');
      assertEqual(rShrinkSafeVsUnsafe.taintFlows.length, 1,
        'string-shrink tokenizer must prove {{name}} safe (0 flows) and flag {{{bio}}} (1 flow)');

      // Adversarial termination control: oscillating string-shrink loop must widen & terminate cleanly
      const rOscillatingShrink = await api.analyze(`
        let s = 'abcdef';
        let out = '';
        while (s.length > 0) {
          if (location.search) {
            s = s.slice(1);
            out += location.hash;
          } else {
            s = 'a' + s.slice(1);
          }
        }
        document.body.innerHTML = out;
      `, { z3: false });
      assertEqual(rOscillatingShrink.partial, false,
        'oscillating string-shrink loop must converge via widening without non-termination');
      assert(rOscillatingShrink.taintFlows.length >= 1,
        'oscillating string-shrink loop must soundly preserve taint');

      // 5. ECMA-262 §27.5-27.7 GeneratorFunction / AsyncGeneratorFunction / AsyncFunction intrinsic prototypes
      const rGenAsyncProtos = await api.analyze(`
        const agIterProto = Object.getPrototypeOf(Object.getPrototypeOf(async function* () {}).prototype);
        const gIterProto = Object.getPrototypeOf(Object.getPrototypeOf(function* () {}).prototype);
        const afProto = Object.getPrototypeOf(async function () {});
        const afHasNoProto = (async function () {}).prototype === undefined;
        if (agIterProto && Object.getPrototypeOf(agIterProto) === Object.prototype &&
            gIterProto && Object.getPrototypeOf(gIterProto) === Object.prototype &&
            Object.getPrototypeOf(afProto) === Function.prototype &&
            afHasNoProto &&
            Function.prototype.isPrototypeOf(async function* () {})) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rGenAsyncProtos.partial, false, 'generator/async prototype chain check must complete');
      assert(rGenAsyncProtos.taintFlows.length >= 1,
        'ECMA-262 §27.5-27.7 Generator/AsyncGenerator/AsyncFunction prototype chains must resolve without TypeError');

      // 6. ECMA-262 §22.1.3.28 / §22.1.3.34 / §22.1.1.1 primitive-string toString/valueOf/String peeling
      const rPeelHelperSafe = await api.analyze(`
        function isUnsafeKey(r) {
          return ['__proto__', 'constructor', 'prototype'].includes(r.toString());
        }
        const k = new URLSearchParams(location.search).get('k') || 'x';
        const o = {};
        if (!isUnsafeKey(k)) {
          o[k] = { polluted: location.hash };
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rPeelHelperSafe.taintFlows.length, 0,
        'helper guard calling includes(r.toString()) on primitive string must prove 0 prototype-pollution flows');

      const rPeelValueOfSafe = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'x';
        const o = {};
        if (k.valueOf() !== '__proto__' && String(k) !== 'constructor' && k.toString() !== 'prototype') {
          o[k] = { polluted: location.hash };
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rPeelValueOfSafe.taintFlows.length, 0,
        'valueOf()/String()/toString() inequality guards on primitive strings must prove 0 flows');

      // Adversarial negative-soundness controls: stateful object toString, tampered String.prototype.toString, shadowed String
      const rAdvStatefulObj = await api.analyze(`
        const raw = new URLSearchParams(location.search).get('k') || 'x';
        let n = 0;
        const tricky = { toString() { return n++ === 0 ? 'safe' : raw; } };
        const o = {};
        if (!['__proto__', 'constructor', 'prototype'].includes(tricky.toString())) {
          o[tricky][raw] = location.hash;
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rAdvStatefulObj.taintFlows.length >= 1,
        'adversarial stateful object toString() must NEVER be peeled (>= 1 flow)');

      const rAdvTamperedProto = await api.analyze(`
        String.prototype.toString = function () { return 'safe'; };
        const k = new URLSearchParams(location.search).get('k') || 'x';
        const o = {};
        if (!['__proto__', 'constructor', 'prototype'].includes(k.toString())) {
          o[k].polluted = location.hash;
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rAdvTamperedProto.taintFlows.length >= 1,
        'tampered String.prototype.toString must NEVER be peeled (>= 1 flow)');

      const rAdvShadowString = await api.analyze(`
        const String = () => 'safe';
        const k = new URLSearchParams(location.search).get('k') || 'x';
        const o = {};
        if (!['__proto__', 'constructor', 'prototype'].includes(String(k))) {
          o[k].polluted = location.hash;
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rAdvShadowString.taintFlows.length >= 1,
        'shadowed local String() function must NEVER be peeled (>= 1 flow)');
    },
  },

  {
    name: 'design 68: closure scalar recursion widening, this-prop dynIdx & typeof split, O(N log N) joinMany/cellHash/concatFacts, & primitive hasOwnProperty',
    async fn() {
      const D = require('../src/domain.js');
      const SMT = require('../src/smt.js');

      // 1. Closure-cell scalar recursion progress & back-edge widening
      const rSyncFlag = await api.analyze(`
        let done = false;
        let out = '';
        function step() {
          if (done) {
            document.body.innerHTML = out;
            return;
          }
          done = true;
          out = location.hash;
          step();
        }
        step();
      `, { z3: false });
      assertEqual(rSyncFlag.partial, false, 'sync closure-flag recursion must complete');
      assert(rSyncFlag.taintFlows.length >= 1, 'sync closure-flag recursion must reach done===true sink');

      const rAsyncWorker = await api.analyze(`
        function runAll(items, mapper) {
          return new Promise((resolve) => {
            const out = [];
            let i = 0;
            function next() {
              if (i >= items.length) { resolve(out); return; }
              const idx = i++;
              Promise.resolve(mapper(items[idx])).then((v) => {
                out[idx] = v;
                next();
              });
            }
            next();
          });
        }
        (async () => {
          const safe = await runAll(['a', 'b'], async (x) => x.toUpperCase());
          document.getElementById('safe').innerHTML = safe[0];
          const bad = await runAll([location.hash], async (x) => x);
          document.getElementById('unsafe').innerHTML = bad[0];
        })();
      `, { z3: false });
      assertEqual(rAsyncWorker.partial, false, 'async recursive Promise worker must complete');
      assertEqual(rAsyncWorker.taintFlows.length, 1,
        'async recursive Promise worker must flag only #unsafe (0 FP on #safe)');

      const rAdvInfOsc = await api.analyze(`
        let x = 0;
        function osc() {
          if (x === 1) document.body.innerHTML = location.hash;
          x = 1 - x;
          osc();
        }
        osc();
      `, { z3: false });
      assertEqual(rAdvInfOsc.partial, false, 'oscillating closure-cell recursion must terminate via widening');
      assert(rAdvInfOsc.taintFlows.length >= 1, 'oscillating closure-cell recursion must preserve sink flow');

      const rAdvInfInc = await api.analyze(`
        let n = 0;
        function bump() {
          if (n > 100) document.body.innerHTML = location.hash;
          n = n + 1;
          bump();
        }
        bump();
      `, { z3: false });
      assertEqual(rAdvInfInc.partial, false, 'unbounded incrementing closure-cell recursion must terminate via widening');
      assert(rAdvInfInc.taintFlows.length >= 1, 'incrementing closure-cell recursion must preserve sink flow');

      // 2. Plain-object & this-property dynIdx, interprocedural rebindDynIdx, & typeof return splitting
      const rThisPropTypeof = await api.analyze(`
        function Node(obj) { this.obj = obj; }
        Node.prototype.getType = function (k) { return typeof this.obj[k]; };
        Node.prototype.step = function (k) {
          if (this.getType(k) !== 'object') {
            this.obj[k] = {};
          }
          this.obj = this.obj[k];
        };
        const keys = (new URLSearchParams(location.search).get('p') || 'a.b').split('.');
        const n = new Node({});
        for (let i = 0; i < keys.length - 1; i++) {
          if (keys[i] === '__proto__') break;
          n.step(keys[i]);
        }
        n.obj[keys[keys.length - 1]] = location.hash;
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rThisPropTypeof.partial, false, 'this-property dynIdx + typeof return split must complete');
      assertEqual(rThisPropTypeof.taintFlows.length, 0,
        'helper getType(k) !== "object" guard over this.obj[k] must prove 0 prototype-pollution flows');

      // Adversarial negative-soundness control: mutating this.obj between guard and read must invalidate dynIdx
      const rAdvClobberThis = await api.analyze(`
        function Node(obj) { this.obj = obj; }
        Node.prototype.getType = function (k) { return typeof this.obj[k]; };
        Node.prototype.clobber = function () { this.obj = {}; };
        const k = new URLSearchParams(location.search).get('k') || 'x';
        const n = new Node({});
        if (n.getType(k) !== 'object') {
          n.obj[k] = {};
        }
        n.clobber();
        const next = n.obj[k];
        next.polluted = location.hash;
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rAdvClobberThis.taintFlows.length >= 1,
        'mutating this.obj after getType(k) guard must invalidate dynIdx and keep >= 1 flow');

      // 3. O(N log N) bulk joinMany with formulas, labels, and assumptionIds
      const formulaStrs = [];
      for (let i = 0; i < 400; i++) {
        formulaStrs.push(D.withFormula(D.concrete('&e' + i + ';', 'string'), SMT.mkConst('&e' + i + ';')));
      }
      const joined400 = D.joinMany(formulaStrs, api.defaultTypeDB);
      assertEqual(joined400.kind, D.V.ONE_OF, 'bulk joinMany over formula-bearing strings must produce OneOf');
      assertEqual(joined400.values.length, 400, 'bulk joinMany must preserve all 400 distinct strings');
      assert(!joined400.formula, 'bulk joinMany over 400 constant strings must not build an O(N^2) nested formula');

      const labeledA = D.withAssumptionIds(D.concrete('a', 'string', null, ['src1']), ['a1']);
      const labeledB = D.withAssumptionIds(D.concrete('b', 'string', null, ['src2']), ['a2']);
      const joinedLab = D.joinMany([labeledA, labeledB], api.defaultTypeDB);
      assert(joinedLab.labels.has('src1') && joinedLab.labels.has('src2'), 'bulk joinMany must union labels');
      assert(joinedLab.assumptionIds.includes('a1') && joinedLab.assumptionIds.includes('a2'),
        'bulk joinMany must union assumptionIds');

      // 4. O(1) incremental value-map hash (cellCacheFingerprint) & exact cellsEquivalentForCache
      let cellFwd = Object.freeze({ kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: 'Object' });
      let cellRev = cellFwd;
      for (let i = 0; i < 200; i++) {
        cellFwd = D.cellWithMap(cellFwd, 'fields', 'k' + i, D.concrete('v' + i, 'string'));
      }
      for (let i = 199; i >= 0; i--) {
        cellRev = D.cellWithMap(cellRev, 'fields', 'k' + i, D.concrete('v' + i, 'string'));
      }
      assertEqual(D.cellCacheFingerprint(cellFwd), D.cellCacheFingerprint(cellRev),
        'order-independent incremental map hash must match regardless of insertion order');
      assertEqual(D.cellsEquivalentForCache(cellFwd, cellRev), true,
        'cellsEquivalentForCache must return true for identical fields built in opposite order');
      const cellDiff = D.cellWithMap(cellRev, 'fields', 'k42', D.concrete('changed', 'string'));
      assertEqual(D.cellsEquivalentForCache(cellFwd, cellDiff), false,
        'cellsEquivalentForCache must return false when any single field differs');
      const cellDel1 = D.cellDeleteMap(cellFwd, 'fields', 'k0');
      const cellDel2 = D.cellDeleteMap(cellRev, 'fields', 'k0');
      assertEqual(D.cellCacheFingerprint(cellDel1), D.cellCacheFingerprint(cellDel2),
        'incremental hash after cellDeleteMap must stay order-independent');
      assertEqual(D.cellsEquivalentForCache(cellDel1, cellDel2), true,
        'cellsEquivalentForCache must return true after matching cellDeleteMap');

      // 5. concatFacts finite equivalence-class deduplication on large OneOf + adversarial HTML breakout
      const TF = require('../src/taint-facts.js');
      const bigA = D.oneOf(Array.from({ length: 300 }, (_, i) => 'a' + i), 'string');
      const bigB = D.oneOf(Array.from({ length: 300 }, (_, i) => 'b' + i), 'string');
      const cf = TF.concatFacts(api.defaultTypeDB, bigA, bigB);
      const cfRep = TF.concatFacts(api.defaultTypeDB, D.oneOf(['a0', 'a1'], 'string'), D.oneOf(['b0', 'b1'], 'string'));
      assert(cf !== null, 'concatFacts over benign alphanumeric OneOf strings must retain summary facts');
      assertEqual(Array.from(cf).sort().join(','), Array.from(cfRep).sort().join(','),
        'concatFacts over 300x300 OneOf strings must match its equivalence-class representative summary');

      const rAdvBigConcat = await api.analyze(`
        const p = Math.random() > 0.5 ? '<div>' : '<img src=';
        document.body.innerHTML = p + location.hash;
      `, { z3: false });
      assert(rAdvBigConcat.taintFlows.length >= 1,
        'concatFacts deduplication must remain sound when any left alternative opens a tag/attribute');

      // 6. ECMA-262 §10.4.3 / §20.1.3.2 primitive own-property hasOwnProperty & §B.2.2.1.2 String.prototype soundness
      const rPrimHasOwnSafe = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const o = Math.random() > 0.5 ? { safe: 'ok' } : 'static-str';
        if (o.hasOwnProperty(k)) {
          const v = o[k];
          if (typeof v === 'object' && v !== null) v.polluted = location.hash;
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rPrimHasOwnSafe.taintFlows.length, 0,
        'hasOwnProperty(k) on Disjunct(plainObj, string) must not leak inherited Object.prototype');

      const rPrimHasOwnTaintedChar = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || '0';
        const o = Math.random() > 0.5 ? { a: 'safe' } : location.hash;
        if (o.hasOwnProperty(k)) {
          document.body.innerHTML = o[k];
        }
      `, { z3: false });
      assert(rPrimHasOwnTaintedChar.taintFlows.length >= 1,
        'hasOwnProperty(k) on Disjunct(plainObj, taintedString) must soundly preserve tainted string own-char value');

      // Adversarial negative-soundness control: ECMA-262 Annex B §B.2.2.1.2 step 3
      // Setting __proto__ on a primitive is a silent no-op even in strict mode, so
      // reading n[k] afterward still yields String.prototype!
      const rAdvStrictStrProto = await api.analyze(`
        'use strict';
        const k = new URLSearchParams(location.search).get('k') || 'x';
        let n = 'hi';
        if (!n.hasOwnProperty(k)) n[k] = {};
        n = n[k];
        n.polluted = location.hash;
        document.body.innerHTML = ''.polluted || '';
      `, { z3: false });
      assert(rAdvStrictStrProto.taintFlows.length >= 1,
        'strict-mode prim["__proto__"] = {} is a silent no-op per §B.2.2.1.2 and must flag String.prototype pollution');
    },
  },
  {
    name: 'design 69: globalRemovedCharSet, nfaMayAccept, transitive closure slots, CSS/endtagwait/exactWrap, non-global replace 0-match, closure-capture recursion intrinsics, inherited-key & hasOwnProperty.call dynIdx, fnCell accessors, WeakMap Promise keys, & numeric WebIDL props',
    fn: async () => {
      const RX = require('../src/regex.js');
      // 1. globalRemovedCharSet positive & adversarial zero-width / quantifier / sticky checks
      const rGlobSafe = await api.analyze(`
        const raw = location.hash.slice(1);
        const esc = raw.replace(/[<>&"']|[\\x80-\\uFFFF]/g, (c) => '&#' + c.charCodeAt(0) + ';');
        document.body.innerHTML = '<p title="' + esc + '">' + esc + '</p>';
      `, { z3: false });
      assertEqual(rGlobSafe.taintFlows.length, 0,
        'global /[<>&"\\\']|[\\x80-\\uFFFF]/g callback replace must prove 0 HTML flows');

      const rGlobPlusSafe = await api.analyze(`
        const raw = location.hash.slice(1);
        const esc = raw.replace(/&+/g, '&amp;').replace(/<+/g, '&lt;').replace(/>+/g, '&gt;').replace(/"+/g, '&quot;');
        document.body.innerHTML = esc;
      `, { z3: false });
      assertEqual(rGlobPlusSafe.taintFlows.length, 0,
        'global /<+/g quantifier (min=1) remove must prove 0 HTML flows');

      const rAdvZeroWidth = await api.analyze(`
        const raw = location.hash.slice(1);
        const bad = raw.replace(/^|</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
        document.body.innerHTML = bad;
      `, { z3: false });
      assert(rAdvZeroWidth.taintFlows.length >= 1,
        'adversarial zero-width alt /^|</g can skip chars via AdvanceStringIndex and must flag (>= 1)');

      const rAdvQuant2 = await api.analyze(`
        const raw = location.hash.slice(1);
        const bad = raw.replace(/<{2}/g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
        document.body.innerHTML = bad;
      `, { z3: false });
      assert(rAdvQuant2.taintFlows.length >= 1,
        'adversarial /<{2}/g leaves single "<" unescaped and must flag (>= 1)');

      const rAdvSticky = await api.analyze(`
        const raw = location.hash.slice(1);
        const bad = raw.replace(/</gy, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
        document.body.innerHTML = bad;
      `, { z3: false });
      assert(rAdvSticky.taintFlows.length >= 1,
        'adversarial sticky /</gy stops at first non-match and must flag (>= 1)');

      // 2. nfaMayAccept & matchArg / match[0] special-key exclusion (positive & adversarial)
      const pNoProto = RX.parseRegex('[<>&"\']|[\\x80-\\uFFFF]', 'g');
      const nfaNoProto = RX.buildNfa(pNoProto.ast, pNoProto.flags);
      assertEqual(RX.nfaMayAccept(nfaNoProto, '__proto__', pNoProto.flags), false,
        'single-char entity regex NFA must prove __proto__ cannot match');

      const pWord = RX.parseRegex('\\w+', 'g');
      const nfaWord = RX.buildNfa(pWord.ast, pWord.flags);
      assertEqual(RX.nfaMayAccept(nfaWord, '__proto__', pWord.flags), true,
        'adversarial /\\w+/g NFA must report __proto__ may match');

      const pLookbehind = RX.parseRegex('(?<=x)__proto__', 'g');
      const nfaLookbehind = RX.buildNfa(pLookbehind.ast, pLookbehind.flags);
      assertEqual(RX.nfaMayAccept(nfaLookbehind, '__proto__', pLookbehind.flags), true,
        'adversarial lookbehind /(?<=x)__proto__/g NFA must soundly over-approximate as may-match');

      const rMatchSafe = await api.analyze(`
        const map = { '<': '&lt;', '>': '&gt;', '&': '&amp;', '"': '&quot;', "'": '&#39;' };
        const raw = location.hash.slice(1);
        const out = raw.replace(/[<>&"']/g, (m) => map[m] || m);
        document.body.innerHTML = out;
      `, { z3: false });
      assertEqual(rMatchSafe.taintFlows.length, 0,
        'replace callback matchArg lookup in entity map must exclude Object.prototype methods (0 flows)');

      // 3. Transitive nested-closure lexical slot identity (ECMA-262 §9.1.1)
      const rTransClosureSafe = await api.analyze(`
        function init() {
          function wrap() {
            return function inner() { return lateVal; };
          }
          const fn = wrap();
          var lateVal = 'safe-value';
          return fn();
        }
        if (init() !== 'safe-value') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rTransClosureSafe.taintFlows.length, 0,
        '2-level nested closure reading outer hoisted var must see updated concrete value (0 flows)');

      const rTransClosureAdv = await api.analyze(`
        function init() {
          function wrap() {
            return function inner() { return secret; };
          }
          const fn = wrap();
          var secret = location.hash;
          return fn();
        }
        document.body.innerHTML = init();
      `, { z3: false });
      assert(rTransClosureAdv.taintFlows.length >= 1,
        '2-level nested closure reading outer hoisted tainted var must NOT read stale undefined (>= 1)');

      // 4. CSS style attribute class 's', exactWrap, endtagwait, & String.prototype.concat Disjunct
      const rStyleSafe = await api.analyze(`
        const raw = location.hash.slice(1);
        const n = Number(raw) || 0;
        const hex = n.toString(16);
        const attr = n > 0 ? ' style="color:#' + hex + '"' : '';
        document.body.innerHTML = '<span'.concat(attr, '>', String(n), '</span>');
      `, { z3: false });
      assertEqual(rStyleSafe.taintFlows.length, 0,
        'numeric hex inside style="..." + exactWrap Disjunct concat must prove 0 flows');

      const rEndTagSafe = await api.analyze(`
        const raw = location.hash.slice(1);
        const n = Number(raw) || 0;
        const tag = Math.random() > 0.5 ? 'span' : 'b';
        document.body.innerHTML = '<'.concat(tag, '>', String(n), '</', tag, '>');
      `, { z3: false });
      assertEqual(rEndTagSafe.taintFlows.length, 0,
        'untainted closing tag "</" + trustedTag + ">" via endtagwait must prove 0 flows');

      const rAdvStyleEscapeHtml = await api.analyze(`
        const raw = location.hash.slice(1);
        const esc = raw.replace(/[<>&"']/g, '');
        document.body.innerHTML = '<span style="color:' + esc + '">hi</span>';
      `, { z3: false });
      assert(rAdvStyleEscapeHtml.taintFlows.length >= 1,
        'HTML-only escaping inside style="..." allows CSS injection and must flag (>= 1)');

      const rAdvStyleCssOnly = await api.analyze(`
        const raw = location.hash.slice(1);
        document.body.innerHTML = '<span style="' + CSS.escape(raw) + '">hi</span>';
      `, { z3: false });
      assert(rAdvStyleCssOnly.taintFlows.length >= 1,
        'CSS.escape inside style="..." does not neutralize HTML entities/quotes and must flag (>= 1)');

      const rAdvEndTagTainted = await api.analyze(`
        const raw = location.hash.slice(1);
        document.body.innerHTML = '<span>ok</' + raw + '>';
      `, { z3: false });
      assert(rAdvEndTagTainted.taintFlows.length >= 1,
        'tainted closing tag name "</" + raw + ">" must flag (>= 1)');

      const rAdvColonHref = await api.analyze(`
        const n = Number(location.hash.slice(1)) || 1;
        const raw = location.hash.slice(1);
        document.body.innerHTML = '<a href="javascript:' + raw + '">go</a>';
      `, { z3: false });
      assert(rAdvColonHref.taintFlows.length >= 1,
        'javascript: URL href with tainted payload must still flag (>= 1)');

      // 5. Non-global String.prototype.replace(pat, fn) 0-match path soundness
      const rAdvNonGlobReplace = await api.analyze(`
        const raw = location.hash.slice(1);
        let matched = false;
        raw.replace(/ANSI/, () => { matched = true; return ''; });
        if (!matched) {
          document.body.innerHTML = raw;
        }
      `, { z3: false });
      assert(rAdvNonGlobReplace.taintFlows.length >= 1,
        'non-global replace(pat, fn) must preserve 0-match state so !matched branch stays reachable (>= 1)');

      // 6. Higher-order mutual recursion collectIntrinsicIds over closure captures
      const rAdvHoMutRec = await api.analyze(`
        function each(obj, fn) {
          for (const k in obj) {
            if (Object.prototype.hasOwnProperty.call(obj, k)) fn(obj[k], k);
          }
        }
        function merge(target, source) {
          each(source, function (val, key) {
            if (val && typeof val === 'object' && target[key] && typeof target[key] === 'object') {
              merge(target[key], val);
            } else {
              target[key] = val;
            }
          });
          return target;
        }
        merge({}, JSON.parse(location.hash.slice(1) || '{}'));
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rAdvHoMutRec.taintFlows.length >= 1,
        'higher-order mutual recursion (merge -> each -> cb -> merge) must detect Object.prototype pollution (>= 1)');

      // 7. refineKeyNotInheritedSpecial + hasOwnProperty.call return splitting + post-narrowing ev.dynIdx
      const rDotGuardSafe = await api.analyze(`
        function hasOwn(o, k) { return Object.prototype.hasOwnProperty.call(o, k); }
        function isSafeKey(o, k) {
          return Object.prototype.toString.call(o) === '[object Object]'
            ? (o[k] === undefined || hasOwn(o, k))
            : false;
        }
        function safeSet(obj, path, val) {
          const parts = path.split('.');
          const last = parts.pop();
          let cur = obj;
          for (let i = 0; i < parts.length; i++) {
            const seg = parts[i];
            if (!isSafeKey(cur, seg)) return obj;
            cur[seg] = cur[seg] || {};
            cur = cur[seg];
          }
          if (isSafeKey(cur, last)) cur[last] = val;
          return obj;
        }
        const p = new URLSearchParams(location.search);
        safeSet({}, p.get('k') || 'a.b', p.get('v') || '');
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rDotGuardSafe.taintFlows.length, 0,
        'inherited-key guard (o[k] === undefined || hasOwn(o, k)) through helper must prove 0 pollution flows');

      const rAdvNullProtoRef = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const dict = Object.create(null);
        if (dict[k] === undefined) {
          const plain = {};
          const sub = plain[k] || (plain[k] = {});
          sub.polluted = location.hash;
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rAdvNullProtoRef.taintFlows.length >= 1,
        'adversarial Object.create(null)[k] === undefined does NOT exclude __proto__ on another plain object (>= 1)');

      const rAdvObjProtoSelf = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const op = Object.prototype;
        if (op[k] == null) {
          const plain = {};
          const sub = plain[k] || (plain[k] = {});
          sub.polluted = location.hash;
        }
        document.body.innerHTML = ({}).polluted || '';
      `, { z3: false });
      assert(rAdvObjProtoSelf.taintFlows.length >= 1,
        'adversarial Object.prototype["__proto__"] == null is true and must NOT exclude __proto__ (>= 1)');

      // 8. Function/closure fnCell own & prototype-chain accessors (ECMA-262 §10.2 / §10.1.8)
      const rFnAccessor = await api.analyze(`
        function makeFn() {
          const fn = function (x) { return fn.wrap ? '<b>' + x + '</b>' : 'safe'; };
          Object.defineProperties(fn, {
            withWrap: {
              get() {
                const next = makeFn();
                next.wrap = true;
                return next;
              },
            },
          });
          return fn;
        }
        const builder = makeFn();
        document.body.innerHTML = builder.withWrap(location.hash);
      `, { z3: false });
      assert(rFnAccessor.taintFlows.length >= 1,
        'getter defined via Object.defineProperties on a function object must execute with this=fn (>= 1)');

      // 9. WeakMap/WeakSet Promise object key soundness (ECMA-262 §24.3.3.5 / §24.4.3.1)
      const rWeakMapPromise = await api.analyze(`
        const wm = new WeakMap();
        const ws = new WeakSet();
        const raw = location.hash.slice(1);
        function delayed(val) {
          const p = new Promise((resolve) => { setTimeout(() => resolve(val), 10); });
          wm.set(p, () => {});
          ws.add(p);
          return p;
        }
        document.body.innerHTML = await delayed(raw);
      `, { z3: false });
      assert(rWeakMapPromise.taintFlows.length >= 1,
        'WeakMap.set(promise, ...) and WeakSet.add(promise) must treat Promise as a valid object key (>= 1)');

      const rWeakMapPrimThrow = await api.analyze(`
        const wm = new WeakMap();
        try {
          wm.set('not-an-object', 1);
          document.body.innerHTML = location.hash;
        } catch (e) {}
      `, { z3: false });
      assertEqual(rWeakMapPrimThrow.taintFlows.length, 0,
        'WeakMap.set(primitiveString, ...) must still definitely throw TypeError (0 flows)');

      // 10. Labeled primitive Number/Boolean WebIDL properties (Response.status -> NUM_ATOM)
      const rRespStatusSafe = await api.analyze(`
        const res = await fetch('https://api.example.com/health');
        document.getElementById('s').innerHTML = 'HTTP ' + res.status;
      `, { z3: false });
      assertEqual(rRespStatusSafe.taintFlows.length, 0,
        'numeric WebIDL Response.status must carry NUM_ATOM and prove 0 HTML flows');

      const rRespTextUnsafe = await api.analyze(`
        const res = await fetch('https://api.example.com/health');
        document.getElementById('u').innerHTML = await res.text();
      `, { z3: false });
      assert(rRespTextUnsafe.taintFlows.length >= 1,
        'string Response.text() must remain tainted and flag innerHTML (>= 1)');
    },
  },
  {
    name: 'design 70: D84 built-in prototype dynamic accessors, Object.freeze(proto) integrity, Disjunct callee/ctor frozen fan-out, ~nonspecial concat fact, negated hasOwnProperty & dynamic __proto__ setter, & recursive-alloc proto intrinsics',
    async fn() {
      const api = require('../src/index.js');

      // 1a. Built-in prototype dynamic accessor definition & lookup (ECMA-262 §10.1.6.3 / §10.1.8.1)
      const rDynProtoGetter = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k1 = p.get('k1') || 'a';
        const k2 = p.get('k2') || 'b';
        const val = p.get('val') || '';
        const root = {};
        const target = root[k1];
        if (target && typeof target === 'object') {
          Object.defineProperty(target, k2, {
            enumerable: true,
            configurable: true,
            get() { return val; },
          });
        }
        const fresh = {};
        document.body.innerHTML = fresh.banner || '';
      `, { z3: false });
      assert(rDynProtoGetter.taintFlows.length >= 1,
        'Object.defineProperty on untouched Object.prototype with dynamic key getter must pollute fresh objects (>= 1)');

      // 1b. Adversarial mayMiss soundness: dynamic prototype getter must NOT erase existing own tainted property
      const rDynGetterMayMiss = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const dynK = p.get('k') || 'other';
        const bio = p.get('bio') || '';
        Object.defineProperty(Object.prototype, dynK, { configurable: true, get() { return 'safe'; } });
        const o = { banner: bio };
        document.body.innerHTML = o.banner;
      `, { z3: false });
      assert(rDynGetterMayMiss.taintFlows.length >= 1,
        'dynamic prototype getter must set mayMiss and preserve own tainted property value (>= 1)');

      // 2a. Untouched built-in prototype Object.freeze(o.__proto__) blocks dynamic pollution (ECMA-262 §7.3.15 / §20.1.2.6)
      const rFreezeProtoSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k1 = p.get('k1') || 'a';
        const k2 = p.get('k2') || 'b';
        const val = p.get('val') || '';
        const target = {};
        Object.freeze(target.__proto__);
        const sub = target[k1];
        if (sub && typeof sub === 'object') {
          sub[k2] = val;
        }
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assertEqual(rFreezeProtoSafe.taintFlows.length, 0,
        'Object.freeze(target.__proto__) on untouched Object.prototype must block dynamic writes (0 flows)');

      // 2b. Adversarial: Object.preventExtensions still allows mutating an existing writable property
      const rNonExtExisting = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'a';
        const bio = p.get('bio') || '';
        const box = { banner: 'safe' };
        Object.preventExtensions(box);
        box[k] = bio;
        document.body.innerHTML = box.banner;
      `, { z3: false });
      assert(rNonExtExisting.taintFlows.length >= 1,
        'Object.preventExtensions must still allow dynamic writes to existing writable fields (>= 1)');

      // 3a. Non-callable variant TypeError + frozen-state Disjunct callee fan-out (ECMA-262 §13.3.6.1)
      const rDisjCallee = await api.analyze(`
        const bio = new URLSearchParams(location.search).get('bio') || '';
        const fn = Math.random() > 0.5 ? undefined : ((x) => x);
        document.body.innerHTML = fn(bio);
      `, { z3: false });
      assertEqual(rDisjCallee.taintFlows.length, 1,
        'Disjunct(undefined, closure) call must not let undefined TypeError poison closure variant (1 flow)');

      // 3b. Unary bitwise ~ / numeric coercion attaches NUM_ATOM
      const rUnaryNumAtom = await api.analyze(`
        const raw = new URLSearchParams(location.search).get('bio') || '';
        const crc = ~(raw.charCodeAt(0) ^ 0xffffffff);
        document.getElementById('safe').innerHTML = String(crc);
        document.getElementById('unsafe').innerHTML = raw;
      `, { z3: false });
      assertEqual(rUnaryNumAtom.taintFlows.length, 1,
        'unary ~ numeric checksum must carry NUM_ATOM (0 FP on #safe, 1 flow on #unsafe)');

      // 4a. Disjunct constructor fan-out (ECMA-262 §13.3.5.1.1) + non-constructible sibling isolation
      const rDisjCtor = await api.analyze(`
        class SafeBox { constructor(v) { this.html = 'safe'; } }
        class UnsafeBox { constructor(v) { this.html = v; } }
        const bio = new URLSearchParams(location.search).get('bio') || '';
        const Ctor = Math.random() > 0.5 ? SafeBox : UnsafeBox;
        const inst = new Ctor(bio);
        document.getElementById('out1').innerHTML = inst.html;
        const MaybeCtor = Math.random() > 0.5 ? undefined : UnsafeBox;
        const inst2 = new MaybeCtor(bio);
        document.getElementById('out2').innerHTML = inst2.html;
      `, { z3: false });
      assertEqual(rDisjCtor.taintFlows.length, 2,
        'Disjunct constructors (Safe|Unsafe and undefined|Unsafe) must fan out cleanly without poisoning (2 flows)');

      // 4b. Definite non-constructible primitive throws TypeError
      const rDefNonCtor = await api.analyze(`
        const bio = new URLSearchParams(location.search).get('bio') || '';
        const Bad = undefined;
        try {
          new Bad();
          document.body.innerHTML = bio;
        } catch (e) {}
      `, { z3: false });
      assertEqual(rDefNonCtor.taintFlows.length, 0,
        'new undefined() must definitely throw TypeError and make post-call sink unreachable (0 flows)');

      // 5a. Concatenation-closed ~nonspecial key character fact (positive)
      const rNonSpecialSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const a = p.get('a') || 'x';
        const b = p.get('b') || 'y';
        const v = p.get('v') || '';
        const joined = a + '.' + b;
        const target = {};
        const sub = target[joined];
        if (sub && typeof sub === 'object') sub.banner = v;
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assertEqual(rNonSpecialSafe.taintFlows.length, 0,
        'string containing "." via concatenation cannot equal __proto__/constructor/prototype (0 flows)');

      // 5b. Adversarial soundness: concat of alphabet chars CAN construct "__proto__"
      const rAdvConcatProto = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const a = p.get('a') || 'x';
        const v = p.get('v') || '';
        const joined = a + 'to__';
        const target = {};
        const sub = target[joined];
        if (sub && typeof sub === 'object') sub.banner = v;
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assert(rAdvConcatProto.taintFlows.length >= 1,
        'adversarial concat a + "to__" uses only special-key alphabet chars and MUST still flag pollution (>= 1)');

      // 6a. Negated hasOwnProperty refinement (singleton + Disjunct/summary safe own writes -> 0 flows)
      const rNegHasOwnSafe = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'theme';
        const v = p.get('v') || '';
        const obj = { session: {} };
        if (k !== '__proto__' && k !== 'constructor' && k !== 'prototype') {
          obj.session[k] = v;
        }
        if (!Object.prototype.hasOwnProperty.call(obj.session, 'badge') && obj.session.badge) {
          document.body.innerHTML = obj.session.badge;
        }
      `, { z3: false });
      assertEqual(rNegHasOwnSafe.taintFlows.length, 0,
        '!hasOwnProperty(obj.session, "badge") with guarded own writes must prove obj.session.badge undefined (0 flows)');

      // 6b. Adversarial CVE-2026-27837 prototype-chain hijack via dynamic o[k] = protoObj (__proto__ setter)
      const rAdvProtoHijack = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k1 = p.get('k1') || 'theme';
        const k2 = p.get('k2') || 'val';
        const v = p.get('v') || '';
        const obj = { session: {} };
        if (!Object.prototype.hasOwnProperty.call(obj.session, k1)) {
          obj.session[k1] = {};
        }
        obj.session[k1][k2] = v;
        if (!Object.prototype.hasOwnProperty.call(obj.session, 'badge') && obj.session.badge) {
          document.body.innerHTML = obj.session.badge;
        }
      `, { z3: false });
      assert(rAdvProtoHijack.taintFlows.length >= 1,
        'adversarial obj.session["__proto__"] = {} prototype hijack must still flag !hasOwnProperty && obj.session.badge (>= 1)');

      // 6c. Adversarial write invalidation of absentOwn
      const rAdvAbsentOwnWrite = await api.analyze(`
        const bio = new URLSearchParams(location.search).get('bio') || '';
        const obj = {};
        if (!Object.prototype.hasOwnProperty.call(obj, 'badge')) {
          obj.badge = bio;
          document.body.innerHTML = obj.badge;
        }
      `, { z3: false });
      assertEqual(rAdvAbsentOwnWrite.taintFlows.length, 1,
        'writing obj.badge inside !hasOwnProperty(obj, "badge") must clear absentOwn and flag XSS (1 flow)');

      // 7. Adversarial soundness: Object.create(null) root containing plain {} child still reaches Object.prototype
      const rNullRootPlainChild = await api.analyze(`
        function deepSet(dst, src) {
          for (const k in src) {
            if (src[k] && typeof src[k] === 'object') {
              if (!dst[k]) dst[k] = {};
              deepSet(dst[k], src[k]);
            } else {
              dst[k] = src[k];
            }
          }
        }
        const root = Object.create(null);
        root.child = {};
        deepSet(root, JSON.parse(location.hash.slice(1) || '{}'));
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assert(rNullRootPlainChild.taintFlows.length >= 1,
        'Object.create(null) root with nested plain {} child must propagate proto:Object.prototype intrinsic and flag pollution (>= 1)');
    },
  },
  {
    name: 'design 71: D85 boxed new String & JSON.parse reviver, strict !== __proto__ array bypass & Array.every elemTypes narrowing, Object.assign protoOpaque vs spread restOmit, Array()/Function.length/exactArrLoops, & replace special-key preservation',
    async fn() {
      const api = require('../src/index.js');

      // 1a. Boxed new String vs primitive instanceof String & JSON.parse reviver fixpoint
      //     (CVE-2026-33228 flatted 3.4.1 n[l] leak vs 3.4.2 n[+l] numeric index fix)
      const mkFlattedTest = (lookupExpr) => `
        const { keys } = Object;
        const box = (_, v) => typeof v === 'string' ? new String(v) : v;
        const unbox = v => v instanceof String ? String(v) : v;
        function revive(input, output) {
          const ks = keys(output);
          for (let i = 0; i < ks.length; i++) {
            const k = ks[i];
            const v = output[k];
            if (v instanceof String) {
              output[k] = ${lookupExpr};
            }
          }
          return output;
        }
        const raw = JSON.parse(location.hash.slice(1) || '[{}]', box).map(unbox);
        const root = raw[0] && typeof raw[0] === 'object' ? revive(raw, raw[0]) : raw[0];
        if (root && root.config && typeof root.config === 'object') {
          root.config.banner = String(root.banner || '');
        }
        const arr = [];
        document.body.innerHTML = arr.banner || 'ok';
      `;
      const rFlattedLeak = await api.analyze(mkFlattedTest('input[v.valueOf()]'), { z3: false });
      assertEqual(rFlattedLeak.partial, false, 'boxed String reviver leak must not be partial');
      assert(rFlattedLeak.taintFlows.length >= 1,
        'unchecked input[idx] on Array with string idx from boxed new String must detect Array.prototype leak (>= 1)');

      const rFlattedFixed = await api.analyze(mkFlattedTest('input[+v]'), { z3: false });
      assertEqual(rFlattedFixed.partial, false, 'numeric +v index reviver must not be partial');
      assertEqual(rFlattedFixed.taintFlows.length, 0,
        'numeric input[+v] cannot read Array.prototype via "__proto__" (0 flows)');

      // 2a. Adversarial soundness: strict k !== "__proto__" MUST NOT block array coercion [["__proto__"], "banner"]
      //     (ECMA-262 §7.2.15 vs §7.1.19 — CVE-2026-26021 set-in@2.0.1 bypass)
      const rStrictKeyBypass = await api.analyze(`
        const payload = JSON.parse(location.hash.slice(1) || '{}');
        const target = {};
        if (Array.isArray(payload.path)) {
          let cur = target;
          for (let i = 0; i < payload.path.length - 1; i++) {
            const k = payload.path[i];
            if (k === '__proto__' || k === 'prototype' || k === 'constructor') throw new Error('bad');
            cur = cur[k];
          }
          cur[payload.path[payload.path.length - 1]] = payload.val || '';
        }
        document.body.innerHTML = ({}).banner || 'ok';
      `, { z3: false });
      assert(rStrictKeyBypass.taintFlows.length >= 1,
        'strict k !== "__proto__" on untyped JSON array element MUST flag [["__proto__"],"banner"] ToPropertyKey bypass (>= 1)');

      // 2b. Array.prototype.every primitive-type guard + rest-spread assert helper blocks bypass (set-in@2.0.5)
      const rEveryGuarded = await api.analyze(`
        function ok(cond) { if (!cond) throw new Error('assert'); }
        function check(...args) { ok(...args); }
        function setPath(target, path, val) {
          check(path.every(g => typeof g === 'string' || typeof g === 'number'));
          let cur = target;
          for (let i = 0; i < path.length - 1; i++) {
            const k = path[i];
            if (k === '__proto__' || k === 'prototype' || k === 'constructor') throw new Error('bad');
            if (!cur[k]) cur[k] = {};
            cur = cur[k];
          }
          const last = path[path.length - 1];
          if (last === '__proto__' || last === 'prototype' || last === 'constructor') throw new Error('bad');
          cur[last] = val;
        }
        const payload = JSON.parse(location.hash.slice(1) || '{}');
        const target = {};
        if (Array.isArray(payload.path)) {
          setPath(target, payload.path, payload.val || '');
        }
        document.body.innerHTML = ({}).banner || 'ok';
      `, { z3: false });
      assertEqual(rEveryGuarded.taintFlows.length, 0,
        'path.every(typeof g === "string" || "number") + strict !== "__proto__" must block bypass (0 flows)');

      // 3a. Object.assign({}, r) protoOpaque + for..in shadowing bypass of rest-destructuring strip
      //     (ECMA-262 §20.1.2.1 — CVE-2026-35209 defu@6.1.4) vs spread {...r} + Object.keys (defu@6.1.5)
      const rAssignShadowVuln = await api.analyze(`
        const raw = JSON.parse(location.hash.slice(1) || '{}');
        const { banner: _drop, ...safeUser } = raw;
        const copy = Object.assign({}, safeUser);
        const out = { banner: 'Welcome' };
        for (const k in copy) {
          if (k === '__proto__' || k === 'constructor') continue;
          if (copy[k] !== undefined) out[k] = copy[k];
        }
        document.body.innerHTML = out.banner;
      `, { z3: false });
      assert(rAssignShadowVuln.taintFlows.length >= 1,
        'Object.assign({}, safeUser) invokes __proto__ setter and for..in leaks inherited banner (>= 1)');

      const rSpreadKeysSafe = await api.analyze(`
        const raw = JSON.parse(location.hash.slice(1) || '{}');
        const { banner: _drop, ...safeUser } = raw;
        const copy = { ...safeUser };
        const out = { banner: 'Welcome' };
        for (const k of Object.keys(copy)) {
          if (k === '__proto__' || k === 'constructor') continue;
          if (copy[k] !== undefined) out[k] = copy[k];
        }
        document.body.innerHTML = out.banner;
      `, { z3: false });
      assertEqual(rSpreadKeysSafe.taintFlows.length, 0,
        'spread {...safeUser} + Object.keys honors restOmit and keeps out.banner safe (0 flows)');

      // 4a. ECMA-262 §23.1.1.1 Array(...) without new, §15.2.4 Function.length ExpectedArgumentCount,
      //     and structural exactArrLoops for pre-increment ++i < Math.max(n.length - t, 0)
      const rLodashPe = await api.analyze(`
        function f2(a, b) {}
        function fDef(a, b = 1, c) {}
        function fRest(a, ...rest) {}
        const l2 = f2.length, lDef = fDef.length, lRest = fRest.length;
        function overRest(fn) {
          const start = Math.max(fn.length - 1, 0);
          return function() {
            const args = arguments;
            let idx = -1;
            const len = Math.max(args.length - start, 0);
            const rest = Array(len);
            while (++idx < len) rest[idx] = args[start + idx];
            idx = -1;
            const out = Array(start + 1);
            while (++idx < start) out[idx] = args[idx];
            out[start] = rest;
            return fn(out[0], out[1]);
          };
        }
        const wrap = overRest(function(first, rest) { return [first, rest[0], rest[1]]; });
        const res = wrap('SAFE', 'OK', location.hash);
        const safeOut = res[0] + ':' + res[1];
        const taintOut = res[2];
        document.getElementById('safe').innerHTML = safeOut;
        document.getElementById('unsafe').innerHTML = taintOut;
      `, { z3: false });
      assertEqual(rLodashPe.partial, false, 'Array() + Function.length + overRest loop must not be partial');
      assertEqual(rLodashPe.mayBe.l2 && rLodashPe.mayBe.l2.value, 2, 'f2.length must equal 2');
      assertEqual(rLodashPe.mayBe.lDef && rLodashPe.mayBe.lDef.value, 1, 'fDef.length must stop at default param');
      assertEqual(rLodashPe.mayBe.lRest && rLodashPe.mayBe.lRest.value, 1, 'fRest.length must stop at rest param');
      assertEqual(rLodashPe.taintFlows.length, 1,
        'exact Array() + Function.length + overRest must isolate safe slots from tainted rest[1] (1 flow)');

      // 4b. Adversarial D14 soundness: non-materialized large-bound loop MUST NOT unroll 1e6 times or hang
      const rLargeBound = await api.analyze(`
        const arr = ['a', 'b'];
        let acc = '';
        for (let i = 0; i < 1000000; i++) {
          acc += arr[i] || '';
        }
        document.body.innerHTML = acc;
      `, { z3: false });
      assertEqual(rLargeBound.partial, false, 'large-bound loop exceeding materialized arr.length must widen immediately');

      // 5a. Exact non-substring special-key preservation across String.prototype.replace (jsonpointer@5.0.0)
      const rReplaceSafe = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const k0 = qs.get('k') || 'a';
        const val = qs.get('v') || '';
        if (k0 !== '__proto__' && k0 !== 'constructor' && k0 !== 'prototype') {
          const k = /~/.test(k0) ? k0.replace(/~[01]/g, m => m === '~1' ? '/' : '~') : k0;
          const o = {};
          if (!o[k]) o[k] = {};
          o[k].banner = val;
        }
        document.body.innerHTML = ({}).banner || 'ok';
      `, { z3: false });
      assertEqual(rReplaceSafe.taintFlows.length, 0,
        'replace(/~[01]/g, "/" | "~") cannot synthesize __proto__/constructor/prototype when input excludes them (0 flows)');

      // 5b. Adversarial soundness: replace producing "_" or "" CAN forge "__proto__" -> MUST flag!
      const rAdvReplaceUnderscore = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const k0 = qs.get('k') || 'a';
        const val = qs.get('v') || '';
        if (k0 !== '__proto__' && k0 !== 'constructor' && k0 !== 'prototype') {
          const k = k0.replace(/~/g, () => '_');
          const o = {};
          o[k].banner = val;
        }
        document.body.innerHTML = ({}).banner || 'ok';
      `, { z3: false });
      assert(rAdvReplaceUnderscore.taintFlows.length >= 1,
        'adversarial replace(/~/g, () => "_") can forge "__proto__" from "~_proto__" and MUST flag (>= 1)');

      const rAdvReplaceEmpty = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const k0 = qs.get('k') || 'a';
        const val = qs.get('v') || '';
        if (k0 !== '__proto__' && k0 !== 'constructor' && k0 !== 'prototype') {
          const k = k0.replace(/~/g, () => '');
          const o = {};
          o[k].banner = val;
        }
        document.body.innerHTML = ({}).banner || 'ok';
      `, { z3: false });
      assert(rAdvReplaceEmpty.taintFlows.length >= 1,
        'adversarial replace(/~/g, () => "") can forge "__proto__" from "__~proto__" and MUST flag (>= 1)');
    },
  },
  {
    name: 'design 72: D86 cyclic ToPrimitive O(V+E), nested latchJoin, jsonDecoded non-callability, Unicode case-fold preimage, & hasOwnProperty/dynIdx PutValue soundness',
    async fn() {
      // 1a. Cyclic widened-array ToPrimitive must complete in O(V+E) without factorial blowup
      //     while preserving nested taint and custom toString() side effects.
      const rCyclic = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const raw = qs.get('v') || '';
        let a = ['ok'];
        let b = [raw];
        for (let i = 0; i < 6; i++) {
          if (qs.get('k' + i)) {
            a = a.concat(b);
            b = b.concat(a);
          }
        }
        document.getElementById('out').innerHTML = '' + a;
      `, { z3: false, profile: true, budget: { worklistSteps: 500 } });
      assertEqual(rCyclic.partial, false, 'cyclic widened-array ToPrimitive must not be partial');
      assert(rCyclic.stats.worklist.totalSteps < 300,
        'cyclic widened-array ToPrimitive must stay bounded in O(V+E) steps, took ' + rCyclic.stats.worklist.totalSteps);
      assert(rCyclic.taintFlows.length >= 1, 'cyclic widened-array ToPrimitive must preserve nested taint');

      // 1b. Adversarial: custom toString() side effect inside widened array MUST still execute.
      const rCyclicSideEffect = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const raw = qs.get('v') || '';
        let leaked = '';
        const box = { toString() { leaked = raw; return 'safe'; } };
        const arr = [];
        for (let i = 0; i < 4; i++) {
          if (qs.get('k' + i)) arr.push(box);
        }
        const s = '' + arr;
        document.getElementById('out').innerHTML = leaked;
      `, { z3: false });
      assert(rCyclicSideEffect.taintFlows.length >= 1,
        'widened array ToPrimitive must execute nested custom toString() side effects');

      // 2. Nested non-exact inner loop inside outer exact loop preserves outer per-key precision.
      const rNestedLatch = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const src = { safe: 'hello', bio: qs.get('bio') || '' };
        const dst = {};
        for (const k in src) {
          let acc = src[k];
          for (let j = 0; j < 20; j++) {
            if (qs.get('flag')) acc = acc + '!';
          }
          dst[k] = acc;
        }
        document.getElementById('safe').innerHTML = dst.safe;
        document.getElementById('unsafe').innerHTML = dst.bio;
      `, { z3: false });
      assertEqual(rNestedLatch.partial, false, 'nested latchJoin inside exact outer loop must not be partial');
      assertEqual(rNestedLatch.taintFlows.length, 1,
        'nested latchJoin must preserve outer exact loop separation (safe clean, bio tainted)');

      // 3a. jsonDecoded non-callability (ECMA-262 §25.5.1): typeof x === 'function' / instanceof Function pruned.
      const rJsonNonCall = await api.analyze(`
        const data = JSON.parse(location.hash.slice(1));
        if (typeof data === 'function') {
          document.getElementById('a').innerHTML = data;
        }
        if (data instanceof Function) {
          document.getElementById('b').innerHTML = data;
        }
      `, { z3: false });
      assertEqual(rJsonNonCall.taintFlows.length, 0,
        'JSON.parse() result cannot satisfy typeof === "function" or instanceof Function (0 flows)');

      // 3b. Adversarial soundness: inherited prototype method (e.g. JSON.parse(s).slice) IS callable!
      const rJsonProtoMethod = await api.analyze(`
        const data = JSON.parse(location.hash.slice(1));
        const fn = data.slice;
        if (typeof fn === 'function') {
          document.getElementById('out').innerHTML = data.slice(0);
        }
      `, { z3: false });
      assert(rJsonProtoMethod.taintFlows.length >= 1,
        'inherited prototype method read off JSON.parse() must remain callable (KNOWN_JSON_PROTO_PROPS)');

      // 4a. Unicode case-fold preimage + concatPair urlAfterArbitrary: http/https scheme proven safe.
      const rCaseUrl = await api.analyze({
        'index.html': `<!DOCTYPE html><a id="safe" href="#"></a><a id="unsafe" href="#"></a><script>
          const qs = new URLSearchParams(location.search);
          const scheme = qs.get('scheme') || '';
          const rest = qs.get('rest') || '';
          if (scheme.toLowerCase() === 'http' || scheme.toLowerCase() === 'https') {
            let out = '';
            out += scheme + ':';
            out += '//' + rest;
            document.getElementById('safe').href = out;
          }
          if (scheme.toLowerCase() === 'HTTP') {
            document.getElementById('safe').href = rest;
          }
          document.getElementById('unsafe').href = scheme + ':' + rest;
        </script>`,
      }, { z3: false });
      assertEqual(rCaseUrl.taintFlows.length, 1,
        'case-folded http/https + concatPair urlAfterArbitrary must prove safe link clean, prune impossible uppercase target, and flag unsafe link (1 flow)');

      // 4b. Adversarial Unicode preimage soundness: toLowerCase() === 'ok' has non-ASCII preimage U+212A (Kelvin K),
      //     and toUpperCase() === 'IS' has non-ASCII preimages U+0131 / U+017F -> must NOT over-narrow!
      const rAdvUnicode = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const k = qs.get('k') || '';
        const v = qs.get('v') || '';
        if (k.toLowerCase() === 'ok' && k !== 'ok' && k !== 'OK' && k !== 'Ok' && k !== 'oK') {
          document.getElementById('a').innerHTML = v;
        }
        if (k.toUpperCase() === 'IS' && k !== 'is' && k !== 'IS' && k !== 'Is' && k !== 'iS') {
          document.getElementById('b').innerHTML = v;
        }
      `, { z3: false });
      assertEqual(rAdvUnicode.taintFlows.length, 2,
        'Unicode case-folding preimages U+212A (Kelvin) and U+0131/U+017F must remain reachable (2 flows)');

      // 5a. hasOwnProperty + Annex B definedOwnProto + PutValue primitive dynIdx + pre-mutation prevDynEntry
      //     (madlib-object-utils@0.1.8 patched loop pattern: 0 FP on ({}).polluted, 1 TP on target.polluted).
      const rHasOwnSafe = await api.analyze(`
        function setVal(i, l, u) {
          var a, n, e;
          for (a = ('' + i).split('.'), e = l, n = a.shift(); n;) {
            if (n = n.replace('%2E', '.'), e[n] == null && (e[n] = {}), !e.hasOwnProperty(n)) return;
            a.length === 0 && u != null && (e[n] = u), e = e[n], n = a.shift();
          }
        }
        const qs = new URLSearchParams(location.search);
        const target = {};
        setVal(qs.get('path') || 'a.b', target, qs.get('val') || 'ok');
        const out = {};
        document.getElementById('safe').innerHTML = out.polluted || '';
        document.getElementById('unsafe').innerHTML = target.polluted || '';
      `, { z3: false });
      assertEqual(rHasOwnSafe.partial, false, 'hasOwnProperty patched loop must not be partial');
      assertEqual(rHasOwnSafe.taintFlows.length, 1,
        'hasOwnProperty + Annex B definedOwnProto + PutValue dynIdx must prove ({}).polluted clean and flag target.polluted (1 flow)');

      // 5b. Adversarial negative-soundness for definedOwnProto / nullProto / deleted __proto__ / fromEntries / stateful toString.
      const advHasOwnCases = [
        ['Object.defineProperty own __proto__', `
          const qs = new URLSearchParams(location.search);
          const k = qs.get('k') || 'a', v = qs.get('v') || 'x', e = {};
          Object.defineProperty(e, k, { value: Object.prototype, enumerable: true, writable: true, configurable: true });
          if (e.hasOwnProperty(k)) e[k].polluted = v;
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['Object.create(null) own __proto__', `
          const qs = new URLSearchParams(location.search);
          const k = qs.get('k') || 'a', v = qs.get('v') || 'x', e = Object.create(null);
          e[k] = Object.prototype;
          if (Object.prototype.hasOwnProperty.call(e, k)) e[k].polluted = v;
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['delete Object.prototype.__proto__', `
          const qs = new URLSearchParams(location.search);
          const k = qs.get('k') || 'a', v = qs.get('v') || 'x';
          delete Object.prototype.__proto__;
          const e = {};
          e[k] = Object.prototype;
          if (Object.prototype.hasOwnProperty.call(e, k)) e[k].polluted = v;
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['Object.fromEntries dynamic own __proto__', `
          const qs = new URLSearchParams(location.search);
          const k = qs.get('k') || 'a', v = qs.get('v') || 'x';
          const e = Object.fromEntries([[k, Object.prototype]]);
          if (Object.hasOwn(e, k)) e[k].polluted = v;
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
        ['stateful toString key bypassing hasOwnProperty', `
          const qs = new URLSearchParams(location.search);
          const v = qs.get('v') || 'x';
          let c = 0;
          const e = { ok: {} };
          const k = { toString() { return c++ === 0 ? 'ok' : '__proto__'; } };
          if (e.hasOwnProperty(k)) e[k].polluted = v;
          document.getElementById('out').innerHTML = ({}).polluted || '';
        `],
      ];
      for (const [label, src] of advHasOwnCases) {
        const ra = await api.analyze(src, { z3: false });
        assert(ra.taintFlows.length >= 1, 'adversarial ' + label + ' MUST flag (>= 1 flow)');
      }
    },
  },
  {
    name: 'design 73: opt-in budget & profile API, trace.stats, implicitProtoKey, own-truthy key exclusion, for-in enumerable exclusions, Disjunct!== soundness, & D87 pure-ECMAScript invariants (D87)',
    async fn() {
      // 1a. Option validation for `budget` and `profile`.
      const badOpts = [
        { profile: 'yes' },
        { budget: 'fast' },
        { budget: [] },
        { budget: { timeoutMs: 0 } },
        { budget: { timeoutMs: -5 } },
        { budget: { timeoutMs: NaN } },
        { budget: { timeoutMs: Infinity } },
        { budget: { worklistSteps: 0 } },
        { budget: { worklistSteps: -1 } },
        { budget: { worklistSteps: 1.5 } },
      ];
      for (const opt of badOpts) {
        let threw = false;
        try {
          await api.analyze('const a = 1;', opt);
        } catch (err) {
          threw = err instanceof TypeError;
        }
        assert(threw, 'malformed option ' + JSON.stringify(opt) + ' must throw TypeError');
      }

      // 1b. `profile: true` populates frozen `trace.stats`, `serializeTrace` preserves it,
      //     and omitting `profile` leaves `trace.stats === null`.
      const rNoProf = await api.analyze('const x = 1; function inc(n) { return n + 1; } inc(x);', { z3: false });
      assertEqual(rNoProf.stats, null, 'trace.stats must be null when options.profile is omitted');

      const rProf = await api.analyze(`
        function inner(v) { return v + 1; }
        function outer(n) {
          let acc = 0;
          for (let i = 0; i < n; i++) acc += inner(i);
          return acc;
        }
        outer(3);
      `, { z3: false, profile: true });
      assertEqual(rProf.partial, false, 'unbudgeted profiled run must converge cleanly');
      assert(rProf.stats && typeof rProf.stats === 'object', 'trace.stats must be populated when profile: true');
      assert(Object.isFrozen(rProf.stats), 'trace.stats must be frozen');
      assert(Object.isFrozen(rProf.stats.stages), 'trace.stats.stages must be frozen');
      assert(Object.isFrozen(rProf.stats.worklist), 'trace.stats.worklist must be frozen');
      assert(Object.isFrozen(rProf.stats.hotspots), 'trace.stats.hotspots must be frozen');
      assertEqual(rProf.stats.budgetExceeded, null, 'converged run must have budgetExceeded === null');
      assert(typeof rProf.stats.durationMs === 'number' && rProf.stats.durationMs >= 0, 'durationMs must be non-negative');
      assert(rProf.stats.worklist.totalSteps >= 3, 'worklist.totalSteps must record executed steps');
      assert(rProf.stats.worklist.totalCalls >= 2, 'worklist.totalCalls must record function calls');
      assert(rProf.stats.hotspots.length >= 2, 'hotspots must list analysed functions');
      const outerHot = rProf.stats.hotspots.find(h => h.name === 'outer');
      assert(outerHot && outerHot.file === '<input>.js' && outerHot.line >= 2, 'hotspot must carry real file:line');
      const serialized = api.query.serializeTrace(rProf);
      assert(serialized.stats && serialized.stats.worklist.totalSteps === rProf.stats.worklist.totalSteps,
        'serializeTrace must preserve trace.stats');

      // 1c. `budget: { worklistSteps }` cleanly degrades to `partial: true` + `REASONS.BUDGET_EXCEEDED`.
      const rBudget = await api.analyze(`
        function step(x) { return x ? x + 1 : 0; }
        let s = 0;
        for (let i = 0; i < 20; i++) {
          s = step(s + i);
        }
        document.body.innerHTML = s ? location.hash : '';
      `, { z3: false, profile: true, budget: { worklistSteps: 2 } });
      assertEqual(rBudget.partial, true, 'exceeded worklistSteps budget must set trace.partial = true');
      const budAssumptions = rBudget.assumptions.filter(a => a.reason === api.REASONS.BUDGET_EXCEEDED);
      assert(budAssumptions.length >= 1, 'exceeded budget must raise REASONS.BUDGET_EXCEEDED');
      assertEqual(budAssumptions[0].severity, 'soundness', 'BUDGET_EXCEEDED must have soundness severity');
      assert(budAssumptions[0].location && budAssumptions[0].location.file, 'BUDGET_EXCEEDED must record a location');
      assert(rBudget.stats && rBudget.stats.budgetExceeded, 'profiled budget run must populate stats.budgetExceeded');
      assertEqual(rBudget.stats.budgetExceeded.kind, 'worklist-steps', 'stats.budgetExceeded.kind must be worklist-steps');
      assertEqual(rBudget.stats.budgetExceeded.limit, 2, 'stats.budgetExceeded.limit must equal 2');
      assert(rBudget.stats.budgetExceeded.observed >= 2, 'stats.budgetExceeded.observed must be >= limit');

      // 2. Closed built-in `in` (`evalObjectHasKey`) precision & mutated-prototype / Promise instance soundness.
      const rClosedInSafe = await api.analyze(`
        const h = location.hash;
        if ('notAProp' in Promise || 'notAProp' in Object.create) {
          document.body.innerHTML = h;
        }
      `, { z3: false });
      assertEqual(rClosedInSafe.taintFlows.length, 0,
        'non-existent property on untouched closed built-in Promise / Object.create must prune branch');

      const closedInMutCases = [
        ['mutated Promise static prop', `Promise.notAProp = 1; const h = location.hash; if ('notAProp' in Promise) document.body.innerHTML = h;`],
        ['mutated Function.prototype', `Function.prototype.notAProp = 1; const h = location.hash; if ('notAProp' in Promise) document.body.innerHTML = h;`],
        ['mutated Object.create prop', `Object.create.notAProp = 1; const h = location.hash; if ('notAProp' in Object.create) document.body.innerHTML = h;`],
        ['Promise.resolve(1) with Promise.prototype prop', `Promise.prototype.notAProp = 1; const p = Promise.resolve(1); const h = location.hash; if ('notAProp' in p) document.body.innerHTML = h;`],
        ['Promise.resolve(1) inherits then', `const p = Promise.resolve(1); const h = location.hash; if ('then' in p) document.body.innerHTML = h;`],
      ];
      for (const [label, src] of closedInMutCases) {
        const rm = await api.analyze(src, { z3: false });
        assert(rm.taintFlows.length >= 1, label + ' must remain reachable for `in` (>= 1 flow)');
      }

      // 3. Empty-accumulator length correlation & object-flag correlation.
      const rAccLenSafe = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'ok';
        const v = new URLSearchParams(location.search).get('v') || 'x';
        const errs = [];
        if (k === '__proto__' || k === 'constructor' || k === 'prototype') errs.push('bad');
        const dst = {};
        if (errs.length === 0) {
          dst[k] = dst[k] || {};
          dst[k].polluted = v;
        }
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `, { z3: false });
      assertEqual(rAccLenSafe.taintFlows.length, 0, 'errs.length === 0 guard must preserve !__proto__/!constructor/!prototype');

      const rFlagSafe = await api.analyze(`
        const q = new URLSearchParams(location.search);
        const obj = { flag: false };
        const t = {};
        if (q.get('m') === '1') {
          obj.flag = true;
          t.banner = q.get('v') || '';
        }
        if (!obj.flag) document.getElementById('out').innerHTML = t.banner || '';
      `, { z3: false });
      assertEqual(rFlagSafe.taintFlows.length, 0, 'contradictory obj.flag vs !obj.flag branch must not leak taint');

      const rFlagVuln = await api.analyze(`
        const q = new URLSearchParams(location.search);
        const obj = { flag: false };
        const t = {};
        if (q.get('m') === '1') {
          obj.flag = true;
          t.banner = q.get('v') || '';
        }
        document.getElementById('out').innerHTML = t.banner || '';
      `, { z3: false });
      assertEqual(rFlagVuln.taintFlows.length, 1, 'unguarded read after obj.flag write must report 1 flow');

      // 4. Nested short-circuit predicate, detached `Array.isArray`, `notArray`, & `jsonDecoded` Array.constructor.
      const rDetachedIsArr = await api.analyze(`
        const isArr = Array.isArray;
        const raw = JSON.parse(new URLSearchParams(location.search).get('d') || '{}');
        if (isArr(raw) && raw.constructor !== Array) {
          document.body.innerHTML = raw[0] || '';
        }
      `, { z3: false });
      assertEqual(rDetachedIsArr.taintFlows.length, 0,
        'detached Array.isArray + jsonDecoded Array.constructor must prove raw.constructor === Array');

      const rMutArrCtor = await api.analyze(`
        Array.prototype.constructor = function Fake() {};
        const isArr = Array.isArray;
        const raw = JSON.parse(new URLSearchParams(location.search).get('d') || '[]');
        if (isArr(raw) && raw.constructor !== Array) {
          document.body.innerHTML = raw[0] || '';
        }
      `, { z3: false });
      assert(rMutArrCtor.taintFlows.length >= 1,
        'mutating Array.prototype.constructor must invalidate jsonDecoded Array.constructor equality');

      // 5. `_opaqueMetaMutated` precision vs soundness.
      const rMetaBenign = await api.analyze(`
        const fn = function() {};
        Object.defineProperty(fn, 'tag', { value: 1 });
        const raw = JSON.parse(new URLSearchParams(location.search).get('d') || '{}');
        if (Object.prototype.toString.call(raw) === '[object Date]') {
          document.body.innerHTML = String(raw);
        }
      `, { z3: false });
      assertEqual(rMetaBenign.taintFlows.length, 0,
        'Object.defineProperty on unrelated function must not disable jsonDecoded toStringTag pruning');

      const rMetaMutated = await api.analyze(`
        const raw = JSON.parse(new URLSearchParams(location.search).get('d') || '{}');
        if (raw && typeof raw === 'object') {
          raw[Symbol.toStringTag] = 'Date';
          if (Object.prototype.toString.call(raw) === '[object Date]') {
            document.body.innerHTML = String(raw.x || '');
          }
        }
      `, { z3: false });
      assert(rMetaMutated.taintFlows.length >= 1,
        'writing Symbol.toStringTag on a JSON object must invalidate jsonDecoded toStringTag pruning');

      // 6. ECMA-262 §14.7.5.6 `for..in` enumerable key exclusions & adversarial soundness.
      const rForInSafe = await api.analyze(`
        function merge(dst, src) {
          for (var k in src) {
            if (k === '__proto__' || k === 'constructor' || k === 'prototype') continue;
            var sv = src[k];
            if (sv && typeof sv === 'object' && dst[k] && typeof dst[k] === 'object') {
              merge(dst[k], sv);
            } else {
              dst[k] = sv;
            }
          }
          return dst;
        }
        const payload = JSON.parse(new URLSearchParams(location.search).get('cfg') || '{}');
        merge({}, payload);
        document.getElementById('out').innerHTML = ({}).banner || '';
      `, { z3: false });
      assertEqual(rForInSafe.taintFlows.length, 0, 'guarded for..in deep merge must prove 0 prototype-pollution flows');

      const advForInCases = [
        ['Object.defineProperty enumerable __proto__', `
          const v = new URLSearchParams(location.search).get('v') || 'x';
          const o = {};
          Object.defineProperty(o, '__proto__', { value: Object.prototype, enumerable: true, writable: true, configurable: true });
          for (const k in o) { o[k].banner = v; }
          document.getElementById('out').innerHTML = ({}).banner || '';
        `],
        ['delete inside for..in', `
          const v = new URLSearchParams(location.search).get('v') || 'x';
          const k0 = new URLSearchParams(location.search).get('k') || 'a';
          const o = {};
          Object.defineProperty(o, k0, { value: 1, enumerable: true, configurable: true });
          for (const k in o) {
            delete o[k];
            if (o[k]) o[k].banner = v;
          }
          document.getElementById('out').innerHTML = ({}).banner || '';
        `],
      ];
      for (const [label, src] of advForInCases) {
        const ra = await api.analyze(src, { z3: false });
        assert(ra.taintFlows.length >= 1, 'adversarial for..in (' + label + ') MUST flag (>= 1 flow)');
      }

      // 7. ECMA-262 §13.3.2 / §7.1.2 `refineKeyNotInheritedSpecial` own definite truthy keys & negative soundness.
      const rTruthyTableSafe = await api.analyze(`
        const blocked = Object.create(null);
        blocked.__proto__ = true;
        blocked.constructor = true;
        blocked.prototype = true;
        const payload = JSON.parse(new URLSearchParams(location.search).get('cfg') || '{}');
        const dst = {};
        for (const k of Object.keys(payload)) {
          if (blocked[k]) continue;
          const prev = dst[k];
          if (prev && typeof prev === 'object') prev.banner = payload[k];
        }
        document.getElementById('out').innerHTML = ({}).banner || '';
      `, { z3: false });
      assertEqual(rTruthyTableSafe.taintFlows.length, 0,
        'Object.create(null) truthy blocklist table must prove 0 PP flows');

      const rTruthyTableFalse = await api.analyze(`
        const blocked = { __proto__: true, constructor: false, prototype: true };
        const payload = JSON.parse(new URLSearchParams(location.search).get('cfg') || '{}');
        const dst = {};
        for (const k of Object.keys(payload)) {
          if (blocked[k]) continue;
          const prev = dst[k];
          if (prev && prev.prototype) prev.prototype.banner = payload[k];
        }
        document.getElementById('out').innerHTML = ({}).banner || '';
      `, { z3: false });
      assert(rTruthyTableFalse.taintFlows.length >= 1,
        'blocklist table with constructor: false MUST still flag prototype pollution');

      // 8. ECMA-262 §10.1.8 `implicitProtoKey` retrospective narrowing (smart-extend pattern) & adversarial soundness.
      const rRetroSafe = await api.analyze(`
        function notKeysMerge(dst, src, blockedList) {
          const skip = {};
          for (let i = 0; i < blockedList.length; i++) skip[blockedList[i]] = true;
          for (const k in src) {
            const dstVal = dst[k];
            const srcVal = src[k];
            if (skip[k]) continue;
            if (dstVal && typeof dstVal === 'object' && srcVal && typeof srcVal === 'object') {
              notKeysMerge(dstVal, srcVal, blockedList);
            } else {
              dst[k] = srcVal;
            }
          }
          return dst;
        }
        const payload = JSON.parse(new URLSearchParams(location.search).get('cfg') || '{}');
        const merged = notKeysMerge({}, payload, ['__proto__', 'constructor', 'prototype']);
        document.getElementById('safe').innerHTML = ({}).banner || '';
        document.getElementById('direct').innerHTML = merged.banner || '';
      `, { z3: false });
      assertEqual(rRetroSafe.taintFlows.length, 1,
        'retrospective notKeys guard must prove ({}).banner safe and flag merged.banner (1 flow)');

      const advRetroCases = [
        ['own field holding Object.prototype', `
          const payload = JSON.parse(new URLSearchParams(location.search).get('cfg') || '{}');
          const skip = { __proto__: true, constructor: true, prototype: true };
          const dst = { normal: Object.prototype };
          for (const k in payload) {
            const dstVal = dst[k];
            if (skip[k]) continue;
            if (dstVal && typeof dstVal === 'object') dstVal.banner = payload[k];
          }
          document.getElementById('out').innerHTML = ({}).banner || '';
        `],
        ['stateful object key toString bypassing retrospective guard', `
          const v = new URLSearchParams(location.search).get('v') || 'x';
          let c = 0;
          const k = { toString() { return c++ === 0 ? '__proto__' : 'ok'; } };
          const dst = {};
          const dstVal = dst[k];
          if (String(k) !== '__proto__' && dstVal && typeof dstVal === 'object') {
            dstVal.banner = v;
          }
          document.getElementById('out').innerHTML = ({}).banner || '';
        `],
      ];
      for (const [label, src] of advRetroCases) {
        const ra = await api.analyze(src, { z3: false });
        assert(ra.taintFlows.length >= 1, 'adversarial implicitProtoKey (' + label + ') MUST flag (>= 1 flow)');
      }

      // 9. `operators.js` `Disjunct([sym, const]) !== '__proto__'` soundness (must NOT collapse to F[true]).
      const rDisjNeqSound = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const k = qs.get('k') || 'a';
        const x = qs.get('x') || '';
        try {
          if (k === '__proto__') throw new Error('blocked');
        } catch (e) {
          document.getElementById('out').innerHTML = x;
        }
      `, { z3: false });
      assertEqual(rDisjNeqSound.taintFlows.length, 1,
        'Disjunct([sym, const]) !== "__proto__" must not collapse to true and prune catch branch');

      // 10. `Opaque(Number)` relational narrowing + `refinedProps` invalidation on mutation.
      const rRefinedPropMut = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const cfg = JSON.parse(qs.get('cfg') || '{}');
        if (cfg && typeof cfg === 'object' && cfg.safe === true) {
          cfg.safe = false;
          if (cfg.safe !== true) {
            document.getElementById('out').innerHTML = qs.get('x') || '';
          }
        }
      `, { z3: false });
      assertEqual(rRefinedPropMut.taintFlows.length, 1,
        'mutating a refined property on an Opaque object must invalidate stale refinedProps');
    },
  },
  {
    name: 'design 74: flow.via prototype-pollution provenance, executable PP PoC synthesis, createAnalyzer({ cacheModules }), dom-convert multi-HTML/same-line reuse, & modular analyzer presets (D88)',
    async fn() {
      const fs = require('fs');
      const path = require('path');
      const vm = require('vm');
      const taintReport = require('../consumers/taint-report.js');
      const domConvert = require('../consumers/dom-convert.js');

      // 1. Engine `flow.via` contract: empty array on non-PP flows, exact
      //    frozen `ViaStep` records on PP flows, builtin transform preservation,
      //    inline HTML location remapping, and `serializeTrace` round-trip.
      const rDirect = await api.analyze(`
        document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rDirect.taintFlows.length, 1, 'direct flow emitted');
      assert(Array.isArray(rDirect.taintFlows[0].via), 'flow.via must always be an array');
      assertEqual(rDirect.taintFlows[0].via.length, 0, 'non-PP flow must have empty flow.via');
      assert(Object.isFrozen(rDirect.taintFlows[0].via), 'flow.via must be frozen');

      // Builtin transforms (`.trim()`, `[x].join('')`) & `Object.defineProperty` / `Object.assign` PP provenance.
      const rTransformVia = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const target = ({})[qs.get('k')];
        if (target && typeof target === 'object') {
          Object.defineProperty(target, 'banner', { value: qs.get('v'), enumerable: true });
        }
        const cfg = {};
        document.body.innerHTML = [String(cfg.banner || '').trim()].join('');
      `, { z3: false });
      assertEqual(rTransformVia.taintFlows.length, 1, 'defineProperty PP flow through trim+join');
      assert(rTransformVia.taintFlows[0].via.length >= 1, 'defineProperty PP flow must carry flow.via');
      assertEqual(rTransformVia.taintFlows[0].via[0].kind, 'prototype-pollution', 'via kind');
      assertEqual(rTransformVia.taintFlows[0].via[0].target, 'Object.prototype', 'via target');
      assertEqual(rTransformVia.taintFlows[0].via[0].property, 'banner', 'via property');
      assert(Object.isFrozen(rTransformVia.taintFlows[0].via[0]), 'via step must be frozen');

      // Inline HTML script location remapping on `flow.via[].writeLoc` & `readLoc` + serializeTrace round-trip.
      const rHtmlVia = await api.analyze({
        'page.html': [
          '<!doctype html><html><body>',
          '<div id="out"></div>',
          '<script>',
          'function merge(d, s) {',
          '  for (const k in s) {',
          '    if (typeof s[k] === "object" && s[k] !== null) { if (!d[k]) d[k] = {}; merge(d[k], s[k]); }',
          '    else { d[k] = s[k]; }',
          '  }',
          '}',
          'merge({}, JSON.parse(new URLSearchParams(location.search).get("cfg") || "{}"));',
          'const cfg = {};',
          'document.getElementById("out").innerHTML = cfg.banner || "";',
          '</script></body></html>',
        ].join('\n'),
      }, { z3: false });
      assertEqual(rHtmlVia.taintFlows.length, 1, 'inline HTML PP flow');
      assert(rHtmlVia.taintFlows[0].via.length >= 1, 'inline HTML PP flow has via');
      // Earlier hops (inherited keys enumerated by for-in over the JSON source,
      // ECMA-262 §14.7.5.9) may precede the sink-adjacent `banner` read step.
      const htmlBannerStep = rHtmlVia.taintFlows[0].via.find((s) => s.property === 'banner');
      assert(htmlBannerStep, 'inline HTML PP flow has a banner via step');
      for (const s of rHtmlVia.taintFlows[0].via) {
        assertEqual(s.writeLoc.file, 'page.html', 'every via writeLoc remapped to HTML file');
        assertEqual(s.readLoc.file, 'page.html', 'every via readLoc remapped to HTML file');
      }
      assert(htmlBannerStep.writeLoc.line >= 6, 'writeLoc line remapped into HTML');
      assertEqual(htmlBannerStep.readLoc.line, 12, 'readLoc line remapped to line 12');
      const serRoundTrip = JSON.parse(JSON.stringify(api.query.serializeTrace(rHtmlVia)));
      assert(serRoundTrip.taintFlows[0].via.some((s) => s.property === 'banner'), 'serializeTrace preserves flow.via');
      assert(api.query.value.INTERNAL_VALUE_KEYS.has('_via'), '_via stripped from ValueViews');
      assert(api.query.value.INTERNAL_VALUE_KEYS.has('_protoPath'), '_protoPath stripped from ValueViews');
      assert(api.query.value.INTERNAL_VALUE_KEYS.has('_keySourceSym'), '_keySourceSym stripped from ValueViews');

      // 2. Real Node.js execution verification of synthesized prototype-pollution PoCs
      //    across 5 distinct patterns (cleaning Object.prototype in finally!).
      try {
        // 2a. Deep merge (__proto__)
        const repMerge = await taintReport.analyze(`
          function merge(dst, src) {
            for (const k in src) {
              if (typeof src[k] === 'object' && src[k] !== null) {
                if (!dst[k]) dst[k] = {};
                merge(dst[k], src[k]);
              } else { dst[k] = src[k]; }
            }
          }
          const qs = new URLSearchParams(location.search);
          merge({}, JSON.parse(qs.get('cfg') || '{}'));
          const cfg = {};
          document.body.innerHTML = cfg.banner || '';
        `);
        assertEqual(repMerge.flows.length, 1, 'deep-merge flow');
        const pocMerge = repMerge.flows[0].poc;
        assert(pocMerge.exploitUrl, 'deep-merge PoC must emit exploitUrl');
        assert(pocMerge.reproducer.includes('// Via: prototype-pollution:'), 'reproducer includes Via comment');
        assert(taintReport.render(repMerge).includes('via prototype-pollution:'), 'render includes via line');
        const mergeExec = (dst, src) => {
          for (const k in src) {
            if (typeof src[k] === 'object' && src[k] !== null) {
              if (!dst[k]) dst[k] = {};
              mergeExec(dst[k], src[k]);
            } else { dst[k] = src[k]; }
          }
        };
        mergeExec({}, JSON.parse(new URL(pocMerge.exploitUrl).searchParams.get('cfg')));
        assertEqual(({}).banner, pocMerge.payload, 'deep-merge PoC must actually pollute Object.prototype.banner');
        delete Object.prototype.banner;

        // 2b. __proto__ blocked -> constructor.prototype bypass
        const repCtor = await taintReport.analyze(`
          function merge(dst, src) {
            for (const k in src) {
              if (k === '__proto__') continue;
              if (typeof src[k] === 'object' && src[k] !== null) {
                if (!dst[k]) dst[k] = {};
                merge(dst[k], src[k]);
              } else { dst[k] = src[k]; }
            }
          }
          const qs = new URLSearchParams(location.search);
          merge({}, JSON.parse(qs.get('cfg') || '{}'));
          const cfg = {};
          document.body.innerHTML = cfg.banner || '';
        `);
        assertEqual(repCtor.flows.length, 1, 'ctor bypass flow');
        const pocCtor = repCtor.flows[0].poc;
        const mergeCtorExec = (dst, src) => {
          for (const k in src) {
            if (k === '__proto__') continue;
            if (typeof src[k] === 'object' && src[k] !== null) {
              if (!dst[k]) dst[k] = {};
              mergeCtorExec(dst[k], src[k]);
            } else { dst[k] = src[k]; }
          }
        };
        mergeCtorExec({}, JSON.parse(new URL(pocCtor.exploitUrl).searchParams.get('cfg')));
        assertEqual(({}).banner, pocCtor.payload, 'constructor.prototype bypass PoC must pollute Object.prototype.banner');
        delete Object.prototype.banner;

        // 2c. Dot-path setter (separate path + val params)
        const repDot = await taintReport.analyze(`
          function setPath(obj, p, val) {
            const parts = p.split('.');
            let cur = obj;
            for (let i = 0; i < parts.length - 1; i++) {
              if (!cur[parts[i]]) cur[parts[i]] = {};
              cur = cur[parts[i]];
            }
            cur[parts[parts.length - 1]] = val;
          }
          const qs = new URLSearchParams(location.search);
          setPath({}, qs.get('path'), qs.get('val'));
          const cfg = {};
          document.body.innerHTML = cfg.polluted || '';
        `);
        const pocDot = repDot.flows[0].poc;
        const uDot = new URL(pocDot.exploitUrl);
        const setPathExec = (obj, p, val) => {
          const parts = p.split('.');
          let cur = obj;
          for (let i = 0; i < parts.length - 1; i++) {
            if (!cur[parts[i]]) cur[parts[i]] = {};
            cur = cur[parts[i]];
          }
          cur[parts[parts.length - 1]] = val;
        };
        setPathExec({}, uDot.searchParams.get('path'), uDot.searchParams.get('val'));
        assertEqual(({}).polluted, pocDot.payload, 'dot-path PoC must pollute Object.prototype.polluted');
        delete Object.prototype.polluted;

        // 2d. Guarded postMessage deep merge (preserves concrete sibling guard + own __proto__)
        const repMsg = await taintReport.analyze(`
          function merge(dst, src) {
            for (const k in src) {
              if (typeof src[k] === 'object' && src[k] !== null) {
                if (!dst[k]) dst[k] = {};
                merge(dst[k], src[k]);
              } else { dst[k] = src[k]; }
            }
          }
          window.addEventListener('message', (ev) => {
            const msg = ev.data;
            if (msg && msg.mode === 'apply') {
              merge({}, msg.data);
              const cfg = {};
              document.body.innerHTML = cfg.banner || '';
            }
          });
        `);
        const pocMsg = repMsg.flows[0].poc;
        const msgVal = pocMsg.bindings.postMessage;
        assertEqual(msgVal.mode, 'apply', 'guarded postMessage PoC preserves concrete mode guard');
        // Both `{"__proto__": {...}}` and `{"constructor": {"prototype": {...}}}`
        // pollute through this merge (`dst.constructor` is `Object`, truthy);
        // which one is synthesised depends on via-step order. Execution below
        // is the ground truth.
        const msgOwnProto = Object.prototype.hasOwnProperty.call(msgVal.data, '__proto__');
        const msgCtorProto = !!(Object.prototype.hasOwnProperty.call(msgVal.data, 'constructor') &&
          msgVal.data.constructor && Object.prototype.hasOwnProperty.call(msgVal.data.constructor, 'prototype'));
        assert(msgOwnProto || msgCtorProto, 'postMessage data carries own __proto__ or constructor.prototype');
        if (msgOwnProto) {
          assert(pocMsg.reproducer.includes('JSON.parse('), 'postMessage reproducer wraps own __proto__ in JSON.parse');
        }
        mergeExec({}, msgVal.data);
        assertEqual(({}).banner, pocMsg.payload, 'guarded postMessage PoC must pollute Object.prototype.banner');
        delete Object.prototype.banner;

        // 2e. JSON Pointer (.split('/').slice(1) -> leading '/')
        const repPtr = await taintReport.analyze(`
          function applyOp(obj, pointer, val) {
            const parts = pointer.split('/').slice(1);
            let cur = obj;
            for (let i = 0; i < parts.length - 1; i++) {
              if (!cur[parts[i]]) cur[parts[i]] = {};
              cur = cur[parts[i]];
            }
            cur[parts[parts.length - 1]] = val;
          }
          const qs = new URLSearchParams(location.search);
          applyOp({}, qs.get('op'), qs.get('val'));
          const cfg = {};
          document.body.innerHTML = cfg.banner || '';
        `);
        const pocPtr = repPtr.flows[0].poc;
        const uPtr = new URL(pocPtr.exploitUrl);
        // Both `obj.__proto__` (Annex B accessor) and `obj.constructor.prototype`
        // (§20.1.3.1 + §20.1.2.19) reach Object.prototype from `{}`; the leading
        // '/' consumed by `.slice(1)` must be present either way and the
        // execution below proves the chosen path pollutes.
        assert(['/__proto__/banner', '/constructor/prototype/banner'].includes(uPtr.searchParams.get('op')),
          'slice(1) pointer path includes leading / (got ' + uPtr.searchParams.get('op') + ')');
        const applyOpExec = (obj, ptr, val) => {
          const parts = ptr.split('/').slice(1);
          let cur = obj;
          for (let i = 0; i < parts.length - 1; i++) {
            if (!cur[parts[i]]) cur[parts[i]] = {};
            cur = cur[parts[i]];
          }
          cur[parts[parts.length - 1]] = val;
        };
        applyOpExec({}, uPtr.searchParams.get('op'), uPtr.searchParams.get('val'));
        assertEqual(({}).banner, pocPtr.payload, 'JSON Pointer PoC must pollute Object.prototype.banner');
        delete Object.prototype.banner;
      } finally {
        delete Object.prototype.banner;
        delete Object.prototype.polluted;
      }

      // 3. `createAnalyzer({ cacheModules: true })`: option validation, IR module +
      //    external-fetch caching, concurrency safety, cross-run isolation, and resetCache().
      let threwCacheOpt = false;
      try { api.createAnalyzer({ cacheModules: 'yes' }); }
      catch (e) { threwCacheOpt = e instanceof TypeError; }
      assert(threwCacheOpt, 'non-boolean cacheModules must throw TypeError');

      let extFetchCalls = 0;
      const mockFetch = async (url) => {
        extFetchCalls++;
        return {
          ok: true,
          status: 200,
          url,
          headers: { get: () => 'application/javascript' },
          text: async () => 'export function wrap(s) { return "<b>" + s + "</b>"; }',
        };
      };
      const cachedAnalyzer = api.createAnalyzer({
        cacheModules: true,
        profile: true,
        z3: false,
        fetchExternal: { fetch: mockFetch },
      });
      const cachedSrc = `
        import { wrap } from "https://cdn.example.test/wrap.mjs";
        document.body.innerHTML = wrap(location.hash);
      `;
      const ct1 = await cachedAnalyzer.analyze(cachedSrc);
      assertEqual(extFetchCalls, 1, '1st call fetches external module once');
      assertEqual(ct1.taintFlows.length, 1, '1st call finds flow');
      assertEqual(ct1.stats.cache.moduleMisses, 1, '1st call module miss');
      assertEqual(ct1.stats.cache.moduleHits, 0, '1st call 0 module hits');
      assertEqual(ct1.stats.cache.externalMisses, 1, '1st call external miss');
      assertEqual(ct1.stats.cache.externalHits, 0, '1st call 0 external hits');
      assert(Object.isFrozen(ct1.stats.cache), 'trace.stats.cache must be frozen');

      const ct2 = await cachedAnalyzer.analyze(cachedSrc);
      assertEqual(extFetchCalls, 1, '2nd call reuses cached external module without re-fetching');
      assertEqual(ct2.taintFlows.length, 1, '2nd call finds identical flow');
      assertEqual(ct2.stats.cache.moduleHits, 1, '2nd call hits IR module cache');
      assertEqual(ct2.stats.cache.moduleMisses, 0, '2nd call 0 module misses');
      assertEqual(ct2.stats.cache.externalHits, 1, '2nd call hits external fetch cache');
      assertEqual(ct2.stats.cache.externalMisses, 0, '2nd call 0 external misses');

      // Concurrent calls must not collide on per-run summary caches.
      const [concA, concB] = await Promise.all([
        cachedAnalyzer.analyze(cachedSrc),
        cachedAnalyzer.analyze(cachedSrc),
      ]);
      assertEqual(concA.taintFlows.length, 1, 'concurrent call A finds flow');
      assertEqual(concB.taintFlows.length, 1, 'concurrent call B finds flow');
      assertEqual(extFetchCalls, 1, 'concurrent calls share external cache');

      // resetCache() invalidates both IR module & external caches.
      cachedAnalyzer.resetCache();
      const ct3 = await cachedAnalyzer.analyze(cachedSrc);
      assertEqual(extFetchCalls, 2, 'after resetCache(), external module is fetched again');
      assertEqual(ct3.stats.cache.moduleMisses, 1, 'after resetCache(), module misses again');
      assertEqual(ct3.stats.cache.externalMisses, 1, 'after resetCache(), external misses again');
      cachedAnalyzer.release();

      // 4. `dom-convert` multi-HTML + same-line multiple `<script>` trace reuse.
      const multiProj = {
        'index.html': '<!doctype html><body><div id="a"></div><script>const m="<b>A</b>";</script><script>document.getElementById("a").innerHTML=m;</script></body>',
        'about.html': '<!doctype html><body><div id="b"></div><script>document.getElementById("b").innerHTML="<i>B</i>";</script></body>',
      };
      const multiTrace = await api.analyze(multiProj, { z3: false });
      const multiConv = await domConvert.convertProjectDetailed(multiProj, { trace: multiTrace });
      assert(Object.entries(multiConv.files).some(([k, v]) => k.startsWith('index') && k.endsWith('.js') && v.includes('createElement')),
        'same-line second <script> in index.html converted via trace reuse');
      assert(Object.entries(multiConv.files).some(([k, v]) => k.startsWith('about') && k.endsWith('.js') && v.includes('createElement')),
        'second HTML page about.html converted via trace reuse');

      // 5. Modular `analyzer/presets/*` registry, exact 241-demo HTML parity,
      //    searchable preset UI, compact `monaco-init.js`, and M22 compliance.
      const repoRoot = path.resolve(__dirname, '../..');
      const indexHtml = fs.readFileSync(path.join(repoRoot, 'analyzer/index.html'), 'utf8');
      const monacoSrc = fs.readFileSync(path.join(repoRoot, 'analyzer/monaco-init.js'), 'utf8');
      const extPresetSrc = fs.readFileSync(path.join(repoRoot, 'analyzer/presets/external.js'), 'utf8');
      const insPresetSrc = fs.readFileSync(path.join(repoRoot, 'analyzer/presets/insecure.js'), 'utf8');
      const idxPresetSrc = fs.readFileSync(path.join(repoRoot, 'analyzer/presets/index.js'), 'utf8');

      assert(indexHtml.includes('id="presetSearch"'), 'index.html includes #presetSearch filter input');
      assert(indexHtml.includes('src="presets/external.js"'), 'index.html loads presets/external.js');
      assert(indexHtml.includes('src="presets/insecure.js"'), 'index.html loads presets/insecure.js');
      assert(indexHtml.includes('src="presets/index.js"'), 'index.html loads presets/index.js');
      assert(monacoSrc.split('\n').length < 4000, 'monaco-init.js must stay compact (< 4000 lines) after preset split');
      assertEqual(monacoSrc.match(/\b(?:container|modalBody|el|div|panel)\w*\.innerHTML\s*=/g), null,
        'monaco-init.js must maintain zero M22 innerHTML assignments');

      const sb = { window: {} };
      sb.globalThis = sb.window;
      vm.runInNewContext(extPresetSrc, sb, { filename: 'external.js' });
      vm.runInNewContext(insPresetSrc, sb, { filename: 'insecure.js' });
      vm.runInNewContext(idxPresetSrc, sb, { filename: 'index.js' });
      const bStart = monacoSrc.indexOf('var DEMO_PRESETS = {');
      const bEnd = monacoSrc.indexOf('\n    var editor =', bStart);
      const builtinMap = vm.runInNewContext(
        '(function(){ var defaultInput = ""; ' + monacoSrc.slice(bStart, bEnd) + ' return DEMO_PRESETS; })()'
      );
      const allJsKeys = new Set([
        ...Object.keys(builtinMap),
        ...Object.keys(sb.window.SAN_CDN_PRESETS),
      ]);
      const selectM = indexHtml.match(/<select id="demoPreset"[^>]*>([\s\S]*?)<\/select>/);
      assert(selectM, 'locate #demoPreset select in index.html');
      const htmlKeys = new Set(Array.from(selectM[1].matchAll(/<option value="([^"]+)"/g)).map(m => m[1]));
      assertEqual(allJsKeys.size, htmlKeys.size, 'exact preset count parity between HTML and JS registries');
      for (const hk of htmlKeys) {
        assert(allJsKeys.has(hk), 'HTML preset option `' + hk + '` must exist in JS registry');
      }
      assert(allJsKeys.size >= 247, 'expected at least 247 curated demos, got ' + allJsKeys.size);
    },
  },
  {
    name: 'design 75: in must-presence, Proxy instanceof, immutable Object.prototype, fnCell [[Prototype]] & dynamic index, opaque-JSON dynIdx & invalidations, multi-typeNames soundness, JSON-array key-coercion PoC synthesis, & expanded trace.stats',
    fn: async () => {
      const taintReport = require('../consumers/taint-report.js');
      const cspDerive = require('../consumers/csp-derive.js');
      const fetchTrace = require('../consumers/fetch-trace.js');
      const domConvert = require('../consumers/dom-convert.js');

      // 1. `in` operator must-presence vs absent/deleted control
      const rInMust = await api.analyze(`
        const o = { ok: 1 };
        if (!('ok' in o)) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rInMust.taintFlows.length, 0, '`ok` in { ok: 1 } is definitely true (0 flows)');

      const rInMaybeDel = await api.analyze(`
        const o = { ok: 1 };
        if (Math.random() > 0.5) delete o.ok;
        if (!('ok' in o)) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rInMaybeDel.taintFlows.length >= 1, 'conditionally deleted property may fail `in` (>= 1 flow)');

      // 2. Proxy `instanceof` -> unknown (neither branch pruned)
      const rProxyInstTrue = await api.analyze(`
        const p = new Proxy({}, { getPrototypeOf() { return Array.prototype; } });
        if (p instanceof Array) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rProxyInstTrue.taintFlows.length >= 1, 'Proxy instanceof Array true branch must stay reachable');

      const rProxyInstFalse = await api.analyze(`
        const p = new Proxy([], { getPrototypeOf() { return null; } });
        if (!(p instanceof Array)) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rProxyInstFalse.taintFlows.length >= 1, 'Proxy instanceof Array false branch must stay reachable');

      // 3. ECMA-262 §10.4.7.1 immutable Object.prototype exotic object
      const rImmSetProtoThrows = await api.analyze(`
        let caught = false;
        try { Object.setPrototypeOf(Object.prototype, {}); } catch (e) { caught = true; }
        if (!caught) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rImmSetProtoThrows.taintFlows.length, 0,
        'Object.setPrototypeOf(Object.prototype, {}) must throw TypeError');

      const rImmDunderThrows = await api.analyze(`
        'use strict';
        let caught = false;
        try { Object.prototype.__proto__ = {}; } catch (e) { caught = true; }
        if (!caught) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rImmDunderThrows.taintFlows.length, 0,
        'strict Object.prototype.__proto__ = {} must throw TypeError');

      const rImmReflectFalse = await api.analyze(`
        const ok = Reflect.setPrototypeOf(Object.prototype, {});
        if (ok) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rImmReflectFalse.taintFlows.length, 0,
        'Reflect.setPrototypeOf(Object.prototype, {}) must return false');

      const rImmReflectNull = await api.analyze(`
        const ok = Reflect.setPrototypeOf(Object.prototype, null);
        if (!ok) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rImmReflectNull.taintFlows.length, 0,
        'Reflect.setPrototypeOf(Object.prototype, null) must return true');

      // 4. Intrinsic-proto dynIdx invalidation on setPrototypeOf & weak-update preservation
      const rSetProtoInval = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'x';
        const custom = { evil: location.hash };
        const a = [1, 2];
        if (typeof a[k] === 'number') {
          Object.setPrototypeOf(a, custom);
          document.body.innerHTML = a[k];
        }
      `, { z3: false });
      assert(rSetProtoInval.taintFlows.length >= 1,
        'Object.setPrototypeOf must invalidate intrinsic-proto dynIdx refinement');

      const rWeakSetProto = await api.analyze(`
        const o = {};
        if (Math.random() > 0.5) Object.setPrototypeOf(o, { safe: 1 });
        Object.prototype.x = location.hash;
        document.body.innerHTML = o.x || '';
      `, { z3: false });
      assert(rWeakSetProto.taintFlows.length >= 1,
        'conditional Object.setPrototypeOf weak update must still inherit Object.prototype');

      // 5. Function object (CLOSURE / boundCall) fnCell [[Prototype]] & dynamic index semantics
      const fnProtoCases = [
        ['fn-setproto-static', `
          function F() {}
          Object.setPrototypeOf(F, { secret: location.hash });
          document.body.innerHTML = F.secret;
        `, 1],
        ['fn-setproto-dyn', `
          function F() {}
          const k = new URLSearchParams(location.search).get('k') || 'secret';
          Object.setPrototypeOf(F, { secret: location.hash });
          document.body.innerHTML = F[k];
        `, 1],
        ['fn-reflect-setproto', `
          function F() {}
          Reflect.setPrototypeOf(F, { secret: location.hash });
          document.body.innerHTML = F.secret;
        `, 1],
        ['fn-dunder-proto-set', `
          function F() {}
          F.__proto__ = { secret: location.hash };
          document.body.innerHTML = F.secret;
        `, 1],
        ['fn-dyn-proto-set', `
          function F() {}
          const k = new URLSearchParams(location.search).get('k') || '__proto__';
          F[k] = { secret: location.hash };
          document.body.innerHTML = F.secret;
        `, 1],
        ['fn-own-dyn-read-write', `
          function F() {}
          const k = new URLSearchParams(location.search).get('k') || 'x';
          F[k] = location.hash;
          document.body.innerHTML = F[k];
        `, 1],
        ['fn-getproto-isprotoof', `
          function F() {}
          const p = { tag: 1 };
          Object.setPrototypeOf(F, p);
          if (Object.getPrototypeOf(F) !== p || !p.isPrototypeOf(F)) {
            document.body.innerHTML = location.hash;
          }
        `, 0],
        ['fn-nullproto-no-call', `
          function F() {}
          Object.setPrototypeOf(F, null);
          if (F.call !== undefined) document.body.innerHTML = location.hash;
        `, 0],
        ['bound-setproto', `
          function F() {}
          const B = F.bind(null);
          Object.setPrototypeOf(B, { secret: location.hash });
          document.body.innerHTML = B.secret;
        `, 1],
      ];
      for (const [label, src, expectMin] of fnProtoCases) {
        const res = await api.analyze(src, { z3: false });
        if (expectMin === 0) {
          assertEqual(res.taintFlows.length, 0, label + ' expected 0 flows');
        } else {
          assert(res.taintFlows.length >= expectMin, label + ' expected >= ' + expectMin + ' flows');
        }
      }

      // 6. Array.prototype.length exclusion & defineOwnOnly getter control
      const rArrLenClean = await api.analyze(`
        const a = ['a', 'b'];
        const k = new URLSearchParams(location.search).get('k') || '0';
        if (typeof a[k] === 'string') {
          if (a[k] === 2) document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rArrLenClean.taintFlows.length, 0,
        'typeof a[k] === "string" must exclude numeric Array.length on re-read');

      const rGetterAdv = await api.analyze(`
        const o = {};
        let n = 0;
        Object.defineProperty(o, 'x', { get() { return n++ === 0 ? 'safe' : location.hash; } });
        const k = new URLSearchParams(location.search).get('k') || 'x';
        if (typeof o[k] === 'string' && o[k] === 'safe') {
          document.body.innerHTML = o[k];
        }
      `, { z3: false });
      assert(rGetterAdv.taintFlows.length >= 1,
        'stateful getter on object must defeat dynIdx re-read caching (>= 1 flow)');

      // 7. JSON typeof narrowing + opaque-JSON dynIdx re-read & all 5 invalidation controls
      const rJsonDynNarrow = await api.analyze(`
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const o = {};
        if (typeof j[k] !== 'object' && typeof j[k] !== 'function') {
          o[k] = j[k];
        }
        if (Object.getPrototypeOf(o) !== Object.prototype) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rJsonDynNarrow.taintFlows.length, 0,
        'typeof j[k] !== "object" narrowing must prove o[k] = j[k] writes a primitive (0 flows)');

      const jsonInvalidationCases = [
        ['noguard', `
          const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
          const k = new URLSearchParams(location.search).get('k') || 'a';
          const o = {};
          o[k] = j[k];
          if (Object.getPrototypeOf(o) !== Object.prototype) document.body.innerHTML = location.hash;
        `],
        ['call-between', `
          const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
          const k = new URLSearchParams(location.search).get('k') || 'a';
          const o = {};
          function mutate() { j[k] = {}; }
          if (typeof j[k] !== 'object') {
            mutate();
            o[k] = j[k];
          }
          if (Object.getPrototypeOf(o) !== Object.prototype) document.body.innerHTML = location.hash;
        `],
        ['write-between', `
          const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
          const k = new URLSearchParams(location.search).get('k') || 'a';
          const o = {};
          if (typeof j[k] !== 'object') {
            j[k] = {};
            o[k] = j[k];
          }
          if (Object.getPrototypeOf(o) !== Object.prototype) document.body.innerHTML = location.hash;
        `],
        ['assign-between', `
          const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
          const k = new URLSearchParams(location.search).get('k') || 'a';
          const o = {};
          if (typeof j[k] !== 'object') {
            Object.assign(j, { [k]: {} });
            o[k] = j[k];
          }
          if (Object.getPrototypeOf(o) !== Object.prototype) document.body.innerHTML = location.hash;
        `],
        ['defineProperty-getter-between', `
          const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
          const k = new URLSearchParams(location.search).get('k') || 'a';
          const o = {};
          if (typeof j[k] !== 'object') {
            Object.defineProperty(j, k, { get() { return {}; } });
            o[k] = j[k];
          }
          if (Object.getPrototypeOf(o) !== Object.prototype) document.body.innerHTML = location.hash;
        `],
        ['proxy-between', `
          const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
          const k = new URLSearchParams(location.search).get('k') || 'a';
          const o = {};
          const p = new Proxy({}, { set() { j[k] = {}; return true; } });
          if (typeof j[k] !== 'object') {
            p.x = 1;
            o[k] = j[k];
          }
          if (Object.getPrototypeOf(o) !== Object.prototype) document.body.innerHTML = location.hash;
        `],
      ];
      for (const [label, src] of jsonInvalidationCases) {
        const res = await api.analyze(src, { z3: false });
        assert(res.taintFlows.length >= 1,
          'opaque-JSON dynIdx invalidation control `' + label + '` must flag (>= 1 flow)');
      }

      // 8. Multi-typeNames soundness: untyped O:? absorbing O:String via loop widening
      //    must NOT refine typeof x === 'object' to BOTTOM.
      const rMultiTypeSound = await api.analyze(`
        let x = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        for (let i = 0; i < 4; i++) {
          if (Math.random() > 0.5) x = location.hash;
        }
        if (typeof x === 'object' && x !== null) {
          document.body.innerHTML = x.banner || '';
        }
      `, { z3: false });
      assert(rMultiTypeSound.taintFlows.length >= 1,
        'untyped Opaque absorbing O:String in loop must keep typeof === "object" reachable');

      // 9. Function-target Object.defineProperty does not poison JSON closure,
      //    while a potentially-JSON target still soundly flags.
      const rFnDefPropClean = await api.analyze(`
        function helper() {}
        Object.defineProperty(helper, 'toString', { value: () => 'helper' });
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const o = {};
        if (typeof j[k] !== 'object' && typeof j[k] !== 'function') o[k] = j[k];
        if (Object.getPrototypeOf(o) !== Object.prototype) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rFnDefPropClean.taintFlows.length, 0,
        'Object.defineProperty on a Function must not poison JSON closure');

      const rJsonDefPropTarget = await api.analyze(`
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const t = Math.random() > 0.5 ? (function(){}) : j;
        Object.defineProperty(t, k, { value: { polluted: location.hash } });
        const o = {};
        o[k] = j[k];
        if (Object.getPrototypeOf(o) !== Object.prototype) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rJsonDefPropTarget.taintFlows.length >= 1,
        'Object.defineProperty on Disjunct(Function, JSON) must still flag');

      // 10. JSON-array key-path PoC synthesis (Case 1b + keyCoercedNonString)
      const rArrKeyPoc = await taintReport.analyze({
        'index.html': `<!doctype html><body><div id="out"></div><script>
          const qs = new URLSearchParams(location.search);
          const keys = JSON.parse(qs.get('path') || '[]');
          const val = qs.get('val') || '';
          let cur = {};
          for (let i = 0; i < keys.length - 1; i++) {
            const seg = keys[i];
            if (seg === '__proto__' || seg === 'constructor' || seg === 'prototype') throw new Error('blocked');
            cur = cur[seg];
          }
          cur[keys[keys.length - 1]] = val;
          const probe = {};
          document.getElementById('out').innerHTML = probe.banner || '';
        </script></body>`,
      }, { contextUrl: 'https://example.com/', z3: true });
      assert(rArrKeyPoc.flows.length >= 1, 'array-key coercion bypass must be flagged');
      const arrPoc = rArrKeyPoc.flows[0].poc;
      assert(arrPoc && arrPoc.verdict === 'synthesised', 'array-key bypass PoC must be synthesised');
      assert(arrPoc.bindings && typeof arrPoc.bindings['url:path'] === 'string' && arrPoc.bindings['url:path'].includes('["__proto__"]'),
        'array-key bypass PoC must wrap guarded segment in nested array, got: ' + JSON.stringify(arrPoc && arrPoc.bindings));

      // 11. Expanded trace.stats & budget/profile forwarding across all 4 consumers
      const miniHtml = `<!doctype html><body><div id="out"></div><script>
        function id(x) { return x; }
        document.getElementById('out').innerHTML = id(location.hash);
        fetch('/api/ping');
      </script></body>`;
      const trProf = await api.analyze({ 'index.html': miniHtml }, { z3: false, profile: true });
      assert(trProf.stats && Object.isFrozen(trProf.stats), 'trace.stats must be frozen');
      assertEqual(typeof trProf.stats.worklist.summaryMisses, 'number', 'summaryMisses reported');
      assert(trProf.stats.worklist.summaryMissReasons && Object.isFrozen(trProf.stats.worklist.summaryMissReasons), 'summaryMissReasons frozen');
      assert(trProf.stats.worklist.summaryStoreSkips && Object.isFrozen(trProf.stats.worklist.summaryStoreSkips), 'summaryStoreSkips frozen');
      assert(Array.isArray(trProf.stats.worklist.recFixpoints), 'recFixpoints array');
      assertEqual(typeof trProf.stats.worklist.maxDisjunctWidth, 'number', 'maxDisjunctWidth reported');
      assert(Array.isArray(trProf.stats.hotBlocks), 'hotBlocks array');
      assert(Array.isArray(trProf.stats.opaqueCalls), 'opaqueCalls array');
      assert(Array.isArray(trProf.stats.precisionEvents), 'precisionEvents array');
      assert(trProf.stats.assumptionsByReason && Object.isFrozen(trProf.stats.assumptionsByReason), 'assumptionsByReason frozen');

      // Forward budget + profile through all 4 consumers without throwing
      const rep4 = await taintReport.analyze({ 'index.html': miniHtml }, { z3: false, profile: true, includeTrace: true, budget: { timeoutMs: 10000 } });
      assert(rep4.trace && rep4.trace.stats, 'taint-report forwards profile + budget');
      const csp4 = await cspDerive.derive({ 'index.html': miniHtml }, { profile: true, budget: { timeoutMs: 10000 } });
      assert(csp4 && Array.isArray(csp4['default-src']) && Array.isArray(csp4['connect-src']), 'csp-derive forwards profile + budget');
      const ft4 = await fetchTrace.trace({ 'index.html': miniHtml }, { profile: true, budget: { timeoutMs: 10000 } });
      assert(Array.isArray(ft4) && ft4.length >= 1, 'fetch-trace forwards profile + budget');
      const dc4 = await domConvert.convertProjectDetailed({ 'index.html': miniHtml }, { profile: true, budget: { timeoutMs: 10000 } });
      assert(dc4 && dc4.files, 'dom-convert forwards profile + budget');

      // 12. Object.setPrototypeOf(..., null) instanceof soundness on Function & Array
      const rFnNullInst = await api.analyze(`
        function F() {}
        Object.setPrototypeOf(F, null);
        if (!(F instanceof Function)) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rFnNullInst.taintFlows.length >= 1,
        'Function with null [[Prototype]] is not instanceof Function (>= 1 flow)');
      const rArrNullInst = await api.analyze(`
        const a = [];
        Object.setPrototypeOf(a, null);
        if (!(a instanceof Array)) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rArrNullInst.taintFlows.length >= 1,
        'Array with null [[Prototype]] is not instanceof Array (>= 1 flow)');
    },
  },
  {
    name: 'design 76: LiveSlotFrame snapshot & ctor cache soundness, exactNoOpFlowReplay, falsy formula & jsonOrProto narrowing, dead fresh-local reclamation & zero-delta canonicalization, TypedArray/Map/Set intrinsics, epoch/cyclic-fp memoization, transitive __proto__ dynIdx, !sub:* indexOf/includes->split, transitive capture recursion, & builtin fixpoint budgets (D90)',
    async fn() {
      const api = require('../src/index.js');
      const D = require('../src/domain.js');

      // 1. LiveSlotFrame snapshot soundness in both regular calls and constructor calls
      const rCtorLiveSlot = await api.analyze(`
        let msg = 'safe';
        function Box() { this.val = msg; }
        const a = new Box();
        document.body.innerHTML = a.val;
        msg = location.hash;
        const b = new Box();
        document.body.innerHTML = b.val;
      `, { z3: false });
      assertEqual(rCtorLiveSlot.partial, false, 'ctor live-slot test must complete');
      assert(rCtorLiveSlot.taintFlows.length >= 1,
        'constructor summary cache MUST invalidate when captured live slot mutates (>= 1 flow)');

      const rFnLiveSlot = await api.analyze(`
        let cur = 'safe';
        function readCur() { return cur; }
        document.body.innerHTML = readCur();
        cur = location.hash;
        document.body.innerHTML = readCur();
      `, { z3: false });
      assert(rFnLiveSlot.taintFlows.length >= 1,
        'function summary cache MUST invalidate when captured live slot mutates (>= 1 flow)');

      const rFnLiveSlotSafe = await api.analyze(`
        let cur = 'safe';
        function readCur() { return cur; }
        document.body.innerHTML = readCur();
        document.body.innerHTML = readCur();
      `, { z3: false });
      assertEqual(rFnLiveSlotSafe.taintFlows.length, 0,
        'untainted live-slot helper called twice must remain 0 flows');

      // 2. exactNoOpFlowReplay soundness across distinct sinks & recursive rollback
      const rNoOpReplay = await api.analyze(`
        function render(x) { document.body.innerHTML = x; }
        const q = new URLSearchParams(location.search);
        const a = q.get('a') || '';
        const b = q.get('b') || '';
        render(a);
        render(a);
        render(b);
      `, { z3: false });
      assert(rNoOpReplay.taintFlows.length >= 1,
        'exactNoOpFlowReplay must preserve flows from distinct inputs (>= 1)');
      const srcParams = new Set();
      for (const f of rNoOpReplay.taintFlows) {
        for (const s of (f.source || [])) if (s.queryParam) srcParams.add(s.queryParam);
      }
      assert(srcParams.has('a') && srcParams.has('b'),
        'exactNoOpFlowReplay must preserve both ?a and ?b provenance, got: ' + JSON.stringify([...srcParams]));

      // 3. ECMA-262 §7.1.2 / §13.5.3 / §25.5.1 falsy formula-bearing opaque & jsonOrProto typeof !== 'object'
      const rFalsyFormulaSafe = await api.analyze(`
        const x = new URLSearchParams(location.search).get('q');
        if (!x) {
          document.body.innerHTML = x || '';
        }
      `, { z3: false });
      assertEqual(rFalsyFormulaSafe.taintFlows.length, 0,
        'falsy formula-bearing URLSearchParams.get() can only be null or "" (0 flows)');

      const rFalsyFormulaPos = await api.analyze(`
        const x = new URLSearchParams(location.search).get('q');
        if (x) {
          document.body.innerHTML = x;
        }
      `, { z3: false });
      assert(rFalsyFormulaPos.taintFlows.length >= 1,
        'truthy formula-bearing URLSearchParams.get() must still flag (>= 1 flow)');

      // 4. Dead frame-local Arguments & fresh-local reclamation + zero-delta canonicalization + escape soundness
      const rZeroDeltaReuse = await api.analyze(`
        function pureWithLocals(x) {
          const tmp = { a: x, b: arguments.length };
          return tmp.b > 0 ? 'ok' : 'no';
        }
        const r1 = pureWithLocals(1);
        const r2 = pureWithLocals(1);
        document.body.innerHTML = r1 + r2;
      `, { z3: false, profile: true });
      assertEqual(rZeroDeltaReuse.taintFlows.length, 0, 'pure helper with local temp & arguments must stay 0 flows');
      assert(rZeroDeltaReuse.stats && rZeroDeltaReuse.stats.worklist.summaryHits >= 1,
        'zero-delta overlay canonicalization must allow summary cache hit on 2nd call (>= 1 hit)');

      const rEscapeThrow = await api.analyze(`
        function failWithLocal() {
          const box = { msg: location.hash };
          throw box;
        }
        try { failWithLocal(); } catch (e) { document.body.innerHTML = e.msg; }
      `, { z3: false });
      assert(rEscapeThrow.taintFlows.length >= 1,
        'fresh-local cell escaping via thrown exception must NOT be reclaimed (>= 1 flow)');

      const rEscapeProtoSibling = await api.analyze(`
        function makeSub() {
          function Sub() {}
          Sub.prototype.read = function() { return location.hash; };
          return Sub;
        }
        const S = makeSub();
        document.body.innerHTML = new S().read();
      `, { z3: false });
      assert(rEscapeProtoSibling.taintFlows.length >= 1,
        'returned constructor closure implicit :proto sibling cell must NOT be reclaimed (>= 1 flow)');

      const rEscapeCallback = await api.analyze(`
        function makeReader() {
          const secret = { v: location.hash };
          return function() { return secret.v; };
        }
        const fn = makeReader();
        document.body.innerHTML = fn();
      `, { z3: false });
      assert(rEscapeCallback.taintFlows.length >= 1,
        'fresh-local cell captured by returned closure must NOT be reclaimed (>= 1 flow)');

      const rVoidLazyFnCell = await api.analyze(`
        function attach(target, k, fn) { Object.defineProperty(target, k, { value: fn }); }
        function Ctor(el) { this.el = el; }
        attach(Ctor.prototype, 'render', function(h) { this.el.innerHTML = h; });
        attach(Ctor, 'make', function(el) { return new Ctor(el); });
        Ctor.make(document.body).render(location.hash);
      `, { z3: false });
      assert(rVoidLazyFnCell.taintFlows.length >= 1,
        'void helper lazily materializing caller-supplied fnCell/:proto MUST keep it live on exit (>= 1 flow)');

      // 5. ECMA-262 §10.4.5.11 / §10.4.5.15 / §23-24 TypedArray, ArrayBuffer, DataView, Map, Set
      const rTypedArraySem = await api.analyze(`
        const ab = new ArrayBuffer(4);
        const u8 = new Uint8Array(ab);
        const dv = new DataView(ab);
        const m = new Map();
        const s = new Set();
        // Prototype getter-only intrinsic props are NOT own property names:
        const u8Keys = Object.getOwnPropertyNames(u8);
        if (u8Keys.includes('length') || u8Keys.includes('byteLength') || u8Keys.includes('buffer')) {
          document.body.innerHTML = location.hash;
        }
        if (Object.getOwnPropertyNames(m).includes('size') || Object.getOwnPropertyNames(s).includes('size')) {
          document.body.innerHTML = location.hash;
        }
        // Ordinary [[Set]] on getter-only intrinsic props must not overwrite them:
        try { u8.length = location.hash; } catch (e) {}
        try { ab.byteLength = location.hash; } catch (e) {}
        try { dv.byteOffset = location.hash; } catch (e) {}
        try { m.size = location.hash; } catch (e) {}
        const dynLen = 'length';
        try { u8[dynLen] = location.hash; } catch (e) {}
        document.body.innerHTML = String(u8.length) + String(ab.byteLength) + String(dv.byteOffset) + String(m.size);
        // IntegerIndexedElementSet coerces numeric-index writes to uint8 number:
        u8[0] = location.hash;
        const idx = location.search ? 0 : 1;
        u8[idx] = { x: location.hash };
        if (typeof u8[0] !== 'number' || typeof u8[1] !== 'number') {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rTypedArraySem.partial, false, 'TypedArray/Map/Set semantics test must complete');
      assertEqual(rTypedArraySem.taintFlows.length, 0,
        'TypedArray/ArrayBuffer/DataView/Map/Set own-key exclusion, getter-only write protection, and IntegerIndexedElementSet coercion must prove 0 flows');

      // 6. Epoch memoization invalidation on prototype tampering & cyclic-root valueFingerprint determinism
      const rEpochTamper = await api.analyze(`
        function runMap(arr) { return arr.map(function(x) { return x; })[0]; }
        const a = runMap(['safe']);
        document.body.innerHTML = a;
        Array.prototype.map = function() { return [location.hash]; };
        const b = runMap(['safe']);
        document.body.innerHTML = b;
      `, { z3: false });
      assert(rEpochTamper.taintFlows.length >= 1,
        'tampering Array.prototype.map between calls must invalidate memoized epoch cache (>= 1 flow)');

      const cycA = { kind: D.V.CLOSURE, functionId: 'F_cycA', captures: [] };
      const cycB = { kind: D.V.CLOSURE, functionId: 'F_cycB', captures: [{ slotKey: 'sA', value: cycA }] };
      cycA.captures.push({ slotKey: 'sB', value: cycB });
      Object.freeze(cycA.captures);
      Object.freeze(cycB.captures);
      Object.freeze(cycA);
      Object.freeze(cycB);
      const fp1 = D.valueFingerprint(cycA, false);
      const fp2 = D.valueFingerprint(cycA, false);
      assertEqual(fp1, fp2, 'cyclic-root valueFingerprint memoization must return identical fingerprint');
      const fpNoAsm1 = D.valueFingerprint(cycA, true);
      const fpNoAsm2 = D.valueFingerprint(cycA, true);
      assertEqual(fpNoAsm1, fpNoAsm2, 'cyclic-root valueFingerprint (noAsm) must return identical fingerprint');

      // 7. ECMA-262 §B.2.2.1 transitive isPlainObjectInheritingObjProto + adversarial own-__proto__ soundness
      const rReduceWriteReadSafe = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const path = qs.get('path') || 'a.b';
        const val = qs.get('val') || '';
        function step(r, t) {
          return r && t && r.hasOwnProperty(t) ? r[t] : (r[t] = {}, r[t]);
        }
        const parts = path.split('.');
        const x = parts.slice(0, parts.length - 1).reduce(step, {});
        x[parts.slice(parts.length - 1)] = val;
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assertEqual(rReduceWriteReadSafe.taintFlows.length, 0,
        'reduce((r,t) => r.hasOwnProperty(t) ? r[t] : (r[t] = {}, r[t]), {}) cannot pollute Object.prototype (0 flows)');

      const rAdvShadowBefore = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const t = qs.get('t') || 'a';
        const val = qs.get('val') || '';
        const v = {};
        Object.defineProperty(v, '__proto__', { value: val });
        const r = {};
        r[t] = v;
        document.body.innerHTML = r[t];
      `, { z3: false });
      assert(rAdvShadowBefore.taintFlows.length >= 1,
        'own __proto__ data property defined on writeVal before r[t] = v shadows getter on r[t] (>= 1 flow)');

      const rAdvShadowAfter = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const t = qs.get('t') || 'a';
        const val = qs.get('val') || '';
        const v = {};
        const r = {};
        r[t] = v;
        Object.defineProperty(v, '__proto__', { value: val });
        document.body.innerHTML = r[t];
      `, { z3: false });
      assert(rAdvShadowAfter.taintFlows.length >= 1,
        'mutating writeVal with own __proto__ AFTER r[t] = v must invalidate dynIdx (>= 1 flow)');

      // 8. ECMA-262 §22.1.3.7/8/9 !sub:* substring-exclusion via indexOf/includes -> split + adversarial controls
      const rSubExclSafe = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const p = qs.get('p') || 'a.b';
        const v = qs.get('v') || '';
        if (p.indexOf('__proto__') !== -1 || p.includes('constructor') || p.indexOf('prototype') >= 0) throw new Error('blocked');
        let cur = {};
        const parts = p.split('.');
        for (let i = 0; i < parts.length - 1; i++) {
          if (!cur[parts[i]]) cur[parts[i]] = {};
          cur = cur[parts[i]];
        }
        cur[parts[parts.length - 1]] = v;
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assertEqual(rSubExclSafe.taintFlows.length, 0,
        'indexOf/includes guards on all 3 special keys propagate !sub:* through split() (0 flows)');

      const rSubExclPartialAdv = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const p = qs.get('p') || 'a.b';
        const v = qs.get('v') || '';
        if (p.indexOf('__proto__') !== -1) throw new Error('blocked');
        let cur = {};
        const parts = p.split('.');
        for (let i = 0; i < parts.length - 1; i++) {
          if (!cur[parts[i]]) cur[parts[i]] = {};
          cur = cur[parts[i]];
        }
        cur[parts[parts.length - 1]] = v;
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assert(rSubExclPartialAdv.taintFlows.length >= 1,
        'guarding only indexOf("__proto__") must still catch constructor.prototype pollution (>= 1 flow)');

      const rSubExclOffsetAdv = await api.analyze(`
        const qs = new URLSearchParams(location.search);
        const p = qs.get('p') || 'a.b';
        const v = qs.get('v') || '';
        if (p.indexOf('__proto__', 1) !== -1 || p.includes('constructor', 1) || p.indexOf('prototype', 1) !== -1) throw new Error('blocked');
        let cur = {};
        const parts = p.split('.');
        for (let i = 0; i < parts.length - 1; i++) {
          if (!cur[parts[i]]) cur[parts[i]] = {};
          cur = cur[parts[i]];
        }
        cur[parts[parts.length - 1]] = v;
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assert(rSubExclOffsetAdv.taintFlows.length >= 1,
        'indexOf/includes with non-zero fromIndex offset must NOT exclude index-0 "__proto__" (>= 1 flow)');

      // 9. Transitive closure-capture intrinsic detection in recursionFrame (wrap -> f -> n)
      const rTransCapRec = await api.analyze(`
        const cfg = JSON.parse(new URLSearchParams(location.search).get('cfg') || '{}');
        function merge(n, src) {
          if (n === undefined || (typeof n !== 'object' && typeof n !== 'function')) return src;
          function f(c, l) {
            const y = n[l];
            const b = merge(y, c);
            n[l] = b;
          }
          function wrap(s) {
            const ks = Object.keys(s);
            for (let i = 0; i < ks.length; i++) f(s[ks[i]], ks[i]);
          }
          wrap(src);
          return n;
        }
        merge({}, cfg);
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assertEqual(rTransCapRec.partial, false, 'transitive closure-capture recursive merge must complete');
      assert(rTransCapRec.taintFlows.length >= 1,
        'recursive wrapper capturing inner closure capturing Object.prototype target must NOT prematurely cut off (>= 1 flow)');

      // 10. Builtin while (true) fixpoint & custom iterator checkBudget termination guarantee
      const rBudgetForEach = await api.analyze(`
        const arr = (location.hash || 'a.b').split('.');
        let acc = {};
        arr.forEach(function(seg) {
          if (acc[seg] === undefined) acc[seg] = {};
          acc = acc[seg];
        });
        document.body.innerHTML = acc.x || '';
      `, { z3: false, profile: true, budget: { worklistSteps: 8 } });
      assertEqual(rBudgetForEach.partial, true,
        'tight worklistSteps budget on Array.prototype.forEach fixpoint must cleanly return partial=true');
      assert(rBudgetForEach.stats && rBudgetForEach.stats.budgetExceeded && rBudgetForEach.stats.budgetExceeded.kind === 'worklist-steps',
        'budgetExceeded must report worklist-steps cleanly');

      const rBudgetIter = await api.analyze(`
        const it = {
          n: 0,
          [Symbol.iterator]() { return this; },
          next() { this.n++; return { value: location.hash, done: false }; }
        };
        let s = '';
        for (const x of it) s += x;
        document.body.innerHTML = s;
      `, { z3: false, profile: true, budget: { worklistSteps: 10 } });
      assertEqual(rBudgetIter.partial, true,
        'tight worklistSteps budget on infinite custom iterator must cleanly return partial=true');
    },
  },
  {
    name: 'design 77: D91 anonymous-fn keepDeadRegs, summary ctxSideEffects replay, unknown-length Array mutators, Object.getOwnPropertySymbols, typeof < "u", jsonDecoded forWrite/escaped-cell soundness, lattice widening, & iterative regex VM',
    fn: async () => {
      const D = require('../src/domain.js');
      const RX = require('../src/regex.js');

      // 1. Anonymous function keepDeadRegs + dead-reg propagation (must NOT narrow caller arg to null)
      const rAnonKeepDead = await api.analyze(`
        const kindOf = function(v) {
          if (v === void 0) return 'undefined';
          if (v === null) return 'null';
          return typeof v === 'object' ? 'object' : typeof v;
        };
        function merge(dst, src) {
          for (const k in src) {
            if (kindOf(dst[k]) === 'object' && kindOf(src[k]) === 'object') {
              merge(dst[k], src[k]);
            } else {
              dst[k] = src[k];
            }
          }
          return dst;
        }
        const cfg = JSON.parse(new URLSearchParams(location.search).get('cfg') || '{}');
        merge({}, cfg);
        const probe = {};
        if (probe.banner) document.body.innerHTML = probe.banner;
      `, { z3: false });
      assertEqual(rAnonKeepDead.partial, false, 'anonymous kindOf + recursive merge must complete');
      assert(rAnonKeepDead.taintFlows.length >= 1,
        'anonymous function keepDeadRegs + summary ctxSideEffects replay must catch Object.prototype pollution (>= 1 flow)');
      assert((rAnonKeepDead.taintFlows[0].via || []).some(v => v.target === 'Object.prototype'),
        'flow via must attribute Object.prototype pollution after recursive summary cache replay');

      // 2. Unknown-length Array.prototype.shift / pop / unshift / splice soundness & finite height
      const rShiftLoop = await api.analyze(`
        function unflat(obj) {
          const out = {};
          Object.keys(obj).forEach(function(key) {
            const parts = key.split('.');
            let k1 = parts.shift();
            let k2 = parts[0];
            let cur = out;
            for (; k2 !== void 0;) {
              if (cur[k1] == null) cur[k1] = {};
              cur = cur[k1];
              if (parts.length > 0) { k1 = parts.shift(); k2 = parts[0]; }
            }
            cur[k1] = obj[key];
          });
          return out;
        }
        unflat(JSON.parse(new URLSearchParams(location.search).get('data') || '{}'));
        const probe = {};
        if (probe.banner) document.body.innerHTML = probe.banner;
      `, { z3: false });
      assertEqual(rShiftLoop.partial, false, 'unknown-length shift() loop must complete');
      assert(rShiftLoop.taintFlows.length >= 1,
        'Array.prototype.shift() on split() must mark shifted index maybe-absent so post-loop write is reachable (>= 1 flow)');

      const rUnshiftLoop = await api.analyze(`
        const arr = ['safe'];
        for (let i = 0; i < (window.n || 0); i++) arr.unshift(location.hash);
        document.body.innerHTML = arr[1] || '';
      `, { z3: false });
      assertEqual(rUnshiftLoop.partial, false, 'unknown-length unshift() loop must terminate with finite height');
      assert(rUnshiftLoop.taintFlows.length >= 1,
        'unknown-length unshift() must fold shifted elements into meta.any so arr[1] stays tainted');

      // 3. Object.getOwnPropertySymbols (ECMA-262 §20.1.2.11)
      const rSyms = await api.analyze(`
        const j = JSON.parse(location.hash.slice(1) || '{}');
        const symsJ = Object.getOwnPropertySymbols(j);
        const symsP = Object.getOwnPropertySymbols({ a: 1 });
        const lenJ = symsJ.length;
        const lenP = symsP.length;
        let ran = false;
        for (let i = 0; i < symsJ.length; i++) ran = true;
        if (ran) document.body.innerHTML = location.search;
      `, { z3: false });
      assertEqual(rSyms.mayBe.lenJ && rSyms.mayBe.lenJ.value, 0,
        'Object.getOwnPropertySymbols on clean jsonDecoded value must have exact length 0');
      assertEqual(rSyms.mayBe.lenP && rSyms.mayBe.lenP.value, 0,
        'Object.getOwnPropertySymbols on symbol-free heap object must have exact length 0');
      assertEqual(rSyms.taintFlows.length, 0,
        'loop over Object.getOwnPropertySymbols(jsonObj) must be unreachable');

      // 4. Relational `typeof f[r] < "u"`, GlobalNumber/GlobalBoolean/GlobalBigInt ctors,
      //    jsonDecoded dynIdx forWrite + dropOpaqueDynIdx keepKey
      const rFlatGuard = await api.analyze(`
        const tagNum = Object.prototype.toString.call(Number);
        const tagBool = Object.prototype.toString.call(Boolean);
        function safeUnflat(t) {
          const j = {};
          if (Object.prototype.toString.call(t) !== '[object Object]') return t;
          Object.keys(t).forEach(function(c) {
            const n = c.split('.');
            let r = n.shift(), i = n[0], f = j;
            for (; i !== void 0;) {
              if (r === '__proto__') return;
              const m = Object.prototype.toString.call(f[r]);
              const y = m === '[object Object]' || m === '[object Array]';
              if (!y && typeof f[r] < 'u') return;
              if (f[r] == null) f[r] = {};
              f = f[r];
              if (n.length > 0) { r = n.shift(); i = n[0]; }
            }
            f[r] = safeUnflat(t[c]);
          });
          return j;
        }
        const out = safeUnflat(JSON.parse(new URLSearchParams(location.search).get('data') || '{}'));
        document.getElementById('a').innerHTML = ({}).banner || 'clean';
        document.getElementById('b').innerHTML = out.banner || '';
      `, { z3: false });
      assertEqual(rFlatGuard.mayBe.tagNum && rFlatGuard.mayBe.tagNum.value, '[object Function]',
        'Object.prototype.toString.call(Number) must resolve to [object Function]');
      assertEqual(rFlatGuard.mayBe.tagBool && rFlatGuard.mayBe.tagBool.value, '[object Function]',
        'Object.prototype.toString.call(Boolean) must resolve to [object Function]');
      assertEqual(rFlatGuard.partial, false, 'guarded safeUnflat must complete');
      assertEqual(rFlatGuard.taintFlows.length, 1,
        'guarded safeUnflat must have 0 prototype-pollution flows and 1 direct positive-control flow');
      assertEqual((rFlatGuard.taintFlows[0].via || []).length, 0,
        'sole flow in guarded safeUnflat must be direct out.banner (no Object.prototype via)');

      // 5. Soundness of JSON-escaped heap-object tracking: mutating a plain heap object
      //    AFTER storing it into a JSON.parse object must invalidate pure JSON / meta assumptions.
      const rDeferredMut = await api.analyze(`
        const o = JSON.parse(location.hash.slice(1) || '{}');
        const box = {};
        o.x = box;
        box.run = function(v) { document.body.innerHTML = v; };
        o.x.run(location.search);
      `, { z3: false });
      assert(rDeferredMut.taintFlows.length >= 1,
        'deferred function write onto heap object escaped into JSON.parse object must still emit flow');

      const rDeferredGetter = await api.analyze(`
        const o = JSON.parse(location.hash.slice(1) || '{}');
        const box = {};
        o.x = box;
        Object.defineProperty(box, 'g', { get() { return location.search; } });
        document.body.innerHTML = o.x.g;
      `, { z3: false });
      assert(rDeferredGetter.taintFlows.length >= 1,
        'deferred getter installed on heap object escaped into JSON.parse object must still emit flow');

      // 6. Lattice soundness: b <= widen(a, b) for multi-typeNames & primitive-subsuming Opaque
      const opqPrimUnion = Object.freeze(Object.assign({}, D.opaque([], null), {
        typeNames: D.freezeSet(['String', 'Number']),
      }));
      const opqStr = D.opaque([], 'String');
      const opqBool = D.opaque([], 'Boolean');
      assertEqual(D.leq(opqStr, opqPrimUnion), true, 'Opaque(String) <= Opaque(typeNames:{String,Number})');
      assertEqual(D.leq(D.concrete('a', 'string'), opqPrimUnion), true, 'Concrete(string) <= Opaque(typeNames:{String,Number})');
      assertEqual(D.leq(D.interval(0, 5), opqPrimUnion), true, 'Interval <= Opaque(typeNames:{String,Number})');
      const wPrim = D.widen(D.concrete('a', 'string'), opqPrimUnion);
      assertEqual(D.leq(opqPrimUnion, wPrim), true, 'b <= widen(Concrete(string), Opaque(String|Number))');
      assertEqual(D.leq(D.concrete('a', 'string'), wPrim), true, 'a <= widen(Concrete(string), Opaque(String|Number))');
      const wUnion = D.widen(opqPrimUnion, opqBool);
      assertEqual(D.leq(opqPrimUnion, wUnion), true, 'a <= widen(Opaque(String|Number), Opaque(Boolean))');
      assertEqual(D.leq(opqBool, wUnion), true, 'b <= widen(Opaque(String|Number), Opaque(Boolean))');

      // 7. Iterative step-bounded ECMA-262 §22.2.2 regex VM (backreference + lookahead)
      const p1 = RX.parseRegex('(a+)\\1(?=b)', '');
      const bm1 = RX.createBoundedMatcher(p1, 'aab', 10000);
      assert(bm1 && bm1.ok && bm1.matcher, 'createBoundedMatcher must compile backreference + lookahead');
      const m1 = bm1.matcher.exec('aab');
      assert(m1 && m1[0] === 'aa' && m1[1] === 'a',
        'iterative regex VM must match backreference + positive lookahead accurately');
      const p2 = RX.parseRegex('^(a+)+$', '');
      const bm2 = RX.createBoundedMatcher(p2, 'a'.repeat(30) + '!', 500);
      assert(bm2 && bm2.ok === false && bm2.exceeded === true,
        'iterative regex VM must halt cleanly with exceeded=true on pathological backtracking');
    },
  },
  {
    name: 'design 78: D92 Merkle SHA-256 valueFingerprint, FormalParameters ident-ws/code-param, Disjunct-receiver throw & ArraySetLength null-proto, Object.keys mixed/computedWriteKey soundness, nodeLiteralAffixes/execMatchPrefix/notMatchRe/charAt/sliceExcl reduced-product, & lazy-cell dead-local soundness',
    fn: async () => {
      const D = require('../src/domain.js');
      const RX = require('../src/regex.js');

      // 1. Merkle SHA-256 valueFingerprint: linear time & bounded length on 40-deep diamond closure DAG
      //    while distinguishing DAGs that differ only at the deepest leaf.
      const buildDiamond = (leafStr) => {
        let cur = D.concrete(leafStr, 'string');
        for (let i = 0; i < 40; i++) {
          cur = D.closure('F_dag_' + i, [
            Object.freeze({ name: 'a', value: cur }),
            Object.freeze({ name: 'b', value: cur }),
          ]);
        }
        return cur;
      };
      // 40-deep diamond DAG has 2^40 (~10^12) paths; completing proves O(V) memoization.
      const dagA = buildDiamond('leafA');
      const dagB = buildDiamond('leafB');
      const fpA = D.valueFingerprint(dagA);
      const fpB = D.valueFingerprint(dagB);
      assert(fpA.length <= 96 && fpB.length <= 96,
        'Merkle SHA-256 valueFingerprint must stay bounded (<= 96 chars), got ' + fpA.length);
      assert(fpA !== fpB, 'distinct leaves in 40-deep diamond closure DAG must yield distinct Merkle fingerprints');

      // 2. ECMA-262 §20.2.1.1.1 CreateDynamicFunction FormalParameters vs FunctionBody
      const rParamSafe = await api.analyze(`
        const v = new URLSearchParams(location.search).get('v') || 'data';
        if (/^[$_a-zA-Z][$\\w]*$/.test(v)) {
          const fn = new Function(v, 'return 1;');
          document.body.textContent = String(fn({}));
        }
      `, { z3: false });
      assertEqual(rParamSafe.taintFlows.length, 0,
        'identifier-guarded FormalParameters arg to new Function(v, body) must emit 0 flows');

      const rParamWsSafe = await api.analyze(`
        const v = new URLSearchParams(location.search).get('v') || 'data';
        if (/^\\s*[$_a-zA-Z][$\\w]*\\s*$/.test(v)) {
          const fn = new Function(v, 'return 1;');
          document.body.textContent = String(fn({}));
        }
      `, { z3: false });
      assertEqual(rParamWsSafe.taintFlows.length, 0,
        'whitespace-padded identifier FormalParameters arg to new Function(v, body) must emit 0 flows');

      const fnAdvCases = [
        ['single-arg-body', `
          const v = new URLSearchParams(location.search).get('v') || 'data';
          if (/^[$_a-zA-Z][$\\w]*$/.test(v)) new Function(v);
        `],
        ['last-arg-body', `
          const v = new URLSearchParams(location.search).get('v') || 'data';
          if (/^[$_a-zA-Z][$\\w]*$/.test(v)) new Function('a', v);
        `],
        ['unguarded-param', `
          const v = new URLSearchParams(location.search).get('v') || 'data';
          new Function(v, 'return 1;');
        `],
        ['concat-default-param-bypass', `
          const v = new URLSearchParams(location.search).get('v') || 'data';
          if (/^[$_a-zA-Z][$\\w]*$/.test(v)) new Function(v + '=alert(1)', 'return 1;');
        `],
      ];
      for (const [label, src] of fnAdvCases) {
        const res = await api.analyze(src, { z3: false });
        assert(res.taintFlows.length >= 1,
          'CreateDynamicFunction adversarial control `' + label + '` must still emit >= 1 flow');
      }

      // 3. ECMA-262 §13.3.6.1 Disjunct-receiver method-call throwing-variant narrowing & §10.4.2.4 ArraySetLength null-proto
      const rDisjNarrow = await api.analyze(`
        const o = Math.random() > 0.5 ? { a: 1 } : 'safe';
        const v = o.slice(0);
        if (typeof o === 'object') document.body.innerHTML = location.hash;
        document.body.textContent = v;
      `, { z3: false });
      assertEqual(rDisjNarrow.taintFlows.length, 0,
        'normal continuation after o.slice(0) on Disjunct(obj, string) must narrow out throwing obj variant');

      const rDisjTryCatch = await api.analyze(`
        const o = Math.random() > 0.5 ? { a: 1 } : 'safe';
        try {
          const v = o.slice(0);
          document.body.textContent = v;
        } catch (e) {
          if (typeof o === 'object') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rDisjTryCatch.taintFlows.length >= 1,
        'try/catch around o.slice(0) on Disjunct(obj, string) must keep catch block reachable with throwing obj variant');

      const rArrLenNullProto = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'x';
        const a = [1, 2];
        if (k !== '__proto__') {
          const v = Object.create(null);
          a[k] = v;
          if (typeof a[k] === 'number') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rArrLenNullProto.taintFlows.length, 0,
        'ArraySetLength with Object.create(null) throws TypeError so a[k] cannot read numeric length');

      const rArrLenValueOf = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'x';
        const a = [1, 2];
        if (k !== '__proto__') {
          const v = { valueOf() { return 0; } };
          a[k] = v;
          if (typeof a[k] === 'number') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rArrLenValueOf.taintFlows.length >= 1,
        'ArraySetLength with custom valueOf returning 0 can succeed on k === "length" so typeof a[k] === "number" must stay reachable');

      // 4. ECMA-262 §20.1.2.17 Object.keys mixed variants & computedWriteKey concrete soundness
      const rKeysMixedClean = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const val = new URLSearchParams(location.search).get('v') || '';
        const src = {};
        if (k !== '__proto__' && k !== 'constructor' && k !== 'prototype') src[k] = val;
        const pick = Math.random() > 0.5 ? src : (Math.random() > 0.5 ? 'hi' : (Math.random() > 0.5 ? true : Object));
        const out = {};
        const ks = Object.keys(pick);
        for (let i = 0; i < ks.length; i++) {
          const kk = ks[i];
          if (typeof pick === 'object' && pick !== null) out[kk] = pick[kk];
        }
        document.getElementById('a').innerHTML = ({}).banner || 'clean';
        document.getElementById('b').innerHTML = out.banner || '';
      `, { z3: false });
      assertEqual(rKeysMixedClean.taintFlows.length, 1,
        'Object.keys over mixed guarded Object/String/boolean/ObjectCtor must emit 0 PP FPs + 1 direct flow');
      assertEqual((rKeysMixedClean.taintFlows[0].via || []).length, 0,
        'sole flow from mixed guarded Object.keys must be direct out.banner');

      const rKeysConcCwk = await api.analyze(`
        const val = new URLSearchParams(location.search).get('v') || '';
        const src = {};
        const ck = Math.random() > 0.5 ? 'constructor' : 'safe';
        src[ck] = { prototype: { banner: val } };
        const dst = {};
        const ks = Object.keys(src);
        for (let i = 0; i < ks.length; i++) {
          const kk = ks[i];
          if (dst[kk] && src[kk] && src[kk].prototype) dst[kk].prototype.banner = src[kk].prototype.banner;
        }
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assert(rKeysConcCwk.taintFlows.length >= 1,
        'Object.keys when computedWriteKey includes Concrete/OneOf "constructor" MUST NOT falsely claim !constructor');

      // 5. RX.nodeLiteralAffixes + execMatchPrefix + notMatchRe + charAt + sliceExcl round-trip & controls
      const pBrk = RX.parseRegex('(\\[[^[\\]]*])', '');
      const affBrk = RX.nodeLiteralAffixes(pBrk.ast, pBrk.flags);
      assertEqual(affBrk.prefix, '[', 'nodeLiteralAffixes must extract literal prefix "["');
      assertEqual(affBrk.suffix, ']', 'nodeLiteralAffixes must extract literal suffix "]"');

      const pCi = RX.parseRegex('(\\[a])', 'i');
      const affCi = RX.nodeLiteralAffixes(pCi.ast, pCi.flags);
      assertEqual(affCi.prefix, '[', 'case-insensitive prefix keeps case-invariant "[" and stops before "a"');
      assertEqual(affCi.suffix, ']', 'case-insensitive suffix keeps case-invariant "]" and stops before "a"');

      const rBracketSafe = await api.analyze(`
        const r = new URLSearchParams(location.search).get('k') || 'a';
        const val = new URLSearchParams(location.search).get('v') || '';
        const re1 = /(\\[[^[\\]]*])/;
        const reG = /(\\[[^[\\]]*])/g;
        const m0 = re1.exec(r);
        const head = m0 ? r.slice(0, m0.index) : r;
        const parts = [];
        if (head) {
          if (Object.prototype.hasOwnProperty.call(Object.prototype, head)) return;
          parts.push(head);
        }
        let m;
        while ((m = reG.exec(r)) !== null) {
          if (Object.prototype.hasOwnProperty.call(Object.prototype, m[1].slice(1, -1))) return;
          parts.push(m[1]);
        }
        if (m) parts.push('[' + r.slice(m.index) + ']');
        let cur = val;
        for (let i = parts.length - 1; i >= 0; --i) {
          const l = parts[i];
          const o = l.charAt(0) === '[' && l.charAt(l.length - 1) === ']' ? l.slice(1, -1) : l;
          const obj = {};
          if (o !== '__proto__') obj[o] = cur;
          cur = obj;
        }
        const merged = {};
        if (typeof cur === 'object' && cur !== null) {
          const ks = Object.keys(cur);
          for (let j = 0; j < ks.length; j++) {
            const kk = ks[j];
            if (Object.prototype.hasOwnProperty.call(merged, kk)) merged[kk] = cur[kk];
            else merged[kk] = cur[kk];
          }
        }
        document.getElementById('a').innerHTML = ({}).banner || 'clean';
        document.getElementById('b').innerHTML = merged.banner || '';
      `, { z3: false });
      assertEqual(rBracketSafe.partial, false, 'guarded bracket parser must complete');
      assertEqual(rBracketSafe.taintFlows.length, 1,
        'guarded bracket parser must emit 0 PP FPs and 1 direct flow');
      assertEqual((rBracketSafe.taintFlows[0].via || []).length, 0,
        'sole flow in guarded bracket parser must be direct merged.banner');

      const rBracketVuln = await api.analyze(`
        const r = new URLSearchParams(location.search).get('k') || 'a';
        const val = new URLSearchParams(location.search).get('v') || '';
        const reG = /(\\[[^[\\]]*])/g;
        const parts = [];
        let m;
        while ((m = reG.exec(r)) !== null) parts.push(m[1]);
        let dst = {};
        for (let i = 0; i < parts.length; i++) {
          const l = parts[i];
          const o = l.charAt(0) === '[' && l.charAt(l.length - 1) === ']' ? l.slice(1, -1) : l;
          if (i === parts.length - 1) dst[o] = val;
          else dst = dst[o] || (dst[o] = {});
        }
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assert(rBracketVuln.taintFlows.length >= 1,
        'unguarded bracket parser without hasOwnProperty guard MUST still flag prototype pollution');

      // 6. Reduced-product lattice soundness for sliceExcl & notMatchRe
      const vNmr = Object.freeze(Object.assign({}, D.opaque([], 'String'), {
        strPattern: Object.freeze({ prefix: '[', suffix: ']' }),
        notMatchRe: Object.freeze({ source: '(\\[[^[\\]]*])', flags: '' }),
      }));
      const vSe = Object.freeze(Object.assign({}, D.opaque([], 'String'), {
        strPattern: Object.freeze({ prefix: '[', suffix: ']' }),
        sliceExcl: Object.freeze({ p: 1, q: 1, keys: D.freezeSet(['__proto__', 'constructor']) }),
      }));
      const cBad = D.concrete('[constructor]', 'string');
      const cGood = D.concrete('[foo]', 'string');
      assertEqual(D.leq(vNmr, vNmr), true, 'notMatchRe reflexivity');
      assertEqual(D.leq(vSe, vSe), true, 'sliceExcl reflexivity');
      assertEqual(D.leq(cBad, vNmr), false, 'Concrete("[constructor]") must NOT be <= Opaque(notMatchRe)');
      assertEqual(D.leq(cBad, vSe), false, 'Concrete("[constructor]") must NOT be <= Opaque(sliceExcl(constructor))');
      assertEqual(D.leq(cGood, vSe), true, 'Concrete("[foo]") <= Opaque(sliceExcl(constructor))');
      const jNs = D.join(vNmr, vSe);
      assertEqual(D.leq(vNmr, jNs), true, 'vNmr <= join(vNmr, vSe)');
      assertEqual(D.leq(vSe, jNs), true, 'vSe <= join(vNmr, vSe)');
      const wNs = D.widen(jNs, D.concrete('plain', 'string'));
      assertEqual(D.leq(vNmr, wNs), true, 'vNmr <= widen(join(vNmr, vSe), "plain")');
      assertEqual(D.leq(vSe, wNs), true, 'vSe <= widen(join(vNmr, vSe), "plain")');
      const collapsedOpq = wNs.kind === D.V.DISJUNCT
        ? wNs.variants.find(v => v && v.kind === D.V.OPAQUE)
        : wNs;
      assert(collapsedOpq && collapsedOpq.sliceExcl &&
          collapsedOpq.sliceExcl.keys.has('constructor') && collapsedOpq.sliceExcl.keys.has('__proto__'),
        'widen(join(vNmr, vSe), "plain") reduced-product must collapse vNmr+vSe while preserving sliceExcl(__proto__, constructor)');

      // 7. Dead-local reclamation lazy-cell soundness (pre-call object holding closure whose .prototype is mutated inside callee)
      const rLazyProto = await api.analyze(`
        function Box(el) { this.el = el; }
        const holder = { Ctor: Box };
        function attach(h) {
          h.Ctor.prototype.render = function(v) { this.el.innerHTML = v; };
        }
        attach(holder);
        new Box(document.body).render(location.hash);
      `, { z3: false });
      assert(rLazyProto.taintFlows.length >= 1,
        'dead-local reclamation must preserve lazily-materialized Ctor.prototype mutated via unmodified holder cell');

      // 8. Pure zero-trap predicates (Array.isArray) preserve opaque dynIdx across reads,
      //    while spread arguments invoking [Symbol.iterator] still soundly invalidate it.
      const rIsArrayKeepDyn = await api.analyze(`
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const r = Math.random() > 0.5 ? Object.create(null) : j;
        if (k !== '__proto__' && Object.prototype.hasOwnProperty.call(r, k)) {
          if (!Array.isArray(r[k])) {
            const box = [r[k]];
            if (typeof box[0] === 'function') document.body.innerHTML = location.hash;
          }
        }
      `, { z3: false });
      assertEqual(rIsArrayKeepDyn.taintFlows.length, 0,
        'Array.isArray(r[k]) must not drop hasOwnProperty dynIdx covering jsonDecoded receiver');

      const rSpreadInval = await api.analyze(`
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const evilIter = { [Symbol.iterator]() { j[k] = function() {}; return { next() { return { done: true }; } }; } };
        if (k !== '__proto__' && Object.prototype.hasOwnProperty.call(j, k)) {
          Array.isArray(...evilIter);
          if (typeof j[k] === 'function') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rSpreadInval.taintFlows.length >= 1,
        'Array.isArray(...evilIter) with spread iterator mutating j[k] MUST still invalidate dynIdx');
    },
  },
  {
    name: 'design 79: Wave D93 method-tamper, :proto own keys, dead-local/throws, dynIdx summary reuse, capture-slot intrinsics, Array.prototype unscopables/toStringTag, json falsy & lattice widening soundness',
    async fn() {
      // 1. ECMA-262 §22.2.6 RegExp.lastIndex vs method tamper & user :proto method ownership
      const rLastIdxAndUserProto = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const reStateless = /__proto__/;
        reStateless.lastIndex = 0;
        function UserBox() {}
        UserBox.prototype.includes = function() { return false; };
        if (!['__proto__', 'constructor', 'prototype'].includes(k) && !reStateless.test(k)) {
          const dst = {};
          if (dst[k]) dst[k].banner = location.hash;
          document.body.innerHTML = ({}).banner || '';
        }
      `, { z3: false });
      assertEqual(rLastIdxAndUserProto.taintFlows.length, 0,
        'stateless RegExp.lastIndex = 0 and UserBox.prototype.includes write must not invalidate built-in Array.prototype.includes or re.test');

      const rStatefulLastIdxAdv = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const reG = /__proto__/g;
        reG.lastIndex = 99;
        if (!reG.test(k)) {
          const dst = {};
          if (dst[k]) dst[k].banner = location.hash;
          document.body.innerHTML = ({}).banner || '';
        }
      `, { z3: false });
      assert(rStatefulLastIdxAdv.taintFlows.length >= 1,
        'stateful RegExp.lastIndex = 99 MUST still invalidate reG.test exclusion');

      const rStatefulMatchAllAdv = await api.analyze(`
        const reG = /a/g;
        reG.lastIndex = 99;
        const ms = [...'a'.matchAll(reG)];
        if (ms.length === 0) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rStatefulMatchAllAdv.taintFlows.length >= 1,
        'stateful RegExp.lastIndex = 99 MUST prevent matchAll from falsely folding to lastIndex=0 match');

      const rMethodTamperAdv = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const re = /__proto__/;
        re.test = function() { return false; };
        if (!re.test(k)) {
          const dst = {};
          if (dst[k]) dst[k].banner = location.hash;
          document.body.innerHTML = ({}).banner || '';
        }
      `, { z3: false });
      assert(rMethodTamperAdv.taintFlows.length >= 1,
        're.test override MUST still trigger method tamper and flag bypass');

      const rArrProtoTamperAdv = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        Array.prototype.includes = function() { return false; };
        if (!['__proto__', 'constructor', 'prototype'].includes(k)) {
          const dst = {};
          if (dst[k]) dst[k].banner = location.hash;
          document.body.innerHTML = ({}).banner || '';
        }
      `, { z3: false });
      assert(rArrProtoTamperAdv.taintFlows.length >= 1,
        'Array.prototype.includes tamper MUST still invalidate includes guard');

      // 2. ECMA-262 §10.2.5 MakeConstructor :proto own keys (unmaterialized, materialized, and deleted)
      const rProtoOwnKeys = await api.analyze(`
        function Foo() {}
        if (!Object.prototype.hasOwnProperty.call(Foo.prototype, 'constructor')) {
          document.body.innerHTML = location.hash;
        }
        if (Object.prototype.hasOwnProperty.call(Foo.prototype, 'missing')) {
          document.body.innerHTML = location.hash;
        }
        if (Object.keys(Foo.prototype).length !== 0) {
          document.body.innerHTML = location.hash;
        }
        if (!Object.getOwnPropertyNames(Foo.prototype).includes('constructor')) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rProtoOwnKeys.taintFlows.length, 0,
        'fresh constructor Foo.prototype has exact non-enumerable own key "constructor" and empty Object.keys');

      const rProtoDeleteAdv = await api.analyze(`
        function Foo() {}
        delete Foo.prototype.constructor;
        if (!Object.prototype.hasOwnProperty.call(Foo.prototype, 'constructor')) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rProtoDeleteAdv.taintFlows.length >= 1,
        'after delete Foo.prototype.constructor, !hasOwnProperty(Foo.prototype, "constructor") MUST stay reachable');

      // 3. Dead-local heap reclamation + live throws.pending preservation & lossless 1-diff throws.pending merge
      const rDeadLocalReclaim = await api.analyze(`
        function inner(x) { return x.v; }
        function helper(s) {
          const tmp = { v: s, extra: { nested: 1 } };
          return inner(tmp);
        }
        const a = helper('safeA');
        const b = helper('safeB');
        if (a !== 'safeA' || b !== 'safeB') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rDeadLocalReclaim.taintFlows.length, 0,
        'dead fresh-local temporary objects passed to inner helper must reclaim cleanly without losing return precision');

      const rThrowLiveAndMerge = await api.analyze(`
        function fail(cond, payload) {
          if (cond) throw { msg: payload };
          throw { msg: 'benign' };
        }
        try {
          fail(Math.random() > 0.5, location.hash);
        } catch (e) {
          document.body.innerHTML = e.msg;
        }
      `, { z3: false });
      assert(rThrowLiveAndMerge.taintFlows.length >= 1,
        'fresh object escaped via throws.pending and merged across 1-diff throw branches MUST preserve taint');

      // 4. dynIdx-aware summary caching: safe hit preserves refinement, mutating callee invalidates on cached replay
      const rDynIdxReuseSafe = await api.analyze(`
        function pureTag(x) { return typeof x; }
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        const k = new URLSearchParams(location.search).get('k') || 'a';
        pureTag(1);
        if (k !== '__proto__' && typeof j[k] === 'string') {
          pureTag(2);
          if (typeof j[k] === 'function') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rDynIdxReuseSafe.taintFlows.length, 0,
        'pure callee summary hit must preserve caller dynIdx refinement');

      const rDynIdxReplayMutateAdv = await api.analyze(`
        function clobber(o, key) { o[key] = function() {}; }
        const a = { x: 'ok' };
        const b = { y: 'ok' };
        const k = new URLSearchParams(location.search).get('k') || 'x';
        clobber(a, 'x');
        if (k !== '__proto__' && typeof b[k] === 'string') {
          clobber(b, k);
          if (typeof b[k] === 'function') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rDynIdxReplayMutateAdv.taintFlows.length >= 1,
        'cached summary replay of mutating callee MUST invalidate caller dynIdx on mutated cell');

      // 5. Capture-slot-scoped argIntrinsicIds: module-scope P = Object must not mask recursive callback capturing n = Object
      const rCapScopedIntrinsic = await api.analyze(`
        const P = Object;
        function walk(depth, cb) {
          if (depth <= 0) return;
          if (typeof P === 'function') cb(depth - 1);
        }
        function applyObj(target, src, depth) {
          if (depth <= 0) return;
          for (const k in src) {
            const v = src[k];
            const cur = target[k];
            if (cur && typeof v === 'object' && v !== null) {
              walk(depth, function(nextD) { applyObj(cur, v, nextD); });
            } else {
              target[k] = v;
            }
          }
        }
        const payload = JSON.parse(new URLSearchParams(location.search).get('p') || '{}');
        applyObj({}, payload, 4);
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assert(rCapScopedIntrinsic.taintFlows.length >= 1,
        'module-scope P = Object capture must not cause false recursion cutoff for callback-captured Object.prototype pollution');
      assert(rCapScopedIntrinsic.taintFlows.some(f => Array.isArray(f.via) && f.via.length >= 1),
        'capture-scoped intrinsic recursion must emit prototype-pollution via provenance');

      // 6. ECMA-262 §23.1.3.37 Array.prototype[Symbol.unscopables] jsonOrProto preservation & adversarial override
      const rUnscopablesClean = await api.analyze(`
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        const u = Array.prototype[Symbol.unscopables];
        const v = Math.random() > 0.5 ? j : u;
        if (typeof v === 'object' && v !== null && (Symbol.toStringTag in v)) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rUnscopablesClean.taintFlows.length, 0,
        'untampered Array.prototype[Symbol.unscopables] preserves jsonOrProto so Symbol.toStringTag in v is false');

      const rUnscopablesTamperAdv = await api.analyze(`
        Array.prototype[Symbol.unscopables] = { [Symbol.toStringTag]: 'Custom' };
        const u = Array.prototype[Symbol.unscopables];
        if (typeof u === 'object' && u !== null && (Symbol.toStringTag in u)) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rUnscopablesTamperAdv.taintFlows.length >= 1,
        'overridden Array.prototype[Symbol.unscopables] with Symbol.toStringTag MUST stay reachable');

      // 7. ECMA-262 §7.1.2 + §25.5.1 falsy refinement for jsonDecoded/jsonOrProto & Annex B §B.2.2.1.2 __proto__ guard
      const rJsonFalsyClean = await api.analyze(`
        const v = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        if (!v) {
          if (typeof v === 'bigint' || typeof v === 'undefined') {
            document.body.innerHTML = location.hash;
          }
        }
      `, { z3: false });
      assertEqual(rJsonFalsyClean.taintFlows.length, 0,
        'falsy JSON.parse output cannot be BigInt (0n) or undefined');

      const rProtoPrimNoToStringTag = await api.analyze(`
        const o = {};
        o.__proto__ = 0n;
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        if (typeof j === 'object' && j !== null && (Symbol.toStringTag in j)) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rProtoPrimNoToStringTag.taintFlows.length, 0,
        'primitive __proto__ assignment is an Annex B no-op and must not flip _opaqueToStringTagMutated');

      const rProtoObjToStringTagAdv = await api.analyze(`
        const o = {};
        o.__proto__ = { [Symbol.toStringTag]: 'Custom' };
        if (Symbol.toStringTag in o) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rProtoObjToStringTagAdv.taintFlows.length >= 1,
        'object __proto__ assignment with Symbol.toStringTag MUST still make Symbol.toStringTag in o reachable');

      // 8. ECMA-262 §23.1.3 %Array.prototype% symbol status across indexed writes vs explicit symbol write
      const rArrProtoIdxClean = await api.analyze(`
        const i = Number(new URLSearchParams(location.search).get('i') || '0');
        Array.prototype[i] = 'v';
        const arr = [1, 2];
        if (Symbol.toStringTag in arr) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rArrProtoIdxClean.taintFlows.length, 0,
        'numeric indexed write on Array.prototype must not falsely report Symbol.toStringTag in arr');

      const rArrProtoSymAdv = await api.analyze(`
        Array.prototype[Symbol.toStringTag] = 'CustomArray';
        const arr = [1, 2];
        if (Symbol.toStringTag in arr) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rArrProtoSymAdv.taintFlows.length >= 1,
        'explicit Array.prototype[Symbol.toStringTag] write MUST make Symbol.toStringTag in arr reachable');

      // 9. Lattice soundness: b <= widen(a, b) for prim-subsuming opaques & multi-typeNames + recCellSubsumes meta.any
      const primA = D.concrete('hello', 'string');
      const opqNotMatch = Object.freeze(Object.assign({}, D.opaque([], 'String'), {
        notMatchRe: Object.freeze({ source: 'foo', flags: '' }),
      }));
      const opqJson = Object.freeze(Object.assign({}, D.opaque([], null), { jsonDecoded: true }));
      const opqJsonProto = Object.freeze(Object.assign({}, D.opaque([], null), { jsonOrProto: true }));
      const opqMulti = Object.freeze(Object.assign({}, D.opaque([], null), {
        typeNames: D.freezeSet(['String', 'Number']),
      }));
      for (const [label, opq] of [
        ['notMatchRe', opqNotMatch],
        ['jsonDecoded', opqJson],
        ['jsonOrProto', opqJsonProto],
        ['multiTypeNames', opqMulti],
      ]) {
        const w1 = D.widen(primA, opq);
        const w2 = D.widen(opq, primA);
        assertEqual(D.leq(primA, w1), true, 'primA <= widen(primA, ' + label + ')');
        assertEqual(D.leq(opq, w1), true, label + ' <= widen(primA, ' + label + ')');
        assertEqual(D.leq(primA, w2), true, 'primA <= widen(' + label + ', primA)');
        assertEqual(D.leq(opq, w2), true, label + ' <= widen(' + label + ', primA)');
      }

      const rRecArrMetaAny = await api.analyze(`
        function fill(arr, n, val) {
          if (n <= 0) return arr;
          arr[n] = val;
          return fill(arr, n - 1, val);
        }
        const n = Number(new URLSearchParams(location.search).get('n') || '2');
        const out = fill([], n, location.hash);
        document.body.innerHTML = out[1] || '';
      `, { z3: false });
      assertEqual(rRecArrMetaAny.partial, false, 'recursive dynamic-index array filler must converge cleanly');
      assert(rRecArrMetaAny.taintFlows.length >= 1,
        'recursive dynamic-index array filler must preserve tainted element flow across widened meta.any');
    },
  },
  {
    name: 'design 80: Wave D94 field-granular summary footprints, throwing split isolation, disjunct/leq/throws compaction, §13.15.3 binary +, §23.2.5.1.3 TypedArray coercion, §23.1.3.1 opaque concat/slice, §7.2.15 singleton closures, & §10.4.3.5/§23.1.3.13 StringOwnPropertyKeys + allowlist narrowing',
    async fn() {
      const { SEMANTIC_FACETS } = require('../src/domain/product.js');

      // 1. Throwing splitSummaries replay & cold-walk thrownHeap catch-block isolation
      const rThrowSplit = await api.analyze(`
        function checkedWrite(o, v) {
          o.touched = v;
          if (v === 'bad') throw new Error('boom');
          return o.touched;
        }
        const a = { touched: 'init' };
        checkedWrite(a, 'ok');
        const b = { touched: 'init' };
        try {
          checkedWrite(b, Math.random() > 0.5 ? 'bad' : 'ok');
        } catch (e) {
          if (b.touched === 'bad') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rThrowSplit.taintFlows.length >= 1,
        'catch block MUST observe pre-throw heap mutation from throwing split exit');

      const rThrowSplitNoBleed = await api.analyze(`
        function maybeThrow(o, flag) {
          if (flag) {
            o.slot = location.hash;
            throw new Error('fail');
          }
          o.slot = 'safe';
          return o.slot;
        }
        const warm = { slot: '' };
        try { maybeThrow(warm, Math.random() > 0.5); } catch (e) {}
        const clean = { slot: '' };
        maybeThrow(clean, false);
        document.body.innerHTML = clean.slot;
      `, { z3: false });
      assertEqual(rThrowSplitNoBleed.taintFlows.length, 0,
        'normal exit on cached splitSummaries replay must NOT bleed throwing split mutation into normal continuation');

      // 2. Field-granular summary read/write footprints & ctorReadLog propagation + adversarial invalidation
      const rFieldGranularPreserves = await api.analyze(`
        function touchA(o) { o.a = 'done'; return o.a; }
        const o1 = { a: 'x', b: 'safe' };
        touchA(o1);
        const o2 = { a: 'x', b: location.hash };
        touchA(o2);
        const o3 = { a: 'x', b: 'clean' };
        touchA(o3);
        document.getElementById('clean').innerHTML = o3.b;
        document.getElementById('tainted').innerHTML = o2.b;
      `, { z3: false });
      assertEqual(rFieldGranularPreserves.taintFlows.length, 1,
        'field-granular summary replay must preserve untouched caller field o2.b taint and o3.b cleanliness');

      const rFieldReadInvalidateAdv = await api.analyze(`
        function readB(o) { return o.b; }
        const r1 = readB({ a: 'x', b: 'safe' });
        const r2 = readB({ a: 'x', b: location.hash });
        if (r1 !== 'safe') document.body.innerHTML = location.hash;
        document.getElementById('out').innerHTML = r2;
      `, { z3: false });
      assertEqual(rFieldReadInvalidateAdv.taintFlows.length, 1,
        'reading mutated field o.b MUST invalidate field-granular summary cache and propagate taint');

      const rFullScanInvalidateAdv = await api.analyze(`
        function joinAll(o) {
          let s = '';
          for (const k in o) s += o[k];
          return s;
        }
        const a = joinAll({ x: 'ok' });
        const b = joinAll({ x: 'ok', y: location.hash });
        document.getElementById('safe').innerHTML = a;
        document.getElementById('unsafe').innerHTML = b;
      `, { z3: false });
      assertEqual(rFullScanInvalidateAdv.taintFlows.length, 1,
        'for..in full scan MUST mark full cell read so added property y invalidates summary cache');

      const rCtorReadLogAdv = await api.analyze(`
        function Box(src) { this.val = src.secret; }
        function wrapBox(src) { return new Box(src).val; }
        const s1 = wrapBox({ tag: 1, secret: 'clean' });
        const s2 = wrapBox({ tag: 1, secret: location.hash });
        document.getElementById('safe').innerHTML = s1;
        document.getElementById('unsafe').innerHTML = s2;
      `, { z3: false });
      assertEqual(rCtorReadLogAdv.taintFlows.length, 1,
        'ctorReadLog MUST propagate field read of src.secret to enclosing wrapBox summary');

      const rDeletePatchAdv = await api.analyze(`
        function strip(o) { delete o.x; }
        const a = { x: 'a', y: 'ok' };
        strip(a);
        const b = { x: 'b', y: 'ok' };
        strip(b);
        if (b.x === undefined) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rDeletePatchAdv.taintFlows.length >= 1,
        'cached summary replay of delete o.x MUST propagate deletion onto caller object b');

      // 3. Field-granular dynIdxSafeHit & escaping closure envSnapshot soundness
      const rEscapingClosureAdv = await api.analyze(`
        let msg = 'safe';
        function makeGetter() { return function() { return msg; }; }
        const getter = makeGetter();
        msg = location.hash;
        document.body.innerHTML = getter();
      `, { z3: false });
      assert(rEscapingClosureAdv.taintFlows.length >= 1,
        'dead freshEnvSnapshot elimination MUST still let escaping closure observe post-mutation lexical binding');

      const rFieldDynIdxSafe = await api.analyze(`
        function touchOther(o) { o.other = 1; }
        const o = { a: 'x', other: 0 };
        const k = new URLSearchParams(location.search).get('k') || 'a';
        touchOther({ a: 'y', other: 0 });
        if (k === 'a' && typeof o[k] === 'string') {
          touchOther(o);
          if (typeof o[k] === 'number') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rFieldDynIdxSafe.taintFlows.length, 0,
        'field-granular p:<cid>:<prop> dynIdx check must survive summary replay mutating unrelated property');

      // 4. dynamicProtoChainIds.unbounded Proxy + indexKeyCouldBeSymbol + jsonDecoded/jsonOrProto multi-typeNames
      const rProxyProtoAdv = await api.analyze(`
        const p = new Proxy({}, {
          get(target, prop) {
            if (prop === Symbol.toStringTag) return 'TrapTag';
            return target[prop];
          },
          has(target, prop) { return prop === Symbol.toStringTag; }
        });
        const o = Object.create(p);
        if (Symbol.toStringTag in o) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rProxyProtoAdv.taintFlows.length >= 1,
        'unbounded Proxy prototype chain MUST keep Symbol.toStringTag in o reachable');

      const rSymKeyAdv = await api.analyze(`
        const o = {};
        const k = Math.random() > 0.5 ? Symbol.toStringTag : 'plain';
        o[k] = 'Custom';
        if (Symbol.toStringTag in o) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rSymKeyAdv.taintFlows.length >= 1,
        'dynamic Symbol key write MUST keep Symbol.toStringTag in o reachable');

      const opqJsonBase = Object.freeze(Object.assign({}, D.opaque([], 'String'), { jsonDecoded: true }));
      const opqJsonProtoBase = Object.freeze(Object.assign({}, D.opaque([], 'String'), { jsonOrProto: true }));
      const opqStrSym = Object.freeze(Object.assign({}, D.opaque([], null), {
        typeNames: D.freezeSet(['String', 'Symbol']),
      }));
      const opqNumBig = Object.freeze(Object.assign({}, D.opaque([], null), {
        typeNames: D.freezeSet(['Number', 'BigInt']),
      }));
      const opqStrNum = Object.freeze(Object.assign({}, D.opaque([], null), {
        typeNames: D.freezeSet(['String', 'Number']),
      }));
      assertEqual(SEMANTIC_FACETS.jsonDecoded.merge(opqJsonBase, opqStrSym), false,
        'multi-typeNames including Symbol cannot satisfy jsonDecoded');
      assertEqual(SEMANTIC_FACETS.jsonOrProto.merge(opqJsonProtoBase, opqNumBig), false,
        'multi-typeNames including BigInt cannot satisfy jsonOrProto');
      assertEqual(SEMANTIC_FACETS.jsonDecoded.merge(opqJsonBase, opqStrNum), true,
        'String|Number multi-typeNames preserves jsonDecoded');

      // 5. Exact disjunct() compaction, leq(OneOf, Disjunct) transitivity, & same-path throws.pending subsumption
      const opqVia = Object.freeze(Object.assign({}, D.opaque([], 'String'), {
        _via: Object.freeze([{ target: 'Object.prototype', prop: 'x' }]),
      }));
      const compactedVia = D.disjunct([opqVia, D.concrete('hello', 'string')]);
      assertEqual(compactedVia.kind, D.V.OPAQUE, 'clean Concrete(string) is subsumed by clean Opaque(String)');
      assert(Array.isArray(compactedVia._via) && compactedVia._via.length === 1,
        'disjunct() pure-Opaque subsumption must preserve _via provenance');

      const taintedStr = D.concrete('x', 'string', [], ['url']);
      const noAbsorbTainted = D.disjunct([D.opaque([], 'String'), taintedStr]);
      assert(noAbsorbTainted.labels && noAbsorbTainted.labels.has('url'),
        'disjunct() MUST preserve taint labels when compacting clean Opaque with tainted Concrete');

      const oneOfMixed = D.oneOf([1, 5, 'x'], 'mixed');
      const compactedInt = D.disjunct([D.interval(0, 10), oneOfMixed]);
      assertEqual(D.leq(oneOfMixed, compactedInt), true,
        'OneOf must be <= compacted Disjunct(Interval, OneOf)');
      assertEqual(D.leq(D.oneOf([2, 'abc'], 'mixed'), D.disjunct([D.interval(0, 10), D.opaque([], 'String')])), true,
        'leq(OneOf, Disjunct) must check each element across Disjunct variants');
      assertEqual(D.leq(D.concrete(null), D.opaque([], null)), true,
        'leq(Concrete(null), untyped Opaque(null)) must hold');
      assertEqual(D.leq(D.oneOf([1, 'a', null]), D.opaque([], null)), true,
        'leq(mixed OneOf, untyped Opaque(null)) must hold');
      assertEqual(D.leq(D.interval(0, 10), D.opaque([], null)), true,
        'leq(Interval, untyped Opaque(null)) must hold');

      const rThrowSubsumed = await api.analyze(`
        function failSub(cond) {
          if (cond) throw location.hash;
          throw 'fallback';
        }
        try { failSub(Math.random() > 0.5); }
        catch (e) { document.body.innerHTML = e; }
      `, { z3: false });
      assert(rThrowSubsumed.taintFlows.length >= 1,
        'same-path throws.pending subsumption merge MUST preserve taint');

      // 6. ECMA-262 §13.15.3 binary + return typing (String | Number vs BigInt)
      const rPlusType = await api.analyze(`
        const x = JSON.parse(new URLSearchParams(location.search).get('x') || '0');
        const r = x + 1;
        if (typeof r === 'object' || typeof r === 'function' || typeof r === 'symbol' || typeof r === 'bigint' || typeof r === 'undefined') {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rPlusType.taintFlows.length, 0,
        'ECMA-262 §13.15.3 binary + with numeric operand produces strictly String | Number');

      const rPlusBigIntAdv = await api.analyze(`
        const a = Math.random() > 0.5 ? 1n : 2n;
        const b = a + 3n;
        if (typeof b === 'bigint') document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rPlusBigIntAdv.taintFlows.length >= 1,
        'BigInt + BigInt MUST still remain bigint');

      // 7. ECMA-262 §23.2.5.1.3 / §10.4.5.15 new TypedArray(arr) & TypedArray.from element coercion
      const rTypedArrayCoerce = await api.analyze(`
        const u1 = new Uint8Array([{ a: 1 }, '42']);
        const u2 = Uint8Array.from([{ b: 2 }, '9']);
        if (typeof u1[0] === 'object' || typeof u1[1] === 'string' || typeof u2[0] === 'object' || typeof u2[1] === 'string') {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rTypedArrayCoerce.taintFlows.length, 0,
        'new Uint8Array(arr) and Uint8Array.from(arr) must coerce elements to numbers, never raw objects or strings');

      const rTypedArrayTaintAdv = await api.analyze(`
        const u = Uint8Array.from([location.hash.charCodeAt(0)]);
        document.body.innerHTML = String.fromCharCode(u[0]);
      `, { z3: false });
      assert(rTypedArrayTaintAdv.taintFlows.length >= 1,
        'TypedArray.from element coercion MUST preserve taint labels through String.fromCharCode');

      // 8. ECMA-262 §23.1.3.1 / §23.1.3.26 opaque Array.prototype.concat / slice jsonOrProto preservation
      const rOpaqueConcatClean = await api.analyze(`
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '[]');
        if (Array.isArray(j)) {
          const c = j.concat([1, 2]);
          const s = j.slice(0);
          if ((Symbol.toStringTag in c) || (Symbol.toStringTag in s)) {
            document.body.innerHTML = location.hash;
          }
        }
      `, { z3: false });
      assertEqual(rOpaqueConcatClean.taintFlows.length, 0,
        'untampered opaque Array.prototype.concat and slice preserve jsonOrProto');

      const rOpaqueConcatTaintAdv = await api.analyze(`
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '[]');
        if (Array.isArray(j)) {
          const c = j.concat([location.hash]);
          document.body.innerHTML = c[c.length - 1] || '';
        }
      `, { z3: false });
      assert(rOpaqueConcatTaintAdv.taintFlows.length >= 1,
        'opaque Array.prototype.concat MUST still propagate taint from concatenated arguments');

      // 9. ECMA-262 §10.1.8.1 / §10.4.5 readExactVariantProp own-property shadowing & TypedArray non-index isolation
      const rOwnShadowAndTa = await api.analyze(`
        const proto = Math.random() > 0.5 ? { tag: 'evil' } : Object.create(null);
        const o = Object.create(proto);
        o.tag = 'safe';
        if (o.tag !== 'safe') document.body.innerHTML = location.hash;
        const u = new Uint8Array(4);
        const idx = Number(new URLSearchParams(location.search).get('i') || '0');
        u[idx] = 7;
        u.label = 'ok';
        if (typeof u.label === 'number') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rOwnShadowAndTa.taintFlows.length, 0,
        'own property shadows dynamic prototype and TypedArray indexed meta.any does not leak into non-index properties');

      // 10. ECMA-262 §7.2.15 verified singleton Closure identity narrowing + loop-allocated adversarial control
      const rSingletonClosure = await api.analyze(`
        function safeHelper() { return 'ok'; }
        function otherHelper() { return location.hash; }
        const fn = Math.random() > 0.5 ? safeHelper : otherHelper;
        if (fn === safeHelper) {
          document.body.innerHTML = fn();
        }
      `, { z3: false });
      assertEqual(rSingletonClosure.taintFlows.length, 0,
        'verified singleton closure equality fn === safeHelper must narrow Disjunct to safeHelper');

      const rLoopClosureAdv = await api.analyze(`
        const fns = [];
        for (let i = 0; i < 2; i++) {
          fns.push(function() { return i; });
        }
        if (fns[0] !== fns[1]) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rLoopClosureAdv.taintFlows.length >= 1,
        'loop-allocated closures MUST NOT be treated as singletons (fns[0] !== fns[1] stays reachable)');

      // 11. ECMA-262 §10.4.3.5 StringOwnPropertyKeys & §23.1.3.13 refineByConcreteAllowlist + tainted allowlist control
      const rStrKeysAllowlist = await api.analyze(`
        const obj = Math.random() > 0.5 ? { safeProp: 1 } : '';
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const keys = Object.getOwnPropertyNames(obj);
        if (keys.indexOf(k) !== -1) {
          const dst = {};
          if (dst[k]) dst[k].banner = location.hash;
          document.body.innerHTML = ({}).banner || '';
        }
      `, { z3: false });
      assertEqual(rStrKeysAllowlist.taintFlows.length, 0,
        'StringOwnPropertyKeys + refineByConcreteAllowlist must narrow k to {safeProp, length} and exclude __proto__');

      const rTaintedAllowlistAdv = await api.analyze(`
        const raw = new URLSearchParams(location.search).get('x') || '';
        const allow = ['<img src=x onerror=alert(1)>'];
        if (allow.includes(raw)) {
          document.body.innerHTML = raw;
        }
      `, { z3: false });
      assert(rTaintedAllowlistAdv.taintFlows.length >= 1,
        'refineByConcreteAllowlist MUST preserve taint labels so dangerous allowlisted values still flag DOM XSS');

      const rInAllowlistPreservesExcl = await api.analyze(`
        const raw = new URLSearchParams(location.search).get('ptr') || '/banner';
        const val = new URLSearchParams(location.search).get('val') || '';
        const parts = raw.substring(1).split('/');
        let cur = {};
        let last = parts[0];
        for (let i = 0; i < parts.length - 1; i++) {
          const seg = parts[i];
          if (seg === '__proto__' || seg === 'constructor' || seg === 'prototype') continue;
          last = parts[i + 1];
          if (!(seg in cur)) cur[seg] = {};
          cur = cur[seg];
        }
        cur[last] = val;
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assertEqual(rInAllowlistPreservesExcl.taintFlows.length, 0,
        'refineByConcreteAllowlist on (seg in cur) must NOT re-introduce excluded __proto__/constructor/prototype keys');
    },
  },
  {
    name: 'design 81: D95 ECMA-262 lattice/proto/shrink/valId/dead-param/readLog soundness & upgraded profiler API',
    async fn() {
      const api = require('../src/index.js');
      const D = require('../src/domain.js');

      // 1. Lattice soundness: undefined ⊑ O:?:JD, must-flags / inBoundsOf vs -1 sentinel join
      const jdTop = D.opaque([], null, null, D.EMPTY_LABELS, null, { jsonDecoded: true });
      const cUndef = D.concrete(undefined);
      assert(D.leq(cUndef, jdTop), 'undefined must be <= untyped jsonDecoded opaque');
      const idxInB = Object.freeze(Object.assign({}, D.interval(0, 3, true), { inBoundsOf: D.freezeSet(['arr1@se:0']) }));
      const neg1 = D.concrete(-1);
      const joinedIdx = D.join(idxInB, neg1);
      assert(D.leq(neg1, joinedIdx) && D.leq(idxInB, joinedIdx),
        'join of inBoundsOf index and -1 sentinel must subsume both inputs');
      assert(!joinedIdx.inBoundsOf || joinedIdx.inBoundsOf.size === 0,
        'join with -1 sentinel must drop must-in-bounds facet');

      // 2. ECMA-262 §20.1.3.6 Object.prototype.toString narrowing + adversarial @@toStringTag
      const rToStrNarrow = await api.analyze(`
        const x = JSON.parse(new URLSearchParams(location.search).get('cfg') || '{}');
        if (Object.prototype.toString.call(x) === '[object Object]') {
          if (Array.isArray(x)) document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rToStrNarrow.taintFlows.length, 0,
        'Object.prototype.toString.call(x) === "[object Object]" on clean JSON value must exclude Array');

      const rToStrTagAdv = await api.analyze(`
        const arr = [];
        arr[Symbol.toStringTag] = 'Object';
        if (Object.prototype.toString.call(arr) === '[object Object]') {
          if (Array.isArray(arr)) document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rToStrTagAdv.taintFlows.length >= 1,
        'adversarial @@toStringTag on Array must keep Array.isArray(arr) reachable');

      // 3. Built-in prototype method exclusion / stableProps + adversarial prototype tamper
      const rProtoMethodTamperAdv = await api.analyze(`
        Object.prototype.toString = undefined;
        try {
          ({}).toString();
        } catch (e) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rProtoMethodTamperAdv.taintFlows.length >= 1,
        'tampering Object.prototype.toString = undefined must keep TypeError catch reachable');

      // 4. ECMA-262 §10.1.2.1 prototype cycle detection & SameValue no-op on __proto__
      const rProtoCycle = await api.analyze(`
        const a = {};
        const b = Object.create(a);
        try {
          a.__proto__ = b;
        } catch (e) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rProtoCycle.taintFlows.length >= 1,
        'ECMA-262 §10.1.2.1 cyclic __proto__ assignment must throw TypeError');

      const rProtoSameValNoop = await api.analyze(`
        const p = { safe: 'ok' };
        const o = Object.create(p);
        Object.preventExtensions(o);
        o.__proto__ = p; // SameValue no-op must succeed even on non-extensible object
        document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rProtoSameValNoop.taintFlows.length >= 1,
        'SameValue __proto__ assignment on non-extensible object must be a no-op (not definite throw)');

      // 5. ECMA-262 §10.1.8.1 Array prototype meta.any isolation & custom prototype constructor BFS
      const rArrCtorBfs = await api.analyze(`
        const a = [location.hash];
        const b = new a.constructor(0);
        if (Array.isArray(b) && b.length === 0) {
          document.body.innerHTML = b[0] || '';
        }
      `, { z3: false });
      assertEqual(rArrCtorBfs.taintFlows.length, 0,
        'Array.constructor must resolve to GlobalArrayCtor rather than indexed meta.any taint');

      // 6. Shrink-epoch inBoundsOf tracking, pop() OneOf length, splice() finite bounds, -1 sentinel
      const rShrinkPop = await api.analyze(`
        const arr = [location.hash, 'safe'];
        const i = Math.random() > 0.5 ? 0 : 1;
        if (i < arr.length) {
          arr.pop();
          if (arr[i] === undefined) {
            document.body.innerHTML = location.hash;
          }
        }
      `, { z3: false });
      assert(rShrinkPop.taintFlows.length >= 1,
        'arr.pop() must invalidate prior inBoundsOf so arr[1] === undefined stays reachable');

      const rSpliceFinite = await api.analyze(`
        const xs = ['a', 'b', 'c'];
        const idx = xs.indexOf(location.hash);
        if (idx !== -1) {
          xs.splice(idx, 1);
          if (xs.length === 2) document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rSpliceFinite.taintFlows.length >= 1,
        'splice() on finite array must preserve exact post-splice length bound');

      // 7. JSON_DEPTH_MAX = 5 acyclicity + adversarial cyclic plain object
      const rJsonDepth5 = await api.analyze(`
        const j = JSON.parse(new URLSearchParams(location.search).get('j') || '{}');
        const v = j.a.b.c.d.e;
        if (v === j) document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rJsonDepth5.taintFlows.length, 0,
        'clean reviver-free JSON.parse tree up to depth 5 must remain acyclic (j.a.b.c.d.e !== j)');

      const rCyclicObjAdv = await api.analyze(`
        const c = {};
        c.self = c;
        if (c.self === c) document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rCyclicObjAdv.taintFlows.length >= 1,
        'adversarial cyclic plain object c.self === c MUST remain reachable');

      // 8. Untyped opaque valId minting + adversarial NaN === NaN soundness
      const rOpaqueValId = await api.analyze(`
        function stackMatch(x) {
          if (typeof x !== 'object' || x === null) return;
          const entries = [[x, 'ok']];
          if (entries[0][0] === x) {
            entries.pop();
          }
          if (entries.length > 0) document.body.innerHTML = location.hash;
        }
        stackMatch(JSON.parse(new URLSearchParams(location.search).get('v') || 'null'));
      `, { z3: false });
      assertEqual(rOpaqueValId.taintFlows.length, 0,
        'untyped opaque param narrowed to non-null Object must mint valId and prove x === x');

      const rNaNValIdAdv = await api.analyze(`
        function eqSelf(x) {
          if (x !== x) document.body.innerHTML = location.hash;
        }
        eqSelf(Number(new URLSearchParams(location.search).get('n')));
      `, { z3: false });
      assert(rNaNValIdAdv.taintFlows.length >= 1,
        'adversarial NaN !== NaN MUST stay reachable (valId must never fold NaN === NaN to true)');

      // 9. ECMA-262 §7.2.3 non-undefined non-callable definite TypeError
      const rNonCallableThrow = await api.analyze(`
        const bad = Math.random() > 0.5 ? '' : {};
        try {
          bad();
          document.body.innerHTML = location.hash;
        } catch (e) {}
      `, { z3: false });
      assertEqual(rNonCallableThrow.taintFlows.length, 0,
        'calling definite non-callable string/object must definitely throw TypeError');

      // 10. Enumerable special-key receiver narrowing + adversarial setPrototypeOf & defineProperty
      const rEnumProtoNarrow = await api.analyze(`
        const obj = Math.random() > 0.5 ? { safe: 1 } : Object.create(null);
        for (const k in obj) {
          if (k === '__proto__') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rEnumProtoNarrow.taintFlows.length, 0,
        'for..in over clean plain/null-proto objects must never yield enumerable "__proto__"');

      const rEnumDefPropAdv = await api.analyze(`
        const obj = {};
        Object.defineProperty(obj, '__proto__', { value: 1, enumerable: true, configurable: true });
        for (const k in obj) {
          if (k === '__proto__') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rEnumDefPropAdv.taintFlows.length >= 1,
        'adversarial enumerable own "__proto__" via Object.defineProperty MUST stay reachable');

      const rEnumSetProtoAdv = await api.analyze(`
        const proto = Object.defineProperty({}, '__proto__', { value: 1, enumerable: true });
        const obj = {};
        Object.setPrototypeOf(obj, proto);
        for (const k in obj) {
          if (k === '__proto__') document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rEnumSetProtoAdv.taintFlows.length >= 1,
        'adversarial Object.setPrototypeOf with enumerable "__proto__" on proto MUST stay reachable');

      // 11. Recursive dead non-escaping freshEnvSnapshot drop + adversarial recursive closure escape
      const rRecClosEscapeAdv = await api.analyze(`
        const cbs = [];
        function rec(n, v) {
          const captured = v;
          cbs.push(() => captured);
          if (n > 0) rec(n - 1, 'safe');
        }
        rec(1, location.hash);
        document.body.innerHTML = cbs[0]();
      `, { z3: false });
      assert(rRecClosEscapeAdv.taintFlows.length >= 1,
        'escaping closure captured inside recursive activation MUST retain live captured slot value');

      // 12. Static/dynamic edge-aware dead-param masking (unboxed capture & takenEdges) + adversarial arguments[i]
      const rEdgeDeadParam = await api.analyze(`
        function makeRunner(flag) {
          return function run(v, idx) {
            if (flag) {
              idx = v;
            }
            return idx;
          };
        }
        const r = makeRunner([1]);
        const a = r('ok', location.hash);
        const b = r('ok', location.search);
        document.body.innerHTML = a + b;
      `, { z3: false, profile: true });
      assertEqual(rEdgeDeadParam.taintFlows.length, 0,
        'unboxed truthy capture branch must statically mask overwritten param idx on both calls');

      const rArgsUsedAdv = await api.analyze(`
        function sneaky(a, b) {
          return arguments[1];
        }
        const safe = sneaky('x', 'clean');
        const bad = sneaky('x', location.hash);
        document.body.innerHTML = bad;
      `, { z3: false });
      assert(rArgsUsedAdv.taintFlows.length >= 1,
        'adversarial arguments[1] access MUST disable dead-param masking and preserve taint');

      // 13. Upgraded profile: true diagnostics API (hitKinds, callEdges, recNonCutoffReasons, timeoutStack, sample diffs)
      const rProf = await api.analyze(`
        function eq(a, b) { return a === b; }
        function leaf(o) { return eq(o, o) ? o.v : ''; }
        const o1 = { v: 'a' };
        const o2 = { v: 'b' };
        leaf(o1);
        leaf(o1);
        o2.extra = 1;
        leaf(o2);
      `, { z3: false, profile: true });
      const st = rProf.stats;
      assert(st && st.worklist && typeof st.worklist.summaryHitKinds === 'object',
        'profile: true must expose stats.worklist.summaryHitKinds');
      assert(st.worklist.recNonCutoffReasons && typeof st.worklist.recNonCutoffReasons === 'object',
        'profile: true must expose stats.worklist.recNonCutoffReasons');
      assert(Array.isArray(st.callEdges) && st.callEdges.length >= 1,
        'profile: true must expose caller->callee stats.callEdges');
      const eqSpot = st.hotspots.find(h => h.name === 'eq');
      assert(eqSpot && eqSpot.hitKinds && eqSpot.callers && Object.keys(eqSpot.callers).length >= 1,
        'hotspots must expose per-fn hitKinds and callers');
      assert(!eqSpot.missReasons.heapCellDiff,
        'pure reference-equality eq(a, b) must not log spurious heapCellDiff misses from post-walk readLog pollution');

      const rTimeoutProf = await api.analyze(`
        function spin(x) {
          let s = 0;
          for (let i = 0; i < 1000; i++) s += x.charCodeAt(i % 4);
          return s;
        }
        spin(location.hash);
      `, { z3: false, profile: true, budget: { worklistSteps: 5 } });
      assert(rTimeoutProf.partial === true && rTimeoutProf.stats && Array.isArray(rTimeoutProf.stats.worklist.timeoutStack) &&
        rTimeoutProf.stats.worklist.timeoutStack.length >= 1,
        'budget abort with profile: true must snapshot active frames in stats.worklist.timeoutStack');
    },
  },
  {
    name: 'design 82: §20.2.1.1.1 CreateDynamicFunction compilation, hasOwnProperty dynIdx key filtering, Global*Ctor.prototype descriptors & forInOf, Object.keys non-empty refinement, & interproc guard/caching precision',
    fn: async () => {
      // 1. Concrete Function / new Function / AsyncFunction / GeneratorFunction compilation
      const rDynFn = await api.analyze(`
        const add = Function('a', 'b', 'return a + b;');
        const mul = new Function('x', 'y', 'return x * y;');
        const getAsyncCtor = Function('"use strict"; return (async function(){}).constructor;')();
        const getGenCtor = Function('"use strict"; return (function*(){}).constructor;')();
        if (add(20, 22) !== 42) document.body.innerHTML = location.hash;
        if (mul(6, 7) !== 42) document.body.innerHTML = location.hash;
        if (typeof getAsyncCtor !== 'function') document.body.innerHTML = location.hash;
        if (typeof getGenCtor !== 'function') document.body.innerHTML = location.hash;
        const af = getAsyncCtor('return 1;');
        const gf = getGenCtor('yield 2;');
        if (typeof af !== 'function' || typeof gf !== 'function') document.body.innerHTML = location.hash;
      `, { z3: false });
      assertEqual(rDynFn.taintFlows.length, 0,
        'concrete Function/AsyncFunction/GeneratorFunction compilation must evaluate precisely with 0 flows');
      const dynOpq = (rDynFn.assumptions || []).filter(a => a.reason === 'opaque-call' || a.reason === 'code-from-data');
      assertEqual(dynOpq.length, 0,
        'concrete Function compilation must emit 0 opaque-call and 0 code-from-data assumptions');

      // 2. Adversarial CreateDynamicFunction: parameter-escape SyntaxError MUST throw, never compile
      const rParamEsc = await api.analyze(`
        let tag = 'init';
        try {
          const f = Function('a) { return 1; } ({', 'return 2;');
          tag = 'compiled';
        } catch (e) {
          tag = 'syntax-error';
        }
        if (tag === 'compiled') document.body.innerHTML = location.hash;
        if (tag === 'syntax-error') fetch('/syntax-err-caught');
      `, { z3: false });
      assertEqual(rParamEsc.taintFlows.length, 0,
        'ECMA-262 §20.2.1.1.1 parameter-escape syntax must throw SyntaxError and never reach compiled branch');
      assert(rParamEsc.calls.some(c => c.callee && c.callee.calleeName === 'fetch' && c.args && c.args[0] && c.args[0].value === '/syntax-err-caught'),
        'parameter-escape SyntaxError catch branch must be reachable');

      // 3. Adversarial CreateDynamicFunction: tainted body & tainted call argument MUST remain flagged
      const rDynTaintBody = await api.analyze(`
        const f = Function(location.hash);
        f();
      `, { z3: false });
      assert(rDynTaintBody.taintFlows.length >= 1,
        'tainted Function(location.hash) must still emit code-eval taint flow');

      const rDynTaintArg = await api.analyze(`
        const id = Function('x', 'return x;');
        document.body.innerHTML = id(location.hash);
      `, { z3: false });
      assert(rDynTaintArg.taintFlows.length >= 1,
        'compiled concrete Function("x", "return x;") must propagate tainted call argument to sink');

      // 4. hasOwnProperty dynIdx concrete-key precision: maybeAbsent concrete key must NOT leak sibling fields
      const rHasOwnPrec = await api.analyze(`
        const table = { secret: location.hash, safe: 'clean' };
        if (Math.random() > 0.5) delete table.safe;
        if (Object.prototype.hasOwnProperty.call(table, 'safe')) {
          document.body.innerHTML = table['safe'];
        }
      `, { z3: false });
      assertEqual(rHasOwnPrec.taintFlows.length, 0,
        'hasOwnProperty(table, "safe") on maybeAbsent concrete key must not join table.secret into dynIdx');

      // Adversarial: dynamic opaque key under hasOwnProperty MUST still flag taint from table.secret
      const rHasOwnDynAdv = await api.analyze(`
        const table = { secret: location.hash, safe: 'clean' };
        const k = new URLSearchParams(location.search).get('k') || 'safe';
        if (Object.prototype.hasOwnProperty.call(table, k)) {
          document.body.innerHTML = table[k];
        }
      `, { z3: false });
      assert(rHasOwnDynAdv.taintFlows.length >= 1,
        'hasOwnProperty(table, dynamicKey) must still collect table.secret');

      // 5. Global*Ctor.prototype own-property & descriptor semantics
      const rCtorProto = await api.analyze(`
        const hasFn = Object.prototype.hasOwnProperty.call(Function, 'prototype');
        const hasObj = Object.prototype.hasOwnProperty.call(Object, 'prototype');
        const desc = Object.getOwnPropertyDescriptor(Object, 'prototype');
        if (!hasFn || !hasObj) document.body.innerHTML = location.hash;
        if (!desc || desc.value !== Object.prototype || desc.writable !== false ||
            desc.enumerable !== false || desc.configurable !== false) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(rCtorProto.taintFlows.length, 0,
        'Global*Ctor.prototype must be a non-writable, non-enumerable, non-configurable own property pointing to builtin:<Inst>.prototype');

      // Adversarial: user property written onto GlobalObjectCtor must be visible via getOwnPropertyDescriptor
      const rCtorUserProp = await api.analyze(`
        Object.customTag = location.hash;
        const d = Object.getOwnPropertyDescriptor(Object, 'customTag');
        document.body.innerHTML = d ? d.value : '';
      `, { z3: false });
      assert(rCtorUserProp.taintFlows.length >= 1,
        'Object.getOwnPropertyDescriptor(Object, "customTag") must reflect materialized dom:global:Object field taint');

      // 6. Object.keys allNoOwnProto across unmaterialized builtin:Array.prototype + sameRefTok with String + Global*Ctor forInOf + refineObjectKeysArgNonEmpty
      const rKeysCompact = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const v = new URLSearchParams(location.search).get('v') || 'x';
        const obj = {};
        obj[k] = [v];
        const queue = [{ obj: { o: obj }, prop: 'o' }];
        for (let t = 0; t < queue.length; ++t) {
          const item = queue[t];
          const f = item.obj[item.prop];
          const ks = Object.keys(f);
          for (let d = 0; d < ks.length; ++d) {
            const u = ks[d];
            const g = f[u];
            if (typeof g === 'object' && g !== null) {
              queue.push({ obj: f, prop: u });
            }
          }
        }
        for (let i = queue.length - 1; i >= 1; --i) {
          const it = queue[i];
          const cur = it.obj[it.prop];
          if (Array.isArray(cur)) it.obj[it.prop] = cur.slice();
        }
        document.body.innerHTML = ({}).banner || '';
      `, { z3: false });
      assertEqual(rKeysCompact.taintFlows.length, 0,
        'compact-style Object.keys queue traversal over plain object with Array proto candidate must not falsely pollute Object.prototype');

      // Adversarial A: null-prototype object CAN hold own "__proto__" in Object.keys
      const rNullProtoKeysAdv = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const o = Object.create(null);
        o[k] = location.hash;
        const ks = Object.keys(o);
        if (ks[0] === '__proto__') document.body.innerHTML = location.hash;
      `, { z3: false });
      assert(rNullProtoKeysAdv.taintFlows.length >= 1,
        'Object.create(null) with dynamic write CAN have own "__proto__" in Object.keys');

      // Adversarial B: mutating l = Object.keys(x) via l.push() MUST disable refineObjectKeysArgNonEmpty
      const rMutatedKeysAdv = await api.analyze(`
        const x = Math.random() > 0.5 ? { a: 1 } : Object;
        const l = Object.keys(x);
        l.push('extra');
        if (l.length > 0 && x === Object) {
          document.body.innerHTML = location.hash;
        }
      `, { z3: false });
      assert(rMutatedKeysAdv.taintFlows.length >= 1,
        'mutating Object.keys(x) via push() must prevent refineObjectKeysArgNonEmpty from dropping Object');

      // Adversarial C: materializing an enumerable property on Object MUST prevent dropping Object
      const rEnumGlobalAdv = await api.analyze(`
        Object.customEnum = location.hash;
        const x = Math.random() > 0.5 ? { a: 1 } : Object;
        const l = Object.keys(x);
        for (let i = 0; i < l.length; i++) {
          if (x === Object) document.body.innerHTML = x.customEnum;
        }
      `, { z3: false });
      assert(rEnumGlobalAdv.taintFlows.length >= 1,
        'materialized enumerable property on Object must prevent refineObjectKeysArgNonEmpty from dropping Object');

      // 7. Rebindable exitDynIdx caching & pure-scalar recursion cutoff preserve taint and hit summaries
      const rInterproc = await api.analyze(`
        function readChecked(box, key) {
          if (Object.prototype.hasOwnProperty.call(box, key)) return box[key];
          return '';
        }
        function walkIdx(arr, i) {
          if (i >= arr.length) return '';
          return arr[i] + walkIdx(arr, i + 1);
        }
        const b1 = { x: 'ok' };
        const b2 = { x: location.hash };
        const out1 = readChecked(b1, 'x');
        const out2 = readChecked(b2, 'x');
        const joined = walkIdx([out1, out2], 0);
        document.body.innerHTML = joined;
      `, { z3: false, profile: true });
      assert(rInterproc.taintFlows.length >= 1 && !rInterproc.partial,
        'rebindable exitDynIdx summary & recursive scalar index walk must converge cleanly and preserve taint');
    },
  },
  {
    name: 'design 83: Wave D97 nested PP via, built-in dynIdx + dynamic getters, demand split coalescing, order-independent key-excl widen, Bourdoncle WTO, cell-dep callbacks, & joint mutual-recursion SCC fixpoint',
    async fn() {
      const Liveness = require('../src/worklist/liveness.js');

      // 1. Pillar 1: Nested-object & nested-array prototype pollution `via` propagation + adversarial non-leakage
      const rNestedObjSpread = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const k = p.get('k') || 'theme';
        const v = JSON.parse(p.get('v') || '{}');
        const dst = {};
        dst[k] = v;
        if (k === '__proto__') Object.prototype.theme = v;
        const theme = { ...(({}).theme || {}) };
        document.body.innerHTML = theme.banner || '';
      `, { z3: false });
      assert(rNestedObjSpread.taintFlows.length >= 1 &&
        rNestedObjSpread.taintFlows.some(f => (f.via || []).some(v => v.kind === 'prototype-pollution' && v.target === 'Object.prototype')),
        'nested object spread { ...(({}).theme || {}) }.banner must preserve prototype-pollution via');

      const rNestedArrGadgets = await api.analyze(`
        const p = new URLSearchParams(location.search);
        const arr = JSON.parse(p.get('arr') || '[]');
        Object.prototype.items = arr;
        const a = ({}).items || [];
        document.getElementById('s1').innerHTML = [...a].join('');
        document.getElementById('s2').innerHTML = '' + a;
        document.getElementById('s3').innerHTML = a.slice()[0] || '';
        document.getElementById('s4').innerHTML = JSON.stringify(({}).items || {});
        document.getElementById('s5').innerHTML = Object.values(({}).items || {})[0] || '';
      `, { z3: false });
      const ppSinks = rNestedArrGadgets.taintFlows.filter(
        f => (f.via || []).some(v => v.kind === 'prototype-pollution' && v.target === 'Object.prototype')
      );
      assert(ppSinks.length >= 5,
        'all 5 nested-array/object PP gadgets ([...a].join, ""+a, a.slice()[0], JSON.stringify, Object.values) must preserve prototype-pollution via, got ' + ppSinks.length);

      // Adversarial 1: Untainted field on polluted nested object + direct taint MUST NOT leak prototype-pollution via
      const rNoViaLeak = await api.analyze(`
        Object.prototype.cfg = { safe: 'ok', bad: location.hash };
        const cleanField = ({}).cfg.safe;
        document.body.innerHTML = cleanField + location.search;
      `, { z3: false });
      assert(rNoViaLeak.taintFlows.length >= 1,
        'direct location.search must still report a flow');
      assert(rNoViaLeak.taintFlows.every(f => !(f.via || []).some(v => v.kind === 'prototype-pollution')),
        'untainted field on polluted object combined with direct taint must not fabricate prototype-pollution via');

      // 2. Pillar 2: Pure dynIdx on built-in heap cells + backing ArrayBuffer invalidation + ECMA-262 §10.1.8 dynamic getters
      const rBuiltinDynIdx = await api.analyze(`
        const ab = new ArrayBuffer(4);
        const u8 = new Uint8Array(ab);
        const dv = new DataView(ab);
        const k = Math.random() > 0.5 ? 0 : 1;
        const first = u8[k];
        dv.setUint8(0, Number(location.hash.slice(1)));
        const second = u8[k];
        if (first === 0) document.body.innerHTML = String(second);
      `, { z3: false });
      assert(!rBuiltinDynIdx.partial && rBuiltinDynIdx.taintFlows.length >= 1,
        'backing ArrayBuffer mutation via DataView must reflect into subsequent TypedArray dynamic index reads');

      const rDynOwnGetter = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const o = { get secret() { return location.hash; }, ok: 'safe' };
        document.body.innerHTML = o[k] || '';
      `, { z3: false });
      assert(rDynOwnGetter.taintFlows.length >= 1,
        'dynamic index read o[k] must invoke own getter');

      const rDynProtoGetter = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const proto = { get secret() { return location.hash; } };
        const o = Object.create(proto);
        o.ok = 'safe';
        document.body.innerHTML = o[k] || '';
      `, { z3: false });
      assert(rDynProtoGetter.taintFlows.length >= 1,
        'dynamic index read o[k] must invoke inherited prototype getter');

      const rDynShadowedGetter = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const proto = { get secret() { return location.hash; } };
        const o = Object.create(proto);
        o.secret = 'safe';
        document.body.innerHTML = o[k] || '';
      `, { z3: false });
      assertEqual(rDynShadowedGetter.taintFlows.length, 0,
        'own property shadowing inherited getter must not invoke shadowed getter on dynamic index read');

      const rDynThrowGetterAdv = await api.analyze(`
        const k = new URLSearchParams(location.search).get('k') || 'a';
        const o = {
          get boom() { throw new Error('boom'); },
          ok: location.hash,
        };
        document.body.innerHTML = o[k] || '';
      `, { z3: false });
      assert(rDynThrowGetterAdv.taintFlows.length >= 1,
        'throwing sibling getter during dynamic index read must not kill non-throwing sibling property flow');

      // 3. Pillar 3: Demand-driven splitOutputs coalescing (preserving tested literals and heap-mutating splits)
      const rSplitCoalesce = await api.analyze(`
        function classify(v) {
          if (v === null) return 'null';
          if (Array.isArray(v)) return 'array';
          if (v instanceof Date) return 'date';
          if (v instanceof RegExp) return 'regexp';
          return typeof v;
        }
        const x = Math.random() > 0.5 ? { v: location.hash } : (Math.random() > 0.5 ? new Date() : 42);
        const tag = classify(x);
        if (tag === 'object') {
          document.getElementById('a').innerHTML = x.v || '';
        }
        if (tag === 'number') {
          document.getElementById('b').innerHTML = typeof x === 'number' ? String(x) : location.hash;
        }
      `, { z3: false });
      assert(!rSplitCoalesce.partial && rSplitCoalesce.taintFlows.length === 1,
        'demand-driven split coalescing must preserve tested literal splits without losing object taint or leaking number branch');

      const rSplitMutAdv = await api.analyze(`
        let box = { v: '' };
        function tagAndMut(flag) {
          if (flag === 1) { box.v = location.hash; return 'alpha'; }
          if (flag === 2) return 'beta';
          return 'gamma';
        }
        const t = tagAndMut(Math.random() > 0.5 ? 1 : (Math.random() > 0.5 ? 2 : 3));
        if (t !== 'other') {
          document.body.innerHTML = box.v;
        }
      `, { z3: false });
      assert(rSplitMutAdv.taintFlows.length >= 1,
        'heap-mutating split output must never be coalesced away even when its return literal is untested');

      // 4. Pillar 4: disjunct() constrained-Opaque subsumption & collapseBucketToOpaque order-independent key exclusions
      const pureStr = D.opaque([], 'String');
      const guardedStr = D.withSanitizedFor(D.opaque([], 'String'), new Set(['!__proto__', '!prototype', '!constructor']));
      const constrainedStr = Object.freeze(Object.assign({}, pureStr, { strPattern: { kind: 'prefix', value: 'x' } }));
      const subsumed = D.disjunct([pureStr, constrainedStr]);
      assertEqual(subsumed.kind, D.V.OPAQUE,
        'pure Opaque(String) must subsume same-label constrained strPattern Opaque(String) in disjunct()');
      const taintedConstrained = D.withLabels(constrainedStr, new Set(['url']));
      const notSubsumed = D.disjunct([pureStr, taintedConstrained]);
      assertEqual(notSubsumed.kind, D.V.DISJUNCT,
        'pure untainted Opaque(String) must NOT subsume tainted Opaque(String) in disjunct()');

      // Order-independent collapseBucketToOpaque: concrete siblings ("", "a") before guarded Opaque retain exclusions
      const mixedDisj = D.disjunct([D.concrete('', 'string'), D.concrete('a', 'string'), guardedStr]);
      const widenedKeep = D.widen(D.concrete('', 'string'), mixedDisj);
      assert(widenedKeep.sanitizedFor && widenedKeep.sanitizedFor.has('!__proto__') &&
        widenedKeep.sanitizedFor.has('!prototype') && widenedKeep.sanitizedFor.has('!constructor'),
        'collapseBucketToOpaque must retain shared key exclusions when concrete siblings precede guarded Opaque');

      // Adversarial: including concrete "__proto__" MUST drop !__proto__ while keeping !prototype & !constructor
      const badDisj = D.disjunct([D.concrete('__proto__', 'string'), D.concrete('a', 'string'), guardedStr]);
      const widenedDrop = D.widen(D.concrete('', 'string'), badDisj);
      assert(!widenedDrop.sanitizedFor || !widenedDrop.sanitizedFor.has('!__proto__'),
        'collapseBucketToOpaque must drop !__proto__ when concrete "__proto__" is present in the bucket');
      assert(widenedDrop.sanitizedFor && widenedDrop.sanitizedFor.has('!prototype') &&
        widenedDrop.sanitizedFor.has('!constructor'),
        'collapseBucketToOpaque must still retain !prototype and !constructor when only "__proto__" violates');

      // End-to-end Set.has blocklist + parts.push loop (dot-prop@7.2.0 pattern)
      const rSetPartsSafe = await api.analyze(`
        const disallowed = new Set(['__proto__', 'prototype', 'constructor']);
        function parsePath(path) {
          const parts = [];
          let cur = '';
          for (let i = 0; i < path.length; i++) {
            const ch = path[i];
            if (ch === '.') {
              if (disallowed.has(cur)) return [];
              parts.push(cur);
              cur = '';
            } else {
              cur += ch;
            }
          }
          if (disallowed.has(cur)) return [];
          parts.push(cur);
          return parts;
        }
        const qs = new URLSearchParams(location.search);
        const segs = parsePath(qs.get('p') || 'banner');
        const out = {};
        let cur = out;
        for (let i = 0; i < segs.length; i++) {
          const k = segs[i];
          if (i === segs.length - 1) cur[k] = qs.get('v') || '';
          else { if (!cur[k]) cur[k] = {}; cur = cur[k]; }
        }
        document.getElementById('pp').innerHTML = ({}).banner || 'clean';
        document.getElementById('direct').innerHTML = out.banner || '';
      `, { z3: false });
      assert(!rSetPartsSafe.partial && rSetPartsSafe.taintFlows.length === 1 &&
        rSetPartsSafe.taintFlows.every(f => !(f.via || []).some(v => v.kind === 'prototype-pollution')),
        'Set.has blocklist + parts.push loop must report 0 PP flows and 1 direct flow');

      // 5. Pillar 5: True iterative Bourdoncle WTO ordering on nested loops
      const { OP } = require('../src/ir.js');
      const wtoMod = buildModule(`
        function nested(n, m) {
          let acc = 0;
          for (let i = 0; i < n; i++) {
            for (let j = 0; j < m; j++) {
              acc += j;
            }
            acc += 100;
          }
          return acc;
        }
      `, 'wto-test.js');
      const nestedFn = wtoMod.functions.find(f => f.name === 'nested');
      assert(nestedFn && nestedFn.cfg, 'nested function must lower to a CFG');
      const wtoPos = Liveness.computeReversePostorder(nestedFn.cfg);
      assert(wtoPos instanceof Map && wtoPos.size >= 4, 'Bourdoncle WTO must return a Map of reachable block indices');
      const seenIdx = new Set(wtoPos.values());
      assertEqual(seenIdx.size, wtoPos.size, 'Bourdoncle WTO must assign unique indices to every reachable block');
      // Locate the block computing `acc += 100` (outer loop continuation after inner loop)
      // and the block computing `acc += j` (inner loop body).
      let innerBodyId = null;
      let afterInnerId = null;
      for (const [bid, blk] of nestedFn.cfg.blocks) {
        for (const ins of (blk.instructions || [])) {
          if (ins.op === OP.CONST && ins.value === 100) afterInnerId = bid;
        }
      }
      for (const [bid, blk] of nestedFn.cfg.blocks) {
        if (bid === afterInnerId) continue;
        for (const ins of (blk.instructions || [])) {
          if (ins.op === OP.BIN_OP && ins.operator === '+' && wtoPos.has(bid)) {
            if (wtoPos.get(bid) < wtoPos.get(afterInnerId)) innerBodyId = bid;
          }
        }
      }
      assert(afterInnerId && innerBodyId && wtoPos.get(innerBodyId) < wtoPos.get(afterInnerId),
        'Bourdoncle WTO must order inner-loop body strictly before outer-loop post-inner continuation');

      // 6. Pillar 6: Cell-dependency callback wakeup across 40 unrelated handlers + producer/consumer
      const cbLines = [
        'const shared = { msg: "init" };',
        'const sinks = [];',
      ];
      for (let i = 0; i < 40; i++) {
        cbLines.push(`const local${i} = { c: 0 };`);
        cbLines.push(`document.getElementById('b${i}').addEventListener('click', () => { local${i}.c++; });`);
      }
      cbLines.push(`document.getElementById('consumer').addEventListener('click', () => { document.getElementById('out').innerHTML = shared.msg; });`);
      cbLines.push(`document.getElementById('producer').addEventListener('click', () => { shared.msg = location.hash; });`);
      const rCellWakeup = await api.analyze(cbLines.join('\n'), { z3: false });
      assert(!rCellWakeup.partial && rCellWakeup.taintFlows.length >= 1,
        'cell-dependency callback wakeup must propagate shared-state taint from late producer to early consumer across 40 unrelated handlers');

      // 7. Pillar 7: Joint product-lattice Tarski fixpoint for 3-way mutual recursion
      const rMutualRec = await api.analyze(`
        function stepA(node, depth) {
          if (!node || depth <= 0) return '';
          return stepB(node.next, depth - 1) || (node.val || '');
        }
        function stepB(node, depth) {
          if (!node || depth <= 0) return '';
          return stepC(node.next, depth - 1) || (node.val || '');
        }
        function stepC(node, depth) {
          if (!node || depth <= 0) return '';
          return stepA(node.next, depth - 1) || (node.val || '');
        }
        const tree = JSON.parse(new URLSearchParams(location.search).get('tree') || '{}');
        const depth = Number(new URLSearchParams(location.search).get('d') || '5');
        document.body.innerHTML = stepA(tree, depth);
      `, { z3: false, profile: true });
      assert(!rMutualRec.partial && rMutualRec.taintFlows.length >= 1,
        '3-way mutually recursive cycle stepA -> stepB -> stepC -> stepA must converge and detect taint');
      const recFps = (rMutualRec.stats && rMutualRec.stats.worklist && rMutualRec.stats.worklist.recFixpoints) || [];
      const uniqueHeadFns = new Set(recFps.map(e => e.fnId));
      assertEqual(uniqueHeadFns.size, 1,
        '3-way mutually recursive SCC must converge under a single joint outermost fixpoint head (0 nested fixpoints), got ' + uniqueHeadFns.size);
      assert(recFps.length >= 1 && recFps[recFps.length - 1].converged === true,
        '3-way mutually recursive SCC outermost fixpoint must converge cleanly');
    },
  },
];

module.exports = { tests };





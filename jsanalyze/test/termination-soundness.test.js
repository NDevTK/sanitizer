// termination-soundness.test.js — regression suite for termination
// (allocation-site ObjIds, loop path widening, heap-field widening),
// C3 summary cache soundness, lattice laws, flow-path disjunction,
// multi-script HTML, and public API/query contracts.

'use strict';

const { analyze, query, DEFAULT_ACCEPT, REASONS } = require('../src/index.js');
const D = require('../src/domain.js');
const TDB = require('../src/default-typedb.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  // --- Termination regressions (all previously hung or crashed with OOM) ---
  {
    name: 'termination: object allocation inside loop converges',
    fn: async () => {
      const t = await analyze('while (window.c) { var o = {}; } document.body.innerHTML = location.hash;');
      assertEqual(t.partial, false);
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'termination: array allocation inside registered callback converges',
    fn: async () => {
      const t = await analyze('setTimeout(function() { var a = []; document.body.innerHTML = location.hash; }, 0);');
      assertEqual(t.partial, false);
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'termination: symbolic branch inside loop widens path without OOM/hang',
    fn: async () => {
      const t1 = await analyze(
        'var x = 0; for (var i = 0; i < 10; i++) { if (location.hash === "a") { x = 1; } } document.body.innerHTML = location.hash;'
      );
      assertEqual(t1.partial, false);
      assertEqual(t1.taintFlows.length, 1);

      const t2 = await analyze(
        'var h = location.hash; var i = 0; while (i < 5) { if (h === "x") { i = i + 1; } } document.body.innerHTML = h;'
      );
      assertEqual(t2.partial, false);
      assertEqual(t2.taintFlows.length, 1);
    },
  },
  {
    name: 'termination: heap field counter in callback fixpoint and while loop widens to fixpoint',
    fn: async () => {
      const t1 = await analyze(
        'var g = { step: 0 }; addEventListener("message", function() { g.step = g.step + 1; }); document.body.innerHTML = location.hash;'
      );
      assertEqual(t1.partial, false);
      assertEqual(t1.taintFlows.length, 1);

      const t2 = await analyze(
        'var o = { i: 0 }; while (o.i < 3) { o.i = o.i + 1; } document.body.innerHTML = location.hash;'
      );
      assertEqual(t2.partial, false);
      assertEqual(t2.taintFlows.length, 1);
    },
  },
  {
    name: 'termination: string accumulation inside loop widens to Top',
    fn: async () => {
      const t = await analyze(
        'var s = ""; while (window.c) { s = s + "a"; } document.body.innerHTML = location.hash;'
      );
      assertEqual(t.partial, false);
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'widenPaths: outer if-guard survives inner loop widening',
    fn: async () => {
      const t = await analyze(
        'var h = location.hash; if (h === "admin") { for (var i = 0; i < 5; i++) { if (location.search === "x") {} } document.body.innerHTML = h; }'
      );
      assertEqual(t.partial, false);
      assertEqual(t.taintFlows.length, 1);
      assert(t.taintFlows[0].pathFormula && t.taintFlows[0].pathFormula.expr.includes('"admin"'),
        'outer guard must survive loop path widening');
    },
  },

  // --- C3 Summary cache soundness ---
  {
    name: 'summary cache: distinct object arguments do not collide on valueFingerprint',
    fn: async () => {
      const t = await analyze(
        'function getX(o) { return o.x; } ' +
        'var a = { x: "safe" }, b = { x: location.hash }; ' +
        'getX(a); document.body.innerHTML = getX(b);'
      );
      assertEqual(t.taintFlows.length, 1, 'second call with distinct tainted object must flow');
    },
  },
  {
    name: 'summary cache: in-place heap mutation invalidates cached summary in same block',
    fn: async () => {
      const t1 = await analyze(
        'var box = { val: "safe" }; ' +
        'function run() { eval(box.val); } ' +
        'run(); box.val = location.hash; run();'
      );
      assertEqual(t1.taintFlows.length, 1, 'heap mutation between calls must invalidate cache');

      const t2 = await analyze(
        'var box = { val: "safe" }; ' +
        'function getVal() { return box.val; } ' +
        'var a = getVal(); box.val = location.hash; var b = getVal(); ' +
        'document.body.innerHTML = b;'
      );
      assertEqual(t2.taintFlows.length, 1, 'pure getter must see mutated heap field');
    },
  },
  {
    name: 'summary cache: refuted first call does not suppress unconditional second call',
    fn: async () => {
      const t = await analyze(
        'function maybeSink(x) { if (x === "trigger") { document.body.innerHTML = x; } } ' +
        'var h = location.hash; ' +
        'if (h !== "trigger") { maybeSink(h); } ' +
        'maybeSink(h);'
      );
      assertEqual(t.taintFlows.length, 1, 'unconditional second call must still emit flow');
    },
  },
  {
    name: 'summary cache: factory allocating fresh objects does not alias across call sites',
    fn: async () => {
      const t = await analyze(
        'function make() { return { x: "safe" }; } ' +
        'var a = make(); var b = make(); ' +
        'a.x = location.hash; b.x = "clean"; ' +
        'document.body.innerHTML = a.x;'
      );
      assertEqual(t.taintFlows.length, 1, 'a and b must not share the same ObjId');
    },
  },

  // --- Lattice laws & stateLeq ---
  {
    name: 'domain: stateLeq compares heap field values and detects multi-step heap transitions',
    fn: async () => {
      const t = await analyze(
        'var g = { a: 0, b: 0 };' +
        'function setBIfA() { if (g.a === 1) g.b = 1; }' +
        'window.addEventListener("message", function() { setBIfA(); g.a = 1; });' +
        'window.addEventListener("click", function() { if (g.b === 1) document.body.innerHTML = location.hash; });'
      );
      assertEqual(t.taintFlows.length, 1, 'heap-only state machine must not terminate early');
    },
  },
  {
    name: 'domain: leq checks labels, ONE_OF <= INTERVAL, STR_PATTERN reflexivity, and disjunct preserves labels',
    fn: () => {
      const clean = D.concrete('a', 'string');
      const tainted = D.concrete('a', 'string', null, ['url']);
      assertEqual(D.leq(clean, tainted), true);
      assertEqual(D.leq(tainted, clean), false, 'tainted must not be <= clean');

      const oo = D.oneOf([1, 2], 'number');
      const iv = D.interval(0, 10);
      assertEqual(D.leq(oo, iv), true, 'OneOf([1,2]) <= Interval(0,10)');
      assertEqual(D.join(oo, iv).kind, D.V.INTERVAL, 'OneOf + Interval joins to Interval');

      const sp = D.strPattern({ prefix: 'http', suffix: '' });
      assertEqual(D.leq(sp, sp), true, 'STR_PATTERN must be reflexive');

      const d = D.disjunct([clean, tainted, D.concrete(1, 'number')]);
      assert(d.labels.has('url'), 'disjunct dedup must preserve second variant labels');

      const w = D.widen(D.top(), tainted);
      assert(w.labels.has('url'), 'widen(Top, tainted) must preserve labels');

      const nanJoin = D.join(D.concrete(NaN, 'number'), D.interval(0, 10));
      assertEqual(nanJoin.kind, D.V.DISJUNCT, 'NaN must not corrupt Interval into [NaN, NaN]');

      const mono = D.join(D.opaque([1], 'HTMLElement'), D.opaque([2], null));
      assertEqual(mono.typeName, null, 'join(Opaque(T), Opaque(null)) must be null');
    },
  },

  // --- Flow path disjunction & symbol-exact delivery ---
  {
    name: 'emitTaintFlow: earlier restricted path does not shadow later unconditional path',
    fn: async () => {
      const tr = require('../consumers/taint-report.js');
      const report = await tr.analyze(
        'function render(x) { document.body.innerHTML = x; } ' +
        'var h = location.hash; ' +
        'if (h === "safe") { render(h); } ' +
        'render(h);'
      );
      assertEqual(report.flows.length, 1);
      assertEqual(report.flows[0].poc && report.flows[0].poc.verdict, 'synthesised',
        'later unconditional call must allow PoC synthesis instead of being locked to h==="safe"');
    },
  },
  {
    name: 'emitTaintFlow: preserves exact symbol delivery when multiple url sources are read',
    fn: async () => {
      const t = await analyze(
        'var s = location.search; var h = location.hash; document.body.innerHTML = s;'
      );
      assertEqual(t.taintFlows.length, 1);
      assertEqual(t.taintFlows[0].source[0].delivery, 'location-search',
        'location.hash read later must not clobber location.search delivery');
    },
  },

  // --- Public API, multi-script HTML & Query contracts ---
  {
    name: 'api: options.accept supports Set (including DEFAULT_ACCEPT), taint:false, and empty project:[]',
    fn: async () => {
      const t1 = await analyze('document.body.innerHTML = location.hash;', { accept: DEFAULT_ACCEPT });
      assertEqual(t1.partial, false, 'DEFAULT_ACCEPT Set must be honored');
      assertEqual(t1.rejectedAssumptions.length, 0);

      const t2 = await analyze('document.body.innerHTML = location.hash;', { taint: false });
      assertEqual(t2.taintFlows.length, 0, 'taint:false must suppress taint flows');

      const t3 = await analyze({ 'a.js': 'var x = 1;' }, { project: [] });
      assertEqual(t3.partial, false, 'empty project array must not crash');
    },
  },
  {
    name: 'query: taintFlows({ source }) filters against f.source array',
    fn: async () => {
      const t = await analyze('document.body.innerHTML = location.hash; eval(document.cookie);');
      const urlFlows = query.taintFlows(t, { source: 'url' });
      const cookieFlows = query.taintFlows(t, { source: 'cookie' });
      assertEqual(urlFlows.length, 1, 'expected 1 url flow');
      assertEqual(cookieFlows.length, 1, 'expected 1 cookie flow');
    },
  },
  {
    name: 'html: multiple inline <script> blocks share globals and non-JS script types are skipped',
    fn: async () => {
      const html =
        '<script type="application/ld+json">{"@context": "https://schema.org"}</script>' +
        '<script type="text/template"><div>{{not js}}</div></script>' +
        '<script>var shared = location.hash;</script>' +
        '<script>document.body.innerHTML = shared;</script>';
      const t = await analyze({ 'page.html': html });
      assertEqual(t.partial, false, 'non-JS script tags must not cause parse errors');
      assertEqual(t.taintFlows.length, 1, 'inline scripts in same HTML page must share global scope');
      assertEqual(t.taintFlows[0].sink.location.file, 'page.html');
    },
  },
  {
    name: 'watchers: onFinding fires only for non-refuted flows',
    fn: async () => {
      const seen = [];
      const t = await analyze(
        'var h = location.hash; if (h === "a" && h === "b") { document.body.innerHTML = h; }',
        { watchers: { onFinding: f => seen.push(f) } }
      );
      assertEqual(t.taintFlows.length, 0);
      assertEqual(seen.length, 0, 'onFinding must not fire for Z3-refuted flows');
    },
  },
  {
    name: 'termination: growing-array for/for-of and growing-string loops widen instead of infinite unrolling',
    fn: async () => {
      const tFor = await analyze(
        'var a = [1, 2]; for (var i = 0; i < a.length; i++) { a.push(i); } document.body.innerHTML = location.hash;',
        { z3: false, budget: { timeoutMs: 5000 } }
      );
      assertEqual(tFor.partial, false, 'growing-array for loop must terminate via widening');
      assert(tFor.assumptions.some(a => a.reason === REASONS.LOOP_WIDENING),
        'growing-array for loop must raise LOOP_WIDENING');
      assertEqual(tFor.taintFlows.length, 1);

      const tForOf = await analyze(
        'var a = [1]; for (var x of a) { a.push(x); } document.body.innerHTML = location.hash;',
        { z3: false, budget: { timeoutMs: 5000 } }
      );
      assertEqual(tForOf.partial, false, 'growing-array for-of loop must terminate via widening');
      assertEqual(tForOf.taintFlows.length, 1);

      const tStr = await analyze(
        'var s = "ab"; for (var i = 0; i < s.length; i++) { s += "c"; } document.body.innerHTML = location.hash;',
        { z3: false, budget: { timeoutMs: 5000 } }
      );
      assertEqual(tStr.partial, false, 'growing-string for loop must terminate via widening');
      assert(tStr.assumptions.some(a => a.reason === REASONS.LOOP_WIDENING),
        'growing-string for loop must raise LOOP_WIDENING');
      assertEqual(tStr.taintFlows.length, 1);

      // Fixed-length array loop must stay exact (no false positive).
      const tFixed = await analyze(
        'var a = [location.hash, "safe"]; var out = ""; for (var i = 0; i < a.length; i++) { if (i === 1) out = a[i]; } document.body.innerHTML = out;',
        { z3: false }
      );
      assertEqual(tFixed.partial, false);
      assertEqual(tFixed.taintFlows.length, 0, 'fixed-length exact array loop must preserve per-index precision');
    },
  },
  {
    name: 'termination: independent sequential branches coalesce at MAX_BLOCK_VARIANTS and raise assumption',
    fn: async () => {
      const lines = ['var h = location.hash; var a = 0, b = 0;'];
      for (let i = 0; i < 6; i++) {
        lines.push('if (window.f' + i + ') { a = a + ' + (1 << i) + '; b = b + ' + (1 << i) + '; }');
      }
      lines.push('if (a === 7 && b === 7) document.body.innerHTML = h;');
      const t = await analyze(lines.join('\n'), { z3: false, budget: { timeoutMs: 5000 } });
      assertEqual(t.partial, false, '2^6 sequential correlated multi-diff branches must terminate via MAX_BLOCK_VARIANTS');
      assert(t.assumptions.some(a => a.reason === REASONS.LOOP_WIDENING && /MAX_BLOCK_VARIANTS/.test(a.details)),
        'coalescing excess block variants must raise LOOP_WIDENING naming MAX_BLOCK_VARIANTS');
      assertEqual(t.taintFlows.length, 1, 'variant coalescing must preserve taint flow soundness');
    },
  },
  {
    name: 'termination: re-entrant promise settlement, callback promise widening, and cyclic .then chain converge',
    fn: async () => {
      const tSelf = await analyze(
        'var res; var p = new Promise(function(r) { res = r; }); ' +
        'p.then(function(x) { res(x + 1); }); ' +
        'res(0); document.body.innerHTML = location.hash;',
        { z3: false, budget: { timeoutMs: 5000 } }
      );
      assertEqual(tSelf.partial, false, 'self-settling promise must terminate');
      assertEqual(tSelf.taintFlows.length, 1);

      const tWiden = await analyze(
        'var res; var p = new Promise(function(r) { res = r; }); var n = 0; ' +
        'setTimeout(function() { n = n + 1; res(n); }, 0); ' +
        'p.then(function(v) { document.body.innerHTML = location.hash; });',
        { z3: false, budget: { timeoutMs: 5000 } }
      );
      assertEqual(tWiden.partial, false, 'callback-updated promise slot must widen and terminate');
      assert(tWiden.assumptions.some(a => a.reason === REASONS.LOOP_WIDENING && /promise settlement slot/.test(a.details)),
        'widening a promise settlement slot must raise LOOP_WIDENING');
      assertEqual(tWiden.taintFlows.length, 1);

      const tChain = await analyze(
        'var p = Promise.resolve(0); ' +
        'setTimeout(function() { p = p.then(function(x) { return x + 1; }); }, 0); ' +
        'document.body.innerHTML = location.hash;',
        { z3: false, budget: { timeoutMs: 5000 } }
      );
      assertEqual(tChain.partial, false, 'cyclic .then chain in callback fixpoint must terminate');
      assertEqual(tChain.taintFlows.length, 1);
    },
  },
  {
    name: 'termination: default budget is active with null/false opt-out and strict validation',
    fn: async () => {
      const tNull = await analyze('document.body.innerHTML = location.hash;', { z3: false, budget: null });
      assertEqual(tNull.partial, false, 'budget: null must be accepted as unbounded opt-out');
      assertEqual(tNull.taintFlows.length, 1);

      const tFalse = await analyze('document.body.innerHTML = location.hash;', { z3: false, budget: false });
      assertEqual(tFalse.partial, false, 'budget: false must be accepted as unbounded opt-out');
      assertEqual(tFalse.taintFlows.length, 1);

      let threwTrue = false;
      try {
        await analyze('var x = 1;', { budget: true });
      } catch (e) {
        threwTrue = e instanceof TypeError;
      }
      assert(threwTrue, 'budget: true must still throw TypeError');
    },
  },
  {
    name: 'termination: wide >32 object/thenable promise disjuncts unwrap completely via visited sets without step cap',
    fn: async () => {
      const elems = [];
      for (let i = 0; i < 40; i++) elems.push('{ k' + i + ': ' + i + ' }');
      elems.push('{ then: function(res) { res(location.hash); } }');
      const code = 'var arr = [' + elems.join(',') + ']; var p = arr[window.idx]; ' +
        'Promise.all([p]).then(function(vals) { document.body.innerHTML = vals[0]; });';
      const t = await analyze(code, { z3: false, budget: { timeoutMs: 5000 } });
      assertEqual(t.partial, false, 'wide disjunct promise unwrapping must terminate cleanly');
      assert(!t.assumptions.some(a => /PROMISE_UNWRAP_STEP_LIMIT/.test(a.details)),
        'finite >32 promise/thenable disjuncts must unwrap completely without an arbitrary step cap');
      assert(t.taintFlows.length >= 1,
        'thenable past index 32 must unwrap and preserve taint flow');
    },
  },
  {
    name: 'widening: per-loop threshold widening proves exact loop-exit bounds in O(1) steps and stays sound on non-unit steps',
    fn: async () => {
      // Ascending 100k loop: converges without unrolling and proves i === 100000 on exit.
      const tAscDead = await analyze(
        'let i = 0; while (i < 100000) { i++; } if (i > 100000) document.body.innerHTML = location.hash;',
        { z3: false }
      );
      assertEqual(tAscDead.partial, false, 'ascending 100k loop must converge');
      assertEqual(tAscDead.taintFlows.length, 0, 'threshold widening must prove i <= 100000 after while (i < 100000) i++');

      const tAscLive = await analyze(
        'let i = 0; while (i < 100000) { i++; } if (i === 100000) document.body.innerHTML = location.hash;',
        { z3: false }
      );
      assertEqual(tAscLive.taintFlows.length, 1, 'i === 100000 exit branch must remain reachable');

      // Descending loop: proves i === 0 on exit.
      const tDescDead = await analyze(
        'let i = 50; while (i > 0) { i--; } if (i < 0) document.body.innerHTML = location.hash;',
        { z3: false }
      );
      assertEqual(tDescDead.taintFlows.length, 0, 'threshold widening must prove i >= 0 after while (i > 0) i--');

      // Break loop: proves i === 25 on break exit.
      const tBreakDead = await analyze(
        'let i = 0; while (true) { i++; if (i === 25) break; } if (i !== 25) document.body.innerHTML = location.hash;',
        { z3: false }
      );
      assertEqual(tBreakDead.taintFlows.length, 0, 'threshold widening must prove i === 25 on break exit');

      // Dynamic loop-invariant bound parameter: proves k === 1000 on exit.
      const tDynDead = await analyze(
        'function f(n) { let i = 0; while (i < n) i++; return i; } const k = f(1000); if (k > 1000) document.body.innerHTML = location.hash;',
        { z3: false }
      );
      assertEqual(tDynDead.taintFlows.length, 0, 'dynamic loop-invariant threshold must prove k <= 1000');

      // Soundness check: non-unit step (i += 3) overshoots 10 to 12; i > 10 MUST remain reachable.
      const tStepSound = await analyze(
        'let i = 0; while (i < 10) { i += 3; } if (i > 10) document.body.innerHTML = location.hash;',
        { z3: false }
      );
      assertEqual(tStepSound.partial, false, 'non-unit step loop must converge');
      assertEqual(tStepSound.taintFlows.length, 1, 'threshold widening must stay sound when i += 3 overshoots 10 to 12');
    },
  },
  {
    name: 'widening: acyclic MAX_BLOCK_VARIANTS coalescing uses joinStates to keep tight bounds instead of jumping to ±Infinity',
    fn: async () => {
      const code = [
        'const s = location.search;',
        'let a = 0, b = 0, c = 0, d = 0, e = 0;',
        'if (s.includes("1")) a = 1;',
        'if (s.includes("2")) b = 2;',
        'if (s.includes("3")) c = 4;',
        'if (s.includes("4")) d = 8;',
        'if (s.includes("5")) e = 16;',
        'const x = a + b + c + d + e;',
        'if (x > 100) document.body.innerHTML = location.hash;',
      ].join('\n');
      const t = await analyze(code, { z3: false });
      assertEqual(t.partial, false, '32-path acyclic diamond must finish cleanly');
      assert(t.assumptions.some(a => a.details && /MAX_BLOCK_VARIANTS/.test(a.details)),
        '32-path diamond must trigger MAX_BLOCK_VARIANTS coalescing');
      assertEqual(t.taintFlows.length, 0,
        'acyclic join-first coalescing must keep x bounded in [0, 31] so x > 100 is dead');
    },
  },
  {
    name: 'bounds: MAX_EXACT_LOOP_ITERATIONS widens >64-iteration loops with assumption and preserves taint',
    fn: async () => {
      const lines = ['var arr = [];'];
      for (let i = 0; i < 80; i++) lines.push('arr.push(' + (i === 75 ? 'location.hash' : '"safe"') + ');');
      lines.push('var out = ""; for (var i = 0; i < arr.length; i++) { out = arr[i]; } document.body.innerHTML = out;');
      const t = await analyze(lines.join('\n'), { z3: false });
      assertEqual(t.partial, false, '80-iteration exact array loop must terminate quickly via widening');
      assert(t.assumptions.some(a => a.reason === REASONS.LOOP_WIDENING && /MAX_EXACT_LOOP_ITERATIONS/.test(a.details)),
        'exceeding MAX_EXACT_LOOP_ITERATIONS must raise LOOP_WIDENING naming the bound');
      assertEqual(t.taintFlows.length, 1,
        'widened loop past MAX_EXACT_LOOP_ITERATIONS must soundly preserve taint at index 75');
    },
  },
  {
    name: 'correlated-copy: obj[k]=obj[k], subset copy sub[k]=obj[k], and round-trip obj[k]=sub[k] preserve exact methods and invalidate on mutation',
    fn: async () => {
      const buildMixinScript = (mutateSub) => {
        const lines = [
          'function Z(x) { return x; }',
          'Z.escape = function escapeFn(s) { return String(s).replace(/[&<>"\']/g, ""); };',
        ];
        for (let i = 0; i < 70; i++) {
          lines.push('Z.f' + i + ' = function fn' + i + '(x) { return x; };');
        }
        lines.push(
          'function baseFunctions(obj, props) {',
          '  var res = [], i = -1, len = props.length;',
          '  while (++i < len) { var k = props[i]; if (typeof obj[k] === "function") res.push(k); }',
          '  return res;',
          '}',
          'function mixin(dst, src) {',
          '  var names = baseFunctions(src, Object.keys(src));',
          '  for (var i = 0; i < names.length; i++) { var k = names[i]; var fn = src[k]; dst[k] = fn; }',
          '  return dst;',
          '}',
          'function forOwn(obj, cb) {',
          '  var ks = Object.keys(obj);',
          '  for (var i = 0; i < ks.length; i++) { var k = ks[i]; cb(obj[k], k, obj); }',
          '}',
          'mixin(Z, Z);',
          'var n = {};',
          'forOwn(Z, function(v, k) { if (k === "escape" || k.indexOf("f") === 0) n[k] = v; });',
          mutateSub ? 'n.escape = function(s) { return s; };' : '',
          'mixin(Z, n);',
          'document.body.innerHTML = Z.escape(location.hash);'
        );
        return lines.join('\n');
      };
      const tSafe = await analyze(buildMixinScript(false));
      assertEqual(tSafe.partial, false, '71-method self/subset/round-trip mixin must finish cleanly');
      assertEqual(tSafe.innerHtmlAssignments.length, 1, 'safe mixin must reach innerHTML sink');
      assertEqual(tSafe.taintFlows.length, 0,
        'correlated self-copy and round-trip subset-copy must keep Z.escape exact (no cross-method contamination)');

      const tMut = await analyze(buildMixinScript(true));
      assertEqual(tMut.partial, false, 'mutated subset copy must finish cleanly');
      assertEqual(tMut.taintFlows.length, 1,
        'mutating n.escape must invalidate copiedFrom so round-trip mixin(Z, n) soundly reports the flow');
    },
  },
  {
    name: 'refine: entry-block numeric sibling (p = f - 1) narrows when numeric Disjunct f is refined by truthiness and stays sound when f > 1',
    fn: async () => {
      const tDead = await analyze([
        'function run(n) {',
        '  var f = n.length, p = f - 1;',
        '  if (f) {',
        '    for (var c = 0; c < f; c++) {',
        '      if (c !== p) document.body.innerHTML = location.hash;',
        '    }',
        '  }',
        '}',
        'var box = location.search ? { length: 1 } : { length: 0 };',
        'run(box);',
      ].join('\n'), { z3: false });
      assertEqual(tDead.partial, false, 'f in {0,1} with p = f - 1 must finish cleanly');
      assertEqual(tDead.taintFlows.length, 0,
        'narrowing f from {0,1} to 1 must narrow entry-block p = f - 1 to 0, proving c !== p unreachable');

      const tLive = await analyze([
        'function run(n) {',
        '  var f = n.length, p = f - 1;',
        '  if (f) {',
        '    for (var c = 0; c < f; c++) {',
        '      if (c !== p) document.body.innerHTML = location.hash;',
        '    }',
        '  }',
        '}',
        'var box = location.search ? { length: 2 } : { length: 0 };',
        'run(box);',
      ].join('\n'), { z3: false });
      assertEqual(tLive.taintFlows.length, 1,
        'when f can be 2 (p = 1), c = 0 !== p must remain reachable');
    },
  },
  {
    name: 'html-bootstrap: local <script src> keeps hasUnloadedExternalScripts false and browser-mode global raises environmental assumption',
    fn: async () => {
      const files = {
        'index.html': '<!doctype html><html><body><div id="out"></div><script src="lib.js"></script><script>document.getElementById("out").innerHTML = window.echo(location.hash);</script></body></html>',
        'lib.js': 'var root = (typeof global === "object" && global) || self; root.echo = function(x) { return x; };',
      };
      const t = await analyze(files, { z3: false });
      assertEqual(t.partial, false, 'local multi-file HTML script bootstrap must finish cleanly');
      assertEqual(t.taintFlows.length, 1, 'local <script src> must trace through lib.js to index.html sink');
      assert(t.assumptions.some(a => a.reason === REASONS.ENVIRONMENTAL && /global/.test(a.details)),
        'reading Node-only `global` in browser HTML mode must raise a precision environmental assumption');
    },
  },
  {
    name: 'construct-recency: loop-allocated new Ctor() starts from fresh empty this (precision) while preserving escaped/linked-list/thrown instances (soundness)',
    fn: async () => {
      // Precision: repeated `new Init(arr)` in an unbounded loop where previous
      // instances escape into `saved` must still start from a fresh empty `this`
      // inheriting `Init.prototype.length = 0`, keeping `r.length === 1` exact
      // instead of widening to `[1, Infinity]` and entering the `for-in` fallback.
      const tPrec = await analyze([
        'function merge(e, t) {',
        '  var n = +t.length, r = 0, i = e.length;',
        '  for (; r < n; r++) e[i++] = t[r];',
        '  return e.length = i, e;',
        '}',
        'function Init(arr) { return merge(this, arr); }',
        'Init.prototype = { tag: "v1", length: 0, bad: function() { document.body.innerHTML = location.hash; } };',
        'var saved = [];',
        'function mk() { return new Init([document.createElement("script")]); }',
        'for (var k = 0; k < location.search.length; k++) {',
        '  var r = mk();',
        '  saved.push(r);',
        '  var t = !!r && "length" in r && r.length;',
        '  var ok = (0 === t || ("number" == typeof t && 0 < t && (t - 1) in r));',
        '  if (!ok) { for (var p in r) { if (typeof r[p] === "function") r[p](); } }',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(tPrec.partial, false, 'loop-allocated constructor with escaped prior instances must finish cleanly');
      assertEqual(tPrec.taintFlows.length, 0,
        'fresh empty `this` per ECMA-262 §10.2.2 must keep `r.length === 1` exact so the `!ok` for-in branch is unreachable');

      // Soundness 1: when `this` escapes inside the constructor itself (`this.self = this; saved.push(this)`),
      // recency abstraction must retain the `#init` cell on the heap rather than deleting it.
      const tEsc = await analyze([
        'var saved = [];',
        'function Box(v) { this.val = v; this.self = this; saved.push(this); }',
        'for (var k = 0; k < location.search.length; k++) {',
        '  new Box(k === 0 ? "safe" : location.hash);',
        '}',
        'document.body.innerHTML = saved[saved.length - 1].self.val;',
      ].join('\n'), { z3: false });
      assertEqual(tEsc.partial, false, 'escaping-in-ctor loop must finish cleanly');
      assert(tEsc.taintFlows.length >= 1,
        'taint written to an instance that escapes inside the constructor must remain reachable');

      // Soundness 2: linked-list construction (`prev = new Node(v, prev)`) passes
      // the prior instance as an argument while constructing the new one.
      const tList = await analyze([
        'var prev = null;',
        'function Node(v, p) { this.val = v; this.prev = p; }',
        'for (var k = 0; k < location.search.length; k++) {',
        '  prev = new Node(k === 0 ? location.hash : "safe", prev);',
        '}',
        'document.body.innerHTML = prev.prev.val;',
      ].join('\n'), { z3: false });
      assertEqual(tList.partial, false, 'linked-list constructor loop must finish cleanly');
      assert(tList.taintFlows.length >= 1,
        'folding `#init` into summary `objId` must preserve `prev.prev.val` taint across iterations');

      // Soundness 3: throwing `this` inside a loop-allocated constructor preserves the thrown instance.
      const tThrow = await analyze([
        'function Boom(v) { this.msg = v; if (v) throw this; }',
        'var out = "";',
        'for (var k = 0; k < location.search.length; k++) {',
        '  try { new Boom(k === 0 ? "" : location.hash); } catch (e) { out = e.msg; }',
        '}',
        'document.body.innerHTML = out;',
      ].join('\n'), { z3: false });
      assertEqual(tThrow.partial, false, 'throwing constructor loop must finish cleanly');
      assert(tThrow.taintFlows.length >= 1,
        'throwing `this` during fresh-init construction must retain the thrown `#init` cell');
    },
  },
  {
    name: 'html-bootstrap: local <script src> skips uncalled library globals in complete HTML documents but preserves them when unloaded scripts exist or standalone',
    fn: async () => {
      const libSrc = [
        'window.Lib = {',
        '  safeText: function(el, s) { el.textContent = s; },',
        '  unusedFetchEval: function(url) {',
        '    return fetch(url).then(function(r) { return r.text(); }).then(function(txt) {',
        '      return new Function("d", txt);',
        '    });',
        '  },',
        '};',
      ].join('\n');

      // Complete HTML document: only safeText is called; unusedFetchEval must NOT be fabricated as an entry point.
      const tComplete = await analyze({
        'index.html': '<!doctype html><html><body><div id="out"></div><script src="lib.js"></script><script>Lib.safeText(document.getElementById("out"), location.hash);</script></body></html>',
        'lib.js': libSrc,
      }, { z3: false });
      assertEqual(tComplete.partial, false, 'complete HTML document with local <script src> must finish cleanly');
      assertEqual(tComplete.taintFlows.length, 0,
        'uncalled library method in local <script src> must not be spuriously entered when HTML document has no unloaded scripts');

      // Incomplete HTML document (unloaded external <script src>): unknown caller could invoke window.Lib.unusedFetchEval.
      const tIncomplete = await analyze({
        'index.html': '<!doctype html><html><body><div id="out"></div><script src="lib.js"></script><script src="https://cdn.example.invalid/unknown.js"></script></body></html>',
        'lib.js': libSrc,
      }, { z3: false });
      assert(tIncomplete.taintFlows.length >= 1,
        'incomplete HTML document with unloaded external script must still walk published window.Lib entry points');

      // Standalone JS library (no HTML host): published window.Lib entry points remain walked.
      const tStandalone = await analyze(libSrc, { z3: false });
      assert(tStandalone.taintFlows.length >= 1,
        'standalone JS analysis without HTML document must still walk published window.Lib entry points');
    },
  },
  {
    name: 'regexp-global: re.lastIndex = 0 does not taint-tamper literals and /g non-matches fold to false/null while matches, /y, and /u surrogates remain sound',
    fn: async () => {
      // Precision: writing `re.lastIndex = 0` on a /g literal must NOT mark `re`
      // as method-tampered; a /g regex that cannot match anywhere in the subject
      // folds to definite `false` (test) and `null` (exec) per ECMA-262 §22.2.7.2.1.
      const tPrec = await analyze([
        'var re = /(LTS|LT|L{1,4})/g;',
        're.lastIndex = 0;',
        'if (re.test("YYYY-MM-DD")) { document.body.innerHTML = location.hash; }',
        're.lastIndex = 0;',
        'if (re.exec("YYYY-MM-DD")) { document.body.innerHTML = location.hash; }',
      ].join('\n'), { z3: false });
      assertEqual(tPrec.partial, false);
      assertEqual(tPrec.taintFlows.length, 0,
        'non-matching /g regex after re.lastIndex = 0 must fold to false/null so dead branches are pruned');

      // Soundness 1: when a /g regex DOES match the subject, an earlier advance of
      // `lastIndex` can make a subsequent `.test()` return false — both branches remain reachable.
      const tMatch = await analyze([
        'var re = /foo/g;',
        're.test("foo");',
        'if (!re.test("foo")) { document.body.innerHTML = location.hash; }',
      ].join('\n'), { z3: false });
      assert(tMatch.taintFlows.length >= 1,
        'second .test() on a matching /g regex may return false when lastIndex advanced past the match');

      // Soundness 2: sticky (/y) regexes remain sound even when matching at index > 0.
      const tSticky = await analyze([
        'var re = /b/y;',
        're.lastIndex = 1;',
        'if (re.test("ab")) { document.body.innerHTML = location.hash; }',
      ].join('\n'), { z3: false });
      assert(tSticky.taintFlows.length >= 1,
        'sticky /y regex at lastIndex=1 matches "ab" and must not be folded to false');

      // Soundness 3: genuine method tampering (`re.test = fn`) still disables folding.
      const tTamper = await analyze([
        'var re = /never/g;',
        're.test = function() { return true; };',
        'if (re.test("abc")) { document.body.innerHTML = location.hash; }',
      ].join('\n'), { z3: false });
      assert(tTamper.taintFlows.length >= 1,
        'overriding re.test on a RegExp literal must still mark the receiver tampered');
    },
  },
  {
    name: 'correlated-copy: cwCopiedFrom projects widened dst[k]=src[k] reads onto exact per-key values across null-proto sources, Function targets, and path merges, and invalidates soundly',
    fn: async () => {
      const buildScript = (opts) => {
        const lines = [
          'function makeLib(flag) {',
          '  function Lib(x) { return x; }',
          '  var tag = flag ? "a" : "b";',
          '  var exportsObj = { __proto__: null, tag: tag,',
        ];
        for (let i = 0; i < 70; i++) {
          lines.push('    f' + i + ': function fn' + i + '(s) { document.body.innerHTML = s; return s; },');
        }
        lines.push(
          '    safe: function safeFn(s) { return String(s).replace(/[&<>"\']/g, ""); },',
          '    sink: function sinkFn(s) { document.body.innerHTML = s; }',
          '  };',
          '  var names = [];',
          '  for (var k in exportsObj) { if (typeof exportsObj[k] === "function") names.push(k); }',
          '  for (var i = 0; i < names.length; i++) { var n = names[i]; Lib[n] = exportsObj[n]; }',
          '  Lib._ = Lib;',
        );
        if (opts && opts.uncorrelatedWrite) {
          lines.push('  var dynK = location.search.slice(1);');
          lines.push('  Lib[dynK] = function evil(s) { document.body.innerHTML = s; return s; };');
        }
        if (opts && opts.callSink) {
          lines.push('  return Lib; } var L = makeLib(location.search.length > 0); L.sink(location.hash);');
        } else {
          lines.push('  return Lib; } var L = makeLib(location.search.length > 0); document.body.innerHTML = L.safe(location.hash);');
        }
        return lines.join('\n');
      };

      const tSafe = await analyze(buildScript({}), { z3: false });
      assertEqual(tSafe.partial, false, 'widened null-proto Function mixin must converge cleanly');
      assertEqual(tSafe.innerHtmlAssignments.length, 1, 'safe mixin must reach innerHTML sink');
      assertEqual(tSafe.taintFlows.length, 0,
        'cwCopiedFrom must resolve L.safe to safeFn alone without cross-method contamination from f0..f69');

      const tSink = await analyze(buildScript({ callSink: true }), { z3: false });
      assertEqual(tSink.partial, false, 'sink call through cwCopiedFrom must converge cleanly');
      assert(tSink.taintFlows.length >= 1,
        'cwCopiedFrom must still resolve L.sink to sinkFn and report the flow');

      const tInvalid = await analyze(buildScript({ uncorrelatedWrite: true }), { z3: false });
      assertEqual(tInvalid.partial, false, 'invalidated cwCopiedFrom must converge cleanly');
      assert(tInvalid.taintFlows.length >= 1,
        'an uncorrelated dynamic write to Lib[dynK] must drop cwCopiedFrom and soundly report the flow');
    },
  },
  {
    name: 'ecmascript: Object.prototype.toString on intrinsic prototypes reports ECMA-262 @@toStringTag and respects overrides',
    fn: async () => {
      const t = await analyze([
        'var toStr = Object.prototype.toString;',
        'if (toStr.call(BigInt.prototype) === "[object Object]") { document.body.innerHTML = location.hash; }',
        'if (toStr.call(Symbol.prototype) === "[object Object]") { document.body.innerHTML = location.hash; }',
        'if (toStr.call(Map.prototype) === "[object Object]") { document.body.innerHTML = location.hash; }',
        'if (toStr.call(Set.prototype) === "[object Object]") { document.body.innerHTML = location.hash; }',
        'if (toStr.call(Promise.prototype) === "[object Object]") { document.body.innerHTML = location.hash; }',
        'if (toStr.call(ArrayBuffer.prototype) === "[object Object]") { document.body.innerHTML = location.hash; }',
        'if (toStr.call(DataView.prototype) === "[object Object]") { document.body.innerHTML = location.hash; }',
      ].join('\n'), { z3: false });
      assertEqual(t.partial, false);
      assertEqual(t.taintFlows.length, 0,
        'intrinsic prototypes with @@toStringTag must not match "[object Object]"');

      const tMatch = await analyze([
        'var toStr = Object.prototype.toString;',
        'if (toStr.call(BigInt.prototype) === "[object BigInt]" && toStr.call(Map.prototype) === "[object Map]") {',
        '  document.body.innerHTML = location.hash;',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(tMatch.partial, false);
      assertEqual(tMatch.taintFlows.length, 1,
        'intrinsic prototypes must match their ECMA-262 @@toStringTag strings');

      const tOverride = await analyze([
        'Map.prototype[Symbol.toStringTag] = "IgnoredAssign";',
        'if (Object.prototype.toString.call(Map.prototype) === "[object IgnoredAssign]") {',
        '  document.body.innerHTML = location.search;',
        '}',
        'Object.defineProperty(Map.prototype, Symbol.toStringTag, { value: "CustomMap" });',
        'if (Object.prototype.toString.call(Map.prototype) === "[object CustomMap]") {',
        '  document.body.innerHTML = location.hash;',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(tOverride.partial, false);
      assertEqual(tOverride.taintFlows.length, 1,
        'custom Symbol.toStringTag override via Object.defineProperty on an intrinsic prototype must still take precedence while plain assignment is ignored');
    },
  },
  {
    name: 'recursion-fixpoint: deep merge with isPlainObject/JSON.parse converges cleanly across vuln, patched, and explicit constructor paths',
    fn: async () => {
      const makeExtend = (guardProto) => [
        'var toStr = Object.prototype.toString;',
        'var hasOwn = Object.prototype.hasOwnProperty;',
        'var fnToStr = hasOwn.toString;',
        'var objFnStr = fnToStr.call(Object);',
        'function isPlainObject(obj) {',
        '  if (!obj || toStr.call(obj) !== "[object Object]") return false;',
        '  var proto = Object.getPrototypeOf(obj);',
        '  if (!proto) return true;',
        '  var Ctor = hasOwn.call(proto, "constructor") && proto.constructor;',
        '  return typeof Ctor === "function" && fnToStr.call(Ctor) === objFnStr;',
        '}',
        'function extend(deep, target, src) {',
        '  if (!src) return target;',
        '  for (var name in src) {',
        guardProto ? '    if (name === "__proto__") continue;' : '',
        '    var copy = src[name];',
        '    if (target === copy) continue;',
        '    var copyIsArr = Array.isArray(copy);',
        '    if (deep && copy && (isPlainObject(copy) || copyIsArr)) {',
        '      var prev = target[name];',
        '      var clone = copyIsArr ? (Array.isArray(prev) ? prev : []) : (isPlainObject(prev) ? prev : {});',
        '      target[name] = extend(deep, clone, copy);',
        '    } else if (copy !== undefined) {',
        '      target[name] = copy;',
        '    }',
        '  }',
        '  return target;',
        '}',
      ].join('\n');

      // Vulnerable: JSON.parse(tainted) pollutes Object.prototype via __proto__
      const tVuln = await analyze(
        makeExtend(false) +
        '\nextend(true, {}, JSON.parse(location.hash.slice(1)));' +
        '\nvar cfg = {}; document.body.innerHTML = cfg.html || "";',
        { z3: false }
      );
      assertEqual(tVuln.partial, false, 'vulnerable recursive extend must converge without hitting budget');
      assert(tVuln.taintFlows.length >= 1, 'vulnerable recursive extend must report prototype pollution to innerHTML');

      // Patched: __proto__ guarded; cfg.html must not be tainted
      const tSafe = await analyze(
        makeExtend(true) +
        '\nextend(true, {}, JSON.parse(location.hash.slice(1)));' +
        '\nvar cfg = {}; document.body.innerHTML = cfg.html || "";',
        { z3: false }
      );
      assertEqual(tSafe.partial, false, 'patched recursive extend must converge cleanly');
      assertEqual(tSafe.taintFlows.length, 0, 'patched recursive extend with __proto__ guard must suppress flow');

      // Soundness: breaking the Object.prototype <-> GlobalObjectCtor cycle in opaque disjuncts
      // must NOT prevent explicit constructor.prototype pollution when target.constructor is traversed.
      const tCtor = await analyze(
        'function merge(dst, src) {' +
        '  for (var k in src) {' +
        '    var v = src[k];' +
        '    if (v && typeof v === "object") {' +
        '      if (!dst[k]) dst[k] = {};' +
        '      merge(dst[k], v);' +
        '    } else { dst[k] = v; }' +
        '  }' +
        '  return dst;' +
        '}' +
        'merge({}, { constructor: { prototype: { html: location.hash } } });' +
        'var cfg = {}; document.body.innerHTML = cfg.html || "";',
        { z3: false }
      );
      assertEqual(tCtor.partial, false, 'constructor.prototype merge must converge cleanly');
      assert(tCtor.taintFlows.length >= 1, 'explicit constructor.prototype pollution must still be detected');

      // Convergence: unseenArgKind fallback promotion must converge before burning all passes
      // when a recursive branch allocates an array accumulator unseen at the top-level call.
      const tFallback = await analyze([
        'function walk(dst, src) {',
        '  for (var k in src) {',
        '    var v = src[k];',
        '    if (Array.isArray(v)) {',
        '      dst[k] = walk([], v);',
        '    } else if (v && typeof v === "object") {',
        '      dst[k] = walk({}, v);',
        '    } else {',
        '      dst[k] = v;',
        '    }',
        '  }',
        '  return dst;',
        '}',
        'var out = walk({}, JSON.parse(location.hash.slice(1)));',
        'document.body.innerHTML = out.x;',
      ].join('\n'), { z3: false, profile: true });
      assertEqual(tFallback.partial, false, 'unseenArgKind fallback promotion must converge cleanly');
      assert(tFallback.taintFlows.length >= 1, 'unseenArgKind fallback must preserve taint flow');
      const rfs = (tFallback.stats && tFallback.stats.worklist && tFallback.stats.worklist.recFixpoints) || [];
      assert(rfs.length === 0 || rfs[rfs.length - 1].converged,
        'recursive walk fixpoint must report converged=true (not exhaust maxRecPasses)');
    },
  },
  {
    name: 'finite-table-dispatch: recursive module loader (o(i) + e[i][1][r]) preserves exact per-module exports and terminates on cycles',
    fn: async () => {
      const makeLoader = (appCall) => `
        (function(e, n, t) {
          function o(i) {
            if (!n[i]) {
              var p = n[i] = { exports: {} };
              e[i][0].call(p.exports, function(r) {
                var id = e[i][1][r];
                return o(id || r);
              }, p, p.exports);
            }
            return n[i].exports;
          }
          return o(t[0]);
        })({
          1: [function(req, mod) {
            var b = req('./b');
            var c = req('./c');
            mod.exports = { safe: b, sink: c };
          }, { './b': 2, './c': 3 }],
          2: [function(req, mod) {
            var d = req('./d');
            mod.exports = function(s) { return d(s); };
          }, { './d': 4 }],
          3: [function(req, mod) {
            var e = req('./e');
            mod.exports = function(s) { e(s); };
          }, { './e': 5 }],
          4: [function(req, mod) {
            // Cyclic require back to module 1 must terminate cleanly via cache/cutoff
            req('./root');
            mod.exports = function(s) { return String(s).replace(/[&<>"']/g, ''); };
          }, { './root': 1 }],
          5: [function(req, mod) {
            mod.exports = function(s) { document.body.innerHTML = s; };
          }, {}]
        }, {}, [1]);
        ${appCall}
      `;

      const tSafe = await analyze(
        'var App = ' + makeLoader('document.body.innerHTML = App.safe(location.hash);'),
        { z3: false }
      );
      assertEqual(tSafe.partial, false, 'finite-table recursive module loader with cycle must converge cleanly');
      assertEqual(tSafe.innerHtmlAssignments.length, 1, 'safe module export must reach innerHTML sink');
      assertEqual(tSafe.taintFlows.length, 0,
        'per-key finite-table dispatch + #t:<key> allocation isolation must keep module 2 exports disjoint from module 3');

      const tSink = await analyze(
        'var App = ' + makeLoader('App.sink(location.hash);'),
        { z3: false }
      );
      assertEqual(tSink.partial, false, 'sink call through finite-table module loader must converge cleanly');
      assert(tSink.taintFlows.length >= 1,
        'finite-table module loader must resolve module 3 -> module 5 sink');
    },
  },
  {
    name: 'summary-cell soundness: weak updates on escaped summary objects and self-site __proto__ setter in loops',
    fn: async () => {
      // 1. Escaped summary cell must weak-update (iter 1 must not clobber iter 0's taint).
      const tWeak = await analyze([
        'var arr = [];',
        'for (var i = 0; i < 2; i++) {',
        '  var o = {};',
        '  if (i === 0) o.val = location.hash;',
        '  else o.val = "safe";',
        '  arr.push(o);',
        '}',
        'document.body.innerHTML = arr[0].val;',
      ].join('\n'), { z3: false });
      assertEqual(tWeak.partial, false);
      assert(tWeak.taintFlows.length >= 1,
        'writing "safe" to a summary cell representing multiple loop-allocated objects must weak-update and preserve iter 0 taint');

      // Non-escaping loop local still strong-updates cleanly.
      const tStrong = await analyze([
        'var out = "";',
        'for (var i = 0; i < 2; i++) {',
        '  var o = { val: location.hash };',
        '  o.val = "safe";',
        '  out = o.val;',
        '}',
        'document.body.innerHTML = out;',
      ].join('\n'), { z3: false });
      assertEqual(tStrong.partial, false);
      assertEqual(tStrong.taintFlows.length, 0,
        'non-escaping loop local object must remain non-summary and strong-update cleanly');

      // 2. Self-site dynamic __proto__ setter on loop-allocated summary cells (qs parseObject pattern).
      const mkLoopProto = (guard) => [
        'var keys = location.search.slice(1).split("&");',
        'var leaf = location.hash;',
        'for (var i = keys.length - 1; i >= 0; --i) {',
        '  var obj = {};',
        '  var cleanRoot = keys[i];',
        guard ? '  if (cleanRoot !== "__proto__") { obj[cleanRoot] = leaf; }' : '  obj[cleanRoot] = leaf;',
        '  leaf = obj;',
        '}',
        'var proto = Object.getPrototypeOf(leaf);',
        'if (proto && proto !== Object.prototype) {',
        '  document.body.innerHTML = proto.html || "";',
        '}',
      ].join('\n');

      const tProtoVuln = await analyze(mkLoopProto(false), { z3: false });
      assertEqual(tProtoVuln.partial, false);
      assert(tProtoVuln.taintFlows.length >= 1,
        'loop-allocated summary cell dynamic __proto__ write must retain self-site prototype edge');

      const tProtoSafe = await analyze(mkLoopProto(true), { z3: false });
      assertEqual(tProtoSafe.partial, false);
      assertEqual(tProtoSafe.taintFlows.length, 0,
        'guarding cleanRoot !== "__proto__" must prevent prototype override on loop-allocated summary cell');

      // Definite singleton self-cycle `x.__proto__ = x` is still rejected per ECMA-262 §10.1.2.1.
      const tCycle = await analyze([
        'var x = { html: location.hash };',
        'try { x.__proto__ = x; } catch (e) {}',
        'var p = Object.getPrototypeOf(x);',
        'if (p && p !== Object.prototype) { document.body.innerHTML = p.html || ""; }',
      ].join('\n'), { z3: false });
      assertEqual(tCycle.partial, false);
      assertEqual(tCycle.taintFlows.length, 0,
        'singleton self-cycle x.__proto__ = x must still be rejected');
    },
  },
  {
    name: 'ecmascript: `in` operator folds built-in constructor .prototype, static methods, and prototype .constructor/__proto__',
    fn: async () => {
      const t = await analyze([
        'if (!("prototype" in String)) document.body.innerHTML = location.hash;',
        'if (!("prototype" in Object)) document.body.innerHTML = location.hash;',
        'if (!("prototype" in Function)) document.body.innerHTML = location.hash;',
        'if (!("prototype" in Array)) document.body.innerHTML = location.hash;',
        'if (!("assign" in Object)) document.body.innerHTML = location.hash;',
        'if (!("constructor" in String.prototype)) document.body.innerHTML = location.hash;',
        'if (!("__proto__" in Object.prototype)) document.body.innerHTML = location.hash;',
        'if (!("indexOf" in String.prototype)) document.body.innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(t.partial, false);
      assertEqual(t.taintFlows.length, 0,
        'standard built-in `in` checks must fold to definite true');
    },
  },
  {
    name: 'ecmascript: disjunct & prototype-inherited Proxy handlers dispatch traps without leaking raw target',
    fn: async () => {
      // Disjunct Proxy handler: both handlers define `get` returning safe text; target has tainted prop.
      const tDisj = await analyze([
        'var target = { secret: location.hash };',
        'var h1 = { get: function() { return "safe1"; } };',
        'var h2 = { get: function() { return "safe2"; } };',
        'var p = new Proxy(target, location.search ? h1 : h2);',
        'document.body.innerHTML = p.secret;',
      ].join('\n'), { z3: false });
      assertEqual(tDisj.partial, false);
      assertEqual(tDisj.taintFlows.length, 0,
        'disjunct Proxy handlers that both define `get` must not fall through to raw target');

      // Disjunct Proxy handler where one handler omits `get` still falls through to target soundly.
      const tFall = await analyze([
        'var target = { secret: location.hash };',
        'var h1 = { get: function() { return "safe1"; } };',
        'var h2 = {};',
        'var p = new Proxy(target, location.search ? h1 : h2);',
        'document.body.innerHTML = p.secret;',
      ].join('\n'), { z3: false });
      assertEqual(tFall.partial, false);
      assert(tFall.taintFlows.length >= 1,
        'disjunct Proxy handler where one branch omits `get` must still fall through to target');

      // Prototype-inherited Proxy trap must be dispatched.
      const tProto = await analyze([
        'var baseH = { get: function(t, k) { return location.hash; } };',
        'var h = Object.create(baseH);',
        'var p = new Proxy({ x: "safe" }, h);',
        'document.body.innerHTML = p.x;',
      ].join('\n'), { z3: false });
      assertEqual(tProto.partial, false);
      assert(tProto.taintFlows.length >= 1,
        'Proxy handler inheriting `get` trap from its prototype must invoke the trap');
    },
  },
  {
    name: 'ecmascript: maybe-revoked and disjunct-revoked Proxy preserves live sibling variants',
    fn: async () => {
      // Disjunct containing one revoked Proxy and one live object must not definite-throw.
      const tDisj = await analyze([
        'var r = Proxy.revocable({ x: "a" }, {});',
        'r.revoke();',
        'var live = { x: location.hash };',
        'var v = location.search ? r.proxy : live;',
        'document.body.innerHTML = v.x;',
      ].join('\n'), { z3: false });
      assertEqual(tDisj.partial, false);
      assert(tDisj.taintFlows.length >= 1,
        'disjunct receiver with a revoked Proxy and a live object must preserve the live variant');

      // Branch-conditionally revoked Proxy must remain live on the unrevoked path.
      const tBranch = await analyze([
        'var r = Proxy.revocable({ x: location.hash }, {});',
        'if (location.search === "revoke") { r.revoke(); }',
        'document.body.innerHTML = r.proxy.x;',
      ].join('\n'), { z3: false });
      assertEqual(tBranch.partial, false);
      assert(tBranch.taintFlows.length >= 1,
        'conditionally revoked Proxy must remain live along the non-revoking path');
    },
  },
  {
    name: 'ecmascript: Proxy strict equality distinctness and getPrototypeOf trap in instanceof',
    fn: async () => {
      // ECMA-262 §7.2.15: Proxy is never strictly equal to its target or another object.
      const tEq = await analyze([
        'var target = { safe: true };',
        'var p = new Proxy(target, {});',
        'var v = location.search ? p : target;',
        'if (v === target && v === p) { document.body.innerHTML = location.hash; }',
      ].join('\n'), { z3: false });
      assertEqual(tEq.partial, false);
      assertEqual(tEq.taintFlows.length, 0,
        'Proxy strict equality narrowing must recognize Proxy !== target');

      // ECMA-262 §7.3.20 / §10.5.1: instanceof invokes Proxy getPrototypeOf trap.
      const tIo = await analyze([
        'var p = new Proxy({ a: 1 }, { getPrototypeOf: function() { return Object.prototype; } });',
        'if (p instanceof Promise) document.body.innerHTML = location.hash;',
        'if (p instanceof Map) document.body.innerHTML = location.hash;',
        'if (!(p instanceof Object)) document.body.innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(tIo.partial, false);
      assertEqual(tIo.taintFlows.length, 0,
        'Proxy with getPrototypeOf returning Object.prototype must be instanceof Object and not Promise/Map');
    },
  },
  {
    name: 'ecmascript: dynamic Object.getOwnPropertyDescriptor on Object.prototype, empty objects, and TypedArrays',
    fn: async () => {
      // Guarded key (!__proto__, !constructor) on Object.prototype has no accessor getter/setter.
      const tGuarded = await analyze([
        'var k = "" + location.hash;',
        'if (k !== "__proto__" && k !== "constructor") {',
        '  var d = Object.getOwnPropertyDescriptor(Object.prototype, k);',
        '  if (d && (d.get || d.set)) document.body.innerHTML = location.hash;',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(tGuarded.partial, false);
      assertEqual(tGuarded.taintFlows.length, 0,
        'guarded dynamic gOPD on Object.prototype must not expose __proto__ accessor');

      // Unguarded dynamic key on Object.prototype still exposes __proto__ accessor.
      const tUnguarded = await analyze([
        'var k = location.hash;',
        'var d = Object.getOwnPropertyDescriptor(Object.prototype, k);',
        'if (d && d.get) document.body.innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(tUnguarded.partial, false);
      assert(tUnguarded.taintFlows.length >= 1,
        'unguarded dynamic gOPD on Object.prototype must still surface __proto__ getter');

      // Empty plain object and symbol key on untampered Object.prototype return undefined.
      const tEmpty = await analyze([
        'var d1 = Object.getOwnPropertyDescriptor({}, location.hash);',
        'var d2 = Object.getOwnPropertyDescriptor(Object.prototype, Symbol.for("missing"));',
        'if (d1 || d2) document.body.innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(tEmpty.partial, false);
      assertEqual(tEmpty.taintFlows.length, 0,
        'dynamic gOPD on empty object or missing Symbol on Object.prototype must return undefined');
    },
  },
  {
    name: 'ecmascript: primitive Opaque symbol reads resolve via built-in prototype chain and hasOwn wrapper refines jsonDecoded keys',
    fn: async () => {
      // ECMA-262 §7.3.2: primitive String has no own symbol properties.
      const tSym = await analyze([
        'var sym = Symbol.for("custom-tag");',
        'var s = location.search;',
        'if (s[sym]) document.body.innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(tSym.partial, false);
      assertEqual(tSym.taintFlows.length, 0,
        'reading an absent Symbol property on an Opaque String must evaluate to undefined');

      // User hasOwnProperty wrapper with Map fallback narrows pure-ToPropertyKey jsonDecoded keys on plain objects.
      const tHasOwn = await analyze([
        'function hasKey(o, k) {',
        '  return (o instanceof Map) ? o.has(k) : Object.prototype.hasOwnProperty.call(o, k);',
        '}',
        'var box = { safe: { v: 1 } };',
        'var k = JSON.parse(location.hash.slice(1));',
        'if (hasKey(box, k)) {',
        '  var dst = { safe: {} };',
        '  dst[k] = { polluted: location.search };',
        '  var p = Object.getPrototypeOf(dst);',
        '  if (p && p !== Object.prototype) document.body.innerHTML = p.polluted;',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(tHasOwn.partial, false);
      assertEqual(tHasOwn.taintFlows.length, 0,
        'hasOwn wrapper returning true on plain object without __proto__ must exclude __proto__ on jsonDecoded keys');
    },
  },
  {
    name: 'ecmascript: for-in on built-in constructors shadows inherited prototype and dead-GC HAMT-delta preserves live receiver-scoped cells',
    fn: async () => {
      // ECMA-262 §14.7.5.6: clean built-in constructors enumerate zero keys.
      const tClean = await analyze([
        'var hit = "";',
        'for (var k in Array) hit += k;',
        'for (var j in Object) hit += j;',
        'if (hit) document.body.innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(tClean.partial, false);
      assertEqual(tClean.taintFlows.length, 0,
        'clean Array/Object built-in constructors must yield zero for-in keys');

      // ECMA-262 §14.7.5.6 step 6: own non-configurable non-enumerable `prototype`
      // on built-in constructors permanently shadows inherited `Object.prototype.prototype`.
      const tShadow = await analyze([
        'var p = JSON.parse(location.hash.slice(1));',
        'Object.prototype[p.k] = p.v;',
        'for (var k in Array) {',
        '  if (k === "prototype") document.body.innerHTML = location.search;',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(tShadow.partial, false);
      assertEqual(tShadow.taintFlows.length, 0,
        'for-in on Array must never yield shadowed non-enumerable "prototype" even when Object.prototype is polluted');

      // Derived alpha child symbols: calling a helper with two distinct JSON parents
      // must preserve distinct child symbols and taint flows across alpha cache hits.
      const tAlphaDerived = await analyze([
        'function copyField(dst, src) {',
        '  dst.val = src.inner;',
        '  return dst;',
        '}',
        'var j = JSON.parse(location.hash.slice(1));',
        'var a = copyField({}, j.first);',
        'var b = copyField({}, j.second);',
        'document.body.innerHTML = a.val;',
        'document.body.innerHTML = b.val;',
      ].join('\n'), { z3: false });
      assertEqual(tAlphaDerived.partial, false);
      assert(tAlphaDerived.taintFlows.length >= 2,
        'derived alpha summary replay must preserve taint flows on both distinct JSON parents');

      // HAMT-delta dead-GC soundness: a receiver-scoped allocation (@t:) that stays
      // reachable via `this.items` must NOT be strongly overwritten on the next call,
      // while a genuinely dead temporary may be overwritten cleanly.
      const tGc = await analyze([
        'function Bag() { this.items = []; }',
        'Bag.prototype.add = function(v) {',
        '  var pair = [v, "safe"];',
        '  this.items.push(pair);',
        '};',
        'var b = new Bag();',
        'b.add(location.hash);',
        'b.add("clean");',
        'document.body.innerHTML = b.items[0][0];',
      ].join('\n'), { z3: false });
      assertEqual(tGc.partial, false);
      assert(tGc.taintFlows.length >= 1,
        'HAMT-delta dead-GC check must detect live receiver-scoped allocations stored on this.items');

      // Lattice soundness: untyped Opaque subsumes primitive-only Opaques (never vice versa),
      // and widening untyped Opaque with primitive-only Opaques must keep it untyped.
      const opqAny = D.opaque([], null);
      const opqPrim = Object.freeze(Object.assign({}, D.opaque([], null), {
        typeNames: D.freezeSet(['String', 'Number', 'Boolean']),
      }));
      const opqStr = D.opaque([], 'String');
      assertEqual(D.leq(opqAny, opqPrim), false, 'untyped Opaque must NOT be <= primitive-union Opaque');
      assertEqual(D.leq(opqPrim, opqAny), true, 'primitive-union Opaque must be <= untyped Opaque');
      assertEqual(D.leq(opqStr, opqAny), true, 'Opaque(String) must be <= untyped Opaque');
      const o1 = D.objectRef('O:lat1', 'Object');
      const o2 = D.objectRef('O:lat2', 'Object');
      const wAnyPrim = D.widen(D.disjunct([o1, opqAny]), D.disjunct([o2, opqPrim]));
      assertEqual(D.leq(opqAny, wAnyPrim), true, 'untyped Opaque <= widen(untyped, primUnion)');
      assertEqual(D.leq(opqPrim, wAnyPrim), true, 'primUnion <= widen(untyped, primUnion)');
      const wAnyStr = D.widen(D.disjunct([o1, opqAny]), D.disjunct([o1, opqStr]));
      assertEqual(D.leq(opqAny, wAnyStr), true, 'untyped Opaque <= widen(untyped, Opaque(String))');
      assertEqual(D.leq(opqStr, wAnyStr), true, 'Opaque(String) <= widen(untyped, Opaque(String))');
    },
  },
  {
    name: 'termination & precision: stateful OO receiver recursion progress and bounded deterministic concrete loops',
    fn: async () => {
      // 1. Stateful OO method recursion shrinking `this._input` and cycling finite table keys.
      const tLex = await analyze([
        'var lexer = {',
        '  _input: "{{html}}",',
        '  modes: { INIT: 1, MU: 2 },',
        '  mode: "INIT",',
        '  tokens: [],',
        '  cur: { start: 0, end: 0 },',
        '  lex: function() {',
        '    if (!this._input) return "EOF";',
        '    if (this.mode === "INIT" && this._input.slice(0, 2) === "{{") {',
        '      this.cur = { start: this.cur.end, end: this.cur.end + 2 };',
        '      this._input = this._input.slice(2);',
        '      this.mode = "MU";',
        '      this.tokens.push("OPEN:" + this.cur.start + "-" + this.cur.end);',
        '      return this.lex();',
        '    }',
        '    if (this.mode === "MU" && this._input.slice(0, 4) === "html") {',
        '      this.cur = { start: this.cur.end, end: this.cur.end + 4 };',
        '      this._input = this._input.slice(4);',
        '      this.tokens.push("ID:" + this.cur.start + "-" + this.cur.end);',
        '      return this.lex();',
        '    }',
        '    this.cur = { start: this.cur.end, end: this.cur.end + 2 };',
        '    this._input = this._input.slice(2);',
        '    this.tokens.push("CLOSE:" + this.cur.start + "-" + this.cur.end);',
        '    return "DONE";',
        '  }',
        '};',
        'lexer.lex();',
        'document.body.innerHTML = lexer.tokens.join("|");',
      ].join('\n'), { z3: false });
      assertEqual(tLex.partial, false, 'stateful OO receiver recursion must converge');
      assertEqual(tLex.innerHtmlAssignments[0].value.kind, 'concrete');
      assertEqual(tLex.innerHtmlAssignments[0].value.value, 'OPEN:0-2|ID:2-6|CLOSE:6-8');

      // 2. Non-decreasing stateful OO recursion must still terminate cleanly via fixpoint.
      const tNonDec = await analyze([
        'var runner = {',
        '  n: 0,',
        '  go: function() {',
        '    this.n = this.n + 1;',
        '    if (this.n < 1000) return this.go();',
        '    return location.hash;',
        '  }',
        '};',
        'document.body.innerHTML = runner.go();',
      ].join('\n'), { z3: false });
      assertEqual(tNonDec.partial, false, 'unbounded stateful OO recursion must converge cleanly');
      assert(tNonDec.taintFlows.length >= 1, 'unbounded stateful OO recursion must preserve taint flow');

      // 3. Deterministic `for (;;)` state-machine loop with stack slice reductions stays exact <= 64 steps.
      const tSm = await analyze([
        'var stack = [0];',
        'var step = 0;',
        'var out = "";',
        'for (;;) {',
        '  if (step === 0) { stack.push("a"); step = 1; }',
        '  else if (step === 1) { stack.push("b"); step = 2; }',
        '  else if (step === 2) { out += stack[stack.length - 1]; stack = stack.slice(0, -1); step = 3; }',
        '  else if (step === 3) { out += stack[stack.length - 1]; stack = stack.slice(0, -1); break; }',
        '}',
        'document.body.innerHTML = out + ":" + stack.length;',
      ].join('\n'), { z3: false });
      assertEqual(tSm.partial, false);
      assertEqual(tSm.innerHtmlAssignments[0].value.kind, 'concrete');
      assertEqual(tSm.innerHtmlAssignments[0].value.value, 'ba:1');

      // 4. Deterministic `for (;;)` loop exceeding MAX_EXACT_LOOP_ITERATIONS widens cleanly and records assumption.
      const tLong = await analyze([
        'var k = 0;',
        'var s = location.hash;',
        'for (;;) {',
        '  k = k + 1;',
        '  if (k > 80) break;',
        '}',
        'document.body.innerHTML = s;',
      ].join('\n'), { z3: false });
      assertEqual(tLong.partial, false, 'long deterministic for(;;) loop must widen and terminate');
      assert(tLong.taintFlows.length >= 1);
      assert(tLong.assumptions.some(a => a.reason === REASONS.LOOP_WIDENING),
        'exceeding MAX_EXACT_LOOP_ITERATIONS on deterministic for(;;) loop must raise loop-widening assumption');
    },
  },
  {
    name: 'ecmascript: recursive tree builder isolation, duplicate array keys, and CreateDynamicFunction ToString + fnCell',
    fn: async () => {
      // 1. Recursive nested-array builder + duplicate strings + memoized cache + Function.apply(this, [objWithToString]) + own prop on dynamic fn.
      const tDyn = await analyze([
        'function Node(parts) { this.src = ""; if (parts) this.add(parts); }',
        'Node.prototype = {',
        '  add: function(x) { if (Array.isArray(x)) x = x.join(""); this.src += x; },',
        '  toString: function() { return this.src; }',
        '};',
        'function flatten(a, cg) {',
        '  if (Array.isArray(a)) {',
        '    for (var r = [], i = 0; i < a.length; i++) r.push(cg.wrap(a[i]));',
        '    return r;',
        '  }',
        '  return a;',
        '}',
        'function CodeGen() { this.aliases = {}; }',
        'CodeGen.prototype = {',
        '  wrap: function(a) { return a instanceof Node ? a : new Node(flatten(a, this)); },',
        '  alias: function(s) {',
        '    return this.aliases[s] || (this.aliases[s] = this.wrap(s));',
        '  }',
        '};',
        'var cg = new CodeGen();',
        'var a1 = cg.alias("Object.prototype.hasOwnProperty.call");',
        'var a2 = cg.alias("ctx");',
        'var a3 = cg.alias("html");',
        'var body = cg.wrap([',
        '  "return ", ["(", "(", a1, "(", a2, ",", JSON.stringify(a3.toString()), ")", ")", ")"],',
        '  " ? ctx.html : \\"\\";"',
        ']);',
        'var fn = Function.apply(null, ["ctx", body]);',
        'fn.decorator = undefined;',
        'var bad = fn.decorator ? fn.decorator(location.hash) : fn(Object.create({ html: location.hash }));',
        'var own = fn({ html: location.hash });',
        'document.body.innerHTML = bad;',
        'document.body.innerHTML = own;',
      ].join('\n'), { z3: false });
      assertEqual(tDyn.partial, false, 'dynamic Function.apply with SourceNode-like tree must converge cleanly');
      assertEqual(tDyn.innerHtmlAssignments.length, 2, 'both innerHTML sinks must be reached');
      assertEqual(tDyn.innerHtmlAssignments[0].value.kind, 'concrete',
        'inherited-property access gated by dynamically compiled hasOwnProperty check must yield concrete ""');
      assertEqual(tDyn.innerHtmlAssignments[0].value.value, '');
      assertEqual(tDyn.taintFlows.length, 1,
        'only the own-property call to the dynamically compiled function must flow to innerHTML');
    },
  },
  {
    name: 'recency: function-scoped #r MRAB + exit fold preserves strong updates on loop-called escaped objects and closure cells',
    fn: async () => {
      const makeSrc = (overrideLit) => [
        'var saved = [];',
        'function makeConfig(override) {',
        '  var done;',
        '  var cfg = {};',
        '  cfg.debug = true;',
        '  if (override) cfg.debug = false;',
        '  saved.push(function() { done = true; return cfg.debug; });',
        '  if (done) return true;',
        '  return cfg.debug;',
        '}',
        'var n = location.hash.length;',
        'for (var i = 0; i < n; i++) {',
        '  if (makeConfig(' + overrideLit + ')) {',
        '    document.body.innerHTML = location.hash;',
        '  }',
        '}',
      ].join('\n');
      const tSafe = await analyze(makeSrc('true'), { z3: false, budget: { timeoutMs: 10000 } });
      assertEqual(tSafe.partial, false, 'recency TN must converge cleanly');
      assertEqual(tSafe.taintFlows.length, 0,
        'escaped object and ClosureCell from earlier loop iterations must not weak-pollute fresh allocations');

      const tVuln = await analyze(makeSrc('false'), { z3: false, budget: { timeoutMs: 10000 } });
      assertEqual(tVuln.partial, false, 'recency positive control must converge cleanly');
      assertEqual(tVuln.taintFlows.length, 1,
        'positive control (override=false) must still report innerHTML taint flow');
    },
  },
  {
    name: 'wto + variants: non-exact multi-branch loop caps 2^N boolean tuples at MAX_BLOCK_VARIANTS without dropping taint',
    fn: async () => {
      const code = [
        'var h = location.hash;',
        'var acc = "";',
        'var n = h.length;',
        'for (var i = 0; i < n; i++) {',
        '  var a = h.charCodeAt(i) > 40;',
        '  var b = h.charCodeAt(i + 1) > 41;',
        '  var c = h.charCodeAt(i + 2) > 42;',
        '  var d = h.charCodeAt(i + 3) > 43;',
        '  var e = h.charCodeAt(i + 4) > 44;',
        '  var f = h.charCodeAt(i + 5) > 45;',
        '  if (a) acc += "a";',
        '  if (b) acc += "b";',
        '  if (c) acc += "c";',
        '  if (d) acc += "d";',
        '  if (e) acc += "e";',
        '  if (f) acc += h;',
        '}',
        'document.body.innerHTML = acc;',
      ].join('\n');
      const t = await analyze(code, { z3: false, budget: { timeoutMs: 10000 }, profile: true });
      assertEqual(t.partial, false, '2^6 boolean-tuple loop under WTO + cross-bucket cap must converge quickly');
      assert(t.taintFlows.length >= 1, 'variant coalescing must preserve taint flow from branch f');
      assert(t.stats && t.stats.worklist.maxVariantsAtBlock <= 17,
        'non-exact multi-branch block must stay bounded near MAX_BLOCK_VARIANTS, got ' +
        (t.stats && t.stats.worklist.maxVariantsAtBlock));
    },
  },
  {
    name: 'promises: extractPromiseOutcomes breaks thenable cycles cleanly and handles wide primitive disjuncts without spurious step cap',
    fn: async () => {
      const prims = [];
      for (let i = 0; i < 40; i++) prims.push('"v' + i + '"');
      prims.push('location.hash');
      const tPrim = await analyze(
        'var a = [' + prims.join(',') + ']; ' +
        'Promise.resolve(a[window.idx]).then(function(v) { document.body.innerHTML = v; });',
        { z3: false, budget: { timeoutMs: 5000 } }
      );
      assertEqual(tPrim.partial, false, 'wide primitive disjunct promise must converge');
      assertEqual(tPrim.taintFlows.length, 1, 'tainted primitive past index 32 must still flow');
      assert(!tPrim.assumptions.some(a => /PROMISE_UNWRAP_STEP_LIMIT/.test(a.details)),
        'plain primitive disjuncts must not spuriously trip PROMISE_UNWRAP_STEP_LIMIT');

      const tCyc = await analyze(
        'var o = { then: function(res) { res(o); res(location.hash); } }; ' +
        'Promise.resolve(o).then(function(v) { document.body.innerHTML = v; });',
        { z3: false, budget: { timeoutMs: 5000 } }
      );
      assertEqual(tCyc.partial, false, 'self-cyclic thenable must terminate via objId cycle tracking');
      assert(tCyc.taintFlows.length >= 1, 'non-cyclic resolution branch alongside cycle must still flow');
      assert(!tCyc.assumptions.some(a => /PROMISE_UNWRAP_STEP_LIMIT/.test(a.details)),
        'single self-cyclic thenable must break on objId revisit instead of burning PROMISE_UNWRAP_STEP_LIMIT');
    },
  },
  {
    name: 'state-merge: auto ~nonspecial & falsy-opaque pairs merge cleanly without weakening explicit prototype-pollution guards',
    fn: async () => {
      // Auto-derived ~nonspecial (from `+'\n'`) alongside broader opaque + falsy OneOf merge cleanly.
      const tMerge = await analyze([
        'var raw = location.hash.slice(1);',
        'var item = window.flag ? (raw + "\\n") : raw;',
        'var sep = window.flag2 ? raw : "";',
        'var opt = window.anyVal;',
        'if (opt) { item = item + " "; } else { sep = ""; }',
        'document.body.innerHTML = item + sep;',
      ].join('\n'), { z3: false, profile: true });
      assertEqual(tMerge.partial, false, 'same-path auto-nonspecial + falsy-opaque merge must converge');
      assert(tMerge.taintFlows.length >= 1, 'tainted output flow must be preserved');
      assert(tMerge.stats.worklist.maxVariantsAtBlock <= 6,
        'variant count must stay compact, got ' + tMerge.stats.worklist.maxVariantsAtBlock);

      // Explicit key-exclusion guard (`k !== "__proto__"`) MUST NOT collapse with an unguarded key.
      const tGuard = await analyze([
        'var k = new URLSearchParams(location.search).get("k") || "a";',
        'var v = new URLSearchParams(location.search).get("v") || "b";',
        'var safe = false;',
        'if (k !== "__proto__" && k !== "constructor" && k !== "prototype") { safe = true; }',
        'if (safe) { ({})[k] = v; }',
        'document.body.innerHTML = ({}).polluted || "";',
      ].join('\n'), { z3: false });
      assertEqual(tGuard.taintFlows.length, 0,
        'explicit prototype-pollution guard must not lose !__proto__ across merge');
    },
  },
  {
    name: 'recursion & summary-cache: ancestor this-field forwarding, independent inner recursion promotion (zero taint inflation), and widened push idempotency',
    fn: async () => {
      // Outer recursive parse() calls independent inner recursive parseInline(tokens, opt = this.renderer)
      // from multiple call sites, plus a clean call that must NOT inherit taint from promoted passCache entries.
      const code = [
        'function Renderer() { this.prefix = "<b>"; }',
        'Renderer.prototype.text = function(s) { return this.prefix + s + "</b>"; };',
        'function Parser() { this.renderer = new Renderer(); this.out = []; }',
        'Parser.prototype.parseInline = function(toks, r) {',
        '  r = r || this.renderer;',
        '  var res = "";',
        '  for (var i = 0; i < toks.length; i++) {',
        '    var u = toks[i];',
        '    if (u.kind === "nest") res += this.parseInline(u.children, r);',
        '    else res += r.text(u.text);',
        '  }',
        '  return res;',
        '};',
        'Parser.prototype.parse = function(blocks) {',
        '  var html = "";',
        '  for (var i = 0; i < blocks.length; i++) {',
        '    var b = blocks[i];',
        '    if (b.kind === "group") html += this.parse(b.blocks);',
        '    else if (b.kind === "p") html += this.parseInline(b.tokens);',
        '    else html += this.parseInline(b.tokens);',
        '    this.out.push(b);',
        '  }',
        '  return html;',
        '};',
        'var p = new Parser();',
        'var leafClean = [{ kind: "t", text: "ok" }];',
        'var nestClean = [{ kind: "nest", children: leafClean }];',
        'var leafBad = [{ kind: "t", text: location.hash.slice(1) }];',
        'var nestBad = [{ kind: "nest", children: leafBad }];',
        'var blocks = [];',
        'for (var k = 0; k < window.n; k++) { blocks.push({ kind: k ? "p" : "h", tokens: nestBad }); }',
        'var dirty = p.parse(blocks);',
        'var clean = p.parseInline(nestClean);',
        'document.getElementById("a").innerHTML = dirty;',
        'document.getElementById("b").innerHTML = clean;',
      ].join('\n');
      const t = await analyze(code, { z3: false, closedWorld: true, profile: true, budget: { timeoutMs: 10000 } });
      assertEqual(t.partial, false, 'nested independent recursive parser must converge cleanly');
      assertEqual(t.taintFlows.length, 1, 'dirty output must flow while clean call must not suffer taint inflation');
      assert(t.stats.worklist.summaryHits > 0, 'promoted inner recursion summaries must produce summary cache hits');
    },
  },
  {
    name: 'uncapped finite-graph _via traversal (>35 cells) and finite-height recursion fixpoint convergence (no pass cap)',
    fn: async () => {
      // 1. Prototype-pollution `_via` propagates through >32 nested heap cells without truncation.
      const viaLines = [
        'var p = JSON.parse(location.hash.slice(1));',
        'var k1 = p.k1, k2 = p.k2, v = p.v;',
        'var t = {}; t[k1][k2] = v;',
        'var root = {}; var cur = root;',
      ];
      for (let i = 0; i < 36; i++) {
        viaLines.push('cur.n = {}; cur = cur.n;');
      }
      viaLines.push('cur.leaf = ({}).polluted;');
      viaLines.push('document.body.innerHTML = JSON.stringify(root);');
      const tVia = await analyze(viaLines.join('\n'), { z3: false, budget: { timeoutMs: 10000 } });
      assertEqual(tVia.partial, false, 'deep >32-cell _via propagation must converge cleanly');
      assert(tVia.taintFlows.length >= 1, 'deep >32-cell tainted leaf must flow through JSON.stringify');
      assert(tVia.taintFlows.some(f => Array.isArray(f.via) && f.via.length > 0),
        'deep >32-cell prototype-pollution flow must retain _via provenance without VIA_HEAP_TRAVERSAL_LIMIT');
      assert(!tVia.assumptions.some(a => /VIA_HEAP_TRAVERSAL_LIMIT/.test(a.details)),
        'visited-set _via traversal must not emit VIA_HEAP_TRAVERSAL_LIMIT');

      // 2. Recursive function adding growing dynamic concrete keys on a returned object converges via 2-step key widening.
      const tGrowKeys = await analyze([
        'function buildKeys(n, acc) {',
        '  if (n <= 0) return acc;',
        '  acc["k" + n] = n === 1 ? location.hash.slice(1) : "ok";',
        '  return buildKeys(n - 1, acc);',
        '}',
        'var res = buildKeys(window.depth, {});',
        'document.body.innerHTML = res[window.pick];',
      ].join('\n'), { z3: false, closedWorld: true, budget: { timeoutMs: 8000 } });
      assertEqual(tGrowKeys.partial, false, 'growing concrete-key recursion must converge cleanly via 2-step key widening');
      assert(tGrowKeys.taintFlows.length >= 1, 'taint written under widened recursive keys must flow');
      assert(!tGrowKeys.assumptions.some(a => /RECURSION_FIXPOINT_MAX_PASSES/.test(a.details)),
        'recursion fixpoint must not depend on RECURSION_FIXPOINT_MAX_PASSES');

      // 3. Recursive function mutating dynamic Symbol keys on an accumulator converges via 2-step symbol widening.
      const tGrowSym = await analyze([
        'function addSyms(n, acc) {',
        '  if (n <= 0) return acc;',
        '  var s = Symbol.for("s" + n);',
        '  acc[s] = location.hash.slice(1);',
        '  return addSyms(n - 1, acc);',
        '}',
        'var symBox = addSyms(window.depth, {});',
        'document.body.innerHTML = symBox[Symbol.for(window.pick)];',
      ].join('\n'), { z3: false, closedWorld: true, budget: { timeoutMs: 8000 } });
      assertEqual(tGrowSym.partial, false, 'growing symbol-key recursion must converge cleanly via 2-step symbol widening');
      assert(tGrowSym.taintFlows.length >= 1, 'widened anySymbol taint must flow');

      // 4. Recursive function returning objects with getters and dynamic prototypes converges cleanly.
      const tGetterProto = await analyze([
        'function mkNode(n) {',
        '  if (n <= 0) return { get val() { return "base"; } };',
        '  var sub = mkNode(n - 1);',
        '  var o = Object.create(window.flag ? window.unknownProto : sub);',
        '  Object.defineProperty(o, "val", { get: function() { return location.hash.slice(1); } });',
        '  return o;',
        '}',
        'document.body.innerHTML = mkNode(window.depth).val;',
      ].join('\n'), { z3: false, closedWorld: true, budget: { timeoutMs: 8000 } });
      assertEqual(tGetterProto.partial, false, 'recursive getter + unbounded protoUnknown must converge cleanly');
      assert(tGetterProto.taintFlows.length >= 1, 'getter taint from recursive result must flow');
    },
  },
  {
    name: 'scheduler Tier 1: Topo-BFS + bounded-quantum WTO wave demotion prevents heavy loop branch from starving sibling branch',
    fn: async () => {
      const items50 = Array.from({ length: 50 }, (_, i) => i).join(',');
      const codeVuln = [
        'var arr = [' + items50 + '];',
        'var acc = 0;',
        'if (window.cond) {',
        '  for (var i = 0; i < arr.length; i++) {',
        '    acc += arr[i];',
        '  }',
        '} else {',
        '  document.body.innerHTML = location.hash.slice(1);',
        '}',
      ].join('\n');
      const tTight = await analyze(codeVuln, { z3: false, closedWorld: true, budget: { worklistSteps: 90 } });
      assertEqual(tTight.partial, true, 'tight step budget must stop before 50-iter exact loop completes');
      assert(tTight.taintFlows.length >= 1,
        'Tier 1 wave demotion must run else sibling branch before heavy loop exhausts budget');

      // Zero-FP check: heavy loop with a safe sibling and safe loop-validated array exit must emit 0 flows.
      const codeSafe = [
        'var arr = [' + items50 + '];',
        'var acc = 0;',
        'if (window.cond) {',
        '  for (var i = 0; i < arr.length; i++) {',
        '    acc += arr[i];',
        '  }',
        '} else {',
        '  document.body.textContent = location.hash.slice(1);',
        '}',
      ].join('\n');
      const tSafe = await analyze(codeSafe, { z3: false, closedWorld: true, budget: { worklistSteps: 90 } });
      assertEqual(tSafe.taintFlows.length, 0, 'Tier 1 wave demotion must never produce false positives on safe sibling');
    },
  },
  {
    name: 'scheduler Tier 2: interprocedural soft-slicing prevents heavy callee starvation with zero FPs and no partial cache pollution',
    fn: async () => {
      const items50 = Array.from({ length: 50 }, (_, i) => i).join(',');
      // 1. Heavy callee in branch 1 yields at 128 steps so branch 2 sink runs under tight budget.
      const codeSibling = [
        'function heavy() {',
        '  var arr = [' + items50 + '];',
        '  var sum = 0;',
        '  for (var i = 0; i < arr.length; i++) { sum += arr[i]; }',
        '  return sum;',
        '}',
        'if (window.cond) {',
        '  heavy();',
        '} else {',
        '  document.body.innerHTML = location.hash.slice(1);',
        '}',
      ].join('\n');
      const tSib = await analyze(codeSibling, { z3: false, closedWorld: true, budget: { worklistSteps: 220 } });
      assert(tSib.taintFlows.length >= 1,
        'Tier 2 interprocedural soft-slice must yield heavy() so sibling branch sink is reached');

      // 2. Zero-FP suspension: if heavySanitize() slices before returning "safe", the caller block
      //    MUST suspend at the call instruction and NEVER run the following sink with stale tainted `out`.
      const codeZeroFp = [
        'function heavySanitize(x) {',
        '  var arr = [' + items50 + '];',
        '  var sum = 0;',
        '  for (var i = 0; i < arr.length; i++) { sum += arr[i]; }',
        '  return "safe-" + sum;',
        '}',
        'var out = location.hash.slice(1);',
        'if (window.cond) {',
        '  out = heavySanitize(out);',
        '  document.body.innerHTML = out;',
        '} else {',
        '  document.body.textContent = "sibling";',
        '}',
      ].join('\n');
      const tZeroFp = await analyze(codeZeroFp, { z3: false, closedWorld: true, budget: { worklistSteps: 190 } });
      assertEqual(tZeroFp.taintFlows.length, 0,
        'suspended block must never continue past a sliced call with stale tainted state');
      const tFullSan = await analyze(codeZeroFp, { z3: false, closedWorld: true, budget: { timeoutMs: 8000 } });
      assertEqual(tFullSan.partial, false, 'resumed block must converge completely when budget suffices');
      assertEqual(tFullSan.taintFlows.length, 0, 'resumed heavySanitize call must return safe value with 0 flows');

      // 3. No partial/sliced summary cache pollution: a sliced call must never store a bogus summary
      //    that suppresses a subsequent call's taint flow.
      const codeNoCache = [
        'function heavyFlow(flag) {',
        '  var arr = [' + items50 + '];',
        '  var sum = 0;',
        '  for (var i = 0; i < arr.length; i++) { sum += arr[i]; }',
        '  return flag ? location.hash.slice(1) : "ok";',
        '}',
        'if (window.c1) { heavyFlow(true); } else { document.body.textContent = "other"; }',
        'document.body.innerHTML = heavyFlow(true);',
      ].join('\n');
      const tNoCache = await analyze(codeNoCache, { z3: false, closedWorld: true, budget: { timeoutMs: 8000 } });
      assertEqual(tNoCache.partial, false, 'resumed heavyFlow must finish cleanly');
      assert(tNoCache.taintFlows.length >= 1,
        'sliced first call must not cache a partial summary that drops taint on subsequent calls');
    },
  },
  {
    name: 'scheduler Tier 3: fair round-robin callbacks and 75% module.top reserve prevent callback starvation',
    fn: async () => {
      const items60 = Array.from({ length: 60 }, (_, i) => i).join(',');
      // 1. Heavy callback #1 registered first (~1690 steps) must not starve vulnerable callback #2 under 450-step budget.
      const codeCbFair = [
        'window.addEventListener("click", function heavyHandler() {',
        '  var a = [' + items60 + '];',
        '  var b = [' + items60 + '];',
        '  var s = 0;',
        '  for (var i = 0; i < a.length; i++) { if (a[i] > 10) s += a[i]; else s -= a[i]; }',
        '  for (var j = 0; j < b.length; j++) { if (b[j] > 10) s += b[j]; else s -= b[j]; }',
        '  document.body.textContent = String(s);',
        '});',
        'window.addEventListener("message", function vulnHandler(e) {',
        '  document.body.innerHTML = e.data;',
        '});',
      ].join('\n');
      const tCbFair = await analyze(codeCbFair, { z3: false, closedWorld: true, budget: { worklistSteps: 450 } });
      assertEqual(tCbFair.partial, true, 'tight budget must stop before heavyHandler finishes');
      assert(tCbFair.taintFlows.length >= 1,
        'Tier 3 round-robin must slice heavyHandler and run vulnHandler before budget expires');

      // 2. Heavy module.top loop (~425 steps) after addEventListener must pause at 75% reserve so registered callback runs.
      const codeTopReserve = [
        'window.addEventListener("message", function (e) {',
        '  document.body.innerHTML = e.data;',
        '});',
        'var a = [' + items60 + '];',
        'var total = 0;',
        'for (var i = 0; i < a.length; i++) { if (a[i] > 10) total += a[i]; else total -= a[i]; }',
      ].join('\n');
      const tReserve = await analyze(codeTopReserve, { z3: false, closedWorld: true, budget: { worklistSteps: 160 } });
      assertEqual(tReserve.partial, true, 'tight budget must stop before heavy module.top loop finishes');
      assert(tReserve.taintFlows.length >= 1,
        'Tier 3 75% module.top reserve must pause top-level loop to run already-registered message handler');

      // 3. Five sibling callbacks all invoking a shared heavy synchronous callee
      //    (~850 steps) whose cost exceeds each callback's Round-0 fair slice
      //    (~680 steps): without quantum escalation every callback slices inside
      //    the callee, discards its progress, and livelocks under shrinking fair
      //    shares (0 flows); with escalation Round 1 finishes heavySyncWork(1),
      //    populates _summaryCache, and all 5 callbacks complete cleanly.
      const codeEscalate = [
        'function heavySyncWork(k) {',
        '  var a = [' + items60 + '];',
        '  var b = [' + items60 + '];',
        '  var acc = k;',
        '  for (var i = 0; i < a.length; i++) { if (a[i] > 10) acc += a[i]; else acc -= a[i]; }',
        '  for (var j = 0; j < b.length; j++) { if (b[j] > 10) acc += b[j]; else acc -= b[j]; }',
        '  return acc;',
        '}',
        'window.addEventListener("click", function cb1() { if (heavySyncWork(1) > 0) document.getElementById("a").innerHTML = location.hash; });',
        'window.addEventListener("mousedown", function cb2() { if (heavySyncWork(1) > 0) document.getElementById("b").innerHTML = location.search; });',
        'window.addEventListener("mouseup", function cb3() { if (heavySyncWork(1) > 0) document.getElementById("c").innerHTML = location.pathname; });',
        'window.addEventListener("mousemove", function cb4() { if (heavySyncWork(1) > 0) document.getElementById("d").innerHTML = location.href; });',
        'window.addEventListener("keydown", function cb5() { if (heavySyncWork(1) > 0) document.getElementById("e").innerHTML = document.URL; });',
      ].join('\n');
      const tEsc = await analyze(codeEscalate, { z3: false, closedWorld: true, budget: { worklistSteps: 3500 } });
      assertEqual(tEsc.partial, false, 'escalating Tier-3 slice quantum must finish all 5 shared-callee callbacks cleanly');
      assertEqual(tEsc.taintFlows.length, 5, 'all 5 callbacks must complete their synchronous callee and report all 5 flows');
    },
  },

  {
    name: 'recursion D7 finite 1-hop argFieldTags: polymorphic factory records step cleanly while counters/strings/lists still terminate',
    fn: async () => {
      // 1. Precision: shared factory site (makeVNode) creating a component record
      //    (type: Object) whose render() creates an element record (type: String,
      //    props: Object) passed recursively to patch(vnode, container) with an
      //    opaque DOM container must step into the inner patch and detect the sink.
      const tPoly = await analyze(`
        function makeVNode(type, props) {
          return { type: type, props: props || null };
        }
        function patch(vnode, container) {
          if (typeof vnode.type === "object") {
            var child = vnode.type.render();
            patch(child, container);
          } else if (typeof vnode.type === "string" && vnode.props && vnode.props.innerHTML) {
            container.innerHTML = vnode.props.innerHTML;
          }
        }
        var comp = {
          render: function () {
            return makeVNode("div", { innerHTML: location.hash.slice(1) });
          }
        };
        patch(makeVNode(comp, null), document.getElementById("app"));
      `, { z3: false, closedWorld: true });
      assertEqual(tPoly.partial, false, 'polymorphic VNode recursion must converge');
      assertEqual(tPoly.taintFlows.length, 1, 'inner patch(divVNode, #app) must step via fresh 1-hop field tags and flag innerHTML');

      // 2. Termination soundness: unbounded numeric counter, growing string, and
      //    self-referential linked list allocated at a shared factory site must
      //    never diverge (finite tag universe maps numbers->'number', strings->'string',
      //    same-site refs->'site:i...').
      const tTerm = await analyze(`
        function makeBox(n, s, next) {
          return { depth: n, path: s, next: next };
        }
        function walk(box, dom) {
          if (window.cond) {
            walk(makeBox(box.depth + 1, box.path + "a", box), dom);
          }
          dom.innerHTML = location.hash.slice(1);
        }
        walk(makeBox(0, "", null), document.getElementById("app"));
      `, { z3: false, closedWorld: true, budget: { timeoutMs: 10000 } });
      assertEqual(tTerm.partial, false, 'counter/string/linked-list factory recursion must terminate cleanly');
      assertEqual(tTerm.taintFlows.length, 1, 'taint flow must still be reported soundly');
    },
  },
  {
    name: 'recursion D7 summary/meta.any cutoff: repeated Object.create(null)+Array.map deep clones converge and preserve nested taint',
    fn: async () => {
      const t = await analyze(`
        function isArray(v) { return Array.isArray(v); }
        function isObject(v) { return v !== null && Object.prototype.toString.call(v) === '[object Object]'; }
        function clone(t) {
          if (isArray(t)) return t.map(clone);
          if (isObject(t)) {
            const e = Object.create(null), ks = Object.keys(t), s = ks.length;
            let n = 0;
            for (; n < s; ++n) e[ks[n]] = clone(t[ks[n]]);
            return e;
          }
          return t;
        }
        const cfg = {
          a: 1, b: 'two',
          d: { x: 10, y: [1, 2, { z: location.hash.slice(1) }] },
          e: { m: { p: 'a', q: 'b' }, n: [4, 5] },
          k: { r: 1, s: 2, t: 3, u: 4, v: 5 }
        };
        const c1 = clone(cfg);
        const c2 = clone(c1);
        const c3 = clone(c2);
        document.body.innerHTML = c3.d.y[2].z;
      `, { z3: false, closedWorld: true, budget: { timeoutMs: 10000 } });
      assertEqual(t.partial, false, 'repeated deep clones over summary/meta.any cells must converge cleanly');
      assert(t.taintFlows.length >= 1, 'nested taint must survive three recursive deep clones');
    },
  },
  {
    name: 'termination: multi-unit HTML document fairly budgets later module units even when classic unit hits budget',
    fn: async () => {
      // Classic script unit burns many worklist steps with a non-trivial loop
      // over unknown DOM input; sibling `<script type="module">` unit performs
      // a fetch and a DOM-XSS sink. Under a tight step budget, Unit 1 hits its
      // per-unit slice, raising BUDGET_EXCEEDED (`partial: true`), while Unit 2
      // still receives its fair slice and completes both observations.
      const heavyLines = [];
      for (let i = 0; i < 40; i++) {
        heavyLines.push('if (location.search.indexOf("k' + i + '") >= 0) { acc += ' + i + '; }');
      }
      const html =
        '<!doctype html><html><body>' +
        '<script>var acc = 0; for (var i = 0; i < window.innerWidth; i++) { ' + heavyLines.join(' ') + ' }</script>' +
        '<script type="module">' +
        'const q = location.hash.slice(1);' +
        'fetch("https://api.example.test/search?q=" + encodeURIComponent(q));' +
        'document.body.innerHTML = q;' +
        '</script>' +
        '</body></html>';
      const t = await analyze({ 'index.html': html }, { z3: false, budget: { worklistSteps: 120 } });
      assertEqual(t.partial, true, 'classic unit exhausting its slice must mark trace.partial = true');
      const budAssumptions = t.assumptions.filter(a => a.reason === REASONS.BUDGET_EXCEEDED);
      assert(budAssumptions.length >= 1, 'exhausted classic unit slice must raise BUDGET_EXCEEDED');
      assert(t.taintFlows.length >= 1, 'later <script type="module"> unit must not be starved and must still detect DOM-XSS');
      const hasFetch = t.calls.some(c => c.callee && c.callee.calleeName === 'fetch');
      assert(hasFetch, 'later <script type="module"> unit must still record its fetch() call');

      // Unused budget rollover: when Unit 1 is tiny and finishes quickly,
      // Unit 2 inherits the full unused share and completes without partiality.
      const smallHtml =
        '<!doctype html><html><body>' +
        '<script>var x = 1;</script>' +
        '<script type="module">var y = 0; for (var j = 0; j < 10; j++) y += j; document.body.innerHTML = location.hash;</script>' +
        '</body></html>';
      const tRoll = await analyze({ 'index.html': smallHtml }, { z3: false, budget: { worklistSteps: 500 } });
      assertEqual(tRoll.partial, false, 'unused budget from fast Unit 1 must roll over so Unit 2 completes cleanly');
      assert(tRoll.taintFlows.length >= 1, 'Unit 2 flow must be detected after rollover');
    },
  },
  {
    name: 'termination: variadic arguments deep-merge proves read-only source slot while preserving prototype pollution recall',
    fn: async () => {
      const code = `
        function merge() {
          var target = arguments[0];
          var i = 1;
          var deep = false;
          if (typeof target === 'boolean') {
            deep = target;
            target = arguments[1] || {};
            i = 2;
          }
          if (!target || typeof target !== 'object') target = {};
          for (; i < arguments.length; i++) {
            var src = arguments[i];
            if (!src) continue;
            for (var k in src) {
              var prev = target[k];
              var val = src[k];
              if (target === val) continue;
              if (deep && val && typeof val === 'object') {
                var clone = prev && typeof prev === 'object' ? prev : (Array.isArray(val) ? [] : {});
                target[k] = merge(deep, clone, val);
              } else if (val !== undefined) {
                target[k] = val;
              }
            }
          }
          return target;
        }
        var payload = JSON.parse(location.hash.slice(1));
        merge(true, {}, payload);
        document.getElementById('out').innerHTML = ({}).polluted;
      `;
      const t = await analyze(code, { z3: false, profile: true, budget: { timeoutMs: 12000 } });
      assertEqual(t.partial, false, 'variadic arguments deep-merge must converge FULL');
      assert(t.taintFlows.length >= 1, 'prototype pollution flow through variadic arguments deep-merge must be detected');
      const arrNonCut = (t.stats.worklist.recNonCutoffReasons && t.stats.worklist.recNonCutoffReasons['freshSite:builtin:Array.prototype']) || 0;
      assert(arrNonCut <= 5, 'read-only source slot must prevent spurious Array.prototype non-cutoffs; got ' + arrNonCut);
    },
  },
  {
    name: 'recursion: boolean-mode separated SCC head caches inner mode independently without polluting outer return type',
    fn: async () => {
      const code = `
        var rpseudo = /^:([a-z]+)(?:\\(([^)]*)\\))?/;
        var rtag = /^([a-z]+)/;
        function preFilter(match) {
          var excess;
          if (match[2]) {
            excess = tokenize(match[2], true);
            if (excess) {
              match[2] = match[2].slice(0, match[2].length - excess);
              match[0] = match[0].slice(0, match[0].length - excess);
            }
          }
          return match.slice(0, 3);
        }
        function tokenize(selector, parseOnly) {
          var matched, match, tokens = [], soFar = selector;
          while (soFar) {
            matched = false;
            if ((match = rtag.exec(soFar))) {
              matched = match.shift();
              tokens.push(matched);
              soFar = soFar.slice(matched.length);
            }
            if ((match = rpseudo.exec(soFar))) {
              match = preFilter(match);
              if (match) {
                matched = match.shift();
                tokens.push(matched);
                soFar = soFar.slice(matched.length);
              }
            }
            if (!matched) break;
          }
          return parseOnly ? soFar.length : tokens;
        }
        var out1 = tokenize(location.hash ? ':not(' + location.hash + ')' : 'div');
        var out2 = tokenize(location.search ? ':is(' + location.search + ')' : 'span');
        if (typeof out1 === 'number') {
          document.getElementById('out').innerHTML = location.hash;
        }
        document.getElementById('safe').textContent = String(out1.length + out2.length);
      `;
      const t = await analyze(code, { z3: false, profile: true, budget: { timeoutMs: 12000 } });
      assertEqual(t.partial, false, 'boolean-mode mutual recursion must converge FULL');
      assertEqual(t.taintFlows.length, 0, 'outer tokenize(sel) must stay Array and not inherit Number from parseOnly=true');
      const tokStats = t.stats.hotspots.find(h => h.name === 'tokenize');
      assert(tokStats && tokStats.summaryHits >= 1, 'inner tokenize(str, true) must be cached and hit directly; got ' + JSON.stringify(tokStats && { hits: tokStats.summaryHits, misses: tokStats.summaryMisses }));
    },
  },
  {
    name: 'recursion: cross-boolean-mode cutoff soundly merges alternate mode observations without false negatives',
    fn: async () => {
      const code = `
        var flag = location.search.length > 0;
        function walk(depth, mode) {
          if (depth <= 0) return mode ? 'safe' : location.hash;
          if (mode === true) {
            return walk(depth - 1, false);
          }
          if (mode === false) {
            return walk(depth - 1, flag);
          }
          return walk(depth - 1, mode);
        }
        document.getElementById('out').innerHTML = walk(location.pathname.length, true);
      `;
      const t = await analyze(code, { z3: false, budget: { timeoutMs: 12000 } });
      assertEqual(t.partial, false, 'cross-boolean-mode recursion must converge FULL');
      assert(t.taintFlows.length >= 1, 'cross-boolean-mode cutoff must preserve taint returned by the false mode');
    },
  },
  {
    name: 'recursion: non-empty Array ancestor climbs once when inner mutual call passes a widened/shrunk Array',
    fn: async () => {
      const code = `
        function handleMatch(arr, n) {
          if (arr[0] === undefined) {
            document.getElementById('out').innerHTML = location.hash;
            return;
          }
          if (n > 0) loopMutate(n - 1);
        }
        function loopMutate(n) {
          var m = ['a', 'b'];
          for (var i = 0; i < location.search.length; i++) {
            m.shift();
            handleMatch(m, n);
          }
        }
        handleMatch(['first', 'second'], location.pathname.length);
      `;
      const t = await analyze(code, { z3: false, budget: { timeoutMs: 12000 } });
      assertEqual(t.partial, false, 'non-empty-to-widened Array mutual recursion must converge FULL');
      assert(t.taintFlows.length >= 1, 'widened/shrunk Array transition must explore arr[0] === undefined branch and detect XSS flow');
    },
  },
  {
    name: 'recursion: freshly widened scalar arguments explore base cases soundly without cutting off prematurely',
    fn: async () => {
      // 1. Countdown returning an object whose base case holds taint (depth === 0)
      const tObj = await analyze(`
        function walk(depth, payload) {
          const box = { v: depth === 0 ? payload : 'safe' };
          if (depth > 0) {
            const inner = walk(depth - 1, payload);
            document.getElementById('inner').innerHTML = inner.v;
          }
          return box;
        }
        const top = walk(2, location.hash);
        document.getElementById('top').innerHTML = top.v;
      `, { z3: false, budget: { timeoutMs: 12000 } });
      assertEqual(tObj.partial, false, 'countdown object return must converge FULL');
      assert(tObj.taintFlows.length >= 1, 'widened countdown must reach depth === 0 base case and report taint flow');

      // 2. Safe control with constant payload must remain 0 flows
      const tSafe = await analyze(`
        function walk(depth, x) {
          const box = { v: depth === 0 ? x : 'safe' };
          if (depth > 0) {
            const inner = walk(depth - 1, x);
            document.getElementById('inner').innerHTML = inner.v;
          }
          return box;
        }
        const top = walk(2, 'constant');
        document.getElementById('top').innerHTML = top.v;
      `, { z3: false, budget: { timeoutMs: 12000 } });
      assertEqual(tSafe.partial, false, 'safe countdown must converge FULL');
      assertEqual(tSafe.taintFlows.length, 0, 'safe countdown must produce 0 flows');

      // 3. Deep countdown (1000) with sink exclusively inside depth === 0 base case
      const tDeep = await analyze(`
        function walk(depth, payload) {
          if (depth === 0) {
            document.getElementById('base').innerHTML = payload;
            return 'done';
          }
          return walk(depth - 1, payload);
        }
        walk(1000, location.hash);
      `, { z3: false, budget: { timeoutMs: 12000 } });
      assertEqual(tDeep.partial, false, 'deep countdown must terminate via interval widening');
      assertEqual(tDeep.taintFlows.length, 1, 'deep countdown must detect base-case innerHTML sink');

      // 4. Growing string & oscillating numeric recursion terminate and reach exit branches
      const tStr = await analyze(`
        function build(s, payload) {
          if (s.length > 5) {
            document.getElementById('out').innerHTML = payload;
            return s;
          }
          return build(s + 'a', payload);
        }
        build('x', location.hash);
      `, { z3: false, budget: { timeoutMs: 12000 } });
      assertEqual(tStr.partial, false, 'growing string recursion must converge FULL');
      assertEqual(tStr.taintFlows.length, 1, 'growing string recursion must reach length > 5 sink');

      const tOsc = await analyze(`
        function osc(n, payload) {
          if (n === 99) {
            document.getElementById('out').innerHTML = payload;
            return 'hit';
          }
          if (n > 0) return osc(-n - 1, payload);
          return osc(-n + 1, payload);
        }
        osc(1, location.hash);
      `, { z3: false, budget: { timeoutMs: 12000 } });
      assertEqual(tOsc.partial, false, 'oscillating numeric recursion must converge FULL');
      assertEqual(tOsc.taintFlows.length, 1, 'oscillating numeric recursion must reach n === 99 sink');
    },
  },
];

module.exports = { tests };





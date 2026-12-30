// multi-script-fairness-and-perf.test.js — focused behavioral tests for Wave 8J-2:
//   * Fair per-<script> budget slicing on multi-script classic HTML pages so an
//     oversized early script cannot starve later scripts' network/CSP/taint coverage
//   * Zero-overhead FULL completion when multi-script pages finish within budget
//   * Non-control pure-string accumulator diamond merging (collapsing sequential
//     `if (c_i) url += "&k=" + v` chains without losing control/path correlation)
//   * Deterministic `#H:` 128-bit valueFingerprint Merkle compression

'use strict';

const api = require('../src/index.js');
const cspDerive = require('../consumers/csp-derive.js');
const fetchTrace = require('../consumers/fetch-trace.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'Fair per-script budget slicing prevents an oversized first <script> from starving later <script> tags',
    async fn() {
      // Script 1 intentionally burns steps in a dynamic opaque-bound work loop;
      // Script 2 performs a real fetch() + DOM-XSS sink. With a tight stepLimit,
      // Script 1 gets its fair slice and execution advances cleanly to Script 2.
      const lines = ['var acc = 0;'];
      for (let i = 0; i < 40; i++) {
        lines.push('if (window.__c' + i + ') { acc += ' + (i + 1) + '; } else { acc += ' + (i + 2) + '; }');
      }
      const heavyScript = lines.join('\n');
      const secondScript = `
        fetch('https://api.example/v2/status?q=' + encodeURIComponent(location.hash.slice(1)));
        document.getElementById('out').innerHTML = location.search;
      `;
      const html = '<!doctype html><html><body><div id="out"></div>' +
        '<script>' + heavyScript + '</script>' +
        '<script>' + secondScript + '</script>' +
        '</body></html>';

      const trace = await api.analyze({ 'index.html': html }, {
        contextUrl: 'https://app.example/',
        z3: false,
        budget: { worklistSteps: 160 },
      });

      assertEqual(trace.partial, true, 'budget-sliced multi-script trace must honestly set partial=true');
      assert(trace.assumptions.some(a => a.reason === 'budget-exceeded' && /fair per-script/i.test(a.details)),
        'must record a budget-exceeded assumption naming fair per-script slicing: ' + JSON.stringify(trace.assumptions));

      const csp = cspDerive.fromTrace(trace, { contextUrl: 'https://app.example/' });
      assert(csp['connect-src'].includes('https://api.example'),
        'second <script> connect-src origin must be recovered despite heavy first script: ' + JSON.stringify(csp['connect-src']));

      const ft = fetchTrace.fromTrace(trace);
      const reqs = Array.isArray(ft) ? ft : (ft.requests || []);
      assert(reqs.some(r => String(r.url || r.urlPattern || '').includes('https://api.example/v2/status')),
        'second <script> fetch request must be recovered: ' + JSON.stringify(reqs));

      assert(trace.taintFlows.length >= 1,
        'second <script> DOM-XSS flow must be recovered despite heavy first script');
    },
  },
  {
    name: 'Multi-script classic HTML page within budget completes FULL with zero slicing assumptions',
    async fn() {
      const html = '<!doctype html><html><body><div id="out"></div>' +
        '<script>window.BASE = "https://cdn.example";</script>' +
        '<script>fetch(window.BASE + "/data.json");</script>' +
        '<script>document.getElementById("out").textContent = "ok";</script>' +
        '</body></html>';

      const trace = await api.analyze({ 'index.html': html }, {
        contextUrl: 'https://app.example/',
        z3: false,
        budget: { timeoutMs: 5000 },
      });
      assertEqual(trace.partial, false, 'small multi-script page must complete FULL');
      assert(!trace.assumptions.some(a => a.reason === 'budget-exceeded'),
        'must not raise budget-exceeded when all scripts finish within budget');
      const csp = cspDerive.fromTrace(trace, { contextUrl: 'https://app.example/' });
      assert(csp['connect-src'].includes('https://cdn.example'),
        'cross-script global window.BASE must propagate cleanly into script 2 fetch');
    },
  },
  {
    name: 'Non-control string-accumulator diamond merge collapses 10 sequential optional query branches without losing path correlation',
    async fn() {
      // 10 independent optional query appends would explode to 2^10 = 1024 paths without merging.
      const code = `
        var url = 'https://srv.example/api?base=1';
        if (window.a0) url += '&p0=' + window.v0;
        if (window.a1) url += '&p1=' + window.v1;
        if (window.a2) url += '&p2=' + window.v2;
        if (window.a3) url += '&p3=' + window.v3;
        if (window.a4) url += '&p4=' + window.v4;
        if (window.a5) url += '&p5=' + window.v5;
        if (window.a6) url += '&p6=' + window.v6;
        if (window.a7) url += '&p7=' + window.v7;
        if (window.a8) url += '&p8=' + window.v8;
        if (window.a9) url += '&p9=' + window.v9;
        fetch(url);
      `;
      const trace = await api.analyze({ 'app.js': code }, {
        contextUrl: 'https://app.example/',
        z3: false,
        profile: true,
        budget: { timeoutMs: 5000 },
      });
      assertEqual(trace.partial, false, '10-branch string accumulator must converge FULL');
      assert(trace.stats.worklist.maxVariantsAtBlock <= 4,
        'non-control string-accumulator branches must merge without 2^N blowup; maxVar=' +
        trace.stats.worklist.maxVariantsAtBlock);
      const csp = cspDerive.fromTrace(trace, { contextUrl: 'https://app.example/' });
      assert(csp['connect-src'].includes('https://srv.example'),
        'merged accumulator must preserve https://srv.example origin');

      // Precision guard: a path-correlated sanitizer/safe-value branch MUST NOT falsely merge.
      const guardCode = `
        var ok = window.flag;
        var s = 'prefix:';
        if (ok) {
          s = 'prefix:safe';
        } else {
          s = 'prefix:' + location.hash.slice(1);
        }
        if (ok) {
          document.getElementById('out').innerHTML = s;
        }
      `;
      const guardTrace = await api.analyze({ 'guard.js': guardCode }, { z3: false });
      assertEqual(guardTrace.taintFlows.length, 0,
        'taint-differing branches sharing a prefix must never merge and cause false positives');
    },
  },
  {
    name: 'Sliced async callees resume incrementally and sibling callbacks yield instead of duplicating cold walks',
    async fn() {
      const branches = [];
      for (let i = 0; i < 120; i++) {
        branches.push('if (n > ' + i + ') acc += ' + (i + 1) + ';');
      }
      const code = `
        var src = location.hash;
        async function heavyAsync(n, payload) {
          var acc = 0;
          ${branches.join('\n          ')}
          var v = await Promise.resolve(payload);
          return acc > 0 ? v : '';
        }
        document.getElementById('b1').addEventListener('click', async function () {
          document.getElementById('out').innerHTML = await heavyAsync(80, src);
        });
        document.getElementById('b2').addEventListener('click', async function () {
          document.getElementById('out').innerHTML = await heavyAsync(80, src);
        });
        document.getElementById('b3').addEventListener('click', async function () {
          document.getElementById('out').innerHTML = await heavyAsync(80, src);
        });
        document.getElementById('b4').addEventListener('click', async function () {
          document.getElementById('out').innerHTML = await heavyAsync(80, src);
        });
      `;
      const trace = await api.analyze({ 'app.js': code }, {
        z3: false,
        profile: true,
        budget: { worklistSteps: 450 },
      });
      assertEqual(trace.partial, false, 'shared sliced async callee across 4 callbacks must converge FULL within 450 steps');
      assertEqual(trace.warnings.length, 0, 'must produce zero engine warnings');
      assertEqual(trace.taintFlows.length, 4, 'must preserve all 4 DOM-XSS taint flows through resumed async callee');
      const heavy = (trace.stats.hotspots || []).find(h => h.name === 'heavyAsync');
      assert(heavy, 'profiler must record heavyAsync stats');
      assert((heavy.storeSkips && heavy.storeSkips.sliced >= 1),
        'test must exercise actual mid-walk slicing on heavyAsync; storeSkips=' + JSON.stringify(heavy.storeSkips));
      assertEqual(heavy.calls, 1, 'incremental async resume + cold-callee yield must walk heavyAsync exactly once');
      assertEqual((heavy.missReasons && heavy.missReasons.cold) || 0, 1,
        'cooperative cold-callee dedup must avoid N cold misses');
      assert(heavy.summaryHits >= 3, 'sibling callbacks must reuse heavyAsync summary; got hits=' + heavy.summaryHits);
    },
  },
];

module.exports = { tests };


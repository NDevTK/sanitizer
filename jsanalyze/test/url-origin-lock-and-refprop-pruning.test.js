// url-origin-lock-and-refprop-pruning.test.js — behavioral & soundness tests for:
//   * WHATWG URL §4.3 origin-locked static relative URLs against safe/same-origin
//     bases (including `document.currentScript.src || document.baseURI` disjuncts)
//   * HTML Living Standard §4.12.1.1 `document.currentScript` for standalone/dynamic
//     classic scripts (same-origin vs cross-origin CSP soundness)
//   * Per-block dead `refinedProps[p]` pruning with `GEN.copyRefinementMeta`
//     invalidation preservation
//   * Lossless single-field Cartesian merge on plain data objects & safe `dom:*`
//     element cell merges without breaking correlated multi-field guards

'use strict';

const api = require('../src/index.js');
const cspDerive = require('../consumers/csp-derive.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'Static relative URL against (currentScript.src || document.baseURI) is origin-locked with clean CSP',
    async fn() {
      const script = `
        var SCRIPT_URL = (typeof document !== 'undefined' &&
          document.currentScript && document.currentScript.src)
          ? document.currentScript.src : null;
        var baseUrl = SCRIPT_URL || document.baseURI;
        var workerUrl = new URL('../vendor/tool.js', baseUrl).href;
        var s = document.createElement('script');
        s.src = workerUrl;
        document.head.appendChild(s);
        import(new URL('../vendor/mod.esm.js', baseUrl).href);
      `;
      // Both with and without contextUrl: 0 URL-script FPs and clean `'self'` CSP (no `*`).
      const tWith = await api.analyze({ 'loader.js': script }, {
        contextUrl: 'https://app.example/sub/',
        z3: false,
      });
      assertEqual(tWith.partial, false, 'loader.js with contextUrl must finish FULL');
      assertEqual(tWith.taintFlows.length, 0,
        'static relative URL against same-origin base must not flag script.src / import() FPs');
      const cspWith = cspDerive.fromTrace(tWith, { contextUrl: 'https://app.example/sub/' });
      assert(!cspWith['script-src'].includes('*'),
        'script-src must not widen to * for same-origin static relative URL; got ' + JSON.stringify(cspWith['script-src']));
      assert(cspWith['script-src'].includes("'self'"),
        'script-src must include self; got ' + JSON.stringify(cspWith['script-src']));

      const tNo = await api.analyze({ 'loader.js': script }, { z3: false });
      assertEqual(tNo.partial, false, 'loader.js without contextUrl must finish FULL');
      assertEqual(tNo.taintFlows.length, 0,
        'static relative URL without contextUrl must still have 0 URL-script FPs');
      const cspNo = cspDerive.fromTrace(tNo);
      assert(!cspNo['script-src'].includes('*'),
        'script-src without contextUrl must not widen to *; got ' + JSON.stringify(cspNo['script-src']));
    },
  },
  {
    name: 'URL origin-lock soundness controls: tainted inputs, protocol-relative, HTML sink, and cross-origin currentScript',
    async fn() {
      // 1. Tainted relative URL -> MUST STILL FLOW into script.src.
      const tRel = await api.analyze({
        'a.js': "var s = document.createElement('script'); s.src = new URL(location.hash.slice(1), document.baseURI).href;",
      }, { z3: false });
      assert(tRel.taintFlows.length >= 1, 'tainted urlArg against document.baseURI must still flow to script.src');

      // 2. Tainted base URL -> MUST STILL FLOW into script.src.
      const tBase = await api.analyze({
        'b.js': "var s = document.createElement('script'); s.src = new URL('../vendor/tool.js', location.hash.slice(1)).href;",
      }, { z3: false });
      assert(tBase.taintFlows.length >= 1, 'tainted baseArg with static relative urlArg must still flow to script.src');

      // 3. Protocol-relative `//evil.example/x.js` against document.baseURI -> MUST NOT claim `'self'` in CSP!
      const tProtoRel = await api.analyze({
        'c.js': "var s = document.createElement('script'); s.src = new URL('//evil.example/x.js', document.baseURI).href;",
      }, { contextUrl: 'https://app.example/', z3: false });
      const cspProtoRel = cspDerive.fromTrace(tProtoRel, { contextUrl: 'https://app.example/' });
      assert(cspProtoRel['script-src'].some(o => o === 'https://evil.example' || o === '*'),
        'protocol-relative //evil.example must never collapse to self-only CSP; got ' + JSON.stringify(cspProtoRel['script-src']));

      // 4. HTML sink soundness: `U:O` proves origin lock, NOT HTML safety.
      const tHtml = await api.analyze({
        'd.js': "document.body.innerHTML = new URL('../vendor/tool.js', document.baseURI).href;",
      }, { z3: false });
      assert(tHtml.taintFlows.length >= 1,
        'origin-locked URL derived from document.baseURI must still flow to innerHTML (U:O is not an HTML sanitizer)');

      // 5. Cross-origin currentScript.src: must resolve to CDN origin in CSP, never falsely `'self'`.
      const tCross = await api.analyze({
        'https://cdn.other.example/lib/sdk.js':
          "var s = document.createElement('script'); s.src = new URL('./worker.js', document.currentScript.src).href;",
      }, { contextUrl: 'https://app.example/', z3: false });
      const cspCross = cspDerive.fromTrace(tCross, { contextUrl: 'https://app.example/' });
      assert(cspCross['script-src'].includes('https://cdn.other.example'),
        'cross-origin currentScript.src must resolve to https://cdn.other.example in CSP; got ' +
        JSON.stringify(cspCross['script-src']));
    },
  },
  {
    name: 'Dead refinedProps pruning collapses optional option-builder blowup while keeping live refinements and invalidation sound',
    async fn() {
      // 1. Perf: 8 sequential independent `if (options && options.k)` writes into `opts`
      //    must collapse cleanly (maxVariants <= 4 instead of hitting 16).
      const optCode = `
        function buildOpts(options) {
          var opts = {};
          if (options && options.a != null) opts.a = options.a;
          if (options && options.b != null) opts.b = options.b;
          if (options && options.c) opts.c = options.c;
          if (options && options.d) opts.d = options.d;
          if (options && typeof options.e === 'function') opts.e = options.e;
          if (options && typeof options.f === 'boolean') opts.f = options.f;
          if (options && typeof options.g === 'string') opts.g = options.g;
          if (options && options.h) opts.h = options.h;
          return opts;
        }
        window.run = function (x) { return buildOpts(x); };
      `;
      const tOpt = await api.analyze({ 'opts.js': optCode }, { z3: false, profile: true });
      assertEqual(tOpt.partial, false, 'buildOpts must finish FULL');
      const hOpt = (tOpt.stats.hotspots || []).find(h => h.name === 'buildOpts');
      assert(hOpt, 'profiler must record buildOpts');
      assert(hOpt.maxVariants <= 4,
        'dead refinedProps pruning + lossless single-field merge must collapse buildOpts variants; got maxV=' +
        hOpt.maxVariants);

      // 2. Soundness control A: live refinedProps[prop] read downstream MUST be preserved.
      const liveCode = `
        function checkRole(obj) {
          var out = '';
          if (obj.deadFlag) { out = 'a'; } else { out = 'b'; }
          if (obj.role === 'admin') {
            if (obj.deadFlag2) { out += '1'; } else { out += '2'; }
            if (obj.role !== 'admin') {
              document.getElementById('out').innerHTML = location.hash.slice(1);
            }
          }
          return out;
        }
        window.go = function (o) { return checkRole(o); };
      `;
      const tLive = await api.analyze({ 'live.js': liveCode }, { z3: false });
      assertEqual(tLive.partial, false, 'live refProp test must finish FULL');
      assertEqual(tLive.taintFlows.length, 0,
        'live refinedProps.role must be preserved across joins to refute unreachable branch');

      // 3. Soundness control B: pruning a dead prop while keeping a live prop MUST
      //    preserve epoch/scope invalidation metadata so opaque mutation still expires it!
      const mutCode = `
        function mutateCheck(obj) {
          if (obj.role === 'admin' && obj.deadProp === 'x') {
            var k = window.flag ? 1 : 2;
            // Join block here prunes deadProp while keeping live role!
            window.__opaqueMutate(obj);
            if (obj.role !== 'admin') {
              document.getElementById('out').innerHTML = location.hash.slice(1) + k;
            }
          }
        }
        window.go = function (o) { mutateCheck(o); };
      `;
      const tMut = await api.analyze({ 'mut.js': mutCode }, { z3: false });
      assertEqual(tMut.partial, false, 'mutation invalidation test must finish FULL');
      assert(tMut.taintFlows.length >= 1,
        'retained refinedProps.role after pruning deadProp must still expire on opaque mutation');
    },
  },
  {
    name: 'Correlated multi-field objects and single-sided or tainted DOM writes never falsely merge',
    async fn() {
      // 1. Multi-field correlated guard MUST NOT merge (0 FPs).
      const corrCode = `
        function buildState(ok) {
          var o = {};
          if (ok) {
            o.safe = true;
            o.val = 'clean';
          } else {
            o.safe = false;
            o.val = location.hash.slice(1);
          }
          if (o.safe) {
            document.getElementById('out').innerHTML = o.val;
          }
        }
        window.go = function (ok) { buildState(ok); };
      `;
      const tCorr = await api.analyze({ 'corr.js': corrCode }, { z3: false });
      assertEqual(tCorr.partial, false, 'correlated multi-field test must finish FULL');
      assertEqual(tCorr.taintFlows.length, 0,
        'multi-field correlated object { safe, val } must never merge and cause a false positive');

      // 2. Single-sided DOM element write MUST NOT kill prior taint on the untouched branch.
      const domSingleSide = `
        var st = document.getElementById('status');
        st.title = location.hash.slice(1);
        if (window.flag) {
          st.title = 'safe';
        }
        // On !window.flag, st.title still holds location.hash!
        document.getElementById('out').innerHTML = st.title;
      `;
      const tDom1 = await api.analyze({ 'dom1.js': domSingleSide }, { z3: false });
      assertEqual(tDom1.partial, false, 'single-sided DOM write test must finish FULL');
      assert(tDom1.taintFlows.length >= 1,
        'single-sided DOM write on dom:getElementById must preserve prior taint on untouched branch');

      // 3. Tainted vs untainted DOM textContent write MUST preserve branch correlation.
      const domTaintCorr = `
        var st = document.getElementById('status');
        var ok = window.flag;
        if (ok) {
          st.textContent = 'safe';
        } else {
          st.textContent = location.hash.slice(1);
        }
        if (ok) {
          document.getElementById('out').innerHTML = st.textContent;
        }
      `;
      const tDom2 = await api.analyze({ 'dom2.js': domTaintCorr }, { z3: false });
      assertEqual(tDom2.partial, false, 'DOM taint correlation test must finish FULL');
      assertEqual(tDom2.taintFlows.length, 0,
        'tainted vs untainted dom:getElementById.textContent must not merge across correlated branches');
    },
  },
];

module.exports = { tests };

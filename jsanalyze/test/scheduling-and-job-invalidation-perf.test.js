// scheduling-and-job-invalidation-perf.test.js — behavioral & soundness tests for:
//   * Two-tier callback scheduling (Tier 1 real callbacks before Tier 2 onlyIfUncalled)
//   * Per-function `jobInvalidated` isolation (pure summaries survive source invalidation;
//     job-sensitive summaries still distinguish pre- vs post-invalidation reads)
//   * Strong DOM property overwrite avoids spurious readLog / heapCellDiff summary misses
//     while weak (multi-cell) DOM overwrites remain sound
//   * Array.prototype.join deferred TF.joinFacts preserves taint & sanitizer facts
//   * k-CFA `@c`/`@p` normalization on `cel:` event-target keys in callback dedup

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'Two-tier callback scheduler drains real listeners before onlyIfUncalled fallbacks',
    async fn() {
      // `renderSafe` is a global function (registered as `onlyIfUncalled: true`).
      // Under a tight step budget with a competing listener, Tier 1 runs both real
      // click listeners first, marking `renderSafe` invoked so Tier 2 skips walking
      // it speculatively with `O:?`. Meanwhile `uncalledVuln` is genuinely never
      // invoked by any listener, so Tier 2 still walks it and flags its XSS sink.
      const branchLines = [];
      for (let i = 0; i < 40; i++) {
        branchLines.push('if (window.__k' + i + ') acc += ' + (i + 1) + ';');
      }
      const html = `<!doctype html><html><body>
        <button id="b1"></button><button id="b2"></button>
        <div id="safe"></div><div id="bad"></div>
        <script>
          function renderSafe(msg) {
            // Only ever called with a constant safe string by the real click handler.
            document.getElementById('safe').innerHTML = msg;
          }
          function uncalledVuln() {
            document.getElementById('bad').innerHTML = location.hash.slice(1);
          }
          window.renderSafe = renderSafe;
          window.uncalledVuln = uncalledVuln;
          document.getElementById('b1').addEventListener('click', function () {
            var acc = 0;
            ${branchLines.join('\n            ')}
            if (acc >= 0) renderSafe('hello');
          });
          document.getElementById('b2').addEventListener('click', function () {
            renderSafe('world');
          });
        </script>
      </body></html>`;

      const trace = await api.analyze({ 'index.html': html }, {
        z3: false,
        profile: true,
        budget: { worklistSteps: 600 },
      });
      assertEqual(trace.partial, false, 'two-tier callback example must converge FULL');
      assertEqual(trace.warnings.length, 0, 'must produce zero warnings');
      // Only `uncalledVuln` should emit a taint flow; `renderSafe` must have 0 flows.
      assertEqual(trace.taintFlows.length, 1,
        'uncalledVuln must be reached in Tier 2 while renderSafe has zero flows; got ' +
        trace.taintFlows.length);
      const renderStat = (trace.stats.hotspots || []).find(h => h.name === 'renderSafe');
      assert(renderStat, 'profiler must record renderSafe');
      const listenerCalls = Object.values(renderStat.callers || {}).reduce((a, b) => a + b, 0);
      assertEqual(renderStat.calls, listenerCalls,
        'renderSafe must only be walked via real listeners, never as a Tier-2 onlyIfUncalled fallback; ' +
        'calls=' + renderStat.calls + ' callers=' + JSON.stringify(renderStat.callers));
      // The #safe assignment must stay concrete/oneOf ('hello' | 'world'), never widened to opaque O:?.
      const safeAssigns = trace.innerHtmlAssignments.filter(a => a.value && a.value.kind === 'oneOf');
      assert(safeAssigns.length >= 1,
        'renderSafe innerHTML must remain exact oneOf("hello","world") rather than opaque O:?');
    },
  },
  {
    name: 'jobInvalidated isolation keeps pure summaries cached while invalidating job-sensitive summaries',
    async fn() {
      // 1. Pure helper `wrapTag` does NOT read any mutable page source. Calling
      //    `localStorage.setItem` / mutating `location.hash` between calls must NOT
      //    invalidate its summary cache entry.
      const pureCode = `
        function wrapTag(x) {
          var s = '[' + x + ']';
          return s + '!';
        }
        var a = wrapTag('ok');
        localStorage.setItem('theme', 'dark');
        var b = wrapTag('ok');
        location.hash = '#done';
        var c = wrapTag('ok');
        document.getElementById('out').textContent = a + b + c;
      `;
      const pureTrace = await api.analyze({ 'pure.js': pureCode }, { z3: false, profile: true });
      assertEqual(pureTrace.partial, false, 'pure helper test must finish FULL');
      const wrapStat = (pureTrace.stats.hotspots || []).find(h => h.name === 'wrapTag');
      assert(wrapStat, 'profiler must record wrapTag');
      assertEqual(wrapStat.calls, 1, 'pure wrapTag must walk only once across source invalidations; calls=' + wrapStat.calls);
      assert(wrapStat.summaryHits >= 2, 'pure wrapTag must hit summary cache after source invalidations; hits=' + wrapStat.summaryHits);

      // 2. Soundness control: a job-sensitive helper `readHash()` reads `location.hash`.
      //    If `readHash()` is called before `location.hash = ...` and checked `=== "#safe"`,
      //    a second call to `readHash()` AFTER `location.hash` is mutated MUST NOT reuse the
      //    pre-invalidation summary / symbol (otherwise `h1 === h2` would falsely suppress
      //    the XSS sink on `h2`!).
      const soundCode = `
        function readHash() {
          return location.hash;
        }
        var h1 = readHash();
        if (h1 === '#safe') {
          location.hash = window.__nextHash || '#other';
          var h2 = readHash();
          if (h2 !== '#safe') {
            document.getElementById('out').innerHTML = h2;
          }
        }
      `;
      const soundTrace = await api.analyze({ 'sound.js': soundCode }, { z3: false, profile: true });
      assertEqual(soundTrace.partial, false, 'job-sensitive soundness control must finish FULL');
      assert(soundTrace.taintFlows.length >= 1,
        'readHash() after location.hash invalidation must NOT reuse pre-invalidation summary symbol and drop the XSS flow');
      const rhStat = (soundTrace.stats.hotspots || []).find(h => h.name === 'readHash');
      assert(rhStat && rhStat.calls >= 2,
        'job-sensitive readHash() must re-walk after location.hash invalidation; calls=' + (rhStat && rhStat.calls));
    },
  },
  {
    name: 'Strong DOM property overwrites avoid spurious heapCellDiff misses while weak writes stay sound',
    async fn() {
      // 1. `resetBox(el)` overwrites `el.className` and `el.title` strongly without reading
      //    their prior values. Distinct prior values on `el` must not cause summary misses.
      const strongCode = `
        var el = document.createElement('div');
        function resetBox(node) {
          node.className = 'box';
          node.title = 'ready';
        }
        el.className = 'before-1';
        el.title = 't1';
        resetBox(el);
        el.className = 'before-2';
        el.title = 't2';
        resetBox(el);
        el.className = 'before-3';
        el.title = 't3';
        resetBox(el);
      `;
      const strongTrace = await api.analyze({ 'strong.js': strongCode }, { z3: false, profile: true });
      assertEqual(strongTrace.partial, false, 'strong DOM overwrite test must finish FULL');
      const resetStat = (strongTrace.stats.hotspots || []).find(h => h.name === 'resetBox');
      assert(resetStat, 'profiler must record resetBox');
      assertEqual(resetStat.calls, 1,
        'strong DOM property overwrites must not log spurious reads that break summary reuse; calls=' +
        resetStat.calls + ' misses=' + JSON.stringify(resetStat.missReasons));
      assert(resetStat.summaryHits >= 2,
        'subsequent resetBox calls must hit summary cache; hits=' + resetStat.summaryHits);

      // 2. Soundness control: weak DOM property write across a disjunct of two elements
      //    must preserve taint written to either element and keep prior values joined.
      const weakCode = `
        var a = document.createElement('div');
        var b = document.createElement('div');
        a.title = location.hash.slice(1);
        b.title = 'safe';
        var target = window.flag ? a : b;
        target.title = 'overwritten';
        // Because target may be b, a.title may STILL hold location.hash!
        document.getElementById('out').innerHTML = a.title;
      `;
      const weakTrace = await api.analyze({ 'weak.js': weakCode }, { z3: false });
      assertEqual(weakTrace.partial, false, 'weak DOM overwrite test must finish FULL');
      assert(weakTrace.taintFlows.length >= 1,
        'weak write to disjunct DOM element must NOT strongly kill prior taint on element a');
    },
  },
  {
    name: 'Array.prototype.join preserves taint and sanitizer facts across fast and slow paths',
    async fn() {
      const code = `
        var clean = ['hello', 'world'].join(' ');
        document.getElementById('a').innerHTML = clean;

        var raw = location.hash.slice(1);
        var dirty = ['<b>', raw, '</b>'].join('');
        document.getElementById('b').innerHTML = dirty;

        var single = [raw].join(',');
        document.getElementById('c').innerHTML = single;

        var encoded = ['<p>', encodeURIComponent(raw), '</p>'].join('');
        document.getElementById('d').innerHTML = encoded;
      `;
      const trace = await api.analyze({ 'join.js': code }, { z3: false });
      assertEqual(trace.partial, false, 'Array.join test must finish FULL');
      // `dirty` (#b) and `single` (#c) must both flow; `clean` (#a) and `encoded` (#d) must be clean.
      assertEqual(trace.taintFlows.length, 2,
        'Array.join must flag raw tainted joins (#b, #c) and suppress clean/encoded joins (#a, #d); got ' +
        trace.taintFlows.length);
    },
  },
  {
    name: 'k-CFA cel: eventTarget normalization deduplicates repeated listener registrations across call sites',
    async fn() {
      const code = `
        function onClick() {
          document.getElementById('out').innerHTML = location.hash.slice(1);
        }
        function wireButton() {
          var btn = document.createElement('button');
          btn.addEventListener('click', onClick);
          return btn;
        }
        wireButton();
        wireButton();
        wireButton();
        wireButton();
        wireButton();
      `;
      const trace = await api.analyze({ 'kcfa-cb.js': code }, { z3: false, profile: true });
      assertEqual(trace.partial, false, 'k-CFA callback dedup test must finish FULL');
      assert(trace.taintFlows.length >= 1, 'onClick DOM-XSS flow must be preserved');
      const onClickStat = (trace.stats.hotspots || []).find(h => h.name === 'onClick');
      assert(onClickStat, 'profiler must record onClick');
      // 5 distinct call sites coalesce to 1 registered callback (walked at most once per
      // fixpoint verification pass, i.e., <= 2 total instead of 5-10).
      assert(onClickStat.calls <= 2,
        'normalizing @c/@p k-CFA suffixes on cel: eventTarget must coalesce 5 call sites to 1 callback; calls=' + onClickStat.calls);
    },
  },
];

module.exports = { tests };

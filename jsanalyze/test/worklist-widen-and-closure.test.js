// test/worklist-widen-and-closure.test.js — focused unit tests for Wave 6X:
//   - Widening-generation lazy superseding & tombstone cleanup in worklist/variants
//   - Block-level dynIdx relevance pruning & concrete-key dynIdxLeq
//   - JSON-closure leaf/trie memoization & invalidation on accessor/proto mutation
//   - Proto-provenance carrier-mask & step deduplication
//   - Prototype-pollution loop convergence vs guarded patch precision

'use strict';

const api = require('../src/index.js');
const cspDerive = require('../consumers/csp-derive.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'widened loop with dynamic property walk converges cleanly and preserves entry path precision',
    async fn() {
      const code = `
        function walk(root, keys, val) {
          var cur = root;
          for (var i = 0; i < keys.length; i++) {
            var k = keys[i];
            if (k === '__proto__') return;
            if (cur[k] === undefined) cur[k] = {};
            cur = cur[k];
          }
          cur.out = val;
        }
        var target = { safe: 'ok' };
        var p = location.hash.slice(1).split('.');
        walk(target, p, location.search);
        var fresh = {};
        document.body.innerHTML = fresh.out;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false, 'walk loop should converge without hitting budget');
      assert(trace.taintFlows.length >= 1, 'polluted property write through dynamic walk must flow to sink');
    },
  },
  {
    name: 'nested widened loops retain outer entry variant when inner loop widens across generations',
    async fn() {
      const code = `
        function run(rows, val) {
          var out = '';
          for (var i = 0; i < rows.length; i++) {
            var parts = rows[i].split(',');
            for (var j = 0; j < parts.length; j++) {
              if (j === 0 && i === 0) out = val;
              else out = out + parts[j];
            }
          }
          return out;
        }
        var res = run(location.search.split('&'), location.hash);
        document.body.innerHTML = res;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false, 'nested widened loops should converge cleanly');
      assert(trace.taintFlows.length >= 1, 'entry-iteration assignment (i===0 && j===0) must survive inner/outer widening');
    },
  },
  {
    name: 'prototype-pollution guard (constructor function check + __proto__) suppresses pollution while unguarded nested path flags it',
    async fn() {
      const vulnCode = `
        function setKey(obj, keys, value) {
          var o = obj;
          for (var i = 0; i < keys.length - 1; i++) {
            var key = keys[i];
            if (key === '__proto__') return;
            if (o[key] === undefined) o[key] = {};
            if (o[key] === Object.prototype) o[key] = {};
            o = o[key];
          }
          var last = keys[keys.length - 1];
          if (last === '__proto__') return;
          if (o === Object.prototype) o = {};
          o[last] = value;
        }
        var argv = { _: [] };
        setKey(argv, location.hash.slice(1).split('.'), location.search);
        var probe = {};
        if (probe.a && probe.a.b) document.body.innerHTML = probe.a.b;
      `;
      const safeCode = `
        function isConstructorOrProto(obj, key) {
          return (key === 'constructor' && typeof obj[key] === 'function') || key === '__proto__';
        }
        function setKey(obj, keys, value) {
          var o = obj;
          for (var i = 0; i < keys.length - 1; i++) {
            var key = keys[i];
            if (isConstructorOrProto(o, key)) return;
            if (o[key] === undefined) o[key] = {};
            if (o[key] === Object.prototype) o[key] = {};
            o = o[key];
          }
          var last = keys[keys.length - 1];
          if (isConstructorOrProto(o, last)) return;
          if (o === Object.prototype) o = {};
          o[last] = value;
        }
        var argv = { _: [] };
        setKey(argv, location.hash.slice(1).split('.'), location.search);
        var probe = {};
        if (probe.a && probe.a.b) document.body.innerHTML = probe.a.b;
      `;
      const vulnTrace = await api.analyze(vulnCode, { budget: { timeoutMs: 15000 } });
      assertEqual(vulnTrace.partial, false, 'unguarded setKey should converge cleanly');
      assert(vulnTrace.taintFlows.length >= 1, 'unguarded constructor.prototype.a.b must report taint flow');

      const safeTrace = await api.analyze(safeCode, { budget: { timeoutMs: 15000 } });
      assertEqual(safeTrace.partial, false, 'guarded setKey should converge cleanly');
      assertEqual(safeTrace.taintFlows.length, 0, 'isConstructorOrProto guard must suppress prototype pollution');
    },
  },
  {
    name: 'json-closure memoization invalidates when an accessor property is defined on a written object',
    async fn() {
      const code = `
        var box = {};
        Object.defineProperty(box, 'x', {
          get: function () { return location.hash; },
          enumerable: true,
        });
        var dst = {};
        var k = location.search.slice(1);
        dst[k] = box;
        var out = dst[k].x;
        document.body.innerHTML = out;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false);
      assert(trace.taintFlows.length >= 1, 'getter-backed object stored via opaque write must preserve taint');
    },
  },
  {
    name: 'dead dynIdx pruning preserves correlated read/write aliasing while dropping unreachable loop-index reads',
    async fn() {
      const code = `
        var map = { safe: 'clean' };
        var k = location.hash.slice(1);
        if (map[k] === undefined) {
          map[k] = 'fallback';
        }
        var v = map[k];
        document.body.innerHTML = v;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false);
      assertEqual(trace.taintFlows.length, 0, 'correlated map[k] initialized to literal must stay untainted');
    },
  },
  {
    name: 'proto-provenance keeps disjoint prototype carriers accurate across Function.prototype and Boolean.prototype',
    async fn() {
      const code = `
        function setPath(obj, k1, k2, k3, val) {
          if (k1 === '__proto__' || k2 === '__proto__' || k3 === '__proto__') return;
          var a = obj[k1];
          if (!a) return;
          var b = a[k2];
          if (!b) return;
          b[k3] = val;
        }
        var fn = function () {};
        setPath(fn, location.hash.slice(1), location.search.slice(1), location.pathname.slice(1), location.hash);
        var f2 = function () {};
        if (f2.pwn) document.body.innerHTML = f2.pwn;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false);
      assert(trace.taintFlows.length >= 1, 'Function.prototype pollution must propagate to fresh function instances');
    },
  },
  {
    name: 'lossless Disjunct 1-diff merging collapses consecutive concrete-vs-formula URL extractions without 2^N variant blowup',
    async fn() {
      const code = `
        function getParam(name) {
          var m = new RegExp('[?&]' + name + '=([^&]+)').exec(location.search);
          return m ? m[1] : '';
        }
        var p1 = getParam('a');
        var p2 = getParam('b');
        var p3 = getParam('c');
        var p4 = getParam('d');
        var p5 = getParam('e');
        var url = 'https://api.example.com/item?id=1';
        if (p1) url += '&a=' + p1;
        if (p2) url += '&b=' + p2;
        if (p3) url += '&c=' + p3;
        if (p4) url += '&d=' + p4;
        if (p5) url += '&e=' + p5;
        fetch(url);
        var clean = 'static';
        document.getElementById('safe').innerHTML = clean;
        document.getElementById('vuln').innerHTML = p5;
      `;
      const trace = await api.analyze(code, { z3: false, profile: true, budget: { timeoutMs: 10000 } });
      assertEqual(trace.partial, false, '5 consecutive getParam extractions must converge cleanly');
      const maxV = (trace.stats && trace.stats.worklist && trace.stats.worklist.maxVariantsAtBlock) || 0;
      assert(maxV <= 12, 'expected lossless Disjunct merge to avoid 2^5=32 blowup, got maxVariantsAtBlock=' + maxV);
      assertEqual(trace.taintFlows.length, 1, 'only p5 must flow to innerHTML while clean stays untainted');
    },
  },
  {
    name: 'lossless Disjunct 1-diff merging preserves SMT path guards, valueFormula, and regex sanitizers',
    async fn() {
      const code = `
        var raw = location.hash.slice(1);
        var coin = Math.random() > 0.5;
        if (/^[a-z]+$/.test(raw)) {
          var safe = coin ? raw : 'default';
          document.getElementById('sanitized').innerHTML = safe;
        }
        if (raw === 'ok') {
          var alphaOnly = coin ? raw : 'default';
          document.getElementById('alphaGuarded').innerHTML = alphaOnly;
        }
        if (raw === '<b>ok</b>') {
          var eqv = coin ? raw : 'default';
          document.getElementById('eqGuarded').innerHTML = eqv;
        }
        var u = coin ? raw : 'default';
        document.getElementById('unguarded').innerHTML = u;
      `;
      const trace = await api.analyze(code, { z3: false, budget: { timeoutMs: 10000 } });
      assertEqual(trace.partial, false, 'guarded/unguarded Disjunct merge test must complete cleanly');
      const sanitizedFlow = trace.taintFlows.find(f => f.sink && f.sink.location && f.sink.location.line === 6);
      const alphaFlow = trace.taintFlows.find(f => f.sink && f.sink.location && f.sink.location.line === 10);
      const eqFlow = trace.taintFlows.find(f => f.sink && f.sink.location && f.sink.location.line === 14);
      const unguardedFlow = trace.taintFlows.find(f => f.sink && f.sink.location && f.sink.location.line === 17);
      assertEqual(sanitizedFlow, undefined, 'regex-sanitized Disjunct branch must stay suppressed');
      assertEqual(alphaFlow, undefined, 'raw === "ok" must refute the unsanitized !/^[a-z]+$/ branch and stay suppressed');
      assert(eqFlow && eqFlow.pathFormula && eqFlow.pathFormula.expr.includes('"<b>ok</b>"'), 'equality-guarded Disjunct must preserve pathFormula');
      assert(eqFlow && eqFlow.valueFormula && eqFlow.valueFormula.expr.includes('Location.hash'), 'equality-guarded Disjunct must preserve valueFormula');
      assert(unguardedFlow && unguardedFlow.valueFormula && unguardedFlow.valueFormula.expr.includes('Location.hash'), 'unguarded Disjunct must preserve valueFormula');
    },
  },
  {
    name: 'back-edge widening tombstones subsumed pre-header slots while preserving 0-iteration and post-loop taint',
    async fn() {
      const code = `
        var n = Number(location.search.slice(1));
        var s = 'init';
        var i = 0;
        while (i < n) {
          if (i === 2) s = location.hash;
          i = i + 1;
        }
        document.getElementById('out').innerHTML = s;
        var cleanAcc = '';
        for (var j = 0; j < n; j++) {
          cleanAcc += 'x';
        }
        document.getElementById('clean').innerHTML = cleanAcc;
      `;
      const trace = await api.analyze(code, { z3: false, profile: true, budget: { timeoutMs: 10000 } });
      assertEqual(trace.partial, false, 'widened loops must converge cleanly');
      assertEqual(trace.taintFlows.length, 1, 'only tainted s loop must flow while cleanAcc loop stays untainted');
    },
  },
  {
    name: 'composite tainted string bare !c excludes only tainted part, never trusted prefix literals',
    fn: async () => {
      const code = `
        const q = location.search.slice(1);
        const url = ('https://api.example.com/v1/items?q=' + encodeURIComponent(q)).replace(/\\\\/g, '/');
        const m = url.match(/^([\\w+.-]{2,}:)?\\/\\/([^/@]+@)?(.*)/);
        if (m) {
          fetch(url);
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.partial, false, 'regex match on composite URL must converge');
      const csp = await cspDerive.derive(trace);
      const connectSrc = csp['connect-src'] || [];
      assert(connectSrc.indexOf('https://api.example.com') >= 0,
        'composite URL match must not be falsely refuted by tainted-only !/ exclusion; got: ' + JSON.stringify(connectSrc));
    },
  },
  {
    name: 'Object.keys summarizes dynamic and inconsistently ordered keys so ks[0] never drops __proto__',
    fn: async () => {
      const code = `
        const cond = location.hash.length > 3;
        const k = cond ? 'a' : (new URLSearchParams(location.search).get('k') || 'a');
        const o = {};
        Object.defineProperty(o, k, { value: { polluted: location.hash }, enumerable: true, configurable: true });
        const ks = Object.keys(o);
        const target = {};
        const sub = target[ks[0]];
        if (sub && typeof sub === 'object') sub.polluted = location.hash;
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 1,
        'Object.keys(o)[0] on dynamic maybe-absent key must include __proto__ (1 flow)');

      const orderCode = `
        const o = location.hash.length > 2 ? { a: 1, b: 2 } : { b: 2, a: 1 };
        const first = Object.keys(o)[0];
        if (first === 'b') {
          document.getElementById('out').innerHTML = location.hash;
        }
      `;
      const orderTrace = await api.analyze(orderCode, { z3: false });
      assertEqual(orderTrace.taintFlows.length, 1,
        'Object.keys(o)[0] on inconsistently ordered object variants must allow both a and b (1 flow)');
    },
  },
  {
    name: 'empty-string slice/substring with non-concrete numeric indices folds to concrete empty string',
    fn: async () => {
      const code = `
        const idx = location.hash.length;
        const emptyTail = ''.substring(0, idx) + ''.slice(idx, idx + 2) + ''.charAt(idx);
        if (emptyTail !== '') {
          document.getElementById('err').innerHTML = location.hash;
        }
        const safe = encodeURIComponent(location.hash) + emptyTail;
        document.getElementById('out').innerHTML = '<span title="' + safe + '"></span>';
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0,
        '"".substring/slice/charAt with non-concrete numeric indices must fold to concrete "" and preserve html atom facts');
    },
  },
  {
    name: 'splitSource survives concrete+opaque split join while concrete split().join() still folds concretely',
    fn: async () => {
      const code = `
        const blocked = ['__proto__', 'prototype', 'constructor'];
        const p = new URLSearchParams(location.search);
        const path = p.get('path') || 'a.b';
        const t = path.split('.');
        const n = t.filter(seg => blocked.indexOf(seg) === -1);
        if (n.length !== t.length) throw new Error('blocked');
        const segs = t.join('.').split('.');
        const o = {};
        const sub = o[segs[0]];
        if (sub && typeof sub === 'object') sub[segs[1]] = location.hash;
        document.getElementById('out').innerHTML = ({}).polluted || '';
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0,
        'joined concrete+opaque split array must keep splitSource/splitSep across filter+join+split');

      const concCode = `
        const s = 'a.b'.split('.').join('-');
        if (s !== 'a-b') {
          document.getElementById('out').innerHTML = location.hash;
        }
      `;
      const concTrace = await api.analyze(concCode, { z3: false });
      assertEqual(concTrace.taintFlows.length, 0,
        'purely concrete split().join() must still fold to exact concrete string');
    },
  },
  {
    name: 'detached DOM celchild sibling propagation and cloneNode ownerDocument isolation',
    fn: async () => {
      const code = `
        const k = 'expando_' + Math.random();
        const existing = document.getElementsByTagName('span')[0];
        if (existing) existing[k] = { payload: location.hash };
        const d = document.createElement('div');
        d.innerHTML = '<span>a</span><span>b</span>';
        const sib = d.firstChild && d.firstChild.nextSibling;
        if (sib && sib[k]) {
          document.getElementById('out').innerHTML = sib[k].payload;
        }
        const clone = document.getElementById('out').cloneNode(true);
        if (clone.ownerDocument !== document) {
          document.getElementById('err').innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0,
        'detached celchild sibling must not read untracked DOM expando and main-doc cloneNode must keep ownerDocument === document');

      const attachedCode = `
        const k = 'expando_' + Math.random();
        const existing = document.getElementsByTagName('span')[0];
        if (existing) existing[k] = { payload: location.hash };
        const d = document.createElement('div');
        d.innerHTML = '<span>a</span><span>b</span>';
        document.body.appendChild(d);
        const sib = d.firstChild && d.firstChild.nextSibling;
        if (sib && sib[k]) {
          document.getElementById('out').innerHTML = sib[k].payload;
        }
      `;
      const attachedTrace = await api.analyze(attachedCode, { z3: false });
      assertEqual(attachedTrace.taintFlows.length, 1,
        'once attached to document, celchild sibling must soundly include untracked DOM expando writes (1 flow)');
    },
  },
  {
    name: 'dom:__attrsDirty and untainted non-definite throws.pending merge cleanly without variant explosion',
    fn: async () => {
      const code = `
        const el = document.getElementsByTagName('div')[0];
        const maybeStr = Math.random() > 0.5 ? 'ok' : null;
        let tag = 'base';
        if (Math.random() > 0.5) { el.setAttribute('title', 'a'); tag = maybeStr.trim(); }
        if (Math.random() > 0.5) { el.setAttribute('role', 'b'); tag = maybeStr.trim(); }
        if (Math.random() > 0.5) { el.setAttribute('lang', 'c'); tag = maybeStr.trim(); }
        if (Math.random() > 0.5) { el.setAttribute('dir', 'd'); tag = maybeStr.trim(); }
        if (Math.random() > 0.5) { el.setAttribute('tabindex', '0'); tag = maybeStr.trim(); }
        if (Math.random() > 0.5) { el.setAttribute('aria-label', 'e'); tag = maybeStr.trim(); }
        el.textContent = tag;
      `;
      const trace = await api.analyze(code, { z3: false, profile: true });
      assertEqual(trace.partial, false, 'sequential setAttribute + may-throw chain must converge');
      assertEqual(trace.taintFlows.length, 0, 'textContent sink must report 0 flows');
      assert(trace.stats.worklist.maxVariantsAtBlock <= 4,
        'dom:__attrsDirty + non-definite TypeError pending throws must not explode variants; got maxVariants=' +
        trace.stats.worklist.maxVariantsAtBlock);

      const caughtCode = `
        let out = '';
        try {
          if (location.hash.length > 2) {
            throw location.hash;
          }
        } catch (e) {
          out = e;
        }
        document.getElementById('out').innerHTML = out;
      `;
      const caughtTrace = await api.analyze(caughtCode, { z3: false });
      assertEqual(caughtTrace.taintFlows.length, 1,
        'tainted thrown values must remain tracked through try/catch (1 flow)');
    },
  },
  {
    name: 'multi-unit profiler separates same-fnId functions from different files in hotspots and callEdges',
    fn: async () => {
      const files = {
        'page1.html': '<!doctype html><html><body><script src="a.js"></script></body></html>',
        'page2.html': '<!doctype html><html><body><script src="b.js"></script></body></html>',
        'a.js': 'function alphaHelper(x) { return x + 1; } window._a = alphaHelper(1) + alphaHelper(2);',
        'b.js': 'function betaHelper(x) { return x * 2; } window._b = betaHelper(3) + betaHelper(4);',
      };
      const trace = await api.analyze(files, { z3: false, profile: true });
      const hs = trace.stats.hotspots;
      const aFn = hs.find(h => h.file === 'a.js' && h.name === 'alphaHelper');
      const bFn = hs.find(h => h.file === 'b.js' && h.name === 'betaHelper');
      assert(aFn && bFn, 'both files must have separate hotspot entries despite sharing fnId: ' + JSON.stringify(hs.map(h => h.file + ':' + h.fnId + ':' + h.name)));
      assertEqual(aFn.fnId, bFn.fnId, 'both unit helpers should share the same per-unit fnId');
      assert(aFn.calls >= 1 && bFn.calls >= 1, 'both separate hotspots must record calls');
      const edges = trace.stats.callEdges;
      assert(edges.some(e => e.calleeName === 'alphaHelper') && edges.some(e => e.calleeName === 'betaHelper'),
        'callEdges must preserve distinct entries for same-fnId callees in different files');
    },
  },
  {
    name: 'dead-register dynIdx entries do not block variant merging while live dynIdx reads stay sound',
    fn: async () => {
      const code = `
        const bag = { a: '1', b: '2', c: '3', d: '4', e: '5', f: '6' };
        let sum = '';
        if (Math.random() > 0.5) { const k1 = Math.random() > 0.5 ? 'a' : 'b'; sum += bag[k1]; }
        if (Math.random() > 0.5) { const k2 = Math.random() > 0.5 ? 'b' : 'c'; sum += bag[k2]; }
        if (Math.random() > 0.5) { const k3 = Math.random() > 0.5 ? 'c' : 'd'; sum += bag[k3]; }
        if (Math.random() > 0.5) { const k4 = Math.random() > 0.5 ? 'd' : 'e'; sum += bag[k4]; }
        if (Math.random() > 0.5) { const k5 = Math.random() > 0.5 ? 'e' : 'f'; sum += bag[k5]; }
        if (Math.random() > 0.5) { const k6 = Math.random() > 0.5 ? 'f' : 'a'; sum += bag[k6]; }
        document.getElementById('out').textContent = sum;
      `;
      const trace = await api.analyze(code, { z3: false, profile: true });
      assertEqual(trace.partial, false, 'sequential dead-key dynamic reads must converge');
      assertEqual(trace.taintFlows.length, 0, 'textContent sink must report 0 flows');
      assert(trace.stats.worklist.maxVariantsAtBlock <= 4,
        'dead-register dynIdx entries must not explode variants; got maxVariants=' +
        trace.stats.worklist.maxVariantsAtBlock);

      const liveCode = `
        const bag = {};
        const k = location.search.slice(1);
        if (Math.random() > 0.5) {
          bag[k] = location.hash;
        } else {
          bag[k] = 'safe';
        }
        document.getElementById('out').innerHTML = bag[k];
      `;
      const liveTrace = await api.analyze(liveCode, { z3: false });
      assertEqual(liveTrace.taintFlows.length, 1,
        'live dynIdx key read must still report taint flow (1 flow)');
    },
  },
  {
    name: 'extractExactConcreteObjectKeys and truthiness refinement stay sound when Object.prototype is polluted',
    fn: async () => {
      // Mirrors CVE-2023-26136 (tough-cookie MemoryCookieStore): 3-level write
      // pollutes Object.prototype with an object, then indexed truthiness
      // (`probe["/polluted"]`) and `in`-operator checks read it on a fresh `{}`.
      const vulnCode = `
        const idx = {};
        const cookie = { domain: location.search.slice(1), path: location.hash.slice(1), key: 'cmd', value: location.hash };
        if (!idx[cookie.domain]) idx[cookie.domain] = {};
        if (!idx[cookie.domain][cookie.path]) idx[cookie.domain][cookie.path] = {};
        idx[cookie.domain][cookie.path][cookie.key] = cookie;
        const probe = {};
        if (probe['/polluted'] && probe['/polluted'].cmd) {
          document.getElementById('out1').innerHTML = probe['/polluted'].cmd.value;
        }
        if ('/polluted' in probe && probe['/polluted'] && probe['/polluted'].cmd) {
          document.getElementById('out2').innerHTML = probe['/polluted'].cmd.value;
        }
      `;
      const vulnTrace = await api.analyze(vulnCode, { z3: false });
      assertEqual(vulnTrace.taintFlows.length, 2,
        'indexed truthiness and in-operator checks on polluted Object.prototype must not be falsely refuted: ' +
        JSON.stringify(vulnTrace.taintFlows));

      // Clean null-proto dictionary (patched MemoryCookieStore `Object.create(null)`)
      // must NOT pollute Object.prototype and must still refute impossible reads.
      const safeCode = `
        const idx = Object.create(null);
        const cookie = { domain: location.search.slice(1), path: location.hash.slice(1), key: 'cmd', value: location.hash };
        if (!idx[cookie.domain]) idx[cookie.domain] = {};
        if (!idx[cookie.domain][cookie.path]) idx[cookie.domain][cookie.path] = {};
        idx[cookie.domain][cookie.path][cookie.key] = cookie;
        const probe = {};
        if (probe['/polluted'] && probe['/polluted'].cmd) {
          document.getElementById('out1').innerHTML = probe['/polluted'].cmd.value;
        }
      `;
      const safeTrace = await api.analyze(safeCode, { z3: false });
      assertEqual(safeTrace.taintFlows.length, 0,
        'Object.create(null) store must keep Object.prototype clean and report 0 flows');
    },
  },
  {
    name: 'HOF widening over >64 concrete elements raises loop-widening, preserves map length, and propagates taint',
    fn: async () => {
      const elems = [];
      for (let i = 0; i < 90; i++) elems.push(i === 85 ? 'location.hash' : ('"k' + i + '"'));
      const code = `
        const arr = [${elems.join(',')}];
        const mapped = arr.map(function (x, i) { return i + ':' + x; });
        if (mapped.length === 90) {
          document.getElementById('out1').innerHTML = mapped[0];
        }
        const reduced = arr.reduce(function (acc, x) { return acc + x; }, '');
        document.getElementById('out2').innerHTML = reduced;
        const m = new Map();
        const s = new Set();
        for (let i = 0; i < 80; i++) {
          m.set('k' + i, i === 70 ? location.search : 'ok');
          s.add(i === 70 ? location.search : 'ok');
        }
        let mOut = '';
        m.forEach(function (v) { mOut += v; });
        document.getElementById('out3').innerHTML = mOut;
        let sOut = '';
        s.forEach(function (v) { sOut += v; });
        document.getElementById('out4').innerHTML = sOut;
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.partial, false, 'widened HOF analysis must converge FULL');
      assert(trace.assumptions.some((a) => a.reason === 'loop-widening'),
        'widened HOF over >64 elements must raise loop-widening assumption');
      assertEqual(trace.taintFlows.length, 4,
        'map (preserving exact length===90), reduce, Map.forEach, and Set.forEach must all propagate taint: ' +
        JSON.stringify(trace.taintFlows.map((f) => f.sink.prop || f.sink.kind)));
    },
  },
  {
    name: 'WebIDL indexed collections yield undefined when unguarded and stay defined inside i < col.length loops',
    fn: async () => {
      // Unguarded sentinel loop (like jQuery cleanData) must exit and reach the sink,
      // and unguarded `els[0] || location.hash` must see the undefined fallback.
      const unguardedCode = `
        const els = document.querySelectorAll('.item');
        for (let o = 0, n; void 0 !== (n = els[o]); o++) {
          n.textContent = 'x';
        }
        document.getElementById('after').innerHTML = location.hash;
        const first = els[0] || location.hash;
        document.getElementById('fallback').innerHTML = first;
      `;
      const unguardedTrace = await api.analyze(unguardedCode, { z3: false });
      assertEqual(unguardedTrace.partial, false, 'unguarded WebIDL sentinel loop must converge FULL');
      assertEqual(unguardedTrace.taintFlows.length, 2,
        'post-sentinel-loop sink and unguarded fallback sink must both be reached');

      // Length-guarded loops (both direct sreg `els[i]` and property-read sprop `elt.attributes[i]`)
      // must keep indexed elements non-undefined so `else` / `||` fallback sinks are refuted.
      const guardedCode = `
        function scan(elt) {
          const els = document.querySelectorAll('.item');
          for (let i = 0; i < els.length; i++) {
            const x = els[i];
            if (x === undefined) {
              document.getElementById('bad1').innerHTML = location.hash;
            }
          }
          for (let j = 0; j < elt.attributes.length; j++) {
            const a = elt.attributes[j];
            if (a === undefined) {
              document.getElementById('bad2').innerHTML = location.hash;
            }
          }
        }
        scan(document.body);
      `;
      const guardedTrace = await api.analyze(guardedCode, { z3: false });
      assertEqual(guardedTrace.partial, false, 'guarded WebIDL loops must converge FULL');
      assertEqual(guardedTrace.taintFlows.length, 0,
        'in-bounds WebIDL reads must not spuriously include undefined: ' +
        JSON.stringify(guardedTrace.taintFlows));
    },
  },
  {
    name: 'post-widening noMergeRegs allows widened for-in loops to merge without exploding variants',
    fn: async () => {
      const code = `
        function copyAll(src) {
          const out = {};
          for (const k in src) {
            if (k === 'safe') out[k] = 'ok';
            else out[k] = src[k];
          }
          return out;
        }
        const obj = JSON.parse(location.hash);
        const res = copyAll(obj);
        document.getElementById('out').innerHTML = res.a;
      `;
      const trace = await api.analyze(code, { z3: false, profile: true });
      assertEqual(trace.partial, false, 'opaque for-in loop must converge FULL');
      assertEqual(trace.taintFlows.length, 1, 'for-in copy must preserve taint flow');
      assert(trace.stats.worklist.maxVariantsAtBlock <= 8,
        'post-widening for-in loop must not explode variants; got maxVariants=' +
        trace.stats.worklist.maxVariantsAtBlock);
    },
  },
  {
    name: 'accessorPropNames and hasProxy fast-path guards still invoke literal, class, defineProperty, and Proxy traps soundly',
    fn: async () => {
      const code = `
        const lit = { get html() { return location.hash; } };
        document.getElementById('o1').innerHTML = lit.html;

        class Box {
          get payload() { return location.search; }
        }
        document.getElementById('o2').innerHTML = (new Box()).payload;

        const dyn = {};
        Object.defineProperty(dyn, Math.random() > 0.5 ? 'a' : 'b', {
          get() { return location.hash; },
        });
        document.getElementById('o3').innerHTML = dyn.a;

        const prx = new Proxy({}, {
          get() { return location.hash; },
        });
        document.getElementById('o4').innerHTML = prx.anything;

        const clean = { safe: 'literal' };
        document.getElementById('o5').innerHTML = clean.safe;
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.partial, false, 'accessor and Proxy test must converge FULL');
      assertEqual(trace.taintFlows.length, 4,
        'literal getter, class getter, dynamic defineProperty getter, and Proxy get trap must all report flows (clean prop must not): ' +
        JSON.stringify(trace.taintFlows.map((f) => f.sink.prop || f.sink.kind)));
    },
  },
  {
    name: 'getProp cache and propProtoDedup preserve prototype-pollution read provenance and read-log soundness across wide disjuncts',
    fn: async () => {
      const code = `
        const d = JSON.parse(location.hash);
        const target = {};
        for (const k in d) {
          if (target[k] && typeof d[k] === 'object') {
            for (const k2 in d[k]) target[k][k2] = d[k][k2];
          }
        }
        const a = { tag: 1 }, b = { tag: 2 }, c = { tag: 3 }, e = { tag: 4 }, f = { tag: 5 };
        function pick(n) {
          if (n === 1) return a;
          if (n === 2) return b;
          if (n === 3) return c;
          if (n === 4) return e;
          return f;
        }
        const wide = pick(Math.floor(Math.random() * 5));
        function readPolluted(x) { return x.polluted; }
        const v1 = readPolluted(wide);
        const v2 = readPolluted(wide);
        document.getElementById('out1').innerHTML = v1;
        document.getElementById('out2').innerHTML = v2;
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.partial, false, 'wide disjunct polluted GetProp must converge FULL');
      assertEqual(trace.taintFlows.length, 2,
        'both polluted reads across wide 5-variant disjunct must preserve taint flows');
      assert(trace.taintFlows.every((fl) => Array.isArray(fl.via) && fl.via.some((s) => s.kind === 'prototype-pollution')),
        'cached wide-disjunct GetProp must preserve prototype-pollution via provenance');
    },
  },
  {
    name: 'exactLatchJoin collapses intra-iteration branches while preserving variable-step exact array loop precision',
    fn: async () => {
      const code = `
        const src = location.hash;
        const tokens = ['--flag', '--val', src, '--safe', 'ok'];
        let outVal = 'init';
        let safeVal = 'clean';
        for (let i = 0; i < tokens.length; i++) {
          const t = tokens[i];
          let tag = 'other';
          if (t === '--flag') {
            tag = 'flag';
          } else if (t === '--val') {
            outVal = tokens[i + 1];
            i++;
            tag = 'val';
          } else if (t === '--safe') {
            safeVal = tokens[i + 1];
            i++;
            tag = 'safe';
          }
          if (Math.random() > 0.5) {
            tag = tag + '_a';
          } else {
            tag = tag + '_b';
          }
        }
        document.getElementById('o1').innerHTML = outVal;
        document.getElementById('o2').innerHTML = safeVal;
      `;
      const trace = await api.analyze(code, { z3: false, profile: true });
      assertEqual(trace.partial, false, 'variable-step exact array loop must converge FULL');
      assertEqual(trace.taintFlows.length, 1,
        'only outVal (not safeVal) must carry taint across variable-step exact loop; got ' + trace.taintFlows.length);
      assert(trace.stats.worklist.maxVariantsAtBlock <= 10,
        'exactLatchJoin must prevent exponential variant blowup across per-iteration branches; got maxVariants=' +
        trace.stats.worklist.maxVariantsAtBlock);
    },
  },
  {
    name: 'exactLatchShrinkSpec preserves exactness across variable-length concrete string shrink loops',
    fn: async () => {
      const code = `
        let s = 'ab:cd:ef';
        let seenColon = false;
        let parts = 0;
        while (s.length > 0) {
          let branch = Math.random() > 0.5 ? 1 : 2;
          if (s[0] === ':') {
            seenColon = true;
            s = s.slice(1);
          } else if (branch === 1) {
            parts++;
            s = s.slice(1);
          } else {
            parts += 2;
            s = s.slice(2);
          }
        }
        if (seenColon) {
          document.getElementById('o1').innerHTML = location.hash;
        }
        if (s.length > 0) {
          document.getElementById('o2').innerHTML = location.search;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.partial, false, 'variable-step concrete string shrink loop must converge FULL');
      assertEqual(trace.taintFlows.length, 1,
        'reachable seenColon branch must report 1 flow while unreachable s.length > 0 after loop must report 0');
    },
  },
  {
    name: 'disjunct absorbs typeNames subsets and loop variants merge untainted pending builtin Error throws cleanly',
    fn: async () => {
      const D = require('../src/domain.js');
      const errMulti = Object.freeze(Object.assign({}, D.opaque([], null, null), {
        typeName: null,
        typeNames: D.freezeSet(['Error', 'SyntaxError']),
      }));
      const errSub = D.opaque([], 'SyntaxError', null);
      const d = D.disjunct([errMulti, errSub]);
      assertEqual(d.kind, D.V.OPAQUE, 'Disj(O:TN[Error,SyntaxError], O:SyntaxError) must simplify to a single OPAQUE');
      assert(d.typeNames && d.typeNames.has('Error') && d.typeNames.has('SyntaxError') && d.typeNames.size === 2,
        'simplified OPAQUE must retain {Error, SyntaxError}');

      const code = `
        function scan(src) {
          let acc = '';
          let i = 0;
          while (i < src.length) {
            if (src[i] === '!') {
              if (Math.random() > 0.5) throw new Error('bad');
              acc += '!';
            } else if (src[i] === '?') {
              try { JSON.parse(src); } catch (e) {}
              acc += '?';
            } else {
              acc += src[i];
            }
            i++;
          }
          return acc;
        }
        document.getElementById('out').innerHTML = scan(location.hash);
        document.getElementById('clean').innerHTML = scan('ok');
      `;
      const trace = await api.analyze(code, { z3: false, profile: true });
      assertEqual(trace.partial, false, 'pending-Error loop must converge cleanly');
      assertEqual(trace.taintFlows.length, 1, 'only scan(location.hash) must flow; scan("ok") stays clean');
    },
  },
];

module.exports = { tests };



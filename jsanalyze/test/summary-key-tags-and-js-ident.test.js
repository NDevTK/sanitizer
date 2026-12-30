// summary-key-tags-and-js-ident.test.js — focused unit tests for Wave 6Z:
//   * Caller-scoped key-owner tags (`forInOf`, `ownKeyOf`, `inBoundsOf`,
//     `keyFresh`, `_keySourceSym`) stripped on cached splitSummary store and
//     reattached cleanly on caller replay (fixing recursive predicate helpers
//     like `mixin-deep` 1.3.2 `isValidKey` and preventing cross-caller leaks)
//   * Strict ECMA-262 ASCII `T_JS_IDENT` + binding-declaration position
//     (`var`/`let`/`const <id> =|;|,|\n`) -> `C_CODE` soundness and precision

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'cached boolean predicate helper retains prototype-key exclusions across recursive for..in loops',
    async fn() {
      const code = `
        function isValidKey(key) {
          return key !== '__proto__' && key !== 'constructor' && key !== 'prototype';
        }
        function copy(val, key) {
          if (!isValidKey(key)) return;
          var obj = this[key];
          if (obj && typeof val === 'object') {
            for (var k in val) copy.call(obj, val[k], k);
          } else {
            this[key] = val;
          }
        }
        const payload = JSON.parse(process.argv[2]);
        const target = {};
        for (var k in payload) copy.call(target, payload[k], k);
        const cp = require('node:child_process');
        const probe = {};
        if (probe.cmd) cp.execSync(probe.cmd);
      `;
      const tr = await api.analyze(code, { platform: 'node', z3: false });
      assertEqual(tr.taintFlows.length, 0,
        'guarded recursive for..in copy must not report prototype pollution: ' + JSON.stringify(tr.taintFlows));

      // Removing the guard must still detect the prototype pollution flow.
      const unguarded = code.replace('if (!isValidKey(key)) return;', '');
      const trVuln = await api.analyze(unguarded, { platform: 'node', z3: false });
      assert(trVuln.taintFlows.length > 0, 'unguarded recursive for..in copy must report prototype pollution');
    },
  },
  {
    name: 'cached predicate replay does not leak caller 1 forInOf provenance onto caller 2 unrelated argument',
    async fn() {
      const code = `
        function isNotBad(k) {
          return k !== '__proto__' && k !== 'constructor' && k !== 'prototype';
        }
        const src = JSON.parse(process.argv[2]);
        const safeObj = { safeKey: 'ok' };
        for (const k in safeObj) {
          if (isNotBad(k)) console.log('first', k);
        }
        const rawKey = String(process.argv[3]);
        if (isNotBad(rawKey)) {
          console.log('second', rawKey);
          const out = safeObj[rawKey];
          if (out) require('node:child_process').execSync(out);
        }
      `;
      const tr = await api.analyze(code, { platform: 'node', z3: false });
      const secondLog = tr.calls.find(c =>
        c.callee && c.callee.methodName === 'log' &&
        c.args && c.args[0] && c.args[0].value === 'second'
      );
      assert(secondLog && secondLog.args[1], 'expected second console.log call');
      const v2 = secondLog.args[1];
      assert(!v2.forInOf || v2.forInOf.size === 0,
        'caller 2 rawKey must not inherit caller 1 forInOf tag: ' + JSON.stringify(v2));
      assert(v2.sanitizedFor && v2.sanitizedFor.has('!__proto__') &&
        v2.sanitizedFor.has('!constructor') && v2.sanitizedFor.has('!prototype'),
        'caller 2 rawKey must still receive predicate sanitizer facts');
    },
  },
  {
    name: 'strict JS BindingIdentifier regex clears var/let/const declaration-position code sinks',
    async fn() {
      const safe = `
        const name = process.argv[2];
        if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
        const body1 = '  var ' + name + ' = __append;\\n  return 1;';
        const body2 = 'let ' + name + ';\\n';
        const body3 = 'const ' + name + ' = 42;';
        new Function('__append', body1);
        new Function(body2);
        new Function(body3);
      `;
      const tr = await api.analyze(safe, { platform: 'node', z3: false });
      assertEqual(tr.taintFlows.length, 0,
        'strict identifier in var/let/const binding position must clear code sinks: ' + JSON.stringify(tr.taintFlows));
    },
  },
  {
    name: 'JS binding declaration check rejects whitespace, expression position, unclosed quotes/comments, and tainted RHS',
    async fn() {
      const unsafeCases = [
        ['whitespace allowed in regex', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$\\s]+$/.test(name)) throw new Error('bad');
          new Function('var ' + name + ' = 1;');
        `],
        ['Unicode line separator allowed in regex', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$\\u2028]+$/.test(name)) throw new Error('bad');
          new Function('var ' + name + ' = 1;');
        `],
        ['expression position (RHS of =)', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function('var x = ' + name + ';');
        `],
        ['return expression position', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function('return ' + name + ';');
        `],
        ['inside unclosed string literal', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function("'hello; var " + name + " = 1;");
        `],
        ['inside block comment', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function("/* var " + name + " = 1;");
        `],
        ['incomplete declaration without tail delimiter', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function('var ' + name);
        `],
        ['tainted RHS after safe binding identifier', `
          const name = process.argv[2];
          const rhs = process.argv[3];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function('var ' + name + ' = ' + rhs + ';');
        `],
      ];
      for (const [label, src] of unsafeCases) {
        const tr = await api.analyze(src, { platform: 'node', z3: false });
        assert(tr.taintFlows.length > 0, 'unsafe case MUST still report code flow: ' + label);
      }
    },
  },
  {
    name: 'nested higher-order calls with disjoint callbacks do not falsely widen scalar args while genuine callback recursion terminates soundly',
    async fn() {
      // Three nested `each(arr, cb, mode)` calls with strictly disjoint callback
      // functions (`outerCb`, `midCb`, `innerCb`): previously `midCb` was marked
      // `isRecursive` so `innerCb` falsely widened `mode` ('safe' vs 'unsafe')
      // against `midCb`. Genuine recursion (`recCb` calling `each(..., recCb)`)
      // must still hit recursive cutoff and preserve taint.
      const code = `
        function each(arr, cb, mode) {
          for (let i = 0; i < arr.length; i++) cb(arr[i], mode);
        }
        const safeOut = [];
        const vulnOut = [];
        each(['a'], function outerCb(x, m1) {
          each([x], function midCb(y, m2) {
            each([y], function innerCb(z, m3) {
              if (m3 === 'safe') safeOut.push(z);
              else vulnOut.push(location.hash);
            }, 'safe');
          }, 'mid');
        }, 'outer');
        document.getElementById('safe').innerHTML = safeOut.join('');

        function recTree(items) {
          each(items, function recCb(item) {
            if (item && item.children) recTree(item.children);
            else vulnOut.push(item.text);
          }, 'rec');
        }
        const root = { children: [{ text: location.search }] };
        recTree([root]);
        document.getElementById('vuln').innerHTML = vulnOut.join('');
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'higher-order nested + recursive analysis must complete without partial');
      assertEqual(tr.taintFlows.length, 1, 'only vulnOut must flow to innerHTML (no false scalar widening into safeOut)');
    },
  },
  {
    name: 'converged allocating recursive helper promotes site-guarded summary without cross-site aliasing or taint loss',
    async fn() {
      // Recursive helper allocating fresh wrapper objects on every call,
      // invoked from two distinct sites (one clean, one tainted) and repeatedly
      // from the same site to exercise promoted `requiredSiteCtx` hits.
      const code = `
        const registry = Object.create(null);
        function register(bucket, key, spec) {
          const entry = { key, payload: spec.payload, flag: !!spec.flag };
          if (!registry[bucket]) registry[bucket] = [];
          registry[bucket].push(entry);
          if (spec.nested) {
            register(bucket, key + ':sub', { payload: spec.payload, flag: false, nested: false });
          }
          return entry;
        }
        const cleanA = register('safe', 'k1', { payload: 'hello', nested: true });
        const cleanB = register('safe', 'k1', { payload: 'hello', nested: true });
        const tainted = register('user', 'k1', { payload: location.hash, nested: true });
        document.getElementById('s1').innerHTML = cleanA.payload;
        document.getElementById('s2').innerHTML = cleanB.payload;
        document.getElementById('s3').innerHTML = registry.safe[0].payload;
        document.getElementById('v1').innerHTML = tainted.payload;
        document.getElementById('v2').innerHTML = registry.user[1].payload;
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'allocating recursive helper must converge cleanly');
      assertEqual(tr.taintFlows.length, 2, 'only tainted/registry.user sinks must flow (clean sites stay isolated)');
    },
  },
  {
    name: 'recursive field-tag cutoff subsumes concrete booleans under ancestor widened Boolean without losing taint',
    async fn() {
      const code = `
        function walk(opts, depth) {
          if (opts.flag) {
            walk({ flag: false, data: opts.data }, depth + 1);
          } else if (depth < 1) {
            walk({ flag: true, data: opts.data }, depth + 1);
          } else {
            document.getElementById('out').innerHTML = opts.data;
          }
        }
        const coin = Math.random() > 0.5;
        walk({ flag: coin, data: location.hash }, 0);
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'widened Boolean field-tag recursion must converge without partial');
      assert(tr.taintFlows.length >= 1, 'tainted opts.data must reach innerHTML across recursive boolean transitions');
    },
  },
  {
    name: 'structural summary simultaneous N-object swap and multi-object mutation preserve exact per-site values and taint isolation',
    async fn() {
      const code = `
        function linkAndSwap(a, b) {
          const tmp = a.val;
          a.val = b.val;
          b.val = tmp;
          a.peer = b;
          b.peer = a;
          return b;
        }
        const a1 = { val: 'cleanA1' }, b1 = { val: 'cleanB1' };
        const r1 = linkAndSwap(a1, b1);
        const a2 = { val: 'cleanA1' }, b2 = { val: 'cleanB1' };
        const r2 = linkAndSwap(a2, b2);
        const a3 = { val: location.hash }, b3 = { val: 'safeB3' };
        const r3 = linkAndSwap(a3, b3);
        const a4 = { val: location.search }, b4 = { val: 'safeB3' };
        const r4 = linkAndSwap(a4, b4);

        // Must NOT leak taint into clean calls or wrong swapped slot:
        document.getElementById('c1').innerHTML = a1.val + '|' + b1.val + '|' + r1.peer.val;
        document.getElementById('c2').innerHTML = a2.val + '|' + b2.val + '|' + r2.peer.val;
        document.getElementById('c3').innerHTML = a3.val;
        document.getElementById('c4').innerHTML = a4.val;
        // Must preserve exact swapped taint on b3.val, b4.val, and via peer back-pointer:
        document.getElementById('v1').innerHTML = r3.val;
        document.getElementById('v2').innerHTML = a3.peer.val;
        document.getElementById('v3').innerHTML = r4.val;
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'simultaneous N-object swap must complete cleanly');
      const structHits = (tr.stats && tr.stats.worklist && tr.stats.worklist.summaryHitKinds && tr.stats.worklist.summaryHitKinds.struct) || 0;
      assert(structHits >= 1, 'expected at least 1 structural summary hit across distinct swap call sites, got ' + structHits);
      assertEqual(tr.taintFlows.length, 3, 'exactly v1/v2/v3 must flow (clean calls and unswapped a3/a4 must stay clean)');
    },
  },
  {
    name: 'structural summary reuses multi-instance V.CLOSURE capturing ClosureCell, CustomEvent, and long >96-char capture lists',
    async fn() {
      const code = `
        function applyAll(list, fn) {
          for (let i = 0; i < list.length; i++) fn(list[i]);
        }
        function makeHook(tag, payload) {
          let acc = '';
          const evt = new CustomEvent(tag, { detail: payload });
          const p1 = 'alpha_long_capture_prefix_01', p2 = 'beta_long_capture_prefix_02', p3 = 'gamma_long_capture_prefix_03';
          const cb = function(item) {
            acc = acc + item + ':' + evt.type + ':' + evt.detail + ':' + p1 + p2 + p3;
          };
          return { cb, read: function() { return acc; } };
        }
        const h1 = makeHook('evt', 'ok');
        const h2 = makeHook('evt', 'ok');
        const h3 = makeHook('evt', 'ok');
        const h4 = makeHook('evt', location.hash);
        applyAll(['x'], h1.cb);
        applyAll(['x'], h2.cb);
        applyAll(['x'], h3.cb);
        applyAll(['x'], h4.cb);
        document.getElementById('safe').innerHTML = h1.read() + h2.read() + h3.read();
        document.getElementById('vuln').innerHTML = h4.read();
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'multi-instance closure/ClosureCell/CustomEvent test must complete cleanly');
      const structHits = (tr.stats && tr.stats.worklist && tr.stats.worklist.summaryHitKinds && tr.stats.worklist.summaryHitKinds.struct) || 0;
      assert(structHits >= 1, 'expected structural reuse across multi-instance closures with >96-char captures, got ' + structHits);
      assertEqual(tr.taintFlows.length, 1, 'only tainted makeHook result must flow to innerHTML');
    },
  },
  {
    name: 'structural summary preserves internal-ref aliasing (a.ref === b vs a.ref !== b) and Map/WeakMap key identity',
    async fn() {
      const code = `
        function checkAlias(a, b) {
          return a.ref === b ? location.hash : 'clean';
        }
        const shared = { tag: 1 };
        const other = { tag: 1 };
        const resDiff = checkAlias({ ref: shared }, other);
        const resSame = checkAlias({ ref: shared }, shared);
        document.getElementById('s1').innerHTML = resDiff;
        document.getElementById('v1').innerHTML = resSame;

        const wm = new WeakMap();
        const kSafe = { id: 1 };
        const kVuln = { id: 1 };
        wm.set(kSafe, 'safeVal');
        wm.set(kVuln, location.search);
        function lookup(k) { return wm.get(k) || 'none'; }
        const w1 = lookup(kSafe);
        const w2 = lookup(kVuln);
        document.getElementById('s2').innerHTML = w1;
        document.getElementById('v2').innerHTML = w2;
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'aliasing and WeakMap soundness test must complete cleanly');
      assertEqual(tr.taintFlows.length, 2, 'exactly resSame (v1) and kVuln WeakMap lookup (v2) must flow; resDiff/kSafe must stay clean');
    },
  },
  {
    name: 'structural summary handles V.DISJUNCT object parameters and fnCell/envCellId-storing closures without dropping taint',
    async fn() {
      const code = `
        function readPair(x) {
          return x.text;
        }
        const coin = Math.random() > 0.5;
        const d1 = coin ? { text: 'a' } : { text: 'b' };
        const d2 = coin ? { text: 'a' } : { text: 'b' };
        const d3 = coin ? { text: location.hash } : { text: 'b' };
        document.getElementById('s1').innerHTML = readPair(d1) + readPair(d2);
        document.getElementById('v1').innerHTML = readPair(d3);

        function attachHandler(target, handler) {
          target.cb = handler;
          return target.cb();
        }
        function makeCb(v) { return function() { return v; }; }
        const h1 = makeCb('ok');
        const h2 = makeCb('ok');
        const h3 = makeCb(location.search);
        const o1 = {}, o2 = {}, o3 = {};
        document.getElementById('s2').innerHTML = attachHandler(o1, h1) + attachHandler(o2, h2);
        document.getElementById('v2').innerHTML = attachHandler(o3, h3);
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'V.DISJUNCT and fnCell-storing closure test must complete cleanly');
      const structHits = (tr.stats && tr.stats.worklist && tr.stats.worklist.summaryHitKinds && tr.stats.worklist.summaryHitKinds.struct) || 0;
      assert(structHits >= 2, 'expected structural summary hits on both V.DISJUNCT readPair and fnCell/envCellId-storing attachHandler, got ' + structHits);
      assertEqual(tr.taintFlows.length, 2, 'exactly v1 and v2 must flow while s1/s2 remain clean');
    },
  },
  {
    name: 'structural summary alpha-renames inter-canonical $A refs inside canonReadSpecs and slotReadSnap across callback mutations',
    async fn() {
      const code = `
        function each(arr, fn) {
          for (var i = 0; i < arr.length; i++) fn(i, arr[i]);
          return arr;
        }
        function run(seed, extra) {
          var acc = { total: seed };
          var hits = 0;
          each([1, 2], function(i, v) {
            hits = hits + v;
            acc.total = acc.total + v;
          });
          return acc.total + hits + extra;
        }
        var a = run(10, 1);
        var b = run(10, 2);
        var c = run(20, 3);
        var d = run(10, 4);
        if (a !== 17 || b !== 18 || c !== 29 || d !== 20) {
          document.getElementById('safe').innerHTML = location.hash;
        }
        // Soundness: tainted captured seed must NOT hit a clean structural entry.
        function runTainted(seed) {
          var box = { v: seed };
          each(['a'], function(i, x) { box.v = box.v + x; });
          return box.v;
        }
        var s1 = runTainted('ok');
        var s2 = runTainted('ok');
        var v1 = runTainted(location.hash);
        document.getElementById('clean').innerHTML = s1 + s2;
        document.getElementById('vuln').innerHTML = v1;
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'inter-canonical callback mutation test must complete cleanly');
      const eachHot = (tr.stats && tr.stats.hotspots || []).find(h => h.name === 'each');
      assert(eachHot && eachHot.hitKinds && eachHot.hitKinds.struct >= 1,
        'expected structural summary hit on `each` with captured ClosureCell/object slotReadSnap, got ' + JSON.stringify(eachHot && eachHot.hitKinds));
      assertEqual(tr.taintFlows.length, 1, 'only v1 (tainted seed) must flow; a/b/c/d/s1/s2 must stay exact and clean');
    },
  },
  {
    name: 'structural summary preserves aliasing soundness for read-only vs mutated Arguments and aliased captured slots',
    async fn() {
      const code = `
        function eachArgs(arr, fn) {
          for (var i = 0; i < arr.length; i++) fn(i, arr[i]);
          return arr;
        }
        function collectArgs() {
          var out = { s: '' };
          var ret = eachArgs(arguments, function(i, v) { out.s = out.s + v; });
          return out.s + ':' + ret.length;
        }
        var r1 = collectArgs('a', 'b');
        var r2 = collectArgs('a', 'b');
        var r3 = collectArgs('a', 'b');
        var r4 = collectArgs('a', location.hash);
        if (r1 !== 'ab:2' || r2 !== 'ab:2' || r3 !== 'ab:2') {
          document.getElementById('safe-args').innerHTML = location.hash;
        }
        document.getElementById('vuln-args').innerHTML = r4;

        // Soundness: sloppy-mode mutated arguments aliases parameter \`x\`.
        function mutFirst(a, v) { a[0] = v; return a; }
        function sloppyAlias(x) {
          mutFirst(arguments, location.search);
          return x;
        }
        document.getElementById('vuln-sloppy').innerHTML = sloppyAlias('safe');
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'Arguments structural summary test must complete cleanly');
      assertEqual(tr.taintFlows.length, 2, 'exactly r4 and sloppyAlias must flow; clean r1/r2/r3 must stay exact');
    },
  },
  {
    name: 'siteCtxFlags and canonical @e: closure-env naming reuse summaries across parents without aliasing distinct closure instances',
    async fn() {
      const code = `
        function makeQueue() {
          var q = [];
          var last = '';
          return {
            pushFluent: function(v) {
              var pair = [v, 'ok'];
              q.push(pair);
              last = pair[0];
              return this;
            },
            readLast: function() { return last; },
          };
        }
        function callFromA(obj, v) { return obj.pushFluent(v); }
        function callFromB(obj, v) { return obj.pushFluent(v); }
        var qClean = makeQueue();
        var qTainted = makeQueue();
        callFromA(qClean, 'safe');
        callFromB(qClean, 'safe');
        callFromA(qTainted, location.hash);
        document.getElementById('clean-q').innerHTML = qClean.readLast();
        document.getElementById('vuln-q').innerHTML = qTainted.readLast();

        // Dead local constructor with shape split (#s0/#s1) must not block site-free reuse.
        function Box(flag) {
          if (flag) { this.a = 1; } else { this.b = 2; }
        }
        function touchDeadBox(flag, el) {
          var b = new Box(flag);
          el.textContent = b.a ? 'yes' : 'no';
        }
        var outEl = document.getElementById('box-out');
        function wrap1(f) { touchDeadBox(f, outEl); }
        function wrap2(f) { touchDeadBox(f, outEl); }
        wrap1(Math.random() > 0.5);
        wrap2(Math.random() > 0.5);
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'siteCtxFlags and @e: test must complete cleanly');
      assertEqual(tr.taintFlows.length, 1, 'only qTainted must flow to innerHTML; qClean must remain distinct and clean');
      const pushHot = (tr.stats && tr.stats.hotspots || []).find(h => h.name === 'pushFluent');
      assert(!pushHot || !pushHot.missReasons || !pushHot.missReasons.siteCtxDiff,
        'canonical @e: fluent pushFluent should avoid spurious siteCtxDiff misses, got ' + JSON.stringify(pushHot && pushHot.missReasons));
      const boxHot = (tr.stats && tr.stats.hotspots || []).find(h => h.name === 'touchDeadBox');
      assert(!boxHot || !boxHot.missReasons || !boxHot.missReasons.siteCtxDiff,
        'dead #s-split touchDeadBox should avoid spurious siteCtxDiff misses, got ' + JSON.stringify(boxHot && boxHot.missReasons));
    },
  },
  {
    name: 'Field-granular in-operator and length-1 checks reuse summaries across unread field mutations while preserving prototype and Proxy semantics',
    async fn() {
      const code = `
        function renderTok(tok) {
          if ("escaped" in tok && tok.escaped) return tok.text;
          return "safe:" + tok.text;
        }
        var t = { text: "hello", raw: "v0" };
        var r1 = renderTok(t);
        t.raw = "v1-unrelated-mutation";
        var r2 = renderTok(t);
        var proto = { escaped: true };
        var tProto = Object.create(proto);
        tProto.text = location.hash;
        var r3 = renderTok(tProto);
        var tProxy = new Proxy({ text: location.search }, {
          has: function(target, k) { return k === "escaped" ? true : (k in target); },
          get: function(target, k) { return k === "escaped" ? true : target[k]; }
        });
        var r4 = renderTok(tProxy);
        document.getElementById('clean-in').innerHTML = r1 + r2;
        if (r3.indexOf('safe:') !== 0) document.getElementById('proto-in').innerHTML = r3;
        if (r4.indexOf('safe:') !== 0) document.getElementById('proxy-in').innerHTML = r4;
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'field-granular in-operator test must converge cleanly');
      assertEqual(tr.taintFlows.length, 2, 'prototype-inherited escaped and Proxy has-trap must both flow while clean token stays safe');
      const hot = (tr.stats && tr.stats.hotspots || []).find(h => h.name === 'renderTok');
      assert(hot && hot.summaryHits >= 1,
        'renderTok should reuse its summary after mutating unread sibling field tok.raw, got ' + JSON.stringify(hot && { hits: hot.summaryHits, missR: hot.missReasons }));
    },
  },
  {
    name: 'Unused outer closure envCellId does not pin structural summary reuse across factory instances while live nested closures stay distinct',
    async fn() {
      const code = `
        function makeBox(initial) {
          var v = initial;
          var box = {
            set: function(x) { v = x; },
            get: function() { return v; },
            tag: function() { return 'ok'; },
          };
          return box;
        }
        function inspectTag(fn) {
          return typeof fn === 'function' ? fn() : '';
        }
        var b1 = makeBox('safe');
        var b2 = makeBox(location.hash);
        var out1 = inspectTag(b1.tag);
        var out2 = inspectTag(b2.tag);
        document.getElementById('safe-tag').innerHTML = out1 + out2 + b1.get();
        document.getElementById('vuln-box').innerHTML = b2.get();
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'usedEnvCellFns test must converge cleanly');
      assertEqual(tr.taintFlows.length, 1, 'only b2.get() must flow to innerHTML; b1.get() and tags must stay clean');
      const hot = (tr.stats && tr.stats.hotspots || []).find(h => h.name === 'inspectTag');
      assert(!hot || !hot.missReasons || !hot.missReasons.structFixedOid,
        'inspectTag should not fail structural reuse on unused envCellId fixedOid, got ' + JSON.stringify(hot && hot.missReasons));
    },
  },
  {
    name: 'promiseEpoch decoupling reuses non-promise summaries across unrelated settlements while keeping promise-reading callees sound',
    async fn() {
      const code = `
        function formatLabel(prefix, name) {
          return prefix + ':' + name;
        }
        var a = formatLabel('id', 'alpha');
        var p = new Promise(function(resolve) {
          resolve(location.hash);
        });
        var b = formatLabel('id', 'alpha');
        if (a !== 'id:alpha' || b !== 'id:alpha') {
          document.getElementById('dead-prom').innerHTML = location.search;
        }
        function readProm(pr) {
          pr.then(function(v) {
            document.getElementById('prom-out').innerHTML = v;
          });
        }
        var pClean = Promise.resolve('ok');
        readProm(pClean);
        readProm(p);
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'promiseEpoch decoupling test must converge cleanly');
      assertEqual(tr.taintFlows.length, 1, 'only settled tainted promise p must flow; clean pClean and dead branch stay clean');
      const hot = (tr.stats && tr.stats.hotspots || []).find(h => h.name === 'formatLabel');
      assert(hot && hot.summaryHits >= 1,
        'formatLabel must hit summary cache across unrelated promise settlement, got ' + JSON.stringify(hot && { hits: hot.summaryHits, missR: hot.missReasons }));
    },
  },
  {
    name: 'Scoped obj-only summary hit replay preserves unrelated DOM/JSON refinements while invalidating mutated object refinements',
    async fn() {
      const code = `
        function bumpCounter(box) {
          box.n = box.n + 1;
          return box.n;
        }
        var c1 = { n: 0 };
        var c2 = { n: 0 };
        bumpCounter(c1);
        var el = document.getElementById('panel');
        if (el && el.tagName === 'DIV') {
          bumpCounter(c2);
          if (el.tagName !== 'DIV') {
            document.getElementById('dead-dom').innerHTML = location.hash;
          }
        }
        var box = { k: 'safe' };
        function mutateKey(o) { o.k = location.search; }
        mutateKey({ k: 'safe' });
        if (box.k === 'safe') {
          mutateKey(box);
          document.getElementById('mut-out').innerHTML = box.k;
        }
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'scoped objMutBumps test must converge cleanly');
      assertEqual(tr.taintFlows.length, 1, 'mutated box.k must flow while unrelated DOM refinement el.tagName === DIV stays live across obj-only hit');
      const hot = (tr.stats && tr.stats.hotspots || []).find(h => h.name === 'bumpCounter');
      assert(hot && hot.summaryHits >= 1,
        'bumpCounter should hit summary cache on c2, got ' + JSON.stringify(hot && { hits: hot.summaryHits, missR: hot.missReasons }));
    },
  },
  {
    name: 'Flow-emitting summary replay preserves distinct cross-file caller callSites and postMessage origin-check suppression',
    async fn() {
      const files = {
        'index.html': [
          '<div id="trusted-msg"></div>',
          '<script src="lib.js"></script>',
          '<script src="app.js"></script>',
        ].join('\n'),
        'lib.js': [
          'function writeHtml(el, val) {',
          '  el.innerHTML = val;',
          '}',
          'function nav(u) {',
          '  location.href = u;',
          '}',
        ].join('\n'),
        'app.js': [
          'function callerA(x) { nav(x); }',
          'function callerB(x) { nav(x); }',
          'function callerC(x) { nav(x); }',
          'var src = location.hash;',
          'callerA(src);',
          'callerB(src);',
          'callerC(src);',
          'window.addEventListener("message", function(e) {',
          '  if (e.origin === location.origin) {',
          '    writeHtml(document.getElementById("trusted-msg"), e.data);',
          '  }',
          '});',
        ].join('\n'),
      };
      const tr = await api.analyze(files, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'flow-emitting summary replay test must converge cleanly');
      const navFlows = tr.taintFlows.filter(f => f.sink && f.sink.prop === 'href');
      assert(navFlows.length >= 1, 'location.hash -> location.href flow must be reported');
      const allCallLines = new Set();
      for (const f of navFlows) {
        if (Array.isArray(f.callSites)) {
          for (const cs of f.callSites) {
            if (cs && cs.file === 'app.js' && cs.line != null) allCallLines.add(cs.line);
          }
        }
      }
      assert(allCallLines.has(1) && allCallLines.has(2) && allCallLines.has(3) && allCallLines.has(7),
        'replayed flows must preserve callerA/B/C immediate and outer callSites (lines 1, 2, 3, 7), got ' + JSON.stringify(Array.from(allCallLines)));
      const msgFlows = tr.taintFlows.filter(f => f.source && f.source.some(s => s && s.label === 'postMessage'));
      assertEqual(msgFlows.length, 0, 'origin-checked postMessage call must stay suppressed');
      const hot = (tr.stats && tr.stats.hotspots || []).find(h => h.name === 'nav');
      assert(hot && hot.summaryHits >= 1,
        'nav should hit flow-emitting summary on third caller, got ' + JSON.stringify(hot && { hits: hot.summaryHits, missR: hot.missReasons }));
    },
  },
  {
    name: 'observedSingletonId shares structural summaries across singleton and multi-allocated objects unless identity equality is observed',
    async fn() {
      const code = `
        function readTag(o) { return o.tag; }
        var single = { tag: 'ok' };
        var pool = [];
        for (var i = 0; i < Number(location.search); i++) pool.push({ tag: 'ok' });
        var r1 = readTag(single);
        var p0 = pool[0];
        var r2 = p0 ? readTag(p0) : 'ok';
        if (r1 !== 'ok' || r2 !== 'ok') {
          document.getElementById('dead-sing').innerHTML = location.hash;
        }

        function sameRef(a, b) { return a === b; }
        var s1 = { v: 1 };
        var s2 = { v: 1 };
        if (sameRef(s1, s2)) {
          document.getElementById('dead-eq').innerHTML = location.search;
        }
        var items = [];
        for (var j = 0; j < Number(location.search); j++) items.push({ v: 1 });
        // Multi-allocated cell aliases itself across opaque loop iterations; sameRef must NOT falsely prove false.
        if (sameRef(items[0], items[1])) {
          document.getElementById('may-eq').innerHTML = location.hash;
        }
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'observedSingletonId test must converge cleanly');
      assertEqual(tr.taintFlows.length, 1, 's1 === s2 stays pruned, readTag stays clean, and multi-allocated items[0] === items[1] remains sound');
      const hot = (tr.stats && tr.stats.hotspots || []).find(h => h.name === 'readTag');
      assert(hot && hot.summaryHits >= 1,
        'readTag should hit structural summary across singleton vs multi-allocated object, got ' + JSON.stringify(hot && { hits: hot.summaryHits, missR: hot.missReasons }));
    },
  },
  {
    name: 'Recursion fixpoint Pass 2 preserves callee #r recency hoisting while opaque loops fold cached non-loop factories',
    async fn() {
      const code = `
        function makeEntry(k, v) {
          var o = {};
          o[k] = v;
          return o;
        }
        function buildConfig(val) {
          var a = makeEntry('safe', 'ok');
          var b = makeEntry('user', val);
          return { a: a, b: b };
        }
        function stepRec(depth, val) {
          var cfg = buildConfig(val);
          if (depth <= 0) return cfg;
          var next = stepRec(depth - 1, 'clean');
          return { cur: cfg, next: next };
        }
        var res = stepRec(2, location.hash);
        document.getElementById('rec-safe').innerHTML = res.cur.a.safe;
        document.getElementById('rec-vuln').innerHTML = res.cur.b.user;

        // Pre-warm makeEntry outside loop (hoists #r), then call inside opaque loop: must not trigger hoistedRecencyDiff.
        var pre = makeEntry('k', 'init');
        function parseToks(s) {
          var cur = s;
          var acc = [];
          while (cur.length > 0) {
            acc.push(makeEntry('raw', cur));
            cur = cur.slice(1);
          }
          return acc;
        }
        var toks = parseToks(location.search);
        if (toks.length > 0) document.getElementById('loop-vuln').innerHTML = toks[0].raw;
      `;
      const tr = await api.analyze(code, { z3: false, profile: true });
      assertEqual(tr.partial, false, 'recursion Pass-2 recency hoisting test must converge cleanly');
      assertEqual(tr.taintFlows.length, 2, 'res.cur.b.user and toks[0].raw must flow while res.cur.a.safe stays unaliased and clean');
    },
  },
];

module.exports = { tests };


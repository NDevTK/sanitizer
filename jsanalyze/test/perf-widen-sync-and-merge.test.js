// perf-widen-sync-and-merge.test.js — Behavioral tests for Wave 8T:
// - Pre-widen liveStateSubsumes fast-path in latchJoin / wideningJoin
// - Plain Opaque widen identity fast-path
// - Dedicated leaveJob cleanLeave WeakSet tracking across generation symbols
// - Root-frame reachability memoization across multiple top-level helpers
// - Sync-first expandSpreadArgs for Function.prototype.apply & spread calls
//   (exact, maybeAbsent, widened tail, getter/Proxy async fallback)
// - Disjoint @t:/@e: closure-factory instance recency-join reuse vs true
//   same-instance re-entry isolation
// - Subsumed non-discriminating opaque disjunct merging

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'pre-widen subsumption preserves loop taint, assumptions, and clean separation',
    fn: async () => {
      const code = [
        'function runLoop(items, payload) {',
        '  let acc = "";',
        '  let safe = "ok";',
        '  for (let i = 0; i < items.length; i++) {',
        '    const ch = items[i];',
        '    if (ch === "a") { acc += payload; continue; }',
        '    if (ch === "b") { acc += "x"; continue; }',
        '    safe = "still-safe";',
        '  }',
        '  return { acc, safe };',
        '}',
        'const arr = window.unknownList || [];',
        'const r = runLoop(arr, location.hash);',
        'document.getElementById("a").innerHTML = r.acc;',
        'document.getElementById("b").innerHTML = r.safe;',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(trace.partial, false);
      assertEqual(trace.taintFlows.length, 1);
      assert(trace.taintFlows[0].sink.prop === 'innerHTML', 'expected innerHTML flow');
    },
  },
  {
    name: 'sync-first Function.prototype.apply and spread preserve exact, maybeAbsent, widened, and getter arrays',
    fn: async () => {
      // 1. Exact array & arguments via apply + spread (sync fast-path).
      const exactCode = [
        'function target(a, b, c) {',
        '  document.getElementById("a").innerHTML = a;',
        '  document.getElementById("b").innerHTML = b;',
        '  document.getElementById("c").innerHTML = c;',
        '}',
        'function fwd() { return target.apply(null, arguments); }',
        'fwd("safe1", location.hash, "safe3");',
        'const args = ["safeA", "safeB", location.search];',
        'target(...args);',
      ].join('\n');
      const r1 = await api.analyze(exactCode, { inputType: 'js', z3: false });
      assertEqual(r1.taintFlows.length, 2);

      // 2. Trailing spread with leading positional args and widened array tail.
      const widenedCode = [
        'function sinkAll(first, ...rest) {',
        '  document.getElementById("first").innerHTML = first;',
        '  document.getElementById("rest").innerHTML = rest[0];',
        '}',
        'const dyn = [];',
        'for (let i = 0; i < window.n; i++) dyn.push(location.hash);',
        'sinkAll("clean", ...dyn);',
      ].join('\n');
      const r2 = await api.analyze(widenedCode, { inputType: 'js', z3: false });
      assertEqual(r2.taintFlows.length, 1);

      // 3. Array with numeric getter must fall back to async getter invocation.
      const getterCode = [
        'function sink(x) { document.body.innerHTML = x; }',
        'const arr = ["safe"];',
        'Object.defineProperty(arr, "0", { get() { return location.hash; } });',
        'sink.apply(null, arr);',
      ].join('\n');
      const r3 = await api.analyze(getterCode, { inputType: 'js', z3: false });
      assertEqual(r3.taintFlows.length, 1);

      // 4. Sparse / conditionally populated array index preserves maybeAbsent undefined join.
      const maybeCode = [
        'function sink(a, b) {',
        '  if (b === undefined) document.getElementById("u").innerHTML = a;',
        '}',
        'const pair = [location.hash];',
        'if (window.cond) pair[1] = "present";',
        'sink.apply(null, pair);',
      ].join('\n');
      const r4 = await api.analyze(maybeCode, { inputType: 'js', z3: false });
      assertEqual(r4.taintFlows.length, 1);
    },
  },
  {
    name: 'disjoint closure-factory instances avoid false recencyJoin reentry misses while preserving isolation',
    fn: async () => {
      // Models jQuery.Callbacks nested invocation: one closure-factory instance
      // (`done`) fires a callback that pushes into a second disjoint instance
      // (`fail`), exercising `@e:` owner tags in `recencyJoinChecks` and `inRecReentry`.
      const code = [
        'function makeQueue() {',
        '  const list = [];',
        '  return {',
        '    add(fn) { const wrap = [fn]; list.push(wrap[0]); return this; },',
        '    fire(arg) {',
        '      for (let i = 0; i < list.length; i++) list[i](arg);',
        '    }',
        '  };',
        '}',
        'const doneQ = makeQueue();',
        'const failQ = makeQueue();',
        'const cleanQ = makeQueue();',
        'doneQ.add(function(v) {',
        '  failQ.add(function(x) { document.getElementById("dirty").innerHTML = x; });',
        '  failQ.fire(v);',
        '});',
        'cleanQ.add(function(x) { document.getElementById("clean").innerHTML = x; });',
        'doneQ.fire(location.hash);',
        'cleanQ.fire("static-safe");',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', z3: false, profile: true });
      assertEqual(trace.partial, false);
      assertEqual(trace.taintFlows.length, 1);
      const recMisses = (trace.stats && trace.stats.worklist &&
        trace.stats.worklist.summaryMissReasons &&
        trace.stats.worklist.summaryMissReasons.recencyJoinDiff) || 0;
      assertEqual(recMisses, 0);
    },
  },
  {
    name: 'true same-instance recursion still enforces inRecReentry isolation without corrupting outer locals',
    fn: async () => {
      const code = [
        'function walk(depth, payload) {',
        '  const box = { v: depth === 0 ? payload : "safe" };',
        '  if (depth > 0) {',
        '    const inner = walk(depth - 1, payload);',
        '    document.getElementById("inner").innerHTML = inner.v;',
        '  }',
        '  return box;',
        '}',
        'const top = walk(1, location.hash);',
        'document.getElementById("top").innerHTML = top.v;',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(trace.partial, false);
      // Inner recursive activation (`depth === 0`) carries taint; outer `box`
      // (`depth === 1`) remains clean, verifying same-instance `inRecReentry`
      // does not corrupt the outer local allocation.
      assertEqual(trace.taintFlows.length, 1);
    },
  },
  {
    name: 'cleanLeave WeakSet resets across queued callback jobs with shared mutable closure cells',
    fn: async () => {
      // Ensures leaveJob does not skip cells holding stale @prev generation
      // symbols after enterJob marks them clean for the current job generation.
      const code = [
        'let shared = { msg: "init" };',
        'setTimeout(function() {',
        '  shared.msg = location.hash;',
        '}, 0);',
        'setTimeout(function() {',
        '  const copy = shared.msg;',
        '  if (copy) document.body.innerHTML = copy;',
        '}, 10);',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(trace.partial, false);
      assertEqual(trace.taintFlows.length, 1);
    },
  },
  {
    name: 'subsumed opaque disjunct merging collapses feature detection without cross-tainting concrete branches',
    fn: async () => {
      const code = [
        'function probe(obj, key) {',
        '  const v = obj ? obj[key] : undefined;',
        '  return typeof v === "function" ? v : undefined;',
        '}',
        'const a = probe(window.envA, "f1");',
        'const b = probe(window.envB, "f2");',
        'const c = probe(window.envC, "f3");',
        'const safeFlag = true;',
        'const out = safeFlag ? "clean" : location.hash;',
        'document.getElementById("s").innerHTML = out;',
        'if (a && b && c) document.getElementById("d").innerHTML = location.search;',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(trace.partial, false);
      assertEqual(trace.taintFlows.length, 1);
    },
  },
  {
    name: 'heap and ClosureCell merges preserve callable vs non-callable separation across captured branches',
    fn: async () => {
      const code = [
        'function Ctor() {}',
        'Ctor.prototype = { safe: true };',
        'function attach(target, keys) {',
        '  var arr = [];',
        '  for (var i = 0; i < 80; i++) arr.push("k" + i);',
        '  if (!arr.length) {',
        '    target = this;',
        '  }',
        '  var isFn = typeof target === "function";',
        '  keys.forEach(function (k) {',
        '    if (isFn) {',
        '      target.prototype[k] = function () { return 1; };',
        '      if (typeof target !== "function") {',
        '        document.getElementById("leak").innerHTML = location.hash;',
        '      }',
        '    }',
        '  });',
        '}',
        'attach(Ctor, ["a", "b"]);',
        'var parsed = JSON.parse(location.hash.slice(1));',
        'var key = parsed.key;',
        'if (typeof key === "object" && key !== null && Object.prototype.toString.call(key) === "[object Symbol]") {',
        '  document.getElementById("sym").innerHTML = location.search;',
        '}',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', z3: false });
      assertEqual(trace.partial, false);
      assertEqual(trace.taintFlows.length, 0);
    },
  },
  {
    name: 'branch-only concrete booleans merge cleanly across tainted and untainted short-circuit paths without losing data taint',
    fn: async () => {
      const code = [
        'async function scanEntries(list) {',
        '  var kept = [];',
        '  for (var i = 0; i < list.length; i++) {',
        '    var entry = list[i];',
        '    if (!entry || entry.type !== "blob" || typeof entry.path !== "string") continue;',
        '    kept.push(entry.path);',
        '  }',
        '  return kept;',
        '}',
        'var items = [{ type: "blob", path: "ok.js" }, JSON.parse(location.hash.slice(1))];',
        '(async function () {',
        '  var kept = await scanEntries(items);',
        '  document.getElementById("out").innerHTML = kept.join(",");',
        '})();',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', z3: false, profile: true });
      assertEqual(trace.partial, false);
      assertEqual(trace.warnings.length, 0);
      assertEqual(trace.taintFlows.length, 1);
      const hotBlocks = (trace.stats && trace.stats.hotBlocks) || [];
      for (let i = 0; i < hotBlocks.length; i++) {
        const rej = hotBlocks[i].mergeRejections || {};
        if (rej.multiRegDiff && Array.isArray(rej.multiRegDiff.samplePair)) {
          const p = rej.multiRegDiff.samplePair;
          assert(!(p[0] === 'c:true' && p[1] === 'c:true'),
            'concrete true diagnostics must expose metadata and branch-only PHIs must merge');
        }
      }
    },
  },
  {
    name: 'recursive merge with key exclusions and unused input formulas converges FULL with prototype pollution precision',
    fn: async () => {
      // Exercises exact key-exclusion set inclusion (`!__proto__` vs `"constructor"` U `!__proto__,!constructor`),
      // `keyFresh`-stripped widened scalar reuse across sibling recursive calls, and formula-erased FP summary hits.
      const vulnCode = [
        'function deepMerge(dst, src) {',
        '  for (var k in src) {',
        '    var sv = src[k];',
        '    var dv = dst[k];',
        '    if (sv && typeof sv === "object" && dv && typeof dv === "object") {',
        '      deepMerge(dv, sv);',
        '    } else if (dv === undefined) {',
        '      dst[k] = sv;',
        '    }',
        '  }',
        '  return dst;',
        '}',
        'var payload = JSON.parse(location.hash.slice(1));',
        'deepMerge({}, payload);',
        'var clean = {};',
        'if (clean.polluted) document.getElementById("out").innerHTML = clean.polluted;',
      ].join('\n');
      const vulnTrace = await api.analyze(vulnCode, { inputType: 'js', z3: false });
      assertEqual(vulnTrace.partial, false, 'recursive deepMerge vuln must converge FULL');
      assertEqual(vulnTrace.warnings.length, 0, 'must produce zero warnings');
      assert(vulnTrace.taintFlows.length >= 1, 'recursive deepMerge vuln must detect prototype pollution flow');

      const safeCode = [
        'function safeMerge(dst, src) {',
        '  for (var k in src) {',
        '    if (k === "__proto__" || k === "constructor" || k === "prototype") continue;',
        '    var sv = src[k];',
        '    var dv = dst[k];',
        '    if (sv && typeof sv === "object" && dv && typeof dv === "object") {',
        '      safeMerge(dv, sv);',
        '    } else if (dv === undefined) {',
        '      dst[k] = sv;',
        '    }',
        '  }',
        '  return dst;',
        '}',
        'var payload = JSON.parse(location.hash.slice(1));',
        'safeMerge({}, payload);',
        'var clean = {};',
        'if (clean.polluted) document.getElementById("out").innerHTML = clean.polluted;',
      ].join('\n');
      const safeTrace = await api.analyze(safeCode, { inputType: 'js', z3: false });
      assertEqual(safeTrace.partial, false, 'guarded recursive safeMerge must converge FULL');
      assertEqual(safeTrace.warnings.length, 0, 'must produce zero warnings');
      assertEqual(safeTrace.taintFlows.length, 0, 'guarded recursive safeMerge must produce zero false positives');
    },
  },
];

module.exports = { tests };



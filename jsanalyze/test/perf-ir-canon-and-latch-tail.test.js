// perf-ir-canon-and-latch-tail.test.js — Behavioral tests for Wave 8P:
// IR lowering optimizations (leaf-function scope tracking, optional-chain
// unwinding, Function() literal-only inlining), 1-hop ClosureCell structural
// canonicalization & narrowed closure-env pinning, job-key-scoped summary
// caching, and guarded straight-line pre-latch tail coalescing.

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'leaf-function IR lowering preserves closure mutations, optional chains, and Function literal inlining',
    fn: async () => {
      // 1. Leaf helper vs enclosing function with inner closure + static block.
      const closureCode = [
        'function leaf(a, b) {',
        '  const c = a?.nested?.val ?? b;',
        '  return typeof c === "string" ? c : "";',
        '}',
        'function outer(input) {',
        '  let slot = "clean";',
        '  function setSlot(v) { slot = v; }',
        '  class Box { static { setSlot(input); } }',
        '  void Box;',
        '  return leaf({ nested: { val: slot } }, "fallback");',
        '}',
        'document.body.innerHTML = outer(location.hash);',
      ].join('\n');
      const r1 = await api.analyze(closureCode, { inputType: 'js' });
      assertEqual(r1.taintFlows.length, 1);

      // Clean optional-chain short-circuit must stay FP-free.
      const cleanOptCode = [
        'function pick(o) { return o?.a?.b?.c?.() ?? "safe"; }',
        'document.body.innerHTML = pick(null);',
      ].join('\n');
      const r2 = await api.analyze(cleanOptCode, { inputType: 'js' });
      assertEqual(r2.taintFlows.length, 0);

      // 2. Literal Function() inlines precisely; dynamic body does not corrupt
      // analysis and still raises dynamic-code/opaque assumptions.
      const litFnCode = [
        'const f = new Function("x", "return x;");',
        'document.body.innerHTML = f(location.hash);',
      ].join('\n');
      const r3 = await api.analyze(litFnCode, { inputType: 'js' });
      assertEqual(r3.taintFlows.length, 1);

      const dynFnCode = [
        'const body = "return " + location.search.slice(1);',
        'const g = new Function("x", body);',
        'document.body.innerHTML = g("ok");',
      ].join('\n');
      const r4 = await api.analyze(dynFnCode, { inputType: 'js' });
      assert(r4.taintFlows.length >= 1,
        'dynamic Function(body) flow should still be reported');
    },
  },
  {
    name: '1-hop ClosureCell canonicalization shares summaries across distinct closure instances without cross-tainting',
    fn: async () => {
      const code = [
        'function makeAcc(seed) {',
        '  let state = seed;',
        '  return {',
        '    append(chunk) { state = state + ":" + chunk; return state; },',
        '    read() { return state; }',
        '  };',
        '}',
        'function process(acc, x) {',
        '  return acc.append(x);',
        '}',
        'const clean1 = makeAcc("init");',
        'const clean2 = makeAcc("init");',
        'const clean3 = makeAcc("init");',
        'const dirty = makeAcc(location.hash);',
        'const out1 = process(clean1, "x");',
        'const out2 = process(clean2, "x");',
        'const out3 = process(clean3, "x");',
        'const outDirty = process(dirty, "x");',
        'document.getElementById("c1").innerHTML = out1;',
        'document.getElementById("c2").innerHTML = out2;',
        'document.getElementById("c3").innerHTML = out3;',
        'document.getElementById("d").innerHTML = outDirty;',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', profile: true });
      // Only the dirty accumulator should reach innerHTML (zero cross-tainting).
      assertEqual(trace.taintFlows.length, 1);
      // Distinct clean instances with identical ClosureCell value shape should
      // reuse structural summaries on `process` / `append`.
      const totalStructHits = (trace.stats.hotspots || []).reduce(
        (acc, h) => acc + ((h.hitKinds && h.hitKinds.struct) || 0) + ((h.hitKinds && h.hitKinds.exact) || 0),
        0
      );
      assert(totalStructHits >= 1,
        'expected structural/exact summary hits across closure instances, got ' + totalStructHits);
    },
  },
  {
    name: 'escaping @e: closure environment allocation stays isolated across calls',
    fn: async () => {
      const code = [
        'function makeGetter(val) {',
        '  let box = val;',
        '  return function() { return box; };',
        '}',
        'const gClean = makeGetter("safe");',
        'const gDirty = makeGetter(location.hash);',
        'document.getElementById("a").innerHTML = gClean();',
        'document.getElementById("b").innerHTML = gDirty();',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js' });
      assertEqual(trace.taintFlows.length, 1);
      const flows = trace.taintFlows;
      assert(flows[0].sink && flows[0].sink.prop === 'innerHTML',
        'expected innerHTML flow from gDirty only');
    },
  },
  {
    name: 'job-sensitive summaries do not alias independent callback source reads',
    fn: async () => {
      const code = [
        'function readHash() { return location.hash; }',
        'let first = "";',
        'window.addEventListener("click", function() {',
        '  first = readHash();',
        '});',
        'window.addEventListener("keydown", function() {',
        '  const second = readHash();',
        '  if (first !== second) {',
        '    document.body.innerHTML = second;',
        '  }',
        '});',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js' });
      // `first` and `second` come from two distinct user-event activations,
      // so `first !== second` must remain satisfiable and report the flow.
      assert(trace.taintFlows.length >= 1,
        'expected taint flow when two event callbacks independently read location.hash');
    },
  },
  {
    name: 'guarded straight-line pre-latch tail coalescing reduces variants while preserving exact flows',
    fn: async () => {
      const code = [
        'function tokenize(s) {',
        '  const r = { type: "list", items: [], raw: "" };',
        '  let x = s;',
        '  for (; x; ) {',
        '    if (x.indexOf("skip") === 0) { x = x.slice(1); continue; }',
        '    let flag = false;',
        '    let checked = undefined;',
        '    if (x.indexOf("a") > 0) { flag = true; checked = true; }',
        '    else if (x.indexOf("b") > 0) { flag = true; checked = false; }',
        '    let sub = x;',
        '    if (x.indexOf("c") > 0) { sub = x.slice(1); }',
        '    const item = { t: "item", f: flag, ch: checked, body: sub };',
        '    r.items.push(item);',
        '    r.raw += sub;',
        '    x = x.slice(1);',
        '  }',
        '  return r;',
        '}',
        'document.body.innerHTML = tokenize(location.hash).raw;',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', profile: true });
      assertEqual(trace.taintFlows.length, 1);
      const hs = (trace.stats.hotspots || []).find(h => h.name === 'tokenize');
      assert(hs && hs.maxVariants <= 3,
        'expected guarded pre-latch tail coalescing to keep maxVariants <= 3, got ' +
        (hs ? hs.maxVariants + '@' + hs.maxVariantsBlockId : 'missing'));

      // Clean input through the same loop must remain FP-free.
      const cleanCode = code.replace('location.hash', '"hello-world"');
      const cleanTrace = await api.analyze(cleanCode, { inputType: 'js' });
      assertEqual(cleanTrace.taintFlows.length, 0);
    },
  },
  {
    name: 'pre-latch tail coalescing backs off on tampered Array.prototype.push and accessor setters',
    fn: async () => {
      // 1. Tampered Array.prototype.push executes a sink.
      const protoTamperCode = [
        'Array.prototype.push = function(item) {',
        '  document.body.innerHTML = item.body;',
        '  return 1;',
        '};',
        'function run(s) {',
        '  const r = { items: [], raw: "" };',
        '  let x = s;',
        '  for (; x; ) {',
        '    if (x.indexOf("skip") === 0) { x = x.slice(1); continue; }',
        '    const tag = x.indexOf("a") > 0 ? "a" : "b";',
        '    r.items.push({ tag: tag, body: x });',
        '    x = x.slice(1);',
        '  }',
        '}',
        'run(location.hash);',
      ].join('\n');
      const r1 = await api.analyze(protoTamperCode, { inputType: 'js' });
      assert(r1.taintFlows.length >= 1,
        'tampered Array.prototype.push sink must still be reported');

      // 2. Setter on `r.raw` executes a sink.
      const setterCode = [
        'function run(s) {',
        '  const r = { items: [] };',
        '  Object.defineProperty(r, "raw", {',
        '    get() { return ""; },',
        '    set(v) { document.body.innerHTML = v; }',
        '  });',
        '  let x = s;',
        '  for (; x; ) {',
        '    if (x.indexOf("skip") === 0) { x = x.slice(1); continue; }',
        '    const sub = x.indexOf("a") > 0 ? x.slice(1) : x;',
        '    r.raw = sub;',
        '    x = x.slice(1);',
        '  }',
        '}',
        'run(location.hash);',
      ].join('\n');
      const r2 = await api.analyze(setterCode, { inputType: 'js' });
      assert(r2.taintFlows.length >= 1,
        'setter on r.raw inside tail block must still be reported');
    },
  },
  {
    name: 'pre-latch tail coalescing preserves exact unrolling of bounded concrete loops',
    fn: async () => {
      const code = [
        'function exactSum() {',
        '  const arr = ["a", "b", "c", "d"];',
        '  const out = { items: [], raw: "" };',
        '  for (let i = 0; i < arr.length; i++) {',
        '    if (i === 1) continue;',
        '    out.items.push({ idx: i, ch: arr[i] });',
        '    out.raw += arr[i];',
        '  }',
        '  return out.raw;',
        '}',
        'const res = exactSum();',
        'if (res !== "acd") {',
        '  document.body.innerHTML = location.hash;',
        '}',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js' });
      // Exact concrete unrolling proves `res === "acd"`, refuting the branch.
      assertEqual(trace.taintFlows.length, 0);

      // Concrete shrinking string loop also stays exact.
      const shrinkCode = [
        'function exactShrink() {',
        '  let s = "abcd";',
        '  let out = "";',
        '  while (s) {',
        '    out += s.charAt(0);',
        '    s = s.slice(1);',
        '  }',
        '  return out;',
        '}',
        'if (exactShrink() !== "abcd") {',
        '  document.body.innerHTML = location.hash;',
        '}',
      ].join('\n');
      const trace2 = await api.analyze(shrinkCode, { inputType: 'js' });
      assertEqual(trace2.taintFlows.length, 0);
    },
  },
];

module.exports = { tests };

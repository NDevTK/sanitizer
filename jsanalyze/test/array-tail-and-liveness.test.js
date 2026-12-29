// array-tail-and-liveness.test.js — Behavioral tests for Wave 7K:
//   - Array prefix preservation during length widening, push, and concat
//   - Relational denseRel.tail tracking for arr[arr.length - 1] and correlated
//     o[k][o[k].length - 1] across if/else merges, multi-variant push, and pop
//   - ECMA-262 §10.4.2.4 ArraySetLength with length >= 2 Arrays and non-callable
//     prototype pollution, plus §10.4.7.1 Object.prototype dynIdx coverage
//   - Prototype-aliased Array.prototype.push dynIdx preservation
//   - yargs-parser-style setKey prototype-pollution A/B precision (vuln vs patch)
//   - Void forEach callback exitJoin soundness (discardReturn: true)
//   - Synchronous & async applyBinOp object coercion (+, -, <)
//   - Demand-driven OP.CALL sliceRoot liveness and dead-receiver concat loops

'use strict';

const { assert, assertEqual } = require('./run.js');
const { analyze } = require('../src/index.js');

const tests = [
  {
    name: 'Array push/concat prefix preservation: slot 0 never leaks into widened tail, tainted push still flows',
    async fn() {
      // Widening a prefix-tainted array via push(safe) must not leak slot 0 into arr[arr.length - 1].
      const rSafe = await analyze([
        'const arr = [location.hash];',
        'for (let i = 0; i < 10; i++) {',
        '  arr.push("safe");',
        '}',
        'arr.push("final-safe");',
        'document.body.innerHTML = arr[arr.length - 1];',
      ].join('\n'));
      assertEqual(rSafe.partial, false, 'push loop should converge full');
      assertEqual(rSafe.taintFlows.length, 0, 'arr[arr.length - 1] after push("final-safe") must not leak slot 0');

      // Soundness: pushing tainted input into the tail MUST flow to arr[arr.length - 1].
      const rTaint = await analyze([
        'const arr = ["clean0"];',
        'for (let i = 0; i < 10; i++) {',
        '  arr.push("clean");',
        '}',
        'arr.push(location.hash);',
        'document.body.innerHTML = arr[arr.length - 1];',
      ].join('\n'));
      assertEqual(rTaint.partial, false, 'tainted push loop should converge full');
      assertEqual(rTaint.taintFlows.length, 1, 'arr[arr.length - 1] after push(location.hash) must report flow');

      // Soundness: concat preserves slot 0 and keeps tainted elements reachable.
      const rConcat = await analyze([
        'let arr = [location.hash];',
        'for (let i = 0; i < 6; i++) {',
        '  arr = arr.concat(["clean"]);',
        '}',
        'document.getElementById("a").innerHTML = arr[0];',
        'document.getElementById("b").innerHTML = arr[1];',
      ].join('\n'));
      assertEqual(rConcat.partial, false, 'concat loop should converge full');
      assertEqual(rConcat.taintFlows.length, 1, 'only arr[0] is tainted; arr[1] should not inherit slot 0 via meta.any');
      assertEqual(rConcat.taintFlows[0].sink.location.line, 5);
    },
  },

  {
    name: 'denseRel.tail across if/else merge (o[k].push vs o[k] = [old, fresh]) and sound invalidation on pop',
    async fn() {
      // Exact pattern from nested-object parsers: both branches guarantee last element is a clean {}.
      const rSafe = await analyze([
        'function step(o, k) {',
        '  if (Array.isArray(o[k])) {',
        '    o[k].push({ text: "safe-push" });',
        '  } else {',
        '    o[k] = [o[k], { text: "safe-lit" }];',
        '  }',
        '  const last = o[k][o[k].length - 1];',
        '  document.body.innerHTML = last.text;',
        '}',
        'const obj = Object.create(null);',
        'const key = location.hash.slice(1);',
        'obj[key] = location.search;',
        'step(obj, key);',
        'step(obj, key);',
      ].join('\n'));
      assertEqual(rSafe.partial, false, 'if/else tail merge should converge full');
      assertEqual(rSafe.taintFlows.length, 0, 'o[k][o[k].length - 1] must resolve to pushed/literal tail, not o[k][0]');

      // Soundness: pop() invalidates denseRel.tail so the earlier tainted slot 0 is exposed again.
      const rPop = await analyze([
        'function stepPop(o, k) {',
        '  o[k] = [{ text: location.hash }, { text: "safe" }];',
        '  o[k].push({ text: "safe2" });',
        '  o[k].pop();',
        '  o[k].pop();',
        '  const last = o[k][o[k].length - 1];',
        '  document.body.innerHTML = last.text;',
        '}',
        'const obj = Object.create(null);',
        'stepPop(obj, location.search.slice(1));',
      ].join('\n'));
      assertEqual(rPop.partial, false, 'pop invalidation case should converge full');
      assertEqual(rPop.taintFlows.length, 1, 'pop() must invalidate denseRel.tail and expose tainted slot 0');
    },
  },

  {
    name: 'denseRel.tail multi-variant push keeps exact tail on safe push and catches tainted push',
    async fn() {
      const rSafe = await analyze([
        'const a1 = [location.hash];',
        'const a2 = [location.search];',
        'const arr = Math.random() > 0.5 ? a1 : a2;',
        'arr.push("safe");',
        'document.body.innerHTML = arr[arr.length - 1];',
      ].join('\n'));
      assertEqual(rSafe.partial, false);
      assertEqual(rSafe.taintFlows.length, 0, 'multi-variant push("safe") must yield exact safe tail');

      const rTaint = await analyze([
        'const a1 = ["clean1"];',
        'const a2 = ["clean2"];',
        'const arr = Math.random() > 0.5 ? a1 : a2;',
        'arr.push(location.hash);',
        'document.body.innerHTML = arr[arr.length - 1];',
      ].join('\n'));
      assertEqual(rTaint.partial, false);
      assertEqual(rTaint.taintFlows.length, 1, 'multi-variant push(location.hash) must report taint flow');
    },
  },

  {
    name: 'ECMA-262 §10.4.2.4 ArraySetLength: length>=2 array RHS cannot succeed as array length; length===1 can',
    async fn() {
      // Assigning [tainted, safeObj] to receiver that may be an Array with symbolic key
      // throws RangeError if key === "length", so dynIdx storeVal stays the Array (no Interval)
      // and denseRel.tail resolves to safeObj.
      const rLen2 = await analyze([
        'const k = location.hash.slice(1);',
        'const o = Math.random() > 0.5 ? {} : [];',
        'o[k] = [location.search, { ok: "clean" }];',
        'const tail = o[k][o[k].length - 1];',
        'document.body.innerHTML = tail.ok;',
      ].join('\n'));
      assertEqual(rLen2.partial, false);
      assertEqual(rLen2.taintFlows.length, 0, 'length>=2 Array RHS throws RangeError on arr.length and keeps exact tail');

      // Soundness: a 1-element Array [tainted] CAN coerce to a valid uint32 on arr.length = ["3"],
      // so reading o[k] after o[k] = [x] with unknown key must still admit numeric length.
      const rLen1 = await analyze([
        'const k = location.hash.slice(1);',
        'const o = [];',
        'o[k] = ["3"];',
        'if (typeof o[k] === "number") {',
        '  document.body.innerHTML = location.search;',
        '}',
      ].join('\n'));
      assertEqual(rLen1.partial, false);
      assertEqual(rLen1.taintFlows.length, 1, 'length===1 Array RHS can succeed on arr["length"] and yield number');
    },
  },

  {
    name: 'Prototype-aliased Array.prototype.push preserves dynIdx and denseRel.tail soundly',
    async fn() {
      const r = await analyze([
        'const arr = [{ v: location.hash }, { v: "clean0" }];',
        'const o = Object.create(arr);',
        'const k = location.search.slice(1);',
        'o[k] = arr;',
        'o[k].push({ v: "clean1" });',
        'const last = o[k][o[k].length - 1];',
        'document.body.innerHTML = last.v;',
      ].join('\n'));
      assertEqual(r.partial, false);
      assertEqual(r.taintFlows.length, 0, 'prototype-aliased push must preserve dynIdx/denseRel.tail without leaking slot 0');
    },
  },

  {
    name: 'yargs-parser setKey A/B behavioral pair: vulnerable flags prototype pollution, sanitizeKey suppresses cleanly',
    async fn() {
      const makeHarness = (patched) => [
        patched ? 'function sanitizeKey(k) { return k === "__proto__" ? "___proto___" : k; }' : '',
        'function setKey(obj, keys, value) {',
        '  let o = obj;',
        '  keys.slice(0, -1).forEach(function (key) {',
        patched ? '    key = sanitizeKey(key);' : '',
        '    if (typeof o === "object" && o[key] === undefined) { o[key] = {}; }',
        '    if (typeof o[key] !== "object" || Array.isArray(o[key])) {',
        '      if (Array.isArray(o[key])) { o[key].push({}); }',
        '      else { o[key] = [o[key], {}]; }',
        '      o = o[key][o[key].length - 1];',
        '    } else { o = o[key]; }',
        '  });',
        patched ? '  const key = sanitizeKey(keys[keys.length - 1]);' : '  const key = keys[keys.length - 1];',
        '  if (Array.isArray(o[key])) { o[key] = o[key].concat([value]); }',
        '  else { o[key] = value; }',
        '}',
        'const argv = Object.assign(Object.create(null), { _: [] });',
        'const arg = process.argv[2];',
        'setKey(argv, arg.split("."), true);',
        'setKey(argv, arg.split("."), arg);',
        'setKey(argv, arg.split("."), [arg]);',
        'const probe = {};',
        'if (probe.cmd) require("child_process").exec(probe.cmd);',
      ].join('\n');

      const rVuln = await analyze(makeHarness(false), { platform: 'node', profile: true });
      assertEqual(rVuln.partial, false, 'vulnerable setKey must converge full');
      assert(rVuln.taintFlows.length >= 1, 'vulnerable setKey must detect Object.prototype.cmd pollution flow');

      const rPatch = await analyze(makeHarness(true), { platform: 'node', profile: true });
      assertEqual(rPatch.partial, false, 'patched setKey must converge full');
      assertEqual(rPatch.taintFlows.length, 0, 'patched setKey with sanitizeKey must report 0 flows');
      assertEqual((rPatch.stats.precisionEvents || []).length, 0, 'patched setKey must emit 0 precisionEvents');
    },
  },

  {
    name: 'Void forEach callback exitJoin preserves multi-branch taint, heap writes, and assumptions',
    async fn() {
      const r = await analyze([
        'let out = "safe";',
        'const sinkObj = { a: "clean", b: "clean" };',
        'const items = [location.hash, location.search];',
        'items.forEach(function (v) {',
        '  if (v.length > 5) {',
        '    sinkObj.a = v;',
        '  } else if (v.length > 2) {',
        '    out = v;',
        '  } else {',
        '    sinkObj.b = "still-clean";',
        '  }',
        '});',
        'document.getElementById("x").innerHTML = sinkObj.a;',
        'document.getElementById("y").innerHTML = out;',
        'document.getElementById("z").innerHTML = sinkObj.b;',
      ].join('\n'));
      assertEqual(r.partial, false);
      const lines = r.taintFlows.map(f => f.sink.location.line).sort((a, b) => a - b);
      assertEqual(lines.join(','), '13,14', 'exitJoin must preserve both tainted branches and keep sinkObj.b clean');
    },
  },

  {
    name: 'applyBinOp sync & async object coercion preserves taint and custom valueOf/toString results',
    async fn() {
      // Sync plain/array coercion + async user closure valueOf/toString in +, -, <.
      const r = await analyze([
        'const syncArr = [location.hash];',
        'const custom = { valueOf() { return 10; }, toString() { return location.search; } };',
        'const s1 = "pre:" + syncArr;',
        'const n1 = custom - 3;',
        'if (n1 === 7 && custom < 20) {',
        '  document.getElementById("s1").innerHTML = s1;',
        '  document.getElementById("s2").innerHTML = "" + custom;',
        '}',
        'if (n1 !== 7) {',
        '  document.getElementById("dead").innerHTML = location.hash;',
        '}',
      ].join('\n'));
      assertEqual(r.partial, false);
      const lines = r.taintFlows.map(f => f.sink.location.line).sort((a, b) => a - b);
      // Note: "" + custom uses hint 'default', calling valueOf() -> 10 (clean), so only s1 is tainted!
      assertEqual(lines.join(','), '6', 'only s1 (array toString) is tainted; custom valueOf() returns 10 so n1===7 and ""+custom is "10"');
    },
  },

  {
    name: 'Dead-receiver concat loop preserves taint across iterations without peer-slot divergence',
    async fn() {
      const r = await analyze([
        'const bag = Object.create(null);',
        'const k = location.search.slice(1);',
        'bag[k] = ["init"];',
        'for (let i = 0; i < 6; i++) {',
        '  const v = i === 3 ? location.hash : "ok";',
        '  bag[k] = bag[k].concat([v]);',
        '}',
        'document.body.innerHTML = bag[k].join(",");',
      ].join('\n'));
      assertEqual(r.partial, false, 'concat reassignment loop should converge full');
      assertEqual(r.taintFlows.length, 1, 'tainted element concatenated into bag[k] must flow to join()');
    },
  },
  {
    name: 'Opaque-loop slice reassignment and .length check converge without peer-slot cascade while keeping Object.keys(x).length refinement',
    async fn() {
      const r = await analyze([
        'function processLines(src) {',
        '  let e = src.split("\\n");',
        '  let out = "";',
        '  while (e.length > 0) {',
        '    let l = 0;',
        '    for (; l < e.length; l++) {',
        '      if (e[l].startsWith(">")) break;',
        '    }',
        '    const chunk = e.slice(0, l);',
        '    e = e.slice(l);',
        '    out += chunk.join("\\n");',
        '    if (e.length === 0) break;',
        '  }',
        '  return out;',
        '}',
        'document.getElementById("out").innerHTML = processLines(location.hash);',
        // Verify Object.keys(x).length refinement still prunes impossible branch on empty object.
        'const empty = {};',
        'if (Object.keys(empty).length > 0) {',
        '  document.getElementById("dead").innerHTML = location.search;',
        '}',
      ].join('\n'), { profile: true });
      assertEqual(r.partial, false, 'processLines should converge without hitting budget');
      assertEqual(r.taintFlows.length, 1, 'only processLines(location.hash) must flow; Object.keys(empty).length > 0 stays pruned');
      const procHot = (r.stats && r.stats.hotspots || []).find(h => h.name === 'processLines');
      assert(procHot && procHot.steps <= 100,
        'processLines should converge rapidly without ~1..~3 peer-slot cascade, got steps=' + (procHot && procHot.steps));
      const maxDW = (r.stats && r.stats.worklist && r.stats.worklist.maxDisjunctWidth) || 0;
      assert(maxDW <= 3,
        'processLines should avoid ~1..~3 peer-slot disjunct explosion, got maxDisjunctWidth=' + maxDW);
    },
  },

  {
    name: 'Opaque-loop factory calls fold recency #r cells at callee exit without hoisting into caller loop',
    async fn() {
      const r = await analyze([
        'function makeTok(kind, raw) { return { type: kind, raw: raw }; }',
        'function makeAlt(raw) { return { type: "alt", raw: raw }; }',
        'function parseLoop(s) {',
        '  const toks = [];',
        '  let cur = s;',
        '  while (cur.length > 0) {',
        '    if (cur.startsWith("#")) {',
        '      toks.push(makeTok("h", cur));',
        '    } else {',
        '      toks.push(makeAlt("static"));',
        '    }',
        '    cur = cur.slice(1);',
        '  }',
        '  return toks;',
        '}',
        'const out = parseLoop(location.hash);',
        'for (let i = 0; i < out.length; i++) {',
        '  if (out[i].type === "h") document.getElementById("v").innerHTML = out[i].raw;',
        '  if (out[i].type === "alt") document.getElementById("s").innerHTML = out[i].raw;',
        '}',
      ].join('\n'), { profile: true });
      assertEqual(r.partial, false, 'parseLoop should converge full');
      assertEqual(r.taintFlows.length, 1, 'only type==="h" token carries tainted raw; static alt token remains clean');
      const mr = (r.stats && r.stats.worklist && r.stats.worklist.summaryMissReasons) || {};
      assertEqual(mr.hoistedRecencyDiff || 0, 0, 'opaque loop must not hoist callee #r cells and trigger hoistedRecencyDiff');
    },
  },
];

module.exports = { tests };

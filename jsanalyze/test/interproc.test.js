// interproc.test.js — Phase C1 regression coverage.
//
// C1 walks user function calls inter-procedurally:
//   * applyCall now detects when the callee is a Closure
//     pointing to a user function in the module, then walks
//     the callee's CFG with the caller's argument values
//     bound to its params.
//   * The callee's exit state contributes its return value(s)
//     to the call site.
//   * Sinks that fire inside the callee are appended to the
//     shared ctx.taintFlows.
//   * Recursive calls (callee already on _callStack) fall
//     back to opaque + an unimplemented assumption.
//
// These tests exercise behaviour that was previously
// over-approximated to "opaque call inherits all arg labels".

'use strict';

const { analyze } = require('../src/index.js');
const TDB = require('../src/default-typedb.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'C1: function passing tainted arg to sink fires flow',
    fn: async () => {
      const t = await analyze(
        'function leak(x) { document.body.innerHTML = x; } leak(location.hash);',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1, 'expected 1 cross-function flow');
      assertEqual(t.taintFlows[0].source[0].label, 'url');
      assertEqual(t.taintFlows[0].sink.kind, 'html');
    },
  },
  {
    name: 'C1: function discarding arg and returning constant blocks flow',
    fn: async () => {
      // The function ignores its argument and returns a static
      // string. C1 should walk the body and see the return value
      // is provably untainted.
      const t = await analyze(
        'function safe(x) { return "static"; } ' +
        'document.body.innerHTML = safe(location.hash);',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 0, 'function returns clean → no flow');
    },
  },
  {
    name: 'C1: identity function preserves taint',
    fn: async () => {
      const t = await analyze(
        'function id(x) { return x; } ' +
        'document.body.innerHTML = id(location.hash);',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1, 'id function preserves taint');
    },
  },
  {
    name: 'C1: function with branched return — tainted path produces flow',
    fn: async () => {
      // One branch returns the tainted arg, the other returns
      // a clean string. The join must preserve the taint label.
      const t = await analyze(
        'function check(x) { if (x === "admin") return x; return "ok"; } ' +
        'document.body.innerHTML = check(location.hash);',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1, 'branched return joins taint');
    },
  },
  {
    name: 'C1: function with both branches clean → no flow',
    fn: async () => {
      // Both branches return concrete clean strings — the
      // tainted argument never reaches a sink even though it
      // drives the branch.
      const t = await analyze(
        'function check(x) { if (x === "admin") return "evil"; return "ok"; } ' +
        'document.body.innerHTML = check(location.hash);',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 0, 'no path returns the taint');
    },
  },
  {
    name: 'C1: nested function calls (a calls b which sinks)',
    fn: async () => {
      const t = await analyze(
        'function inner(y) { document.body.innerHTML = y; } ' +
        'function outer(x) { inner(x); } ' +
        'outer(location.hash);',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1, 'nested call propagates taint');
    },
  },
  {
    name: 'C1: function with multiple returns joined',
    fn: async () => {
      // Two explicit returns; the join is the value used at
      // the call site.
      const t = await analyze(
        'function pick(x, y) { if (x === "a") return x; return y; } ' +
        'document.body.innerHTML = pick(location.hash, location.search);',
        { typeDB: TDB });
      // Both possible returns are tainted, so the flow fires.
      assertEqual(t.taintFlows.length, 1, 'multi-return join carries taint');
    },
  },
  {
    name: 'C1: function called with a clean arg → no flow even if it sinks',
    fn: async () => {
      // The function blindly sinks its arg, but the caller
      // passes a static literal. No flow expected.
      const t = await analyze(
        'function sink(x) { document.body.innerHTML = x; } sink("static");',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 0, 'static arg → no taint');
    },
  },
  {
    name: 'C1: same function called twice with different arg shapes',
    fn: async () => {
      // First call clean, second call tainted. We expect 1 flow
      // (from the tainted call). This verifies that walking the
      // function twice with different states doesn't leak taint
      // backwards.
      const t = await analyze(
        'function maybeSink(x) { document.body.innerHTML = x; } ' +
        'maybeSink("clean"); ' +
        'maybeSink(location.hash);',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1,
        'only the tainted call fires; clean call is fine');
    },
  },
  {
    name: 'C1: recursion detected via _callStack raises unimplemented',
    fn: async () => {
      // With closure captures (Wave 8b), the inner reference to
      // `rec` resolves precisely — it's the same function the
      // caller is currently analysing. applyCall's _callStack
      // guard detects the cycle and conservatively unions all
      // argument labels into the return, raising an explicit
      // `unimplemented: recursive call` assumption so the
      // imprecision is auditable.
      const t = await analyze(
        'function rec(x) { return rec(x); } ' +
        'document.body.innerHTML = rec(location.hash);',
        { typeDB: TDB });
      // The fallback keeps the url label so the sink still
      // fires.
      assert(t.taintFlows.length >= 1, 'fallback flow expected');
      // The recursion-fallback assumption lives under
      // `unimplemented`.
      const unimpl = t.assumptions.filter(
        a => a.reason === 'unimplemented' &&
             /recursive call/.test(a.details || ''));
      assert(unimpl.length >= 1, 'expected recursive-call unimplemented assumption');
    },
  },
  {
    name: 'interproc GC: callee-local dynIdx does not retain dead temporaries across recursive calls',
    fn: async () => {
      const t = await analyze(`
        function check(r) {
          return !r || (typeof r !== "object" && typeof r !== "function") ||
            (Array.isArray(r) || Object.prototype.toString.call(r) === "[object Object]" ? false : true);
        }
        function extend() {
          var r = [].slice.call(arguments);
          var deep = false;
          if (typeof r[0] === "boolean") deep = r.shift();
          var target = r[0];
          if (check(target)) throw new Error("target must be object");
          for (var s = r.slice(1), i = 0; i < s.length; i++) {
            var src = s[i];
            if (src && typeof src === "object") {
              for (var k in src) {
                if (Object.prototype.hasOwnProperty.call(src, k)) {
                  if (k === "__proto__" || k === "constructor" || k === "prototype") continue;
                  var v = src[k];
                  if (deep && v && (Array.isArray(v) || Object.prototype.toString.call(v) === "[object Object]")) {
                    var fallback = Array.isArray(v) ? [] : {};
                    target[k] = extend(true, Object.prototype.hasOwnProperty.call(target, k) && !check(target[k]) ? target[k] : fallback, v);
                  } else {
                    target[k] = v;
                  }
                }
              }
            }
          }
          return target;
        }
        var parsed = JSON.parse(location.hash.slice(1));
        var out = extend(true, {}, parsed);
        document.getElementById("pp").innerHTML = ({}).polluted;
        document.getElementById("direct").innerHTML = out.banner;
      `, { typeDB: TDB, budget: { timeoutMs: 5000 } });
      assertEqual(t.partial, false, 'guarded recursive extend must finish cleanly within budget');
      assertEqual(t.taintFlows.length, 1, 'direct out.banner flows while ({}).polluted has 0 PP FPs');
    },
  },
  {
    name: 'interproc paramAddedSan: multi-type OPAQUE containing String does not suppress __proto__ key',
    fn: async () => {
      const t = await analyze(`
        function id(x) { return x; }
        var obj = JSON.parse(location.hash.slice(1));
        var k = obj.key;
        if (k && Object.prototype.toString.call(k) !== "[object Object]" && !Array.isArray(k)) {
          id(k);
          var dst = {};
          var target = dst[k];
          if (target) target.polluted = obj.val;
        }
        document.getElementById("out").innerHTML = ({}).polluted;
      `, { typeDB: TDB });
      assert(t.taintFlows.length >= 1,
        'String inside multi-type JSON value passed to identity helper must remain un-sanitized for __proto__');
    },
  },
  {
    name: 'interproc recursion: non-empty single-object-to-array normalization [obj] still descends',
    fn: async () => {
      const t = await analyze(`
        function emit(x) {
          if (Array.isArray(x)) {
            document.body.innerHTML = x[0].html;
            return;
          }
          emit([x]);
        }
        emit({ html: location.hash });
      `, { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1,
        'wrapping a non-array Object in a 1-element Array [x] must still recurse into the Array branch');
    },
  },
  {
    name: 'interproc recency hoisting: hoisted factory summaries cache cleanly, preserve singleton isolation, and guard against live rid reuse',
    fn: async () => {
      // 1. Repeated invocations of a caller invoking a factory that promotes a
      //    recency-hoisted allocation reuse the hoisted summary while preserving
      //    per-invocation singleton field isolation (no cross-call taint bleed).
      const t1 = await analyze(`
        function mk(val) {
          var box = { v: val };
          return box;
        }
        function run(mode, initVal) {
          var b = mk(initVal);
          if (mode === 0) return b;
          if (mode === 1) b.v = location.hash;
          return b.v;
        }
        function callRun(mode, initVal) {
          return run(mode, initVal);
        }
        function driver() {
          // Prime baseId at the same siteCtx so subsequent calls allocate the #r recency singleton.
          var seed = callRun(0, "seed");
          var dirty = callRun(1, "safe");
          var clean1 = callRun(2, "safe");
          var clean2 = callRun(3, "safe");
          document.getElementById("c1").innerHTML = clean1;
          document.getElementById("c2").innerHTML = clean2;
          document.getElementById("d").innerHTML = dirty;
          return seed;
        }
        driver();
      `, { typeDB: TDB });
      assertEqual(t1.partial, false, 'hoisted recency factory calls converge cleanly');
      assertEqual(t1.taintFlows.length, 1,
        'only dirty reaches innerHTML; clean1 and clean2 stay isolated with zero taint bleed');
      assert(t1.assumptions.some(a => a.reason === 'summary-reused' && /`mk`/.test(a.details || '')),
        'hoisted recency summary for mk must be reused from summary cache');

      // 2. Two live calls to the same factory inside one frame: Call 2 sees rid
      //    already live in rawPreCallHeap, MUST reject the hoisted summary (not
      //    clobber Call 1's singleton cell), and Call 1's taint must be preserved.
      const t2 = await analyze(`
        function mk() {
          return { v: "init" };
        }
        var keep = mk();
        function twoLive() {
          var a = mk();
          a.v = location.hash;
          var b = mk();
          b.v = "safe";
          return a.v;
        }
        var r1 = twoLive();
        var r2 = twoLive();
        document.getElementById("r1").innerHTML = r1;
        document.getElementById("r2").innerHTML = r2;
      `, { typeDB: TDB });
      assertEqual(t2.partial, false, 'two-live recency calls converge cleanly');
      assertEqual(t2.taintFlows.length, 2,
        'Call 2 in the same frame must not clobber Call 1 live recency singleton cell (both r1 and r2 must keep url taint)');
    },
  },
  {
    name: 'interproc exitDynIdx: dynamic-index summaries with canonical valId params cache cleanly and remap on hit',
    fn: async () => {
      const t = await analyze(`
        function setDyn(obj, k, v) {
          obj[k] = v;
        }
        function roundTrip(k, v) {
          var bag = {};
          setDyn(bag, k, v);
          return bag[k];
        }
        var dynK1 = "k_" + (window.unknownKey || "");
        var dynK2 = "k_" + (window.otherKey || "");
        var clean = roundTrip(dynK1, "safe");
        var dirty = roundTrip(dynK2, location.hash);
        document.getElementById("c").innerHTML = clean;
        document.getElementById("d").innerHTML = dirty;
      `, { typeDB: TDB });
      assertEqual(t.partial, false, 'cached exitDynIdx round-trips converge cleanly');
      assertEqual(t.taintFlows.length, 1, 'only dirty dynamic-index round-trip flows to innerHTML');
    },
  },
  {
    name: 'interproc allocFreeMutator: allocation-free mutators reuse summaries across call sites while allocating mutators stay isolated',
    fn: async () => {
      // 1. Allocation-free mutator returning `this`/mutated object reuses its
      //    summary across distinct call sites and never misattributes non-recursive
      //    cache misses to passMetaDiff.
      const t1 = await analyze(`
        function tagObj(o, val) {
          o.tag = val;
          return o;
        }
        var shared = { tag: "init" };
        var other = { x: 1 };
        var r1 = tagObj(shared, "safe");
        var v1 = r1.tag;
        other.x = 2;
        var r2 = tagObj(shared, "safe");
        var v2 = r2.tag;
        other.x = 3;
        var r3 = tagObj(shared, "safe");
        var v3 = r3.tag;
        var r4 = tagObj(shared, location.hash);
        var v4 = r4.tag;
        document.getElementById("a").innerHTML = v1;
        document.getElementById("b").innerHTML = v2;
        document.getElementById("c").innerHTML = v3;
        document.getElementById("d").innerHTML = v4;
      `, { typeDB: TDB, profile: true });
      assertEqual(t1.partial, false, 'allocation-free mutator calls converge cleanly');
      assertEqual(t1.taintFlows.length, 1, 'only v4 carries location.hash to innerHTML');
      assert(t1.assumptions.some(a => a.reason === 'summary-reused' && /`tagObj`/.test(a.details || '')),
        'allocation-free mutator tagObj must reuse its summary across distinct call sites');
      const tagSpot = t1.stats && Array.isArray(t1.stats.hotspots) &&
        t1.stats.hotspots.find(h => h.name === 'tagObj');
      assert(tagSpot && tagSpot.summaryHits >= 1,
        'profiler must record summaryHits >= 1 for cross-site allocation-free mutator');
      assert(!tagSpot.missReasons.passMetaDiff && !tagSpot.missReasons.siteDiff,
        'non-recursive allocation-free mutator must have zero passMetaDiff or siteDiff misses');

      // 2. Allocating mutator called from distinct sites must NOT share the
      //    same freshly allocated child cell across sites (soundness check).
      const t2 = await analyze(`
        function setBox(o, v) {
          o.box = { val: v };
          return o;
        }
        var a = {};
        var b = {};
        setBox(a, "safe");
        setBox(b, "safe");
        a.box.val = location.hash;
        document.getElementById("clean").innerHTML = b.box.val;
        document.getElementById("dirty").innerHTML = a.box.val;
      `, { typeDB: TDB });
      assertEqual(t2.partial, false, 'allocating mutator calls converge cleanly');
      assertEqual(t2.taintFlows.length, 1,
        'allocating mutator at distinct call sites must keep a.box and b.box disjoint');
    },
  },
  {
    name: 'interproc fieldGranular & noFullScan: unrelated same-object mutations reuse field-granular summaries and opaque delete/DOM writes stay FP-cacheable',
    fn: async () => {
      // 1. Field-granular reads AND writes hit summary cache even when an
      //    unrelated field on the SAME object changes between calls, while
      //    preserving the unrelated field's new value across replay.
      const t1 = await analyze(`
        function readTag(o) { return o.tag; }
        function setTag(o, v) { o.tag = v; return o; }
        var obj = { tag: "safe", other: "clean" };
        var r1 = readTag(obj);
        obj.other = location.hash;
        var r2 = readTag(obj);
        var w1 = setTag(obj, "ok");
        obj.other = "clean2";
        var w2 = setTag(obj, "ok");
        obj.other = location.hash;
        var w3 = setTag(obj, "ok");
        document.getElementById("r1").innerHTML = r1;
        document.getElementById("r2").innerHTML = r2;
        document.getElementById("w3tag").innerHTML = w3.tag;
        document.getElementById("w3other").innerHTML = w3.other;
      `, { typeDB: TDB, profile: true });
      assertEqual(t1.partial, false, 'field-granular read/write calls converge cleanly');
      assertEqual(t1.taintFlows.length, 1, 'only w3.other carries location.hash; writtenFieldPatch must preserve untouched fields');
      const readSpot = t1.stats.hotspots.find(h => h.name === 'readTag');
      const setSpot = t1.stats.hotspots.find(h => h.name === 'setTag');
      assert(readSpot && readSpot.summaryHits >= 1,
        'readTag must hit fieldReadSnap when only obj.other changed');
      assert(setSpot && setSpot.summaryHits >= 1,
        'setTag must hit fieldReadSnap + writtenFieldPatch when only obj.other changed');

      // 2. Opaque `delete` and unindexed DOM writes must NOT poison `_readLog._fullScan`,
      //    allowing repeated calls (after the one-time `|ojpd=1` epoch flip) to hit FP
      //    summaries while still replaying DOM subtree invalidation.
      const t2 = await analyze(`
        function cleanAndDetach(opaqueObj, unknownNode) {
          delete opaqueObj.$$hashKey;
          unknownNode.innerHTML = "<img src=x onerror=1>";
          return "done";
        }
        var o1 = window.someExternal;
        var n1 = window.someUnknownNode;
        var d = document.createElement("div");
        d.textContent = "safe";
        var a = cleanAndDetach(o1, n1);
        var extra = { unrelated: 1 };
        extra.unrelated = 2;
        var b = cleanAndDetach(o1, n1);
        extra.unrelated = 3;
        var c = cleanAndDetach(o1, n1);
        document.getElementById("out").innerHTML = a + b + c;
      `, { typeDB: TDB, profile: true });
      assertEqual(t2.partial, false, 'opaque delete + unindexed DOM write calls converge cleanly');
      assertEqual(t2.taintFlows.length, 0, 'clean return string must not taint innerHTML');
      const cleanSpot = t2.stats.hotspots.find(h => h.name === 'cleanAndDetach');
      assert(cleanSpot && cleanSpot.summaryHits >= 1,
        'cleanAndDetach must hit summary cache instead of suffering _readLog._fullScan poisoning');
    },
  },
  {
    name: 'interproc unaliasedObjIds: array length-guard alias checks avoid _fullScan poisoning and stay sound when aliases appear',
    fn: async () => {
      // 1. A callee that allocates an escaped local array and checks `arr.length > 0`
      //    (triggering `isObjIdAliasedInState`) must NOT poison `_readLog._fullScan`,
      //    so repeated calls with unrelated heap mutations reuse FP summaries.
      const t1 = await analyze(`
        function buildNodes(flag) {
          var g = [];
          if (flag) g.push("safe");
          var n = g.length;
          if (n > 0) {
            return g[0];
          }
          return "empty";
        }
        var u = { x: 1 };
        var a = buildNodes(window.cond);
        u.x = 2;
        var b = buildNodes(window.cond);
        u.x = 3;
        var c = buildNodes(window.cond);
        document.getElementById("out").innerHTML = a + b + c;
      `, { typeDB: TDB, profile: true });
      assertEqual(t1.partial, false, 'buildNodes calls converge cleanly');
      assertEqual(t1.taintFlows.length, 0, 'clean array items must not taint innerHTML');
      const buildSpot = t1.stats.hotspots.find(h => h.name === 'buildNodes');
      assert(buildSpot && buildSpot.summaryHits >= 1,
        'buildNodes must hit FP summary cache instead of suffering _fullScan from isObjIdAliasedInState');
      assert(!buildSpot.missReasons.heapTagDiff,
        'buildNodes must have zero heapTagDiff misses, got: ' + JSON.stringify(buildSpot.missReasons));

      // 2. Soundness: when a callee relies on a passed-in array having no heap
      //    alias on call 1, and call 2 passes the same array AFTER storing an
      //    alias in an external object that gets mutated, replay must re-walk
      //    and catch the tainted element.
      const t2 = await analyze(`
        var holder = {};
        function mutateHolder(v) {
          if (holder.ref) holder.ref.push(v);
        }
        function checkFirst(arr, v) {
          var len = arr.length;
          if (len > 0) {
            mutateHolder(v);
            return arr[arr.length - 1];
          }
          return "none";
        }
        var xs = [];
        if (window.flag) xs.push("safe");
        var r1 = checkFirst(xs, "clean");
        holder.ref = xs;
        var r2 = checkFirst(xs, location.hash);
        document.getElementById("r1").innerHTML = r1;
        document.getElementById("r2").innerHTML = r2;
      `, { typeDB: TDB });
      assertEqual(t2.partial, false, 'aliased array check converges cleanly');
      assertEqual(t2.taintFlows.length, 1, 'r2 must still detect taint via holder.ref alias');
    },
  },
  {
    name: 'interproc dynIdxBypass: cell-backed key/receiver guards allow summary reuse and !calleeHitEntryDynIdx allows store without unsoundness',
    fn: async () => {
      // 1. Caller establishes a `state.dynIdx` entry with an opaque receiver
      //    (`r:<param>`) and cell-backed property key (`p:<cache>:expando`),
      //    then calls a helper that never touches `cache.expando`: must store
      //    and reuse summaries instead of triggering `dynIdxBypass`.
      const t1 = await analyze(`
        var cache = { expando: "jQueryExpando1" };
        function helper(el, tag) {
          return tag + ":ok";
        }
        function run(el) {
          var slot = el[cache.expando];
          if (slot) {
            var a = helper(el, "x");
            var b = helper(el, "x");
            return a + b;
          }
          return "";
        }
        var node = document.getElementById("out");
        var out = run(node);
        document.getElementById("out").innerHTML = out;
      `, { typeDB: TDB, profile: true });
      assertEqual(t1.partial, false, 'dynIdx helper calls converge cleanly');
      assertEqual(t1.taintFlows.length, 0, 'clean helper output must not taint innerHTML');
      const hSpot = t1.stats.hotspots.find(h => h.name === 'helper');
      assert(hSpot && hSpot.summaryHits >= 1,
        'helper must hit summary cache when key cell cache.expando is untouched');
      assert(!hSpot.missReasons.dynIdxBypass && !hSpot.storeSkips.dynIdxBypass,
        'helper must have zero dynIdxBypass misses/skips, got miss=' +
        JSON.stringify(hSpot.missReasons) + ' skip=' + JSON.stringify(hSpot.storeSkips));

      // 2. Soundness: when a callee DOES read `el[k]` (hitting the caller's
      //    narrowed `state.dynIdx` entry), neither call order may contaminate
      //    the other: guarded calls skip storing (`storeSkips.dynIdxBypass >= 1`)
      //    and must not falsely replay an unguarded summary (`missReasons.dynIdxBypass >= 1`).
      const t2 = await analyze(`
        function readSlot(el, k) {
          return el[k];
        }
        var node = {};
        node[window.k1] = 42;
        node[window.k2] = location.hash;
        var k = window.k;
        var rawRes = readSlot(node, k);
        var safeRes = "";
        if (typeof node[k] === "number") {
          safeRes = readSlot(node, k);
        }
        document.getElementById("safe").innerHTML = safeRes;
        document.getElementById("raw").innerHTML = rawRes;
      `, { typeDB: TDB, profile: true });
      assertEqual(t2.partial, false, 'raw-then-guarded soundness check converges cleanly');
      assertEqual(t2.taintFlows.length, 1, 'rawRes must detect taint while guarded safeRes stays clean');
      const rSpot2 = t2.stats.hotspots.find(h => h.name === 'readSlot');
      assert(rSpot2 && rSpot2.missReasons.dynIdxBypass >= 1,
        'readSlot must reject unsafe replay of unguarded summary when entryDynIdx entry is active');

      const t3 = await analyze(`
        function readSlot(el, k) {
          return el[k];
        }
        var node = {};
        node[window.k1] = 42;
        node[window.k2] = location.hash;
        var k = window.k;
        var safeRes = "";
        var safeRes2 = "";
        if (typeof node[k] === "number") {
          safeRes = readSlot(node, k);
          safeRes2 = readSlot(node, k);
        }
        var rawRes = readSlot(node, k);
        document.getElementById("safe").innerHTML = safeRes + safeRes2;
        document.getElementById("raw").innerHTML = rawRes;
      `, { typeDB: TDB, profile: true });
      assertEqual(t3.partial, false, 'guarded-then-raw soundness check converges cleanly');
      assertEqual(t3.taintFlows.length, 1, 'guarded call must not pollute cache for later unguarded rawRes');
      const rSpot3 = t3.stats.hotspots.find(h => h.name === 'readSlot');
      assert(rSpot3 && rSpot3.summaryHits >= 1 && rSpot3.missReasons.dynIdxBypass >= 1,
        'readSlot must hit cached requiredEntryDynIdx summary on identical guard and reject replay on unguarded rawRes, got ' +
        JSON.stringify(rSpot3 && { hits: rSpot3.summaryHits, mr: rSpot3.missReasons }));

      // Interprocedural propagation: when `wrap(el, k)` hits a cached
      // `requiredEntryDynIdx` summary for `readSlot(el, k)`, `wrap`'s own
      // stored summary must inherit the same `requiredEntryDynIdx` guard so
      // a subsequent unguarded `wrap(node, k)` cannot replay the guarded result.
      const t4 = await analyze(`
        function readSlot(el, k) { return el[k]; }
        function wrap(el, k) { return readSlot(el, k); }
        var node = {};
        node[window.k1] = 42;
        node[window.k2] = location.hash;
        var k = window.k;
        var safe1 = "";
        var safe2 = "";
        if (typeof node[k] === "number") {
          safe1 = readSlot(node, k);
          safe2 = wrap(node, k);
        }
        var raw = wrap(node, k);
        document.getElementById("safe").innerHTML = safe1 + safe2;
        document.getElementById("raw").innerHTML = raw;
      `, { typeDB: TDB, profile: true });
      assertEqual(t4.partial, false, 'nested requiredEntryDynIdx propagation test converges cleanly');
      assertEqual(t4.taintFlows.length, 1, 'unguarded wrap(node, k) must not replay cached guarded summary');
      const wSpot4 = t4.stats.hotspots.find(h => h.name === 'wrap');
      assert(wSpot4 && wSpot4.missReasons.dynIdxBypass >= 1,
        'wrap must inherit requiredEntryDynIdx from cached readSlot hit and reject unguarded replay');

      // Unhit entry dynIdx witness: `readOther(el, k)` reads a different field
      // on `el` (`el.tag`) and never looks up `el[k]`. When called repeatedly
      // under a `typeof el[k] === "number"` guard (which seeds an entry dynIdx
      // key on `el`), the first call records `unhitEntryDynIdx` and subsequent
      // calls hit the cached summary even though `readOther` touched `el`.
      const t5 = await analyze(`
        function readOther(el, k) { return el.tag; }
        var node = {};
        node[window.k1] = 42;
        node[window.k2] = location.hash;
        node.tag = "ok";
        var k = window.k;
        var out = "";
        if (typeof node[k] === "number") {
          out = readOther(node, k) + readOther(node, k);
        }
        document.getElementById("out").innerHTML = out;
      `, { typeDB: TDB, profile: true });
      assertEqual(t5.partial, false, 'unhitEntryDynIdx test converges cleanly');
      assertEqual(t5.taintFlows.length, 0, 'readOther returns untainted tag');
      const oSpot5 = t5.stats.hotspots.find(h => h.name === 'readOther');
      assert(oSpot5 && oSpot5.summaryHits >= 1 && !oSpot5.missReasons.dynIdxBypass,
        'readOther must reuse summary via unhitEntryDynIdx witness with zero dynIdxBypass misses, got ' +
        JSON.stringify(oSpot5 && { hits: oSpot5.summaryHits, mr: oSpot5.missReasons }));
    },
  },
  {
    name: 'interproc resumable slicing: nested synchronous callees paused under callback slicing resume in place instead of restarting from block 0',
    fn: async () => {
      // Build a multi-step nested callee (`outer -> mid -> deepWork`) inside
      // callback 1 alongside many fast sibling callbacks under a tight
      // `worklistSteps` budget so Tier-3 callback slicing pauses mid-`deepWork`.
      // With resumable nested WorklistSessions, `deepWork` finishes cleanly
      // without burning repeated cold restarts, populates its summary cache,
      // and preserves exact taint flow detection.
      const branchChain = [];
      for (let i = 0; i < 40; i++) {
        branchChain.push('if (k === ' + i + ') acc = acc + "p' + i + '";');
      }
      const sibCbs = [];
      for (let i = 0; i < 12; i++) {
        sibCbs.push('document.addEventListener("click", function() { var z = ' + i + '; return z; });');
      }
      const code = [
        'function deepWork(k, payload) {',
        '  var acc = payload;',
        '  ' + branchChain.join('\n  '),
        '  return acc;',
        '}',
        'function mid(k, payload) { return deepWork(k, payload); }',
        'function outer(k, payload) { return mid(k, payload); }',
        'document.addEventListener("click", function() {',
        '  var r1 = outer(window.k, location.hash);',
        '  var r2 = outer(window.k, location.hash);',
        '  document.getElementById("out").innerHTML = r1 + r2;',
        '});',
        sibCbs.join('\n'),
      ].join('\n');
      const t = await analyze(code, {
        typeDB: TDB,
        budget: { worklistSteps: 600 },
        profile: true,
      });
      assertEqual(t.partial, false, 'resumable nested slicing must converge within tight step budget');
      assertEqual(t.taintFlows.length, 1, 'resumed nested call must preserve exact innerHTML taint flow');
      const deepSpot = t.stats.hotspots.find(h => h.name === 'deepWork');
      assert(deepSpot && deepSpot.steps <= 560,
        'deepWork must resume in place instead of restarting cold across slices, got steps=' +
        (deepSpot && deepSpot.steps) + ' miss=' + JSON.stringify(deepSpot && deepSpot.missReasons));
      const outerSpot = t.stats.hotspots.find(h => h.name === 'outer');
      assert(outerSpot && outerSpot.summaryHits >= 1,
        'outer must populate and reuse summary cache after resuming');
    },
  },
  {
    name: 'interproc resumable slicing: survives own Slice-1 epoch advances, sibling mutCount bumps, param vid canonicalization, and sibling block variants',
    fn: async () => {
      // Combine all three real-world framework conditions that previously broke
      // nested WorklistSession resumption:
      //  1. `deepWork` itself advances `jobInvalidated` (`document.cookie`) during Slice 1
      //     (previously rejected by `incomingResume.baseEpochKey === baseEpochKey`),
      //  2. sibling callbacks write object properties between slices, bumping `ctx.epochs.mutCount`
      //     (previously rejected by `incomingResume.pausedMutCount === curMut`),
      //  3. `outer` passes an opaque object arg that mints a param `vid` (so `calleeInit.heap`
      //     diverges from `state.heap` via `remapValIdInHeapKeys`) AND splits a sibling block
      //     variant before calling `mid` (testing `callerPreHeapTrie` + preserved `curSeq`).
      const branchChain = [];
      for (let i = 0; i < 40; i++) {
        branchChain.push('if (k === ' + i + ') acc = acc + "p' + i + '";');
      }
      const sibCbs = [];
      for (let i = 0; i < 12; i++) {
        sibCbs.push('document.addEventListener("click", function() { var o = { a: 1 }; o[window.sk] = ' + i + '; return o; });');
      }
      const code = [
        'function deepWork(k, payload, box) {',
        '  document.cookie = "k=1";',
        '  var acc = payload + box.tag;',
        '  ' + branchChain.join('\n  '),
        '  return acc;',
        '}',
        'function mid(k, payload, box) { return deepWork(k, payload, box); }',
        'function outer(k, payload, box) {',
        '  var prefix = window.flag ? "a" : "b";',
        '  return prefix + mid(k, payload, box);',
        '}',
        'document.addEventListener("click", function() {',
        '  var b = { tag: window.tag || "" };',
        '  var r1 = outer(window.k, location.hash, b);',
        '  document.getElementById("out").innerHTML = r1;',
        '});',
        sibCbs.join('\n'),
      ].join('\n');
      const t = await analyze(code, {
        typeDB: TDB,
        budget: { worklistSteps: 1200 },
        profile: true,
      });
      assertEqual(t.partial, false, 'resumable nested slicing under epoch+mutCount+vid+variants must converge');
      assertEqual(t.taintFlows.length, 1, 'resumed nested call must preserve exact innerHTML taint flow');
      const deepSpot = t.stats.hotspots.find(h => h.name === 'deepWork');
      assert(deepSpot && deepSpot.steps <= 1120,
        'deepWork must resume in place across slices instead of cold restarting, got steps=' +
        (deepSpot && deepSpot.steps) + ' miss=' + JSON.stringify(deepSpot && deepSpot.missReasons));
    },
  },
  {
    name: 'interproc exit-split summaries: per-bucket envSnapshot enables caching instead of split:envSnapshot skips while preserving branch closure precision',
    fn: async () => {
      // Mirrors ReactDOM's `vc` pattern: a helper with discriminated exit
      // variants that creates an escaping closure capturing local bindings
      // (`freshEnvSnapshot`) on one branch and returns a fast-path value on
      // the other. Repeated calls must hit the cached split summary with
      // zero `split:envSnapshot` store skips and preserve exact branch taint.
      const t = await analyze(`
        function makeOrSkip(flag, payload) {
          var captured = "safe";
          if (flag) {
            captured = payload;
            return { ok: true, read: function() { return captured; } };
          }
          return { ok: false, read: null };
        }
        var res1 = null;
        var res2 = null;
        for (var i = 0; i < 2; i++) {
          var r = makeOrSkip(window.cond, location.hash);
          if (r.ok) {
            res1 = r.read();
          } else {
            res2 = "clean";
          }
        }
        document.getElementById("a").innerHTML = res1;
        document.getElementById("b").innerHTML = res2;
      `, { typeDB: TDB, profile: true });
      assertEqual(t.partial, false, 'exit-split envSnapshot test converges cleanly');
      assertEqual(t.taintFlows.length, 1, 'only the escaping closure branch must taint sink #a');
      const mSpot = t.stats.hotspots.find(h => h.name === 'makeOrSkip');
      assert(mSpot && !mSpot.storeSkips['split:envSnapshot'],
        'makeOrSkip must not skip storing with split:envSnapshot, got skips=' +
        JSON.stringify(mSpot && mSpot.storeSkips));
      assert(mSpot && mSpot.summaryHits >= 1,
        'makeOrSkip must reuse cached exit-split summary with per-bucket envSnapshot, got ' +
        JSON.stringify(mSpot && { hits: mSpot.summaryHits, miss: mSpot.summaryMisses, mr: mSpot.missReasons }));
    },
  },
  {
    name: 'interproc field-scoped dom:__attrsDirty: unrelated attr writes preserve summary cache hits while relevant attr writes invalidate soundly',
    fn: async () => {
      const html = [
        '<!doctype html><html><body>',
        '<div id="box" data-role="panel"></div>',
        '<div id="other"></div>',
        '<script>',
        'function checkWidget(payload) {',
        '  var el = document.querySelector("[data-widget]");',
        '  if (el) document.getElementById("other").innerHTML = payload;',
        '  return document.getElementById("box").getAttribute("data-role");',
        '}',
        'var r1 = checkWidget("safe1");',
        'document.getElementById("other").setAttribute("title", "hello");',
        'var r2 = checkWidget("safe1");',
        'document.getElementById("other").setAttribute("data-widget", "1");',
        'var r3 = checkWidget(location.hash);',
        '</script></body></html>',
      ].join('\n');
      const t = await analyze({ 'index.html': html }, { typeDB: TDB, profile: true });
      assertEqual(t.partial, false, 'field-scoped dom:__attrsDirty test must converge');
      assertEqual(t.taintFlows.length, 1,
        'relevant data-widget mutation must invalidate cached empty query and detect innerHTML taint flow');
      const spot = t.stats.hotspots.find(h => h.name === 'checkWidget');
      assert(spot && spot.summaryHits >= 1,
        'unrelated title attr write on #other must NOT bust checkWidget summary cache, got ' +
        JSON.stringify(spot && { hits: spot.summaryHits, miss: spot.summaryMisses, mr: spot.missReasons }));
    },
  },
  {
    name: 'interproc resumable slicing: sibling callback registrations do not abort nested resumes and same-fn.id peers defer until summary cache warms',
    fn: async () => {
      // Mirrors Angular's `F57:Ee` + multi-listener pattern:
      // 1) `heavyWork` registers a callback early in Slice 1, then gets sliced.
      // 2) Distinct sibling `fastSibling` ALSO registers a callback (`registeredCallbacks.length` grows).
      // 3) On resume, `heavyWork` must resume in place (NOT cold-restart from block 0).
      // 4) Duplicate `heavyHandler` registrations (same `cb.fn.id`) defer until the first completes.
      const t = await analyze(`
        function innerSink(v) {
          document.getElementById("out").innerHTML = v;
        }
        function heavyWork(seed) {
          window.addEventListener("custom1", function() { return 1; });
          var acc = seed;
          for (var i = 0; i < 40; i++) {
            acc = acc + "";
          }
          return acc;
        }
        function heavyHandler() {
          var v = heavyWork(location.hash);
          innerSink(v);
        }
        function fastSibling() {
          window.addEventListener("custom2", function() { return 2; });
        }
        window.addEventListener("click", heavyHandler);
        window.addEventListener("keydown", heavyHandler);
        window.addEventListener("keyup", heavyHandler);
        window.addEventListener("focus", fastSibling);
      `, {
        typeDB: TDB,
        budget: { worklistSteps: 1400 },
        profile: true,
      });
      assertEqual(t.partial, false, 'interleaved callback registration + same-fn.id peers must converge within step budget');
      assertEqual(t.taintFlows.length, 1, 'resumed heavyHandler must preserve innerHTML taint flow');
      const hwSpot = t.stats.hotspots.find(h => h.name === 'heavyWork');
      assert(hwSpot && hwSpot.calls <= 3 && hwSpot.steps <= 450,
        'heavyWork must resume in place across sibling callback registrations instead of restarting cold, got ' +
        JSON.stringify(hwSpot && { calls: hwSpot.calls, steps: hwSpot.steps, hits: hwSpot.summaryHits, miss: hwSpot.summaryMisses }));
    },
  },
  {
    name: 'interproc field-scoped global/DOM reads: unrelated window and DOM cell writes preserve summary cache hits while relevant writes invalidate soundly',
    fn: async () => {
      const t = await analyze(`
        window.cfg = "safe";
        var box = document.getElementById("box");
        box.tag = "ok";
        function readCfg(el) {
          var v = window.cfg;
          var h = el.tag;
          return v + ":" + h;
        }
        var r1 = readCfg(box);
        window.unrelatedGlobal = "noise";
        box.unrelatedProp = "noise";
        var r2 = readCfg(box);
        window.cfg = location.hash;
        var r3 = readCfg(box);
        document.getElementById("safe").innerHTML = r2;
        document.getElementById("vuln").innerHTML = r3;
      `, { typeDB: TDB, profile: true });
      assertEqual(t.partial, false, 'field-scoped global/DOM read test must converge');
      assertEqual(t.taintFlows.length, 1,
        'only r3 after window.cfg mutation must taint #vuln; r2 must stay clean');
      const spot = t.stats.hotspots.find(h => h.name === 'readCfg');
      assert(spot && spot.summaryHits >= 1,
        'unrelated writes to window and DOM element must NOT bust readCfg summary cache, got ' +
        JSON.stringify(spot && { hits: spot.summaryHits, miss: spot.summaryMisses, mr: spot.missReasons, hcd: spot.sampleHeapCellDiff }));
    },
  },
  {
    name: 'interproc auxMeta filtering: unread hasNonWritable and domSubtreeHtml preserve summary hits while subtree readers invalidate soundly',
    fn: async () => {
      const t = await analyze(`
        function holder() {}
        holder.guid = "safe";
        var box = document.createElement("div");
        box.tag = "ok";
        function readMetaFree(fn, el) {
          return fn.guid + ":" + el.tag;
        }
        function hasImg(el, payload) {
          var imgs = el.getElementsByTagName("img");
          if (imgs.length > 0) document.getElementById("vuln").innerHTML = payload;
        }
        var a1 = readMetaFree(holder, box);
        hasImg(box, "safe");
        Object.defineProperty(holder, "lockedProp", { value: 1, writable: false });
        box.innerHTML = "<img src=x>";
        var a2 = readMetaFree(holder, box);
        hasImg(box, location.hash);
        document.getElementById("safe").innerHTML = a2;
      `, { typeDB: TDB, profile: true });
      assertEqual(t.partial, false, 'auxMeta filtering test must converge');
      assertEqual(t.taintFlows.length, 1,
        'domSubtreeHtml mutation must invalidate hasImg (flagging #vuln) while a2 stays clean');
      const rSpot = t.stats.hotspots.find(h => h.name === 'readMetaFree');
      assert(rSpot && rSpot.summaryHits >= 1,
        'unread hasNonWritable and domSubtreeHtml mutations must NOT bust readMetaFree cache, got ' +
        JSON.stringify(rSpot && { hits: rSpot.summaryHits, miss: rSpot.summaryMisses, mr: rSpot.missReasons, hcd: rSpot.sampleHeapCellDiff }));
    },
  },
  {
    name: 'interproc query-scoped dom:__untracked_writes__ caching: disjoint numeric/prop writes preserve hits while matching writes invalidate soundly and uwWriteDelta replays monotonically',
    fn: async () => {
      const t = await analyze(`
        function readTag(el) {
          return el.customTag;
        }
        function writeFoo(el, v) {
          el.fooBucket = v;
        }
        var n1 = document.body.firstChild;
        var n2 = document.body.lastChild;
        var idx = Math.floor(Math.random() * 10);
        n1.keepAlive = location.hash;
        var r1 = readTag(n1);
        writeFoo(n1, "safe1");
        // Disjoint writes into dom:__untracked_writes__ (numeric \\0n and distinct prop \\0e:otherProp)
        n2[idx] = "numNoise";
        n2.otherProp = "otherNoise";
        var r2 = readTag(n1);
        writeFoo(n1, "safe1");
        // Keep-alive tainted bucket must survive writeFoo summary replay intact
        document.getElementById("kept").innerHTML = n2.keepAlive;
        // Now perform a matching write to customTag: must invalidate readTag summary!
        n2.customTag = location.hash;
        var r3 = readTag(n1);
        document.getElementById("safe").innerHTML = r2;
        document.getElementById("vuln").innerHTML = r3;
      `, { typeDB: TDB, profile: true });
      assertEqual(t.partial, false, 'query-scoped untracked-write test must converge');
      const sinks = t.taintFlows.map(f => f.sink && f.sink.prop);
      assertEqual(t.taintFlows.length, 2,
        'exact 2 flows (#kept surviving uwWriteDelta replay and #vuln after invalidating readTag, with #safe clean), got ' + t.taintFlows.length + ' (' + JSON.stringify(sinks) + ')');
      const rSpot = t.stats.hotspots.find(h => h.name === 'readTag');
      assert(rSpot && rSpot.summaryHits >= 1,
        'disjoint numeric/prop untracked writes must NOT bust readTag summary cache, got ' +
        JSON.stringify(rSpot && { hits: rSpot.summaryHits, miss: rSpot.summaryMisses, mr: rSpot.missReasons, hcd: rSpot.sampleHeapCellDiff }));
      const wSpot = t.stats.hotspots.find(h => h.name === 'writeFoo');
      assert(wSpot && wSpot.summaryHits >= 1,
        'disjoint untracked writes must NOT bust writeFoo summary cache, got ' +
        JSON.stringify(wSpot && { hits: wSpot.summaryHits, miss: wSpot.summaryMisses, mr: wSpot.missReasons, hcd: wSpot.sampleHeapCellDiff }));
    },
  },
  {
    name: 'domain V.OBJECT join/disjunct drops stale refinedProps when merging with unrefined same-objId ref',
    fn: async () => {
      const D = require('../src/domain.js');
      const base = D.objectRef('O:test:1', 'Object', null);
      const refined = Object.freeze(Object.assign({}, base, {
        refinedProps: Object.freeze({ x: D.concrete('safe', 'string', null) }),
      }));
      const joined = D.join(refined, base);
      assert(!joined.refinedProps, 'join(refined, unrefined) must drop refinedProps instead of fast-returning refined');
      const dedup = D.disjunct([refined, base]);
      assert(!dedup.refinedProps, 'disjunct([refined, unrefined]) must drop refinedProps instead of fast-returning refined');
    },
  },
  {
    name: 'interproc converged intermediate SCC passCache promotion: promotes mid(x, true) with head transitive read-set closure and invalidates soundly on head-read mutation',
    fn: async () => {
      const t = await analyze(`
        window.cfg = { out: "safe" };
        (function() {
          function head(s) {
            var v = window.cfg.out;
            if (Math.random() > 0.5) return v;
            return mid(s, true);
          }
          function mid(s, parseOnly) {
            if (!parseOnly) return "nope";
            return head(s);
          }
          window.runHead = head;
          window.runMid = mid;
        })();
        var a1 = window.runHead("sel");
        window.unrelatedNoise = 123;
        // mid("sel", true) was promoted from head's converged passCache -> must hit cache!
        var a2 = window.runMid("sel", true);
        // Mutating cfg.out (read ONLY by head, NOT by mid!) must invalidate promoted mid summary!
        window.cfg.out = location.hash;
        var a3 = window.runMid("sel", true);
        document.getElementById("safe").innerHTML = a2;
        document.getElementById("vuln").innerHTML = a3;
      `, { typeDB: TDB, profile: true });
      assertEqual(t.partial, false, 'intermediate SCC promotion test must converge');
      assertEqual(t.taintFlows.length, 1,
        'only a3 after mutating head-read cfg.out must taint #vuln; a2 must stay clean, got ' + t.taintFlows.length);
      const midSpot = t.stats.hotspots.find(h => h.name === 'mid');
      assert(midSpot && midSpot.summaryHits >= 1,
        'promoted intermediate SCC entry mid("sel", true) must hit _summaryCache after head exits, got ' +
        JSON.stringify(midSpot && { hits: midSpot.summaryHits, miss: midSpot.summaryMisses, mr: midSpot.missReasons, hk: midSpot.hitKinds }));
    },
  },
  {
    name: 'interproc boolean-flag recursion soundness: f(x, false) -> f(x, true) executes sink under isRaw=true',
    fn: async () => {
      const t = await analyze(`
        function render(x, isRaw) {
          if (isRaw) {
            document.getElementById("vuln").innerHTML = x;
            return;
          }
          render(x, true);
        }
        render(location.hash, false);
      `, { typeDB: TDB });
      assertEqual(t.partial, false, 'boolean-flag recursion must converge');
      assertEqual(t.taintFlows.length, 1, 'render(x, true) must reach innerHTML sink soundly');
    },
  },
  {
    name: 'interproc full-cell readSnapAuxMasks: ignores unread hasNonWritable and domSubtreeHtml mutations while invalidating soundly when read',
    fn: async () => {
      // 1. Full-cell reads that do NOT read domSubtreeHtml or hasNonWritable hit the cache
      //    across those aux-meta mutations, while a callee that DOES read domSubtreeHtml
      //    invalidates soundly.
      const t1 = await analyze(`
        (function() {
          var box = document.createElement("div");
          function readBoxKeys(el) {
            return Object.keys(el).length;
          }
          function hasArticle(el) {
            return el.getElementsByTagName("article").length > 0;
          }
          var k1 = readBoxKeys(box);
          var h1 = hasArticle(box);
          if (h1) document.getElementById("dead").innerHTML = location.hash;
          box.appendChild(document.createElement("article"));
          var k2 = readBoxKeys(box);
          var h2 = hasArticle(box);
          if (h2) document.getElementById("live").innerHTML = location.hash;

          function cb() {}
          function readFnKeys(fn) {
            return Object.getOwnPropertyNames(fn).length;
          }
          var p1 = readFnKeys(cb);
          Object.defineProperty(cb, "name", { value: "cb", writable: false });
          var p2 = readFnKeys(cb);
        })();
      `, { typeDB: TDB, profile: true });
      assertEqual(t1.partial, false, 'readSnapAuxMasks test must converge');
      assertEqual(t1.taintFlows.length, 1, 'hasArticle(box) must invalidate when domSubtreeHtml changes to include <article>, keeping #dead pruned and #live tainted');
      const boxSpot = t1.stats.hotspots.find(h => h.name === 'readBoxKeys');
      assert(boxSpot && boxSpot.summaryHits >= 1,
        'readBoxKeys(box) must hit summary cache despite appendChild mutating domSubtreeHtml, got ' +
        JSON.stringify(boxSpot && { hits: boxSpot.summaryHits, miss: boxSpot.summaryMisses, mr: boxSpot.missReasons, hcd: boxSpot.sampleHeapCellDiff }));
      const fnSpot = t1.stats.hotspots.find(h => h.name === 'readFnKeys');
      assert(fnSpot && fnSpot.summaryHits >= 1,
        'readFnKeys(cb) must hit summary cache despite defineProperty mutating meta.hasNonWritable, got ' +
        JSON.stringify(fnSpot && { hits: fnSpot.summaryHits, miss: fnSpot.summaryMisses, mr: fnSpot.missReasons, hcd: fnSpot.sampleHeapCellDiff }));

      // 2. Soundness: callee reading hasNonWritable via dynIdx prototype check must invalidate when hasNonWritable is set.
      const t2 = await analyze(`
        (function() {
          var proto = {};
          function writeChild(k) {
            var child = {};
            Object.setPrototypeOf(child, proto);
            child[k] = "clean";
            return child[k];
          }
          var k1 = location.search;
          if (k1 === "__proto__") return;
          var v1 = writeChild(k1);
          if (v1 !== "clean") document.getElementById("dead2").innerHTML = location.hash;
          // Inherited non-writable property on proto causes sloppy child[k] = "clean" to fail silently,
          // leaving proto[k] (location.hash) readable!
          Object.defineProperty(proto, k1, { value: location.hash, writable: false });
          var v2 = writeChild(k1);
          document.getElementById("live2").innerHTML = v2;
        })();
      `, { typeDB: TDB });
      assertEqual(t2.partial, false, 'hasNonWritable soundness test must converge');
      assertEqual(t2.taintFlows.length, 1, 'writeChild must invalidate after prototype defineProperty non-writable and report tainted v2 at #live2');

      // 3. Direct domain contract for cellCacheFingerprint / cellsEquivalentForCache auxMetaMask.
      const D = require('../src/domain.js');
      const baseCell = Object.freeze({ kind: 'Object', fields: Object.freeze({ a: D.concrete(1, 'number', null) }) });
      const nwCell = Object.freeze({
        kind: 'Object',
        fields: baseCell.fields,
        meta: Object.freeze({ hasNonWritable: D.concrete(true, 'boolean', null) }),
      });
      assertEqual(D.cellsEquivalentForCache(baseCell, nwCell, 0), true, 'mask=0 must treat unread hasNonWritable as equivalent');
      assertEqual(D.cellCacheFingerprint(baseCell, 0), D.cellCacheFingerprint(nwCell, 0), 'mask=0 fingerprints must match across hasNonWritable');
      assertEqual(D.cellsEquivalentForCache(baseCell, nwCell, D.AUX_META_HAS_NON_WRITABLE), false, 'AUX_META_HAS_NON_WRITABLE must distinguish hasNonWritable');
      assertEqual(D.cellsEquivalentForCache(baseCell, nwCell), false, 'default AUX_META_ALL must distinguish hasNonWritable');
    },
  },
  {
    name: 'interproc join-only dom:__untracked_writes__ write deltas: same-bucket cache hits with zero pre-cell taint leak and sound subsumed-write replay',
    fn: async () => {
      const t = await analyze(`
        (function() {
          var kA = "expA_" + Math.random();
          var kB = "expB_" + Math.random();
          function writeSafe(o) {
            o[kA] = "clean";
          }
          function writeTainted(o, v) {
            o[kB] = v;
          }
          var obj = window.navigator;
          var src = location.hash;
          if (Math.random() > 0.5) {
            // Pre-populate BOTH buckets with src before caching summaries:
            // - writeSafe writes "clean" into already-tainted kA (must NOT leak pre-cell taint into delta!)
            // - writeTainted writes src into already-tainted kB (subsumed write: must STILL replay!)
            obj[kA] = src;
            obj[kB] = src;
            writeSafe(obj);
            writeTainted(obj, src);
            // Second same-bucket call on writeSafe must hit summary cache with 0 heapCellDiff misses.
            writeSafe(obj);
          } else {
            // Clean branch where neither kA nor kB exists yet in dom:__untracked_writes__.
            writeSafe(obj);
            document.getElementById("safe").innerHTML = obj[kA];
            writeTainted(obj, src);
            document.getElementById("vuln").innerHTML = obj[kB];
          }
        })();
      `, { typeDB: TDB, profile: true });
      assertEqual(t.partial, false, 'join-only uwWrites test must converge');
      assertEqual(t.taintFlows.length, 1,
        'only #vuln (obj[kB]) must be tainted; #safe (obj[kA]) must NOT leak branch-A pre-cell taint, got ' + t.taintFlows.length);
      const safeSpot = t.stats.hotspots.find(h => h.name === 'writeSafe');
      assert(safeSpot && safeSpot.summaryHits >= 2 && !(safeSpot.missReasons && safeSpot.missReasons.heapCellDiff),
        'writeSafe must hit summary cache across same-bucket writes and clean/polluted branches with 0 heapCellDiff, got ' +
        JSON.stringify(safeSpot && { hits: safeSpot.summaryHits, miss: safeSpot.summaryMisses, mr: safeSpot.missReasons, hcd: safeSpot.sampleHeapCellDiff }));
      const taintSpot = t.stats.hotspots.find(h => h.name === 'writeTainted');
      assert(taintSpot && taintSpot.summaryHits >= 1 && !(taintSpot.missReasons && taintSpot.missReasons.heapCellDiff),
        'writeTainted must hit cached subsumed-write summary in else branch and still replay tainted kB, got ' +
        JSON.stringify(taintSpot && { hits: taintSpot.summaryHits, miss: taintSpot.summaryMisses, mr: taintSpot.missReasons, hcd: taintSpot.sampleHeapCellDiff }));
    },
  },
  {
    name: 'interproc fresh-before-read allocations via deadGcObjIds and freshRecencyJoinDelta: cache hits across dead/live cells with sound taint preservation',
    fn: async () => {
      // Part 1: Non-MRAB constructor allocation (`new Box(...)`): once observed
      // dead-garbage (n=1), its dead-GC summary omits the cell from readSnap and
      // hits across distinct dead cells (n=2, even after mutating the dead cell)
      // while soundly rejecting via deadGcDiff when live (n=4).
      const t = await analyze(`
        (function() {
          window.savedBox = null;
          window.otherRef = null;
          function Box(val) { this.val = val; }
          var svc = {
            prefix: "p:",
            makeAndSave: function makeAndSave(v) {
              var tmp = new Box(this.prefix + v);
              if (Math.random() > 0.5) tmp.extra = 1;
              var k = Math.random() > 0.5 ? "val" : "val";
              var rv = tmp[k];
              window.savedBox = tmp;
              return rv;
            },
          };
          function clearBox(mutate) {
            if (mutate) window.savedBox.extra = 999;
            window.savedBox = null;
          }
          function run(n) {
            var v = (n === 3) ? location.hash : "safe";
            if (n === 1) {
              clearBox(false);
            }
            if (n === 2) {
              clearBox(true);
            }
            if (n === 4) {
              window.otherRef = window.savedBox;
              window.savedBox = null;
            }
            var r = svc.makeAndSave(v);
            if (n === 2) document.getElementById("safe").innerHTML = r;
            if (n === 4) document.getElementById("vuln").innerHTML = window.otherRef.val;
          }
          [0, 1, 2, 3, 4].forEach(run);
        })();
      `, { typeDB: TDB, profile: true });
      assertEqual(t.partial, false, 'fresh-alloc deadGcObjIds test must converge');
      assertEqual(t.taintFlows.length, 1,
        'n=2 #safe must stay clean while n=4 must reject deadGc cache hit and preserve tainted window.otherRef.val at #vuln, got ' + t.taintFlows.length);
      const mSpot = t.stats.hotspots.find(h => h.name === 'makeAndSave');
      assert(mSpot && mSpot.summaryHits >= 1 && mSpot.missReasons && mSpot.missReasons.deadGcDiff >= 1,
        'makeAndSave (constructor) must hit proven-dead summary on n=2 across mutated dead cell and reject via deadGcDiff on live n=4, got ' +
        JSON.stringify(mSpot && { hits: mSpot.summaryHits, miss: mSpot.summaryMisses, mr: mSpot.missReasons, hk: mSpot.hitKinds, hcd: mSpot.sampleHeapCellDiff }));

      // Part 1b: MRAB-eligible plain literal allocation (`{ val: ... }`) promotes
      // Call #1 via buildFreshRecencyJoinDelta so n=1, n=2, and n=4 all hit in O(1)
      // (weak-joining into live n=3's tainted cell on n=4 while keeping n=2 clean).
      const tFresh = await analyze(`
        (function() {
          window.savedBox = null;
          window.otherRef = null;
          var svc = {
            prefix: "p:",
            makeAndSaveLit: function makeAndSaveLit(v) {
              var tmp = { val: this.prefix + v };
              if (Math.random() > 0.5) tmp.extra = 1;
              var k = Math.random() > 0.5 ? "val" : "val";
              var rv = tmp[k];
              window.savedBox = tmp;
              return rv;
            },
          };
          function clearBox(mutate) {
            if (mutate) window.savedBox.extra = 999;
            window.savedBox = null;
          }
          function run(n) {
            var v = (n === 3) ? location.hash : "safe";
            if (n === 1) clearBox(false);
            if (n === 2) clearBox(true);
            if (n === 4) { window.otherRef = window.savedBox; window.savedBox = null; }
            var r = svc.makeAndSaveLit(v);
            if (n === 2) document.getElementById("safe").innerHTML = r;
            if (n === 4) document.getElementById("vuln").innerHTML = window.otherRef.val;
          }
          [0, 1, 2, 3, 4].forEach(run);
        })();
      `, { typeDB: TDB, profile: true });
      assertEqual(tFresh.partial, false, 'freshRecencyJoinDelta literal test must converge');
      assertEqual(tFresh.taintFlows.length, 1,
        'freshRecencyJoinDelta must keep n=2 #safe clean and preserve tainted window.otherRef.val on n=4 #vuln, got ' + tFresh.taintFlows.length);
      const litSpot = tFresh.stats.hotspots.find(h => h.name === 'makeAndSaveLit');
      assert(litSpot && litSpot.summaryHits >= 3 && !(litSpot.missReasons && litSpot.missReasons.deadGcDiff),
        'makeAndSaveLit must reuse Call #1 freshRecencyJoinDelta across n=1, n=2, and n=4 with 0 deadGcDiff, got ' +
        JSON.stringify(litSpot && { hits: litSpot.summaryHits, miss: litSpot.summaryMisses, mr: litSpot.missReasons, hk: litSpot.hitKinds }));

      // Part 2: Escaping live allocations (like VNodes/Fibers kept live in
      // caller state) must NOT speculatively attach deadGcObjIds on Call #1;
      // Calls #2..#N hit the live-cell summary in O(1) with 0 deadGcDiff.
      const tLive = await analyze(`
        (function() {
          window.liveBox = null;
          var svc = {
            prefix: "el:",
            makeLive: function makeLive(tag) {
              var node = { tag: this.prefix + tag };
              if (Math.random() > 0.5) node.flag = true;
              var k = Math.random() > 0.5 ? "tag" : "tag";
              var out = node[k];
              window.liveBox = node;
              return out;
            },
          };
          function step(n) { window.seenN = n; return svc.makeLive("div"); }
          [0, 1, 2, 3, 4].forEach(step);
        })();
      `, { typeDB: TDB, profile: true });
      assertEqual(tLive.partial, false, 'live escaping allocation test must converge');
      const liveSpot = tLive.stats.hotspots.find(h => h.name === 'makeLive');
      assert(liveSpot && liveSpot.summaryHits >= 2 && !(liveSpot.missReasons && liveSpot.missReasons.deadGcDiff),
        'escaping live allocations must hit live-cell summary in O(1) with 0 deadGcDiff, got ' +
        JSON.stringify(liveSpot && { hits: liveSpot.summaryHits, miss: liveSpot.summaryMisses, mr: liveSpot.missReasons, hcd: liveSpot.sampleHeapCellDiff }));
    },
  },
  {
    name: 'interproc exit-splits: per-bucket exitDynIdx caches without split:evNotOk and replays per-branch dynIdx accurately',
    fn: async () => {
      const t = await analyze(`
        (function() {
          var key = "expando_" + window.expandoId;
          function ensureSlot(owner, k, payload) {
            var cur = owner[k];
            if (!cur) {
              owner[k] = payload;
              return true;
            }
            return false;
          }
          function run(el, payload, sinkId) {
            if (ensureSlot(el, key, payload)) {
              document.getElementById(sinkId).innerHTML = el[key];
            }
          }
          var cleanEl = {};
          cleanEl[window.initKey] = "seed";
          run(cleanEl, "safe", "out1");
          run(cleanEl, "safe", "out2");
          run(cleanEl, "safe", "out3");
          var dirtyEl = {};
          dirtyEl[window.initKey] = "seed";
          run(dirtyEl, location.hash, "out4");
        })();
      `, { typeDB: TDB, profile: true });
      assertEqual(t.partial, false, 'exit-split exitDynIdx test must converge');
      assertEqual(t.taintFlows.length, 1,
        'clean calls must stay untainted while tainted call must detect flow via replayed per-bucket exitDynIdx');
      const spot = t.stats.hotspots.find(h => h.name === 'ensureSlot');
      assert(spot && !(spot.storeSkips && spot.storeSkips['split:evNotOk']),
        'ensureSlot must not skip summary store with split:evNotOk, got: ' +
        JSON.stringify(spot && { hits: spot.summaryHits, miss: spot.summaryMisses, skips: spot.storeSkips }));
      assert(spot && spot.summaryHits >= 1,
        'repeat ensureSlot calls must hit cached split summary with per-bucket exitDynIdx, got: ' +
        JSON.stringify(spot && { hits: spot.summaryHits, miss: spot.summaryMisses, mr: spot.missReasons, skips: spot.storeSkips }));
    },
  },
  {
    name: 'interproc struct cache: field-granular reads across shapes, fluent mutator replay, and identity-comparison soundness',
    fn: async () => {
      // 1. Field-granular read-only struct cache: reading only `obj.kind` must hit
      //    across distinct objects with completely different unread properties.
      const t1 = await analyze(`
        function getKind(o) { return o.kind; }
        var a = { kind: "safe", extra1: location.hash };
        var b = { kind: "safe", extra2: 123, extra3: location.hash };
        var c = { kind: "safe", other: true };
        var d = { kind: location.hash, extra4: 0 };
        document.getElementById("clean").innerHTML = getKind(a) + getKind(b) + getKind(c);
        document.getElementById("vuln").innerHTML = getKind(d);
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t1.partial, false);
      assertEqual(t1.taintFlows.length, 1, 'only getKind(d) must taint #vuln while a/b/c stay clean');
      const gkSpot = t1.stats.hotspots.find(h => h.name === 'getKind');
      assert(gkSpot && gkSpot.hitKinds && gkSpot.hitKinds.struct >= 2,
        'getKind must hit field-granular struct cache across distinct unread shapes, got: ' +
        JSON.stringify(gkSpot && { hits: gkSpot.summaryHits, hk: gkSpot.hitKinds, mr: gkSpot.missReasons }));

      // 2. Alloc-free single-object fluent mutator (`this.val = v; return this;`):
      //    must hit struct cache across distinct receiver instances while keeping
      //    mutations and return identity isolated per instance.
      const t2 = await analyze(`
        var proto = {
          setVal: function setVal(v) {
            this.val = v;
            return this;
          }
        };
        var o1 = Object.create(proto); o1.tag = "a";
        var o2 = Object.create(proto); o2.tag = "b";
        var o3 = Object.create(proto); o3.tag = "c";
        var r1 = o1.setVal("clean");
        var r2 = o2.setVal("clean");
        var r3 = o3.setVal(location.hash);
        if (r1.tag !== "a" || r2.tag !== "b" || r3.tag !== "c" || r1 === r2) {
          document.getElementById("impossible").innerHTML = location.hash;
        }
        document.getElementById("safe").innerHTML = r1.val + r2.val + o1.val + o2.val;
        document.getElementById("vuln").innerHTML = r3.val;
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t2.partial, false);
      assertEqual(t2.taintFlows.length, 1, 'only r3.val must taint #vuln and receiver identity must stay exact');
      const svSpot = t2.stats.hotspots.find(h => h.name === 'setVal');
      assert(svSpot && svSpot.hitKinds && svSpot.hitKinds.struct >= 1,
        'fluent mutator setVal must hit struct cache across distinct instances, got: ' +
        JSON.stringify(svSpot && { hits: svSpot.summaryHits, hk: svSpot.hitKinds, mr: svSpot.missReasons }));

      // 3. Identity-comparison soundness: `isSpecial(normal)` followed by
      //    `isSpecial(special)` MUST NOT false-hit when `cfg.special` holds `special`.
      const t3 = await analyze(`
        var special = { tag: "x" };
        var normal = { tag: "x" };
        var cfg = { target: special };
        function isSpecial(x) { return x === cfg.target; }
        if (isSpecial(normal)) {
          document.getElementById("dead").innerHTML = location.hash;
        }
        if (isSpecial(special)) {
          document.getElementById("live").innerHTML = location.hash;
        }
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t3.partial, false);
      assertEqual(t3.taintFlows.length, 1,
        'isSpecial(special) must NOT false-hit struct summary cached for isSpecial(normal)');
    },
  },
  {
    name: 'interproc dynamic masking: masks unread this and unread closureCaptures without losing precision on read branches',
    fn: async () => {
      // 1. Dynamically unread `this`: when `useThis` is false, distinct `this`
      //    receivers hit the masked summary; when true, `this.secret` flows.
      const t1 = await analyze(`
        var api = {
          read: function read(useThis) {
            if (useThis) return this.secret;
            return "constant";
          }
        };
        var a = { secret: location.hash, read: api.read };
        var b = { secret: "clean", read: api.read };
        var c = { secret: location.hash, extra: 1, read: api.read };
        document.getElementById("safe").innerHTML = a.read(false) + b.read(false) + c.read(false);
        document.getElementById("vuln").innerHTML = a.read(true);
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t1.partial, false);
      assertEqual(t1.taintFlows.length, 1, 'a.read(true) must report flow while false calls stay clean');
      const rSpot = t1.stats.hotspots.find(h => h.name === 'read');
      assert(rSpot && rSpot.summaryHits >= 2,
        'read(false) across distinct receivers must hit masked summary, got: ' +
        JSON.stringify(rSpot && { hits: rSpot.summaryHits, hk: rSpot.hitKinds, mr: rSpot.missReasons }));

      // 2. Dynamically unread `closureCaptures`: closures from a factory with
      //    different captured `tag` values share the masked summary on the branch
      //    that ignores `tag`, while keeping taint exact on the branch that reads `tag`.
      const t2 = await analyze(`
        function makeHandler(secret, label) {
          return function handle(mode) {
            if (mode === "safe") return label;
            return secret;
          };
        }
        var h1 = makeHandler(location.hash, "ok");
        var h2 = makeHandler("other", "ok");
        var h3 = makeHandler(location.hash + "2", "ok");
        document.getElementById("safe").innerHTML = h1("safe") + h2("safe") + h3("safe");
        document.getElementById("vuln").innerHTML = h1("secret");
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t2.partial, false);
      assertEqual(t2.taintFlows.length, 1, 'only h1("secret") must taint #vuln while "safe" calls stay clean');
      const hSpot = t2.stats.hotspots.find(h => h.name === 'handle');
      assert(hSpot && hSpot.summaryHits >= 2 && hSpot.hitKinds && (hSpot.hitKinds.maskedPure || hSpot.hitKinds.maskedFp),
        'handle("safe") across distinct unread secret captures must hit masked summary, got: ' +
        JSON.stringify(hSpot && { hits: hSpot.summaryHits, hk: hSpot.hitKinds, mr: hSpot.missReasons }));
    },
  },
  {
    name: 'interproc forInKey-independent summary caching: reuses summaries when forInKey is unobserved and preserves per-key separation when observed',
    fn: async () => {
      // 1. Callee allocates via Object.create(null) (`oc` tag does not read
      //    activeForInKey) and returns a fresh object: repeated calls across
      //    distinct for..in keys hit the NoFk site summary with 0 forInKeyDiff.
      const t1 = await analyze(`
        var cfg = { a: 1, b: 1, c: 1, d: 1, e: 1, f: 1 };
        function makeNullBox(v) {
          var o = Object.create(null);
          o.val = v;
          return o;
        }
        var last = null;
        for (var k in cfg) {
          last = makeNullBox(cfg[k]);
        }
        if (last.val === 2) document.body.innerHTML = location.hash;
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t1.partial, false);
      assertEqual(t1.taintFlows.length, 0);
      const mSpot = t1.stats.hotspots.find(h => h.name === 'makeNullBox');
      assert(mSpot && mSpot.summaryHits >= 3 && !(mSpot.missReasons && mSpot.missReasons.forInKeyDiff),
        'makeNullBox must hit across for..in keys with 0 forInKeyDiff, got: ' +
        JSON.stringify(mSpot && { calls: mSpot.calls, hits: mSpot.summaryHits, mr: mSpot.missReasons, hk: mSpot.hitKinds }));

      // 2. Callee allocates an object literal (`a` tag reads activeForInKey):
      //    each for..in key gets its own #k: cell so taint on one entry does
      //    not leak into a clean sibling entry.
      const t2 = await analyze(`
        var src = { a: 1, b: 1 };
        var dst = {};
        function makeBox() { return { v: "clean" }; }
        for (var k in src) {
          dst[k] = makeBox();
        }
        dst.a.v = location.hash;
        document.getElementById("safe").innerHTML = dst.b.v;
        document.getElementById("vuln").innerHTML = dst.a.v;
      `, { typeDB: TDB, z3: false });
      assertEqual(t2.partial, false);
      assertEqual(t2.taintFlows.length, 1,
        'for..in-allocated object literals must stay separated per key (only dst.a.v tainted)');
    },
  },
  {
    name: 'interproc AUX_META_IS_SUMMARY: read-only callees reuse summaries across isSummary transitions while mutators preserve weak-write soundness',
    fn: async () => {
      // 1. Read-only callee reading a field of a cell whose `isSummary` flips
      //    from false (first allocation) to true (loop re-allocation) hits the
      //    cached summary without a `heapCellDiff` miss.
      const t1 = await analyze(`
        function readTag(o) { return o.tag; }
        var out = "";
        for (var i = 0; i < 4; i++) {
          var box = { tag: "ok" };
          out = readTag(box);
        }
        if (out !== "ok") document.body.innerHTML = location.hash;
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t1.partial, false);
      assertEqual(t1.taintFlows.length, 0);
      const rSpot = t1.stats.hotspots.find(h => h.name === 'readTag');
      assert(rSpot && rSpot.summaryHits >= 2 && !(rSpot.missReasons && rSpot.missReasons.heapCellDiff),
        'readTag must reuse cached summary across isSummary transition without heapCellDiff, got: ' +
        JSON.stringify(rSpot && { calls: rSpot.calls, hits: rSpot.summaryHits, mr: rSpot.missReasons, hcd: rSpot.sampleHeapCellDiff }));

      // 2. Soundness control: a mutator (`o.v = "safe"`) MUST NOT reuse a
      //    non-summary strong-write summary when `o` later becomes a summary
      //    cell — the tainted prior value on another instance sharing the
      //    summary cell must remain reachable.
      const t2 = await analyze(`
        function resetV(o) { o.v = "safe"; }
        var first = null;
        var cur = null;
        for (var i = 0; i < 3; i++) {
          cur = { v: i === 0 ? location.hash : "init" };
          if (i === 0) first = cur;
          if (i === 2) resetV(cur);
        }
        document.body.innerHTML = first.v;
      `, { typeDB: TDB, z3: false });
      assertEqual(t2.partial, false);
      assertEqual(t2.taintFlows.length, 1,
        'resetV on a summary cell must perform a weak write and keep first.v tainted');
    },
  },
  {
    name: 'interproc obs-only ancestor recursion promotion: promotes inner converged SCC entries with obsReplayList and preserves taint precision',
    fn: async () => {
      const t = await analyze(`
        function outer(mode, val, n) {
          if (n <= 0) return val;
          if (mode === "leaf") return "ok:" + val;
          var a = innerA(val, 2);
          var b = innerB(val, 1);
          return outer("leaf", a + b, n - 1);
        }
        function innerA(v, k) {
          if (k <= 0) return outer("leaf", v, 1);
          return innerB(v, k - 1);
        }
        function innerB(v, k) {
          if (k <= 0) return innerA(v, 0);
          return innerA(v, k - 1);
        }
        var clean = outer("go", "safe", 2);
        var dirty = outer("go", location.hash, 2);
        document.getElementById("safe").innerHTML = clean;
        document.getElementById("vuln").innerHTML = dirty;
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t.partial, false, 'nested obs-only recursion must converge cleanly');
      assertEqual(t.taintFlows.length, 1,
        'only dirty outer() call must taint #vuln while clean call stays untainted');
      const bSpot = t.stats.hotspots.find(h => h.name === 'innerB');
      assert(bSpot && bSpot.summaryHits >= 1,
        'promoted innerB summary must be reused on subsequent calls, got: ' +
        JSON.stringify(bSpot && { calls: bSpot.calls, hits: bSpot.summaryHits, hk: bSpot.hitKinds, mr: bSpot.missReasons }));
    },
  },
  {
    name: 'interproc passMeta ancestor signatures: preserves recursive scalar-widening taint soundness while reusing passCache across formula-distinct ancestors',
    fn: async () => {
      const t = await analyze(`
        function walk(tag, payload, depth) {
          if (depth <= 0) return tag + ":" + payload;
          return step(tag, payload, depth);
        }
        function step(tag, payload, depth) {
          if (depth === 1) return walk(tag, payload, 0);
          return walk(tag + "_next", payload, depth - 1);
        }
        var j1 = JSON.parse(location.hash.slice(1));
        var safeOut = walk("clean", "ok", 2);
        var dirtyTagOut = walk(location.hash, "ok", 2);
        var dirtyJsonOut = walk("json", j1.a, 2);
        document.getElementById("safe").innerHTML = safeOut;
        document.getElementById("dirtyTag").innerHTML = dirtyTagOut;
        document.getElementById("dirtyJson").innerHTML = dirtyJsonOut;
      `, { typeDB: TDB, z3: false });
      assertEqual(t.partial, false, 'recursive scalar-widening passCache test must converge');
      assertEqual(t.taintFlows.length, 2,
        'dirtyTagOut and dirtyJsonOut must taint #dirtyTag/#dirtyJson while safeOut stays clean, got ' + t.taintFlows.length);
    },
  },
  {
    name: 'interproc site-scoped partial RO structural summaries: hits across distinct read-only arg allocations at the same call site while rejecting aliasing and preserving taint',
    fn: async () => {
      const t = await analyze(`
        (function() {
          function applyPath(dst, keys, val) {
            var cur = dst;
            for (var i = 0; i < keys.length - 1; i++) {
              var k = keys[i];
              if (!cur[k]) cur[k] = {};
              cur = cur[k];
            }
            cur[keys[keys.length - 1]] = val;
          }
          function runOne(dst, keys, val, tag) {
            applyPath(dst, keys, val);
            return tag;
          }
          var target = { a: { b: "init" } };
          // Distinct read-only key-array allocations with identical structure passed
          // through the same call site inside runOne on the same target: applyPath
          // mutates target.a.b with 2 canonical object args (dst + keys), so neither
          // canStructReadOnly nor single-arg canStructMutator applies; kB hits the
          // site-scoped partial RO structural summary cached by kA.
          var kA = ["a", "b"];
          var kB = ["a", "b"];
          runOne(target, kA, "safe", 1);
          target.a.b = "init";
          runOne(target, kB, "safe", 2);
          document.getElementById("safe").innerHTML = target.a.b;

          // Tainted write through a third distinct RO allocation must still report flow.
          var kC = ["a", "b"];
          runOne(target, kC, location.hash, 3);
          document.getElementById("vuln").innerHTML = target.a.b;

          // Soundness: if RO arg aliases a mutated/referenced object, struct cache must not mis-hit.
          var aliased = ["x"];
          runOne(aliased, aliased, location.hash, 4);
          document.getElementById("alias").innerHTML = aliased.x;
        })();
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t.partial, false, 'partial RO structural summary test must converge');
      assertEqual(t.taintFlows.length, 2,
        'only #vuln and #alias must be tainted while #safe stays clean, got ' + t.taintFlows.length);
      const spot = t.stats.hotspots.find(h => h.name === 'applyPath');
      assert(spot && spot.hitKinds && (spot.hitKinds.struct || 0) >= 1,
        'applyPath must reuse site-scoped partial RO structural summary across distinct RO arrays, got: ' +
        JSON.stringify(spot && { calls: spot.calls, hits: spot.summaryHits, hk: spot.hitKinds, mr: spot.missReasons }));
    },
  },
  {
    name: 'concrete-key dynIdx symmetry on DISJUNCT receiver writes preserves precision across conditional write/read joins',
    fn: async () => {
      const t = await analyze(`
        (function() {
          var a = { k: location.hash };
          var b = { k: location.hash };
          var o = Math.random() > 0.5 ? a : b;
          var key = "k";
          if (Math.random() > 0.5) {
            o[key] = "clean1";
          } else {
            o[key] = "clean2";
          }
          // Both branches wrote clean strings via concrete key on DISJUNCT o;
          // post-write dynIdx must know o[key] is clean without reading stale pre-write taint.
          document.getElementById("safe").innerHTML = o[key];

          var c = { m: "safe" };
          var d = { m: "safe" };
          var o2 = Math.random() > 0.5 ? c : d;
          var key2 = "m";
          if (Math.random() > 0.5) {
            o2[key2] = location.hash;
          }
          document.getElementById("vuln").innerHTML = o2[key2];
        })();
      `, { typeDB: TDB, z3: false });
      assertEqual(t.partial, false, 'concrete-key DISJUNCT dynIdx test must converge');
      assertEqual(t.taintFlows.length, 1,
        'only #vuln must be tainted while overwritten #safe stays clean, got ' + t.taintFlows.length);
    },
  },
  {
    name: 'recursion cutoff 1A/1B/1C: recursive ancestor field tags, root-reachable pre-existing check, and disjoint-callback higher-order re-entry',
    fn: async () => {
      const t = await analyze(`
        (function() {
          // 1A: wrapper chain allocating self-linked prevObject on recursive re-entry must cut off cleanly.
          function wrap(node, depth) {
            if (depth <= 0) return node.val;
            var next = { val: node.val, prevObject: node };
            return wrap(next, depth - 1);
          }
          var cleanWrap = wrap({ val: "ok" }, Math.random() * 100);
          var dirtyWrap = wrap({ val: location.hash }, Math.random() * 100);
          document.getElementById("safe1").innerHTML = cleanWrap;
          document.getElementById("vuln1").innerHTML = dirtyWrap;

          // 1B: dead leftover Arguments / 1-CFA object from an earlier sibling call must not defeat recursion cutoff.
          function passArgs(x) {
            var a = arguments;
            if (Math.random() > 0.5) return passArgs(a[0]);
            return x;
          }
          var pre = passArgs("warmup");
          var resClean = passArgs("clean");
          var resDirty = passArgs(location.hash);
          document.getElementById("safe2").innerHTML = pre + resClean;
          document.getElementById("vuln2").innerHTML = resDirty;

          // 1C: nested higher-order each(a, cb1 -> each(b, cb2)) with disjoint callbacks preserves exact taint separation.
          function each(arr, cb) {
            for (var i = 0; i < arr.length; i++) cb(arr[i], i, arr);
          }
          var outSafe = "";
          var outVuln = "";
          each(["a", "b"], function outerCb(x) {
            each(["1", "2"], function innerSafeCb(y) {
              outSafe += x + y;
            });
          });
          each([location.hash], function outerVulnCb(x) {
            each(["z"], function innerVulnCb(y) {
              outVuln += x + y;
            });
          });
          document.getElementById("safe3").innerHTML = outSafe;
          document.getElementById("vuln3").innerHTML = outVuln;
        })();
      `, { typeDB: TDB, z3: false });
      assertEqual(t.partial, false, 'recursion 1A/1B/1C test must converge without partial');
      assertEqual(t.taintFlows.length, 3,
        'exactly #vuln1, #vuln2, #vuln3 must be tainted while #safe1/#safe2/#safe3 stay clean, got ' + t.taintFlows.length);
    },
  },
];

module.exports = { tests };

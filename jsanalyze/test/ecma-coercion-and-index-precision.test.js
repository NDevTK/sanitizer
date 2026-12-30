// ecma-coercion-and-index-precision.test.js — behavioral tests for:
//   1. Dynamic cache-miss key exclusion (`T[k] || (T[k] = ...)`), including
//      soundness counterexample when `T` is mutated between read and branch
//   2. ECMA-262 §10.2.5 implicit `.constructor` on pre-materialized `fn.prototype`
//   3. ECMA-262 §13.10.2 Step 1 primitive RHS TypeError in `instanceof`
//   4. ECMA-262 §22.1.1.1 `String(x)` and §21.1.1.1 `Number(x)` folding over
//      `OneOf`, `STR_PATTERN`, single-type `String` opaques, and `Disjunct`
//   5. Correlated intra-block finite `OneOf` splitting for `SET_INDEX` (`obj[k] = f(k)`)
//      and `GET_INDEX` (`v = obj[k]; use(k, v)`) plus `null`/`undefined` elimination
//      in `refineStringMethodEquality`
//   6. `collectExternalFileSet` recognizing relative `status: 'fetched'` scripts

'use strict';

const api = require('../index.js');
const { assertEqual } = require('./run.js');

const tests = [
  {
    name: 'Dynamic cache-miss exclusion protects cached keys from opaque overwrite and stays sound on intervening mutation',
    async fn() {
      const safeCode = `
        var cache = Object.create(null);
        function kindOf(thing) {
          var str = Object.prototype.toString.call(thing);
          return cache[str] || (cache[str] = str.slice(8, -1).toLowerCase());
        }
        kindOf({});
        kindOf([]);
        kindOf("abc");
        // Opaque key miss must not overwrite already-cached "[object Object]" entry.
        var dyn = location.hash;
        cache[dyn] || (cache[dyn] = "evil");
        if (kindOf({}) !== "object") {
          document.body.innerHTML = location.hash;
        }
      `;
      const safeTrace = await api.analyze(safeCode, { z3: false });
      assertEqual(safeTrace.taintFlows.length, 0, 'cache miss on opaque key must not corrupt already-populated cache entries');

      // Soundness: if `cache` IS mutated between reading `v = cache[k]` and branching `if (!v)`,
      // `k` must NOT be assumed unequal to keys added after the read.
      const mutCode = `
        var cache = Object.create(null);
        var k = location.hash;
        var v = cache[k];
        cache["a"] = "present";
        if (!v) {
          if (k === "a") document.body.innerHTML = location.hash;
        }
      `;
      const mutTrace = await api.analyze(mutCode, { z3: false });
      assertEqual(mutTrace.taintFlows.length, 1, 'intervening mutation to cache must disable key-exclusion refinement');
    },
  },
  {
    name: 'ECMA-262 §10.2.5: constructor prototype materialized via Object.defineProperties still links this.constructor',
    async fn() {
      const code = `
        function Box(v) {
          this.v = v;
        }
        Object.defineProperties(Box, {
          tag: { value: "box" }
        });
        var b = new Box(1);
        if (b.constructor !== Box) {
          document.body.innerHTML = location.hash;
        }
        if (!(b instanceof b.constructor)) {
          document.body.innerHTML = location.search;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'pre-materialized fn.prototype must preserve implicit .constructor');
    },
  },
  {
    name: 'ECMA-262 §13.10.2: instanceof throws TypeError on primitive RHS and excludes primitive disjunct variants',
    async fn() {
      const mixedCode = `
        function Foo() {}
        var rhs = location.search ? Foo : undefined;
        var x = "plain";
        var res = false;
        try {
          res = (x instanceof rhs);
        } catch (e) {
          res = false;
        }
        if (res) {
          document.body.innerHTML = location.hash;
        }
      `;
      const mixedTrace = await api.analyze(mixedCode, { z3: false });
      assertEqual(mixedTrace.taintFlows.length, 0, 'primitive RHS variant throws TypeError instead of widening instanceof to opaque Boolean');

      const defThrowCode = `
        var reachedAfter = false;
        var caught = false;
        try {
          var r = ({}) instanceof undefined;
          reachedAfter = true;
        } catch (e) {
          caught = true;
        }
        if (reachedAfter || !caught) {
          document.body.innerHTML = location.hash;
        }
      `;
      const defThrowTrace = await api.analyze(defThrowCode, { z3: false });
      assertEqual(defThrowTrace.taintFlows.length, 0, 'instanceof undefined must definitely throw TypeError');
    },
  },
  {
    name: 'ECMA-262 §22.1.1.1 & §21.1.1.1: String() and Number() preserve OneOf, STR_PATTERN, and disjuncts',
    async fn() {
      const code = `
        var s = location.search ? "Accept" : "Content-Type";
        var norm = String(s).trim().toLowerCase();
        if (norm !== "accept" && norm !== "content-type") {
          document.body.innerHTML = location.hash;
        }

        var prefixed = "https://safe.example/" + location.hash.slice(1);
        var asStr = String(prefixed);
        if (asStr.indexOf("https://safe.example/") !== 0) {
          location.href = asStr;
        }

        var nStr = location.search ? "10" : "20";
        var num = Number(nStr);
        if (num !== 10 && num !== 20) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'String() and Number() must fold OneOf and preserve STR_PATTERN');
    },
  },
  {
    name: 'Correlated finite OneOf GET_INDEX and SET_INDEX splitting preserves per-key values without cross-pollution',
    async fn() {
      const code = `
        function makeHeaders(c, d) {
          var h = { Accept: "application/json", "X-Client": "web" };
          if (d) h["Content-Type"] = "application/json";
          if (c) h["X-Token"] = c;
          var k = 0;
          if (location.search === "1") k += 1;
          if (location.search === "2") k += 2;
          if (location.search === "3") k += 4;
          if (location.search === "4") k += 8;
          if (location.search === "5") k += 16;
          if (location.search === "6") k += 32;
          return { h: h, k: k };
        }
        var h = makeHeaders(document.cookie, location.hash).h;
        var out = {};
        var keys = Object.keys(h);
        for (var i = 0; i < keys.length; i++) {
          var u = keys[i];
          out[u] = h[u];
        }
        // Safe: Accept and Content-Type must stay untainted even though X-Token is cookie-tainted.
        document.body.innerHTML = out.Accept;
        if (out["Content-Type"]) document.body.innerHTML = out["Content-Type"];

        // Correlated SET_INDEX: cache[key] = key.toLowerCase() on OneOf key.
        var tbl = Object.create(null);
        var mk = location.search ? "FOO" : "BAR";
        tbl[mk] = mk.toLowerCase();
        if (tbl.FOO && tbl.FOO !== "foo") document.body.innerHTML = location.hash;
        if (tbl.BAR && tbl.BAR !== "bar") document.body.innerHTML = location.hash;
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'correlated GET_INDEX/SET_INDEX on OneOf keys must not cross-pollute fields');
    },
  },
  {
    name: 'refineStringMethodEquality eliminates null/undefined variants per RequireObjectCoercible',
    async fn() {
      const code = `
        function findKey(arr, target) {
          for (var i = 0; i < arr.length; i++) {
            var r = arr[i];
            if (r.toLowerCase() === target) return r;
          }
          return null;
        }
        var arr = ["Accept"];
        if (location.search) arr[1] = "Content-Type";
        var hit = findKey(arr, "content-type");
        if (hit === undefined) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'toLowerCase() === lit must eliminate undefined receiver variants');
    },
  },
  {
    name: 'taintReport groups relative fetched external library sinks by caller call site',
    async fn() {
      const files = {
        'index.html': `<!doctype html><html><body>
          <div id="a"></div><div id="b"></div>
          <script src="./vendor/lib.js"></script>
          <script>
            var p = new URLSearchParams(location.search);
            libRender(document.getElementById("a"), p.get("bio") || "");
          </script>
        </body></html>`,
      };
      const libCode = `
        function libRender(el, html) {
          el.innerHTML = html;
          var tmp = document.createElement("div");
          tmp.innerHTML = html;
        }
      `;
      const res = await api.security.audit(files, {
        z3: false,
        loadExternal: async (url) => (url.indexOf('lib.js') !== -1 ? libCode : null),
      });
      assertEqual(res.taint.findings.length, 1, 'relative fetched external script sinks from one app call site must group into 1 finding');
      assertEqual(res.taint.findings[0].callSites.length, 1, 'grouped finding must preserve the index.html callSite');
      assertEqual(res.taint.findings[0].callSites[0].file, 'index.html', 'callSite must point to index.html');
    },
  },
  {
    name: 'new Array(n) inside Array.prototype.map allocates distinct per-element arrays without cross-iteration collapse',
    async fn() {
      const code = `
        var rows = ["safe", "other"].map(function (label, idx) {
          var a = new Array(2);
          a[0] = label;
          a[1] = idx;
          return a;
        });
        if (rows[0][0] !== "safe" || rows[1][0] !== "other") {
          document.body.innerHTML = location.hash;
        }
        if (rows[0][1] !== 0 || rows[1][1] !== 1) {
          document.body.innerHTML = location.search;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'new Array(n) inside .map must preserve distinct elements per index');
    },
  },
  {
    name: 'ECMA-262: V.ONE_OF strings fold .length, numeric indices, parseInt, and parseFloat precisely',
    async fn() {
      const code = `
        var hex = location.search ? "10" : "20";
        if (hex.length !== 2) {
          document.body.innerHTML = location.hash;
        }
        if (hex[0] !== "1" && hex[0] !== "2") {
          document.body.innerHTML = location.hash;
        }
        if (hex[5] !== undefined) {
          document.body.innerHTML = location.hash;
        }
        var parsedHex = parseInt(hex, 16);
        if (parsedHex !== 16 && parsedHex !== 32) {
          document.body.innerHTML = location.hash;
        }
        var flt = parseFloat(location.search ? "1.5" : "2.5");
        if (flt !== 1.5 && flt !== 2.5) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'V.ONE_OF string .length, [i], parseInt, and parseFloat must fold precisely');
    },
  },
];

module.exports = { tests };


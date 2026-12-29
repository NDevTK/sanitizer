// strict-this-and-regex-prefix.test.js — behavioral tests for Wave 8S ECMAScript
// precision improvements:
//   1. ECMA-262 §10.2.1.2 OrdinaryCallBindThis: strict plain calls bind `this`
//      to `undefined`, non-strict nullish `.call`/`.apply` coerces to globalThis,
//      TypeScript UMD `(this && this.__helper) || fn` folds cleanly with 0 opaque calls
//   2. Iterative regex FIRST-character-set anchored no-op short-circuit & unanchored
//      prefix preservation (including `/i`, `/u` surrogate boundaries, `$1` repl)
//   3. `String.prototype.indexOf` non-prefix lower-bound + Interval-bounded
//      `slice` / `substring` `strPattern.prefix` preservation + soundness guards

'use strict';

const api = require('../index.js');
const { assertEqual } = require('./run.js');

const tests = [
  {
    name: 'ECMA-262 OrdinaryCallBindThis: strict plain calls bind this=undefined and fold TypeScript helpers',
    async fn() {
      const code = `
        (function(factory) {
          factory();
        })(function() {
          "use strict";
          if (this !== undefined) document.body.innerHTML = location.hash;
          var __helper = (this && this.__helper) || function(x) { return x; };
          var arrow = () => this;
          if (arrow() !== undefined) document.body.innerHTML = location.search;
          if (__helper('ok') !== 'ok') document.body.innerHTML = location.hash;
        });
      `;
      const trace = await api.analyze(code, { z3: false });
      const opq = trace.assumptions.filter(a => a.reason === 'opaque-call');
      assertEqual(opq.length, 0, 'strict-mode TypeScript helper pattern must raise 0 opaque calls');
      assertEqual(trace.taintFlows.length, 0, 'strict plain call and nested arrow must see this === undefined');
    },
  },
  {
    name: 'ECMA-262 OrdinaryCallBindThis: strict .call(null) preserves null while sloppy .call(null) binds globalThis',
    async fn() {
      const code = `
        function strictFn() {
          "use strict";
          return this === null;
        }
        function sloppyFn() {
          return this === window;
        }
        if (!strictFn.call(null)) document.body.innerHTML = location.hash;
        if (!sloppyFn.call(null)) document.body.innerHTML = location.search;
        if (!sloppyFn.apply(undefined, [])) document.body.innerHTML = location.hash;
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'strict vs sloppy nullish this binding must follow ECMA-262 §10.2.1.2');
    },
  },
  {
    name: 'Regex FIRST-character-set preserves strPattern.prefix across anchored non-matches and quantified char classes',
    async fn() {
      const safeCode = `
        var a = "\\x01javascript:alert(" + location.hash.slice(1);
        a = a.replace(/^[\\x00-\\x20]+/, "");
        a = a.replace(/[\\u0009\\u000A\\u000D]+/g, "");
        a = a.replace(/#.*$/, "");
        a = a.replace(/^(https?|ftp|wss?)?:+[\\/\\\\]*/i, "$1://");
        a = a.replace(/^[\\/\\\\]{2,}/i, "//");
        var proto = a.substring(0, a.indexOf(":"));
        if (proto !== "javascript") {
          location.href = a;
        }
      `;
      const safeTrace = await api.analyze(safeCode, { z3: false });
      assertEqual(safeTrace.taintFlows.length, 0, 'anchored non-matching & disjoint C+ replaces must preserve static prefix');

      // Soundness: if FIRST set CAN match prefix[0], anchored replace MUST NOT short-circuit to no-op.
      const matchCode = `
        var b = "https://safe.example/" + location.hash.slice(1);
        b = b.replace(/^(https?|ftp)?:+[\\/\\\\]*/i, "javascript:");
        location.href = b;
      `;
      const matchTrace = await api.analyze(matchCode, { z3: false });
      assertEqual(matchTrace.taintFlows.length, 1, 'anchored regex whose FIRST set matches prefix[0] must NOT short-circuit');

      // Soundness: nullable anchored regex `^a*` can match empty string at index 0 -> must NOT short-circuit.
      const nullableCode = `
        var c = "https://safe.example/" + location.hash.slice(1);
        c = c.replace(/^x*/, "javascript:");
        location.href = c;
      `;
      const nullableTrace = await api.analyze(nullableCode, { z3: false });
      assertEqual(nullableTrace.taintFlows.length, 1, 'nullable anchored regex ^x* must NOT short-circuit to no-op');
    },
  },
  {
    name: 'indexOf miss lower-bound + Interval-bounded slice/substring preserves static prefix and stays sound',
    async fn() {
      const safeCode = `
        var a = "javascript:alert(" + location.hash.slice(1);
        var h = a.indexOf("#");
        if (h > -1) a = a.substring(0, h);
        var q = a.indexOf("?");
        if (q > -1) a = a.slice(0, q);
        if (a.substring(0, a.indexOf(":")) !== "javascript") {
          location.href = a;
        }
      `;
      const safeTrace = await api.analyze(safeCode, { z3: false });
      assertEqual(safeTrace.taintFlows.length, 0, 'splitting off # and ? after prefix must preserve static prefix');

      // Soundness: multi-char needle straddling end of prefix (`ab` + `c...` searched for `bc`).
      // `bc` can match at index 1 (`pre.length - ns.length + 1 = 2 - 2 + 1 = 1 < pre.length`),
      // so `s.substring(0, c)` can shorten `"ab"` to `"a"` and must NOT keep `"ab"`.
      const straddleCode = `
        var s = "ab" + location.hash.slice(1);
        var idx = s.indexOf("bc");
        if (idx > -1) {
          var sub = s.substring(0, idx);
          if (sub === "a") document.body.innerHTML = s;
        }
      `;
      const straddleTrace = await api.analyze(straddleCode, { z3: false });
      assertEqual(straddleTrace.taintFlows.length, 1, 'multi-char needle straddling prefix end must allow match at pre.length - ns.length + 1');
    },
  },
];

module.exports = { tests };

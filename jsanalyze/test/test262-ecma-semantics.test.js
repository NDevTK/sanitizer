// test262-ecma-semantics.test.js — behavioral tests derived from Test262 ECMA-262
// conformance sweeps:
//   1. ECMA-262 §8.6.2 / §14.3.3.1: empty ObjectPattern destructuring (`{}`) requires
//      object-coercible source (`null` / `undefined` throw `TypeError`)
//   2. ECMA-262 §13.10.2 Step 5 & §7.3.20 Steps 3-4: `instanceof` throws `TypeError`
//      on non-callable RHS (`Math`, plain objects) and non-object `C.prototype` when
//      LHS is an object, while returning `false` without throwing for primitive LHS
//   3. ECMA-262 §20.4.1.1: site-unique `Symbol(desc?)` identity, `.description`,
//      `String(sym)`, non-colliding computed object keys, and sound multi-allocation
//      summary symbols in loops
//   4. ECMA-262 §10.2.1.2 Step 6: sloppy-mode `OrdinaryCallBindThis` boxes primitive
//      `this` into wrapper objects (`typeof this === 'object'`) while preserving
//      `valueOf()`, arithmetic coercion, and `String.prototype` methods

'use strict';

const api = require('../index.js');
const { assertEqual } = require('./run.js');

const tests = [
  {
    name: 'ECMA-262 §8.6.2: empty ObjectPattern destructuring throws TypeError on null/undefined',
    async fn() {
      const code = `
        function fn({}) {}
        var threwNull = false;
        var threwUndef = false;
        var ranAfter = false;
        try {
          fn(null);
          ranAfter = true;
        } catch (e) {
          threwNull = e instanceof TypeError;
        }
        try {
          const {} = undefined;
          ranAfter = true;
        } catch (e) {
          threwUndef = e instanceof TypeError;
        }
        if (!threwNull || !threwUndef || ranAfter) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'empty {} destructuring of null/undefined must definitely throw TypeError');
    },
  },
  {
    name: 'ECMA-262 §13.10.2 & §7.3.20: instanceof throws TypeError on non-callable RHS and non-object prototype',
    async fn() {
      const code = `
        var threwMath = false;
        var threwObj = false;
        var threwProto = false;
        try { 1 instanceof Math; } catch (e) { threwMath = e instanceof TypeError; }
        try { ({}) instanceof ({}); } catch (e) { threwObj = e instanceof TypeError; }

        function F() {}
        var inst = new F();
        F.prototype = undefined;
        try { inst instanceof F; } catch (e) { threwProto = e instanceof TypeError; }
        var primRes = (1 instanceof F);

        if (!threwMath || !threwObj || !threwProto || primRes !== false) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'instanceof must throw TypeError on non-callable RHS and non-object prototype for object LHS');
    },
  },
  {
    name: 'ECMA-262 §20.4.1.1: unique Symbol() keys do not collide, format description/String, and stay sound in loops',
    async fn() {
      const code = `
        function id(x) { return x; }
        var s1 = Symbol("first");
        var s2 = Symbol();
        var o = { a: "A", [s1]: "B", [id(s2)]: "D" };
        if (o[s1] !== "B" || o[s2] !== "D" || s1 === s2 ||
            s1.description !== "first" || s2.description !== undefined ||
            String(s1) !== "Symbol(first)" || String(s2) !== "Symbol()") {
          document.body.innerHTML = location.hash;
        }
        var symArgThrew = false;
        try { Symbol(s1); } catch (e) { symArgThrew = e instanceof TypeError; }
        if (!symArgThrew) {
          document.body.innerHTML = location.search;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'distinct Symbol() sites must not collide and must format description/String accurately');

      // Soundness: two Symbol() calls from the SAME allocation site in a loop must NOT
      // fold `a === b` to `true` (every call produces a fresh unique Symbol at runtime).
      const loopCode = `
        var prev = null;
        for (var i = 0; i < (location.search ? 2 : 3); i++) {
          var cur = Symbol("tag");
          if (prev !== null && prev !== cur) {
            document.body.innerHTML = location.hash;
          }
          prev = cur;
        }
      `;
      const loopTrace = await api.analyze(loopCode, { z3: false });
      assertEqual(loopTrace.taintFlows.length, 1, 'same-site Symbol() in a loop must not falsely prove prev === cur');
    },
  },
  {
    name: 'ECMA-262 §10.2.1.2: sloppy-mode primitive this is boxed to wrapper object while strict stays primitive',
    async fn() {
      const code = `
        function strictFn() { "use strict"; return typeof this; }
        function sloppyNum() { return typeof this === "object" && this.valueOf() === 7 && (this + 1) === 8; }
        function sloppyStr() { return typeof this === "object" && this.slice(1) === "bc" && this.length === 3; }
        if (strictFn.call(1) !== "number" || !sloppyNum.call(7) || !sloppyStr.call("abc")) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'sloppy OrdinaryCallBindThis must box primitive this while keeping strict primitive');
    },
  },
];

module.exports = { tests };

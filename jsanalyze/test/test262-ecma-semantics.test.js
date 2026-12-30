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
  {
    name: 'ECMA-262 §10.2.9/§10.2.10/§21.1.2/§23.2.5.1: non-writable built-in length, name, Math/Number/TypedArray constants and delete/hasOwnProperty',
    async fn() {
      const code = `
        try { Math.imul.length = "unlikelyValue"; } catch (e) {}
        if (Math.imul.length === "unlikelyValue" || typeof Math.imul.length !== "number") {
          document.body.innerHTML = location.hash;
        }
        try { Int32Array.BYTES_PER_ELEMENT = 99; } catch (e) {}
        if (Int32Array.BYTES_PER_ELEMENT !== 4 ||
            Object.getOwnPropertyDescriptor(Int32Array, "BYTES_PER_ELEMENT").writable !== false ||
            Object.getOwnPropertyDescriptor(Int32Array, "BYTES_PER_ELEMENT").configurable !== false ||
            Object.prototype.propertyIsEnumerable.call(Int32Array, "BYTES_PER_ELEMENT") !== false) {
          document.body.innerHTML = location.hash;
        }
        var delBpe = delete Int32Array.BYTES_PER_ELEMENT;
        if (delBpe !== false || !Object.prototype.hasOwnProperty.call(Int32Array, "BYTES_PER_ELEMENT")) {
          document.body.innerHTML = location.hash;
        }
        var delFrom = delete Array.from;
        if (delFrom !== true || Object.prototype.hasOwnProperty.call(Array, "from") !== false) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'non-writable built-in properties and configurable Global* deletions must follow ECMA-262');
    },
  },
  {
    name: 'ECMA-262 @@toStringTag, @@iterator method identity, @@species descriptor, and non-enumerable built-ins',
    async fn() {
      const code = `
        var tagDesc = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, Symbol.toStringTag);
        if (ArrayBuffer.prototype[Symbol.toStringTag] !== "ArrayBuffer" ||
            Math[Symbol.toStringTag] !== "Math" ||
            !tagDesc || tagDesc.value !== "ArrayBuffer" ||
            tagDesc.writable !== false || tagDesc.enumerable !== false || tagDesc.configurable !== true ||
            Object.prototype.propertyIsEnumerable.call(ArrayBuffer.prototype, Symbol.toStringTag) !== false) {
          document.body.innerHTML = location.hash;
        }
        var spDesc = Object.getOwnPropertyDescriptor(Array, Symbol.species);
        if (!spDesc || typeof spDesc.get !== "function" || spDesc.set !== undefined ||
            spDesc.enumerable !== false || spDesc.configurable !== true) {
          document.body.innerHTML = location.hash;
        }
        if (Map.prototype[Symbol.iterator] !== Map.prototype.entries ||
            Set.prototype[Symbol.iterator] !== Set.prototype.values ||
            Set.prototype.keys !== Set.prototype.values ||
            Array.prototype[Symbol.iterator] !== Array.prototype.values ||
            !Object.is(Map.prototype[Symbol.iterator], Map.prototype.entries) ||
            Object.prototype.propertyIsEnumerable.call(Map.prototype, Symbol.iterator) !== false) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'built-in @@toStringTag, @@species, @@iterator identity, and propertyIsEnumerable must match ECMA-262');
    },
  },
  {
    name: 'ECMA-262 §23.1.2.3 & §20.5.8.1: Array.of custom constructor this and Error InstallErrorCause Proxy/getter abrupt throws',
    async fn() {
      const code = `
        var hits = 0;
        function CustomCtor(n) { hits += n + 1; }
        var built = Array.of.call(CustomCtor, "a", "b");
        if (hits !== 3 || built[0] !== "a" || built[1] !== "b" || built.length !== 2) {
          document.body.innerHTML = location.hash;
        }

        function CustomErr(msg) { this.message = msg; }
        var proxyThrew = false;
        var pOpts = new Proxy({}, {
          has(t, k) {
            if (k === "cause") throw new CustomErr("has");
            return k in t;
          },
        });
        try { new Error("m", pOpts); } catch (e) { proxyThrew = e.constructor === CustomErr; }

        var getterThrew = false;
        var gOpts = { get cause() { throw new CustomErr("get"); } };
        try { new Error("m", gOpts); } catch (e) { getterThrew = e.constructor === CustomErr; }

        if (!proxyThrew || !getterThrew) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'Array.of.call(C) and Error InstallErrorCause abrupt completions must preserve exact constructor and heap cells');
    },
  },
  {
    name: 'ECMA-262 §7.2.4/§28.1.2 & §25.4: IsConstructor in new/Reflect.construct and Atomics mayThrow RangeError',
    async fn() {
      const code = `
        var newThrew = false;
        try { new Math.fround(); } catch (e) { newThrew = e instanceof TypeError; }
        var reflThrew = false;
        try { Reflect.construct(function () {}, [], Math.fround); } catch (e) { reflThrew = e instanceof TypeError; }
        var arrowThrew = false;
        var af = () => {};
        try { new af(); } catch (e) { arrowThrew = e instanceof TypeError; }
        if (!newThrew || !reflThrew || !arrowThrew) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'new and Reflect.construct must throw TypeError on non-constructor functions');

      // Atomics.add out-of-range index may throw RangeError; catch block must stay reachable!
      const atomicsCode = `
        var caughtRange = false;
        try {
          Atomics.add(new Int32Array(new SharedArrayBuffer(8)), -1, 1);
        } catch (e) {
          if (e instanceof RangeError) caughtRange = true;
        }
        if (caughtRange) {
          document.body.innerHTML = location.hash;
        }
      `;
      const atomicsTrace = await api.analyze(atomicsCode, { z3: false });
      assertEqual(atomicsTrace.taintFlows.length, 1, 'Atomics.add RangeError catch path must remain reachable');
    },
  },
];

module.exports = { tests };

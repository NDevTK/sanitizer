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
  {
    name: 'ECMA-262 §6.1.7/§10.4.2.4 & §23.1.3.18: Array index 2^32-1 does not update length and lastIndexOf normalizes -0',
    async fn() {
      const code = `
        var x = [];
        x[4294967295] = 1;
        var y = [];
        y[1] = 1;
        y[4294967295] = 1;
        if (x.length !== 0 || y.length !== 2) {
          document.body.innerHTML = location.hash;
        }
        if (1 / [true].lastIndexOf(true, -0) !== Infinity) {
          document.body.innerHTML = location.search;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'Array 4294967295 write must not grow length and lastIndexOf(-0) must return +0');
    },
  },
  {
    name: 'ECMA-262 §20.4.2 / §23.1.2.5 / §25.1.3.3: Symbol static constants are non-writable and built-in [Symbol.species] rejects writes',
    async fn() {
      const code = `
        var sd = Object.getOwnPropertyDescriptor(Symbol, "species");
        if (!sd || sd.writable !== false || sd.enumerable !== false || sd.configurable !== false) {
          document.body.innerHTML = location.hash;
        }
        try { Array[Symbol.species] = 123; } catch (e) {}
        try { ArrayBuffer[Symbol.species] = 123; } catch (e) {}
        var ad = Object.getOwnPropertyDescriptor(Array, Symbol.species);
        var abd = Object.getOwnPropertyDescriptor(ArrayBuffer, Symbol.species);
        if (!ad || typeof ad.get !== "function" || ad.set !== undefined ||
            !abd || typeof abd.get !== "function" || abd.set !== undefined ||
            Array[Symbol.species] !== Array || ArrayBuffer[Symbol.species] !== ArrayBuffer) {
          document.body.innerHTML = location.search;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'Symbol.species constant descriptor and getter-only built-in [Symbol.species] must reject writes');
    },
  },
  {
    name: 'ECMA-262 §22.1.2.2 / §21.2.3.3 / §21.4.3.4 / §21.4.4.28: Symbol & valueOf ToNumber coercion in String.fromCodePoint, BigInt.prototype.toString, Date.UTC, Date.prototype.setHours',
    async fn() {
      const code = `
        var ok1 = false, ok2 = false, ok3 = false, ok4 = false;
        try { String.fromCodePoint(Symbol()); } catch (e) { ok1 = e instanceof TypeError; }
        try { (0n).toString(Symbol()); } catch (e) { ok2 = e instanceof TypeError; }
        try { Date.UTC(Symbol()); } catch (e) { ok3 = e instanceof TypeError; }
        var called = 0;
        var d = new Date(2020, 0);
        d.setHours(0, 0, { valueOf: function () { called += 1; return 2; } });
        ok4 = called === 1;
        if (!ok1 || !ok2 || !ok3 || !ok4) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'String.fromCodePoint, BigInt.toString, Date.UTC, and Date.setHours must run ToNumber/Symbol coercion');
    },
  },
  {
    name: 'ECMA-262 TypedArray, ArrayBuffer, WeakSet, FinalizationRegistry, and Reflect.construct validation & abrupt throws',
    async fn() {
      const code = `
        function CustomErr() {}
        var t1 = false, t2 = false, t3 = false, t4 = false, t5 = false, t6 = false, t7 = false, t8 = false, t9 = false;
        var ofFn = Int8Array.of;
        try { ofFn(); } catch (e) { t1 = e instanceof TypeError; }
        try { BigInt64Array.of(Symbol("1")); } catch (e) { t2 = e instanceof TypeError; }
        var badArrLike = {};
        Object.defineProperty(badArrLike, "length", { get: function () { throw new CustomErr(); } });
        try { Uint8Array.from(badArrLike); } catch (e) { t3 = e instanceof CustomErr; }
        try { Reflect.construct(function () {}, badArrLike); } catch (e) { t4 = e instanceof CustomErr; }
        try { Reflect.construct(function () {}, 1); } catch (e) { t5 = e instanceof TypeError; }
        try { new ArrayBuffer(0, { maxByteLength: -1 }); } catch (e) { t6 = e instanceof RangeError; }
        var ab = new ArrayBuffer(8);
        ab.constructor = {};
        ab.constructor[Symbol.species] = {};
        try { ab.slice(); } catch (e) { t7 = e instanceof TypeError; }
        var fr = new FinalizationRegistry(function () {});
        try { fr.register(null); } catch (e) { t8 = e instanceof TypeError; }
        WeakSet.prototype.add = null;
        try { new WeakSet([]); } catch (e) { t9 = e instanceof TypeError; }
        if (!t1 || !t2 || !t3 || !t4 || !t5 || !t6 || !t7 || !t8 || !t9 ||
            Uint8Array.prototype.hasOwnProperty(Symbol.iterator) !== false) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'TypedArray, ArrayBuffer, WeakSet, FinalizationRegistry, and Reflect.construct checks must throw per ECMA-262');
    },
  },
  {
    name: 'ECMA-262 §10.4.4 / §27.1 / §27.5 / §27.6: Arguments[Symbol.iterator] configurability, concrete Iterator prototypes & .next brand/length, RegExp[Symbol.matchAll], AsyncIteratorPrototype[Symbol.asyncIterator], Generator/AsyncGenerator prototype chains',
    async fn() {
      const code = `
        var ok = true;
        (function () {
          var d = Object.getOwnPropertyDescriptor(arguments, Symbol.iterator);
          if (!d || d.value !== [][Symbol.iterator] || d.writable !== true ||
              d.enumerable !== false || d.configurable !== true) ok = false;
          if (!delete arguments[Symbol.iterator] || arguments.hasOwnProperty(Symbol.iterator)) ok = false;
        })();
        var siProto = Object.getPrototypeOf(new String()[Symbol.iterator]());
        var siNextLen = Object.getOwnPropertyDescriptor(siProto.next, "length");
        if (siProto[Symbol.toStringTag] !== "String Iterator" || !siNextLen || siNextLen.value !== 0 || siNextLen.writable !== false) ok = false;
        var riProto = Object.getPrototypeOf(/./[Symbol.matchAll](""));
        if (riProto[Symbol.toStringTag] !== "RegExp String Iterator") ok = false;
        var map = new Map();
        var mapIter = map.values();
        var badBrand = false;
        try { mapIter.next.call(map); } catch (e) { badBrand = e instanceof TypeError; }
        if (!badBrand) ok = false;
        var gProto = Object.getPrototypeOf(Object.getPrototypeOf(function* () {}()));
        var agProto = Object.getPrototypeOf(Object.getPrototypeOf(async function* () {}()));
        async function* agen() {}
        var aiProto = Object.getPrototypeOf(Object.getPrototypeOf(agen.prototype));
        var getAI = aiProto[Symbol.asyncIterator];
        var box = {};
        var tpDesc = Object.getOwnPropertyDescriptor(Symbol.prototype[Symbol.toPrimitive], "length");
        if (gProto[Symbol.toStringTag] !== "Generator" ||
            agProto[Symbol.toStringTag] !== "AsyncGenerator" ||
            getAI.length !== 0 || getAI.call(box) !== box ||
            !tpDesc || tpDesc.value !== 1 || tpDesc.writable !== false) ok = false;
        var gen = (function* () {})();
        var genThrew = false;
        try { gen.throw(new RangeError("boom")); } catch (e) { genThrew = e instanceof RangeError; }
        if (!genThrew) ok = false;
        if (!ok) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'Arguments, Iterator, AsyncIterator, Generator, RegExp[Symbol.matchAll], and Symbol[Symbol.toPrimitive] semantics must match ECMA-262');
    },
  },
  {
    name: 'ECMA-262 §10.2.4 / §10.5.8 / §13.3 / §15.7: restricted arrow .caller/.arguments, derived ctor returning null, Proxy [[Get]] invariant & proto-chain has trap, and block-local let/const TDZ closure',
    async fn() {
      const code = `
        var t1 = false, t2 = false, t3 = false, t4 = false, t5 = false, t6 = false, t7 = false;
        var arrowFn = () => {};
        try { arrowFn.caller; } catch (e) { t1 = e instanceof TypeError; }
        try { arrowFn.arguments = {}; } catch (e) { t2 = e instanceof TypeError; }
        class Base {}
        class Derived extends Base { constructor() { super(); return null; } }
        try { new Derived(); } catch (e) { t3 = e instanceof TypeError; }
        var target = {};
        Object.defineProperty(target, "x", { value: 1, writable: false, configurable: false });
        var p = new Proxy(target, { get: function () { return 2; } });
        try { p.x; } catch (e) { t4 = e instanceof TypeError; }
        var hasCalled = false;
        var hp = new Proxy({}, { has: function () { hasCalled = true; return true; } });
        var child = Object.create(hp);
        t5 = ("k" in child) && hasCalled;
        try {
          {
            let f = () => v;
            f();
            let v = 1;
          }
        } catch (e) {
          t6 = e instanceof ReferenceError;
        }
        function CustomErr() {}
        var reIter = /./[Symbol.matchAll]("");
        RegExp.prototype.exec = function () { throw new CustomErr(); };
        try { reIter.next(); } catch (e) { t7 = e instanceof CustomErr; }
        if (!t1 || !t2 || !t3 || !t4 || !t5 || !t6 || !t7) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'Arrow restricted props, derived ctor null return, Proxy invariants/proto-has, TDZ closures, and custom RegExp.prototype.exec must match ECMA-262');
    },
  },
  {
    name: 'ECMA-262 §11.2.2 / §20.2.1.1.1: Function() and new Function() do not inherit caller strict mode',
    async fn() {
      const code = `
        'use strict';
        var g = (new Function('return this'))();
        var s = (new Function('"use strict"; return this'))();
        var ok1 = !!(g && typeof g === 'object' && g.Promise);
        var ok2 = (s === undefined);
        if (!ok1 || !ok2) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.partial, false, 'dynamic Function strictness test must converge full');
      assertEqual(trace.taintFlows.length, 0, 'new Function("return this")() inside strict code must bind this to globalThis while explicit "use strict" binds undefined');
    },
  },
  {
    name: 'ECMA-262 §21.4: new Date() concrete timestamps, ToPrimitive, UTC getters, mutating setters, and override soundness',
    async fn() {
      const code = `
        var d = new Date("2000-01-01T00:00:00.000Z");
        var ts = +d;
        var ok1 = ts === 946684800000 && d.getTime() === 946684800000 && d.valueOf() === 946684800000;
        var ok2 = d.getUTCFullYear() === 2000 && d.getUTCMonth() === 0 && d.getUTCDate() === 1;
        var ok3 = d.toISOString() === "2000-01-01T00:00:00.000Z" && d.toJSON() === "2000-01-01T00:00:00.000Z";
        var copy = new Date(d);
        var ok4 = +copy === 946684800000;
        d.setTime(0);
        var ok5 = +d === 0 && d.toISOString() === "1970-01-01T00:00:00.000Z" && +copy === 946684800000;
        d.setUTCFullYear(2025);
        var ok6 = d.getUTCFullYear() === 2025;
        var bad = new Date("not-a-date");
        var badRange = false;
        try { bad.toISOString(); } catch (e) { badRange = e instanceof RangeError; }
        var ok7 = Number.isNaN(+bad) && String(bad) === "Invalid Date" && bad.toJSON() === null && badRange;
        var symThrow = false, bigThrow = false;
        try { new Date(Symbol()); } catch (e) { symThrow = e instanceof TypeError; }
        try { new Date(1n); } catch (e) { bigThrow = e instanceof TypeError; }
        var custom = new Date(0);
        custom.valueOf = function () { return 42; };
        var ok8 = (+custom === 42) && symThrow && bigThrow;
        if (!ok1 || !ok2 || !ok3 || !ok4 || !ok5 || !ok6 || !ok7 || !ok8) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.partial, false, 'ECMA-262 Date test must converge full');
      assertEqual(trace.taintFlows.length, 0, 'Date construction, coercion, UTC getters, setters, and overrides must match ECMA-262');

      // Soundness: mutating via local setter or opaque setTime must invalidate stale concrete timestamp.
      const soundCode = `
        var d = new Date("2000-01-01T00:00:00.000Z");
        d.setTime(Number(location.search));
        if (+d !== 946684800000) {
          document.body.innerHTML = location.hash;
        }
      `;
      const soundTrace = await api.analyze(soundCode, { z3: false });
      assertEqual(soundTrace.taintFlows.length, 1, 'opaque setTime must invalidate prior concrete dateTs');
    },
  },
];

module.exports = { tests };



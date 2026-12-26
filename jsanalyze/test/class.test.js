// class.test.js — Wave 6 regression coverage.
//
// Wave 6 lands JavaScript class lowering. The parser recognises
// `class Name [extends Parent] { body }` and the body is parsed
// into MethodDefinition / PropertyDefinition nodes. The IR
// builder desugars each class into:
//
//   1. A FunctionDeclaration whose body is a synthesized block
//      of `this.field = init;` and `this.method = function(){...}`
//      statements, followed by the original constructor body.
//   2. One SetProp per static method / field, emitted after the
//      class declaration, with the class register as receiver.
//
// `new ClassName(args)` allocates a fresh ObjectRef, walks the
// (synthesised) constructor body with `this` bound to the new
// object, and returns the object. applyGetThis reads
// ctx._currentThisValue which is set by applyNew / applyCall.
// Method calls `obj.method(args)` bind `this` to the receiver
// via the same ctx._currentThisValue mechanism.
//
// The caller's state adopts the callee's heap writes after a
// constructor / method walk completes, so side effects on
// `this` inside a method are visible to subsequent reads.
//
// Known limitations (raise soundness assumptions, don't fire
// flows precisely):
//   * `extends` chain is not modeled — super lookups fall
//     through to the opaque path.
//   * Static methods / fields are SetProp'd on the class
//     register, which is a Closure. Without a heap cell for
//     the class, the writes are lost (heap-escape). Direct
//     taint through a static method body does NOT propagate
//     to its caller in this wave.
//   * Private fields (`#x`), getters/setters parse but are
//     skipped by the IR builder.

'use strict';

const { analyze } = require('../src/index.js');
const TDB = require('../src/default-typedb.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  // --- Parse acceptance ---
  {
    name: 'Wave6: empty class parses',
    fn: async () => {
      const t = await analyze('class Foo {}', { typeDB: TDB });
      assertEqual(t.partial, false);
    },
  },
  {
    name: 'Wave6: class with constructor parses',
    fn: async () => {
      const t = await analyze(
        'class Foo { constructor(x) { this.x = x; } }', { typeDB: TDB });
      assertEqual(t.partial, false);
    },
  },
  {
    name: 'Wave6: class with instance method parses',
    fn: async () => {
      const t = await analyze(
        'class Foo { constructor(x) { this.x = x; } getX() { return this.x; } }',
        { typeDB: TDB });
      assertEqual(t.partial, false);
    },
  },
  {
    name: 'Wave6: class with extends parses and walks parent ctor',
    fn: async () => {
      const t = await analyze(
        'class Parent { constructor() { this.p = 1; } } ' +
        'class Child extends Parent { constructor() { super(); this.c = 2; } } ' +
        'var x = new Child();',
        { typeDB: TDB });
      assertEqual(t.partial, false);
    },
  },
  {
    name: 'Wave6: extends — parent ctor fields visible on child instance',
    fn: async () => {
      const t = await analyze(
        'class Parent { constructor(x) { this.tainted = x; } } ' +
        'class Child extends Parent { constructor(x) { super(x); } } ' +
        'var c = new Child(location.hash); document.body.innerHTML = c.tainted;',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'Wave6: extends — parent instance method inherited',
    fn: async () => {
      const t = await analyze(
        'class Parent { ' +
        '  constructor(x) { this.x = x; this.getX = function() { return this.x; }; } ' +
        '} ' +
        'class Child extends Parent { ' +
        '  constructor(x) { super(x); } ' +
        '} ' +
        'var c = new Child(location.hash); document.body.innerHTML = c.getX();',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'Wave6: extends chain of 3 classes',
    fn: async () => {
      const t = await analyze(
        'class A { constructor(x) { this.a = x; } } ' +
        'class B extends A { constructor(x) { super(x); } } ' +
        'class C extends B { constructor(x) { super(x); } } ' +
        'var c = new C(location.hash); document.body.innerHTML = c.a;',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'Wave6: super.method(args) reads inherited method via this',
    fn: async () => {
      // Parent installs getTaint on this; Child extends and
      // can call `super.getTaint()` which reads the inherited
      // method on the instance.
      const t = await analyze(
        'class Parent { ' +
        '  constructor(x) { this.x = x; this.getTaint = function() { return this.x; }; } ' +
        '} ' +
        'class Child extends Parent { ' +
        '  constructor(x) { super(x); } ' +
        '  echo() { return super.getTaint(); } ' +
        '} ' +
        'var c = new Child(location.hash); document.body.innerHTML = c.echo();',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1);
    },
  },

  // --- Instantiation ---
  {
    name: 'Wave6: new Foo() returns an object',
    fn: async () => {
      const t = await analyze(
        'class Foo { constructor() { this.x = 1; } } var f = new Foo();',
        { typeDB: TDB });
      assertEqual(t.partial, false);
    },
  },

  // --- Taint flows through class fields / methods ---
  {
    name: 'Wave6: constructor field write + instance read flows taint',
    fn: async () => {
      const t = await analyze(
        'class Foo { constructor(x) { this.x = x; } } ' +
        'var f = new Foo(location.hash); document.body.innerHTML = f.x;',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'Wave6: instance method returning tainted field',
    fn: async () => {
      const t = await analyze(
        'class Foo { ' +
        '  constructor(x) { this.x = x; } ' +
        '  getX() { return this.x; } ' +
        '} ' +
        'var f = new Foo(location.hash); document.body.innerHTML = f.getX();',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'Wave6: instance method with safe return produces no flow',
    fn: async () => {
      const t = await analyze(
        'class Foo { ' +
        '  constructor(x) { this.x = x; } ' +
        '  getSafe() { return "ok"; } ' +
        '} ' +
        'var f = new Foo(location.hash); document.body.innerHTML = f.getSafe();',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 0);
    },
  },
  {
    name: 'Wave6: class expression works',
    fn: async () => {
      const t = await analyze(
        'var Foo = class { constructor(x) { this.x = x; } }; ' +
        'var f = new Foo(location.hash); document.body.innerHTML = f.x;',
        { typeDB: TDB });
      // Class expressions parse; if f.x propagates taint this
      // fires; otherwise we still want partial=false.
      assertEqual(t.partial, false);
    },
  },
  {
    name: 'ES6 class: O:cls: prototype.constructor, Object.create(C.prototype).constructor, and non-enumerable keys',
    fn: async () => {
      const t = await analyze(
        'class C { m() { return 1; } }\n' +
        'var a = new C();\n' +
        'var b = Object.create(C.prototype);\n' +
        'if (C.prototype.constructor === C && a.constructor === C && b.constructor === C && ' +
        '    Object.keys(C.prototype).indexOf("constructor") === -1 && ' +
        '    Object.getOwnPropertyNames(C.prototype).indexOf("constructor") !== -1) {\n' +
        '  document.body.innerHTML = location.hash;\n' +
        '}',
        { typeDB: TDB, z3: false });
      assertEqual(t.partial, false);
      assertEqual(t.taintFlows.length, 1, 'C.prototype.constructor, inst.constructor, Object.create(C.prototype).constructor, and key enumerability must hold per ECMA-262');
    },
  },
  {
    name: 'ES6 class: repeated (new this.constructor).clone() preserves classChain across joinObject folds',
    fn: async () => {
      const t = await analyze(
        'class Mat {\n' +
        '  constructor() { this.v = ""; }\n' +
        '  from(s) { this.v = s; return this; }\n' +
        '  clone() { return (new this.constructor).from(this.v); }\n' +
        '}\n' +
        'function cloneVal(x) { return x.clone(); }\n' +
        'var m0 = new Mat().from("safe");\n' +
        'var m1 = cloneVal(m0);\n' +
        'var m2 = cloneVal(m0);\n' +
        'var m3 = cloneVal(m2).from(location.hash);\n' +
        'var m4 = cloneVal(m3);\n' +
        'document.body.innerHTML = m4.v;',
        { typeDB: TDB, z3: false });
      assertEqual(t.partial, false);
      assertEqual(t.taintFlows.length, 1, 'classChain must survive repeated cloning folds so new this.constructor succeeds on cloned instances');
    },
  },
  {
    name: 'ES6 class extends Function: super(), default derived ctor, super.method(), super getter, and instanceof',
    fn: async () => {
      const t = await analyze(
        'function Base(x) { this.baseVal = x; }\n' +
        'Base.prototype.wrap = function(y) { return this.baseVal + ":" + y; };\n' +
        'Object.defineProperty(Base.prototype, "tag", { get: function() { return this.baseVal; } });\n' +
        'class Derived extends Base {\n' +
        '  constructor(x) { super(x); this.own = 1; }\n' +
        '  wrap(y) { return super.wrap(y); }\n' +
        '  readTag() { return super.tag; }\n' +
        '}\n' +
        'class ImplicitDerived extends Base {}\n' +
        'var d = new Derived(location.hash);\n' +
        'var i = new ImplicitDerived(location.search);\n' +
        'if (d instanceof Base && i instanceof Base) {\n' +
        '  document.body.innerHTML = d.wrap("ok");\n' +
        '  document.body.innerHTML = d.readTag();\n' +
        '  document.body.innerHTML = i.baseVal;\n' +
        '}',
        { typeDB: TDB, z3: false });
      assertEqual(t.partial, false);
      assertEqual(t.taintFlows.length, 3, 'super(), super.method(), super getter, default derived ctor, and instanceof Base must all work when extending a function');
    },
  },
  {
    name: 'host/WebIDL instanceof UserCtor: prunes dead window/DOM instanceof branches while staying sound under custom elements and setPrototypeOf',
    fn: async () => {
      // 1. Sloppy-mode ctor guard: window instanceof Wrap and HTMLElement instanceof Wrap are provably false.
      const t1 = await analyze(
        'function Wrap(el) {\n' +
        '  if (el instanceof Wrap) { document.getElementById("dead1").innerHTML = location.hash; return el; }\n' +
        '  if (!(this instanceof Wrap)) return new Wrap(el);\n' +
        '  if (this.location) { document.getElementById("dead2").innerHTML = location.hash; }\n' +
        '  this.el = el;\n' +
        '}\n' +
        'var w = Wrap(document.getElementById("out"));\n' +
        'w.el.innerHTML = location.hash;\n',
        { typeDB: TDB, z3: false });
      assertEqual(t1.partial, false);
      assertEqual(t1.taintFlows.length, 1, 'only live w.el.innerHTML must fire; dead window/HTMLElement instanceof Wrap branches must be pruned');

      // 2. Custom element subclass (single and multi-level): Node/HTMLElement instanceof MyEl/DeepEl must NOT be falsely pruned.
      const t2 = await analyze(
        'class MyEl extends HTMLElement {}\n' +
        'class DeepEl extends MyEl {}\n' +
        'var n = document.body.firstChild;\n' +
        'if (Object.getPrototypeOf(MyEl.prototype) !== HTMLElement.prototype) document.getElementById("badproto").innerHTML = location.hash;\n' +
        'if (n instanceof MyEl) document.body.innerHTML = location.hash;\n' +
        'if (n instanceof DeepEl) document.body.innerHTML = location.search;\n',
        { typeDB: TDB, z3: false });
      assertEqual(t2.partial, false);
      assertEqual(t2.taintFlows.length, 2, 'Node instanceof MyEl/DeepEl must remain reachable and Object.getPrototypeOf(MyEl.prototype) must be HTMLElement.prototype');

      // 3. Object.setPrototypeOf on a builtin prototype must remain sound.
      const t3 = await analyze(
        'function Custom() {}\n' +
        'Object.setPrototypeOf(HTMLElement.prototype, Custom.prototype);\n' +
        'var el = document.body.firstChild;\n' +
        'if (el instanceof Custom) document.body.innerHTML = location.hash;\n',
        { typeDB: TDB, z3: false });
      assertEqual(t3.partial, false);
      assertEqual(t3.taintFlows.length, 1, 'Object.setPrototypeOf(HTMLElement.prototype, Custom.prototype) must keep el instanceof Custom reachable');

      // 4. Cached callee before/after el.__proto__ = Custom.prototype must invalidate summary cache soundly.
      const t4 = await analyze(
        'function Custom() {}\n' +
        'function check(el) { if (el instanceof Custom) document.body.innerHTML = location.hash; }\n' +
        'var el = document.body.firstChild;\n' +
        'check(el);\n' +
        'el.__proto__ = Custom.prototype;\n' +
        'check(el);\n',
        { typeDB: TDB, z3: false });
      assertEqual(t4.partial, false);
      assertEqual(t4.taintFlows.length, 1, 'mutating el.__proto__ must invalidate cached instanceof summary and report the flow');
    },
  },
  {
    name: 'ctor summary cache: fresh-this alpha canonicalization, valId canonicalization, and field-granular readSnap/patches',
    fn: async () => {
      // 1. Cross-site & cross-call-stack fresh-this alpha canonicalization + self-ref remap.
      const t1 = await analyze(`
        function Box(v) {
          this.val = v;
          this.self = this;
        }
        function makeA(x) { return new Box(x); }
        function makeB(x) { return new Box(x); }
        var b1 = makeA("safe");
        var b2 = makeB("safe");
        var b3 = new Box("safe");
        var b4 = makeA(location.hash);
        if (b1.self !== b1 || b2.self !== b2 || b1 === b2) {
          document.getElementById("impossible").innerHTML = location.hash;
        }
        document.getElementById("c1").innerHTML = b1.self.val + b2.self.val + b3.self.val;
        document.getElementById("c2").innerHTML = b4.self.val;
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t1.partial, false, 'ctor canonicalization test must converge');
      assertEqual(t1.taintFlows.length, 1,
        'only b4.self.val must taint #c2 while distinct instances keep exact self-identity');
      const boxSpot = t1.stats.hotspots.find(h => h.name === 'Box');
      assert(boxSpot && boxSpot.summaryHits >= 2,
        'Box must hit site-free canonical ctor summary across makeA, makeB, and direct new Box, got: ' +
        JSON.stringify(boxSpot && { hits: boxSpot.summaryHits, miss: boxSpot.summaryMisses, hk: boxSpot.hitKinds, mr: boxSpot.missReasons }));

      // 2. valId canonicalization: repeated calls passing opaque parameters with
      //    distinct call-scoped valIds must reuse the constructor summary.
      const t2 = await analyze(`
        function Wrap(el) {
          this.target = el;
          this.kind = "wrap";
        }
        function wrap1(a) { return new Wrap(a); }
        function wrap2(b) { return new Wrap(b); }
        var w1 = wrap1(window.opaqueObj);
        var w2 = wrap2(window.opaqueObj);
        var w3 = wrap1(window.opaqueObj);
        document.getElementById("out").innerHTML = w1.kind + w2.kind + w3.kind;
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t2.partial, false);
      assertEqual(t2.taintFlows.length, 0);
      const wrapSpot = t2.stats.hotspots.find(h => h.name === 'Wrap');
      assert(wrapSpot && wrapSpot.summaryHits >= 2,
        'Wrap must hit ctor cache across distinct param valIds, got: ' +
        JSON.stringify(wrapSpot && { hits: wrapSpot.summaryHits, miss: wrapSpot.summaryMisses, mr: wrapSpot.missReasons }));

      // 3. Field-granular readSnap: mutating an UNREAD config field must NOT
      //    invalidate the ctor cache, while mutating a READ field MUST invalidate
      //    and detect the taint flow.
      const t3 = await analyze(`
        var cfg = { used: "clean", unrelated: 0 };
        function Item() {
          this.out = cfg.used;
        }
        var i1 = new Item();
        cfg.unrelated = 1;
        var i2 = new Item();
        cfg.unrelated = 2;
        var i3 = new Item();
        cfg.used = location.hash;
        var i4 = new Item();
        document.getElementById("safe").innerHTML = i1.out + i2.out + i3.out;
        document.getElementById("vuln").innerHTML = i4.out;
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t3.partial, false);
      assertEqual(t3.taintFlows.length, 1, 'i4.out must detect tainted cfg.used while i1..i3 stay clean');
      const itemSpot = t3.stats.hotspots.find(h => h.name === 'Item');
      assert(itemSpot && itemSpot.summaryHits >= 2,
        'Item must hit ctor cache across unrelated cfg.unrelated mutations via fieldReadSnap, got: ' +
        JSON.stringify(itemSpot && { hits: itemSpot.summaryHits, miss: itemSpot.summaryMisses, mr: itemSpot.missReasons, hcd: itemSpot.sampleHeapCellDiff }));

      // 4. Shape-splitting constructors must cache `shapeSplitCells` (zero
      //    `ctor:shapeSplit` store skips) and preserve correlated property
      //    shapes on canonical cache hits across distinct call sites.
      const t4 = await analyze(`
        function Result(flag, val) {
          if (flag) {
            this.ok = true;
            this.value = val;
            return;
          }
          this.ok = false;
          this.err = "fail";
        }
        function buildA(f, v) { return new Result(f, v); }
        function buildB(f, v) { return new Result(f, v); }
        var r1 = buildA(window.cond1, location.hash);
        var r2 = buildB(window.cond2, location.hash);
        var r3 = new Result(window.cond3, "safe");
        if (r1.ok === false) {
          document.getElementById("dead1").innerHTML = r1.value;
        }
        if (r2.ok === false) {
          document.getElementById("dead2").innerHTML = r2.value;
        }
        if (r2.ok === true) {
          document.getElementById("live2").innerHTML = r2.value;
        }
        if (r3.ok === true) {
          document.getElementById("clean3").innerHTML = r3.value;
        }
      `, { typeDB: TDB, z3: false, profile: true });
      assertEqual(t4.partial, false, 'shapeSplit ctor cache test must converge');
      assertEqual(t4.taintFlows.length, 1,
        'cached shapeSplit replay must keep r2.ok=true/value correlated and suppress ok===false branches');
      const resSpot = t4.stats.hotspots.find(h => h.name === 'Result');
      assert(resSpot && resSpot.summaryHits >= 1,
        'Result must hit ctor summary cache across buildA/buildB despite shapeSplit, got: ' +
        JSON.stringify(resSpot && { hits: resSpot.summaryHits, miss: resSpot.summaryMisses, hk: resSpot.hitKinds, mr: resSpot.missReasons }));
      const skips = t4.stats.cache && t4.stats.cache.summaryStoreSkips;
      assert(!skips || !skips['ctor:shapeSplit'],
        'shapeSplit constructors must be cached rather than skipped, got skips: ' + JSON.stringify(skips));
    },
  },
];

module.exports = { tests };

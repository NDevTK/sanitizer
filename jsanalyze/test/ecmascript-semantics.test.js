// ecmascript-semantics.test.js — comprehensive tests for core & modern
// ECMAScript semantics (precise try/catch/finally, await rejections,
// custom Symbol.iterator/Symbol.asyncIterator, for await..of, two-way
// generators, ToPrimitive/ToPropertyKey, private scoping & #x in obj,
// new.target, super[key], object-literal super, property descriptors &
// Object.freeze/seal, Proxy traps & revocable, Reflect.*, dynamic import,
// import.meta, with(obj), TypedArray/ArrayBuffer/DataView, tagged template
// .raw & String.raw, ES2025 Iterator Helpers & RegExp.escape, ES2026 using).

'use strict';

const { assert, assertEqual } = require('./run.js');
const { analyze } = require('../src/index.js');

const tests = [
  {
    name: 'ECMA: precise try/catch/finally — mid-try throw state, dead post-throw & dead catch pruning, nested finally propagation',
    async fn() {
      // 1. Mid-try definite throw preserves mid-try assignment and prunes post-throw code.
      const r1 = await analyze([
        'function fail(msg) { throw new Error(msg); }',
        'let x = "before";',
        'try {',
        '  x = "mid";',
        '  fail(location.hash);',
        '  x = "after";',
        '  document.getElementById("dead").innerHTML = location.search;',
        '} catch (e) {',
        '  if (x === "mid") document.getElementById("hit").innerHTML = e.message;',
        '}',
        'if (x !== "mid") document.getElementById("bad").innerHTML = location.hash;',
      ].join('\n'));
      assertEqual(r1.taintFlows.length, 1, 'only catch hit with x==="mid" should fire, got ' + r1.taintFlows.length);
      assertEqual(r1.taintFlows[0].sink.location.line, 9);

      // 2. Pure non-throwing helper prunes dead catch block completely.
      const r2 = await analyze([
        'function safe(n) { return n + 1; }',
        'let out = "clean";',
        'try {',
        '  const v = safe(41);',
        '  if (v === 42) out = "ok";',
        '} catch (e) {',
        '  out = location.hash;',
        '}',
        'document.body.innerHTML = out;',
      ].join('\n'));
      assertEqual(r2.taintFlows.length, 0, 'provably non-throwing try must prune dead catch');

      // 3. Nested try/finally runs cleanup and rethrows definite callee throw to outer catch, skipping post-finally dead code.
      const r3 = await analyze([
        'function boom(v) { throw new TypeError(v); }',
        'let cleaned = false;',
        'try {',
        '  try {',
        '    boom(location.hash);',
        '    document.getElementById("dead1").innerHTML = location.search;',
        '  } finally {',
        '    cleaned = true;',
        '  }',
        '  document.getElementById("dead2").innerHTML = location.search;',
        '} catch (e) {',
        '  if (cleaned) document.getElementById("outer").innerHTML = e.message;',
        '}',
      ].join('\n'));
      assertEqual(r3.taintFlows.length, 1, 'definite throw through finally reaches outer catch only');
      assertEqual(r3.taintFlows[0].sink.location.line, 12);

      // 4. Concrete JSON.parse / decodeURIComponent / atob: valid folds cleanly, invalid definitely throws.
      const r4 = await analyze([
        'let a = "safe";',
        'try {',
        '  JSON.parse("{invalid");',
        '  a = location.hash;',
        '} catch (e) {}',
        'document.getElementById("a").innerHTML = a;',
        'let b = "safe";',
        'try {',
        '  const parsed = JSON.parse(\'{"ok":"clean","arr":[1,2]}\');',
        '  if (parsed.ok === "clean" && parsed.arr[1] === 2) b = "fine";',
        '} catch (e) {',
        '  b = location.hash;',
        '}',
        'document.getElementById("b").innerHTML = b;',
        'let c = "safe";',
        'try {',
        '  decodeURIComponent("%ZZ");',
        '  c = location.hash;',
        '} catch (e) {}',
        'document.getElementById("c").innerHTML = c;',
      ].join('\n'));
      assertEqual(r4.taintFlows.length, 0, 'concrete JSON.parse/decodeURIComponent fold & definite-throw prune dead branches');
    },
  },

  {
    name: 'ECMA: await rejections in try/catch and Promise executor/then/catch/finally throw-to-rejection semantics',
    async fn() {
      // 1. await Promise.reject routes to catch and prunes statements after await.
      const r1 = await analyze([
        'async function run() {',
        '  let step = "init";',
        '  try {',
        '    step = "before-await";',
        '    await Promise.reject(location.hash);',
        '    document.getElementById("dead").innerHTML = location.search;',
        '  } catch (e) {',
        '    if (step === "before-await") document.getElementById("caught").innerHTML = e;',
        '  }',
        '}',
        'run();',
      ].join('\n'));
      assertEqual(r1.taintFlows.length, 1);
      assertEqual(r1.taintFlows[0].sink.location.line, 8);

      // 2. Synchronous throw inside new Promise executor and inside .then() converts to rejection.
      const r2 = await analyze([
        'new Promise(() => { throw location.hash; }).catch(e => {',
        '  document.getElementById("a").innerHTML = e;',
        '});',
        'Promise.resolve(location.hash)',
        '  .then(v => { throw new Error(v); })',
        '  .catch(e => { document.getElementById("b").innerHTML = e.message; });',
        'Promise.resolve("safe").catch(() => {',
        '  document.getElementById("dead").innerHTML = location.hash;',
        '});',
      ].join('\n'));
      assertEqual(r2.taintFlows.length, 2, 'executor throw + then throw caught; resolved .catch pruned');
      assertEqual(r2.taintFlows[0].sink.location.line, 2);
      assertEqual(r2.taintFlows[1].sink.location.line, 6);
    },
  },

  {
    name: 'ECMA: computed class [Symbol.iterator] & accessors, custom iterables in for..of / spread / Array.from, and infinite iterator termination',
    async fn() {
      const r1 = await analyze([
        'const KEY = "val";',
        'class Bag {',
        '  constructor(x) { this._items = ["safe", x]; this._v = x; }',
        '  get [KEY]() { return this._v; }',
        '  [Symbol.iterator]() {',
        '    let i = 0;',
        '    const arr = this._items;',
        '    return {',
        '      next() {',
        '        if (i < arr.length) return { value: arr[i++], done: false };',
        '        return { value: undefined, done: true };',
        '      }',
        '    };',
        '  }',
        '}',
        'const bag = new Bag(location.hash);',
        'const arr1 = [...bag];',
        'const arr2 = Array.from(bag);',
        'const out = [];',
        'for (const item of bag) out.push(item);',
        'document.getElementById("s1").innerHTML = arr1[0];',
        'document.getElementById("h1").innerHTML = arr1[1];',
        'document.getElementById("h2").innerHTML = arr2[1];',
        'document.getElementById("h3").innerHTML = out[1];',
        'document.getElementById("h4").innerHTML = bag.val;',
      ].join('\n'));
      assertEqual(r1.taintFlows.length, 4, 'spread, Array.from, for..of, and computed getter each find exact taint');
      assertEqual(r1.taintFlows.map(f => f.sink.location.line).join(','), '22,23,24,25');

      // Infinite custom iterator must terminate cleanly via program-derived threshold widening.
      const rInf = await analyze([
        'const inf = {',
        '  [Symbol.iterator]() {',
        '    let i = 0;',
        '    return { next() { return { value: i++ === 0 ? location.hash : "x", done: false }; } };',
        '  }',
        '};',
        'for (const v of inf) { document.body.innerHTML = v; break; }',
      ].join('\n'));
      assertEqual(rInf.partial, false, 'infinite custom iterator terminates cleanly');
      assert(rInf.taintFlows.length >= 1, 'tainted item from infinite iterator still detected');
    },
  },

  {
    name: 'ECMA: for await..of over [Symbol.asyncIterator] and Promise arrays',
    async fn() {
      const r = await analyze([
        'const stream = {',
        '  [Symbol.asyncIterator]() {',
        '    let idx = 0;',
        '    const chunks = ["clean", location.hash];',
        '    return {',
        '      async next() {',
        '        if (idx < chunks.length) return { value: chunks[idx++], done: false };',
        '        return { value: undefined, done: true };',
        '      }',
        '    };',
        '  }',
        '};',
        'async function consume() {',
        '  const seen = [];',
        '  for await (const chunk of stream) seen.push(chunk);',
        '  document.getElementById("s").innerHTML = seen[0];',
        '  document.getElementById("h").innerHTML = seen[1];',
        '  const ps = [Promise.resolve("ok"), Promise.resolve(location.search)];',
        '  const vals = [];',
        '  for await (const p of ps) vals.push(p);',
        '  document.getElementById("s2").innerHTML = vals[0];',
        '  document.getElementById("h2").innerHTML = vals[1];',
        '}',
        'consume();',
      ].join('\n'));
      assertEqual(r.taintFlows.length, 2, 'for await..of tracks exact elements for asyncIterator and Promise arrays');
      assertEqual(r.taintFlows.map(f => f.sink.location.line).join(','), '17,22');
    },
  },

  {
    name: 'ECMA: generators — exact step cursor, return value, two-way next(arg), return(v), throw(e), yield* custom iterable',
    async fn() {
      const r = await analyze([
        'function* echo() {',
        '  const first = yield "safe";',
        '  yield first;',
        '  return "done-val";',
        '}',
        'const g = echo();',
        'const a = g.next();',
        'const b = g.next(location.hash);',
        'const c = g.next();',
        'if (!a.done && !b.done && c.done && c.value === "done-val") {',
        '  document.getElementById("s").innerHTML = a.value;',
        '  document.getElementById("h").innerHTML = b.value;',
        '}',
        'function* catcher() {',
        '  try { yield "init"; } catch (e) { yield e; }',
        '}',
        'const gc = catcher();',
        'gc.next();',
        'const caught = gc.throw(location.search);',
        'document.getElementById("h2").innerHTML = caught.value;',
      ].join('\n'));
      assertEqual(r.taintFlows.length, 2, 'two-way next(arg) and generator.throw(e) both tracked cleanly');
      assertEqual(r.taintFlows.map(f => f.sink.location.line).join(','), '12,20');
    },
  },

  {
    name: 'ECMA: ToPrimitive ([Symbol.toPrimitive], toString/valueOf), ToPropertyKey, String/Number/BigInt + string',
    async fn() {
      const r = await analyze([
        'const smart = {',
        '  [Symbol.toPrimitive](hint) {',
        '    if (hint === "string") return location.hash;',
        '    if (hint === "number") return 42;',
        '    return "default-safe";',
        '  }',
        '};',
        'document.getElementById("s1").innerHTML = "" + smart;',
        'document.getElementById("h1").innerHTML = `${smart}`;',
        'document.getElementById("h2").innerHTML = String(smart);',
        'if (+smart !== 42 || Number(smart) !== 42) {',
        '  document.getElementById("dead").innerHTML = location.hash;',
        '}',
        'const customKey = { toString() { return "innerHTML"; } };',
        'document.getElementById("h3")[customKey] = location.hash;',
        'const valOfFirst = { valueOf() { return "safe"; }, toString() { return location.hash; } };',
        'document.getElementById("s2").innerHTML = "" + valOfFirst;',
        'document.getElementById("h4").innerHTML = `${valOfFirst}`;',
        'if ((1n + "px") !== "1px") document.getElementById("dead2").innerHTML = location.hash;',
      ].join('\n'));
      assertEqual(r.taintFlows.length, 4, 'template vs + vs String vs ToPropertyKey distinguish exact hints');
      assertEqual(r.taintFlows.map(f => f.sink.location.line).join(','), '9,10,15,18');
    },
  },

  {
    name: 'ECMA: class private scoping, #x in obj brand check, new.target, static inheritance, instanceof, super[key], object-literal super',
    async fn() {
      const r = await analyze([
        'class Base {',
        '  #secret = "safe";',
        '  constructor() {',
        '    if (new.target === Sub) this.#secret = location.hash;',
        '  }',
        '  static hasBase(o) { return #secret in o; }',
        '  readBase() { return this.#secret; }',
        '  greet() { return "hi"; }',
        '}',
        'class Sub extends Base {',
        '  #secret = "sub-safe";',
        '  static hasSub(o) { return #secret in o; }',
        '  readSub() { return this.#secret; }',
        '  callParent(m) { return super[m](); }',
        '}',
        'const base = new Base();',
        'const sub = new Sub();',
        'if (Base.hasBase(sub) && Sub.hasBase(sub) && !Sub.hasSub(base) && Sub.hasSub(sub) &&',
        '    sub instanceof Base && !(base instanceof Sub) &&',
        '    Object.keys(sub).length === 0 && sub.callParent("greet") === "hi") {',
        '  document.getElementById("s1").innerHTML = base.readBase();',
        '  document.getElementById("s2").innerHTML = sub.readSub();',
        '  document.getElementById("h1").innerHTML = sub.readBase();',
        '}',
        'const proto = { getHtml() { return location.search; } };',
        'const obj = { __proto__: proto, render() { return super.getHtml(); } };',
        'document.getElementById("h2").innerHTML = obj.render();',
      ].join('\n'));
      assertEqual(r.taintFlows.length, 2, 'private isolation, #in, new.target, super[k], and object-literal super exact');
      assertEqual(r.taintFlows.map(f => f.sink.location.line).join(','), '23,27');
    },
  },

  {
    name: 'ECMA: property descriptors (enumerable/writable), Object.freeze/seal/preventExtensions/create(p,props)/getOwnPropertyDescriptor/Symbols',
    async fn() {
      const r = await analyze([
        'const o = { visible: "safe" };',
        'Object.defineProperty(o, "hidden", { value: location.hash });',
        'o.hidden = "clean";',
        'const copy = { ...o };',
        'document.getElementById("s1").innerHTML = copy.hidden;',
        'const keys = Object.keys(o);',
        'const names = Object.getOwnPropertyNames(o);',
        'if (keys.length === 1 && names.length === 2) {',
        '  document.getElementById("h1").innerHTML = o.hidden;',
        '}',
        'const f = Object.freeze({ x: "safe" });',
        'f.x = location.hash;',
        'delete f.x;',
        'document.getElementById("s2").innerHTML = f.x;',
        'const c = Object.create(null, { k: { value: location.search, enumerable: true } });',
        'const d = Object.getOwnPropertyDescriptor(c, "k");',
        'if (d.enumerable === true && d.writable === false && Object.isFrozen(f) && Object.isSealed(f) && !Object.isExtensible(f)) {',
        '  document.getElementById("h2").innerHTML = d.value;',
        '}',
      ].join('\n'));
      assertEqual(r.taintFlows.length, 2, 'non-enumerable hidden from spread/keys, non-writable & frozen immutable');
      assertEqual(r.taintFlows.map(f => f.sink.location.line).join(','), '9,18');
    },
  },

  {
    name: 'ECMA: Proxy traps (apply, construct, has, deleteProperty, ownKeys, getPrototypeOf), Proxy.revocable().revoke(), and Reflect.*',
    async fn() {
      const r = await analyze([
        'const pFn = new Proxy(() => "safe", { apply(t, thisArg, args) { return args[0]; } });',
        'document.getElementById("h1").innerHTML = pFn(location.hash);',
        'class C { constructor() { this.v = "safe"; } }',
        'const PC = new Proxy(C, { construct(T, args) { return { v: args[0] }; } });',
        'document.getElementById("h2").innerHTML = new PC(location.hash).v;',
        'const target = { a: location.hash };',
        'const proxy = new Proxy(target, {',
        '  has(t, k) { return k === "yes"; },',
        '  deleteProperty(t, k) { t.removed = k; return true; },',
        '  ownKeys() { return ["x", "y"]; },',
        '});',
        'if (("yes" in proxy) && !("a" in proxy) && Reflect.has(proxy, "yes")) {',
        '  delete proxy.a;',
        '  if (target.removed === "a" && Reflect.ownKeys(proxy)[0] === "x") {',
        '    document.getElementById("h3").innerHTML = target.a;',
        '  }',
        '}',
        'const { proxy: rp, revoke } = Proxy.revocable({ v: location.hash }, {});',
        'revoke();',
        'let res = "safe";',
        'try {',
        '  res = rp.v;',
        '  document.getElementById("dead").innerHTML = location.search;',
        '} catch (e) {',
        '  res = "caught-revoked";',
        '}',
        'document.getElementById("s").innerHTML = res;',
      ].join('\n'));
      assertEqual(r.taintFlows.length, 3, 'apply, construct, has, deleteProperty, ownKeys, and revoked TypeError');
      assertEqual(r.taintFlows.map(f => f.sink.location.line).join(','), '2,5,15');
    },
  },

  {
    name: 'ECMA: dynamic import(), import.meta.url, with(obj), TypedArray/ArrayBuffer, String.raw, parseInt, RegExp.escape',
    async fn() {
      const r = await analyze({
        'dep.mjs': 'export const payload = location.hash; export const safe = "ok";',
        'entry.mjs': [
          'async function main() {',
          '  const mod = await import("./dep.mjs");',
          '  document.getElementById("h1").innerHTML = mod.payload;',
          '  document.getElementById("s1").innerHTML = mod.safe;',
          '  const scope = { val: mod.payload, out: "clean" };',
          '  with (scope) {',
          '    document.getElementById("h2").innerHTML = val;',
          '    out = mod.payload;',
          '  }',
          '  document.getElementById("h3").innerHTML = scope.out;',
          '  const ab = new ArrayBuffer(8);',
          '  const ta = new Uint8Array(ab);',
          '  ta.set([7, 8, 9], 2);',
          '  const sub = ta.subarray(2, 4);',
          '  if (import.meta.url === "entry.mjs" && ArrayBuffer.isView(ta) && sub[0] === 7 && sub[1] === 8 &&',
          '      String.raw`a\\nb` === "a\\\\nb" && parseInt("ff", 16) === 255 && RegExp.escape(".+") === "\\\\.\\\\+") {',
          '    document.getElementById("h4").innerHTML = mod.payload;',
          '  }',
          '  import(location.search);',
          '}',
          'main();',
        ].join('\n'),
      });
      assertEqual(r.taintFlows.length, 5, 'dynamic import, with(obj), import.meta, TypedArray, String.raw, RegExp.escape');
      assertEqual(r.taintFlows.map(f => f.sink.location.line).join(','), '3,7,10,17,19');
    },
  },

  {
    name: 'ECMA: ES2025 Iterator Helpers (Iterator.from, map, filter, take, drop, flatMap, reduce, toArray) & ES2026 using / await using',
    async fn() {
      const r1 = await analyze([
        'const arr = Iterator.from(["skip", "safe", location.hash, "extra"])',
        '  .drop(1)',
        '  .take(2)',
        '  .filter(x => x !== "safe")',
        '  .map(x => "<b>" + x + "</b>")',
        '  .toArray();',
        'document.getElementById("h1").innerHTML = arr[0];',
        'const sum = Iterator.from([1, 2, 3]).flatMap(x => [x, x * 10]).reduce((a, b) => a + b, 0);',
        'if (sum !== 66) document.getElementById("dead").innerHTML = location.hash;',
      ].join('\n'));
      assertEqual(r1.taintFlows.length, 1, 'ES2025 Iterator helper chain preserves exact elements and folds reduce');
      assertEqual(r1.taintFlows[0].sink.location.line, 7);

      const r2 = await analyze([
        'const order = [];',
        '{',
        '  using a = {',
        '    [Symbol.dispose]() { order.push("a"); }',
        '  };',
        '  using b = {',
        '    payload: location.hash,',
        '    [Symbol.dispose]() { order.push("b"); document.getElementById("h1").innerHTML = this.payload; }',
        '  };',
        '}',
        'if (order[0] !== "b" || order[1] !== "a") {',
        '  document.getElementById("dead").innerHTML = location.search;',
        '}',
        'async function asyncScope() {',
        '  await using res = {',
        '    data: location.search,',
        '    async [Symbol.asyncDispose]() { document.getElementById("h2").innerHTML = this.data; }',
        '  };',
        '}',
        'asyncScope();',
      ].join('\n'));
      assertEqual(r2.taintFlows.length, 2, 'using & await using dispose in LIFO order on scope exit');
      assertEqual(r2.taintFlows.map(f => f.sink.location.line).join(','), '8,17');
    },
  },

  {
    name: 'ECMA: optional chaining (?.prop, ?.[k], ?.()) short-circuits entire chain while parenthesized (a?.b).c breaks chain and throws',
    async fn() {
      const r = await analyze([
        'const empty = undefined;',
        'let sideEffect = "safe";',
        'function mark() { sideEffect = location.hash; return "x"; }',
        'const v1 = empty?.a.b(mark()).c;',
        'const v2 = empty?.[mark()];',
        'const fn = null;',
        'const v3 = fn?.(mark());',
        'if (v1 === undefined && v2 === undefined && v3 === undefined) {',
        '  document.getElementById("s1").innerHTML = sideEffect;',
        '}',
        'let threw = false;',
        'try {',
        '  (empty?.a).b;',
        '  document.getElementById("dead").innerHTML = location.hash;',
        '} catch (e) {',
        '  threw = true;',
        '}',
        'const live = { inner: { get(x) { return x; } } };',
        'if (threw) {',
        '  document.getElementById("h1").innerHTML = live?.inner.get(location.hash);',
        '}',
      ].join('\n'));
      assertEqual(r.taintFlows.length, 1, 'optional chain short-circuits without side effects; (empty?.a).b throws; live chain returns taint');
      assertEqual(r.taintFlows[0].sink.location.line, 20);
    },
  },

  {
    name: 'ECMA: Symbol equality vs JSON.parse, intrinsic prototype instanceof, primitive __proto__, Object.getOwnPropertyDescriptors, and Symbol hasOwnProperty',
    async fn() {
      const r = await analyze([
        'const parsed = JSON.parse(location.hash.slice(1));',
        'const sym = Symbol.for("tag");',
        // 1. Symbol !== JSON.parse value (§7.2.14 / §25.5.1)
        'if (parsed === sym) document.getElementById("d1").innerHTML = location.hash;',
        // 2. Intrinsic prototype instanceof (§10.4.7 / §7.3.21)
        'if (Object.prototype instanceof Object) document.getElementById("d2").innerHTML = location.hash;',
        'if (String.prototype instanceof String) document.getElementById("d3").innerHTML = location.hash;',
        'if (String.prototype instanceof Map) document.getElementById("d4").innerHTML = location.hash;',
        'if (!(String.prototype instanceof Object)) document.getElementById("d5").innerHTML = location.hash;',
        // 3. jsonDecoded object instanceof Map is definitely false
        'if (parsed instanceof Map) document.getElementById("d6").innerHTML = location.hash;',
        // 4. Own-property Symbol check on primitives and Object.create(unknownProto) (§7.1.18 / §7.3.12)
        'const primStr = location.search;',
        'if (Object.prototype.hasOwnProperty.call(primStr, sym)) document.getElementById("d7").innerHTML = location.hash;',
        'if (Object.prototype.hasOwnProperty.call(42, sym)) document.getElementById("d8").innerHTML = location.hash;',
        'const clone = Object.create(Object.getPrototypeOf(parsed), Object.getOwnPropertyDescriptors(parsed));',
        'if (Object.prototype.hasOwnProperty.call(clone, sym)) document.getElementById("d9").innerHTML = location.hash;',
        // 5. Autoboxed primitive __proto__ resolves to intrinsic prototype (Annex B.2.2.1.1)
        'if (primStr.__proto__ !== String.prototype) document.getElementById("d10").innerHTML = location.hash;',
        'const mixed = location.search ? "a" : 1;',
        'const mp = Object.getPrototypeOf(mixed);',
        'if (mp instanceof Map) document.getElementById("d11").innerHTML = location.hash;',
        // Positive control: clone copied dynamic tainted properties via getOwnPropertyDescriptors
        'document.getElementById("live").innerHTML = clone.payload;',
      ].join('\n'), { z3: false });
      assertEqual(r.taintFlows.length, 1, 'all dead branches pruned cleanly while getOwnPropertyDescriptors preserves tainted properties');
      assertEqual(r.taintFlows[0].sink.location.line, 18);
    },
  },

  {
    name: 'ECMA: keyFresh soundness (pre-delete vs mid-loop delete), pure-JSON protoOpaque for..in, and primitive OneOf widening',
    async fn() {
      // 1. Delete BEFORE for..in snapshot must keep for..in reads in pure JSON closure
      //    (never non-enumerable Object.prototype.toString function), even when Object.prototype
      //    carries pure-JSON enumerable properties.
      const rPreDel = await analyze([
        'var a = JSON.parse(location.hash.slice(1) || "{}");',
        'var b = JSON.parse(location.search.slice(1) || "{}");',
        'delete a.x;',
        'Object.prototype.extra = b.y;',
        'var copy = Object.create(Object.getPrototypeOf(b));',
        'for (var k in b) {',
        '  copy[k] = b[k];',
        '  if (typeof b[k] === "function") document.getElementById("d1").innerHTML = location.hash;',
        '}',
        'for (var j in copy) {',
        '  if (typeof copy[j] === "function") document.getElementById("d2").innerHTML = location.hash;',
        '}',
        'document.getElementById("live").innerHTML = copy.msg;',
      ].join('\n'), { z3: false });
      assertEqual(rPreDel.partial, false);
      assertEqual(rPreDel.taintFlows.length, 1, 'pre-delete for..in stays pure JSON; only live sink fires');
      assertEqual(rPreDel.taintFlows[0].sink.location.line, 13);

      // 2. Adversarial mid-loop delete MUST invalidate the keyFresh snapshot so
      //    deleted own `toString` falling through to Object.prototype.toString is reachable.
      const rMidDel = await analyze([
        'var o = JSON.parse(location.hash.slice(1) || "{}");',
        'for (var k in o) {',
        '  delete o[k];',
        '  if (typeof o[k] === "function") {',
        '    document.getElementById("hit").innerHTML = location.hash;',
        '  }',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(rMidDel.partial, false);
      assert(rMidDel.taintFlows.length >= 1, 'mid-loop delete must invalidate keyFresh and allow Object.prototype.toString');

      // 3. Widening mixed falsy primitive OneOf subsets in a loop must stay primitive (never V.TOP / callable).
      const rFalsyWiden = await analyze([
        'var raw = JSON.parse(location.hash.slice(1) || "{}");',
        'var acc = "";',
        'for (var i = 0; i < 10; i++) {',
        '  var x = raw[i];',
        '  if (!x) {',
        '    acc = x;',
        '  } else if (x !== null && !x) {',
        '    acc = x;',
        '  }',
        '}',
        'if (typeof acc === "function") document.getElementById("dead").innerHTML = location.hash;',
      ].join('\n'), { z3: false });
      assertEqual(rFalsyWiden.partial, false);
      assertEqual(rFalsyWiden.taintFlows.length, 0, 'widened falsy primitive OneOf must never collapse to callable TOP');
    },
  },

  {
    name: 'ECMA: Function.prototype.call TypeError on non-callable, generic Array.prototype.push on plain object, ArraySpeciesCreate, and expandable opaque receiver',
    async fn() {
      const r = await analyze([
        'var j = JSON.parse(location.hash.slice(1) || "[]");',
        // 1. Function.prototype.call on a provably non-callable JSON value throws TypeError (§20.2.3.3).
        'var threwCall = false;',
        'try {',
        '  Function.prototype.call.call(j, null);',
        '  document.getElementById("d1").innerHTML = location.hash;',
        '} catch (e) {',
        '  threwCall = true;',
        '}',
        // 2. Generic Array.prototype.push on Object.create([]) returns a Number and updates length (§23.1.3.20).
        'var arrLike = Object.create([]);',
        'var pushLen = arrLike.push(location.hash);',
        'if (typeof pushLen !== "number") document.getElementById("d2").innerHTML = location.hash;',
        // 3. Single expandable untyped jsonDecoded receiver calling .join("/") dispatches to Array.prototype.join without opaque call.
        'var joined = "";',
        'try { joined = j.join("/"); } catch (e) {}',
        'if (typeof joined !== "string") document.getElementById("d3").innerHTML = location.hash;',
        // 4. Positive control: joined carries taint from j when threwCall succeeded.
        'if (threwCall) document.getElementById("live").innerHTML = joined;',
      ].join('\n'), { z3: false, profile: true });
      assertEqual(r.partial, false);
      assertEqual(r.stats.opaqueCalls.length, 0, 'zero opaque calls across Function.call TypeError, generic push, and jsonDecoded .join');
      assertEqual(r.taintFlows.length, 1, 'only the positive-control sink fires');
      assertEqual(r.taintFlows[0].sink.location.line, 15);
    },
  },

  {
    name: 'ECMA §10.2.5 F.prototype.constructor, §22.2.5.14 RegExp.test ToString, CLOSURE GET_INDEX guard, and MRAB #r recency rollover',
    async fn() {
      // 1. ES5 constructor function: new Foo().constructor === Foo, respecting override & delete.
      const rCtor = await analyze([
        'var raw = location.hash.slice(1);',
        'function Widget() { this.v = 1; }',
        'Widget.Default = { html: false };',
        'Widget.prototype.isHtml = function() { return this.constructor.Default.html; };',
        'var w = new Widget();',
        'if (w.constructor !== Widget) eval(raw);',
        'if (w.isHtml()) eval(raw);',
        // Explicit override on prototype must be honored.
        'function Alt() {}',
        'function Sub() {}',
        'Sub.prototype.constructor = Alt;',
        'if (new Sub().constructor !== Alt) eval(raw);',
        // Deleted own constructor falls back to Object.prototype.constructor (Object).
        'function DelCtor() {}',
        'delete DelCtor.prototype.constructor;',
        'if (new DelCtor().constructor === DelCtor) eval(raw);',
      ].join('\n'), { z3: false });
      assertEqual(rCtor.partial, false);
      assertEqual(rCtor.taintFlows.length, 0,
        'ECMA-262 §10.2.5 implicit F.prototype.constructor, override, and delete must hold with 0 FPs');

      // Soundness: deleted constructor falls back to Object (so `=== Object` stays reachable).
      const rDelHit = await analyze([
        'function DelCtor() {}',
        'delete DelCtor.prototype.constructor;',
        'if (new DelCtor().constructor === Object) eval(location.hash.slice(1));',
      ].join('\n'), { z3: false });
      assertEqual(rDelHit.taintFlows.length, 1,
        'deleted F.prototype.constructor must inherit Object.prototype.constructor');

      // 2. ECMA-262 §22.2.5.14 RegExp.prototype.test ToString coercion on primitives & native functions.
      const rRx = await analyze([
        'var raw = location.hash.slice(1);',
        'if (!/^null$/.test(null)) eval(raw);',
        'if (!/^undefined$/.test(undefined)) eval(raw);',
        'if (!/^42$/.test(42)) eval(raw);',
        'if (!/native code/.test(Object.prototype.toString)) eval(raw);',
      ].join('\n'), { z3: false });
      assertEqual(rRx.taintFlows.length, 0,
        'RegExp.prototype.test must apply ToString to concrete primitives and untampered built-ins');

      // 3. CLOSURE GET_INDEX with disjoint key does not spuriously yield Function.prototype methods,
      //    and sequential factory calls roll over MRAB #r allocations cleanly.
      const rRec = await analyze([
        'var raw = location.hash.slice(1);',
        'function make(v) { return { val: v }; }',
        'var a = make("safe");',
        'var b = make(raw);',
        'document.getElementById("safe").innerHTML = a.val;',
        'document.getElementById("sink").innerHTML = b.val;',
        'function fn() {}',
        'var dk = "customProp_" + Date.now();',
        'if (typeof fn[dk] === "function") eval(raw);',
      ].join('\n'), { z3: false });
      assertEqual(rRec.taintFlows.length, 1,
        'MRAB #r rollover must keep sequential factory instances distinct and CLOSURE GET_INDEX must reject disjoint Function.prototype keys');
      assertEqual(rRec.taintFlows[0].sink.location.line, 6);
    },
  },

  {
    name: 'ECMA §22.1.3 & §19.2.6: strPattern.prefix slice/indexOf/charAt folding and encoder-alphabet split/indexOf exclusion',
    async fn() {
      // 1. Exact prefix & encodeURIComponent delimiter exclusion.
      const rExact = await analyze([
        'var raw = location.hash.slice(1);',
        'var s = "a[__proto__][cmd]=" + encodeURIComponent(raw);',
        'var parts = s.split("&", 1000);',
        'var p0 = parts[0];',
        'if (parts.length !== 1) eval(raw);',
        'if (p0.indexOf("]=") !== 16) eval(raw);',
        'if (!p0.includes("]=")) eval(raw);',
        'if (p0.indexOf("[]=") !== -1) eval(raw);',
        'if (p0.includes("[]=")) eval(raw);',
        'if (p0.lastIndexOf("&") !== -1) eval(raw);',
        'if (p0.slice(0, 17) !== "a[__proto__][cmd]") eval(raw);',
        'if (p0.substring(0, 17) !== "a[__proto__][cmd]") eval(raw);',
        'if (p0.substr(2, 9) !== "__proto__") eval(raw);',
        'if (p0.charAt(1) !== "[") eval(raw);',
        'if (p0.charCodeAt(0) !== 97) eval(raw);',
        // encodeURI excludes '<' (ECMA-262 §19.2.6.4) so split("<") stays length 1.
        'var u = "https://example.com/?q=" + encodeURI(raw);',
        'if (u.split("<").length !== 1) eval(raw);',
      ].join('\n'), { z3: false });
      assertEqual(rExact.partial, false);
      assertEqual(rExact.taintFlows.length, 0,
        'prefix slices, indexOf, charAt, and excluded-delimiter splits must fold cleanly with 0 FPs');

      // 2. Soundness: unencoded concatenation may contain '&', and encodeURI preserves '&'.
      const rSound = await analyze([
        'var raw = location.hash.slice(1);',
        'var unenc = ("a=1" + raw).split("&");',
        'if (unenc.length > 1) eval(raw);',
        'var uri = ("a=1" + encodeURI(raw)).split("&");',
        'if (uri.length > 1) document.getElementById("s").innerHTML = raw;',
      ].join('\n'), { z3: false });
      assertEqual(rSound.partial, false);
      assertEqual(rSound.taintFlows.length, 2,
        'both unencoded split("&") and encodeURI split("&") must remain multi-piece reachable');
    },
  },

  {
    name: 'ECMA §13.2.8.4 / §22.2.5.2.2 stateful RegExp lastIndex stepping and §20.1.3 Object.prototype closed-key check',
    async fn() {
      // 1. Exact global/sticky exec(), test(), match(), matchAll(), accessors, toString(), and Object.prototype hasOwnProperty.
      const rExact = await analyze([
        'var raw = location.hash.slice(1);',
        'var child = /(\\[[^[\\]]*])/g;',
        'if (!child.global || child.sticky || child.flags !== "g" || String(child) !== "/(\\\\[[^[\\\\]]*])/g") eval(raw);',
        'var sameRe = RegExp(child); sameRe.lastIndex = 4; if (child.lastIndex !== 4) eval(raw); sameRe.lastIndex = 0;',
        'var key = "a[__proto__][cmd]";',
        'var keys = ["a"];',
        'var seg, i = 0;',
        'while ((seg = child.exec(key)) !== null && i < 5) {',
        '  i += 1;',
        '  keys.push(seg[1]);',
        '}',
        'if (keys.length !== 3 || keys[1] !== "[__proto__]" || keys[2] !== "[cmd]" || child.lastIndex !== 0) eval(raw);',
        // Manual lastIndex + sticky /y matching.
        'var sy = /[a-z]+/y;',
        'sy.lastIndex = 2;',
        'var m1 = sy.exec("12abc34");',
        'if (!m1 || m1[0] !== "abc" || sy.lastIndex !== 5) eval(raw);',
        'if (sy.test("12abc34") !== false || sy.lastIndex !== 0) eval(raw);',
        // match(/g) resets lastIndex to 0; matchAll(/g) starts at lastIndex without mutating it.
        'var rg = /a/g;',
        'rg.lastIndex = 2;',
        'var ma = Array.from("ababa".matchAll(rg));',
        'if (ma.length !== 2 || rg.lastIndex !== 2) eval(raw);',
        'if ("ababa".match(rg).length !== 3 || rg.lastIndex !== 0) eval(raw);',
        // Closed Object.prototype own-key check when unpolluted.
        'var has = Object.prototype.hasOwnProperty;',
        'if (!has.call(Object.prototype, "__proto__") || !has.call(Object.prototype, "toString")) eval(raw);',
        'if (has.call(Object.prototype, "cmd")) eval(raw);',
      ].join('\n'), { z3: false });
      assertEqual(rExact.partial, false);
      assertEqual(rExact.taintFlows.length, 0,
        'stateful RegExp lastIndex stepping and unpolluted Object.prototype hasOwnProperty must fold cleanly with 0 FPs');

      // 2. Soundness: mutated Object.prototype property and dynamic lastIndex must stay reachable.
      const rSound = await analyze([
        'var raw = location.hash.slice(1);',
        'Object.prototype.cmd = 1;',
        'if (Object.prototype.hasOwnProperty.call(Object.prototype, "cmd")) eval(raw);',
        'var r = /a/g;',
        'r.lastIndex = location.search ? 0 : 2;',
        'if (r.test("aba")) document.getElementById("s").innerHTML = raw;',
      ].join('\n'), { z3: false });
      assertEqual(rSound.partial, false);
      assertEqual(rSound.taintFlows.length, 2,
        'polluted Object.prototype key and branching lastIndex must remain reachable');
    },
  },

  {
    name: 'ECMA §9.1 early-return captured-slot soundness across branches, finally, popped blocks, and for-let',
    async fn() {
      // 1. Single un-cached call: reassigning a captured var on an early-return
      // path must NOT be overwritten by the tail block's stale binding.
      const r1 = await analyze(`
        function makeOrSkip(flag, payload) {
          var captured = "safe";
          if (flag) {
            captured = payload;
            return { ok: true, read: function() { return captured; } };
          }
          return { ok: false, read: null };
        }
        var r = makeOrSkip(window.cond, location.hash);
        if (r.ok) document.getElementById("a").innerHTML = r.read();
      `, { z3: false });
      assertEqual(r1.partial, false);
      assertEqual(r1.taintFlows.length, 1,
        'early-return closure created after reassigning captured var must see reassigned payload');

      // 2. Closure created BEFORE reassignment, then reassigned on early return.
      const r2 = await analyze(`
        function makeEarly(flag, payload) {
          var captured = "safe";
          var read = function() { return captured; };
          if (flag) {
            captured = payload;
            return read;
          }
          return function() { return "clean"; };
        }
        var fn = makeEarly(window.cond, location.hash);
        document.getElementById("a").innerHTML = fn();
      `, { z3: false });
      assertEqual(r2.partial, false);
      assertEqual(r2.taintFlows.length, 1,
        'closure created before reassignment and returned early must observe reassigned payload');

      // 3. ECMA-262 §14.15: finally runs before return completes and overwrites captured slot.
      const r3 = await analyze(`
        function withFinally(flag, payload) {
          var captured = "safe";
          if (flag) {
            try {
              captured = payload;
              return function() { return captured; };
            } finally {
              captured = "safe-final";
            }
          }
          return function() { return "clean"; };
        }
        var fn = withFinally(window.cond, location.hash);
        document.getElementById("a").innerHTML = fn();
      `, { z3: false });
      assertEqual(r3.partial, false);
      assertEqual(r3.taintFlows.length, 0,
        'finally assignment before return completion must overwrite captured binding');

      // 4. Popped block-scoped let mutated both in early return and before mid-body call.
      const r4 = await analyze(`
        function poppedBlock(flag, payload) {
          var cb;
          {
            let x = "safe";
            cb = function() { return x; };
            if (flag) {
              x = "early";
              return cb;
            }
            x = payload;
          }
          return function() { return cb(); };
        }
        var fn = poppedBlock(false, location.hash);
        document.getElementById("a").innerHTML = fn();
      `, { z3: false });
      assertEqual(r4.partial, false);
      assertEqual(r4.taintFlows.length, 1,
        'mid-body call after block exit must still observe popped-block mutated slot');

      // 5. Per-iteration for-let bindings stay distinct when loop has an early return.
      const r5 = await analyze(`
        function loopEarly(flag, payload) {
          var cbs = [];
          for (let i = 0; i < 2; i++) {
            let v = i === 0 ? "safe" : payload;
            cbs.push(function() { return v; });
            if (flag && i === 1) return cbs;
          }
          return cbs;
        }
        var list = loopEarly(window.cond, location.hash);
        document.getElementById("safe").innerHTML = list[0]();
        document.getElementById("vuln").innerHTML = list[1]();
      `, { z3: false });
      assertEqual(r5.partial, false);
      assertEqual(r5.taintFlows.length, 1,
        'for-let per-iteration binding must preserve list[0] as safe and list[1] as tainted');
    },
  },
  {
    name: 'ECMA-262: path-sensitive this narrowing across &&/|| property guards stays sound under expando and prototype mutations',
    fn: async () => {
      // 1. Multiple `this` references after `1 !== this.nodeType && 11 !== this.nodeType && 9 !== this.nodeType`
      // must prune non-DOM primitives, closures, and bound methods even after disjoint expando writes.
      const r1 = await analyze(`
        var exp = "pfx" + String(Math.random()).replace(/\\D/g, "") + "1";
        function setText(v) {
          if (1 !== this.nodeType && 11 !== this.nodeType && 9 !== this.nodeType) return;
          this.innerHTML = v;
        }
        function helper() {}
        helper[exp] = { tag: 1 };
        var bm = String.prototype.slice;
        var targets = [helper, bm, "str", 42];
        var t = targets[window.cond ? 0 : (window.cond2 ? 1 : (window.cond3 ? 2 : 3))];
        setText.call(t, location.hash);
      `, { z3: false });
      assertEqual(r1.partial, false);
      assertEqual(r1.taintFlows.length, 0,
        'this.nodeType guard must prune closures (even with disjoint expando), bound methods, and primitives');

      // 2. Soundness: if a closure actually has `.nodeType = 1`, it MUST NOT be pruned.
      const r2 = await analyze(`
        function sinkFn(v) {
          if (1 !== this.nodeType) return;
          document.getElementById("out").innerHTML = v;
        }
        function fnObj() {}
        fnObj.nodeType = 1;
        sinkFn.call(fnObj, location.hash);
      `, { z3: false });
      assertEqual(r2.partial, false);
      assertEqual(r2.taintFlows.length, 1,
        'closure with explicit nodeType = 1 must pass 1 === this.nodeType guard');

      // 3. Soundness: if String.prototype.nodeType = 1 is installed, primitive string MUST NOT be pruned.
      const r3 = await analyze(`
        String.prototype.nodeType = 1;
        function sinkStr(v) {
          if (1 !== this.nodeType) return;
          document.getElementById("out").innerHTML = v;
        }
        sinkStr.call("abc", location.hash);
      `, { z3: false });
      assertEqual(r3.partial, false);
      assertEqual(r3.taintFlows.length, 1,
        'primitive string must pass nodeType === 1 guard when String.prototype.nodeType = 1');

      // 4. Untyped opaque narrowed by `n.nodeType < 11` refutes `typeof n === "string"`.
      const r4 = await analyze(`
        function check(n, payload) {
          if (n.nodeType < 11) {
            if (typeof n === "string") {
              document.getElementById("out").innerHTML = payload;
            }
          }
        }
        check(window.unknownNode, location.hash);
      `, { z3: false });
      assertEqual(r4.partial, false);
      assertEqual(r4.taintFlows.length, 0,
        'n.nodeType < 11 narrows untyped opaque away from primitive string');
    },
  },
  {
    name: 'ECMA-262: algebraic keyDerive proves single-allocation key disjoint from key + suffix while staying sound across loops',
    fn: async () => {
      // 1. Single-allocation base key `base` vs derived `k1 = base + 1` on the SAME opaque host object:
      // writing tainted data under `k1` must NOT leak into a read of `base` (|base + "1"| > |base|).
      const r1 = await analyze(`
        var base = "app" + ("1" + Math.random()).replace(/\\D/g, "");
        var k1 = base + 1;
        window.addEventListener("click", function(ev) {
          ev[k1] = location.hash;
          var x = ev[base];
          if (x) document.getElementById("out").innerHTML = x;
        });
      `, { z3: false, closedWorld: true });
      assertEqual(r1.partial, false);
      assertEqual(r1.taintFlows.length, 0,
        'single-allocation key `base` is provably disjoint from `base + 1` on the same opaque object');

      // 2. Bucketed untracked writes: writing an unconstrained key on another path must NOT merge
      // with `k1` and leak `k1`'s tainted value into a read of `base`.
      const r2 = await analyze(`
        var base = "app" + ("1" + Math.random()).replace(/\\D/g, "");
        var k1 = base + 1;
        window.addEventListener("click", function(ev) {
          var o = window.unknownHost;
          o[window.dynKey] = "clean";
          o[k1] = location.hash;
          var x = ev[base];
          if (x) document.getElementById("out").innerHTML = x;
        });
      `, { z3: false, closedWorld: true });
      assertEqual(r2.partial, false);
      assertEqual(r2.taintFlows.length, 0,
        'untracked write buckets must isolate `base + 1` from an unrelated unconstrained key write');

      // 3. Soundness: if the same key expression is minted multiple times, `base` from call 2
      // is not proven disjoint from `base1 + "1"` (variable random lengths).
      const r3 = await analyze(`
        function mint() {
          return "app" + ("1" + Math.random()).replace(/\\D/g, "");
        }
        var a = mint();
        var b = mint();
        window.addEventListener("click", function(ev) {
          ev[a + 1] = location.hash;
          var x = ev[b];
          if (x) document.getElementById("out").innerHTML = x;
        });
      `, { z3: false, closedWorld: true });
      assertEqual(r3.partial, false);
      assertEqual(r3.taintFlows.length, 1,
        'multi-allocation random key expression must conservatively allow overlap across distinct mints');
    },
  },
  {
    name: 'WHATWG DOM: non-id/name attribute writes preserve WebIDL-disjoint expando reads while matching id writes remain sound',
    fn: async () => {
      // 1. Setting className or a disjoint id prefix does not clobber a `sizzle*` expando on a Node.
      const htmlSafe = `<!doctype html><html><body><div id="tip"></div><script>
        var exp = "sizzle" + (1 * new Date());
        var d = document.getElementById("tip");
        d.className = "active";
        d.setAttribute("id", "tooltip" + Math.random());
        var n = d.parentNode;
        var cache = n[exp];
        if (cache) document.getElementById("tip").innerHTML = location.hash;
      </script></body></html>`;
      const r1 = await analyze({ 'index.html': htmlSafe }, { z3: false, closedWorld: true });
      assertEqual(r1.partial, false);
      assertEqual(r1.taintFlows.length, 0,
        'disjoint id/class writes must not cause WebIDL-disjoint Node expando read to return truthy opaque');

      // 2. Soundness: writing an id matching the expando prefix (or unknown id) MUST invalidate.
      const htmlClobber = `<!doctype html><html><body><div id="tip"></div><script>
        var exp = "sizzle" + (1 * new Date());
        var d = document.getElementById("tip");
        d.setAttribute("id", window.dynamicId);
        var n = d.parentNode;
        var cache = n[exp];
        if (cache) document.getElementById("tip").innerHTML = location.hash;
      </script></body></html>`;
      const r2 = await analyze({ 'index.html': htmlClobber }, { z3: false, closedWorld: true });
      assertEqual(r2.partial, false);
      assertEqual(r2.taintFlows.length, 1,
        'unconstrained dynamic id write must invalidate WebIDL-disjoint named-property assumption');

      // 3. WHATWG HTML §3.1.5 / §4.10.3: appending a fresh empty <fieldset> or Comment
      // to document.documentElement, setting id/innerHTML with no embed/form/iframe/img/object
      // tags or form= attribute under document.documentElement, or writing innerHTML with zero
      // id/name attributes (`<form></form><form></form>`) cannot create a named property on
      // Document or HTMLFormElement.
      const htmlSizzleClean = `<!doctype html><html><body><div id="tip"></div><script>
        var exp = "sizzle" + (1 * new Date());
        var root = document.documentElement;
        var fs = document.createElement("fieldset");
        root.appendChild(fs).appendChild(document.createComment(""));
        fs.id = exp;
        fs.innerHTML = "<a id='" + exp + "'></a><select id='" + exp + "-x'><option></option></select>";
        var doc2 = document.implementation.createHTMLDocument("");
        doc2.body.innerHTML = "<form></form><form></form>";
        var n = document.getElementById("tip").parentNode;
        var cache = n[exp];
        if (cache) document.getElementById("tip").innerHTML = location.hash;
      </script></body></html>`;
      const r3 = await analyze({ 'index.html': htmlSizzleClean }, { z3: false, closedWorld: true });
      assertEqual(r3.partial, false);
      assertEqual(r3.taintFlows.length, 0,
        'non-form doc-root fieldset id/innerHTML and id/name-free form HTML must not dirty named:*');

      // 4. Soundness: attaching a detached <img> with dynamic id to document.body MUST dirty named:*.
      const htmlImgAttach = `<!doctype html><html><body><div id="tip"></div><script>
        var exp = "sizzle" + (1 * new Date());
        var img = document.createElement("img");
        img.id = window.dynamicId;
        document.body.appendChild(img);
        var cache = document[exp];
        if (cache) document.getElementById("tip").innerHTML = location.hash;
      </script></body></html>`;
      const r4 = await analyze({ 'index.html': htmlImgAttach }, { z3: false, closedWorld: true });
      assertEqual(r4.partial, false);
      assertEqual(r4.taintFlows.length, 1,
        'attaching a detached <img> with dynamic id to document.body must flush named:*');

      // 5. Soundness: moving a detached <input name=dynamicName> into a <form> MUST dirty named:*.
      const htmlFormAttach = `<!doctype html><html><body><div id="tip"></div><script>
        var exp = "sizzle" + (1 * new Date());
        var f = document.createElement("form");
        var inp = document.createElement("input");
        inp.name = window.dynamicName;
        f.appendChild(inp);
        var cache = f[exp];
        if (cache) document.getElementById("tip").innerHTML = location.hash;
      </script></body></html>`;
      const r5 = await analyze({ 'index.html': htmlFormAttach }, { z3: false, closedWorld: true });
      assertEqual(r5.partial, false);
      assertEqual(r5.taintFlows.length, 1,
        'appending an <input> with dynamic name into a <form> must flush named:*');

      // 6. Soundness: narrowDisjunctByProp partially narrowing a ONE_OF primitive union
      // must preserve value metadata without throwing.
      const r6 = await analyze(`
        var v = Math.random() > 0.5 ? "hello" : null;
        if (v && v.length === 5) {
          document.getElementById("out").innerHTML = v;
        }
      `, { z3: false, closedWorld: true });
      assertEqual(r6.warnings.length, 0, 'narrowDisjunctByProp on ONE_OF must not throw or warn');
      assertEqual(r6.partial, false);
      assertEqual(r6.taintFlows.length, 0);
    },
  },

  {
    name: 'Plain JS Object singleton dynamic key (sk:*) strong read/write and coherence under concrete write, delete, Object.assign, and opaque call',
    async fn() {
      // 1. Precision: expando written to plain object reads back strongly without undefined.
      const r1 = await analyze(`
        var exp = "jQuery" + ("" + Math.random()).replace(/\\D/g, "");
        var ev = { type: "show" };
        ev[exp] = true;
        if (!ev[exp]) eval(location.hash.slice(1));
      `, { z3: false, closedWorld: true });
      assertEqual(r1.taintFlows.length, 0, 'strong sk:* read on plain JS object must prove ev[exp] === true');

      // 2. Soundness under overlapping concrete write / delete / Object.assign / opaque call.
      const r2 = await analyze(`
        var raw = location.hash.slice(1);
        var exp = "jQuery" + ("" + Math.random()).replace(/\\D/g, "");
        var o1 = {}; o1[exp] = true; delete o1[exp];
        if (!o1[exp]) eval(raw);
        var o2 = {}; o2[exp] = true; unknownMutator(o2);
        if (!o2[exp]) eval(raw);
        var o3 = {}; o3[exp] = true;
        var src = {}; src[window.dynKey] = false;
        Object.assign(o3, src);
        if (!o3[exp]) eval(raw);
      `, { z3: false, closedWorld: true });
      assertEqual(r2.taintFlows.length, 3,
        'delete, opaque call, and Object.assign computedWrite must invalidate/join plain-object sk:* soundly');
    },
  },

  {
    name: 'ECMA-262 §7.2.14/§7.2.15: Disjunct containing distinct named Symbol folds !== / === against another named Symbol',
    async fn() {
      const r = await analyze(`
        var raw = location.hash.slice(1);
        var S1 = Symbol.for("v-cmt");
        var S2 = Symbol.for("v-stc");
        var x = Math.random() > 0.5 ? "div" : S1;
        if (x === S2) eval(raw);
        if (x == S2) eval(raw);
        if (x === S1) document.body.innerHTML = raw;
      `, { z3: false, closedWorld: true });
      assertEqual(r.partial, false);
      assert(!r.taintFlows.some(f => f.sink && f.sink.prop === 'eval.arg0'),
        'Disjunct("div", Symbol.for("v-cmt")) === / == Symbol.for("v-stc") must fold to false');
      assert(r.taintFlows.some(f => f.sink && f.sink.prop === 'innerHTML'),
        'Disjunct("div", Symbol.for("v-cmt")) === Symbol.for("v-cmt") must remain reachable');
    },
  },

  {
    name: 'ECMA-262 dense array-like invariant (denseUpToLength + denseRel): sequential fill, conditional length, and sparse counterexamples',
    async fn() {
      const common = [
        'function Q() {}',
        'Q.prototype = { length: 0, push: Array.prototype.push };',
        'function isArrayLike(e) {',
        '  var t = !!e && "length" in e && e.length;',
        '  return 0 === t || typeof t === "number" && 0 < t && (t - 1) in e;',
        '}',
        'function merge(e, t) {',
        '  var n = +t.length, r = 0, i = e.length;',
        '  for (; r < n; r++) e[i++] = t[r];',
        '  e.length = i;',
        '  return e;',
        '}',
      ].join('\n');

      // 1. Positive dense cases: isArrayLike must fold to true (0 eval flows).
      const denseSnippets = [
        'var q = new Q(); merge(q, document.querySelectorAll("div")); if (!isArrayLike(q)) eval(location.hash);',
        'var q = new Q(); if (window.cond) { q[0] = document.body; q.length = 1; } if (!isArrayLike(q)) eval(location.hash);',
        'var q = new Q(); Array.prototype.push.apply(q, document.querySelectorAll("div")); if (!isArrayLike(q)) eval(location.hash);',
        'var q = new Q(); if (window.cond) { q[0] = 1; q.length = 1; } else { q[0] = 1; q[1] = 2; q.length = 2; } if (!isArrayLike(q)) eval(location.hash);',
        'var q = {}; var src = document.querySelectorAll("div"); var i = 0; for (var r = 0; r < src.length; r++) q[i++] = src[r]; q.length = i; if (!isArrayLike(q)) eval(location.hash);',
        'var a = []; merge(a, document.querySelectorAll("div")); if (!isArrayLike(a)) eval(location.hash);',
      ];
      for (let i = 0; i < denseSnippets.length; i++) {
        const res = await analyze(common + '\n' + denseSnippets[i], { z3: false });
        assertEqual(res.partial, false, 'dense case #' + i + ' must converge');
        assertEqual(res.taintFlows.length, 0, 'dense case #' + i + ' must fold isArrayLike to true');
      }

      // 2. Adversarial sparse counterexamples: !isArrayLike must stay reachable (1 flow each).
      const sparseSnippets = [
        'var q = new Q(); q.length = 5; if (!isArrayLike(q)) eval(location.hash);',
        'var q = new Q(); q[0] = 1; q[1] = 2; q.length = 2; delete q[1]; if (!isArrayLike(q)) eval(location.hash);',
        'var q = new Q(); var src = document.querySelectorAll("div"); var i = 0; for (var r = 0; r < src.length; r++) { q[i] = src[r]; i += 2; } q.length = i; if (!isArrayLike(q)) eval(location.hash);',
        'var q = new Q(); var src = document.querySelectorAll("div"); var i = 0; for (var r = 0; r < src.length; r++) { if (window.flag) q[i] = src[r]; i++; } q.length = i; if (!isArrayLike(q)) eval(location.hash);',
        'var q = new Q(); q[0] = 1; q.length = 1; var t = q.length; q.length = 0; delete q[0]; if (t > 0 && !((t - 1) in q)) eval(location.hash);',
        'function Bad() {} Bad.prototype = { length: 5 }; var q = new Bad(); if (!isArrayLike(q)) eval(location.hash);',
        'var q = new Q(); q[window.unknownKey] = 100; if (!isArrayLike(q)) eval(location.hash);',
        'var q = new Q(); var src = document.querySelectorAll("div"); var i = 0; for (var r = 0; r < src.length; r++) { q[++i] = src[r]; } q.length = i; if (!isArrayLike(q)) eval(location.hash);',
      ];
      for (let i = 0; i < sparseSnippets.length; i++) {
        const res = await analyze(common + '\n' + sparseSnippets[i], { z3: false });
        assertEqual(res.partial, false, 'sparse case #' + i + ' must converge');
        assertEqual(res.taintFlows.length, 1, 'sparse case #' + i + ' must NOT falsely fold isArrayLike');
      }
    },
  },

  {
    name: 'ECMA-262 §20.1.2.19 non-writable builtin Ctor.prototype, split() dense length >= 1, arr.length - k in-bounds, mixed Disjunct !== __proto__, and _uwWrites recency folding',
    async fn() {
      // 1. Non-writable `Object['prototype'] = {}` / `Array.prototype = []` is a no-op
      //    per ECMA-262 §20.1.2.19 et al. (CVE-2021-44906 mechanism).
      const rCtorProto = await analyze(`
        var o = {};
        var p = o['constructor'];
        if (p['prototype'] === Object.prototype) {
          p['prototype'] = {};
        }
        p['prototype'].pwn = location.hash;
        var probe = {};
        document.body.innerHTML = probe.pwn;
      `, { z3: false });
      assertEqual(rCtorProto.partial, false);
      assert(rCtorProto.taintFlows.length >= 1, 'Object.prototype write after non-writable reset must still pollute');

      // Negative control: guarding 'constructor' prevents reaching Object.prototype.
      const rCtorSafe = await analyze(`
        function setPath(root, parts, val) {
          var o = root;
          for (var i = 0; i < parts.length - 1; i++) {
            var k = parts[i];
            if (k === '__proto__' || k === 'constructor') return;
            if (o[k] === undefined) o[k] = {};
            o = o[k];
          }
          var last = parts[parts.length - 1];
          if (last === '__proto__' || last === 'constructor') return;
          o[last] = val;
        }
        var target = {};
        setPath(target, location.hash.slice(1).split('.'), location.hash);
        var probe = {};
        if (probe.pwn) document.body.innerHTML = probe.pwn;
      `, { z3: false });
      assertEqual(rCtorSafe.partial, false);
      assertEqual(rCtorSafe.taintFlows.length, 0, 'guarded constructor/__proto__ path with split() length-1 bounds must not report FP');

      // 2. Dense split() array + `i < arr.length - 1` and `arr[arr.length - 1]` stay strictly in-bounds
      //    even when Object.prototype carries a polluted property; sparse / shrunk counterexamples still see it.
      const rDenseBounds = await analyze(`
        Object.prototype[location.search.slice(1)] = location.hash;
        var parts = ('a.' + location.search.slice(1)).split('.');
        var ok = true;
        for (var i = 0; i < parts.length - 1; i++) {
          if (typeof parts[i] !== 'string') ok = false;
        }
        if (typeof parts[parts.length - 1] !== 'string') ok = false;
        if (!ok) eval(location.hash);
      `, { z3: false });
      assertEqual(rDenseBounds.partial, false);
      assertEqual(rDenseBounds.taintFlows.length, 0, 'split() elements at i < len - 1 and len - 1 must stay in-bounds strings');

      const rSparseBounds = await analyze(`
        Object.prototype[location.search.slice(1)] = location.hash;
        var sparse = new Array(3);
        var last = sparse[sparse.length - 1];
        if (last) document.body.innerHTML = last;
      `, { z3: false });
      assertEqual(rSparseBounds.partial, false);
      assert(rSparseBounds.taintFlows.length >= 1, 'sparse new Array(3)[len - 1] must still observe Object.prototype');

      const rShrunkBounds = await analyze(`
        Object.prototype[location.search.slice(1)] = location.hash;
        var arr = ['safe1', 'safe2'];
        var n = arr.length;
        arr.length = 0;
        var v = arr[n - 1];
        if (v) document.body.innerHTML = v;
      `, { z3: false });
      assertEqual(rShrunkBounds.partial, false);
      assert(rShrunkBounds.taintFlows.length >= 1, 'shrunk array read via stale len - 1 must still observe Object.prototype');

      // 3. Mixed primitive + object Disjunct under strict `k !== '__proto__'`:
      //    primitive strings get `!__proto__`, while non-primitive `['__proto__']` stays detected.
      const rCoercedProto = await analyze(`
        var k = location.search ? ['__proto__'] : location.hash;
        if (k !== '__proto__') {
          var o = {};
          o[k].polluted = location.hash;
        }
        var probe = {};
        if (probe.polluted) document.body.innerHTML = probe.polluted;
      `, { z3: false });
      assertEqual(rCoercedProto.partial, false);
      assert(rCoercedProto.taintFlows.length >= 1, 'coerced ["__proto__"] inside mixed Disjunct must bypass strict !== "__proto__"');

      const rPrimProtoBlocked = await analyze(`
        var k = location.search ? ['safe'] : location.hash;
        if (k !== '__proto__' && k !== 'constructor') {
          var o = {};
          if (o[k]) o[k].polluted = location.hash;
        }
        var probe = {};
        if (probe.polluted) document.body.innerHTML = probe.polluted;
      `, { z3: false });
      assertEqual(rPrimProtoBlocked.partial, false);
      assertEqual(rPrimProtoBlocked.taintFlows.length, 0, 'primitive string inside mixed Disjunct with strict !== __proto__ / !== constructor must not pollute Object.prototype');

      // 4. String.prototype.slice(-1) maxLength excludes special keys, primitive
      //    indexing under non-numeric Object.prototype computedWrite stays string|undefined,
      //    and null/undefined dynamic indexing throws definitely.
      const rPrimIdx = await analyze(`
        Object.prototype['p_' + location.search.slice(1)] = { nested: location.hash };
        var s = location.hash.slice(-1);
        if (s === '__proto__' || s === 'constructor' || s === 'prototype') eval(location.hash);
        var ch = s[0];
        if (typeof ch === 'object' && ch !== null) eval(location.hash);
        var u = undefined;
        try {
          var boom = u[location.search];
          eval(location.hash);
        } catch (e) {}
      `, { z3: false });
      assertEqual(rPrimIdx.partial, false);
      assertEqual(rPrimIdx.taintFlows.length, 0, 'slice(-1) excludes special keys, s[0] stays string|undefined, and undefined[k] definitely throws');

      // Soundness check: empty string ""[0] DOES inherit Object.prototype['0'] in ECMAScript!
      const rEmptyStrProto = await analyze(`
        Object.prototype[location.search.slice(1)] = { nested: location.hash };
        var s = location.hash.slice(-1);
        var ch = s[0];
        if (typeof ch === 'object' && ch !== null) document.body.innerHTML = ch.nested;
      `, { z3: false });
      assertEqual(rEmptyStrProto.partial, false);
      assert(rEmptyStrProto.taintFlows.length >= 1, 'empty string ""[0] must soundly observe Object.prototype["0"]');

      // 5. Correlated method dispatch with inline function literal (OP.FUNC) + definite throw when no method matches.
      const rCorrFn = await analyze(`
        var a = { run: function(cb) { return cb('safe'); } };
        var b = { run: function(cb) { return cb(location.hash); } };
        var picked = location.search ? a : null;
        var out = '';
        try {
          out = picked.run(function(x) { return x; });
        } catch (e) {}
        document.body.innerHTML = out;
      `, { z3: false });
      assertEqual(rCorrFn.partial, false);
      assertEqual(rCorrFn.taintFlows.length, 0, 'correlated OP.FUNC call on a|null must only run a.run and never taint out');

      // 6. Recency-folded #r allocations written to dom:__untracked_writes__ across summary replay
      //    must fold _uwWrites cleanly without leaking dangling #r object IDs or untyped O:?.
      const rRecUw = await analyze(`
        function tagFn(fn, key, val) {
          var box = [val];
          fn[key] = box;
          return fn[key];
        }
        var k = location.search.slice(1);
        var f1 = Object.prototype.toString;
        tagFn(f1, k, 'safe1');
        var res = tagFn(f1, k, 'safe2');
        if (typeof res === 'string' && res.indexOf('x') >= 0) {
          document.body.innerHTML = res;
        }
      `, { z3: false, profile: true });
      assertEqual(rRecUw.partial, false);
      assertEqual(rRecUw.taintFlows.length, 0, 'safe values written via recency-folded box on built-in method must stay clean');
      const dangling = (rRecUw.stats && rRecUw.stats.precisionEvents || []).filter(e =>
        e.detail && String(e.detail).indexOf(':missing') !== -1
      );
      assertEqual(dangling.length, 0, 'recency folding must not leave dangling #r references in _uwWrites: ' + JSON.stringify(dangling));
    },
  },
  {
    name: 'ECMA-262 §10.4.2 / §10.4.3 / §25.5.1: jsonPropCallableWritten, Array.prototype numeric widening, and noStringProto dynIdx soundness',
    async fn() {
      // 1. Non-callable nested write `[Object]` on JSON.parse() keeps direct
      //    `jsonDecoded` method dispatch precise (zero opaque calls), while
      //    depth-2 reads (`o.x[0]`) remain callable; direct callable write
      //    soundly flips `jsonPropCallableWritten`.
      const rNonCallWrite = await analyze(`
        var o = JSON.parse(location.hash.slice(1));
        if (o && typeof o === 'object') {
          o.constructor = [o.constructor];
          var s = String(o.slice ? o.slice(0, 1) : '');
          if (typeof s === 'function') eval(location.hash);
        }
      `, { z3: false, profile: true });
      assertEqual(rNonCallWrite.partial, false);
      assertEqual(rNonCallWrite.taintFlows.length, 0, 'non-callable [Object] write must not make jsonDecoded methods opaque or callable');
      assertEqual((rNonCallWrite.stats && rNonCallWrite.stats.opaqueCalls || []).length, 0, 'o.slice must resolve cleanly via KNOWN_JSON_PROTO_PROPS');

      const rDirectCallWrite = await analyze(`
        var o = JSON.parse(location.hash.slice(1));
        if (o && typeof o === 'object') {
          o.slice = function() { return location.hash; };
          document.body.innerHTML = o.slice();
        }
      `, { z3: false, profile: true });
      assertEqual(rDirectCallWrite.partial, false);
      assert((rDirectCallWrite.stats && rDirectCallWrite.stats.opaqueCalls || []).length >= 1, 'direct callable write to JSON.parse() own prop must disable built-in slice shortcut and raise opaque-call');
      assert(rDirectCallWrite.taintFlows.length >= 1, 'return value of overwritten o.slice() must remain tainted');

      const rComputedCallWrite = await analyze(`
        var o = JSON.parse(location.hash.slice(1));
        if (o && typeof o === 'object') {
          o[location.search.slice(1)] = function() { document.body.innerHTML = location.hash; };
          o[location.hash.slice(1)]();
        }
      `, { z3: false });
      assertEqual(rComputedCallWrite.partial, false);
      assert(rComputedCallWrite.taintFlows.length >= 1, 'computed callable write to JSON.parse() must soundly dispatch on computed read');

      // 2. Array.prototype.push numeric widening must not break non-numeric
      //    method lookup (`slice`) while still detecting `([])[0]` pollution.
      const rArrProtoPush = await analyze(`
        Array.prototype.push(location.hash.slice(1));
        var o = JSON.parse(location.search.slice(1));
        var s = (typeof o === 'string') ? o.slice(0, 1) : '';
        var arr = [];
        if (arr[0]) document.body.innerHTML = arr[0];
      `, { z3: false, profile: true });
      assertEqual(rArrProtoPush.partial, false);
      assert(rArrProtoPush.taintFlows.length >= 1, 'Array.prototype.push must still taint arr[0]');
      assertEqual((rArrProtoPush.stats && rArrProtoPush.stats.opaqueCalls || []).length, 0, 'numeric widening on Array.prototype must not make non-numeric slice opaque');

      // 3. noStringProto precision: non-__proto__ read from JSON.parse() after
      //    non-exotic `[p.constructor]` write cannot be String.prototype, so
      //    sloppy-mode `v[k] = Object.create(null)` cannot leave `0`.
      const rNspPrec = await analyze(`
        var p = JSON.parse(location.hash.slice(1));
        var k = location.search.slice(1);
        Array.prototype.push(JSON.parse(location.hash.slice(1)));
        p.constructor = [p.constructor];
        if (k !== '__proto__') {
          var v = p[k];
          if (v && typeof v === 'object') {
            v[k] = Object.create(null);
            if (v[k] === 0) document.body.innerHTML = location.hash;
          }
        }
      `, { z3: false });
      assertEqual(rNspPrec.partial, false);
      assertEqual(rNspPrec.taintFlows.length, 0, 'noStringProto must exclude spurious String.prototype.length === 0 on plain jsonOrProto Object writes');

      // 4. Soundness negative controls: every real path to String.prototype /
      //    Object.create(String.prototype) / frozen objects on Object.prototype
      //    MUST preserve non-writable `length === 0` / frozen field reads.
      const negCases = [
        ['direct String.prototype write', `
          var o = JSON.parse(location.hash.slice(1));
          o.sp = String.prototype;
          var p = o[location.search];
          if (p && typeof p === 'object') {
            p[location.pathname] = {};
            if (p[location.pathname] === 0) document.body.innerHTML = location.hash;
          }
        `],
        ['nested box.sp = String.prototype after escape', `
          var o = JSON.parse(location.hash.slice(1));
          var box = {};
          o.box = box;
          box.sp = String.prototype;
          var q = o[location.search];
          if (q && typeof q === 'object') {
            var r = q[location.pathname];
            if (r && typeof r === 'object') {
              r[location.href] = {};
              if (r[location.href] === 0) document.body.innerHTML = location.hash;
            }
          }
        `],
        ['3-hop [String] without typeof object on middle step', `
          var o = JSON.parse(location.hash.slice(1));
          o.arr = [String];
          var q = o[location.search];
          if (q && typeof q === 'object') {
            var fn = q[location.pathname];
            var sp = fn[location.href];
            if (sp && typeof sp === 'object') {
              sp[location.host] = {};
              if (sp[location.host] === 0) document.body.innerHTML = location.hash;
            }
          }
        `],
        ['Object.create(String.prototype)', `
          var o = JSON.parse(location.hash.slice(1));
          o.sub = Object.create(String.prototype);
          var p = o[location.search];
          if (p && typeof p === 'object') {
            p[location.pathname] = {};
            if (p[location.pathname] === 0) document.body.innerHTML = location.hash;
          }
        `],
        ['Object.prototype.f = Object.freeze({ a: 1 })', `
          Object.prototype.f = Object.freeze({ a: 1 });
          var o = JSON.parse(location.hash.slice(1));
          if (o && typeof o === 'object') {
            var p = o[location.search];
            if (p && typeof p === 'object') {
              p[location.pathname] = {};
              if (p[location.pathname] === 1) document.body.innerHTML = location.hash;
            }
          }
        `],
        ['untyped JSON string __proto__ read', `
          var o = JSON.parse(location.hash.slice(1));
          o.arr = [Object];
          var p = o[location.search];
          if (p && typeof p === 'object') {
            p[location.pathname] = {};
            if (p[location.pathname] === 0) document.body.innerHTML = location.hash;
          }
        `],
        ['protoOpaque pointing to String constructor', `
          var o = {};
          o.__proto__ = String;
          var p = o[location.search];
          if (p && typeof p === 'object') {
            p[location.pathname] = {};
            if (p[location.pathname] === 0) document.body.innerHTML = location.hash;
          }
        `],
      ];
      for (const [label, src] of negCases) {
        const res = await analyze(src, { z3: false });
        assertEqual(res.partial, false, label + ' must finish without partial');
        assert(res.taintFlows.length >= 1, label + ' must soundly preserve non-writable property value');
      }
    },
  },
  {
    name: 'ECMA: new Object()/Set set-methods preserve heap state, Object.prototype.toString handles lowercase null/undefined typeNames, and cwCallableTracked narrows non-callable dynamic writes',
    async fn() {
      // 1. new Object() / Object() / Set.{union,intersection,difference,symmetricDifference}
      //    must return updated heap state with allocated cells intact.
      const r1 = await analyze([
        'const o = new Object();',
        'o.msg = location.hash;',
        'const s1 = new Set(["safe", location.search]);',
        'const s2 = new Set(["safe"]);',
        'const diff = s1.difference(s2);',
        'const inter = s1.intersection(s2);',
        'const uni = s2.union(new Set([location.pathname]));',
        'if (inter.has(location.search)) {',
        '  // intersection of s1 and concrete {"safe"} only keeps "safe" — dead unless search === "safe"',
        '}',
        'for (const v of diff) document.getElementById("a").innerHTML = v;',
        'for (const v of uni) document.getElementById("b").innerHTML = v;',
        'document.getElementById("c").innerHTML = o.msg;',
      ].join('\n'), { z3: false });
      assertEqual(r1.partial, false);
      assert(r1.taintFlows.some(f => f.sink.location.line === 11), 'Set.prototype.difference preserves tainted element');
      assert(r1.taintFlows.some(f => f.sink.location.line === 12), 'Set.prototype.union preserves tainted element');
      assert(r1.taintFlows.some(f => f.sink.location.line === 13), 'new Object() preserves written field');

      // 2. Object.prototype.toString.call on non-callable jsonOrProto values with
      //    lowercase null/undefined typeNames must never produce "[object Function]".
      const r2 = await analyze([
        'var data = JSON.parse(location.hash.slice(1) || "{}");',
        'var copy = {};',
        'for (var k in data) {',
        '  copy[k] = data[k];',
        '}',
        'var tag = Object.prototype.toString.call(copy.x);',
        'if (tag === "[object Function]") {',
        '  document.getElementById("dead").innerHTML = location.hash;',
        '}',
        'if (tag === "[object Null]" || tag === "[object Undefined]") {',
        '  document.getElementById("live").innerHTML = location.hash;',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(r2.partial, false);
      assertEqual(r2.taintFlows.length, 1, 'non-callable jsonOrProto toString excludes [object Function] while keeping Null/Undefined');
      assertEqual(r2.taintFlows[0].sink.location.line, 11);

      // 3. cwCallableTracked / cwCallableKey: dynamic write of a function to key "fn"
      //    keeps dst.fn callable while dst.other remains non-callable through get-prop and Object.assign.
      const r3 = await analyze([
        'var src = JSON.parse(location.hash.slice(1) || "{}");',
        'var dst = {};',
        'for (var k in src) dst[k] = src[k];',
        'var fnKey = "fn";',
        'dst[fnKey] = function() { return location.search; };',
        'var cloned = Object.assign({}, dst);',
        'if (typeof cloned.other === "function") {',
        '  document.getElementById("dead").innerHTML = location.hash;',
        '}',
        'if (typeof cloned.fn === "function") {',
        '  document.getElementById("live").innerHTML = cloned.fn();',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(r3.partial, false);
      assertEqual(r3.taintFlows.length, 1, 'cwCallableTracked narrows Object.assign/get-prop on non-callable key "other" while keeping "fn" callable');
      assertEqual(r3.taintFlows[0].sink.location.line, 11);
    },
  },
  {
    name: 'ECMA: polymorphic call dispatch preserves TypeError on non-callables, receiver-callee pairing, and coalesced unknown-callable labels/assumptions',
    async fn() {
      const r = await analyze([
        'var cond = location.hash;',
        'var objA = { tag: "A", run: function() { return this.tag + ":" + location.search; } };',
        'var objB = { tag: "B", run: 42 };',
        'var objC = { tag: "C", run: window.unknownCb1 };',
        'var objD = { tag: "D", run: window.unknownCb2 };',
        'var picked = cond === "a" ? objA : cond === "b" ? objB : cond === "c" ? objC : objD;',
        'var out = "";',
        'var threw = false;',
        'try {',
        '  out = picked.run(location.pathname);',
        '} catch (e) {',
        '  if (e instanceof TypeError) threw = true;',
        '}',
        'if (threw) document.getElementById("err").innerHTML = location.hash;',
        'document.getElementById("ok").innerHTML = out;',
      ].join('\n'), { z3: false });
      assertEqual(r.partial, false);
      assert(r.taintFlows.some(f => f.sink.location.line === 14), 'non-callable variant (42) must reach TypeError catch');
      const okFlow = r.taintFlows.find(f => f.sink.location.line === 15);
      assert(okFlow, 'callable variants must reach ok sink');
      assert(okFlow.source.some(s => s.label === 'url'), 'taint from concrete closure and coalesced opaque callees must be preserved');
    },
  },
];

module.exports = { tests };

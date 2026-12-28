// proto-closure-and-builtins.test.js — behavioral tests for:
//   - Diamond CommonJS require.cache singleton identity
//   - Intrinsic built-in prototype non-enumerability preservation on assignment
//   - Closed built-in constructor reads & boxed primitive wrapper property reads
//   - Bounded callable kind narrowing & dynamic computedWrite key narrowing
//   - Exact Object.prototype BoundMethod reads, protoFnOnly splitting, and
//     correlated Object.prototype self-copy
//   - Object.prototype.toLocaleString (§20.1.3.5) and Annex B __defineGetter__
//     IsCallable TypeError enforcement (§B.2.2.2)

'use strict';

const { assertEqual } = require('./run.js');
const { analyze } = require('../src/index.js');

const tests = [
  {
    name: 'Diamond CommonJS require.cache preserves singleton module identity',
    async fn() {
      const files = {
        'app.js': `
          const a = require('./a');
          const b = require('./b');
          if (a.shared !== b.shared) {
            require('child_process').exec(process.argv[2]);
          }
          a.shared.v = process.argv[2];
          if (b.shared.v) {
            require('child_process').exec(b.shared.v);
          }
        `,
        'a.js': `exports.shared = require('./shared');`,
        'b.js': `exports.shared = require('./shared');`,
        'shared.js': `module.exports = { v: null };`,
      };
      const res = await analyze(files, { platform: 'node', z3: false });
      assertEqual(res.taintFlows.length, 1, 'diamond require.cache must share singleton state and prove a.shared === b.shared');
      assertEqual(res.taintFlows[0].sink.location.line, 9, 'only the shared.v mutation flow on line 9 should fire');
    },
  },
  {
    name: 'Intrinsic Object.prototype properties stay non-enumerable on overwrite until deleted',
    async fn() {
      const r1 = await analyze(`
        Object.prototype.constructor = Object;
        const o = {};
        for (const k in o) {
          if (k === 'constructor') {
            document.getElementById('out').innerHTML = location.hash;
          }
        }
      `, { z3: false });
      assertEqual(r1.taintFlows.length, 0, 'overwriting non-enumerable Object.prototype.constructor must keep it non-enumerable');

      const r2 = await analyze(`
        delete Object.prototype.constructor;
        Object.prototype.constructor = location.hash;
        const o = {};
        for (const k in o) {
          if (k === 'constructor') {
            document.getElementById('out').innerHTML = o[k];
          }
        }
      `, { z3: false });
      assertEqual(r2.taintFlows.length, 1, 'deleting then re-creating Object.prototype.constructor must make it enumerable');
    },
  },
  {
    name: 'Boxed primitive wrappers and closed built-in constructors do not fabricate untyped tainted properties',
    async fn() {
      const r1 = await analyze(`
        const s = new String(location.hash.slice(1));
        const b = new Boolean(location.hash.length > 0);
        const n = new Number(location.hash.length);
        if (s.missingProp) document.getElementById('out').innerHTML = s.missingProp;
        if (b.missingProp) document.getElementById('out').innerHTML = b.missingProp;
        if (n.missingProp) document.getElementById('out').innerHTML = n.missingProp;
      `, { z3: false });
      assertEqual(r1.taintFlows.length, 0, 'absent named properties on boxed primitive wrappers must be undefined');

      const r2 = await analyze(`
        const u = JSON.parse(location.hash.slice(1));
        const c = u.constructor;
        if (typeof c === 'function' && c.isBuffer && c.isBuffer(u)) {
          document.getElementById('out').innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(r2.taintFlows.length, 0, 'closed built-in Object/Array/String/Number/Boolean ctors have no isBuffer static method');
    },
  },
  {
    name: 'Bounded callable narrowing distinguishes Object constructor from Function constructor',
    async fn() {
      const rSafe = await analyze(`
        const user = JSON.parse(location.hash.slice(1));
        const box = {};
        for (const k in user) {
          if (k === '__proto__') continue;
          const v = box[k];
          if (typeof v === 'function') {
            box[k] = v;
          } else {
            box[k] = user[k];
          }
        }
        if (typeof box.ctor === 'function') {
          new box.ctor(location.hash.slice(1));
        }
      `, { z3: false });
      const codeFlowsSafe = rSafe.taintFlows.filter(f => f.sink && f.sink.kind === 'code');
      assertEqual(codeFlowsSafe.length, 0, 'copying own Object.prototype constructor must not leak Function constructor code sink');

      const rVuln = await analyze(`
        const o = {};
        o.constructor = Function;
        const fn = new o.constructor(location.hash.slice(1));
        fn();
      `, { z3: false });
      const codeFlowsVuln = rVuln.taintFlows.filter(f => f.sink && f.sink.kind === 'code');
      assertEqual(codeFlowsVuln.length, 1, 'explicit Function constructor must still flag code injection');
    },
  },
  {
    name: 'Object.prototype dynamic method reads and self-copy keep toString/hasOwnProperty exact without opaque calls',
    async fn() {
      const res = await analyze(`
        function id(x) { return x; }
        const src = JSON.parse(location.hash.slice(1));
        for (const k in src) {
          if (k === '__proto__' || k === 'constructor') continue;
          const cur = Object.prototype[k];
          if (typeof cur === 'function') {
            Object.prototype[k] = id(cur);
          }
        }
        const tag = Object.prototype.toString.call({});
        const has = Object.prototype.hasOwnProperty.call({ a: 1 }, 'a');
        if (tag !== '[object Object]' || !has) {
          document.getElementById('out').innerHTML = location.hash;
        }
      `, { z3: false, profile: true });
      assertEqual(res.taintFlows.length, 0, 'correlated Object.prototype method self-copy must preserve toString/hasOwnProperty');
      assertEqual((res.stats && res.stats.opaqueCalls ? res.stats.opaqueCalls.length : 0), 0,
        'exact Object.prototype BoundMethod reads must not trigger opaque calls');
    },
  },
  {
    name: 'Object.prototype.toLocaleString (§20.1.3.5) and Annex B __defineGetter__ TypeError (§B.2.2.2)',
    async fn() {
      const r1 = await analyze(`
        const obj = { toString() { return location.hash.slice(1); } };
        document.getElementById('out').innerHTML = Object.prototype.toLocaleString.call(obj);
      `, { z3: false });
      assertEqual(r1.taintFlows.length, 1, 'Object.prototype.toLocaleString.call(obj) must invoke obj.toString() and preserve taint');

      const r2 = await analyze(`
        const o = { safe: 'ok' };
        try {
          Object.prototype.__defineGetter__.call(o, 'x');
          document.getElementById('out').innerHTML = location.hash;
        } catch (e) {}
        if (o.safe !== 'ok') {
          document.getElementById('out').innerHTML = location.hash;
        }
      `, { z3: false });
      assertEqual(r2.taintFlows.length, 0, '__defineGetter__ with missing/non-callable getter must throw TypeError with zero mutation');

      const r3 = await analyze(`
        const cyc = { toString: Object.prototype.toLocaleString };
        try {
          Object.prototype.toLocaleString.call(cyc);
          document.getElementById('out').innerHTML = location.hash;
        } catch (e) {}
      `, { z3: false });
      assertEqual(r3.taintFlows.length, 0, 'cyclic toLocaleString -> toLocaleString must diverge with RangeError and not fall through');
    },
  },
];

module.exports = { tests };

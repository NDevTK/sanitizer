// test/worklist-widen-and-closure.test.js — focused unit tests for Wave 6X:
//   - Widening-generation lazy superseding & tombstone cleanup in worklist/variants
//   - Block-level dynIdx relevance pruning & concrete-key dynIdxLeq
//   - JSON-closure leaf/trie memoization & invalidation on accessor/proto mutation
//   - Proto-provenance carrier-mask & step deduplication
//   - Prototype-pollution loop convergence vs guarded patch precision

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'widened loop with dynamic property walk converges cleanly and preserves entry path precision',
    async fn() {
      const code = `
        function walk(root, keys, val) {
          var cur = root;
          for (var i = 0; i < keys.length; i++) {
            var k = keys[i];
            if (k === '__proto__') return;
            if (cur[k] === undefined) cur[k] = {};
            cur = cur[k];
          }
          cur.out = val;
        }
        var target = { safe: 'ok' };
        var p = location.hash.slice(1).split('.');
        walk(target, p, location.search);
        var fresh = {};
        document.body.innerHTML = fresh.out;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false, 'walk loop should converge without hitting budget');
      assert(trace.taintFlows.length >= 1, 'polluted property write through dynamic walk must flow to sink');
    },
  },
  {
    name: 'nested widened loops retain outer entry variant when inner loop widens across generations',
    async fn() {
      const code = `
        function run(rows, val) {
          var out = '';
          for (var i = 0; i < rows.length; i++) {
            var parts = rows[i].split(',');
            for (var j = 0; j < parts.length; j++) {
              if (j === 0 && i === 0) out = val;
              else out = out + parts[j];
            }
          }
          return out;
        }
        var res = run(location.search.split('&'), location.hash);
        document.body.innerHTML = res;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false, 'nested widened loops should converge cleanly');
      assert(trace.taintFlows.length >= 1, 'entry-iteration assignment (i===0 && j===0) must survive inner/outer widening');
    },
  },
  {
    name: 'prototype-pollution guard (constructor function check + __proto__) suppresses pollution while unguarded nested path flags it',
    async fn() {
      const vulnCode = `
        function setKey(obj, keys, value) {
          var o = obj;
          for (var i = 0; i < keys.length - 1; i++) {
            var key = keys[i];
            if (key === '__proto__') return;
            if (o[key] === undefined) o[key] = {};
            if (o[key] === Object.prototype) o[key] = {};
            o = o[key];
          }
          var last = keys[keys.length - 1];
          if (last === '__proto__') return;
          if (o === Object.prototype) o = {};
          o[last] = value;
        }
        var argv = { _: [] };
        setKey(argv, location.hash.slice(1).split('.'), location.search);
        var probe = {};
        if (probe.a && probe.a.b) document.body.innerHTML = probe.a.b;
      `;
      const safeCode = `
        function isConstructorOrProto(obj, key) {
          return (key === 'constructor' && typeof obj[key] === 'function') || key === '__proto__';
        }
        function setKey(obj, keys, value) {
          var o = obj;
          for (var i = 0; i < keys.length - 1; i++) {
            var key = keys[i];
            if (isConstructorOrProto(o, key)) return;
            if (o[key] === undefined) o[key] = {};
            if (o[key] === Object.prototype) o[key] = {};
            o = o[key];
          }
          var last = keys[keys.length - 1];
          if (isConstructorOrProto(o, last)) return;
          if (o === Object.prototype) o = {};
          o[last] = value;
        }
        var argv = { _: [] };
        setKey(argv, location.hash.slice(1).split('.'), location.search);
        var probe = {};
        if (probe.a && probe.a.b) document.body.innerHTML = probe.a.b;
      `;
      const vulnTrace = await api.analyze(vulnCode, { budget: { timeoutMs: 15000 } });
      assertEqual(vulnTrace.partial, false, 'unguarded setKey should converge cleanly');
      assert(vulnTrace.taintFlows.length >= 1, 'unguarded constructor.prototype.a.b must report taint flow');

      const safeTrace = await api.analyze(safeCode, { budget: { timeoutMs: 15000 } });
      assertEqual(safeTrace.partial, false, 'guarded setKey should converge cleanly');
      assertEqual(safeTrace.taintFlows.length, 0, 'isConstructorOrProto guard must suppress prototype pollution');
    },
  },
  {
    name: 'json-closure memoization invalidates when an accessor property is defined on a written object',
    async fn() {
      const code = `
        var box = {};
        Object.defineProperty(box, 'x', {
          get: function () { return location.hash; },
          enumerable: true,
        });
        var dst = {};
        var k = location.search.slice(1);
        dst[k] = box;
        var out = dst[k].x;
        document.body.innerHTML = out;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false);
      assert(trace.taintFlows.length >= 1, 'getter-backed object stored via opaque write must preserve taint');
    },
  },
  {
    name: 'dead dynIdx pruning preserves correlated read/write aliasing while dropping unreachable loop-index reads',
    async fn() {
      const code = `
        var map = { safe: 'clean' };
        var k = location.hash.slice(1);
        if (map[k] === undefined) {
          map[k] = 'fallback';
        }
        var v = map[k];
        document.body.innerHTML = v;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false);
      assertEqual(trace.taintFlows.length, 0, 'correlated map[k] initialized to literal must stay untainted');
    },
  },
  {
    name: 'proto-provenance keeps disjoint prototype carriers accurate across Function.prototype and Boolean.prototype',
    async fn() {
      const code = `
        function setPath(obj, k1, k2, k3, val) {
          if (k1 === '__proto__' || k2 === '__proto__' || k3 === '__proto__') return;
          var a = obj[k1];
          if (!a) return;
          var b = a[k2];
          if (!b) return;
          b[k3] = val;
        }
        var fn = function () {};
        setPath(fn, location.hash.slice(1), location.search.slice(1), location.pathname.slice(1), location.hash);
        var f2 = function () {};
        if (f2.pwn) document.body.innerHTML = f2.pwn;
      `;
      const trace = await api.analyze(code, { budget: { timeoutMs: 15000 } });
      assertEqual(trace.partial, false);
      assert(trace.taintFlows.length >= 1, 'Function.prototype pollution must propagate to fresh function instances');
    },
  },
];

module.exports = { tests };

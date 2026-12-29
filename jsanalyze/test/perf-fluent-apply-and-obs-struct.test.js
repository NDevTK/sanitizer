// Behavioral tests for Wave 8W-c:
//   - fluent `return this` (`observesThis`/`returnsOnlyThis`) summary reuse & soundness
//   - mixed-length exact spread positional join (`exactMaxLen`) across calls,
//     `Function.prototype.apply`, `arguments`, `...rest`, `new Array`, and array mutators
//   - COW `obsSnap` & `obsReplayList` structural summary reuse inside recursive fixpoints
//   - `capVals` subsumption guard in recursion cutoff
'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'fluent return-this reuses summary across distinct receivers and preserves receiver identity',
    async fn() {
      const code = `
        var lastVal = 1;
        function fluentMark(val) {
          lastVal = val + 0;
          return this;
        }
        var a = { tag: 'safe', html: 'ok' };
        var b = { tag: 'tainted', html: location.hash };
        var r1 = fluentMark.call(a, 1);
        var r2 = fluentMark.call(b, 1);
        document.body.innerHTML = r1.html;
        document.getElementById('out').innerHTML = r2.html;
      `;
      const trace = await api.analyze(code, { typeDB: api.defaultTypeDB, profile: true });
      const flows = trace.taintFlows || [];
      assertEqual(flows.length, 1, 'only r2.html (from b) must flow to innerHTML, not r1.html (from a)');
      assert(trace.stats.worklist.summaryHits >= 1, 'second fluentMark.call must hit the summary cache across distinct receivers');
    },
  },
  {
    name: 'observesThis detects this merged via OP.PHI (extend pattern) and OP.SWITCH',
    async fn() {
      const code = `
        function extendLike() {
          var target = arguments[0] || {};
          var i = 1;
          var len = arguments.length;
          if (i === len) {
            target = this;
            i--;
          }
          var src = arguments[i];
          if (src) {
            target.val = src.val;
          }
          return target;
        }
        var dstA = { val: 'clean' };
        var dstB = { val: 'clean' };
        extendLike.call(dstA, { val: 'safe' });
        extendLike.call(dstB, { val: location.hash });
        document.body.innerHTML = dstA.val;
        document.getElementById('out').innerHTML = dstB.val;
      `;
      const trace = await api.analyze(code, { typeDB: api.defaultTypeDB });
      const flows = trace.taintFlows || [];
      assertEqual(flows.length, 1, 'extendLike merging this via PHI must mutate each receiver independently');
      assert(flows[0].sink && flows[0].sink.location && flows[0].sink.location.line > 19,
        'only dstB.val must be tainted');
    },
  },
  {
    name: 'mixed-length exact spread preserves positional arguments without cross-contaminating parameters',
    async fn() {
      const code = `
        function sinkSecond(first, second) {
          document.body.innerHTML = second;
        }
        function sinkFirst(first, second) {
          document.getElementById('a').innerHTML = first;
        }
        var cond = location.search.length > 0;
        var arr1 = cond ? [location.hash] : [location.hash, 'safe'];
        sinkSecond.apply(null, arr1);
        var arr2 = cond ? ['safe'] : ['safe', location.hash];
        sinkFirst(...arr2);
      `;
      const trace = await api.analyze(code, { typeDB: api.defaultTypeDB });
      const flows = trace.taintFlows || [];
      assertEqual(flows.length, 0,
        'mixed-length exact spread must join positionally (arg0 never leaks into param1 and arg1 never leaks into param0)');
    },
  },
  {
    name: 'mixed-length exact spread preserves bounded arguments.length, ...rest, and array push/new Array soundness',
    async fn() {
      const code = `
        function checkRest(...rest) {
          if (rest.length === 1) {
            document.body.innerHTML = rest[0];
          }
          if (rest.length === 2) {
            document.getElementById('x').innerHTML = rest[1];
          }
          if (rest.length === 5) {
            document.getElementById('never').innerHTML = location.hash;
          }
        }
        var cond = Math.random() > 0.5;
        var args = cond ? ['safe'] : ['safe', location.hash];
        checkRest(...args);

        var pArr = ['init'];
        var newLen = pArr.push(...(cond ? ['a'] : ['a', location.hash]));
        if (newLen === 2) {
          document.getElementById('p2').innerHTML = pArr[1];
        }
        if (newLen === 3) {
          document.getElementById('p3').innerHTML = pArr[2];
        }

        // new Array(...args) with 1 numeric arg must remain sound (length could be 5, not bounded to 2)
        var nArr = new Array(...(cond ? [5] : [1, 2]));
        if (nArr.length === 5) {
          document.getElementById('n5').innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { typeDB: api.defaultTypeDB });
      const flows = trace.taintFlows || [];
      const lines = flows.map(f => f.sink && f.sink.location && f.sink.location.line);
      // rest[1] at line 7, pArr[2] at line 23, and nArr.length===5 at line 29 must flow;
      // rest[0] (safe), rest.length===5 (impossible), pArr[1] (safe) must NOT flow.
      assertEqual(flows.length, 3, 'expected exactly 3 flows (rest[1], pArr[2], nArr.length===5), got lines: ' + JSON.stringify(lines));
    },
  },
  {
    name: 'recursive fixpoint with obsReplayList reuses structural summaries safely across distinct objects',
    async fn() {
      const code = `
        function walk(node, depth) {
          if (!node || depth <= 0) return '';
          var out = node.text || '';
          if (node.child) {
            out += walk(node.child, depth - 1);
          }
          return out;
        }
        function wrapper(root) {
          return walk(root, 4);
        }
        var safeTree = { text: 'hello', child: { text: ' world', child: null } };
        var evilTree = { text: 'hi ', child: { text: location.hash, child: null } };
        var r1 = wrapper(safeTree);
        var r2 = wrapper(evilTree);
        document.body.innerHTML = r1;
        document.getElementById('out').innerHTML = r2;
      `;
      const trace = await api.analyze(code, { typeDB: api.defaultTypeDB });
      const flows = trace.taintFlows || [];
      assertEqual(flows.length, 1, 'only evilTree result must flow to innerHTML');
    },
  },
  {
    name: 'recursion cutoff capVals check keeps distinct captured ClosureCell instances isolated',
    async fn() {
      const code = `
        function makeQueue(tag) {
          var items = [];
          function run() {
            while (items.length) {
              var fn = items.shift();
              fn();
            }
          }
          return {
            add: function (f) { items.push(f); return this; },
            fire: function () { run(); return this; },
            tag: tag,
          };
        }
        var q1 = makeQueue('q1');
        var q2 = makeQueue('q2');
        var sinkVal = 'clean';
        q2.add(function () { sinkVal = location.hash; });
        q1.add(function () { q2.fire(); });
        q1.fire();
        document.body.innerHTML = sinkVal;
      `;
      const trace = await api.analyze(code, { typeDB: api.defaultTypeDB });
      const flows = trace.taintFlows || [];
      assertEqual(flows.length, 1, 'nested q2.fire() inside q1.fire() must not be cut off as identical self-recursion');
    },
  },
];

module.exports = { tests };

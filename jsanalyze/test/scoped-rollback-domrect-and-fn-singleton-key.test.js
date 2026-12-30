// scoped-rollback-domrect-and-fn-singleton-key.test.js — behavioral tests for:
//   1. Scoped recursion rollback invalidation (activeRecScopes + sideOutputsTruncated)
//   2. W3C Geometry DOMRect, CSSOM layout props, and Node/Element subtype WebIDL projection
//   3. Well-founded exact Array length & elem0 proper-substring recursion witnesses
//   4. Function-object `sk:` singleton-key tracking and `fnMintedSkIds` multi-call soundness

'use strict';

const api = require('../index.js');
const { assert } = require('./run.js');

const tests = [
  {
    name: 'scoped rollback: pre-recursion side-output summary survives unrelated recursion rollback while speculative flows roll back soundly',
    async fn() {
      const code = `
        var outEl = document.getElementById('out');
        function markAttr(el, v) {
          el.setAttribute('data-seen', v);
          return v + '!';
        }
        // Populate committed side-output summary BEFORE any recursion begins.
        var a = markAttr(outEl, 'ok');
        function walkParents(n, depth) {
          if (!n) return 'done';
          if (depth === 'tainted') {
            outEl.innerHTML = location.hash;
          }
          if (n.parentNode) {
            return walkParents(n.parentNode, depth === 'start' ? 'tainted' : depth);
          }
          return n.nodeName;
        }
        walkParents(document.body.firstChild, 'start');
        // Re-call markAttr after recursion rollback: must reuse summary cleanly with 0 rollbackDiff.
        var b = markAttr(outEl, 'ok');
        if (a !== 'ok!' || b !== 'ok!') {
          outEl.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false, profile: true });
      assert(trace.partial === false, 'scoped rollback test must converge FULL');
      assert(trace.taintFlows.length >= 1,
        'real taint flow on converged recursive pass 2 must be preserved, got ' + trace.taintFlows.length);
      const rbMiss = (trace.stats.worklist.summaryMissReasons && trace.stats.worklist.summaryMissReasons.rollbackDiff) || 0;
      assert(rbMiss === 0,
        'committed pre-recursion markAttr summary must not suffer rollbackDiff after unrelated recursion, got ' + rbMiss);
    },
  },
  {
    name: 'W3C DOMRect, CSSOM layout String props, and Node/Element subtype WebIDL projection eliminate O:? widenings',
    async fn() {
      const code = `
        var el = document.getElementById('box');
        var rect = el.getBoundingClientRect();
        if (typeof rect.left !== 'number' || typeof rect.top !== 'number' ||
            typeof rect.right !== 'number' || typeof rect.bottom !== 'number' ||
            typeof rect.width !== 'number' || typeof rect.height !== 'number') {
          document.body.innerHTML = location.hash;
        }
        var cs = window.getComputedStyle(el, null);
        if (typeof cs.overflow !== 'string' || typeof cs.borderTopWidth !== 'string' ||
            typeof cs.marginLeft !== 'string') {
          document.body.innerHTML = location.hash;
        }
        function getOffsetParent(t) {
          if (!t) return document.documentElement;
          for (var e = null, n = t.offsetParent || null; n === e && t.nextElementSibling; ) {
            n = (t = t.nextElementSibling).offsetParent;
          }
          var nm = n && n.nodeName;
          return nm && nm !== 'BODY' && nm !== 'HTML' ? n : document.documentElement;
        }
        var op = getOffsetParent(document.body.firstChild);
        if (typeof op === 'number' || typeof op === 'boolean' || typeof op === 'string') {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false, profile: true });
      assert(trace.partial === false, 'DOMRect/CSSOM/Node subtype test must converge FULL');
      assert(trace.taintFlows.length === 0,
        'typed DOMRect/CSSOM/Node subtype properties must suppress all unreachable branches, got ' + trace.taintFlows.length);
      assert(trace.stats.opaqueCalls.length === 0,
        'typed DOMRect/CSSOM/Node subtype reads must produce 0 opaque calls, got ' + trace.stats.opaqueCalls.length);
      assert(trace.stats.worklist.widenings <= 4,
        'typed offsetParent traversal loop on Node must stay tightly bounded, got ' + trace.stats.worklist.widenings);
    },
  },
  {
    name: 'Node/Element subtype WebIDL projection observes explicit HTMLElement.prototype override soundly',
    async fn() {
      const code = `
        HTMLElement.prototype.offsetParent = location.hash;
        var n = document.body.firstChild;
        var v = n.offsetParent;
        if (typeof v === 'string') {
          document.body.innerHTML = v;
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false });
      assert(trace.partial === false, 'tampered HTMLElement.prototype test must converge FULL');
      assert(trace.taintFlows.length >= 1,
        'explicit HTMLElement.prototype.offsetParent tamper must still propagate taint soundly');
    },
  },
  {
    name: 'Well-founded exact Array length and elem0 proper-substring recursion witnesses avoid spurious cutoffs',
    async fn() {
      const code = `
        // 1. Strictly decreasing exact Array length (token-slice compiler pattern)
        function foldTokens(tokens) {
          if (tokens.length === 0) return '';
          if (tokens.length === 1) return tokens[0];
          return tokens[0] + '+' + foldTokens(tokens.slice(1));
        }
        var folded = foldTokens(['a', 'b', 'c', 'd']);
        if (folded !== 'a+b+c+d') {
          document.body.innerHTML = location.hash;
        }

        // 2. Strictly shorter elem0 proper-substring match array (nested preFilter pattern)
        function peel(matchArr) {
          var inner = matchArr[1];
          if (inner && inner.indexOf('(') !== -1) {
            var m = /^:not\\((.*)\\)$/.exec(inner);
            if (m) return 'wrap<' + peel(m) + '>';
          }
          return matchArr[0];
        }
        var outer = /^:not\\((.*)\\)$/.exec(':not(:not(:disabled))');
        var peeled = peel(outer);
        if (peeled !== 'wrap<:not(:disabled)>') {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false });
      assert(trace.partial === false, 'well-founded exact array recursion test must converge FULL');
      assert(trace.taintFlows.length === 0,
        'exact array-length and elem0 proper-substring witnesses must produce exact results, got ' + trace.taintFlows.length);
    },
  },
  {
    name: 'Non-decreasing array growth recursion still terminates cleanly via recursion cutoff',
    async fn() {
      const code = `
        function grow(arr, cond) {
          if (!cond) return arr.length;
          return grow(arr.concat([1]), Math.random() > 0.5);
        }
        var n = grow([1], Math.random() > 0.5);
        if (n > 0) document.body.textContent = String(n);
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false });
      assert(trace.partial === false, 'non-decreasing array recursion must still terminate FULL');
    },
  },
  {
    name: 'Function-object sk: singleton-key tracking resolves fn[expando] exactly across helpers and containers',
    async fn() {
      const code = `
        (function () {
          var EXPANDO = 'marker_' + (1 * new Date());
          function mark(fn) {
            fn[EXPANDO] = true;
            return fn;
          }
          var registry = {
            tagged: mark(function (arg) { return 'safe:' + arg; }),
            plain: function (arg) { return 'plain:' + arg; },
          };
          function dispatch(name, payload) {
            var fn = registry[name];
            if (fn[EXPANDO]) {
              return fn(payload);
            }
            document.body.innerHTML = location.hash;
            return '';
          }
          var out = dispatch('tagged', 'hello');
          if (out !== 'safe:hello') {
            document.body.innerHTML = location.hash;
          }
          if (registry.plain[EXPANDO]) {
            document.body.innerHTML = location.hash;
          }
        })();
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false });
      assert(trace.partial === false, 'Function sk: singleton-key test must converge FULL');
      assert(trace.taintFlows.length === 0,
        'Function sk: singleton-key must prove tagged[EXPANDO] === true and plain[EXPANDO] === undefined, got ' + trace.taintFlows.length);
    },
  },
  {
    name: 'fnMintedSkIds soundness: repeated calls to a key-factory function never falsely alias distinct keys',
    async fn() {
      const code = `
        function makeKey() {
          return 'k_' + (1 * new Date());
        }
        var k1 = makeKey();
        var k2 = makeKey();
        var fn = function () {};
        fn[k1] = true;
        // k1 and k2 may differ if the clock ticks between calls, so !fn[k2] must stay reachable.
        if (!fn[k2]) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { platform: 'browser', z3: false });
      assert(trace.partial === false, 'multi-call key factory soundness test must converge FULL');
      assert(trace.taintFlows.length >= 1,
        'distinct calls to makeKey() must invalidate singletonKeyId so !fn[k2] remains reachable');
    },
  },
];

module.exports = { tests };

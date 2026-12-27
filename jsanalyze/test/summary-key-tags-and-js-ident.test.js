// summary-key-tags-and-js-ident.test.js — focused unit tests for Wave 6Z:
//   * Caller-scoped key-owner tags (`forInOf`, `ownKeyOf`, `inBoundsOf`,
//     `keyFresh`, `_keySourceSym`) stripped on cached splitSummary store and
//     reattached cleanly on caller replay (fixing recursive predicate helpers
//     like `mixin-deep` 1.3.2 `isValidKey` and preventing cross-caller leaks)
//   * Strict ECMA-262 ASCII `T_JS_IDENT` + binding-declaration position
//     (`var`/`let`/`const <id> =|;|,|\n`) -> `C_CODE` soundness and precision

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'cached boolean predicate helper retains prototype-key exclusions across recursive for..in loops',
    async fn() {
      const code = `
        function isValidKey(key) {
          return key !== '__proto__' && key !== 'constructor' && key !== 'prototype';
        }
        function copy(val, key) {
          if (!isValidKey(key)) return;
          var obj = this[key];
          if (obj && typeof val === 'object') {
            for (var k in val) copy.call(obj, val[k], k);
          } else {
            this[key] = val;
          }
        }
        const payload = JSON.parse(process.argv[2]);
        const target = {};
        for (var k in payload) copy.call(target, payload[k], k);
        const cp = require('node:child_process');
        const probe = {};
        if (probe.cmd) cp.execSync(probe.cmd);
      `;
      const tr = await api.analyze(code, { platform: 'node', z3: false });
      assertEqual(tr.taintFlows.length, 0,
        'guarded recursive for..in copy must not report prototype pollution: ' + JSON.stringify(tr.taintFlows));

      // Removing the guard must still detect the prototype pollution flow.
      const unguarded = code.replace('if (!isValidKey(key)) return;', '');
      const trVuln = await api.analyze(unguarded, { platform: 'node', z3: false });
      assert(trVuln.taintFlows.length > 0, 'unguarded recursive for..in copy must report prototype pollution');
    },
  },
  {
    name: 'cached predicate replay does not leak caller 1 forInOf provenance onto caller 2 unrelated argument',
    async fn() {
      const code = `
        function isNotBad(k) {
          return k !== '__proto__' && k !== 'constructor' && k !== 'prototype';
        }
        const src = JSON.parse(process.argv[2]);
        const safeObj = { safeKey: 'ok' };
        for (const k in safeObj) {
          if (isNotBad(k)) console.log('first', k);
        }
        const rawKey = String(process.argv[3]);
        if (isNotBad(rawKey)) {
          console.log('second', rawKey);
          const out = safeObj[rawKey];
          if (out) require('node:child_process').execSync(out);
        }
      `;
      const tr = await api.analyze(code, { platform: 'node', z3: false });
      const secondLog = tr.calls.find(c =>
        c.callee && c.callee.methodName === 'log' &&
        c.args && c.args[0] && c.args[0].value === 'second'
      );
      assert(secondLog && secondLog.args[1], 'expected second console.log call');
      const v2 = secondLog.args[1];
      assert(!v2.forInOf || v2.forInOf.size === 0,
        'caller 2 rawKey must not inherit caller 1 forInOf tag: ' + JSON.stringify(v2));
      assert(v2.sanitizedFor && v2.sanitizedFor.has('!__proto__') &&
        v2.sanitizedFor.has('!constructor') && v2.sanitizedFor.has('!prototype'),
        'caller 2 rawKey must still receive predicate sanitizer facts');
    },
  },
  {
    name: 'strict JS BindingIdentifier regex clears var/let/const declaration-position code sinks',
    async fn() {
      const safe = `
        const name = process.argv[2];
        if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
        const body1 = '  var ' + name + ' = __append;\\n  return 1;';
        const body2 = 'let ' + name + ';\\n';
        const body3 = 'const ' + name + ' = 42;';
        new Function('__append', body1);
        new Function(body2);
        new Function(body3);
      `;
      const tr = await api.analyze(safe, { platform: 'node', z3: false });
      assertEqual(tr.taintFlows.length, 0,
        'strict identifier in var/let/const binding position must clear code sinks: ' + JSON.stringify(tr.taintFlows));
    },
  },
  {
    name: 'JS binding declaration check rejects whitespace, expression position, unclosed quotes/comments, and tainted RHS',
    async fn() {
      const unsafeCases = [
        ['whitespace allowed in regex', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$\\s]+$/.test(name)) throw new Error('bad');
          new Function('var ' + name + ' = 1;');
        `],
        ['Unicode line separator allowed in regex', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$\\u2028]+$/.test(name)) throw new Error('bad');
          new Function('var ' + name + ' = 1;');
        `],
        ['expression position (RHS of =)', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function('var x = ' + name + ';');
        `],
        ['return expression position', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function('return ' + name + ';');
        `],
        ['inside unclosed string literal', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function("'hello; var " + name + " = 1;'");
        `],
        ['inside block comment', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function("/* var " + name + " = 1;");
        `],
        ['incomplete declaration without tail delimiter', `
          const name = process.argv[2];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function('var ' + name);
        `],
        ['tainted RHS after safe binding identifier', `
          const name = process.argv[2];
          const rhs = process.argv[3];
          if (!/^[a-zA-Z_$][0-9a-zA-Z_$]*$/.test(name)) throw new Error('bad');
          new Function('var ' + name + ' = ' + rhs + ';');
        `],
      ];
      for (const [label, src] of unsafeCases) {
        const tr = await api.analyze(src, { platform: 'node', z3: false });
        assert(tr.taintFlows.length > 0, 'unsafe case MUST still report code flow: ' + label);
      }
    },
  },
  {
    name: 'nested higher-order calls with disjoint callbacks do not falsely widen scalar args while genuine callback recursion terminates soundly',
    async fn() {
      // Three nested `each(arr, cb, mode)` calls with strictly disjoint callback
      // functions (`outerCb`, `midCb`, `innerCb`): previously `midCb` was marked
      // `isRecursive` so `innerCb` falsely widened `mode` ('safe' vs 'unsafe')
      // against `midCb`. Genuine recursion (`recCb` calling `each(..., recCb)`)
      // must still hit recursive cutoff and preserve taint.
      const code = `
        function each(arr, cb, mode) {
          for (let i = 0; i < arr.length; i++) cb(arr[i], mode);
        }
        const safeOut = [];
        const vulnOut = [];
        each(['a'], function outerCb(x, m1) {
          each([x], function midCb(y, m2) {
            each([y], function innerCb(z, m3) {
              if (m3 === 'safe') safeOut.push(z);
              else vulnOut.push(location.hash);
            }, 'safe');
          }, 'mid');
        }, 'outer');
        document.getElementById('safe').innerHTML = safeOut.join('');

        function recTree(items) {
          each(items, function recCb(item) {
            if (item && item.children) recTree(item.children);
            else vulnOut.push(item.text);
          }, 'rec');
        }
        const root = { children: [{ text: location.search }] };
        recTree([root]);
        document.getElementById('vuln').innerHTML = vulnOut.join('');
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'higher-order nested + recursive analysis must complete without partial');
      assertEqual(tr.taintFlows.length, 1, 'only vulnOut must flow to innerHTML (no false scalar widening into safeOut)');
    },
  },
  {
    name: 'converged allocating recursive helper promotes site-guarded summary without cross-site aliasing or taint loss',
    async fn() {
      // Recursive helper allocating fresh wrapper objects on every call,
      // invoked from two distinct sites (one clean, one tainted) and repeatedly
      // from the same site to exercise promoted `requiredSiteCtx` hits.
      const code = `
        const registry = Object.create(null);
        function register(bucket, key, spec) {
          const entry = { key, payload: spec.payload, flag: !!spec.flag };
          if (!registry[bucket]) registry[bucket] = [];
          registry[bucket].push(entry);
          if (spec.nested) {
            register(bucket, key + ':sub', { payload: spec.payload, flag: false, nested: false });
          }
          return entry;
        }
        const cleanA = register('safe', 'k1', { payload: 'hello', nested: true });
        const cleanB = register('safe', 'k1', { payload: 'hello', nested: true });
        const tainted = register('user', 'k1', { payload: location.hash, nested: true });
        document.getElementById('s1').innerHTML = cleanA.payload;
        document.getElementById('s2').innerHTML = cleanB.payload;
        document.getElementById('s3').innerHTML = registry.safe[0].payload;
        document.getElementById('v1').innerHTML = tainted.payload;
        document.getElementById('v2').innerHTML = registry.user[1].payload;
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'allocating recursive helper must converge cleanly');
      assertEqual(tr.taintFlows.length, 2, 'only tainted/registry.user sinks must flow (clean sites stay isolated)');
    },
  },
  {
    name: 'recursive field-tag cutoff subsumes concrete booleans under ancestor widened Boolean without losing taint',
    async fn() {
      const code = `
        function walk(opts, depth) {
          if (opts.flag) {
            walk({ flag: false, data: opts.data }, depth + 1);
          } else if (depth < 1) {
            walk({ flag: true, data: opts.data }, depth + 1);
          } else {
            document.getElementById('out').innerHTML = opts.data;
          }
        }
        const coin = Math.random() > 0.5;
        walk({ flag: coin, data: location.hash }, 0);
      `;
      const tr = await api.analyze(code, { z3: false });
      assertEqual(tr.partial, false, 'widened Boolean field-tag recursion must converge without partial');
      assert(tr.taintFlows.length >= 1, 'tainted opts.data must reach innerHTML across recursive boolean transitions');
    },
  },
];

module.exports = { tests };

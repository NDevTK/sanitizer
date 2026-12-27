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
];

module.exports = { tests };

// smt-replace-and-proto-chain.test.js — focused behavioral tests for Wave 8K-1:
//   * Exact SMT-LIB 2.6 str.replace / str.replace_all literal-equality reduction
//     (mkCmp) and literal-equality contradiction folding (mkAnd), plus positive
//     str.indexOf / str.includes special-key exclusion (refineStringContains)
//   * ECMA-262 §17 builtinProtoChain for callable/constructor TypeDB types
//     (Function.prototype.call shadows Object.prototype.call on Error/Object/etc.,
//     while mutating Function.prototype.call or deleting it falls through accurately)
//   * Induction-variable shifted array-element tracking (denseRel.elem / prevElem)
//     for relational prev-element prototype guards (`key === 'prototype' &&
//     t > 0 && keys[t - 1] === 'constructor'`) with full mutation & entry soundness

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'Exact SMT str.replace_all equality reduction and mkAnd contradiction fold without Z3 hang',
    async fn() {
      const SMT = api.smt;
      const x = SMT.mkSym('seg', 'String');
      const r1 = SMT.mkReplaceAll(x, SMT.mkConst('~1'), SMT.mkConst('/'));
      const r2 = SMT.mkReplaceAll(r1, SMT.mkConst('~0'), SMT.mkConst('~'));

      // Target `"__proto__"` contains neither `"~"` nor `"/"` (nor `"~0"`/`"~1"`),
      // so nested str.replace_all collapses exactly to `(= |seg| "__proto__")`.
      const eqProto = SMT.mkCmp('===', r2, SMT.mkConst('__proto__'));
      assertEqual(eqProto.expr, '(= |seg| "__proto__")', 'nested replace_all must collapse exactly');

      // Conjoining with `(str.contains |seg| "~")` immediately folds to concrete false.
      const hasTilde = SMT.mkContains(x, SMT.mkConst('~'));
      const conj = SMT.mkAnd(hasTilde, eqProto);
      assert(conj && conj.value && conj.value.kind === 'bool' && conj.value.val === false,
        'contradictory contains("~") && eq("__proto__") must fold to concrete false: ' + (conj && conj.expr));

      // `s.replaceAll("<", "&lt;") === "<script>"` is identically false (`"&lt;"` absent, `"<"` present).
      const esc = SMT.mkReplaceAll(x, SMT.mkConst('<'), SMT.mkConst('&lt;'));
      const eqTag = SMT.mkCmp('===', esc, SMT.mkConst('<script>'));
      assert(eqTag && eqTag.value && eqTag.value.kind === 'bool' && eqTag.value.val === false,
        'replaceAll("<", "&lt;") === "<script>" must fold to false');
      const neqTag = SMT.mkCmp('!==', esc, SMT.mkConst('<script>'));
      assert(neqTag && neqTag.value && neqTag.value.kind === 'bool' && neqTag.value.val === true,
        'replaceAll("<", "&lt;") !== "<script>" must fold to true');

      // Sound negative control: when replacement appears in target (`"b"` in `"bb"`),
      // do NOT wrongly collapse `replaceAll(x, "a", "b") === "bb"` to `x === "bb"`.
      const repAB = SMT.mkReplaceAll(x, SMT.mkConst('a'), SMT.mkConst('b'));
      const eqBB = SMT.mkCmp('===', repAB, SMT.mkConst('bb'));
      assert(eqBB.expr.includes('str.replace_all'),
        'must preserve str.replace_all when replacement appears in target: ' + eqBB.expr);

      // End-to-end: `indexOf("~") !== -1` + RFC 6901 unescape excludes __proto__/constructor/prototype.
      const trace = await api.analyze(`
        const k0 = process.argv[2];
        const dst = {};
        if (k0 && k0.indexOf('~') !== -1) {
          const k = k0.replace(/~1/g, '/').replace(/~0/g, '~');
          dst[k][process.argv[3]] = process.argv[4];
        }
        const probe = {};
        require('child_process').exec(probe.cmd || 'ls');
      `, { platform: 'node' });
      assertEqual(trace.partial, false, 'unescape guard test must complete without partial');
      assertEqual(trace.taintFlows.length, 0,
        'key containing "~" unescaped via ~1->/, ~0->~ cannot equal __proto__/constructor');
    },
  },
  {
    name: 'ECMA-262 §17 builtinProtoChain: Function.prototype.call shadows Object.prototype.call on built-in constructors',
    async fn() {
      // 1. Polluting Object.prototype.call = Function must NOT hijack Error.call(...)
      //    because Function.prototype owns .call and sits ahead of Object.prototype.
      const tShadowed = await api.analyze(`
        const o = {};
        const F = o['constructor']['constructor'];
        o['constructor']['prototype']['call'] = F;
        var SubErr = (function (_super) {
          function SubErr(msg) { return _super.call(this, msg); }
          return SubErr;
        }(Error));
        new SubErr(process.argv[2]);
      `, { platform: 'node' });
      assertEqual(tShadowed.taintFlows.length, 0,
        'Object.prototype.call must be shadowed by Function.prototype.call on Error');

      // 2. Polluting Function.prototype.call = Function MUST hijack Error.call(...).
      const tFnProto = await api.analyze(`
        const o = {};
        const F = o['constructor']['constructor'];
        F['prototype']['call'] = F;
        var SubErr = (function (_super) {
          function SubErr(msg) { return _super.call(this, msg); }
          return SubErr;
        }(Error));
        new SubErr(process.argv[2]);
      `, { platform: 'node' });
      assert(tFnProto.taintFlows.some(f => f.sink.kind === 'code' && f.sink.targetType === 'GlobalFunctionCtor'),
        'Function.prototype.call = Function must reach GlobalFunctionCtor sink on Error.call');

      // 3. Deleting Function.prototype.call exposes Object.prototype.call = Function.
      const tDeleted = await api.analyze(`
        const o = {};
        const F = o['constructor']['constructor'];
        delete F['prototype']['call'];
        o['constructor']['prototype']['call'] = F;
        var SubErr = (function (_super) {
          function SubErr(msg) { return _super.call(this, msg); }
          return SubErr;
        }(Error));
        new SubErr(process.argv[2]);
      `, { platform: 'node' });
      assert(tDeleted.taintFlows.some(f => f.sink.kind === 'code' && f.sink.targetType === 'GlobalFunctionCtor'),
        'deleting Function.prototype.call must allow fallthrough to Object.prototype.call');
    },
  },
  {
    name: 'Induction-variable prevElem tracking proves keys[t - 1] === "constructor" guards and remains sound on mutations/pre-seeded ctors',
    async fn() {
      const makeLoop = (guarded, mutateKeys, initDoc) => `
        const { exec } = require('child_process');
        function setByPath(doc, path, val) {
          const keys = path.split('/');
          let obj = doc;
          let t = 1;
          const len = keys.length;
          while (true) {
            let key = keys[t];
            if (key && key.indexOf('~') !== -1) {
              key = key.replace(/~1/g, '/').replace(/~0/g, '~');
            }
            ${guarded ? `
            if (key === '__proto__' || (key === 'prototype' && t > 0 && keys[t - 1] === 'constructor')) {
              throw new TypeError('banned');
            }` : ''}
            ${mutateKeys ? `keys[t] = 'safe';` : ''}
            t++;
            if (t >= len) {
              obj[key] = val;
              return doc;
            }
            obj = obj[key];
          }
        }
        setByPath(${initDoc}, process.argv[2], process.argv[3]);
        const opts = {};
        exec(opts.cmd || 'ls');
      `;

      // 1. Unguarded loop: must report prototype pollution -> exec.
      const tVuln = await api.analyze(makeLoop(false, false, '{}'), { platform: 'node' });
      assertEqual(tVuln.partial, false, 'unguarded loop must complete full');
      assert(tVuln.taintFlows.some(f => f.sink.kind === 'command'),
        'unguarded path-walk loop must report command sink via prototype pollution');

      // 2. Guarded loop (`keys[t - 1] === "constructor"`): must prove 0 flows (FULL).
      const tSafe = await api.analyze(makeLoop(true, false, '{}'), { platform: 'node' });
      assertEqual(tSafe.partial, false, 'guarded loop must complete full');
      assertEqual(tSafe.taintFlows.length, 0,
        'guarded loop blocking __proto__ and constructor/prototype must report 0 flows');

      // 3. Sound negative control A: mutating `keys[t] = "safe"` inside the loop
      //    invalidates prevElem (in V8, `"/constructor/prototype/cmd"` sets keys[1]="safe"
      //    after reading key="constructor", bypassing `keys[t - 1] === "constructor"`!).
      const tMut = await api.analyze(makeLoop(true, true, '{}'), { platform: 'node' });
      assert(tMut.taintFlows.some(f => f.sink.kind === 'command'),
        'mutating keys inside loop bypasses keys[t - 1] guard and must still report flow');

      // 4. Sound negative control B: pre-seeded `doc = Object` reaches Object.prototype
      //    on `t = 1` (`path = "/prototype/cmd"`, where `keys[0] === "" !== "constructor"`).
      const tSeeded = await api.analyze(makeLoop(true, false, 'Object'), { platform: 'node' });
      assert(tSeeded.taintFlows.some(f => f.sink.kind === 'command'),
        'pre-seeded Object root bypasses keys[t - 1] === "constructor" and must still report flow');
    },
  },
];

module.exports = { tests };

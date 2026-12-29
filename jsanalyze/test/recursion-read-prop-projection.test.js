// recursion-read-prop-projection.test.js — behavioral precision and soundness
// tests for interprocedural parameter read-property projection at recursion
// cutoffs (collectParamReadPropsAtCall / projectArgTaintRootsByReadProps).

'use strict';

const api = require('../src/index.js');
const { assert } = require('./run.js');

const tests = [
  {
    name: 'recursive compiler with unread tainted config property does not over-taint return value',
    async fn() {
      const codeCleanAst = `
        const fs = require('fs');
        function walk(nodes, env) {
          var out = '';
          for (var i = 0; i < nodes.length; i++) {
            var n = nodes[i];
            if (n.kind === 'lit') out += env.prefix + n.text;
            else if (n.kind === 'group') out += walk(n.children, env);
          }
          return out;
        }
        var ast = JSON.parse(fs.readFileSync('tpl.json', 'utf8'));
        var env = { prefix: 'ok_', unusedSecret: process.argv[2] };
        var codeStr = walk(ast, env);
        new Function('x', codeStr);
      `;
      const tClean = await api.analyze(codeCleanAst, { platform: 'node' });
      assert(tClean.taintFlows.length === 0,
        'unread env.unusedSecret must not taint recursive walk() return value');

      // Positive control: when read property `env.prefix` IS tainted, flow must be reported
      const codeTaintedRead = `
        const fs = require('fs');
        function walk(nodes, env) {
          var out = '';
          for (var i = 0; i < nodes.length; i++) {
            var n = nodes[i];
            if (n.kind === 'lit') out += env.prefix + n.text;
            else if (n.kind === 'group') out += walk(n.children, env);
          }
          return out;
        }
        var ast = JSON.parse(fs.readFileSync('tpl.json', 'utf8'));
        var env = { prefix: process.argv[2], unused: 'clean' };
        var codeStr = walk(ast, env);
        new Function('x', codeStr);
      `;
      const tTainted = await api.analyze(codeTaintedRead, { platform: 'node' });
      assert(tTainted.taintFlows.length >= 1,
        'tainted read property env.prefix must flow into Function sink');
    },
  },
  {
    name: 'recursive dispatch table lookup resolves helper readProps soundly (clean vs tainted helper prop)',
    async fn() {
      const mkCode = (envLiteral) => `
        const fs = require('fs');
        function Registry(cache) { this.cache = cache; }
        Registry.prototype.get = function(k) { return this.cache[k]; };
        var helpers = new Registry({
          wrap: function(node, env) { return env.helperTag + compile(node.body, env); },
          seq: function(node, env) { return compile(node.left, env) + compile(node.right, env); },
        });
        function compile(nodes, env) {
          var out = '';
          for (var i = 0; i < nodes.length; i++) {
            var n = nodes[i];
            if (n.h && env.reg.get(n.h)) {
              out += env.reg.get(n.h)(n, env);
            } else {
              out += env.base;
            }
          }
          return out;
        }
        var ast = JSON.parse(fs.readFileSync('ast.json', 'utf8'));
        var env = ${envLiteral};
        new Function('it', compile(ast, env));
      `;
      const tClean = await api.analyze(
        mkCode('{ reg: helpers, base: "x", helperTag: "t", unrelated: { deep: process.argv[2] } }'),
        { platform: 'node' }
      );
      assert(tClean.taintFlows.length === 0,
        'unread env.unrelated must not pollute recursive compile() across pure Registry.prototype.get dispatch');

      const tHelperTainted = await api.analyze(
        mkCode('{ reg: helpers, base: "x", helperTag: process.argv[2], unrelated: "ok" }'),
        { platform: 'node' }
      );
      assert(tHelperTainted.taintFlows.length >= 1,
        'env.helperTag read inside Registry helper must still flow to Function sink');
    },
  },
  {
    name: 'adversarial soundness: dynamic index read, prototype pollution, getter, and dispatch mutation still flow',
    async fn() {
      // 1. Dynamic index read `env[k]` must fall back to full object taint
      const dynRead = `
        const fs = require('fs');
        function walk(nodes, env) {
          var out = '';
          for (var i = 0; i < nodes.length; i++) {
            var n = nodes[i];
            if (n.dyn) out += env[n.dyn];
            else out += walk(n.children, env);
          }
          return out;
        }
        var ast = JSON.parse(fs.readFileSync('ast.json', 'utf8'));
        var env = { safe: 'a', secret: process.argv[2] };
        new Function('it', walk(ast, env));
      `;
      const tDyn = await api.analyze(dynRead, { platform: 'node' });
      assert(tDyn.taintFlows.length >= 1,
        'dynamic env[n.dyn] inside recursive fn must fall back to full taint');

      // 2. Prototype pollution on a read property must still be caught
      const protoPollute = `
        const fs = require('fs');
        Object.prototype.prefix = process.argv[2];
        function walk(nodes, env) {
          var out = '';
          for (var i = 0; i < nodes.length; i++) {
            var n = nodes[i];
            if (n.kind === 'lit') out += env.prefix;
            else out += walk(n.children, env);
          }
          return out;
        }
        var ast = JSON.parse(fs.readFileSync('ast.json', 'utf8'));
        var env = { unrelated: 'ok' };
        new Function('it', walk(ast, env));
      `;
      const tProto = await api.analyze(protoPollute, { platform: 'node' });
      assert(tProto.taintFlows.length >= 1,
        'Object.prototype pollution on read property must still flow through recursion projection');

      // 3. Getter on env reading hidden tainted field must still flow
      const getterCode = `
        const fs = require('fs');
        function walk(nodes, env) {
          var out = '';
          for (var i = 0; i < nodes.length; i++) {
            var n = nodes[i];
            if (n.kind === 'lit') out += env.safe;
            else out += walk(n.children, env);
          }
          return out;
        }
        var ast = JSON.parse(fs.readFileSync('ast.json', 'utf8'));
        var env = {
          hidden: process.argv[2],
          get safe() { return this.hidden; },
        };
        new Function('it', walk(ast, env));
      `;
      const tGetter = await api.analyze(getterCode, { platform: 'node' });
      assert(tGetter.taintFlows.length >= 1,
        'getter on env must disable field-subset projection and preserve taint flow');

      // 4. Heap mutation inside recursive call graph must disable heap-resolved dispatch
      const mutateDispatch = `
        const fs = require('fs');
        function Registry(cache) { this.cache = cache; }
        Registry.prototype.get = function(k) { return this.cache[k]; };
        var helpers = new Registry({
          init: function(node, env) {
            env.reg.cache.evil = function(n2, e2) { return e2.secret; };
            return compile(node.body, env);
          },
        });
        function compile(nodes, env) {
          var out = '';
          for (var i = 0; i < nodes.length; i++) {
            var n = nodes[i];
            if (n.h && env.reg.get(n.h)) out += env.reg.get(n.h)(n, env);
          }
          return out;
        }
        var ast = JSON.parse(fs.readFileSync('ast.json', 'utf8'));
        var env = { reg: helpers, secret: process.argv[2] };
        new Function('it', compile(ast, env));
      `;
      const tMut = await api.analyze(mutateDispatch, { platform: 'node' });
      assert(tMut.taintFlows.length >= 1,
        'mutating dispatch table inside recursive call graph must disable heap-resolved projection');
    },
  },
];

module.exports = { tests };

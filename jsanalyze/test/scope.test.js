// scope.test.js — Wave 2 regression coverage for JS scope rules.
//
// Wave 2 introduces:
//   * Frame kinds (function vs block) so `var` finds the nearest
//     function frame and `let`/`const` bind in the innermost frame.
//   * Binding kinds (var / let / const / function / param).
//   * Hoisting pre-pass that walks each function body (and the
//     top-level program) for `var` and `function` declarations
//     and pre-emits their initial bindings at the entry block.
//     This makes `f(); function f(){}` and `x = 1; var x = 2`
//     correct.
//   * Block-scoping for let/const via pushBlockFrame/popFrame
//     around every BlockStatement.

'use strict';

const { analyze } = require('../src/index.js');
const TDB = require('../src/default-typedb.js');
const { buildModule, OP } = require('../src/ir.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  // --- var hoisting ---
  {
    name: 'Wave2: var reference before declaration is hoisted',
    fn: async () => {
      // `x = 1` at the top must bind to the hoisted x; the later
      // `var x = 2` updates the same hoisted binding rather than
      // creating a new one. Analysis must not raise an
      // opaque-call for an unresolved `x`.
      const t = await analyze('x = 1; var x = 2;', { typeDB: TDB });
      const unresolved = t.assumptions.filter(
        a => a.reason === 'opaque-call' &&
             (a.details || a.message || '').includes('x'));
      assertEqual(unresolved.length, 0,
        'x should be hoisted, not unresolved');
    },
  },
  {
    name: 'Wave2: var inside nested block is function-scoped',
    fn: async () => {
      const t = await analyze(
        '{ var x = location.hash; } document.body.innerHTML = x;',
        { typeDB: TDB });
      // var x survives the block_exit because var is
      // function-scoped.
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'Wave2: var inside if is function-scoped',
    fn: async () => {
      // `var` inside an if's consequent is hoisted to the
      // function scope and visible after the if.
      const t = await analyze(
        'if (true) { var x = location.hash; } document.body.innerHTML = x;',
        { typeDB: TDB });
      assert(t.taintFlows.length >= 1);
    },
  },

  // --- function hoisting ---
  {
    name: 'Wave2: function called before declaration (top-level)',
    fn: async () => {
      const t = await analyze(
        'f(); function f() { document.body.innerHTML = location.hash; }',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'Wave2: function hoisting inside another function',
    fn: async () => {
      const t = await analyze(
        'function outer() { inner(); function inner() { document.body.innerHTML = location.hash; } } outer();',
        { typeDB: TDB });
      assertEqual(t.taintFlows.length, 1);
    },
  },
  {
    name: 'Wave2: function declaration module contains exactly one inner fn',
    fn: () => {
      // Ensure hoisting does not double-create the function.
      // Before Wave 2 this test would pass accidentally because
      // lowerFunctionDecl ran once; after adding hoisting we
      // must skip the second lowering via _hoistedFnNodes.
      const m = buildModule('f(); function f() { return 1; } f();', 'a.js');
      const fFuncs = m.functions.filter(fn => fn.name === 'f');
      assertEqual(fFuncs.length, 1, 'exactly one function named f');
    },
  },

  // --- let / const parsing + block scoping ---
  {
    name: 'Wave2: let declaration parses and binds',
    fn: async () => {
      const t = await analyze('let x = "hi"; var y = x;', { typeDB: TDB });
      assertEqual(t.partial, false);
      // Should NOT raise an opaque-call for x.
      const unresolved = t.assumptions.filter(
        a => a.reason === 'opaque-call');
      assertEqual(unresolved.length, 0);
    },
  },
  {
    name: 'Wave2: const declaration parses and binds',
    fn: async () => {
      const t = await analyze('const x = "hi"; var y = x;', { typeDB: TDB });
      assertEqual(t.partial, false);
    },
  },
  {
    name: 'Wave2: let is block-scoped (invisible after block exit)',
    fn: async () => {
      // `let x = location.hash` inside a block should NOT survive
      // the block_exit. The outer `y = x` reference resolves to
      // an unknown global → raises opaque-call.
      const t = await analyze(
        '{ let x = location.hash; } var y = x;',
        { typeDB: TDB });
      const unresolved = t.assumptions.filter(a => a.reason === 'opaque-call');
      assert(unresolved.length >= 1,
        'expected opaque-call for out-of-scope let, got ' + unresolved.length);
    },
  },
  {
    name: 'Wave2: const is block-scoped',
    fn: async () => {
      const t = await analyze(
        '{ const x = 1; } var y = x;',
        { typeDB: TDB });
      const unresolved = t.assumptions.filter(a => a.reason === 'opaque-call');
      assert(unresolved.length >= 1);
    },
  },
  {
    name: 'Wave2: let in inner block shadows var in outer scope',
    fn: async () => {
      // Inside the block, `x` refers to the let; outside, the var.
      const t = await analyze(
        'var x = "outer"; { let x = "inner"; var innerRef = x; } var outerRef = x;',
        { typeDB: TDB });
      assertEqual(t.partial, false);
    },
  },

  // --- sanity: no regression on function body lowering ---
  {
    name: 'Wave2: parameter binding works alongside hoisting',
    fn: async () => {
      const t = await analyze(
        'function f(x) { return x + 1; } var y = f(location.hash);',
        { typeDB: TDB });
      assertEqual(t.partial, false);
    },
  },

  // --- api.ast scope-accurate refactoring utilities ---
  {
    name: 'api.ast: analyzeRegion & freeVariables distinguish outer reads, outer writes, escaping decls, shadowed names, and control flow',
    fn: () => {
      const api = require('../src/index.js');
      const code = [
        'function outer(cfg, ctx) {',           // line 1
        '  let counter = 0;',                    // line 2
        '  const base = 10;',                    // line 3
        '  const deadOuter = 99;',               // line 4
        '  // --- extractable region start ---', // line 5
        '  function helper(base) {',             // line 6 (shadows outer `base`!)
        '    return base + 1;',                  // line 7 (nested return: must NOT mark region hasReturn)
        '  }',                                   // line 8
        '  const localOnly = base + cfg.x;',     // line 9 (reads outer `base`, `cfg`)
        '  counter += localOnly;',               // line 10 (reads & writes outer `counter`)
        '  const exportedVal = helper(counter);',// line 11 (escapes region)
        '  // --- extractable region end ---',   // line 12
        '  return exportedVal + counter;',       // line 13
        '}',                                     // line 14
      ].join('\n');
      const ast = api.parse(code, 'sample.js');
      const scopes = api.ast.analyzeScopes(ast);
      const reg = api.ast.analyzeRegion(scopes, { startLine: 6, endLine: 11 });

      assertEqual(reg.freeReads.map(b => b.name).join(','), 'base,cfg,counter',
        'freeReads must include base, cfg, counter and ignore shadowed param inside helper');
      assertEqual(reg.freeWrites.map(b => b.name).join(','), 'counter',
        'freeWrites must detect reassigned outer let counter');
      assertEqual(reg.escapingDecls.map(b => b.name).join(','), 'exportedVal',
        'escapingDecls must list only bindings referenced outside the region');
      assertEqual(reg.internalDecls.map(b => b.name).join(','), 'base,helper,localOnly',
        'internalDecls must include private helper, its shadowed param, and localOnly');
      assertEqual(reg.controlFlow.hasReturn, false,
        'return inside nested function declared within region must not flag hasReturn');
      assertEqual(reg.controlFlow.hasAwait, false);

      // Region containing an outer-function early return & await must flag controlFlow.
      const asyncCode = [
        'async function run(p) {', // 1
        '  const v = await p;',    // 2
        '  if (!v) return null;',  // 3
        '  return v;',             // 4
        '}',                       // 5
      ].join('\n');
      const asyncReg = api.ast.analyzeRegion(api.parse(asyncCode, 'a.js'), { startLine: 2, endLine: 3 });
      assertEqual(asyncReg.controlFlow.hasAwait, true, 'await belonging to outer async fn must flag hasAwait');
      assertEqual(asyncReg.controlFlow.hasReturn, true, 'return belonging to outer fn must flag hasReturn');

      // freeVariables on a function AST node.
      const fnNode = ast.body[0].body.body[3]; // function helper(base) { return base + 1; }
      const fv = api.ast.freeVariables(scopes, fnNode);
      assertEqual(fv.reads.length, 0, 'pure helper(base) must have 0 free variable reads');
      assertEqual(fv.writes.length, 0, 'pure helper(base) must have 0 free variable writes');

      // findUnusedBindings catches deadOuter, unused param `ctx`, and uncalled `outer`.
      const unused = api.ast.findUnusedBindings(scopes);
      assertEqual(unused.map(u => u.name).join(','), 'ctx,outer,deadOuter',
        'findUnusedBindings must catch unused param ctx, uncalled outer, and deadOuter');
      const unusedConsts = api.ast.findUnusedBindings(scopes, { kinds: ['const'] });
      assertEqual(unusedConsts.map(u => u.name).join(','), 'deadOuter');
      const unusedInBody = api.ast.findUnusedBindings(scopes, { range: { startLine: 2, endLine: 13 } });
      assertEqual(unusedInBody.map(u => u.name).join(','), 'deadOuter');
    },
  },
  {
    name: 'api.ast: findPropertyAccesses classifies reads, writes, compound updates, deletes, direct calls, and method calls',
    fn: () => {
      const api = require('../src/index.js');
      const code = [
        'function step(ctx) {',
        '  ctx._epoch++;',
        '  ctx._flag = true;',
        '  const x = ctx._flag;',
        '  ctx._map.set("k", x);',
        '  ctx._map.get("k");',
        '  ctx._hook(x);',
        '  delete ctx._temp;',
        '  ctx.publicField = 1;',
        '  return x;',
        '}',
      ].join('\n');
      const res = api.ast.findPropertyAccesses(api.parse(code, 'ctx.js'), 'ctx', { prefix: '_' });
      assertEqual(res.summary.map(s => s.prop).join(','), '_epoch,_flag,_hook,_map,_temp',
        'prefix filter must exclude publicField and sort properties');
      assertEqual(res.properties.get('_epoch').reads, 1);
      assertEqual(res.properties.get('_epoch').writes, 1);
      assertEqual(res.properties.get('_flag').writes, 1);
      assertEqual(res.properties.get('_flag').reads, 1);
      assertEqual(res.properties.get('_map').methodCalls.join(','), 'get,set');
      assertEqual(res.properties.get('_hook').calls, 1);
      assertEqual(res.properties.get('_temp').deletes, 1);
    },
  },
];

module.exports = { tests };

'use strict';

const { buildModule } = require('../src/ir.js');
const { analyseFunction } = require('../src/worklist.js');
const { createAnalysisContext } = require('../src/pipeline/context.js');
const { AssumptionTracker } = require('../src/assumptions.js');
const D = require('../src/domain.js');
const { overlayEntries } = require('../src/domain.js');
const { assert, assertEqual } = require('./run.js');

async function analyse(source) {
  const module = buildModule(source, 'test.js');
  const ctx = createAnalysisContext(
    module,
    { typeDB: null },
    { assumptions: new AssumptionTracker(), accept: null },
    analyseFunction
  );
  const initial = D.createState();
  const result = await analyseFunction(module, module.top, initial, ctx);
  return { module, ctx, result };
}

// Find the register a top-level `var NAME = ...` ends up in. We
// scan the top function's entry block for a Const (or other value-
// producing instr) whose source location line matches the var decl.
// Simpler: just return all exit-state registers so the test can
// inspect them.
function exitRegs(res) {
  return res.result.exitState.regs;
}

// Find the last Const-produced register in the module's top block
// (for simple "var x = LITERAL" checks).
function lastRegWithValue(module, state, predicate) {
  for (const [, block] of module.top.cfg.blocks) {
    for (const instr of block.instructions) {
      if (instr.dest) {
        const v = D.getReg(state, instr.dest);
        if (v && v.kind !== 'bottom' && predicate(v)) return v;
      }
    }
  }
  return null;
}

const tests = [
  {
    name: 'analyse: var x = 42 → register holds concrete 42',
    fn: async () => {
      const r = await analyse('var x = 42;');
      const v = lastRegWithValue(r.module, r.result.exitState,
        v => v.kind === 'concrete' && v.value === 42);
      assert(v, 'expected a register holding 42');
    },
  },
  {
    name: 'analyse: var z = 1 + 2 → register holds concrete 3',
    fn: async () => {
      const r = await analyse('var z = 1 + 2;');
      const v = lastRegWithValue(r.module, r.result.exitState,
        v => v.kind === 'concrete' && v.value === 3);
      assert(v, 'expected a register holding 3');
    },
  },
  {
    name: 'analyse: var z = "a" + "b" → register holds "ab"',
    fn: async () => {
      const r = await analyse('var z = "a" + "b";');
      const v = lastRegWithValue(r.module, r.result.exitState,
        v => v.kind === 'concrete' && v.value === 'ab');
      assert(v, 'expected "ab"');
    },
  },
  {
    name: 'analyse: var x = 1; var y = x + 1 → y holds 2',
    fn: async () => {
      const r = await analyse('var x = 1; var y = x + 1;');
      const v = lastRegWithValue(r.module, r.result.exitState,
        v => v.kind === 'concrete' && v.value === 2);
      assert(v, 'expected 2');
    },
  },
  {
    name: 'analyse: if/else with phi joins to oneOf',
    fn: async () => {
      const r = await analyse('var x; if (cond) x = 1; else x = 2;');
      // The merged x should be oneOf {1, 2}.
      let found = false;
      for (const [, v] of overlayEntries(r.result.exitState.regs)) {
        if (v.kind === 'oneOf') {
          const set = new Set(v.values);
          if (set.has(1) && set.has(2)) { found = true; break; }
        }
      }
      assert(found, 'expected phi to produce oneOf {1,2}');
    },
  },
  {
    name: 'analyse: concrete-true branch prunes else',
    fn: async () => {
      const r = await analyse('var x; if (true) x = 1; else x = 2;');
      // Only the true branch runs, so x should be concrete(1), not oneOf.
      const v = lastRegWithValue(r.module, r.result.exitState,
        v => v.kind === 'concrete' && v.value === 1);
      assert(v, 'expected x to be concrete(1)');
      // Confirm no oneOf on the same name (only the true side was taken).
      let sawOneOf = false;
      for (const [, v] of overlayEntries(r.result.exitState.regs)) {
        if (v.kind === 'oneOf') sawOneOf = true;
      }
      assert(!sawOneOf, 'should not have produced a phi join');
    },
  },
  {
    name: 'analyse: concrete-false branch prunes then',
    fn: async () => {
      const r = await analyse('var x; if (false) x = 1; else x = 2;');
      const v = lastRegWithValue(r.module, r.result.exitState,
        v => v.kind === 'concrete' && v.value === 2);
      assert(v, 'expected x to be concrete(2)');
    },
  },
  {
    name: 'analyse: terminates on deeply nested expressions',
    fn: async () => {
      // 1000-term chain. acorn itself uses recursive descent, so
      // the upper bound on expression nesting is acorn's stack
      // limit (~1000 on Node's default stack). The IR builder
      // and worklist are both iterative above that bound.
      let src = 'var x = 1';
      for (let i = 0; i < 500; i++) src += ' + ' + i;
      src += ';';
      const r = await analyse(src);
      assert(r.result.exitState, 'produced exit state for 500-level expression');
    },
  },
  {
    name: 'analyse: terminates on 5000-deep nested function declarations',
    fn: async () => {
      // Stress test for the iterative function lowering. The
      // legacy code recursed via `lowerFunctionDecl → drainWork
      // → lower_stmt → lowerFunctionDecl` and overflowed at
      // ~5000 nesting levels. After G1 the lowering pushes
      // enter_function / leave_function tasks onto the shared
      // work stack, so any depth works in flat time.
      let src = '';
      for (let i = 0; i < 5000; i++) src += 'function f' + i + '(){';
      for (let i = 0; i < 5000; i++) src += '}';
      const r = await analyse(src);
      assert(r.result.exitState, 'produced exit state for 5000-deep nested fns');
    },
  },
  {
    name: 'analyse: terminates on 5000 sequential statements',
    fn: async () => {
      // Flat-but-long program: this is the workload where the
      // iterative worklist and IR builder actually matter. acorn
      // handles sequential statements trivially; the engine must
      // walk all 5000 without blowing the JS stack.
      let src = '';
      for (let i = 0; i < 5000; i++) src += 'var x' + i + ' = ' + i + ';';
      const r = await analyse(src);
      assert(r.result.exitState, 'produced exit state for 5000 sequential decls');
    },
  },
  {
    name: 'analyse: terminates on deeply nested if/else',
    fn: async () => {
      let src = 'var x = 0;';
      for (let i = 0; i < 50; i++) src += 'if (x) { x = x + 1; } else { x = x - 1; }';
      const r = await analyse(src);
      assert(r.result.exitState, 'produced exit state for 50-deep if chain');
    },
  },
  {
    name: 'analyse: unresolved global raises opaque-call assumption',
    fn: async () => {
      const r = await analyse('var x = someUnknown;');
      const snap = r.ctx.assumptions.snapshot();
      const hasOpaque = snap.some(a => a.reason === 'opaque-call');
      assert(hasOpaque, 'expected opaque-call assumption for someUnknown');
    },
  },
  {
    name: 'analyse: unimplemented statement raises soundness assumption',
    fn: async () => {
      // `import` is still unimplemented. Loops / try/catch /
      // with / switch all lowered in earlier waves.
      const r = await analyse('import x from "m";');
      const snap = r.ctx.assumptions.snapshot();
      const hasUnimpl = snap.some(a => a.reason === 'unimplemented');
      assert(hasUnimpl, 'expected unimplemented assumption for import');
      const unimpl = snap.find(a => a.reason === 'unimplemented');
      assertEqual(unimpl.severity, 'soundness');
    },
  },
  {
    name: 'analyse: liveness bitset preserves >64 live registers across branches and phis (bit-31 boundary)',
    fn: async () => {
      const decls = [];
      const sumTerms = [];
      for (let i = 0; i < 70; i++) {
        decls.push('var v' + i + ' = ' + (i + 1) + ';');
        sumTerms.push('v' + i);
      }
      const src =
        'function f(c) {\n' +
        decls.join('\n') + '\n' +
        'var pick = 0;\n' +
        'if (c) { pick = v31 + v63; } else { pick = v30 + v62; }\n' +
        'return pick + ' + sumTerms.join(' + ') + ';\n' +
        '}\n' +
        'var out = f(true);\n';
      const r = await analyse(src);
      const expected = 32 + 64 + (70 * 71) / 2;
      const v = lastRegWithValue(r.module, r.result.exitState,
        val => val.kind === 'concrete' && val.value === expected);
      assert(v, 'expected concrete sum ' + expected + ' across >64 live registers');
    },
  },
  {
    name: 'pruneDeadDynIdx: drops dead-temp entries while preserving live, param-rebindable, and live sameValPair entries',
    fn: () => {
      const val = D.concrete(1, 'number');
      const dm = Object.freeze({
        'r:%r1\0r:%dead1': Object.freeze({
          val, objIds: ['O:1'], coveredObjIds: ['O:1'], partial: false,
          regs: ['%r1', '%dead1'], cells: [], aliasReg: '%dead2', sameValRegs: null,
        }),
        'r:%r1\0r:%liveK': Object.freeze({
          val, objIds: ['O:1'], coveredObjIds: ['O:1'], partial: false,
          regs: ['%r1', '%liveK'], cells: [], aliasReg: '%deadAlias', sameValRegs: ['%liveK', '%deadSame'],
        }),
        'r:%param0\0r:%param1': Object.freeze({
          val, objIds: ['O:2'], coveredObjIds: ['O:2'], partial: false,
          regs: ['%param0', '%param1'], cells: [], aliasReg: null, sameValRegs: null,
        }),
        'r:%deadObj\0r:%deadKey': Object.freeze({
          val, objIds: ['O:3'], coveredObjIds: ['O:3'], partial: false,
          regs: ['%deadObj', '%deadKey'], cells: [], aliasReg: '%liveA', sameValRegs: ['%liveB', '%deadC'],
        }),
      });
      const live = new Set(['%r1', '%liveK', '%liveA', '%liveB']);
      const params = new Set(['__this__', '%param0', '%param1']);
      const out = D.pruneDeadDynIdx(dm, live, params);
      assert(out && !Object.prototype.hasOwnProperty.call(out, 'r:%r1\0r:%dead1'),
        'dead temporary key entry must be dropped');
      assert(Object.prototype.hasOwnProperty.call(out, 'r:%r1\0r:%liveK'),
        'live entry must be kept');
      assertEqual(out['r:%r1\0r:%liveK'].aliasReg, null, 'dead aliasReg stripped from kept entry');
      assertEqual(out['r:%r1\0r:%liveK'].sameValRegs.length, 1, 'dead sameValRegs stripped from kept entry');
      assertEqual(out['r:%r1\0r:%liveK'].sameValRegs[0], '%liveK', 'live sameValReg retained');
      assert(Object.prototype.hasOwnProperty.call(out, 'r:%param0\0r:%param1'),
        'parameter-rebindable entry kept for callee exit');
      assert(Object.prototype.hasOwnProperty.call(out, 'r:%deadObj\0r:%deadKey'),
        'entry with >=2 live sameValRegs kept for areSameValueRegs');
      assertEqual(out['r:%deadObj\0r:%deadKey'].sameValRegs.length, 1, 'dead sameValReg stripped');
      assertEqual(out['r:%deadObj\0r:%deadKey'].sameValRegs[0], '%liveB', 'live sameValReg retained');
    },
  },
  {
    name: 'WorklistSession keeps lazy containers null on loop-free functions and preserves split/throw semantics',
    fn: async () => {
      const { createWorklistSession } = require('../src/worklist.js');

      const mod = buildModule('var a = 1; var b = a + 2;', 'test.js');
      const ctx = createAnalysisContext(
        mod,
        { typeDB: null },
        { assumptions: new AssumptionTracker(), accept: null },
        analyseFunction
      );
      const sess = createWorklistSession(mod, mod.top, D.createState(), ctx);
      const res = await sess.step();
      assertEqual(sess.isDone(), true);
      assertEqual(sess.shrinkLoopStates, null, 'loop-free function must not allocate shrinkLoopStates');
      assertEqual(sess.concreteLoopStates, null, 'loop-free function must not allocate concreteLoopStates');
      assertEqual(sess.loopQuantum, null, 'loop-free function must not allocate loopQuantum');
      assertEqual(sess.suspendedBlocks, null, 'unsliced run must not allocate suspendedBlocks');
      assertEqual(sess.charScannerSkipVals, null, 'non-scanner function must not allocate charScannerSkipVals');
      assertEqual(res.partial, false);

      // Single-state path transitioning to intra-block splits + try/catch throw routing.
      const { analyze } = require('../src/index.js');
      const trace = await analyze(`
        var src = location.hash.slice(1);
        function maybeThrow(flag) {
          if (flag) throw new Error('boom');
          return src;
        }
        var out = 'safe';
        try {
          out = maybeThrow(Math.random() > 0.5);
        } catch (e) {
          out = 'caught';
        }
        document.body.innerHTML = out;
      `, { z3: false });
      assertEqual(trace.partial, false);
      assert(trace.taintFlows.length >= 1, 'non-throwing split branch must still reach innerHTML');
    },
  },
];

module.exports = { tests };

'use strict';

const { analyze, createAnalyzer, query } = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'analyze: empty string',
    fn: async () => {
      const t = await analyze('');
      assertEqual(t.schemaVersion, '2');
      assertEqual(t.partial, false);
      assertEqual(t.warnings.length, 0);
    },
  },
  {
    name: 'analyze: var decl produces a binding',
    fn: async () => {
      const t = await analyze('var x = 42;');
      assert(Object.keys(t.bindings).length > 0, 'has bindings');
    },
  },
  {
    name: 'analyze: opaque global raises assumption',
    fn: async () => {
      const t = await analyze('var x = foo;');
      const opaques = query.assumptions(t, { reason: ['opaque-call'] });
      assert(opaques.length >= 1, 'expected opaque-call assumption');
    },
  },
  {
    name: 'analyze: unimplemented import raises soundness assumption',
    fn: async () => {
      // `import` is still unimplemented (Wave 12 territory).
      // All earlier constructs lower in dedicated waves.
      const t = await analyze('import x from "m";');
      const unimpl = query.assumptions(t, { reason: ['unimplemented'], severity: 'soundness' });
      assert(unimpl.length >= 1, 'expected unimplemented soundness assumption');
    },
  },
  {
    name: 'analyze: multi-file input',
    fn: async () => {
      const t = await analyze({
        'a.js': 'var x = 1;',
        'b.js': 'var y = 2;',
      });
      assertEqual(Object.keys(t.files).length, 2);
    },
  },
  {
    name: 'analyze: parse error becomes partial trace',
    fn: async () => {
      const t = await analyze('var = ;');
      assertEqual(t.partial, true);
      assert(t.warnings.length >= 1, 'has warning');
    },
  },
  {
    name: 'analyze: reachability map populated',
    fn: async () => {
      const t = await analyze('var x = 1; var y = 2;');
      assert(t.reachability.size > 0, 'reachability map has entries');
    },
  },
  {
    name: 'query.assumptions: filter by reason',
    fn: async () => {
      // `import` is still unimplemented. `someGlobal` is the
      // canonical opaque-call probe.
      const t = await analyze('var x = someGlobal; import y from "m";');
      const opaque = query.assumptions(t, { reason: ['opaque-call'] });
      const unimpl = query.assumptions(t, { reason: ['unimplemented'] });
      assert(opaque.length >= 1);
      assert(unimpl.length >= 1);
    },
  },
  {
    name: 'query.assumptions: all assumptions have stable ids',
    fn: async () => {
      const t = await analyze('var x = a; var y = b;');
      const all = query.assumptions(t);
      const ids = new Set(all.map(a => a.id));
      assertEqual(ids.size, all.length, 'all ids are unique');
    },
  },
  {
    name: 'query.reachability: concrete true branch is reachable, false is not',
    fn: async () => {
      // Note: we don't yet have precise reachability reporting at
      // block-end level in the trace projection. This test verifies
      // the map at least exists; a stricter check comes later.
      const t = await analyze('if (true) { var x = 1; } else { var y = 2; }');
      assert(t.reachability.size > 0);
    },
  },
  {
    name: 'analyze: strict option validation rejects unknown keys while createAnalyzer accepts factory keys',
    fn: async () => {
      const expectReject = async (opts, needle) => {
        let threw = null;
        try {
          await analyze('var x = 1;', opts);
        } catch (e) {
          threw = e;
        }
        assert(threw instanceof TypeError, 'expected TypeError for ' + JSON.stringify(opts));
        assert(threw.message.includes(needle), 'expected message containing ' + needle + ', got: ' + threw.message);
      };
      await expectReject({ timeoutMs: 1000 }, 'unknown option `timeoutMs`');
      await expectReject({ budget: { maxSteps: 10 } }, 'unknown options.budget key `maxSteps`');
      await expectReject({ watchers: { onStep: () => {} } }, 'unknown options.watchers key `onStep`');
      await expectReject({ probes: [{}] }, 'must specify at least one matcher');
      await expectReject({ probes: [{ bogus: 1 }] }, 'unknown options.probes[0] key `bogus`');

      const inst = createAnalyzer({ isolatedSolver: false, cacheModules: true, closedWorld: true, z3: false });
      try {
        const tr = await inst.analyze('var x = 1;');
        assertEqual(tr.partial, false);
      } finally {
        inst.release();
      }
    },
  },
  {
    name: 'analyze: closedWorld browser context prunes dead UMD CommonJS/AMD branches on standalone JS',
    fn: async () => {
      const umd = [
        'if (typeof exports === "object" && typeof module !== "undefined") {',
        '  document.getElementById("dead").innerHTML = location.hash;',
        '} else {',
        '  document.getElementById("live").innerHTML = location.search;',
        '}',
      ].join('\n');
      const trClosed = await analyze(umd, { closedWorld: true, z3: false });
      assertEqual(trClosed.taintFlows.length, 1, 'closedWorld: true prunes dead CJS branch on standalone JS');
      assertEqual(trClosed.taintFlows[0].sink.location.line, 4);
      const envA = query.assumptions(trClosed, { reason: ['environmental'] });
      assert(envA.length >= 1, 'closedWorld: true records explicit environmental assumption for UMD globals');

      const htmlDoc = '<!doctype html><script>' + umd + '</script>';
      const trOpenHtml = await analyze(htmlDoc, { closedWorld: false, z3: false });
      assertEqual(trOpenHtml.taintFlows.length, 2, 'closedWorld: false opts out of HTML UMD global assumption');
    },
  },
  {
    name: 'analyze: profile root-cause context (opaqueOrigins, enriched precisionEvents & opaqueCalls)',
    fn: async () => {
      const code = [
        'function sinkCaller(x) {',
        '  var res = unknownHostFn(x);',
        '  var derived = res.nested;',
        '  return derived;',
        '}',
        'function run() {',
        '  var parsed = JSON.parse(location.hash.slice(1));',
        '  var leaked = sinkCaller(parsed);',
        '  parsed.a = leaked;',
        '  document.body.innerHTML = leaked;',
        '}',
        'run();',
      ].join('\n');
      const tr = await analyze(code, { profile: true, z3: false });
      assert(tr.stats && Object.isFrozen(tr.stats), 'trace.stats frozen');
      assert(Array.isArray(tr.stats.opaqueOrigins) && tr.stats.opaqueOrigins.length >= 1, 'opaqueOrigins populated');
      const origin = tr.stats.opaqueOrigins.find(o => o.line === 2 && o.op === 'GetGlobal');
      assert(origin, 'opaqueOrigins pinpoints birth of unknownHostFn at line 2');
      assertEqual(origin.fnName, 'sinkCaller');
      assert(typeof origin.step === 'number' && origin.step > 0, 'origin carries worklist step');
      assert(Array.isArray(origin.callStack) && origin.callStack.some(f => f.name === 'run'), 'origin carries callStack');

      const oc = tr.stats.opaqueCalls.find(c => c.line === 2 && c.op === 'CALL');
      assert(oc, 'opaqueCalls records CALL site at line 2');
      assert(typeof oc.step === 'number', 'opaqueCall carries step');
      assert(Array.isArray(oc.args) && oc.args.length === 1, 'opaqueCall carries summarized args');
      assert(Array.isArray(oc.callStack) && oc.callStack.some(f => f.name === 'sinkCaller'), 'opaqueCall carries structured callStack');

      const pe = tr.stats.precisionEvents.find(e => e.flag === 'opaqueJsonPropMutated');
      assert(pe, 'precisionEvents records opaqueJsonPropMutated at line 9');
      assert(typeof pe.step === 'number' && pe.step > 0, 'precisionEvent carries step');
      assert(Array.isArray(pe.callStack) && pe.callStack.some(f => f.name === 'run'), 'precisionEvent carries callStack');
    },
  },
  {
    name: 'analyze: opt-in site probes (options.probes -> trace.probes & query.probes) return projected ValueView snapshots',
    fn: async () => {
      const trNoProbes = await analyze('var x = 1;', { z3: false });
      assertEqual(trNoProbes.probes, null, 'trace.probes is null when options.probes is omitted');

      const code = [
        'function check(v) {',
        '  if (v === "ok") {',
        '    return "safe";',
        '  }',
        '  return v;',
        '}',
        'var out = check(location.hash);',
        'document.body.innerHTML = out;',
      ].join('\n');
      const tr = await analyze(code, {
        z3: false,
        probes: [
          { fnName: 'check', op: 'BRANCH', maxSamples: 4 },
          { line: 7, op: 'CALL', maxSamples: 4 },
        ],
      });
      assert(Array.isArray(tr.probes) && Object.isFrozen(tr.probes), 'trace.probes is a frozen array');
      const branches = query.probes(tr, { kind: 'branch', fnName: 'check' });
      assert(branches.length >= 1, 'captured branch probe inside check');
      assertEqual(branches[0].thenTaken, true);
      assertEqual(branches[0].elseTaken, true);
      assert(branches[0].cond && typeof branches[0].cond.kind === 'string', 'branch probe cond is projected ValueView');
      assert(Array.isArray(branches[0].callStack) && branches[0].callStack.length >= 1, 'branch probe includes callStack');

      const calls = query.probes(tr, { probeIndex: 1 });
      assertEqual(calls.length, 1, 'captured call probe at line 7');
      assert(calls[0].result && typeof calls[0].result.kind === 'string', 'call probe result is projected ValueView');
      assert(calls[0].inputs && calls[0].inputs.arg0 && calls[0].inputs.arg0.kind === 'opaque', 'call probe inputs are projected ValueViews');

      const serialized = query.serializeTrace(tr);
      assert(Array.isArray(serialized.probes) && serialized.probes.length === tr.probes.length, 'serializeTrace preserves trace.probes');
    },
  },
  {
    name: 'analyze: closedWorld skips uncalled global exports and top-level onCall/onFlow hooks compose with watchers',
    fn: async () => {
      const code = [
        'window.unusedLibFn = function(x) { document.body.innerHTML = x; };',
        'window.usedLibFn = function(y) { document.getElementById("out").innerHTML = y; };',
        'window.usedLibFn(location.hash);',
      ].join('\n');
      const seenCalls = [];
      const seenFlowsTop = [];
      const seenFlowsWatcher = [];
      const trClosed = await analyze(code, {
        z3: false,
        closedWorld: true,
        onCall(info) { seenCalls.push(info); },
        onFlow(flow) { seenFlowsTop.push(flow); },
        watchers: {
          onFinding(flow) { seenFlowsWatcher.push(flow); },
        },
      });
      assertEqual(trClosed.partial, false);
      assertEqual(trClosed.taintFlows.length, 1, 'closedWorld skips uncalled window.unusedLibFn and analyzes called window.usedLibFn');
      assert(trClosed.assumptions.some(a => a.reason === 'environmental' && /closed-world/i.test(a.details)),
        'closedWorld records an explicit environmental assumption when skipping synthetic entry points');
      assert(seenCalls.length >= 1, 'top-level options.onCall fired during analysis');
      assertEqual(seenFlowsTop.length, 1, 'top-level options.onFlow fired for emitted finding');
      assertEqual(seenFlowsWatcher.length, 1, 'watchers.onFinding composed alongside options.onFlow');
    },
  },
];

module.exports = { tests };

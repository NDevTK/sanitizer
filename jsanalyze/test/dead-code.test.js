// dead-code.test.js — behavioral tests for core `api.query.deadCode(trace, options?)`,
// `trace.units`, `api.security.taintReport.analyze().deadCode`, and `api.security.audit()`.

'use strict';

const { assert, assertEqual } = require('./run.js');
const api = require('../src/index.js');
const rootApi = require('../index.js');

async function analyzeDeadCode(input, opts) {
  const trace = await api.analyze(input, opts);
  return Object.assign({ trace }, api.query.deadCode(trace, opts));
}

const tests = [
  {
    name: 'dead-code: constant false branch is provably-dead without double-reporting inner statements',
    fn: async () => {
      const code = [
        'let x = 0;',
        'if (false) {',
        '  const deadA = 1;',
        '  x = deadA + 2;',
        '} else {',
        '  x = 42;',
        '}',
        'console.log(x);',
      ].join('\n');
      const rep = await analyzeDeadCode(code);
      assertEqual(rep.soundness.provablyComplete, true, 'no soundness-blocking assumptions expected');
      assertEqual(rep.unreachableStatements.length, 1, 'should report exactly 1 maximal dead branch');
      assertEqual(rep.unreachableStatements[0].kind, 'unreachable-branch');
      assertEqual(rep.unreachableStatements[0].confidence, 'provably-dead');
      assertEqual(rep.unreachableStatements[0].location.line, 2);
      assertEqual(rep.unusedBindings.length, 0, 'locals inside dead branch must not double-report as unused-binding');
    },
  },
  {
    name: 'dead-code: type-narrowing contradiction on tainted input stays provably-dead despite attacker-input assumption',
    fn: async () => {
      const code = [
        'const s = String(location.hash);',
        'if (typeof s === "number") {',
        '  console.log("never");',
        '}',
      ].join('\n');
      const rep = await analyzeDeadCode(code);
      assertEqual(rep.soundness.provablyComplete, true, 'attacker-input alone does not block dead-code proof');
      assertEqual(rep.unreachableStatements.length, 1);
      assertEqual(rep.unreachableStatements[0].kind, 'unreachable-branch');
      assertEqual(rep.unreachableStatements[0].confidence, 'provably-dead');
      assertEqual(rep.unreachableStatements[0].blockingAssumptionIds.length, 0);
    },
  },
  {
    name: 'dead-code: uncalled function is flagged once while called functions and registered DOM callbacks are live',
    fn: async () => {
      const code = [
        'function unusedHelper(a) {',
        '  const deadInner = a + 1;',
        '  return deadInner * 2;',
        '}',
        'function usedHelper(b) {',
        '  return b + 1;',
        '}',
        'document.addEventListener("click", function onClick() {',
        '  console.log(usedHelper(1));',
        '});',
      ].join('\n');
      const rep = await analyzeDeadCode(code);
      assertEqual(rep.unreachableFunctions.length, 1, 'only unusedHelper should be reported');
      assertEqual(rep.unreachableFunctions[0].name, 'unusedHelper');
      assertEqual(rep.unreachableFunctions[0].confidence, 'provably-dead');
      assertEqual(rep.unreachableStatements.length, 0, 'body of dead function must not double-report');
      assertEqual(rep.unusedBindings.length, 0, 'unusedHelper and its inner locals must not double-report');
    },
  },
  {
    name: 'dead-code: statements after return are flagged as unreachable-statement while the return itself is reachable',
    fn: async () => {
      const code = [
        'function run(n) {',
        '  if (n > 0) {',
        '    return n;',
        '    const afterRet = 99;',
        '    console.log(afterRet);',
        '  }',
        '  return 0;',
        '}',
        'console.log(run(location.hash.length));',
      ].join('\n');
      const rep = await analyzeDeadCode(code);
      assert(rep.unreachableStatements.length >= 1, 'must flag statements after return');
      assertEqual(rep.unreachableStatements[0].kind, 'unreachable-statement',
        'consequent block has reachable return so only statements after return are dead');
      assertEqual(rep.unreachableStatements[0].location.line, 4);
      assertEqual(rep.unreachableStatements[0].confidence, 'provably-dead');
    },
  },
  {
    name: 'dead-code: detects unused local bindings and dead destructured params while ignoring positional params and underscore names',
    fn: async () => {
      const code = [
        'function format(unusedPos, { usedOpt, deadOpt }) {',
        '  const _ignored = 1;',
        '  const deadLocal = 2;',
        '  return usedOpt + 1;',
        '}',
        'console.log(format(0, { usedOpt: 3, deadOpt: 4 }));',
      ].join('\n');
      const rep = await analyzeDeadCode(code);
      const names = rep.unusedBindings.map(b => b.name).sort();
      assertEqual(names.join(','), 'deadLocal,deadOpt', 'must catch deadLocal and deadOpt only');
      assertEqual(rep.unusedBindings.every(b => b.confidence === 'provably-dead'), true);
    },
  },
  {
    name: 'dead-code: opaque calls walk passed callbacks and downgrade other uncalled functions to assumed-dead while local unused bindings stay provably-dead',
    fn: async () => {
      const code = [
        'function passedCallback() {',
        '  return 1;',
        '}',
        'function maybeCalledByHost() {',
        '  return 123;',
        '}',
        'function run() {',
        '  const trulyUnused = 42;',
        '  unknownExternalHost(passedCallback);',
        '  return 1;',
        '}',
        'run();',
      ].join('\n');
      const rep = await analyzeDeadCode(code);
      assertEqual(rep.soundness.provablyComplete, false, 'opaque-call must mark reachability non-complete');
      assert(rep.soundness.blockingAssumptions.length >= 1, 'must list blocking opaque-call assumption');
      assertEqual(rep.unreachableFunctions.length, 1, 'passedCallback is walked by opaque call; only maybeCalledByHost is unreached');
      assertEqual(rep.unreachableFunctions[0].name, 'maybeCalledByHost');
      assertEqual(rep.unreachableFunctions[0].confidence, 'assumed-dead');
      assert(rep.unreachableFunctions[0].blockingAssumptionIds.length >= 1,
        'assumed-dead finding must cite blocking assumption ids');
      // Local lexical unused binding in a non-eval/non-with scope stays provably-dead!
      assertEqual(rep.unusedBindings.length, 1);
      assertEqual(rep.unusedBindings[0].name, 'trulyUnused');
      assertEqual(rep.unusedBindings[0].confidence, 'provably-dead');
    },
  },
  {
    name: 'dead-code: direct eval downgrades local unused-binding confidence to assumed-dead',
    fn: async () => {
      const code = [
        'function f(s) {',
        '  const maybeEvaled = 1;',
        '  return eval(s);',
        '}',
        'f(location.hash);',
      ].join('\n');
      const rep = await analyzeDeadCode(code);
      const ub = rep.unusedBindings.find(b => b.name === 'maybeEvaled');
      assert(ub, 'must still report maybeEvaled');
      assertEqual(ub.confidence, 'assumed-dead', 'direct eval in enclosing script must downgrade confidence');
    },
  },
  {
    name: 'dead-code: trace.units exposes pre-normalized HTML inline <script> units so query.deadCode(trace) needs no raw input',
    fn: async () => {
      const html = [
        '<!doctype html>',
        '<html>',
        '<body>',
        '<script>',
        'function deadHtmlFn() {',
        '  return 1;',
        '}',
        'if (false) {',
        '  console.log("dead");',
        '}',
        'console.log("live");',
        '</script>',
        '</body>',
        '</html>',
      ].join('\n');
      const trace = await api.analyze(html, { typeDB: api.defaultTypeDB });
      assert(Array.isArray(trace.units) && trace.units.length === 1, 'trace.units must contain 1 extracted inline unit');
      assertEqual(trace.units[0].file, '<input>.html');
      assertEqual(trace.units[0].isInline, true);
      assertEqual(trace.units[0].isExternal, false);
      const rep = api.query.deadCode(trace);
      assertEqual(rep.unreachableFunctions.length, 1);
      assertEqual(rep.unreachableFunctions[0].name, 'deadHtmlFn');
      assertEqual(rep.unreachableFunctions[0].location.file, '<input>.html');
      assertEqual(rep.unreachableFunctions[0].location.line, 5);
      assertEqual(rep.unreachableStatements.length, 1);
      assertEqual(rep.unreachableStatements[0].location.line, 8);
    },
  },
  {
    name: 'dead-code: ES module exports are not misreported as unused bindings',
    fn: async () => {
      const mod = [
        'export const PUBLIC_API = 1;',
        'const privateUnused = 2;',
        'export function exportedFn() { return PUBLIC_API; }',
      ].join('\n');
      const rep = await analyzeDeadCode(mod, { sourceType: 'module' });
      const names = rep.unusedBindings.map(b => b.name);
      assertEqual(names.join(','), 'privateUnused', 'exported bindings must not be flagged as unused');
    },
  },
  {
    name: 'dead-code: multi-file project and fetched external scripts (loadExternal) track cross-file reachability via trace.units and support includeExternal filtering',
    fn: async () => {
      const files = {
        'index.html': '<!doctype html><script src="https://cdn.test/lib.js"></script><script src="app.js"></script>',
        'app.js': [
          'function calledByExternal() { return 7; }',
          'function deadLocalFn() { return 9; }',
          'usedFromLib();',
        ].join('\n'),
      };
      const loadExternal = async (url) => ({
        status: 'fetched',
        resolvedUrl: url,
        source: [
          'function usedFromLib() { return calledByExternal(); }',
          'function unusedFromLib() { return 99; }',
        ].join('\n'),
      });

      const trace = await api.analyze(files, { loadExternal });
      assert(trace.units.some(u => u.file === 'https://cdn.test/lib.js' && u.isExternal),
        'trace.units must include fetched external script with isExternal: true');
      assert(trace.units.some(u => u.file === 'app.js' && !u.isExternal),
        'trace.units must include local app.js with isExternal: false');

      // Default (includeExternal: true): reports both local deadLocalFn and external unusedFromLib,
      // while keeping calledByExternal and usedFromLib live across file boundaries.
      const fullRep = api.query.deadCode(trace);
      const fnNames = fullRep.unreachableFunctions.map(f => f.name).sort();
      assertEqual(fnNames.join(','), 'deadLocalFn,unusedFromLib',
        'must detect dead functions in both local and fetched external files without false-flagging cross-file live functions');
      const extFinding = fullRep.unreachableFunctions.find(f => f.name === 'unusedFromLib');
      const localFinding = fullRep.unreachableFunctions.find(f => f.name === 'deadLocalFn');
      assertEqual(extFinding.isExternal, true, 'external script finding must have isExternal: true');
      assertEqual(extFinding.location.file, 'https://cdn.test/lib.js');
      assertEqual(localFinding.isExternal, false, 'local file finding must have isExternal: false');
      assertEqual(fullRep.soundness.provablyComplete, true, 'fetched external script with no opaque calls is complete');

      // includeExternal: false: skips third-party dead code while preserving cross-file reachability.
      const firstPartyOnly = api.query.deadCode(trace, { includeExternal: false });
      assertEqual(firstPartyOnly.unreachableFunctions.map(f => f.name).join(','), 'deadLocalFn',
        'includeExternal: false must omit external findings while keeping calledByExternal live');
    },
  },
  {
    name: 'dead-code & security.audit: single-pass orchestration shares one Trace across taint, deadCode, csp, fetches, and domConvert',
    fn: async () => {
      const tr = rootApi.security.taintReport;
      const code = [
        'function unusedHelper() { return 1; }',
        'if (false) { console.log("dead"); }',
        'fetch("https://api.example.com/v1", { method: "POST" });',
        'document.body.innerHTML = location.hash.slice(1);',
      ].join('\n');

      // 1. taintReport.analyze() accepts raw code or Trace and populates deadCode by default.
      const report = await tr.analyze(code, { z3: false });
      assertEqual(report.flows.length, 1, 'taint flow still detected');
      assert(report.deadCode && report.deadCode.summary.total === 2,
        'taintReport.analyze() must populate report.deadCode by default');
      assertEqual(report.counts.deadCode, 2, 'report.counts.deadCode must match deadCode.summary.total');
      assert(tr.render(report).includes('2 dead-code finding(s)'), 'render() must include dead-code summary');

      const noDc = await tr.analyze(code, { z3: false, deadCode: false });
      assertEqual(noDc.deadCode, null);
      assertEqual(noDc.counts.deadCode, 0);

      // 2. security.audit() runs analyze() ONCE and returns all projections cleanly.
      const audited = await rootApi.security.audit({ 'app.js': code }, { z3: false, convert: true });
      assertEqual(audited.partial, false, 'audit should complete cleanly');
      assertEqual(audited.taint.flows.length, 1, 'audit.taint finds innerHTML flow');
      assertEqual(audited.deadCode.summary.total, 2, 'audit.deadCode finds 2 dead-code items');
      assertEqual(audited.taint.deadCode, audited.deadCode, 'audit shares exact deadCode report with taint');
      assert(audited.csp['connect-src'].includes('https://api.example.com'), 'audit.csp derives connect-src');
      assertEqual(audited.fetches.length, 1, 'audit.fetches discovers POST fetch');
      assert(audited.converted && audited.converted.files['app.js'].includes('createDocumentFragment'),
        'audit.converted rewrites innerHTML when convert: true');

      // 3. Direct Trace-passing works on every consumer (sync fromTrace for csp/fetch, Trace input for taint/domConvert).
      const syncCsp = rootApi.security.cspDerive.fromTrace(audited.trace);
      assert(syncCsp['connect-src'].includes('https://api.example.com'), 'cspDerive.fromTrace works synchronously');
      const syncFetches = rootApi.security.fetchTrace.fromTrace(audited.trace);
      assertEqual(syncFetches.length, 1, 'fetchTrace.fromTrace works synchronously');
      const fromTraceReport = await tr.analyze(audited.trace, { z3: false });
      assertEqual(fromTraceReport.flows.length, 1, 'taintReport.analyze(trace) reuses Trace directly');
      const fromTraceConv = await rootApi.security.domConvert.convertProjectDetailed(audited.trace);
      assert(fromTraceConv.files['app.js'].includes('createDocumentFragment'),
        'domConvert.convertProjectDetailed(trace) converts directly from Trace');
    },
  },
  {
    name: 'deadCode: Trace AST reuse isolates mutated global-alias/eval ASTs and caches reachability cleanly',
    async fn() {
      // 1. Classic script mutated by aliasGlobalObjectVars (`window.g`) and
      //    inlineLiteralCode (`eval("...")`) must NOT leak rewritten AST nodes
      //    into `ast.parseAndAnalyze(..., { trace })`.
      const mutatedSrc = [
        'var g = 1;',
        'var a = window.g;',
        'eval("var _inlined = 2;");',
        'function live() { const unusedLocal = a; return 1; }',
        'function neverCalled() { return 2; }',
        'live();',
      ].join('\n');
      const cleanSrc = [
        'export function liveMod() { const deadVar = 42; return 1; }',
        'function deadMod() { return 2; }',
        'liveMod();',
      ].join('\n');

      const tMut = await api.analyze(mutatedSrc, { z3: false });
      const pMut = api.ast.parseAndAnalyze(mutatedSrc, '<input>.js', { trace: tMut, sourceType: 'script' });
      assert(pMut && pMut.ast, 'parseAndAnalyze succeeds on mutated script');
      let sawWindowMember = false;
      let sawGlobalAliasFlag = false;
      let sawEvalInlinedFlag = false;
      api.ast.traverse(pMut.ast, (node) => {
        if (node.type === 'MemberExpression' && node.object && node.object.name === 'window' &&
            node.property && node.property.name === 'g') {
          sawWindowMember = true;
        }
        if (node.globalObjectAlias) sawGlobalAliasFlag = true;
        if (node.codeInlined) sawEvalInlinedFlag = true;
      });
      assert(sawWindowMember, 'unmutated window.g MemberExpression preserved');
      assert(!sawGlobalAliasFlag, 'globalObjectAlias mutation must not leak to parseAndAnalyze');
      assert(!sawEvalInlinedFlag, 'codeInlined mutation must not leak to parseAndAnalyze');

      // 2. Clean ES module reuses unmodified AST and caches deadCode reachability cleanly.
      const tMod = await api.analyze({ 'app.mjs': cleanSrc }, { z3: false });
      const dc1 = api.query.deadCode(tMod);
      const dc2 = api.query.deadCode(tMod);
      assertEqual(dc1.summary.total, dc2.summary.total, 'repeated deadCode call matches cached total');
      assertEqual(dc1.unreachableFunctions.length, 1, 'finds 1 unreachable function');
      assertEqual(dc1.unusedBindings.length, 1, 'finds 1 unused binding');
      assertEqual(dc1.unusedBindings[0].name, 'deadVar', 'finds unused local binding');

      // 3. Unused-only mode skips reachability while reporting both unused local and unexported fn bindings.
      const dcUnused = api.query.deadCode(tMod, {
        includeUnreachableFunctions: false,
        includeUnreachableBranches: false,
      });
      assertEqual(dcUnused.unreachableFunctions.length, 0, 'skips unreachable functions');
      assertEqual(dcUnused.unreachableStatements.length, 0, 'skips unreachable branches');
      assertEqual(dcUnused.unusedBindings.length, 2, 'reports deadVar and unexported deadMod as unused bindings');
      const unusedNames = dcUnused.unusedBindings.map(f => f.name).sort();
      assertEqual(unusedNames.join(','), 'deadMod,deadVar', 'exact unused binding names');
    },
  },
];

module.exports = { tests };

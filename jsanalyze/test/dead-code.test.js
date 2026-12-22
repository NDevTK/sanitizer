// dead-code.test.js — behavioral tests for the assumption-aware dead-code consumer

'use strict';

const { assert, assertEqual } = require('./run.js');
const api = require('../src/index.js');
const deadCode = require('../consumers/dead-code.js');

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
      const rep = await deadCode.analyze(code);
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
      const rep = await deadCode.analyze(code);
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
      const rep = await deadCode.analyze(code);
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
      const rep = await deadCode.analyze(code);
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
      const rep = await deadCode.analyze(code);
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
      const rep = await deadCode.analyze(code);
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
      const rep = await deadCode.analyze(code);
      const ub = rep.unusedBindings.find(b => b.name === 'maybeEvaled');
      assert(ub, 'must still report maybeEvaled');
      assertEqual(ub.confidence, 'assumed-dead', 'direct eval in enclosing script must downgrade confidence');
    },
  },
  {
    name: 'dead-code: inline <script> inside HTML maps exact HTML line numbers and analyzeTrace reuses an existing trace',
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
      const rep = deadCode.analyzeTrace(trace, html);
      assertEqual(rep.trace, trace);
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
      const rep = await deadCode.analyze(mod, { sourceType: 'module' });
      const names = rep.unusedBindings.map(b => b.name);
      assertEqual(names.join(','), 'privateUnused', 'exported bindings must not be flagged as unused');
    },
  },
];

module.exports = { tests };

// perf-closurecell-and-summary-aux.test.js — Behavioral tests for Wave 8R:
//   * ClosureCell + Array.prototype.pop + finite DISJUNCT chains in
//     straightLineLatchTails (plus prototype-tamper negative check)
//   * Non-correlating pure-data Opaque register exclusion in state-merge
//   * ClosureCell in isPlainDataObj (preserving ctrlProps correlation)
//   * Clean reset RegExp merging vs stateful lastIndex separation
//   * AUX_META_IS_SUMMARY mask relaxation on full-written summary cells
//     (and exact preservation when strong-update guards depend on !isSummary)

'use strict';

const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'straightLineLatchTails handles ClosureCell-boxed DISJUNCT tokens and Array.prototype.pop safely',
    fn: async () => {
      const code = [
        'function lex(src) {',
        '  const out = [];',
        '  let cur = src;',
        '  let tok = null;',
        '  const peek = () => tok;',
        '  void peek;',
        '  while (cur) {',
        '    if (cur.indexOf("a") === 0) {',
        '      tok = { type: "a", raw: cur };',
        '    } else {',
        '      tok = { type: "b", raw: cur };',
        '    }',
        '    if (out.length > 0 && cur.indexOf("merge") === 0) {',
        '      out.pop();',
        '      out.push(tok);',
        '      cur = cur.substring(tok.raw.length);',
        '      continue;',
        '    }',
        '    out.push(tok);',
        '    cur = cur.substring(tok.raw.length);',
        '  }',
        '  return out;',
        '}',
        'const toks = lex(location.hash);',
        'document.body.innerHTML = toks[0].raw;',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js' });
      assertEqual(trace.taintFlows.length, 1);

      const cleanTrace = await api.analyze(code.replace('location.hash', '"hello"'), { inputType: 'js' });
      assertEqual(cleanTrace.taintFlows.length, 0);

      // Tampered Array.prototype.pop executing a sink must still be detected.
      const tamperCode = [
        'Array.prototype.pop = function() {',
        '  document.body.innerHTML = this[0].raw;',
        '};',
        code.replace('document.body.innerHTML = toks[0].raw;', 'void toks;'),
      ].join('\n');
      const tamperTrace = await api.analyze(tamperCode, { inputType: 'js' });
      assert(tamperTrace.taintFlows.length >= 1,
        'tampered Array.prototype.pop sink must still be reported');
    },
  },
  {
    name: 'ClosureCell in isPlainDataObj preserves branch correlation on control closure variables',
    fn: async () => {
      // `isSafe` is captured by a closure -> ClosureCell, and controls whether
      // `payload` is clean or tainted. Must preserve correlation (0 FPs!).
      const safeCorrelated = [
        'function run(raw) {',
        '  let isSafe = false;',
        '  let payload = raw;',
        '  const read = () => [isSafe, payload];',
        '  if (location.search.length > 5) {',
        '    isSafe = true;',
        '    payload = "constant";',
        '  }',
        '  if (isSafe) {',
        '    document.body.innerHTML = payload;',
        '  }',
        '  return read;',
        '}',
        'run(location.hash);',
      ].join('\n');
      const rSafe = await api.analyze(safeCorrelated, { inputType: 'js' });
      assertEqual(rSafe.taintFlows.length, 0);

      // Flipping the guard to `!isSafe` must report the exact flow.
      const vulnCorrelated = safeCorrelated.replace('if (isSafe)', 'if (!isSafe)');
      const rVuln = await api.analyze(vulnCorrelated, { inputType: 'js' });
      assertEqual(rVuln.taintFlows.length, 1);
    },
  },
  {
    name: 'homogeneous reset RegExp merge preserves exec/test semantics and isolates stateful lastIndex',
    fn: async () => {
      const resetCode = [
        'function pick(s, useFirst) {',
        '  const re1 = /foo(.+)/g;',
        '  const re2 = /bar(.+)/g;',
        '  const re = useFirst ? re1 : re2;',
        '  const m = re.exec(s);',
        '  return m ? m[1] : "";',
        '}',
        'document.body.innerHTML = pick(location.hash, location.search.length > 0);',
      ].join('\n');
      const r1 = await api.analyze(resetCode, { inputType: 'js' });
      assertEqual(r1.taintFlows.length, 1);

      // Stateful RegExp with concrete non-zero lastIndex must not be conflated
      // with a zero-lastIndex RegExp (refutes impossible branch cleanly).
      const statefulCode = [
        'const reA = /x/g;',
        'reA.lastIndex = 5;',
        'const reB = /y/g;',
        'reB.lastIndex = 0;',
        'const useA = true;',
        'const re = useA ? reA : reB;',
        'if (re.lastIndex === 0) {',
        '  document.body.innerHTML = location.hash;',
        '}',
      ].join('\n');
      const r2 = await api.analyze(statefulCode, { inputType: 'js' });
      assertEqual(r2.taintFlows.length, 0);
    },
  },
  {
    name: 'summary cache reuses entries across O:args isSummary false->true transitions without losing strong-update guards',
    fn: async () => {
      // Repeated invocations of a callback-queue dispatcher whose callback
      // reads `arguments` (allocating O:args:...) should reuse cached summaries
      // after the cell transitions from isSummary=false to isSummary=true.
      const code = [
        'function invokeAll(list, arg) {',
        '  let res = "";',
        '  for (let i = 0; i < list.length; i++) {',
        '    res = list[i].apply(null, [arg]);',
        '  }',
        '  return res;',
        '}',
        'function cb() { return arguments[0]; }',
        'const q = [cb];',
        'const a = invokeAll(q, "ok");',
        'const b = invokeAll(q, "ok");',
        'const c = invokeAll(q, "ok");',
        'const d = invokeAll(q, location.hash);',
        'document.getElementById("clean").innerHTML = a + b + c;',
        'document.getElementById("dirty").innerHTML = d;',
      ].join('\n');
      const trace = await api.analyze(code, { inputType: 'js', profile: true });
      assertEqual(trace.taintFlows.length, 1);
      const hs = (trace.stats.hotspots || []).find(h => h.name === 'invokeAll');
      assert(hs && hs.summaryHits >= 1,
        'expected invokeAll to hit summary cache across repeated O:args calls, got ' + JSON.stringify(hs));

      // Strong-update closure guard must remain sound (no false refutation
      // when a summary ClosureCell is mutated).
      const guardCode = [
        'function check(x) {',
        '  let v = x;',
        '  const get = () => v;',
        '  if (typeof v === "number") {',
        '    document.body.innerHTML = get();',
        '  }',
        '}',
        'check(location.hash);',
      ].join('\n');
      const rGuard = await api.analyze(guardCode, { inputType: 'js' });
      assertEqual(rGuard.taintFlows.length, 0);
    },
  },
];

module.exports = { tests };

// attacker-slice.test.js — behavioral tests for `trace.taintSites`,
// `api.query.attackerSlice(trace, options?)`, `api.security.taintReport`,
// and `api.security.audit()`.

'use strict';

const { assert, assertEqual } = require('./run.js');
const api = require('../src/index.js');
const rootApi = require('../index.js');

const tests = [
  {
    name: 'attacker-slice: isolates attacker-affected functions and statements while excluding clean code',
    fn: async () => {
      const code = [
        'function cleanMath(a, b) {',
        '  const s = a + b;',
        '  return s * 2;',
        '}',
        'function formatBanner(txt) {',
        '  const trimmed = txt.trim();',
        '  return "<b>" + trimmed + "</b>";',
        '}',
        'function renderBanner() {',
        '  const raw = location.hash.slice(1);',
        '  const html = formatBanner(raw);',
        '  document.body.innerHTML = html;',
        '}',
        'const k = cleanMath(3, 4);',
        'console.log(k);',
        'renderBanner();',
      ].join('\n');

      const trace = await api.analyze({ 'app.js': code });
      assert(Array.isArray(trace.taintSites) && trace.taintSites.length > 0, 'trace.taintSites must be populated');

      const slice = api.query.attackerSlice(trace);
      assertEqual(slice.soundness.provablyComplete, true, 'self-contained code should be provablyComplete');
      assert(slice.sources.includes('url'), 'slice.sources must include url');

      const fnNames = slice.functions.map(f => f.name);
      assert(fnNames.includes('formatBanner'), 'formatBanner must be in slice');
      assert(fnNames.includes('renderBanner'), 'renderBanner must be in slice');
      assert(!fnNames.includes('cleanMath'), 'cleanMath must NOT be in slice');

      const sinkStmt = slice.statements.find(s => s.hasSink);
      assert(sinkStmt, 'expected a statement marked hasSink');
      assertEqual(sinkStmt.functionName, 'renderBanner');
      assert(sinkStmt.sinkFlowIds.length >= 1, 'sinkStmt must list sinkFlowIds');

      assert(slice.code.includes('formatBanner'), 'extracted slice code must contain formatBanner');
      assert(slice.code.includes('document.body.innerHTML = html'), 'extracted slice code must contain sink statement');
      assert(!slice.code.includes('cleanMath'), 'extracted slice code must omit cleanMath');
      assert(slice.summary.affectedLines < slice.summary.totalLines, 'slice must reduce codebase lines');
      assert(slice.summary.reductionRatio > 0, 'reductionRatio must be > 0');

      const rt = JSON.parse(JSON.stringify(trace));
      assert(Array.isArray(rt.taintSites) && rt.taintSites.length === trace.taintSites.length, 'toJSON must preserve trace.taintSites');
    },
  },
  {
    name: 'attacker-slice: tracks intraprocedural & interprocedural control-flow dependence and stops at post-dominator',
    fn: async () => {
      const code = [
        'function deepestFlag() {',
        '  window.__adminEnabled = true;',
        '}',
        'function enableAdmin() {',
        '  deepestFlag();',
        '}',
        'function normalBoot() {',
        '  window.__booted = true;',
        '}',
        'function onSecretClick() {',
        '  window.__clicked = true;',
        '}',
        'if (location.hash === "#admin") {',
        '  enableAdmin();',
        '  window.addEventListener("click", onSecretClick);',
        '}',
        'normalBoot();',
      ].join('\n');

      const trace = await api.analyze({ 'ctrl.js': code });
      const withCtrl = api.query.attackerSlice(trace, { includeControlFlow: true });
      const fnNames = withCtrl.functions.map(f => f.name);
      assert(fnNames.includes('enableAdmin'), 'enableAdmin is control-dependent on location.hash');
      assert(fnNames.includes('deepestFlag'), 'deepestFlag is transitively control-dependent via enableAdmin');
      assert(fnNames.includes('onSecretClick'), 'onSecretClick registered inside tainted branch must be control-dependent');
      assert(!fnNames.includes('normalBoot'), 'normalBoot after post-dominator merge must NOT be marked control-dependent');
      assertEqual(withCtrl.functions.find(f => f.name === 'enableAdmin').dependence, 'control');
      assertEqual(withCtrl.functions.find(f => f.name === 'deepestFlag').dependence, 'control');

      const dataOnly = api.query.attackerSlice(trace, { includeControlFlow: false });
      const dataFnNames = dataOnly.functions.map(f => f.name);
      assert(!dataFnNames.includes('enableAdmin'), 'includeControlFlow: false must exclude control-only enableAdmin');
      assert(!dataFnNames.includes('deepestFlag'), 'includeControlFlow: false must exclude control-only deepestFlag');
    },
  },
  {
    name: 'attacker-slice: propagates control-dependence into callees even when served from summary cache',
    fn: async () => {
      const code = [
        'function leafAction() {',
        '  window.__tick = 1;',
        '}',
        'function sharedHelper() {',
        '  leafAction();',
        '}',
        '// First call is completely untainted (populates summary cache)',
        'sharedHelper();',
        '// Second call is control-dependent on attacker source',
        'if (location.search === "?go") {',
        '  sharedHelper();',
        '}',
      ].join('\n');

      const trace = await api.analyze({ 'cached.js': code });
      const slice = api.query.attackerSlice(trace);
      const fnNames = slice.functions.map(f => f.name);
      assert(fnNames.includes('sharedHelper'), 'sharedHelper must be marked control-dependent even on summary hit');
      assert(fnNames.includes('leafAction'), 'transitive callee leafAction must also be marked control-dependent');
    },
  },
  {
    name: 'attacker-slice: multi-file ES modules with source/file/contextLines filters',
    fn: async () => {
      const files = {
        'clean.js': 'export function add(a, b) { return a + b; }\n',
        'fmt.js': [
          'export function wrapUrl(s) {',
          '  return "<div>" + s + "</div>";',
          '}',
          'export function wrapMsg(s) {',
          '  return "<p>" + s + "</p>";',
          '}',
        ].join('\n'),
        'entry.js': [
          'import { add } from "./clean.js";',
          'import { wrapUrl, wrapMsg } from "./fmt.js";',
          'console.log(add(1, 2));',
          'document.getElementById("u").innerHTML = wrapUrl(location.hash);',
          'window.addEventListener("message", (e) => {',
          '  document.getElementById("m").innerHTML = wrapMsg(e.data);',
          '});',
        ].join('\n'),
      };

      const trace = await api.analyze(files);
      const full = api.query.attackerSlice(trace);
      assertEqual(full.summary.affectedFiles, 2, 'clean.js must not be in affectedFiles');
      assert(full.files.every(f => f.file !== 'clean.js'), 'clean.js must be omitted from slice.files');
      assert(full.sources.includes('url') && full.sources.includes('postMessage'), 'must see both url and postMessage');

      const urlOnly = api.query.attackerSlice(trace, { sources: ['url'] });
      assertEqual(urlOnly.sources.length, 1);
      assertEqual(urlOnly.sources[0], 'url');
      assert(urlOnly.functions.some(f => f.name === 'wrapUrl'), 'url slice must include wrapUrl');
      assert(!urlOnly.functions.some(f => f.name === 'wrapMsg'), 'url slice must exclude postMessage-only wrapMsg');

      const fmtOnly = api.query.attackerSlice(trace, { files: ['fmt.js'], contextLines: 1 });
      assertEqual(fmtOnly.files.length, 1);
      assertEqual(fmtOnly.files[0].file, 'fmt.js');
    },
  },
  {
    name: 'attacker-slice: HTML inline scripts, inline handlers, and external scripts respect includeExternal/includeHandlers',
    fn: async () => {
      const html = [
        '<!doctype html>',
        '<html><body>',
        '<div id="out"></div>',
        '<button onclick="document.getElementById(\'out\').innerHTML = location.hash">Go</button>',
        '<script src="https://cdn.example/lib.js"></script>',
        '<script>',
        'function cleanInit() { return 123; }',
        'cleanInit();',
        'libRender(location.search);',
        '</script>',
        '</body></html>',
      ].join('\n');

      const trace = await api.analyze(
        { 'index.html': html },
        {
          loadExternal: (spec) => spec === 'https://cdn.example/lib.js'
            ? 'function libRender(x) { document.getElementById("out").innerHTML = x; }\nfunction libUnused() { return 0; }'
            : null,
        }
      );

      const all = api.query.attackerSlice(trace);
      assert(all.files.some(f => f.file === 'index.html'), 'index.html must appear in slice');
      assert(all.files.some(f => f.file === 'https://cdn.example/lib.js' && f.isExternal), 'external lib.js must appear with isExternal=true');
      assert(all.functions.some(f => f.name === 'libRender' && f.isExternal), 'libRender must be flagged in external script');
      assert(!all.functions.some(f => f.name === 'libUnused'), 'libUnused must not be in slice');
      assert(!all.functions.some(f => f.name === 'cleanInit'), 'cleanInit must not be in slice');

      const localOnly = api.query.attackerSlice(trace, { includeExternal: false });
      assert(!localOnly.files.some(f => f.isExternal), 'includeExternal: false must omit external scripts');

      const noHandlers = api.query.attackerSlice(trace, { includeHandlers: false });
      assert(noHandlers.statements.length < all.statements.length, 'includeHandlers: false must omit inline onclick handler');
    },
  },
  {
    name: 'attacker-slice: Node CJS multi-file tracing and taint-escape soundness reporting',
    fn: async () => {
      const files = {
        'clean-util.js': 'module.exports = { ok: () => "safe" };\n',
        'runner.js': [
          'const cp = require("child_process");',
          'module.exports = function runCmd(arg) {',
          '  cp.exec("ls " + arg);',
          '};',
        ].join('\n'),
        'server.js': [
          'const http = require("http");',
          'const cleanUtil = require("./clean-util.js");',
          'const runCmd = require("./runner.js");',
          'http.createServer((req, res) => {',
          '  const tag = cleanUtil.ok();',
          '  res.setHeader("X-Tag", tag);',
          '  runCmd(req.url);',
          '});',
        ].join('\n'),
      };

      const trace = await api.analyze(files, { platform: 'node' });
      const slice = api.query.attackerSlice(trace);
      assert(slice.files.some(f => f.file === 'server.js'), 'server.js must be in Node slice');
      assert(slice.files.some(f => f.file === 'runner.js'), 'runner.js must be in Node slice');
      assert(!slice.files.some(f => f.file === 'clean-util.js'), 'clean-util.js must be excluded from Node slice');
      assert(slice.functions.some(f => f.name === 'runCmd'), 'runCmd must appear in Node slice');

      // Opaque call escape soundness test
      const escTrace = await api.analyze({ 'esc.js': 'unknownLib.send(location.hash);' });
      const escSlice = api.query.attackerSlice(escTrace);
      assertEqual(escSlice.soundness.provablyComplete, false, 'opaque-call must mark soundness.provablyComplete=false');
      assert(escSlice.soundness.blockingReasonCounts['opaque-call'] >= 1, 'opaque-call must appear in blockingReasonCounts');
      assert(escSlice.statements.some(s => s.hasEscape && s.escapeIds.length > 0), 'escape site must be marked hasEscape');
    },
  },
  {
    name: 'attacker-slice: integrated into security.taintReport and security.audit with opt-out and strict validation',
    fn: async () => {
      const code = 'function clean() { return 1; }\nfunction bad() { document.body.innerHTML = location.hash; }\nclean(); bad();';
      const rep = await rootApi.security.taintReport.analyze({ 'a.js': code });
      assert(rep.attackerSlice && rep.attackerSlice.functions.some(f => f.name === 'bad'), 'taintReport must include attackerSlice');
      assert(rep.counts.attackSurface > 0, 'taintReport.counts.attackSurface must be populated');

      const repOff = await rootApi.security.taintReport.analyze({ 'a.js': code }, { attackerSlice: false });
      assertEqual(repOff.attackerSlice, null, 'taintReport attackerSlice: false opt-out');

      const aud = await rootApi.security.audit({ 'a.js': code });
      assert(aud.attackerSlice && aud.attackerSlice.functions.some(f => f.name === 'bad'), 'security.audit must include attackerSlice');
      assertEqual(aud.taint.attackerSlice, aud.attackerSlice, 'audit must share attackerSlice with taint report');

      let threw = false;
      try { api.query.attackerSlice(null); } catch (e) { threw = e instanceof TypeError; }
      assert(threw, 'attackerSlice(null) must throw TypeError');

      let threwCtx = false;
      try { api.query.attackerSlice(aud.trace, { contextLines: -1 }); } catch (e) { threwCtx = e instanceof TypeError; }
      assert(threwCtx, 'negative contextLines must throw TypeError');
    },
  },
];

module.exports = { tests };

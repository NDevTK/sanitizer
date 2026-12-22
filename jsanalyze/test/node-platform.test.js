// node-platform.test.js — opt-in Node.js platform (`platform: 'node'`),
// authentic CommonJS `require()` / `module.exports` / `exports` semantics,
// JSON requires, circular requires, Node ESM built-in imports, and security consumers.

'use strict';

const rootApi = require('..');
const api = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'node platform: multi-file CommonJS require/module.exports command injection & path traversal',
    async fn() {
      const files = {
        'src/app.js': [
          'const { runCmd } = require("./runner");',
          'const readCfg = require("./reader");',
          'const arg = process.argv[2];',
          'runCmd("echo " + arg);',
          'readCfg(process.env.CONFIG_PATH);',
        ].join('\n'),
        'src/runner.js': [
          'const cp = require("child_process");',
          'exports.runCmd = function(cmd) {',
          '  return cp.execSync(cmd);',
          '};',
        ].join('\n'),
        'src/reader.js': [
          'const fs = require("node:fs");',
          'module.exports = function(p) {',
          '  return fs.readFileSync(p, "utf8");',
          '};',
        ].join('\n'),
      };

      const trace = await api.analyze(files, { platform: 'node', z3: false });
      assertEqual(trace.warnings.length, 0, 'unexpected warnings: ' + JSON.stringify(trace.warnings));
      const flows = api.query.taintFlows(trace);
      const hasLabel = (f, lbl) => Array.isArray(f.source) && f.source.some(s => s && s.label === lbl);
      assert(flows.some(f => f.sink.kind === 'command' && hasLabel(f, 'argv')),
        'must trace argv through require("./runner") into child_process.execSync');
      assert(flows.some(f => f.sink.kind === 'path' && hasLabel(f, 'env')),
        'must trace env through module.exports function into node:fs.readFileSync');
      assert(flows.every(f => f.sink.kind !== 'command' || f.severity === 'critical'),
        'command injection sink must have critical severity');

      // Safe concrete command produces zero flows.
      const safeTrace = await api.analyze({
        'index.js': 'const { execSync } = require("node:child_process"); execSync("git status");',
      }, { platform: 'node', z3: false });
      assertEqual(api.query.taintFlows(safeTrace).length, 0,
        'constant child_process.execSync must produce zero taint flows');
    },
  },
  {
    name: 'node platform: CommonJS caching, circular requires, top-level return, __filename/__dirname, and lexical isolation',
    async fn() {
      // 1. Circular require sees live partial exports without infinite recursion.
      const cycleFiles = {
        'entry.js': [
          'const a = require("./a");',
          'const a2 = require("./a");',
          'const cp = require("child_process");',
          'if (a === a2 && a.fromB === "seen-before" && a.after === "done") {',
          '  cp.exec(process.argv[2]);',
          '}',
        ].join('\n'),
        'a.js': [
          'exports.before = "seen-before";',
          'const b = require("./b");',
          'exports.fromB = b.sawA;',
          'exports.after = "done";',
        ].join('\n'),
        'b.js': [
          'const a = require("./a");',
          'exports.sawA = a.before;',
        ].join('\n'),
      };
      const cycleTrace = await api.analyze(cycleFiles, { platform: 'node', z3: false });
      assertEqual(cycleTrace.warnings.length, 0, 'circular CJS warnings: ' + JSON.stringify(cycleTrace.warnings));
      assertEqual(api.query.taintFlows(cycleTrace).length, 1,
        'cached identity (a === a2) and partial circular exports must be exact');

      // 2. Top-level return exits module early; statements after it are dead & do not taint.
      const retTrace = await api.analyze({
        'early.js': [
          'const cp = require("child_process");',
          'module.exports = { safe: true };',
          'return;',
          'cp.exec(process.argv[2]);',
        ].join('\n'),
      }, { platform: 'node', z3: false });
      assertEqual(api.query.taintFlows(retTrace).length, 0,
        'sink after top-level CommonJS return must not fire');
      const dc = api.query.deadCode(retTrace);
      assert(dc.findings.some(f => f.location && f.location.file === 'early.js' && f.kind === 'unreachable-statement'),
        'deadCode(trace) must flag statements after top-level CommonJS return');

      // 3. __filename, __dirname, this === exports, and per-file lexical isolation.
      const metaTrace = await api.analyze({
        'lib/main.js': [
          'var secret = process.argv[2];',
          'const cp = require("child_process");',
          'const other = require("./other");',
          'if (__filename === "lib/main.js" && __dirname === "lib" && other.dir === "lib" && this === exports) {',
          '  cp.exec(other.leaked || secret);',
          '}',
        ].join('\n'),
        'lib/other.js': [
          'exports.dir = __dirname;',
          'exports.leaked = typeof secret === "undefined" ? "" : secret;',
        ].join('\n'),
      }, { platform: 'node', z3: false });
      assertEqual(metaTrace.warnings.length, 0);
      assertEqual(api.query.taintFlows(metaTrace).length, 1,
        '__filename, __dirname, this === exports, and per-file var isolation must match Node.js');
    },
  },
  {
    name: 'node platform: local JSON module require(), http.createServer callbackParamTypes, vm sink, and Node ESM built-ins',
    async fn() {
      const hasLabel = (f, lbl) => Array.isArray(f.source) && f.source.some(s => s && s.label === lbl);
      // 1. require('./config.json') loads concrete JSON data.
      const jsonTrace = await api.analyze({
        'app.js': [
          'const cfg = require("./config.json");',
          'const cp = require("child_process");',
          'if (cfg.enabled === true && cfg.mode === "shell") {',
          '  cp.exec(process.argv[2]);',
          '}',
        ].join('\n'),
        'config.json': '{"enabled": true, "mode": "shell"}',
      }, { platform: 'node', z3: false });
      assertEqual(api.query.taintFlows(jsonTrace).length, 1,
        'require("./config.json") must materialize concrete JSON properties');

      // 2. http.createServer((req, res) => ...) types both req and res via callbackParamTypes.
      const httpTrace = await api.analyze({
        'server.js': [
          'const http = require("node:http");',
          'const vm = require("node:vm");',
          'http.createServer((req, res) => {',
          '  vm.runInNewContext(req.headers["x-expr"]);',
          '  res.end("<h1>" + req.url + "</h1>");',
          '});',
        ].join('\n'),
      }, { platform: 'node', z3: false });
      const httpFlows = api.query.taintFlows(httpTrace);
      assert(httpFlows.some(f => f.sink.kind === 'code' && hasLabel(f, 'network')),
        'must trace req.headers into vm.runInNewContext');
      assert(httpFlows.some(f => f.sink.kind === 'html' && hasLabel(f, 'network')),
        'must trace req.url into res.end');

      // 3. Node ES module importing built-in `node:child_process`.
      const esmTrace = await api.analyze({
        'cli.mjs': [
          'import { exec } from "node:child_process";',
          'exec(process.argv[2]);',
        ].join('\n'),
      }, { platform: 'node', z3: false });
      assertEqual(api.query.taintFlows(esmTrace).length, 1,
        'ESM import { exec } from "node:child_process" must trace argv into command sink');
      const extAssump = api.query.assumptions(esmTrace, { reason: api.REASONS.EXTERNAL_MODULE });
      assertEqual(extAssump.length, 0,
        'built-in node:child_process import must not raise EXTERNAL_MODULE');
    },
  },
  {
    name: 'node platform: unresolved external require, dynamic require(tainted), security.audit(), and browser default isolation',
    async fn() {
      const hasLabel = (f, lbl) => Array.isArray(f.source) && f.source.some(s => s && s.label === lbl);
      // 1. Unresolved external package raises EXTERNAL_MODULE linked to returned value.
      const extTrace = await api.analyze({
        'index.js': [
          'const pkg = require("some-uninstalled-pkg");',
          'const cp = require("child_process");',
          'cp.exec(pkg.cmd);',
        ].join('\n'),
      }, { platform: 'node', z3: false });
      const extAssumptions = api.query.assumptions(extTrace, { reason: api.REASONS.EXTERNAL_MODULE });
      assert(extAssumptions.length >= 1, 'unresolved external require must raise EXTERNAL_MODULE');

      // 2. Dynamic tainted require(process.argv[2]) raises OPAQUE_CALL and records critical code flow.
      const dynTrace = await api.analyze({
        'dyn.js': 'require(process.argv[2]);',
      }, { platform: 'node', z3: false });
      const dynFlows = api.query.taintFlows(dynTrace);
      assert(dynFlows.some(f => f.sink.kind === 'code' && hasLabel(f, 'argv') && f.severity === 'critical'),
        'dynamic require(tainted) must emit critical code taint flow');

      // 3. security.audit() and ast.findPropertyAccesses(trace) work end-to-end on Node projects.
      const auditRes = await rootApi.security.audit({
        'main.js': [
          'const lib = require("./lib");',
          'lib.run(process.argv[2]);',
          'function unusedHelper() { return 1; }',
        ].join('\n'),
        'lib.js': [
          'const cp = require("child_process");',
          'exports.run = (x) => cp.exec(x);',
        ].join('\n'),
      }, { platform: 'node', z3: false });
      assert(auditRes.taint.flows.some(f => f.sink.kind === 'command'),
        'security.audit({ platform: "node" }) must report Node command injection flows');
      assert(auditRes.deadCode.findings.some(f => f.location && f.location.file === 'main.js' && f.name === 'unusedHelper'),
        'security.audit({ platform: "node" }) must report dead functions across CJS units');

      // 4. createAnalyzer cache isolates platform: 'browser' vs platform: 'node'.
      const analyzer = api.createAnalyzer({ z3: false, cacheModules: true });
      const code = 'const cp = require("child_process"); cp.exec(process.argv[2]);';
      const browserRun = await analyzer.analyze(code, { platform: 'browser' });
      const nodeRun = await analyzer.analyze(code, { platform: 'node' });
      analyzer.release();
      assertEqual(api.query.taintFlows(browserRun).length, 0,
        'default browser platform must not resolve Node child_process/process.argv');
      assertEqual(api.query.taintFlows(nodeRun).length, 1,
        'opt-in node platform must detect command injection even after cached browser run');

      // 5. Invalid platform throws TypeError.
      let threw = false;
      try {
        await api.analyze('1;', { platform: 'invalid-runtime', z3: false });
      } catch (e) {
        threw = e instanceof TypeError;
      }
      assertEqual(threw, true, 'invalid options.platform must throw TypeError');
    },
  },
];

module.exports = { tests };

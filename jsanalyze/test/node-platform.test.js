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
  {
    name: 'node platform: in-memory node_modules resolution (package.json main/exports, nested node_modules, ESM) traces JS libs until native call',
    async fn() {
      const hasLabel = (f, lbl) => Array.isArray(f.source) && f.source.some(s => s && s.label === lbl);
      // 1. Nested node_modules + package.json#main + scoped package.json#exports (exact + wildcard).
      const files = {
        'src/app.js': [
          'const wrap = require("shell-wrap");',
          'const scoped = require("@acme/fs-helper");',
          'const sub = require("@acme/fs-helper/safe/reader");',
          'wrap.exec(process.argv[2]);',
          'scoped.read(process.env.SECRET_FILE);',
          'sub.check("ok");',
        ].join('\n'),
        'node_modules/shell-wrap/package.json': JSON.stringify({ name: 'shell-wrap', main: './lib/run.js' }),
        'node_modules/shell-wrap/lib/run.js': [
          'const inner = require("inner-exec");',
          'exports.exec = function(cmd) { return inner.go("sh -c " + cmd); };',
        ].join('\n'),
        'node_modules/shell-wrap/node_modules/inner-exec/index.js': [
          'const cp = require("node:child_process");',
          'exports.go = function(c) { return cp.execSync(c); };',
        ].join('\n'),
        'node_modules/@acme/fs-helper/package.json': JSON.stringify({
          name: '@acme/fs-helper',
          exports: {
            '.': { node: { require: './cjs/entry.cjs' }, default: './cjs/fallback.js' },
            './safe/*': './cjs/*.cjs',
          },
        }),
        'node_modules/@acme/fs-helper/cjs/entry.cjs': [
          'const fs = require("fs");',
          'exports.read = function(p) { return fs.readFileSync(p, "utf8"); };',
        ].join('\n'),
        'node_modules/@acme/fs-helper/cjs/reader.cjs': [
          'exports.check = function(x) { return String(x); };',
        ].join('\n'),
      };

      const trace = await api.analyze(files, { platform: 'node', z3: false });
      assertEqual(trace.warnings.length, 0, 'unexpected warnings: ' + JSON.stringify(trace.warnings));
      const flows = api.query.taintFlows(trace);
      assert(flows.some(f => f.sink.kind === 'command' && hasLabel(f, 'argv')),
        'must trace argv through shell-wrap (main) -> nested inner-exec -> native child_process.execSync');
      assert(flows.some(f => f.sink.kind === 'path' && hasLabel(f, 'env')),
        'must trace env through scoped @acme/fs-helper (exports.node.require) -> native fs.readFileSync');
      assertEqual(api.query.assumptions(trace, { reason: api.REASONS.EXTERNAL_MODULE }).length, 0,
        'all in-memory node_modules JS libs and Node builtins must resolve without EXTERNAL_MODULE');

      // 2. Package exports encapsulation: unexported internal subpath must NOT resolve.
      const encapTrace = await api.analyze({
        'app.js': 'const priv = require("encap/internal");',
        'node_modules/encap/package.json': JSON.stringify({
          name: 'encap',
          exports: { '.': './index.js' },
        }),
        'node_modules/encap/index.js': 'exports.ok = 1;',
        'node_modules/encap/internal.js': 'exports.secret = 2;',
      }, { platform: 'node', z3: false });
      assert(api.query.assumptions(encapTrace, { reason: api.REASONS.EXTERNAL_MODULE }).length >= 1,
        'unexported package subpath must not bypass package.json#exports');

      // 3. Node ESM `import` resolves node_modules package via package.json#exports.import.
      const esmPkgTrace = await api.analyze({
        'entry.mjs': [
          'import { launch } from "esm-runner";',
          'launch(process.argv[2]);',
        ].join('\n'),
        'node_modules/esm-runner/package.json': JSON.stringify({
          name: 'esm-runner',
          type: 'module',
          exports: { '.': { import: './esm/index.mjs', require: './cjs/index.cjs' } },
        }),
        'node_modules/esm-runner/esm/index.mjs': [
          'import { execSync } from "node:child_process";',
          'export function launch(arg) { return execSync(arg); }',
        ].join('\n'),
      }, { platform: 'node', z3: false });
      assertEqual(esmPkgTrace.warnings.length, 0);
      assertEqual(api.query.taintFlows(esmPkgTrace).length, 1,
        'Node ESM import must resolve node_modules via exports.import and trace until native execSync');
    },
  },
  {
    name: 'node platform: loadExternal resolves transitive CommonJS require() libraries and JSON until native call',
    async fn() {
      const hasLabel = (f, lbl) => Array.isArray(f.source) && f.source.some(s => s && s.label === lbl);
      const calls = [];
      const virtualPkgs = {
        'lib-a': {
          url: 'node_modules/lib-a/index.js',
          source: [
            'const cfg = require("./defaults.json");',
            'const libB = require("lib-b");',
            'exports.invoke = function(x) {',
            '  if (cfg.allow) return libB.execIt(x);',
            '};',
          ].join('\n'),
        },
        './defaults.json': {
          url: 'node_modules/lib-a/defaults.json',
          source: '{"allow": true}',
        },
        'lib-b': {
          url: 'node_modules/lib-b/index.js',
          source: [
            'const cp = require("child_process");',
            'exports.execIt = function(c) { return cp.exec(c); };',
          ].join('\n'),
        },
      };

      const trace = await api.analyze({
        'app.js': 'const a = require("lib-a"); a.invoke(process.argv[2]);',
      }, {
        platform: 'node',
        z3: false,
        loadExternal(spec, info) {
          calls.push({ spec, kind: info.kind, fromFile: info.fromFile, isModule: info.isModule });
          return virtualPkgs[spec] || null;
        },
      });
      assertEqual(trace.warnings.length, 0, 'unexpected warnings: ' + JSON.stringify(trace.warnings));
      assert(calls.some(c => c.spec === 'lib-a' && c.kind === 'cjs-require' && c.fromFile === 'app.js' && c.isModule === false),
        'loadExternal must receive cjs-require metadata for top-level require');
      assert(calls.some(c => c.spec === 'lib-b' && c.kind === 'cjs-require' && c.fromFile === 'node_modules/lib-a/index.js'),
        'loadExternal must be called transitively for dependencies inside loaded JS libraries');
      const flows = api.query.taintFlows(trace);
      assert(flows.some(f => f.sink.kind === 'command' && hasLabel(f, 'argv')),
        'must trace argv through loadExternal lib-a -> JSON gate -> lib-b -> native child_process.exec');
      assert(trace.htmlResources.scripts.some(s => s.url === 'lib-a' && s.kind === 'cjs-require' && s.status === 'fetched'),
        'fetched CJS require must be recorded in trace.htmlResources.scripts');
    },
  },
  {
    name: 'node platform: opt-in fetchExternal reads node_modules statically from disk (zero I/O by default, rootDir confined, .node boundary)',
    async fn() {
      const fs = require('fs');
      const os = require('os');
      const path = require('path');
      const hasLabel = (f, lbl) => Array.isArray(f.source) && f.source.some(s => s && s.label === lbl);

      const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'jsanalyze-node-nm-'));
      try {
        fs.mkdirSync(path.join(tmpDir, 'node_modules', 'pkg-a', 'lib'), { recursive: true });
        fs.mkdirSync(path.join(tmpDir, 'node_modules', 'pkg-b', 'dist'), { recursive: true });
        fs.writeFileSync(
          path.join(tmpDir, 'node_modules', 'pkg-a', 'package.json'),
          JSON.stringify({ name: 'pkg-a', main: './lib/a.js' })
        );
        // Include a throw/side-effect if ever executed by Node require() — static analysis never runs it.
        fs.writeFileSync(
          path.join(tmpDir, 'node_modules', 'pkg-a', 'lib', 'a.js'),
          'const b = require("pkg-b");\nexports.run = function(v) { return b.exec(v); };\n'
        );
        fs.writeFileSync(
          path.join(tmpDir, 'node_modules', 'pkg-b', 'package.json'),
          JSON.stringify({ name: 'pkg-b', exports: { '.': { require: './dist/b.cjs' } } })
        );
        fs.writeFileSync(
          path.join(tmpDir, 'node_modules', 'pkg-b', 'dist', 'b.cjs'),
          'const cp = require("node:child_process");\nexports.exec = function(x) { return cp.execSync(x); };\n'
        );
        fs.writeFileSync(path.join(tmpDir, 'binding.node'), Buffer.from([0x7f, 0x45, 0x4c, 0x46]));

        const appCode = [
          'const a = require("pkg-a");',
          'const nativeAddon = require("./binding.node");',
          'const escaped = require("../../../../etc/passwd");',
          'a.run(process.argv[2]);',
          'void nativeAddon; void escaped;',
        ].join('\n');

        // 1. Default (no fetchExternal): zero filesystem I/O, pkg-a stays external.
        const defaultTrace = await api.analyze({ 'app.js': appCode }, { platform: 'node', z3: false });
        assertEqual(api.query.taintFlows(defaultTrace).length, 0,
          'without fetchExternal, disk node_modules must NOT be read');
        assert(api.query.assumptions(defaultTrace, { reason: api.REASONS.EXTERNAL_MODULE }).length >= 1,
          'without fetchExternal, unresolved pkg-a must raise EXTERNAL_MODULE');

        // 2. With opt-in fetchExternal: { rootDir }: reads pkg-a + transitive pkg-b from disk,
        //    confines relative escapes, and stops at native .node addon + native child_process.
        const diskTrace = await api.analyze({ 'app.js': appCode }, {
          platform: 'node',
          z3: false,
          fetchExternal: { rootDir: tmpDir },
        });
        assertEqual(diskTrace.warnings.length, 0, 'disk trace warnings: ' + JSON.stringify(diskTrace.warnings));
        const flows = api.query.taintFlows(diskTrace);
        assert(flows.some(f => f.sink.kind === 'command' && hasLabel(f, 'argv')),
          'fetchExternal: { rootDir } must load pkg-a -> pkg-b from disk and trace until native child_process.execSync');
        assert(diskTrace.htmlResources.scripts.some(
          s => s.url === 'pkg-a' && s.resolvedPath === 'node_modules/pkg-a/lib/a.js' && s.status === 'fetched'
        ), 'pkg-a must resolve to node_modules/pkg-a/lib/a.js');
        assert(diskTrace.htmlResources.scripts.some(
          s => s.url === 'pkg-b' && s.resolvedPath === 'node_modules/pkg-b/dist/b.cjs' && s.status === 'fetched'
        ), 'transitive pkg-b must resolve to node_modules/pkg-b/dist/b.cjs');
        const extAssumps = api.query.assumptions(diskTrace, { reason: api.REASONS.EXTERNAL_MODULE });
        assert(extAssumps.some(a => /native Node\.js addon/i.test(a.details || '')),
          'native .node addon must stop tracing with a native addon EXTERNAL_MODULE assumption');
        assert(diskTrace.htmlResources.scripts.some(
          s => s.url === '../../../../etc/passwd' && s.status === 'external' && /escapes rootDir/i.test(s.error || '')
        ), 'relative path escaping rootDir must be blocked by default');
      } finally {
        fs.rmSync(tmpDir, { recursive: true, force: true });
      }
    },
  },
  {
    name: 'node platform: package.json#imports (#subpath) and ESM-importing-CJS interop trace through CJS libs until native call',
    async fn() {
      const fs = require('fs');
      const os = require('os');
      const path = require('path');
      const hasLabel = (f, lbl) => Array.isArray(f.source) && f.source.some(s => s && s.label === lbl);

      // 1. In-memory ESM entry importing CJS node_modules library (default + named)
      //    and local .cjs helper (namespace), plus `#internal/*` & `#dep` package.json#imports.
      const files = {
        'package.json': JSON.stringify({
          name: 'app',
          imports: {
            '#internal/*': { node: './src/internal/*.cjs', default: './src/fallback/*.js' },
            '#shell': 'legacy-cjs',
          },
        }),
        'src/entry.mjs': [
          'import legacyDefault, { runCmd } from "#shell";',
          'import * as readerNs from "#internal/reader";',
          'runCmd(process.argv[2]);',
          'legacyDefault.runCmd("echo safe");',
          'readerNs.default.read(process.env.CFG_FILE);',
          'readerNs.stat(process.env.OTHER_FILE);',
        ].join('\n'),
        'src/internal/reader.cjs': [
          'const fs = require("node:fs");',
          'exports.read = function(p) { return fs.readFileSync(p, "utf8"); };',
          'exports.stat = function(p) { return fs.unlinkSync(p); };',
        ].join('\n'),
        'node_modules/legacy-cjs/package.json': JSON.stringify({
          name: 'legacy-cjs',
          main: './index.js',
        }),
        'node_modules/legacy-cjs/index.js': [
          'const sub = require("./sub");',
          'exports.runCmd = function(c) { return sub.exec(c); };',
        ].join('\n'),
        'node_modules/legacy-cjs/sub.js': [
          'const cp = require("child_process");',
          'exports.exec = function(cmd) { return cp.execSync(cmd); };',
        ].join('\n'),
      };
      const trace = await api.analyze(files, { platform: 'node', z3: false });
      assertEqual(trace.warnings.length, 0, 'unexpected warnings: ' + JSON.stringify(trace.warnings));
      const flows = api.query.taintFlows(trace);
      assert(flows.some(f => f.sink.kind === 'command' && hasLabel(f, 'argv')),
        'ESM named import from CJS node_modules package must trace through sub.js into child_process.execSync');
      const pathFlows = flows.filter(f => f.sink.kind === 'path' && hasLabel(f, 'env'));
      assert(pathFlows.length >= 2,
        'ESM namespace import of CJS (#internal/reader) must trace both ns.default.read and ns.stat into fs sinks');
      assertEqual(api.query.assumptions(trace, { reason: api.REASONS.EXTERNAL_MODULE }).length, 0,
        'all #imports and CJS interop modules must resolve without EXTERNAL_MODULE');

      // 2. Disk fetchExternal resolves package.json#imports (#subpath) from nearest package.json.
      const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'jsanalyze-node-imp-'));
      try {
        fs.mkdirSync(path.join(tmpDir, 'src', 'lib'), { recursive: true });
        fs.writeFileSync(
          path.join(tmpDir, 'package.json'),
          JSON.stringify({
            name: 'disk-app',
            imports: { '#exec': './src/lib/exec.cjs' },
          })
        );
        fs.writeFileSync(
          path.join(tmpDir, 'src', 'lib', 'exec.cjs'),
          'const cp = require("child_process");\nmodule.exports = (x) => cp.exec(x);\n'
        );
        const diskTrace = await api.analyze({
          'src/main.js': 'const run = require("#exec"); run(process.argv[2]);',
        }, {
          platform: 'node',
          z3: false,
          fetchExternal: { rootDir: tmpDir },
        });
        assertEqual(diskTrace.warnings.length, 0, 'disk #imports warnings: ' + JSON.stringify(diskTrace.warnings));
        assert(api.query.taintFlows(diskTrace).some(f => f.sink.kind === 'command' && hasLabel(f, 'argv')),
          'disk fetchExternal must resolve #exec via nearest package.json#imports and trace to child_process.exec');
      } finally {
        fs.rmSync(tmpDir, { recursive: true, force: true });
      }
    },
  },
  {
    name: 'node platform: path and command sink sanitization facts (numeric casts, allowlists, regex guards, bypass preservation)',
    async fn() {
      const check = async (code, expectedFlows, label) => {
        const trace = await api.analyze(code, { platform: 'node', z3: false });
        assertEqual(trace.warnings.length, 0, label + ' warnings: ' + JSON.stringify(trace.warnings));
        assertEqual(api.query.taintFlows(trace).length, expectedFlows, label);
      };

      // True negatives: provably inert for path traversal or shell command injection.
      await check(`
        const fs = require('node:fs');
        const id = parseInt(process.argv[2], 10);
        fs.readFileSync('/data/' + id + '.json', 'utf8');
      `, 0, 'parseInt numeric cast into fs path must be inert');

      await check(`
        const fs = require('node:fs');
        const name = process.argv[2] || '';
        if (['a.json', 'b.json'].includes(name)) {
          fs.readFileSync('/app/' + name, 'utf8');
        }
      `, 0, 'safe filename allowlist into fs path must be inert');

      await check(`
        const fs = require('node:fs');
        const slug = process.argv[2] || '';
        if (/^[a-z0-9_-]+$/i.test(slug)) {
          fs.readFileSync('/data/' + slug + '.json', 'utf8');
        }
      `, 0, 'dot/slash-free regex guard into fs path must be inert');

      await check(`
        const cp = require('node:child_process');
        const id = process.argv[2] || '';
        if (/^[a-z0-9_]+$/i.test(id)) {
          cp.execSync('git show ' + id);
        }
      `, 0, 'strict ASCII word regex guard into shell command must be inert');

      await check(`
        const cp = require('node:child_process');
        const sub = process.argv[2] || '';
        if (['status', 'log'].includes(sub)) {
          cp.execSync('git ' + sub);
        }
      `, 0, 'safe subcommand allowlist into shell command must be inert');

      await check(`
        const cp = require('node:child_process');
        cp.execFileSync('git', ['log', process.argv[2]]);
      `, 0, 'execFileSync with constant binary and argv array must be inert');

      await check(`
        const http = require('node:http');
        http.createServer((req, res) => {
          const map = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
          const esc = (req.url || '').replace(/[&<>"']/g, c => map[c]);
          res.end('<p>' + esc + '</p>');
        });
      `, 0, 'HTML-escaped req.url into res.end must be inert');

      // True positives: subtle bypasses must NOT be falsely suppressed.
      await check(`
        const fs = require('node:fs');
        const name = process.argv[2] || '';
        if (['a.json', '../etc/passwd'].includes(name)) {
          fs.readFileSync('/app/' + name, 'utf8');
        }
      `, 1, 'allowlist containing ../ traversal must remain flagged');

      await check(`
        const fs = require('node:fs');
        const seg = encodeURIComponent(process.argv[2] || '');
        fs.readFileSync('/data/' + seg, 'utf8');
      `, 1, 'encodeURIComponent allows .. and must remain flagged for fs path');

      await check(`
        const cp = require('node:child_process');
        const arg = encodeURIComponent(process.argv[2] || '');
        cp.execSync('echo ' + arg);
      `, 1, 'encodeURIComponent allows quotes/parens and must remain flagged for shell command');

      await check(`
        const fs = require('node:fs');
        const slug = process.argv[2] || '';
        if (/^[a-z0-9.]+$/i.test(slug)) {
          fs.readFileSync('/data/' + slug, 'utf8');
        }
      `, 1, 'regex allowing dots permits .. traversal and must remain flagged');

      await check(`
        const cp = require('node:child_process');
        const id = process.argv[2] || '';
        if (/^[a-z0-9_-]+$/i.test(id)) {
          cp.execSync('git show ' + id);
        }
      `, 1, 'regex allowing leading dash permits flag injection and must remain flagged');

      await check(`
        const fs = require('node:fs');
        const name = process.argv[2] || '';
        if (['a.json', 'b.json'].includes(name)) {
          const dot = name.slice(1, 2);
          fs.readFileSync('/data/' + dot + dot + '/secret', 'utf8');
        }
      `, 1, 'substring slice of filename allowlist can extract dot and must remain flagged');

      await check(`
        const cp = require('node:child_process');
        const sub = process.argv[2] || '';
        if (['status', 'log; id'].includes(sub)) {
          cp.execSync('git ' + sub);
        }
      `, 1, 'command allowlist containing shell metacharacter must remain flagged');
    },
  },
  {
    name: 'node platform: shares ECMAScript Core TypeDB (Function.call/apply/bind, ES globals, Array.map precision) without leaking browser DOM types',
    async fn() {
      const ndb = api.nodeTypeDB;
      assertEqual(Object.isFrozen(ndb), true, 'nodeTypeDB must be deep-frozen');
      for (const root of [
        'Object', 'Function', 'Array', 'String', 'Number', 'Boolean', 'BigInt', 'Symbol',
        'Math', 'JSON', 'Intl', 'Promise', 'RegExp', 'Date', 'Error', 'TypeError',
        'Map', 'Set', 'WeakMap', 'WeakSet', 'Proxy', 'Reflect', 'Uint8Array',
        'ArrayBuffer', 'DataView', 'WebAssembly',
      ]) {
        assert(ndb.roots[root], `nodeTypeDB must expose ES root ${root}`);
      }
      for (const m of ['call', 'apply', 'bind']) {
        assert(ndb.types.Function && ndb.types.Function.methods && ndb.types.Function.methods[m],
          `nodeTypeDB.types.Function must expose ${m}`);
      }
      assertEqual(ndb.types.Array.methods.map.callbackArgs, undefined,
        'nodeTypeDB Array.map must not shadow element-precise array-iter simulation with generic callbackArgs');
      for (const browserOnly of ['window', 'document', 'location', 'HTMLElement', 'XMLHttpRequest', 'EventSource']) {
        assertEqual(ndb.roots[browserOnly], undefined, `nodeTypeDB must not leak browser root ${browserOnly}`);
      }
      assertEqual(ndb.types.EventSource, undefined, 'nodeTypeDB must not leak browser-only EventSource type');

      // UMD-wrapped CJS package using `(function(){ ... }).call(this)` plus Array.prototype.map
      // element-level precision: tainted element flows to execSync while clean sibling does not.
      const tr = await api.analyze({
        'app.js': `
          const umd = require('umd-helper');
          const cp = require('node:child_process');
          const out = umd.transform([process.argv[2], 'safe-literal']);
          cp.execSync(out[0]);
        `,
        'node_modules/umd-helper/index.js': `
          ;(function() {
            function transform(arr) {
              return arr.map(function(x) { return 'cmd ' + String(x); });
            }
            if (typeof module === 'object' && module.exports) {
              module.exports = { transform: transform };
            }
          }).call(this);
        `,
      }, { platform: 'node', z3: false });
      assertEqual(tr.partial, false, 'UMD CJS require with .call(this) must converge');
      assertEqual(tr.taintFlows.length, 1, 'tainted element through UMD .call(this) + Array.map must reach execSync');

      const safeTr = await api.analyze({
        'app.js': `
          const umd = require('umd-helper');
          const cp = require('node:child_process');
          const out = umd.transform([process.argv[2], 'safe-literal']);
          cp.execSync(out[1]);
        `,
        'node_modules/umd-helper/index.js': `
          ;(function() {
            function transform(arr) {
              return arr.map(function(x) { return 'cmd ' + String(x); });
            }
            if (typeof module === 'object' && module.exports) {
              module.exports = { transform: transform };
            }
          }).call(this);
        `,
      }, { platform: 'node', z3: false });
      assertEqual(safeTr.taintFlows.length, 0,
        'untainted sibling element through UMD .call(this) + Array.map must stay untainted in Node mode');
    },
  },
  {
    name: 'node platform: CommonJS module.require/module.path, util.types, process.binding, Buffer methods, and stream isTTY resolve without opaque calls',
    async fn() {
      const tr = await api.analyze({
        'app.js': `
          const helper = require('type-probe');
          const cp = require('node:child_process');
          if (helper.ready && helper.modPath === 'node_modules/type-probe') {
            cp.execSync(process.argv[2]);
          }
        `,
        'node_modules/type-probe/index.js': `
          const types = module.require('util').types;
          const legacy = process.binding('util');
          const buf = Buffer.allocUnsafeSlow(16);
          const n = buf.readUInt32LE(0);
          const isTty = Boolean(process.stdout.isTTY);
          const ok = typeof types.isDate === 'function' &&
            typeof types.isTypedArray === 'function' &&
            typeof types.isMap === 'function' &&
            typeof types.isSet === 'function' &&
            typeof types.isRegExp === 'function' &&
            typeof types.isArrayBuffer === 'function' &&
            typeof legacy === 'object' &&
            typeof n === 'number' &&
            typeof isTty === 'boolean';
          module.exports = { ready: ok, modPath: module.path };
        `,
      }, { platform: 'node', z3: false });
      assertEqual(tr.partial, false, 'Node module.require + util.types probe must converge cleanly');
      assertEqual(tr.taintFlows.length, 1,
        'module.require("util").types, process.binding("util"), Buffer.allocUnsafeSlow/readUInt32LE, process.stdout.isTTY, and module.path must resolve accurately');
      const opaqueCalls = api.query.assumptions(tr, { reason: api.REASONS.OPAQUE_CALL });
      assertEqual(opaqueCalls.length, 0,
        'standard Node module.require/util.types/process.binding/Buffer calls must emit zero opaque-call assumptions (got ' + opaqueCalls.length + ')');

      // NodeGlobal realm parity, try/catch non-nullishness, and exact V8 internal-slot
      // predicates (Buffer.isBuffer, util.types.is*, process.binding("util")).
      const tr2 = await api.analyze({
        'app.js': `
          const probe = require('slot-probe');
          const cp = require('node:child_process');
          if (probe.allOk) {
            cp.execSync(process.argv[2]);
          }
          if (probe.impossible) {
            cp.execSync(process.env.SECRET);
          }
        `,
        'node_modules/slot-probe/index.js': `
          global.sharedFlag = 'ok';
          var uTypes = (function() {
            try {
              var t = module && module.require && module.require('util').types;
              return t ? t : process && process.binding && process.binding('util');
            } catch (e) {}
          })();
          var isTA = uTypes && uTypes.isTypedArray;
          var isBuf = Buffer.isBuffer;
          var plain = {};
          var fn = function() {};
          var buf = Buffer.alloc(4);
          var ta = new Uint8Array(4);
          var hasNodeGlobalRoots = typeof global.Map === 'function' &&
            typeof global.Set === 'function' &&
            typeof global.Symbol === 'function' &&
            global.Object === Object &&
            typeof self === 'undefined' &&
            sharedFlag === 'ok';
          var allOk = hasNodeGlobalRoots &&
            isBuf(plain) === false &&
            isBuf(fn) === false &&
            isBuf(buf) === true &&
            isTA(plain) === false &&
            isTA(fn) === false &&
            isTA(ta) === true &&
            isTA(buf) === true;
          var impossible = isBuf(plain) === true || isTA(plain) === true || uTypes === undefined;
          module.exports = { allOk: allOk, impossible: impossible };
        `,
      }, { platform: 'node', z3: false });
      assertEqual(tr2.partial, false, 'NodeGlobal + internal-slot probe must converge cleanly');
      assertEqual(tr2.taintFlows.length, 1,
        'allOk branch must fire (argv -> execSync) while impossible branch stays dead (0 env flows)');
      assert(tr2.taintFlows[0].source.some(s => s.label === 'argv'),
        'only the argv flow should reach execSync');
      assertEqual(api.query.assumptions(tr2, { reason: api.REASONS.OPAQUE_CALL }).length, 0,
        'NodeGlobal roots, Buffer.isBuffer, and util.types must emit zero opaque-call assumptions');
    },
  },
  {
    name: 'node platform: process.argv and process.env elements are typed String so !== __proto__ guards exclude coerced-array FP while preserving child formula',
    async fn() {
      const safeCode = `
        const cp = require('node:child_process');
        function setKey(obj, k, v) {
          if (k === '__proto__' || k === 'constructor' || k === 'prototype') return;
          if (!obj[k]) obj[k] = {};
          obj[k].cmd = v;
        }
        setKey({}, process.argv[2], process.env.VAL);
        const probe = {};
        if (probe.cmd) cp.execSync(probe.cmd);
      `;
      const trSafe = await api.analyze({ 'app.js': safeCode }, { platform: 'node', z3: false });
      assertEqual(trSafe.taintFlows.length, 0,
        'String-typed process.argv[2] guarded against __proto__/constructor/prototype must not pollute Object.prototype');

      const vulnCode = `
        const cp = require('node:child_process');
        const arg = process.argv[2];
        if (arg.startsWith('run:')) cp.execSync(arg);
      `;
      const trVuln = await api.analyze({ 'app.js': vulnCode }, { platform: 'node', z3: false });
      assertEqual(trVuln.taintFlows.length, 1, 'tainted process.argv[2] flow preserved');
      assert(trVuln.taintFlows[0].valueFormula && /NodeProcess\.argv/.test(trVuln.taintFlows[0].valueFormula.expr),
        'process.argv[2] preserves child symbol formula: ' + JSON.stringify(trVuln.taintFlows[0].valueFormula));
    },
  },
  {
    name: 'node platform: CJS require() resuming across reserveSlice after callback registration never silently drops module body or partial flag',
    async fn() {
      const files = {
        'app.js': `
          const cp = require('node:child_process');
          const mod = require('./mod.js');
          const out = mod.run(process.argv[2]);
          cp.execSync(out);
        `,
        'mod.js': `
          let sum = 0;
          setTimeout(() => { sum = sum + 1; }, 0);
          for (let i = 0; i < 40; i++) {
            sum += i;
          }
          module.exports = {
            run(x) { return x + ':' + sum; }
          };
        `,
      };
      // Tight and mid-loop step budgets force reserveSlice at 75% after setTimeout
      // registers inside require('./mod.js'). Must report partial:true when budget
      // expires (never silently return partial:false with empty cjs_mod exports!).
      for (const ws of [30, 120]) {
        const trTight = await api.analyze(files, {
          platform: 'node',
          z3: false,
          budget: { worklistSteps: ws },
        });
        assertEqual(trTight.partial, true,
          'exhausted step budget (' + ws + ') inside require() after reserveSlice must report partial:true');
      }

      // Budget just above total step count (~270 steps) crosses the 75% reserveSlice
      // boundary mid-loop inside require('./mod.js'), runs the callback fixpoint,
      // resumes require('./mod.js'), and reaches execSync cleanly.
      const trResumed = await api.analyze(files, {
        platform: 'node',
        z3: false,
        budget: { worklistSteps: 310 },
      });
      assertEqual(trResumed.partial, false, 'budget crossing 75% reserveSlice must resume require() to completion');
      assertEqual(trResumed.taintFlows.length, 1,
        'resumed CJS module exports must flow process.argv[2] into execSync');
    },
  },
  {
    name: 'node platform: http.createServer req.on(data)/req.read() and process.stdin.on(data) deliver stream taint with SMT formula',
    async fn() {
      const hasLabel = (f, lbl) => Array.isArray(f.source) && f.source.some(s => s && s.label === lbl);
      const code = `
        const http = require('node:http');
        const cp = require('node:child_process');
        http.createServer((req, res) => {
          let body = '';
          req.on('data', (chunk) => { body += chunk; });
          req.on('end', () => {
            if (body) cp.execSync(body);
          });
          const pulled = req.read();
          if (pulled) cp.execFileSync(pulled.toString());
        });
        process.stdin.on('data', (buf) => {
          cp.exec(buf.toString());
        });
      `;
      const tr = await api.analyze({ 'app.js': code }, { platform: 'node', z3: false });
      assertEqual(tr.partial, false, 'HTTP & stdin stream analysis must converge cleanly');
      const flows = api.query.taintFlows(tr);
      assert(flows.some(f => f.sink.kind === 'command' && f.sink.location.line === 8 && hasLabel(f, 'network')),
        'req.on("data") -> body -> execSync must carry network taint');
      assert(flows.some(f => f.sink.kind === 'command' && f.sink.location.line === 11 && hasLabel(f, 'network')),
        'req.read() -> execFileSync must carry network taint');
      assert(flows.some(f => f.sink.kind === 'command' && f.sink.location.line === 14 && hasLabel(f, 'stdin')),
        'process.stdin.on("data") -> exec must preserve receiver stdin taint');
      const netFlow = flows.find(f => f.sink.location.line === 8 && hasLabel(f, 'network'));
      assert(netFlow && netFlow.valueFormula && /NodeIncomingMessage\.data/.test(netFlow.valueFormula.expr),
        'req.on("data") must attach a symbolic formula: ' + JSON.stringify(netFlow && netFlow.valueFormula));
    },
  },
  {
    name: 'node platform: http.createServer JSON.parse into guarded vs unguarded recursive deep-merge converges cleanly',
    async fn() {
      const mkApp = (guarded) => `
        const http = require('node:http');
        const cp = require('node:child_process');
        function isObj(v) {
          return v !== null && typeof v === 'object' && !Array.isArray(v);
        }
        function deepMerge(target, src) {
          for (var k in src) {
            if (!Object.prototype.hasOwnProperty.call(src, k)) continue;
            ${guarded ? "if (k === '__proto__' || k === 'constructor' || k === 'prototype') continue;" : ''}
            if (isObj(target[k]) && isObj(src[k])) {
              deepMerge(target[k], src[k]);
            } else {
              target[k] = src[k];
            }
          }
          return target;
        }
        http.createServer((req, res) => {
          let raw = '';
          req.on('data', (c) => { raw += c; });
          req.on('end', () => {
            deepMerge({}, JSON.parse(raw));
            const clean = {};
            if (clean.shellCmd) cp.execSync(clean.shellCmd);
          });
        });
      `;
      const trSafe = await api.analyze({ 'app.js': mkApp(true) }, { platform: 'node', z3: false });
      assertEqual(trSafe.partial, false, 'guarded HTTP JSON.parse deepMerge must converge cleanly');
      assertEqual(trSafe.taintFlows.length, 0, 'guarded HTTP deepMerge must not pollute Object.prototype');

      const trVuln = await api.analyze({ 'app.js': mkApp(false) }, { platform: 'node', z3: false });
      assertEqual(trVuln.partial, false, 'unguarded HTTP JSON.parse deepMerge must converge cleanly');
      assert(trVuln.taintFlows.some(f => f.sink.kind === 'command'),
        'unguarded HTTP deepMerge must detect prototype-pollution flow to execSync');
    },
  },
  {
    name: 'node platform: EventEmitter.prototype.emit and util.inherits(Sub, Stream) propagate receiver, typed args, and taint with instance isolation',
    async fn() {
      const code = `
        const EventEmitter = require('events');
        const Stream = require('stream');
        const util = require('util');
        const http = require('http');

        function CustomStream(req) { this.req = req; }
        util.inherits(CustomStream, Stream);
        CustomStream.prototype.dispatch = function(res) {
          this.emit('redirect', res, this.req.url);
        };

        http.createServer((req, res) => {
          const s = new CustomStream(req);
          s.on('redirect', function(r, loc) {
            r.setHeader('Content-Type', 'text/html');
            r.end('<a href="' + loc + '">go</a>');
          });
          s.dispatch(res);

          // Separate emitter instance must not receive s's tainted payload.
          const other = new EventEmitter();
          other.on('redirect', function(r, loc) {
            r.setHeader('Content-Type', 'text/html');
            r.end('<a href="' + loc + '">other</a>');
          });
          other.emit('redirect', res, '/static/home');
        });
      `;
      const tr = await api.analyze({ 'app.js': code }, { platform: 'node', z3: false });
      assertEqual(tr.partial, false, 'EventEmitter / util.inherits analysis must converge cleanly');
      const flows = api.query.taintFlows(tr);
      assertEqual(flows.length, 1, 'expected exactly 1 tainted flow on s (not isolated clean emitter other), got ' + flows.length);
      assertEqual(flows[0].sink.kind, 'html');
      assertEqual(flows[0].sink.prop, 'end.arg0');
      assertEqual(flows[0].sink.targetType, 'NodeServerResponse');
    },
  },
];

module.exports = { tests };

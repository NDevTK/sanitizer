// node-ssr-ssrf-and-path-containment.test.js — behavioral tests for Wave 8V-a:
//   1. Node.js SSR HTML attribute context (`tagMap` / `attrSinks` in NODE_TYPE_DB
//      without exposing browser DOM globals in `roots`)
//   2. Node.js SSRF origin requirement (`exploit: 'ssrf'` -> `C_ORIGIN` on
//      `http`/`https` `request`/`get`, while keeping fixed-origin URLs safe)
//   3. `Buffer.alloc(size, fill)` and `Buffer.prototype.fill(val)` taint transfer
//   4. POSIX root-clamped path containment (`path.posix.normalize('/' + noBs)`
//      + `path.join(safeNonRootBase, ...)` + `split('/')` / `join('/')` +
//      1-arg `path.basename` / `path.dirname`), plus adversarial bypass controls

'use strict';

const api = require('../index.js');
const { assertEqual } = require('./run.js');

const tests = [
  {
    name: 'Node SSR: HTML5 attribute context flags HTML-escaped taint in href/src/on* while clearing text content and keeping browser globals absent',
    async fn() {
      const esc = "const e = req.url.replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/\"/g,'&quot;').replace(/'/g,'&#39;');";
      const vulnHref = await api.analyze(
        `const http = require('http'); http.createServer((req, res) => { ${esc} res.end('<a href="' + e + '">go</a>'); });`,
        { platform: 'node' }
      );
      assertEqual(vulnHref.partial, false, 'vulnHref should converge cleanly');
      assertEqual(vulnHref.taintFlows.length, 1, 'HTML-escaped taint in <a href> must still be flagged as javascript: XSS');

      const vulnScript = await api.analyze(
        `const http = require('http'); http.createServer((req, res) => { ${esc} res.end('<script src="' + e + '"></script>'); });`,
        { platform: 'node' }
      );
      assertEqual(vulnScript.partial, false, 'vulnScript should converge cleanly');
      assertEqual(vulnScript.taintFlows.length, 1, 'HTML-escaped taint in <script src> must be flagged');

      const safeText = await api.analyze(
        `const http = require('http'); http.createServer((req, res) => { ${esc} res.end('<p>' + e + '</p>'); });`,
        { platform: 'node' }
      );
      assertEqual(safeText.partial, false, 'safeText should converge cleanly');
      assertEqual(safeText.taintFlows.length, 0, 'HTML-escaped taint in HTML text data must be safe');

      // Browser globals (`window`, `document`) must NOT leak into Node roots.
      const noBrowserRoots = await api.analyze(
        `const fs = require('fs'); if (typeof document !== 'undefined') fs.readFileSync(process.argv[2]);`,
        { platform: 'node' }
      );
      assertEqual(noBrowserRoots.partial, false, 'noBrowserRoots should converge cleanly');
      assertEqual(noBrowserRoots.taintFlows.length, 0, 'document must remain undefined in Node platform');
    },
  },
  {
    name: 'Node SSRF: http/https request and get require origin containment (C_ORIGIN) while allowing fixed-origin paths',
    async fn() {
      const vulnHost = await api.analyze(
        `const http = require('http'); http.get('http://' + process.argv[2] + '/admin');`,
        { platform: 'node' }
      );
      assertEqual(vulnHost.partial, false, 'vulnHost should converge cleanly');
      assertEqual(vulnHost.taintFlows.length, 1, 'attacker-controlled hostname in http.get must be flagged as SSRF');

      const vulnHttps = await api.analyze(
        `const https = require('https'); https.request('https://' + process.argv[2] + '/secret');`,
        { platform: 'node' }
      );
      assertEqual(vulnHttps.partial, false, 'vulnHttps should converge cleanly');
      assertEqual(vulnHttps.taintFlows.length, 1, 'attacker-controlled hostname in https.request must be flagged as SSRF');

      const safeFixedOrigin = await api.analyze(
        `const https = require('https'); https.get('https://api.trusted.example/items/' + encodeURIComponent(process.argv[2]));`,
        { platform: 'node' }
      );
      assertEqual(safeFixedOrigin.partial, false, 'safeFixedOrigin should converge cleanly');
      assertEqual(safeFixedOrigin.taintFlows.length, 0, 'fixed-origin URL with encoded path parameter must not trigger SSRF');
    },
  },
  {
    name: 'Node Buffer.alloc(size, fill) and Buffer.prototype.fill propagate taint labels',
    async fn() {
      const allocTaint = await api.analyze(
        `const fs = require('fs'); const s = process.argv[2]; const b = Buffer.alloc(s.length, s, 'utf8'); fs.readFileSync(b.toString('utf8'));`,
        { platform: 'node' }
      );
      assertEqual(allocTaint.partial, false, 'allocTaint should converge cleanly');
      assertEqual(allocTaint.taintFlows.length, 1, 'Buffer.alloc(len, taintedFill) must preserve taint through toString');

      const fillTaint = await api.analyze(
        `const fs = require('fs'); const b = Buffer.alloc(16).fill(process.argv[2]); fs.readFileSync(b.toString('utf8'));`,
        { platform: 'node' }
      );
      assertEqual(fillTaint.partial, false, 'fillTaint should converge cleanly');
      assertEqual(fillTaint.taintFlows.length, 1, 'Buffer.prototype.fill(taint) must taint the returned buffer');
    },
  },
  {
    name: 'Node POSIX root-clamped normalization, relative join/split/rejoin, and 1-arg basename/dirname preserve containment',
    async fn() {
      const safeCanonical = await api.analyze(`
        const fs = require('fs');
        const path = require('path');
        const raw = process.argv[2];
        const clamped = path.posix.normalize('/' + raw.split('\\\\').join('/'));
        const rel = path.join('.', clamped);
        const parts = rel.split('/');
        const rejoined = parts.slice(0).join('/');
        fs.writeFileSync(path.join('/tmp/extract', rejoined), 'ok');
        fs.writeFileSync(path.join('/tmp/extract', path.basename(rel)), 'ok');
        fs.writeFileSync(path.join('/tmp/extract', path.dirname(rel)), 'ok');
      `, { platform: 'node' });
      assertEqual(safeCanonical.partial, false, 'safeCanonical should converge cleanly');
      assertEqual(safeCanonical.taintFlows.length, 0, 'root-clamped POSIX normalize + relative join + split/join + basename/dirname must be safe');
    },
  },
  {
    name: 'Node path containment negative controls: unanchored normalize, resolve(), root join(), raw basename, suffix basename, and abs dirname all flag',
    async fn() {
      const badCases = [
        ['unanchored-normalize', "const fs=require('fs'), p=require('path'); fs.writeFileSync(p.join('.', p.posix.normalize(process.argv[2].split('\\\\').join('/'))), 'x');"],
        ['missing-backslash-strip', "const fs=require('fs'), p=require('path'); fs.writeFileSync(p.join('.', p.posix.normalize('/' + process.argv[2])), 'x');"],
        ['resolve-overrides-base', "const fs=require('fs'), p=require('path'); const s=p.posix.normalize('/'+process.argv[2].split('\\\\').join('/')); fs.writeFileSync(p.resolve('/tmp/base', s), 'x');"],
        ['join-with-root-base', "const fs=require('fs'), p=require('path'); const s=p.posix.normalize('/'+process.argv[2].split('\\\\').join('/')); fs.writeFileSync(p.join('/', s), 'x');"],
        ['raw-basename-dotdot', "const fs=require('fs'), p=require('path'); fs.writeFileSync(p.join('/tmp/base', p.basename(process.argv[2])), 'x');"],
        ['basename-with-suffix', "const fs=require('fs'), p=require('path'); const c=p.join('.', p.posix.normalize('/'+process.argv[2].split('\\\\').join('/'))); fs.writeFileSync(p.join('/tmp/base', p.basename(c, 'foo')), 'x');"],
        ['dirname-on-abs-cpath', "const fs=require('fs'), p=require('path'); const x=p.resolve('/tmp/base', process.argv[2]); if (x.startsWith('/tmp/base/')) fs.writeFileSync(p.dirname(x), 'x');"],
      ];
      for (const [label, code] of badCases) {
        const res = await api.analyze(code, { platform: 'node' });
        assertEqual(res.partial, false, label + ' should converge cleanly');
        assertEqual(res.taintFlows.length >= 1, true, label + ' must still report path traversal');
      }
    },
  },
];

module.exports = { tests };

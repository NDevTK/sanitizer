// node-path-containment.test.js — behavioral tests for Wave 8S:
//   1. Pure JS Node.js `path.posix` concrete folding (`resolve`, `join`,
//      `normalize`, `dirname`, `basename`, `extname`, `isAbsolute`) +
//      `path.sep` / `path.delimiter` / `path.win32.sep` / `path.win32.delimiter`
//   2. POSIX path canonicalization (`T_PATH_CANON`) + directory prefix
//      containment theorem (`C_PATH`) via `startsWith` and `indexOf(...) === 0`
//   3. Soundness guards: sibling-dir bypass, root-slash bypass, unnormalized
//      concat bypass, mixed disjunct, decode-after-check, post-check concat /
//      slice / replace / toLowerCase, non-zero `fromIndex`, and `path.win32`

'use strict';

const nodePathPosix = require('path').posix;
const api = require('../index.js');
const { assertEqual } = require('./run.js');

const tests = [
  {
    name: 'Node path.posix concrete folding matches Node.js path.posix and folds path.sep / win32.sep',
    async fn() {
      const code = `
        const path = require('path');
        const winPath = require('path/win32');
        const fs = require('fs');
        const u = process.argv[2];
        const checks = [
          path.sep === '/',
          path.delimiter === ':',
          path.win32.sep === '\\\\',
          path.win32.delimiter === ';',
          winPath.sep === '\\\\',
          path.resolve('/srv/public', 'a/../b/') === ${JSON.stringify(nodePathPosix.resolve('/srv/public', 'a/../b/'))},
          path.resolve('/srv/public', '/etc/passwd') === ${JSON.stringify(nodePathPosix.resolve('/srv/public', '/etc/passwd'))},
          path.resolve('/srv/public', '../../') === ${JSON.stringify(nodePathPosix.resolve('/srv/public', '../../'))},
          path.join('/srv', 'public', '../x', 'y/') === ${JSON.stringify(nodePathPosix.join('/srv', 'public', '../x', 'y/'))},
          path.join() === ${JSON.stringify(nodePathPosix.join())},
          path.normalize('/a/b/../c/') === ${JSON.stringify(nodePathPosix.normalize('/a/b/../c/'))},
          path.normalize('a/..') === ${JSON.stringify(nodePathPosix.normalize('a/..'))},
          path.normalize('a/../') === ${JSON.stringify(nodePathPosix.normalize('a/../'))},
          path.normalize('') === ${JSON.stringify(nodePathPosix.normalize(''))},
          path.dirname('/a/b/c') === ${JSON.stringify(nodePathPosix.dirname('/a/b/c'))},
          path.dirname('//a//b') === ${JSON.stringify(nodePathPosix.dirname('//a//b'))},
          path.dirname('/a') === ${JSON.stringify(nodePathPosix.dirname('/a'))},
          path.basename('/a/b/file.js', '.js') === ${JSON.stringify(nodePathPosix.basename('/a/b/file.js', '.js'))},
          path.basename('/a/b.js/', '.js') === ${JSON.stringify(nodePathPosix.basename('/a/b.js/', '.js'))},
          path.basename('.js', '.js') === ${JSON.stringify(nodePathPosix.basename('.js', '.js'))},
          path.extname('/a/file.tar.gz') === ${JSON.stringify(nodePathPosix.extname('/a/file.tar.gz'))},
          path.extname('.bashrc') === ${JSON.stringify(nodePathPosix.extname('.bashrc'))},
          path.extname('a/..') === ${JSON.stringify(nodePathPosix.extname('a/..'))},
          path.isAbsolute('/srv/public') === true,
          path.isAbsolute('srv/public') === false,
        ];
        for (let i = 0; i < checks.length; i++) {
          if (!checks[i]) fs.readFileSync(u);
        }
      `;
      const trace = await api.analyze(code, { platform: 'node', z3: false });
      assertEqual(trace.taintFlows.length, 0, 'every concrete path.posix fold must match Node.js path.posix');
    },
  },
  {
    name: 'relative path.resolve("public") does not assume process.cwd()',
    async fn() {
      const code = `
        const path = require('path');
        const fs = require('fs');
        const u = process.argv[2];
        const dir = path.resolve('public');
        if (dir === '/public') fs.readFileSync(u);
      `;
      const trace = await api.analyze(code, { platform: 'node', z3: false });
      assertEqual(trace.taintFlows.length, 1, 'relative path.resolve must remain symbolic (depends on cwd)');
    },
  },
  {
    name: 'path.resolve + startsWith(dir + path.sep) proves C_PATH containment (direct and destructured)',
    async fn() {
      const code = `
        const { resolve, sep } = require('path');
        const fs = require('fs');
        const dir = resolve('/srv/public');
        const rel = process.argv[2];
        const abs = resolve(dir, rel);
        if (abs.startsWith(dir + sep)) {
          fs.readFileSync(abs);
        }
      `;
      const trace = await api.analyze(code, { platform: 'node', z3: false });
      assertEqual(trace.taintFlows.length, 0, 'canonicalized path passing startsWith(dir + sep) must be safe');
    },
  },
  {
    name: 'path.normalize(path.join) + indexOf(dir + "/") === 0 and negated early-return guards prove C_PATH',
    async fn() {
      const code = `
        const path = require('path');
        const fs = require('fs');
        const dir = path.resolve('/srv/public');
        function serveA(rel) {
          const abs = path.normalize(path.join(dir, rel));
          if (abs.indexOf(dir + '/') === 0) fs.readFileSync(abs);
        }
        function serveB(rel) {
          const abs = path.resolve(dir, rel);
          if (!abs.startsWith(dir + path.sep)) return;
          fs.readFileSync(abs);
        }
        function serveC(rel) {
          const abs = path.resolve(dir, rel);
          if (abs.indexOf(dir + '/') !== 0) return;
          fs.readFileSync(abs);
        }
        function serveD(rel, flag) {
          const abs = flag ? '/srv/public/index.html' : path.resolve(dir, rel);
          if (abs.startsWith(dir + '/')) fs.readFileSync(abs);
        }
        const u = process.argv[2];
        serveA(u);
        serveB(u);
        serveC(u);
        serveD(u, !!process.env.USE_DEFAULT);
      `;
      const trace = await api.analyze(code, { platform: 'node', z3: false });
      assertEqual(trace.taintFlows.length, 0, 'all four canonicalized prefix-containment guards must report 0 flows');
    },
  },
  {
    name: 'sibling-directory bypass (missing trailing slash) is still flagged as path traversal',
    async fn() {
      const code = `
        const path = require('path');
        const fs = require('fs');
        const dir = path.resolve('/srv/public');
        const abs = path.resolve(dir, process.argv[2]);
        // Vulnerable to /srv/public-secret/key!
        if (abs.startsWith(dir)) {
          fs.readFileSync(abs);
        }
      `;
      const trace = await api.analyze(code, { platform: 'node', z3: false });
      assertEqual(trace.taintFlows.length, 1, 'startsWith(dir) without trailing slash must remain flagged');
    },
  },
  {
    name: 'root-slash bypass startsWith("/") and non-canonical prefix are still flagged',
    async fn() {
      const rootBypass = `
        const path = require('path');
        const fs = require('fs');
        const abs = path.resolve('/srv/public', process.argv[2]);
        if (abs.startsWith('/')) fs.readFileSync(abs);
      `;
      const dotBypass = `
        const path = require('path');
        const fs = require('fs');
        const abs = path.resolve('/srv/public', process.argv[2]);
        if (abs.startsWith('/srv/../')) fs.readFileSync(abs);
      `;
      const t1 = await api.analyze(rootBypass, { platform: 'node', z3: false });
      const t2 = await api.analyze(dotBypass, { platform: 'node', z3: false });
      assertEqual(t1.taintFlows.length, 1, 'startsWith("/") must never grant C_PATH');
      assertEqual(t2.taintFlows.length, 1, 'prefix containing ".." must never grant C_PATH');
    },
  },
  {
    name: 'unnormalized string concat and mixed disjunct bypasses remain flagged',
    async fn() {
      const unnorm = `
        const fs = require('fs');
        const p = '/srv/public/' + process.argv[2];
        if (p.startsWith('/srv/public/')) fs.readFileSync(p);
      `;
      const mixed = `
        const path = require('path');
        const fs = require('fs');
        const u = process.argv[2];
        const p = process.env.FAST ? ('/srv/public/' + u) : path.resolve('/srv/public', u);
        if (p.startsWith('/srv/public/')) fs.readFileSync(p);
      `;
      const t1 = await api.analyze(unnorm, { platform: 'node', z3: false });
      const t2 = await api.analyze(mixed, { platform: 'node', z3: false });
      assertEqual(t1.taintFlows.length, 1, 'unnormalized concat must remain flagged');
      assertEqual(t2.taintFlows.length, 1, 'mixed canonical/unnormalized disjunct must remain flagged');
    },
  },
  {
    name: 'post-check decodeURIComponent, concat, slice, replace, and toLowerCase invalidate prefix-derived C_PATH',
    async fn() {
      const cases = [
        {
          label: 'decodeURIComponent after check',
          body: 'fs.readFileSync(decodeURIComponent(abs));',
        },
        {
          label: 'traversal concat after check',
          body: 'fs.readFileSync(abs + "/../../etc/passwd");',
        },
        {
          label: 'slice after check',
          body: 'fs.readFileSync(abs.slice(4));',
        },
        {
          label: 'replace after check',
          body: 'fs.readFileSync(abs.replace("public", "private"));',
        },
        {
          label: 'toLowerCase after check',
          body: 'fs.readFileSync(abs.toLowerCase());',
        },
        {
          label: 'prepend traversal after check',
          body: 'fs.readFileSync("../" + abs);',
        },
      ];
      for (const tc of cases) {
        const code = `
          const path = require('path');
          const fs = require('fs');
          const dir = path.resolve('/srv/Public');
          const abs = path.resolve(dir, process.argv[2]);
          if (abs.startsWith(dir + '/')) {
            ${tc.body}
          }
        `;
        const trace = await api.analyze(code, { platform: 'node', z3: false });
        assertEqual(trace.taintFlows.length, 1, tc.label + ' must invalidate prefix-derived C_PATH');
      }
      const benignSuffixCode = `
        const path = require('path');
        const fs = require('fs');
        const dir = path.resolve('/srv/public');
        const abs = path.resolve(dir, process.argv[2]);
        if (abs.startsWith(dir + '/')) {
          fs.readFileSync(abs + '.gz');
          fs.readFileSync(abs + '/index.html');
        }
      `;
      const benignTrace = await api.analyze(benignSuffixCode, { platform: 'node', z3: false });
      assertEqual(benignTrace.taintFlows.length, 0, 'benign literal suffixes (.gz, /index.html) must preserve C_PATH');
    },
  },
  {
    name: 'path.win32 and indexOf with non-zero fromIndex do not grant POSIX C_PATH',
    async fn() {
      const winCode = `
        const path = require('path/win32');
        const fs = require('fs');
        const abs = path.resolve('/srv/public', process.argv[2]);
        if (abs.startsWith('/srv/public/')) fs.readFileSync(abs);
      `;
      const nonZeroIdx = `
        const path = require('path');
        const fs = require('fs');
        const abs = path.resolve('/srv/public', process.argv[2]);
        if (abs.indexOf('/srv/public/', 1) === 0) fs.readFileSync(abs);
      `;
      const t1 = await api.analyze(winCode, { platform: 'node', z3: false });
      const t2 = await api.analyze(nonZeroIdx, { platform: 'node', z3: false });
      assertEqual(t1.taintFlows.length, 1, 'path.win32 must not grant POSIX T_PATH_CANON / C_PATH');
      assertEqual(t2.taintFlows.length, 1, 'indexOf with non-zero fromIndex must not grant C_PATH');
    },
  },
];

module.exports = { tests };

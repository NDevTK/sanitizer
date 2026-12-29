// escape-replace-and-node-path.test.js — focused behavioral tests for Wave 8N:
//   1. ECMA-262 Annex B §B.2.1.1 escape() & §B.2.1.2 unescape() concrete folding,
//      taint propagation, @escape sanitizer facts, Symbol TypeError, non-string coercion
//   2. String.prototype.replace clean non-global literal replacement fact preservation
//      (preserves character exclusions while soundly dropping path-seg and !__proto__
//      on empty-string deletion)
//   3. String.prototype.replace anchored ^C+ / ^C* prefix advancement & disjoint
//      leading character-class strPattern.prefix preservation (including /u surrogate
//      boundary soundness and full-prefix match bailout)
//   4. ECMA-262 §22.1.3.28 / §22.1.3.32 String.prototype.toString() / valueOf()
//      preserving abstract String strPattern / formula / sanitizer facts
//   5. Node.js path.join / path.resolve safe-segment fact propagation vs soundness
//      under mixed tainted args or incomplete sanitization

'use strict';

const api = require('../index.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'escape() and unescape() fold concrete strings and raise zero opaque-call assumptions',
    async fn() {
      const code = `
        var e = escape('<script>a b</script>');
        var u = unescape('%3Cscript%3Ea%20b%3C/script%3E');
        if (e !== '%3Cscript%3Ea%20b%3C/script%3E') {
          document.body.innerHTML = location.hash;
        }
        if (u !== '<script>a b</script>') {
          document.body.innerHTML = location.search;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      const opaque = trace.assumptions.filter(a => a.reason === 'opaque-call');
      assertEqual(opaque.length, 0, 'escape/unescape must not raise opaque-call assumptions');
      assertEqual(trace.taintFlows.length, 0, 'concrete escape/unescape equality guards must eliminate dead sinks');
    },
  },
  {
    name: 'escape() sanitizes HTML/URL taint while unescape() preserves taint without sanitizer facts',
    async fn() {
      const safeCode = `
        var s = escape(location.hash.slice(1));
        document.body.innerHTML = '<span>' + s + '</span>';
      `;
      const safeTrace = await api.analyze(safeCode, { z3: false });
      assertEqual(safeTrace.taintFlows.length, 0, 'escape() must sanitize HTML text context');

      const unsafeCode = `
        var s = unescape(escape(location.hash.slice(1)));
        document.body.innerHTML = '<span>' + s + '</span>';
      `;
      const unsafeTrace = await api.analyze(unsafeCode, { z3: false });
      assertEqual(unsafeTrace.taintFlows.length, 1, 'unescape() must undo prior escaping and flag HTML sink');
    },
  },
  {
    name: 'escape() and unescape() throw TypeError on Symbol arguments per ToString',
    async fn() {
      const code = `
        var reachedAfter = false;
        try {
          unescape(Symbol('x'));
          reachedAfter = true;
        } catch (e) {
          // expected TypeError
        }
        if (reachedAfter) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'unescape(Symbol()) must throw TypeError before reaching sink');
    },
  },
  {
    name: 'escape() and unescape() work in Node platform with zero opaque calls',
    async fn() {
      const code = `
        const http = require('http');
        http.createServer((req, res) => {
          const decoded = unescape(req.url);
          res.end(decoded);
        });
      `;
      const trace = await api.analyze(code, { platform: 'node', z3: false });
      const opaque = trace.assumptions.filter(a => a.reason === 'opaque-call');
      assertEqual(opaque.length, 0, 'Node global unescape must not raise opaque-call');
      assertEqual(trace.taintFlows.length, 1, 'unescape(req.url) must propagate taint to res.end');
    },
  },
  {
    name: 'non-global clean literal replace preserves prior character exclusions (e.g. trailing dot/space strip)',
    async fn() {
      const code = `
        var raw = location.hash.slice(1);
        var clean = raw
          .replace(/[\\/\\?<>\\\\:\\*\\|"]/g, '')
          .replace(/[\\. ]+$/, '');
        document.body.innerHTML = '<b>' + clean + '</b>';
        location.href = clean;
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'trailing non-global replace with "" must preserve !<, !>, !", !:, !/, !\\');
    },
  },
  {
    name: 'non-global empty-string replace soundly drops path-seg and !__proto__ (deletion can synthesize ".." or "__proto__")',
    async fn() {
      const pathCode = `
        const fs = require('fs');
        const path = require('path');
        const x = process.argv[2];
        if (/^[a-z0-9._-]+$/.test(x) && x !== '.' && x !== '..' && !x.includes('..')) {
          const y = x.replace(/x/, '');
          fs.readFileSync(path.join('/uploads', y));
        }
      `;
      const pathTrace = await api.analyze(pathCode, { platform: 'node', z3: false });
      assert(pathTrace.taintFlows.length >= 1, 'empty-string deletion on a path-seg can turn ".x." into ".." and must still flag path sink');

      const protoCode = `
        const cp = require('node:child_process');
        const k = process.argv[2];
        if (k !== '__proto__' && k !== 'constructor' && k !== 'prototype') {
          const k2 = k.replace(/X/, '');
          const o = {};
          o[k2].cmd = process.argv[3];
        }
        const fresh = {};
        if (fresh.cmd) cp.execSync(fresh.cmd);
      `;
      const protoTrace = await api.analyze(protoCode, { platform: 'node', z3: false });
      assert(protoTrace.taintFlows.length >= 1, 'empty-string deletion can turn "__proXto__" into "__proto__" and must still flag');
    },
  },
  {
    name: 'anchored ^C+ replace advances strPattern.prefix when a stop character lies inside the prefix',
    async fn() {
      const code = `
        var s = '\\x01javascript:alert(' + location.hash.slice(1);
        var stripped = s.replace(/^[\\x00-\\x20]+/, '');
        var unchanged = s.replace(/^[ ]+/, '');
        if (/^javascript:/i.test(stripped)) {
          document.body.innerHTML = location.hash;
        }
        if (/^\\x01/.test(stripped)) {
          document.body.innerHTML = location.search;
        }
        if (/^javascript:/i.test(unchanged)) {
          document.body.innerHTML = document.cookie;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 1, 'only /^javascript:/i on stripped must be reachable');
      assertEqual(
        trace.taintFlows[0].sink.location.line, 6,
        'reachable sink must be line 6 (the /^javascript:/i branch on stripped)'
      );
    },
  },
  {
    name: 'anchored ^C+ replace bails soundly when the entire static prefix matches C or ends in a /u lone high surrogate',
    async fn() {
      const fullPrefixCode = `
        var s = '   ' + location.hash.slice(1);
        var r = s.replace(/^ +/, '');
        if (r.startsWith('http:')) {
          document.body.innerHTML = location.hash;
        }
      `;
      const t1 = await api.analyze(fullPrefixCode, { z3: false });
      assertEqual(t1.taintFlows.length, 1, 'when full prefix matches ^ +, unknown tail may start with "http:" and must stay reachable');

      const surrogateCode = `
        var s = '\\uD83D' + location.hash.slice(1);
        var r = s.replace(/^[\\u{1F600}]+/u, 'X');
        if (r.startsWith('X')) {
          document.body.innerHTML = location.hash;
        }
      `;
      const t2 = await api.analyze(surrogateCode, { z3: false });
      assertEqual(t2.taintFlows.length, 1, 'trailing high surrogate in /u mode may pair with low surrogate \\uDE00 in tail');
    },
  },
  {
    name: 'disjoint leading character-class replace preserves strPattern.prefix (e.g. /[\\n\\r\\t]/g)',
    async fn() {
      const code = `
        var s = 'https://trusted.example/' + location.hash.slice(1);
        var cleaned = s.replace(/[\\n\\r\\t]/g, '');
        if (!cleaned.startsWith('https://trusted.example/')) {
          document.body.innerHTML = location.hash;
        }
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'removing [\\n\\r\\t] cannot alter "https://trusted.example/" prefix');
    },
  },
  {
    name: 'String.prototype.toString() and valueOf() preserve strPattern and sanitizer facts',
    async fn() {
      const code = `
        var s = ('https://trusted.example/' + location.hash.slice(1)).toString().valueOf();
        if (!s.startsWith('https://trusted.example/')) {
          document.body.innerHTML = location.hash;
        }
        var esc = encodeURIComponent(location.hash.slice(1)).toString().valueOf();
        document.body.innerHTML = '<b>' + esc + '</b>';
      `;
      const trace = await api.analyze(code, { z3: false });
      assertEqual(trace.taintFlows.length, 0, 'toString()/valueOf() on String must preserve strPattern and sanitizer facts');
    },
  },
  {
    name: 'Node path.join and path.resolve propagate path safety for path-seg / numeric / shell-safe segments',
    async fn() {
      const safeCode = `
        const fs = require('fs');
        const path = require('path');
        const seg = process.argv[2];
        const id = String(parseInt(process.argv[3], 10));
        if (/^[A-Za-z0-9_-]+$/.test(seg)) {
          fs.readFileSync(path.join('/uploads', seg));
          fs.readFileSync(path.resolve('/uploads', seg, id + '.txt'));
        }
      `;
      const safeTrace = await api.analyze(safeCode, { platform: 'node', z3: false });
      assertEqual(safeTrace.taintFlows.length, 0, 'path.join/resolve with validated path-seg and numeric segments must be safe');
    },
  },
  {
    name: 'Node path.join and path.resolve still flag unsanitized, mixed-taint, or slash-only-stripped arguments',
    async fn() {
      for (const [label, code] of [
        ['raw', `const fs = require('fs'), path = require('path'); fs.readFileSync(path.join('/uploads', process.argv[2]));`],
        ['mixed', `const fs = require('fs'), path = require('path'); const a = process.argv[2], b = process.argv[3]; if (/^[A-Za-z0-9_-]+$/.test(b)) fs.readFileSync(path.resolve('/uploads', a, b));`],
        ['slash-only', `const fs = require('fs'), path = require('path'); const x = process.argv[2].replace(/[\\/\\\\]/g, ''); fs.readFileSync(path.join('/uploads', x));`],
      ]) {
        const trace = await api.analyze(code, { platform: 'node', z3: false });
        assertEqual(trace.taintFlows.length, 1, 'path.join/resolve (' + label + ') must report path traversal flow');
      }
    },
  },
];

module.exports = { tests };

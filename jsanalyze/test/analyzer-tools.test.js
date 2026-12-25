// test/analyzer-tools.test.js — unit tests for /analyzer/ built-in code
// beautifier (analyzer/format.js) and GitHub / ZIP / Git unified patch loader
// (analyzer/git-loader.js).

'use strict';

const fs = require('fs');
const path = require('path');
const zlib = require('zlib');
const os = require('os');
const cp = require('child_process');
const { assert, assertEqual } = require('./run.js');
const { parse } = require('../src/index.js');
const SanFormat = require('../../analyzer/format.js');
const SanGit = require('../../analyzer/git-loader.js');

const REPO_ROOT = path.resolve(__dirname, '..', '..');

// Minimal CRC-32 helper for constructing valid PKZIP archives in tests.
const CRC_TABLE = new Uint32Array(256);
for (let n = 0; n < 256; n++) {
  let c = n;
  for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
  CRC_TABLE[n] = c >>> 0;
}
function crc32(buf) {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function makeZipBuffer(entries) {
  const localParts = [];
  const cdParts = [];
  let offset = 0;
  for (const ent of entries) {
    const nameBuf = Buffer.from(ent.name, 'utf8');
    const raw = Buffer.isBuffer(ent.data) ? ent.data : Buffer.from(String(ent.data || ''), 'utf8');
    const method = ent.method === 0 ? 0 : 8;
    const comp = method === 0 ? raw : zlib.deflateRawSync(raw);
    const crc = crc32(raw);

    const lh = Buffer.alloc(30);
    lh.writeUInt32LE(0x04034b50, 0);
    lh.writeUInt16LE(20, 4);
    lh.writeUInt16LE(0, 6);
    lh.writeUInt16LE(method, 8);
    lh.writeUInt32LE(crc, 14);
    lh.writeUInt32LE(comp.length, 18);
    lh.writeUInt32LE(raw.length, 22);
    lh.writeUInt16LE(nameBuf.length, 26);
    lh.writeUInt16LE(0, 28);
    localParts.push(lh, nameBuf, comp);

    const cd = Buffer.alloc(46);
    cd.writeUInt32LE(0x02014b50, 0);
    cd.writeUInt16LE(20, 4);
    cd.writeUInt16LE(20, 6);
    cd.writeUInt16LE(0, 8);
    cd.writeUInt16LE(method, 10);
    cd.writeUInt32LE(crc, 16);
    cd.writeUInt32LE(comp.length, 20);
    cd.writeUInt32LE(raw.length, 24);
    cd.writeUInt16LE(nameBuf.length, 28);
    cd.writeUInt16LE(0, 30);
    cd.writeUInt16LE(0, 32);
    cd.writeUInt32LE(offset, 42);
    cdParts.push(cd, nameBuf);
    offset += lh.length + nameBuf.length + comp.length;
  }
  const cdBuf = Buffer.concat(cdParts);
  const eocd = Buffer.alloc(22);
  eocd.writeUInt32LE(0x06054b50, 0);
  eocd.writeUInt16LE(entries.length, 8);
  eocd.writeUInt16LE(entries.length, 10);
  eocd.writeUInt32LE(cdBuf.length, 12);
  eocd.writeUInt32LE(offset, 16);
  return Buffer.concat([...localParts, cdBuf, eocd]);
}

const tests = [
  {
    name: 'SanFormat: formats tricky JS constructs (regex vs division, templates, ASI, optional chaining, for-headers) into parse-valid JS',
    fn() {
      const tricky = [
        'function f(a,b){if(a)/foo\\/bar/g.test(b);const c=a/2/b;return',
        '  `${a+1}-${`nested:${b?.x?1:2}`}`;',
        '}',
        'for(let i=0;i<10;i++){if(i%2===0)continue;switch(i){case 1:break;default:console.log(i);}}',
        'class C{#x=1n;get v(){return this.#x;}}',
        '// trailing comment',
        '/* block comment */ const z=a?.b??3;',
      ].join('\n');
      const formatted = SanFormat.formatJs(tricky);
      assert(formatted.includes('/foo\\/bar/g'), 'regex literal must be preserved intact');
      assert(formatted.includes('`${a + 1}-${`nested:${b?.x ? 1 : 2}`}`') ||
        formatted.includes('`nested:'), 'nested template literal must stay intact');
      assert(formatted.includes('for (let i = 0; i < 10; i++)'), 'for header must stay on one line');
      assert(formatted.includes('return\n'), 'ASI-sensitive newline after return must be preserved');
      assert(formatted.includes('?.'), 'optional chaining token must not split');
      assert(formatted.includes('#x'), 'private field token must stay intact');
      // Must parse cleanly with jsanalyze's own ECMAScript parser.
      const ast = parse(formatted, 'tricky.js');
      assert(ast && ast.type === 'Program', 'formatted JS must parse cleanly');
    },
  },
  {
    name: 'SanFormat: formats HTML with inline JS/CSS while leaving non-JS template/data script tags untouched',
    fn() {
      const html = [
        '<!DOCTYPE html><html><head><style>body{color:#fff;margin:0}a:hover{text-decoration:underline}</style></head>',
        '<body><pre>  keep\n    indent  </pre>',
        '<script type="text/x-handlebars-template">{{#each items}}<li>{{title}}</li>{{/each}}</script>',
        '<script type="application/json">{"a":1,"b":2}</script>',
        '<script>function render(x){document.body.textContent=x;}render(location.hash);</script>',
        '</body></html>',
      ].join('');
      const out = SanFormat.formatHtml(html);
      assert(out.includes('{{#each items}}<li>{{title}}</li>{{/each}}'),
        'Handlebars template script must not be mangled by JS formatter');
      assert(out.includes('{"a":1,"b":2}'),
        'JSON script block must not be reformatted as JS');
      assert(out.includes('  keep\n    indent  '),
        '<pre> whitespace must be preserved verbatim');
      assert(out.includes('function render(x) {\n'),
        'executable inline <script> must be formatted');
      assert(out.includes('color: #fff;\n'),
        'inline <style> must be formatted');
    },
  },
  {
    name: 'SanFormat: isMinified matches minified bundles vs formatted files and formatJs parses real corpus bundle',
    fn() {
      const normalLines = [];
      for (let i = 0; i < 120; i++) normalLines.push('const formattedVariable_' + i + ' = ' + i + ';');
      normalLines.push('const longLiteral = "' + 'x'.repeat(650) + '";');
      assertEqual(SanFormat.isMinified(normalLines.join('\n')), false,
        'normal file with one long literal must not be flagged minified');

      const minified = 'function a(b,c){return b+c;}' + 'var x=1;'.repeat(40);
      assertEqual(SanFormat.isMinified(minified), true, 'single-line bundle must be flagged minified');
      const pretty = SanFormat.formatJs(minified);
      assertEqual(SanFormat.isMinified(pretty), false, 'formatted output must no longer be flagged minified');

      const jqPath = path.join(REPO_ROOT, 'jsanalyze', '.corpus', 'jquery.min.js');
      if (fs.existsSync(jqPath)) {
        const jqSrc = fs.readFileSync(jqPath, 'utf8');
        assertEqual(SanFormat.isMinified(jqSrc), true, 'jquery.min.js must be detected as minified');
        const jqFmt = SanFormat.formatJs(jqSrc);
        assertEqual(SanFormat.isMinified(jqFmt), false, 'formatted jquery.min.js must not be minified');
        const ast = parse(jqFmt, 'jquery.js');
        assert(ast && ast.type === 'Program', 'formatted jquery.min.js must parse cleanly');
      }
    },
  },
  {
    name: 'SanGit.parseGitHubInput: parses all supported URL/shorthand forms and rejects invalid inputs',
    fn() {
      const a = SanGit.parseGitHubInput('owner/repo');
      assertEqual(a.owner, 'owner');
      assertEqual(a.repo, 'repo');
      assertEqual(a.ref, null);
      assertEqual(a.subpath, '');

      const b = SanGit.parseGitHubInput('owner/repo@v2.1');
      assertEqual(b.ref, 'v2.1');

      const c = SanGit.parseGitHubInput('https://github.com/tastejs/todomvc/tree/master/examples/javascript-es5/dist');
      assertEqual(c.owner, 'tastejs');
      assertEqual(c.repo, 'todomvc');
      assertEqual(c.ref, 'master');
      assertEqual(c.subpath, 'examples/javascript-es5/dist');
      assertEqual(c.isSingleFile, false);

      const d = SanGit.parseGitHubInput('https://github.com/hakimel/reveal.js/blob/master/js/reveal.js');
      assertEqual(d.repo, 'reveal.js');
      assertEqual(d.isSingleFile, true);
      assertEqual(d.subpath, 'js/reveal.js');

      const e = SanGit.parseGitHubInput('github.com/NDevTK/sanitizer.git');
      assertEqual(e.owner, 'NDevTK');
      assertEqual(e.repo, 'sanitizer');

      assertEqual(SanGit.parseGitHubInput('https://evil.example/owner/repo'), null, 'non-GitHub host rejected');
      assertEqual(SanGit.parseGitHubInput('https://github.com/owner/repo/tree/main/../etc'), null, 'path traversal rejected');
      assertEqual(SanGit.parseGitHubInput('https://github.com/owner/repo/tree/main/%2e%2e/etc'), null, 'encoded traversal rejected');
      assertEqual(SanGit.parseGitHubInput('not-a-repo'), null, 'bare word rejected');
      assertEqual(SanGit.parseGitHubInput(''), null, 'empty rejected');
    },
  },
  {
    name: 'SanGit.extractZipBuffer: extracts Store & Deflate entries, strips wrapper root, blocks traversal and skipped dirs',
    async fn() {
      const zip = makeZipBuffer([
        { name: 'myrepo-main/index.html', data: '<!doctype html><script src="app.js"></script>', method: 8 },
        { name: 'myrepo-main/app.js', data: 'const x = location.hash;\n', method: 0 },
        { name: 'myrepo-main/styles.css', data: 'body { color: #111; }', method: 8 },
        { name: 'myrepo-main/node_modules/pkg/index.js', data: 'module.exports = 1;', method: 8 },
        { name: 'myrepo-main/tests/unit.js', data: 'assert(1);', method: 8 },
        { name: '__MACOSX/._app.js', data: 'junk', method: 0 },
        { name: 'myrepo-main/../../evil.js', data: 'alert(1)', method: 0 },
        { name: 'myrepo-main/logo.png', data: Buffer.from([137, 80, 78, 71]), method: 0 },
      ]);
      const res = await SanGit.extractZipBuffer(zip);
      assertEqual(res.extractedCount, 3, 'only index.html, app.js, styles.css should be extracted');
      assertEqual(res.files['index.html'], '<!doctype html><script src="app.js"></script>');
      assertEqual(res.files['app.js'], 'const x = location.hash;\n');
      assertEqual(res.files['styles.css'], 'body { color: #111; }');
      assertEqual(res.files['node_modules/pkg/index.js'], undefined, 'node_modules must be skipped');
      assertEqual(res.files['tests/unit.js'], undefined, 'tests/ must be skipped');
      assertEqual(res.files['evil.js'], undefined, 'traversal entry must be rejected');

      // Also ensure oversized deflate entry cancels cleanly without unhandled rejection.
      const bigZip = makeZipBuffer([
        { name: 'big/huge.js', data: 'a'.repeat(5000), method: 8 },
      ]);
      const bigRes = await SanGit.extractZipBuffer(bigZip, { maxFileBytes: 512 });
      assertEqual(bigRes.extractedCount, 0, 'oversized file must be skipped cleanly');
      assert(bigRes.skippedCount >= 1, 'skippedCount must increment for oversized entry');
    },
  },
  {
    name: 'SanGit.loadGitHubRepo: resolves default branch, filters tree, fetches raw files, and formats API errors cleanly',
    async fn() {
      const seenUrls = [];
      const mockFetch = async (url) => {
        seenUrls.push(url);
        if (url === 'https://api.github.com/repos/acme/app') {
          return { ok: true, status: 200, json: async () => ({ default_branch: 'main' }) };
        }
        if (url === 'https://api.github.com/repos/acme/app/git/trees/main?recursive=1') {
          return {
            ok: true,
            status: 200,
            json: async () => ({
              tree: [
                { type: 'blob', path: 'index.html', size: 42 },
                { type: 'blob', path: 'src/app.js', size: 30 },
                { type: 'blob', path: 'node_modules/x/index.js', size: 20 },
                { type: 'blob', path: 'README.md', size: 50 },
              ],
            }),
          };
        }
        if (url === 'https://raw.githubusercontent.com/acme/app/main/index.html') {
          return { ok: true, status: 200, text: async () => '<script src="src/app.js"></script>' };
        }
        if (url === 'https://raw.githubusercontent.com/acme/app/main/src/app.js') {
          return { ok: true, status: 200, text: async () => 'document.body.innerHTML = location.hash;' };
        }
        return { ok: false, status: 404, headers: new Map() };
      };

      const loaded = await SanGit.loadGitHubRepo('acme/app', { fetch: mockFetch });
      assertEqual(loaded.ref, 'main');
      assertEqual(Object.keys(loaded.files).sort().join(','), 'index.html,src/app.js');
      assert(loaded.files['src/app.js'].includes('innerHTML'));

      let rateErr = null;
      try {
        await SanGit.loadGitHubRepo('acme/app', {
          fetch: async () => ({
            ok: false,
            status: 403,
            headers: { get: (k) => (k === 'x-ratelimit-remaining' ? '0' : null) },
          }),
        });
      } catch (e) {
        rateErr = e.message;
      }
      assert(rateErr && rateErr.includes('rate limit'), '403 rate limit must produce friendly guidance');
    },
  },
  {
    name: 'SanGit.buildUnifiedPatch: produces git-apply-valid patches for modified, new, and EOF-newline-only changes',
    fn() {
      const orig = {
        'index.html': '<!doctype html>\n<div id="a"></div>\n<script src="app.js"></script>\n',
        'app.js': 'const q = location.hash;\ndocument.getElementById("a").innerHTML = q;\n',
        'noeof.js': 'const k = 1;',
        'same.js': 'const same = true;\n',
      };
      const converted = {
        'index.html': '<!doctype html>\n<div id="a"></div>\n<script src="app.js"></script>\n<script src="index.handlers.js"></script>\n',
        'app.js': 'const q = location.hash;\ndocument.getElementById("a").textContent = String(q);\n',
        'noeof.js': 'const k = 1;\n',
        'same.js': 'const same = true;\n',
        'index.handlers.js': '// extracted handlers\n',
      };
      const patch = SanGit.buildUnifiedPatch(orig, converted);
      assert(patch.includes('diff --git a/app.js b/app.js'), 'modified file diff header missing');
      assert(patch.includes('new file mode 100644'), 'new file mode missing');
      assert(patch.includes('diff --git a/noeof.js b/noeof.js'), 'EOF-newline-only change must emit diff');
      assert(!patch.includes('same.js'), 'unchanged file must not appear in patch');

      // Verify the generated patch applies cleanly with real `git apply`!
      const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'jsa-patch-test-'));
      try {
        for (const [k, v] of Object.entries(orig)) {
          fs.writeFileSync(path.join(tmpDir, k), v, 'utf8');
        }
        const patchFile = path.join(tmpDir, 'changes.patch');
        fs.writeFileSync(patchFile, patch, 'utf8');
        cp.execFileSync('git', ['apply', '--check', patchFile], { cwd: tmpDir });
        cp.execFileSync('git', ['apply', patchFile], { cwd: tmpDir });
        for (const [k, v] of Object.entries(converted)) {
          assertEqual(fs.readFileSync(path.join(tmpDir, k), 'utf8'), v,
            'git apply result must match converted file: ' + k);
        }
      } finally {
        fs.rmSync(tmpDir, { recursive: true, force: true });
      }
    },
  },
];

module.exports = { tests };

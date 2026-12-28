// dom-convert.test.js — consumers/dom-convert.js regression coverage.
//
// These tests port the legacy htmldom convertProject cases
// (htmldom/htmldom.test.js §convertProject) plus fixtures
// from the user-supplied example input, so the new consumer
// is held to the same contract the legacy engine satisfied.
//
// HTML-side coverage (this file):
//   * Inline <script> extraction
//   * Inline <style> extraction
//   * Inline event handlers → addEventListener
//   * Inline style attributes → style.setProperty
//   * javascript: hrefs → click handlers
//   * Multi-page non-collision
//   * Handlers script insertion point
//
// JS-side coverage (innerHTML → createElement,
// __safeNav, eval blocking, document.write lowering)
// is added by the next commit's tests.

'use strict';

const dc = require('../consumers/dom-convert.js');
const { analyze } = require('../src/index.js');
const TDB = require('../src/default-typedb.js');
const { assert, assertEqual } = require('./run.js');

// Helper: run analyze() on a JS snippet and pass the trace
// into convertJsFile. Returns the rewritten source.
async function convertJs(src, filename) {
  filename = filename || '<input>.js';
  const trace = await analyze({ [filename]: src }, { typeDB: TDB });
  return dc.convertJsFile(src, trace, filename);
}

async function expectProject(files, expectedKeys, checks) {
  const out = await dc.convertProject(files);
  const gotKeys = Object.keys(out).sort();
  const wantKeys = expectedKeys.slice().sort();
  if (JSON.stringify(gotKeys) !== JSON.stringify(wantKeys)) {
    throw new Error('expected output files ' + JSON.stringify(wantKeys) +
      ' but got ' + JSON.stringify(gotKeys));
  }
  if (checks) {
    for (const [key, check] of Object.entries(checks)) {
      if (!check(out[key] || '')) {
        throw new Error('file `' + key + '` failed its check: ' +
          (out[key] || '').slice(0, 200));
      }
    }
  }
}

const tests = [
  // --- Inline <script> extraction ---
  {
    name: 'dom-convert: inline <script> extracted to <page>.js',
    fn: async () => {
      await expectProject(
        { 'app.html': '<html><body><script>var x = 1;</script></body></html>' },
        ['app.html', 'app.js'],
        {
          'app.html': c => /<script src="app\.js">/.test(c) && !/var x/.test(c),
          'app.js': c => /var x = 1/.test(c),
        });
    },
  },
  {
    name: 'dom-convert: multiple inline <script> blocks get numbered names',
    fn: async () => {
      await expectProject(
        { 'app.html':
          '<html><body><script>var a=1;</script><script>var b=2;</script></body></html>' },
        ['app.html', 'app.js', 'app.1.js'],
        {
          'app.js': c => /var a=1/.test(c),
          'app.1.js': c => /var b=2/.test(c),
        });
    },
  },
  {
    name: 'dom-convert: <script src=…> left alone',
    fn: async () => {
      await expectProject(
        { 'app.html':
          '<html><body><script src="lib.js"></script></body></html>' },
        [],
        {});
    },
  },

  // --- Inline <style> extraction ---
  {
    name: 'dom-convert: inline <style> extracted to <page>.css',
    fn: async () => {
      await expectProject(
        { 'page.html': '<html><head><style>body { color: red; }</style></head><body></body></html>' },
        ['page.html', 'page.css'],
        {
          'page.html': c => /link[^>]*href="page\.css"/.test(c) && !/<style>/.test(c),
          'page.css': c => /body\s*{\s*color:\s*red/.test(c),
        });
    },
  },

  // --- Inline event handlers ---
  {
    name: 'dom-convert: onclick → addEventListener in handlers file',
    fn: async () => {
      await expectProject(
        { 'page.html': '<html><body><button onclick="go()">Go</button></body></html>' },
        ['page.html', 'page.handlers.js'],
        {
          'page.html': c => !/onclick/.test(c) && /data-handler="0"/.test(c),
          'page.handlers.js': c =>
            /addEventListener\('click'/.test(c) &&
            /go\(\)/.test(c) &&
            /data-handler="0"/.test(c),
        });
    },
  },
  {
    name: 'dom-convert: inline style attribute → setProperty calls',
    fn: async () => {
      await expectProject(
        { 'page.html':
          '<html><body><div style="color: red; background: blue">x</div></body></html>' },
        ['page.html', 'page.handlers.js'],
        {
          'page.html': c => !/style=/.test(c) && /data-handler="0"/.test(c),
          'page.handlers.js': c =>
            /setProperty\('color',\s*'red'/.test(c) &&
            /setProperty\('background',\s*'blue'/.test(c),
        });
    },
  },
  {
    name: 'dom-convert: important flag preserved',
    fn: async () => {
      await expectProject(
        { 'page.html':
          '<html><body><div style="color: red !important">x</div></body></html>' },
        ['page.html', 'page.handlers.js'],
        {
          'page.handlers.js': c => /setProperty\('color',\s*'red',\s*'important'\)/.test(c),
        });
    },
  },
  {
    name: 'dom-convert: javascript: href → click handler with preventDefault',
    fn: async () => {
      await expectProject(
        { 'page.html': '<html><body><a href="javascript:go()">go</a></body></html>' },
        ['page.html', 'page.handlers.js'],
        {
          'page.html': c => !/javascript:/.test(c),
          'page.handlers.js': c =>
            /addEventListener\('click'/.test(c) &&
            /preventDefault/.test(c) &&
            /go\(\)/.test(c),
        });
    },
  },
  {
    name: 'dom-convert: element with id reused as selector',
    fn: async () => {
      await expectProject(
        { 'page.html':
          '<html><body><button id="go" onclick="alert(1)">x</button></body></html>' },
        ['page.html', 'page.handlers.js'],
        {
          'page.html': c => /id="go"/.test(c) && !/onclick/.test(c),
          'page.handlers.js': c =>
            /getElementById\('go'\)/.test(c) &&
            /alert\(1\)/.test(c),
        });
    },
  },
  {
    name: 'dom-convert: multiple inline events on one element share a scope',
    fn: async () => {
      await expectProject(
        { 'page.html':
          '<html><body><button onclick="a()" onmouseover="b()">x</button></body></html>' },
        ['page.html', 'page.handlers.js'],
        {
          'page.handlers.js': c =>
            /\(function\(\)/.test(c) &&     // wrapped in IIFE (>1 op)
            /var el =/.test(c) &&
            /addEventListener\('click'/.test(c) &&
            /addEventListener\('mouseover'/.test(c),
        });
    },
  },
  {
    name: 'dom-convert: handler returning false wraps in preventDefault check',
    fn: async () => {
      await expectProject(
        { 'page.html': '<html><body><a href="#" onclick="return false">x</a></body></html>' },
        ['page.html', 'page.handlers.js'],
        {
          'page.handlers.js': c =>
            /__r === false/.test(c) && /preventDefault/.test(c),
        });
    },
  },

  // --- Multi-page ---
  {
    name: 'dom-convert: two pages produce non-colliding handler files',
    fn: async () => {
      await expectProject(
        {
          'a.html': '<html><body><button onclick="x()">A</button></body></html>',
          'b.html': '<html><body><button onclick="y()">B</button></body></html>',
        },
        ['a.html', 'a.handlers.js', 'b.html', 'b.handlers.js'],
        {
          'a.handlers.js': c => /x\(\)/.test(c) && !/y\(\)/.test(c),
          'b.handlers.js': c => /y\(\)/.test(c) && !/x\(\)/.test(c),
        });
    },
  },

  // --- Handlers script insertion point ---
  {
    name: 'dom-convert: handlers script inserted before </body>',
    fn: async () => {
      await expectProject(
        { 'page.html': '<html><body><button onclick="go()">Go</button></body></html>' },
        ['page.html', 'page.handlers.js'],
        {
          'page.html': c => {
            const scriptIdx = c.indexOf('<script src="page.handlers.js"');
            const bodyClose = c.indexOf('</body>');
            return scriptIdx >= 0 && bodyClose >= 0 && scriptIdx < bodyClose;
          },
        });
    },
  },

  // --- Clean HTML untouched ---
  {
    name: 'dom-convert: clean HTML not in output',
    fn: async () => {
      await expectProject(
        { 'clean.html': '<html><body><p>Hello</p></body></html>' },
        [],
        {});
    },
  },

  // --- User-supplied example fragment ---
  {
    name: 'dom-convert: user example (inline style + inline handlers + inline script)',
    fn: async () => {
      const input =
        '<div style="position: fixed; z-index: -99; width: 100%; height: 100%">\n' +
        '  <iframe credentialless loading="lazy" id="background" sandbox="allow-scripts" ' +
        'frameborder="0" height="100%" width="100%" src="https://ndevtk.github.io/Dynamic-Random/"></iframe>\n' +
        '</div>\n' +
        '<button onclick="alert(\'hello\')">Greet</button>';
      const files = { 'page.html': input };
      const out = await dc.convertProject(files);
      const handlers = out['page.handlers.js'] || '';
      // The outer div's 4 style declarations → 4 setProperty calls.
      assert(/setProperty\('position',\s*'fixed'/.test(handlers),
        'position: fixed extracted: ' + handlers.slice(0, 200));
      assert(/setProperty\('z-index',\s*'-99'/.test(handlers),
        'z-index: -99 extracted');
      assert(/setProperty\('width',\s*'100%'/.test(handlers),
        'width: 100% extracted');
      assert(/setProperty\('height',\s*'100%'/.test(handlers),
        'height: 100% extracted');
      // The button's onclick → addEventListener.
      assert(/addEventListener\('click'.*alert\('hello'\)/.test(handlers),
        'button click handler extracted');
      // Rewritten HTML has no inline style= or onclick=.
      const pageHtml = out['page.html'];
      assert(!/style="/.test(pageHtml), 'style attr removed');
      assert(!/onclick=/.test(pageHtml), 'onclick attr removed');
      // iframe's `id="background"` is reused as the selector
      // for its own… wait, iframe has no inline events in this
      // fragment, so it's not rewritten. Just check it's intact.
      assert(/iframe/.test(pageHtml), 'iframe preserved');
      assert(/credentialless/.test(pageHtml), 'credentialless attr preserved');
    },
  },

  // --- parseStyleDecls edge cases ---
  {
    name: 'dom-convert: parseStyleDecls handles url(...) with semicolons',
    fn: () => {
      const decls = dc.parseStyleDecls('background: url("a;b.png"); color: red');
      assertEqual(decls.length, 2);
      assertEqual(decls[0].prop, 'background');
      assertEqual(decls[0].value, 'url("a;b.png")');
      assertEqual(decls[1].prop, 'color');
      assertEqual(decls[1].value, 'red');
    },
  },
  {
    name: 'dom-convert: parseStyleDecls strips !important',
    fn: () => {
      const decls = dc.parseStyleDecls('margin: 0 !important');
      assertEqual(decls.length, 1);
      assertEqual(decls[0].prop, 'margin');
      assertEqual(decls[0].value, '0');
      assertEqual(decls[0].important, true);
    },
  },

  // --- JS-side: concrete innerHTML → createElement tree ---
  {
    name: 'dom-convert js: concrete innerHTML becomes createElement + appendChild',
    fn: async () => {
      const out = await convertJs(
        'document.body.innerHTML = "<p>Hello</p>";');
      assert(!/innerHTML/.test(out), 'innerHTML removed');
      // The new nodes are built detached and swapped in with one mutation
      // (the old output cleared the element first, see dom-convert-semantics).
      assert(/document\.body\.replaceChildren\(__f\)/.test(out), 'fragment committed with replaceChildren');
      assert(!/replaceChildren\(\)/.test(out), 'no clear-before-build');
      assert(/createElement\("p"\)/.test(out), 'createElement("p")');
      assert(/createTextNode\("Hello"\)/.test(out), 'createTextNode for "Hello"');
    },
  },
  {
    name: 'dom-convert js: nested concrete innerHTML emits nested createElement',
    fn: async () => {
      const out = await convertJs(
        'document.body.innerHTML = "<div class=\\"x\\"><span>hi</span></div>";');
      assert(/createElement\("div"\)/.test(out), 'creates div');
      assert(/setAttribute\("class", "x"\)/.test(out), 'sets class attr');
      assert(/createElement\("span"\)/.test(out), 'creates span');
      assert(/createTextNode\("hi"\)/.test(out), 'creates text "hi"');
      assert(/appendChild/.test(out), 'appendChild present');
    },
  },
  {
    name: 'dom-convert js: untrusted whole-value innerHTML becomes a text node',
    fn: async () => {
      const src = 'var x = location.hash; document.body.innerHTML = x;';
      const res = dc.convertJsFileDetailed(src, await analyze({ '<input>.js': src }, { typeDB: TDB }), '<input>.js');
      // An unsafe sink is never left in place silently: the untrusted value
      // is inserted as text and the change is reported.
      assert(!/innerHTML/.test(res.code), 'sink removed: ' + res.code);
      assert(/createTextNode\(/.test(res.code), 'value inserted as text: ' + res.code);
      assert(res.diagnostics.some(d => d.kind === 'text-coerced'), 'text coercion reported');
    },
  },

  // --- JS-side: tainted navigation → __safeNav ---
  {
    name: 'dom-convert js: tainted location.href wrapped in __safeNav',
    fn: async () => {
      const out = await convertJs(
        'var r = location.hash.slice(1); location.href = r;');
      assert(/__safeNav/.test(out), '__safeNav helper injected');
      assert(/function __safeNav\(url\)/.test(out), 'helper defined');
      // The assignment should be wrapped in the IIFE form.
      assert(/var __u=__safeNav\(r\)/.test(out),
        'assignment wrapped: ' + out.slice(0, 200));
    },
  },
  {
    name: 'dom-convert js: string-literal location.href NOT wrapped',
    fn: async () => {
      const out = await convertJs('location.href = "https://x.com/";');
      // String literals are safe at compile time — no wrapper.
      assert(!/__safeNav/.test(out), 'no __safeNav for literal');
    },
  },

  // --- JS-side: eval blocking ---
  {
    name: 'dom-convert js: eval(dynamic) → blocked placeholder',
    fn: async () => {
      const out = await convertJs(
        'var data = location.hash; eval(data);');
      assert(/\[blocked: eval with dynamic argument\]/.test(out),
        'eval blocked: ' + out);
      assert(!/eval\(data\)/.test(out), 'original eval removed');
    },
  },
  {
    name: 'dom-convert js: eval(constant) is NOT blocked',
    fn: async () => {
      const out = await convertJs('eval("var x = 1;");');
      assert(!/\[blocked/.test(out), 'constant eval not blocked');
    },
  },

  // --- JS-side: document.write lowering ---
  {
    name: 'dom-convert js: document.write(literal) → appendChild createTextNode',
    fn: async () => {
      const out = await convertJs('document.write("Hello");');
      assert(/createTextNode\("Hello"\)/.test(out), 'createTextNode emitted');
      assert(/appendChild/.test(out), 'appendChild emitted');
      assert(!/document\.write\("Hello"\)/.test(out), 'original call removed');
    },
  },

  // --- JS-side: loop-built innerHTML pattern ---
  {
    name: 'dom-convert js: loop-built nav → createElement + for loop',
    fn: async () => {
      // User-supplied navigation-builder example: the innerHTML
      // value is constructed at runtime via a for loop that
      // accumulates into an `html` variable. The pattern
      // matcher detects this shape and rewrites to an
      // iterative createElement loop.
      const src = [
        'var items = ["Home", "About", "Contact"];',
        'var html = "<nav>";',
        'for (var i = 0; i < items.length; i++) {',
        '  html += "<a href=\\"/" + items[i].toLowerCase() + "\\"" + ">" + items[i] + "</a>";',
        '}',
        'html += "</nav>";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      // The rewritten source builds a detached fragment (createElement
      // for nav + a for loop that creates anchors) and commits it once.
      assert(/document\.body\.replaceChildren\(__f\)/.test(out), 'replaceChildren(fragment) emitted');
      assert(/createElement\("nav"\)/.test(out), 'nav created');
      assert(/for \(var i = 0; i < items\.length; i\+\+\)/.test(out),
        'loop preserved');
      assert(/createElement\("a"\)/.test(out), 'anchor created inside loop');
      assert(/setAttribute\("href"/.test(out), 'href attribute set');
      assert(/createTextNode/.test(out), 'createTextNode for the label');
      // The original string-concat assignment is gone.
      assert(!/document\.body\.innerHTML = html/.test(out),
        'original innerHTML assignment replaced');
    },
  },
  {
    name: 'dom-convert js: loop pattern with tainted text content still converts',
    fn: async () => {
      // The third item is location.search which taints `items`.
      // The loop pattern matches regardless — the tainted
      // value flows through createTextNode which is the safe
      // DOM sink, so no separate sanitizer is needed.
      const src = [
        'var items = ["Home", "About", location.search];',
        'var html = "<nav>";',
        'for (var i = 0; i < items.length; i++) {',
        '  html += "<a>" + items[i] + "</a>";',
        '}',
        'html += "</nav>";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("nav"\)/.test(out), 'nav created');
      assert(/createElement\("a"\)/.test(out), 'anchors created');
      assert(/createTextNode\(items\[i\]\)/.test(out),
        'tainted value flows through createTextNode: ' + out.slice(0, 300));
    },
  },

  // --- Wave 12d5: while / do-while / for-of loop templates ---
  {
    name: 'dom-convert js: while-loop accumulator → createElement + while',
    fn: async () => {
      const src = [
        'var items = ["a", "b", "c"];',
        'var html = "<ul>";',
        'var i = 0;',
        'while (i < items.length) {',
        '  html += "<li>" + items[i] + "</li>";',
        '  i++;',
        '}',
        'html += "</ul>";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("ul"\)/.test(out), 'ul created');
      assert(/while \(i < items\.length\)/.test(out),
        'while header preserved');
      assert(/i\+\+;/.test(out), 'bookkeeping i++ preserved');
      assert(/var i = 0/.test(out), 'var i = 0 preserved above loop');
      assert(/createElement\("li"\)/.test(out), 'li created');
      assert(/createTextNode\(items\[i\]\)/.test(out),
        'text content flows through createTextNode');
    },
  },
  {
    name: 'dom-convert js: do-while loop accumulator',
    fn: async () => {
      const src = [
        'var items = ["a", "b"];',
        'var html = "<ul>";',
        'var i = 0;',
        'do {',
        '  html += "<li>" + items[i] + "</li>";',
        '  i++;',
        '} while (i < items.length);',
        'html += "</ul>";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/do \{/.test(out), 'do-while header preserved');
      assert(/\} while \(i < items\.length\)/.test(out),
        'do-while tail preserved');
      assert(/createElement\("li"\)/.test(out));
    },
  },
  {
    name: 'dom-convert js: for-of loop accumulator',
    fn: async () => {
      const src = [
        'var items = ["a", "b"];',
        'var html = "";',
        'for (var item of items) {',
        '  html += "<li>" + item + "</li>";',
        '}',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/for \(var item of items\)/.test(out),
        'for-of header preserved');
      assert(/createElement\("li"\)/.test(out));
      assert(/createTextNode\(item\)/.test(out),
        'per-item text node');
    },
  },

  // --- Wave 12d11: nested loops ---
  {
    name: 'dom-convert js: nested for-in-for → table-row createElement',
    fn: async () => {
      const src = [
        'var rows = [["a","b"],["c","d"]];',
        'var html = "<table>";',
        'for (var i = 0; i < rows.length; i++) {',
        '  for (var j = 0; j < rows[i].length; j++) {',
        '    html += "<td>" + rows[i][j] + "</td>";',
        '  }',
        '}',
        'html += "</table>";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      // `<table><td>…` is not the tree the HTML parser builds: it implies a
      // <tbody> and a <tr>. The converter must not emit <td> as a direct
      // child of <table>; the string is parsed at run time instead.
      assert(!/createElement\("td"\)/.test(out), 'no <td> directly under <table>: ' + out);
      assert(/for \(var i = 0; i < rows\.length; i\+\+\)/.test(out),
        'outer for preserved');
      assert(/for \(var j = 0; j < rows\[i\]\.length; j\+\+\)/.test(out),
        'inner for preserved');
      assert(/__jsaHtml\(/.test(out), 'run-time fragment parser used: ' + out);
      assert(!/innerHTML =/.test(out),
        'original innerHTML removed');
    },
  },

  // --- Wave 12d7: branch nested inside a loop body ---
  {
    name: 'dom-convert js: if/else inside loop body → one child splice per branch',
    fn: async () => {
      // The loop body's accumulator-append is guarded by an
      // if/else that picks one of two different child shapes
      // per iteration. The library collects both accum-sites
      // and the consumer splices each site's child block in
      // place, preserving the enclosing if/else control flow.
      const src = [
        'var items = ["short", "longer one"];',
        'var html = "<ul>";',
        'for (var i = 0; i < items.length; i++) {',
        '  if (items[i].length > 5) {',
        '    html += "<li class=\\"long\\">" + items[i] + "</li>";',
        '  } else {',
        '    html += "<li>" + items[i] + "</li>";',
        '  }',
        '}',
        'html += "</ul>";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("ul"\)/.test(out), 'ul wrapper created');
      assert(/for \(var i = 0; i < items\.length; i\+\+\)/.test(out),
        'for header preserved');
      assert(/if \(items\[i\]\.length > 5\) \{/.test(out),
        'if guard preserved: ' + out);
      assert(/\} else \{/.test(out), 'else branch preserved');
      // Two createElement("li") calls — one per branch — and
      // only the long branch sets the class attribute.
      const liMatches = out.match(/createElement\("li"\)/g) || [];
      assert(liMatches.length === 2,
        'two li createElement calls, got ' + liMatches.length + ': ' + out);
      assert(/setAttribute\("class", "long"\)/.test(out),
        'long-branch class attr emitted: ' + out);
      assert(/createTextNode\(items\[i\]\)/.test(out),
        'text expression emitted');
      assert(!/innerHTML =/.test(out),
        'original innerHTML assignment removed');
    },
  },

  // --- Wave 12d: if/else accumulator branch template ---
  {
    name: 'dom-convert js: if/else accumulator → branch template',
    fn: async () => {
      const src = [
        'var cond = location.hash === "admin";',
        'var html;',
        'if (cond) {',
        '  html = "<p>Welcome, admin</p>";',
        '} else {',
        '  html = "<p>Welcome, guest</p>";',
        '}',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/document\.body\.replaceChildren/.test(out),
        'replaceChildren emitted');
      assert(/if \(cond\) \{/.test(out), 'if branch preserved');
      assert(/\} else \{/.test(out), 'else branch preserved');
      assert(/createTextNode\("Welcome, admin"\)/.test(out),
        'admin branch emits admin text');
      assert(/createTextNode\("Welcome, guest"\)/.test(out),
        'guest branch emits guest text');
      assert(!/innerHTML =/.test(out), 'original innerHTML assignment removed');
    },
  },
  {
    name: 'dom-convert js: ternary in var decl → branch template',
    fn: async () => {
      const src = [
        'var cond = location.hash === "admin";',
        'var html = cond ? "<p>admin</p>" : "<p>guest</p>";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/if \(cond\)/.test(out), 'ternary lowered to if/else');
      assert(/createTextNode\("admin"\)/.test(out), 'admin emitted');
      assert(/createTextNode\("guest"\)/.test(out), 'guest emitted');
    },
  },
  {
    name: 'dom-convert js: if/else without block braces → branch template',
    fn: async () => {
      const src = [
        'var cond = 1;',
        'var html;',
        'if (cond) html = "<b>yes</b>";',
        'else html = "<i>no</i>";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/if \(cond\)/.test(out), 'if/else preserved');
      assert(/createElement\("b"\)/.test(out), 'b element in consequent');
      assert(/createElement\("i"\)/.test(out), 'i element in alternate');
    },
  },

  // --- Wave 12d6: switch accumulator template ---
  {
    name: 'dom-convert js: switch accumulator → switch template',
    fn: async () => {
      const src = [
        'var kind = location.hash;',
        'var html;',
        'switch (kind) {',
        '  case "a": html = "<p>A</p>"; break;',
        '  case "b": html = "<p>B</p>"; break;',
        '  default: html = "<p>?</p>";',
        '}',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/switch \(kind\)/.test(out), 'switch header preserved');
      assert(/case "a":/.test(out), 'case "a" present');
      assert(/case "b":/.test(out), 'case "b" present');
      assert(/default:/.test(out), 'default present');
      assert(/createTextNode\("A"\)/.test(out), 'A branch emitted');
      assert(/createTextNode\("B"\)/.test(out), 'B branch emitted');
      assert(/createTextNode\("\?"\)/.test(out), 'default emitted');
      assert(!/innerHTML =/.test(out), 'original innerHTML removed');
    },
  },

  // --- Wave 12c7: callback walking through addEventListener ---
  {
    name: 'dom-convert js: eval inside addEventListener handler is blocked',
    fn: async () => {
      // The handler is never directly called — it only gets
      // registered as a message listener. Without callback
      // walking the engine wouldn\'t observe the eval inside
      // it and the rewriter would leave the call alone.
      // With callback walking the eval surfaces in trace.calls
      // and convertJsFile replaces it with the blocked
      // placeholder.
      const src = [
        'var h = function(msg) {',
        '  var data = msg.data;',
        '  eval(data);',
        '};',
        "window.addEventListener('message', h, false);",
      ].join('\n');
      const out = await convertJs(src);
      assert(/\[blocked: eval with dynamic argument\]/.test(out),
        'eval inside handler is blocked: ' + out);
    },
  },
  {
    name: 'dom-convert js: document.write inside a handler is left alone and reported',
    fn: async () => {
      const src = [
        'var h = function() {',
        '  document.write("Hello");',
        '};',
        "window.addEventListener('click', h, false);",
      ].join('\n');
      // After parsing has finished document.write replaces the whole
      // document; appending a text node to <body> is not that.
      const res = dc.convertJsFileDetailed(src, await analyze({ '<input>.js': src }, { typeDB: TDB }), '<input>.js');
      assert(res.code === src, 'call left unchanged: ' + res.code);
      assert(res.diagnostics.some(d => d.kind === 'unconverted' && d.code === 'write-after-parsing'),
        'reported as unconverted: ' + JSON.stringify(res.diagnostics));
    },
  },
  {
    name: 'dom-convert js: tainted navigation inside setTimeout callback is wrapped',
    fn: async () => {
      // setTimeout's first arg is a callback; the body's
      // `location.href = dirty` assignment should be wrapped
      // in __safeNav despite living inside a deferred handler.
      const src = [
        'var dirty = location.hash.slice(1);',
        'setTimeout(function() {',
        '  location.href = dirty;',
        '}, 100);',
      ].join('\n');
      const out = await convertJs(src);
      assert(/__safeNav/.test(out), '__safeNav helper inserted: ' + out);
      assert(/var __u=__safeNav\(dirty\)/.test(out),
        'tainted assignment wrapped: ' + out);
    },
  },

  // --- Completeness: conversion vs reachability ---
  //
  // DOM conversion must rewrite every SYNTACTIC sink
  // regardless of whether the engine's reachability analysis
  // walked the block. These tests lock the behaviour: the
  // rewriter handles dead branches and uncalled functions,
  // but preserves the existing "walked plain-object field
  // write" skip.
  {
    name: 'dom-convert: rewrites innerHTML inside dead `if (1 === 2)` branch',
    fn: async () => {
      const out = await convertJs(
        'if (1 === 2) { document.body.innerHTML = "<p>x</p>"; }');
      assert(/createElement\("p"\)/.test(out),
        'dead-branch sink still rewritten: ' + out);
      assert(/document\.body\.replaceChildren/.test(out),
        'replaceChildren emitted: ' + out);
      assert(!/innerHTML\s*=/.test(out),
        'original assignment removed: ' + out);
    },
  },
  {
    name: 'dom-convert: rewrites innerHTML inside never-called function body',
    fn: async () => {
      const out = await convertJs(
        'function render() { document.body.innerHTML = "<p>y</p>"; }');
      assert(/createElement\("p"\)/.test(out),
        'uncalled function body rewritten: ' + out);
      assert(/createTextNode\("y"\)/.test(out),
        'text preserved: ' + out);
    },
  },
  {
    name: 'dom-convert: rewrites innerHTML inside nested dead branch in a function',
    fn: async () => {
      const out = await convertJs([
        'function f() {',
        '  if (false) {',
        '    document.body.innerHTML = "<b>z</b>";',
        '  }',
        '}',
      ].join('\n'));
      assert(/createElement\("b"\)/.test(out),
        'nested dead-branch rewrite: ' + out);
    },
  },
  {
    name: 'dom-convert: precision — infeasible taint flow not emitted',
    fn: async () => {
      // This is the other half of the split: TAINT is
      // reachability-gated. A tainted value reaching a sink
      // under an unsatisfiable path condition produces no
      // finding (the flow is dropped by the Layer 5 cascade
      // or the post-pass refuteTrace). The rewrite still
      // happens (the source has a sink syntactically), but
      // trace.taintFlows stays empty.
      const src = [
        'var h = location.hash;',
        'if (1 === 2) { document.body.innerHTML = h; }',
      ].join('\n');
      const trace = await analyze({ '<input>.js': src }, { typeDB: TDB });
      assert(trace.taintFlows.length === 0,
        'infeasible path must not emit a flow: ' +
        JSON.stringify(trace.taintFlows));
      // Conversion either rewrites the sink structurally or
      // leaves it alone — the important invariant is that the
      // CALL SUCCEEDS and the result is a valid string the
      // caller can download. `!== null` would be wrong since
      // unchanged output === src is also valid.
      const rewritten = dc.convertJsFile(src, trace, '<input>.js');
      assert(typeof rewritten === 'string',
        'convertJsFile must return a string even on dead-code sinks');
    },
  },

  // --- Wave 12d8: legacy adversarial convertProject cases ---
  //
  // These port the adversarial cases from
  // htmldom/htmldom.test.js §adversarial into the new engine
  // via convertJsFile. The negatives check that the engine
  // doesn't mis-recognise innerHTML strings / plain objects
  // as real DOM sinks; the positives check that the
  // additional sink forms (writeln, outerHTML,
  // insertAdjacentHTML, innerHTML +=) are all rewritten.
  {
    name: 'dom-convert js: var named innerHTML is NOT rewritten',
    fn: async () => {
      // A local `var innerHTML = …` declaration is not a DOM
      // sink — the engine's sink classifier gates on the
      // receiver's typeName. Since `innerHTML` is a plain
      // binding with no DOM-chain type, no innerHtmlAssignment
      // record is produced and convertJsFile leaves the source
      // untouched.
      const src = 'var innerHTML = "<p>safe</p>";\nconsole.log(innerHTML);';
      const out = await convertJs(src);
      assert(out === src,
        'var innerHTML must not be rewritten. Got:\n' + out);
    },
  },
  {
    name: 'dom-convert js: innerHTML inside a comment is NOT rewritten',
    fn: async () => {
      const src = '// el.innerHTML = "<b>xss</b>";\nconsole.log("safe");';
      const out = await convertJs(src);
      assert(out === src, 'comment-only innerHTML rewritten: ' + out);
    },
  },
  {
    name: 'dom-convert js: innerHTML inside a string literal is NOT rewritten',
    fn: async () => {
      const src = 'var s = "el.innerHTML = bad";\nconsole.log(s);';
      const out = await convertJs(src);
      assert(out === src, 'string-literal innerHTML rewritten: ' + out);
    },
  },
  {
    name: 'dom-convert js: obj.innerHTML on plain object is NOT rewritten',
    fn: async () => {
      const src = [
        'var obj = { innerHTML: "" };',
        'obj.innerHTML = "<div>test</div>";',
      ].join('\n');
      const out = await convertJs(src);
      assert(out === src,
        'plain-object innerHTML rewritten: ' + out);
    },
  },
  {
    name: 'dom-convert js: empty innerHTML → replaceChildren only',
    fn: async () => {
      const src = 'document.body.innerHTML = "";';
      const out = await convertJs(src);
      assert(/document\.body\.replaceChildren\(\);/.test(out),
        'empty innerHTML emits replaceChildren: ' + out);
      assert(!/innerHTML =/.test(out),
        'original assignment removed: ' + out);
    },
  },
  {
    name: 'dom-convert js: double innerHTML → two independent rewrites',
    fn: async () => {
      const src = [
        'var x = 1, y = 2;',
        'document.body.innerHTML = "<a>" + x + "</a>";',
        'document.body.innerHTML = "<b>" + y + "</b>";',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("a"\)/.test(out), 'a element: ' + out);
      assert(/createElement\("b"\)/.test(out), 'b element: ' + out);
      assert(!/innerHTML =/.test(out),
        'both original assignments removed: ' + out);
    },
  },
  {
    name: 'dom-convert js: script tag in split concat → createElement',
    fn: async () => {
      // "<scr" + "ipt>alert(1)</" + "script>" — the concat
      // folds to "<script>alert(1)</script>". The engine's
      // concrete-value path emits createElement("script")
      // etc., which the consumer treats structurally.
      const src = 'document.body.innerHTML = "<scr" + "ipt>alert(1)</" + "script>";';
      const out = await convertJs(src);
      assert(!/innerHTML =/.test(out),
        'original innerHTML removed: ' + out);
    },
  },
  // --- Wave 12d12: loop inside a branch arm ---
  {
    name: 'dom-convert js: loop inside if/else branch arm',
    fn: async () => {
      // The consequent is a block with open-accum + loop +
      // close-accum. The alternate is a simple literal
      // write. The branch detector treats each arm as a
      // sub-accumulator: the consequent recursively
      // delegates to the loop extractor via the branch
      // template's nested child slot.
      const src = [
        'var items = ["a", "b"];',
        'var flag = items.length > 0;',
        'var html;',
        'if (flag) {',
        '  html = "<ul>";',
        '  for (var i = 0; i < items.length; i++) {',
        '    html += "<li>" + items[i] + "</li>";',
        '  }',
        '  html += "</ul>";',
        '} else {',
        '  html = "<p>empty</p>";',
        '}',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/if \(flag\) \{/.test(out),
        'if test preserved: ' + out);
      assert(/createElement\("ul"\)/.test(out),
        'ul wrapper from consequent: ' + out);
      assert(/for \(var i = 0; i < items\.length; i\+\+\)/.test(out),
        'inner for preserved: ' + out);
      assert(/createElement\("li"\)/.test(out),
        'li per iteration: ' + out);
      assert(/createTextNode\("empty"\)/.test(out),
        'else branch emits "empty": ' + out);
      assert(!/innerHTML = html/.test(out),
        'original assignment removed: ' + out);
    },
  },

  // --- Wave 12d10: nested if-else-if and nested ternary ---
  {
    name: 'dom-convert js: else-if chain → nested branch template',
    fn: async () => {
      const src = [
        'var kind = location.hash;',
        'var html;',
        'if (kind === "#a") {',
        '  html = "<p>A</p>";',
        '} else if (kind === "#b") {',
        '  html = "<p>B</p>";',
        '} else {',
        '  html = "<p>?</p>";',
        '}',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/document\.body\.replaceChildren/.test(out),
        'outer replaceChildren emitted: ' + out);
      assert(/if \(kind === "#a"\)/.test(out),
        'outer if preserved: ' + out);
      assert(/if \(kind === "#b"\)/.test(out),
        'inner if preserved: ' + out);
      assert(/createTextNode\("A"\)/.test(out), 'A emitted: ' + out);
      assert(/createTextNode\("B"\)/.test(out), 'B emitted: ' + out);
      assert(/createTextNode\("\?"\)/.test(out), 'fallback emitted: ' + out);
      assert(!/innerHTML =/.test(out),
        'original assignment removed: ' + out);
    },
  },
  {
    name: 'dom-convert js: nested ternary → nested branch template',
    fn: async () => {
      const src = [
        'var kind = location.hash;',
        'var html = kind === "#a" ? "<p>A</p>"',
        '         : kind === "#b" ? "<p>B</p>"',
        '         : "<p>?</p>";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/document\.body\.replaceChildren/.test(out),
        'outer replaceChildren emitted: ' + out);
      assert(/if \(kind === "#a"\)/.test(out),
        'outer if from ternary: ' + out);
      assert(/if \(kind === "#b"\)/.test(out),
        'inner if from nested ternary: ' + out);
      assert(/createTextNode\("A"\)/.test(out), 'A emitted: ' + out);
      assert(/createTextNode\("B"\)/.test(out), 'B emitted: ' + out);
    },
  },

  // --- Wave 12d9: template literal RHS support ---
  {
    name: 'dom-convert js: innerHTML = `<li>${x}</li>` template literal',
    fn: async () => {
      const src = [
        'var x = "hi";',
        'var el = document.getElementById("x");',
        'el.innerHTML = `<li>${x}</li>`;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("li"\)/.test(out),
        'li created: ' + out);
      assert(/el\.replaceChildren\(__f\)/.test(out),
        'replaceChildren(fragment) emitted (= operator): ' + out);
      assert(/createTextNode\(x\)/.test(out),
        'expression preserved as text: ' + out);
      assert(!/innerHTML =/.test(out),
        'original assignment removed: ' + out);
    },
  },
  {
    name: 'dom-convert js: innerHTML += template literal with attr',
    fn: async () => {
      const src = [
        'var cls = "hot";',
        'var text = "item";',
        'var el = document.getElementById("x");',
        'el.innerHTML += `<li class="${cls}">${text}</li>`;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("li"\)/.test(out),
        'li created: ' + out);
      assert(!/replaceChildren/.test(out),
        '+= must not emit replaceChildren: ' + out);
      assert(/setAttribute\("class",/.test(out),
        'dynamic class attribute: ' + out);
      assert(/createTextNode\(text\)/.test(out),
        'text expression preserved: ' + out);
    },
  },
  {
    name: 'dom-convert js: innerHTML = static template literal (no exprs)',
    fn: async () => {
      const src = [
        'var el = document.getElementById("x");',
        'el.innerHTML = `<p>static</p>`;',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("p"\)/.test(out),
        'p created: ' + out);
      assert(/createTextNode\("static"\)/.test(out),
        'text preserved: ' + out);
    },
  },

  {
    name: 'dom-convert js: innerHTML += concat → appendChild per item',
    fn: async () => {
      const src = [
        'var item = "hello";',
        'var el = document.getElementById("list");',
        'el.innerHTML += "<li>" + item + "</li>";',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("li"\)/.test(out),
        'li created: ' + out);
      assert(/el\.appendChild/.test(out),
        'appendChild on receiver: ' + out);
      assert(!/replaceChildren/.test(out),
        '+= must not emit replaceChildren: ' + out);
      assert(!/innerHTML \+=/.test(out),
        'original += removed: ' + out);
      assert(/createTextNode\(item\)/.test(out),
        'text expression preserved: ' + out);
    },
  },
  {
    name: 'dom-convert js: innerHTML += literal → createElement appendChild',
    fn: async () => {
      const src = [
        'var el = document.getElementById("list");',
        'el.innerHTML += "<li>hi</li>";',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("li"\)/.test(out),
        'li created: ' + out);
      assert(/el\.appendChild/.test(out),
        'appendChild on receiver: ' + out);
      assert(!/replaceChildren/.test(out),
        'literal += must not emit replaceChildren: ' + out);
      assert(!/innerHTML \+=/.test(out),
        'original += removed: ' + out);
    },
  },
  {
    name: 'dom-convert js: outerHTML = literal → parentNode.replaceChild',
    fn: async () => {
      const src = [
        'var el = document.getElementById("x");',
        'el.outerHTML = "<div id=\\"new\\">hello</div>";',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createDocumentFragment|createElement\("div"\)/.test(out),
        'fragment or div emitted: ' + out);
      assert(/parentNode\.replaceChild/.test(out),
        'parentNode.replaceChild emitted: ' + out);
      assert(!/outerHTML =/.test(out),
        'original outerHTML removed: ' + out);
    },
  },
  {
    name: 'dom-convert js: insertAdjacentHTML(beforeend, literal) → appendChild',
    fn: async () => {
      const src = [
        'var el = document.getElementById("x");',
        'el.insertAdjacentHTML("beforeend", "<li>item</li>");',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("li"\)/.test(out),
        'li created: ' + out);
      assert(/el\.appendChild/.test(out),
        'appendChild on receiver: ' + out);
      assert(!/insertAdjacentHTML/.test(out),
        'original call removed: ' + out);
    },
  },
  {
    name: 'dom-convert js: insertAdjacentHTML(beforebegin, literal) → parentNode.insertBefore',
    fn: async () => {
      const src = [
        'var ref = document.getElementById("r");',
        'ref.insertAdjacentHTML("beforebegin", "<hr>");',
      ].join('\n');
      const out = await convertJs(src);
      assert(/createElement\("hr"\)/.test(out),
        'hr created: ' + out);
      assert(/parentNode\.insertBefore/.test(out),
        'parentNode.insertBefore emitted: ' + out);
      assert(!/insertAdjacentHTML/.test(out),
        'original call removed: ' + out);
    },
  },
  {
    name: 'dom-convert js: document.writeln(literal) → appendChild createTextNode',
    fn: async () => {
      const src = 'document.writeln("Hello");';
      const out = await convertJs(src);
      // writeln writes the text followed by a line feed.
      assert(/createTextNode\("Hello\\n"\)/.test(out),
        'createTextNode emitted: ' + out);
      assert(!/document\.writeln\(/.test(out),
        'original writeln removed: ' + out);
    },
  },
  {
    name: 'dom-convert project: remaps pre-computed options.trace across extracted inline & vendored external scripts without re-analyzing',
    fn: async () => {
      const api = require('../index.js');
      const html = [
        '<!DOCTYPE html>',
        '<html><head>',
        '<script src="https://cdn.example/lib.js"></script>',
        '</head><body>',
        '<div id="out"></div>',
        '<script>',
        '  document.getElementById("out").innerHTML = "<b>hi</b>";',
        '</script>',
        '</body></html>',
      ].join('\n');
      const libSrc = 'window.renderBox = function(el){ el.innerHTML = "<span>ok</span>"; };';
      const files = { 'index.html': html };
      const loadExternal = async (u) => u === 'https://cdn.example/lib.js' ? libSrc : null;
      const trace = await api.analyze(files, { z3: false, loadExternal });
      const out = await dc.convertProject(files, { z3: false, loadExternal, trace });
      assert(out['index.js'], 'inline script extracted to index.js');
      assert(out['external/cdn.example/lib.js'], 'external script vendored');
      assert(!out['index.js'].includes('.innerHTML'),
        'extracted inline script must rewrite innerHTML using remapped trace: ' + out['index.js']);
      assert(/createElement\("b"\)/.test(out['index.js']),
        'extracted inline script must emit DOM nodes: ' + out['index.js']);
      assert(!out['external/cdn.example/lib.js'].includes('.innerHTML'),
        'vendored external script must rewrite innerHTML using remapped trace: ' + out['external/cdn.example/lib.js']);
      assert(out['index.html'].includes('external/cdn.example/lib.js'),
        'converted HTML must reference vendored external script');
    },
  },
  {
    name: 'dom-convert js: var-initialized if-without-else branch accumulator converts multi-root HTML safely',
    fn: async () => {
      const src = [
        'function renderToggle(id, show) {',
        '  var unv = "";',
        '  if (show) {',
        '    unv = " | <a id=\\"u_" + id + "\\" href=\\"" + location.hash + "\\">undo</a>";',
        '  }',
        '  document.getElementById("slot").innerHTML = unv;',
        '}',
        'renderToggle(location.search, true);',
      ].join('\n');
      const trace = await analyze({ 'test.js': src }, { z3: false });
      const res = dc.convertJsFileDetailed(src, trace, 'test.js');
      assert(!res.code.includes('.innerHTML'), 'innerHTML must be rewritten: ' + res.code);
      assert(res.code.includes('if (show)'), 'conditional branch preserved: ' + res.code);
      assert(!res.code.includes('} else {'), 'empty else branch omitted: ' + res.code);
      assert(res.code.includes('createTextNode(" | ")'), 'leading text node created: ' + res.code);
      assert(res.code.includes('createElement("a")'), 'anchor element created: ' + res.code);
      assert(res.code.includes('__safeNav('), 'untrusted href guarded by __safeNav: ' + res.code);
      assert(res.diagnostics.some(d => d.kind === 'converted' && d.detail && d.detail.how === 'accumulator-branch'),
        'must report accumulator-branch conversion: ' + JSON.stringify(res.diagnostics));
    },
  },
  {
    name: 'dom-convert js: local numeric helper and Array.prototype.indexOf.call emit createTextNode instead of runtime-fragment',
    fn: async () => {
      const src = [
        'function posf(f, a) { for (var i = 0; i < a.length; i++) { if (f(a[i])) return i; } return -1; }',
        'function apos(x, a) { return typeof x == "function" ? posf(x, a) : Array.prototype.indexOf.call(a, x); }',
        'function tonum(x) { var n = parseFloat(x); return isNaN(n) ? null : n; }',
        'var base = tonum(document.title) || 1;',
        'function paint(el, list) {',
        '  el.innerHTML = (apos(el, list) + base) + ".";',
        '}',
      ].join('\n');
      const trace = await analyze(src, { z3: false });
      const res = dc.convertJsFileDetailed(src, trace, 'test.js');
      assert(!res.code.includes('.innerHTML'), 'innerHTML must be rewritten: ' + res.code);
      assert(res.code.includes('document.createTextNode('), 'plain text node emitted: ' + res.code);
      assert(!res.code.includes('__jsaHtml'), 'must not emit runtime-fragment fallback: ' + res.code);
      assert(!res.diagnostics.some(d => d.kind === 'sanitized-fallback'),
        'must not emit sanitized-fallback diagnostic: ' + JSON.stringify(res.diagnostics));
    },
  },
  {
    name: 'dom-convert project: reuses precomputed trace across multiple inline scripts on distinct lines',
    fn: async () => {
      const api = require('../index.js');
      const pad = ' '.repeat(120);
      const html = [
        '<!DOCTYPE html>',
        '<html><body>',
        '<div id="a"></div><div id="b"></div>',
        '<script>',
        '  var filler = "' + pad + '";',
        '  document.getElementById("a").innerHTML = "<b>" + filler + "</b>";',
        '</script>',
        '<script>',
        '  document.getElementById("b").innerHTML = "<i>" + location.hash + "</i>";',
        '</script>',
        '</body></html>',
      ].join('\n');
      const trace = await api.analyze({ 'index.html': html }, { z3: false });
      const conv = await dc.convertProjectDetailed(trace, { z3: false });
      assert(conv.files['index.js'] && conv.files['index.1.js'],
        'both inline scripts must be extracted: ' + JSON.stringify(Object.keys(conv.files)));
      assert(!conv.files['index.js'].includes('.innerHTML'),
        'first script innerHTML converted: ' + conv.files['index.js']);
      assert(!conv.files['index.1.js'].includes('.innerHTML'),
        'second script innerHTML converted: ' + conv.files['index.1.js']);
      assert(conv.diagnostics.some(d => d.file === 'index.1.js' && d.kind === 'text-coerced'),
        'taint on second inline script must map to index.1.js via remapped trace: ' + JSON.stringify(conv.diagnostics));
      assert(!conv.diagnostics.some(d => d.file === 'index.js' && d.kind === 'text-coerced'),
        'first inline script must not inherit taint from second script: ' + JSON.stringify(conv.diagnostics));
    },
  },
  {
    name: 'dom-convert project: passing trace.files with fetched remote URLs deduplicates vendored scripts without leaking https:// keys',
    fn: async () => {
      const api = require('../index.js');
      const html = '<!doctype html><html><head><script src="https://cdn.example/lib.js"></script></head><body><div id="out"></div></body></html>';
      const libSrc = 'window.paint = function(el){ el.innerHTML = "<span>ok</span>"; };';
      const loadExternal = async (u) => u === 'https://cdn.example/lib.js' ? libSrc : null;
      const trace = await api.analyze({ 'index.html': html }, { z3: false, loadExternal });
      assert(typeof trace.files['https://cdn.example/lib.js'] === 'string', 'trace.files contains fetched remote key');
      const res = await dc.convertProjectDetailed(trace.files, { z3: false, trace });
      const remoteKeys = Object.keys(res.files).filter(k => /^https?:\/\//i.test(k));
      assertEqual(remoteKeys.length, 0, 'must not emit duplicate remote URL keys: ' + JSON.stringify(remoteKeys));
      assert(res.files['external/cdn.example/lib.js'], 'external script vendored to local external/ path');
      assert(!res.files['external/cdn.example/lib.js'].includes('.innerHTML'),
        'vendored script innerHTML rewritten: ' + res.files['external/cdn.example/lib.js']);
    },
  },
  {
    name: 'dom-convert js: single-assignment local HTML concat binding with encodeURI/replace and unquoted location.origin converts to safe DOM',
    fn: async () => {
      const src = [
        'addEventListener("load", function() {',
        '  var t = encodeURI("Check out app %26 more").replace("%25", "%"),',
        '      e = "<iframe frameborder=0 ",',
        '      a = "></iframe>",',
        '      r = "class=btn ",',
        '      n = "src=https://gh.example/btn?type=",',
        '      l = "src=https://tw.example/share?url=",',
        '      c = e + r + n + "star" + a + e + r + l + location.origin + "/&amp;text=" + t + a,',
        '      m = document.getElementById("social");',
        '  if (m) m.innerHTML = c;',
        '});',
      ].join('\n');
      const trace = await analyze({ 'home.js': src }, { z3: false });
      const res = dc.convertJsFileDetailed(src, trace, 'home.js');
      assert(!res.code.includes('.innerHTML'), 'innerHTML must be rewritten: ' + res.code);
      assert(res.code.includes('document.createElement("iframe")'), 'iframe elements created via DOM API');
      assert(res.code.includes('__safeNav('), 'untrusted location.origin iframe src guarded with __safeNav');
      assert(!res.diagnostics.some(d => d.kind === 'unconverted'),
        'no unconverted diagnostics expected: ' + JSON.stringify(res.diagnostics));
      const postTrace = await analyze({ 'home.js': res.code }, { z3: false });
      assertEqual(postTrace.taintFlows.length, 0, 'converted code must have 0 taint flows');
    },
  },
  {
    name: 'dom-convert project: reuses precomputed trace across multiple inline scripts on the same minified HTML line',
    fn: async () => {
      const api = require('../index.js');
      const html = '<!doctype html><html><body><div id="a"></div><div id="b"></div>' +
        '<script>var v="ok";document.getElementById("a").innerHTML="<b>"+v+"</b>";</script>' +
        '<script>document.getElementById("b").innerHTML="<i>"+location.hash+"</i>";</script>' +
        '</body></html>';
      const trace = await api.analyze({ 'index.html': html }, { z3: false });
      // Verify exact column alignment in prepare.js (distinct cols on line 1).
      assertEqual(trace.innerHtmlAssignments.length, 2, 'two innerHTML assignments recorded');
      assertEqual(trace.innerHtmlAssignments[0].location.line, 1, 'first inline script on line 1');
      assertEqual(trace.innerHtmlAssignments[1].location.line, 1, 'second inline script on line 1');
      assert(trace.innerHtmlAssignments[1].location.col > trace.innerHtmlAssignments[0].location.col,
        'second inline script column strictly exceeds first');
      // Pass a frozen trace copy; convertProjectDetailed must reuse it without re-analyzing.
      const conv = await dc.convertProjectDetailed(trace, { z3: false });
      assert(conv.files['index.js'] && conv.files['index.1.js'],
        'both same-line inline scripts extracted: ' + JSON.stringify(Object.keys(conv.files)));
      assert(!conv.files['index.js'].includes('.innerHTML'), 'first script converted: ' + conv.files['index.js']);
      assert(!conv.files['index.1.js'].includes('.innerHTML'), 'second script converted: ' + conv.files['index.1.js']);
      assert(conv.diagnostics.some(d => d.file === 'index.1.js' && d.kind === 'text-coerced'),
        'second same-line script receives its tainted diagnostic: ' + JSON.stringify(conv.diagnostics));
      assert(!conv.diagnostics.some(d => d.file === 'index.js' && d.kind === 'text-coerced'),
        'first same-line script does not inherit taint from second script: ' + JSON.stringify(conv.diagnostics));
    },
  },
  {
    name: 'dom-convert project: transitive remote ES module vendoring with trace.files emits zero leaked https:// keys',
    fn: async () => {
      const api = require('../index.js');
      const html = '<!doctype html><html><head><script type="module" src="https://cdn.example/assets/entry.js"></script></head><body><div id="out"></div></body></html>';
      const remoteFiles = {
        'https://cdn.example/assets/entry.js': 'import { render } from "./dep.js"; render(document.getElementById("out"));',
        'https://cdn.example/assets/dep.js': 'import { leaf } from "./leaf.js"; export function render(el) { leaf(el); }',
        'https://cdn.example/assets/leaf.js': 'export function leaf(el) { el.innerHTML = "<em>hi</em>"; }',
      };
      const loadExternal = async (spec, info) => remoteFiles[(info && info.resolvedUrl) || spec] || null;
      const trace = await api.analyze({ 'index.html': html }, { z3: false, loadExternal });
      assert(typeof trace.files['https://cdn.example/assets/dep.js'] === 'string', 'trace.files contains transitive middle module');
      assert(typeof trace.files['https://cdn.example/assets/leaf.js'] === 'string', 'trace.files contains transitive leaf module');
      const res = await dc.convertProjectDetailed(trace.files, { z3: false, trace });
      const remoteKeys = Object.keys(res.files).filter(k => /^https?:\/\//i.test(k));
      assertEqual(remoteKeys.length, 0, 'must not leak raw remote URL keys: ' + JSON.stringify(remoteKeys));
      assert(res.files['external/cdn.example/assets/entry.js'], 'entry module vendored');
      assert(res.files['external/cdn.example/assets/dep.js'], 'middle module vendored');
      assert(res.files['external/cdn.example/assets/leaf.js'], 'leaf module vendored');
      assert(!res.files['external/cdn.example/assets/leaf.js'].includes('.innerHTML'),
        'transitive leaf module innerHTML rewritten: ' + res.files['external/cdn.example/assets/leaf.js']);
    },
  },
  {
    name: 'dom-convert Wave 6U: remaps walkedHtmlSites on reused trace and aliases single-string analyze(html) traces',
    fn: async () => {
      const api = require('../index.js');
      const html = '<!doctype html><html><body><div id="out"></div>' +
        '<script>var plain = {}; plain.innerHTML = "<b>not dom</b>"; document.getElementById("out").innerHTML = "<i>dom</i>";</script>' +
        '</body></html>';
      // Single-string analyze(html) stores the page under `<input>`, not `index.html`.
      const trace = await api.analyze(html, { z3: false });
      assert(Array.isArray(trace.walkedHtmlSites) && trace.walkedHtmlSites.length >= 2,
        'walkedHtmlSites records both plain and DOM writes');
      const conv = await dc.convertProjectDetailed({ 'index.html': html }, { trace, z3: false });
      const js = conv.files['index.js'];
      assert(typeof js === 'string', 'inline script extracted to index.js');
      assert(js.includes('plain.innerHTML = "<b>not dom</b>"'),
        'non-DOM plain.innerHTML must stay untouched via remapped walkedHtmlSites: ' + js);
      assert(js.includes('document.createElement("i")'),
        'real DOM innerHTML converted to DOM calls: ' + js);
    },
  },
  {
    name: 'dom-convert Wave 6U: <select><optgroup><option> converts directly without runtime fallback',
    fn: async () => {
      const src = 'const el = document.getElementById("box");\n' +
        'el.innerHTML = `<select name="s"><optgroup label="A"><option value="1">One</option><option value="2">Two</option></optgroup></select>`;\n';
      const trace = await analyze({ 'app.js': src }, { z3: false });
      const res = dc.convertJsFileDetailed(src, trace, 'app.js');
      assert(!res.code.includes('.innerHTML'), 'innerHTML rewritten: ' + res.code);
      assert(!res.code.includes('__jsaHtml'), 'must not fall back to __jsaHtml: ' + res.code);
      assert(res.code.includes('document.createElement("select")'), 'creates <select>');
      assert(res.code.includes('document.createElement("optgroup")'), 'creates <optgroup>');
      assert(res.code.includes('document.createElement("option")'), 'creates <option>');
    },
  },
  {
    name: 'dom-convert Wave 6U: static-branch conditional attributes in start tags with full security sanitization',
    fn: async () => {
      const src = 'function render(el, sel, active, bad) {\n' +
        '  el.innerHTML = `<div role="option"${sel ? \' aria-selected="true"\' : \'\'}><input type="checkbox" ${active ? "checked" : "disabled"}><a ${bad ? \'href="javascript:alert(1)"\' : \'href="https://example.com"\'}>go</a></div>`;\n' +
        '}\n';
      const trace = await analyze({ 'app.js': src }, { z3: false });
      const res = dc.convertJsFileDetailed(src, trace, 'app.js');
      assert(!res.code.includes('.innerHTML'), 'innerHTML rewritten: ' + res.code);
      assert(!res.code.includes('__jsaHtml'), 'no runtime fallback: ' + res.code);
      assert(res.code.includes('setAttribute("aria-selected", "true")'), 'emits conditional aria-selected: ' + res.code);
      assert(res.code.includes('setAttribute("checked", "")'), 'emits conditional checked: ' + res.code);
      assert(res.code.includes('setAttribute("disabled", "")'), 'emits alternate disabled: ' + res.code);
      assert(res.code.includes('/* [blocked: unsafe URL attribute "href"] */'),
        'blocks javascript: href inside conditional attribute: ' + res.code);
      assert(res.code.includes('setAttribute("href", "https://example.com")'),
        'preserves safe https: href in alternate branch: ' + res.code);
    },
  },
  {
    name: 'dom-convert Wave 6U: arr.map(...).join("") || fallback and non-empty map().join(sep) build DOM directly',
    fn: async () => {
      const src = 'const q = location.hash.slice(1);\n' +
        'const hits = [{ url: q, title: q }];\n' +
        'const box = document.getElementById("box");\n' +
        'box.innerHTML = (hits.map((h, i) => `<div role="option"${i === 0 ? \' aria-selected="true"\' : \'\'}><a href="${h.url}">${h.title}</a></div>`).join("") || `<div class="empty">${q}</div>`);\n' +
        'const tags = document.getElementById("tags");\n' +
        'tags.innerHTML = hits.map(h => `<span>${h.title}</span>`).join("<br>");\n';
      const trace = await analyze({ 'app.js': src }, { z3: false });
      const res = dc.convertJsFileDetailed(src, trace, 'app.js');
      assert(!res.code.includes('.innerHTML'), 'both innerHTML sinks rewritten: ' + res.code);
      assert(!res.code.includes('__jsaHtml'), 'neither sink needs runtime fallback: ' + res.code);
      assert(res.code.includes('hits.forEach('), 'map().join() converted to forEach: ' + res.code);
      assert(res.code.includes('__safeNav(h.url)'), 'tainted href guarded with __safeNav: ' + res.code);
      assert(res.code.includes('childNodes.length > 0'), 'string-typed || checks fragment non-emptiness: ' + res.code);
      assert(res.code.includes('document.createElement("br")'), 'non-empty <br> join separator emitted as DOM: ' + res.code);
      const postTrace = await analyze({ 'app.js': res.code }, { z3: false });
      assertEqual(postTrace.taintFlows.length, 0, 'converted code must have 0 taint flows');
    },
  },
  {
    name: 'dom-convert Wave 6U: adjacent single-use local HTML binding is converted without double-evaluating calls',
    fn: async () => {
      const src = 'function render(el, user) {\n' +
        '  const card = `<div class="card"><h2>${user.getName()}</h2></div>`;\n' +
        '  el.innerHTML = card;\n' +
        '}\n' +
        'render(document.getElementById("out"), { getName: () => location.hash });\n';
      const trace = await analyze({ 'app.js': src }, { z3: false });
      const res = dc.convertJsFileDetailed(src, trace, 'app.js');
      assert(!res.code.includes('.innerHTML'), 'innerHTML rewritten: ' + res.code);
      assert(!res.code.includes('const card'), 'single-use local binding eliminated so init runs once: ' + res.code);
      const getNameMatches = res.code.match(/user\.getName\(\)/g) || [];
      assertEqual(getNameMatches.length, 1, 'user.getName() evaluated exactly once: ' + res.code);
      assert(res.code.includes('document.createElement("h2")'), 'builds <h2> structurally: ' + res.code);
      assert(res.code.includes('document.createTextNode(user.getName())'), 'tainted value coerced to text node: ' + res.code);
    },
  },
  {
    name: 'dom-convert Wave 6U: escapedStringExpr fallback supports &&, ||, and ?? logical operators',
    fn: async () => {
      // Unbalanced open tag forces runtime-fragment-escaped fallback on a tainted expression with `&&` / `??`.
      const src = 'const u = location.hash.slice(1);\n' +
        'const flag = Boolean(u);\n' +
        'document.getElementById("out").innerHTML = `<${"div"}><b><i>${flag && u}</b>${u ?? "none"}</i></div>`;\n';
      const trace = await analyze({ 'app.js': src }, { z3: false });
      const res = dc.convertJsFileDetailed(src, trace, 'app.js');
      assert(!res.code.includes('.innerHTML'), 'tainted fallback with && / ?? must convert via escaped runtime fragment: ' + res.code);
      assert(res.code.includes('__jsaEsc('), 'escapes untrusted operands with __jsaEsc: ' + res.code);
      assert(res.code.includes('__jsaHtml('), 'parses escaped fallback through allowlisted __jsaHtml: ' + res.code);
    },
  },
  {
    name: 'dom-convert: conditional attributes with dynamic values and pure const bindings convert with full taint guards',
    fn: async () => {
      const taintedSrc = [
        'const bg = location.hash.slice(1);',
        'const url = location.search.slice(1);',
        'const mode = document.body.dataset.mode;',
        'const attrs = mode === "rich" ? `href="${url}" data-bg="${bg}" style="color:${bg}"` : \'class="plain" data-mode="simple"\';',
        'document.getElementById("out").innerHTML = `<a ${attrs}>go</a>`;',
      ].join('\n');
      const res = await dc.convertProjectDetailed({ 'a.js': taintedSrc }, { z3: false });
      const out = res.files['a.js'] || '';
      assert(!out.includes('.innerHTML'), 'tainted cond-attr sink must convert: ' + out);
      assert(out.includes('__safeNav(url)'), 'untrusted href inside cond-attr branch must use __safeNav: ' + out);
      assert(out.includes('setAttribute("data-bg", bg)'), 'untrusted data-bg written via setAttribute: ' + out);
      assert(out.includes('blocked: untrusted style attribute'), 'untrusted style inside cond-attr branch must be blocked: ' + out);
      assert(out.includes('setAttribute("class", "plain")'), 'alternate static attributes preserved: ' + out);

      // Untainted dynamic style inside cond-attr uses __jsaStyle.
      const trustedSrc = [
        'function render(el, rich, bg) {',
        '  el.innerHTML = `<img src="/a.png" ${rich ? `style="background:${bg};width:100px"` : \'height="100" width="130"\'} />`;',
        '}',
        'render(document.getElementById("out"), true, "#fff");',
      ].join('\n');
      const res2 = await dc.convertProjectDetailed({ 'b.js': trustedSrc }, { z3: false });
      const out2 = res2.files['b.js'] || '';
      assert(!out2.includes('.innerHTML'), 'trusted dynamic cond-attr must convert: ' + out2);
      assert(out2.includes('__jsaStyle('), 'trusted dynamic style inside cond-attr uses __jsaStyle: ' + out2);
      assert(out2.includes('setAttribute("height", "100")'), 'alternate branch attributes emitted: ' + out2);

      // Dynamic attribute NAME inside a ternary branch must still fail closed (not emit setAttribute with dynamic name).
      const dynNameSrc = 'const k = location.hash.slice(1); document.getElementById("out").innerHTML = `<div ${k ? `${k}="1"` : ""}></div>`;';
      const res3 = await dc.convertProjectDetailed({ 'c.js': dynNameSrc }, { z3: false });
      assert(res3.diagnostics.some(d => d.kind === 'unconverted' && d.code === 'dynamic-attribute-name'),
        'dynamic attribute name inside ternary branch must fail closed');
    },
  },
  {
    name: 'dom-convert: standalone dynamic attribute fragments use strict allowlist __applySafeAttrs and preserve fail-closed on dangerous tags',
    fn: async () => {
      const src = [
        'function renderCard(el, img, attrs) {',
        '  el.innerHTML = `<img src="${img}" alt="logo" ${attrs} />`;',
        '}',
        'renderCard(document.getElementById("out"), location.hash.slice(1), location.search.slice(1));',
      ].join('\n');
      const res = await dc.convertProjectDetailed({ 'card.js': src }, { z3: false });
      const out = res.files['card.js'] || '';
      assert(!out.includes('.innerHTML'), 'standalone dynamic attribute fragment on <img> must convert: ' + out);
      assert(out.includes('__applySafeAttrs('), 'emits allowlist __applySafeAttrs helper: ' + out);
      assert(res.diagnostics.some(d => d.kind === 'sanitized-fallback' && d.code === 'runtime-attribute-fragment'),
        'emits sanitized-fallback:runtime-attribute-fragment diagnostic');

      // Execute the emitted __applySafeAttrs helper against safe and adversarial inputs.
      const helperMatch = /function __applySafeAttrs[\s\S]*?\n(?=function |const |var |let |renderCard)/.exec(out);
      assert(helperMatch, 'helper source extractable');
      const applySafeAttrs = new Function(helperMatch[0] + '; return __applySafeAttrs;')();
      const setAttrs = Object.create(null);
      const setStyles = Object.create(null);
      const fakeImg = {
        localName: 'img',
        namespaceURI: 'http://www.w3.org/1999/xhtml',
        hasAttribute: (k) => Object.prototype.hasOwnProperty.call(setAttrs, k),
        setAttribute: (k, v) => { setAttrs[k] = v; },
        style: { setProperty: (k, v, p) => { setStyles[k] = p ? (v + '!' + p) : v; } },
      };
      fakeImg.setAttribute('src', 'https://safe.example/orig.png');
      applySafeAttrs(fakeImg,
        'width="130" height="100" data-track="ok" aria-label="a &amp; b" ' +
        'style="background:#fff; width:100px; background-image:url(https://evil.example/x); color:red !important" ' +
        'onclick="alert(1)" id="clobber" name="clobber" src="javascript:alert(1)" ><script>alert(1)</script>');
      assertEqual(setAttrs.width, '130');
      assertEqual(setAttrs.height, '100');
      assertEqual(setAttrs['data-track'], 'ok');
      assertEqual(setAttrs['aria-label'], 'a & b');
      assertEqual(setAttrs.src, 'https://safe.example/orig.png', 'existing static src must not be overwritten');
      assertEqual(setAttrs.onclick, undefined, 'event handler attribute must be blocked');
      assertEqual(setAttrs.id, undefined, 'DOM-clobbering id attribute must be blocked');
      assertEqual(setAttrs.name, undefined, 'DOM-clobbering name attribute must be blocked');
      assertEqual(setAttrs.style, undefined, 'inline style attribute must never be set via setAttribute');
      assertEqual(setStyles.background, '#fff');
      assertEqual(setStyles.width, '100px');
      assertEqual(setStyles.color, 'red!important');
      assertEqual(setStyles['background-image'], undefined, 'CSS url() injection must be blocked by token allowlist');

      // Disallowed tags (iframe) must fail closed even for standalone dynamic attribute fragments.
      const iframeSrc = 'const a = location.hash.slice(1); document.getElementById("out").innerHTML = `<iframe ${a}></iframe>`;';
      const resIframe = await dc.convertProjectDetailed({ 'frame.js': iframeSrc }, { z3: false });
      assert(resIframe.diagnostics.some(d => d.kind === 'unconverted' && d.code === 'dynamic-attribute-name'),
        'disallowed tag <iframe> with dynamic attribute fragment must fail closed');
    },
  },
];

module.exports = { tests };

// csp-derive.test.js — consumers/csp-derive.js regression coverage.

'use strict';

const csp = require('../consumers/csp-derive.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'csp: baseline clean bundle gets self for everything',
    fn: async () => {
      const policy = await csp.derive('var x = 1;');
      assert(policy['script-src'].indexOf("'self'") >= 0,
        'script-src has self');
      assert(policy['connect-src'].indexOf("'self'") >= 0);
      assert(policy['img-src'].indexOf("'self'") >= 0);
      assert(policy['style-src'].indexOf("'self'") >= 0);
      assertEqual(policy['report-unsafe-inline'], false);
      assertEqual(policy['report-unsafe-eval'], false);
    },
  },
  {
    name: 'csp: fetch call origin feeds connect-src',
    fn: async () => {
      const policy = await csp.derive(
        'fetch("https://api.example.com/users");');
      assert(policy['connect-src'].indexOf('https://api.example.com') >= 0,
        'api origin in connect-src: ' + JSON.stringify(policy['connect-src']));
    },
  },
  {
    name: 'csp: new WebSocket origin feeds connect-src',
    fn: async () => {
      const policy = await csp.derive(
        'var ws = new WebSocket("wss://live.example.com/feed");');
      assert(policy['connect-src'].some(s => s.indexOf('live.example.com') >= 0),
        'ws origin in connect-src: ' + JSON.stringify(policy['connect-src']));
    },
  },
  {
    name: 'csp: eval flags report-unsafe-eval',
    fn: async () => {
      const policy = await csp.derive('eval("1+1");');
      assertEqual(policy['report-unsafe-eval'], true);
    },
  },
  {
    name: 'csp: Function constructor flags report-unsafe-eval',
    fn: async () => {
      const policy = await csp.derive('var f = new Function("return 1");');
      assertEqual(policy['report-unsafe-eval'], true);
    },
  },
  {
    name: 'csp: setTimeout with string arg flags report-unsafe-eval',
    fn: async () => {
      const policy = await csp.derive('setTimeout("doThing()", 100);');
      assertEqual(policy['report-unsafe-eval'], true);
    },
  },
  {
    name: 'csp: setTimeout with function arg does NOT flag unsafe-eval',
    fn: async () => {
      const policy = await csp.derive(
        'setTimeout(function() { doThing(); }, 100);');
      assertEqual(policy['report-unsafe-eval'], false);
    },
  },
  {
    name: 'csp: innerHTML assignment flags report-unsafe-inline',
    fn: async () => {
      const policy = await csp.derive(
        'document.body.innerHTML = "<p>hi</p>";');
      assertEqual(policy['report-unsafe-inline'], true);
    },
  },
  {
    name: 'csp: originOf parses https URLs',
    fn: () => {
      assertEqual(csp.originOf('https://x.com/a/b'), 'https://x.com');
      assertEqual(csp.originOf('http://x.com:8080/a'), 'http://x.com:8080');
      assertEqual(csp.originOf('wss://live.x.com/feed'), 'wss://live.x.com');
    },
  },
  {
    name: 'csp: originOf handles special schemes',
    fn: () => {
      assertEqual(csp.originOf('data:text/plain,hi'), 'data:');
      assertEqual(csp.originOf('blob:https://x.com/abc'), 'blob:');
    },
  },
  {
    name: 'csp: originOf returns null for relative paths',
    fn: () => {
      assertEqual(csp.originOf('/api/users'), null);
      assertEqual(csp.originOf('users'), null);
    },
  },
  {
    name: 'csp: warns when attacker-controlled input widens script-src to * or data:',
    fn: async () => {
      const pStar = await csp.derive(
        'var s = document.createElement("script"); s.src = location.hash.slice(1); document.head.appendChild(s);'
      );
      assert(pStar['script-src'].includes('*'), 'script-src should include *');
      const wStar = (pStar.warnings || []).find(w => w.code === 'tainted-csp-directive' && w.directive === 'script-src' && w.origin === '*');
      assert(wStar && wStar.labels.includes('url'), 'expected tainted-csp-directive warning for script-src *: ' + JSON.stringify(pStar.warnings));

      const pData = await csp.derive(
        'var s = document.createElement("script"); s.src = "data:text/javascript," + location.hash.slice(1); document.head.appendChild(s);'
      );
      assert(pData['script-src'].includes('data:'), 'script-src should include data:');
      const wData = (pData.warnings || []).find(w => w.code === 'tainted-csp-directive' && w.directive === 'script-src' && w.origin === 'data:');
      assert(wData && wData.labels.includes('url'), 'expected tainted-csp-directive warning for script-src data:: ' + JSON.stringify(pData.warnings));

      const pClean = await csp.derive(
        'var s = document.createElement("script"); s.src = "https://cdn.example.com/a.js"; document.head.appendChild(s);'
      );
      assert(!(pClean.warnings || []).some(w => w.code === 'tainted-csp-directive'), 'clean static script-src must not emit tainted-csp-directive warning');
    },
  },
  {
    name: 'csp: opt-in fetchExternal fetches external stylesheets and transitive @import with stylesheet-relative URL resolution',
    fn: async () => {
      const { analyze, REASONS } = require('../src/index.js');
      const routes = {
        'https://app.example/assets/app.css':
          '@import "https://cdn.fonts.example/css/theme.css";\n' +
          '.check { background-image: url("data:image/svg+xml,%3Csvg%3E%3C/svg%3E"); }',
        'https://cdn.fonts.example/css/theme.css':
          '@import "./extra.css";\n' +
          '@font-face { font-family: Inter; src: url("../files/inter.woff2"); }',
        'https://cdn.fonts.example/css/extra.css':
          '@import "./theme.css";\n' +
          '.hero { background: url("images/hero.png"); }',
      };
      const fetched = [];
      const mockFetch = async (url) => {
        fetched.push(url);
        if (Object.prototype.hasOwnProperty.call(routes, url)) {
          return {
            ok: true,
            status: 200,
            url,
            headers: { get: (h) => (String(h).toLowerCase() === 'content-type' ? 'text/css; charset=utf-8' : null) },
            text: async () => routes[url],
          };
        }
        return { ok: false, status: 404, url, headers: { get: () => 'text/plain' }, text: async () => 'Not Found' };
      };
      const html = '<!doctype html><html><head>' +
        '<link rel="stylesheet" href="/assets/app.css">' +
        '</head><body><p>ok</p></body></html>';

      // 1. Offline by default: zero fetches, stylesheets recorded as external, zero EXTERNAL_MODULE assumptions.
      const offlineTrace = await analyze({ 'index.html': html }, { contextUrl: 'https://app.example/' });
      assertEqual(fetched.length, 0, 'offline mode must not fetch external stylesheets');
      assertEqual(offlineTrace.htmlResources.stylesheets.length, 1);
      assertEqual(offlineTrace.htmlResources.stylesheets[0].status, 'external');
      assertEqual(offlineTrace.assumptions.filter(a => a.reason === REASONS.EXTERNAL_MODULE).length, 0,
        'missing external stylesheet must not raise JS EXTERNAL_MODULE assumption');

      // 2. Opt-in fetchExternal: loads app.css -> theme.css -> extra.css (terminating on cycle).
      const onlineTrace = await analyze({ 'index.html': html }, {
        contextUrl: 'https://app.example/',
        fetchExternal: { fetch: mockFetch },
      });
      assertEqual(fetched.length, 3, 'fetched app.css, theme.css, and extra.css once each: ' + JSON.stringify(fetched));
      const policy = csp.fromTrace(onlineTrace, { contextUrl: 'https://app.example/' });
      assert(policy['img-src'].includes('data:'),
        'data: SVG from fetched app.css must appear in img-src: ' + JSON.stringify(policy['img-src']));
      assert(policy['style-src'].includes('https://cdn.fonts.example'),
        '@import origin from fetched CSS must appear in style-src: ' + JSON.stringify(policy['style-src']));
      assert(policy['font-src'].includes('https://cdn.fonts.example'),
        'relative @font-face url(../files/inter.woff2) must resolve against stylesheet URL: ' + JSON.stringify(policy['font-src']));
      assert(policy['img-src'].includes('https://cdn.fonts.example'),
        'relative url(images/hero.png) in imported CDN CSS must resolve against stylesheet URL: ' + JSON.stringify(policy['img-src']));
    },
  },
  {
    name: 'csp: mixed same-origin and cross-origin frame-src/worker-src/object-src preserve self',
    fn: async () => {
      const policy = await csp.derive({
        'index.html':
          '<iframe src="/embed/local.html"></iframe>' +
          '<iframe src="https://player.example.com/v/1"></iframe>' +
          '<object data="/docs/spec.pdf"></object>' +
          '<object data="https://cdn.example.com/a.swf"></object>' +
          '<script src="app.js"></script>',
        'app.js':
          'new Worker("/sw.js");\n' +
          'new Worker("https://workers.example.com/bg.js");\n',
      }, { contextUrl: 'https://app.example.com/' });
      assert(policy['frame-src'].includes("'self'") && policy['frame-src'].includes('https://player.example.com'),
        'mixed frame-src must keep self and cross-origin: ' + JSON.stringify(policy['frame-src']));
      assert(policy['worker-src'].includes("'self'") && policy['worker-src'].includes('https://workers.example.com'),
        'mixed worker-src must keep self and cross-origin: ' + JSON.stringify(policy['worker-src']));
      assert(policy['object-src'].includes("'self'") && policy['object-src'].includes('https://cdn.example.com'),
        'mixed object-src must keep self and cross-origin: ' + JSON.stringify(policy['object-src']));
    },
  },
  {
    name: 'csp: same-origin resolved ES imports and absolute URLs collapse into self when contextUrl matches',
    fn: async () => {
      const mockFetch = async (url) => {
        if (url === 'https://site.example/app.js') {
          return { ok: true, status: 200, text: async () => 'import { run } from "./chunk.js"; run();' };
        }
        if (url === 'https://site.example/chunk.js') {
          return { ok: true, status: 200, text: async () => 'export function run() { fetch("https://site.example/api"); fetch("https://api.other.example/v1"); }' };
        }
        return { ok: false, status: 404, text: async () => '' };
      };
      const policy = await csp.derive({
        'index.html': '<script type="module" src="/app.js"></script>',
      }, {
        contextUrl: 'https://site.example/',
        fetchExternal: { fetch: mockFetch },
      });
      assertEqual(JSON.stringify(policy['script-src']), JSON.stringify(["'self'"]),
        'same-origin resolved ES import must not duplicate page origin in script-src: ' + JSON.stringify(policy['script-src']));
      assertEqual(JSON.stringify(policy['connect-src']), JSON.stringify(["'self'", 'https://api.other.example']),
        'same-origin absolute fetch URL must collapse into self while keeping cross-origin: ' + JSON.stringify(policy['connect-src']));
    },
  },
  {
    name: 'csp: relative path/query prefixes lock to self while scheme-ambiguous prefixes remain wildcard',
    fn: async () => {
      const safeRel = await csp.derive({
        'app.js': [
          'var id = location.hash.slice(1);',
          'fetch("vote?id=" + id + "&js=t");',
          'fetch("api/v1/" + id);',
          'fetch("./items/" + id);',
          'fetch("?q=" + id);',
          'var s = document.createElement("script");',
          's.src = "chunks/" + id + ".js";',
          'document.head.appendChild(s);',
        ].join('\n'),
      }, { contextUrl: 'https://site.example/page/' });
      assertEqual(JSON.stringify(safeRel['connect-src']), JSON.stringify(["'self'"]),
        'relative path/query dynamic fetches must lock to self: ' + JSON.stringify(safeRel['connect-src']));
      assertEqual(JSON.stringify(safeRel['script-src']), JSON.stringify(["'self'"]),
        'relative path dynamic script.src must lock to self without wildcard: ' + JSON.stringify(safeRel['script-src']));

      // Adversarial unlocked prefixes that can still become cross-origin URLs MUST stay `*`.
      const unlockedCases = [
        'fetch("http" + location.hash.slice(1));',
        'fetch("http:" + location.hash.slice(1));',
        'fetch("https://cdn" + location.hash.slice(1));',
        'fetch("//" + location.hash.slice(1));',
        'fetch("\\\\" + location.hash.slice(1));',
      ];
      for (let i = 0; i < unlockedCases.length; i++) {
        const pol = await csp.derive({ 'app.js': unlockedCases[i] }, { contextUrl: 'https://site.example/' });
        assert(pol['connect-src'].includes('*'),
          'unlocked prefix #' + i + ' must remain wildcard *: ' + JSON.stringify(pol['connect-src']));
      }
    },
  },
  {
    name: 'csp & taintReport: trace.contextUrl is inherited automatically by fromTrace() and reproducers',
    fn: async () => {
      const rootApi = require('../index.js');
      const html = [
        '<!doctype html>',
        '<link rel="stylesheet" href="https://app.example/styles.css">',
        '<img src="https://app.example/logo.png" srcset="https://app.example/logo@2x.png 2x, https://cdn.example/hi.png 3x">',
        '<style>@font-face { font-family: A; src: url("https://app.example/f.woff2"); }</style>',
        '<script>document.body.innerHTML = location.hash.slice(1);</script>',
      ].join('\n');
      const trace = await rootApi.analyze({ 'index.html': html }, {
        contextUrl: 'https://app.example/home',
      });
      assertEqual(trace.contextUrl, 'https://app.example/home', 'trace preserves contextUrl');

      // Calling fromTrace(trace) WITHOUT repeating { contextUrl } must still
      // collapse same-origin HTML, CSS, and srcset URLs into `'self'`.
      const pol = csp.fromTrace(trace);
      assertEqual(JSON.stringify(pol['style-src']), JSON.stringify(["'self'"]),
        'same-origin stylesheet collapses to self: ' + JSON.stringify(pol['style-src']));
      assertEqual(JSON.stringify(pol['font-src']), JSON.stringify(["'self'"]),
        'same-origin @font-face url collapses to self: ' + JSON.stringify(pol['font-src']));
      assertEqual(JSON.stringify(pol['img-src']), JSON.stringify(["'self'", 'https://cdn.example']),
        'same-origin img/srcset collapses to self while preserving cross-origin: ' + JSON.stringify(pol['img-src']));

      // taintReport.analyze(trace) inherits trace.contextUrl for PoC exploitUrl & reproducer.
      const report = await rootApi.security.taintReport.analyze(trace);
      assert(report.flows.length >= 1, 'finds innerHTML taint flow');
      const poc = report.flows[0].poc;
      assert(poc && poc.exploitUrl && poc.exploitUrl.startsWith('https://app.example/home#'),
        'exploitUrl inherits trace.contextUrl: ' + JSON.stringify(poc && poc.exploitUrl));
      assert(typeof poc.reproducer === 'string' && poc.reproducer.includes('https://app.example/home#'),
        'reproducer script inherits trace.contextUrl');
    },
  },
  {
    name: 'csp: dynamic innerHTML concat templates extract static and origin-locked iframe/img origins without bogus slot URLs',
    fn: async () => {
      const src = [
        'var msg = encodeURI("hello world").replace("%20", "+");',
        'var html = "<iframe src=https://gh.example/btn?t=star></iframe>" +',
        '  "<iframe src=https://tw.example/share?url=" + location.origin + "&text=" + msg + "></iframe>" +',
        '  "<img src=\\"" + location.hash.slice(1) + "\\">";',
        'document.body.innerHTML = html;',
      ].join('\n');
      const pol = await csp.derive({ 'app.js': src }, { contextUrl: 'https://app.example/' });
      assert(pol['frame-src'].includes('https://gh.example'),
        'static iframe origin inside dynamic innerHTML must be extracted: ' + JSON.stringify(pol['frame-src']));
      assert(pol['frame-src'].includes('https://tw.example'),
        'origin-locked dynamic iframe URL inside dynamic innerHTML must be extracted: ' + JSON.stringify(pol['frame-src']));
      assert(!pol['img-src'].some(o => o.includes('JSA_DYN_SLOT')),
        'unlocked dynamic slot must never leak sentinel into img-src: ' + JSON.stringify(pol['img-src']));
    },
  },
  {
    name: 'csp: static HTML resource directives report 1-based line and 0-based col (including srcdoc host iframe)',
    fn: async () => {
      const html = [
        '<!doctype html>',
        '<html><head>',
        '  <script src="https://cdn.example/app.js"></script>',
        '</head><body>',
        '  <iframe srcdoc="<img src=\'https://img.example/pic.png\'>"></iframe>',
        '</body></html>',
      ].join('\n');
      const pol = await csp.derive({ 'index.html': html }, { contextUrl: 'https://app.example/' });
      const sc = pol.meta.sources['script-src'].find(s => s.origin === 'https://cdn.example');
      assert(sc && sc.site, 'script-src site recorded');
      assertEqual(sc.site.line, 3, 'script tag is on line 3');
      assertEqual(sc.site.col, 2, 'script tag starts at col 2');
      const im = pol.meta.sources['img-src'].find(s => s.origin === 'https://img.example');
      assert(im && im.site, 'srcdoc img-src site recorded');
      assertEqual(im.site.line, 5, 'srcdoc resource points to host iframe line 5');
      assertEqual(im.site.col, 2, 'srcdoc resource points to host iframe col 2');
    },
  },
  {
    name: 'csp: CSS resource lexer extracts @import, url(), image-set(), @font-face, ignores comments/strings, and deduplicates data: origins',
    fn: async () => {
      const css = [
        '/* url(https://commented.example/bad.png) @import "https://commented.example/bad.css"; */',
        '@import "https://styles.example/a.css";',
        '@import url("https://styles.example/a.css");',
        '@font-face { font-family: F; src: url(https://fonts.example/f1) format("woff2"); }',
        '.a { content: "url(https://string.example/bad.png)"; background: url("data:image/svg+xml,%3Csvg%20id=1%3E"); }',
        '.b { background: url("data:image/svg+xml,%3Csvg%20id=2%3E"); }',
        '.c { background-image: -webkit-image-set(url("https://img1.example/a.png") 1x, "https://img2.example/b.png" 2x); }',
      ].join('\n');
      const html = '<!doctype html><html><head><style>' + css + '</style></head><body></body></html>';
      const pol = await csp.derive({ 'index.html': html }, { contextUrl: 'https://app.example/' });
      assert(pol['style-src'].includes('https://styles.example'), 'style-src extracts @import');
      assert(!pol['style-src'].includes('https://commented.example'), 'commented @import ignored');
      assert(pol['font-src'].includes('https://fonts.example'), 'extensionless @font-face routes to font-src');
      assert(pol['img-src'].includes('data:'), 'data: SVG background extracted');
      assert(pol['img-src'].includes('https://img1.example'), 'image-set url() extracted');
      assert(pol['img-src'].includes('https://img2.example'), 'image-set bare string extracted');
      assert(!pol['img-src'].includes('https://commented.example'), 'commented url() ignored');
      assert(!pol['img-src'].includes('https://string.example'), 'CSS string content url() ignored');
      const dataEntries = pol.meta.sources['img-src'].filter(s => s.origin === 'data:');
      assertEqual(dataEntries.length, 1, 'duplicate data: origins in same stylesheet deduplicated');
    },
  },
  {
    name: 'csp: CSS resource scanner handles @font-face inside @media and ignores identifier-prefixed url/src functions',
    fn: async () => {
      const css = [
        '@media screen {',
        '  @font-face { font-family: M; src: url(https://mediafont.example/f); }',
        '  .after { background: url(https://afterfont.example/bg.png); }',
        '}',
        '.custom { --x: my-url(https://fake1.example/a.png); --y: data-src("https://fake2.example/b.png"); }',
        '.ok { background-image: image-set("https://imgset.example/p.avif" type("image/avif") 1x); }',
      ].join('\n');
      const html = '<!doctype html><html><head><style>' + css + '</style></head><body></body></html>';
      const pol = await csp.derive({ 'index.html': html }, { contextUrl: 'https://app.example/' });
      assert(pol['font-src'].includes('https://mediafont.example'), '@font-face inside @media routes to font-src');
      assert(!pol['img-src'].includes('https://mediafont.example'), '@font-face font must not leak into img-src');
      assert(pol['img-src'].includes('https://afterfont.example'), 'rule after @font-face inside @media routes to img-src');
      assert(pol['img-src'].includes('https://imgset.example'), 'image-set bare string extracted and type() MIME ignored');
      assert(!pol['img-src'].includes('https://fake1.example'), 'identifier-prefixed my-url() ignored');
      assert(!pol['img-src'].includes('https://fake2.example'), 'identifier-prefixed data-src() ignored');
    },
  },
  {
    name: 'csp: SVGUseElement/SVGImageElement selectors route href to img-src and Cache.addAll inspects widened array elements',
    fn: async () => {
      const code = [
        'document.querySelector(".theme-icon use").setAttribute("href", "https://icons.example/sprite.svg#sun");',
        'const svgImg = document.createElementNS("http://www.w3.org/2000/svg", "image");',
        'svgImg.setAttribute("href", "https://svgimg.example/pic.png");',
        'function cacheAll(i) {',
        '  const urls = [];',
        '  urls[i] = "https://cache-dyn.example/asset.js";',
        '  caches.open("v1").then(c => c.addAll(urls));',
        '}',
        'window.cacheAll = cacheAll;',
      ].join('\n');
      const pol = await csp.derive({ 'app.js': code }, { contextUrl: 'https://app.example/', z3: false });
      assert(pol['img-src'].includes('https://icons.example'), 'SVG <use> selector href routes to img-src');
      assert(pol['img-src'].includes('https://svgimg.example'), 'SVG <image> createElementNS href routes to img-src');
      assert(pol['connect-src'].includes('https://cache-dyn.example'), 'Cache.addAll widened element URL routes to connect-src');
      assert(!pol['connect-src'].includes('*'), 'Cache.addAll with statically known widened origin should not wildcard connect-src');
    },
  },
  {
    name: 'csp: resolves relative import.meta.url against contextUrl, routes generic getElementById/querySelector tags, and tracks rel on generic links',
    fn: async () => {
      const files = {
        'index.html': '<!doctype html><html><body><img id="hero"><iframe id="frame" class="embed"></iframe><link id="pre"><script type="module" src="assets/app.js"></script></body></html>',
        'assets/app.js': [
          'const chunkUrl = new URL("./chunk.js", import.meta.url).href;',
          'const s = document.createElement("script");',
          's.src = chunkUrl;',
          'document.getElementById("hero").setAttribute("src", "https://img-id.example/a.png");',
          'document.querySelector("iframe.embed").setAttribute("src", "https://frame-qs.example/e");',
          'const pre = document.getElementById("pre");',
          'pre.setAttribute("rel", "preconnect");',
          'pre.setAttribute("href", "https://preconnect.example/");',
        ].join('\n'),
      };
      const pol = await csp.derive(files, { contextUrl: 'https://app.example/index.html', z3: false });
      assert(pol['script-src'].includes("'self'") && !pol['script-src'].includes('*'),
        'relative import.meta.url locks script-src to self without wildcard: ' + JSON.stringify(pol['script-src']));
      assert(pol['img-src'].includes('https://img-id.example'), 'getElementById("hero") routes src to img-src via tagById');
      assert(pol['frame-src'].includes('https://frame-qs.example'), 'querySelector("iframe.embed") routes src to frame-src');
      assert(!pol['style-src'].includes('https://preconnect.example'), 'rel=preconnect on generic <link> must not pollute style-src');
    },
  },
];

module.exports = { tests };

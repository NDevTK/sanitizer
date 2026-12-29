// csp-and-fetch-completeness.test.js — Behavioral tests for CSP3 completeness
// (URL.searchParams->URL.href sync, Range.createContextualFragment, srcdoc
// isolation, Location.host/hostname origin locking, SVG feImage, dynamic
// setProperty URL extraction, legacy background, OfflineAudioContext,
// HTMLStyleElement textContent) and fetch-trace accuracy (assumptionIds,
// inline-script WebSocket.send correlation, branched XHR epochs, Node https,
// opaque fetch init method, browser new Request, dynamic Headers/FormData).

'use strict';

const csp = require('../consumers/csp-derive.js');
const ft = require('../consumers/fetch-trace.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'URL.searchParams mutations sync owning URL.href for CSP and fetch-trace without wildcarding',
    fn: async () => {
      const staticCode = [
        'const u = new URL("https://api.example.com/items?a=1");',
        'u.searchParams.set("b", "2");',
        'u.searchParams.append("c", "3");',
        'u.searchParams.delete("a");',
        'fetch(u.href);',
      ].join('\n');
      const staticPolicy = await csp.derive(staticCode, { contextUrl: 'https://app.example.com/' });
      const staticConnect = staticPolicy['connect-src'] || [];
      assert(staticConnect.includes('https://api.example.com'),
        'static searchParams sync keeps exact connect-src origin: ' + JSON.stringify(staticConnect));
      assert(!staticConnect.includes('*') && !staticConnect.includes('https:'),
        'static searchParams sync must not widen connect-src: ' + JSON.stringify(staticConnect));

      const staticSites = await ft.trace(staticCode, { contextUrl: 'https://app.example.com/' });
      assertEqual(staticSites.length, 1);
      assertEqual(staticSites[0].url, 'https://api.example.com/items?b=2&c=3');
      assert(staticSites[0].queryKeys.includes('b') && staticSites[0].queryKeys.includes('c') &&
        !staticSites[0].queryKeys.includes('a'),
        'static searchParams sync keeps exact queryKeys: ' + JSON.stringify(staticSites[0].queryKeys));

      const dynCode = [
        'const u = new URL("https://api.example.com/search");',
        'u.searchParams.set("q", location.hash.slice(1));',
        'fetch(u.href);',
      ].join('\n');
      const dynPolicy = await csp.derive(dynCode, { contextUrl: 'https://app.example.com/' });
      const dynConnect = dynPolicy['connect-src'] || [];
      assert(dynConnect.includes('https://api.example.com'),
        'dynamic searchParams sync preserves exact origin: ' + JSON.stringify(dynConnect));
      assert(!dynConnect.includes('*') && !dynConnect.includes('https:'),
        'dynamic searchParams sync must not widen to wildcard/scheme: ' + JSON.stringify(dynConnect));

      const dynSites = await ft.trace(dynCode, { contextUrl: 'https://app.example.com/' });
      assertEqual(dynSites.length, 1);
      assert(dynSites[0].urlPattern && dynSites[0].urlPattern.startsWith('https://api.example.com/search'),
        'dynamic searchParams sync preserves urlPattern prefix: ' + dynSites[0].urlPattern);
    },
  },
  {
    name: 'Range.createContextualFragment tracks external and inline scripts in CSP',
    fn: async () => {
      const code = [
        'const r = document.createRange();',
        'r.createContextualFragment(\'<script src="https://cdn.example.com/lib.js"></script>\');',
      ].join('\n');
      const p1 = await csp.derive(code, { contextUrl: 'https://app.example.com/' });
      const s1 = p1['script-src'] || [];
      assert(s1.includes('https://cdn.example.com'),
        'createContextualFragment external script origin captured: ' + JSON.stringify(s1));

      const inlineCode = [
        'const r = document.createRange();',
        'r.createContextualFragment(\'<script>window.x = 1;</script>\');',
      ].join('\n');
      const p2 = await csp.derive(inlineCode, { contextUrl: 'https://app.example.com/' });
      const s2 = p2['script-src'] || [];
      assert(s2.includes("'unsafe-inline'") || p2['report-unsafe-inline-script'],
        'createContextualFragment inline script marks unsafe-inline-script: ' + JSON.stringify(p2));
    },
  },
  {
    name: 'iframe srcdoc: static inert markup avoids unsafe-inline-script and inner <base> stays isolated',
    fn: async () => {
      const inertHtml = [
        '<!doctype html><html><head><base href="https://outer.example.com/app/"></head><body>',
        '<iframe srcdoc="<base href=&quot;https://evil.example.com/&quot;><p>Hello</p>"></iframe>',
        '<img src="logo.png">',
        '</body></html>',
      ].join('\n');
      const pInert = await csp.derive(inertHtml, {
        isHtml: true,
        contextUrl: 'https://app.example.com/',
      });
      assert(!pInert['report-unsafe-inline-script'],
        'static inert srcdoc must not force report-unsafe-inline-script: ' + JSON.stringify(pInert));
      const imgInert = pInert['img-src'] || [];
      assert(imgInert.includes('https://outer.example.com'),
        'outer <base> resolves outer img-src: ' + JSON.stringify(imgInert));
      assert(!imgInert.includes('https://evil.example.com'),
        'srcdoc <base> must not hijack outer document <base>: ' + JSON.stringify(imgInert));

      const scriptSrcdocHtml = '<iframe srcdoc="<script>console.log(1)</script>"></iframe>';
      const pScript = await csp.derive(scriptSrcdocHtml, {
        isHtml: true,
        contextUrl: 'https://app.example.com/',
      });
      assert(pScript['report-unsafe-inline-script'],
        'static srcdoc containing <script> must require report-unsafe-inline-script');

      const dynSrcdoc = 'const f = document.createElement("iframe"); f.srcdoc = location.hash;';
      const pDyn = await csp.derive(dynSrcdoc, { contextUrl: 'https://app.example.com/' });
      assert(pDyn['report-unsafe-inline-script'],
        'dynamic iframe.srcdoc write must require report-unsafe-inline-script');
    },
  },
  {
    name: 'Location.host / hostname / protocol formulas lock CSP origins soundly without suffix spoofing',
    fn: async () => {
      const safeCode = [
        'new WebSocket("wss://" + location.host + "/ws");',
        'fetch("https://" + location.hostname + ":8443/api/v1");',
        'fetch(location.protocol + "//" + location.host + "/same");',
      ].join('\n');
      const safePolicy = await csp.derive(safeCode, { contextUrl: 'https://app.example.com:443/index.html' });
      const connect = safePolicy['connect-src'] || [];
      assert(connect.includes('wss://app.example.com'),
        'wss:// + location.host locks exact wss origin: ' + JSON.stringify(connect));
      assert(connect.includes('https://app.example.com:8443'),
        'https:// + location.hostname + :8443 locks exact host+port origin: ' + JSON.stringify(connect));
      assert(connect.includes("'self'"),
        'location.protocol + // + location.host locks self: ' + JSON.stringify(connect));
      assert(!connect.includes('*') && !connect.includes('wss:') && !connect.includes('https:'),
        'locked location formulas must not widen connect-src: ' + JSON.stringify(connect));

      const spoofCode = 'new WebSocket("wss://" + location.host + ".evil.com/ws");';
      const spoofPolicy = await csp.derive(spoofCode, { contextUrl: 'https://app.example.com/' });
      const spoofConnect = spoofPolicy['connect-src'] || [];
      assert(!spoofConnect.includes('wss://app.example.com'),
        'location.host + ".evil.com" must NOT falsely lock to app.example.com: ' + JSON.stringify(spoofConnect));
      assert(spoofConnect.includes('wss:') || spoofConnect.includes('*'),
        'unterminated authority widens soundly: ' + JSON.stringify(spoofConnect));
    },
  },
  {
    name: 'CSP covers SVG feImage, dynamic style.setProperty url(), legacy background, style textContent, and OfflineAudioContext',
    fn: async () => {
      const html = [
        '<!doctype html><html><head><style id="theme"></style></head><body>',
        '<table background="https://bg.example.com/tile.png"><tr><td>x</td></tr></table>',
        '<script>',
        '  const fe = document.createElementNS("http://www.w3.org/2000/svg", "feImage");',
        '  fe.setAttribute("href", "https://svg.example.com/filter.png");',
        '  const prop = location.hash ? "background-image" : "mask-image";',
        '  document.body.style.setProperty(prop, "url(https://cssimg.example.com/a.png)");',
        '  document.body.style.setProperty(prop, "none");',
        '  document.getElementById("theme").textContent = "@import url(https://fonts.example.com/f.css);";',
        '  const oac = new OfflineAudioContext(1, 44100, 44100);',
        '  oac.audioWorklet.addModule("https://audio.example.com/proc.js");',
        '</script></body></html>',
      ].join('\n');
      const p = await csp.derive(html, { isHtml: true, contextUrl: 'https://app.example.com/' });
      const img = p['img-src'] || [];
      const style = p['style-src'] || [];
      const script = p['script-src'] || [];
      assert(img.includes('https://bg.example.com'), 'legacy table background -> img-src: ' + JSON.stringify(img));
      assert(img.includes('https://svg.example.com'), 'SVG feImage href -> img-src: ' + JSON.stringify(img));
      assert(img.includes('https://cssimg.example.com'), 'dynamic setProperty url() -> img-src: ' + JSON.stringify(img));
      assert(!img.includes('*'), 'non-URL dynamic setProperty value must not wildcard img-src: ' + JSON.stringify(img));
      assert(style.includes('https://fonts.example.com'),
        'HTMLStyleElement textContent @import -> style-src: ' + JSON.stringify(style));
      assert(script.includes('https://audio.example.com'),
        'OfflineAudioContext.audioWorklet.addModule -> script-src: ' + JSON.stringify(script));
    },
  },
  {
    name: 'fetch-trace: assumptionIds surface on opaque network calls and WebSocket.send correlates inside HTML inline scripts',
    fn: async () => {
      const opaqueSites = await ft.trace('const u = unknownEndpoint(); fetch(u);');
      assertEqual(opaqueSites.length, 1);
      assert(Array.isArray(opaqueSites[0].assumptionIds) && opaqueSites[0].assumptionIds.length > 0,
        'opaque URL fetch exposes assumptionIds: ' + JSON.stringify(opaqueSites[0].assumptionIds));

      const html = [
        '<!doctype html><html><body>',
        '<script>',
        '  const ws = new WebSocket("wss://chat.example.com/socket");',
        '  ws.send("hello");',
        '  ws.send("world");',
        '</script>',
        '</body></html>',
      ].join('\n');
      const wsSites = await ft.trace(html, { isHtml: true, contextUrl: 'https://app.example.com/' });
      const ws = wsSites.find(s => s.api === 'WebSocket');
      assert(ws, 'WebSocket site found inside HTML inline script');
      assertEqual(ws.url, 'wss://chat.example.com/socket');
      assert(ws.body && ws.body.includes('hello') && ws.body.includes('world'),
        'inline-script WebSocket.send payloads correlate and join: ' + JSON.stringify(ws.body));
    },
  },
  {
    name: 'fetch-trace: branched XHR open preserves both epochs, joins multi-send bodies, and tracks dynamic setRequestHeader',
    fn: async () => {
      const code = [
        'const x = new XMLHttpRequest();',
        'if (location.search) {',
        '  x.open("GET", "/api/a");',
        '} else {',
        '  x.open("POST", "/api/b");',
        '}',
        'x.setRequestHeader("X-Static", "1");',
        'x.setRequestHeader(location.hash.slice(1), "secret");',
        'if (window.flag) { x.send("first"); } else { x.send("second"); }',
      ].join('\n');
      const sites = await ft.trace(code, { contextUrl: 'https://app.example.com/' });
      const a = sites.find(s => s.url === '/api/a');
      const b = sites.find(s => s.url === '/api/b');
      assert(a && b, 'both mutually-exclusive XHR open sites reported: ' + JSON.stringify(sites.map(s => s.url)));
      for (const site of [a, b]) {
        assert(site.headers && site.headers['X-Static'] === '1',
          site.url + ' carries static header: ' + JSON.stringify(site.headers));
        assert(site.headers && site.headers['<dynamic>'] === 'secret',
          site.url + ' carries dynamic header key: ' + JSON.stringify(site.headers));
        assert(site.body && site.body.includes('first') && site.body.includes('second'),
          site.url + ' joins both send() payloads: ' + JSON.stringify(site.body));
      }
    },
  },
  {
    name: 'fetch-trace: Node https.get uses https://, opaque fetch init reports dynamic method, browser Request surfaces, and dynamic Headers/FormData emit <dynamic>',
    fn: async () => {
      const nodeCode = [
        'const https = require("https");',
        'https.get({ hostname: "api.example.com", path: "/v1/items" });',
      ].join('\n');
      const nodeSites = await ft.trace(nodeCode, { platform: 'node' });
      const hs = nodeSites.find(s => s.api === 'https.get');
      assert(hs, 'Node https.get site found: ' + JSON.stringify(nodeSites.map(s => s.api)));
      assertEqual(hs.url, 'https://api.example.com/v1/items');
      assertEqual(hs.method, 'GET');

      const browserCode = [
        'fetch("/api/opaque", unknownOptions());',
        'const standalone = new Request("https://unused.example.com/probe", { method: "DELETE" });',
        'const req = new Request("https://api.example.com/item", { method: "PUT" });',
        'fetch(req);',
        'const h = new Headers();',
        'h.set(location.hash.slice(1), "tok");',
        'const fd = new FormData();',
        'fd.append(location.search.slice(1), "val");',
        'fetch("/api/dyn", { method: "POST", headers: h, body: fd });',
      ].join('\n');
      const sites = await ft.trace(browserCode, { contextUrl: 'https://app.example.com/' });

      const op = sites.find(s => s.url === '/api/opaque');
      assert(op, 'opaque-init fetch site found');
      assertEqual(op.method, 'GET | <dynamic>');

      assert(!sites.some(s => s.url === 'https://unused.example.com/probe'),
        'standalone new Request() without fetch() must not produce a FetchCallSite');
      const reqSite = sites.find(s => s.url === 'https://api.example.com/item');
      assert(reqSite, 'fetch(new Request(...)) site found: ' + JSON.stringify(sites.map(s => s.url)));
      assertEqual(reqSite.api, 'fetch');
      assertEqual(reqSite.method, 'PUT');

      const dyn = sites.find(s => s.url === '/api/dyn');
      assert(dyn, 'dynamic Headers/FormData fetch site found');
      assert(dyn.headers && dyn.headers['<dynamic>'] === 'tok',
        'dynamic Headers.set surfaces <dynamic>: ' + JSON.stringify(dyn.headers));
      assert(dyn.bodyFields && dyn.bodyFields['<dynamic>'] === 'val',
        'dynamic FormData.append surfaces <dynamic>: ' + JSON.stringify(dyn.bodyFields));
    },
  },
];

module.exports = { tests };

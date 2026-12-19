// Monaco Editor initialization and multi-file project support.
(function () {
  'use strict';
  
  require.config({
    paths: { vs: 'https://cdnjs.cloudflare.com/ajax/libs/monaco-editor/0.58.0/min/vs' }
  });

  require(['vs/editor/editor.main'], function () {
    var defaultInput = '<div style="position: fixed; z-index: -99; width: 100%; height: 100%">\n  <iframe credentialless loading="lazy" id="background" title="background" sandbox="allow-scripts" frameborder="0" height="100%" width="100%" src="https://ndevtk.github.io/Dynamic-Random/"></iframe>\n</div>\n<button onclick="alert(\'hello\')">Greet</button>\n<script>\nvar items = [\'Home\', \'About\', \'Contact\', location.search];\nvar html = \'<nav>\';\nfor (var i = 0; i < items.length; i++) {\n  html += \'<a href="/\' + items[i].toLowerCase() + \'"\' + \'>\' + items[i] + \'</a>\';\n}\nhtml += \'</nav>\';\ndocument.body.innerHTML = html;\n\nvar postMessageHandler = function(msg) {\n  var content = msg.data;\n  var msgObj = eval(content);\n  if (msgObj && msgObj.isActive) {\n    document.write("PostMessage arrived!");\n  }\n}\nwindow.addEventListener(\'message\', postMessageHandler, false);\n\nvar redirect = location.hash.slice(1);\nlocation.href = redirect;\n\nvar frame = document.createElement(\'iframe\');\nframe.src = redirect;\ndocument.body.appendChild(frame);\n<\/script>';

    var DEMO_PRESETS = {
      'default': {
        label: '',
        files: { 'example.html': defaultInput },
      },
      'json-postmessage': {
        label: 'Demo: JSON.parse + postMessage',
        files: {
          'widget.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <div id="status">Waiting for commands...</div>',
            '  <script>',
            '    window.addEventListener("message", function (ev) {',
            '      var msg = JSON.parse(ev.data);',
            '      if (msg.type === "render") {',
            '        document.getElementById("status").innerHTML = msg.html;',
            '      } else if (msg.type === "run") {',
            '        eval(msg.code);',
            '      }',
            '    });',
            '',
            '    var cfg = JSON.parse(localStorage.getItem("widget_cfg"));',
            '    if (cfg && cfg.mode === "redirect") {',
            '      location.href = cfg.target;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'urlsearchparams': {
        label: 'Demo: URLSearchParams + Map',
        files: {
          'search.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <section id="results"></section>',
            '  <script>',
            '    var params = new URLSearchParams(location.search);',
            '    var mode = params.get("mode");',
            '    var query = params.get("q");',
            '',
            '    var cache = new Map();',
            '    cache.set("query", query);',
            '    cache.set("safe", "static-label");',
            '',
            '    if (mode === "html") {',
            '      var box = document.getElementById("results");',
            '      box.insertAdjacentHTML("beforeend", "<div class=\\"hit\\">" + cache.get("query") + "</div>");',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'state-machine': {
        label: 'Demo: Cross-Handler State Machine',
        files: {
          'channel.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <div id="stage"></div>',
            '  <script>',
            '    var state = { active: false };',
            '    window.addEventListener("message", function (a) {',
            '      if (a.data === "flip") {',
            '        state.active = true;',
            '      }',
            '    });',
            '    window.addEventListener("message", function (b) {',
            '      if (state.active && b.data.code) {',
            '        eval(b.data.code);',
            '      }',
            '    });',
            '',
            '    var stage = document.getElementById("stage");',
            '    stage.dataset.banner = location.hash.slice(1);',
            '    stage.innerHTML = stage.dataset.banner;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'network-csp': {
        label: 'Demo: Fetch, CSP & Inline Handlers',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <iframe src="https://ndevtk.github.io/Dynamic-Random/"></iframe>',
            '  <button onclick="openPreview(location.hash.slice(1))">Preview</button>',
            '  <div id="preview"></div>',
            '  <script src="api.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'api.js': [
            'function openPreview(raw) {',
            '  document.getElementById("preview").innerHTML = "<div class=\\"card\\">" + raw + "</div>";',
            '}',
            '',
            'fetch("https://api.example.com/v1/search?q=demo&lang=en", {',
            '  method: "POST",',
            '  headers: { "Content-Type": "application/json", "X-Client": "analyzer" },',
            '  body: JSON.stringify({ query: "hello" }),',
            '});',
            '',
            'var sock = new WebSocket("wss://stream.example.com/live");',
          ].join('\n'),
        },
      },
      'es-modules': {
        label: 'Demo: ES Modules + Proxy + sessionStorage',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <a class="nav-link" href="#">Profile</a>',
            '  <div id="card"></div>',
            '  <iframe class="preview"></iframe>',
            '  <script type="module" src="./main.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'store.js': [
            'export function readSessionPref(key) {',
            '  return sessionStorage.getItem(key);',
            '}',
            '',
            'export function wrapConfig(base) {',
            '  return new Proxy(base, {',
            '    get(target, prop) {',
            '      return target[prop];',
            '    },',
            '  });',
            '}',
          ].join('\n'),
          'renderer.js': [
            'export function renderCard(html) {',
            '  document.getElementById("card").innerHTML = "<section>" + html + "</section>";',
            '}',
            '',
            'export function updateTargets(nextUrl, frameUrl) {',
            '  document.querySelector("a.nav-link").href = nextUrl;',
            '  document.querySelector("iframe.preview").src = frameUrl;',
            '}',
          ].join('\n'),
          'main.js': [
            'import { readSessionPref, wrapConfig } from "./store.js";',
            'import { renderCard, updateTargets } from "./renderer.js";',
            '',
            'const cfg = wrapConfig({',
            '  bio: readSessionPref("user_bio"),',
            '  next: location.hash.slice(1),',
            '});',
            '',
            'renderCard(cfg.bio);',
            'updateTargets(cfg.next, cfg.next);',
          ].join('\n'),
        },
      },
      'jwt-decoder': {
        label: 'Demo: JWT (split + atob + JSON) & Cookie',
        primary: 'app.js',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<head>',
            '  <link rel="stylesheet" href="theme.css">',
            '</head>',
            '<body>',
            '  <div id="banner"></div>',
            '  <div id="themeBox"></div>',
            '  <img id="avatar" alt="avatar">',
            '  <script src="app.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'theme.css': [
            '@import url("https://fonts.example.com/ui.css");',
            '.hero { background-image: url("https://assets.example.com/bg.webp"); }',
          ].join('\n'),
          'app.js': [
            '// Multi-stage JWT-like fragment decoder: split(".") + atob() + JSON.parse()',
            'const parts = location.hash.slice(1).split(".");',
            'if (parts[0] === "hdr") {',
            '  const payload = JSON.parse(atob(parts[1]));',
            '  if (payload.role === "admin") {',
            '    document.getElementById("banner").innerHTML = payload.banner;',
            '  }',
            '}',
            '',
            '// Named cookie extraction: PoC targets exact `theme=` cookie',
            'const m = document.cookie.match(/theme=([^;]+)/);',
            'if (m) {',
            '  document.getElementById("themeBox").innerHTML = m[1];',
            '}',
            '',
            '// Safe: <img id="avatar"> resolved via index.html schema (not an XSS sink)',
            'document.getElementById("avatar").setAttribute("src", location.hash.slice(1));',
            '',
            '// Live Headers + fetch endpoint discovery (with Copy cURL)',
            'const headers = new Headers({ "Accept": "application/json" });',
            'headers.set("X-App", "analyzer-demo");',
            'fetch("https://api.example.com/v2/session", { method: "POST", headers, body: "{\\"ping\\":true}" });',
          ].join('\n'),
        },
      },
      'security-guards': {
        label: 'Demo: Regex Guards, URL Protocol & Escapers',
        primary: 'guards.js',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <div id="safeBox"></div>',
            '  <div id="bio"></div>',
            '  <script src="guards.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'guards.js': [
            '// 1. Safe: complete HTML escaper (0 false positives)',
            'const escMap = { "<": "&lt;", ">": "&gt;", "&": "&amp;", "\\"": "&quot;", "\'": "&#39;" };',
            'const escaped = location.hash.slice(1).replace(/[<>&"\']/g, c => escMap[c]);',
            'document.getElementById("safeBox").innerHTML = escaped;',
            '',
            '// 2. Safe: URL protocol allowlist (0 false positives)',
            'const raw = location.hash.slice(1);',
            'const parsed = new URL(raw, location.href);',
            'if (parsed.protocol === "https:" || parsed.protocol === "http:") {',
            '  location.href = parsed.href;',
            '}',
            '',
            '// 3. Vulnerable: missing ^ anchor on URL regex -> #javascript:alert(1)//https://',
            'if (/https:\\/\\//.test(raw)) {',
            '  location.href = raw;',
            '}',
            '',
            '// 4. Vulnerable: denylist forgot data: scheme -> #data:text/html,<script>alert(1)<\\/script>',
            'if (parsed.protocol !== "javascript:") {',
            '  location.href = parsed.href;',
            '}',
            '',
            '// 5. Vulnerable: structured nested JSON from fetch().then(r => r.json())',
            'fetch("https://api.example.com/profile")',
            '  .then(r => r.json())',
            '  .then(d => {',
            '    if (d.role === "admin") document.getElementById("bio").innerHTML = d.user.bio;',
            '  });',
          ].join('\n'),
        },
      },
      'trusted-types': {
        label: 'Demo: Trusted Types, Allowlists & Map-Join',
        primary: 'app.js',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <div id="safe"></div>',
            '  <div id="card"></div>',
            '  <div id="list"></div>',
            '  <script src="app.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'app.js': [
            'const raw = location.hash.slice(1);',
            '',
            '// 1. Safe: Trusted Types policy with complete HTML escaper (derives CSP trusted-types)',
            'const safePolicy = trustedTypes.createPolicy("app-html", {',
            '  createHTML: s => s.replace(/[<>&"\']/g, c => ({ "<": "&lt;", ">": "&gt;", "&": "&amp;", "\\"": "&quot;", "\'": "&#39;" }[c]))',
            '});',
            'document.getElementById("safe").innerHTML = safePolicy.createHTML(raw);',
            '',
            '// 2. Safe: Set / Array allowlists and URL.origin check (0 false positives)',
            'const allowedTabs = new Set(["overview", "settings", "billing"]);',
            'if (allowedTabs.has(raw)) {',
            '  document.getElementById("safe").innerHTML = "<b>" + raw + "</b>";',
            '}',
            'const target = new URL(raw, location.href);',
            'if (target.origin === location.origin) {',
            '  location.href = target.href;',
            '}',
            '',
            '// 3. Dead branch proved infeasible by Z3 (0 false positives)',
            'if (raw === "alpha" && raw === "beta") {',
            '  document.getElementById("safe").innerHTML = raw;',
            '}',
            '',
            '// 4. Vulnerable: partial-escaper Trusted Types policy inside attribute context',
            'const partialPolicy = trustedTypes.createPolicy("legacy-card", {',
            '  createHTML: s => \'<div title="\' + s.replace(/[<>]/g, "") + \'">card</div>\'',
            '});',
            'document.getElementById("card").innerHTML = partialPolicy.createHTML(raw);',
            '',
            '// 5. Safe DOM conversion of .map(...).join("") HTML list templates',
            'function renderItems(items) {',
            '  document.getElementById("list").innerHTML = "<ul>" + items.map(it => "<li>" + it.label + "</li>").join("") + "</ul>";',
            '}',
          ].join('\n'),
        },
      },
      'eval-and-svg': {
        label: 'Demo: eval Context PoCs, URL.hostname & SVG',
        primary: 'eval-demo.js',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <div id="chart"></div>',
            '  <div id="list"></div>',
            '  <div id="safe"></div>',
            '  <script src="eval-demo.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'eval-demo.js': [
            'const raw = location.hash.slice(1);',
            '',
            '// 1. Vulnerable: eval inside double quotes -> AST-verified ";alert(1);// breakout',
            'eval(\'const greeting = "\' + raw + \'";\');',
            '',
            '// 2. Vulnerable: incomplete JS quote escaper (forgot \\\\) -> \\";alert(1);// bypass',
            'eval(\'var label = "\' + raw.replace(/"/g, \'\\\\"\') + \'";\');',
            '',
            '// 3. Inert: proper backslash-before-quote escaper (JS context oracle proves unsolvable)',
            'eval(\'var safe = "\' + raw.replace(/\\\\/g, \'\\\\\\\\\').replace(/"/g, \'\\\\"\') + \'";\');',
            '',
            '// 4. Vulnerable: URL.hostname allowlist bypassed by javascript://trusted.example/%0aalert(1)',
            'const nextUrl = new URL(raw, location.href);',
            'if (nextUrl.hostname === "trusted.example") {',
            '  location.href = nextUrl.href;',
            '}',
            '',
            '// 5. Safe: Object.hasOwn, dictionary allowlist & startsWith("https://") (0 false positives)',
            'const ALLOWED = { overview: true, profile: true };',
            'if (Object.hasOwn(ALLOWED, raw) && ALLOWED[raw]) {',
            '  document.getElementById("safe").innerHTML = "<b>" + raw + "</b>";',
            '}',
            'if (raw.startsWith("https://")) {',
            '  location.href = raw;',
            '}',
            '',
            '// 6. Safe DOM conversion: SVG createElementNS + Array.reduce() HTML loop',
            'function renderChart(pts) {',
            '  document.getElementById("chart").innerHTML = \'<svg viewBox="0 0 100 100">\' + pts.map(p => \'<circle cx="\' + p.x + \'" cy="\' + p.y + \'" r="4"></circle>\').join("") + \'</svg>\';',
            '}',
            'function renderRows(rows) {',
            '  document.getElementById("list").innerHTML = rows.reduce((acc, r) => acc + "<li>" + r.name + "</li>", "<ul>") + "</ul>";',
            '}',
          ].join('\n'),
        },
      },
      'postmessage-json-regex': {
        label: 'Demo: postMessage Origin, JSON Spread & RegExp',
        primary: 'app.js',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <div id="sameOrigin"></div>',
            '  <div id="weakOrigin"></div>',
            '  <div id="profile"></div>',
            '  <div id="counter"></div>',
            '  <div id="bio"></div>',
            '  <ul id="feed"></ul>',
            '  <script src="app.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'app.js': [
            '// 1. Safe same-origin postMessage guard (0 false positives)',
            'window.addEventListener("message", function (ev) {',
            '  if (ev.origin !== location.origin) return;',
            '  document.getElementById("sameOrigin").innerHTML = ev.data;',
            '});',
            '',
            '// 2. Vulnerable endsWith origin check (bypassable by https://evil-trusted.example)',
            'window.addEventListener("message", function (ev) {',
            '  if (ev.origin.endsWith("trusted.example")) {',
            '    document.getElementById("weakOrigin").innerHTML = ev.data;',
            '  }',
            '});',
            '',
            '// 3. Object.assign overriding default role with JSON.parse(location.hash.slice(1))',
            'const cfg = Object.assign({ role: "user" }, JSON.parse(location.hash.slice(1)));',
            'if (cfg.role === "admin") {',
            '  document.getElementById("profile").innerHTML = cfg.bio;',
            '}',
            '',
            '// 4. Safe numeric sanitizers & 32-bit bitwise coercion (0 false positives)',
            'const pageNum = Number.parseInt(location.hash.slice(1), 10);',
            'const clamped = Math.floor(location.hash.slice(1)) | 0;',
            'document.getElementById("counter").innerHTML = "Page " + pageNum + " / " + clamped;',
            '',
            '// 5. RegExp capture-group SMT synthesis (user=admin&bio=<img...>)',
            'const m = /user=([a-z0-9_]+)&bio=(.+)/.exec(location.hash.slice(1));',
            'if (m && m[1] === "admin") {',
            '  document.getElementById("bio").innerHTML = m[2];',
            '}',
            '',
            '// 6. insertAdjacentHTML with .map(...).join("") -> safe DocumentFragment + forEach',
            'function appendFeed(items) {',
            '  document.getElementById("feed").insertAdjacentHTML(',
            '    "beforeend",',
            '    items.map((item) => "<li class=\\"entry\\">" + item + "</li>").join("")',
            '  );',
            '}',
          ].join('\n'),
        },
      },
      'nested-dom-encoders': {
        label: 'Demo: Nested Templates, encodeURIComponent & getAll',
        primary: 'app.js',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <div id="card"></div>',
            '  <div id="list"></div>',
            '  <div id="tagBox"></div>',
            '  <div id="safeLink"></div>',
            '  <script src="app.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'app.js': [
            '// 1. Single-quoted eval bypasses encodeURIComponent (leaves \' - ( ) unencoded!)',
            'const h = location.hash.slice(1);',
            'eval("var q = \'" + encodeURIComponent(h) + "\'");',
            '',
            '// 2. Double-quoted eval with encodeURIComponent is provably inert (unsolvable)',
            'eval("var safe = \\"" + encodeURIComponent(h) + "\\"");',
            '',
            '// 3. encodeURI leaves javascript: scheme intact -> #javascript:alert(1)',
            'location.href = encodeURI(h);',
            '',
            '// 4. URLSearchParams.getAll("tag")[0] targets exact ?tag= query parameter',
            'const params = new URLSearchParams(location.search);',
            'document.getElementById("tagBox").innerHTML = params.getAll("tag")[0];',
            '',
            '// 5. Safe encodeURIComponent in double-quoted href (0 false positives)',
            'document.getElementById("safeLink").innerHTML = "<a href=\\"/search?q=" + encodeURIComponent(h) + "\\">Search</a>";',
            '',
            '// 6. Nested multi-element card & map+join list -> safe DOM conversion with __safeNav',
            'function renderCard(user) {',
            '  document.getElementById("card").innerHTML =',
            '    "<div class=\\"card\\"><h3>" + user.name + "</h3><a href=\\"" + user.url + "\\">Profile</a><p>" + user.bio + "</p></div>";',
            '}',
            'function renderItems(items) {',
            '  document.getElementById("list").innerHTML =',
            '    "<ul>" + items.map((x) => "<li class=\\"row\\"><span class=\\"tag\\">" + x.tag + "</span><a href=\\"" + x.href + "\\">" + x.label + "</a></li>").join("") + "</ul>";',
            '}',
          ].join('\n'),
        },
      },
      'blob-closures-stringify': {
        label: 'Demo: Blob MIME, Closure State, JSON.stringify & Push-Join',
        primary: 'app.js',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <a id="dl">Download</a>',
            '  <iframe id="preview"></iframe>',
            '  <div id="escaped"></div>',
            '  <ul id="feed"></ul>',
            '  <div id="cards"></div>',
            '  <script src="app.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'app.js': [
            'const h = location.hash.slice(1);',
            '',
            '// 1. Safe Blob download (text/plain -> a.href): 0 false positives',
            'document.getElementById("dl").href = URL.createObjectURL(new Blob([h], { type: "text/plain" }));',
            '',
            '// 2. Vulnerable Blob script execution (text/plain -> script.src): synthesizes #alert(1) + CSP blob:',
            'const scr = document.createElement("script");',
            'scr.src = URL.createObjectURL(new Blob([h], { type: "text/plain" }));',
            '',
            '// 3. Vulnerable SVG Blob (image/svg+xml -> iframe.src): synthesizes well-formed XML SVG payload',
            'document.getElementById("preview").src = URL.createObjectURL(new Blob([h], { type: "image/svg+xml" }));',
            '',
            '// 4. Bare let cross-handler closure state machine (solves prerequisite "flip" + payload)',
            'let armed = false;',
            'window.addEventListener("message", (a) => {',
            '  if (a.data === "flip") armed = true;',
            '});',
            'window.addEventListener("message", (b) => {',
            '  if (armed && b.data.code) eval(b.data.code);',
            '});',
            '',
            '// 5. JSON.stringify: inert in double-quoted eval (unsolvable), breakoutable in <script> tag!',
            'eval("var safe = " + JSON.stringify(h));',
            'document.write("<script>var cfg = " + JSON.stringify(h) + ";</script>");',
            '',
            '// 6. split("<").join("&lt;") HTML body escaper -> proven unsolvable',
            'const bodySafe = h.split("<").join("&lt;").split(">").join("&gt;");',
            'document.getElementById("escaped").innerHTML = "<div>" + bodySafe + "</div>";',
            '',
            '// 7. Array push + join("") and .forEach HTML accumulators -> safe DOM API conversion',
            'function renderFeed(items) {',
            '  const out = [];',
            '  for (const it of items) {',
            '    out.push("<li><a href=\\"" + it.url + "\\">" + it.title + "</a></li>");',
            '  }',
            '  document.getElementById("feed").innerHTML = out.join("");',
            '}',
            'function renderCards(cards) {',
            '  let html = "<section>";',
            '  cards.forEach((c) => {',
            '    html += "<article><h4>" + c.name + "</h4></article>";',
            '  });',
            '  html += "</section>";',
            '  document.getElementById("cards").innerHTML = html;',
            '}',
          ].join('\n'),
        },
      },
      'regexp-matchall-call-loops': {
        label: 'Demo: Dynamic RegExp, matchAll, Branched CSP & Call Loops',
        primary: 'app.js',
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html>',
            '<body>',
            '  <div id="safeSlug"></div>',
            '  <div id="userBox"></div>',
            '  <div id="matchBox"></div>',
            '  <ul id="adjList"></ul>',
            '  <div id="unsafeHost"></div>',
            '  <script src="app.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'app.js': [
            'const h = location.hash.slice(1);',
            '',
            '// 1. Dynamic new RegExp anchored allowlist -> 0 false positives',
            'const slugRe = new RegExp("^[a-z0-9_-]+$", "i");',
            'if (slugRe.test(h)) document.getElementById("safeSlug").innerHTML = h;',
            '',
            '// 2. Relative-path new URL("/items/" + h, location.origin) -> 0 false positives',
            'const rel = new URL("/items/" + h, location.origin);',
            'document.getElementById("safeSlug").dataset.href = rel.href;',
            'location.href = rel.href;',
            '',
            '// 3. Dynamic new RegExp capture group -> synthesizes #user=<img ...>',
            'const m = new RegExp("user=([^&]+)").exec(h);',
            'if (m) document.getElementById("userBox").innerHTML = m[1];',
            '',
            '// 4. String.prototype.matchAll capture group -> synthesizes #v=<img ...> (safe \\d+ yields 0 flows)',
            'for (const dm of h.matchAll(/id=(\\d+)/g)) document.getElementById("safeSlug").innerHTML = dm[1];',
            'for (const vm of h.matchAll(/v=([^&]+)/g)) document.getElementById("matchBox").innerHTML = vm[1];',
            '',
            '// 5. Branched fetch + concrete JSON.stringify body -> multi-variant CSP derives BOTH origins & Copy cURL shows JSON body',
            'let apiUrl = "https://api-primary.example/v1/login";',
            'if (location.search === "?canary=1") apiUrl = "https://api-canary.example/v1/login";',
            'fetch(apiUrl, {',
            '  method: "POST",',
            '  headers: { "Content-Type": "application/json" },',
            '  body: JSON.stringify({ user: "alice", role: "viewer" }),',
            '});',
            '',
            '// 6. Loop & array-push accumulators into insertAdjacentHTML and setHTMLUnsafe -> safe DOM conversion',
            'function appendRows(rows) {',
            '  let html = "<ul>";',
            '  for (const r of rows) {',
            '    html += "<li><a href=\\"" + r.href + "\\">" + r.label + "</a></li>";',
            '  }',
            '  html += "</ul>";',
            '  document.getElementById("adjList").insertAdjacentHTML("beforeend", html);',
            '}',
            'function replacePanel(items) {',
            '  const out = [];',
            '  for (const it of items) {',
            '    out.push("<p>" + it.text + "</p>");',
            '  }',
            '  document.getElementById("unsafeHost").setHTMLUnsafe(out.join(""));',
            '}',
          ].join('\n'),
        },
      },
      'jquery-ajax': {
        label: 'External: jQuery 4.1.0 AJAX GET (Safe .text() + CSP/Fetch)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>jQuery AJAX GET Example</title>',
            '  <!-- Live external jQuery 4.1.0 (auto-fetched when "Fetch external" is checked) -->',
            '  <script src="https://code.jquery.com/jquery-4.1.0.min.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 700px; margin: 2rem auto; padding: 0 1rem; }',
            '    button { padding: 0.5rem 1rem; font-size: 1rem; cursor: pointer; }',
            '    pre { background: #f4f4f4; padding: 1rem; border-radius: 6px; overflow-x: auto; white-space: pre-wrap; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>jQuery AJAX GET Request</h1>',
            '  <button id="request-btn" type="button">Fetch example.com</button>',
            '  <p><strong>Status:</strong> <span id="status">Idle</span></p>',
            '  <pre id="output">Click the button to send the request.</pre>',
            '  <script>',
            '    $(function () {',
            '      $("#request-btn").on("click", function () {',
            '        $("#status").text("Loading...");',
            '        $("#output").text("");',
            '        $.ajax({',
            '          url: "https://example.com",',
            '          method: "GET",',
            '          dataType: "html",',
            '          success: function (data, textStatus, jqXHR) {',
            '            $("#status").text("Success (HTTP " + jqXHR.status + ")");',
            '            // Safe: .text() writes textContent (no HTML parsing)',
            '            $("#output").text(data);',
            '          },',
            '          error: function (jqXHR, textStatus, errorThrown) {',
            '            $("#status").text("Failed (" + textStatus + ")");',
            '            $("#output").text(',
            '              "HTTP Status: " + jqXHR.status + "\\n" +',
            '              "Details: " + (errorThrown || "Blocked by browser CORS policy or network failure.")',
            '            );',
            '          }',
            '        });',
            '      });',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'jquery-ajax-post': {
        label: 'External: jQuery 4.1.0 AJAX POST (Form Keys/Values + CSP/Fetch)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>jQuery AJAX POST Example</title>',
            '  <!-- Live external jQuery 4.1.0 traced through jQuery.param() -> xhr.send() -->',
            '  <script src="https://code.jquery.com/jquery-4.1.0.min.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 700px; margin: 2rem auto; padding: 0 1rem; }',
            '    button { padding: 0.5rem 1rem; font-size: 1rem; cursor: pointer; }',
            '    pre { background: #f4f4f4; padding: 1rem; border-radius: 6px; overflow-x: auto; white-space: pre-wrap; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>jQuery AJAX POST Request</h1>',
            '  <button id="post-btn" type="button">Submit Profile</button>',
            '  <p><strong>Status:</strong> <span id="status">Idle</span></p>',
            '  <pre id="output">Click the button to submit form keys and values.</pre>',
            '  <script>',
            '    $(function () {',
            '      $("#post-btn").on("click", function () {',
            '        $("#status").text("Submitting...");',
            '        $.ajax({',
            '          url: "https://example.com/api/submit",',
            '          method: "POST",',
            '          dataType: "text",',
            '          data: {',
            '            username: "alice",',
            '            role: "viewer"',
            '          },',
            '          success: function (data, textStatus, jqXHR) {',
            '            $("#status").text("Saved (HTTP " + jqXHR.status + ")");',
            '            $("#output").text(data);',
            '          },',
            '          error: function (jqXHR, textStatus) {',
            '            $("#status").text("Failed (" + textStatus + ")");',
            '          }',
            '        });',
            '      });',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'jquery-dom-xss': {
        label: 'External: jQuery 4.1.0 DOM XSS (.html/.attr vs .text)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>jQuery 4.1.0 DOM XSS vs Safe .text()</title>',
            '  <!-- Live external jQuery 4.1.0 traced interprocedurally -->',
            '  <script src="https://code.jquery.com/jquery-4.1.0.min.js"></script>',
            '</head>',
            '<body>',
            '  <h1 id="safe-greeting">Welcome</h1>',
            '  <div id="unsafe-preview"></div>',
            '  <a id="next-link" href="/">Continue</a>',
            '  <script>',
            '    $(function () {',
            '      var params = new URLSearchParams(location.search);',
            '      var name = params.get("name") || "Guest";',
            '      var bio = params.get("bio") || "";',
            '      var next = params.get("next") || "/";',
            '',
            '      // Safe: .text() writes textContent (0 false positives)',
            '      $("#safe-greeting").text("Hello, " + name);',
            '',
            '      // Vulnerable: .html() parses attacker HTML through jQuery',
            '      if (bio) {',
            '        $("#unsafe-preview").html(bio);',
            '      }',
            '',
            '      // Vulnerable: .attr("href", ...) permits javascript: URLs',
            '      $("#next-link").attr("href", next);',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'axios-api': {
        label: 'External: Axios 1.7.9 POST (JSON Body, Headers, CSP & DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Axios 1.7.9 API Client</title>',
            '  <!-- Live external Axios 1.7.9 traced through mergeConfig -> transformRequest -> XMLHttpRequest -> Promise.then -->',
            '  <script src="https://cdn.jsdelivr.net/npm/axios@1.7.9/dist/axios.min.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    button { padding: 0.5rem 1rem; font-size: 1rem; cursor: pointer; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Axios 1.7.9 API Client</h1>',
            '  <button id="load-btn" type="button">Load Profile</button>',
            '  <div id="safe-out" class="box">Click to submit JSON via axios.post().</div>',
            '  <div id="unsafe-out" class="box"></div>',
            '  <script>',
            '    document.getElementById("load-btn").addEventListener("click", function () {',
            '      axios.post("https://api.example.com/v1/profile", {',
            '        username: "alice",',
            '        role: "viewer"',
            '      }, {',
            '        headers: { "X-Client": "web-demo" }',
            '      }).then(function (res) {',
            '        // Safe: textContent escapes markup (0 false positives)',
            '        document.getElementById("safe-out").textContent = String(res.data);',
            '',
            '        // Vulnerable: network response written to innerHTML -> DOM XSS PoC',
            '        document.getElementById("unsafe-out").innerHTML = res.data;',
            '      });',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'marked-xss': {
        label: 'External: Marked 15.0.7 Markdown XSS (marked.parse -> innerHTML)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Marked 15.0.7 Markdown Preview</title>',
            '  <!-- Live external Marked 15.0.7 traced through Lexer -> blockTokens/inlineTokens -> Parser -> innerHTML -->',
            '  <script src="https://cdn.jsdelivr.net/npm/marked@15.0.7/marked.min.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Marked 15.0.7 Markdown Preview</h1>',
            '  <pre id="safe-raw" class="box"></pre>',
            '  <div id="unsafe-preview" class="box"></div>',
            '  <script>',
            '    var params = new URLSearchParams(location.search);',
            '    var md = params.get("md");',
            '    if (md) {',
            '      // Safe: textContent renders raw Markdown text (0 false positives)',
            '      document.getElementById("safe-raw").textContent = md;',
            '',
            '      // Vulnerable: marked.parse() allows raw HTML by default -> DOM XSS PoC (?md=...)',
            '      document.getElementById("unsafe-preview").innerHTML = marked.parse(md);',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'ky-esm-api': {
        label: 'External: Ky 1.7.5 ESM GET (Module Import, Query/Headers, CSP & DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Ky 1.7.5 ESM Search Client</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    button { padding: 0.5rem 1rem; cursor: pointer; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Ky 1.7.5 ESM Search Client</h1>',
            '  <button id="search-btn">Search</button>',
            '  <div id="safe-title" class="box"></div>',
            '  <div id="unsafe-body" class="box"></div>',
            '  <!-- Live ES module import traced through Ky -> fetch() -> CSP connect-src & Fetch Trace -->',
            '  <script type="module">',
            '    import ky from "https://cdn.jsdelivr.net/npm/ky@1.7.5/+esm";',
            '    document.getElementById("search-btn").addEventListener("click", async () => {',
            '      const q = new URLSearchParams(location.search).get("q") || "demo";',
            '      const data = await ky.get("https://api.example.com/v1/search", {',
            '        searchParams: { q },',
            '        headers: { "X-Client": "ky-demo" },',
            '      }).json();',
            '',
            '      // Safe: network response written to textContent (0 false positives)',
            '      document.getElementById("safe-title").textContent = data.title;',
            '',
            '      // Vulnerable: network response written to innerHTML -> DOM XSS PoC',
            '      document.getElementById("unsafe-body").innerHTML = data.html;',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'redaxios-esm-api': {
        label: 'External: Redaxios 0.5.1 ESM POST (JSON Body, XSRF Cookie, CSP & DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Redaxios 0.5.1 ESM Profile Client</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    button { padding: 0.5rem 1rem; cursor: pointer; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Redaxios 0.5.1 ESM Profile Client</h1>',
            '  <button id="save-btn">Save Profile</button>',
            '  <div id="safe-status" class="box"></div>',
            '  <div id="unsafe-bio" class="box"></div>',
            '  <!-- Live ES module import traced through Redaxios -> JSON POST + XSRF cookie header -> fetch() -->',
            '  <script type="module">',
            '    import axios from "https://cdn.jsdelivr.net/npm/redaxios@0.5.1/dist/redaxios.module.js";',
            '    document.getElementById("save-btn").addEventListener("click", async () => {',
            '      const res = await axios.post(',
            '        "https://api.example.com/v1/profile",',
            '        { username: "alice", role: "viewer" },',
            '        {',
            '          headers: { "X-Client": "redaxios-demo" },',
            '          xsrfCookieName: "XSRF-TOKEN",',
            '          xsrfHeaderName: "X-XSRF-TOKEN",',
            '        }',
            '      );',
            '',
            '      // Safe: network response written to textContent (0 false positives)',
            '      document.getElementById("safe-status").textContent = res.data.status;',
            '',
            '      // Vulnerable: network response written to innerHTML -> DOM XSS PoC',
            '      document.getElementById("unsafe-bio").innerHTML = res.data.bioHtml;',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'd3-dom-xss': {
        label: 'External: D3-Selection 3.0.0 DOM XSS (.html/.attr vs .text)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>D3-Selection 3.0.0 DOM XSS Demo</title>',
            '  <!-- Live external d3-selection 3.0.0 traced through Selection.prototype.text / html / attr -->',
            '  <script src="https://cdn.jsdelivr.net/npm/d3-selection@3.0.0/dist/d3-selection.min.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>D3-Selection 3.0.0 Demo</h1>',
            '  <div id="safe-text" class="box"></div>',
            '  <div id="unsafe-card" class="box"></div>',
            '  <p><a id="next-link" href="/">Continue</a></p>',
            '  <script>',
            '    var params = new URLSearchParams(location.search);',
            '    var note = params.get("note") || "";',
            '    var next = params.get("next") || "/";',
            '',
            '    // Safe: d3.select().text() writes textContent (0 false positives)',
            '    d3.select("#safe-text").text(note);',
            '',
            '    // Vulnerable: d3.select().html() writes innerHTML -> DOM XSS PoC (?note=...)',
            '    d3.select("#unsafe-card").html(note);',
            '',
            '    // Vulnerable: d3.select().attr("href", ...) permits javascript: URLs (?next=...)',
            '    d3.select("#next-link").attr("href", next);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'he-entity-encode': {
        label: 'External: he 1.2.0 HTML Entities (he.encode Safe vs he.decode XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>he 1.2.0 HTML Entity Encoder & Decoder</title>',
            '  <!-- Live external he 1.2.0 traced through its 3-pass regex-callback encoder (no library shortcuts) -->',
            '  <script src="https://cdn.jsdelivr.net/npm/he@1.2.0/he.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>he 1.2.0 HTML Entity Encoder &amp; Decoder</h1>',
            '  <div id="safe-encoded" class="box"></div>',
            '  <div id="unsafe-decoded" class="box"></div>',
            '  <script>',
            '    var raw = location.hash.slice(1);',
            '',
            '    // Safe: he.encode() escapes &, <, >, ", \', ` into numeric entities (0 false positives)',
            '    document.getElementById("safe-encoded").innerHTML = "<p>" + he.encode(raw) + "</p>";',
            '',
            '    // Vulnerable: he.decode() turns entities back into raw HTML -> DOM XSS PoC (#...)',
            '    document.getElementById("unsafe-decoded").innerHTML = he.decode(raw);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'js-cookie-xss': {
        label: 'External: js-cookie 3.0.5 Cookie XSS (Cookies.get -> innerHTML & DOM Convert)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>js-cookie 3.0.5 Cookie Banner</title>',
            '  <!-- Live external js-cookie 3.0.5 traced through document.cookie parsing into DOM sinks -->',
            '  <script src="https://cdn.jsdelivr.net/npm/js-cookie@3.0.5/dist/js.cookie.min.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .banner { background: #eef6ff; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>js-cookie 3.0.5 Cookie Banner</h1>',
            '  <div id="safe-theme"></div>',
            '  <div id="unsafe-banner"></div>',
            '  <script>',
            '    var theme = Cookies.get("theme");',
            '    if (theme) {',
            '      // Safe: textContent renders cookie text without HTML parsing (0 false positives)',
            '      document.getElementById("safe-theme").textContent = theme;',
            '',
            '      // Vulnerable: cookie value interpolated into innerHTML -> DOM XSS PoC & DOM Convert rewrite',
            '      document.getElementById("unsafe-banner").innerHTML = "<div class=\\"banner\\">" + theme + "</div>";',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'mitt-event-bus': {
        label: 'External: Mitt 3.0.1 Event Bus (Channel Isolation + DOM XSS PoC)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Mitt 3.0.1 Event Bus</title>',
            '  <!-- Live external mitt 3.0.1 traced through Map-backed pub/sub channels -->',
            '  <script src="https://cdn.jsdelivr.net/npm/mitt@3.0.1/dist/mitt.umd.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Mitt 3.0.1 Event Bus</h1>',
            '  <div id="safe-status" class="box"></div>',
            '  <div id="unsafe-profile" class="box"></div>',
            '  <script>',
            '    var bus = window.mitt();',
            '    bus.on("status", function (msg) {',
            '      // Safe: constant payload emitted on isolated "status" channel (0 false positives)',
            '      document.getElementById("safe-status").innerHTML = "<p>" + msg + "</p>";',
            '    });',
            '    bus.on("profile", function (html) {',
            '      // Vulnerable: URL ?bio= payload delivered through "profile" channel -> DOM XSS PoC',
            '      document.getElementById("unsafe-profile").innerHTML = html;',
            '    });',
            '    var bio = new URLSearchParams(location.search).get("bio");',
            '    bus.emit("status", "Connected");',
            '    if (bio) {',
            '      bus.emit("profile", bio);',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'zod-esm-validation': {
        label: 'External: Zod 3.24.2 ESM Validation (z.enum Safe vs z.string DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Zod 3.24.2 ESM Schema Validation</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Zod 3.24.2 ESM Validation</h1>',
            '  <div id="safe-enum" class="box"></div>',
            '  <div id="unsafe-str" class="box"></div>',
            '  <!-- Live external Zod 3.24.2 ES module traced natively with zero library shortcuts -->',
            '  <script type="module">',
            '    import { z } from "https://cdn.jsdelivr.net/npm/zod@3.24.2/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    // Safe: z.enum constrains output to finite literals "light" | "dark" (0 false positives)',
            '    const theme = z.enum(["light", "dark"]).parse(params.get("theme") || "light");',
            '    document.getElementById("safe-enum").innerHTML = "<div class=\\"" + theme + "\\">Theme</div>";',
            '',
            '    // Vulnerable: z.string() permits arbitrary HTML -> DOM XSS PoC (?bio=...)',
            '    const bio = z.string().parse(params.get("bio") || "");',
            '    document.getElementById("unsafe-str").innerHTML = bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'zustand-esm-store': {
        label: 'External: Zustand 5.0.3 ESM Store (Safe Role vs Tainted Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Zustand 5.0.3 Vanilla ESM Store</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Zustand 5.0.3 ESM Store</h1>',
            '  <div id="safe-role" class="box"></div>',
            '  <div id="unsafe-bio" class="box"></div>',
            '  <script type="module">',
            '    import { createStore } from "https://cdn.jsdelivr.net/npm/zustand@5.0.3/vanilla/+esm";',
            '    const store = createStore((set) => ({',
            '      role: "guest",',
            '      bio: "",',
            '      setBio: (bio) => set({ bio }),',
            '    }));',
            '    const bio = new URLSearchParams(location.search).get("bio");',
            '    if (bio) store.getState().setBio(bio);',
            '    const st = store.getState();',
            '    // Safe: constant store field untouched by set({ bio }) (0 false positives)',
            '    document.getElementById("safe-role").innerHTML = "<span>" + st.role + "</span>";',
            '    // Vulnerable: tainted bio merged via Object.assign -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe-bio").innerHTML = st.bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'nanostores-esm': {
        label: 'External: Nanostores 0.11.4 ESM Atoms (Reactive Subscriptions + DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Nanostores 0.11.4 ESM Atoms</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Nanostores 0.11.4 ESM Atoms</h1>',
            '  <div id="safe-status" class="box"></div>',
            '  <div id="unsafe-bio" class="box"></div>',
            '  <script type="module">',
            '    import { atom } from "https://cdn.jsdelivr.net/npm/nanostores@0.11.4/+esm";',
            '    const $status = atom("Ready");',
            '    const $bio = atom("");',
            '    $status.subscribe((val) => {',
            '      // Safe: constant atom value isolated from $bio (0 false positives)',
            '      document.getElementById("safe-status").innerHTML = "<p>" + val + "</p>";',
            '    });',
            '    $bio.subscribe((val) => {',
            '      // Vulnerable: reactive subscriber writes tainted atom value -> DOM XSS PoC',
            '      if (val) document.getElementById("unsafe-bio").innerHTML = val;',
            '    });',
            '    const q = new URLSearchParams(location.search).get("bio");',
            '    if (q) $bio.set(q);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'wretch-esm-api': {
        label: 'External: Wretch 2.11.0 ESM POST (Promise Chain, JSON Body, CSP & DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Wretch 2.11.0 ESM HTTP Client</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Wretch 2.11.0 ESM POST</h1>',
            '  <button id="go">Send Message</button>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <!-- Live external Wretch 2.11.0 ESM traced through Promise.catch/then chains -->',
            '  <script type="module">',
            '    import wretch from "https://cdn.jsdelivr.net/npm/wretch@2.11.0/+esm";',
            '    document.getElementById("go").addEventListener("click", async () => {',
            '      const data = await wretch("https://api.example.com/v1/messages")',
            '        .headers({ "X-Client": "wretch-demo" })',
            '        .post({ text: "hello", room: "general" })',
            '        .json();',
            '      // Safe: textContent renders server text safely (0 false positives)',
            '      document.getElementById("safe").textContent = data.author;',
            '      // Vulnerable: server JSON HTML written to innerHTML -> DOM XSS + tight CSP',
            '      document.getElementById("unsafe").innerHTML = data.html;',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'ofetch-esm-api': {
        label: 'External: ofetch 1.4.1 Transitive ESM POST (ufo/destr, Tight CSP & DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>ofetch 1.4.1 Transitive ESM HTTP Client</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>ofetch 1.4.1 Transitive ESM POST</h1>',
            '  <button id="go">Load Items</button>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <!-- Live transitive ES modules: ofetch@1.4.1 -> ufo@1.5.4 + destr@2.0.3 -->',
            '  <script type="module">',
            '    import { ofetch } from "https://cdn.jsdelivr.net/npm/ofetch@1.4.1/+esm";',
            '    document.getElementById("go").addEventListener("click", async () => {',
            '      const q = new URLSearchParams(location.search).get("q") || "demo";',
            '      const res = await ofetch("https://api.example.com/v1/items", {',
            '        method: "POST",',
            '        query: { q },',
            '        headers: { "X-App": "ofetch-demo" },',
            '        body: { user: "alice", role: "viewer" },',
            '      });',
            '      // Safe: textContent renders server text safely (0 false positives)',
            '      document.getElementById("safe").textContent = res.label;',
            '      // Vulnerable: server JSON HTML written to innerHTML -> DOM XSS + tight connect-src',
            '      document.getElementById("unsafe").innerHTML = res.html;',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'jwt-decode-esm': {
        label: 'External: jwt-decode 4.0.0 ESM Claims (Safe textContent vs innerHTML XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>jwt-decode 4.0.0 ESM Claims</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>jwt-decode 4.0.0 ESM Claims</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { jwtDecode } from "https://cdn.jsdelivr.net/npm/jwt-decode@4.0.0/+esm";',
            '    const token = new URLSearchParams(location.search).get("token");',
            '    if (token) {',
            '      const claims = jwtDecode(token);',
            '      // Safe: textContent escapes decoded JWT subject claim (0 false positives)',
            '      document.getElementById("safe").textContent = claims.sub;',
            '      // Vulnerable: decoded JWT claim concatenated into innerHTML -> DOM XSS',
            '      document.getElementById("unsafe").innerHTML = "<b>" + claims.name + "</b>";',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'snarkdown-esm': {
        label: 'External: Snarkdown 2.0.0 ESM Markdown (Safe textContent vs innerHTML XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Snarkdown 2.0.0 ESM Markdown</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Snarkdown 2.0.0 ESM Markdown</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import snarkdown from "https://cdn.jsdelivr.net/npm/snarkdown@2.0.0/+esm";',
            '    const md = new URLSearchParams(location.search).get("md");',
            '    if (md) {',
            '      // Safe: raw Markdown written to textContent (0 false positives)',
            '      document.getElementById("safe").textContent = md;',
            '      // Vulnerable: unsanitized Markdown HTML written to innerHTML -> DOM XSS',
            '      document.getElementById("unsafe").innerHTML = snarkdown(md);',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cash-dom-xss': {
        label: 'External: Cash-DOM 8.1.5 DOM XSS (.html/.attr vs .text)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Cash-DOM 8.1.5 DOM XSS</title>',
            '  <script src="https://cdn.jsdelivr.net/npm/cash-dom@8.1.5/dist/cash.min.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Cash-DOM 8.1.5 DOM XSS</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <a id="link" href="/">Open Profile</a>',
            '  <script>',
            '    var params = new URLSearchParams(location.search);',
            '    var msg = params.get("msg") || "";',
            '    var url = params.get("url") || "/";',
            '    // Safe: .text() writes textContent (0 false positives)',
            '    $("#safe").text(msg);',
            '    // Vulnerable: .html() writes innerHTML -> DOM XSS PoC (?msg=...)',
            '    $("#unsafe").html(msg);',
            '    // Vulnerable: .attr("href", url) allows javascript: URI -> PoC (?url=...)',
            '    $("#link").attr("href", url);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'valibot-esm-validation': {
        label: 'External: Valibot 1.0.0 ESM Validation (v.picklist Safe vs v.string DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Valibot 1.0.0 ESM Validation</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Valibot 1.0.0 ESM Validation</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import * as v from "https://cdn.jsdelivr.net/npm/valibot@1.0.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    // Safe: v.picklist restricts theme to "light" | "dark" (0 false positives)',
            '    const theme = v.parse(v.picklist(["light", "dark"]), params.get("theme") || "light");',
            '    // Vulnerable: v.string() accepts arbitrary HTML markup -> DOM XSS PoC (?bio=...)',
            '    const bio = v.parse(v.string(), params.get("bio") || "");',
            '    document.getElementById("safe").innerHTML = "<div class=\\"" + theme + "\\">Theme</div>";',
            '    document.getElementById("unsafe").innerHTML = bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'htm-esm-templates': {
        label: 'External: htm 3.1.1 ESM Tagged Templates (JSX Compiler + DOM XSS PoC)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>htm 3.1.1 ESM Tagged Templates</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>htm 3.1.1 ESM Tagged Templates</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    import htm from "https://cdn.jsdelivr.net/npm/htm@3.1.1/+esm";',
            '    function h(type, props, ...children) {',
            '      const node = document.createElement(type);',
            '      // Vulnerable: props.html flows directly into innerHTML -> DOM XSS PoC (?bio=...)',
            '      if (props && props.html) node.innerHTML = props.html;',
            '      // Safe: child interpolations are appended as Text nodes (0 false positives on ?name=...)',
            '      for (const c of children) if (c != null) node.appendChild(document.createTextNode(String(c)));',
            '      return node;',
            '    }',
            '    const html = htm.bind(h);',
            '    const params = new URLSearchParams(location.search);',
            '    const name = params.get("name") || "Guest";',
            '    const bio = params.get("bio") || "";',
            '    document.getElementById("out").appendChild(html`<div html=${bio}><p>Hello ${name}</p></div>`);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'graphql-request-esm': {
        label: 'External: graphql-request 7.1.2 ESM POST (Query Body, Headers, Tight CSP & XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>graphql-request 7.1.2 ESM POST</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>graphql-request 7.1.2 ESM POST</h1>',
            '  <button id="go">Run GraphQL Query</button>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { request } from "https://cdn.jsdelivr.net/npm/graphql-request@7.1.2/+esm";',
            '    document.getElementById("go").addEventListener("click", async () => {',
            '      const data = await request(',
            '        "https://api.example.com/graphql",',
            '        "query { user { name bioHtml } }"',
            '      );',
            '      // Safe: GraphQL field written to textContent (0 false positives)',
            '      document.getElementById("safe").textContent = data.user.name;',
            '      // Vulnerable: untrusted network response written to innerHTML -> DOM XSS',
            '      document.getElementById("unsafe").innerHTML = data.user.bioHtml;',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'immer-esm-proxy': {
        label: 'External: Immer 10.1.1 ESM Proxy Drafts (Immutable Role Safe vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Immer 10.1.1 ESM Proxy Drafts</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Immer 10.1.1 ESM Proxy Drafts</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { produce } from "https://cdn.jsdelivr.net/npm/immer@10.1.1/+esm";',
            '    const base = { role: "viewer", bio: "hello" };',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const next = produce(base, (draft) => {',
            '      if (bio) draft.bio = bio;',
            '    });',
            '    // Safe: untouched immutable field stays constant "viewer" (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + next.role + "</span>";',
            '    // Vulnerable: mutated draft.bio propagates through Proxy finalization -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = next.bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'umbrella-dom-xss': {
        label: 'External: Umbrella JS 3.3.3 DOM XSS (.html/.attr vs .text)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Umbrella JS 3.3.3 DOM XSS</title>',
            '  <script src="https://cdn.jsdelivr.net/npm/umbrellajs@3.3.3/umbrella.min.js"></script>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Umbrella JS 3.3.3 DOM XSS</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <a id="link" href="/">Open Profile</a>',
            '  <script>',
            '    var params = new URLSearchParams(location.search);',
            '    var msg = params.get("msg") || "";',
            '    var url = params.get("url") || "/";',
            '    // Safe: .text() writes textContent (0 false positives)',
            '    u("#safe").text(msg);',
            '    // Vulnerable: .html() writes innerHTML -> DOM XSS PoC (?msg=...)',
            '    u("#unsafe").html(msg);',
            '    // Vulnerable: .attr("href", url) allows javascript: URI -> PoC (?url=...)',
            '    u("#link").attr("href", url);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'superstruct-esm': {
        label: 'External: Superstruct 2.0.2 ESM Validation (enums Safe vs string DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Superstruct 2.0.2 ESM Validation</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Superstruct 2.0.2 ESM Validation</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { enums, string, create } from "https://cdn.jsdelivr.net/npm/superstruct@2.0.2/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    // Safe: enums(["light", "dark"]) constrains output to safe literals (0 false positives)',
            '    const theme = create(params.get("theme") || "light", enums(["light", "dark"]));',
            '    // Vulnerable: string() permits arbitrary HTML -> DOM XSS PoC (?bio=...)',
            '    const bio = create(params.get("bio") || "", string());',
            '    document.getElementById("safe").innerHTML = "<div class=\\"" + theme + "\\">Theme</div>";',
            '    document.getElementById("unsafe").innerHTML = bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'url-parse-esm': {
        label: 'External: url-parse 1.5.10 ESM Query Parsing (Safe textContent vs innerHTML XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>url-parse 1.5.10 ESM Query Parsing</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>url-parse 1.5.10 ESM Query Parsing</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import Url from "https://cdn.jsdelivr.net/npm/url-parse@1.5.10/+esm";',
            '    const parsed = new Url(location.href, true);',
            '    if (parsed.query && parsed.query.bio) {',
            '      // Safe: query parameter written to textContent (0 false positives)',
            '      document.getElementById("safe").textContent = parsed.query.bio;',
            '      // Vulnerable: parsed query parameter written to innerHTML -> DOM XSS',
            '      document.getElementById("unsafe").innerHTML = parsed.query.bio;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'query-string-esm': {
        label: 'External: query-string 9.1.1 ESM Query Parsing (Safe textContent vs innerHTML XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>query-string 9.1.1 ESM Query Parsing</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>query-string 9.1.1 ESM Query Parsing</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import queryString from "https://cdn.jsdelivr.net/npm/query-string@9.1.1/+esm";',
            '    const parsed = queryString.parse(location.search);',
            '    if (parsed.bio) {',
            '      // Safe: parsed query parameter written to textContent (0 false positives)',
            '      document.getElementById("safe").textContent = parsed.bio;',
            '      // Vulnerable: parsed query parameter written to innerHTML -> DOM XSS',
            '      document.getElementById("unsafe").innerHTML = "<p>" + parsed.bio + "</p>";',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'eventemitter3-esm': {
        label: 'External: EventEmitter3 5.0.1 ESM Events (Channel Isolation + DOM XSS PoC)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>EventEmitter3 5.0.1 ESM Events</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>EventEmitter3 5.0.1 ESM Events</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import EventEmitter from "https://cdn.jsdelivr.net/npm/eventemitter3@5.0.1/+esm";',
            '    const ee = new EventEmitter();',
            '    // Safe: "status" channel only ever receives constant "Online" (0 false positives)',
            '    ee.on("status", (msg) => { document.getElementById("safe").innerHTML = "<p>" + msg + "</p>"; });',
            '    // Vulnerable: "bio" channel receives URL query input -> DOM XSS PoC (?bio=...)',
            '    ee.on("bio", (html) => { document.getElementById("unsafe").innerHTML = html; });',
            '    ee.emit("status", "Online");',
            '    const bio = new URLSearchParams(location.search).get("bio");',
            '    if (bio) ee.emit("bio", bio);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'clsx-esm': {
        label: 'External: clsx 2.1.1 ESM Class Builder (Safe Conditional Classes vs Attr-Breakout XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>clsx 2.1.1 ESM Class Builder</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>clsx 2.1.1 ESM Class Builder</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import clsx from "https://cdn.jsdelivr.net/npm/clsx@2.1.1/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    // Safe: conditional classes only ever select constant class names (0 false positives)',
            '    const active = params.get("active") === "1";',
            '    const cls = clsx("card", active && "active", { pinned: true });',
            '    document.getElementById("safe").innerHTML = "<div class=\\"" + cls + "\\">Card</div>";',
            '    // Vulnerable: raw query class breaks out of attribute quotes -> XSS PoC (?cls=%22%3E%3Cimg...)',
            '    const custom = clsx("card", params.get("cls"));',
            '    document.getElementById("unsafe").innerHTML = "<div class=\\"" + custom + "\\">Card</div>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'yup-esm-validation': {
        label: 'External: Yup 1.6.1 ESM Schema (oneOf Infeasible Safe vs Raw Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Yup 1.6.1 ESM Schema Validation</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Yup 1.6.1 ESM Schema Validation</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import * as yup from "https://cdn.jsdelivr.net/npm/yup@1.6.1/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    // Safe: oneOf(["light", "dark"]).validateSync throws on invalid input -> Z3 proves XSS infeasible',
            '    const theme = yup.string().oneOf(["light", "dark"]).validateSync(params.get("theme") || "light");',
            '    // Vulnerable: unconstrained yup.string().validateSync permits arbitrary HTML -> DOM XSS PoC (?bio=...)',
            '    const bio = yup.string().validateSync(params.get("bio") || "");',
            '    document.getElementById("safe").innerHTML = "<div class=\\"" + theme + "\\">Theme</div>";',
            '    document.getElementById("unsafe").innerHTML = bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'validator-esm': {
        label: 'External: Validator.js 13.12.0 ESM (escape & isAlphanumeric Safe vs Raw XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Validator.js 13.12.0 ESM</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Validator.js 13.12.0 ESM</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="esc" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import validator from "https://cdn.jsdelivr.net/npm/validator@13.12.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    const slug = params.get("slug") || "";',
            '    const bio = params.get("bio") || "";',
            '    // Safe: isAlphanumeric(slug) enforces ^[0-9A-Z]+$/i -> Z3 proves XSS infeasible',
            '    if (validator.isAlphanumeric(slug)) {',
            '      document.getElementById("safe").innerHTML = "<span>" + slug + "</span>";',
            '    }',
            '    // Safe: validator.escape(bio) HTML-escapes &, ", \', <, > -> 0 flows',
            '    document.getElementById("esc").innerHTML = "<p>" + validator.escape(bio) + "</p>";',
            '    // Vulnerable: raw bio written to innerHTML -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'unfetch-esm-api': {
        label: 'External: Unfetch 4.2.0 ESM XHR POST (JSON Body, Headers, Tight CSP & XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Unfetch 4.2.0 ESM XHR POST</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Unfetch 4.2.0 ESM XHR POST</h1>',
            '  <button id="load">Load Profile</button>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import unfetch from "https://cdn.jsdelivr.net/npm/unfetch@4.2.0/+esm";',
            '    document.getElementById("load").addEventListener("click", async () => {',
            '      const res = await unfetch("https://api.example.com/v1/profile", {',
            '        method: "POST",',
            '        headers: { "Content-Type": "application/json", "X-Client": "unfetch" },',
            '        body: JSON.stringify({ id: 42 }),',
            '      });',
            '      const data = await res.json();',
            '      // Safe: network response written to textContent (0 false positives)',
            '      document.getElementById("safe").textContent = data.name;',
            '      // Vulnerable: network JSON field written to innerHTML -> DOM XSS',
            '      document.getElementById("unsafe").innerHTML = data.bioHtml;',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'klona-esm': {
        label: 'External: Klona 2.0.6 ESM Deep Clone (Safe Role vs Tainted Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Klona 2.0.6 ESM Deep Clone</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Klona 2.0.6 ESM Deep Clone</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { klona } from "https://cdn.jsdelivr.net/npm/klona@2.0.6/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const orig = { meta: { role: "guest" }, profile: { bio: bio } };',
            '    const copy = klona(orig);',
            '    // Safe: deep-cloned constant role stays field-isolated (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + copy.meta.role + "</span>";',
            '    // Vulnerable: deep-cloned tainted bio flows to innerHTML -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = copy.profile.bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'defu-esm': {
        label: 'External: Defu 6.1.4 ESM Deep Defaults (Safe Title vs Tainted Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Defu 6.1.4 ESM Deep Defaults</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Defu 6.1.4 ESM Deep Defaults</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { defu } from "https://cdn.jsdelivr.net/npm/defu@6.1.4/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const cfg = defu({ user: { bio: bio } }, { app: { title: "Demo" }, user: { bio: "none" } });',
            '    // Safe: default constant app.title stays untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<h1>" + cfg.app.title + "</h1>";',
            '    // Vulnerable: user-supplied user.bio overrides default -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = cfg.user.bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'dot-prop-esm': {
        label: 'External: dot-prop 9.0.0 ESM Path Access (Safe Role vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dot-prop 9.0.0 ESM Path Access</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dot-prop 9.0.0 ESM Path Access</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { getProperty, setProperty } from "https://cdn.jsdelivr.net/npm/dot-prop@9.0.0/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const state = { role: "member", profile: {} };',
            '    setProperty(state, "profile.bio", bio);',
            '    // Safe: untouched path "role" stays constant "member" (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + getProperty(state, "role") + "</span>";',
            '    // Vulnerable: nested path "profile.bio" flows to innerHTML -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = getProperty(state, "profile.bio");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'ms-esm': {
        label: 'External: ms 2.1.3 ESM Duration Parser (Numeric TTL Safe vs Tainted Note XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>ms 2.1.3 ESM Duration Parser</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>ms 2.1.3 ESM Duration Parser</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import ms from "https://cdn.jsdelivr.net/npm/ms@2.1.3/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    // Safe: ms() parses duration strings into a numeric millisecond value (0 false positives)',
            '    const dur = ms(params.get("ttl") || "5m");',
            '    const note = params.get("note") || "";',
            '    document.getElementById("safe").innerHTML = "<span>TTL: " + dur + "ms</span>";',
            '    // Vulnerable: raw note string flows to innerHTML -> DOM XSS PoC (?note=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + note + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'nanoid-esm': {
        label: 'External: NanoID 5.0.9 ESM Crypto IDs (Safe Random ID vs Tainted Label XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>NanoID 5.0.9 ESM Crypto IDs</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>NanoID 5.0.9 ESM Crypto IDs</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { nanoid } from "https://cdn.jsdelivr.net/npm/nanoid@5.0.9/+esm";',
            '    // Safe: crypto.getRandomValues alphabet token is untainted (0 false positives)',
            '    const id = nanoid();',
            '    const label = new URLSearchParams(location.search).get("label") || "";',
            '    document.getElementById("safe").innerHTML = "<span data-id=\\"" + id + "\\">OK</span>";',
            '    // Vulnerable: raw query label flows into innerHTML -> DOM XSS PoC (?label=...)',
            '    document.getElementById("unsafe").innerHTML = "<span data-id=\\"" + id + "\\">" + label + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'dayjs-esm': {
        label: 'External: Day.js 1.11.13 ESM Formatting (Safe textContent vs Tainted Format XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Day.js 1.11.13 ESM Formatting</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Day.js 1.11.13 ESM Formatting</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import dayjs from "https://cdn.jsdelivr.net/npm/dayjs@1.11.13/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    const iso = params.get("date") || "2026-01-01";',
            '    const fmt = params.get("fmt") || "YYYY-MM-DD";',
            '    // Safe: formatted date written to textContent (0 false positives)',
            '    document.getElementById("safe").textContent = dayjs(iso).format("YYYY-MM-DD");',
            '    // Vulnerable: attacker-controlled format string passes literal HTML through .format(fmt) -> DOM XSS',
            '    document.getElementById("unsafe").innerHTML = dayjs(iso).format(fmt);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cookie-esm': {
        label: 'External: cookie 1.0.2 ESM Parser (Safe textContent vs document.cookie XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>cookie 1.0.2 ESM Parser</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>cookie 1.0.2 ESM Parser</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import * as cookie from "https://cdn.jsdelivr.net/npm/cookie@1.0.2/+esm";',
            '    const parsed = cookie.parse(document.cookie);',
            '    if (parsed.theme) {',
            '      // Safe: parsed cookie written to textContent (0 false positives)',
            '      document.getElementById("safe").textContent = parsed.theme;',
            '      // Vulnerable: parsed cookie interpolated into innerHTML -> DOM XSS',
            '      document.getElementById("unsafe").innerHTML = "<p>" + parsed.theme + "</p>";',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'destr-esm': {
        label: 'External: destr 2.0.3 ESM Safe JSON (Safe textContent vs innerHTML XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>destr 2.0.3 ESM Safe JSON</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>destr 2.0.3 ESM Safe JSON</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { destr } from "https://cdn.jsdelivr.net/npm/destr@2.0.3/+esm";',
            '    const raw = new URLSearchParams(location.search).get("data") || "{}";',
            '    const obj = destr(raw);',
            '    if (obj && obj.bio) {',
            '      // Safe: JSON field written to textContent (0 false positives)',
            '      document.getElementById("safe").textContent = obj.bio;',
            '      // Vulnerable: JSON field written to innerHTML -> DOM XSS',
            '      document.getElementById("unsafe").innerHTML = obj.bio;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'redux-esm': {
        label: 'External: Redux 5.0.1 ESM Store (Safe Role vs Tainted Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Redux 5.0.1 ESM Store</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Redux 5.0.1 ESM Store</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { legacy_createStore as createStore } from "https://cdn.jsdelivr.net/npm/redux@5.0.1/+esm";',
            '    function reducer(state = { role: "viewer", bio: "" }, action) {',
            '      if (action.type === "SET_BIO") return { ...state, bio: action.bio };',
            '      return state;',
            '    }',
            '    const store = createStore(reducer);',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    store.dispatch({ type: "SET_BIO", bio });',
            '    const s = store.getState();',
            '    // Safe: untouched reducer state slice stays concrete (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + s.role + "</span>";',
            '    // Vulnerable: dispatched URL bio flows through reducer into innerHTML',
            '    document.getElementById("unsafe").innerHTML = s.bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'nanoevents-esm': {
        label: 'External: Nano Events 9.1.0 ESM Emitter (Channel Isolation + DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Nano Events 9.1.0 ESM Emitter</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Nano Events 9.1.0 ESM Emitter</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { createNanoEvents } from "https://cdn.jsdelivr.net/npm/nanoevents@9.1.0/+esm";',
            '    const emitter = createNanoEvents();',
            '    emitter.on("ping", (msg) => {',
            '      // Safe: isolated "ping" channel only receives literal "pong" (0 false positives)',
            '      document.getElementById("safe").innerHTML = "<span>" + msg + "</span>";',
            '    });',
            '    emitter.on("html", (markup) => {',
            '      // Vulnerable: "html" channel delivers URL bio to innerHTML',
            '      document.getElementById("unsafe").innerHTML = markup;',
            '    });',
            '    emitter.emit("ping", "pong");',
            '    const bio = new URLSearchParams(location.search).get("bio");',
            '    if (bio) emitter.emit("html", bio);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'uuid-esm': {
        label: 'External: uuid 11.1.0 ESM (v4() & validate() Safe vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>uuid 11.1.0 ESM</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>uuid 11.1.0 ESM</h1>',
            '  <div id="safe-v4" class="box"></div>',
            '  <div id="safe-val" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { v4 as uuidv4, validate } from "https://cdn.jsdelivr.net/npm/uuid@11.1.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    const reqId = params.get("id") || "";',
            '    const bio = params.get("bio") || "";',
            '    // Safe: crypto-generated v4 UUID (0 false positives)',
            '    document.getElementById("safe-v4").innerHTML = "<span data-id=\\"" + uuidv4() + "\\">OK</span>";',
            '    // Safe: validate(reqId) proves hex-and-hyphen RFC-4122 format (0 false positives)',
            '    if (validate(reqId)) {',
            '      document.getElementById("safe-val").innerHTML = "<span>" + reqId + "</span>";',
            '    }',
            '    // Vulnerable: unvalidated bio written directly to innerHTML',
            '    document.getElementById("unsafe").innerHTML = bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'radash-esm': {
        label: 'External: Radash 12.1.0 ESM Utilities (Safe Role vs template() DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Radash 12.1.0 ESM Utilities</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Radash 12.1.0 ESM Utilities</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { get, set, template } from "https://cdn.jsdelivr.net/npm/radash@12.1.0/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const state = set({ role: "member", user: {} }, "user.bio", bio);',
            '    // Safe: untouched sibling property stays concrete (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + get(state, "role") + "</span>";',
            '    // Vulnerable: radash template() interpolates without HTML escaping',
            '    document.getElementById("unsafe").innerHTML = template("<div>{{bio}}</div>", { bio: get(state, "user.bio") });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'ufo-esm-api': {
        label: 'External: ufo 1.5.4 ESM URL Builder + Fetch (Tight CSP, Fetch Trace & XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>ufo 1.5.4 ESM URL Builder + Fetch</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>ufo 1.5.4 ESM URL Builder + Fetch</h1>',
            '  <button id="go">Search</button>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { withQuery, joinURL } from "https://cdn.jsdelivr.net/npm/ufo@1.5.4/+esm";',
            '    document.getElementById("go").addEventListener("click", async () => {',
            '      const q = new URLSearchParams(location.search).get("q") || "js";',
            '      // ufo builds https://api.example.com/v2/search?q=... -> tight connect-src CSP',
            '      const url = withQuery(joinURL("https://api.example.com", "v2", "search"), { q, limit: 10 });',
            '      const res = await fetch(url);',
            '      const data = await res.json();',
            '      // Safe: network response written to textContent (0 false positives)',
            '      document.getElementById("safe").textContent = data.title;',
            '      // Vulnerable: network response snippet written to innerHTML',
            '      document.getElementById("unsafe").innerHTML = data.snippet;',
            '    });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'jose-decode-esm': {
        label: 'External: jose 6.0.8 ESM decodeJwt (Safe textContent vs Claims DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>jose 6.0.8 ESM decodeJwt</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>jose 6.0.8 ESM decodeJwt</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { decodeJwt } from "https://cdn.jsdelivr.net/npm/jose@6.0.8/+esm";',
            '    const token = new URLSearchParams(location.search).get("token");',
            '    if (token) {',
            '      // decodeJwt decodes unverified Base64URL payload claims',
            '      const claims = decodeJwt(token);',
            '      // Safe: JWT claim written to textContent (0 false positives)',
            '      document.getElementById("safe").textContent = claims.sub;',
            '      // Vulnerable: unverified JWT claim rendered as raw HTML',
            '      document.getElementById("unsafe").innerHTML = "<p>" + claims.name + "</p>";',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'jotai-esm': {
        label: 'External: Jotai 2.12.2 ESM Atoms (WeakMap Store, Derived Atom & DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Jotai 2.12.2 ESM Atoms</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Jotai 2.12.2 ESM Atoms</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { atom, createStore } from "https://cdn.jsdelivr.net/npm/jotai@2.12.2/vanilla/+esm";',
            '    const roleAtom = atom("guest");',
            '    const bioAtom = atom("");',
            '    const cardAtom = atom((get) => "<p>" + get(bioAtom) + "</p>");',
            '    const store = createStore();',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    store.set(bioAtom, bio);',
            '    // Safe: independent WeakMap-backed roleAtom stays concrete (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + store.get(roleAtom) + "</span>";',
            '    // Vulnerable: derived cardAtom propagates bioAtom taint into innerHTML',
            '    document.getElementById("unsafe").innerHTML = store.get(cardAtom);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'rxjs-esm': {
        label: 'External: RxJS 7.8.1 ESM Subject + pipe(map) (Safe Status vs Tainted Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>RxJS 7.8.1 ESM Subject + pipe(map)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>RxJS 7.8.1 ESM Subject + pipe(map)</h1>',
            '  <div id="status" class="box"></div>',
            '  <div id="bio" class="box"></div>',
            '  <script type="module">',
            '    import { Subject, map } from "https://cdn.jsdelivr.net/npm/rxjs@7.8.1/+esm";',
            '    const status$ = new Subject();',
            '    const bio$ = new Subject();',
            '    // Safe: status$ emits only concrete string through OperatorSubscriber -> SafeSubscriber',
            '    status$.pipe(map((s) => "Status: " + s)).subscribe((v) => {',
            '      document.getElementById("status").innerHTML = v;',
            '    });',
            '    // Vulnerable: bio$ emits URL query param through pipe(map(...)) into innerHTML',
            '    bio$.pipe(map((b) => "<p>" + b + "</p>")).subscribe((v) => {',
            '      document.getElementById("bio").innerHTML = v;',
            '    });',
            '    status$.next("Ready");',
            '    bio$.next(new URLSearchParams(location.search).get("bio") || "");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'lodash-es-escape': {
        label: 'External: lodash-es 4.17.21 escape() (Safe Escaped vs Raw DOM XSS, Zero unsafe-eval)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>lodash-es 4.17.21 escape()</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>lodash-es 4.17.21 escape()</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="raw" class="box"></div>',
            '  <script type="module">',
            '    import escape from "https://cdn.jsdelivr.net/npm/lodash-es@4.17.21/escape.js/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: lodash escape() proves both the fast-path (!/[&<>"\']/.test) and replace() branches HTML-safe',
            '    document.getElementById("safe").innerHTML = "<p>" + escape(bio) + "</p>";',
            '    // Vulnerable: unescaped bio written directly to innerHTML',
            '    document.getElementById("raw").innerHTML = "<p>" + bio + "</p>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'dequal-dlv-esm': {
        label: 'External: dequal 2.0.3 + dlv 1.1.3 ESM (Deep Equality, Safe Role vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dequal 2.0.3 + dlv 1.1.3 ESM</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dequal 2.0.3 + dlv 1.1.3 ESM</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { dequal } from "https://cdn.jsdelivr.net/npm/dequal@2.0.3/+esm";',
            '    import dlv from "https://cdn.jsdelivr.net/npm/dlv@1.1.3/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const state = { meta: { role: "viewer" }, user: { bio } };',
            '    const matched = dequal({ role: "viewer" }, state.meta);',
            '    // Safe: concrete role resolved through dlv() + dequal() check (0 false positives)',
            '    document.getElementById("safe").innerHTML = matched ? dlv(state, "meta.role") : "none";',
            '    // Vulnerable: tainted bio retrieved via dlv() flows into innerHTML',
            '    document.getElementById("unsafe").innerHTML = dlv(state, "user.bio");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'change-case-esm': {
        label: 'External: change-case 5.4.4 ESM (Safe camelCase/textContent vs Raw Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>change-case 5.4.4 ESM</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>change-case 5.4.4 ESM</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="label" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { camelCase } from "https://cdn.jsdelivr.net/npm/change-case@5.4.4/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    const key = p.get("key") || "user_name";',
            '    const bio = p.get("bio") || "";',
            '    // Safe: user key written to textContent and constant literal transformed via camelCase (0 FP)',
            '    document.getElementById("safe").textContent = camelCase(key);',
            '    document.getElementById("label").innerHTML = "<span>" + camelCase("hello_world") + "</span>";',
            '    // Vulnerable: raw query bio interpolated alongside formatted label -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<strong>" + camelCase("user_bio") + ":</strong> " + bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'bytes-esm': {
        label: 'External: bytes 3.1.2 ESM Size Parser (Numeric parse() Safe vs Tainted Note XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>bytes 3.1.2 ESM Size Parser</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>bytes 3.1.2 ESM Size Parser</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import bytes from "https://cdn.jsdelivr.net/npm/bytes@3.1.2/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    const sz = p.get("sz") || "1kb";',
            '    const note = p.get("note") || "";',
            '    // Safe: bytes.parse() returns a numeric byte count or null (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>Bytes: " + bytes.parse(sz) + "</span>";',
            '    // Vulnerable: raw query note flows into innerHTML -> DOM XSS PoC (?note=...)',
            '    document.getElementById("unsafe").innerHTML = "<p>" + note + "</p>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'tiny-emitter-esm': {
        label: 'External: tiny-emitter 2.1.0 ESM Event Bus (Channel Isolation + DOM XSS PoC)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>tiny-emitter 2.1.0 ESM Event Bus</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>tiny-emitter 2.1.0 ESM Event Bus</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import Emitter from "https://cdn.jsdelivr.net/npm/tiny-emitter@2.1.0/+esm";',
            '    const bus = new Emitter();',
            '    // Safe: isolated "status" channel only emits concrete literal "OK" (0 false positives)',
            '    bus.on("status", (s) => { document.getElementById("safe").innerHTML = "<span>" + s + "</span>"; });',
            '    // Vulnerable: "bio" channel delivers URL query param into innerHTML -> DOM XSS PoC (?bio=...)',
            '    bus.on("bio", (b) => { document.getElementById("unsafe").innerHTML = b; });',
            '    bus.emit("status", "OK");',
            '    bus.emit("bio", new URLSearchParams(location.search).get("bio") || "");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'slugify-esm': {
        label: 'External: slugify 1.6.6 ESM (Safe Literal Slug vs javascript: URL Scheme Bypass)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>slugify 1.6.6 ESM</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>slugify 1.6.6 ESM</h1>',
            '  <div id="safe" class="box"></div>',
            '  <p><a id="link" href="/">Open article</a></p>',
            '  <script type="module">',
            '    import slugify from "https://cdn.jsdelivr.net/npm/slugify@1.6.6/+esm";',
            '    const slug = new URLSearchParams(location.search).get("slug") || "welcome";',
            '    // Safe: concrete literal slugified into innerHTML (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + slugify("Hello World!") + "</span>";',
            '    // Vulnerable: slugify() preserves colons and parentheses verbatim:',
            '    //   slugify("javascript:alert(1)") === "javascript:alert(1)" -> XSS in href!',
            '    document.getElementById("link").href = slugify(slug);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'lru-cache-esm': {
        label: 'External: lru-cache 11.0.2 ESM Cache (Safe Role Entry vs Tainted Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>lru-cache 11.0.2 ESM Cache</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>lru-cache 11.0.2 ESM Cache</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { LRUCache } from "https://cdn.jsdelivr.net/npm/lru-cache@11.0.2/+esm";',
            '    const cache = new LRUCache({ max: 16 });',
            '    cache.set("role", "viewer");',
            '    cache.set("bio", new URLSearchParams(location.search).get("bio") || "");',
            '    // Safe: "role" cache entry is constant literal "viewer" (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + cache.get("role") + "</span>";',
            '    // Vulnerable: "bio" cache entry carries URL query param into innerHTML -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = cache.get("bio") || "";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'rfdc-esm': {
        label: 'External: rfdc 1.4.1 ESM Deep Clone (Safe Role vs Tainted Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>rfdc 1.4.1 ESM Deep Clone</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>rfdc 1.4.1 ESM Deep Clone</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import rfdc from "https://cdn.jsdelivr.net/npm/rfdc@1.4.1/+esm";',
            '    const clone = rfdc();',
            '    const user = clone({ role: "viewer", bio: new URLSearchParams(location.search).get("bio") || "" });',
            '    // Safe: cloned constant literal role (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + user.role + "</span>";',
            '    // Vulnerable: cloned URL query param bio flows to innerHTML -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = user.bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'scule-esm': {
        label: 'External: scule 1.3.0 ESM Case Utils (Safe camelCase vs Tainted titleCase DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>scule 1.3.0 ESM Case Utils</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>scule 1.3.0 ESM Case Utils</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { camelCase, titleCase } from "https://cdn.jsdelivr.net/npm/scule@1.3.0/+esm";',
            '    const q = new URLSearchParams(location.search).get("q") || "";',
            '    // Safe: concrete literal case conversion (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + camelCase("hello-world") + "</span>";',
            '    // Vulnerable: titleCase() preserves HTML tags from URL query param -> DOM XSS PoC (?q=...)',
            '    document.getElementById("unsafe").innerHTML = titleCase(q);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'p-limit-esm': {
        label: 'External: p-limit 6.2.0 ESM Concurrency Queue (Safe Literal vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>p-limit 6.2.0 ESM Concurrency Queue</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>p-limit 6.2.0 ESM Concurrency Queue</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pLimit from "https://cdn.jsdelivr.net/npm/p-limit@6.2.0/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const limit = pLimit(2);',
            '    // Safe: constant task result through concurrency limiter (0 false positives)',
            '    limit(() => "ready").then((s) => { document.getElementById("safe").innerHTML = "<span>" + s + "</span>"; });',
            '    // Vulnerable: tainted bio flows through async task promise -> DOM XSS PoC (?bio=...)',
            '    limit(() => bio).then((v) => { document.getElementById("unsafe").innerHTML = v; });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'pathe-esm': {
        label: 'External: pathe 2.0.3 ESM Path Utils (Safe Normalized Path vs Tainted Path XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>pathe 2.0.3 ESM Path Utils</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>pathe 2.0.3 ESM Path Utils</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { join, normalize } from "https://cdn.jsdelivr.net/npm/pathe@2.0.3/+esm";',
            '    const p = new URLSearchParams(location.search).get("p") || "";',
            '    // Safe: normalized static POSIX path (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<code>" + normalize(join("/docs", "guide.html")) + "</code>";',
            '    // Vulnerable: attacker path segment flows through join/normalize -> DOM XSS PoC (?p=...)',
            '    document.getElementById("unsafe").innerHTML = normalize(join("/docs", p));',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'ohash-esm': {
        label: 'External: ohash 2.0.11 ESM Serializer (Safe Object vs Tainted Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>ohash 2.0.11 ESM Serializer</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>ohash 2.0.11 ESM Serializer</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { serialize } from "https://cdn.jsdelivr.net/npm/ohash@2.0.11/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: deterministic serialization of static metadata (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<code>" + serialize({ role: "viewer" }) + "</code>";',
            '    // Vulnerable: serialized object embeds raw HTML payload -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = serialize({ bio });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'dedent-esm': {
        label: 'External: dedent 1.5.3 ESM Tagged Template (Safe Literal vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dedent 1.5.3 ESM Tagged Template</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dedent 1.5.3 ESM Tagged Template</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import dedent from "https://cdn.jsdelivr.net/npm/dedent@1.5.3/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: static dedented markup (0 false positives)',
            '    document.getElementById("safe").innerHTML = dedent`',
            '      <p>Welcome</p>',
            '    `;',
            '    // Vulnerable: interpolated query param flows through dedent tag -> DOM XSS PoC (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = dedent`',
            '      <div>${bio}</div>',
            '    `;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'fast-deep-equal-esm': {
        label: 'External: fast-deep-equal 3.1.3 ESM Equality (Safe Compare vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>fast-deep-equal 3.1.3 ESM Equality</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>fast-deep-equal 3.1.3 ESM Equality</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import equal from "https://cdn.jsdelivr.net/npm/fast-deep-equal@3.1.3/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const same = equal({ role: "viewer" }, { role: "viewer" });',
            '    // Safe: boolean result selects constant labels (0 false positives)',
            '    document.getElementById("safe").innerHTML = same ? "<span>Match</span>" : "<span>Diff</span>";',
            '    // Vulnerable: when non-equal config triggers fallback, raw bio hits innerHTML -> DOM XSS PoC (?bio=...)',
            '    if (!equal({ bio }, { bio: "default" })) {',
            '      document.getElementById("unsafe").innerHTML = bio;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'microdiff-esm': {
        label: 'External: microdiff 1.4.0 ESM Object Diff (Safe Diff vs Tainted Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>microdiff 1.4.0 ESM Object Diff</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>microdiff 1.4.0 ESM Object Diff</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import diff from "https://cdn.jsdelivr.net/npm/microdiff@1.4.0/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const safeChanges = diff({ role: "guest" }, { role: "member" });',
            '    // Safe: static object diff produces constant replacement string (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + safeChanges[0].value + "</span>";',
            '    // Vulnerable: diff value carries attacker bio -> DOM XSS PoC (?bio=...)',
            '    const userChanges = diff({ bio: "old" }, { bio });',
            '    document.getElementById("unsafe").innerHTML = userChanges[0].value;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'colorette-esm': {
        label: 'External: colorette 2.0.20 ESM ANSI Styles (Safe Label vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>colorette 2.0.20 ESM ANSI Styles</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>colorette 2.0.20 ESM ANSI Styles</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { createColors } from "https://cdn.jsdelivr.net/npm/colorette@2.0.20/+esm";',
            '    const { bold } = createColors({ useColor: true });',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: constant status styled via colorette (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + bold("READY") + "</span>";',
            '    // Vulnerable: attacker bio flows through bold() into innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = bold(bio);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'escape-string-regexp-esm': {
        label: 'External: escape-string-regexp 5.0.0 ESM (Safe Literal vs Raw Bio DOM XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>escape-string-regexp 5.0.0 ESM</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>escape-string-regexp 5.0.0 ESM</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import escapeStringRegexp from "https://cdn.jsdelivr.net/npm/escape-string-regexp@5.0.0/+esm";',
            '    const q = new URLSearchParams(location.search).get("q") || "";',
            '    // Safe: regex-escaped constant string written to innerHTML (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<code>" + escapeStringRegexp("v1.0 (stable)") + "</code>";',
            '    // Vulnerable: regex escaping does NOT escape HTML metacharacters -> DOM XSS (?q=...)',
            '    document.getElementById("unsafe").innerHTML = "<code>" + escapeStringRegexp(q) + "</code>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'fast-safe-stringify-esm': {
        label: 'External: fast-safe-stringify 2.1.1 ESM Serializer (Fetch Trace, Safe vs XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>fast-safe-stringify 2.1.1 ESM Serializer</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>fast-safe-stringify 2.1.1 ESM Serializer</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import stringify from "https://cdn.jsdelivr.net/npm/fast-safe-stringify@2.1.1/+esm";',
            '    const note = new URLSearchParams(location.search).get("note") || "";',
            '    const safeJson = stringify({ status: "ok", version: 2 });',
            '    // Safe: constant serialized metadata (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<pre>" + safeJson + "</pre>";',
            '    const payload = stringify({ note });',
            '    fetch("https://api.example.com/audit", {',
            '      method: "POST",',
            '      headers: { "Content-Type": "application/json" },',
            '      body: payload,',
            '    });',
            '    // Vulnerable: JSON serialization does NOT escape HTML tags -> DOM XSS (?note=...)',
            '    document.getElementById("unsafe").innerHTML = "<pre>" + payload + "</pre>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'deepmerge-esm': {
        label: 'External: deepmerge 4.3.1 ESM Deep Merge (Safe Config vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>deepmerge 4.3.1 ESM Deep Merge</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>deepmerge 4.3.1 ESM Deep Merge</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import deepmerge from "https://cdn.jsdelivr.net/npm/deepmerge@4.3.1/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const safeCfg = deepmerge({ theme: "light" }, { user: { role: "viewer" } });',
            '    // Safe: deepmerge of static config objects produces constant string (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + safeCfg.user.role + "</span>";',
            '    // Vulnerable: merged user.bio flows to innerHTML (?bio=...)',
            '    const userCfg = deepmerge({ theme: "light" }, { user: { bio } });',
            '    document.getElementById("unsafe").innerHTML = userCfg.user.bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'tinycolor2-esm': {
        label: 'External: tinycolor2 1.6.0 ESM Color (Safe toHexString vs getOriginalInput XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>tinycolor2 1.6.0 ESM Color</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>tinycolor2 1.6.0 ESM Color</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import tinycolor from "https://cdn.jsdelivr.net/npm/tinycolor2@1.6.0/+esm";',
            '    const raw = new URLSearchParams(location.search).get("color") || "#336699";',
            '    const tc = tinycolor(raw);',
            '    // Safe: toHexString() outputs strictly "#RRGGBB" hex digits (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + tc.toHexString() + "</span>";',
            '    // Vulnerable: getOriginalInput() returns the raw untrusted color string (?color=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + tc.getOriginalInput() + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'pretty-bytes-esm': {
        label: 'External: pretty-bytes 6.1.1 ESM Formatter (Safe Size vs Tainted Note XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>pretty-bytes 6.1.1 ESM Formatter</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>pretty-bytes 6.1.1 ESM Formatter</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import prettyBytes from "https://cdn.jsdelivr.net/npm/pretty-bytes@6.1.1/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    const bytes = Number(params.get("size") || "2048");',
            '    const label = params.get("label") || "";',
            '    // Safe: prettyBytes(Number(...)) formats a numeric size with unit suffix (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + prettyBytes(bytes) + "</span>";',
            '    // Vulnerable: untrusted file label concatenated into innerHTML (?label=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + label + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'picocolors-esm': {
        label: 'External: picocolors 1.1.1 ESM ANSI Styles (Safe Label vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>picocolors 1.1.1 ESM ANSI Styles</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>picocolors 1.1.1 ESM ANSI Styles</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pc from "https://cdn.jsdelivr.net/npm/picocolors@1.1.1/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: static status styled through picocolors (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<pre>" + pc.green("status: ok") + "</pre>";',
            '    // Vulnerable: ANSI wrapper does not HTML-escape untrusted bio (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<pre>" + pc.bold(bio) + "</pre>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'fast-json-stable-stringify-esm': {
        label: 'External: fast-json-stable-stringify 2.1.0 ESM (Fetch Trace, Safe vs XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>fast-json-stable-stringify 2.1.0 ESM</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>fast-json-stable-stringify 2.1.0 ESM</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import stringify from "https://cdn.jsdelivr.net/npm/fast-json-stable-stringify@2.1.0/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const safePayload = stringify({ role: "viewer", theme: "light" });',
            '    // Exercises fetch-trace + csp-derive (connect-src https://api.example.com)',
            '    fetch("https://api.example.com/v1/profile", {',
            '      method: "POST",',
            '      headers: { "Content-Type": "application/json" },',
            '      body: safePayload,',
            '    });',
            '    // Safe: deterministic JSON of static fields (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<pre>" + safePayload + "</pre>";',
            '    // Vulnerable: JSON serialization does not HTML-escape "<img ...>" (?bio=...)',
            '    const userPayload = stringify({ bio, role: "viewer" });',
            '    document.getElementById("unsafe").innerHTML = "<pre>" + userPayload + "</pre>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'quick-lru-esm': {
        label: 'External: quick-lru 7.0.0 ESM Cache (Safe Role vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>quick-lru 7.0.0 ESM Cache</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>quick-lru 7.0.0 ESM Cache</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import QuickLRU from "https://cdn.jsdelivr.net/npm/quick-lru@7.0.0/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const cache = new QuickLRU({ maxSize: 16 });',
            '    cache.set("role", "member");',
            '    cache.set("bio", bio);',
            '    // Safe: key-isolated static cache entry (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + cache.get("role") + "</span>";',
            '    // Vulnerable: tainted cache entry rendered via innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + cache.get("bio") + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'copy-anything-esm': {
        label: 'External: copy-anything 3.0.5 ESM Deep Clone (Safe Role vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>copy-anything 3.0.5 ESM Deep Clone</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>copy-anything 3.0.5 ESM Deep Clone</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { copy } from "https://cdn.jsdelivr.net/npm/copy-anything@3.0.5/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const cloned = copy({ role: "member", bio });',
            '    // Safe: static role field preserved across deep clone (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + cloned.role + "</span>";',
            '    // Vulnerable: untrusted bio field cloned into innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + cloned.bio + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'strip-ansi-esm': {
        label: 'External: strip-ansi 7.1.0 ESM (Transitive ansi-regex, Safe vs Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>strip-ansi 7.1.0 ESM</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>strip-ansi 7.1.0 ESM</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import stripAnsi from "https://cdn.jsdelivr.net/npm/strip-ansi@7.1.0/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: ANSI-stripped static status literal (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<pre>" + stripAnsi("\\u001B[32mok\\u001B[39m") + "</pre>";',
            '    // Vulnerable: stripAnsi removes ANSI escape codes only, not HTML tags (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<pre>" + stripAnsi(bio) + "</pre>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'merge-anything-esm': {
        label: 'External: merge-anything 5.1.7 ESM Deep Merge (Safe Config vs Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>merge-anything 5.1.7 ESM Deep Merge</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>merge-anything 5.1.7 ESM Deep Merge</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { merge } from "https://cdn.jsdelivr.net/npm/merge-anything@5.1.7/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const safeCfg = merge({ role: "member" }, { theme: "dark" });',
            '    const userCfg = merge({ role: "member" }, { bio });',
            '    // Safe: static merged configuration stays untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + safeCfg.role + "</span>";',
            '    // Vulnerable: merged untrusted bio flows into innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + userCfg.bio + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'escape-html-esm': {
        label: 'External: escape-html 1.0.3 ESM Escaper (Safe Text/Attr vs href & Raw XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>escape-html 1.0.3 ESM Escaper</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>escape-html 1.0.3 ESM Escaper</h1>',
            '  <div id="safe" class="box"></div>',
            '  <a id="link" class="box">Profile</a>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import escapeHtml from "https://cdn.jsdelivr.net/npm/escape-html@1.0.3/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const esc = escapeHtml(bio);',
            '    // Safe: escapeHtml() encodes &, ", \', <, > — inert in HTML text & quoted attrs (0 FP)',
            '    document.getElementById("safe").innerHTML = "<p title=\\"" + esc + "\\">" + esc + "</p>";',
            '    // Vulnerable: HTML entity escaping does NOT block javascript: URL schemes in href',
            '    document.getElementById("link").href = esc;',
            '    // Vulnerable: unescaped bio flows directly into innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + bio + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'semver-esm': {
        label: 'External: semver 7.6.3 ESM Version Parser (semver.valid Safe vs Raw XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>semver 7.6.3 ESM Version Parser</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>semver 7.6.3 ESM Version Parser</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import semver from "https://cdn.jsdelivr.net/npm/semver@7.6.3/+esm";',
            '    const ver = new URLSearchParams(location.search).get("v") || "";',
            '    const parsed = semver.valid(ver);',
            '    // Safe: semver.valid() strictly validates SemVer tokens (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + (parsed || "0.0.0") + "</span>";',
            '    // Vulnerable: raw unvalidated version string flows into innerHTML (?v=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + ver + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'js-base64-esm': {
        label: 'External: js-base64 3.7.7 ESM Codec (Base64.encode Safe vs decode XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>js-base64 3.7.7 ESM Codec</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>js-base64 3.7.7 ESM Codec</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { Base64 } from "https://cdn.jsdelivr.net/npm/js-base64@3.7.7/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: static Base64-encoded literal stays untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + Base64.encode("hello") + "</span>";',
            '    // Vulnerable: decoded attacker Base64 payload flows into innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + Base64.decode(bio) + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'classnames-esm': {
        label: 'External: classnames 2.5.1 ESM Class Builder (Safe Literal vs Attr-Breakout XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>classnames 2.5.1 ESM Class Builder</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>classnames 2.5.1 ESM Class Builder</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import classNames from "https://cdn.jsdelivr.net/npm/classnames@2.5.1/+esm";',
            '    const theme = new URLSearchParams(location.search).get("theme") || "";',
            '    const safeCls = classNames("btn", { "btn-active": true, "btn-disabled": false });',
            '    const badCls = classNames("btn", theme);',
            '    // Safe: static conditional class names stay untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span class=\\"" + safeCls + "\\">OK</span>";',
            '    // Vulnerable: attacker class string breaks out of class="..." attribute (?theme=...)',
            '    document.getElementById("unsafe").innerHTML = "<span class=\\"" + badCls + "\\">User</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'kleur-esm': {
        label: 'External: kleur 4.1.5 ESM ANSI Styles (Safe Label vs Tainted Note XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>kleur 4.1.5 ESM ANSI Styles</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>kleur 4.1.5 ESM ANSI Styles</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import kleur from "https://cdn.jsdelivr.net/npm/kleur@4.1.5/+esm";',
            '    const note = new URLSearchParams(location.search).get("note") || "";',
            '    // Safe: static styled literal stays untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<pre>" + kleur.bold("status: ok") + "</pre>";',
            '    // Vulnerable: untrusted note wrapped in ANSI style flows into innerHTML (?note=...)',
            '    document.getElementById("unsafe").innerHTML = "<pre>" + kleur.red(note) + "</pre>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'just-clone-esm': {
        label: 'External: just-clone 6.2.0 ESM Deep Clone (Safe Role vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-clone 6.2.0 ESM Deep Clone</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-clone 6.2.0 ESM Deep Clone</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import clone from "https://cdn.jsdelivr.net/npm/just-clone@6.2.0/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const copy = clone({ role: "member", profile: { bio } });',
            '    // Safe: cloned static role field stays untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + copy.role + "</span>";',
            '    // Vulnerable: deep-cloned untrusted bio flows into innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + copy.profile.bio + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'mem-esm': {
        label: 'External: mem 9.0.2 ESM Memoization (Safe Tag vs Tainted Label XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>mem 9.0.2 ESM Memoization</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>mem 9.0.2 ESM Memoization</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import mem from "https://cdn.jsdelivr.net/npm/mem@9.0.2/+esm";',
            '    const formatTag = mem((label) => "[" + String(label).trim() + "]");',
            '    // Safe: memoized static tag stays untainted (0 false positives)',
            '    document.getElementById("safe").textContent = formatTag("release");',
            '    // Vulnerable: memoized user hash label flows into innerHTML (#raw=...)',
            '    if (location.hash.startsWith("#raw=")) {',
            '      document.getElementById("unsafe").innerHTML = formatTag(location.hash.slice(5));',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'just-pick-esm': {
        label: 'External: just-pick 4.2.0 ESM Object Pick (Safe Role vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-pick 4.2.0 ESM Object Pick</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-pick 4.2.0 ESM Object Pick</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pick from "https://cdn.jsdelivr.net/npm/just-pick@4.2.0/+esm";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const chosen = pick({ role: "member", bio, internal: "hidden" }, ["role", "bio"]);',
            '    // Safe: picked static role field stays untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + chosen.role + "</span>";',
            '    // Vulnerable: picked untrusted bio flows into innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = "<span>" + chosen.bio + "</span>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'just-safe-set-esm': {
        label: 'External: just-safe-set 4.2.0 ESM Safe Path Set (Safe Subtitle vs Tainted Banner XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-safe-set 4.2.0 ESM Safe Path Set</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-safe-set 4.2.0 ESM Safe Path Set</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import set from "https://cdn.jsdelivr.net/npm/just-safe-set@4.2.0/+esm";',
            '    const state = { ui: { title: "Dashboard" } };',
            '    set(state, "ui.subtitle", "Ready");',
            '    // Safe: static nested field set stays untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<strong>" + state.ui.subtitle + "</strong>";',
            '    // Vulnerable: untrusted hash message written into ui.banner flows into innerHTML (#msg=...)',
            '    if (location.hash.startsWith("#msg=")) {',
            '      set(state, "ui.banner", location.hash.slice(5));',
            '      document.getElementById("unsafe").innerHTML = state.ui.banner;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'just-camel-case-esm': {
        label: 'External: just-camel-case 6.2.0 ESM Case Converter (Safe Key vs Tainted Label XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-camel-case 6.2.0 ESM Case Converter</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-camel-case 6.2.0 ESM Case Converter</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import camelCase from "https://cdn.jsdelivr.net/npm/just-camel-case@6.2.0/+esm";',
            '    // Safe: converted static identifier stays untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<code>" + camelCase("user-profile-header") + "</code>";',
            '    // Vulnerable: camelCase() does not HTML-escape untrusted input (#k=...)',
            '    if (location.hash.startsWith("#k=")) {',
            '      document.getElementById("unsafe").innerHTML = camelCase(location.hash.slice(3));',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'p-timeout-esm': {
        label: 'External: p-timeout 6.1.4 ESM Async Fetch Timeout (Fetch Trace + Banner XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>p-timeout 6.1.4 ESM Async Fetch Timeout</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>p-timeout 6.1.4 ESM Async Fetch Timeout</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pTimeout from "https://cdn.jsdelivr.net/npm/p-timeout@6.1.4/+esm";',
            '    const res = await pTimeout(',
            '      fetch("https://api.example.com/v1/feed", { headers: { Accept: "application/json" } }),',
            '      { milliseconds: 4000 }',
            '    );',
            '    const data = await res.json();',
            '    // Safe: API title written via textContent (also captured by fetch-trace & csp-derive)',
            '    document.getElementById("safe").textContent = data.title || "Feed";',
            '    // Vulnerable: untrusted hash banner flows directly into innerHTML (#banner=...)',
            '    if (location.hash.startsWith("#banner=")) {',
            '      document.getElementById("unsafe").innerHTML = location.hash.slice(8);',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cva-esm': {
        label: 'External: class-variance-authority 0.7.1 ESM Variants (Safe Button vs Attr XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>class-variance-authority 0.7.1 ESM Variants</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>class-variance-authority 0.7.1 ESM Variants</h1>',
            '  <button id="cta">Action</button>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { cva } from "https://cdn.jsdelivr.net/npm/class-variance-authority@0.7.1/+esm";',
            '    const button = cva("btn", {',
            '      variants: {',
            '        intent: { primary: "btn-primary", danger: "btn-danger" },',
            '        size: { sm: "text-sm", lg: "text-lg" }',
            '      },',
            '      defaultVariants: { intent: "primary", size: "sm" }',
            '    });',
            '    // Safe: static variant className assignment (0 false positives)',
            '    document.getElementById("cta").className = button({ intent: "primary", size: "lg" });',
            '    // Vulnerable: untrusted className interpolated into innerHTML (#cls=...)',
            '    if (location.hash.startsWith("#cls=")) {',
            '      document.getElementById("unsafe").innerHTML = "<span class=\\"" + button({ className: location.hash.slice(5) }) + "\\">Badge</span>";',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'tiny-invariant-esm': {
        label: 'External: tiny-invariant 1.3.3 ESM Assertions (Allowlist Guard Safe vs Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>tiny-invariant 1.3.3 ESM Assertions</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>tiny-invariant 1.3.3 ESM Assertions</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import invariant from "https://cdn.jsdelivr.net/npm/tiny-invariant@1.3.3/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // Safe: invariant() throws unless role is in the literal allowlist (0 false positives)',
            '    const role = p.get("role") || "guest";',
            '    invariant(["admin", "viewer", "guest"].includes(role), "Invalid role");',
            '    document.getElementById("safe").innerHTML = "<strong>" + role + "</strong>";',
            '    // Vulnerable: non-empty check does not sanitize HTML (?bio=<img src=x onerror=alert(1)>)',
            '    const bio = p.get("bio") || "";',
            '    invariant(bio.length > 0, "Bio required");',
            '    document.getElementById("unsafe").innerHTML = bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'flatted-esm': {
        label: 'External: flatted 3.3.2 ESM Circular JSON (Fetch Trace, Safe Graph vs Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>flatted 3.3.2 ESM Circular JSON</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>flatted 3.3.2 ESM Circular JSON</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { stringify, parse } from "https://cdn.jsdelivr.net/npm/flatted@3.3.2/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // Safe: circular graph with static fields round-tripped through flatted (0 false positives)',
            '    const safeGraph = { role: "member", level: 2 };',
            '    safeGraph.self = safeGraph;',
            '    const safeCopy = parse(stringify(safeGraph));',
            '    document.getElementById("safe").innerHTML = "<span>" + safeCopy.role + "</span>";',
            '    // Vulnerable: attacker-controlled bio round-tripped through flatted & posted via fetch()',
            '    const userGraph = { bio: p.get("bio") || "" };',
            '    userGraph.self = userGraph;',
            '    const wire = stringify(userGraph);',
            '    fetch("https://api.example.com/v1/snapshot", {',
            '      method: "POST",',
            '      headers: { "Content-Type": "application/json" },',
            '      body: wire',
            '    });',
            '    document.getElementById("unsafe").innerHTML = parse(wire).bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'html-escaper-esm': {
        label: 'External: html-escaper 3.0.3 ESM Escaper (escape Safe vs unescape & href XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>html-escaper 3.0.3 ESM Escaper</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>html-escaper 3.0.3 ESM Escaper</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <a id="link" href="#">Continue</a>',
            '  <script type="module">',
            '    import { escape, unescape } from "https://cdn.jsdelivr.net/npm/html-escaper@3.0.3/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    const q = p.get("q") || "";',
            '    // Safe: escape() encodes HTML special characters in element text context (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<p>" + escape(q) + "</p>";',
            '    // Vulnerable 1: unescape() decodes entities back into raw HTML markup (?q=...)',
            '    document.getElementById("unsafe").innerHTML = unescape(q);',
            '    // Vulnerable 2: HTML escaping does not block javascript: URL schemes in href (?next=javascript:alert(1))',
            '    document.getElementById("link").href = escape(p.get("next") || "");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'ulid-esm': {
        label: 'External: ulid 2.3.0 ESM Monotonic IDs (Safe ulid() vs Tainted Note XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>ulid 2.3.0 ESM Monotonic IDs</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>ulid 2.3.0 ESM Monotonic IDs</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { ulid } from "https://cdn.jsdelivr.net/npm/ulid@2.3.0/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // Safe: generated Crockford Base32 ULID is untainted (0 false positives)',
            '    const id = ulid();',
            '    document.getElementById("safe").innerHTML = "<code>" + id + "</code>";',
            '    // Vulnerable: untrusted note query parameter injected into innerHTML (?note=...)',
            '    document.getElementById("unsafe").innerHTML = p.get("note") || "";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'colord-esm': {
        label: 'External: colord 2.9.3 ESM Colors (Safe toHex() vs Tainted Label XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>colord 2.9.3 ESM Colors</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>colord 2.9.3 ESM Colors</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { colord } from "https://cdn.jsdelivr.net/npm/colord@2.9.3/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // Safe: computed hex color from static base color (0 false positives)',
            '    const accent = colord("#336699").lighten(0.1).toHex();',
            '    document.getElementById("safe").innerHTML = "<span>" + accent + "</span>";',
            '    // Vulnerable: untrusted swatch label written into innerHTML (?label=...)',
            '    document.getElementById("unsafe").innerHTML = p.get("label") || "";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'big-js-esm': {
        label: 'External: big.js 6.2.2 ESM Decimals (Safe Arithmetic vs Tainted Memo XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>big.js 6.2.2 ESM Decimals</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>big.js 6.2.2 ESM Decimals</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import Big from "https://cdn.jsdelivr.net/npm/big.js@6.2.2/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // Safe: arbitrary-precision arithmetic on constant inputs (0 false positives)',
            '    const total = new Big("19.99").times(3).toFixed(2);',
            '    document.getElementById("safe").innerHTML = "<strong>$" + total + "</strong>";',
            '    // Vulnerable: untrusted invoice memo rendered via innerHTML (?memo=...)',
            '    document.getElementById("unsafe").innerHTML = p.get("memo") || "";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'p-map-esm': {
        label: 'External: p-map 7.0.3 ESM Async Mapper (Safe Uppercase vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>p-map 7.0.3 ESM Async Mapper</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>p-map 7.0.3 ESM Async Mapper</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pMap from "https://cdn.jsdelivr.net/npm/p-map@7.0.3/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // Safe: concurrent async transform over static tags (0 false positives)',
            '    const tags = await pMap(["alpha", "beta"], async (x) => x.toUpperCase(), { concurrency: 2 });',
            '    document.getElementById("safe").innerHTML = "<span>" + tags.join(", ") + "</span>";',
            '    // Vulnerable: untrusted bio mapped through async pMap worker into innerHTML (?bio=...)',
            '    const rendered = await pMap([p.get("bio") || ""], async (x) => x, { concurrency: 1 });',
            '    document.getElementById("unsafe").innerHTML = rendered[0];',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'p-retry-esm': {
        label: 'External: p-retry 6.2.1 ESM Async Retry (Fetch Trace, Safe Status vs Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>p-retry 6.2.1 ESM Async Retry</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>p-retry 6.2.1 ESM Async Retry</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pRetry from "https://cdn.jsdelivr.net/npm/p-retry@6.2.1/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // Safe: retried health check to static API endpoint (traced by Fetch & CSP connect-src)',
            '    const status = await pRetry(async () => {',
            '      const res = await fetch("https://api.example.com/v1/health");',
            '      return res.ok ? "online" : "degraded";',
            '    }, { retries: 1, minTimeout: 10 });',
            '    document.getElementById("safe").innerHTML = "<span>" + status + "</span>";',
            '    // Vulnerable: untrusted status banner written into innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = p.get("bio") || "";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'camelcase-esm': {
        label: 'External: camelcase 8.0.0 ESM Case Converter (Safe Key vs Tainted Label XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>camelcase 8.0.0 ESM Case Converter</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>camelcase 8.0.0 ESM Case Converter</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import camelCase from "https://cdn.jsdelivr.net/npm/camelcase@8.0.0/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // Safe: static kebab-case identifier converted to camelCase (0 false positives)',
            '    const key = camelCase("user-profile-card");',
            '    document.getElementById("safe").innerHTML = "<code>" + key + "</code>";',
            '    // Vulnerable: untrusted label written via innerHTML (?label=...)',
            '    document.getElementById("unsafe").innerHTML = p.get("label") || "";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'decimal-js-light-esm': {
        label: 'External: decimal.js-light 2.5.1 ESM Math (Safe Total vs Tainted Note XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>decimal.js-light 2.5.1 ESM Math</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>decimal.js-light 2.5.1 ESM Math</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import Decimal from "https://cdn.jsdelivr.net/npm/decimal.js-light@2.5.1/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // Safe: arbitrary-precision arithmetic on constant prices (0 false positives)',
            '    const total = new Decimal("12.50").times(4).toFixed(2);',
            '    document.getElementById("safe").innerHTML = "<strong>$" + total + "</strong>";',
            '    // Vulnerable: untrusted receipt note written into innerHTML (?note=...)',
            '    document.getElementById("unsafe").innerHTML = p.get("note") || "";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'tiny-lru-esm': {
        label: 'External: tiny-lru 11.2.9 ESM LRU Cache (Safe Entry vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>tiny-lru 11.2.9 ESM LRU Cache</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>tiny-lru 11.2.9 ESM LRU Cache</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { lru } from "https://cdn.jsdelivr.net/npm/tiny-lru@11.2.9/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    const cache = lru(16);',
            '    cache.set("role", "member");',
            '    cache.set("bio", p.get("bio") || "");',
            '    // Safe: static role entry retrieved from LRU cache (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<span>" + cache.get("role") + "</span>";',
            '    // Vulnerable: untrusted cached bio written into innerHTML (?bio=...)',
            '    document.getElementById("unsafe").innerHTML = cache.get("bio");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'escape-goat-esm': {
        label: 'External: escape-goat 4.0.0 ESM Escaper (htmlEscape Safe vs htmlUnescape & href XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>escape-goat 4.0.0 ESM Escaper</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>escape-goat 4.0.0 ESM Escaper</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <a id="go" href="#">Continue</a>',
            '  <script type="module">',
            '    import { htmlEscape, htmlUnescape } from "https://cdn.jsdelivr.net/npm/escape-goat@4.0.0/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    const q = p.get("q") || "";',
            '    const next = p.get("next") || "";',
            '    // Safe: HTML-escaped text inside element body & quoted attribute (0 false positives)',
            '    const esc = htmlEscape(q);',
            '    document.getElementById("safe").innerHTML = "<p title=\\"" + esc + "\\">" + esc + "</p>";',
            '    // Vulnerable 1: htmlUnescape restores raw markup before innerHTML (?q=...)',
            '    document.getElementById("unsafe").innerHTML = htmlUnescape(esc);',
            '    // Vulnerable 2: HTML escaping does not block javascript: URLs in href (?next=...)',
            '    document.getElementById("go").href = htmlEscape(next);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'delay-esm': {
        label: 'External: delay 6.0.0 ESM Async Delay (Fetch Trace, Safe Status vs Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>delay 6.0.0 ESM Async Delay</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>delay 6.0.0 ESM Async Delay</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import delay from "https://esm.sh/delay@6.0.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const res = await fetch("https://api.example.com/v1/status?q=" + encodeURIComponent(bio));',
            '    // Safe: constant delayed status string + numeric HTTP status (0 false positives)',
            '    const safeStatus = await delay(50, { value: "ready:" });',
            '    document.getElementById("safe").innerHTML = safeStatus + res.status;',
            '    // Vulnerable: attacker-controlled bio passes through delay() -> innerHTML',
            '    const delayedBio = await delay(50, { value: bio });',
            '    document.getElementById("unsafe").innerHTML = delayedBio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'filesize-esm': {
        label: 'External: filesize 10.1.6 ESM Formatter (Numeric Size Safe vs Tainted Note XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>filesize 10.1.6 ESM Formatter</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>filesize 10.1.6 ESM Formatter</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { filesize } from "https://esm.sh/filesize@10.1.6?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    const bytes = Number(p.get("bytes")) || 1048576;',
            '    const note = p.get("note") || "";',
            '    // Safe: numeric byte count formatted via filesize() (0 false positives)',
            '    document.getElementById("safe").innerHTML = filesize(bytes);',
            '    // Vulnerable: raw note injected into innerHTML (?note=...)',
            '    document.getElementById("unsafe").innerHTML = note;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'ipaddr-js-esm': {
        label: 'External: ipaddr.js 2.2.0 ESM IP Parser (Safe Parsed IP vs Tainted Label XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>ipaddr.js 2.2.0 ESM IP Parser</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>ipaddr.js 2.2.0 ESM IP Parser</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import ipaddr from "https://esm.sh/ipaddr.js@2.2.0?bundle";',
            '    const label = new URLSearchParams(location.search).get("label") || "";',
            '    // Safe: canonical parsed IPv4 address string (0 false positives)',
            '    const safeAddr = ipaddr.parse("192.168.1.42").toString();',
            '    document.getElementById("safe").innerHTML = safeAddr;',
            '    // Vulnerable: raw query label injected into innerHTML (?label=...)',
            '    document.getElementById("unsafe").innerHTML = label;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'nanoclone-esm': {
        label: 'External: nanoclone 0.2.1 ESM Deep Clone (Safe Title vs Tainted Note XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>nanoclone 0.2.1 ESM Deep Clone</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>nanoclone 0.2.1 ESM Deep Clone</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import clone from "https://esm.sh/nanoclone@0.2.1?bundle";',
            '    const note = new URLSearchParams(location.search).get("note") || "";',
            '    const cloned = clone({ title: "Security Dashboard", note });',
            '    // Safe: field-sensitive clone keeps cloned.title untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = cloned.title;',
            '    // Vulnerable: cloned.note preserves taint from ?note=... -> innerHTML',
            '    document.getElementById("unsafe").innerHTML = cloned.note;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'p-waterfall-esm': {
        label: 'External: p-waterfall 3.0.0 ESM Async Pipeline (Fetch Trace, Safe vs Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>p-waterfall 3.0.0 ESM Async Pipeline</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>p-waterfall 3.0.0 ESM Async Pipeline</h1>',
            '  <div id="status" class="box"></div>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pWaterfall from "https://esm.sh/p-waterfall@3.0.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const ping = await fetch("https://api.example.com/v1/pipeline");',
            '    document.getElementById("status").innerHTML = "HTTP " + ping.status;',
            '    // Safe: sequential constant async steps produce untainted output (0 false positives)',
            '    const safeOut = await pWaterfall([',
            '      async () => "step-1",',
            '      async (prev) => prev + "-done",',
            '    ]);',
            '    document.getElementById("safe").innerHTML = safeOut;',
            '    // Vulnerable: tainted bio flows through async waterfall -> innerHTML',
            '    const unsafeOut = await pWaterfall([',
            '      async () => bio,',
            '      async (prev) => "<b>" + prev + "</b>",',
            '    ]);',
            '    document.getElementById("unsafe").innerHTML = unsafeOut;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'p-series-esm': {
        label: 'External: p-series 3.0.0 ESM Async Series (Safe Status vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>p-series 3.0.0 ESM Async Series</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>p-series 3.0.0 ESM Async Series</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pSeries from "https://esm.sh/p-series@3.0.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const results = await pSeries([',
            '      async () => "ready",',
            '      async () => bio,',
            '    ]);',
            '    // Safe: results[0] is the untainted task result (0 false positives)',
            '    document.getElementById("safe").innerHTML = results[0];',
            '    // Vulnerable: results[1] carries ?bio=... into innerHTML',
            '    document.getElementById("unsafe").innerHTML = results[1];',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'p-pipe-esm': {
        label: 'External: p-pipe 4.0.0 ESM Async Pipeline (Fetch Trace, Safe vs Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>p-pipe 4.0.0 ESM Async Pipeline</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>p-pipe 4.0.0 ESM Async Pipeline</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pPipe from "https://esm.sh/p-pipe@4.0.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const runSafe = pPipe(',
            '      async (s) => s.trim(),',
            '      async (s) => {',
            '        await fetch("https://api.example.com/v1/pipe", { method: "POST", body: JSON.stringify({ status: s }) });',
            '        return s.toUpperCase();',
            '      },',
            '    );',
            '    const runUnsafe = pPipe(async (s) => s.trim());',
            '    // Safe: pipeline receives only a literal constant (0 false positives)',
            '    document.getElementById("safe").innerHTML = await runSafe(" ok ");',
            '    // Vulnerable: ?bio=... flows through the async pipeline into innerHTML',
            '    document.getElementById("unsafe").innerHTML = await runUnsafe(bio);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'just-kebab-case-esm': {
        label: 'External: just-kebab-case 4.2.0 ESM Case Converter (Safe Key vs Tainted Label XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-kebab-case 4.2.0 ESM Case Converter</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-kebab-case 4.2.0 ESM Case Converter</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import kebabCase from "https://esm.sh/just-kebab-case@4.2.0?bundle";',
            '    const label = new URLSearchParams(location.search).get("label") || "";',
            '    // Safe: constant identifier converted to kebab-case (0 false positives)',
            '    document.getElementById("safe").innerHTML = kebabCase("userProfileTitle");',
            '    // Vulnerable: user-controlled ?label=... preserves markup into innerHTML',
            '    document.getElementById("unsafe").innerHTML = kebabCase(label);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'just-flatten-it-esm': {
        label: 'External: just-flatten-it 3.2.0 ESM Array Flatten (Safe Item vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-flatten-it 3.2.0 ESM Array Flatten</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-flatten-it 3.2.0 ESM Array Flatten</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import flatten from "https://esm.sh/just-flatten-it@3.2.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const safeList = flatten([["viewer", ["active"]]]);',
            '    const userList = flatten([[bio, ["extra"]]]);',
            '    // Safe: flattened literal array element (0 false positives)',
            '    document.getElementById("safe").innerHTML = safeList[0];',
            '    // Vulnerable: flattened user-controlled ?bio=... into innerHTML',
            '    document.getElementById("unsafe").innerHTML = userList[0];',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'yocto-queue-esm': {
        label: 'External: yocto-queue 1.1.1 ESM Linked-List Queue (Safe Role vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>yocto-queue 1.1.1 ESM Linked-List Queue</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>yocto-queue 1.1.1 ESM Linked-List Queue</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import Queue from "https://esm.sh/yocto-queue@1.1.1?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const roleQueue = new Queue();',
            '    roleQueue.enqueue("viewer");',
            '    const bioQueue = new Queue();',
            '    bioQueue.enqueue(bio);',
            '    // Safe: dequeued constant role string (0 false positives)',
            '    document.getElementById("safe").innerHTML = roleQueue.dequeue();',
            '    // Vulnerable: dequeued ?bio=... into innerHTML',
            '    document.getElementById("unsafe").innerHTML = bioQueue.dequeue();',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'fnv1a-esm': {
        label: 'External: @sindresorhus/fnv1a 3.1.0 ESM Hash (Safe Digest vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>@sindresorhus/fnv1a 3.1.0 ESM Hash</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>@sindresorhus/fnv1a 3.1.0 ESM Hash</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import fnv1a from "https://esm.sh/@sindresorhus/fnv1a@3.1.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: FNV-1a BigInt digest of untrusted ?bio=... yields only digits (0 false positives)',
            '    document.getElementById("safe").innerHTML = String(fnv1a(bio));',
            '    // Vulnerable: raw ?bio=... rendered into innerHTML',
            '    document.getElementById("unsafe").innerHTML = bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'crc-32-esm': {
        label: 'External: crc-32 1.2.2 ESM Checksum (Safe CRC32.str() vs Raw Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>crc-32 1.2.2 ESM Checksum</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>crc-32 1.2.2 ESM Checksum</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import CRC32 from "https://esm.sh/crc-32@1.2.2?bundle";',
            '    const raw = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: CRC32.str(raw) yields a signed 32-bit integer via bitwise ~ (0 false positives)',
            '    document.getElementById("safe").innerHTML = String(CRC32.str(raw));',
            '    // Vulnerable: raw ?bio=... rendered directly into innerHTML',
            '    document.getElementById("unsafe").innerHTML = raw;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'radix3-esm': {
        label: 'External: radix3 1.1.2 ESM Radix Router (Fetch Trace, Safe Route vs Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>radix3 1.1.2 ESM Radix Router</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>radix3 1.1.2 ESM Radix Router</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { createRouter } from "https://esm.sh/radix3@1.1.2?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const router = createRouter();',
            '    router.insert("/api/health", { label: "ok", endpoint: "https://api.example.com/health" });',
            '    router.insert("/profile", { label: bio });',
            '    const health = router.lookup("/api/health");',
            '    fetch(health.endpoint, { method: "GET" });',
            '    // Safe: static route payload looked up from the radix tree (0 false positives)',
            '    document.getElementById("safe").innerHTML = health.label;',
            '    // Vulnerable: attacker-controlled ?bio=... stored in route payload flows into innerHTML',
            '    document.getElementById("unsafe").innerHTML = router.lookup("/profile").label;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'strnum-esm': {
        label: 'External: strnum 1.1.2 ESM Number Parser (Safe Numeric Parse vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>strnum 1.1.2 ESM Number Parser</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>strnum 1.1.2 ESM Number Parser</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import toNumber from "https://esm.sh/strnum@1.1.2?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: static numeric literal parsed by strnum (0 false positives)',
            '    document.getElementById("safe").innerHTML = String(toNumber("42.5"));',
            '    // Vulnerable: strnum returns non-numeric strings verbatim, letting ?bio=... reach innerHTML',
            '    document.getElementById("unsafe").innerHTML = String(toNumber(bio));',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'pretty-ms-esm': {
        label: 'External: pretty-ms 9.0.0 ESM Duration Formatter (Safe Duration vs Raw Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>pretty-ms 9.0.0 ESM Duration Formatter</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>pretty-ms 9.0.0 ESM Duration Formatter</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import prettyMs from "https://esm.sh/pretty-ms@9.0.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: formatted millisecond duration from static number (0 false positives)',
            '    document.getElementById("safe").innerHTML = prettyMs(1337000);',
            '    // Vulnerable: raw ?bio=... written into innerHTML',
            '    document.getElementById("unsafe").innerHTML = bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'strip-json-comments-esm': {
        label: 'External: strip-json-comments 5.0.1 ESM JSONC Stripper (Safe vs Raw Input XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>strip-json-comments 5.0.1 ESM JSONC Stripper</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>strip-json-comments 5.0.1 ESM JSONC Stripper</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import stripJsonComments from "https://esm.sh/strip-json-comments@5.0.1?bundle";',
            '    const raw = new URLSearchParams(location.search).get("json") || "{}";',
            '    // Safe: static JSONC string stripped of comments (0 false positives)',
            '    document.getElementById("safe").innerHTML = stripJsonComments("/* ok */ 42");',
            '    // Vulnerable: comment-stripped ?json=... flows straight into innerHTML',
            '    document.getElementById("unsafe").innerHTML = stripJsonComments(raw);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'p-reflect-esm': {
        label: 'External: p-reflect 4.0.0 ESM Promise Reflection (Safe Value vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>p-reflect 4.0.0 ESM Promise Reflection</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>p-reflect 4.0.0 ESM Promise Reflection</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import pReflect from "https://esm.sh/p-reflect@4.0.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const okRes = await pReflect(Promise.resolve("ok"));',
            '    const bioRes = await pReflect(Promise.resolve(bio));',
            '    // Safe: reflected static promise fulfillment (0 false positives)',
            '    document.getElementById("safe").innerHTML = okRes.value;',
            '    // Vulnerable: reflected tainted promise fulfillment written to innerHTML',
            '    document.getElementById("unsafe").innerHTML = bioRes.value;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'just-map-values-esm': {
        label: 'External: just-map-values 3.2.0 ESM Object Mapper (Safe Role vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-map-values 3.2.0 ESM Object Mapper</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-map-values 3.2.0 ESM Object Mapper</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import mapValues from "https://esm.sh/just-map-values@3.2.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const mapped = mapValues({ role: "viewer", bio }, (v) => v.trim());',
            '    // Safe: static role property preserved separately by mapValues (0 false positives)',
            '    document.getElementById("safe").innerHTML = mapped.role;',
            '    // Vulnerable: trimmed ?bio=... property flows into innerHTML',
            '    document.getElementById("unsafe").innerHTML = mapped.bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'filter-obj-esm': {
        label: 'External: filter-obj 6.1.0 ESM Object Key Filter (Safe excludeKeys vs includeKeys XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>filter-obj 6.1.0 ESM Object Key Filter</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>filter-obj 6.1.0 ESM Object Key Filter</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import { includeKeys, excludeKeys } from "https://esm.sh/filter-obj@6.1.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const user = { role: "viewer", bio };',
            '    // Safe: excludeKeys removes tainted bio, leaving static role clean (0 false positives)',
            '    const safe = excludeKeys(user, ["bio"]);',
            '    document.getElementById("safe").innerHTML = safe.role;',
            '    // Vulnerable: includeKeys preserves tainted ?bio=... into innerHTML',
            '    const pub = includeKeys(user, ["bio"]);',
            '    document.getElementById("unsafe").innerHTML = pub.bio;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'split-on-first-esm': {
        label: 'External: split-on-first 3.0.0 ESM Delimiter Split (Safe Key vs Tainted Value XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>split-on-first 3.0.0 ESM Delimiter Split</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>split-on-first 3.0.0 ESM Delimiter Split</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import splitOnFirst from "https://esm.sh/split-on-first@3.0.0?bundle";',
            '    const raw = new URLSearchParams(location.search).get("pair") || "bio=hello";',
            '    // Safe: splitting a static literal yields a constant key (0 false positives)',
            '    const [safeKey] = splitOnFirst("role=viewer", "=");',
            '    document.getElementById("safe").innerHTML = safeKey;',
            '    // Vulnerable: splitting tainted ?pair=... flows the value segment into innerHTML',
            '    const [, val] = splitOnFirst(raw, "=");',
            '    document.getElementById("unsafe").innerHTML = val || "";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'decamelize-esm': {
        label: 'External: decamelize 6.0.0 ESM Identifier Formatter (Safe Static vs Tainted XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>decamelize 6.0.0 ESM Identifier Formatter</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>decamelize 6.0.0 ESM Identifier Formatter</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import decamelize from "https://esm.sh/decamelize@6.0.0?bundle";',
            '    const q = new URLSearchParams(location.search).get("q") || "";',
            '    // Safe: decamelizing a static identifier produces a clean string (0 false positives)',
            '    document.getElementById("safe").innerHTML = decamelize("userProfile");',
            '    // Vulnerable: decamelize() does not HTML-escape markup in ?q=...',
            '    document.getElementById("unsafe").innerHTML = decamelize(q);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'strip-bom-esm': {
        label: 'External: strip-bom 5.0.0 ESM UTF-8 BOM Stripper (Safe Literal vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>strip-bom 5.0.0 ESM UTF-8 BOM Stripper</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>strip-bom 5.0.0 ESM UTF-8 BOM Stripper</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import stripBom from "https://esm.sh/strip-bom@5.0.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: stripping BOM from a static greeting stays clean (0 false positives)',
            '    document.getElementById("safe").innerHTML = stripBom("\\uFEFFWelcome");',
            '    // Vulnerable: stripBom() preserves HTML payloads from ?bio=... into innerHTML',
            '    document.getElementById("unsafe").innerHTML = stripBom(bio);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'onetime-esm': {
        label: 'External: onetime 7.0.0 ESM Single-Run Guard (Fetch Trace, Safe vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>onetime 7.0.0 ESM Single-Run Guard</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>onetime 7.0.0 ESM Single-Run Guard</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import onetime from "https://esm.sh/onetime@7.0.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    const loadOnce = onetime((q) => {',
            '      fetch("https://api.example.com/items?q=" + encodeURIComponent(q));',
            '      return q;',
            '    });',
            '    // Safe: single-run wrapper returning a constant stays clean (0 false positives)',
            '    document.getElementById("safe").innerHTML = onetime(() => "Initialized")();',
            '    // Vulnerable: wrapped function returns tainted ?bio=... into innerHTML',
            '    document.getElementById("unsafe").innerHTML = loadOnce(bio);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'just-unique-esm': {
        label: 'External: just-unique 3.2.0 ESM Array Deduplicator (Safe Tag vs Tainted Bio XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-unique 3.2.0 ESM Array Deduplicator</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f4f4f4; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-unique 3.2.0 ESM Array Deduplicator</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    import unique from "https://esm.sh/just-unique@3.2.0?bundle";',
            '    const bio = new URLSearchParams(location.search).get("bio") || "";',
            '    // Safe: deduplicating constant tags keeps safeTags[0] clean (0 false positives)',
            '    const safeTags = unique(["news", "news", "updates"]);',
            '    document.getElementById("safe").innerHTML = safeTags[0];',
            '    // Vulnerable: tainted ?bio=... survives deduplication into innerHTML',
            '    const items = unique(["intro", bio]);',
            '    document.getElementById("unsafe").innerHTML = items[1] || "";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      // --- Known Insecure Libraries & Unsafe Usage (Live CDN) ---
      'cve-dot-prop-proto-pollution': {
        label: 'Insecure: dot-prop 4.2.0 Prototype Pollution -> DOM XSS (CVE-2020-8116)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dot-prop 4.2.0 Prototype Pollution (CVE-2020-8116)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dot-prop 4.2.0 Prototype Pollution (CVE-2020-8116)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable version dot-prop@4.2.0 does not block __proto__ / constructor.prototype.',
            '    // Compare with patched dot-prop@9.0.0 (which proves 0 flows using the exact same engine).',
            '    import dotProp from "https://cdn.jsdelivr.net/npm/dot-prop@4.2.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    const key = params.get("key") || "theme";',
            '    const val = params.get("val") || "light";',
            '    const prefs = {};',
            '    // Attacker sets ?key=__proto__.template&val=<img src=x onerror=alert(1)>',
            '    dotProp.set(prefs, key, val);',
            '    // Unrelated plain object inherits polluted Object.prototype.template -> DOM XSS!',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-set-value-proto-pollution': {
        label: 'Insecure: set-value 2.0.0 Prototype Pollution -> DOM XSS (CVE-2019-10747)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>set-value 2.0.0 Prototype Pollution (CVE-2019-10747)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>set-value 2.0.0 Prototype Pollution (CVE-2019-10747)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable version set-value@2.0.0 allows writing to Object.prototype via dotted paths.',
            '    // Compare with patched set-value@4.1.0 (which throws on unsafe keys and proves 0 flows).',
            '    import setValue from "https://cdn.jsdelivr.net/npm/set-value@2.0.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    const path = params.get("path") || "ui.theme";',
            '    const val = params.get("val") || "dark";',
            '    setValue({}, path, val);',
            '    const card = {};',
            '    if (card.template) {',
            '      document.getElementById("out").innerHTML = card.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-mixin-deep-proto-pollution': {
        label: 'Insecure: mixin-deep 1.3.1 constructor.prototype Pollution (CVE-2019-10746)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>mixin-deep 1.3.1 constructor.prototype Bypass (CVE-2019-10746)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>mixin-deep 1.3.1 constructor.prototype Pollution (CVE-2019-10746)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // CVE-2019-10746: mixin-deep@1.3.1 explicitly guards `key !== "__proto__"`,',
            '    // but forgets `constructor.prototype`! Passing JSON:',
            '    //   {"constructor":{"prototype":{"template":"<img src=x onerror=alert(1)>"}}}',
            '    // pollutes Object.prototype. Patched mixin-deep@2.0.1 blocks all 3 keys (0 flows).',
            '    import mixinDeep from "https://cdn.jsdelivr.net/npm/mixin-deep@1.3.1/+esm";',
            '    const raw = new URLSearchParams(location.search).get("payload") || "{}";',
            '    mixinDeep({}, JSON.parse(raw));',
            '    const banner = {};',
            '    if (banner.template) {',
            '      document.getElementById("out").innerHTML = banner.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-assign-deep-proto-pollution': {
        label: 'Insecure: assign-deep 0.4.6 Deep-Merge Prototype Pollution (CVE-2018-3728)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>assign-deep 0.4.6 Prototype Pollution (CVE-2018-3728)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>assign-deep 0.4.6 Prototype Pollution (CVE-2018-3728)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable assign-deep@0.4.6 recursively copies untrusted JSON keys without',
            '    // filtering __proto__ / constructor / prototype. Patched assign-deep@1.0.1 proves 0 flows.',
            '    import assignDeep from "https://cdn.jsdelivr.net/npm/assign-deep@0.4.6/+esm";',
            '    const raw = new URLSearchParams(location.search).get("cfg") || "{}";',
            '    assignDeep({}, JSON.parse(raw));',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-dset-proto-pollution': {
        label: 'Insecure: dset 2.0.0 Prototype Pollution -> DOM XSS (CVE-2020-28277)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dset 2.0.0 Prototype Pollution (CVE-2020-28277)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dset 2.0.0 Prototype Pollution (CVE-2020-28277)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable dset@2.0.0 traverses attacker-controlled path segments without',
            '    // prototype guards. Patched dset@3.1.4 guards unsafe keys and proves 0 flows.',
            '    import dset from "https://cdn.jsdelivr.net/npm/dset@2.0.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    dset({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-jquery-331-extend-pp': {
        label: 'Insecure: jQuery 3.3.1 $.extend(true, ...) Prototype Pollution (CVE-2019-11358)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>jQuery 3.3.1 $.extend Prototype Pollution (CVE-2019-11358)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>jQuery 3.3.1 $.extend Prototype Pollution (CVE-2019-11358)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script src="https://cdn.jsdelivr.net/npm/jquery@3.3.1/dist/jquery.min.js"></script>',
            '  <script>',
            '    // Vulnerable jQuery@3.3.1 deep $.extend(true, {}, JSON.parse(raw)) copies __proto__',
            '    // directly onto Object.prototype (CVE-2019-11358). Patched jQuery@3.4.1 proves 0 flows.',
            '    const raw = new URLSearchParams(location.search).get("p") || "{}";',
            '    $.extend(true, {}, JSON.parse(raw));',
            '    const widget = {};',
            '    if (widget.polluted) {',
            '      document.getElementById("out").innerHTML = widget.polluted;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-merge-proto-pollution': {
        label: 'Insecure: merge 1.2.1 merge.recursive() Prototype Pollution (CVE-2018-16469)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>merge 1.2.1 Prototype Pollution (CVE-2018-16469)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>merge 1.2.1 Prototype Pollution (CVE-2018-16469)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable merge@1.2.1 merge.recursive() walks untrusted JSON keys without',
            '    // blocking __proto__ (CVE-2018-16469). Patched merge@2.1.1 proves 0 flows.',
            '    import merge from "https://cdn.jsdelivr.net/npm/merge@1.2.1/+esm";',
            '    const raw = new URLSearchParams(location.search).get("cfg") || "{}";',
            '    merge.recursive({}, JSON.parse(raw));',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-nested-property-proto-pollution': {
        label: 'Insecure: nested-property 0.0.5 set() Prototype Pollution (CVE-2020-7715)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>nested-property 0.0.5 Prototype Pollution (CVE-2020-7715)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>nested-property 0.0.5 Prototype Pollution (CVE-2020-7715)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable nested-property@0.0.5 traverses __proto__ / constructor.prototype paths',
            '    // without checking Object.prototype identity (CVE-2020-7715). Patched 4.0.0 proves 0 flows.',
            '    import nestedProperty from "https://cdn.jsdelivr.net/npm/nested-property@0.0.5/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    nestedProperty.set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const widget = {};',
            '    if (widget.template) {',
            '    document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-flat-proto-pollution': {
        label: 'Insecure: flat 5.0.0 unflatten() Prototype Pollution -> DOM XSS (CVE-2020-36632)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>flat 5.0.0 Prototype Pollution (CVE-2020-36632)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>flat 5.0.0 Prototype Pollution (CVE-2020-36632)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable flat@5.0.0 unflatten() walks dotted keys without blocking __proto__',
            '    // (CVE-2020-36632). Passing ?p={"__proto__.template":"<img src=x onerror=alert(1)>"}',
            '    // pollutes Object.prototype. Patched flat@5.0.2 proves 0 flows on the exact same engine.',
            '    import flat from "https://cdn.jsdelivr.net/npm/flat@5.0.0/+esm";',
            '    const raw = new URLSearchParams(location.search).get("p") || "{}";',
            '    flat.unflatten(JSON.parse(raw));',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-defaults-deep-proto-pollution': {
        label: 'Insecure: defaults-deep 0.2.0 Deep-Merge Prototype Pollution (CVE-2019-10747)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>defaults-deep 0.2.0 Prototype Pollution (CVE-2019-10747)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>defaults-deep 0.2.0 Prototype Pollution (CVE-2019-10747)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable defaults-deep@0.2.0 recursively copies untrusted JSON keys across',
            '    // transitive is-plain-object + for-own without blocking __proto__ / constructor.prototype.',
            '    import defaultsDeep from "https://cdn.jsdelivr.net/npm/defaults-deep@0.2.0/+esm";',
            '    const raw = new URLSearchParams(location.search).get("p") || "{}";',
            '    defaultsDeep({}, JSON.parse(raw));',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-undefsafe-proto-pollution': {
        label: 'Insecure: undefsafe 2.0.2 Path Write Prototype Pollution (CVE-2019-10795)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>undefsafe 2.0.2 Prototype Pollution (CVE-2019-10795)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>undefsafe 2.0.2 Prototype Pollution (CVE-2019-10795)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable undefsafe@2.0.2 traverses inherited properties without checking',
            '    // Object.getOwnPropertyNames() (CVE-2019-10795). Patched undefsafe@2.0.5 proves 0 flows.',
            '    import undefsafe from "https://cdn.jsdelivr.net/npm/undefsafe@2.0.2/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    undefsafe({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-dot-object-proto-pollution': {
        label: 'Insecure: dot-object 2.1.2 dot.str() Prototype Pollution (CVE-2019-10793)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dot-object 2.1.2 Prototype Pollution (CVE-2019-10793)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dot-object 2.1.2 Prototype Pollution (CVE-2019-10793)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable dot-object@2.1.2 dot.str() walks dotted segments without rejecting',
            '    // __proto__ / prototype / constructor (CVE-2019-10793). Patched 2.1.4 proves 0 flows.',
            '    import dot from "https://cdn.jsdelivr.net/npm/dot-object@2.1.2/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    dot.str(params.get("path") || "a.b", params.get("val") || "", {});',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-deep-extend-proto-pollution': {
        label: 'Insecure: deep-extend 0.5.0 Deep-Merge Prototype Pollution (CVE-2018-3750)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>deep-extend 0.5.0 Prototype Pollution (CVE-2018-3750)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>deep-extend 0.5.0 Prototype Pollution (CVE-2018-3750)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable deep-extend@0.5.0 (CVE-2018-3750): recursively copies __proto__ from',
            '    // attacker JSON into Object.prototype (patched in 0.6.0 via key === "__proto__" guard).',
            '    import deepExtend from "https://cdn.jsdelivr.net/npm/deep-extend@0.5.0/+esm";',
            '    const data = JSON.parse(new URLSearchParams(location.search).get("p") || "{}");',
            '    deepExtend({}, data);',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-object-path-proto-pollution': {
        label: 'Insecure: object-path 0.11.4 withInheritedProps.set() Pollution (CVE-2020-15256)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>object-path 0.11.4 Prototype Pollution (CVE-2020-15256)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>object-path 0.11.4 Prototype Pollution (CVE-2020-15256)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable object-path@0.11.4 (CVE-2020-15256): withInheritedProps.set() follows',
            '    // inherited __proto__/constructor.prototype links (patched in 0.11.8).',
            '    import objectPath from "https://cdn.jsdelivr.net/npm/object-path@0.11.4/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    objectPath.withInheritedProps.set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-ini-135-proto-pollution': {
        label: 'Insecure: ini 1.3.5 ini.parse() Prototype Pollution -> DOM XSS (CVE-2020-7788)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>ini 1.3.5 Prototype Pollution (CVE-2020-7788)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>ini 1.3.5 Prototype Pollution (CVE-2020-7788)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable ini@1.3.5 (CVE-2020-7788): parsing "[__proto__]\\ntemplate=..." mutates',
            '    // Object.prototype directly (patched in 4.1.1 with Object.create(null) containers).',
            '    import ini from "https://cdn.jsdelivr.net/npm/ini@1.3.5/+esm";',
            '    ini.parse(new URLSearchParams(location.search).get("cfg") || "");',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-just-extend-proto-pollution': {
        label: 'Insecure: just-extend 4.0.0 extend(true, ...) Pollution (CVE-2021-25945)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-extend 4.0.0 Prototype Pollution (CVE-2021-25945)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-extend 4.0.0 Prototype Pollution (CVE-2021-25945)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable just-extend@4.0.0 (CVE-2021-25945): deep extend copies __proto__ keys',
            '    // from JSON.parse() input onto Object.prototype (patched in 4.2.1).',
            '    import extend from "https://cdn.jsdelivr.net/npm/just-extend@4.0.0/+esm";',
            '    const data = JSON.parse(new URLSearchParams(location.search).get("p") || "{}");',
            '    extend(true, {}, data);',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-pathval-proto-pollution': {
        label: 'Insecure: pathval 1.1.0 setPathValue() Prototype Pollution (CVE-2020-7751)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>pathval 1.1.0 Prototype Pollution (CVE-2020-7751)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>pathval 1.1.0 Prototype Pollution (CVE-2020-7751)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable pathval@1.1.0 (CVE-2020-7751): setPathValue({}, "__proto__.template", val)',
            '    // writes directly onto Object.prototype (patched in 1.1.1 via magic-key guard).',
            '    import { setPathValue } from "https://cdn.jsdelivr.net/npm/pathval@1.1.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    setPathValue({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-keyget-proto-pollution': {
        label: 'Insecure: keyget 2.2.0 keyget.set() Prototype Pollution (CVE-2020-28272)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>keyget 2.2.0 Prototype Pollution (CVE-2020-28272)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>keyget 2.2.0 Prototype Pollution (CVE-2020-28272)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable keyget@2.2.0 (CVE-2020-28272): keyget.set({}, "__proto__.template", val)',
            '    // traverses into Object.prototype (patched in 2.3.0 via denylist throw guard).',
            '    import keyget from "https://cdn.jsdelivr.net/npm/keyget@2.2.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    keyget.set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-lodash-set-proto-pollution': {
        label: 'Insecure: lodash.set 4.3.2 Untrusted Path Prototype Pollution (CWE-1321)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>lodash.set 4.3.2 Untrusted Path Prototype Pollution (CWE-1321)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>lodash.set 4.3.2 Untrusted Path Prototype Pollution (CWE-1321)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Unsafe usage of lodash.set@4.3.2 (CWE-1321): passing an attacker-controlled path',
            '    // ("__proto__.template" or "constructor.prototype.template") pollutes Object.prototype.',
            '    import set from "https://cdn.jsdelivr.net/npm/lodash.set@4.3.2/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-putil-merge-proto-pollution': {
        label: 'Insecure: putil-merge 3.0.0 Deep-Merge Prototype Pollution (CVE-2020-28498)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>putil-merge 3.0.0 Prototype Pollution (CVE-2020-28498)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>putil-merge 3.0.0 Prototype Pollution (CVE-2020-28498)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: putil-merge@3.0.0 (CVE-2020-28498) copies own descriptors',
            '    // via Object.getOwnPropertyDescriptor without filtering __proto__/constructor.',
            '    // Upgrade to putil-merge@3.8.0+ to block prototype pollution (0 flows).',
            '    import merge from "https://cdn.jsdelivr.net/npm/putil-merge@3.0.0/+esm";',
            '    const data = JSON.parse(new URLSearchParams(location.search).get("p") || "{}");',
            '    merge({}, data, { deep: true });',
            '    const cfg = {};',
            '    if (cfg.template) {',
            '      document.getElementById("out").innerHTML = cfg.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-property-expr-proto-pollution': {
        label: 'Insecure: property-expr 2.0.2 setter() Prototype Pollution (CVE-2020-7707)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>property-expr 2.0.2 Prototype Pollution (CVE-2020-7707)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>property-expr 2.0.2 Prototype Pollution (CVE-2020-7707)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: property-expr@2.0.2 (CVE-2020-7707) traverses __proto__ /',
            '    // constructor.prototype segments inside setter(path)(obj, val).',
            '    // Upgrade to property-expr@2.0.5+ to block prototype pollution (0 flows).',
            '    import { setter } from "https://cdn.jsdelivr.net/npm/property-expr@2.0.2/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    setter(params.get("path") || "a.b")({}, params.get("val") || "");',
            '    const widget = {};',
            '    if (widget.template) {',
            '      document.getElementById("out").innerHTML = widget.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-mpath-proto-pollution': {
        label: 'Insecure: mpath 0.5.0 constructor.prototype Bypass Pollution (CVE-2018-16490)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>mpath 0.5.0 Prototype Pollution (CVE-2018-16490)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>mpath 0.5.0 Prototype Pollution (CVE-2018-16490)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: mpath@0.5.0 (CVE-2018-16490) guards __proto__ only,',
            '    // leaving constructor.prototype open to Object.prototype pollution.',
            '    // Upgrade to mpath@0.8.4+ (full segment validation loop) to block it (0 flows).',
            '    import mpath from "https://cdn.jsdelivr.net/npm/mpath@0.5.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    mpath.set(params.get("path") || "a.b", params.get("val") || "", {});',
            '    const card = {};',
            '    if (card.template) {',
            '      document.getElementById("out").innerHTML = card.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-dot-notes-proto-pollution': {
        label: 'Insecure: dot-notes 3.2.0 create() Prototype Pollution (CVE-2020-7717)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dot-notes 3.2.0 Prototype Pollution (CVE-2020-7717)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dot-notes 3.2.0 Prototype Pollution (CVE-2020-7717)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: dot-notes@3.2.0 (CVE-2020-7717) creates nested keys',
            '    // along attacker-controlled dot paths without blocking __proto__.',
            '    // Upgrade to dot-notes@3.2.1+ to block prototype pollution (0 flows).',
            '    import dotNotes from "https://cdn.jsdelivr.net/npm/dot-notes@3.2.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    dotNotes.create({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const view = {};',
            '    if (view.template) {',
            '      document.getElementById("out").innerHTML = view.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-shvl-proto-pollution': {
        label: 'Insecure: shvl 2.0.1 set() Prototype Pollution -> DOM XSS (CVE-2020-28278)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>shvl 2.0.1 Prototype Pollution (CVE-2020-28278)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>shvl 2.0.1 Prototype Pollution (CVE-2020-28278)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: shvl@2.0.1 (CVE-2020-28278) walks dot-separated segments',
            '    // into Object.prototype without guarding __proto__/constructor/prototype.',
            '    import { set } from "https://cdn.jsdelivr.net/npm/shvl@2.0.1/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const card = {};',
            '    if (card.template) {',
            '      document.getElementById("out").innerHTML = card.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-merge-objects-proto-pollution': {
        label: 'Insecure: merge-objects 1.0.3 Deep-Merge Prototype Pollution (CVE-2020-28499)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>merge-objects 1.0.3 Prototype Pollution (CVE-2020-28499)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>merge-objects 1.0.3 Prototype Pollution (CVE-2020-28499)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: merge-objects@1.0.3 (CVE-2020-28499) recursively merges',
            '    // parsed JSON properties into Object.prototype without key filtering.',
            '    import mergeObjects from "https://cdn.jsdelivr.net/npm/merge-objects@1.0.3/+esm";',
            '    const data = JSON.parse(new URLSearchParams(location.search).get("p") || "{}");',
            '    mergeObjects({}, data);',
            '    const cfg = {};',
            '    if (cfg.template) {',
            '      document.getElementById("out").innerHTML = cfg.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-immer-905-type-confusion-pp': {
        label: 'Insecure: immer 9.0.5 applyPatches() Type-Confusion Pollution (CVE-2021-23436)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>immer 9.0.5 Type-Confusion Prototype Pollution (CVE-2021-23436)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>immer 9.0.5 Type-Confusion Prototype Pollution (CVE-2021-23436)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: immer@9.0.5 (CVE-2021-23436) checks `p === "__proto__"`',
            '    // with strict equality, which an array-wrapped path segment (`[["__proto__"], key]`)',
            '    // bypasses while ToPropertyKey coerces `["__proto__"]` to `"__proto__"`.',
            '    // Upgrading to immer@9.0.6 blocks this with 0 findings.',
            '    import { enablePatches, applyPatches } from "https://cdn.jsdelivr.net/npm/immer@9.0.5/+esm";',
            '    enablePatches();',
            '    const params = new URLSearchParams(location.search);',
            '    const seg = params.get("seg") || "count";',
            '    const key = params.get("key") || "bio";',
            '    const val = params.get("val") || "";',
            '    applyPatches({ count: 1 }, [{ op: "add", path: [[seg], key], value: val }]);',
            '    const view = {};',
            '    if (view.banner) {',
            '      document.getElementById("out").innerHTML = view.banner;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-extend-301-proto-pollution': {
        label: 'Insecure: extend 3.0.1 extend(true, ...) Prototype Pollution (CVE-2018-16492)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>extend 3.0.1 Prototype Pollution (CVE-2018-16492)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>extend 3.0.1 Prototype Pollution (CVE-2018-16492)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: extend@3.0.1 (CVE-2018-16492) deep-merges parsed JSON',
            '    // "__proto__" keys directly onto Object.prototype (fixed in extend@3.0.2).',
            '    import extend from "https://cdn.jsdelivr.net/npm/extend@3.0.1/+esm";',
            '    const raw = new URLSearchParams(location.search).get("cfg") || "{}";',
            '    extend(true, {}, JSON.parse(raw));',
            '    const defaults = {};',
            '    if (defaults.header) {',
            '      document.getElementById("out").innerHTML = defaults.header;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-set-in-proto-pollution': {
        label: 'Insecure: set-in 2.0.0 setIn() Prototype Pollution -> DOM XSS (CVE-2020-28273)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>set-in 2.0.0 Prototype Pollution (CVE-2020-28273)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>set-in 2.0.0 Prototype Pollution (CVE-2020-28273)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: set-in@2.0.0 (CVE-2020-28273) writes arbitrary nested paths',
            '    // without rejecting "__proto__" or ["constructor", "prototype"] (fixed in set-in@2.0.1).',
            '    import setIn from "https://cdn.jsdelivr.net/npm/set-in@2.0.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    const k1 = params.get("k1") || "user";',
            '    const k2 = params.get("k2") || "name";',
            '    const val = params.get("val") || "";',
            '    setIn({}, [k1, k2], val);',
            '    const cfg = {};',
            '    if (cfg.notice) {',
            '      document.getElementById("out").innerHTML = cfg.notice;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-safe-flat-proto-pollution': {
        label: 'Insecure: safe-flat 2.0.0 unflatten() Prototype Pollution (CVE-2021-25927)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>safe-flat 2.0.0 Prototype Pollution (CVE-2021-25927)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>safe-flat 2.0.0 Prototype Pollution (CVE-2021-25927)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: safe-flat@2.0.0 (CVE-2021-25927) unflattens dotted keys',
            '    // directly into Object.prototype without key filtering (fixed in safe-flat@2.0.2).',
            '    import { unflatten } from "https://cdn.jsdelivr.net/npm/safe-flat@2.0.0/+esm";',
            '    const data = JSON.parse(new URLSearchParams(location.search).get("data") || "{}");',
            '    unflatten(data);',
            '    const state = {};',
            '    if (state.template) {',
            '      document.getElementById("out").innerHTML = state.template;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-object-path-set-proto-pollution': {
        label: 'Insecure: object-path-set 1.0.0 setPath() Prototype Pollution (CWE-1321)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>object-path-set 1.0.0 Prototype Pollution (CWE-1321)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>object-path-set 1.0.0 Prototype Pollution (CWE-1321)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: object-path-set@1.0.0 writes dotted paths onto',
            '    // Object.prototype without filtering "__proto__" (fixed in object-path-set@1.0.1).',
            '    import setPath from "https://cdn.jsdelivr.net/npm/object-path-set@1.0.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    setPath({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const cfg = {};',
            '    if (cfg.banner) {',
            '      document.getElementById("out").innerHTML = cfg.banner;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-field-proto-pollution': {
        label: 'Insecure: field 1.0.1 field.set() Prototype Pollution -> DOM XSS (CVE-2020-28269)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>field 1.0.1 Prototype Pollution (CVE-2020-28269)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>field 1.0.1 Prototype Pollution (CVE-2020-28269)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: field@1.0.1 (CVE-2020-28269) traverses colon/dot paths',
            '    // via field.set() without guarding "__proto__" or "constructor.prototype".',
            '    import field from "https://cdn.jsdelivr.net/npm/field@1.0.1/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    field.set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const opts = {};',
            '    if (opts.markup) {',
            '      document.getElementById("out").innerHTML = opts.markup;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-minimist-120-proto-pollution': {
        label: 'Insecure: minimist 1.2.0 CLI Arg Parser Prototype Pollution -> DOM XSS (CVE-2020-7598)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>minimist 1.2.0 Prototype Pollution (CVE-2020-7598)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>minimist 1.2.0 Prototype Pollution (CVE-2020-7598)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: minimist@1.2.0 (CVE-2020-7598) writes dotted CLI flags',
            '    // such as "--__proto__.banner" or "--constructor.prototype.banner" directly',
            '    // onto Object.prototype (fixed in minimist@1.2.6).',
            '    import minimist from "https://cdn.jsdelivr.net/npm/minimist@1.2.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    const flag = params.get("flag") || "name";',
            '    const val = params.get("val") || "";',
            '    minimist(["--" + flag + "=" + val]);',
            '    const cfg = {};',
            '    if (cfg.banner) {',
            '      document.getElementById("out").innerHTML = cfg.banner;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-merge-options-100-proto-pollution': {
        label: 'Insecure: merge-options 1.0.0 Option Merge Prototype Pollution -> DOM XSS (CVE-2018-3752)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>merge-options 1.0.0 Prototype Pollution (CVE-2018-3752)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>merge-options 1.0.0 Prototype Pollution (CVE-2018-3752)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: merge-options@1.0.0 (CVE-2018-3752) recursively merges',
            '    // JSON-parsed "__proto__" properties into plain option objects, polluting',
            '    // Object.prototype (fixed in merge-options@1.0.1 via null-prototype results).',
            '    import mergeOptions from "https://cdn.jsdelivr.net/npm/merge-options@1.0.0/+esm";',
            '    const raw = new URLSearchParams(location.search).get("opts") || "{}";',
            '    mergeOptions({}, JSON.parse(raw));',
            '    const view = {};',
            '    if (view.header) {',
            '      document.getElementById("out").innerHTML = view.header;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-set-or-get-proto-pollution': {
        label: 'Insecure: set-or-get 1.2.10 Property Write Prototype Pollution -> DOM XSS (CVE-2021-25913)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>set-or-get 1.2.10 Prototype Pollution (CVE-2021-25913)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>set-or-get 1.2.10 Prototype Pollution (CVE-2021-25913)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: set-or-get@1.2.10 (CVE-2021-25913) resolves and writes',
            '    // arbitrary keys including "__proto__" without restriction (fixed in 1.2.11).',
            '    import setOrGet from "https://cdn.jsdelivr.net/npm/set-or-get@1.2.10/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    const target = setOrGet({}, params.get("k1") || "cfg", {});',
            '    setOrGet(target, params.get("k2") || "title", params.get("val") || "");',
            '    const opts = {};',
            '    if (opts.title) {',
            '      document.getElementById("out").innerHTML = opts.title;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-getobject-proto-pollution': {
        label: 'Insecure: getobject 0.1.0 getobject.set() Prototype Pollution -> DOM XSS (CVE-2020-28282)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>getobject 0.1.0 Prototype Pollution (CVE-2020-28282)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>getobject 0.1.0 Prototype Pollution (CVE-2020-28282)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: getobject@0.1.0 (CVE-2020-28282) sets dotted paths via',
            '    // getobject.set() without blocking "__proto__" or "constructor.prototype"',
            '    // (fixed in getobject@1.0.2).',
            '    import getobject from "https://cdn.jsdelivr.net/npm/getobject@0.1.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    getobject.set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const cfg = {};',
            '    if (cfg.html) {',
            '      document.getElementById("out").innerHTML = cfg.html;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-ts-dot-prop-proto-pollution': {
        label: 'Insecure: ts-dot-prop 1.4.0 set() Prototype Pollution -> DOM XSS (CWE-1321)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>ts-dot-prop 1.4.0 Prototype Pollution (CWE-1321)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>ts-dot-prop 1.4.0 Prototype Pollution (CWE-1321)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: ts-dot-prop@1.4.0 (HackerOne #980599 / CWE-1321)',
            '    // writes dotted paths onto Object.prototype via set() without disallowing',
            '    // "__proto__" / "constructor" / "prototype" (fixed in ts-dot-prop@1.5.0).',
            '    import { set } from "https://cdn.jsdelivr.net/npm/ts-dot-prop@1.4.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const cfg = {};',
            '    if (cfg.banner) {',
            '      document.getElementById("out").innerHTML = cfg.banner;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-dot-prop-510-bypass-pp': {
        label: 'Insecure: dot-prop 5.1.0 dotProp.set() Nested __proto__/Constructor Bypass (CVE-2020-8116)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dot-prop 5.1.0 Guard Bypass Prototype Pollution (CVE-2020-8116)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dot-prop 5.1.0 Guard Bypass Prototype Pollution (CVE-2020-8116)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: dot-prop@5.1.0 (CVE-2020-8116) only blocked leading',
            '    // "__proto__" segments, allowing nested "a.__proto__.markup" and',
            '    // "constructor.prototype.markup" bypasses (fixed in dot-prop@5.1.1).',
            '    import dotProp from "https://cdn.jsdelivr.net/npm/dot-prop@5.1.0/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    dotProp.set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const view = {};',
            '    if (view.markup) {',
            '      document.getElementById("out").innerHTML = view.markup;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-bmoor-0811-proto-pollution': {
        label: 'Insecure: bmoor 0.8.11 bmoor.set() Prototype Pollution -> DOM XSS (CVE-2020-7736)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>bmoor 0.8.11 Prototype Pollution (CVE-2020-7736)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>bmoor 0.8.11 Prototype Pollution (CVE-2020-7736)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: bmoor@0.8.11 (CVE-2020-7736) allows "__proto__.markup" and',
            '    // "constructor.prototype.markup" writes via bmoor.set() (fixed in bmoor@0.10.1).',
            '    import bmoor from "https://cdn.jsdelivr.net/npm/bmoor@0.8.11/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    bmoor.set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const view = {};',
            '    if (view.markup) {',
            '      document.getElementById("out").innerHTML = view.markup;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-bmoor-0812-bypass-pp': {
        label: 'Insecure: bmoor 0.8.12 constructor.prototype Patch Bypass Pollution (CVE-2021-23558)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>bmoor 0.8.12 Incomplete Patch Bypass (CVE-2021-23558)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>bmoor 0.8.12 Incomplete Patch Bypass (CVE-2021-23558)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: bmoor@0.8.12 (CVE-2021-23558) patched CVE-2020-7736 by',
            '    // blocking "__proto__" only, leaving "constructor.prototype.markup" exploitable',
            '    // until bmoor@0.10.1.',
            '    import bmoor from "https://cdn.jsdelivr.net/npm/bmoor@0.8.12/+esm";',
            '    const params = new URLSearchParams(location.search);',
            '    bmoor.set({}, params.get("path") || "a.b", params.get("val") || "");',
            '    const view = {};',
            '    if (view.markup) {',
            '      document.getElementById("out").innerHTML = view.markup;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-deap-proto-pollution': {
        label: 'Insecure: deap 1.0.0 deap.extend() Deep-Extend Prototype Pollution (CVE-2018-3749)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>deap 1.0.0 Deep-Extend Prototype Pollution (CVE-2018-3749)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>deap 1.0.0 Deep-Extend Prototype Pollution (CVE-2018-3749)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: deap@1.0.0 (CVE-2018-3749) recursively extends "__proto__"',
            '    // onto Object.prototype (fixed in deap@1.0.1).',
            '    import deap from "https://cdn.jsdelivr.net/npm/deap@1.0.0/+esm";',
            '    const payload = JSON.parse(new URLSearchParams(location.search).get("cfg") || "{}");',
            '    deap.extend({ theme: "light" }, payload);',
            '    const view = {};',
            '    if (view.markup) {',
            '      document.getElementById("out").innerHTML = view.markup;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-flatnest-proto-pollution': {
        label: 'Insecure: flatnest 1.0.1 [Circular (__proto__)] Guard Bypass Pollution (CVE-2023-26135)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>flatnest 1.0.1 Circular Reference Bypass (CVE-2023-26135)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>flatnest 1.0.1 Circular Reference Bypass (CVE-2023-26135)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: flatnest@1.0.1 (CVE-2023-26135, CVSS 9.8) resolves',
            '    // {"x":"[Circular (__proto__)]","x.markup":"<img ...>"} to Object.prototype,',
            '    // bypassing its direct __proto__/constructor/prototype guard.',
            '    import flatnest from "https://cdn.jsdelivr.net/npm/flatnest@1.0.1/+esm";',
            '    const payload = JSON.parse(new URLSearchParams(location.search).get("data") || "{}");',
            '    flatnest.nest(payload);',
            '    const view = {};',
            '    if (view.markup) {',
            '      document.getElementById("out").innerHTML = view.markup;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-object-collider-proto-pollution': {
        label: 'Insecure: object-collider 1.0.3 collide() Prototype Pollution (CVE-2021-25914)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>object-collider 1.0.3 Prototype Pollution (CVE-2021-25914)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>object-collider 1.0.3 Prototype Pollution (CVE-2021-25914)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: object-collider@1.0.3 (CVE-2021-25914, CVSS 9.8)',
            '    // recursively collides untrusted "__proto__" and "constructor.prototype" keys',
            '    // onto Object.prototype.',
            '    import collider from "https://cdn.jsdelivr.net/npm/object-collider@1.0.3/+esm";',
            '    const payload = JSON.parse(new URLSearchParams(location.search).get("cfg") || "{}");',
            '    collider.collide({ theme: "light" }, payload);',
            '    const view = {};',
            '    if (view.markup) {',
            '      document.getElementById("out").innerHTML = view.markup;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-lutils-merge-proto-pollution': {
        label: 'Insecure: lutils-merge 0.1.3 Deep-Merge Prototype Pollution (GHSA-f7qw-5pvg-mmwp)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>lutils-merge 0.1.3 Prototype Pollution (GHSA-f7qw-5pvg-mmwp)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>lutils-merge 0.1.3 Prototype Pollution (GHSA-f7qw-5pvg-mmwp)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: lutils-merge@0.1.3 (GHSA-f7qw-5pvg-mmwp) merges',
            '    // untrusted "__proto__" keys directly into Object.prototype.',
            '    import merge from "https://cdn.jsdelivr.net/npm/lutils-merge@0.1.3/+esm";',
            '    const payload = JSON.parse(new URLSearchParams(location.search).get("cfg") || "{}");',
            '    merge({ theme: "light" }, payload);',
            '    const view = {};',
            '    if (view.markup) {',
            '      document.getElementById("out").innerHTML = view.markup;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-dotty-proto-pollution': {
        label: 'Insecure: dotty 0.1.0 dotty.put() Prototype Pollution -> DOM XSS (CVE-2021-25912)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dotty 0.1.0 Prototype Pollution (CVE-2021-25912)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dotty 0.1.0 Prototype Pollution (CVE-2021-25912)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: dotty@0.1.0 (CVE-2021-25912, patched in 0.1.2)',
            '    // writes attacker-controlled dotted paths like "__proto__.bannerHtml" onto Object.prototype.',
            '    import dotty from "https://cdn.jsdelivr.net/npm/dotty@0.1.0/+esm";',
            '    const payload = JSON.parse(location.hash.slice(1) || "{}");',
            '    dotty.put({ theme: "light" }, payload.path, payload.value);',
            '    const defaults = {};',
            '    document.getElementById("out").innerHTML = defaults.bannerHtml || "Welcome";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-json-pointer-proto-pollution': {
        label: 'Insecure: json-pointer 0.6.0 pointer.set() Prototype Pollution -> DOM XSS (CVE-2020-7709)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>json-pointer 0.6.0 Prototype Pollution (CVE-2020-7709)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>json-pointer 0.6.0 Prototype Pollution (CVE-2020-7709)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: json-pointer@0.6.0 (CVE-2020-7709, patched in 0.6.1)',
            '    // accepts RFC 6901 pointers like "/__proto__/noticeHtml" and mutates Object.prototype.',
            '    import pointer from "https://cdn.jsdelivr.net/npm/json-pointer@0.6.0/+esm";',
            '    const payload = JSON.parse(location.hash.slice(1) || "{}");',
            '    pointer.set({ title: "Status" }, payload.ptr, payload.value);',
            '    const view = {};',
            '    document.getElementById("out").innerHTML = view.noticeHtml || "OK";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-json8-merge-patch-proto-pollution': {
        label: 'Insecure: json8-merge-patch 1.0.1 apply() Prototype Pollution -> DOM XSS (CVE-2020-8268)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>json8-merge-patch 1.0.1 Prototype Pollution (CVE-2020-8268)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>json8-merge-patch 1.0.1 Prototype Pollution (CVE-2020-8268)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: json8-merge-patch@1.0.1 (CVE-2020-8268, patched in 1.0.3)',
            '    // recursively applies RFC 7396 JSON Merge Patch "__proto__" keys onto Object.prototype.',
            '    import mergePatch from "https://cdn.jsdelivr.net/npm/json8-merge-patch@1.0.1/+esm";',
            '    const patch = JSON.parse(location.hash.slice(1) || "{}");',
            '    mergePatch.apply({ title: "Profile" }, patch);',
            '    const fresh = {};',
            '    document.getElementById("out").innerHTML = fresh.cardHtml || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-arr-flatten-unflatten-proto-pollution': {
        label: 'Insecure: arr-flatten-unflatten 1.1.4 unflatten() Prototype Pollution (CVE-2020-7713)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>arr-flatten-unflatten 1.1.4 Prototype Pollution (CVE-2020-7713)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>arr-flatten-unflatten 1.1.4 Prototype Pollution (CVE-2020-7713)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: arr-flatten-unflatten@1.1.4 (CVE-2020-7713, unpatched)',
            '    // expands flat keys like "__proto__.summaryHtml" directly onto Object.prototype.',
            '    import { unflatten } from "https://cdn.jsdelivr.net/npm/arr-flatten-unflatten@1.1.4/+esm";',
            '    const flat = JSON.parse(location.hash.slice(1) || "{}");',
            '    unflatten(flat);',
            '    const defaults = {};',
            '    document.getElementById("out").innerHTML = defaults.summaryHtml || "Empty";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-deep-override-proto-pollution': {
        label: 'Insecure: deep-override 1.0.1 Deep-Merge Prototype Pollution -> DOM XSS (CVE-2021-25941)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>deep-override 1.0.1 Prototype Pollution (CVE-2021-25941)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>deep-override 1.0.1 Prototype Pollution (CVE-2021-25941)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: deep-override@1.0.1 (CVE-2021-25941, patched in 1.0.2)',
            '    // merges untrusted "__proto__" and "constructor.prototype" keys onto Object.prototype.',
            '    import deepOverride from "https://cdn.jsdelivr.net/npm/deep-override@1.0.1/+esm";',
            '    const overrides = JSON.parse(location.hash.slice(1) || "{}");',
            '    deepOverride({}, overrides);',
            '    const fresh = {};',
            '    document.getElementById("out").innerHTML = fresh.statusHtml || "Healthy";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-dot-template-rce': {
        label: 'Insecure: doT 1.1.3 Template Code Injection -> new Function() (CWE-94)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>doT 1.1.3 Template Code Injection (CWE-94)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>doT 1.1.3 Template Code Injection (CWE-94)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    import doT from "https://cdn.jsdelivr.net/npm/dot@1.1.3/+esm";',
            '    const tpl = new URLSearchParams(location.search).get("tpl") || "Hello {{=it.name}}";',
            '    // Dangerous: compiling attacker-controlled template text invokes new Function(...)',
            '    // inside doT — flagged as code execution even though output goes to safe textContent!',
            '    const render = doT.template(tpl);',
            '    document.getElementById("out").textContent = render({ name: "World" });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-underscore-template-rce': {
        label: 'Insecure: Underscore 1.12.0 _.template() Code Injection (CVE-2021-23358)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Underscore 1.12.0 _.template() Code Injection (CVE-2021-23358)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Underscore 1.12.0 _.template() Code Injection (CVE-2021-23358)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    import _ from "https://cdn.jsdelivr.net/npm/underscore@1.12.0/+esm";',
            '    const tpl = new URLSearchParams(location.search).get("tpl") || "Hello <%= name %>";',
            '    // Dangerous: _.template() compiles template source with new Function(...) — flagged',
            '    // as arbitrary JS code execution even though rendered text is written to textContent!',
            '    const compiled = _.template(tpl);',
            '    document.getElementById("out").textContent = compiled({ name: "Guest" });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-eta-template-rce': {
        label: 'Insecure: Eta 2.2.0 Template Code Injection -> new Function() (CWE-94)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Eta 2.2.0 Template Code Injection (CWE-94)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Eta 2.2.0 Template Code Injection (CWE-94)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    import * as Eta from "https://cdn.jsdelivr.net/npm/eta@2.2.0/+esm";',
            '    const tpl = new URLSearchParams(location.search).get("tpl") || "Hello <%= it.name %>";',
            '    // Dangerous: Eta.render() compiles the template string via new Function(...)',
            '    // -> flagged as code execution despite writing rendered output to textContent!',
            '    document.getElementById("out").textContent = Eta.render(tpl, { name: "Guest" });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-ejs-316-template-rce': {
        label: 'Insecure: EJS 3.1.6 ejs.render() Template Code Injection -> new Function() (CVE-2022-29078)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>EJS 3.1.6 Template Code Injection (CVE-2022-29078)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>EJS 3.1.6 Template Code Injection (CVE-2022-29078)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script src="https://cdn.jsdelivr.net/npm/ejs@3.1.6/ejs.min.js"></script>',
            '  <script>',
            '    const tpl = new URLSearchParams(location.search).get("tpl") || "Hello <%= name %>";',
            '    // Dangerous: compiling attacker-controlled template source with ejs.render()',
            '    // invokes new Function(...) — flagged as JS code execution even with textContent!',
            '    document.getElementById("out").textContent = ejs.render(tpl, { name: "Guest" });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-squirrelly-750-template-rce': {
        label: 'Insecure: Squirrelly 7.5.0 Sqrl.Render() Template Code Injection (CVE-2021-32819)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Squirrelly 7.5.0 Template Code Injection (CVE-2021-32819)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Squirrelly 7.5.0 Template Code Injection (CVE-2021-32819)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    import * as Sqrl from "https://cdn.jsdelivr.net/npm/squirrelly@7.5.0/+esm";',
            '    const tpl = new URLSearchParams(location.search).get("tpl") || "Hi {{name}}";',
            '    // Dangerous: Sqrl.Render() compiles untrusted template source via new Function(...)',
            '    // -> flagged as arbitrary JS code execution despite safe textContent output!',
            '    document.getElementById("out").textContent = Sqrl.Render(tpl, { name: "Guest" });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-blueimp-tmpl-rce': {
        label: 'Insecure: blueimp-tmpl 3.20.0 Template Code Injection -> new Function() (CWE-94)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>blueimp-tmpl 3.20.0 Template Code Injection (CWE-94)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>blueimp-tmpl 3.20.0 Template Code Injection (CWE-94)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    import tmpl from "https://cdn.jsdelivr.net/npm/blueimp-tmpl@3.20.0/+esm";',
            '    const tpl = new URLSearchParams(location.search).get("tpl") || "Hello {%=o.name%}";',
            '    // Dangerous: blueimp-tmpl compiles untrusted template strings with new Function(...)',
            '    // -> flagged as code execution + unsafe-eval CSP even with textContent output!',
            '    document.getElementById("out").textContent = tmpl(tpl, { name: "Guest" });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-serialize-js-unsafe-xss': {
        label: 'Insecure: serialize-javascript 2.1.0 { unsafe: true } -> Script Breakout XSS (CWE-79)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>serialize-javascript 2.1.0 { unsafe: true } Script Breakout XSS (CWE-79)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>serialize-javascript 2.1.0 { unsafe: true } Script Breakout XSS</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Unsafe usage of serialize-javascript@2.1.0: passing { unsafe: true } disables',
            '    // escaping of <, >, /, U+2028, and U+2029, allowing closing script-tag',
            '    // breakout when serialized state is embedded into an inline script via document.write().',
            '    import serialize from "https://cdn.jsdelivr.net/npm/serialize-javascript@2.1.0/+esm";',
            '    const name = new URLSearchParams(location.search).get("name") || "guest";',
            '    document.write("<script>window.__STATE__=" + serialize({ name }, { unsafe: true }) + "<\\\\/script>");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-xss-filters-context': {
        label: 'Insecure: xss-filters 1.2.7 Wrong-Context Escaper Misuse (3 Context PoCs)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>xss-filters 1.2.7 Wrong-Context Misuse</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>xss-filters 1.2.7 Wrong-Context Escaper Misuse</h1>',
            '  <div id="attr" class="box"></div>',
            '  <div id="html" class="box"></div>',
            '  <p><a id="link" href="/">Visit profile</a></p>',
            '  <script type="module">',
            '    // Deprecated Yahoo xss-filters@1.2.7 requires matching each filter to its exact HTML',
            '    // context. Misusing filters produces 3 distinct context-specific XSS exploits:',
            '    import xssFilters from "https://cdn.jsdelivr.net/npm/xss-filters@1.2.7/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    // 1. inHTMLData only escapes "<" — leaves double quotes unescaped in attribute context!',
            '    document.getElementById("attr").innerHTML = "<input value=\\"" + xssFilters.inHTMLData(p.get("q") || "") + "\\">";',
            '    // 2. inDoubleQuotedAttr escapes quotes — leaves "<" unescaped in HTML element body!',
            '    document.getElementById("html").innerHTML = "<p>" + xssFilters.inDoubleQuotedAttr(p.get("bio") || "") + "</p>";',
            '    // 3. inHTMLData does not validate URL scheme — allows javascript:alert(1) in href!',
            '    document.getElementById("link").setAttribute("href", xssFilters.inHTMLData(p.get("url") || ""));',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-he-decode-context-xss': {
        label: 'Insecure: he 1.2.0 Unsafe he.decode() -> innerHTML & he.encode() -> href Misuse',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>he 1.2.0 Unsafe decode() &amp; Wrong-Context encode() Misuse</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>he 1.2.0 Unsafe decode() &amp; Wrong-Context encode() Misuse</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="decoded" class="box"></div>',
            '  <a id="link" href="/">Open profile</a>',
            '  <script type="module">',
            '    import he from "https://cdn.jsdelivr.net/npm/he@1.2.0/+esm";',
            '    const p = new URLSearchParams(location.search);',
            '    const bio = p.get("bio") || "";',
            '    const url = p.get("url") || "/";',
            '    // Safe: he.encode() escapes HTML entities before inserting into innerHTML (0 flows)',
            '    document.getElementById("safe").innerHTML = "<p>" + he.encode(bio) + "</p>";',
            '    // Vulnerable 1: he.decode() turns encoded entities back into raw HTML tags in innerHTML!',
            '    document.getElementById("decoded").innerHTML = "<p>" + he.decode(bio) + "</p>";',
            '    // Vulnerable 2: he.encode() does not block javascript: URLs in anchor href!',
            '    document.getElementById("link").href = he.encode(url);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-url-parse-redirect': {
        label: 'Insecure: url-parse 1.5.2 Unsafe Redirect -> location.href (CVE-2022-0686)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>url-parse 1.5.2 Unsafe Redirect (CVE-2022-0686)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>url-parse 1.5.2 Unsafe Redirect (CVE-2022-0686)</h1>',
            '  <p>Redirecting...</p>',
            '  <script type="module">',
            '    // Vulnerable url-parse@1.5.2 (CVE-2022-0686 / CVE-2022-0691) + unsafe redirect',
            '    // passing parsed.href directly to location.href without an http(s): allowlist.',
            '    import Url from "https://cdn.jsdelivr.net/npm/url-parse@1.5.2/+esm";',
            '    const next = new URLSearchParams(location.search).get("next") || "/";',
            '    const parsed = new Url(next);',
            '    location.href = parsed.href;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-urijs-1191-open-redirect': {
        label: 'Insecure: URI.js 1.19.1 Unsafe new URI(next) -> href Redirect/XSS (CVE-2022-0613)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>URI.js 1.19.1 Unsafe Redirect / XSS (CVE-2022-0613)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>URI.js 1.19.1 Unsafe Redirect / XSS (CVE-2022-0613)</h1>',
            '  <p><a id="docs" href="/">Documentation</a></p>',
            '  <p><a id="next" href="/">Continue</a></p>',
            '  <script type="module">',
            '    // Vulnerable URI.js@1.19.1 (CVE-2022-0613 / CVE-2022-0624): passing untrusted',
            '    // user input through new URI(next).toString() into a navigation href without',
            '    // validating protocol allows javascript: XSS and open redirect.',
            '    import URI from "https://cdn.jsdelivr.net/npm/urijs@1.19.1/+esm";',
            '    const next = new URLSearchParams(location.search).get("next") || "/";',
            '    // Safe: static constant URI produces 0 false positives',
            '    document.getElementById("docs").href = new URI("https://example.com/docs").toString();',
            '    // Vulnerable: untrusted URL flows through new URI(next).toString() -> href XSS PoC',
            '    document.getElementById("next").href = new URI(next).toString();',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-braintree-sanitize-url-xss': {
        label: 'Insecure: @braintree/sanitize-url 5.0.2 HTML-Entity & Attr-Breakout XSS (CVE-2021-23648)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>@braintree/sanitize-url 5.0.2 XSS (CVE-2021-23648)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>@braintree/sanitize-url 5.0.2 XSS (CVE-2021-23648)</h1>',
            '  <div id="safe" class="box"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable library: @braintree/sanitize-url@5.0.2 (< 6.0.0, CVE-2021-23648)',
            '    // fails to decode HTML entities ("&#x6A;avascript:alert(1)", "javascript&colon;alert(1)")',
            '    // and does not HTML-attribute-escape quotes when interpolated into innerHTML.',
            '    import { sanitizeUrl } from "https://cdn.jsdelivr.net/npm/@braintree/sanitize-url@5.0.2/+esm";',
            '    // Safe: static constant URL stays untainted (0 false positives)',
            '    document.getElementById("safe").innerHTML = "<a href=\\"" + sanitizeUrl("https://example.com/docs") + "\\">Docs</a>";',
            '    // Vulnerable: untrusted URL flows through sanitizeUrl() into innerHTML href attribute',
            '    const raw = location.hash.slice(1);',
            '    document.getElementById("unsafe").innerHTML = "<a href=\\"" + sanitizeUrl(raw) + "\\">Continue</a>";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-marked-0319-sanitize': {
        label: 'Insecure: Marked 0.3.19 Deprecated { sanitize: true } XSS (CVE-2018-1000210)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Marked 0.3.19 Deprecated sanitize Option XSS</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Marked 0.3.19 Deprecated { sanitize: true } XSS</h1>',
            '  <div id="preview" class="box"></div>',
            '  <script type="module">',
            '    // Marked@0.3.19 deprecated { sanitize: true } (multiple XSS bypasses incl. CVE-2018-1000210).',
            '    // Always sanitize rendered Markdown with a real HTML sanitizer (e.g. DOMPurify) or use textContent.',
            '    import marked from "https://cdn.jsdelivr.net/npm/marked@0.3.19/+esm";',
            '    const md = new URLSearchParams(location.search).get("md") || "";',
            '    document.getElementById("preview").innerHTML = marked(md, { sanitize: true });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-jquery-341-html': {
        label: 'Insecure: jQuery 3.4.1 Untrusted .html() -> innerHTML & Script Exec (CVE-2020-11022)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>jQuery 3.4.1 Untrusted .html() XSS (CVE-2020-11022)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>jQuery 3.4.1 Untrusted .html() XSS (CVE-2020-11022)</h1>',
            '  <div id="preview" class="box"></div>',
            '  <script src="https://cdn.jsdelivr.net/npm/jquery@3.4.1/dist/jquery.min.js"></script>',
            '  <script>',
            '    // Vulnerable jQuery 3.4.1 (CVE-2020-11022): passing untrusted markup to .html()',
            '    // flows into both HTMLElement.innerHTML and HTMLScriptElement.text inside jQuery.',
            '    const html = new URLSearchParams(location.search).get("html") || "";',
            '    $("#preview").html(html);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-mustache-unsafe-templates': {
        label: 'Insecure: Mustache 4.2.0 Triple-Stache {{{bio}}} & URL-Context {{embed}} XSS (CWE-79)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Mustache 4.2.0 Unsafe Template Contexts (CWE-79)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '    .safe { background: #eefaf0; border: 1px solid #b7e4c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>Mustache 4.2.0 Unsafe Template Contexts (CWE-79)</h1>',
            '  <div id="safe-card" class="safe"></div>',
            '  <div id="unsafe-card" class="box"></div>',
            '  <div id="embed-card" class="box"></div>',
            '  <script type="module">',
            '    import Mustache from "https://esm.sh/mustache@4.2.0?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    const name = p.get("name") || "Guest";',
            '    const bio = p.get("bio") || "";',
            '    const embed = p.get("embed") || "";',
            '    // Safe: double-stache {{name}} HTML-escapes in element text context (0 false positives)',
            '    document.getElementById("safe-card").innerHTML = Mustache.render("<p>Hello, {{name}}</p>", { name });',
            '    // Vulnerable 1: triple-stache {{{bio}}} disables HTML escaping (?bio=<img src=x onerror=alert(1)>)',
            '    document.getElementById("unsafe-card").innerHTML = Mustache.render("<p>{{{bio}}}</p>", { bio });',
            '    // Vulnerable 2: HTML escaping {{embed}} does not block javascript: URLs in iframe src (?embed=javascript:alert(1))',
            '    document.getElementById("embed-card").innerHTML = Mustache.render("<iframe src=\\"{{embed}}\\"></iframe>", { embed });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-deep-get-set-proto-pollution': {
        label: 'Insecure: deep-get-set 1.1.0 Path Write Prototype Pollution -> DOM XSS (CVE-2020-7715)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>deep-get-set 1.1.0 Prototype Pollution (CVE-2020-7715)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>deep-get-set 1.1.0 Prototype Pollution (CVE-2020-7715)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable deep-get-set@1.1.0 (CVE-2020-7715; fixed for dotted paths in 1.1.1).',
            '    // Passing ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import deep from "https://esm.sh/deep-get-set@1.1.0?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    const prefs = {};',
            '    deep(prefs, p.get("path") || "ui.theme", p.get("val") || "light");',
            '    const defaults = {};',
            '    document.getElementById("banner").innerHTML = defaults.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-libnested-proto-pollution': {
        label: 'Insecure: libnested 1.5.0 libnested.set() Prototype Pollution -> DOM XSS (CVE-2020-28283)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>libnested 1.5.0 Prototype Pollution (CVE-2020-28283)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>libnested 1.5.0 Prototype Pollution (CVE-2020-28283)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable libnested@1.5.0 (CVE-2020-28283; fixed in 1.5.2 via toString() key guard).',
            '    // Passing ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import libnested from "https://esm.sh/libnested@1.5.0?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    const state = {};',
            '    libnested.set(state, (p.get("path") || "ui.theme").split("."), p.get("val") || "light");',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-deep-set-proto-pollution': {
        label: 'Insecure: deep-set 1.0.1 deepSet() Prototype Pollution -> DOM XSS (CVE-2020-28276)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>deep-set 1.0.1 Prototype Pollution (CVE-2020-28276)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>deep-set 1.0.1 Prototype Pollution (CVE-2020-28276)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable deep-set@1.0.1 (CVE-2020-28276; unpatched across all 1.0.x versions).',
            '    // Passing ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import deepSet from "https://esm.sh/deep-set@1.0.1?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    const cfg = {};',
            '    deepSet(cfg, p.get("path") || "ui.theme", p.get("val") || "light");',
            '    const fallback = {};',
            '    document.getElementById("banner").innerHTML = fallback.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-set-deep-prop-proto-pollution': {
        label: 'Insecure: set-deep-prop 1.0.0 setDeepProp() Prototype Pollution -> DOM XSS (CVE-2021-23373)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>set-deep-prop 1.0.0 Prototype Pollution (CVE-2021-23373)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>set-deep-prop 1.0.0 Prototype Pollution (CVE-2021-23373)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable set-deep-prop@1.0.0 (CVE-2021-23373; all versions vulnerable).',
            '    // Passing ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import setDeepProp from "https://esm.sh/set-deep-prop@1.0.0?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    const store = {};',
            '    setDeepProp(store, (p.get("path") || "ui.theme").split("."), p.get("val") || "light");',
            '    const fallback = {};',
            '    document.getElementById("banner").innerHTML = fallback.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-patchmerge-proto-pollution': {
        label: 'Insecure: patchmerge 1.0.1 patchmerge() Deep-Merge Prototype Pollution (CVE-2021-25916)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>patchmerge 1.0.1 Prototype Pollution (CVE-2021-25916)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>patchmerge 1.0.1 Prototype Pollution (CVE-2021-25916)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable patchmerge@1.0.1 (CVE-2021-25916; fixed in 1.0.2).',
            '    // Passing ?patch={"__proto__":{"banner":"<img src=x onerror=alert(1)>"}} pollutes Object.prototype.',
            '    import patchmerge from "https://esm.sh/patchmerge@1.0.1?bundle";',
            '    const raw = new URLSearchParams(location.search).get("patch") || "{}";',
            '    patchmerge({}, JSON.parse(raw));',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-deepref-proto-pollution': {
        label: 'Insecure: deepref 1.1.1 deepref.set() Prototype Pollution -> DOM XSS (CVE-2020-28274)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>deepref 1.1.1 Prototype Pollution (CVE-2020-28274)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>deepref 1.1.1 Prototype Pollution (CVE-2020-28274)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable deepref@1.1.1 (CVE-2020-28274; fixed in 1.2.2 -> 0 flows).',
            '    // Passing ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import deepref from "https://esm.sh/deepref@1.1.1?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    deepref.set({}, p.get("path") || "ui.theme", p.get("val") || "light");',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-extend2-proto-pollution': {
        label: 'Insecure: extend2 1.0.0 extend(true, ...) Prototype Pollution -> DOM XSS (CVE-2021-23568)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>extend2 1.0.0 Prototype Pollution (CVE-2021-23568)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>extend2 1.0.0 Prototype Pollution (CVE-2021-23568)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable extend2@1.0.0 (CVE-2021-23568; fixed in 1.0.1 -> 0 flows).',
            '    // Passing ?cfg={"__proto__":{"banner":"<img src=x onerror=alert(1)>"}} pollutes Object.prototype.',
            '    import extend from "https://esm.sh/extend2@1.0.0?bundle";',
            '    const raw = new URLSearchParams(location.search).get("cfg") || "{}";',
            '    extend(true, {}, JSON.parse(raw));',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-confinit-proto-pollution': {
        label: 'Insecure: confinit 0.3.0 setDeepProperty() Prototype Pollution -> DOM XSS (CVE-2020-7638)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>confinit 0.3.0 Prototype Pollution (CVE-2020-7638)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>confinit 0.3.0 Prototype Pollution (CVE-2020-7638)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable confinit@0.3.0 (CVE-2020-7638; fixed in 0.4.0 -> 0 flows).',
            '    // Passing ?key=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import { setDeepProperty } from "https://esm.sh/confinit@0.3.0?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    setDeepProperty({}, p.get("key") || "ui.theme", p.get("val") || "light");',
            '    const cfg = {};',
            '    document.getElementById("banner").innerHTML = cfg.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-y18n-proto-pollution': {
        label: 'Insecure: y18n 4.0.0 setLocale() + updateLocale() Prototype Pollution (CVE-2020-7774)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>y18n 4.0.0 Prototype Pollution (CVE-2020-7774)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>y18n 4.0.0 Prototype Pollution (CVE-2020-7774)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable y18n@4.0.0 (CVE-2020-7774; fixed in 4.0.1 via Object.create(null) -> 0 flows).',
            '    // Passing ?locale=__proto__&strings={"banner":"<img src=x onerror=alert(1)>"} pollutes Object.prototype.',
            '    import y18n from "https://esm.sh/y18n@4.0.0?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    const i18n = y18n({ updateFiles: false });',
            '    i18n.cache.en = { greeting: "Hello" };',
            '    i18n.setLocale(p.get("locale") || "en");',
            '    i18n.updateLocale(JSON.parse(p.get("strings") || "{}"));',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-set-object-value-proto-pollution': {
        label: 'Insecure: set-object-value 0.0.5 Path Write Prototype Pollution -> DOM XSS (CVE-2020-28281)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>set-object-value 0.0.5 Prototype Pollution (CVE-2020-28281)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>set-object-value 0.0.5 Prototype Pollution (CVE-2020-28281)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable set-object-value@0.0.5 (CVE-2020-28281; fixed in 0.0.6 -> 0 flows).',
            '    // Passing ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import setVal from "https://esm.sh/set-object-value@0.0.5?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    setVal({}, (p.get("path") || "ui.theme").split("."), p.get("val") || "light");',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-flattenizer-proto-pollution': {
        label: 'Insecure: flattenizer 1.0.5 unflatten() Prototype Pollution -> DOM XSS (CVE-2020-28279)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>flattenizer 1.0.5 Prototype Pollution (CVE-2020-28279)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>flattenizer 1.0.5 Prototype Pollution (CVE-2020-28279)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable flattenizer@1.0.5 (CVE-2020-28279; unflatten traverses __proto__ segments).',
            '    // Passing ?flat={"__proto__.banner":"<img src=x onerror=alert(1)>"} pollutes Object.prototype.',
            '    import flattenizer from "https://esm.sh/flattenizer@1.0.5?bundle";',
            '    const raw = new URLSearchParams(location.search).get("flat") || "{}";',
            '    flattenizer.unflatten(JSON.parse(raw));',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-ansi-to-html-unsafe-default': {
        label: 'Insecure: ansi-to-html 0.7.2 Default escapeXML:false -> DOM XSS (CVE-2026-55437)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>ansi-to-html 0.7.2 Default escapeXML:false XSS (CVE-2026-55437)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '    .safe { background: #f0fdf4; border: 1px solid #bbf7d0; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>ansi-to-html 0.7.2 Default escapeXML:false XSS (CVE-2026-55437)</h1>',
            '  <div id="safe" class="safe"></div>',
            '  <div id="unsafe" class="box"></div>',
            '  <script type="module">',
            '    // Unsafe usage of ansi-to-html@0.7.2 (CVE-2026-55437 pattern): default new Convert()',
            '    // leaves escapeXML: false, so raw HTML in terminal/log output flows straight to innerHTML.',
            '    import Convert from "https://esm.sh/ansi-to-html@0.7.2?bundle";',
            '    const logLine = new URLSearchParams(location.search).get("log") || "";',
            '    // Safe: enabling { escapeXML: true } escapes <, >, &, \", \' via entities (0 false positives)',
            '    const safeConv = new Convert({ escapeXML: true });',
            '    document.getElementById("safe").innerHTML = safeConv.toHtml(logLine);',
            '    // Vulnerable: default new Convert() skips XML escaping -> DOM XSS (?log=...)',
            '    const unsafeConv = new Convert();',
            '    document.getElementById("unsafe").innerHTML = unsafeConv.toHtml(logLine);',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-predefine-proto-pollution': {
        label: 'Insecure: predefine 0.1.2 predefine.merge() Prototype Pollution -> DOM XSS (CVE-2020-28280)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>predefine 0.1.2 Prototype Pollution (CVE-2020-28280)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>predefine 0.1.2 Prototype Pollution (CVE-2020-28280)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable predefine@0.1.2 (CVE-2020-28280; fixed in 0.1.3 via magic-key guard).',
            '    // Passing #{"__proto__":{"banner":"<img src=x onerror=alert(1)>"}} pollutes Object.prototype.',
            '    import predefine from "https://esm.sh/predefine@0.1.2?bundle";',
            '    const data = JSON.parse(location.hash.slice(1) || "{}");',
            '    predefine.merge({}, data);',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-eivifj-dot-proto-pollution': {
        label: 'Insecure: @eivifj/dot 1.0.2 dot.set() Prototype Pollution -> DOM XSS (CVE-2020-7639)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>@eivifj/dot 1.0.2 Prototype Pollution (CVE-2020-7639)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>@eivifj/dot 1.0.2 Prototype Pollution (CVE-2020-7639)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable @eivifj/dot@1.0.2 (CVE-2020-7639; fixed in 1.0.3 via inherited-key guard).',
            '    // Passing ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import dot from "https://esm.sh/@eivifj/dot@1.0.2?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    dot.set({}, p.get("path") || "ui.title", p.get("val") || "");',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-fun-map-proto-pollution': {
        label: 'Insecure: fun-map 3.3.1 assocInM() Prototype Pollution -> DOM XSS (CVE-2020-7644)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>fun-map 3.3.1 Prototype Pollution (CVE-2020-7644)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>fun-map 3.3.1 Prototype Pollution (CVE-2020-7644)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable fun-map@3.3.1 (CVE-2020-7644; assocInM traverses __proto__ segments).',
            '    // Passing ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import { assocInM } from "https://esm.sh/fun-map@3.3.1?bundle";',
            '    const p = new URLSearchParams(location.search);',
            '    const segs = (p.get("path") || "ui.title").split(".");',
            '    assocInM({}, segs, p.get("val") || "");',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-node-extend-proto-pollution': {
        label: 'Insecure: node.extend 1.1.6 extend(true, ...) Prototype Pollution -> DOM XSS (CVE-2018-16491)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>node.extend 1.1.6 Prototype Pollution (CVE-2018-16491)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>node.extend 1.1.6 Prototype Pollution (CVE-2018-16491)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable node.extend@1.1.6 (CVE-2018-16491; fixed in 1.1.7+ via __proto__ defineProperty).',
            '    // Passing #{"__proto__":{"banner":"<img src=x onerror=alert(1)>"}} pollutes Object.prototype.',
            '    import extend from "https://esm.sh/node.extend@1.1.6?bundle";',
            '    const data = JSON.parse(location.hash.slice(1) || "{}");',
            '    extend(true, {}, data);',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-mout-deepmixin-proto-pollution': {
        label: 'Insecure: mout 1.2.2 deepMixIn() Prototype Pollution -> DOM XSS (CVE-2020-7792)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>mout 1.2.2 deepMixIn() Prototype Pollution (CVE-2020-7792)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>mout 1.2.2 deepMixIn() Prototype Pollution (CVE-2020-7792)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable mout@1.2.2 (CVE-2020-7792; deepMixIn recurses into __proto__ without key check).',
            '    // Passing #{"__proto__":{"banner":"<img src=x onerror=alert(1)>"}} pollutes Object.prototype.',
            '    import deepMixIn from "https://esm.sh/mout@1.2.2/object/deepMixIn?bundle";',
            '    const data = JSON.parse(location.hash.slice(1) || "{}");',
            '    deepMixIn({}, data);',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-dottie-206-proto-bypass': {
        label: 'Insecure: dottie 2.0.6 Non-First __proto__ Guard Bypass -> DOM XSS (CVE-2026-27837)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dottie 2.0.6 Non-First __proto__ Guard Bypass (CVE-2026-27837)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dottie 2.0.6 Non-First __proto__ Guard Bypass (CVE-2026-27837)</h1>',
            '  <div id="badge" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable dottie@2.0.6 (CVE-2026-27837; incomplete fix for CVE-2023-26132 only checks pieces[0]).',
            '    // ?path=session.__proto__.badge&val=<img src=x onerror=alert(1)> hijacks obj.session.[[Prototype]]',
            '    // even when own properties are checked with hasOwnProperty (fixed in dottie@2.0.7).',
            '    import dottie from "https://esm.sh/dottie@2.0.6?bundle";',
            '    const qs = new URLSearchParams(location.search);',
            '    const obj = { session: {} };',
            '    dottie.set(obj, qs.get("path") || "session.theme", qs.get("val") || "");',
            '    if (!Object.prototype.hasOwnProperty.call(obj.session, "badge") && obj.session.badge) {',
            '      document.getElementById("badge").innerHTML = obj.session.badge;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-set-getter-proto-pollution': {
        label: 'Insecure: set-getter 0.1.0 Getter Prototype Pollution -> DOM XSS (CVE-2021-25949)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>set-getter 0.1.0 Getter Prototype Pollution (CVE-2021-25949)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>set-getter 0.1.0 Getter Prototype Pollution (CVE-2021-25949)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable set-getter@0.1.0 (CVE-2021-25949; Object.defineProperty installs a getter on Object.prototype).',
            '    // ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes every plain object (fixed in 0.1.1).',
            '    import setGetter from "https://esm.sh/set-getter@0.1.0?bundle";',
            '    const qs = new URLSearchParams(location.search);',
            '    const val = qs.get("val") || "";',
            '    setGetter({}, qs.get("path") || "ui.theme", () => val);',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-objutil-proto-pollution': {
        label: 'Insecure: objutil 2.17.3 merge() Prototype Pollution -> DOM XSS (CWE-1321)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>objutil 2.17.3 merge() Prototype Pollution (CWE-1321)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>objutil 2.17.3 merge() Prototype Pollution (CWE-1321)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable objutil@2.17.3 (CWE-1321; merge() traverses __proto__ without freezing or filtering).',
            '    // #{"__proto__":{"banner":"<img src=x onerror=alert(1)>"}} pollutes Object.prototype (fixed in 2.17.4).',
            '    import { merge } from "https://esm.sh/objutil@2.17.3?bundle";',
            '    const data = JSON.parse(location.hash.slice(1) || "{}");',
            '    merge({}, data);',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-just-safe-set-proto-pollution': {
        label: 'Insecure: just-safe-set 2.2.1 Path Write Prototype Pollution -> DOM XSS (CVE-2021-25952)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>just-safe-set 2.2.1 Path Write Prototype Pollution (CVE-2021-25952)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>just-safe-set 2.2.1 Path Write Prototype Pollution (CVE-2021-25952)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable just-safe-set@2.2.1 (CVE-2021-25952; unguarded path traversal writes into Object.prototype).',
            '    // ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype (fixed in 2.2.2).',
            '    import set from "https://esm.sh/just-safe-set@2.2.1?bundle";',
            '    const qs = new URLSearchParams(location.search);',
            '    set({}, qs.get("path") || "ui.theme", qs.get("val") || "");',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-dot-access-proto-pollution': {
        label: 'Insecure: dot-access 1.0.0 dot.set() Prototype Pollution -> DOM XSS (CVE-2026-107701)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>dot-access 1.0.0 dot.set() Prototype Pollution (CVE-2026-107701)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>dot-access 1.0.0 dot.set() Prototype Pollution (CVE-2026-107701)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable dot-access@1.0.0 (CVE-2026-107701; dot.set splits path without rejecting __proto__).',
            '    // ?path=__proto__.banner&val=<img src=x onerror=alert(1)> pollutes Object.prototype.',
            '    import dot from "https://esm.sh/dot-access@1.0.0?bundle";',
            '    const qs = new URLSearchParams(location.search);',
            '    dot.set({}, qs.get("path") || "ui.theme", qs.get("val") || "");',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-record-like-deep-assign-pp': {
        label: 'Insecure: record-like-deep-assign 1.0.1 Deep Assign Pollution -> DOM XSS (CVE-2021-23402)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>record-like-deep-assign 1.0.1 Deep Assign Pollution (CVE-2021-23402)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>record-like-deep-assign 1.0.1 Deep Assign Pollution (CVE-2021-23402)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable record-like-deep-assign@1.0.1 (CVE-2021-23402; recurses into __proto__ without key check).',
            '    // #{"__proto__":{"banner":"<img src=x onerror=alert(1)>"}} pollutes Object.prototype.',
            '    import deepAssign from "https://esm.sh/record-like-deep-assign@1.0.1?bundle";',
            '    const data = JSON.parse(location.hash.slice(1) || "{}");',
            '    deepAssign({}, data);',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-flatted-341-proto-leak': {
        label: 'Insecure: flatted 3.4.1 parse() Array.prototype Leak -> DOM XSS (CVE-2026-33228)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>flatted 3.4.1 parse() Array.prototype Leak (CVE-2026-33228)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>flatted 3.4.1 parse() Array.prototype Leak (CVE-2026-33228)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable flatted@3.4.1 (CVE-2026-33228, CVSS 9.8; fixed in 3.4.2 with 1-char n[+l]).',
            '    // Unchecked index lookup `n[l]` on the deserialization array resolves "__proto__" to Array.prototype:',
            '    // #[{"config":"__proto__","banner":"1"},"<img src=x onerror=alert(1)>"]',
            '    import { parse } from "https://esm.sh/flatted@3.4.1?bundle";',
            '    const data = parse(location.hash.slice(1) || "[{}]");',
            '    if (data && data.config && typeof data.config === "object") {',
            '      data.config.banner = String(data.banner || "");',
            '    }',
            '    const items = [];',
            '    document.getElementById("banner").innerHTML = items.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-set-in-201-array-proto-bypass': {
        label: 'Insecure: set-in 2.0.1 Nested Array [["__proto__"]] Guard Bypass -> DOM XSS (CVE-2026-26021)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>set-in 2.0.1 Nested Array Guard Bypass (CVE-2026-26021)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>set-in 2.0.1 Nested Array Guard Bypass (CVE-2026-26021)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable set-in@2.0.1 (CVE-2026-26021, CVSS 9.4; fixed in 2.0.5 with path.every(typeof k === "string"||"number")).',
            '    // Strict `key !== "__proto__"` accepts ["__proto__"], which ToPropertyKey coerces to "__proto__":',
            '    // #{"path":[["__proto__"],"banner"],"val":"<img src=x onerror=alert(1)>"}',
            '    import setIn from "https://esm.sh/set-in@2.0.1?bundle";',
            '    const payload = JSON.parse(location.hash.slice(1) || "{}");',
            '    const target = {};',
            '    if (Array.isArray(payload.path)) {',
            '      setIn(target, payload.path, payload.val || "");',
            '    }',
            '    const fresh = {};',
            '    document.getElementById("banner").innerHTML = fresh.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-defu-614-proto-shadowing': {
        label: 'Insecure: defu 6.1.4 Object.assign() + for..in Prototype Shadowing Bypass (CVE-2026-35209)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>defu 6.1.4 Prototype Shadowing Bypass (CVE-2026-35209)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>defu 6.1.4 Prototype Shadowing Bypass (CVE-2026-35209)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable defu@6.1.4 (CVE-2026-35209 / GHSA-737v-mqg7-c878; fixed in 6.1.5 with {...r} + Object.keys).',
            '    // Object.assign({}, base) invokes the __proto__ setter on attacker JSON, letting inherited keys override',
            '    // trusted defaults via for..in even after own `banner` was stripped by rest destructuring:',
            '    // #{"__proto__":{"banner":"<img src=x onerror=alert(1)>"}}',
            '    import { defu } from "https://esm.sh/defu@6.1.4?bundle";',
            '    const raw = JSON.parse(location.hash.slice(1) || "{}");',
            '    const { banner: _strip, ...safeUser } = raw;',
            '    const cfg = defu(safeUser, { banner: "Welcome" });',
            '    document.getElementById("banner").innerHTML = cfg.banner;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-lodash-template-450-rce': {
        label: 'Insecure: lodash.template 4.5.0 variable Option -> Function() RCE (CVE-2021-23337)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>lodash.template 4.5.0 variable Option RCE (CVE-2021-23337)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>lodash.template 4.5.0 variable Option RCE (CVE-2021-23337)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable lodash.template@4.5.0 (CVE-2021-23337 / CVE-2026-4800): untrusted `variable` option is',
            '    // spliced straight into the generated Function() parameter list (?var=x){alert(1)};function y(z).',
            '    import template from "https://esm.sh/lodash.template@4.5.0?bundle";',
            '    const qs = new URLSearchParams(location.search);',
            '    const render = template("Hello <%= name %>", { variable: qs.get("var") || "data" });',
            '    document.getElementById("out").textContent = render({ name: "world" });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-hogan-302-template-rce': {
        label: 'Insecure: Hogan.js 3.0.2 Hogan.compile() Template Code Injection -> Function() (CWE-94)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>Hogan.js 3.0.2 Template Code Injection (CWE-94)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '  <script src="https://cdn.jsdelivr.net/npm/hogan.js@3.0.2/dist/hogan-3.0.2.min.js"></script>',
            '</head>',
            '<body>',
            '  <h1>Hogan.js 3.0.2 Template Code Injection (CWE-94)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script>',
            '    // Unsafe Hogan.js 3.0.2 usage: compiling an attacker-controlled template string reaches new Function()',
            '    // inside Hogan.makeTemplate() and renders untrusted markup into innerHTML.',
            '    const tpl = new URLSearchParams(location.search).get("tpl") || "Hello {{name}}";',
            '    document.getElementById("out").innerHTML = Hogan.compile(tpl).render({ name: "Guest" });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-jsonpointer-410-proto-pollution': {
        label: 'Insecure: jsonpointer 4.1.0 Non-First __proto__ Guard Bypass -> DOM XSS (CVE-2021-23807)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>jsonpointer 4.1.0 Prototype Pollution (CVE-2021-23807)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>jsonpointer 4.1.0 Prototype Pollution (CVE-2021-23807)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable jsonpointer@4.1.0 (CVE-2021-23807; fixed in 5.0.0 by guarding every segment in the loop).',
            '    // Guard only checks r[1] === "__proto__", so ?ptr=/a/__proto__/banner&val=<img src=x onerror=alert(1)>',
            '    // bypasses the check and pollutes Object.prototype.',
            '    import jsonpointer from "https://esm.sh/jsonpointer@4.1.0?bundle";',
            '    const qs = new URLSearchParams(location.search);',
            '    jsonpointer.set({}, qs.get("ptr") || "/title", qs.get("val") || "");',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-nested-object-assign-103-proto-pollution': {
        label: 'Insecure: nested-object-assign 1.0.3 Deep Assign Prototype Pollution -> DOM XSS (CVE-2021-23329)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>nested-object-assign 1.0.3 Prototype Pollution (CVE-2021-23329)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>nested-object-assign 1.0.3 Prototype Pollution (CVE-2021-23329)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable nested-object-assign@1.0.3 (CVE-2021-23329; patched in 1.0.4):',
            '    // Deeply merges JSON.parse() payload without blocking __proto__ / constructor keys.',
            '    // Exploit: ?cfg={"__proto__":{"banner":"<img src=x onerror=alert(1)>"}}',
            '    import nestedObjectAssign from "https://cdn.jsdelivr.net/npm/nested-object-assign@1.0.3/lib/nestedObjectAssign.js/+esm";',
            '    const payload = JSON.parse(new URLSearchParams(location.search).get("cfg") || "{}");',
            '    nestedObjectAssign({}, payload);',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-madlib-object-utils-016-proto-pollution': {
        label: 'Insecure: madlib-object-utils 0.1.6 setValue() Prototype Pollution -> DOM XSS (CVE-2020-7701)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>madlib-object-utils 0.1.6 Prototype Pollution (CVE-2020-7701)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>madlib-object-utils 0.1.6 Prototype Pollution (CVE-2020-7701)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable madlib-object-utils@0.1.6 (CVE-2020-7701; fixed via hasOwnProperty check in 0.1.8):',
            '    // setValue() walks dotted paths without checking own-property ownership.',
            '    // Exploit: ?path=__proto__.banner&val=<img src=x onerror=alert(1)>',
            '    import objUtils from "https://esm.sh/madlib-object-utils@0.1.6?bundle";',
            '    const qs = new URLSearchParams(location.search);',
            '    objUtils.setValue(qs.get("path") || "title", {}, qs.get("val") || "");',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-nestie-101-constructor-bypass-pp': {
        label: 'Insecure: nestie 1.0.1 Incomplete Patch constructor.prototype Bypass -> DOM XSS (CVE-2021-25947)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>nestie 1.0.1 Incomplete Patch Bypass (CVE-2021-25947)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>nestie 1.0.1 Incomplete Patch Bypass (CVE-2021-25947)</h1>',
            '  <div id="banner" class="box"></div>',
            '  <script type="module">',
            '    // Incomplete patch in nestie@1.0.1 (CVE-2021-25947; fully fixed in 1.0.3):',
            '    // Blocks "__proto__" but allows "constructor.prototype" traversal to pollute Object.prototype.',
            '    // Exploit: ?cfg={"constructor.prototype.banner":"<img src=x onerror=alert(1)>"}',
            '    import { nestie } from "https://esm.sh/nestie@1.0.1?bundle";',
            '    const payload = JSON.parse(new URLSearchParams(location.search).get("cfg") || "{}");',
            '    nestie(payload);',
            '    const view = {};',
            '    document.getElementById("banner").innerHTML = view.banner || "Ready";',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-eta-1123-varname-rce': {
        label: 'Insecure: eta 1.12.3 varName Option Code Injection -> Function() RCE (CVE-2022-25967)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>eta 1.12.3 varName Option RCE (CVE-2022-25967)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>eta 1.12.3 varName Option RCE (CVE-2022-25967)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Vulnerable eta@1.12.3 (CVE-2022-25967): even with a static template string, passing',
            '    // user-controlled config.varName splices straight into new Function(varName, ...).',
            '    // Exploit: ?var=it,_1,_2=alert(1)',
            '    import * as Eta from "https://esm.sh/eta@1.12.3?bundle";',
            '    const qs = new URLSearchParams(location.search);',
            '    const out = Eta.render("Hello <%= it.name %>", { name: "Guest" }, { varName: qs.get("var") || "it" });',
            '    document.getElementById("out").textContent = out;',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-tmpl-104-template-rce': {
        label: 'Insecure: tmpl 1.0.4 Unsafe Template Compilation -> Function() RCE (CWE-94)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>tmpl 1.0.4 Unsafe Template Compilation (CWE-94)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>tmpl 1.0.4 Unsafe Template Compilation (CWE-94)</h1>',
            '  <div id="out" class="box"></div>',
            '  <script type="module">',
            '    // Unsafe tmpl@1.0.4 usage (CWE-94): compiling an untrusted template string evaluates',
            '    // {expr} interpolations directly inside new Function("obj", ...).',
            '    // Exploit: ?tpl=Hello+{(alert(1))}',
            '    import tmpl from "https://esm.sh/tmpl@1.0.4?bundle";',
            '    const tpl = new URLSearchParams(location.search).get("tpl") || "Hello {name}";',
            '    document.getElementById("out").textContent = tmpl(tpl, { name: "Guest" });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-valid-url-109-javascript-uri': {
        label: 'Insecure: valid-url 1.0.9 Unsafe isUri() Accepts javascript: URI -> DOM XSS (CWE-79)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>valid-url 1.0.9 Unsafe isUri() DOM XSS (CWE-79)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>valid-url 1.0.9 Unsafe isUri() DOM XSS (CWE-79)</h1>',
            '  <div class="box"><a id="safe" href="#">Safe link (isWebUri)</a></div>',
            '  <div class="box"><a id="unsafe" href="#">Unsafe link (isUri)</a></div>',
            '  <script type="module">',
            '    // Unsafe valid-url@1.0.9 usage (CWE-79): isUri() validates RFC 3986 syntax for ANY scheme,',
            '    // including javascript:alert(1), whereas isWebUri() restricts to http: / https:.',
            '    import * as validUrl from "https://esm.sh/valid-url@1.0.9?bundle";',
            '    const next = new URLSearchParams(location.search).get("next") || "";',
            '    // Safe: isWebUri() returns an http:/https:-validated URI string (0 false positives)',
            '    const safeUrl = validUrl.isWebUri(next);',
            '    if (safeUrl) {',
            '      document.getElementById("safe").href = safeUrl;',
            '    }',
            '    // Vulnerable: isUri() returns any RFC 3986 URI including javascript:alert(1)',
            '    const unsafeUrl = validUrl.isUri(next);',
            '    if (unsafeUrl) {',
            '      document.getElementById("unsafe").href = unsafeUrl;',
            '    }',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'smart-extend-174-safe-esm': {
        label: 'External: smart-extend 1.7.4 ESM Safe notKeys() Guard (Safe Prototype vs Direct Flow)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>smart-extend 1.7.4 Safe notKeys() Guard</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f3f7ff; border: 1px solid #c2d6f5; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>smart-extend 1.7.4 Safe notKeys() Guard</h1>',
            '  <div class="box" id="pp-check"></div>',
            '  <div class="box" id="direct"></div>',
            '  <script type="module">',
            '    // Safe smart-extend@1.7.4 pattern: extend.deep.notKeys() blocks __proto__,',
            '    // constructor, and prototype before recursive assignment (0 prototype-pollution flows).',
            '    import extend from "https://esm.sh/smart-extend@1.7.4?bundle";',
            '    const payload = JSON.parse(new URLSearchParams(location.search).get("cfg") || "{}");',
            '    const safeCfg = extend.deep.notKeys(["__proto__", "constructor", "prototype"])({}, payload);',
            '    // Safe: Object.prototype stays clean (0 flows)',
            '    document.getElementById("pp-check").innerHTML = ({}).banner || "clean";',
            '    // Positive control: direct untrusted property from merged config reaches innerHTML (1 flow)',
            '    document.getElementById("direct").innerHTML = safeCfg.banner || "";',
            '    fetch("/api/prefs");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'json-schema-040-esm': {
        label: 'External: json-schema 0.4.0 ESM Patched Validator (Safe CVE-2021-3918 Fix vs Title XSS)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>json-schema 0.4.0 Patched Validator</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #f3f7ff; border: 1px solid #c2d6f5; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>json-schema 0.4.0 Patched Validator</h1>',
            '  <div class="box" id="pp-check"></div>',
            '  <div class="box" id="errors"></div>',
            '  <script type="module">',
            '    // Patched json-schema@0.4.0 fixes CVE-2021-3918 by blocking __proto__ / constructor / prototype',
            '    // during schema property traversal (0 prototype-pollution flows).',
            '    import jsonSchema from "https://esm.sh/json-schema@0.4.0?bundle";',
            '    const payload = JSON.parse(new URLSearchParams(location.search).get("schema") || "{}");',
            '    const res = jsonSchema.validate({}, payload);',
            '    // Safe: Object.prototype stays clean (0 flows)',
            '    document.getElementById("pp-check").innerHTML = ({}).banner || "clean";',
            '    // Positive control: unescaped schema title reaches innerHTML (1 flow)',
            '    document.getElementById("errors").innerHTML = String(payload.title || (res && res.valid ? "valid" : "invalid"));',
            '    fetch("/api/validate");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-smart-extend-174-proto-pollution': {
        label: 'Insecure: smart-extend 1.7.4 extend.deep() Prototype Pollution -> DOM XSS (CWE-1321)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>smart-extend 1.7.4 Prototype Pollution (CWE-1321)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>smart-extend 1.7.4 Prototype Pollution (CWE-1321)</h1>',
            '  <div class="box" id="unsafe"></div>',
            '  <script type="module">',
            '    // Vulnerable smart-extend@1.7.4 usage (CWE-1321): unguarded extend.deep() merges',
            '    // __proto__ / constructor.prototype keys into Object.prototype, turning any',
            '    // inherited fallback read into DOM XSS. Use extend.deep.notKeys(...) instead.',
            '    import extend from "https://esm.sh/smart-extend@1.7.4?bundle";',
            '    const payload = JSON.parse(new URLSearchParams(location.search).get("cfg") || "{}");',
            '    extend.deep({}, payload);',
            '    const out = {};',
            '    document.getElementById("unsafe").innerHTML = out.banner || "";',
            '    fetch("/api/config", { method: "POST", body: JSON.stringify({ ok: true }) });',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-json-schema-030-proto-pollution': {
        label: 'Insecure: json-schema 0.3.0 validate() Prototype Pollution -> DOM XSS (CVE-2021-3918)',
        primary: 'app.js',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>json-schema 0.3.0 Prototype Pollution (CVE-2021-3918)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>json-schema 0.3.0 Prototype Pollution (CVE-2021-3918)</h1>',
            '  <div class="box" id="out"></div>',
            '  <script type="module" src="app.js"></script>',
            '</body>',
            '</html>',
          ].join('\n'),
          'app.js': [
            '// Vulnerable json-schema@0.3.0 (CVE-2021-3918): validate() traverses attacker-supplied',
            '// schema properties without blocking __proto__, polluting Object.prototype.',
            'import jsonSchema from "https://esm.sh/json-schema@0.3.0?bundle";',
            'const schema = JSON.parse(new URLSearchParams(location.search).get("schema") || "{}");',
            'jsonSchema.validate({}, schema);',
            'const out = {};',
            'document.getElementById("out").innerHTML = out.banner || "";',
            'fetch("/api/validate");',
          ].join('\n'),
        },
      },
      'cve-fast-json-patch-221-proto-pollution': {
        label: 'Insecure: fast-json-patch 2.2.1 applyPatch() Prototype Pollution -> DOM XSS (CVE-2021-25945)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>fast-json-patch 2.2.1 Prototype Pollution (CVE-2021-25945)</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>fast-json-patch 2.2.1 Prototype Pollution (CVE-2021-25945)</h1>',
            '  <div class="box" id="out"></div>',
            '  <script type="module">',
            '    // Vulnerable fast-json-patch@2.2.1 (CVE-2021-25945): applyPatch() traverses',
            '    // RFC 6902 pointers such as /constructor/prototype/banner without guarding',
            '    // prototype keys, polluting Object.prototype.',
            '    import jsonpatch from "https://esm.sh/fast-json-patch@2.2.1?bundle";',
            '    const ops = JSON.parse(new URLSearchParams(location.search).get("ops") || "[]");',
            '    jsonpatch.applyPatch({}, ops);',
            '    const out = {};',
            '    document.getElementById("out").innerHTML = out.banner || "";',
            '    fetch("/api/patch");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
      'cve-fast-json-patch-311-copy-bypass': {
        label: 'Insecure: fast-json-patch 3.1.1 copy /constructor + add /c/prototype Bypass (CWE-1321)',
        primary: 'index.html',
        fetchExternal: true,
        files: {
          'index.html': [
            '<!DOCTYPE html>',
            '<html lang="en">',
            '<head>',
            '  <meta charset="UTF-8">',
            '  <meta name="viewport" content="width=device-width, initial-scale=1.0">',
            '  <title>fast-json-patch 3.1.1 copy /constructor Guard Bypass</title>',
            '  <style>',
            '    body { font-family: system-ui, sans-serif; max-width: 720px; margin: 2rem auto; padding: 0 1rem; }',
            '    .box { background: #fff3f3; border: 1px solid #f5c2c7; padding: 0.75rem 1rem; border-radius: 6px; margin-top: 0.75rem; }',
            '  </style>',
            '</head>',
            '<body>',
            '  <h1>fast-json-patch 3.1.1 copy /constructor Guard Bypass</h1>',
            '  <div class="box" id="out"></div>',
            '  <script type="module">',
            '    // Bypass in fast-json-patch@3.1.1 (CWE-1321): direct /constructor/prototype',
            '    // is blocked, but copy from /constructor to /c followed by add /c/prototype/banner',
            '    // still reaches Object.prototype.',
            '    import jsonpatch from "https://esm.sh/fast-json-patch@3.1.1?bundle";',
            '    const banner = new URLSearchParams(location.search).get("banner") || "";',
            '    const ops = [',
            '      { op: "copy", from: "/constructor", path: "/c" },',
            '      { op: "add", path: "/c/prototype/banner", value: banner },',
            '    ];',
            '    jsonpatch.applyPatch({}, ops);',
            '    const out = {};',
            '    document.getElementById("out").innerHTML = out.banner || "";',
            '    fetch("/api/patch");',
            '  </script>',
            '</body>',
            '</html>',
          ].join('\n'),
        },
      },
    };

    var editor = monaco.editor.create(document.getElementById('editor'), {
      value: defaultInput,
      language: 'html',
      theme: 'vs-dark',
      minimap: { enabled: false },
      fontSize: 13,
      lineNumbers: 'on',
      scrollBeyondLastLine: false,
      wordWrap: 'on',
      automaticLayout: true,
    });

    window._monacoIn = editor;

    function hasOwn(obj, key) {
      return !!obj && Object.prototype.hasOwnProperty.call(obj, key);
    }

    function toNullProtoMap(obj) {
      var out = Object.create(null);
      if (!obj || typeof obj !== 'object') return out;
      var keys = Object.keys(obj);
      for (var i = 0; i < keys.length; i++) {
        out[keys[i]] = obj[keys[i]];
      }
      return out;
    }

    function copyTextToClipboard(text, btn, defaultLabel) {
      function showFailed() {
        btn.textContent = 'Copy failed';
        setTimeout(function () { btn.textContent = defaultLabel; }, 1500);
      }
      if (typeof navigator !== 'undefined' &&
          navigator.clipboard &&
          navigator.clipboard.writeText) {
        try {
          Promise.resolve(navigator.clipboard.writeText(text)).then(function () {
            btn.textContent = 'Copied!';
            setTimeout(function () { btn.textContent = defaultLabel; }, 1200);
          }, showFailed);
        } catch (e) {
          showFailed();
        }
      } else {
        showFailed();
      }
    }

    // --- State -----------------------------------------------------------
    var folderFiles = Object.assign(Object.create(null), { 'example.html': defaultInput });
    var outputFiles = Object.create(null);
    var dirHandle = null;
    var currentFolderLabel = '';
    var activeFile = { path: 'example.html', source: 'input' }; // { path: string, source: 'input' | 'output' }
    var taintResults = null;
    var cspResults = null;
    var fetchResults = null;
    var rejectedAssumptions = [];
    var allAssumptions = [];
    // Set when the engine could not complete the walk (parse
    // error, worklist error, Z3 unavailable, or script load
    // failure). Rendered as a banner above the findings so an
    // incomplete run is never mistaken for a clean one.
    var analysisPartial = false;
    var analysisWarnings = [];
    var editorDecorations = [];
    var analysisMode = 'precise';
    var customAccept = null;
    var convertAllRunning = false;
    var convertAllPending = false;
    var settingEditorValue = false;
    var diffMode = false;
    var diffEditor = null;
    var diffModels = null;
    var activeTab = 'taint';
    var activeSeverityFilter = 'all';
    var activeFileOnly = false;
    var activePocOnly = false;
    var showRefutedFlows = false;
    var findingFilterQuery = '';
    var fileFilterQuery = '';
    var contextUrl = '';  // forwarded to the taint-report consumer's PoC builder
    var fetchExternalScripts = false; // opt-in fetch() for external <script src> / ES modules
    var externalScriptsList = [];     // latest trace.htmlResources.scripts summary
    var initTimer = null;

    function setStatusPill(text, cls) {
      var el = document.getElementById('analysisStatus');
      if (!el) return;
      el.textContent = text;
      el.className = 'status-pill' + (cls ? ' ' + cls : '');
    }

    function reportBootstrapError(stage, err) {
      if (initTimer) {
        clearInterval(initTimer);
        initTimer = null;
      }
      var msg = 'Analyzer failed to load (' + stage + ')' +
        (err && err.message ? ': ' + err.message : '');
      console.error('[analyzer]', msg, err || '');
      analysisPartial = true;
      analysisWarnings = [{ severity: 'error', message: msg }];
      setStatusPill('Load failed', 'warn');
      renderTaint();
    }

    // Script load order:
    //   1. analyzer/jsanalyze-z3-browser.js     (Z3 bootstrap)
    //   2. jsanalyze/browser-bundle.js          (globalThis.Jsanalyze)
    //   3. analyzer/jsanalyze-bridge.js         (window.__runAllConsumers)
    function appendScript(src, onload, onerror) {
      var s = document.createElement('script');
      s.src = src;
      if (onload) s.onload = onload;
      s.onerror = function () {
        if (onerror) onerror(new Error('failed to load script ' + src));
        else reportBootstrapError(src);
      };
      document.body.appendChild(s);
    }
    appendScript('jsanalyze-z3-browser.js', function () {
      appendScript('../jsanalyze/browser-bundle.js', function () {
        appendScript('jsanalyze-bridge.js', null, function (e) {
          reportBootstrapError('jsanalyze-bridge.js', e);
        });
      }, function (e) {
        reportBootstrapError('../jsanalyze/browser-bundle.js', e);
      });
    }, function (e) {
      reportBootstrapError('jsanalyze-z3-browser.js', e);
    });

    function langFor(name) {
      if (/\.html?$/i.test(name)) return 'html';
      if (/\.css$/i.test(name)) return 'css';
      return 'javascript';
    }

    function iconFor(name) {
      if (/\.html?$/i.test(name)) return 'H';
      if (/\.m?js$/i.test(name))  return 'J';
      if (/\.css$/i.test(name))   return 'C';
      return '·';
    }

    // --- Folder reader --------------------------------------------------
    async function readFolder(dirHandle, prefix) {
      var files = Object.create(null);
      for await (var entry of dirHandle.values()) {
        var path = prefix ? prefix + '/' + entry.name : entry.name;
        if (entry.kind === 'file' && /\.(html?|m?js|css)$/i.test(entry.name)) {
          files[path] = await (await entry.getFile()).text();
        } else if (entry.kind === 'directory' &&
                   !/^(node_modules|\.git|\.svn|dist|build|converted)$/.test(entry.name)) {
          Object.assign(files, await readFolder(entry, path));
        }
      }
      return files;
    }

    // --- Accept-set presets ---------------------------------------------
    function currentAcceptSet() {
      if (analysisMode === 'custom') return customAccept || [];
      if (typeof globalThis.__buildAcceptSet === 'function') {
        return globalThis.__buildAcceptSet(analysisMode);
      }
      return null;
    }

    // --- File list rendering --------------------------------------------
    //
    // Two sidebar sections:
    //   * Input Files (editable) — the user's source tree.
    //   * Output Files (read-only) — dom-convert's rewrite. One
    //     input HTML can produce its own HTML output PLUS N
    //     extracted `*.inline.N.js` files, so input↔output isn't
    //     a 1:1 mapping. Keeping two lists makes the multi-file
    //     shape visible.
    function findingsForFile(path) {
      if (!taintResults) return 0;
      var n = 0;
      for (var i = 0; i < taintResults.findings.length; i++) {
        if (taintResults.findings[i].file === path) n++;
      }
      return n;
    }

    function renderFileList() {
      renderInputList();
      renderOutputList();
    }

    function matchesFileFilter(path) {
      var q = fileFilterQuery.trim().toLowerCase();
      if (!q) return true;
      return String(path).toLowerCase().indexOf(q) !== -1;
    }

    function appendEmptyHint(container, text) {
      var hint = document.createElement('div');
      hint.className = 'empty-hint';
      hint.textContent = text;
      container.appendChild(hint);
    }

    function renderInputList() {
      var container = document.getElementById('fileList');
      var countEl = document.getElementById('fileCount');
      var allPaths = Object.keys(folderFiles).sort();
      var paths = fileFilterQuery.trim() ? allPaths.filter(matchesFileFilter) : allPaths;
      countEl.textContent = allPaths.length
        ? (fileFilterQuery.trim() ? paths.length + '/' + allPaths.length : String(allPaths.length))
        : '';
      container.textContent = '';
      if (!allPaths.length) {
        appendEmptyHint(container, 'No files');
        return;
      }
      if (!paths.length) {
        appendEmptyHint(container, 'No matching files');
        return;
      }
      paths.forEach(function (path) {
        var el = document.createElement('div');
        el.className = 'file-item' +
          (activeFile && activeFile.path === path && activeFile.source === 'input' ? ' active' : '');
        var icon = document.createElement('span');
        icon.className = 'icon';
        icon.textContent = iconFor(path);
        el.appendChild(icon);
        var name = document.createElement('span');
        name.className = 'name';
        name.textContent = path;
        el.appendChild(name);

        var badge = document.createElement('span');
        badge.className = 'badge';
        var n = findingsForFile(path);
        if (n > 0) {
          badge.classList.add('findings');
          badge.textContent = n + ' issue' + (n === 1 ? '' : 's');
        } else if (/\.(html?|m?js)$/i.test(path)) {
          badge.classList.add('clean');
          badge.textContent = 'clean';
        }
        if (badge.textContent) el.appendChild(badge);

        if (allPaths.length > 1) {
          var delBtn = document.createElement('button');
          delBtn.className = 'del-file';
          delBtn.title = 'Remove ' + path;
          delBtn.setAttribute('aria-label', 'Remove ' + path);
          delBtn.textContent = '\u00d7';
          delBtn.addEventListener('click', function (ev) {
            ev.stopPropagation();
            delete folderFiles[path];
            delete outputFiles[path];
            if (activeFile && activeFile.path === path) {
              if (diffMode) setDiffMode(false);
              var remaining = Object.keys(folderFiles).sort();
              if (remaining.length) selectFile(remaining[0], 'input');
            }
            renderFileList();
            convertAll();
          });
          el.appendChild(delBtn);
        }

        el.addEventListener('click', function () { selectFile(path, 'input'); });
        container.appendChild(el);
      });
    }

    function renderOutputList() {
      var container = document.getElementById('outputList');
      var countEl = document.getElementById('outputCount');
      var allPaths = Object.keys(outputFiles).sort();
      var paths = fileFilterQuery.trim() ? allPaths.filter(matchesFileFilter) : allPaths;
      countEl.textContent = allPaths.length
        ? (fileFilterQuery.trim() ? paths.length + '/' + allPaths.length : String(allPaths.length))
        : '';
      container.textContent = '';
      if (!allPaths.length) {
        appendEmptyHint(container, 'Converted files appear here after analysis');
        return;
      }
      if (!paths.length) {
        appendEmptyHint(container, 'No matching files');
        return;
      }
      paths.forEach(function (path) {
        var el = document.createElement('div');
        el.className = 'file-item' +
          (activeFile && activeFile.path === path && activeFile.source === 'output' ? ' active' : '');
        var icon = document.createElement('span');
        icon.className = 'icon';
        icon.textContent = iconFor(path);
        el.appendChild(icon);
        var name = document.createElement('span');
        name.className = 'name';
        name.textContent = path;
        el.appendChild(name);
        var badge = document.createElement('span');
        badge.className = 'badge generated';
        // A file that exists in both trees was rewritten in
        // place; one that only exists in output is synthetic
        // (extracted from a host HTML's inline <script>).
        badge.textContent = folderFiles[path] != null ? 'converted' : 'generated';
        el.appendChild(badge);
        el.addEventListener('click', function () { selectFile(path, 'output'); });
        container.appendChild(el);
      });
    }

    function canDiffActive() {
      return !!(activeFile &&
        folderFiles[activeFile.path] != null &&
        outputFiles[activeFile.path] != null);
    }

    function disposeDiffModels() {
      if (diffEditor) diffEditor.setModel(null);
      if (diffModels) {
        if (diffModels.original) diffModels.original.dispose();
        if (diffModels.modified) diffModels.modified.dispose();
        diffModels = null;
      }
    }

    function renderDiffEditor() {
      if (!canDiffActive()) {
        setDiffMode(false);
        return;
      }
      var container = document.getElementById('diffEditor');
      if (!container) return;
      if (!diffEditor) {
        diffEditor = monaco.editor.createDiffEditor(container, {
          theme: 'vs-dark',
          readOnly: true,
          automaticLayout: true,
          renderSideBySide: true,
          minimap: { enabled: false },
          fontSize: 13,
          scrollBeyondLastLine: false,
        });
      }
      disposeDiffModels();
      var lang = langFor(activeFile.path);
      var origModel = monaco.editor.createModel(folderFiles[activeFile.path], lang);
      var modModel = monaco.editor.createModel(outputFiles[activeFile.path], lang);
      diffModels = { original: origModel, modified: modModel };
      diffEditor.setModel(diffModels);
    }

    function diffButtonLabel() {
      if (!canDiffActive()) return 'Diff';
      var origLines = String(folderFiles[activeFile.path] || '').split('\n');
      var modLines = String(outputFiles[activeFile.path] || '').split('\n');
      var origSet = Object.create(null);
      for (var i = 0; i < origLines.length; i++) {
        origSet[origLines[i]] = (origSet[origLines[i]] || 0) + 1;
      }
      var changed = 0;
      for (var j = 0; j < modLines.length; j++) {
        var ln = modLines[j];
        if (origSet[ln] > 0) origSet[ln]--;
        else changed++;
      }
      return changed > 0 ? ('Diff (+' + changed + ')') : 'Diff';
    }

    function setDiffMode(on) {
      var want = !!on && canDiffActive();
      diffMode = want;
      var edEl = document.getElementById('editor');
      var diffEl = document.getElementById('diffEditor');
      var diffBtn = document.getElementById('toggleDiffView');
      if (edEl) edEl.style.display = diffMode ? 'none' : '';
      if (diffEl) diffEl.style.display = diffMode ? '' : 'none';
      if (diffBtn) {
        diffBtn.classList.toggle('active', diffMode);
        diffBtn.textContent = diffMode ? 'Exit Diff' : diffButtonLabel();
      }
      if (diffMode) {
        renderDiffEditor();
        document.getElementById('editorFilename').textContent =
          '[diff] ' + activeFile.path + ' (input \u2194 converted)';
      } else {
        disposeDiffModels();
        if (activeFile) {
          document.getElementById('editorFilename').textContent =
            (activeFile.source === 'output' ? '[output] ' : '') + activeFile.path;
        }
        editor.layout();
      }
    }

    function updateConvertedToggle() {
      var btn = document.getElementById('toggleConvertedView');
      var diffBtn = document.getElementById('toggleDiffView');
      var hasDiff = canDiffActive();
      if (diffBtn) {
        diffBtn.style.display = hasDiff ? '' : 'none';
        diffBtn.classList.toggle('active', diffMode && hasDiff);
        diffBtn.textContent = (diffMode && hasDiff) ? 'Exit Diff' : diffButtonLabel();
      }
      if (diffMode) {
        if (hasDiff) renderDiffEditor();
        else setDiffMode(false);
      }
      if (!btn) return;
      if (!activeFile) {
        btn.style.display = 'none';
        return;
      }
      if (activeFile.source === 'input' && outputFiles[activeFile.path] != null) {
        btn.textContent = 'View Converted \u2192';
        btn.style.display = '';
      } else if (activeFile.source === 'output' && folderFiles[activeFile.path] != null) {
        btn.textContent = '\u2190 View Input';
        btn.style.display = '';
      } else {
        btn.style.display = 'none';
      }
    }

    // --- File selection -------------------------------------------------
    //
    // `source` disambiguates the same-named path appearing in
    // both trees. 'input' → editable from folderFiles; 'output'
    // → read-only from outputFiles.
    function selectFile(path, source) {
      source = source || 'input';
      var map = source === 'output' ? outputFiles : folderFiles;
      var content = map[path];
      if (content == null) return;
      if (diffMode) setDiffMode(false);
      activeFile = { path: path, source: source };
      settingEditorValue = true;
      try {
        editor.setValue(content);
      } finally {
        settingEditorValue = false;
      }
      monaco.editor.setModelLanguage(editor.getModel(), langFor(path));
      editor.updateOptions({ readOnly: source === 'output' });
      document.getElementById('editorFilename').textContent =
        (source === 'output' ? '[output] ' : '') + path;
      document.getElementById('downloadCurrent').disabled = source !== 'output';
      updateConvertedToggle();
      renderFileList();
      updateEditorDecorations();
      if (activeFileOnly && taintResults) renderTaint();
    }

    // --- Analysis pipeline ----------------------------------------------
    async function convertAll() {
      if (!folderFiles) return;
      if (convertAllRunning) {
        convertAllPending = true;
        return;
      }
      convertAllRunning = true;
      var t0 = (typeof performance !== 'undefined' && performance.now)
        ? performance.now()
        : Date.now();
      setStatusPill('Analyzing…', 'running');
      try {
        if (globalThis.__runAllConsumers) {
          var opts = {
            accept: currentAcceptSet(),
            contextUrl: contextUrl || undefined,
            fetchExternal: fetchExternalScripts
              ? { baseUrl: contextUrl || undefined }
              : false,
          };
          var all = await globalThis.__runAllConsumers(folderFiles, opts);
          outputFiles         = toNullProtoMap(all.convertedFiles);
          taintResults        = all.taint  || { findings: [], summary: { total: 0 } };
          cspResults          = all.csp    || null;
          fetchResults        = all.fetches || [];
          rejectedAssumptions = all.rejectedAssumptions || [];
          allAssumptions      = all.allAssumptions || [];
          externalScriptsList = all.externalScripts || [];
          analysisPartial     = !!all.partial;
          analysisWarnings    = all.warnings || [];
        } else {
          outputFiles = Object.create(null);
          externalScriptsList = [];
        }
        var elapsedMs = Math.max(0, Math.round(
          ((typeof performance !== 'undefined' && performance.now)
            ? performance.now()
            : Date.now()) - t0
        ));
        var findingCount = taintResults ? taintResults.findings.length : 0;
        var pocReadyCount = 0;
        if (taintResults && Array.isArray(taintResults.findings)) {
          for (var pi = 0; pi < taintResults.findings.length; pi++) {
            var fp = taintResults.findings[pi];
            if (fp && fp.poc && fp.poc.verdict === 'synthesised') pocReadyCount++;
          }
        }
        var refutedCount = taintResults && Array.isArray(taintResults.refuted)
          ? taintResults.refuted.length : 0;
        if (analysisPartial) {
          setStatusPill(
            'Incomplete (' + elapsedMs + 'ms · ' + analysisWarnings.length + ' warning' +
              (analysisWarnings.length === 1 ? '' : 's') + ')',
            'warn'
          );
        } else {
          var statusParts = [
            elapsedMs + 'ms',
            findingCount + ' finding' + (findingCount === 1 ? '' : 's'),
          ];
          if (pocReadyCount > 0) statusParts.push(pocReadyCount + ' PoC');
          if (refutedCount > 0) statusParts.push(refutedCount + ' refuted');
          var fetchedExtCount = 0;
          var failedExtCount = 0;
          for (var ei = 0; ei < externalScriptsList.length; ei++) {
            if (externalScriptsList[ei].status === 'fetched') fetchedExtCount++;
            else if (externalScriptsList[ei].status === 'fetch-failed') failedExtCount++;
          }
          if (fetchedExtCount > 0) statusParts.push(fetchedExtCount + ' ext fetched');
          if (failedExtCount > 0) statusParts.push(failedExtCount + ' ext failed');
          setStatusPill(statusParts.join(' · '), 'ok');
        }
        renderFileList();
        renderTaint();
        renderCsp();
        renderFetch();
        renderRejected();
        updateTabCounts();
        updateEditorDecorations();
        updateConvertedToggle();
        document.getElementById('downloadAll').disabled = !Object.keys(outputFiles).length;

        // Refresh or fall back the active output file after re-analysis.
        if (activeFile && activeFile.source === 'output') {
          if (outputFiles[activeFile.path] == null) {
            if (folderFiles[activeFile.path] != null) {
              selectFile(activeFile.path, 'input');
            } else {
              activeFile = null;
              updateConvertedToggle();
            }
          } else {
            var nextOut = outputFiles[activeFile.path];
            if (editor.getValue() !== nextOut) {
              settingEditorValue = true;
              editor.setValue(nextOut);
              settingEditorValue = false;
            }
            if (diffMode) renderDiff();
          }
        } else if (diffMode && activeFile) {
          renderDiff();
        }
      } finally {
        convertAllRunning = false;
        if (convertAllPending) {
          convertAllPending = false;
          convertAll();
        }
      }
    }

    // --- Tab switching --------------------------------------------------
    function setTab(tab) {
      activeTab = tab;
      var tabs = document.querySelectorAll('.dock-tab');
      for (var i = 0; i < tabs.length; i++) {
        tabs[i].classList.toggle('active', tabs[i].dataset.tab === tab);
      }
      var panels = document.querySelectorAll('.dock-panel');
      for (var j = 0; j < panels.length; j++) {
        panels[j].classList.toggle('active', panels[j].dataset.panel === tab);
      }
    }

    function updateTabCounts() {
      var t = taintResults ? taintResults.findings.length : 0;
      var c = cspResults ? Object.keys(cspResults).filter(function (k) {
        return k !== 'warnings' && !/^report-/.test(k) && Array.isArray(cspResults[k]) && cspResults[k].length;
      }).length : 0;
      var n = fetchResults ? fetchResults.length : 0;
      var r = rejectedAssumptions ? rejectedAssumptions.length : 0;
      document.getElementById('countTaint').textContent = t;
      document.getElementById('countTaint').classList.toggle('high', t > 0);
      document.getElementById('countCsp').textContent = c;
      document.getElementById('countNetwork').textContent = n;
      document.getElementById('countRejected').textContent = r;
      document.getElementById('countRejected').classList.toggle('high', r > 0);
    }

    // --- Assumption chips -----------------------------------------------
    function buildAssumptionChips(assumptions) {
      if (!assumptions || !assumptions.length) return null;
      var accept = currentAcceptSet();
      var acceptSet = accept ? new Set(accept) : null;
      var wrap = document.createElement('div');
      var seen = Object.create(null);
      for (var i = 0; i < assumptions.length; i++) {
        var a = assumptions[i];
        if (seen[a.reason]) continue;
        seen[a.reason] = true;
        var chip = document.createElement('span');
        chip.className = 'assumption-chip severity-' + (a.severity || 'precision');
        if (acceptSet && !acceptSet.has(a.reason)) {
          chip.className += ' rejected';
        }
        chip.textContent = a.reason;
        chip.title = (a.details || '') +
          (a.location && a.location.file
            ? '\n@ ' + a.location.file + ':' + (a.location.line || 0)
            : '') +
          '\nseverity: ' + (a.severity || 'precision');
        wrap.appendChild(chip);
      }
      return wrap;
    }

    // --- Taint panel ----------------------------------------------------
    // Banner for an incomplete analysis. Built from text nodes
    // (warning messages quote source the user supplied, so they
    // must never reach innerHTML).
    function buildPartialBanner() {
      if (!analysisPartial) return null;
      var box = document.createElement('div');
      box.className = 'row';
      box.style.cssText = 'border-left: 3px solid #e67e22; background: #2a2018;';
      var head = document.createElement('div');
      head.className = 'row-head';
      var sev = document.createElement('span');
      sev.className = 'severity high';
      sev.style.background = '#e67e22';
      sev.textContent = 'INCOMPLETE';
      head.appendChild(sev);
      head.appendChild(document.createTextNode(
        ' analysis did not finish — results below are not a clean bill of health'));
      box.appendChild(head);
      for (var i = 0; i < analysisWarnings.length; i++) {
        var w = analysisWarnings[i];
        var line = document.createElement('div');
        line.className = 'row-sub';
        line.textContent = (w.file ? w.file + ': ' : '') + (w.message || '');
        box.appendChild(line);
      }
      return box;
    }

    function buildJsonReport() {
      return {
        generatedAt: new Date().toISOString(),
        mode: analysisMode,
        contextUrl: contextUrl || 'https://example.com/',
        partial: analysisPartial,
        warnings: analysisWarnings,
        summary: taintResults ? taintResults.summary : { total: 0 },
        findings: taintResults ? taintResults.findings : [],
        refuted: taintResults ? (taintResults.refuted || []) : [],
        csp: cspResults,
        cspHeader: cspResults ? formatCspHeader(cspResults) : '',
        fetches: fetchResults || [],
        assumptions: allAssumptions || [],
        rejectedAssumptions: rejectedAssumptions || [],
      };
    }

    function sarifLevelForSeverity(sev) {
      if (sev === 'critical' || sev === 'high') return 'error';
      if (sev === 'medium') return 'warning';
      return 'note';
    }

    function buildSarifReport(report) {
      var src = report || {
        taint: taintResults,
        mode: analysisMode,
        contextUrl: contextUrl || 'https://example.com/',
        partial: analysisPartial,
        warnings: analysisWarnings,
      };
      var findings = (src.taint && src.taint.findings) ? src.taint.findings : [];
      var rulesMap = Object.create(null);
      var rules = [];
      var results = [];

      for (var i = 0; i < findings.length; i++) {
        var f = findings[i];
        var sinkObj = (f.sink && typeof f.sink === 'object') ? f.sink : null;
        var kind = (sinkObj && sinkObj.kind) || f.sinkKind || 'taint';
        var sinkLabel = (sinkObj && sinkObj.prop)
          ? ((sinkObj.targetType ? sinkObj.targetType + '.' : '') + sinkObj.prop)
          : (typeof f.sink === 'string' ? f.sink : kind);
        var ruleId = 'jsanalyze/' + kind;
        var level = sarifLevelForSeverity(f.severity || 'medium');
        if (!rulesMap[ruleId]) {
          rulesMap[ruleId] = true;
          rules.push({
            id: ruleId,
            name: 'TaintFlow_' + kind.replace(/[^a-zA-Z0-9_]/g, '_'),
            shortDescription: {
              text: 'Untrusted data reaches ' + kind + ' sink',
            },
            defaultConfiguration: { level: level },
            properties: {
              tags: ['security', 'dom-xss', kind],
            },
          });
        }

        var sourcesText = (f.sources && f.sources.length) ? f.sources.join(', ') : 'untrusted source';
        var msg = 'Tainted data from ' + sourcesText + ' flows into ' + sinkLabel + '.';
        if (f.poc && f.poc.verdict === 'synthesised') {
          if (f.poc.exploitUrl) {
            msg += ' Exploit URL: ' + f.poc.exploitUrl + '.';
          } else if (f.poc.reproducer) {
            msg += ' Synthesized PoC (' + (f.poc.attempt || kind) + '): ' + f.poc.reproducer;
          }
        }

        var fLoc = f.location || {};
        var startLine = (typeof fLoc.line === 'number' && fLoc.line > 0) ? fLoc.line : 1;
        var startCol = (typeof fLoc.col === 'number' && fLoc.col >= 0) ? (fLoc.col + 1) : 1;
        var artifactUri = f.file || 'index.html';

        var entry = {
          ruleId: ruleId,
          level: level,
          message: { text: msg },
          locations: [{
            physicalLocation: {
              artifactLocation: { uri: artifactUri },
              region: {
                startLine: startLine,
                startColumn: startCol,
              },
            },
          }],
          properties: {
            severity: f.severity || 'medium',
            sinkKind: kind,
            sink: sinkLabel,
            sources: f.sources || [],
            verdict: (f.poc && f.poc.verdict) || null,
            exploitUrl: (f.poc && f.poc.exploitUrl) || null,
            poc: f.poc || null,
          },
        };

        if (f.path && Array.isArray(f.path.steps) && f.path.steps.length > 0) {
          var threadLocations = [];
          for (var si = 0; si < f.path.steps.length; si++) {
            var step = f.path.steps[si];
            if (!step) continue;
            var sLoc = step.location || {};
            var stepLine = (typeof sLoc.line === 'number' && sLoc.line > 0) ? sLoc.line : startLine;
            var stepCol = (typeof sLoc.col === 'number' && sLoc.col >= 0) ? (sLoc.col + 1) : 1;
            var stepTag = step.kind === 'assumption' ? (step.reason || 'assumption') : (step.kind || 'step');
            threadLocations.push({
              location: {
                physicalLocation: {
                  artifactLocation: { uri: sLoc.file || artifactUri },
                  region: { startLine: stepLine, startColumn: stepCol },
                },
                message: {
                  text: '[' + stepTag + '] ' + (step.detail || stepTag),
                },
              },
            });
          }
          if (threadLocations.length > 0) {
            entry.codeFlows = [{
              threadFlows: [{ locations: threadLocations }],
            }];
          }
        }

        results.push(entry);
      }

      return {
        $schema: 'https://json.schemastore.org/sarif-2.1.0.json',
        version: '2.1.0',
        runs: [{
          tool: {
            driver: {
              name: 'jsanalyze',
              informationUri: 'https://github.com/NDevTK/sanitizer',
              rules: rules,
            },
          },
          invocations: [{
            executionSuccessful: !src.partial,
            properties: {
              mode: src.mode || 'precise',
              contextUrl: src.contextUrl || 'https://example.com/',
              warnings: src.warnings || [],
            },
          }],
          results: results,
        }],
      };
    }

    function createExportJsonButton() {
      const btn = document.createElement('button');
      btn.className = 'copy-exploit';
      btn.textContent = 'Export JSON';
      btn.title = 'Download the full taint, PoC, CSP, network, and assumption report as JSON';
      btn.addEventListener('click', function (ev) {
        ev.stopPropagation();
        downloadFile(
          'jsanalyze-report.json',
          JSON.stringify(buildJsonReport(), null, 2),
          'application/json'
        );
      });
      return btn;
    }

    function createExportSarifButton() {
      const btn = document.createElement('button');
      btn.className = 'copy-exploit';
      btn.textContent = 'Export SARIF';
      btn.title = 'Download findings and provenance traces as OASIS SARIF 2.1.0 (compatible with GitHub Code Scanning and IDE SARIF viewers)';
      btn.addEventListener('click', function (ev) {
        ev.stopPropagation();
        downloadFile(
          'jsanalyze-report.sarif',
          JSON.stringify(buildSarifReport(), null, 2),
          'application/sarif+json'
        );
      });
      return btn;
    }

    function setEmptyPanelMessage(container, text) {
      container.replaceChildren();
      var hint = document.createElement('div');
      hint.className = 'empty-hint';
      hint.style.cssText = 'padding: 0.8rem 0.9rem; color: #555; font-style: italic;';
      hint.textContent = text;
      container.appendChild(hint);
    }

    function buildRefutedBox(refutedList) {
      var box = document.createElement('div');
      box.className = 'refuted-box';
      var title = document.createElement('div');
      title.className = 'refuted-box-head';
      title.textContent = 'Z3 proved ' + refutedList.length + ' path' +
        (refutedList.length === 1 ? '' : 's') +
        ' mathematically infeasible (dead branch — zero false positives reported):';
      box.appendChild(title);
      for (var ri = 0; ri < refutedList.length; ri++) {
        (function (rf) {
          var row = document.createElement('div');
          row.className = 'refuted-row';
          var head = document.createElement('div');
          head.className = 'row-head';
          var badge = document.createElement('span');
          badge.className = 'verdict infeasible';
          badge.textContent = 'refuted';
          head.appendChild(badge);
          var srcText = (rf.sources && rf.sources.length) ? rf.sources.join(', ') : 'tainted input';
          var sinkText = (rf.sink && rf.sink.prop) ? rf.sink.prop : 'sink';
          if (rf.sink && rf.sink.elementTag) sinkText += ' on <' + rf.sink.elementTag + '>';
          var flowSpan = document.createElement('span');
          flowSpan.textContent = srcText + ' \u2192 ' + sinkText;
          head.appendChild(flowSpan);
          if (rf.file) {
            var rLoc = document.createElement('span');
            rLoc.className = 'row-loc';
            rLoc.textContent = rf.file +
              (rf.location && rf.location.line ? ':' + rf.location.line : '');
            head.appendChild(rLoc);
          }
          row.appendChild(head);
          if (rf.conditions && rf.conditions.length) {
            var rCond = document.createElement('div');
            rCond.className = 'row-sub';
            rCond.textContent = 'unsat condition: ' + rf.conditions.join(' && ');
            row.appendChild(rCond);
          }
          row.addEventListener('click', function () {
            if (rf.file && hasOwn(folderFiles, rf.file)) {
              selectFile(rf.file, 'input');
              if (rf.location && rf.location.line) {
                editor.revealLineInCenter(rf.location.line);
              }
            }
          });
          box.appendChild(row);
        })(refutedList[ri]);
      }
      return box;
    }

    function renderTaint() {
      var container = document.getElementById('panelTaint');
      var banner = buildPartialBanner();
      var refutedList = (taintResults && Array.isArray(taintResults.refuted))
        ? taintResults.refuted
        : [];
      if (!refutedList.length) showRefutedFlows = false;
      if (!taintResults || !taintResults.findings.length) {
        container.replaceChildren();
        if (banner) {
          container.appendChild(banner);
        }
        if (taintResults || banner) {
          var emptyBar = document.createElement('div');
          emptyBar.className = 'panel-toolbar';
          if (refutedList.length > 0) {
            var refEmptyBtn = document.createElement('button');
            refEmptyBtn.className = 'filter-pill refuted-pill' + (showRefutedFlows ? ' active' : '');
            refEmptyBtn.textContent = refutedList.length + ' refuted by Z3';
            refEmptyBtn.title = 'Toggle unreachable dead-branch flows proved infeasible by Z3';
            refEmptyBtn.addEventListener('click', function () {
              showRefutedFlows = !showRefutedFlows;
              renderTaint();
            });
            emptyBar.appendChild(refEmptyBtn);
          }
          var sp0 = document.createElement('span');
          sp0.className = 'spacer';
          emptyBar.appendChild(sp0);
          emptyBar.appendChild(createExportJsonButton());
          emptyBar.appendChild(createExportSarifButton());
          container.appendChild(emptyBar);
          if (showRefutedFlows && refutedList.length > 0) {
            container.appendChild(buildRefutedBox(refutedList));
          }
        }
        if (!banner) {
          var hint = document.createElement('div');
          hint.className = 'empty-hint';
          hint.style.cssText = 'padding: 0.8rem 0.9rem; color: #555; font-style: italic;';
          hint.textContent = 'No security issues found';
          container.appendChild(hint);
        }
        return;
      }
      var allFindings = taintResults.findings;
      if (allFindings.length <= 1) findingFilterQuery = '';
      var prevActive = document.activeElement;
      var restoreSearchFocus = !!(prevActive && prevActive.className === 'finding-search');
      var prevSelStart = restoreSearchFocus ? prevActive.selectionStart : null;
      var prevSelEnd = restoreSearchFocus ? prevActive.selectionEnd : null;

      container.replaceChildren();
      if (banner) container.appendChild(banner);

      var sevCounts = Object.assign(Object.create(null), { critical: 0, high: 0, medium: 0, low: 0 });
      var pocReadyCount = 0;
      for (var ci = 0; ci < allFindings.length; ci++) {
        var cs = allFindings[ci].severity || 'medium';
        if (hasOwn(sevCounts, cs)) sevCounts[cs]++;
        if (allFindings[ci].poc && allFindings[ci].poc.verdict === 'synthesised') {
          pocReadyCount++;
        }
      }
      if (activeSeverityFilter !== 'all' && !sevCounts[activeSeverityFilter]) {
        activeSeverityFilter = 'all';
      }
      if (pocReadyCount === 0 || pocReadyCount === allFindings.length) {
        activePocOnly = false;
      }

      // Panel toolbar: severity / PoC-ready / file / Z3-refuted filters + Export JSON / SARIF.
      var bar = document.createElement('div');
      bar.className = 'panel-toolbar';
      if (allFindings.length > 1) {
        var levels = [
          { key: 'all', label: 'All (' + allFindings.length + ')' },
          { key: 'critical', label: 'Critical (' + sevCounts.critical + ')' },
          { key: 'high', label: 'High (' + sevCounts.high + ')' },
          { key: 'medium', label: 'Medium (' + sevCounts.medium + ')' },
          { key: 'low', label: 'Low (' + sevCounts.low + ')' },
        ];
        levels.forEach(function (lv) {
          if (lv.key !== 'all' && !sevCounts[lv.key]) return;
          const btn = document.createElement('button');
          btn.className = 'filter-pill' +
            (lv.key !== 'all' ? ' sev-' + lv.key : '') +
            (activeSeverityFilter === lv.key ? ' active' : '');
          btn.textContent = lv.label;
          btn.addEventListener('click', function () {
            activeSeverityFilter = lv.key;
            renderTaint();
          });
          bar.appendChild(btn);
        });
      }
      if (pocReadyCount > 0 && pocReadyCount < allFindings.length) {
        var pocBtn = document.createElement('button');
        pocBtn.className = 'filter-pill poc-ready' + (activePocOnly ? ' active' : '');
        pocBtn.textContent = 'PoC Ready (' + pocReadyCount + ')';
        pocBtn.title = 'Show only findings with a Z3-verified exploit PoC';
        pocBtn.addEventListener('click', function () {
          activePocOnly = !activePocOnly;
          renderTaint();
        });
        bar.appendChild(pocBtn);
      }
      var uniqueFiles = Object.create(null);
      var uniqueFileCount = 0;
      for (var fi = 0; fi < allFindings.length; fi++) {
        var fn = allFindings[fi].file || '';
        if (fn && !uniqueFiles[fn]) {
          uniqueFiles[fn] = true;
          uniqueFileCount++;
        }
      }
      if (uniqueFileCount <= 1) activeFileOnly = false;
      if (uniqueFileCount > 1 && activeFile && activeFile.path) {
        var fileBtn = document.createElement('button');
        fileBtn.className = 'filter-pill' + (activeFileOnly ? ' active' : '');
        fileBtn.textContent = 'This file';
        fileBtn.title = 'Show only findings in ' + activeFile.path;
        fileBtn.addEventListener('click', function () {
          activeFileOnly = !activeFileOnly;
          renderTaint();
        });
        bar.appendChild(fileBtn);
      }
      if (refutedList.length > 0) {
        var refBtn = document.createElement('button');
        refBtn.className = 'filter-pill refuted-pill' + (showRefutedFlows ? ' active' : '');
        refBtn.textContent = refutedList.length + ' refuted by Z3';
        refBtn.title = 'Toggle unreachable dead-branch flows proved infeasible by Z3';
        refBtn.addEventListener('click', function () {
          showRefutedFlows = !showRefutedFlows;
          renderTaint();
        });
        bar.appendChild(refBtn);
      }
      var barSpacer = document.createElement('span');
      barSpacer.className = 'spacer';
      bar.appendChild(barSpacer);
      var findingSearchEl = null;
      if (allFindings.length > 1) {
        findingSearchEl = document.createElement('input');
        findingSearchEl.type = 'search';
        findingSearchEl.className = 'finding-search';
        findingSearchEl.placeholder = 'Filter findings…';
        findingSearchEl.setAttribute('aria-label', 'Filter findings');
        findingSearchEl.value = findingFilterQuery;
        findingSearchEl.addEventListener('input', function () {
          findingFilterQuery = findingSearchEl.value || '';
          renderTaint();
        });
        bar.appendChild(findingSearchEl);
      }
      bar.appendChild(createExportJsonButton());
      bar.appendChild(createExportSarifButton());
      container.appendChild(bar);
      if (restoreSearchFocus && findingSearchEl) {
        findingSearchEl.focus();
        if (prevSelStart != null && prevSelEnd != null) {
          findingSearchEl.setSelectionRange(prevSelStart, prevSelEnd);
        }
      }
      if (showRefutedFlows && refutedList.length > 0) {
        container.appendChild(buildRefutedBox(refutedList));
      }

      var fQuery = findingFilterQuery.trim().toLowerCase();
      var f = allFindings.filter(function (item) {
        if (activeSeverityFilter !== 'all' && (item.severity || 'medium') !== activeSeverityFilter) {
          return false;
        }
        if (activePocOnly && !(item.poc && item.poc.verdict === 'synthesised')) {
          return false;
        }
        if (activeFileOnly && activeFile && activeFile.path && item.file !== activeFile.path) {
          return false;
        }
        if (fQuery) {
          var hay = [
            item.file || '',
            (item.sources || []).join(' '),
            item.sink ? (item.sink.prop || '') + ' ' + (item.sink.kind || '') + ' ' + (item.sink.elementTag || '') : '',
            item.poc ? (item.poc.verdict || '') + ' ' + (item.poc.attempt || '') + ' ' + (item.poc.payload || '') : '',
          ].join(' ').toLowerCase();
          if (hay.indexOf(fQuery) === -1) return false;
        }
        return true;
      });
      if (!f.length) {
        var noMatch = document.createElement('div');
        noMatch.className = 'empty-hint';
        noMatch.style.cssText = 'padding: 0.8rem 0.9rem; color: #555; font-style: italic;';
        noMatch.textContent = 'No findings match the current filter';
        container.appendChild(noMatch);
        return;
      }
      for (var i = 0; i < f.length; i++) {
        var finding = f[i];
        var el = document.createElement('div');
        el.className = 'row';

        var head = document.createElement('div');
        head.className = 'row-head';

        var sev = document.createElement('span');
        sev.className = 'severity ' + finding.severity;
        sev.textContent = finding.severity.toUpperCase();
        head.appendChild(sev);

        // Build the flow summary from text nodes only — never
        // innerHTML a sink's elementTag (which arrives as a raw
        // string like "iframe") or we'll render it as a real
        // element in our own UI. That was a self-XSS in an
        // earlier revision.
        var srcSpan = document.createElement('span');
        srcSpan.textContent = finding.sources.join(', ');
        head.appendChild(srcSpan);
        var arrow = document.createElement('span');
        arrow.className = 'flow-arrow';
        arrow.textContent = ' \u2192 ';  // right arrow
        head.appendChild(arrow);
        var sinkSpan = document.createElement('span');
        var sinkText = (finding.sink.prop || finding.sink.kind || '(unknown)') +
          (finding.sink.elementTag ? ' on <' + finding.sink.elementTag + '>' : '');
        sinkSpan.textContent = sinkText;
        head.appendChild(sinkSpan);

        if (finding.poc && finding.poc.verdict) {
          var v = document.createElement('span');
          v.className = 'verdict ' + finding.poc.verdict;
          v.textContent = finding.poc.verdict;
          head.appendChild(v);
        }

        if (finding.file) {
          var loc = document.createElement('span');
          loc.className = 'row-loc';
          loc.textContent = finding.file +
            (finding.location && finding.location.line ? ':' + finding.location.line : '');
          head.appendChild(loc);
        }

        el.appendChild(head);

        var hasRepro = !!(finding.poc && finding.poc.payload != null && finding.poc.reproducer);
        var traceSteps = (finding.path && Array.isArray(finding.path.steps) && finding.path.steps.length)
          ? finding.path.steps
          : null;
        var actionsBar = null;
        var reproPreEl = null;

        if (finding.poc && finding.poc.payload != null) {
          // Payload (the value that arrives at the sink).
          var p = document.createElement('div');
          p.className = 'row-payload';
          var lbl = document.createElement('span');
          lbl.className = 'row-payload-label';
          lbl.textContent = 'payload' +
            (finding.poc.attempt ? ' (' + finding.poc.attempt + ')' : '');
          p.appendChild(lbl);
          p.appendChild(document.createTextNode(finding.poc.payload));
          el.appendChild(p);

          // Reproducer actions: Copy + Show toggle.
          if (hasRepro) {
            const reproText = finding.poc.reproducer;
            actionsBar = document.createElement('div');
            actionsBar.className = 'reproducer-actions';
            const copyBtn = document.createElement('button');
            copyBtn.className = 'copy-exploit';
            copyBtn.textContent = 'Copy PoC';
            copyBtn.title = 'Copy a runnable JavaScript reproducer to the clipboard';
            const reproPre = document.createElement('pre');
            reproPre.className = 'reproducer-pre';
            reproPre.textContent = reproText;
            reproPreEl = reproPre;
            const showBtn = document.createElement('button');
            showBtn.className = 'show-reproducer';
            showBtn.textContent = 'Show PoC';
            showBtn.addEventListener('click', function (ev) {
              ev.stopPropagation();
              const visible = reproPre.classList.toggle('visible');
              showBtn.textContent = visible ? 'Hide PoC' : 'Show PoC';
            });
            copyBtn.addEventListener('click', function (ev) {
              ev.stopPropagation();
              copyTextToClipboard(reproText, copyBtn, 'Copy PoC');
            });
            actionsBar.appendChild(copyBtn);
            actionsBar.appendChild(showBtn);
            if (finding.poc.exploitUrl) {
              const exploitUrl = finding.poc.exploitUrl;
              const copyUrlBtn = document.createElement('button');
              copyUrlBtn.className = 'show-reproducer';
              copyUrlBtn.textContent = 'Copy Exploit URL';
              copyUrlBtn.title = 'Copy direct exploit URL: ' + exploitUrl;
              copyUrlBtn.addEventListener('click', function (ev) {
                ev.stopPropagation();
                copyTextToClipboard(exploitUrl, copyUrlBtn, 'Copy Exploit URL');
              });
              actionsBar.appendChild(copyUrlBtn);
            }
          }
        }

        if (traceSteps) {
          if (!actionsBar) {
            actionsBar = document.createElement('div');
            actionsBar.className = 'reproducer-actions';
          }
          const traceBox = document.createElement('div');
          traceBox.className = 'trace-box';
          for (var si = 0; si < traceSteps.length; si++) {
            const st = traceSteps[si];
            const stepRow = document.createElement('div');
            stepRow.className = 'trace-step';
            const kindBadge = document.createElement('span');
            kindBadge.className = 'trace-kind' +
              (st.kind === 'source' ? ' source' : st.kind === 'sink' ? ' sink' : '');
            kindBadge.textContent = st.kind === 'assumption'
              ? (st.reason || 'step')
              : (st.kind || 'step');
            stepRow.appendChild(kindBadge);
            const detailSpan = document.createElement('span');
            detailSpan.className = 'trace-detail';
            detailSpan.textContent = st.detail || '';
            stepRow.appendChild(detailSpan);
            if (st.location && st.location.file) {
              const stepLoc = document.createElement('span');
              stepLoc.className = 'row-loc';
              stepLoc.textContent = st.location.file +
                (st.location.line ? ':' + st.location.line : '');
              stepRow.appendChild(stepLoc);
            }
            stepRow.addEventListener('click', function (ev) {
              ev.stopPropagation();
              if (st.location && st.location.file && hasOwn(folderFiles, st.location.file)) {
                selectFile(st.location.file, 'input');
                if (st.location.line) {
                  editor.revealLineInCenter(st.location.line);
                }
              }
            });
            traceBox.appendChild(stepRow);
          }
          const traceLabel = 'Show Trace (' + traceSteps.length + ')';
          const traceBtn = document.createElement('button');
          traceBtn.className = 'show-reproducer';
          traceBtn.textContent = traceLabel;
          traceBtn.title = 'Inspect source-to-sink provenance steps';
          traceBtn.addEventListener('click', function (ev) {
            ev.stopPropagation();
            const visible = traceBox.classList.toggle('visible');
            traceBtn.textContent = visible ? 'Hide Trace' : traceLabel;
          });
          actionsBar.appendChild(traceBtn);
          el.appendChild(actionsBar);
          if (reproPreEl) el.appendChild(reproPreEl);
          el.appendChild(traceBox);
        } else if (actionsBar) {
          el.appendChild(actionsBar);
          if (reproPreEl) el.appendChild(reproPreEl);
        }

        if (finding.poc && finding.poc.payload != null) {
          // Bindings — per-source values Z3 chose. Only shown
          // when they differ from the payload (i.e. the source
          // transformed into the payload through some path).
          if (finding.poc.bindings) {
            var keys = Object.keys(finding.poc.bindings);
            var sameAsPayload = keys.length === 1 &&
              finding.poc.bindings[keys[0]] === finding.poc.payload;
            if (keys.length > 0 && !sameAsPayload) {
              var b = document.createElement('div');
              b.className = 'row-sub';
              var parts = keys.map(function (k) {
                return k + ' = ' + JSON.stringify(finding.poc.bindings[k]);
              });
              b.textContent = 'attacker sets: ' + parts.join(', ');
              el.appendChild(b);
            }
          }

          // Prerequisites — inputs a DIFFERENT handler has to
          // receive before this sink is reachable at all. Worth
          // its own line: without it the finding reads as
          // directly reachable when it is really behind a
          // cross-handler state machine.
          const prereqs = finding.poc.prerequisites || [];
          for (var pi = 0; pi < prereqs.length; pi++) {
            var pr = prereqs[pi];
            var prEl = document.createElement('div');
            prEl.className = 'row-sub';
            var where = pr.handlerContext && pr.handlerContext.event
              ? ' the ' + pr.handlerContext.event + ' handler'
              : ' another handler';
            prEl.textContent = 'first,' + where + ' must receive ' +
              pr.label + ' = ' + JSON.stringify(pr.value);
            el.appendChild(prEl);
          }
        } else if (finding.poc && finding.poc.note) {
          var note = document.createElement('div');
          note.className = 'row-sub';
          note.textContent = finding.poc.note;
          el.appendChild(note);
        }

        if (finding.conditions && finding.conditions.length) {
          var cond = document.createElement('div');
          cond.className = 'row-sub';
          cond.textContent = 'when ' + finding.conditions.join(' && ');
          el.appendChild(cond);
        }

        var chips = buildAssumptionChips(finding.assumptions);
        if (chips) el.appendChild(chips);

        (function (fi) {
          el.addEventListener('click', function () {
            if (fi.file && hasOwn(folderFiles, fi.file)) {
              selectFile(fi.file, 'input');
              if (fi.location && fi.location.line) {
                editor.revealLineInCenter(fi.location.line);
              }
            }
          });
        })(finding);
        container.appendChild(el);
      }
    }

    // --- CSP panel ------------------------------------------------------
    function formatCspHeader(policy) {
      if (globalThis.Jsanalyze &&
          globalThis.Jsanalyze.consumers &&
          globalThis.Jsanalyze.consumers.cspDerive &&
          typeof globalThis.Jsanalyze.consumers.cspDerive.format === 'function') {
        return globalThis.Jsanalyze.consumers.cspDerive.format(policy);
      }
      var dirs = ['default-src','script-src','style-src','img-src','connect-src','frame-src','worker-src','font-src','media-src','object-src','manifest-src','base-uri','form-action','frame-ancestors','trusted-types','require-trusted-types-for'];
      var seenDirs = Object.create(null);
      dirs.forEach(function (d) { seenDirs[d] = true; });
      if (policy && typeof policy === 'object') {
        Object.keys(policy).forEach(function (k) {
          if (!seenDirs[k] && Array.isArray(policy[k]) && k !== 'warnings') dirs.push(k);
        });
      }
      var out = [];
      dirs.forEach(function (d) {
        if (policy && Array.isArray(policy[d]) && policy[d].length) {
          out.push(d + ' ' + policy[d].join(' '));
        }
      });
      return out.join('; ');
    }

    // Directives disallowed in <meta http-equiv="Content-Security-Policy">
    // per CSP3 §4.1.2 (browsers ignore them and log console errors).
    var META_UNSUPPORTED_CSP_DIRECTIVES = Object.assign(Object.create(null), {
      'frame-ancestors': true,
      'report-uri': true,
      'sandbox': true,
    });

    function formatCspMetaContent(headerStr) {
      if (!headerStr) return '';
      return String(headerStr)
        .split(';')
        .map(function (part) { return part.trim(); })
        .filter(function (part) {
          if (!part) return false;
          var name = part.split(/\s+/)[0].toLowerCase();
          return !META_UNSUPPORTED_CSP_DIRECTIVES[name];
        })
        .join('; ');
    }

    function renderCsp() {
      var container = document.getElementById('panelCsp');
      if (!cspResults) {
        setEmptyPanelMessage(container, 'CSP derivation pending');
        return;
      }
      container.replaceChildren();
      var headerStr = formatCspHeader(cspResults);
      if (headerStr) {
        var bar = document.createElement('div');
        bar.className = 'panel-toolbar';
        var label = document.createElement('span');
        label.className = 'row-sub';
        label.style.marginTop = '0';
        label.textContent = 'Content-Security-Policy header';
        bar.appendChild(label);
        var sp = document.createElement('span');
        sp.className = 'spacer';
        bar.appendChild(sp);
        const copyCspBtn = document.createElement('button');
        copyCspBtn.className = 'copy-exploit';
        copyCspBtn.textContent = 'Copy CSP Header';
        copyCspBtn.addEventListener('click', function () {
          copyTextToClipboard(headerStr, copyCspBtn, 'Copy CSP Header');
        });
        bar.appendChild(copyCspBtn);
        var metaHeaderStr = formatCspMetaContent(headerStr);
        if (metaHeaderStr) {
          const metaTag = '<meta http-equiv="Content-Security-Policy" content="' +
            metaHeaderStr.replace(/&/g, '&amp;').replace(/"/g, '&quot;') + '">';
          const copyMetaBtn = document.createElement('button');
          copyMetaBtn.className = 'copy-exploit';
          copyMetaBtn.textContent = 'Copy <meta> Tag';
          copyMetaBtn.title = 'Copy HTML <meta http-equiv="Content-Security-Policy"> tag (excludes frame-ancestors, report-uri, sandbox)';
          copyMetaBtn.addEventListener('click', function () {
            copyTextToClipboard(metaTag, copyMetaBtn, 'Copy <meta> Tag');
          });
          bar.appendChild(copyMetaBtn);
        }
        container.appendChild(bar);
      }
      var directives = ['default-src','script-src','style-src','img-src','connect-src','frame-src','worker-src','font-src','media-src','object-src','manifest-src','base-uri','form-action','frame-ancestors','trusted-types','require-trusted-types-for'];
      var seenDirectives = Object.create(null);
      directives.forEach(function (d) { seenDirectives[d] = true; });
      Object.keys(cspResults).forEach(function (k) {
        if (!seenDirectives[k] && Array.isArray(cspResults[k]) && k !== 'warnings') directives.push(k);
      });
      var hasAny = false;
      directives.forEach(function (d) {
        var vals = cspResults[d];
        if (!vals || !vals.length) return;
        hasAny = true;
        var el = document.createElement('div');
        el.className = 'row';
        var dir = document.createElement('div');
        dir.className = 'csp-dir';
        dir.textContent = d;
        el.appendChild(dir);
        var val = document.createElement('div');
        val.className = 'csp-val';
        val.textContent = vals.join(' ');
        el.appendChild(val);
        container.appendChild(el);
      });
      if (cspResults['report-unsafe-inline']) {
        var w = document.createElement('div');
        w.className = 'row';
        var ww = document.createElement('div');
        ww.className = 'csp-warn';
        ww.textContent = "! 'unsafe-inline' required: bundle uses innerHTML / inline handlers the analyser couldn't otherwise justify";
        w.appendChild(ww);
        container.appendChild(w);
        hasAny = true;
      }
      if (cspResults['report-unsafe-eval']) {
        var w2 = document.createElement('div');
        w2.className = 'row';
        var ww2 = document.createElement('div');
        ww2.className = 'csp-warn';
        ww2.textContent = "! 'unsafe-eval' required: bundle calls eval / new Function / setTimeout(string)";
        w2.appendChild(ww2);
        container.appendChild(w2);
        hasAny = true;
      }
      if (!hasAny) {
        setEmptyPanelMessage(container, 'No directives derived');
      }
    }

    // --- Fetch panel ----------------------------------------------------
    function shellSingleQuote(str) {
      return "'" + String(str).replace(/'/g, "'\\''") + "'";
    }

    function collectConcreteUrls(val, out, seen) {
      if (!val || typeof val !== 'object') return;
      var stack = [val];
      while (stack.length) {
        var cur = stack.pop();
        if (!cur || typeof cur !== 'object') continue;
        if (cur.kind === 'concrete' && typeof cur.value === 'string') {
          if (!seen[cur.value]) { seen[cur.value] = true; out.push(cur.value); }
        } else if (cur.kind === 'oneOf' && Array.isArray(cur.values)) {
          for (var i = 0; i < cur.values.length; i++) {
            var s = cur.values[i];
            if (typeof s === 'string' && !seen[s]) { seen[s] = true; out.push(s); }
          }
        } else if (cur.kind === 'disjunct' && Array.isArray(cur.variants)) {
          for (var vi = cur.variants.length - 1; vi >= 0; vi--) stack.push(cur.variants[vi]);
        }
      }
    }

    function buildCurlCommand(req) {
      if (!req) return null;
      if (req.api === 'WebSocket' || req.api === 'WebTransport') return null;
      var urls = [];
      var seenUrls = Object.create(null);
      if (req.url) {
        seenUrls[req.url] = true;
        urls.push(req.url);
      } else if (req.urlValue) {
        collectConcreteUrls(req.urlValue, urls, seenUrls);
      }
      if (!urls.length) return null;
      var rawMethods = String(req.method || 'GET').split(/\s*\|\s*/);
      var methods = [];
      var seenMethods = Object.create(null);
      for (var mi = 0; mi < rawMethods.length; mi++) {
        var mClean = rawMethods[mi].trim().toUpperCase();
        if (!mClean || mClean === '<DYNAMIC>') continue;
        if (!seenMethods[mClean]) { seenMethods[mClean] = true; methods.push(mClean); }
      }
      if (!methods.length) methods.push('');
      var tailParts = [];
      if (req.headers && typeof req.headers === 'object') {
        var hKeys = Object.keys(req.headers);
        for (var hi = 0; hi < hKeys.length; hi++) {
          var hk = hKeys[hi];
          tailParts.push('-H', shellSingleQuote(hk + ': ' + req.headers[hk]));
        }
      }
      if (req.body != null) {
        tailParts.push('--data-raw', shellSingleQuote(req.body));
      } else if (req.bodyFields && typeof req.bodyFields === 'object') {
        var fKeys = Object.keys(req.bodyFields);
        for (var fi = 0; fi < fKeys.length; fi++) {
          var fk = fKeys[fi];
          // Use --form-string (never -F) so values starting with @ or < cannot
          // trigger local file reads in curl.
          tailParts.push('--form-string', shellSingleQuote(fk + '=' + req.bodyFields[fk]));
        }
      }
      var cmds = [];
      for (var mIdx = 0; mIdx < methods.length; mIdx++) {
        var mCur = methods[mIdx];
        var parts = ['curl'];
        if (mCur && mCur !== 'GET') {
          parts.push('-X', /^[A-Z0-9_-]+$/.test(mCur) ? mCur : shellSingleQuote(mCur));
        }
        for (var ti = 0; ti < tailParts.length; ti++) parts.push(tailParts[ti]);
        for (var ui = 0; ui < urls.length; ui++) {
          // Always emit `--` before the URL so a leading `-` cannot be parsed as a curl flag.
          cmds.push(parts.concat(['--', shellSingleQuote(urls[ui])]).join(' '));
        }
      }
      return cmds.join('\n');
    }

    function renderFetch() {
      var container = document.getElementById('panelNetwork');
      container.textContent = '';
      if (!fetchResults || !fetchResults.length) {
        var emptyHint = document.createElement('div');
        emptyHint.className = 'empty-hint';
        emptyHint.style.cssText = 'padding: 0.8rem 0.9rem; color: #555; font-style: italic;';
        emptyHint.textContent = 'No network calls discovered';
        container.appendChild(emptyHint);
        return;
      }
      fetchResults.forEach(function (s) {
        var el = document.createElement('div');
        el.className = 'row';
        var head = document.createElement('div');
        head.className = 'row-head';

        var api = document.createElement('span');
        api.className = 'fetch-api';
        api.textContent = s.api;
        head.appendChild(api);

        if (s.method) {
          var m = document.createElement('span');
          m.className = 'fetch-method';
          m.textContent = s.method;
          head.appendChild(m);
        }

        var url = document.createElement('span');
        url.className = 'fetch-url' + (s.urlLabels && s.urlLabels.length ? ' tainted' : '');
        url.textContent = s.url || s.urlPattern || '<dynamic url>';
        head.appendChild(url);

        var curlCmd = buildCurlCommand(s);
        if (curlCmd) {
          (function (cmd) {
            var cBtn = document.createElement('button');
            cBtn.className = 'copy-exploit';
            cBtn.textContent = 'Copy cURL';
            cBtn.title = 'Copy this discovered request as a cURL command';
            cBtn.addEventListener('click', function (ev) {
              ev.stopPropagation();
              copyTextToClipboard(cmd, cBtn, 'Copy cURL');
            });
            head.appendChild(cBtn);
          })(curlCmd);
        }

        var loc = s.site || null;
        if (loc && loc.file) {
          var ls = document.createElement('span');
          ls.className = 'row-loc';
          ls.textContent = loc.file + (loc.line ? ':' + loc.line : '');
          head.appendChild(ls);
        }

        el.appendChild(head);

        if (s.queryKeys && s.queryKeys.length) {
          var qEl = document.createElement('div');
          qEl.className = 'fetch-meta';
          qEl.textContent = 'query: ' + s.queryKeys.join(', ');
          el.appendChild(qEl);
        }
        if (s.headers && Object.keys(s.headers).length) {
          var hEl = document.createElement('div');
          hEl.className = 'fetch-meta';
          var hPairs = Object.keys(s.headers).map(function (hk) {
            return hk + ': ' + s.headers[hk];
          });
          hEl.textContent = 'headers: ' + hPairs.join(' | ');
          el.appendChild(hEl);
        }
        if (s.body != null) {
          var bEl = document.createElement('div');
          bEl.className = 'fetch-meta';
          bEl.textContent = 'body: ' + s.body;
          el.appendChild(bEl);
        }
        if (s.bodyFields && Object.keys(s.bodyFields).length) {
          var fEl = document.createElement('div');
          fEl.className = 'fetch-meta';
          var fPairs = Object.keys(s.bodyFields).map(function (fk) {
            return fk + '=' + s.bodyFields[fk];
          });
          fEl.textContent = (s.body == null ? 'form: ' : 'fields: ') + fPairs.join(' | ');
          el.appendChild(fEl);
        }

        if (loc && loc.file) {
          (function (lc) {
            el.addEventListener('click', function () {
              if (hasOwn(folderFiles, lc.file)) {
                selectFile(lc.file, 'input');
                if (lc.line) editor.revealLineInCenter(lc.line);
              }
            });
          })(loc);
        }

        container.appendChild(el);
      });
    }

    // --- Rejected assumptions panel -------------------------------------
    function renderRejected() {
      var container = document.getElementById('panelRejected');
      if (!rejectedAssumptions || !rejectedAssumptions.length) {
        setEmptyPanelMessage(container, 'None — the accept set covered every raised assumption');
        return;
      }
      container.replaceChildren();
      for (var i = 0; i < rejectedAssumptions.length; i++) {
        var a = rejectedAssumptions[i];
        var el = document.createElement('div');
        el.className = 'row';
        var head = document.createElement('div');
        head.className = 'row-head';
        var r = document.createElement('span');
        r.className = 'rejected-reason';
        r.textContent = a.reason;
        head.appendChild(r);
        var sev = document.createElement('span');
        sev.className = 'severity ' + (a.severity === 'soundness' ? 'high' : 'medium');
        sev.textContent = a.severity || 'precision';
        head.appendChild(sev);
        if (a.location && a.location.file) {
          var ls = document.createElement('span');
          ls.className = 'row-loc';
          ls.textContent = a.location.file + (a.location.line ? ':' + a.location.line : '');
          head.appendChild(ls);
        }
        el.appendChild(head);
        if (a.details) {
          var d = document.createElement('div');
          d.className = 'row-sub';
          d.textContent = a.details;
          el.appendChild(d);
        }
        (function (ai) {
          el.addEventListener('click', function () {
            if (ai.location && ai.location.file && hasOwn(folderFiles, ai.location.file)) {
              selectFile(ai.location.file, 'input');
              if (ai.location.line) editor.revealLineInCenter(ai.location.line);
            }
          });
        })(a);
        container.appendChild(el);
      }
    }

    // --- Editor decorations ---------------------------------------------
    function escapeMarkdownText(text) {
      return String(text == null ? '' : text).replace(/[\\`*_{}[\]()#+\-.!|<>]/g, '\\$&');
    }

    function markdownCodeSpan(text) {
      var s = String(text == null ? '' : text).replace(/\r?\n/g, ' ');
      var runs = s.match(/`+/g);
      var maxRun = 0;
      if (runs) {
        for (var i = 0; i < runs.length; i++) {
          if (runs[i].length > maxRun) maxRun = runs[i].length;
        }
      }
      var fence = '`'.repeat(maxRun + 1);
      var pad = (s.startsWith('`') || s.endsWith('`')) ? ' ' : '';
      return fence + pad + s + pad + fence;
    }

    function monacoSeverityForFinding(severity) {
      if (severity === 'critical' || severity === 'high') return monaco.MarkerSeverity.Error;
      if (severity === 'medium') return monaco.MarkerSeverity.Warning;
      return monaco.MarkerSeverity.Info;
    }

    function overviewColorForSeverity(severity) {
      if (severity === 'critical' || severity === 'high') return '#ff5a5f';
      if (severity === 'medium') return '#f5a623';
      return '#317efb';
    }

    function updateEditorDecorations() {
      var model = editor.getModel();
      if (!taintResults || !activeFile || activeFile.source === 'output') {
        editorDecorations = editor.deltaDecorations(editorDecorations, []);
        if (model) monaco.editor.setModelMarkers(model, 'jsanalyze', []);
        updateNextFindingBtn();
        return;
      }
      var file = activeFile.path;
      var decorations = [];
      var markers = [];
      var lineCount = model ? model.getLineCount() : 0;
      for (var i = 0; i < taintResults.findings.length; i++) {
        var f = taintResults.findings[i];
        if (f.file !== file || !f.location || !f.location.line) continue;
        var line = f.location.line;
        if (lineCount > 0 && line > lineCount) line = lineCount;
        var cls = 'taint-decoration-' + f.severity;
        var sinkLabel = (f.sink.kind ? f.sink.kind + ':' : '') + (f.sink.prop || '(unknown)') +
          (f.sink.elementTag ? ' on <' + f.sink.elementTag + '>' : '');
        var summaryMsg = String(f.severity || '').toUpperCase() + ': ' +
          f.sources.join(', ') + ' \u2192 ' + sinkLabel;
        var hoverLines = [
          '**' + escapeMarkdownText(String(f.severity || '').toUpperCase()) + '**: ' +
            escapeMarkdownText(f.sources.join(', ')) + ' \u2192 ' + escapeMarkdownText(sinkLabel),
        ];
        if (f.poc && f.poc.verdict === 'synthesised' && f.poc.bindings) {
          var bKeys = Object.keys(f.poc.bindings);
          if (bKeys.length) {
            var previewKey = bKeys[0];
            var previewVal = f.poc.bindings[previewKey];
            var previewStr = typeof previewVal === 'string' ? previewVal : JSON.stringify(previewVal);
            hoverLines.push('', '_PoC (' + escapeMarkdownText(previewKey) + '):_ ' + markdownCodeSpan(previewStr));
          }
        }
        if (f.poc && f.poc.payload != null) {
          hoverLines.push('', '_payload:_ ' + markdownCodeSpan(f.poc.payload));
        }
        if (f.conditions && f.conditions.length) {
          hoverLines.push('', '_when:_ ' + markdownCodeSpan(f.conditions.join(' && ')));
        }
        if (f.assumptions && f.assumptions.length) {
          var reasons = [];
          var seen = Object.create(null);
          for (var ri = 0; ri < f.assumptions.length; ri++) {
            var rr = f.assumptions[ri].reason;
            if (!seen[rr]) { seen[rr] = 1; reasons.push(escapeMarkdownText(rr)); }
          }
          hoverLines.push('', '_assumes:_ ' + reasons.join(', '));
        }
        decorations.push({
          range: new monaco.Range(line, 1, line, 1),
          options: {
            isWholeLine: true,
            className: cls,
            overviewRuler: {
              color: overviewColorForSeverity(f.severity),
              position: monaco.editor.OverviewRulerLane.Right,
            },
            hoverMessage: { value: hoverLines.join('\n') },
          }
        });
        if (model) {
          var firstCol = model.getLineFirstNonWhitespaceColumn(line) || 1;
          var lastCol = model.getLineLastNonWhitespaceColumn(line) || (firstCol + 1);
          var startCol = (typeof f.location.col === 'number' && f.location.col >= 0)
            ? Math.max(1, f.location.col + 1)
            : firstCol;
          var endCol = Math.max(startCol + 1, lastCol);
          markers.push({
            severity: monacoSeverityForFinding(f.severity),
            source: 'jsanalyze',
            message: summaryMsg + (f.poc && f.poc.verdict === 'synthesised' ? ' [PoC ready]' : ''),
            startLineNumber: line,
            startColumn: startCol,
            endLineNumber: line,
            endColumn: endCol,
          });
        }
      }
      editorDecorations = editor.deltaDecorations(editorDecorations, decorations);
      if (model) monaco.editor.setModelMarkers(model, 'jsanalyze', markers);
      updateNextFindingBtn();
    }

    // --- Mode + custom accept modal -------------------------------------
    var modeSelect = document.getElementById('analysisMode');
    var customBtn = document.getElementById('customAccept');
    var modal = document.getElementById('acceptModal');
    var modalBody = document.getElementById('acceptModalBody');
    var modalClose = document.getElementById('acceptModalClose');
    var modalApply = document.getElementById('acceptModalApply');

    function populateModal() {
      var hint = modalBody.querySelector('.modal-hint');
      modalBody.replaceChildren();
      if (hint) modalBody.appendChild(hint);
      var catalog = globalThis.__assumptionCatalog || [];
      if (!catalog.length || !globalThis.Jsanalyze) {
        var loading = document.createElement('div');
        loading.className = 'empty-hint';
        loading.textContent = 'Analyzer engine is still loading…';
        modalBody.appendChild(loading);
        return;
      }
      var defaultAccept = Array.from(globalThis.Jsanalyze.DEFAULT_ACCEPT || []);
      var preset = customAccept != null
        ? customAccept
        : (globalThis.__buildAcceptSet
            ? (globalThis.__buildAcceptSet(analysisMode) || defaultAccept)
            : defaultAccept);
      var presetSet = new Set(preset);
      catalog.forEach(function (group) {
        var g = document.createElement('div');
        g.className = 'accept-group';
        var h = document.createElement('div');
        h.className = 'accept-group-head';
        h.textContent = group.group;
        g.appendChild(h);
        var n = document.createElement('div');
        n.className = 'accept-group-note';
        n.textContent = group.note;
        g.appendChild(n);
        group.reasons.forEach(function (reason) {
          var lbl = document.createElement('label');
          lbl.className = 'accept-reason';
          var cb = document.createElement('input');
          cb.type = 'checkbox';
          cb.value = reason;
          cb.checked = presetSet.has(reason);
          lbl.appendChild(cb);
          lbl.appendChild(document.createTextNode(reason));
          g.appendChild(lbl);
        });
        modalBody.appendChild(g);
      });
    }

    function openCustomModal() { populateModal(); modal.style.display = 'flex'; }
    function closeCustomModal() { modal.style.display = 'none'; }

    modeSelect.addEventListener('change', function () {
      analysisMode = modeSelect.value;
      customBtn.style.display = (analysisMode === 'custom') ? '' : 'none';
      if (analysisMode === 'custom') openCustomModal();
      else convertAll();
    });
    customBtn.addEventListener('click', openCustomModal);
    modalClose.addEventListener('click', closeCustomModal);
    modal.addEventListener('click', function (e) {
      if (e.target === modal) closeCustomModal();
    });
    modalApply.addEventListener('click', function () {
      var checks = modalBody.querySelectorAll('input[type=checkbox]');
      var picked = [];
      for (var i = 0; i < checks.length; i++) {
        if (checks[i].checked) picked.push(checks[i].value);
      }
      customAccept = picked;
      analysisMode = 'custom';
      modeSelect.value = 'custom';
      customBtn.style.display = '';
      closeCustomModal();
      convertAll();
    });

    // --- Dock tab clicks ------------------------------------------------
    var tabs = document.querySelectorAll('.dock-tab');
    for (var ti = 0; ti < tabs.length; ti++) {
      tabs[ti].addEventListener('click', (function (t) {
        return function () { setTab(t); };
      })(tabs[ti].dataset.tab));
    }

    // --- Input / Output / Diff / Next Finding toggles -------------------
    var nextFindingBtn = document.getElementById('nextFindingBtn');
    var nextFindingCursor = -1;

    function updateNextFindingBtn() {
      if (!nextFindingBtn) return;
      var findings = (taintResults && taintResults.findings) ? taintResults.findings : [];
      if (!findings.length) {
        nextFindingBtn.style.display = 'none';
        nextFindingCursor = -1;
        return;
      }
      if (nextFindingCursor >= findings.length) {
        nextFindingCursor = -1;
      }
      nextFindingBtn.style.display = '';
      var idxLabel = (nextFindingCursor >= 0 && nextFindingCursor < findings.length)
        ? ' (' + (nextFindingCursor + 1) + '/' + findings.length + ')'
        : ' (' + findings.length + ')';
      nextFindingBtn.textContent = 'Next Finding' + idxLabel;
    }

    function jumpToNextFinding(step) {
      var findings = (taintResults && taintResults.findings) ? taintResults.findings : [];
      if (!findings.length) return;
      if (diffMode) setDiffMode(false);
      var delta = step < 0 ? -1 : 1;
      if (nextFindingCursor < 0 || nextFindingCursor >= findings.length) {
        nextFindingCursor = delta < 0 ? findings.length - 1 : 0;
      } else {
        nextFindingCursor = (nextFindingCursor + delta + findings.length) % findings.length;
      }
      var target = findings[nextFindingCursor];
      if (target.file && folderFiles[target.file] != null) {
        if (!activeFile || activeFile.source !== 'input' || activeFile.path !== target.file) {
          selectFile(target.file, 'input');
        }
      }
      if (target.location && target.location.line) {
        editor.revealLineInCenter(target.location.line);
        editor.setPosition({ lineNumber: target.location.line, column: Math.max(1, (target.location.col || 0) + 1) });
        editor.focus();
      }
      updateNextFindingBtn();
    }

    if (nextFindingBtn) {
      nextFindingBtn.addEventListener('click', function () {
        jumpToNextFinding(1);
      });
    }

    var toggleDiffBtn = document.getElementById('toggleDiffView');
    if (toggleDiffBtn) {
      toggleDiffBtn.addEventListener('click', function () {
        setDiffMode(!diffMode);
      });
    }

    var toggleConvertedBtn = document.getElementById('toggleConvertedView');
    if (toggleConvertedBtn) {
      toggleConvertedBtn.addEventListener('click', function () {
        if (!activeFile) return;
        if (activeFile.source === 'input' && outputFiles[activeFile.path] != null) {
          selectFile(activeFile.path, 'output');
        } else if (activeFile.source === 'output' && folderFiles[activeFile.path] != null) {
          selectFile(activeFile.path, 'input');
        }
      });
    }

    // --- Curated Demo Presets & Reset Demo ------------------------------
    var demoPresetSelect = document.getElementById('demoPreset');
    function loadDemoPreset(key) {
      var preset = hasOwn(DEMO_PRESETS, key) ? DEMO_PRESETS[key] : DEMO_PRESETS['default'];
      dirHandle = null;
      if (preset.fetchExternal) {
        fetchExternalScripts = true;
        if (fetchExternalChk) fetchExternalChk.checked = true;
      }
      var filesCopy = Object.create(null);
      var keys = Object.keys(preset.files);
      for (var i = 0; i < keys.length; i++) {
        filesCopy[keys[i]] = preset.files[keys[i]];
      }
      loadProjectFiles(filesCopy, preset.label || '');
      if (preset.primary && hasOwn(filesCopy, preset.primary)) {
        selectFile(preset.primary, 'input');
      }
    }
    if (demoPresetSelect) {
      demoPresetSelect.addEventListener('change', function () {
        loadDemoPreset(demoPresetSelect.value);
      });
    }

    var resetDemoBtn = document.getElementById('resetDemo');
    if (resetDemoBtn) {
      resetDemoBtn.addEventListener('click', function () {
        loadDemoPreset(demoPresetSelect ? demoPresetSelect.value : 'default');
      });
    }

    // --- Context URL (PoC target) --------------------------------------
    var contextUrlInput = document.getElementById('contextUrl');
    var applyContextBtn = document.getElementById('applyContextUrl');
    function parseValidContextUrl(raw) {
      var v = String(raw == null ? '' : raw).trim();
      if (!v) return '';
      try {
        var u = new URL(v);
        if (u.protocol !== 'http:' && u.protocol !== 'https:') return null;
        return u.href;
      } catch (e) {
        return null;
      }
    }
    function applyContextUrl() {
      var v = contextUrlInput.value.trim();
      var validated = parseValidContextUrl(v);
      if (validated === null) {
        if (typeof contextUrlInput.setCustomValidity === 'function') {
          contextUrlInput.setCustomValidity('PoC target must be a valid http:// or https:// URL');
        }
        if (typeof contextUrlInput.reportValidity === 'function') {
          contextUrlInput.reportValidity();
        }
        return;
      }
      if (typeof contextUrlInput.setCustomValidity === 'function') {
        contextUrlInput.setCustomValidity('');
      }
      if (validated === contextUrl) return;
      contextUrl = validated;
      convertAll();
    }
    applyContextBtn.addEventListener('click', applyContextUrl);
    contextUrlInput.addEventListener('input', function () {
      if (typeof contextUrlInput.setCustomValidity === 'function') {
        contextUrlInput.setCustomValidity('');
      }
    });
    contextUrlInput.addEventListener('keydown', function (ev) {
      if (ev.key === 'Enter') { ev.preventDefault(); applyContextUrl(); }
    });
    var fetchExternalChk = document.getElementById('fetchExternalScripts');
    if (fetchExternalChk) {
      fetchExternalChk.addEventListener('change', function () {
        fetchExternalScripts = !!fetchExternalChk.checked;
        convertAll();
      });
    }

    // --- Sidebar file filter -------------------------------------------
    var fileFilterInput = document.getElementById('fileFilter');
    if (fileFilterInput) {
      fileFilterInput.addEventListener('input', function () {
        fileFilterQuery = fileFilterInput.value || '';
        renderFileList();
      });
    }

    // --- Inline New File prototyping -----------------------------------
    var addFileBtn = document.getElementById('addFileBtn');
    var newFileRow = document.getElementById('newFileRow');
    var newFileNameInput = document.getElementById('newFileName');
    var newFileConfirmBtn = document.getElementById('newFileConfirm');
    function hideNewFileRow() {
      if (newFileRow) newFileRow.classList.remove('visible');
      if (newFileNameInput) newFileNameInput.value = '';
    }
    function commitNewFile() {
      if (!newFileNameInput) return;
      var raw = newFileNameInput.value.trim().replace(/\\/g, '/').replace(/^\/+/, '');
      if (!raw || raw.indexOf('..') !== -1 || raw.endsWith('/')) {
        hideNewFileRow();
        return;
      }
      if (!hasOwn(folderFiles, raw)) {
        if (/\.html?$/i.test(raw)) {
          folderFiles[raw] = '<!DOCTYPE html>\n<html>\n<body>\n  <div id="app"></div>\n  <script>\n    \n  </script>\n</body>\n</html>\n';
        } else if (/\.css$/i.test(raw)) {
          folderFiles[raw] = '/* ' + raw + ' */\n';
        } else {
          folderFiles[raw] = '// ' + raw + '\n';
        }
      }
      hideNewFileRow();
      renderFileList();
      selectFile(raw, 'input');
      convertAll();
    }
    if (addFileBtn && newFileRow && newFileNameInput) {
      addFileBtn.addEventListener('click', function () {
        var visible = newFileRow.classList.toggle('visible');
        if (visible) {
          newFileNameInput.value = '';
          newFileNameInput.focus();
        }
      });
      newFileNameInput.addEventListener('keydown', function (ev) {
        if (ev.key === 'Enter') { ev.preventDefault(); commitNewFile(); }
        else if (ev.key === 'Escape') { ev.preventDefault(); hideNewFileRow(); }
      });
      if (newFileConfirmBtn) {
        newFileConfirmBtn.addEventListener('click', commitNewFile);
      }
    }

    // --- Keyboard shortcuts --------------------------------------------
    document.addEventListener('keydown', function (ev) {
      if ((ev.ctrlKey || ev.metaKey) && !ev.shiftKey && !ev.altKey &&
          ev.key && ev.key.toLowerCase() === 'k') {
        if (fileFilterInput) {
          ev.preventDefault();
          fileFilterInput.focus();
          fileFilterInput.select();
        }
      } else if (ev.altKey && !ev.ctrlKey && !ev.metaKey &&
                 ev.key && ev.key.toLowerCase() === 'd') {
        if (canDiffActive()) {
          ev.preventDefault();
          setDiffMode(!diffMode);
        }
      } else if (ev.key === 'F8' && !ev.ctrlKey && !ev.metaKey && !ev.altKey) {
        if (taintResults && taintResults.findings && taintResults.findings.length) {
          ev.preventDefault();
          jumpToNextFinding(ev.shiftKey ? -1 : 1);
        }
      } else if (ev.key === 'Escape') {
        var modal = document.getElementById('acceptModal');
        if (modal && modal.style.display !== 'none') {
          closeCustomModal();
        } else if (newFileRow && newFileRow.classList.contains('visible')) {
          hideNewFileRow();
        }
      }
    });

    // --- Shared project loader -----------------------------------------
    async function loadProjectFiles(filesMap, label) {
      if (diffMode) setDiffMode(false);
      folderFiles = toNullProtoMap(filesMap);
      outputFiles = Object.create(null);
      activeSeverityFilter = 'all';
      activeFileOnly = false;
      activePocOnly = false;
      showRefutedFlows = false;
      findingFilterQuery = '';
      nextFindingCursor = -1;
      fileFilterQuery = '';
      if (fileFilterInput) fileFilterInput.value = '';
      currentFolderLabel = label || '';
      document.getElementById('folderName').textContent = currentFolderLabel;
      renderFileList();
      var sortedPaths = Object.keys(folderFiles).sort();
      var first = sortedPaths.find(function (n) { return /\.html?$/i.test(n); }) ||
        sortedPaths.find(function (n) { return /\.m?js$/i.test(n); }) ||
        sortedPaths[0] || null;
      if (first) {
        selectFile(first, 'input');
      } else {
        activeFile = null;
        settingEditorValue = true;
        try {
          editor.setValue('');
        } finally {
          settingEditorValue = false;
        }
        document.getElementById('editorFilename').textContent = 'No supported files in folder';
        document.getElementById('downloadCurrent').disabled = true;
        updateConvertedToggle();
      }
      await convertAll();
    }

    async function loadFileList(fileList, label) {
      var loaded = Object.create(null);
      for (var i = 0; i < fileList.length; i++) {
        var file = fileList[i];
        var relPath = file.webkitRelativePath || file.name;
        if (!/\.(html?|m?js|css)$/i.test(relPath)) continue;
        loaded[relPath] = await file.text();
      }
      if (!Object.keys(loaded).length) return;
      dirHandle = null;
      await loadProjectFiles(loaded, label || (Object.keys(loaded).length + ' file(s)'));
    }

    // --- Open Folder (+ multi-file fallback for Firefox/Safari) --------
    var fileInputEl = document.getElementById('fileInput');
    if (fileInputEl) {
      fileInputEl.addEventListener('change', async function () {
        if (fileInputEl.files && fileInputEl.files.length) {
          await loadFileList(fileInputEl.files);
          fileInputEl.value = '';
        }
      });
    }

    document.getElementById('openFolder').addEventListener('click', async function () {
      if (!window.showDirectoryPicker) {
        if (fileInputEl) {
          fileInputEl.click();
        } else {
          alert('File System Access API not supported. Drag & drop files onto the editor instead.');
        }
        return;
      }
      try {
        dirHandle = await window.showDirectoryPicker({ mode: 'read' });
        var files = await readFolder(dirHandle, '');
        await loadProjectFiles(files, dirHandle.name || '');
      } catch (e) {
        if (e.name !== 'AbortError') console.error(e);
      }
    });

    // --- Drag-and-drop file loading ------------------------------------
    var dragDepth = 0;
    document.addEventListener('dragenter', function (ev) {
      if (ev.dataTransfer && ev.dataTransfer.types &&
          Array.prototype.indexOf.call(ev.dataTransfer.types, 'Files') >= 0) {
        dragDepth++;
        document.body.classList.add('drag-over');
      }
    });
    document.addEventListener('dragover', function (ev) {
      if (ev.dataTransfer && ev.dataTransfer.types &&
          Array.prototype.indexOf.call(ev.dataTransfer.types, 'Files') >= 0) {
        ev.preventDefault();
      }
    });
    document.addEventListener('dragleave', function () {
      if (dragDepth > 0) dragDepth--;
      if (dragDepth === 0) document.body.classList.remove('drag-over');
    });
    document.addEventListener('drop', async function (ev) {
      dragDepth = 0;
      document.body.classList.remove('drag-over');
      if (ev.dataTransfer && ev.dataTransfer.files && ev.dataTransfer.files.length) {
        ev.preventDefault();
        await loadFileList(ev.dataTransfer.files, 'Dropped files');
      }
    });

    // --- Downloads ------------------------------------------------------
    document.getElementById('downloadCurrent').addEventListener('click', function () {
      if (!activeFile || !hasOwn(outputFiles, activeFile.path)) return;
      downloadFile(activeFile.path, outputFiles[activeFile.path]);
    });

    function sanitizeOutputPath(rawPath) {
      return String(rawPath || '')
        .replace(/\\/g, '/')
        .split('/')
        .filter(function (seg) { return seg && seg !== '.' && seg !== '..'; });
    }

    document.getElementById('downloadAll').addEventListener('click', async function () {
      if (!Object.keys(outputFiles).length) return;
      try {
        var saveHandle = dirHandle;
        if (!saveHandle || !saveHandle.requestPermission) {
          if (!window.showDirectoryPicker) {
            Object.keys(outputFiles).forEach(function (path) {
              downloadFile(path, outputFiles[path]);
            });
            return;
          }
          saveHandle = await window.showDirectoryPicker({ mode: 'readwrite' });
        } else {
          var perm = await saveHandle.requestPermission({ mode: 'readwrite' });
          if (perm !== 'granted') {
            saveHandle = await window.showDirectoryPicker({ mode: 'readwrite' });
          }
        }
        var convertedDir = await saveHandle.getDirectoryHandle('converted', { create: true });
        for (var path of Object.keys(outputFiles)) {
          var parts = sanitizeOutputPath(path);
          if (!parts.length) continue;
          var dir = convertedDir;
          for (var pi = 0; pi < parts.length - 1; pi++) {
            dir = await dir.getDirectoryHandle(parts[pi], { create: true });
          }
          var fileHandle = await dir.getFileHandle(parts[parts.length - 1], { create: true });
          var writable = await fileHandle.createWritable();
          await writable.write(outputFiles[path]);
          await writable.close();
        }
        var baseLabel = currentFolderLabel || (saveHandle && saveHandle.name) || '';
        document.getElementById('folderName').textContent =
          (baseLabel ? baseLabel + ' — ' : '') + 'saved to converted/';
      } catch (e) {
        if (e.name !== 'AbortError') console.error('Save failed:', e);
      }
    });

    function downloadFile(name, content, mimeType) {
      var blob = new Blob([content], { type: mimeType || 'text/plain' });
      var url = URL.createObjectURL(blob);
      var a = document.createElement('a');
      a.href = url;
      var parts = sanitizeOutputPath(name);
      a.download = parts.length ? parts[parts.length - 1] : 'output.txt';
      a.click();
      setTimeout(function () { URL.revokeObjectURL(url); }, 1000);
    }

    document.getElementById('copy').addEventListener('click', function () {
      copyTextToClipboard(editor.getValue(), this, 'Copy');
    });

    // --- Auto-reconvert on edit -----------------------------------------
    var reconvertTimer = null;
    editor.onDidChangeModelContent(function () {
      if (settingEditorValue || !activeFile || activeFile.source !== 'input') {
        return;
      }
      if (folderFiles[activeFile.path] !== undefined) {
        folderFiles[activeFile.path] = editor.getValue();
      }
      clearTimeout(reconvertTimer);
      reconvertTimer = setTimeout(convertAll, 500);
    });

    // --- Initial analyse ------------------------------------------------
    initTimer = setInterval(function () {
      if (globalThis.__runAllConsumers) {
        clearInterval(initTimer);
        initTimer = null;
        if (!activeFile) {
          selectFile('example.html', 'input');
        } else {
          if (activeFile.source === 'input' && hasOwn(folderFiles, activeFile.path)) {
            folderFiles[activeFile.path] = editor.getValue();
          }
          renderFileList();
          updateConvertedToggle();
        }
        convertAll();
      }
    }, 50);
  });
})();

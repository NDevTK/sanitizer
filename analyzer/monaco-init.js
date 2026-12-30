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
            '// 3. Safe: proper backslash-before-quote escaper (statically proved inert — 0 false positives)',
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
            '// 2. Double-quoted eval with encodeURIComponent is statically proved inert (0 false positives)',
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

    monaco.editor.defineTheme('san-dark', {
      base: 'vs-dark',
      inherit: true,
      rules: [],
      colors: {
        'editor.background': '#0d1117',
        'editorGutter.background': '#0d1117',
        'editor.lineHighlightBackground': '#161d29',
        'editor.selectionBackground': '#264f78aa',
        'editorLineNumber.foreground': '#4f5d73',
        'editorLineNumber.activeForeground': '#9ba6b8',
        'editorIndentGuide.background': '#1e2736',
        'editorIndentGuide.activeBackground': '#30405a',
        'diffEditor.insertedTextBackground': '#22c55e1f',
        'diffEditor.removedTextBackground': '#ef44441f',
        'scrollbarSlider.background': '#4b587040',
        'scrollbarSlider.hoverBackground': '#4b587070',
        'scrollbarSlider.activeBackground': '#60729490',
      },
    });
    monaco.editor.setTheme('san-dark');

    var uiShell = (typeof window !== 'undefined' && window.__sanUiShell) || null;

    function layoutEditors() {
      if (diffMode && diffEditor) {
        diffEditor.layout();
      } else if (editor) {
        editor.layout();
      }
    }

    function applyCompactEditorOptions(isCompact) {
      editor.updateOptions({
        fontSize: isCompact ? 12.5 : 13,
        lineNumbersMinChars: isCompact ? 3 : 5,
        folding: !isCompact,
        glyphMargin: false,
        lineDecorationsWidth: isCompact ? 6 : 10,
      });
      if (diffEditor) {
        diffEditor.updateOptions({
          renderSideBySide: !isCompact,
          fontSize: isCompact ? 12.5 : 13,
        });
      }
    }

    if (uiShell) {
      uiShell.registerLayoutHandler(layoutEditors);
      uiShell.registerCompactHandler(applyCompactEditorOptions);
    }

    function jumpToLocation(file, line, col) {
      if (surfaceViewActive && surfaceEditorMode === 'slice') {
        surfaceEditorMode = 'highlight';
      }
      if (file && hasOwn(folderFiles, file)) {
        selectFile(file, 'input');
      }
      if (uiShell) uiShell.showCodeView();
      layoutEditors();
      if (line) {
        editor.revealLineInCenter(line);
        if (typeof col === 'number') {
          editor.setPosition({ lineNumber: line, column: Math.max(1, col + 1) });
        }
        window.requestAnimationFrame(function () {
          layoutEditors();
          editor.revealLineInCenter(line);
        });
      }
    }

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
    var sanFormat = (typeof window !== 'undefined' && window.SanFormat) || null;
    var sanGit = (typeof window !== 'undefined' && window.SanGit) || null;
    var folderFiles = Object.assign(Object.create(null), { 'example.html': defaultInput });
    var outputFiles = Object.create(null);
    var dirHandle = null;
    var currentFolderLabel = '';
    var activeFile = { path: 'example.html', source: 'input' }; // { path: string, source: 'input' | 'output' }
    var taintResults = null;
    var cspResults = null;
    var fetchResults = null;
    var deadCodeResults = null;
    var attackerSliceResults = null;
    var activeSurfaceSourceFilter = 'all';
    var activeSurfaceFileFilter = 'all';
    var surfaceShowCode = false;
    var surfaceIncludeControl = false;
    var surfaceSortBy = 'relevance';
    var surfaceHideMinified = false;
    var surfaceFilterQuery = '';
    var surfaceViewActive = false;
    var surfaceEditorMode = 'slice';
    var surfaceDecorations = [];
    var sidebarSurfaceOnly = false;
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

    function iconClassFor(name) {
      if (/\.html?$/i.test(name)) return 'icon icon-html';
      if (/\.m?js$/i.test(name))  return 'icon icon-js';
      if (/\.css$/i.test(name))   return 'icon icon-css';
      return 'icon';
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
    function shortFileLabel(file) {
      if (!file) return '';
      var s = String(file);
      var idx = s.lastIndexOf('/');
      return idx >= 0 && idx + 1 < s.length ? s.slice(idx + 1) : s;
    }

    function resolveFindingEditorTargets(f) {
      if (!f) return [];
      if (f.file && hasOwn(folderFiles, f.file) && f.location && f.location.line) {
        return [{ file: f.file, line: f.location.line, col: f.location.col || 0, indirect: false }];
      }
      var targets = [];
      var seen = Object.create(null);
      var addTarget = function (loc, role) {
        if (!loc || !loc.file || !loc.line || !hasOwn(folderFiles, loc.file)) return;
        var k = loc.file + ':' + loc.line;
        if (seen[k]) return;
        seen[k] = true;
        targets.push({ file: loc.file, line: loc.line, col: loc.col || 0, indirect: true, role: role || 'call' });
      };
      if (Array.isArray(f.callSites)) {
        for (var ci = 0; ci < f.callSites.length; ci++) {
          addTarget(f.callSites[ci], 'call');
        }
      }
      if (!targets.length && Array.isArray(f.callStack)) {
        for (var si = f.callStack.length - 1; si >= 0; si--) {
          var fr = f.callStack[si];
          if (fr && fr.callSite) addTarget(fr.callSite, 'call');
        }
      }
      if (!targets.length && Array.isArray(f.via)) {
        for (var vi = 0; vi < f.via.length; vi++) {
          var vs = f.via[vi];
          if (vs && vs.readLoc) addTarget(vs.readLoc, 'via');
          if (vs && vs.writeLoc) addTarget(vs.writeLoc, 'via');
        }
      }
      if (!targets.length && Array.isArray(f.callStack)) {
        for (var fi = f.callStack.length - 1; fi >= 0; fi--) {
          var cfr = f.callStack[fi];
          if (cfr && cfr.location) addTarget(cfr.location, 'frame');
        }
      }
      if (!targets.length && Array.isArray(f.sourceLocations)) {
        for (var li = 0; li < f.sourceLocations.length; li++) {
          addTarget(f.sourceLocations[li], 'source');
        }
      }
      return targets;
    }

    function findingTouchesFile(f, path) {
      if (!f || !path) return false;
      if (f.file === path) return true;
      var targets = resolveFindingEditorTargets(f);
      for (var ti = 0; ti < targets.length; ti++) {
        if (targets[ti].file === path) return true;
      }
      return false;
    }

    function findingsForFile(path) {
      if (!taintResults) return 0;
      var n = 0;
      for (var i = 0; i < taintResults.findings.length; i++) {
        if (findingTouchesFile(taintResults.findings[i], path)) n++;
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

    var sanSurface = (typeof window !== 'undefined' && window.__sanSurface) || null;

    function surfaceStateObj() {
      return {
        sourceFilter: activeSurfaceSourceFilter,
        fileFilter: activeSurfaceFileFilter,
        showCode: surfaceShowCode,
        includeControl: surfaceIncludeControl,
        sortBy: surfaceSortBy,
        hideMinified: surfaceHideMinified,
        query: surfaceFilterQuery,
      };
    }

    function getHiddenControlCount(fileFilter) {
      return sanSurface ? sanSurface.hiddenControlCount(attackerSliceResults, surfaceStateObj(), fileFilter) : 0;
    }

    function getSurfaceFileStats() {
      return sanSurface ? sanSurface.fileStats(attackerSliceResults, surfaceStateObj()) : Object.create(null);
    }

    function renderInputList() {
      var container = document.getElementById('fileList');
      var countEl = document.getElementById('fileCount');
      var surfCountEl = document.getElementById('sidebarSurfaceCount');
      var allPaths = Object.keys(folderFiles).sort();
      var surfStats = getSurfaceFileStats();
      var surfFileTotal = 0;
      for (var sp = 0; sp < allPaths.length; sp++) {
        if (surfStats[allPaths[sp]]) surfFileTotal++;
      }
      if (surfCountEl) surfCountEl.textContent = String(surfFileTotal);

      var paths = fileFilterQuery.trim() ? allPaths.filter(matchesFileFilter) : allPaths.slice();
      if (sidebarSurfaceOnly) {
        paths = paths.filter(function (p) { return !!surfStats[p]; });
        paths.sort(function (a, b) {
          var sa = surfStats[a];
          var sb = surfStats[b];
          return (sb.sinkCount - sa.sinkCount) || (sb.stmtCount - sa.stmtCount) || (a < b ? -1 : a > b ? 1 : 0);
        });
      }
      countEl.textContent = allPaths.length
        ? ((fileFilterQuery.trim() || sidebarSurfaceOnly) ? paths.length + '/' + allPaths.length : String(allPaths.length))
        : '';
      container.textContent = '';
      if (!allPaths.length) {
        appendEmptyHint(container, 'No files');
        return;
      }
      if (!paths.length) {
        appendEmptyHint(container, sidebarSurfaceOnly ? 'No files in Attack Surface under current filters' : 'No matching files');
        return;
      }
      paths.forEach(function (path) {
        var el = document.createElement('div');
        el.className = 'file-item' +
          (activeFile && activeFile.path === path && activeFile.source === 'input' ? ' active' : '');
        var icon = document.createElement('span');
        icon.className = iconClassFor(path);
        icon.textContent = iconFor(path);
        el.appendChild(icon);
        var name = document.createElement('span');
        name.className = 'name';
        name.textContent = path;
        el.appendChild(name);

        var surf = surfStats[path];
        var n = findingsForFile(path);
        var badge = document.createElement('span');
        badge.className = 'badge';
        if (sidebarSurfaceOnly && surf) {
          badge.classList.add(surf.sinkCount > 0 ? 'surface-sinks' : 'surface-stmts');
          badge.textContent = surf.sinkCount > 0
            ? (surf.sinkCount + ' sink' + (surf.sinkCount === 1 ? '' : 's'))
            : (surf.stmtCount + ' stmt' + (surf.stmtCount === 1 ? '' : 's'));
          badge.title = 'Attack Surface: ' + surf.stmtCount + ' affected statement(s), ' + surf.sinkCount + ' sink(s)' +
            (n > 0 ? (' · ' + n + ' issue' + (n === 1 ? '' : 's')) : '');
        } else if (n > 0) {
          badge.classList.add('findings');
          badge.textContent = n + ' issue' + (n === 1 ? '' : 's');
          if (surf) {
            badge.title = n + ' issue' + (n === 1 ? '' : 's') + ' · Attack Surface: ' +
              surf.stmtCount + ' affected statement(s), ' + surf.sinkCount + ' sink(s)';
          }
        } else if (surf) {
          badge.classList.add(surf.sinkCount > 0 ? 'surface-sinks' : 'surface-stmts');
          badge.textContent = surf.sinkCount > 0
            ? (surf.sinkCount + ' sink' + (surf.sinkCount === 1 ? '' : 's'))
            : (surf.stmtCount + ' stmt' + (surf.stmtCount === 1 ? '' : 's'));
          badge.title = 'Attack Surface: ' + surf.stmtCount + ' affected statement(s), ' + surf.sinkCount + ' sink(s)';
        } else if (/\.(html?|m?js)$/i.test(path)) {
          badge.classList.add('clean');
          badge.textContent = 'clean';
        }
        if (badge.textContent) el.appendChild(badge);

        if (allPaths.length > 1) {
          var delBtn = document.createElement('button');
          delBtn.className = 'del-file';
          delBtn.type = 'button';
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

        el.addEventListener('click', function () {
          selectFile(path, 'input');
          if (uiShell) uiShell.showCodeView();
        });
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
        icon.className = iconClassFor(path);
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
        el.addEventListener('click', function () {
          selectFile(path, 'output');
          if (uiShell) uiShell.showCodeView();
        });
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
      var compact = !!(uiShell && uiShell.isCompactEditor());
      if (!diffEditor) {
        diffEditor = monaco.editor.createDiffEditor(container, {
          theme: 'san-dark',
          readOnly: true,
          automaticLayout: true,
          renderSideBySide: !compact,
          minimap: { enabled: false },
          fontSize: compact ? 12.5 : 13,
          scrollBeyondLastLine: false,
        });
      } else {
        diffEditor.updateOptions({
          renderSideBySide: !compact,
          fontSize: compact ? 12.5 : 13,
        });
      }
      disposeDiffModels();
      var lang = langFor(activeFile.path);
      var origModel = monaco.editor.createModel(folderFiles[activeFile.path], lang);
      var modModel = monaco.editor.createModel(outputFiles[activeFile.path], lang);
      diffModels = { original: origModel, modified: modModel };
      diffEditor.setModel(diffModels);
      if (uiShell) uiShell.scheduleLayout(false);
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

    function updateBeautifyButtons() {
      var fileBtn = document.getElementById('beautifyFileBtn');
      var allBtn = document.getElementById('beautifyAllBtn');
      if (fileBtn) {
        var canFormatActive = !!(sanFormat && activeFile && activeFile.source === 'input' &&
          !diffMode && !(surfaceViewActive && surfaceEditorMode === 'slice') &&
          hasOwn(folderFiles, activeFile.path) && /\.(html?|m?js|css)$/i.test(activeFile.path));
        if (canFormatActive) {
          var isMin = sanFormat.isMinified(folderFiles[activeFile.path]);
          fileBtn.style.display = '';
          fileBtn.textContent = isMin ? 'Beautify (min)' : 'Beautify';
          fileBtn.classList.toggle('is-minified', isMin);
        } else {
          fileBtn.style.display = 'none';
        }
      }
      if (allBtn) {
        var minCount = 0;
        if (sanFormat && folderFiles) {
          var fKeys = Object.keys(folderFiles);
          for (var i = 0; i < fKeys.length; i++) {
            if (/\.(html?|m?js|css)$/i.test(fKeys[i]) && sanFormat.isMinified(folderFiles[fKeys[i]])) {
              minCount++;
            }
          }
        }
        allBtn.style.display = minCount > 0 ? '' : 'none';
        if (minCount > 0) allBtn.textContent = 'Beautify Minified (' + minCount + ')';
      }
    }

    function clearSurfaceDecorations() {
      if (surfaceDecorations.length) {
        surfaceDecorations = editor.deltaDecorations(surfaceDecorations, []);
      }
    }

    function buildFileSurfaceSliceText(filePath) {
      return sanSurface
        ? sanSurface.buildFileSliceText(attackerSliceResults, surfaceStateObj(), folderFiles, filePath)
        : '';
    }

    function applySurfaceDecorations() {
      if (!surfaceViewActive || surfaceEditorMode !== 'highlight' || !activeFile || activeFile.source !== 'input') {
        clearSurfaceDecorations();
        return;
      }
      var stats = getSurfaceFileStats();
      var rec = stats[activeFile.path];
      if (!rec || !rec.stmts.length) {
        clearSurfaceDecorations();
        return;
      }
      var model = editor.getModel();
      var maxLine = model ? model.getLineCount() : 0;
      var decs = [];
      for (var i = 0; i < rec.stmts.length; i++) {
        var st = rec.stmts[i];
        var l0 = (st.location && st.location.line) || 0;
        if (l0 <= 0) continue;
        var l1 = (st.location && st.location.endLine && st.location.endLine >= l0) ? st.location.endLine : l0;
        if (maxLine > 0) {
          l0 = Math.min(l0, maxLine);
          l1 = Math.min(l1, maxLine);
        }
        var kind = st.hasSink ? 'sink' : (st.dependence === 'control' ? 'control' : 'data');
        var useInlineSpan = !!(model && l0 === l1 && model.getLineLength(l0) > 200 &&
          typeof st.location.pos === 'number' && typeof st.location.endPos === 'number' &&
          st.location.endPos > st.location.pos);
        if (useInlineSpan) {
          var p0 = model.getPositionAt(st.location.pos);
          var p1 = model.getPositionAt(st.location.endPos);
          decs.push({
            range: new monaco.Range(p0.lineNumber, p0.column, p1.lineNumber, p1.column),
            options: {
              isWholeLine: false,
              inlineClassName: 'surface-inline-' + kind,
            },
          });
        } else {
          decs.push({
            range: new monaco.Range(l0, 1, l1, 1),
            options: {
              isWholeLine: true,
              className: 'surface-decoration-' + kind,
            },
          });
        }
      }
      surfaceDecorations = editor.deltaDecorations(surfaceDecorations, decs);
    }

    function syncSurfaceEditorView() {
      var surfBtn = document.getElementById('toggleSurfaceView');
      var bar = document.getElementById('surfaceViewBar');
      var sumEl = document.getElementById('surfaceViewSummary');
      var sliceBtn = document.getElementById('surfaceModeSlice');
      var hiBtn = document.getElementById('surfaceModeHighlight');
      var ctrlBtn = document.getElementById('surfaceBarCtrlToggle');
      var hasSurface = !!(attackerSliceResults && Array.isArray(attackerSliceResults.files) && attackerSliceResults.files.length > 0);

      if (!hasSurface && surfaceViewActive) {
        surfaceViewActive = false;
      }
      if (surfBtn) {
        surfBtn.style.display = hasSurface ? '' : 'none';
        surfBtn.classList.toggle('active', surfaceViewActive);
        surfBtn.textContent = surfaceViewActive ? 'Exit Surface' : 'Surface Slice';
      }
      if (bar) {
        bar.style.display = (surfaceViewActive && !diffMode) ? '' : 'none';
      }
      if (!surfaceViewActive || diffMode || !activeFile || activeFile.source !== 'input') {
        clearSurfaceDecorations();
        updateBeautifyButtons();
        return;
      }

      var stats = getSurfaceFileStats();
      var rec = stats[activeFile.path];
      var hiddenCtrl = getHiddenControlCount(activeFile.path);
      if (sumEl) {
        if (rec) {
          var meta = rec.meta;
          var linePart = '';
          if (meta && meta.totalLines > 0) {
            var pct = Math.round((meta.affectedLines / meta.totalLines) * 100);
            linePart = ' · ' + meta.affectedLines + '/' + meta.totalLines + ' lines (' + pct + '%)';
          }
          var srcs = Object.keys(rec.sources).sort();
          sumEl.textContent = activeFile.path + linePart +
            ' · ' + rec.sinkCount + ' sink' + (rec.sinkCount === 1 ? '' : 's') +
            ' · ' + rec.stmtCount + ' stmt' + (rec.stmtCount === 1 ? '' : 's') +
            (srcs.length ? ' · sources: ' + srcs.join(', ') : '');
        } else {
          sumEl.textContent = activeFile.path + ' · 0 affected statements under current filters';
        }
      }
      if (sliceBtn) sliceBtn.classList.toggle('active', surfaceEditorMode === 'slice');
      if (hiBtn) hiBtn.classList.toggle('active', surfaceEditorMode === 'highlight');
      if (ctrlBtn) {
        ctrlBtn.classList.toggle('active', surfaceIncludeControl);
        ctrlBtn.textContent = surfaceIncludeControl
          ? 'Control-Flow: On'
          : ('Control-Flow: Off' + (hiddenCtrl > 0 ? ' (+' + hiddenCtrl + ')' : ''));
      }

      var filePath = activeFile.path;
      if (surfaceEditorMode === 'slice') {
        var sliceCode = buildFileSurfaceSliceText(filePath);
        settingEditorValue = true;
        try {
          if (editor.getValue() !== sliceCode) editor.setValue(sliceCode);
        } finally {
          settingEditorValue = false;
        }
        monaco.editor.setModelLanguage(editor.getModel(), /\.html?$/i.test(filePath) ? 'javascript' : langFor(filePath));
        editor.updateOptions({ readOnly: true });
        document.getElementById('editorFilename').textContent = '[surface] ' + filePath;
        clearSurfaceDecorations();
        editorDecorations = editor.deltaDecorations(editorDecorations, []);
        if (editor.getModel()) monaco.editor.setModelMarkers(editor.getModel(), 'jsanalyze', []);
      } else {
        var origText = hasOwn(folderFiles, filePath) ? folderFiles[filePath] : '';
        settingEditorValue = true;
        try {
          if (editor.getValue() !== origText) editor.setValue(origText);
        } finally {
          settingEditorValue = false;
        }
        monaco.editor.setModelLanguage(editor.getModel(), langFor(filePath));
        editor.updateOptions({ readOnly: false });
        document.getElementById('editorFilename').textContent = '[surface highlight] ' + filePath;
        updateEditorDecorations();
        applySurfaceDecorations();
      }
      updateBeautifyButtons();
      if (uiShell) uiShell.scheduleLayout(false);
    }

    function setSurfaceView(on, mode) {
      var hasSurface = !!(attackerSliceResults && Array.isArray(attackerSliceResults.files) && attackerSliceResults.files.length > 0);
      var want = !!on && hasSurface;
      if (mode === 'slice' || mode === 'highlight') surfaceEditorMode = mode;
      if (want) {
        if (diffMode) setDiffMode(false);
        if (!activeFile || activeFile.source !== 'input' || !hasOwn(folderFiles, activeFile.path)) {
          var firstAffected = attackerSliceResults.files[0].file;
          if (hasOwn(folderFiles, firstAffected)) {
            activeFile = { path: firstAffected, source: 'input' };
          }
        }
        surfaceViewActive = true;
        syncSurfaceEditorView();
      } else {
        surfaceViewActive = false;
        clearSurfaceDecorations();
        if (activeFile) {
          var map = activeFile.source === 'output' ? outputFiles : folderFiles;
          var content = map[activeFile.path];
          if (content != null) {
            settingEditorValue = true;
            try {
              if (editor.getValue() !== content) editor.setValue(content);
            } finally {
              settingEditorValue = false;
            }
            monaco.editor.setModelLanguage(editor.getModel(), langFor(activeFile.path));
            editor.updateOptions({ readOnly: activeFile.source === 'output' });
            document.getElementById('editorFilename').textContent =
              (activeFile.source === 'output' ? '[output] ' : '') + activeFile.path;
          }
        }
        syncSurfaceEditorView();
        updateEditorDecorations();
      }
    }

    function setDiffMode(on) {
      var want = !!on && canDiffActive();
      if (want && surfaceViewActive) {
        surfaceViewActive = false;
        clearSurfaceDecorations();
      }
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
      syncSurfaceEditorView();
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
      if (source === 'output' && surfaceViewActive) {
        surfaceViewActive = false;
        clearSurfaceDecorations();
      }
      activeFile = { path: path, source: source };
      document.getElementById('downloadCurrent').disabled = source !== 'output';
      if (surfaceViewActive && source === 'input') {
        updateConvertedToggle();
        renderFileList();
        syncSurfaceEditorView();
        if (activeFileOnly && taintResults) renderTaint();
        return;
      }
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
      updateConvertedToggle();
      renderFileList();
      updateEditorDecorations();
      updateBeautifyButtons();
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
          deadCodeResults     = all.deadCode || null;
          attackerSliceResults = all.attackerSlice || null;
          rejectedAssumptions = all.rejectedAssumptions || [];
          allAssumptions      = all.allAssumptions || [];
          externalScriptsList = all.externalScripts || [];
          analysisPartial     = !!all.partial;
          analysisWarnings    = all.warnings || [];
        } else {
          outputFiles = Object.create(null);
          deadCodeResults = null;
          attackerSliceResults = null;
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
        renderDeadCode();
        renderAttackSurface();
        renderRejected();
        updateTabCounts();
        updateEditorDecorations();
        updateConvertedToggle();
        syncSurfaceEditorView();
        updateBeautifyButtons();
        var hasOutputs = Object.keys(outputFiles).length > 0;
        document.getElementById('downloadAll').disabled = !hasOutputs;
        var patchBtn = document.getElementById('downloadPatch');
        if (patchBtn) {
          patchBtn.disabled = !(hasOutputs && sanGit && sanGit.buildUnifiedPatch(folderFiles, outputFiles).length > 0);
        }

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
            if (diffMode) renderDiffEditor();
          }
        } else if (diffMode && activeFile) {
          renderDiffEditor();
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
        var isActive = tabs[i].dataset.tab === tab;
        tabs[i].classList.toggle('active', isActive);
        tabs[i].setAttribute('aria-selected', isActive ? 'true' : 'false');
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
      var d = (deadCodeResults && Array.isArray(deadCodeResults.findings)) ? deadCodeResults.findings.length : 0;
      var s = (attackerSliceResults && attackerSliceResults.summary) ? (attackerSliceResults.summary.statements || 0) : 0;
      var r = rejectedAssumptions ? rejectedAssumptions.length : 0;
      document.getElementById('countTaint').textContent = t;
      document.getElementById('countTaint').classList.toggle('high', t > 0);
      document.getElementById('countCsp').textContent = c;
      document.getElementById('countNetwork').textContent = n;
      var dcEl = document.getElementById('countDeadCode');
      if (dcEl) dcEl.textContent = d;
      var sfEl = document.getElementById('countSurface');
      if (sfEl) {
        sfEl.textContent = s;
        sfEl.classList.toggle('high', s > 0);
      }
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
      box.className = 'row partial-banner';
      var head = document.createElement('div');
      head.className = 'row-head';
      var sev = document.createElement('span');
      sev.className = 'severity warning-badge';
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
        deadCode: deadCodeResults ? {
          summary: deadCodeResults.summary,
          soundness: deadCodeResults.soundness,
          findings: deadCodeResults.findings,
        } : null,
        attackerSlice: attackerSliceResults ? {
          summary: attackerSliceResults.summary,
          soundness: attackerSliceResults.soundness,
          sources: attackerSliceResults.sources,
          functions: attackerSliceResults.functions,
          statements: attackerSliceResults.statements,
          files: attackerSliceResults.files,
          code: attackerSliceResults.code,
        } : null,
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
              jumpToLocation(rf.file, rf.location && rf.location.line);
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
        if (activeFileOnly && activeFile && activeFile.path && !findingTouchesFile(item, activeFile.path)) {
          return false;
        }
        if (fQuery) {
          var viaHay = '';
          if (Array.isArray(item.via) && item.via.length) {
            viaHay = item.via.map(function (st) {
              return (st.kind || '') + ' ' + (st.target || '') + ' ' + (st.property || '') + ' ' +
                (Array.isArray(st.keyPath) ? st.keyPath.join('.') : '');
            }).join(' ');
          }
          var targetHay = resolveFindingEditorTargets(item).map(function (t) {
            return t.file + ':' + t.line;
          }).join(' ');
          var hay = [
            item.file || '',
            targetHay,
            (item.sources || []).join(' '),
            item.sink ? (item.sink.prop || '') + ' ' + (item.sink.kind || '') + ' ' + (item.sink.elementTag || '') : '',
            item.poc ? (item.poc.verdict || '') + ' ' + (item.poc.attempt || '') + ' ' + (item.poc.payload || '') : '',
            viaHay,
          ].join(' ').toLowerCase();
          if (hay.indexOf(fQuery) === -1) return false;
        }
        return true;
      });
      if (!f.length) {
        var noMatch = document.createElement('div');
        noMatch.className = 'empty-hint';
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
        var extraSinks = (finding.grouped && Array.isArray(finding.sinks) && finding.sinks.length > 1)
          ? (finding.sinks.length - 1)
          : 0;
        var sinkText = (finding.sink.prop || finding.sink.kind || '(unknown)') +
          (finding.sink.elementTag ? ' on <' + finding.sink.elementTag + '>' : '') +
          (extraSinks > 0 ? ' (+' + extraSinks + ' library ' + (extraSinks === 1 ? 'sink' : 'sinks') + ')' : '');
        sinkSpan.textContent = sinkText;
        head.appendChild(sinkSpan);

        if (finding.poc && finding.poc.verdict) {
          var v = document.createElement('span');
          v.className = 'verdict ' + finding.poc.verdict;
          v.textContent = finding.poc.verdict;
          head.appendChild(v);
        }

        var editorTargets = resolveFindingEditorTargets(finding);
        var primaryTarget = editorTargets.length > 0 ? editorTargets[0] : null;
        if (primaryTarget && primaryTarget.indirect) {
          var loc = document.createElement('span');
          loc.className = 'row-loc';
          var extSinkText = finding.file
            ? shortFileLabel(finding.file) + (finding.location && finding.location.line ? ':' + finding.location.line : '')
            : '';
          loc.textContent = primaryTarget.file + ':' + primaryTarget.line + (extSinkText ? ' \u2192 ' + extSinkText : '');
          loc.title = 'Jump to ' + primaryTarget.file + ':' + primaryTarget.line + (finding.file ? ' (sink in ' + finding.file + ')' : '');
          head.appendChild(loc);
        } else if (finding.file) {
          var loc = document.createElement('span');
          loc.className = 'row-loc';
          loc.textContent = finding.file +
            (finding.location && finding.location.line ? ':' + finding.location.line : '');
          head.appendChild(loc);
        }

        el.appendChild(head);

        if (Array.isArray(finding.via) && finding.via.length > 0) {
          for (var vi = 0; vi < finding.via.length; vi++) {
            const viaStep = finding.via[vi];
            if (!viaStep) continue;
            var viaRow = document.createElement('div');
            viaRow.className = 'row-via';
            var viaBadge = document.createElement('span');
            viaBadge.className = 'row-via-badge';
            viaBadge.textContent = viaStep.kind || 'via';
            viaRow.appendChild(viaBadge);
            var viaDesc = document.createElement('span');
            var viaTarget = (viaStep.target || 'Object.prototype') +
              (viaStep.property ? '.' + viaStep.property : '');
            var viaKp = Array.isArray(viaStep.keyPath) && viaStep.keyPath.length > 0
              ? ' via ' + JSON.stringify(viaStep.keyPath)
              : '';
            viaDesc.textContent = viaTarget + viaKp;
            viaRow.appendChild(viaDesc);
            var appendViaLoc = function (prefix, vloc) {
              if (!vloc || !vloc.file) return;
              var link = document.createElement('span');
              link.className = 'row-via-loc';
              link.textContent = prefix + ' ' + vloc.file + (vloc.line ? ':' + vloc.line : '');
              link.title = 'Jump to ' + vloc.file + (vloc.line ? ':' + vloc.line : '');
              link.addEventListener('click', function (ev) {
                ev.stopPropagation();
                if (hasOwn(folderFiles, vloc.file)) {
                  jumpToLocation(vloc.file, vloc.line);
                }
              });
              viaRow.appendChild(link);
            };
            appendViaLoc('write', viaStep.writeLoc);
            appendViaLoc('read', viaStep.readLoc);
            el.appendChild(viaRow);
          }
        }

        var hasRepro = !!(finding.poc && finding.poc.payload != null && finding.poc.reproducer);
        var traceSteps = (finding.path && Array.isArray(finding.path.steps) && finding.path.steps.length)
          ? finding.path.steps
          : null;
        var groupedSinks = (finding.grouped && Array.isArray(finding.sinks) && finding.sinks.length > 1)
          ? finding.sinks
          : null;
        var actionsBar = null;
        var reproPreEl = null;
        var traceBoxEl = null;
        var sinksBoxEl = null;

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

        var attachToggleBox = function (rows, openLabel, closeLabel, titleText) {
          if (!uiShell || typeof uiShell.buildToggleBox !== 'function') return null;
          if (!actionsBar) {
            actionsBar = document.createElement('div');
            actionsBar.className = 'reproducer-actions';
          }
          var built = uiShell.buildToggleBox(rows, openLabel, closeLabel, titleText);
          actionsBar.appendChild(built.button);
          return built.box;
        };

        if (groupedSinks) {
          sinksBoxEl = attachToggleBox(groupedSinks.map(function (gs) {
            var gsDesc = (gs.prop || gs.kind || '(unknown)') +
              (gs.elementTag ? ' on <' + gs.elementTag + '>' : '') +
              (gs.poc && gs.poc.payload != null ? '  [' + gs.poc.payload + ']' : '');
            var gsLocText = gs.file
              ? shortFileLabel(gs.file) + (gs.location && gs.location.line ? ':' + gs.location.line + (gs.location.col ? ':' + gs.location.col : '') : '')
              : '';
            return { kindCls: 'sink', badge: gs.kind || 'sink', detail: gsDesc, locText: gsLocText };
          }), 'Library Sinks (' + groupedSinks.length + ')', 'Hide Sinks', 'Inspect all underlying library sinks reached by this call site');
        }

        if (traceSteps) {
          traceBoxEl = attachToggleBox(traceSteps.map(function (st) {
            return {
              kindCls: st.kind === 'source' ? 'source' : (st.kind === 'sink' ? 'sink' : ''),
              badge: st.kind === 'assumption' ? (st.reason || 'step') : (st.kind || 'step'),
              detail: st.detail || '',
              locText: st.location && st.location.file ? st.location.file + (st.location.line ? ':' + st.location.line : '') : '',
              onClick: function (ev) {
                ev.stopPropagation();
                if (st.location && st.location.file && hasOwn(folderFiles, st.location.file)) jumpToLocation(st.location.file, st.location.line);
              },
            };
          }), 'Show Trace (' + traceSteps.length + ')', 'Hide Trace', 'Inspect source-to-sink provenance steps');
        }

        if (actionsBar) {
          el.appendChild(actionsBar);
          if (reproPreEl) el.appendChild(reproPreEl);
          if (sinksBoxEl) el.appendChild(sinksBoxEl);
          if (traceBoxEl) el.appendChild(traceBoxEl);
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

        (function (fi, target) {
          el.addEventListener('click', function () {
            if (target && target.file && hasOwn(folderFiles, target.file)) {
              jumpToLocation(target.file, target.line);
            } else if (fi.file && hasOwn(folderFiles, fi.file)) {
              jumpToLocation(fi.file, fi.location && fi.location.line);
            }
          });
        })(finding, primaryTarget);
        container.appendChild(el);
      }
    }

    // --- CSP panel ------------------------------------------------------
    function formatCspHeader(policy) {
      if (globalThis.Jsanalyze &&
          globalThis.Jsanalyze.security &&
          globalThis.Jsanalyze.security.cspDerive &&
          typeof globalThis.Jsanalyze.security.cspDerive.format === 'function') {
        return globalThis.Jsanalyze.security.cspDerive.format(policy);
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
      if (Array.isArray(cspResults.warnings) && cspResults.warnings.length) {
        for (var wi = 0; wi < cspResults.warnings.length; wi++) {
          var cw = cspResults.warnings[wi];
          var wRow = document.createElement('div');
          wRow.className = 'row';
          var wText = document.createElement('div');
          wText.className = 'csp-warn';
          wText.textContent = '! ' + (cw && cw.message ? cw.message : String(cw));
          wRow.appendChild(wText);
          container.appendChild(wRow);
          hasAny = true;
        }
      }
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
                jumpToLocation(lc.file, lc.line);
              }
            });
          })(loc);
        }

        container.appendChild(el);
      });
    }

    // --- Dead code panel ------------------------------------------------
    function renderDeadCode() {
      var container = document.getElementById('panelDeadCode');
      if (!container) return;
      if (!deadCodeResults || !Array.isArray(deadCodeResults.findings) || !deadCodeResults.findings.length) {
        setEmptyPanelMessage(container, 'No unreachable functions, dead branches, or unused bindings found');
        return;
      }
      container.replaceChildren();
      var summary = deadCodeResults.summary || {};
      var sound = deadCodeResults.soundness || {};
      var bar = document.createElement('div');
      bar.className = 'panel-toolbar';
      var sumLabel = document.createElement('span');
      sumLabel.className = 'row-sub';
      sumLabel.style.marginTop = '0';
      sumLabel.textContent = (summary.total || deadCodeResults.findings.length) + ' item(s): ' +
        (summary.provablyDead || 0) + ' provably dead, ' +
        (summary.assumedDead || 0) + ' assumed dead' +
        (sound.provablyComplete ? '' : ' (soundness assumptions present)');
      bar.appendChild(sumLabel);
      container.appendChild(bar);

      for (var i = 0; i < deadCodeResults.findings.length; i++) {
        var f = deadCodeResults.findings[i];
        var el = document.createElement('div');
        el.className = 'row';
        var head = document.createElement('div');
        head.className = 'row-head';
        var kindEl = document.createElement('span');
        kindEl.className = 'rejected-reason';
        kindEl.textContent = f.kind;
        head.appendChild(kindEl);
        var confEl = document.createElement('span');
        confEl.className = 'severity ' + (f.confidence === 'provably-dead' ? 'medium' : 'low');
        confEl.textContent = f.confidence;
        head.appendChild(confEl);
        if (f.isExternal) {
          var extEl = document.createElement('span');
          extEl.className = 'severity low';
          extEl.textContent = 'external';
          head.appendChild(extEl);
        }
        if (f.location && f.location.file) {
          var locEl = document.createElement('span');
          locEl.className = 'row-loc';
          locEl.textContent = f.location.file + (f.location.line ? ':' + f.location.line : '');
          head.appendChild(locEl);
        }
        el.appendChild(head);
        if (f.detail) {
          var dEl = document.createElement('div');
          dEl.className = 'row-sub';
          dEl.textContent = f.detail;
          el.appendChild(dEl);
        }
        if (f.snippet) {
          var sEl = document.createElement('div');
          sEl.className = 'fetch-meta';
          sEl.textContent = f.snippet;
          el.appendChild(sEl);
        }
        (function (item) {
          el.addEventListener('click', function () {
            if (item.location && item.location.file && hasOwn(folderFiles, item.location.file)) {
              jumpToLocation(item.location.file, item.location.line);
            }
          });
        })(f);
        container.appendChild(el);
      }
    }

    // --- Attack surface (attacker-affected code slice) panel ------------
    function renderAttackSurface() {
      var container = document.getElementById('panelSurface');
      if (!container) return;
      var slice = attackerSliceResults;
      if (!slice || !Array.isArray(slice.statements) || !slice.statements.length || !sanSurface) {
        setEmptyPanelMessage(container, 'No code affected by attacker-controlled sources detected');
        return;
      }
      var st = surfaceStateObj();
      sanSurface.renderPanel(container, slice, st, {
        onStateChange: function () {
          activeSurfaceSourceFilter = st.sourceFilter;
          activeSurfaceFileFilter = st.fileFilter;
          surfaceShowCode = st.showCode;
          surfaceIncludeControl = st.includeControl;
          surfaceSortBy = st.sortBy;
          surfaceHideMinified = st.hideMinified;
          surfaceFilterQuery = st.query;
          renderAttackSurface();
          renderInputList();
          syncSurfaceEditorView();
        },
        onCopy: copyTextToClipboard,
        onJump: function (file, line) {
          if (file && hasOwn(folderFiles, file)) {
            jumpToLocation(file, line);
          }
        },
        onOpenEditorView: function (preferredFile) {
          var target = preferredFile && hasOwn(folderFiles, preferredFile) ? preferredFile : null;
          if (!target) {
            var stats = getSurfaceFileStats();
            if (activeFile && activeFile.source === 'input' && stats[activeFile.path]) {
              target = activeFile.path;
            } else if (slice.files && slice.files.length && hasOwn(folderFiles, slice.files[0].file)) {
              target = slice.files[0].file;
            }
          }
          if (target) activeFile = { path: target, source: 'input' };
          setSurfaceView(true, 'slice');
          renderFileList();
          if (uiShell) uiShell.showCodeView();
        },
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
              jumpToLocation(ai.location.file, ai.location.line);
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
      if (severity === 'critical') return '#fb7185';
      if (severity === 'high') return '#ef4444';
      if (severity === 'medium') return '#f59e0b';
      return '#3b82f6';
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
      var seenMarkers = Object.create(null);
      for (var i = 0; i < taintResults.findings.length; i++) {
        var f = taintResults.findings[i];
        var targets = resolveFindingEditorTargets(f);
        if (!targets.length) continue;
        var cls = 'taint-decoration-' + f.severity;
        var extraSinks = (f.grouped && Array.isArray(f.sinks) && f.sinks.length > 1)
          ? (f.sinks.length - 1)
          : 0;
        var sinkLabel = (f.sink.kind ? f.sink.kind + ':' : '') + (f.sink.prop || '(unknown)') +
          (f.sink.elementTag ? ' on <' + f.sink.elementTag + '>' : '') +
          (extraSinks > 0 ? ' (+' + extraSinks + ' library ' + (extraSinks === 1 ? 'sink' : 'sinks') + ')' : '');
        var extSuffix = '';
        if (f.file && f.file !== file) {
          extSuffix = ' (via ' + shortFileLabel(f.file) + (f.location && f.location.line ? ':' + f.location.line : '') + ')';
        }
        var summaryMsg = String(f.severity || '').toUpperCase() + ': ' +
          f.sources.join(', ') + ' \u2192 ' + sinkLabel + extSuffix;
        for (var ti = 0; ti < targets.length; ti++) {
          var t = targets[ti];
          if (t.file !== file || !t.line) continue;
          var line = t.line;
          if (lineCount > 0 && line > lineCount) line = lineCount;
          var mKey = line + '|' + summaryMsg;
          if (seenMarkers[mKey]) continue;
          seenMarkers[mKey] = true;
          var hoverLines = [
            '**' + escapeMarkdownText(String(f.severity || '').toUpperCase()) + '**: ' +
              escapeMarkdownText(f.sources.join(', ')) + ' \u2192 ' + escapeMarkdownText(sinkLabel) +
              (t.indirect && f.file
                ? ' *(sink in ' + escapeMarkdownText(shortFileLabel(f.file)) +
                    (f.location && f.location.line ? ':' + f.location.line : '') + ')*'
                : ''),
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
            var startCol = (typeof t.col === 'number' && t.col >= 0)
              ? Math.max(1, t.col + 1)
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
      if (surfaceViewActive && surfaceEditorMode === 'slice') {
        surfaceEditorMode = 'highlight';
        syncSurfaceEditorView();
      }
      var delta = step < 0 ? -1 : 1;
      if (nextFindingCursor < 0 || nextFindingCursor >= findings.length) {
        nextFindingCursor = delta < 0 ? findings.length - 1 : 0;
      } else {
        nextFindingCursor = (nextFindingCursor + delta + findings.length) % findings.length;
      }
      var target = findings[nextFindingCursor];
      var resolved = resolveFindingEditorTargets(target);
      var jumpFile = resolved.length > 0 ? resolved[0].file : target.file;
      var jumpLine = resolved.length > 0 ? resolved[0].line : (target.location && target.location.line);
      var jumpCol = resolved.length > 0 ? resolved[0].col : (target.location && target.location.col);
      if (jumpFile && folderFiles[jumpFile] != null) {
        if (!activeFile || activeFile.source !== 'input' || activeFile.path !== jumpFile) {
          selectFile(jumpFile, 'input');
        }
      }
      if (uiShell) uiShell.showCodeView();
      layoutEditors();
      if (jumpLine) {
        editor.revealLineInCenter(jumpLine);
        editor.setPosition({ lineNumber: jumpLine, column: Math.max(1, (jumpCol || 0) + 1) });
        editor.focus();
        window.requestAnimationFrame(function () {
          layoutEditors();
          editor.revealLineInCenter(jumpLine);
        });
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

    // --- Surface View & Beautify controls -------------------------------
    var toggleSurfaceBtn = document.getElementById('toggleSurfaceView');
    if (toggleSurfaceBtn) {
      toggleSurfaceBtn.addEventListener('click', function () {
        if (surfaceViewActive) {
          setSurfaceView(false);
          return;
        }
        var stats = getSurfaceFileStats();
        if (!activeFile || activeFile.source !== 'input' || !stats[activeFile.path]) {
          var statKeys = Object.keys(stats).filter(function (k) { return hasOwn(folderFiles, k); });
          statKeys.sort(function (a, b) {
            return (stats[b].sinkCount - stats[a].sinkCount) || (stats[b].stmtCount - stats[a].stmtCount);
          });
          var pick = statKeys[0] ||
            (attackerSliceResults && attackerSliceResults.files && attackerSliceResults.files[0] &&
              hasOwn(folderFiles, attackerSliceResults.files[0].file) ? attackerSliceResults.files[0].file : null);
          if (pick) activeFile = { path: pick, source: 'input' };
        }
        setSurfaceView(true);
        renderFileList();
      });
    }
    var surfaceModeSliceBtn = document.getElementById('surfaceModeSlice');
    var surfaceModeHighlightBtn = document.getElementById('surfaceModeHighlight');
    var surfaceBarCtrlBtn = document.getElementById('surfaceBarCtrlToggle');
    var surfaceViewCloseBtn = document.getElementById('surfaceViewClose');
    if (surfaceModeSliceBtn) {
      surfaceModeSliceBtn.addEventListener('click', function () {
        surfaceEditorMode = 'slice';
        syncSurfaceEditorView();
      });
    }
    if (surfaceModeHighlightBtn) {
      surfaceModeHighlightBtn.addEventListener('click', function () {
        surfaceEditorMode = 'highlight';
        syncSurfaceEditorView();
      });
    }
    if (surfaceBarCtrlBtn) {
      surfaceBarCtrlBtn.addEventListener('click', function () {
        surfaceIncludeControl = !surfaceIncludeControl;
        renderAttackSurface();
        renderInputList();
        syncSurfaceEditorView();
      });
    }
    if (surfaceViewCloseBtn) {
      surfaceViewCloseBtn.addEventListener('click', function () {
        setSurfaceView(false);
      });
    }

    function clearStaleDecorationsBeforeReanalyze() {
      clearSurfaceDecorations();
      editorDecorations = editor.deltaDecorations(editorDecorations, []);
      var m = editor.getModel();
      if (m) monaco.editor.setModelMarkers(m, 'jsanalyze', []);
    }

    var beautifyFileBtn = document.getElementById('beautifyFileBtn');
    if (beautifyFileBtn) {
      beautifyFileBtn.addEventListener('click', function () {
        if (!sanFormat || !activeFile || activeFile.source !== 'input' || !hasOwn(folderFiles, activeFile.path)) {
          return;
        }
        var cur = folderFiles[activeFile.path];
        var formatted = sanFormat.formatCode(activeFile.path, cur);
        if (formatted === cur) return;
        folderFiles[activeFile.path] = formatted;
        if (!surfaceViewActive || surfaceEditorMode === 'highlight') {
          settingEditorValue = true;
          try {
            editor.setValue(formatted);
          } finally {
            settingEditorValue = false;
          }
        }
        clearStaleDecorationsBeforeReanalyze();
        updateBeautifyButtons();
        convertAll();
      });
    }

    var beautifyAllBtn = document.getElementById('beautifyAllBtn');
    if (beautifyAllBtn) {
      beautifyAllBtn.addEventListener('click', function () {
        if (!sanFormat || !folderFiles) return;
        var keys = Object.keys(folderFiles);
        var changed = 0;
        for (var i = 0; i < keys.length; i++) {
          var k = keys[i];
          if (!/\.(html?|m?js|css)$/i.test(k)) continue;
          if (!sanFormat.isMinified(folderFiles[k])) continue;
          var formatted = sanFormat.formatCode(k, folderFiles[k]);
          if (formatted !== folderFiles[k]) {
            folderFiles[k] = formatted;
            changed++;
          }
        }
        if (!changed) return;
        if (activeFile && activeFile.source === 'input' && hasOwn(folderFiles, activeFile.path) &&
            (!surfaceViewActive || surfaceEditorMode === 'highlight')) {
          settingEditorValue = true;
          try {
            editor.setValue(folderFiles[activeFile.path]);
          } finally {
            settingEditorValue = false;
          }
        }
        clearStaleDecorationsBeforeReanalyze();
        updateBeautifyButtons();
        convertAll();
      });
    }

    // --- Curated Demo Presets, Live Search & Reset Demo -----------------
    var ALL_DEMO_PRESETS = Object.create(null);
    (function mergePresetRegistries() {
      var builtinKeys = Object.keys(DEMO_PRESETS);
      for (var bi = 0; bi < builtinKeys.length; bi++) {
        ALL_DEMO_PRESETS[builtinKeys[bi]] = DEMO_PRESETS[builtinKeys[bi]];
      }
      var cdnMap = (typeof window !== 'undefined' && window.SAN_CDN_PRESETS) || null;
      if (cdnMap && typeof cdnMap === 'object') {
        var cdnKeys = Object.keys(cdnMap);
        for (var ci = 0; ci < cdnKeys.length; ci++) {
          ALL_DEMO_PRESETS[cdnKeys[ci]] = cdnMap[cdnKeys[ci]];
        }
      }
    })();

    var demoPresetSelect = document.getElementById('demoPreset');
    var presetSearchInput = document.getElementById('presetSearch');
    var presetCatalog = [];
    var totalPresetCount = 0;
    if (demoPresetSelect) {
      for (var cn = 0; cn < demoPresetSelect.children.length; cn++) {
        var child = demoPresetSelect.children[cn];
        if (child.tagName === 'OPTGROUP') {
          var gOpts = [];
          for (var oi = 0; oi < child.children.length; oi++) {
            var opt = child.children[oi];
            if (opt.tagName !== 'OPTION') continue;
            gOpts.push({ value: opt.value, text: opt.textContent || '' });
            totalPresetCount++;
          }
          presetCatalog.push({ group: child.label || '', options: gOpts });
        } else if (child.tagName === 'OPTION') {
          presetCatalog.push({ group: null, options: [{ value: child.value, text: child.textContent || '' }] });
          totalPresetCount++;
        }
      }
    }

    function filterDemoPresets(rawQuery) {
      if (!demoPresetSelect || !presetCatalog.length) return;
      var curVal = demoPresetSelect.value;
      var tokens = String(rawQuery || '').trim().toLowerCase().split(/\s+/).filter(Boolean);
      while (demoPresetSelect.firstChild) {
        demoPresetSelect.removeChild(demoPresetSelect.firstChild);
      }
      var matchCount = 0;
      var curStillVisible = false;
      for (var ci = 0; ci < presetCatalog.length; ci++) {
        var entry = presetCatalog[ci];
        var matched = [];
        for (var oi = 0; oi < entry.options.length; oi++) {
          var o = entry.options[oi];
          if (tokens.length === 0) {
            matched.push(o);
          } else {
            var hay = (o.text + ' ' + o.value + ' ' + (entry.group || '')).toLowerCase();
            var allHit = true;
            for (var ti = 0; ti < tokens.length; ti++) {
              if (hay.indexOf(tokens[ti]) === -1) { allHit = false; break; }
            }
            if (allHit) matched.push(o);
          }
        }
        if (!matched.length) continue;
        var parentNode = demoPresetSelect;
        if (entry.group != null) {
          var grpEl = document.createElement('optgroup');
          grpEl.label = entry.group + (tokens.length ? ' (' + matched.length + ')' : '');
          demoPresetSelect.appendChild(grpEl);
          parentNode = grpEl;
        }
        for (var mi = 0; mi < matched.length; mi++) {
          var optEl = document.createElement('option');
          optEl.value = matched[mi].value;
          optEl.textContent = matched[mi].text;
          if (matched[mi].value === curVal) {
            optEl.selected = true;
            curStillVisible = true;
          }
          parentNode.appendChild(optEl);
          matchCount++;
        }
      }
      if (matchCount === 0) {
        var noneOpt = document.createElement('option');
        noneOpt.value = '';
        noneOpt.disabled = true;
        noneOpt.selected = true;
        noneOpt.textContent = 'No demos match "' + String(rawQuery || '').trim() + '"';
        demoPresetSelect.appendChild(noneOpt);
      } else if (curStillVisible) {
        demoPresetSelect.value = curVal;
      }
      if (presetSearchInput) {
        presetSearchInput.title = tokens.length
          ? (matchCount + ' / ' + totalPresetCount + ' demos match')
          : ('Filter curated demos by library name, CVE, or pattern (' + totalPresetCount + ' total)');
      }
    }

    function loadDemoPreset(key) {
      var preset = hasOwn(ALL_DEMO_PRESETS, key) ? ALL_DEMO_PRESETS[key] : ALL_DEMO_PRESETS['default'];
      if (!preset) return;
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
        if (demoPresetSelect.value) loadDemoPreset(demoPresetSelect.value);
      });
    }
    if (presetSearchInput) {
      presetSearchInput.addEventListener('input', function () {
        filterDemoPresets(presetSearchInput.value);
      });
    }

    var resetDemoBtn = document.getElementById('resetDemo');
    if (resetDemoBtn) {
      resetDemoBtn.addEventListener('click', function () {
        loadDemoPreset(demoPresetSelect && demoPresetSelect.value ? demoPresetSelect.value : 'default');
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

    // --- Sidebar file filter & Attack Surface segment ------------------
    var fileFilterInput = document.getElementById('fileFilter');
    if (fileFilterInput) {
      fileFilterInput.addEventListener('input', function () {
        fileFilterQuery = fileFilterInput.value || '';
        renderFileList();
      });
    }
    var sidebarFilterAllBtn = document.getElementById('sidebarFilterAll');
    var sidebarFilterSurfaceBtn = document.getElementById('sidebarFilterSurface');
    function setSidebarSurfaceFilter(only) {
      sidebarSurfaceOnly = !!only;
      if (sidebarFilterAllBtn) {
        sidebarFilterAllBtn.classList.toggle('active', !sidebarSurfaceOnly);
        sidebarFilterAllBtn.setAttribute('aria-selected', !sidebarSurfaceOnly ? 'true' : 'false');
      }
      if (sidebarFilterSurfaceBtn) {
        sidebarFilterSurfaceBtn.classList.toggle('active', sidebarSurfaceOnly);
        sidebarFilterSurfaceBtn.setAttribute('aria-selected', sidebarSurfaceOnly ? 'true' : 'false');
      }
      renderInputList();
    }
    if (sidebarFilterAllBtn) {
      sidebarFilterAllBtn.addEventListener('click', function () { setSidebarSurfaceFilter(false); });
    }
    if (sidebarFilterSurfaceBtn) {
      sidebarFilterSurfaceBtn.addEventListener('click', function () { setSidebarSurfaceFilter(true); });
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
      if (uiShell) uiShell.showCodeView();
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

    // --- GitHub repository import modal --------------------------------
    var ghModalCtrl = sanGit ? sanGit.wireGitHubModal({
      onLoaded: async function (files, label) {
        dirHandle = null;
        if (uiShell) uiShell.showCodeView();
        await loadProjectFiles(files, label);
      },
    }) : null;

    // --- Keyboard shortcuts --------------------------------------------
    document.addEventListener('keydown', function (ev) {
      if ((ev.ctrlKey || ev.metaKey) && !ev.shiftKey && !ev.altKey &&
          ev.key && ev.key.toLowerCase() === 'k') {
        if (fileFilterInput) {
          ev.preventDefault();
          if (uiShell) uiShell.ensureSidebarVisible();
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
        var ghModal = document.getElementById('githubModal');
        var modal = document.getElementById('acceptModal');
        if (ghModal && ghModal.style.display !== 'none') {
          if (ghModalCtrl) ghModalCtrl.close();
        } else if (modal && modal.style.display !== 'none') {
          closeCustomModal();
        } else if (newFileRow && newFileRow.classList.contains('visible')) {
          hideNewFileRow();
        }
      }
    });

    // --- Shared project loader -----------------------------------------
    async function loadProjectFiles(filesMap, label) {
      if (diffMode) setDiffMode(false);
      surfaceViewActive = false;
      surfaceEditorMode = 'slice';
      activeSurfaceSourceFilter = 'all';
      activeSurfaceFileFilter = 'all';
      surfaceShowCode = false;
      surfaceFilterQuery = '';
      surfaceHideMinified = false;
      clearSurfaceDecorations();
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
      setSidebarSurfaceFilter(false);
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
      syncSurfaceEditorView();
      updateBeautifyButtons();
      await convertAll();
    }

    async function loadFileList(fileList, label) {
      var loaded = Object.create(null);
      var zipLabel = null;
      for (var i = 0; i < fileList.length; i++) {
        var file = fileList[i];
        var relPath = file.webkitRelativePath || file.name;
        if (/\.zip$/i.test(file.name) && sanGit) {
          try {
            setStatusPill('Extracting ' + file.name + '…', 'running');
            var zBuf = await file.arrayBuffer();
            var zRes = await sanGit.extractZipBuffer(zBuf);
            var zKeys = Object.keys(zRes.files);
            for (var zi = 0; zi < zKeys.length; zi++) {
              loaded[zKeys[zi]] = zRes.files[zKeys[zi]];
            }
            if (!zipLabel) zipLabel = file.name;
          } catch (zErr) {
            setStatusPill('ZIP error: ' + (zErr && zErr.message ? zErr.message : 'invalid archive'), 'warn');
          }
          continue;
        }
        if (!/\.(html?|m?js|css)$/i.test(relPath)) continue;
        loaded[relPath] = await file.text();
      }
      if (!Object.keys(loaded).length) return;
      dirHandle = null;
      var effectiveLabel = (zipLabel && (!label || label === 'Dropped files'))
        ? zipLabel
        : (label || (Object.keys(loaded).length + ' file(s)'));
      await loadProjectFiles(loaded, effectiveLabel);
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

    var downloadPatchBtn = document.getElementById('downloadPatch');
    if (downloadPatchBtn) {
      downloadPatchBtn.addEventListener('click', function () {
        if (!sanGit || !Object.keys(outputFiles).length) return;
        var patch = sanGit.buildUnifiedPatch(folderFiles, outputFiles);
        if (!patch) return;
        var slug = (currentFolderLabel || 'sanitizer-fixes')
          .replace(/[^a-zA-Z0-9._-]+/g, '-')
          .replace(/^-+|-+$/g, '') || 'sanitizer-fixes';
        downloadFile(slug + '.patch', patch, 'text/x-diff');
      });
    }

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
      if (settingEditorValue || !activeFile || activeFile.source !== 'input' ||
          (surfaceViewActive && surfaceEditorMode === 'slice')) {
        return;
      }
      if (folderFiles[activeFile.path] !== undefined) {
        folderFiles[activeFile.path] = editor.getValue();
      }
      updateBeautifyButtons();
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

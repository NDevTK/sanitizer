'use strict';

const { assert, assertEqual } = require('./run.js');
const { analyze } = require('../src/index.js');
const taintReport = require('../consumers/taint-report.js');
const cspDerive = require('../consumers/csp-derive.js');
const domConvert = require('../consumers/dom-convert.js');

const tests = [
  {
    name: 'M20: cross-file HTML DOM schema narrows getElementById, #id/.class/[name] selectors, getElementsByClassName, and getElementsByName',
    async fn() {
      const files = {
        'index.html': [
          '<!DOCTYPE html><html><body>',
          '  <img id="avatar" src="/default.png">',
          '  <iframe id="preview" class="sandbox"></iframe>',
          '  <a id="next" class="nav">Next</a>',
          '  <form name="login"></form>',
          '  <script src="app.js"></script>',
          '</body></html>',
        ].join('\n'),
        'app.js': [
          'const h = location.hash.slice(1);',
          'document.getElementById("avatar").setAttribute("src", h);',
          'document.getElementById("preview").src = h;',
          'document.getElementById("next").href = h;',
          'document.querySelector("#preview").src = h;',
          'document.querySelector(".sandbox").src = h;',
          'document.querySelector("[name=login]").action = h;',
          'document.getElementsByClassName("nav")[0].href = h;',
          'document.getElementsByName("login")[0].action = h;',
        ].join('\n'),
      };
      const rep = await taintReport.analyze(files, { contextUrl: 'https://example.com/' });
      assertEqual(rep.flows.length, 7,
        'all 7 real XSS sinks should fire with 0 FPs on <img id="avatar"> setAttribute("src"), got ' +
        JSON.stringify(rep.flows.map(f => f.sink.prop + '@' + f.sink.targetType)));
      for (const f of rep.flows) {
        assertEqual(f.poc.verdict, 'synthesised');
      }
    },
  },

  {
    name: 'M20: typed Document collections (scripts, links, forms, embeds, images) preserve exact element innerType',
    async fn() {
      const code = [
        'const h = location.hash.slice(1);',
        'document.scripts[0].src = h;',
        'document.links[0].href = h;',
        'for (const f of document.forms) { f.action = h; }',
        'Array.from(document.embeds).forEach(e => { e.src = h; });',
        'document.images[0].src = h;',
        'document.images[0].setAttribute("src", h);',
      ].join('\n');
      const trace = await analyze(code);
      assertEqual(trace.taintFlows.length, 4,
        'scripts/links/forms/embeds should fire 4 flows and document.images should fire 0 FPs, got ' +
        trace.taintFlows.length);
    },
  },

  {
    name: 'M20: cross-file HTML DOM schema routes getElementById writes to exact CSP directives (frame-src, img-src, script-src)',
    async fn() {
      const files = {
        'index.html': [
          '<!DOCTYPE html><html><body>',
          '  <iframe id="embedBox"></iframe>',
          '  <img id="heroImg">',
          '  <script id="dynScript"></script>',
          '  <script src="app.js"></script>',
          '</body></html>',
        ].join('\n'),
        'app.js': [
          'document.getElementById("embedBox").src = "https://frames.example.com/player";',
          'document.getElementById("heroImg").src = "https://pics.example.com/hero.png";',
          'document.getElementById("dynScript").src = "https://cdn.example.com/widget.js";',
        ].join('\n'),
      };
      const csp = await cspDerive.derive(files);
      assert(csp['frame-src'].includes('https://frames.example.com'),
        'getElementById iframe.src feeds frame-src: ' + JSON.stringify(csp['frame-src']));
      assert(csp['img-src'].includes('https://pics.example.com'),
        'getElementById img.src feeds img-src: ' + JSON.stringify(csp['img-src']));
      assert(csp['script-src'].includes('https://cdn.example.com'),
        'getElementById script.src feeds script-src: ' + JSON.stringify(csp['script-src']));
    },
  },

  {
    name: 'M20: cross-file HTML DOM schema enables dom-convert __safeNav protection on getElementById("next").href',
    async fn() {
      const files = {
        'index.html': '<a id="nextLink">Go</a><script src="app.js"></script>',
        'app.js': 'document.getElementById("nextLink").href = location.hash.slice(1);',
      };
      const out = await domConvert.convertProject(files);
      assert(out['app.js'] && out['app.js'].includes('__safeNav'),
        'dom-convert should protect getElementById("nextLink").href using HTML schema: ' + out['app.js']);
    },
  },

  {
    name: 'M20: multi-page HTML tag collisions stay sound (Disjunct) and self-closing HTML event handlers are extracted',
    async fn() {
      const files = {
        'page1.html': '<div class="target"></div><img id="selfImg" onerror="eval(location.hash.slice(1))" />',
        'page2.html': '<a class="target">Link</a><script src="app.js"></script>',
        'app.js': 'document.querySelector(".target").href = location.hash.slice(1);',
      };
      const rep = await taintReport.analyze(files, { contextUrl: 'https://example.com/' });
      const props = rep.flows.map(f => f.sink.prop);
      assert(props.includes('href'),
        'multi-page .target collision (div + a) must soundly catch a.href XSS: ' + JSON.stringify(props));
      assert(props.includes('eval.arg0'),
        'self-closing <img ... onerror="eval(...)" /> must be extracted and caught: ' + JSON.stringify(props));
    },
  },

  {
    name: 'HTML5 detached-subtree domHtml lattice proves script-free fragment queries empty (length 0, item null, index undefined, tagName compare false)',
    async fn() {
      const code = `
        var raw = location.hash.slice(1);
        var esc = raw.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/"/g, "&quot;");
        var frag = document.createDocumentFragment();
        var tmp = frag.appendChild(document.createElement("div"));
        tmp.innerHTML = '<div title="' + esc + '"><span>ok</span></div>';
        var nodes = [];
        var i = tmp.childNodes.length;
        while (i--) {
          nodes.push(tmp.childNodes[i]);
        }
        tmp.textContent = "";
        for (var j = 0; j < nodes.length; j++) {
          frag.appendChild(nodes[j]);
        }
        var scriptsQ = frag.querySelectorAll("script");
        if (scriptsQ.length > 0) eval(raw);
        if (scriptsQ.item(0)) eval(raw);
        if (scriptsQ[0]) eval(raw);

        var div2 = document.createElement("div");
        div2.innerHTML = '<div title="' + esc + '">ok</div>';
        var scriptsT = div2.getElementsByTagName("script");
        if (scriptsT.length > 0) eval(raw);
        if (div2.firstChild && div2.firstChild.nodeName.toLowerCase() === "script") eval(raw);
      `;
      const trace = await analyze(code);
      assertEqual(trace.taintFlows.length, 0,
        'script-free detached fragment and element must prove script queries empty with 0 flows, got ' + trace.taintFlows.length);
    },
  },

  {
    name: 'HTML5 detached-subtree domHtml soundness: post-append mutation, mid-open-tag, implied HTML5 tags, untracked descendant, and opaque-call invalidation',
    async fn() {
      const evalFlows = (tr) => tr.taintFlows.filter(f => f.sink && f.sink.prop === 'eval.arg0');

      // 1. Post-append child mutation must propagate upward to parent fragment.
      const tParent = await analyze(`
        var raw = location.hash.slice(1);
        var frag = document.createDocumentFragment();
        var child = frag.appendChild(document.createElement("div"));
        child.innerHTML = "<script>1</script>";
        if (frag.querySelectorAll("script").length > 0) eval(raw);
      `, { z3: false });
      assertEqual(evalFlows(tParent).length, 1, 'post-append child.innerHTML mutation must invalidate/propagate parent fragment domSubtreeHtml');

      // 2. Mid-open-tag literal "<" before dynamic piece -> TOP (soundly reachable; also flags innerHTML XSS).
      const tMidTag = await analyze(`
        var raw = location.hash.slice(1);
        var esc = raw.replace(/</g, "&lt;");
        var d = document.createElement("div");
        d.innerHTML = "<" + esc + ">x";
        if (d.getElementsByTagName("script").length > 0) eval(raw);
      `, { z3: false });
      assertEqual(evalFlows(tMidTag).length, 1, 'mid-open-tag "<" + esc must widen domHtml to TOP so eval branch stays reachable');
      assert(tMidTag.taintFlows.some(f => f.sink && f.sink.prop === 'innerHTML'),
        'mid-open-tag "<" + esc must also report the innerHTML tag-injection flow');

      // 3. HTML5 §13.2.6 implied/alias tags: </p> creates <p>, <image> parses as <img>.
      const tImplied = await analyze(`
        var raw = location.hash.slice(1);
        var d = document.createElement("div");
        d.innerHTML = "</p><image src=x>";
        if (d.getElementsByTagName("p").length > 0) eval(raw);
        if (d.getElementsByTagName("img").length > 0) eval(raw);
      `, { z3: false });
      assertEqual(evalFlows(tImplied).length, 2, 'HTML5 implied </p> -> p and alias <image> -> img must NOT be refuted');

      // 4. Untracked descendant mutation must soundly invalidate tracked cel: subtrees.
      const tUntracked = await analyze(`
        var raw = location.hash.slice(1);
        var frag = document.createDocumentFragment();
        var a = frag.appendChild(document.createElement("div"));
        a.innerHTML = "<span>ok</span>";
        a.firstChild.innerHTML = "<script>1</script>";
        if (frag.querySelectorAll("script").length > 0) eval(raw);
      `, { z3: false });
      assertEqual(evalFlows(tUntracked).length, 1, 'untracked descendant .innerHTML write must invalidate parent fragment domSubtreeHtml');

      // 5. Passing tracked cel: fragment to an opaque call must invalidate domSubtreeHtml.
      const tOpaque = await analyze(`
        var raw = location.hash.slice(1);
        var frag = document.createDocumentFragment();
        var a = frag.appendChild(document.createElement("div"));
        a.innerHTML = "<span>ok</span>";
        unknownExternalMutator(frag);
        if (frag.querySelectorAll("script").length > 0) eval(raw);
      `, { z3: false });
      assertEqual(evalFlows(tOpaque).length, 1, 'opaque call receiving tracked fragment must invalidate domSubtreeHtml');
    },
  },

  {
    name: 'WHATWG DOM §4.4 return values, DocumentFragment query invariants, and WebIDL length/window invariants stay precise and sound',
    async fn() {
      // appendChild / insertBefore / removeChild return arg0; replaceChild returns arg1;
      // DocumentFragment has no getElementsByTagName; NodeList has "length" in nl === true and nl.window === undefined.
      const precise = `
        var raw = location.hash.slice(1);
        var frag = document.createDocumentFragment();
        var d = document.createElement("div");
        var ret = frag.appendChild(d);
        if (ret.nodeName !== "DIV") eval(raw);
        if (typeof frag.getElementsByTagName !== "undefined") eval(raw);
        var nl = d.querySelectorAll("script");
        if (!("length" in nl)) eval(raw);
        if (nl === nl.window) eval(raw);
      `;
      const tPrecise = await analyze(precise);
      assertEqual(tPrecise.taintFlows.length, 0,
        'DOM §4.4 appendChild return, DocumentFragment query absence, and WebIDL length/window must hold with 0 FPs, got ' + tPrecise.taintFlows.length);

      // Soundness: if code explicitly writes nl.window = nl, nl === nl.window must remain reachable!
      const writtenWindow = `
        var raw = location.hash.slice(1);
        var d = document.createElement("div");
        var nl = d.querySelectorAll("script");
        nl.window = nl;
        if (nl === nl.window) eval(raw);
      `;
      const tWritten = await analyze(writtenWindow);
      assertEqual(tWritten.taintFlows.length, 1,
        'explicit write to nl.window must invalidate unwritten-.window assumption and catch flow');
    },
  },
];

module.exports = { tests };

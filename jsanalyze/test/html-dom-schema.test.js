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

  {
    name: 'WHATWG DOM/HTML5: Document realm singleton identity, ownerDocument, frameset guard, Element.matches("*"), and static HTML attributes + dirty invalidation',
    async fn() {
      // 1. Document realm singletons, ownerDocument, document.document === undefined,
      //    Element.matches("*"), and static HTML NamedNodeMap/Attr reads.
      const files = {
        'index.html': '<!doctype html><html><body><button id="tip" data-mode="safe">Go</button><script src="app.js"></script></body></html>',
        'app.js': [
          'var raw = location.hash.slice(1);',
          'var el = document.getElementById("tip");',
          'if (document.ownerDocument !== null) eval(raw);',
          'if (document.document !== undefined) eval(raw);',
          'if (el.ownerDocument !== document) eval(raw);',
          'if (document.body.ownerDocument !== document) eval(raw);',
          'if (document.documentElement.nodeName !== "HTML") eval(raw);',
          'if (document.body.nodeName !== "BODY") eval(raw);',
          'if (document.implementation.createHTMLDocument("d") === document) eval(raw);',
          'if (!el.matches("*")) eval(raw);',
          'if (el.attributes.length !== 2) eval(raw);',
          'if (el.attributes[0].name !== "id" || el.attributes[0].value !== "tip") eval(raw);',
          'if (el.attributes[1].name !== "data-mode" || el.attributes[1].value !== "safe") eval(raw);',
          'if (el.attributes[1].specified !== true) eval(raw);',
        ].join('\n'),
      };
      const tPrec = await analyze(files, { closedWorld: true, z3: false });
      assertEqual(tPrec.taintFlows.length, 0,
        'all WHATWG DOM/HTML5 singleton and static attribute invariants must hold with 0 flows, got ' + tPrec.taintFlows.length);

      // 2. <frameset> disables assuming document.body.nodeName === "BODY".
      const tFrameset = await analyze({
        'index.html': '<!doctype html><html><frameset></frameset><script src="app.js"></script></html>',
        'app.js': 'if (document.body.nodeName === "FRAMESET") eval(location.hash.slice(1));',
      }, { closedWorld: true, z3: false });
      assertEqual(tFrameset.taintFlows.length, 1,
        'frameset HTML document must not assume document.body is BODY');

      // 3. Soundness: mutating attributes (setAttribute, dataset, delete dataset, opaque call) invalidates static NamedNodeMap.
      const dirtyCases = [
        ['setAttribute', 'el.setAttribute("data-x", "1");'],
        ['dataset write', 'el.dataset.x = "1";'],
        ['delete dataset', 'delete el.dataset.mode;'],
        ['opaque call', 'unknownMutator(el);'],
      ];
      for (const [label, mut] of dirtyCases) {
        const td = await analyze({
          'index.html': '<!doctype html><html><body><button id="tip" data-mode="safe">Go</button><script src="app.js"></script></body></html>',
          'app.js': [
            'var el = document.getElementById("tip");',
            mut,
            'if (el.attributes.length !== 2) eval(location.hash.slice(1));',
          ].join('\n'),
        }, { closedWorld: true, z3: false });
        assertEqual(td.taintFlows.length, 1,
          label + ' must invalidate static el.attributes and keep branch reachable');
      }
    },
  },

  {
    name: 'WHATWG DOM §4.4 & §4.2.10: abstract Node->Element XSS sink polymorphism and DOM collection nodeType narrowing',
    async fn() {
      // 1. Abstract Node (el.firstChild) can be an Element at runtime -> innerHTML, setAttribute, insertAdjacentHTML sinks must fire.
      const tSinks = await analyze([
        'var el = document.getElementById("x");',
        'var h = location.hash.slice(1);',
        'el.firstChild.innerHTML = h;',
        'el.firstChild.setAttribute("onclick", h);',
        'el.firstChild.insertAdjacentHTML("beforeend", h);',
      ].join('\n'), { closedWorld: true, z3: false });
      const props = tSinks.taintFlows.map(f => f.sink.prop).sort();
      assertEqual(props.length, 3, 'all 3 abstract Node->Element sinks must fire: ' + JSON.stringify(props));
      assert(props.includes('innerHTML') && props.includes('setAttribute(onclick)') && props.includes('insertAdjacentHTML.arg1'),
        'expected innerHTML, setAttribute(onclick), insertAdjacentHTML.arg1; got ' + JSON.stringify(props));

      // 2. Non-Node DOM collections have nodeType === undefined and narrow cleanly on `1 === x.nodeType`,
      //    while explicit expando writes to nl.nodeType stay sound.
      const tNarrow = await analyze([
        'var raw = location.hash.slice(1);',
        'var nl = document.querySelectorAll("div");',
        'if (nl.nodeType !== undefined) eval(raw);',
        'var x = raw ? nl : document.createElement("div");',
        'if (x.nodeType === 1 && typeof x.getElementsByTagName === "undefined") eval(raw);',
      ].join('\n'), { closedWorld: true, z3: false });
      assertEqual(tNarrow.taintFlows.length, 0,
        'unwritten NodeList.nodeType is undefined and narrows out on x.nodeType === 1');

      const tExpando = await analyze([
        'var nl = document.querySelectorAll("div");',
        'nl.nodeType = 1;',
        'if (nl.nodeType === 1) eval(location.hash.slice(1));',
      ].join('\n'), { closedWorld: true, z3: false });
      assertEqual(tExpando.taintFlows.length, 1,
        'explicit expando write to nl.nodeType must invalidate unwritten-nodeType assumption');
    },
  },

  {
    name: 'Closed-world WebIDL-disjoint DOM expando keys and detached celchild isolation with attachedToDoc invalidation',
    async fn() {
      // 1. Disjoint prefixed expando key on a DOM node in closed-world HTML starts undefined
      //    and does not return opaque unknown; detached celchild nodes do not inherit unrelated
      //    live-document expando writes, but appending to document.body invalidates detachment.
      const tIsolated = await analyze({
        'index.html': '<!doctype html><html><body><div id="live"></div><script src="app.js"></script></body></html>',
        'app.js': [
          'var raw = location.hash.slice(1);',
          'var k = "jQueryExpando" + Date.now();',
          'var live = document.getElementById("live");',
          'if (live[k] !== undefined) eval(raw);',
          'var d = document.createElement("div");',
          'd.innerHTML = "<span>ok</span>";',
          'var child = d.firstChild;',
          'live[k] = { secret: raw };',
          'if (child[k]) eval(raw);',
        ].join('\n'),
      }, { closedWorld: true, z3: false });
      assertEqual(tIsolated.taintFlows.length, 0,
        'WebIDL-disjoint expando key starts undefined and detached celchild does not observe live-document expandos');

      // 2. Soundness: once detached subtree is attached to document.body, child may share untracked DOM writes.
      const tAttached = await analyze({
        'index.html': '<!doctype html><html><body><div id="live"></div><script src="app.js"></script></body></html>',
        'app.js': [
          'var raw = location.hash.slice(1);',
          'var k = "jQueryExpando" + Date.now();',
          'var d = document.createElement("div");',
          'd.innerHTML = "<span>ok</span>";',
          'var child = d.firstChild;',
          'document.body.appendChild(d);',
          'document.querySelector("span")[k] = raw;',
          'if (child[k]) eval(child[k]);',
        ].join('\n'),
      }, { closedWorld: true, z3: false });
      assert(tAttached.taintFlows.length >= 1,
        'attaching detached subtree to document.body must invalidate celchild isolation');
    },
  },

  {
    name: 'Closed-world static HTML querySelector/querySelectorAll attribute/class/id emptiness folding and soundness invalidations',
    async fn() {
      const baseHtml = '<!doctype html><html><body><div id="out"></div><script src="app.js"></script></body></html>';

      // 1. Absent attributes (including CSS backslash-escaped `ng\:app`, OneOf loops,
      //    absent classes/ids) fold to null / empty NodeList even after unrelated attr writes.
      const tAbsent = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'var raw = location.hash.slice(1);',
          'document.getElementById("out").setAttribute("href", "https://example.com");',
          'document.body.setAttribute("title", "ok");',
          'var sels = ["[ng-app]", "[data-ng-app]", "[ng\\\\:app]", "[x-ng-app]", ".ng-app", "#missing"];',
          'for (var i = 0; i < sels.length; i++) {',
          '  if (document.querySelector(sels[i])) eval(raw);',
          '}',
          'if (document.querySelectorAll("[ng-app], .missing-cls").length > 0) eval(raw);',
        ].join('\n'),
      }, { z3: false });
      assertEqual(tAbsent.taintFlows.length, 0,
        'absent static HTML attributes/classes/ids must fold querySelector to null and querySelectorAll to empty');

      // 2. Valueless boolean attribute `<html ng-app>` MUST NOT fold to null.
      const tBoolAttr = await analyze({
        'index.html': '<!doctype html><html ng-app><body><div id="out"></div><script src="app.js"></script></body></html>',
        'app.js': 'if (document.querySelector("[ng-app]")) eval(location.hash.slice(1));',
      }, { z3: false });
      assertEqual(tBoolAttr.taintFlows.length, 1, 'valueless boolean attribute in HTML must prevent null folding');

      // 3. `getElementById("out").innerHTML = ...` MUST invalidate doc:* folding.
      const tInnerHtml = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'document.getElementById("out").innerHTML = location.hash.slice(1);',
          'if (document.querySelector("[ng-app]")) eval(location.hash.slice(1));',
        ].join('\n'),
      }, { z3: false });
      assert(tInnerHtml.taintFlows.some(f => f.sink && f.sink.kind === 'code'),
        'innerHTML write on getElementById element must invalidate document querySelector null folding');

      // 4. `document.body.setAttribute("ng-app", "")` and `dataset.ngApp = ""` MUST invalidate matching attrs.
      const tBodyAttr = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'document.body.setAttribute("ng-app", "");',
          'if (document.querySelector("[ng-app]")) eval(location.hash.slice(1));',
        ].join('\n'),
      }, { z3: false });
      assertEqual(tBodyAttr.taintFlows.length, 1, 'document.body.setAttribute("ng-app") must invalidate [ng-app] folding');

      const tDataset = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'document.body.dataset.ngApp = "";',
          'if (document.querySelector("[data-ng-app]")) eval(location.hash.slice(1));',
        ].join('\n'),
      }, { z3: false });
      assertEqual(tDataset.taintFlows.length, 1, 'document.body.dataset.ngApp write must invalidate [data-ng-app] folding');

      // 5. Detached element created, given attr, then attached via appendChild MUST invalidate folding.
      const tAppend = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'var d = document.createElement("div");',
          'd.setAttribute("ng-app", "");',
          'document.body.appendChild(d);',
          'if (document.querySelector("[ng-app]")) eval(location.hash.slice(1));',
        ].join('\n'),
      }, { z3: false });
      assertEqual(tAppend.taintFlows.length, 1, 'appendChild onto connected parent must invalidate document querySelector folding');

      // 6. Zero-arg opaque call MUST invalidate doc:* folding.
      const tOpaque = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'externalBootstrap();',
          'if (document.querySelector("[ng-app]")) eval(location.hash.slice(1));',
        ].join('\n'),
      }, { z3: false });
      assertEqual(tOpaque.taintFlows.length, 1, 'zero-arg opaque call must invalidate document querySelector folding');

      // 7. `:not([ng-app])`, comma-branch with bare tag `'div, [ng-app]'`, and `DOMParser` `celdoc:` MUST NOT fold.
      const tEdge = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'var raw = location.hash.slice(1);',
          'if (document.querySelector(":not([ng-app])")) eval(raw);',
          'if (document.querySelector("div, [ng-app]")) eval(raw);',
          'var pdoc = new DOMParser().parseFromString("<div ng-app></div>", "text/html");',
          'if (pdoc.querySelector("[ng-app]")) eval(raw);',
        ].join('\n'),
      }, { z3: false });
      assertEqual(tEdge.taintFlows.length, 3, ':not([attr]), tag comma-branch, and DOMParser celdoc must never fold to null');
    },
  },
  {
    name: 'WHATWG DOM WebIDL completeness (Document extends Node, Event, Selection, Range, HTMLElement, CSSOM) and HTML §3.1.3 non-Element member folding',
    async fn() {
      const baseHtml = '<!doctype html><html><body><input id="in"><div id="out"></div><script src="app.js"></script></body></html>';

      // 1. Standard WHATWG DOM / UI Events / CSSOM WebIDL calls produce zero opaque-call assumptions,
      //    and Document inherits Node while preserving null parentNode/parentElement/ownerDocument.
      const tWebIdl = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'var el = document.getElementById("out");',
          'var inp = document.getElementById("in");',
          'var contains = document.contains(el);',
          'var sel = window.getSelection();',
          'if (sel && sel.rangeCount > 0) { var r = sel.getRangeAt(0); r.setStart(el, 0); sel.removeAllRanges(); sel.addRange(r); }',
          'var cs = window.getComputedStyle(el);',
          'var dur = cs.getPropertyValue("transition-duration");',
          'var cls = el.classList.contains("active");',
          'var h = el.offsetHeight + window.innerHeight + performance.now();',
          'inp.setSelectionRange(0, 1);',
          'el.addEventListener("click", function(e) {',
          '  e.preventDefault();',
          '  e.stopPropagation();',
          '  if (e.defaultPrevented && e.type === "click") { el.focus(); }',
          '});',
          'if (document.parentNode !== null || document.parentElement !== null || document.ownerDocument !== null) {',
          '  eval(location.hash.slice(1));',
          '}',
          'if (document.nodeType !== 9) eval(location.hash.slice(1));',
        ].join('\n'),
      }, { z3: false });
      const opq = tWebIdl.assumptions.filter(a => a.reason === 'opaque-call');
      assertEqual(opq.length, 0,
        'standard Document/Event/Selection/Range/CSSOM/HTMLElement/DOMTokenList WebIDL calls must produce zero opaque-call assumptions, got: ' +
        JSON.stringify(opq.map(a => a.details)));
      assertEqual(tWebIdl.taintFlows.length, 0,
        'Document root-node null invariants (parentNode/parentElement/ownerDocument) and nodeType === 9 must stay exact');

      // 2. WHATWG DOM §4.9: Element-only members on Document, DocumentFragment, Text, Comment fold to undefined.
      const tNonEl = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'var raw = location.hash.slice(1);',
          'if (document.hasAttribute) eval(raw);',
          'if (document.getAttribute) eval(raw);',
          'if (document.matches) eval(raw);',
          'if (document.closest) eval(raw);',
          'if (document.createDocumentFragment().hasAttribute) eval(raw);',
          'if (document.createTextNode("x").getAttribute) eval(raw);',
          'if (document.createComment("c").matches) eval(raw);',
        ].join('\n'),
      }, { z3: false });
      assertEqual(tNonEl.taintFlows.length, 0,
        'Element-only methods on clean Document / DocumentFragment / Text / Comment must fold to undefined');

      // 3. HTML §3.1.3 DOM clobbering soundness: `<form name="hasAttribute">` and `<object id="getAttribute">`
      //    define named properties directly on `document` and MUST NOT fold to undefined.
      const tClobberName = await analyze({
        'index.html': '<!doctype html><html><body><form name="hasAttribute"></form><script src="app.js"></script></body></html>',
        'app.js': 'if (document.hasAttribute) eval(location.hash.slice(1));',
      }, { z3: false });
      assertEqual(tClobberName.taintFlows.length, 1,
        'HTML §3.1.3 <form name="hasAttribute"> must prevent folding document.hasAttribute to undefined');

      const tClobberId = await analyze({
        'index.html': '<!doctype html><html><body><object id="getAttribute"></object><script src="app.js"></script></body></html>',
        'app.js': 'if (document.getAttribute) eval(location.hash.slice(1));',
      }, { z3: false });
      assertEqual(tClobberId.taintFlows.length, 1,
        'HTML §3.1.3 <object id="getAttribute"> must prevent folding document.getAttribute to undefined');

      // 4. Dynamic DOM mutation (`document.body.innerHTML = ...`) can inject `<form name="hasAttribute">`
      //    and MUST invalidate Document Element-only folding.
      const tDynDom = await analyze({
        'index.html': baseHtml,
        'app.js': [
          'document.body.innerHTML = location.hash.slice(1);',
          'if (document.hasAttribute) eval(location.hash.slice(1));',
        ].join('\n'),
      }, { z3: false });
      assert(tDynDom.taintFlows.some(f => f.sink && f.sink.kind === 'code'),
        'dynamic innerHTML write must invalidate Document Element-only member folding');
    },
  },
  {
    name: 'WHATWG HTML §2.5.3: direct current-document URL on HTMLBaseElement.href is inert while modified, cross-origin, and script.src flows still report',
    async fn() {
      // Safe: assigning unmodified current document URL directly to <base href>
      // (including inert createHTMLDocument() base synchronization).
      for (const safeCode of [
        'var d = document.implementation.createHTMLDocument(""); var b = d.createElement("base"); b.href = document.location.href; d.head.appendChild(b);',
        'var b = document.createElement("base"); b.href = location.href;',
        'var b = document.createElement("base"); b.setAttribute("href", document.baseURI);',
        'var b = document.createElement("base"); b.href = document.URL;',
        'var b = document.createElement("base"); b.href = location.origin;',
      ]) {
        const t = await analyze(safeCode, { z3: false });
        assertEqual(t.taintFlows.length, 0, 'direct current-document URL on <base href> must be inert: ' + safeCode);
      }

      // Unsafe: attacker-controlled URL, modified location.href, scheme-only
      // new URL(attacker), disjunct with attacker branch, or <script src>.
      for (const unsafeCode of [
        'document.createElement("base").href = location.hash.slice(1);',
        'document.createElement("base").href = location.href + location.hash;',
        'document.createElement("base").href = location.href.slice(1);',
        'var u = new URL(location.hash.slice(1), location.href); if (u.protocol === "https:") document.createElement("base").href = u.href;',
        'document.createElement("base").href = window.flag ? location.href : location.hash.slice(1);',
        'document.createElement("script").src = location.href;',
        'document.body.innerHTML = location.href;',
      ]) {
        const t = await analyze(unsafeCode, { z3: false });
        assert(t.taintFlows.length >= 1, 'must still flag non-inert base/script/html flow: ' + unsafeCode);
      }
    },
  },
  {
    name: 'WHATWG DOM §1.3 / Selectors Level 4 §3: invalid CSS selectors throw DOMException(SyntaxError) while valid CSS4, escaped, vendor, and forgiving :is()/:where() selectors succeed',
    async fn() {
      // 1. Direct invalid-selector calls definitely throw DOMException("SyntaxError"),
      //    so code after the call inside `try` is unreachable and `catch` is taken.
      for (const badSel of [
        '*,:x',
        "[s!='']:x",
        '',
        '   ',
        'div >',
        '> div',
        'div > > p',
        ':selected',
        ':eq(0)',
        ':not(:x)',
        ':not()',
        ':has(:x)',
        '#123',
        '[a=123]',
        '[a=]',
        'div]',
        'a,,b',
        'div/*c*/p',
        'li:nth-child()',
        'li:nth-child(2n+1 of :x)',
      ]) {
        const code = [
          'var raw = location.hash.slice(1);',
          'var el = document.createElement("div");',
          'var threw = false;',
          'try {',
          '  el.querySelectorAll(' + JSON.stringify(badSel) + ');',
          '  eval(raw);',
          '} catch (e) {',
          '  threw = true;',
          '}',
          'if (!threw) eval(raw);',
        ].join('\n');
        const t = await analyze(code, { z3: false });
        assertEqual(t.taintFlows.length, 0,
          'invalid selector ' + JSON.stringify(badSel) + ' must definitely throw DOMException(SyntaxError)');
      }

      // 2. Indirect `c.call(el, "[s!='']:x")` feature-detection pattern (Sizzle/jQuery)
      //    and `closest`/`matches`/`webkitMatchesSelector`/`msMatchesSelector`.
      const tIndirect = await analyze([
        'var raw = location.hash.slice(1);',
        'var el = document.createElement("div");',
        'var m = el.matches || el.webkitMatchesSelector || el.msMatchesSelector;',
        'var supportsMatches = false;',
        'try {',
        '  m.call(el, "[s!=\'\']:x");',
        '  eval(raw);',
        '} catch (e) {',
        '  supportsMatches = true;',
        '}',
        'if (!supportsMatches) eval(raw);',
        'if (!el.webkitMatchesSelector("*")) eval(raw);',
        'if (!el.msMatchesSelector("*")) eval(raw);',
        'try { el.closest("*,:x"); eval(raw); } catch (e) {}',
      ].join('\n'), { z3: false });
      assertEqual(tIndirect.taintFlows.length, 0,
        'indirect matches.call("[s!=\'\']:x") and closest("*,:x") must definitely throw and webkit/msMatchesSelector("*") must fold to true');

      // 3. Valid CSS Selectors Level 4, escaped idents, namespaces, forgiving
      //    `:is()` / `:where()`, `:has(> .a)`, comments, and vendor pseudos MUST
      //    NOT falsely throw (code after them stays reachable).
      for (const goodSel of [
        '[data-toggle^="button"]',
        '[data-dismiss="alert"]',
        'div > .foo + #bar ~ span[data-x="a" i]:not(.baz, [disabled])',
        ':has(> .a, + .b)',
        ':is(:x, .valid)',
        ':where(:nonexistent)',
        'ng\\:app',
        '#\\31 23',
        'a::before',
        'a:before',
        'input::-webkit-input-placeholder',
        'a:-webkit-any(.b)',
        'div /* comment */ > p',
        'li:nth-child(2n + 1 of .item)',
        'li:nth-last-child(odd)',
        '*|div[|data-x="1"i]',
        'a || b',
        '&:hover',
      ]) {
        const code = [
          'var raw = location.hash.slice(1);',
          'var el = document.createElement("div");',
          'el.querySelectorAll(' + JSON.stringify(goodSel) + ');',
          'eval(raw);',
        ].join('\n');
        const t = await analyze(code, { z3: false });
        assertEqual(t.taintFlows.length, 1,
          'valid selector ' + JSON.stringify(goodSel) + ' must NOT throw');
      }

      // 4. Mixed OneOf (one valid, one invalid) keeps BOTH normal and catch paths reachable.
      const tMixed = await analyze([
        'var raw = location.hash.slice(1);',
        'var el = document.createElement("div");',
        'var s = window.flag ? "div" : "*,:x";',
        'try {',
        '  el.querySelectorAll(s);',
        '  document.body.innerHTML = raw;',
        '} catch (e) {',
        '  eval(raw);',
        '}',
      ].join('\n'), { z3: false });
      assertEqual(tMixed.taintFlows.length, 2,
        'mixed valid/invalid OneOf selector must keep both normal continuation and catch reachable');
    },
  },
  {
    name: 'Multi-HTML isolation: distinct DOM IDs, single-script shared files, unloaded external scripts, and per-document importmaps stay isolated per HTML document',
    async fn() {
      // 1. Distinct DOM schemas: page1.html has <a id="box"> (href is a
      //    navigation sink) while page2.html has <div id="box"> (href is
      //    inert). page1's <a> must NOT leak into page2's script.
      const tDom = await analyze({
        'page1.html': '<!doctype html><html><body><a id="box">Link</a><script src="p1.js"></script></body></html>',
        'p1.js': 'document.getElementById("box").href = location.hash.slice(1);',
        'page2.html': '<!doctype html><html><body><div id="box">Box</div><script src="p2.js"></script></body></html>',
        'p2.js': 'document.getElementById("box").href = location.hash.slice(1);',
      }, { z3: false });
      assert(tDom.taintFlows.some(f => f.sink.location.file === 'p1.js' && f.sink.kind === 'url' && f.sink.prop === 'href'),
        'page1.html <a id="box"> must flag href url sink in p1.js');
      assert(!tDom.taintFlows.some(f => f.sink.location.file === 'p2.js'),
        'page2.html <div id="box"> must NOT inherit page1.html <a id="box">');

      // 2. Single-script HTML page sharing a script with a multi-script HTML
      //    page: page1.html loads only shared.js (grp.length === 1) with
      //    <a id="target">, while page2.html loads [shared.js, extra.js] with
      //    <div id="target">. page1.html must still run its own walk unit so
      //    shared.js's href sink on page1 is detected, and page2's global must
      //    not leak into page1.
      const tShared = await analyze({
        'page1.html': '<!doctype html><html><body><a id="target">Go</a><script src="shared.js"></script></body></html>',
        'page2.html': '<!doctype html><html><body><div id="target">Box</div><script src="extra.js"></script><script src="shared.js"></script></body></html>',
        'extra.js': 'window.__p2Flag = location.hash.slice(1);',
        'shared.js': 'document.getElementById("target").href = location.hash.slice(1);',
      }, { z3: false });
      assert(tShared.taintFlows.some(f => f.sink.location.file === 'shared.js' && f.sink.kind === 'url' && f.sink.prop === 'href'),
        'single-script page1.html must still execute shared.js with page1 DOM schema');

      // 3. Per-document `<script type="importmap">` isolation for both local
      //    and external ES modules sharing the same entry module.
      const tImLocal = await analyze({
        'safe.html': '<!doctype html><html><body><div id="out"></div><script type="importmap">{"imports":{"render":"./safe-render.js"}}</script><script type="module" src="entry.js"></script></body></html>',
        'vuln.html': '<!doctype html><html><body><div id="out"></div><script type="importmap">{"imports":{"render":"./vuln-render.js"}}</script><script type="module" src="entry.js"></script></body></html>',
        'entry.js': 'import { show } from "render"; show(location.hash.slice(1));',
        'safe-render.js': 'export function show(v) { document.getElementById("out").textContent = v; }',
        'vuln-render.js': 'export function show(v) { document.getElementById("out").innerHTML = v; }',
      }, { z3: false });
      assert(tImLocal.taintFlows.some(f => f.sink.location.file === 'vuln-render.js' && f.sink.kind === 'html'),
        'vuln.html importmap must resolve "render" to vuln-render.js even when safe.html also declares "render"');
      assert(!tImLocal.taintFlows.some(f => f.sink.location.file === 'safe-render.js'),
        'safe-render.js must stay clean');

      const tImExt = await analyze({
        'p1.html': '<!doctype html><html><body><div id="out"></div><script type="importmap">{"imports":{"pkg":"https://cdn.a.example/safe.js"}}</script><script type="module" src="app.js"></script></body></html>',
        'p2.html': '<!doctype html><html><body><div id="out"></div><script type="importmap">{"imports":{"pkg":"https://cdn.b.example/sink.js"}}</script><script type="module" src="app.js"></script></body></html>',
        'app.js': 'import { run } from "pkg"; run(location.hash.slice(1));',
      }, {
        z3: false,
        loadExternal(url) {
          if (url === 'https://cdn.a.example/safe.js') {
            return 'export function run(v) { document.getElementById("out").textContent = v; }';
          }
          if (url === 'https://cdn.b.example/sink.js') {
            return 'export function run(v) { document.getElementById("out").innerHTML = v; }';
          }
          return null;
        },
      });
      assert(tImExt.taintFlows.some(f => f.sink.location.file === 'https://cdn.b.example/sink.js'),
        'p2.html external importmap must resolve and fetch https://cdn.b.example/sink.js without collision with p1.html');

      // 4. Per-document unloaded external script & <frameset> isolation:
      //    other.html has an unloaded CDN script and <frameset>, which must
      //    NOT disable normal.html's static HTML DOM/attribute precision.
      const tExtIso = await analyze({
        'other.html': '<!doctype html><html><frameset></frameset><script src="https://cdn.example/missing.js"></script><script src="other.js"></script></html>',
        'other.js': 'if (document.body.nodeName === "FRAMESET") eval(location.hash.slice(1));',
        'normal.html': '<!doctype html><html><body><button id="tip" data-mode="safe">Go</button><script src="normal.js"></script></body></html>',
        'normal.js': [
          'if (document.body.nodeName !== "BODY") document.body.innerHTML = location.hash.slice(1);',
          'if (document.getElementById("tip").attributes[1].value !== "safe") document.body.innerHTML = location.hash.slice(1);',
        ].join('\n'),
      }, { closedWorld: true, z3: false });
      assert(tExtIso.taintFlows.some(f => f.sink.location.file === 'other.js'),
        'frameset on other.html must keep document.body.nodeName === FRAMESET reachable in other.js');
      assert(!tExtIso.taintFlows.some(f => f.sink.location.file === 'normal.js'),
        'frameset and unloaded external script on other.html must NOT poison normal.html DOM precision');
    },
  },

  {
    name: 'WHATWG DOM §4.2.2/§4.9 & HTML §8.1.7.2: static NamedNodeMap/getAttribute, domMainDoc/extDocAdopted, unset GlobalEventHandlers on*, and celchild:cel live domSubtreeHtml',
    async fn() {
      const evalFlows = (tr) => tr.taintFlows.filter(f => f.sink && f.sink.prop === 'eval.arg0');

      // 1. Static HTML NamedNodeMap numeric & Interval indexing + staticDomAttrForId
      //    plus soundness after setAttribute mutation.
      const tAttrs = await analyze({
        'index.html': `<!doctype html><html><body>
          <button id="tip" data-mode="safe">Hover</button>
          <script>
            var raw = location.hash.slice(1);
            var el = document.getElementById("tip");
            var attrs = el.attributes;
            var foundData = false;
            for (var i = 0; i < attrs.length; i++) {
              if (attrs[i].name === "data-title") foundData = true;
            }
            if (foundData) eval(raw);
            if (el.getAttribute("data-title") !== null) eval(raw);
            if (el.getAttribute("data-mode") !== "safe") eval(raw);
            el.setAttribute("data-mode", raw);
            if (el.getAttribute("data-mode") !== "safe") document.body.innerHTML = raw;
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tAttrs).length, 0,
        'unmutated static NamedNodeMap interval read and getAttribute must stay exact');
      assert(tAttrs.taintFlows.some(f => f.sink && f.sink.prop === 'innerHTML'),
        'setAttribute on static id must invalidate per-attr static cache soundly');

      // 2. domMainDoc propagation across parentNode/querySelectorAll/getRootNode/closest
      //    and extDocAdopted soundness when adopting a main-doc node into an external document.
      const tMainDoc = await analyze({
        'index.html': `<!doctype html><html><body>
          <div id="wrap"><button id="tip">Go</button></div>
          <script>
            var raw = location.hash.slice(1);
            var el = document.getElementById("tip");
            if (el.ownerDocument !== document) eval(raw);
            var root = el.getRootNode();
            if (root instanceof ShadowRoot && root.ownerDocument !== document) eval(raw);
            var c = el.closest("div");
            if (c && c.ownerDocument !== document) eval(raw);
            var cl = el.cloneNode(true);
            if (cl.ownerDocument !== document) eval(raw);
            var tn = document.createTextNode("hi");
            if (tn.ownerDocument !== document) eval(raw);
            var unk = window.unknownFactory ? window.unknownFactory() : document.createDocumentFragment();
            unk.appendChild(document.createElement("div"));
            if (el.ownerDocument !== document) eval(raw);
            var ext = document.implementation.createHTMLDocument("");
            var extBase = ext.createElement("base");
            ext.head.appendChild(extBase);
            if (el.ownerDocument !== document) eval(raw);
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tMainDoc).length, 0,
        'domMainDoc must preserve ownerDocument === document across getRootNode, closest, cloneNode, createTextNode, untyped appendChild, and external-only insertions');

      const tAdopted = await analyze({
        'index.html': `<!doctype html><html><body>
          <button id="tip">Go</button>
          <script>
            var raw = location.hash.slice(1);
            var el = document.getElementById("tip");
            var ext = document.implementation.createHTMLDocument("");
            ext.body.appendChild(el);
            if (el.ownerDocument !== document) eval(raw);
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tAdopted).length, 1,
        'adopting a main-doc node into createHTMLDocument().body must set extDocAdopted soundly');

      // 3. WHATWG HTML §8.1.7.2 unset GlobalEventHandlers (`on*`) fold to null/undefined
      //    when no inline or JS on* handler exists, and stay reachable when one does.
      const tOnClean = await analyze({
        'index.html': `<!doctype html><html><body>
          <button id="tip">Go</button>
          <script>
            var raw = location.hash.slice(1);
            var el = document.getElementById("tip");
            if (typeof el.onshow === "function") eval(raw);
            if (typeof document.onclick === "function") eval(raw);
            var d = document.createElement("div");
            d.innerHTML = "<a id='x'>hi</a>";
            document.body.appendChild(d);
            if (typeof document.onshow === "function") eval(raw);
            var d2 = document.createElement("div");
            d2.className = "box";
            document.body.appendChild(d2);
            if (document.hasAttribute) eval(raw);
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tOnClean).length, 0,
        'unset on* GlobalEventHandlers and un-clobbered Document Element-only members must fold after nameless DOM insertions');

      const tOnInline = await analyze({
        'index.html': `<!doctype html><html><body>
          <button id="tip" onclick="1">Go</button>
          <script>
            var raw = location.hash.slice(1);
            var el = document.getElementById("tip");
            if (typeof el.onclick === "function") eval(raw);
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tOnInline).length, 1,
        'inline onclick HTML attribute must keep typeof el.onclick === "function" reachable');

      const tOnDynHtml = await analyze({
        'index.html': `<!doctype html><html><body>
          <div id="box"></div>
          <script>
            var raw = location.hash.slice(1);
            document.getElementById("box").innerHTML = "<img src=x onerror='1'>";
            var img = document.querySelector("img");
            if (img && typeof img.onerror === "function") eval(raw);
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tOnDynHtml).length, 1,
        'innerHTML introducing an onerror attribute must mark onAttr dirty soundly');

      // 4. celchild:cel live domSubtreeHtml across callee-exit GC and textContent,
      //    plus soundness against post-extraction mutation + root textContent reset,
      //    re-parenting mutation, and attached-to-doc mutation.
      const tCelChildClean = await analyze({
        'index.html': `<!doctype html><html><body>
          <script>
            var raw = location.hash.slice(1);
            function makeTip() {
              var f = document.createDocumentFragment();
              var a = f.appendChild(document.createElement("div"));
              a.innerHTML = '<div class="tooltip"><div class="tooltip-inner"></div></div>';
              var n = a.childNodes[0];
              f.textContent = "";
              f.appendChild(n);
              return f.childNodes[0];
            }
            var tip = makeTip();
            tip.querySelectorAll(".tooltip-inner")[0].textContent = raw;
            var f2 = document.createDocumentFragment();
            f2.appendChild(tip);
            var e = Math.random() ? f2 : f2.firstChild;
            if (e.getElementsByTagName && e.getElementsByTagName("script").length > 0) eval(raw);
            if (e.querySelectorAll && e.querySelectorAll("script").length > 0) eval(raw);
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tCelChildClean).length, 0,
        'celchild:cel extracted across function return and mutated with textContent must prove script-free');

      const tCelChildReset = await analyze({
        'index.html': `<!doctype html><html><body>
          <script>
            var raw = location.hash.slice(1);
            var a = document.createElement("div");
            a.innerHTML = "<span>ok</span>";
            var s = a.firstChild;
            s.innerHTML = "<script>1<\\/script>";
            a.textContent = "";
            if (s.getElementsByTagName("script").length > 0) eval(raw);
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tCelChildReset).length, 1,
        'root.textContent = "" after child.innerHTML = "<script>" must NOT resurrect child domSubtreeHtml');

      const tCelChildReparent = await analyze({
        'index.html': `<!doctype html><html><body>
          <script>
            var raw = location.hash.slice(1);
            var a = document.createElement("div");
            a.innerHTML = "<span>ok</span>";
            var s = a.firstChild;
            var b = document.createElement("div");
            b.appendChild(s);
            b.firstChild.innerHTML = "<script>1<\\/script>";
            if (s.getElementsByTagName("script").length > 0) eval(raw);
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tCelChildReparent).length, 1,
        'mutating b.firstChild after b.appendChild(s) must invalidate s via domSubtreeChildren');

      const tCelAttachedDomMut = await analyze({
        'index.html': `<!doctype html><html><body>
          <script>
            var raw = location.hash.slice(1);
            var d = document.createElement("div");
            d.innerHTML = "<span id='x'></span>";
            document.body.appendChild(d);
            document.getElementById("x").innerHTML = "<script>1<\\/script>";
            if (d.getElementsByTagName("script").length > 0) eval(raw);
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      assertEqual(evalFlows(tCelAttachedDomMut).length, 1,
        'mutating document.getElementById("x").innerHTML must invalidate attached cel: domSubtreeHtml');
    },
  },
  {
    name: 'html-dom-schema: CustomElementRegistry.define lifecycle callbacks, static HTML dataset reflection, and domEmpty forEach',
    fn: async () => {
      const fetchTrace = require('../consumers/fetch-trace.js');
      const cspDerive = require('../consumers/csp-derive.js');

      // 1. Custom element with static HTML `data-*` attributes + safe static SVG insertAdjacentHTML
      //    + empty fallback `querySelectorAll('.missing').forEach(...)`.
      const tCe = await analyze({
        'index.html': `<!doctype html><html><body data-env="prod">
          <search-box data-origin="https://api.example.test" data-collection="docs">
            <form><input type="search"></form>
          </search-box>
          <script type="module">
            function init(form, ds) {
              form.insertAdjacentHTML('beforeend', '<svg><path d="M0 0"/></svg>');
              fetch(ds.origin + '/collections/' + ds.collection + '/search?env=' + document.body.dataset.env);
            }
            window.customElements.define('search-box', class extends HTMLElement {
              static observedAttributes = ['data-origin', 'data-theme'];
              connectedCallback() {
                const form = this.querySelector('form');
                if (form && this.dataset.origin && this.getAttribute('data-collection') === 'docs') {
                  init(form, this.dataset);
                }
              }
              attributeChangedCallback(name, oldVal, newVal) {
                if (name === 'data-theme') {
                  document.body.setAttribute('data-active-theme', newVal || '');
                }
              }
            });
            document.querySelectorAll('.nonexistent-form[data-origin]').forEach(f => init(f, f.dataset));
          </script>
        </body></html>`,
      }, { z3: false });
      assertEqual(tCe.warnings.length, 0, 'customElements.define must produce zero warnings');
      const opaqueAssumptions = tCe.assumptions.filter(a => a.reason === 'opaque-call');
      assertEqual(opaqueAssumptions.length, 0, 'super() in HTMLElement subclass must not raise opaque-call');
      const ft = fetchTrace.fromTrace(tCe);
      const urls = ft.map(r => r.url || r.urlPattern);
      assert(urls.includes('https://api.example.test/collections/docs/search?env=prod'),
        'customElement dataset + body.dataset must resolve exact fetch URL, got: ' + JSON.stringify(urls));
      const csp = cspDerive.fromTrace(tCe, { baseOrigin: 'https://app.example.test' });
      assert(csp['connect-src'].includes('https://api.example.test'), 'CSP connect-src must include custom element API origin');
      assert(!csp['connect-src'].includes('*'), 'domEmpty querySelectorAll().forEach() must not widen connect-src to *');

      // 1b. Static HTML `getElementById().dataset` camelCase reflection across non-id HTML insertAdjacentHTML.
      const tIdDs = await analyze({
        'index.html': `<!doctype html><html><body>
          <div id="cfg" data-base-url="https://cfg.example.test"></div>
          <div id="out"></div>
          <script type="module">
            document.getElementById('out').insertAdjacentHTML('beforeend', '<span class="ok">hi</span>');
            fetch(document.getElementById('cfg').dataset.baseUrl + '/health');
          </script>
        </body></html>`,
      }, { z3: false });
      const idUrls = fetchTrace.fromTrace(tIdDs).map(r => r.url || r.urlPattern);
      assert(idUrls.includes('https://cfg.example.test/health'),
        'getElementById().dataset camelCase reflection must resolve exact fetch URL, got: ' + JSON.stringify(idUrls));
      const cspId = cspDerive.fromTrace(tIdDs, { baseOrigin: 'https://app.example.test' });
      assert(cspId['connect-src'].includes('https://cfg.example.test'), 'CSP connect-src must include id dataset origin');

      // 2. Multiple static custom-element instances join all static attribute values soundly.
      const tMulti = await analyze({
        'index.html': `<!doctype html><html><body>
          <api-card data-endpoint="https://a.example.test/v1"></api-card>
          <api-card data-endpoint="https://b.example.test/v2"></api-card>
          <script type="module">
            customElements.define('api-card', class extends HTMLElement {
              connectedCallback() { fetch(this.dataset.endpoint); }
            });
          </script>
        </body></html>`,
      }, { z3: false });
      const cspMulti = cspDerive.fromTrace(tMulti, { baseOrigin: 'https://app.example.test' });
      assert(cspMulti['connect-src'].includes('https://a.example.test'), 'multi-instance custom element must include first origin');
      assert(cspMulti['connect-src'].includes('https://b.example.test'), 'multi-instance custom element must include second origin');

      // 3. Soundness: dynamic attacker HTML injection or dataset mutation MUST invalidate static custom-element attributes.
      const tDyn = await analyze({
        'index.html': `<!doctype html><html><body>
          <nav-el data-url="https://safe.example.test"></nav-el>
          <script>
            document.body.innerHTML = location.hash;
            customElements.define('nav-el', class extends HTMLElement {
              connectedCallback() {
                if (this.dataset.url !== 'https://safe.example.test') {
                  eval(location.search);
                }
              }
            });
          </script>
        </body></html>`,
      }, { z3: false, closedWorld: true });
      const evalHits = tDyn.taintFlows.filter(f => f.sink && f.sink.kind === 'code');
      assertEqual(evalHits.length, 1,
        'dynamic document.body.innerHTML must invalidate static custom-element attributes soundly');
    },
  },
];

module.exports = { tests };

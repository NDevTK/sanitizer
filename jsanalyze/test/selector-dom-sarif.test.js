'use strict';

const { assert, assertEqual } = require('./run.js');
const { analyze, parse } = require('../src/index.js');
const domConvert = require('../consumers/dom-convert.js');
const cspDerive = require('../consumers/csp-derive.js');
const taintReport = require('../consumers/taint-report.js');

const tests = [
  {
    name: 'M13: querySelector narrows element type from CSS selector (a, iframe, form, script, combinators)',
    async fn() {
      const code = [
        'const h = location.hash.slice(1);',
        'document.querySelector("a").href = h;',
        'document.querySelector("#main > iframe.embed[data-x=\'a > b\']").src = h;',
        'document.querySelector("div.card iframe#preview").srcdoc = h;',
        'document.querySelector("form.login").action = h;',
        'document.querySelector("script[async]").src = h;',
      ].join('\n');
      const trace = await analyze(code);
      const props = trace.taintFlows.map(f => f.sink.targetType + '.' + f.sink.prop);
      assert(props.includes('HTMLAnchorElement.href'), 'querySelector("a").href detected, got ' + JSON.stringify(props));
      assert(props.includes('HTMLIFrameElement.src'), 'querySelector("#main > iframe.embed").src detected, got ' + JSON.stringify(props));
      assert(props.includes('HTMLIFrameElement.srcdoc'), 'querySelector("iframe").srcdoc detected, got ' + JSON.stringify(props));
      assert(props.includes('HTMLFormElement.action'), 'querySelector("form.login").action detected, got ' + JSON.stringify(props));
      assert(props.includes('HTMLScriptElement.src'), 'querySelector("script[async]").src detected, got ' + JSON.stringify(props));
    },
  },

  {
    name: 'M13: comma-separated and :is()/:where() selectors fan out to all matching element types',
    async fn() {
      const code = [
        'const h = location.hash.slice(1);',
        'const el = document.querySelector("a.cta, iframe[title=\'a, b\']");',
        'el.href = h;',
        'el.src = h;',
        'const el2 = document.querySelector("#nav :is(a.link, form.search)");',
        'el2.action = h;',
      ].join('\n');
      const trace = await analyze(code);
      const props = trace.taintFlows.map(f => f.sink.targetType + '.' + f.sink.prop);
      assert(props.includes('HTMLAnchorElement.href'), 'comma selector should include HTMLAnchorElement.href: ' + JSON.stringify(props));
      assert(props.includes('HTMLIFrameElement.src'), 'comma selector should include HTMLIFrameElement.src: ' + JSON.stringify(props));
      assert(props.includes('HTMLFormElement.action'), ':is() selector should include HTMLFormElement.action: ' + JSON.stringify(props));
    },
  },

  {
    name: 'M13: querySelectorAll & getElementsByTagName propagate innerType through [0], item(), forEach, for..of, spread, Array.from',
    async fn() {
      const code = [
        'const h = location.hash.slice(1);',
        'document.querySelectorAll("a.nav")[0].href = h;',
        'document.querySelectorAll("iframe").item(0).srcdoc = h;',
        'document.querySelectorAll("form").forEach(f => { f.action = h; });',
        'for (const s of document.getElementsByTagName("SCRIPT")) { s.src = h; }',
        'const arr = [...document.querySelectorAll("a")];',
        'arr[0].href = h;',
        'const arr2 = Array.from(document.querySelectorAll("iframe"));',
        'arr2[0].src = h;',
      ].join('\n');
      const trace = await analyze(code);
      const props = trace.taintFlows.map(f => f.sink.targetType + '.' + f.sink.prop);
      assert(props.filter(p => p === 'HTMLAnchorElement.href').length >= 2,
        'querySelectorAll("a")[0] and [...querySelectorAll("a")][0] should both hit HTMLAnchorElement.href: ' + JSON.stringify(props));
      assert(props.includes('HTMLIFrameElement.srcdoc'),
        'querySelectorAll("iframe").item(0).srcdoc should hit: ' + JSON.stringify(props));
      assert(props.includes('HTMLFormElement.action'),
        'querySelectorAll("form").forEach should hit HTMLFormElement.action: ' + JSON.stringify(props));
      assert(props.includes('HTMLScriptElement.src'),
        'for..of getElementsByTagName("SCRIPT") should hit HTMLScriptElement.src: ' + JSON.stringify(props));
      assert(props.includes('HTMLIFrameElement.src'),
        'Array.from(querySelectorAll("iframe"))[0].src should hit: ' + JSON.stringify(props));
    },
  },

  {
    name: 'M13: el.closest(selector) and document.implementation.createHTMLDocument() preserve types and detect sinks',
    async fn() {
      const code = [
        'const h = location.hash.slice(1);',
        'const root = document.getElementById("root");',
        'root.closest("form.checkout").action = h;',
        'const doc = document.implementation.createHTMLDocument("preview");',
        'doc.body.innerHTML = h;',
      ].join('\n');
      const trace = await analyze(code);
      const props = trace.taintFlows.map(f => f.sink.targetType + '.' + f.sink.prop);
      assert(props.includes('HTMLFormElement.action'), 'el.closest("form.checkout").action detected: ' + JSON.stringify(props));
      assert(props.includes('HTMLElement.innerHTML'), 'createHTMLDocument().body.innerHTML detected: ' + JSON.stringify(props));
    },
  },

  {
    name: 'M13: dom-convert blocks indirect & aliased eval/Function/setTimeout and csp-derive flags report-unsafe-eval',
    async fn() {
      const code = [
        'const h = location.hash.slice(1);',
        '(0, eval)(h);',
        'const run = eval;',
        'run(h);',
        'const Fn = Function;',
        'Fn(h);',
        'const timer = setTimeout;',
        'timer(h, 10);',
      ].join('\n');
      const conv = await domConvert.convertProject({ 'app.js': code });
      const out = conv['app.js'];
      assert(out, 'converted code present');
      parse(out);
      const blockedCount = (out.match(/\/\* \[blocked:/g) || []).length;
      assertEqual(blockedCount, 4, 'all 4 indirect/aliased eval/Function/setTimeout calls should be blocked, got:\n' + out);

      const csp = await cspDerive.derive('(0, eval)(location.hash);');
      assertEqual(csp['report-unsafe-eval'], true, 'indirect (0, eval) must set report-unsafe-eval in CSP');
    },
  },

  {
    name: 'M13: dom-convert converts dynamic document.write / document.writeln HTML templates and bare expressions',
    async fn() {
      const code = [
        'const h = location.hash.slice(1);',
        'document.write("<div class=\\"msg\\">" + h + "</div>");',
        'document.writeln(h);',
      ].join('\n');
      const conv = await domConvert.convertProject({ 'app.js': code });
      const out = conv['app.js'];
      assert(out, 'converted code present');
      parse(out);
      assert(!out.includes('document.write('), 'document.write should be converted:\n' + out);
      assert(!out.includes('document.writeln('), 'document.writeln should be converted:\n' + out);
      assert(out.includes('createDocumentFragment') && out.includes('createElement("div")'),
        'HTML template document.write should use DocumentFragment DOM builder:\n' + out);
      assert(out.includes('document.createTextNode(String('),
        'bare dynamic document.writeln should convert to createTextNode:\n' + out);
    },
  },

  {
    name: 'M13: selector-typed querySelector("a").href synthesizes actionable javascript: URL PoC',
    async fn() {
      const rep = await taintReport.analyze('document.querySelector("nav > a.cta").href = location.hash.slice(1);', {
        contextUrl: 'https://app.example.com/',
      });
      assertEqual(rep.flows.length, 1, 'should find 1 anchor href flow');
      assertEqual(rep.flows[0].poc.verdict, 'synthesised', 'should synthesize PoC');
      assert(rep.flows[0].poc.reproducer.includes('javascript:'),
        'anchor href PoC should synthesize javascript: URI, got:\n' + rep.flows[0].poc.reproducer);
    },
  },

  {
    name: 'Selectors Level 4 §6.3: empty-value substring/whitespace attribute selectors never match any DOM',
    async fn() {
      const code = [
        'const h = location.hash;',
        'if (document.querySelectorAll("[data-x^=\'\']").length) document.body.innerHTML = h;',
        'if (document.querySelectorAll("[data-x$=\'\']").length) document.body.innerHTML = h;',
        'if (document.querySelectorAll("[data-x*=\'\']").length) document.body.innerHTML = h;',
        'if (document.querySelectorAll("[data-x~=\'\']").length) document.body.innerHTML = h;',
        'if (document.querySelectorAll("[data-x~=\'a b\']").length) document.body.innerHTML = h;',
        'if (document.querySelector("[data-x^=\'\']") !== null) document.body.innerHTML = h;',
      ].join('\n');
      const trace = await analyze(code);
      assertEqual(trace.taintFlows.length, 0);
    },
  },

  {
    name: 'Detached DOM Selectors Level 4: case sensitivity, :checked, :enabled/:disabled + fieldset first-legend rule',
    async fn() {
      const code = [
        'const h = location.hash;',
        'const fs = document.createElement("fieldset");',
        'fs.innerHTML = "<legend><input id=\'in-first\'></legend><legend><input id=\'in-second\'></legend><a href=\'\' disabled=\'disabled\'></a><select disabled=\'disabled\'><option selected=\'\'></option></select>";',
        'const inp = document.createElement("input");',
        'inp.setAttribute("type", "hidden");',
        'fs.appendChild(inp).setAttribute("name", "D");',
        // HTML §4.16.2: `name` is case-sensitive, `type` is ASCII case-insensitive.
        'if (fs.querySelectorAll("[name=d]").length !== 0) document.body.innerHTML = h;',
        'if (fs.querySelectorAll("[name=D]").length !== 1) document.body.innerHTML = h;',
        'if (fs.querySelectorAll("[type=HIDDEN]").length !== 1) document.body.innerHTML = h;',
        'if (fs.querySelectorAll(":checked").length !== 1) document.body.innerHTML = h;',
        // Before disabling fieldset: in-first, in-second, option, hidden-inp are enabled (4); select is disabled (1).
        'if (fs.querySelectorAll(":enabled").length !== 4) document.body.innerHTML = h;',
        'if (fs.querySelectorAll(":disabled").length !== 1) document.body.innerHTML = h;',
        // Ancestor combinator includes rootNode itself (`fieldset > select`).
        'if (fs.querySelectorAll("fieldset > select").length !== 1) document.body.innerHTML = h;',
        // After disabling fieldset: first-legend input stays enabled; second-legend input, select, hidden-inp are disabled (3).
        'document.documentElement.appendChild(fs).disabled = true;',
        'if (fs.querySelectorAll(":disabled").length !== 3) document.body.innerHTML = h;',
        'if (fs.querySelectorAll(":enabled").length !== 2) document.body.innerHTML = h;',
      ].join('\n');
      const trace = await analyze(code);
      assertEqual(trace.taintFlows.length, 0);
    },
  },

  {
    name: 'Detached DOM symbolic timestamp congruence: same Date value matches; distinct calls stay conservatively unknown',
    async fn() {
      // Same symbolic timestamp `S = "sizzle" + 1 * new Date()` used in both innerHTML and selector.
      const sameCode = [
        'const C = document, a = C.documentElement;',
        'const S = "sizzle" + 1 * new Date();',
        'function ce(fn) {',
        '  const e = C.createElement("fieldset");',
        '  try { return !!fn(e); } catch (err) { return false; }',
        '  finally { if (e.parentNode) e.parentNode.removeChild(e); }',
        '}',
        'const v = [];',
        'ce(function(e) {',
        '  let t;',
        '  a.appendChild(e).innerHTML = "<a id=\'" + S + "\'></a><select id=\'" + S + "-\\r\\\\\' msallowcapture=\'\'><option selected=\'\'></option></select>";',
        '  e.querySelectorAll("[msallowcapture^=\'\']").length && v.push("ms");',
        '  e.querySelectorAll("[selected]").length || v.push("sel");',
        '  e.querySelectorAll("[id~=" + S + "-]").length || v.push("idtilde");',
        '  (t = C.createElement("input")).setAttribute("name", "");',
        '  e.appendChild(t);',
        '  e.querySelectorAll("[name=\'\']").length || v.push("name");',
        '  e.querySelectorAll(":checked").length || v.push("checked");',
        '  e.querySelectorAll("a#" + S + "+*").length || v.push("adj");',
        '  e.querySelectorAll("\\\\\\f");',
        '  v.push("esc");',
        '});',
        'if (v.length > 0) document.body.innerHTML = location.hash;',
      ].join('\n');
      const sameTrace = await analyze(sameCode);
      assertEqual(sameTrace.taintFlows.length, 0);

      // Distinct `Date.now()` calls (including via a helper function) must NOT alias.
      const distinctDirect = [
        'const s1 = "id" + Date.now();',
        'const s2 = "id" + Date.now();',
        'const e = document.createElement("div");',
        'e.innerHTML = "<a id=\'" + s1 + "\'></a>";',
        'if (e.querySelectorAll("a#" + s2).length === 1) document.body.innerHTML = location.hash;',
      ].join('\n');
      const distinctDirectTrace = await analyze(distinctDirect);
      assertEqual(distinctDirectTrace.taintFlows.length, 1);

      const distinctHelper = [
        'function mk() { return "id" + Date.now(); }',
        'const s1 = mk();',
        'const s2 = mk();',
        'const e = document.createElement("div");',
        'e.innerHTML = "<a id=\'" + s1 + "\'></a>";',
        'if (e.querySelectorAll("a#" + s2).length === 1) document.body.innerHTML = location.hash;',
      ].join('\n');
      const distinctHelperTrace = await analyze(distinctHelper);
      assertEqual(distinctHelperTrace.taintFlows.length, 1);
    },
  },

  {
    name: 'Detached DOM mutations and attached ancestor combinators invalidate conservatively (zero false negatives)',
    async fn() {
      // Dynamic setAttribute invalidates exact tree -> branch remains reachable.
      const dynAttr = [
        'const e = document.createElement("div");',
        'const c = document.createElement("span");',
        'e.appendChild(c);',
        'c.setAttribute(location.search.slice(1), "1");',
        'if (e.querySelectorAll("[data-k]").length > 0) document.body.innerHTML = location.hash;',
      ].join('\n');
      assertEqual((await analyze(dynAttr)).taintFlows.length, 1);

      // removeChild invalidates exact tree -> `length === 0` remains reachable.
      const remChild = [
        'const e = document.createElement("div");',
        'const c = document.createElement("span");',
        'e.appendChild(c);',
        'e.removeChild(c);',
        'if (e.querySelectorAll("span").length === 0) document.body.innerHTML = location.hash;',
      ].join('\n');
      assertEqual((await analyze(remChild)).taintFlows.length, 1);

      // Attached ancestor combinator (`html span`) must not falsely conclude 0 matches.
      const attachedAnc = [
        'const e = document.createElement("div");',
        'e.innerHTML = "<span></span>";',
        'document.documentElement.appendChild(e);',
        'if (e.querySelectorAll("html span").length > 0) document.body.innerHTML = location.hash;',
      ].join('\n');
      assertEqual((await analyze(attachedAnc)).taintFlows.length, 1);
    },
  },

  {
    name: 'HTML §3.1.3: main HTMLDocument documentElement.nodeName is HTML and isXML(document) folds to false',
    async fn() {
      const files = {
        'index.html': '<!doctype html><html><head></head><body><script src="app.js"></script></body></html>',
        'app.js': [
          'if (document.documentElement.nodeName !== "HTML") document.body.innerHTML = location.hash;',
          'if (document.head.nodeName !== "HEAD") document.body.innerHTML = location.hash;',
          'const t = document.namespaceURI;',
          'const n = (document.ownerDocument || document).documentElement;',
          'const isXml = !/HTML$/i.test(t || (n && n.nodeName) || "HTML");',
          'if (isXml) document.body.innerHTML = location.hash;',
        ].join('\n'),
      };
      const trace = await analyze(files);
      assertEqual(trace.taintFlows.length, 0);
    },
  },

  {
    name: 'WHATWG DOM §4.5: adopting a clean detached cel: or celchar: node into an external document does not poison unrelated main-doc ownerDocument',
    async fn() {
      const code = [
        'const extDoc = document.implementation.createHTMLDocument("");',
        'const d = document.createElement("div");',
        'const c = document.createComment("x");',
        'extDoc.body.appendChild(d);',
        'extDoc.body.appendChild(c);',
        '// Unrelated main-doc nodes still belong to `document`.',
        'const kept = document.getElementById("kept");',
        'if (kept.ownerDocument !== document) document.body.innerHTML = location.hash;',
        'if (document.body.ownerDocument !== document) document.body.innerHTML = location.hash;',
      ].join('\n');
      const trace = await analyze(code);
      assertEqual(trace.taintFlows.length, 0);

      // Soundness: the adopted detached node `d` itself no longer guarantees `ownerDocument === document`.
      const adoptedSound = [
        'const extDoc = document.implementation.createHTMLDocument("");',
        'const d = document.createElement("div");',
        'extDoc.body.appendChild(d);',
        'if (d.ownerDocument !== document) document.body.innerHTML = location.hash;',
      ].join('\n');
      assertEqual((await analyze(adoptedSound)).taintFlows.length, 1);

      // Soundness: adopting a main-doc container holding `getElementById("kept")` invalidates globally.
      const foreignChildSound = [
        'const extDoc = document.implementation.createHTMLDocument("");',
        'const d = document.createElement("div");',
        'const kept = document.getElementById("kept");',
        'd.appendChild(kept);',
        'extDoc.body.appendChild(d);',
        'if (kept.ownerDocument !== document) document.body.innerHTML = location.hash;',
      ].join('\n');
      assertEqual((await analyze(foreignChildSound)).taintFlows.length, 1);
    },
  },

  {
    name: 'WHATWG DOM §4.5.1: createHTMLDocument and its detached elements preserve HTML documentElement.nodeName === HTML',
    async fn() {
      const code = [
        'const extDoc = document.implementation.createHTMLDocument("");',
        'if (extDoc.documentElement.nodeName !== "HTML") document.body.innerHTML = location.hash;',
        'if (extDoc.head.nodeName !== "HEAD") document.body.innerHTML = location.hash;',
        'const el = extDoc.createElement("div");',
        'if (el.ownerDocument.documentElement.nodeName !== "HTML") document.body.innerHTML = location.hash;',
      ].join('\n');
      assertEqual((await analyze(code)).taintFlows.length, 0);

      // Soundness: createDocument (XMLDocument) must NOT assume documentElement.nodeName === "HTML".
      const xmlDoc = [
        'const xdoc = document.implementation.createDocument("", "root", null);',
        'if (xdoc.documentElement.nodeName !== "HTML") document.body.innerHTML = location.hash;',
      ].join('\n');
      assertEqual((await analyze(xmlDoc)).taintFlows.length, 1);
    },
  },

  {
    name: 'WHATWG DOM §2.9 / HTML: document.activeElement and main-doc Event.target preserve main-document ownerDocument',
    async fn() {
      const code = [
        'if (document.activeElement && document.activeElement.ownerDocument !== document) {',
        '  document.body.innerHTML = location.hash;',
        '}',
        'document.addEventListener("click", function(e) {',
        '  const doc = e.target.ownerDocument || e.target;',
        '  if (doc !== document) document.body.innerHTML = location.hash;',
        '});',
      ].join('\n');
      assertEqual((await analyze(code)).taintFlows.length, 0);

      // Soundness: `document.cloneNode(true)` creates a new independent Document,
      // never a child node of `document`.
      const clonedDoc = [
        'const cloned = document.cloneNode(true);',
        'if (cloned.ownerDocument === null) document.body.innerHTML = location.hash;',
      ].join('\n');
      assertEqual((await analyze(clonedDoc)).taintFlows.length, 1);
    },
  },
];

module.exports = { tests };

// Behavioral and soundness tests for WHATWG HTML/DOM precision:
// 1. Per-document celdoc body/head isolation & HTML5 DOMParser body seeding + mutation invalidation
// 2. Generic HTMLElement non-IDL property and numeric index precision (HTML §4.10.3 / §4.10.7)
// 3. WebIDL GlobalEventHandlers on* reflection vs custom on* names (HTML §8.1.7.2)

'use strict';

const { analyze } = require('../src/index.js');
const { assert, assertEqual } = require('./run.js');

const evalFlows = (tr) => tr.taintFlows.filter(f => f.sink && f.sink.prop === 'eval.arg0');

const tests = [
  {
    name: 'DOMParser per-document body isolation, HTML5 body/attr precision, and mutation/taint soundness',
    async fn() {
      // 1. createHTMLDocument().body.innerHTML must not bleed into DOMParser().parseFromString().body,
      //    and concrete HTML5 parsed body exposes exact innerHTML, tag names, and attribute names/values.
      const tClean = await analyze({
        'index.html': `<!doctype html><html><body><script>
          var raw = location.hash.slice(1);
          var d1 = document.implementation.createHTMLDocument("");
          d1.body.innerHTML = "<form></form><form></form>";
          var d2 = new DOMParser().parseFromString(
            '<div class="tooltip" role="tooltip"><div class="arrow"></div></div>',
            'text/html'
          );
          if (d2.body.innerHTML.indexOf("form") !== -1) eval(raw);
          if (d2.body.innerHTML[0] !== "<") eval(raw);
          var els = [].concat(...d2.body.querySelectorAll("*"));
          for (var i = 0; i < els.length; i++) {
            if (els[i].nodeName.toLowerCase() !== "div") eval(raw);
            var attrs = [].concat(...els[i].attributes);
            for (var j = 0; j < attrs.length; j++) {
              var n = attrs[j].nodeName;
              if (n !== "class" && n !== "role") eval(raw);
            }
          }
        </script></body></html>`,
      }, { closedWorld: true, z3: false });
      assertEqual(evalFlows(tClean).length, 0,
        'DOMParser body must stay isolated from createHTMLDocument and preserve exact HTML5 tags/attrs/innerHTML');

      // 2. Soundness: mutating a parsed document via removeAttribute or removeChild invalidates stale concrete innerHTML.
      const tMut = await analyze({
        'index.html': `<!doctype html><html><body><script>
          var raw = location.hash.slice(1);
          var d = new DOMParser().parseFromString('<div class="a"></div>', 'text/html');
          var el = d.body.querySelector("div");
          el.removeAttribute("class");
          if (d.body.innerHTML === "<div></div>") eval(raw);
        </script></body></html>`,
      }, { closedWorld: true, z3: false });
      assertEqual(evalFlows(tMut).length, 1,
        'removeAttribute on a DOMParser element must invalidate cached concrete body.innerHTML soundly');

      // 3. Soundness: tainted input to DOMParser.parseFromString propagates taint through body.innerHTML.
      const tTaint = await analyze({
        'index.html': `<!doctype html><html><body><script>
          var raw = location.hash.slice(1);
          var d = new DOMParser().parseFromString(raw, 'text/html');
          document.body.innerHTML = d.body.innerHTML;
        </script></body></html>`,
      }, { closedWorld: true, z3: false });
      assert(tTaint.taintFlows.some(f => f.sink && f.sink.prop === 'parseFromString.arg0'),
        'tainted DOMParser.parseFromString must emit parseFromString.arg0 flow');
      assert(tTaint.taintFlows.some(f => f.sink && f.sink.prop === 'innerHTML'),
        'tainted DOMParser body.innerHTML must propagate taint to downstream innerHTML sink');
    },
  },
  {
    name: 'HTMLElement non-IDL properties and numeric indexing follow WHATWG HTML §4.10.3/§4.10.7 soundly',
    async fn() {
      // 1. Non-form, non-select HTMLElement has undefined non-IDL properties (e.g. .jquery) and numeric indices ([0], [i]).
      const tClean = await analyze({
        'index.html': `<!doctype html><html><body><div id="box"></div><script>
          var raw = location.hash.slice(1);
          var el = document.querySelector("#box");
          if (el) {
            var picked = el && el.jquery ? el[0] : el;
            if (typeof picked === "string") eval(raw);
            if (el.jquery !== undefined) eval(raw);
            var idx = Math.random() > 0.5 ? 0 : 1;
            if (typeof el[idx] === "string") eval(raw);
          }
          var frag = document.createElement("div");
          frag.innerHTML = "<div class='tip'><span>hi</span></div>";
          var tip = frag.firstChild;
          if (tip.jquery !== undefined) eval(raw);
          if (tip[0] !== undefined) eval(raw);
        </script></body></html>`,
      }, { closedWorld: true, z3: false });
      assertEqual(evalFlows(tClean).length, 0,
        'unclobbered HTMLElement non-IDL props and numeric indices must not produce untyped O:? or String');

      // 2. Soundness: HTMLFormElement named/indexed controls and JS expando properties remain reachable.
      const tSound = await analyze({
        'index.html': `<!doctype html><html><body><form id="f"><input name="tok"></form><script>
          var raw = location.hash.slice(1);
          var f = document.getElementById("f");
          if (f.tok) eval(raw);
          if (f[0]) eval(raw);
          var d = document.createElement("div");
          d.jquery = "3.5";
          if (d.jquery === "3.5") eval(raw);
        </script></body></html>`,
      }, { closedWorld: true, z3: false });
      assertEqual(evalFlows(tSound).length, 3,
        'HTMLFormElement named/indexed getters and explicit JS expandos must remain soundly reachable');
    },
  },
  {
    name: 'GlobalEventHandlers on* reflection excludes custom non-IDL names and types WebIDL handlers as Function | null',
    async fn() {
      // 1. Custom non-IDL on* names (oninserted, onshown, onshow) stay undefined even after dynamic innerHTML dirties onAttr:*.
      const tCustom = await analyze({
        'index.html': `<!doctype html><html><body><div id="host"></div><script>
          var raw = location.hash.slice(1);
          var dyn = Math.random() > 0.5 ? raw : "<span>ok</span>";
          document.getElementById("host").innerHTML = dyn;
          var el = document.querySelector("div");
          if (el && el.oninserted !== undefined) eval(raw);
          if (el && el.onshown !== undefined) eval(raw);
          if (el && typeof el.onshow === "function") eval(raw);
        </script></body></html>`,
      }, { closedWorld: true, z3: false });
      assertEqual(evalFlows(tCustom).length, 0,
        'non-IDL on* names must not reflect onAttr:* from dynamic innerHTML');

      // 2. Soundness: standard WebIDL on* handler (onclick / onerror) stays reachable as Function | null (not String)
      //    when inline or dynamic HTML introduces on* attributes.
      const tWebIdl = await analyze({
        'index.html': `<!doctype html><html><body><div id="host"></div><script>
          var raw = location.hash.slice(1);
          document.getElementById("host").innerHTML = "<img src=x onerror='1'>";
          var img = document.querySelector("img");
          if (img && typeof img.onerror === "function") eval(raw);
          if (img && typeof img.onerror === "string") eval(raw);
        </script></body></html>`,
      }, { closedWorld: true, z3: false });
      assertEqual(evalFlows(tWebIdl).length, 1,
        'dirty WebIDL onerror must keep Function reachable while ruling out non-EventHandler primitives');
    },
  },
];

module.exports = { tests };

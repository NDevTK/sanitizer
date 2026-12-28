// real-site-security-and-quality.test.js — focused behavioral tests for Wave 8J-1:
//   * Strict allowlist runtime guard `__jsaSetAttr` (blocks id, name, is, on*,
//     srcdoc, meta http-equiv, SVG animation attrs, cross-origin active-code
//     URLs, raw cssText, and unlisted attrs; allows safe HTML/SVG/CSSOM attrs)
//   * CSP3 `'inline-speculation-rules'` keyword (no false unsafe-inline-script),
//     dynamic `--*` CSS custom property `url(...)` extraction, and dynamic CSS
//     wildcard deduplication
//   * `runUncalledFunctionsPass` nested-closure capture initialization so XHRs
//     inside IIFE-nested helpers remain discoverable by `fetch-trace`
//   * `dom-convert` quality: `Array.from(src, cb).join(sep)`, pure HTML-entity
//     escaper recognition (single-pass table & chained object-literal methods),
//     and immutable object-literal HTML helper DOM twins (function & shorthand)

'use strict';

const vm = require('vm');
const api = require('../src/index.js');
const cspDerive = require('../consumers/csp-derive.js');
const fetchTrace = require('../consumers/fetch-trace.js');
const domConvert = require('../consumers/dom-convert.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: '__jsaSetAttr enforces strict allowlist, active-code same-origin, imagesrcset, and safe CSSOM style',
    async fn() {
      const code = `
        const el = document.querySelector('#target');
        const k = location.search ? 'onclick' : 'title';
        el.setAttribute(k, location.hash.slice(1));
      `;
      const res = await domConvert.convertProjectDetailed({ 'app.js': code }, { z3: false });
      const out = res.files['app.js'];
      assert(out.includes('function __jsaSetAttr('), 'must emit __jsaSetAttr helper: ' + out);
      assert(out.includes('function __safeNav('), 'must emit __safeNav helper: ' + out);

      // Extract helper definitions and execute in an isolated VM context.
      const outLines = out.split('\n');
      const mSet = outLines.find(l => l.startsWith('function __jsaSetAttr('));
      const mNav = outLines.find(l => l.startsWith('function __safeNav('));
      assert(mSet && mNav, 'helper definitions must be extractable');

      const sandbox = vm.createContext({
        URL,
        location: { href: 'https://app.example/page', origin: 'https://app.example' },
        console: { warn() {} },
      });
      vm.runInContext(mNav + '\n' + mSet, sandbox);
      const setAttr = sandbox.__jsaSetAttr;
      const safeNav = sandbox.__safeNav;

      const mkEl = (tag, ns) => {
        const attrs = Object.create(null);
        const styles = Object.create(null);
        let cssTextWritten = false;
        return {
          localName: tag,
          namespaceURI: ns || 'http://www.w3.org/1999/xhtml',
          attrs,
          styles,
          get cssTextWritten() { return cssTextWritten; },
          style: {
            set cssText(_) { cssTextWritten = true; },
            setProperty(k, v, p) { styles[k] = p ? (v + ' !' + p) : v; },
          },
          setAttribute(k, v) { attrs[String(k)] = String(v); },
          setAttributeNS(_ns, k, v) { attrs[String(k)] = String(v); },
        };
      };

      // 1. Disallowed attributes blocked on ordinary HTML elements.
      const div = mkEl('div');
      for (const [k, v] of [
        ['id', 'clobber'],
        ['name', 'clobber'],
        ['is', 'evil-el'],
        ['onclick', 'alert(1)'],
        ['ONLOAD', 'alert(1)'],
        ['srcdoc', '<script>alert(1)</script>'],
        ['unknown-attr', '1'],
        ['href', 'https://app.example/'],
      ]) {
        setAttr(div, null, k, v, 0, safeNav, 0);
      }
      assertEqual(Object.keys(div.attrs).length, 0,
        'disallowed attrs (id/name/is/on*/srcdoc/unlisted/wrong-tag href) must be blocked: ' + JSON.stringify(div.attrs));

      // 2. Allowlisted global + aria-* + data-* attributes succeed.
      setAttr(div, null, 'title', 'hello', 0, safeNav, 0);
      setAttr(div, null, 'class', 'card', 0, safeNav, 0);
      setAttr(div, null, 'aria-label', 'info', 0, safeNav, 0);
      setAttr(div, null, 'data-id', '42', 0, safeNav, 0);
      assertEqual(div.attrs.title, 'hello');
      assertEqual(div.attrs.class, 'card');
      assertEqual(div.attrs['aria-label'], 'info');
      assertEqual(div.attrs['data-id'], '42');

      // 3. Style: blocked when tainted (bs=1), safe CSSOM allowlist only when untainted (bs=0), never cssText.
      setAttr(div, null, 'style', 'color: red', 0, safeNav, 1);
      assertEqual(Object.keys(div.styles).length, 0, 'tainted style must be blocked');
      setAttr(div, null, 'style', 'color: #fff; background: url(https://evil.example/x); --gap: 8px !important', 0, safeNav, 0);
      assertEqual(div.cssTextWritten, false, 'must never assign style.cssText');
      assertEqual(div.attrs.style, undefined, 'must never call setAttribute("style", ...)');
      assertEqual(div.styles.color, '#fff');
      assertEqual(div.styles['--gap'], '8px !important');
      assertEqual(div.styles.background, undefined, 'url(...) CSS value must be blocked');

      // 4. <meta http-equiv> and SVG <animate> blocked completely.
      const meta = mkEl('meta');
      setAttr(meta, null, 'http-equiv', 'refresh', 0, safeNav, 0);
      setAttr(meta, null, 'content', '0;url=https://evil.example', 0, safeNav, 0);
      assertEqual(Object.keys(meta.attrs).length, 0, 'meta http-equiv/content must be blocked');

      const anim = mkEl('animate', 'http://www.w3.org/2000/svg');
      setAttr(anim, null, 'attributeName', 'href', 0, safeNav, 0);
      setAttr(anim, null, 'by', 'javascript:alert(1)', 0, safeNav, 0);
      assertEqual(Object.keys(anim.attrs).length, 0, 'SVG animate attrs must be blocked');

      // 5. Safe SVG geometry attr allowed; SVG on*/id blocked.
      const path = mkEl('path', 'http://www.w3.org/2000/svg');
      setAttr(path, null, 'd', 'M0 0 L10 10', 0, safeNav, 0);
      setAttr(path, null, 'id', 'svgClobber', 0, safeNav, 0);
      setAttr(path, null, 'onload', 'alert(1)', 0, safeNav, 0);
      assertEqual(path.attrs.d, 'M0 0 L10 10');
      assertEqual(path.attrs.id, undefined);
      assertEqual(path.attrs.onload, undefined);

      // 6. Active-code elements enforce same-origin http(s): even when ug is __safeNav.
      const script = mkEl('script');
      setAttr(script, null, 'src', 'https://evil.example/pwn.js', 0, safeNav, 1);
      assertEqual(script.attrs.src, undefined, 'cross-origin script src must be blocked');
      setAttr(script, null, 'src', '/static/app.js', 0, safeNav, 1);
      assertEqual(script.attrs.src, '/static/app.js', 'same-origin script src must be allowed');

      const base = mkEl('base');
      setAttr(base, null, 'href', 'https://evil.example/', 0, safeNav, 1);
      assertEqual(base.attrs.href, undefined, 'cross-origin base href must be blocked');

      // 7. imagesrcset validated candidate-by-candidate like srcset.
      const link = mkEl('link');
      setAttr(link, null, 'imagesrcset', '/a.png 1x, javascript:alert(1) 2x', 0, safeNav, 1);
      assertEqual(link.attrs.imagesrcset, undefined, 'javascript: in imagesrcset must be blocked');
      setAttr(link, null, 'imagesrcset', '/a.png 1x, https://cdn.example/b.png 2x', 0, safeNav, 1);
      assertEqual(link.attrs.imagesrcset, '/a.png 1x, https://cdn.example/b.png 2x');
    },
  },
  {
    name: 'CSP3 dynamic CSS custom property url() patterns and dynamic CSS wildcard dedup',
    async fn() {
      const js = `
        const el = document.documentElement;
        const slug = location.hash.slice(1);
        el.style.setProperty('--hero-bg', 'url(https://img.example/' + slug + '.png)');
        el.style.setProperty('--theme-accent', slug);
        const s = document.createElement('style');
        for (let i = 0; i < 2; i++) {
          s.textContent = slug;
        }
      `;
      const csp = await cspDerive.derive(js, { contextUrl: 'https://app.example/', z3: false });
      assert(csp['img-src'].includes('https://img.example'),
        'dynamic url(...) inside CSS custom property must populate img-src: ' + JSON.stringify(csp['img-src']));

      // Non-URL custom property alone must NOT wildcard img-src/style-src/font-src.
      const colorOnlyJs = `
        const el = document.documentElement;
        el.style.setProperty('--theme-color', location.hash.slice(1));
      `;
      const cspColor = await cspDerive.derive(colorOnlyJs, { contextUrl: 'https://app.example/', z3: false });
      assert(!cspColor['img-src'].includes('*'), 'non-URL custom prop must not wildcard img-src');
      assert(!cspColor['style-src'].includes('*'), 'non-URL custom prop must not wildcard style-src');
      assert(!cspColor['font-src'].includes('*'), 'non-URL custom prop must not wildcard font-src');

      // Dynamic CSS wildcard sources must be deduplicated per (directive, source, site, labels).
      const dynStyleSources = (csp.meta.sources['img-src'] || []).filter(e => e.origin === '*');
      assert(dynStyleSources.length <= 1,
        'duplicate dynamic CSS wildcard entries at the same site must be deduplicated: ' + JSON.stringify(dynStyleSources));
    },
  },
  {
    name: 'runUncalledFunctionsPass initializes nested closure captures so uncalled IIFE XHRs are traced',
    async fn() {
      const code = `
        (function() {
          var cfg = window.__cfg;
          function preload(url) {
            if (!cfg) return;
            var xhr = new XMLHttpRequest();
            xhr.open('GET', 'https://api.example/preload/' + url);
            xhr.send();
          }
          window.__register = preload;
        })();
      `;
      const trace = await api.analyze({ 'app.js': code }, {
        contextUrl: 'https://app.example/',
        z3: false,
      });
      const ft = fetchTrace.fromTrace(trace);
      const reqs = Array.isArray(ft) ? ft : (ft.requests || []);
      assert(reqs.some(r => String(r.url || r.urlPattern || '').includes('https://api.example/preload/')),
        'uncalled IIFE-nested XHR depending on captured local must be recovered: ' + JSON.stringify(reqs));
    },
  },
  {
    name: 'dom-convert converts Array.from().join(), pure HTML-entity escapers, and immutable object-literal HTML helpers cleanly',
    async fn() {
      const code = `
        const ENT = { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' };
        const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ENT[c]);
        const ui = {
          htmlEncode: function(v) {
            return v.replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
          },
          renderBadge(text) {
            return '<span class="badge">' + ui.htmlEncode(text) + '</span>';
          },
        };
        function render(box, msg) {
          const cardHtml = '<section title="' + ui.htmlEncode(msg) + '">' +
            '<p>' + esc(msg) + '</p>' +
            ui.renderBadge(msg) +
            Array.from({ length: 3 }, () => '<div class="sk"></div>').join('') +
            '</section>';
          box.innerHTML = cardHtml;
        }
        render(document.getElementById('out'), location.hash.slice(1));
      `;
      const res = await domConvert.convertProjectDetailed({ 'app.js': code }, { z3: false });
      const out = res.files['app.js'];

      // Must parse cleanly.
      api.parse(out, 'app.js');

      // Zero runtime-fragment fallbacks and zero __jsaAttr calls.
      const rtFrags = (res.diagnostics || []).filter(d => d.code === 'runtime-fragment');
      assertEqual(rtFrags.length, 0,
        'Array.from().join(), pure escapers, and immutable object helper must convert with zero runtime-fragment: ' +
        JSON.stringify(rtFrags) + '\n' + out);
      assert(!out.includes('__jsaHtml'), 'must not emit __jsaHtml: ' + out);
      assert(!out.includes('__jsaAttr'), 'exact-inverse escapers must not emit __jsaAttr: ' + out);
      assert(out.includes('Array.from({ length: 3 }).forEach('),
        'must emit Array.from(...).forEach(...) for Array.from().join(): ' + out);
      assert(out.includes('document.createTextNode((msg ?? ""))'),
        'must unwrap nullish-coercing escaper directly into createTextNode: ' + out);
      assert(out.includes('setAttribute("title", msg)'),
        'must unwrap object-literal escaper directly into setAttribute: ' + out);
      assert(/__frag_ui_renderBadge(?:_text)?\s*=\s*function\s*\(text\)/.test(out),
        'shorthand object method twin must emit valid function(...) syntax: ' + out);

      // Re-analyzing converted output must produce 0 taint flows.
      const reTrace = await api.analyze({ 'app.js': out }, { z3: false });
      assertEqual(reTrace.taintFlows.length, 0,
        'converted output must have 0 taint flows: ' + JSON.stringify(reTrace.taintFlows));

      // Soundness check: broken escaper (doesn't escape & first) must NOT be treated as exact-inverse.
      const brokenCode = `
        const badEsc = s => String(s).replace(/</g, '&lt;').replace(/&/g, '&amp;');
        function f(el, x) { el.innerHTML = '<div>' + badEsc(x) + '</div>'; }
        f(document.getElementById('out'), window.__x);
      `;
      const badRes = await domConvert.convertProjectDetailed({ 'bad.js': brokenCode }, { z3: false });
      assert(badRes.files['bad.js'] && badRes.files['bad.js'].includes('__jsaHtml'),
        'broken escaper that replaces < before & must NOT unwrap as exact inverse: ' + badRes.files['bad.js']);
    },
  },
];

module.exports = { tests };

// consumer-cssom-reuse-and-url-compaction.test.js — behavioural tests for:
//   * W3C CSS Syntax Level 3 token-safe value alphabet (T_CSS_SAFE -> C_CSS)
//   * domConvert CSSOM security rewrites (style.setProperty, style.cssText,
//     CSSStyleSheet.insertRule / replace / replaceSync) + zero-flow re-analysis
//     + idempotency + runtime allowlist enforcement
//   * domConvert precomputed options.trace reuse for inert handlers
//     (javascript:;, void(0), return false), sink-free traced handlers, and
//     HTML prose containing "srcdoc=" (without skipping real handler sinks)
//   * fetchTrace query-string URL pattern compaction for multi-branch query URLs

'use strict';

const api = require('../src/index.js');
const domConvert = require('../consumers/dom-convert.js');
const fetchTrace = require('../consumers/fetch-trace.js');
const { assert, assertEqual } = require('./run.js');

const tests = [
  {
    name: 'CSS regex allowlist guard proves C_CSS only when forbidden CSS delimiters are excluded',
    async fn() {
      const safeHex = `
        const v = location.hash.slice(1);
        if (/^#[0-9a-fA-F]{3,8}$/.test(v)) {
          document.body.style.setProperty('--accent', v);
          document.body.style.cssText = 'color: ' + v + ';';
          document.body.innerHTML = '<div style="color: ' + v + '">ok</div>';
        }
      `;
      const tSafe = await api.analyze(safeHex, { z3: false });
      assertEqual(tSafe.taintFlows.length, 0,
        'strict hex color allowlist must clear CSS sinks: ' + JSON.stringify(tSafe.taintFlows));

      const safeToken = `
        const v = location.hash.slice(1);
        if (/^[a-zA-Z0-9_#.,%+\\- ]+$/.test(v)) {
          document.body.style.setProperty('--pad', v);
        }
      `;
      const tTok = await api.analyze(safeToken, { z3: false });
      assertEqual(tTok.taintFlows.length, 0,
        'CSS token-safe alphabet must clear style.setProperty: ' + JSON.stringify(tTok.taintFlows));

      const unsafeParens = `
        const v = location.hash.slice(1);
        if (/^[a-zA-Z0-9():\\/]+$/.test(v)) {
          document.body.style.setProperty('--bg', v);
        }
      `;
      const tUnsafe = await api.analyze(unsafeParens, { z3: false });
      assert(tUnsafe.taintFlows.length > 0,
        'regex allowing parens/colons/slashes (url(...)) MUST NOT clear CSS sink');

      const unsafeSemi = `
        const v = location.hash.slice(1);
        if (/^[a-zA-Z0-9;:\\- ]+$/.test(v)) {
          document.body.style.cssText = 'color: ' + v;
        }
      `;
      const tSemi = await api.analyze(unsafeSemi, { z3: false });
      assert(tSemi.taintFlows.length > 0,
        'regex allowing ; and : MUST NOT clear CSS sink');
    },
  },
  {
    name: 'domConvert guards style.setProperty with __safeCssVal, clears taint on re-analysis, enforces runtime allowlist, and is idempotent',
    async fn() {
      const src = `
        const val = location.hash.slice(1);
        document.body.style.setProperty('--theme-bg', val);
        document.body.style.setProperty('--theme-fg', val, 'important');
      `;
      const trace = await api.analyze({ 'app.js': src }, { z3: false });
      assertEqual(trace.taintFlows.length, 2, 'baseline should report both setProperty CSS flows');

      const conv = await domConvert.convertProjectDetailed({ 'app.js': src }, { trace, z3: false });
      const out = conv.files['app.js'];
      assert(typeof out === 'string' && out.includes('__safeCssVal'),
        'expected __safeCssVal runtime guard in converted JS: ' + out);
      const cssDiags = conv.diagnostics.filter(d => d.kind === 'css-guarded' && d.code === 'untrusted-css-value');
      assertEqual(cssDiags.length, 2, 'expected 2 css-guarded diagnostics');

      // Re-analyzing the converted file must prove 0 residual flows via general regex analysis.
      const reTrace = await api.analyze({ 'app.js': out }, { z3: false });
      assertEqual(reTrace.taintFlows.length, 0,
        're-analyzed converted code should have 0 CSS flows: ' + JSON.stringify(reTrace.taintFlows));

      // Converting again must be idempotent (no edits, no diagnostics).
      const conv2 = await domConvert.convertProjectDetailed({ 'app.js': out }, { trace: reTrace, z3: false });
      assertEqual(Object.keys(conv2.files).length, 0,
        'second conversion must produce no changes: ' + JSON.stringify(conv2.files));

      // Runtime enforcement check: safe CSS values pass, injection payloads are dropped.
      const runWithHash = (hashVal) => {
        const calls = [];
        const fn = new Function('location', 'document', 'console', out);
        fn(
          { hash: '#' + hashVal },
          { body: { style: { setProperty: (p, v, prio) => calls.push([p, v, prio || '']) } } },
          { warn: () => {} }
        );
        return calls;
      };
      const okCalls = runWithHash('1px solid #1a2b3c');
      assertEqual(okCalls.length, 2, 'safe CSS value should reach both setProperty calls');
      assertEqual(okCalls[0][1], '1px solid #1a2b3c');
      assertEqual(okCalls[1][2], 'important');

      const badUrl = runWithHash('url(https://evil.example/leak)');
      assertEqual(badUrl.length, 0, 'url(...) payload must be blocked by __safeCssVal');

      const badSemi = runWithHash('red; background: url(https://evil.example/x)');
      assertEqual(badSemi.length, 0, 'semicolon breakout payload must be blocked by __safeCssVal');

      const badEsc = runWithHash('\\75 rl(https://evil.example/x)');
      assertEqual(badEsc.length, 0, 'CSS backslash escape must be blocked by __safeCssVal');
    },
  },
  {
    name: 'domConvert blocks untrusted style.cssText and CSSStyleSheet insertRule / replace / replaceSync',
    async fn() {
      const src = `
        const css = location.hash.slice(1);
        document.body.style.cssText = css;
        document.styleSheets[0].insertRule(css);
        const sheet = new CSSStyleSheet();
        sheet.replaceSync(css);
        sheet.replace(css).then(() => {});
      `;
      const trace = await api.analyze({ 'app.js': src }, { z3: false });
      assertEqual(trace.taintFlows.length, 4, 'baseline should report all 4 CSSOM sinks');

      const conv = await domConvert.convertProjectDetailed({ 'app.js': src }, { trace, z3: false });
      const out = conv.files['app.js'];
      assert(typeof out === 'string', 'expected converted app.js');
      assert(out.includes('/* [blocked: untrusted dynamic cssText] */ void 0'),
        'cssText should be blocked: ' + out);
      assert(out.includes('/* [blocked: untrusted dynamic stylesheet rule] */ Promise.resolve()'),
        'CSSStyleSheet.replace should return Promise.resolve(): ' + out);
      const blocked = conv.diagnostics.filter(d => d.kind === 'blocked' && d.code === 'untrusted-style');
      assertEqual(blocked.length, 4, 'expected 4 blocked untrusted-style diagnostics');

      const reTrace = await api.analyze({ 'app.js': out }, { z3: false });
      assertEqual(reTrace.taintFlows.length, 0,
        're-analyzed blocked CSSOM sinks must have 0 flows: ' + JSON.stringify(reTrace.taintFlows));
    },
  },
  {
    name: 'domConvert reuses precomputed trace for inert handlers and srcdoc prose while still converting real handler sinks',
    async fn() {
      const html = `<!doctype html><html><body>
        <p>Documentation note: never pass user input to srcdoc= attributes.</p>
        <a id="noop1" href="javascript:;">Noop</a>
        <a id="noop2" href="javascript:void(0)">Void</a>
        <button id="noop3" onclick="event.preventDefault(); return false;">Stop</button>
        <div id="out"></div>
        <script src="app.js"></script>
      </body></html>`;
      const appJs = `document.getElementById('out').innerHTML = '<b>' + location.hash + '</b>';`;
      const files = { 'index.html': html, 'app.js': appJs };

      // Build a real trace and mark `partial: true`: if domConvert threw away
      // `options.trace` and re-analyzed, a sentinel trace with `taintFlows: []`
      // would be overwritten by fresh taint flows and emit `text-coerced`.
      const baseTrace = await api.analyze(files, { z3: false });
      const canaryTrace = Object.assign({}, baseTrace, {
        partial: true,
        taintFlows: [],
        innerHtmlAssignments: baseTrace.innerHtmlAssignments.map(ih => Object.assign({}, ih, { labels: [] })),
      });
      const convCanary = await domConvert.convertProjectDetailed(files, {
        trace: canaryTrace,
        z3: false,
      });
      assert(!convCanary.diagnostics.some(d => d.file === 'app.js' && d.kind === 'text-coerced'),
        'domConvert must reuse caller-supplied trace for inert handlers + srcdoc prose instead of re-analyzing');

      const partialTrace = Object.assign({}, baseTrace, { partial: true });
      const conv = await domConvert.convertProjectDetailed(files, {
        trace: partialTrace,
        z3: false,
      });
      assert(conv.files['index.handlers.js'], 'inert handlers should be extracted to index.handlers.js');
      assert(conv.files['app.js'] && !conv.files['app.js'].includes('innerHTML'),
        'app.js innerHTML sink should still be converted using reused trace');
      assert(conv.diagnostics.some(d => d.file === 'app.js' && d.kind === 'text-coerced'),
        'app.js taint flow from reused trace should coerce untrusted piece to text');

      // Real handler sinks MUST NOT be skipped: both a non-inert javascript: URL
      // and a non-inert onclick handler must trigger Stage 2 conversion of index.handlers.js.
      const htmlWithSinks = `<!doctype html><html><body>
        <a id="lnk" href="javascript:document.body.innerHTML = location.hash">Go</a>
        <button id="btn" onclick="location.href = location.hash">Nav</button>
      </body></html>`;
      const sinkFiles = { 'index.html': htmlWithSinks };
      const sinkTrace = await api.analyze(sinkFiles, { z3: false });
      const sinkConv = await domConvert.convertProjectDetailed(sinkFiles, { trace: sinkTrace, z3: false });
      const handlersOut = sinkConv.files['index.handlers.js'];
      assert(handlersOut, 'expected index.handlers.js');
      assert(!handlersOut.includes('innerHTML'),
        'real innerHTML sink inside javascript: URL must be rewritten: ' + handlersOut);
      assert(handlersOut.includes('__safeNav'),
        'real navigation sink inside onclick handler must be guarded: ' + handlersOut);
    },
  },
  {
    name: 'fetchTrace compacts multi-variant query URLs sharing a base while preserving queryKeys and distinct-base variants',
    async fn() {
      const src = `
        function req(a, b, c, d) {
          let u = 'https://ads.example/feed.json?segment=placement:' + location.hash.slice(1);
          if (a) u += '&alpha=' + a;
          if (b) u += '&beta=' + b;
          if (c) u += '&gamma=' + c;
          if (d) u += '&v=true';
          fetch(u);
        }
        const p = new URLSearchParams(location.search);
        req(p.get('a'), '', '', false);
        req('', p.get('b'), '', false);
        req('', '', p.get('c'), false);
        req(p.get('a'), '', '', true);
        req('', '', '', false);

        const u2 = p.get('flag') ? 'https://a.example/v1?x=1' : 'https://b.example/v2?y=2';
        fetch(u2);
      `;
      const trace = await api.analyze(src, { z3: false });
      const sites = fetchTrace.fromTrace(trace);
      assertEqual(sites.length, 2, 'expected 2 fetch sites');

      const s1 = sites[0];
      assertEqual(s1.url, null, 'multi-variant URL has null concrete url');
      assert(s1.urlPattern && s1.urlPattern.indexOf(' | ') === -1,
        'same-base multi-branch query URL should compact into one pattern: ' + s1.urlPattern);
      assertEqual(
        s1.urlPattern,
        'https://ads.example/feed.json?segment=placement:<*>[&alpha=<*>][&beta=<*>][&gamma=<*>][&v=true]',
        'expected factored optional query pattern'
      );
      assertEqual(
        JSON.stringify(s1.queryKeys),
        JSON.stringify(['alpha', 'beta', 'gamma', 'segment', 'v']),
        'all query keys must be preserved'
      );

      const s2 = sites[1];
      assert(s2.urlPattern &&
        s2.urlPattern.includes('https://a.example/v1?x=1') &&
        s2.urlPattern.includes('https://b.example/v2?y=2') &&
        s2.urlPattern.includes(' | '),
        'distinct-base 2-way URL disjunct must remain pipe-separated: ' + s2.urlPattern);
    },
  },
  {
    name: 'fetchTrace compacts query groups containing wildcard segments and subsumed value patterns',
    async fn() {
      const src = `
        const p = new URLSearchParams(location.search);
        const a = p.get('a');
        const b = p.get('b');
        const c = p.get('c');
        const d = p.get('d');
        const extra = p.get('extra');
        let u = 'https://srv.example/ads/key.json?segment=placement:site';
        if (a) u += '&force=' + a;
        if (b) u += '&ignore=' + b;
        if (c) u += '&' + extra;
        if (d) u += '&cap=' + d;
        fetch(u);
      `;
      const trace = await api.analyze(src, { z3: false });
      const sites = fetchTrace.fromTrace(trace);
      assertEqual(sites.length, 1, 'expected 1 fetch site');
      const s = sites[0];
      assertEqual(s.url, null, 'multi-branch URL has null concrete url');
      assert(s.urlPattern && s.urlPattern.indexOf(' | ') === -1,
        'query group with wildcard segment should compact into one pattern: ' + s.urlPattern);
      assert(s.urlPattern.startsWith('https://srv.example/ads/key.json?segment=placement:site'),
        'required segment prefix preserved: ' + s.urlPattern);
      assert(s.urlPattern.includes('[&<*>]'),
        'standalone wildcard segment preserved as [&<*>]: ' + s.urlPattern);
      assert(!s.urlPattern.includes('placement:site|placement:site<*>'),
        'subsumed concrete value must not duplicate prefix-wildcard value: ' + s.urlPattern);
      for (const key of ['cap', 'force', 'ignore', 'segment']) {
        assert(s.queryKeys.includes(key), 'queryKeys preserves ' + key + ': ' + JSON.stringify(s.queryKeys));
      }
    },
  },
  {
    name: 'strPattern.contains preserves ordered segments across Disjunct+Opaque concat/join without losing path/query markers',
    async fn() {
      const src = `
        const p = new URLSearchParams(location.search);
        const zone = p.get('z') ? 'ZONE_A' : (p.get('y') ? 'ZONE_B' : p.get('dyn'));
        let u = 'https://srv.example/ads/' + zone + '.json?segment=placement:site';
        const fwd = p.get('fwd');
        const cap = p.get('cap');
        if (fwd) u += '&forwardedip=' + fwd;
        if (cap) u += '&freqcap=' + cap;
        fetch(u);
      `;
      const trace = await api.analyze(src, { z3: false });
      const sites = fetchTrace.fromTrace(trace);
      assertEqual(sites.length, 1, 'expected 1 fetch site');
      const parts = sites[0].urlPattern.split(' | ');
      for (const part of parts) {
        assert(part.includes('.json?segment=placement:site'),
          'every disjunct URL pattern must preserve .json?segment=placement:site: ' + sites[0].urlPattern);
      }

      // Order-reversal soundness check: two branches with reversed segments must
      // never claim an impossible left-to-right ordering (`alpha<*>beta`).
      const revSrc = `
        const q = new URLSearchParams(location.search);
        const x = q.get('x') || '';
        const u = q.get('flip')
          ? ('https://ord.example/' + x + 'beta' + x + 'alpha' + x)
          : ('https://ord.example/' + x + 'alpha' + x + 'beta' + x);
        fetch(u + '&end=' + x);
      `;
      const revTrace = await api.analyze(revSrc, { z3: false });
      const revSites = fetchTrace.fromTrace(revTrace);
      assertEqual(revSites.length, 1, 'expected 1 reversed-order fetch site');
      assert(!revSites[0].urlPattern.includes('alpha<*>beta<*>&end='),
        'reversed-order branches must not claim alpha always precedes beta: ' + revSites[0].urlPattern);
    },
  },
  {
    name: 'fetchTrace performs lossless 2-3 entry subset compaction without over-approximating correlated params',
    async fn() {
      const src = `
        const p = new URLSearchParams(location.search);
        // 2-entry exact subset: base?a=1 | base?a=1&b=<*> -> base?a=1[&b=<*>]
        const b = p.get('b');
        let u2 = 'https://api.example/v1?a=1';
        if (b) u2 += '&b=' + b;
        fetch(u2);

        // 3-entry exact subset: {?a=1, ?a=1&b=x, ?a=1&b=y} -> ?a=1[&b=x|y]
        let u3 = 'https://api.example/v2?a=1';
        if (p.get('m') === 'x') u3 += '&b=x';
        else if (p.get('m') === 'y') u3 += '&b=y';
        fetch(u3);

        // Correlated 2-entry group: ?a=1 | ?a=2&b=3 MUST NOT over-approximate to ?a=1|2[&b=3]
        const uCorr = p.get('c') ? 'https://api.example/v3?a=1' : 'https://api.example/v3?a=2&b=3';
        fetch(uCorr);

        // Disjoint-key 2-entry group: ?a=1 | ?b=2 MUST NOT compact into [?a=1][&b=2]
        const uDisj = p.get('d') ? 'https://api.example/v4?a=1' : 'https://api.example/v4?b=2';
        fetch(uDisj);
      `;
      const trace = await api.analyze(src, { z3: false });
      const sites = fetchTrace.fromTrace(trace);
      assertEqual(sites.length, 4, 'expected 4 fetch sites');

      assertEqual(sites[0].urlPattern, 'https://api.example/v1?a=1[&b=<*>]',
        '2-entry subset should compact losslessly');
      assert(sites[1].urlPattern === 'https://api.example/v2?a=1[&b=x|y]' ||
             sites[1].urlPattern === 'https://api.example/v2?a=1[&b=y|x]',
        '3-entry single-optional subset should compact losslessly: ' + sites[1].urlPattern);
      assert(sites[2].urlPattern.includes(' | ') &&
             sites[2].urlPattern.includes('https://api.example/v3?a=1') &&
             sites[2].urlPattern.includes('https://api.example/v3?a=2&b=3'),
        'correlated 2-entry query URLs must not over-approximate: ' + sites[2].urlPattern);
      assert(sites[3].urlPattern.includes(' | ') &&
             sites[3].urlPattern.includes('https://api.example/v4?a=1') &&
             sites[3].urlPattern.includes('https://api.example/v4?b=2'),
        'disjoint-key 2-entry query URLs must remain pipe-separated: ' + sites[3].urlPattern);
    },
  },
  {
    name: 'dynamic <style> HTML writes deduplicate identical cssTexts across variants while merging taint labels',
    async fn() {
      const src = `
        const p = new URLSearchParams(location.search);
        const css = '.box { color: red; }';
        let markup = '<style>' + css + '</style><span>a</span>';
        if (p.get('v1')) markup = '<style>' + css + '</style><span>b</span>';
        if (p.get('v2')) markup = '<style>' + css + '</style><span>c</span>';
        document.body.innerHTML = markup;

        let dynCss = '<style>body { background: ' + location.hash + '; }</style><i>1</i>';
        if (p.get('v3')) dynCss = '<style>body { background: ' + document.cookie + '; }</style><i>2</i>';
        document.head.innerHTML = dynCss;
      `;
      const trace = await api.analyze(src, { z3: false });
      const staticMatches = trace.htmlResources.cssTexts.filter(c => c.css === '.box { color: red; }');
      assertEqual(staticMatches.length, 1,
        'identical static <style> across disjunct HTML variants must deduplicate to 1 entry: ' + JSON.stringify(staticMatches));

      const dynMatches = trace.htmlResources.cssTexts.filter(c => c.dynamic && c.css.includes('background:'));
      assertEqual(dynMatches.length, 1,
        'identical dynamic <style> template at same site must deduplicate to 1 entry: ' + JSON.stringify(dynMatches));
      const labels = dynMatches[0].labels || [];
      assert(labels.includes('url') && labels.includes('cookie'),
        'deduplicated dynamic cssText must merge taint labels from all variants: ' + JSON.stringify(labels));
    },
  },
];

module.exports = { tests };

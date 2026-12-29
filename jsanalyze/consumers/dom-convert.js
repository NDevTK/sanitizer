// dom-convert.js — DOM-conversion consumer
//
// Rewrites a web project so it can run under a strict
// Content-Security-Policy, without changing what the pages do.
//
//   HTML files (`convertHtmlMarkup`)
//     * inline event handlers (onclick, onload, …) → listeners in an
//       external `<page>.handlers.js`, found through the element's id or a
//       generated `data-handler="N"` attribute. The handler body keeps its
//       scope chain (element → form owner → document → global), its
//       `this`, its `event` parameter and its return-value semantics; see
//       `inlineHandlerLines`. Handlers of <body>/<frameset> for
//       window-reflecting events are registered on `window`. Because the
//       handlers file runs after the elements it binds, pages with element
//       `onload` / `onerror` attributes also get `<page>.handlers.early.js`,
//       a recorder placed in front of the first such element whose events
//       are replayed once the listeners exist.
//     * inline `style="…"` attributes → `el.style.setProperty` calls in the
//       same handlers file.
//     * `href="javascript:…"` → `href="#"` plus a click listener that runs
//       the code only when no earlier listener cancelled the event;
//       `action` / `formaction` likewise.
//     * inline `<script>` blocks → `<page>.js` / `<page>.N.js`, inline
//       `<style>` blocks → `<page>.css` / `<page>.N.css`.
//
//   JS files (`convertJsFile`, driven by the analysis Trace)
//     * HTML sinks — `innerHTML =` / `+=`, `outerHTML =`,
//       `insertAdjacentHTML`, `setHTMLUnsafe`, `createContextualFragment`,
//       `document.write(ln)` — become explicit DOM construction. The new
//       nodes are built in a detached DocumentFragment while the original
//       expressions are evaluated once, in their original order; the
//       receiver is evaluated once, before the value; the fragment is then
//       committed with a single mutation. Used as an expression, the
//       rewritten sink still yields the assigned value.
//
//       Every interpolated piece is classified:
//         - a constant, or markup with a statically known shape (ternary /
//           logical branches, a local helper function returning an HTML
//           template, `array.map(cb).join("")`, string accumulators built
//           by loops / if / switch) → built structurally;
//         - provably plain text (numbers, values without `<` or `&`) → a
//           text node, merged with the text around it;
//         - untrusted according to the analysis → a text node, reported as
//           `text-coerced`;
//         - anything else is trusted markup of unknown content → parsed at
//           run time by an injected helper, in the context of its parent
//           element, with script-executing constructs removed, reported as
//           `sanitized-fallback`.
//       A piece is only built on its own when that provably gives the tree
//       the HTML parser builds for the whole string; markup whose tree
//       depends on tree-construction rules `src/html.js` does not implement
//       (see HTML_CAPS) goes through the run-time helper as a whole.
//     * a static inline event handler inside an HTML string → a listener on
//       the created element; a dynamic one is removed (`blocked`).
//     * `document.write` of static or untrusted-text markup, at the top
//       level of a classic script → the same construction, inserted where
//       the parser would have put it (after the running script). Calls that
//       may run after parsing, write `<script>`, or write unbalanced markup
//       are left alone and reported.
//     * untrusted URLs reaching navigation / resource sinks → wrapped in a
//       scheme allowlist (`__safeNav`: http: and https: by default).
//     * `eval` / `Function` / string timers with dynamic code, untrusted
//       `srcdoc`, script text and event-handler attributes → removed
//       (`blocked`).
//
// Public API
// ----------
//
//   const dc = require('jsanalyze/consumers/dom-convert');
//
//   const { files, diagnostics } = await dc.convertProjectDetailed(input, options?);
//   const files = await dc.convertProject(input, options?);
//     // input:  { 'page.html': '<html>…', 'app.js': '…' }
//     // files:  { 'page.html': '…rewritten…', 'page.handlers.js': '…',
//     //           'page.js': '…', 'page.css': '…', 'app.js': '…' }
//     // Only files that changed or were generated appear. convertProject
//     // returns the same map; the diagnostics hang off it as a
//     // non-enumerable `diagnostics` property.
//     // options: analyze() options, plus
//     //   onDiagnostic(d)       called once per diagnostic
//     //   untrustedUrlSchemes   extra schemes `__safeNav` accepts, e.g.
//     //                         ['mailto:', 'tel:'] (never script schemes)
//
//   const { code, diagnostics } = dc.convertJsFileDetailed(src, trace, name?, options?);
//   const code = dc.convertJsFile(src, trace, name?, options?);
//
//   const { html, handlers, early, extractedScripts, extractedStyles, diagnostics } =
//     dc.convertHtmlMarkup(html, pagePath);
//
// Diagnostics
// -----------
//
// One record per site, in the coordinates of the file that was converted:
//
//   { kind, code, file, line, col, start, end, message, detail? }
//
//   kind 'converted'          what was rewritten; `detail.how` says how
//                             ('static-dom', 'dom', 'dom-with-runtime-fragments',
//                             'runtime-fragment', 'accumulator-loop', …)
//        'text-coerced'       an untrusted value is inserted as text
//        'sanitized-fallback' a trusted value of unknown content is parsed
//                             by the sanitizing run-time helper
//        'url-guarded'        a dynamic URL passes a scheme check first
//        'css-guarded'        an untrusted CSS value passes a token allowlist
//        'blocked'            a construct was removed (dynamic handler, eval,
//                             string timer, srcdoc, script-scheme URL, …)
//        'unconverted'        a recognised HTML / code / navigation sink was
//                             left as it is; `message` gives the reason
//
// `text-coerced`, `sanitized-fallback`, `url-guarded`, `css-guarded` and
// `blocked` are the deliberate behaviour changes; `unconverted` lists everything a caller
// still has to look at. A project with nothing to
// convert yields an empty file map and no diagnostics.
//
// Design notes
// ------------
//
//   * Only the public API of `../src/index.js` is used: `analyze` (the
//     Trace), `parse` (ESTree with offsets), `html` (tokenizer / tree
//     builder). Lexical scopes, constants and helper functions are resolved
//     on the parse tree by `./html-templates.js`.
//
//   * Source-preserving. Untouched code keeps its bytes; HTML rewrites edit
//     the token stream and re-serialise it.
//
//   * Nothing generated can clash with the program: temporaries and helper
//     names are chosen against every identifier of the file (and of the
//     other scripts of the project), temporaries are block-scoped `const`s
//     inside a `{ … }` block or an arrow function, and runtime helpers are
//     emitted once per file, after the directive prologue.
//
//   * Converting the output again changes nothing.

'use strict';

const { analyze, html, external, ast: AST } = require('../src/index.js');
const { assertPlainOptions, isTrace, extractAnalyzeOptions, checkAborted } = require('./shared.js');
const EditTree = require('./dom-convert/edit-tree.js');
const {
  jsSingleQuote,
  isDangerousStaticUrl,
  SAFE_DATA_IMAGE_RE,
  RUNTIME_HELPERS,
} = require('./dom-convert/runtime-helpers.js');
const {
  parseStyleDecls,
  dirOf,
  resolveRelativePath,
  convertHtmlMarkup,
} = require('./dom-convert/html-markup.js');
const { emitDomCalls } = require('./dom-convert/js-emit.js');
const {
  convertJsFileDetailed,
  convertJsFile,
} = require('./dom-convert/security-rewrites.js');

// --- External script vendoring helpers (opt-in only) ---------------------

function shortStableHash(str) {
  let h = 2166136261;
  for (let i = 0; i < str.length; i++) {
    h ^= str.charCodeAt(i);
    h = Math.imul(h, 16777619) >>> 0;
  }
  return h.toString(36);
}

function vendorPathForUrl(rawUrl, usedPaths, urlToVendorPath) {
  if (urlToVendorPath.has(rawUrl)) return urlToVendorPath.get(rawUrl);
  let hostPart = 'remote';
  let segs = [];
  let querySuffix = '';
  let parsed = null;
  if (typeof URL === 'function') {
    try { parsed = new URL(rawUrl); } catch (_) { parsed = null; }
  }
  if (parsed) {
    hostPart = String(parsed.host || 'remote').replace(/[^a-zA-Z0-9._-]/g, '_');
    segs = String(parsed.pathname || '')
      .split('/')
      .filter(s => s && s !== '.' && s !== '..')
      .map(s => s.replace(/[^a-zA-Z0-9._-]/g, '_'));
    if (parsed.search) querySuffix = '_' + shortStableHash(parsed.search);
  } else {
    const cleaned = String(rawUrl).replace(/^[a-z]+:\/\//i, '').split('#')[0];
    const qIdx = cleaned.indexOf('?');
    const pathOnly = qIdx >= 0 ? cleaned.slice(0, qIdx) : cleaned;
    if (qIdx >= 0) querySuffix = '_' + shortStableHash(cleaned.slice(qIdx));
    const parts = pathOnly.split('/').filter(s => s && s !== '.' && s !== '..');
    if (parts.length > 0) {
      hostPart = parts[0].replace(/[^a-zA-Z0-9._-]/g, '_');
      segs = parts.slice(1).map(s => s.replace(/[^a-zA-Z0-9._-]/g, '_'));
    }
  }
  if (segs.length === 0) segs = ['index.js'];
  let last = segs[segs.length - 1];
  let ext = '.js';
  if (/\.mjs$/i.test(last)) {
    ext = '.mjs';
    last = last.slice(0, -4);
  } else if (/\.js$/i.test(last)) {
    ext = '.js';
    last = last.slice(0, -3);
  }
  segs[segs.length - 1] = (last || 'script') + querySuffix + ext;
  const basePath = 'external/' + hostPart + '/' + segs.join('/');
  let candidate = basePath;
  let counter = 1;
  while (usedPaths.has(candidate)) {
    const dot = basePath.lastIndexOf('.');
    candidate = basePath.slice(0, dot) + '.' + (counter++) + basePath.slice(dot);
  }
  usedPaths.add(candidate);
  urlToVendorPath.set(rawUrl, candidate);
  return candidate;
}

function relativePathBetween(fromDir, toPath, requireDotPrefix) {
  const fromSegs = String(fromDir || '').replace(/\\/g, '/').split('/').filter(Boolean);
  const toSegs = String(toPath || '').replace(/\\/g, '/').split('/').filter(Boolean);
  let common = 0;
  while (common < fromSegs.length && common < toSegs.length && fromSegs[common] === toSegs[common]) {
    common++;
  }
  const ups = [];
  for (let i = common; i < fromSegs.length; i++) ups.push('..');
  const rel = ups.concat(toSegs.slice(common)).join('/');
  if (requireDotPrefix && !rel.startsWith('./') && !rel.startsWith('../')) {
    return './' + rel;
  }
  return rel;
}

// --- Project-level entry point ------------------------------------------
//
// convertProjectDetailed(files, options?) → { files, diagnostics }
// convertProject(files, options?)         → files (with a non-enumerable
//                                           `diagnostics` property)
//
// `files` maps every changed or generated path to its new content.
// `diagnostics` lists, per site, what was converted and how, every
// deliberate behaviour change, and every recognised sink left unchanged.
async function convertProject(files, options) {
  const res = await convertProjectDetailed(files, options);
  Object.defineProperty(res.files, 'diagnostics', {
    value: res.diagnostics, enumerable: false, writable: true, configurable: true,
  });
  return res.files;
}


async function convertProjectDetailed(filesOrTrace, options) {
  assertPlainOptions('dom-convert.convertProject', options);
  options = options || {};
  let files = filesOrTrace;
  if (isTrace(filesOrTrace)) {
    const traceArg = filesOrTrace;
    const externalKeys = new Set();
    if (traceArg.htmlResources && Array.isArray(traceArg.htmlResources.scripts)) {
      for (const entry of traceArg.htmlResources.scripts) {
        if (entry && entry.status === 'fetched' && entry.resolvedPath) {
          externalKeys.add(entry.resolvedPath);
        }
      }
    }
    const localFiles = Object.create(null);
    if (traceArg.files && typeof traceArg.files === 'object') {
      for (const k of Object.keys(traceArg.files)) {
        if (externalKeys.has(k) || /^https?:\/\//i.test(k)) continue;
        localFiles[k] = traceArg.files[k];
      }
    }
    files = localFiles;
    if (!options.trace) options = Object.assign({}, options, { trace: traceArg });
  }
  const output = {};
  const diagnostics = [];
  const report = (d) => {
    diagnostics.push(d);
    if (typeof options.onDiagnostic === 'function') options.onDiagnostic(d);
  };
  const scriptKinds = Object.create(null);     // js path → 'classic' | 'module' | 'defer' | 'async'
  const pageIds = Object.create(null);         // page → { id: { tag, ns } }
  const noteScriptKind = (p, kind) => {
    if (!scriptKinds[p] || scriptKinds[p] === 'classic') scriptKinds[p] = kind;
  };
  const keys = Object.keys(files);
  const htmlPaths = keys.filter(p => /\.html?$/i.test(p)).sort();

  // Build opt-in external script lookup:
  //   1. Pre-fetched external scripts from `options.trace.htmlResources.scripts`
  //   2. Live opt-in loader from `options.fetchExternal` / `options.loadExternal`
  // Offline by default when neither is supplied.
  const prefetchedByUrl = new Map();
  if (options.trace && options.trace.files &&
      options.trace.htmlResources && Array.isArray(options.trace.htmlResources.scripts)) {
    for (const entry of options.trace.htmlResources.scripts) {
      if (!entry || entry.status !== 'fetched' || !entry.resolvedPath) continue;
      const src = options.trace.files[entry.resolvedPath];
      if (typeof src !== 'string') continue;
      const rec = { resolvedUrl: entry.resolvedUrl || entry.resolvedPath, source: src };
      if (entry.resolvedUrl) prefetchedByUrl.set(entry.resolvedUrl, rec);
      if (entry.resolvedPath) prefetchedByUrl.set(entry.resolvedPath, rec);
      if (entry.url && (/^https?:\/\//i.test(entry.url) || entry.url.startsWith('//'))) {
        prefetchedByUrl.set(entry.url, rec);
      }
    }
  }
  const externalLoader = external.createExternalLoader(options);
  const externalEnabled = externalLoader.enabled || prefetchedByUrl.size > 0;
  const externalBaseUrl = (options.fetchExternal && typeof options.fetchExternal === 'object' && options.fetchExternal.baseUrl)
    ? options.fetchExternal.baseUrl
    : (options.contextUrl || (options.trace && typeof options.trace.contextUrl === 'string' ? options.trace.contextUrl : null));

  async function loadExternalForConvert(specifier, fromFile, kind, isModule) {
    const resolvedUrl = external.resolveExternalUrl(specifier, fromFile, externalBaseUrl, kind);
    if (resolvedUrl && prefetchedByUrl.has(resolvedUrl)) {
      const hit = prefetchedByUrl.get(resolvedUrl);
      return { status: 'fetched', resolvedUrl: hit.resolvedUrl, source: hit.source };
    }
    if (prefetchedByUrl.has(specifier)) {
      const hit = prefetchedByUrl.get(specifier);
      return { status: 'fetched', resolvedUrl: hit.resolvedUrl, source: hit.source };
    }
    if (!externalLoader.enabled) {
      return { status: 'external', resolvedUrl, source: null };
    }
    return await externalLoader.resolveAndLoad(specifier, { fromFile, kind, isModule });
  }

  // --- Stage 1: HTML-side conversion + opt-in external script vendoring ---
  const pageScripts = Object.create(null);    // page → [resolvedJsPath, ...] in source order
  const pendingJs = Object.create(null);      // resolvedPath → source
  const generatedJs = new Set();              // files newly generated by Stage 1
  const inertGeneratedJs = new Set();         // generated *.handlers.js with only style.setProperty and/or inert handlers
  const handlersPageByPath = Object.create(null); // non-inert *.handlers.js → owning HTML page
  const extractedScriptOrigins = Object.create(null); // extractedScriptPath → { file, posOffset, ... }
  const vendoredPaths = new Set();            // external scripts vendored locally
  const vendoredRemoteUrls = new Set();       // remote URL keys replaced by local vendorPath
  const vendorUrlByPath = Object.create(null);// local vendorPath → original remote URL
  const urlToVendorPath = new Map();          // original remote URL → local vendorPath
  const usedPaths = new Set(keys);

  const jsPaths = keys.filter(p => /\.m?js$/i.test(p));
  const parsedJsByPath = new Map();
  const parseFileOnce = (src, filePath) => {
    if (typeof src !== 'string') return null;
    const isMod = scriptKinds[filePath] === 'module' || /\.mjs$/i.test(filePath);
    const sourceType = isMod ? 'module' : 'script';
    const prev = parsedJsByPath.get(filePath);
    if (prev && prev.src === src && prev.sourceType === sourceType) return prev;
    const res = AST.parseAndAnalyze(src, filePath, { trace: options.trace, sourceType });
    const entry = res ? { src, sourceType, ast: res.ast, scopes: res.scopes } : null;
    if (entry) parsedJsByPath.set(filePath, entry);
    return entry;
  };
  // Pre-tokenize each HTML page once and record `<script type="module">` kinds
  // BEFORE parsing local `.js` files so ES modules are never double-parsed.
  const htmlTokensByPage = new Map();
  for (const page of htmlPaths) {
    const pageDir = dirOf(page);
    const toks = html.tokenize(files[page]);
    htmlTokensByPage.set(page, toks);
    for (let ti = 0; ti < toks.length; ti++) {
      const tok = toks[ti];
      if ((tok.type !== 'start' && tok.type !== 'self') || tok.tagName !== 'script') continue;
      if (tok.inert || tok.ignored) continue;
      if (!html.isExecutableScriptAttrs(tok.attrs)) continue;
      const srcAttr = tok.ns === 'svg'
        ? (tok.attrs || []).find(a => a.name === 'href' || a.name === 'xlink:href' || a.name === 'src')
        : (tok.attrs || []).find(a => a.name === 'src');
      if (!srcAttr) continue;
      const resolved = resolveRelativePath(pageDir, srcAttr.value);
      if (resolved) {
        noteScriptKind(resolved, html.isModuleScriptAttrs(tok.attrs) ? 'module'
          : ((tok.attrs || []).some(a => a.name === 'async') ? 'async'
            : ((tok.attrs || []).some(a => a.name === 'defer') ? 'defer' : 'classic')));
      }
    }
  }

  const initialReservedNames = new Set();
  for (const p of jsPaths) {
    if (externalEnabled && /^https?:\/\//i.test(p) && prefetchedByUrl.has(p)) continue;
    pendingJs[p] = files[p];
    const parsed = parseFileOnce(files[p], p);
    if (parsed && parsed.scopes) {
      for (const [name, b] of parsed.scopes.rootScope.vars) { if (b) initialReservedNames.add(name); }
      for (const name of parsed.scopes.unresolved.keys()) initialReservedNames.add(name);
    }
  }

  for (const page of htmlPaths) {
    const pageDir = dirOf(page);
    const result = convertHtmlMarkup(
      files[page], page, initialReservedNames, usedPaths, htmlTokensByPage.get(page), parseFileOnce
    );
    for (const d of result.diagnostics || []) report(d);
    pageIds[page] = result.pageIds;
    let anyChange = false;
    if (result.handlers) {
      output[result.handlers.name] = result.handlers.content;
      pendingJs[result.handlers.name] = result.handlers.content;
      generatedJs.add(result.handlers.name);
      usedPaths.add(result.handlers.name);
      if (result.handlers.styleOnly || result.handlers.inertOnly) {
        inertGeneratedJs.add(result.handlers.name);
      } else {
        handlersPageByPath[result.handlers.name] = page;
      }
      anyChange = true;
    }
    if (result.early) {
      output[result.early.name] = result.early.content;
      usedPaths.add(result.early.name);
      anyChange = true;
    }
    for (const s of result.extractedScripts) {
      output[s.name] = s.content;
      pendingJs[s.name] = s.content;
      generatedJs.add(s.name);
      if (s.origin) extractedScriptOrigins[s.name] = s.origin;
      usedPaths.add(s.name);
      anyChange = true;
    }
    for (const s of result.extractedStyles) {
      output[s.name] = s.content;
      usedPaths.add(s.name);
      anyChange = true;
    }

    const pageScriptList = [];
    const orderedTokens = result.tokens;
    const effectiveScriptDir = result.baseHrefMode === 'same-origin' && typeof result.baseHrefDir === 'string'
      ? result.baseHrefDir : pageDir;
    let htmlRewrittenForExternal = false;
    for (const tok of orderedTokens) {
      if ((tok.type !== 'start' && tok.type !== 'self') || tok.tagName !== 'script') continue;
      if (tok.inert || tok.ignored) continue;
      if (!html.isExecutableScriptAttrs(tok.attrs)) continue;
      const srcAttr = tok.ns === 'svg'
        ? (tok.attrs || []).find(a => a.name === 'href' || a.name === 'xlink:href' || a.name === 'src')
        : (tok.attrs || []).find(a => a.name === 'src');
      if (!srcAttr) continue;
      const resolved = resolveRelativePath(effectiveScriptDir, srcAttr.value);
      if (resolved) {
        noteScriptKind(resolved, html.isModuleScriptAttrs(tok.attrs) ? 'module'
          : ((tok.attrs || []).some(a => a.name === 'async') ? 'async'
            : ((tok.attrs || []).some(a => a.name === 'defer') ? 'defer' : 'classic')));
      }
      if (resolved && (pendingJs[resolved] != null || Object.prototype.hasOwnProperty.call(files, resolved))) {
        pageScriptList.push(resolved);
        continue;
      }
      if (externalEnabled) {
        const isMod = html.isModuleScriptAttrs(tok.attrs);
        const outcome = await loadExternalForConvert(srcAttr.value, page, 'html-script', isMod);
        if (outcome && outcome.status === 'fetched' && typeof outcome.source === 'string') {
          const remoteKey = outcome.resolvedUrl || srcAttr.value;
          const vendorPath = vendorPathForUrl(remoteKey, usedPaths, urlToVendorPath);
          noteScriptKind(vendorPath, isMod ? 'module'
            : ((tok.attrs || []).some(a => a.name === 'async') ? 'async'
              : ((tok.attrs || []).some(a => a.name === 'defer') ? 'defer' : 'classic')));
          vendoredRemoteUrls.add(remoteKey);
          if (srcAttr.value) vendoredRemoteUrls.add(srcAttr.value);
          if (parsedJsByPath.has(remoteKey) && !parsedJsByPath.has(vendorPath)) {
            parsedJsByPath.set(vendorPath, parsedJsByPath.get(remoteKey));
          }
          delete pendingJs[remoteKey];
          delete output[remoteKey];
          if (srcAttr.value && srcAttr.value !== remoteKey) {
            delete pendingJs[srcAttr.value];
            delete output[srcAttr.value];
          }
          if (!vendoredPaths.has(vendorPath)) {
            vendoredPaths.add(vendorPath);
            vendorUrlByPath[vendorPath] = remoteKey;
            pendingJs[vendorPath] = outcome.source;
            output[vendorPath] = outcome.source;
          }
          srcAttr.value = relativePathBetween(pageDir, vendorPath, false);
          // Strip stale SRI / CORS attributes since the script is now local and converted.
          tok.attrs = (tok.attrs || []).filter(a => a.name !== 'integrity' && a.name !== 'crossorigin');
          pageScriptList.push(vendorPath);
          htmlRewrittenForExternal = true;
          anyChange = true;
          continue;
        }
      }
      if (resolved) pageScriptList.push(resolved);
    }
    pageScripts[page] = pageScriptList;

    const finalHtml = htmlRewrittenForExternal
      ? html.serializeTokens(orderedTokens)
      : result.html;
    if (anyChange || finalHtml !== files[page]) {
      output[page] = finalHtml;
    }
  }

  // Transitive external ES module vendoring (`import ... from 'https://...'` or
  // relative imports inside a fetched remote ES module) when external loading is opted in.
  const vendoredDepsByFile = Object.create(null);
  const preRewriteSourceByPath = Object.create(null); // path → source before ESM specifier rewrites
  const specEditsByPath = Object.create(null);        // path → [{ start, end, delta, line }] sorted asc
  if (externalEnabled) {
    const moduleScanQueue = [];
    const scannedModules = new Set();
    for (const p of Object.keys(pendingJs)) {
      if (inertGeneratedJs.has(p)) continue;
      if (/^https?:\/\//i.test(p) && prefetchedByUrl.has(p)) continue;
      moduleScanQueue.push(p);
    }
    for (let qi = 0; qi < moduleScanQueue.length; qi++) {
      const curPath = moduleScanQueue[qi];
      if (scannedModules.has(curPath)) continue;
      scannedModules.add(curPath);
      const src = pendingJs[curPath];
      if (!src || !/(?:^|[^A-Za-z0-9_$])(?:import|export)(?![A-Za-z0-9_$])/.test(src)) continue;
      const fromRef = vendorUrlByPath[curPath] || curPath;
      const curDir = dirOf(curPath);
      const specEdits = [];
      let specs = null;
      const parsedMod = parseFileOnce(src, curPath);
      if (parsedMod && parsedMod.ast && Array.isArray(parsedMod.ast.body)) {
        specs = [];
        const pushLitSpec = (lit) => {
          if (lit && lit.type === 'Literal' && typeof lit.value === 'string' &&
              typeof lit.start === 'number' && typeof lit.end === 'number') {
            specs.push({
              spec: lit.value,
              specStart: lit.start,
              specEnd: lit.end,
              quote: src[lit.start] === "'" ? "'" : '"',
            });
          }
        };
        const body = parsedMod.ast.body;
        for (let bi = 0; bi < body.length; bi++) {
          const st = body[bi];
          if (!st) continue;
          if ((st.type === 'ImportDeclaration' || st.type === 'ExportNamedDeclaration' ||
               st.type === 'ExportAllDeclaration') && st.source) {
            pushLitSpec(st.source);
          }
        }
        if (/\bimport\s*\(/.test(src)) {
          AST.traverse(parsedMod.ast, (nd) => {
            if (nd.type === 'ImportExpression' && nd.source) pushLitSpec(nd.source);
          });
        }
      } else {
        specs = AST.scanModuleSpecifiers(src, curPath);
      }
      for (const imp of specs) {
        const spec = imp.spec;
        if (!spec) continue;
        // Skip already-present local relative imports when `curPath` is local.
        if (!vendorUrlByPath[curPath]) {
          const localDep = resolveRelativePath(curDir, spec);
          if (localDep && (pendingJs[localDep] != null || Object.prototype.hasOwnProperty.call(files, localDep))) {
            continue;
          }
        }
        const outcome = await loadExternalForConvert(spec, fromRef, 'es-import', true);
        if (outcome && outcome.status === 'fetched' && typeof outcome.source === 'string') {
          const remoteKey = outcome.resolvedUrl || spec;
          const depVendorPath = vendorPathForUrl(remoteKey, usedPaths, urlToVendorPath);
          noteScriptKind(depVendorPath, 'module');
          vendoredRemoteUrls.add(remoteKey);
          if (spec) vendoredRemoteUrls.add(spec);
          if (parsedJsByPath.has(remoteKey) && !parsedJsByPath.has(depVendorPath)) {
            parsedJsByPath.set(depVendorPath, parsedJsByPath.get(remoteKey));
          }
          delete pendingJs[remoteKey];
          delete output[remoteKey];
          if (spec && spec !== remoteKey) {
            delete pendingJs[spec];
            delete output[spec];
          }
          if (!vendoredPaths.has(depVendorPath)) {
            vendoredPaths.add(depVendorPath);
            vendorUrlByPath[depVendorPath] = remoteKey;
            pendingJs[depVendorPath] = outcome.source;
            output[depVendorPath] = outcome.source;
            moduleScanQueue.push(depVendorPath);
          }
          if (!vendoredDepsByFile[curPath]) vendoredDepsByFile[curPath] = [];
          if (vendoredDepsByFile[curPath].indexOf(depVendorPath) < 0) {
            vendoredDepsByFile[curPath].push(depVendorPath);
          }
          const relSpec = relativePathBetween(curDir, depVendorPath, true);
          const replacement = imp.quote === "'" ? jsSingleQuote(relSpec) : JSON.stringify(relSpec);
          if (src.slice(imp.specStart, imp.specEnd) !== replacement) {
            specEdits.push({
              start: imp.specStart,
              end: imp.specEnd,
              replacement,
            });
          }
        }
      }
      if (specEdits.length > 0) {
        specEdits.sort((a, b) => a.start - b.start);
        preRewriteSourceByPath[curPath] = src;
        // Compute 1-based line number of each specifier edit so single-line
        // minified modules shift `col` accurately alongside `pos` / `endPos`.
        const editMeta = [];
        let lineNo = 1;
        let scanPos = 0;
        for (let ei = 0; ei < specEdits.length; ei++) {
          const ed = specEdits[ei];
          while (scanPos < ed.start) {
            if (src.charCodeAt(scanPos) === 10) lineNo++;
            scanPos++;
          }
          editMeta.push({
            start: ed.start,
            end: ed.end,
            delta: ed.replacement.length - (ed.end - ed.start),
            line: lineNo,
          });
        }
        specEditsByPath[curPath] = editMeta;
        let rewritten = src;
        for (let ei = specEdits.length - 1; ei >= 0; ei--) {
          rewritten = rewritten.slice(0, specEdits[ei].start) +
            specEdits[ei].replacement +
            rewritten.slice(specEdits[ei].end);
        }
        pendingJs[curPath] = rewritten;
        output[curPath] = rewritten;
      }
    }
  }

  // Local ES module dependency graph (`import ... from './...'`,
  // `export ... from './...'`, and static `import('./...')`) so locally
  // imported modules stay attached to their importing HTML page's project
  // (inheriting page DOM context, script kind `'module'`, and caller taint)
  // instead of being orphaned into standalone classic-mode projects.
  const localModuleDepsByFile = Object.create(null);
  for (const curPath of Object.keys(pendingJs)) {
    if (inertGeneratedJs.has(curPath) || vendoredPaths.has(curPath)) continue;
    const src = pendingJs[curPath];
    if (!src || !/(?:^|[^A-Za-z0-9_$])(?:import|export)(?![A-Za-z0-9_$])/.test(src)) continue;
    const curDir = dirOf(curPath);
    let specs = null;
    const parsedMod = parseFileOnce(src, curPath);
    if (parsedMod && parsedMod.ast && Array.isArray(parsedMod.ast.body)) {
      specs = [];
      const pushLitSpec = (lit) => {
        if (lit && lit.type === 'Literal' && typeof lit.value === 'string') {
          specs.push({ spec: lit.value });
        }
      };
      const body = parsedMod.ast.body;
      for (let bi = 0; bi < body.length; bi++) {
        const st = body[bi];
        if (!st) continue;
        if ((st.type === 'ImportDeclaration' || st.type === 'ExportNamedDeclaration' ||
             st.type === 'ExportAllDeclaration') && st.source) {
          pushLitSpec(st.source);
        }
      }
      if (/\bimport\s*\(/.test(src)) {
        AST.traverse(parsedMod.ast, (nd) => {
          if (nd.type === 'ImportExpression' && nd.source) pushLitSpec(nd.source);
        });
      }
    } else {
      specs = AST.scanModuleSpecifiers(src, curPath);
    }
    for (const imp of specs) {
      const spec = imp.spec;
      if (!spec || /^[a-z][a-z0-9+.-]*:/i.test(spec)) continue;
      const localDep = resolveRelativePath(curDir, spec);
      if (!localDep || localDep === curPath) continue;
      if (pendingJs[localDep] == null) continue;
      noteScriptKind(localDep, 'module');
      if (!localModuleDepsByFile[curPath]) localModuleDepsByFile[curPath] = [];
      if (localModuleDepsByFile[curPath].indexOf(localDep) < 0) {
        localModuleDepsByFile[curPath].push(localDep);
      }
    }
  }

  // --- Stage 2: JS-side conversion with project-level scope ------------
  const projects = [];
  const seenInProject = new Set();
  function addWithVendoredDeps(filePath, projFiles, projOrder) {
    const stack = [{ p: filePath, expanded: false }];
    const visiting = new Set();
    while (stack.length > 0) {
      const top = stack.pop();
      if (projFiles[top.p] != null || pendingJs[top.p] == null) continue;
      if (top.expanded) {
        projFiles[top.p] = pendingJs[top.p];
        projOrder.push(top.p);
        seenInProject.add(top.p);
        continue;
      }
      if (visiting.has(top.p)) continue;
      visiting.add(top.p);
      stack.push({ p: top.p, expanded: true });
      const localDeps = localModuleDepsByFile[top.p];
      if (localDeps) {
        for (let di = localDeps.length - 1; di >= 0; di--) {
          if (projFiles[localDeps[di]] == null && !visiting.has(localDeps[di])) {
            stack.push({ p: localDeps[di], expanded: false });
          }
        }
      }
      const deps = vendoredDepsByFile[top.p];
      if (deps) {
        for (let di = deps.length - 1; di >= 0; di--) {
          if (projFiles[deps[di]] == null && !visiting.has(deps[di])) {
            stack.push({ p: deps[di], expanded: false });
          }
        }
      }
    }
  }
  for (const page of htmlPaths) {
    const order = pageScripts[page] || [];
    if (order.length === 0) continue;
    const projFiles = Object.create(null);
    const projOrder = [];
    for (const p of order) {
      addWithVendoredDeps(p, projFiles, projOrder);
    }
    if (projOrder.length > 0) {
      projects.push({ page, order: projOrder, files: projFiles });
    }
  }
  for (const p of Object.keys(pendingJs)) {
    if (seenInProject.has(p) || vendoredRemoteUrls.has(p)) continue;
    const projFiles = Object.create(null);
    const projOrder = [];
    addWithVendoredDeps(p, projFiles, projOrder);
    if (projOrder.length > 0) {
      projects.push({ page: null, order: projOrder, files: projFiles });
    }
  }

  // Identifiers of every script in the project: generated helper and
  // temporary names avoid all of them, because classic scripts share one
  // global scope.
  const reservedNames = new Set();
  for (const p of Object.keys(pendingJs)) {
    const parsed = parseFileOnce(pendingJs[p], p);
    if (parsed && parsed.scopes) {
      for (const [name, b] of parsed.scopes.rootScope.vars) { if (b) reservedNames.add(name); }
      for (const name of parsed.scopes.unresolved.keys()) reservedNames.add(name);
    }
  }
  const mergedIds = Object.create(null);
  for (const hp of htmlPaths) {
    for (const id of Object.keys(pageIds[hp] || {})) {
      const info = pageIds[hp][id];
      if (!Object.prototype.hasOwnProperty.call(mergedIds, id)) mergedIds[id] = info;
      else if (!info || !mergedIds[id] || mergedIds[id].tag !== info.tag || mergedIds[id].ns !== info.ns) mergedIds[id] = null;
    }
  }

  // Track latest rewritten content per JS path so a shared script loaded by
  // multiple HTML pages accumulates rewrites cleanly without overwriting an
  // earlier page's rewrite with unmodified original source.
  const currentJs = Object.assign(Object.create(null), pendingJs);

  const checkSignal = () => checkAborted(options.signal);
  checkSignal();

  function remapTraceForConvertedProject(srcTrace, projectExtracted, vendorUrlToLocal, projectFiles) {
    const byOriginFile = Object.create(null);
    for (let i = 0; i < projectExtracted.length; i++) {
      const item = projectExtracted[i];
      const f = item.traceFile || item.origin.file;
      if (!byOriginFile[f]) byOriginFile[f] = [];
      byOriginFile[f].push(item);
    }
    const shiftBySpecEdits = (loc) => {
      if (!loc || !loc.file) return loc;
      const edits = specEditsByPath[loc.file];
      if (!edits || edits.length === 0) return loc;
      let posShift = 0;
      let endShift = 0;
      let colShift = 0;
      const hasPos = typeof loc.pos === 'number';
      const hasEnd = typeof loc.endPos === 'number';
      const hasCol = typeof loc.col === 'number' && typeof loc.line === 'number';
      for (let i = 0; i < edits.length; i++) {
        const ed = edits[i];
        if (ed.delta === 0) continue;
        if (hasPos && ed.end <= loc.pos) {
          posShift += ed.delta;
          if (hasCol && ed.line === loc.line) colShift += ed.delta;
        }
        if (hasEnd && ed.end <= loc.endPos) {
          endShift += ed.delta;
        }
      }
      if (posShift === 0 && endShift === 0 && colShift === 0) return loc;
      const out = Object.assign({}, loc);
      if (hasPos) out.pos = loc.pos + posShift;
      if (hasEnd) out.endPos = loc.endPos + endShift;
      if (hasCol) out.col = Math.max(0, loc.col + colShift);
      return out;
    };
    const remapLoc = (loc) => {
      if (!loc || !loc.file) return loc;
      if (vendorUrlToLocal.has(loc.file)) {
        return shiftBySpecEdits(Object.assign({}, loc, { file: vendorUrlToLocal.get(loc.file) }));
      }
      const list = byOriginFile[loc.file];
      if (!list) return shiftBySpecEdits(loc);
      const line = loc.line;
      const col = typeof loc.col === 'number' ? loc.col : null;
      const pos = loc.pos;
      let match = null;
      // Match by disjoint 2D HTML (line, col) span first: `prepare.js` pads
      // each inline `<script>` with `linesBeforeBody` newlines and
      // `colBeforeBody` spaces, so even multiple `<script>` blocks on the same
      // minified HTML line have disjoint `[startLine:startCol, endLine:endCol]`.
      if (typeof line === 'number' && line >= 1) {
        let singleLineHit = null;
        let lineHitCount = 0;
        for (let i = 0; i < list.length; i++) {
          const o = list[i].origin;
          if (line < o.startLine || line > o.endLine) continue;
          if (col !== null) {
            if (line === o.startLine && col < o.startCol) continue;
            if (line === o.endLine && col > o.endCol) continue;
            match = list[i];
            break;
          }
          singleLineHit = list[i];
          lineHitCount++;
        }
        if (!match && col === null && lineHitCount === 1) {
          match = singleLineHit;
        }
      }
      if (!match && typeof pos === 'number') {
        for (let i = 0; i < list.length; i++) {
          const o = list[i].origin;
          if (pos >= o.posOffset && pos <= o.posOffset + o.bodyLen) {
            match = list[i];
            break;
          }
        }
      }
      if (!match) return loc;
      const o = match.origin;
      const nextLine = typeof line === 'number' ? Math.max(1, line - o.linesBeforeBody - o.leadNl) : line;
      const nextCol = (typeof loc.col === 'number' && nextLine === 1)
        ? Math.max(0, loc.col - o.firstLineLeadCol)
        : loc.col;
      const nextPos = typeof pos === 'number' ? Math.max(0, pos - o.posOffset) : pos;
      const nextEndPos = typeof loc.endPos === 'number' ? Math.max(0, loc.endPos - o.posOffset) : loc.endPos;
      return shiftBySpecEdits(Object.assign({}, loc, {
        file: match.name,
        line: nextLine,
        col: nextCol,
        pos: nextPos,
        endPos: nextEndPos,
      }));
    };
    const remapEntrySite = (arr, field) => {
      if (!Array.isArray(arr) || arr.length === 0) return arr;
      let changed = false;
      const out = new Array(arr.length);
      for (let i = 0; i < arr.length; i++) {
        const rec = arr[i];
        if (!rec || !rec[field]) { out[i] = rec; continue; }
        const nl = remapLoc(rec[field]);
        if (nl !== rec[field]) {
          out[i] = Object.assign({}, rec, { [field]: nl });
          changed = true;
        } else {
          out[i] = rec;
        }
      }
      return changed ? out : arr;
    };
    let nextFlows = srcTrace.taintFlows;
    if (Array.isArray(srcTrace.taintFlows) && srcTrace.taintFlows.length > 0) {
      let changed = false;
      const out = new Array(srcTrace.taintFlows.length);
      for (let i = 0; i < srcTrace.taintFlows.length; i++) {
        const f = srcTrace.taintFlows[i];
        let nextSink = f && f.sink;
        let flowChanged = false;
        if (f && f.sink && f.sink.location) {
          const nl = remapLoc(f.sink.location);
          if (nl !== f.sink.location) {
            nextSink = Object.assign({}, f.sink, { location: nl });
            flowChanged = true;
          }
        }
        let nextVia = f && f.via;
        if (f && Array.isArray(f.via) && f.via.length > 0) {
          let viaChanged = false;
          const mappedVia = f.via.map((step) => {
            if (!step) return step;
            const nwl = step.writeLoc ? remapLoc(step.writeLoc) : step.writeLoc;
            const nrl = step.readLoc ? remapLoc(step.readLoc) : step.readLoc;
            if (nwl !== step.writeLoc || nrl !== step.readLoc) {
              viaChanged = true;
              return Object.assign({}, step, { writeLoc: nwl, readLoc: nrl });
            }
            return step;
          });
          if (viaChanged) {
            nextVia = mappedVia;
            flowChanged = true;
          }
        }
        if (flowChanged) {
          out[i] = Object.assign({}, f, { sink: nextSink, via: nextVia });
          changed = true;
        } else {
          out[i] = f;
        }
      }
      if (changed) nextFlows = out;
    }
    let nextInner = srcTrace.innerHtmlAssignments;
    if (Array.isArray(srcTrace.innerHtmlAssignments) && srcTrace.innerHtmlAssignments.length > 0) {
      let changed = false;
      const out = new Array(srcTrace.innerHtmlAssignments.length);
      for (let i = 0; i < srcTrace.innerHtmlAssignments.length; i++) {
        const ih = srcTrace.innerHtmlAssignments[i];
        if (!ih) { out[i] = ih; continue; }
        const nLoc = ih.location ? remapLoc(ih.location) : ih.location;
        const nSite = ih.site ? remapLoc(ih.site) : ih.site;
        if (nLoc !== ih.location || nSite !== ih.site) {
          const patch = {};
          if (nLoc !== ih.location) patch.location = nLoc;
          if (nSite !== ih.site) patch.site = nSite;
          out[i] = Object.assign({}, ih, patch);
          changed = true;
        } else {
          out[i] = ih;
        }
      }
      if (changed) nextInner = out;
    }
    let nextWalkedHtml = srcTrace.walkedHtmlSites;
    if (Array.isArray(srcTrace.walkedHtmlSites) && srcTrace.walkedHtmlSites.length > 0) {
      let changed = false;
      const out = new Array(srcTrace.walkedHtmlSites.length);
      for (let i = 0; i < srcTrace.walkedHtmlSites.length; i++) {
        const w = srcTrace.walkedHtmlSites[i];
        if (!w) { out[i] = w; continue; }
        const nw = remapLoc(w);
        if (nw !== w) {
          out[i] = nw;
          changed = true;
        } else {
          out[i] = w;
        }
      }
      if (changed) nextWalkedHtml = out;
    }
    return {
      files: projectFiles,
      mayBe: srcTrace.mayBe,
      calls: remapEntrySite(srcTrace.calls, 'site'),
      domMutations: remapEntrySite(srcTrace.domMutations, 'site'),
      taintFlows: nextFlows,
      innerHtmlAssignments: nextInner,
      walkedHtmlSites: nextWalkedHtml,
    };
  }

  let traceFileByContent = null;
  if (options.trace != null && options.trace.files != null) {
    traceFileByContent = new Map();
    for (const tfKey of Object.keys(options.trace.files)) {
      const tfSrc = options.trace.files[tfKey];
      if (typeof tfSrc !== 'string') continue;
      if (traceFileByContent.has(tfSrc)) traceFileByContent.set(tfSrc, null);
      else traceFileByContent.set(tfSrc, tfKey);
    }
  }

  const HANDLER_SINK_PROPS = new Set([
    'innerHTML', 'outerHTML', 'insertAdjacentHTML', 'setHTMLUnsafe',
    'createContextualFragment', 'write', 'writeln', 'setAttribute', 'setAttributeNS',
    'createElement', 'createElementNS', 'eval', 'Function', 'setTimeout', 'setInterval',
    'html', 'cssText', 'insertRule', 'replace', 'replaceSync', 'srcdoc',
    'href', 'src', 'action', 'formAction', 'location', 'open',
    'textContent', 'innerText', 'appendChild', 'append', 'prepend',
    'replaceChildren', 'insertBefore', 'replaceChild', 'insertAdjacentText',
  ]);
  const HANDLER_SINK_GLOBAL_IDENTS = new Set(['eval', 'Function', 'setTimeout', 'setInterval', 'location', 'open']);
  const isHandlerFileSinkFreeInTrace = (handlerPath, srcTrace, projectExtractedList) => {
    if (!srcTrace || srcTrace.partial) return false;
    const ownerPage = handlersPageByPath[handlerPath];
    if (!ownerPage || typeof files[ownerPage] !== 'string') return false;
    let tracePageKey = null;
    if (srcTrace.files && srcTrace.files[ownerPage] === files[ownerPage]) {
      tracePageKey = ownerPage;
    } else if (traceFileByContent) {
      tracePageKey = traceFileByContent.get(files[ownerPage]) || null;
    }
    if (!tracePageKey) return false;
    const src = currentJs[handlerPath];
    if (typeof src !== 'string') return false;
    // Inspect the parsed AST of the generated handlers file rather than raw
    // source text so string literals, comments, `classList.replace(...)`, and
    // static `style.setProperty("prop", "val")` never spuriously defeat trace reuse.
    const parsed = parseFileOnce(src, handlerPath);
    if (!parsed || !parsed.ast) return false;
    let hasSinkSyntax = false;
    AST.traverse(parsed.ast, (nd, parent) => {
      if (hasSinkSyntax || !nd) return;
      if (nd.type === 'MemberExpression') {
        if (nd.computed) {
          if (nd.property && nd.property.type === 'Literal' &&
              typeof nd.property.value === 'string' && HANDLER_SINK_PROPS.has(nd.property.value)) {
            hasSinkSyntax = true;
          } else if (!nd.property || nd.property.type !== 'Literal' || typeof nd.property.value !== 'number') {
            hasSinkSyntax = true;
          }
          return;
        }
        const propName = nd.property && nd.property.name;
        if (!propName) return;
        if (propName === 'setProperty') {
          if (parent && parent.type === 'CallExpression' && parent.callee === nd) {
            const args = Array.isArray(parent.arguments) ? parent.arguments : [];
            if (!args.every(a => a && a.type === 'Literal' && typeof a.value === 'string')) {
              hasSinkSyntax = true;
            }
          } else {
            hasSinkSyntax = true;
          }
          return;
        }
        if (propName === 'replace' && nd.object && nd.object.type === 'MemberExpression' &&
            !nd.object.computed && nd.object.property && nd.object.property.name === 'classList') {
          return;
        }
        if (HANDLER_SINK_PROPS.has(propName)) {
          hasSinkSyntax = true;
        }
        return;
      }
      if (nd.type === 'Identifier' && HANDLER_SINK_GLOBAL_IDENTS.has(nd.name)) {
        // Ignore property keys, non-computed member properties, and parameter/declaration names.
        if (parent) {
          if (parent.type === 'MemberExpression' && !parent.computed && parent.property === nd) return;
          if (parent.type === 'Property' && !parent.computed && parent.key === nd) return;
          if (parent.type === 'VariableDeclarator' && parent.id === nd) return;
          if ((parent.type === 'FunctionExpression' || parent.type === 'FunctionDeclaration') && parent.id === nd) return;
        }
        hasSinkSyntax = true;
      }
    });
    if (hasSinkSyntax) return false;
    const locInExtractedScript = (loc) => {
      if (!loc || loc.file !== tracePageKey) return false;
      const line = loc.line;
      const col = loc.col || 0;
      for (let ei = 0; ei < projectExtractedList.length; ei++) {
        const pe = projectExtractedList[ei];
        if (pe.traceFile !== tracePageKey) continue;
        const o = pe.origin;
        if (line > o.startLine && line < o.endLine) return true;
        if (line === o.startLine && line === o.endLine && col >= o.startCol && col <= o.endCol) return true;
        if (line === o.startLine && line < o.endLine && col >= o.startCol) return true;
        if (line === o.endLine && line > o.startLine && col <= o.endCol) return true;
      }
      return false;
    };
    const isPageHandlerLoc = (loc) => !!(loc && loc.file === tracePageKey && !locInExtractedScript(loc));
    for (const fl of srcTrace.taintFlows || []) {
      if (fl && fl.sink && isPageHandlerLoc(fl.sink.location)) return false;
    }
    for (const ih of srcTrace.innerHtmlAssignments || []) {
      if (ih && (isPageHandlerLoc(ih.location) || isPageHandlerLoc(ih.site))) return false;
    }
    for (const c of srcTrace.calls || []) {
      const eff = c && c.resolved && c.resolved.effect;
      if (!eff) continue;
      if ((eff.kind === 'html-write' || eff.kind === 'dom-attr-write' ||
           eff.kind === 'code-eval' || eff.kind === 'css-rule-write' ||
           eff.kind === 'navigation') && isPageHandlerLoc(c.site)) {
        return false;
      }
    }
    return true;
  };

  const scriptPageCount = Object.create(null);
  for (let pi = 0; pi < projects.length; pi++) {
    const seenInThis = new Set();
    const order = projects[pi].order;
    for (let oi = 0; oi < order.length; oi++) {
      const p = order[oi];
      if (seenInThis.has(p)) continue;
      seenInThis.add(p);
      scriptPageCount[p] = (scriptPageCount[p] || 0) + 1;
    }
  }
  const convertedUnderOptionsTrace = new Set();

  for (const project of projects) {
    checkSignal();
    // Reuse a caller-supplied precomputed `options.trace` whenever every
    // user-JS file in this project is already represented unmodified in
    // `options.trace.files` — including multi-page HTML projects, same-line
    // extracted inline `<script>` blocks (matched by exact byte span when no
    // executable `<iframe srcdoc>` is present), single-string `analyze(html)` traces keyed
    // under `<input>`, vendored external scripts (including ones whose ES
    // import specifiers were rewritten in Stage 1), and inert or trace-verified
    // sink-free generated `*.handlers.js` files — remapping trace coordinates
    // in O(trace) instead of running a redundant second whole-program `analyze()`.
    const projectExtracted = [];
    const vendorUrlToLocal = new Map();
    const pendingHandlerChecks = [];
    const skipReuseJs = new Set();
    const pageToks = project.page ? htmlTokensByPage.get(project.page) : null;
    const hasExecutableSrcdoc = !!(pageToks && pageToks.some(tok => {
      if ((tok.type !== 'start' && tok.type !== 'self') || tok.inert || tok.ignored || tok.tagName !== 'iframe') {
        return false;
      }
      const attr = Array.isArray(tok.attrs) ? tok.attrs.find(a => a.name === 'srcdoc') : null;
      if (!attr || typeof attr.value !== 'string') return false;
      return /<script\b|\bon[a-z]+\s*=|javascript:/i.test(attr.value);
    }));
    let hasSpecEditsInProject = false;
    let canReuseProjectTrace =
      options.trace != null &&
      options.trace.files != null &&
      !hasExecutableSrcdoc;
    if (canReuseProjectTrace) {
      for (let pi = 0; pi < project.order.length; pi++) {
        const p = project.order[pi];
        if (inertGeneratedJs.has(p) || convertedUnderOptionsTrace.has(p)) {
          skipReuseJs.add(p);
          continue;
        }
        if (handlersPageByPath[p]) {
          pendingHandlerChecks.push(p);
          continue;
        }
        if (specEditsByPath[p]) hasSpecEditsInProject = true;
        if (vendoredPaths.has(p)) {
          const remoteUrl = vendorUrlByPath[p];
          const origSrc = preRewriteSourceByPath[p] != null ? preRewriteSourceByPath[p] : currentJs[p];
          if (remoteUrl && options.trace.files[remoteUrl] === origSrc) {
            vendorUrlToLocal.set(remoteUrl, p);
            continue;
          }
          canReuseProjectTrace = false;
          break;
        }
        const orig = extractedScriptOrigins[p];
        if (orig && orig.file && typeof files[orig.file] === 'string') {
          if (options.trace.files[orig.file] === files[orig.file]) {
            projectExtracted.push({ name: p, origin: orig, traceFile: orig.file });
            continue;
          }
          const aliasKey = traceFileByContent ? traceFileByContent.get(files[orig.file]) : null;
          if (aliasKey) {
            projectExtracted.push({ name: p, origin: orig, traceFile: aliasKey });
            continue;
          }
        }
        const origLocalSrc = preRewriteSourceByPath[p] != null ? preRewriteSourceByPath[p] : currentJs[p];
        if (!generatedJs.has(p) && options.trace.files[p] === origLocalSrc) {
          continue;
        }
        canReuseProjectTrace = false;
        break;
      }
      if (canReuseProjectTrace && pendingHandlerChecks.length > 0) {
        for (let hi = 0; hi < pendingHandlerChecks.length; hi++) {
          const hp = pendingHandlerChecks[hi];
          if (isHandlerFileSinkFreeInTrace(hp, options.trace, projectExtracted)) {
            skipReuseJs.add(hp);
          } else {
            canReuseProjectTrace = false;
            break;
          }
        }
      }
      if (canReuseProjectTrace && projectExtracted.length > 1) {
        const sorted = projectExtracted.slice().sort((a, b) => {
          if (a.origin.file !== b.origin.file) return a.origin.file < b.origin.file ? -1 : 1;
          if (a.origin.startLine !== b.origin.startLine) return a.origin.startLine - b.origin.startLine;
          return a.origin.startCol - b.origin.startCol;
        });
        for (let si = 1; si < sorted.length; si++) {
          const prev = sorted[si - 1].origin;
          const cur = sorted[si].origin;
          if (cur.file === prev.file &&
              (cur.startLine < prev.endLine ||
               (cur.startLine === prev.endLine && cur.startCol <= prev.endCol))) {
            canReuseProjectTrace = false;
            break;
          }
        }
      }
    }

    let trace;
    if (canReuseProjectTrace) {
      if (projectExtracted.length > 0 || vendorUrlToLocal.size > 0 || hasSpecEditsInProject) {
        const projectFiles = Object.create(null);
        for (const p of project.order) projectFiles[p] = currentJs[p];
        trace = remapTraceForConvertedProject(options.trace, projectExtracted, vendorUrlToLocal, projectFiles);
      } else {
        trace = options.trace;
      }
    } else {
      const liveFiles = Object.create(null);
      for (const p of project.order) liveFiles[p] = currentJs[p];

      const analyzeOpts = Object.assign(extractAnalyzeOptions(options), {
        project: project.order,
        includeUncalledFunctions: true,
      });
      if (project.page && files[project.page]) {
        analyzeOpts.htmlSchemaSources = [files[project.page]];
      } else if (htmlPaths.length > 0) {
        analyzeOpts.htmlSchemaSources = htmlPaths.map(hp => files[hp]);
      }

      trace = await analyze(liveFiles, analyzeOpts);
    }

    for (const jsPath of project.order) {
      if (canReuseProjectTrace && skipReuseJs.has(jsPath)) continue;
      const src = currentJs[jsPath];
      if (src == null) continue;
      const isSharedScript = (scriptPageCount[jsPath] || 0) > 1;
      const converted = convertJsFileDetailed(src, trace, jsPath, {
        reservedNames,
        preParsed: parsedJsByPath.get(jsPath) || null,
        pageElements: { ids: (project.page && !isSharedScript) ? (pageIds[project.page] || mergedIds) : mergedIds },
        scriptKind: scriptKinds[jsPath] || (htmlPaths.length > 0 && !project.page ? null : 'classic'),
        untrustedUrlSchemes: options.untrustedUrlSchemes,
      });
      for (const d of converted.diagnostics) report(d);
      const rewritten = converted.code;
      if (rewritten !== src) {
        if (preRewriteSourceByPath[jsPath] == null) preRewriteSourceByPath[jsPath] = src;
        currentJs[jsPath] = rewritten;
        output[jsPath] = rewritten;
        parsedJsByPath.delete(jsPath);
      }
      if (canReuseProjectTrace) convertedUnderOptionsTrace.add(jsPath);
    }
  }

  return { files: output, diagnostics };
}


module.exports = Object.freeze({
  convertProject,
  convertProjectDetailed,
  convertHtmlMarkup,
  convertJsFile,
  convertJsFileDetailed,
  parseStyleDecls,
  emitDomCalls,
  EditTree,
  RUNTIME_HELPERS,
  isDangerousStaticUrl,
  SAFE_DATA_IMAGE_RE,
});

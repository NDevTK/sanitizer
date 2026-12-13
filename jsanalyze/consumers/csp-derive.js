// csp-derive.js — Content-Security-Policy derivation consumer
// (Wave 12 / Phase E, D11)
//
// Walks a completed trace and derives a minimal CSP from the
// native DOM APIs the analyzed bundle actually uses. Every
// directive's source list is the union of:
//
//   * Concrete URL origins passed to a network-capable API
//     (fetch / XHR / WebSocket / Beacon / Worker / etc.) or
//     assigned to a url-sink property (script.src, img.src,
//     iframe.src, link.href).
//   * Concrete `<script src>` / `<img src>` / `<iframe src>`
//     strings the engine found via trace.stringLiterals and
//     trace.domMutations.
//   * `'self'` as the default same-origin allowance.
//
// The consumer also checks for inline-script / inline-style
// risks (innerHtmlAssignments, inline script blocks) and
// flags `'unsafe-inline'` / `'unsafe-eval'` when the code
// actually needs them. Flagging is advisory — the consumer
// emits the directive values so callers can decide policy.
//
// Public API:
//
//   const csp = require('jsanalyze/consumers/csp-derive');
//   const policy = await csp.derive(input, options?);
//     // returns {
//     //   'script-src':  ["'self'", 'https://cdn.example.com', ...],
//     //   'connect-src': ["'self'", 'https://api.example.com', ...],
//     //   'frame-src':   [...],
//     //   'worker-src':  [...],
//     //   'img-src':     ["'self'", ...],
//     //   'style-src':   ["'self'", ...],
//     //   'report-unsafe-inline': boolean,
//     //   'report-unsafe-eval':   boolean,
//     //   meta: { sources: {...} },
//     //   partial:  boolean,
//     //   warnings: trace.warnings,
//     // }
//
// Design notes
// ------------
//
//   * One analyze() call per derive(), many queries over the
//     result. The trace is the stable multi-consumer contract
//     — every observation this consumer needs already exists
//     on the trace (calls, stringLiterals, domMutations,
//     innerHtmlAssignments, taintFlows).
//
//   * No coupling to engine internals. Uses the public
//     `analyze` + `query` API only.
//
//   * Consumer picks its own accept set: csp-derive
//     tolerates every reason because the derived policy is
//     already a union (over-approximation of the bundle's
//     actual needs).

'use strict';

const { analyze, query, defaultTypeDB: TDB, smt: SMT } = require('../src/index.js');
const V = query.value;

const TRUSTED_TYPE_POLICY_RE = /^[A-Za-z0-9\-#=_/@.%]+$/;
const UNSAFE_CSP_ORIGIN_RE = /[\u0000-\u0020\u007f;,'"`\\]/;
const ALLOWED_NETWORK_SCHEMES = new Set(['http:', 'https:', 'ws:', 'wss:', 'ftp:']);

const CSS_URL_STYLE_PROPS = new Set([
  'background', 'backgroundimage', 'background-image',
  'liststyle', 'liststyleimage', 'list-style', 'list-style-image',
  'mask', 'maskimage', 'mask-image', 'webkitmaskimage', '-webkit-mask-image',
  'borderimage', 'borderimagesource', 'border-image', 'border-image-source',
  'cursor', 'shapeoutside', 'shape-outside',
]);

const TEXT_INSERT_METHODS = new Set([
  'appendChild', 'insertBefore', 'replaceChild',
  'append', 'prepend', 'replaceChildren', 'insertAdjacentText',
]);

function mayBeStringCodeArg(v) {
  return V.mayBeStringCode(v);
}

function isIdentCharCode(c) {
  return (c >= 48 && c <= 57) || (c >= 65 && c <= 90) ||
    (c >= 97 && c <= 122) || c === 45 || c === 95 || c >= 128;
}

// Iterative CSS lexer extracting `@import` targets and `url(...)` resources
// while ignoring CSS comments, ignoring `url(...)` inside CSS string property
// values (e.g. `content: "url(...)"`), handling quoted URLs containing `)` in
// both `@import` and `url()`, and tracking `@font-face` blocks so extensionless
// font URLs route to `font-src`.
function extractCssResources(cssText) {
  const s = String(cssText || '');
  const n = s.length;
  const imports = [];
  const urls = [];
  let i = 0;
  let braceDepth = 0;
  let pendingFontFace = false;
  let fontFaceDepth = null;

  function skipWsAndComments() {
    while (i < n) {
      const ch = s[i];
      if (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r' || ch === '\f') {
        i++;
        continue;
      }
      if (ch === '/' && i + 1 < n && s[i + 1] === '*') {
        const end = s.indexOf('*/', i + 2);
        i = end < 0 ? n : end + 2;
        continue;
      }
      break;
    }
  }

  function readCssString() {
    const quote = s[i++];
    let out = '';
    while (i < n) {
      const ch = s[i++];
      if (ch === '\\') {
        if (i < n) out += s[i++];
        continue;
      }
      if (ch === quote) break;
      out += ch;
    }
    return out;
  }

  function readUrlArg() {
    // Assumes caller already positioned right after `url(`.
    skipWsAndComments();
    if (i >= n) return null;
    let raw = '';
    if (s[i] === '"' || s[i] === "'") {
      raw = readCssString();
      skipWsAndComments();
      if (i < n && s[i] === ')') i++;
      else {
        const closeIdx = s.indexOf(')', i);
        i = closeIdx < 0 ? n : closeIdx + 1;
      }
    } else {
      while (i < n) {
        const ch = s[i];
        if (ch === ')') { i++; break; }
        if (ch === '\\' && i + 1 < n) { raw += s[i + 1]; i += 2; continue; }
        if (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r' || ch === '\f') {
          skipWsAndComments();
          if (i < n && s[i] === ')') i++;
          break;
        }
        raw += ch;
        i++;
      }
    }
    const trimmed = raw.trim();
    return trimmed || null;
  }

  while (i < n) {
    const ch = s[i];
    if (ch === '/' && i + 1 < n && s[i + 1] === '*') {
      const end = s.indexOf('*/', i + 2);
      i = end < 0 ? n : end + 2;
      continue;
    }
    // Consume standalone CSS string literals so `content: "url(...)"` is ignored.
    if (ch === '"' || ch === "'") {
      readCssString();
      continue;
    }
    if (ch === '{') {
      braceDepth++;
      if (pendingFontFace) {
        fontFaceDepth = braceDepth;
        pendingFontFace = false;
      }
      i++;
      continue;
    }
    if (ch === '}') {
      if (fontFaceDepth !== null && braceDepth === fontFaceDepth) {
        fontFaceDepth = null;
      }
      if (braceDepth > 0) braceDepth--;
      pendingFontFace = false;
      i++;
      continue;
    }
    if (ch === ';') {
      pendingFontFace = false;
      i++;
      continue;
    }
    if (ch === '@') {
      const start = i + 1;
      let j = start;
      while (j < n && isIdentCharCode(s.charCodeAt(j))) j++;
      const atName = s.slice(start, j).toLowerCase();
      i = j;
      if (atName === 'font-face') {
        pendingFontFace = true;
        continue;
      }
      if (atName === 'import') {
        skipWsAndComments();
        if (i < n && (s[i] === '"' || s[i] === "'")) {
          const imp = readCssString().trim();
          if (imp) imports.push(imp);
        } else if (i + 4 <= n && s.slice(i, i + 4).toLowerCase() === 'url(') {
          i += 4;
          const imp = readUrlArg();
          if (imp) imports.push(imp);
        }
        continue;
      }
      continue;
    }
    if ((ch === 'u' || ch === 'U') &&
        i + 4 <= n &&
        s.slice(i, i + 4).toLowerCase() === 'url(' &&
        (i === 0 || !isIdentCharCode(s.charCodeAt(i - 1)))) {
      i += 4;
      const u = readUrlArg();
      if (u) urls.push({ url: u, inFontFace: fontFaceDepth !== null });
      continue;
    }
    i++;
  }
  return { imports, urls };
}

function collectConcreteStrings(v, out) {
  const { values } = V.concreteStrings(v);
  for (let i = 0; i < values.length; i++) out.push(values[i]);
}

function inspectHtmlStringForInline(htmlStr, isDocWrite) {
  const s = String(htmlStr || '');
  const hasStyle = /<style\b/i.test(s) || /(?:^|[\s"'/])style\s*=/i.test(s);
  const hasHandler = /(?:^|[\s"'/])on[a-z]+\s*=/i.test(s);
  const hasJsUrl = /\b(?:href|src|action|formaction|xlink:href|data)\s*=\s*(?:["'][\u0000-\u0020]*|[\u0000-\u0020]*)javascript:/i.test(s);
  const hasSrcdoc = /(?:^|[\s"'/])srcdoc\s*=/i.test(s);
  const hasInlineScript = !!isDocWrite && /<script\b(?![^>]*\bsrc\s*=)/i.test(s);
  return {
    script: hasInlineScript || hasHandler || hasJsUrl || hasSrcdoc,
    style: hasStyle,
  };
}

function inspectHtmlValueForInline(v, isDocWrite) {
  if (!v) return { script: true, style: true };
  const prims = V.concretePrimitives(v);
  if (!prims.complete) {
    // Dynamic / opaque / strPattern / top HTML writes can inject arbitrary markup.
    return { script: true, style: true };
  }
  let script = false;
  let style = false;
  for (let i = 0; i < prims.values.length; i++) {
    const x = prims.values[i];
    if (typeof x === 'string') {
      const r = inspectHtmlStringForInline(x, isDocWrite);
      if (r.script) script = true;
      if (r.style) style = true;
    }
  }
  return { script, style };
}

function parseSrcsetUrls(srcsetStr) {
  const s = String(srcsetStr || '').trim();
  if (!s) return [];
  const out = [];
  // WHATWG srcset candidate splitting: each candidate is `<url> [descriptor]`,
  // separated by commas; a URL itself may contain internal commas when followed
  // by non-whitespace (e.g. CDN transform params `w_100,h_100/a.jpg 1x, b.jpg 2x`).
  let i = 0;
  const n = s.length;
  while (i < n) {
    while (i < n && (s[i] === ' ' || s[i] === '\t' || s[i] === '\n' || s[i] === '\r' || s[i] === ',')) i++;
    if (i >= n) break;
    const urlStart = i;
    while (i < n && s[i] !== ' ' && s[i] !== '\t' && s[i] !== '\n' && s[i] !== '\r') {
      if (s[i] === ',') {
        // Trailing comma terminates a descriptor-less candidate if followed by whitespace or end.
        if (i + 1 >= n || /\s/.test(s[i + 1])) break;
      }
      i++;
    }
    let url = s.slice(urlStart, i);
    while (url.endsWith(',')) url = url.slice(0, -1);
    if (url) out.push(url);
    // Skip optional descriptor until the next comma.
    while (i < n && s[i] !== ',') i++;
    if (i < n && s[i] === ',') i++;
  }
  return out;
}

function resolveDocumentBaseHref(trace, contextUrl) {
  const hr = trace && trace.htmlResources;
  if (!hr || !Array.isArray(hr.directives)) return null;
  for (const d of hr.directives) {
    if (d && d.directive === 'base-uri' && typeof d.url === 'string' && d.url.trim()) {
      const raw = d.url.replace(/[\t\n\r]+/g, '').replace(/^[\u0000-\u0020]+|[\u0000-\u0020]+$/g, '');
      if (!raw) continue;
      const baseForBase = contextUrl ? tryParseUrl(contextUrl) : null;
      let parsed = null;
      if (raw.startsWith('//')) {
        if (raw.length > 2 && raw[2] !== '/' && raw[2] !== '\\') {
          const scheme = (baseForBase && ALLOWED_NETWORK_SCHEMES.has(baseForBase.protocol))
            ? baseForBase.protocol : 'https:';
          parsed = tryParseUrl(scheme + raw);
        }
      } else {
        parsed = baseForBase ? tryParseUrl(raw, baseForBase.href) : tryParseUrl(raw);
      }
      if (parsed && ALLOWED_NETWORK_SCHEMES.has(parsed.protocol) && parsed.origin && parsed.origin !== 'null') {
        return parsed.href;
      }
      break;
    }
  }
  return null;
}

function normalizeOriginOpts(baseOrOpts) {
  if (!baseOrOpts) return { contextUrl: null, baseHref: null };
  if (typeof baseOrOpts === 'string') return { contextUrl: baseOrOpts, baseHref: null };
  return {
    contextUrl: typeof baseOrOpts.contextUrl === 'string' ? baseOrOpts.contextUrl : null,
    baseHref: typeof baseOrOpts.baseHref === 'string' ? baseOrOpts.baseHref : null,
  };
}

async function derive(input, options) {
  if (options !== undefined && (typeof options !== 'object' || options === null || Array.isArray(options))) {
    throw new TypeError('csp-derive.derive: options must be a plain object');
  }
  options = options || {};
  const trace = options.trace || await analyze(input, {
    typeDB: options.typeDB || TDB,
    accept: options.accept,
    watchers: options.watchers,
    smtTimeoutMs: options.smtTimeoutMs,
    z3: options.z3,
    solver: options.solver,
    signal: options.signal,
    sourceType: options.sourceType,
    inputType: options.inputType,
    project: options.project,
    contextUrl: options.contextUrl,
    fetchExternal: options.fetchExternal,
    loadExternal: options.loadExternal,
    logger: options.logger,
    onCall: options.onCall,
    onFlow: options.onFlow,
  });

  const contextUrl = typeof options.contextUrl === 'string' ? options.contextUrl : null;
  const baseHref = resolveDocumentBaseHref(trace, contextUrl);
  const originOpts = { contextUrl, baseHref };
  const baseUriOriginOpts = { contextUrl, baseHref: null };

  const defaultSrc     = new Set(["'self'"]);
  const scriptSrc      = new Set();
  const connectSrc     = new Set();
  const frameSrc       = new Set();
  const workerSrc      = new Set();
  const imgSrc         = new Set();
  const styleSrc       = new Set();
  const mediaSrc       = new Set();
  const fontSrc        = new Set();
  const objectSrc      = new Set();
  const baseUri        = new Set(["'self'"]);
  const formAction     = new Set(["'self'"]);
  const frameAncestors = new Set(["'self'"]);
  const manifestSrc    = new Set();
  const trustedTypes   = new Set();

  const sources = {
    'default-src':     [],
    'script-src':      [],
    'connect-src':     [],
    'frame-src':       [],
    'worker-src':      [],
    'img-src':         [],
    'style-src':       [],
    'media-src':       [],
    'font-src':        [],
    'object-src':      [],
    'base-uri':        [],
    'form-action':     [],
    'frame-ancestors': [],
    'manifest-src':    [],
    'trusted-types':   [],
  };

  let needsUnsafeInlineScript = false;
  let needsUnsafeInlineStyle  = false;
  let hasLegacyHtmlWrite      = false;
  let needsUnsafeEval         = false;

  for (const ih of trace.innerHtmlAssignments || []) {
    hasLegacyHtmlWrite = true;
    const flags = inspectHtmlValueForInline(ih && ih.value, false);
    if (flags.script) needsUnsafeInlineScript = true;
    if (flags.style)  needsUnsafeInlineStyle  = true;
  }

  function addStaticOrigin(rawUrl, set, list, site, optsOverride) {
    const origin = originOf(rawUrl, optsOverride || originOpts);
    if (origin) {
      set.add(origin);
      list.push({ origin, site, source: 'html' });
    }
  }

  function addSrcsetValue(val, site) {
    if (!val) return;
    for (const vr of V.variants(val)) {
      const strs = V.concreteStrings(vr);
      if (strs.complete) {
        for (const s of strs.values) {
          for (const u of parseSrcsetUrls(s)) {
            const origin = originOf(u, originOpts);
            if (origin) {
              imgSrc.add(origin);
              sources['img-src'].push({ origin, site, source: 'srcset' });
            }
          }
        }
        continue;
      }
      // Dynamic srcset: check any leading static candidate, and if the dynamic
      // slot can introduce a new candidate (after comma/whitespace) or unlocked host, widen to `*`.
      const pat = V.concatPattern(vr);
      let prefix = pat ? pat.prefix : '';
      if (!prefix) {
        const fExpr = V.formulaExpr(vr);
        if (fExpr) prefix = SMT.extractStaticPrefix(fExpr);
      }
      if (prefix) {
        const cands = parseSrcsetUrls(prefix);
        for (let ci = 0; ci < cands.length - 1; ci++) {
          const origin = originOf(cands[ci], originOpts);
          if (origin) {
            imgSrc.add(origin);
            sources['img-src'].push({ origin, site, source: 'srcset' });
          }
        }
        if (!/[,\s]/.test(prefix)) {
          const locked = extractLockedOriginFromPrefix(prefix, originOpts);
          if (locked) {
            if (locked !== "'self'") {
              imgSrc.add(locked);
              sources['img-src'].push({ origin: locked, site, source: 'srcset.prefix' });
            }
            // Dynamic tail could still append `, https://evil/...`, so conservatively allow `*`.
          }
        }
      }
      imgSrc.add('*');
      sources['img-src'].push({ origin: '*', site, source: 'srcset.dynamic', labels: V.labels(vr) });
    }
  }

  function addCssTextOrigins(cssText, site, sourceLabel, forceFont) {
    const srcTag = sourceLabel || 'css';
    const { imports, urls } = extractCssResources(cssText);
    for (const imp of imports) {
      const origin = originOf(imp, originOpts);
      if (origin) {
        styleSrc.add(origin);
        sources['style-src'].push({ origin, site, source: srcTag });
      }
    }
    for (const item of urls) {
      const origin = originOf(item.url, originOpts);
      if (!origin) continue;
      if (forceFont || item.inFontFace || /\.(woff2?|ttf|otf|eot)(?:[?#]|$)/i.test(item.url)) {
        fontSrc.add(origin);
        sources['font-src'].push({ origin, site, source: srcTag });
      } else {
        imgSrc.add(origin);
        sources['img-src'].push({ origin, site, source: srcTag });
      }
    }
  }

  function addCssValueOrigins(cssVal, site, sourceLabel, opts) {
    if (!cssVal) return;
    const forceFont = !!(opts && opts.forceFont);
    const urlProp = !!(opts && opts.urlProp);
    const fullRule = !!(opts && opts.fullRule);
    const srcTag = sourceLabel || 'css-api';

    for (const vr of V.variants(cssVal)) {
      const prims = V.concretePrimitives(vr);
      if (prims.complete) {
        for (const x of prims.values) {
          if (typeof x === 'string') addCssTextOrigins(x, site, srcTag, forceFont);
        }
        continue;
      }

      // Dynamic CSS value (`strPattern`, `opaque`, `top`).
      const pat = V.concatPattern(vr);
      let prefix = pat ? pat.prefix : '';
      const suffix = pat ? pat.suffix : '';
      if (!prefix) {
        const fExpr = V.formulaExpr(vr);
        if (fExpr) prefix = SMT.extractStaticPrefix(fExpr);
      }

      if (prefix) addCssTextOrigins(prefix, site, srcTag, forceFont);
      if (suffix) addCssTextOrigins(suffix, site, srcTag, forceFont);

      // Inspect an unclosed `@import ...` or `url(...` right before the dynamic slot.
      const unclosedImport = prefix.match(/@import\s+(?:url\(\s*)?["']?([^"')\s;]*)$/i);
      if (unclosedImport) {
        const locked = extractLockedOriginFromPrefix(unclosedImport[1], originOpts);
        if (locked) {
          if (locked !== "'self'") {
            styleSrc.add(locked);
            sources['style-src'].push({ origin: locked, site, source: srcTag + '.prefix' });
          }
        } else {
          styleSrc.add('*');
          sources['style-src'].push({ origin: '*', site, source: srcTag + '.dynamic' });
        }
        continue;
      }
      const unclosedUrl = prefix.match(/url\(\s*["']?([^"')\s]*)$/i);
      if (unclosedUrl) {
        const inFontFace = forceFont || /@font-face\b[^}]*$/i.test(prefix);
        const targetSet = inFontFace ? fontSrc : imgSrc;
        const targetKey = inFontFace ? 'font-src' : 'img-src';
        const locked = extractLockedOriginFromPrefix(unclosedUrl[1], originOpts);
        if (locked) {
          if (locked !== "'self'") {
            targetSet.add(locked);
            sources[targetKey].push({ origin: locked, site, source: srcTag + '.prefix' });
          }
        } else {
          targetSet.add('*');
          sources[targetKey].push({ origin: '*', site, source: srcTag + '.dynamic' });
        }
        continue;
      }

      if (forceFont) {
        fontSrc.add('*');
        sources['font-src'].push({ origin: '*', site, source: srcTag + '.dynamic' });
      } else if (urlProp) {
        imgSrc.add('*');
        sources['img-src'].push({ origin: '*', site, source: srcTag + '.dynamic' });
      } else if (fullRule && !prefix) {
        // Completely dynamic CSS rule text (e.g. `sheet.replaceSync(userCss)`).
        imgSrc.add('*');
        sources['img-src'].push({ origin: '*', site, source: srcTag + '.dynamic' });
        styleSrc.add('*');
        sources['style-src'].push({ origin: '*', site, source: srcTag + '.dynamic' });
      }
    }
  }

  // Pre-scan trace.domMutations to collect `rel` and `as` metadata on each
  // `HTMLLinkElement` instance (keyed by domCell/objId) so `<link href=...>`
  // routes accurately instead of unconditionally landing in `style-src`.
  const linkMetaByKey = new Map();
  function targetKeyOf(target) {
    if (!target || typeof target !== 'object') return null;
    return target.domCell || target.objId || null;
  }
  function recordLinkAttr(target, attrName, val) {
    const key = targetKeyOf(target);
    if (!key) return;
    const a = String(attrName || '').toLowerCase();
    if (a !== 'rel' && a !== 'as') return;
    const vals = [];
    collectConcreteStrings(val, vals);
    if (vals.length === 0) return;
    let rec = linkMetaByKey.get(key);
    if (!rec) { rec = { rels: new Set(), ases: new Set() }; linkMetaByKey.set(key, rec); }
    for (const s of vals) {
      if (a === 'rel') {
        for (const tok of s.toLowerCase().split(/\s+/)) {
          if (tok) rec.rels.add(tok);
        }
      } else {
        const t = s.trim().toLowerCase();
        if (t) rec.ases.add(t);
      }
    }
  }
  for (const m of trace.domMutations || []) {
    if (!/Link/i.test(m.targetType || '')) continue;
    if (m.category === 'property-set' && (m.kind === 'rel' || m.kind === 'as')) {
      recordLinkAttr(m.target, m.kind, m.args && m.args[0]);
    } else if (m.category === 'method' && (m.kind === 'setAttribute' || m.kind === 'setAttributeNS')) {
      const attrArg = m.kind === 'setAttributeNS' ? (m.args && m.args[1]) : (m.args && m.args[0]);
      const valArg = m.kind === 'setAttributeNS' ? (m.args && m.args[2]) : (m.args && m.args[1]);
      const attrStr = V.asConcrete(attrArg);
      if (typeof attrStr === 'string') {
        recordLinkAttr(m.target, attrStr, valArg);
      }
    }
  }

  function routeLinkHref(val, site, target) {
    const key = targetKeyOf(target);
    const meta = key ? linkMetaByKey.get(key) : null;
    if (!meta || (meta.rels.size === 0 && meta.ases.size === 0)) {
      addOrigins(val, styleSrc, sources['style-src'], site, originOpts);
      return;
    }
    const dirs = new Set();
    for (const asVal of meta.ases) {
      if (asVal === 'script') dirs.add('script-src');
      else if (asVal === 'font') dirs.add('font-src');
      else if (asVal === 'style') dirs.add('style-src');
      else if (asVal === 'image') dirs.add('img-src');
      else if (asVal === 'audio' || asVal === 'video' || asVal === 'track') dirs.add('media-src');
      else if (asVal === 'fetch') dirs.add('connect-src');
      else if (asVal === 'worker') dirs.add('worker-src');
      else if (asVal === 'document') dirs.add('frame-src');
      else if (asVal === 'object' || asVal === 'embed') dirs.add('object-src');
    }
    for (const relVal of meta.rels) {
      if (relVal === 'stylesheet') dirs.add('style-src');
      else if (relVal === 'modulepreload') dirs.add('script-src');
      else if (relVal === 'icon' || relVal === 'apple-touch-icon' || relVal === 'mask-icon') dirs.add('img-src');
      else if (relVal === 'manifest') dirs.add('manifest-src');
    }
    for (const dir of dirs) {
      const targetSet = directiveSets[dir];
      const targetList = sources[dir];
      if (targetSet && targetList) {
        addOrigins(val, targetSet, targetList, site, originOpts);
      }
    }
  }

  function routeElementUrl(targetType, attrName, val, site, target, nsUri) {
    const t = targetType || '';
    const rawAttr = String(attrName || '').toLowerCase();
    const colonIdx = rawAttr.indexOf(':');
    const attr = colonIdx >= 0 ? rawAttr.slice(colonIdx + 1) : rawAttr;
    const isXlink = (colonIdx >= 0 && rawAttr.slice(0, colonIdx) === 'xlink') ||
      nsUri === 'http://www.w3.org/1999/xlink';

    if (attr === 'src') {
      if (/Script/i.test(t)) addOrigins(val, scriptSrc, sources['script-src'], site, originOpts);
      else if (/Iframe|Frame/i.test(t)) addOrigins(val, frameSrc, sources['frame-src'], site, originOpts);
      else if (/Img|Image/i.test(t)) addOrigins(val, imgSrc, sources['img-src'], site, originOpts);
      else if (/Video|Audio|Media|Source|Track/i.test(t)) addOrigins(val, mediaSrc, sources['media-src'], site, originOpts);
      else if (/Embed/i.test(t)) addOrigins(val, objectSrc, sources['object-src'], site, originOpts);
      return;
    }
    if (attr === 'srcset') {
      addSrcsetValue(val, site);
      return;
    }
    if (attr === 'href') {
      if (/Link/i.test(t)) routeLinkHref(val, site, target);
      else if (/Base/i.test(t)) addOrigins(val, baseUri, sources['base-uri'], site, baseUriOriginOpts);
      else if (/Script/i.test(t)) addOrigins(val, scriptSrc, sources['script-src'], site, originOpts);
      else if (isXlink || /Img|Image/i.test(t)) addOrigins(val, imgSrc, sources['img-src'], site, originOpts);
      return;
    }
    if (attr === 'data' && /Object/i.test(t)) {
      addOrigins(val, objectSrc, sources['object-src'], site, originOpts);
      return;
    }
    if ((attr === 'action' || attr === 'formaction') && /Form|Input|Button/i.test(t)) {
      addOrigins(val, formAction, sources['form-action'], site, originOpts);
      return;
    }
    if (attr === 'poster' && /Video/i.test(t)) {
      addOrigins(val, imgSrc, sources['img-src'], site, originOpts);
      return;
    }
    if (attr === 'srcdoc' && /Iframe|Frame/i.test(t)) {
      needsUnsafeInlineScript = true;
    }
  }

  const directiveSets = {
    'script-src': scriptSrc,
    'connect-src': connectSrc,
    'worker-src': workerSrc,
    'frame-src': frameSrc,
    'img-src': imgSrc,
    'style-src': styleSrc,
    'font-src': fontSrc,
    'media-src': mediaSrc,
    'object-src': objectSrc,
    'manifest-src': manifestSrc,
  };

  // --- 1. Call sites: semantic-effect driven via `query.effects(trace)` + FontFace / Audio ctors ---
  for (const c of query.effects(trace)) {
    const eff = c.resolved && c.resolved.effect;
    if (!eff) continue;

    if (eff.kind === 'network-request' && !eff.xhrOp && typeof eff.urlArg === 'number') {
      const arg = c.args && c.args[eff.urlArg];
      for (const v of V.variants(arg)) {
        if (V.hasType(v, 'Request')) {
          const reqUrl = V.prop(v, 'url');
          addOrigins(reqUrl || v, connectSrc, sources['connect-src'], c.site, originOpts);
        } else {
          addOrigins(v, connectSrc, sources['connect-src'], c.site, originOpts);
        }
      }
      continue;
    }

    if (eff.kind === 'resource-load') {
      const dir = eff.resourceType === 'script' ? 'script-src'
        : eff.resourceType === 'worker' ? 'worker-src'
        : null;
      const targetSet = dir ? directiveSets[dir] : null;
      const targetSources = dir ? sources[dir] : null;
      if (targetSet && targetSources) {
        if (eff.allArgs) {
          for (const sArg of c.args || []) addOrigins(sArg, targetSet, targetSources, c.site, originOpts);
        } else if (typeof eff.urlArg === 'number') {
          addOrigins(c.args && c.args[eff.urlArg], targetSet, targetSources, c.site, originOpts);
        }
      }
      continue;
    }

    if (eff.kind === 'html-write') {
      if (eff.inlineHtml) {
        hasLegacyHtmlWrite = true;
        const htmlArg = typeof eff.htmlArg === 'number' ? (c.args && c.args[eff.htmlArg]) : null;
        const isDocWrite = eff.method === 'document.write' || eff.method === 'document.writeln';
        const flags = inspectHtmlValueForInline(htmlArg, isDocWrite);
        if (flags.script) needsUnsafeInlineScript = true;
        if (flags.style)  needsUnsafeInlineStyle  = true;
      }
      continue;
    }

    if (eff.kind === 'trusted-types-policy' && typeof eff.nameArg === 'number') {
      const nameArg = c.args && c.args[eff.nameArg];
      const names = [];
      collectConcreteStrings(nameArg, names);
      for (const pname of names) {
        if (TRUSTED_TYPE_POLICY_RE.test(pname)) {
          trustedTypes.add(pname);
          sources['trusted-types'].push({ origin: pname, site: c.site, source: 'trusted-types' });
        }
      }
      continue;
    }

    if (eff.kind === 'css-rule-write') {
      // Constructable Stylesheets (`CSSStyleSheet.replaceSync` / `replace` / `insertRule`)
      // do not require `'unsafe-inline'` under CSP3 `style-src 'self'`, though
      // `url(...)` and `@import` rules inside them still govern resource origins.
      if (typeof eff.cssTextArg === 'number') {
        const cssArg = c.args && c.args[eff.cssTextArg];
        addCssValueOrigins(cssArg, c.site, 'css-api', { fullRule: true });
      }
      continue;
    }

    if (eff.kind === 'code-eval') {
      if (eff.form === 'eval' || eff.form === 'function-ctor') {
        needsUnsafeEval = true;
      } else if (eff.form === 'timer' && typeof eff.codeArg === 'number') {
        const arg0 = c.args && c.args[eff.codeArg];
        if (mayBeStringCodeArg(arg0)) {
          needsUnsafeEval = true;
        }
      }
    }
  }

  // Additional unmodeled global resource constructors (`new FontFace(...)`, `new Audio(...)`).
  // Guard with `!c.resolved.isUserClosure` so shadowed user functions produce zero FPs.
  for (const c of trace.calls || []) {
    if (!c || !c.isConstruct) continue;
    if (c.resolved && c.resolved.isUserClosure) continue;
    if (c.reachability === 'unreachable') continue;
    const cname = (c.callee && (c.callee.calleeName || c.callee.text)) || '';
    if (cname === 'FontFace') {
      const srcArg = c.args && c.args[1];
      if (srcArg) addCssValueOrigins(srcArg, c.site, 'font-face', { forceFont: true });
    } else if (cname === 'Audio') {
      const urlArg = c.args && c.args[0];
      if (urlArg) addOrigins(urlArg, mediaSrc, sources['media-src'], c.site, originOpts);
    }
  }

  // --- 2. DOM property writes & setAttribute/setAttributeNS/style/node-insert calls via trace.domMutations
  for (const m of trace.domMutations || []) {
    const t = m.targetType || '';
    if (m.category === 'property-set') {
      const prop = m.kind;
      const val = m.args && m.args[0];
      if (prop === 'src' || prop === 'srcset' || prop === 'href' || prop === 'data' ||
          prop === 'action' || prop === 'formaction' || prop === 'formAction' ||
          prop === 'poster' || prop === 'srcdoc') {
        routeElementUrl(t, prop, val, m.site, m.target, null);
      } else if (prop === 'textContent' || prop === 'text' || prop === 'innerText') {
        if (/Script/i.test(t)) {
          needsUnsafeInlineScript = true;
        } else if (/Style/i.test(t)) {
          needsUnsafeInlineStyle = true;
          addCssValueOrigins(val, m.site, 'dom-style-el', { fullRule: false });
        }
      } else if (t === 'CSSStyleDeclaration') {
        const lowerProp = String(prop || '').toLowerCase();
        if (lowerProp === 'csstext') {
          addCssValueOrigins(val, m.site, 'dom-style', { urlProp: false, fullRule: false });
        } else if (CSS_URL_STYLE_PROPS.has(lowerProp)) {
          addCssValueOrigins(val, m.site, 'dom-style', { urlProp: true });
        }
      }
      continue;
    }
    if (m.category === 'method' && (m.kind === 'setAttribute' || m.kind === 'setAttributeNS')) {
      const nsArg = m.kind === 'setAttributeNS' ? (m.args && m.args[0]) : null;
      const nsConc = V.asConcrete(nsArg);
      const nsUri = typeof nsConc === 'string' ? nsConc : null;
      const attrArg = m.kind === 'setAttributeNS' ? (m.args && m.args[1]) : (m.args && m.args[0]);
      const valArg = m.kind === 'setAttributeNS' ? (m.args && m.args[2]) : (m.args && m.args[1]);
      const attrNames = [];
      collectConcreteStrings(attrArg, attrNames);
      for (const rawName of attrNames) {
        const attrName = rawName.toLowerCase();
        const colonIdx = attrName.indexOf(':');
        const localName = colonIdx >= 0 ? attrName.slice(colonIdx + 1) : attrName;
        if (localName.length > 2 && localName.slice(0, 2) === 'on') {
          needsUnsafeInlineScript = true;
        } else if (localName === 'style') {
          needsUnsafeInlineStyle = true;
          addCssValueOrigins(valArg, m.site, 'dom-style-attr', { urlProp: false, fullRule: false });
        } else {
          routeElementUrl(t, attrName, valArg, m.site, m.target, nsUri);
        }
      }
      continue;
    }
    if (m.category === 'method' && t === 'CSSStyleDeclaration' && m.kind === 'setProperty') {
      const propArg = m.args && m.args[0];
      const valArg = m.args && m.args[1];
      const propNames = [];
      collectConcreteStrings(propArg, propNames);
      for (const pn of propNames) {
        if (CSS_URL_STYLE_PROPS.has(pn.toLowerCase())) {
          addCssValueOrigins(valArg, m.site, 'dom-style', { urlProp: true });
        }
      }
      continue;
    }
    if (m.category === 'method' && TEXT_INSERT_METHODS.has(m.kind)) {
      if (/Script/i.test(t)) {
        needsUnsafeInlineScript = true;
      } else if (/Style/i.test(t)) {
        needsUnsafeInlineStyle = true;
        for (const arg of m.args || []) {
          const argStr = V.asConcrete(arg);
          if (typeof argStr === 'string') {
            addCssTextOrigins(argStr, m.site, 'dom-style-el', false);
          }
        }
      }
    }
  }

  // --- 3. Static HTML & CSS resources pre-extracted on trace.htmlResources ---
  const allDirectiveSets = Object.assign({
    'base-uri': baseUri,
    'form-action': formAction,
  }, directiveSets);
  const hr = trace.htmlResources || null;
  if (hr) {
    if (hr.hasInlineScript || hr.hasInlineHandler || hr.hasJavascriptUrl || hr.hasSrcdoc) {
      needsUnsafeInlineScript = true;
    }
    if (hr.hasInlineStyle) {
      needsUnsafeInlineStyle = true;
    }
    for (const d of hr.directives || []) {
      const targetSet = allDirectiveSets[d.directive];
      const targetList = sources[d.directive];
      if (targetSet && targetList) {
        const optsForDir = d.directive === 'base-uri' ? baseUriOriginOpts : originOpts;
        addStaticOrigin(d.url, targetSet, targetList, d.site, optsForDir);
      }
    }
    for (const s of hr.scripts || []) {
      if (s && s.kind === 'es-import') {
        const u = s.resolvedUrl || s.url;
        if (u) addStaticOrigin(u, scriptSrc, sources['script-src'], s.site, originOpts);
      }
    }
    for (const c of hr.cssTexts || []) {
      if (c.source === 'html-inline-style') {
        const { urls } = extractCssResources(c.css);
        for (const item of urls) {
          addStaticOrigin(item.url, imgSrc, sources['img-src'], c.site, originOpts);
        }
      } else {
        addCssTextOrigins(c.css, c.site, c.source || 'css', false);
      }
    }
  }

  // --- 4. Defaults ---------------------------------------------------
  scriptSrc.add("'self'");
  connectSrc.add("'self'");
  imgSrc.add("'self'");
  styleSrc.add("'self'");
  mediaSrc.add("'self'");
  fontSrc.add("'self'");
  if (objectSrc.size === 0) objectSrc.add("'none'");

  const needsUnsafeInline = needsUnsafeInlineScript || needsUnsafeInlineStyle || hasLegacyHtmlWrite;

  const policy = {
    schemaVersion: '1',
    'default-src':     Array.from(defaultSrc).sort(),
    'script-src':      Array.from(scriptSrc).sort(),
    'connect-src':     Array.from(connectSrc).sort(),
    'frame-src':       Array.from(frameSrc).sort(),
    'worker-src':      Array.from(workerSrc).sort(),
    'img-src':         Array.from(imgSrc).sort(),
    'style-src':       Array.from(styleSrc).sort(),
    'media-src':       Array.from(mediaSrc).sort(),
    'font-src':        Array.from(fontSrc).sort(),
    'object-src':      Array.from(objectSrc).sort(),
    'base-uri':        Array.from(baseUri).sort(),
    'form-action':     Array.from(formAction).sort(),
    'frame-ancestors': Array.from(frameAncestors).sort(),
    'report-unsafe-inline':        needsUnsafeInline,
    'report-unsafe-inline-script': needsUnsafeInlineScript,
    'report-unsafe-inline-style':  needsUnsafeInlineStyle,
    'report-unsafe-eval':          needsUnsafeEval,
    meta: { sources },
    partial:  trace.partial,
    warnings: trace.warnings,
  };
  if (manifestSrc.size > 0) {
    manifestSrc.add("'self'");
    policy['manifest-src'] = Array.from(manifestSrc).sort();
  }
  if (trustedTypes.size > 0) {
    policy['trusted-types'] = Array.from(trustedTypes).sort();
    policy['require-trusted-types-for'] = ["'script'"];
  }
  return policy;
}

function addOrigins(rootValue, set, sources, site, originOpts) {
  if (!rootValue) return;
  const worklist = [rootValue];
  const seenObjs = new Set();
  while (worklist.length > 0) {
    const value = worklist.pop();
    if (!value) continue;
    for (const v of V.variants(value)) {
      V.match(v, {
        concrete: (x) => {
          if (typeof x.value !== 'string') return;
          const origin = originOf(x.value, originOpts);
          if (origin) {
            set.add(origin);
            sources.push({ origin, site, source: 'concrete' });
          }
        },
        oneOf: (x) => {
          for (const s of V.concreteStrings(x).values) {
            const origin = originOf(s, originOpts);
            if (origin) {
              set.add(origin);
              sources.push({ origin, site, source: 'oneOf' });
            }
          }
        },
        strPattern: (x) => {
          const pat = V.concatPattern(x);
          const prefix = pat ? pat.prefix : '';
          if (prefix) {
            const locked = extractLockedOriginFromPrefix(prefix, originOpts);
            if (locked) {
              if (locked !== "'self'") {
                set.add(locked);
                sources.push({ origin: locked, site, source: 'strPattern.prefix' });
              }
              return;
            }
          }
          set.add('*');
          sources.push({ origin: '*', site, source: 'strPattern.unlocked', labels: V.labels(x) });
        },
        top: (x) => {
          set.add('*');
          sources.push({ origin: '*', site, source: 'top', labels: V.labels(x) });
        },
        opaque: (x) => {
          const pat = V.concatPattern(x);
          if (pat && pat.prefix) {
            const locked = extractLockedOriginFromPrefix(pat.prefix, originOpts);
            if (locked) {
              if (locked !== "'self'") {
                set.add(locked);
                sources.push({ origin: locked, site, source: 'strPattern.prefix' });
              }
              return;
            }
          }
          const fExpr = V.formulaExpr(x);
          if (fExpr) {
            const locked = extractLockedOriginFromFormula(fExpr, originOpts);
            if (locked) {
              if (locked !== "'self'") {
                set.add(locked);
                sources.push({ origin: locked, site, source: 'formula.prefix' });
              }
              return;
            }
          }
          set.add('*');
          sources.push({ origin: '*', site, source: 'opaque', labels: V.labels(x) });
        },
        object: (x) => {
          if (seenObjs.has(x)) return;
          seenObjs.add(x);
          if (V.hasType(x, 'URL')) {
            const href = V.prop(x, 'href');
            if (href) worklist.push(href);
          } else if (V.hasType(x, 'Request')) {
            const url = V.prop(x, 'url');
            if (url) worklist.push(url);
          }
        },
        _: () => {},
      });
    }
  }
}

function extractLockedOriginFromPrefix(prefix, originOpts) {
  const cleaned = String(prefix || '')
    .replace(/[\t\n\r]+/g, '')
    .replace(/^[\u0000-\u0020]+/, '');
  if (!cleaned) return null;
  if (/^(?:data|blob|filesystem|mediastream):/i.test(cleaned)) {
    return originOf(cleaned, originOpts);
  }
  if (/^(?:https?|wss?|ftp):\/\/[^/?#\\@]+[/?#]/i.test(cleaned)) {
    return originOf(cleaned, originOpts);
  }
  if (/^\/\/[^/?#\\@]+[/?#]/.test(cleaned)) {
    return originOf(cleaned, originOpts);
  }
  if (cleaned.length >= 2 && cleaned[0] === '/' && cleaned[1] !== '/' && cleaned[1] !== '\\') {
    if (originOpts && originOpts.baseHref) {
      const resolved = originOf(cleaned, originOpts);
      return resolved || "'self'";
    }
    return "'self'";
  }
  return null;
}

// Extract the leading concrete string prefix from an SMT-LIB formula via the
// engine's canonical `SMT.extractStaticPrefix`. If that static prefix already
// locks the URL's origin (complete authority followed by `/`, `?`, or `#`,
// or a non-protocol-relative path starting with `/x` where `x` is neither
// `/` nor `\`, or `data:`/`blob:`), return the locked origin (`'self'` for
// same-origin paths); otherwise return null so the caller falls back to `*`.
function extractLockedOriginFromFormula(expr, originOpts) {
  return extractLockedOriginFromPrefix(SMT.extractStaticPrefix(expr), originOpts);
}

// originOf(url, baseOrOpts?) → 'https://example.com' | 'data:' | 'blob:' | ... | null.
// Strips ASCII tabs/newlines and leading/trailing C0 controls per WHATWG URL,
// rejects non-network/dangerous schemes (`javascript:`, `vbscript:`, `about:`,
// `mailto:`, `tel:`), handles case-insensitive special schemes (`DATA:`,
// `BLOB:`), resolves protocol-relative URLs (`//cdn.example.com/...`) against
// `contextUrl`/`baseHref` scheme, resolves relative URLs against `<base href>`
// when present, and parses strictly with WHATWG `URL` (zero regex fallback)
// rejecting any CSP-unsafe characters to prevent directive/header injection.
function originOf(url, baseOrOpts) {
  if (typeof url !== 'string') return null;
  const cleaned = url
    .replace(/[\t\n\r]+/g, '')
    .replace(/^[\u0000-\u0020]+|[\u0000-\u0020]+$/g, '');
  if (!cleaned) return null;
  const lower = cleaned.toLowerCase();

  // Explicitly reject non-origin/dangerous schemes BEFORE any URL parse.
  if (lower.startsWith('javascript:') ||
      lower.startsWith('vbscript:') ||
      lower.startsWith('about:') ||
      lower.startsWith('mailto:') ||
      lower.startsWith('tel:') ||
      lower.startsWith('file:')) {
    return null;
  }

  // Case-insensitive CSP scheme-sources.
  if (lower.startsWith('data:')) return 'data:';
  if (lower.startsWith('blob:')) return 'blob:';
  if (lower.startsWith('filesystem:')) return 'filesystem:';
  if (lower.startsWith('mediastream:')) return 'mediastream:';

  const opts = normalizeOriginOpts(baseOrOpts);
  const parsedContext = opts.contextUrl ? tryParseUrl(opts.contextUrl) : null;
  const contextOrigin = (parsedContext && ALLOWED_NETWORK_SCHEMES.has(parsedContext.protocol) &&
    parsedContext.origin && parsedContext.origin !== 'null') ? parsedContext.origin : null;
  const parsedBase = opts.baseHref ? tryParseUrl(opts.baseHref) : null;

  let u = null;
  if (cleaned.startsWith('//')) {
    if (cleaned.length <= 2 || cleaned[2] === '/' || cleaned[2] === '\\') return null;
    let scheme = 'https:';
    if (parsedBase && ALLOWED_NETWORK_SCHEMES.has(parsedBase.protocol)) {
      scheme = parsedBase.protocol;
    } else if (parsedContext && ALLOWED_NETWORK_SCHEMES.has(parsedContext.protocol)) {
      scheme = parsedContext.protocol;
    }
    u = tryParseUrl(scheme + cleaned);
  } else if (/^[a-z][a-z0-9+.-]*:/i.test(cleaned)) {
    const scheme = cleaned.slice(0, cleaned.indexOf(':') + 1).toLowerCase();
    if (!ALLOWED_NETWORK_SCHEMES.has(scheme)) return null;
    u = tryParseUrl(cleaned);
  } else {
    // Relative path: only resolves to an explicit origin when a `<base href>` is present.
    if (!parsedBase || !ALLOWED_NETWORK_SCHEMES.has(parsedBase.protocol)) return null;
    u = tryParseUrl(cleaned, parsedBase.href);
    if (u && contextOrigin && u.origin === contextOrigin) return null;
  }

  if (!u || !ALLOWED_NETWORK_SCHEMES.has(u.protocol)) return null;
  if (!u.origin || u.origin === 'null') return null;
  if (UNSAFE_CSP_ORIGIN_RE.test(u.origin)) return null;
  return u.origin;
}

function tryParseUrl(url, base) {
  if (typeof URL !== 'function') return null;
  try {
    return base !== undefined ? new URL(url, base) : new URL(url);
  } catch (_) {
    return null;
  }
}

const CSP_DIRECTIVE_ORDER = [
  'default-src', 'script-src', 'style-src', 'img-src', 'connect-src',
  'frame-src', 'worker-src', 'font-src', 'media-src', 'object-src',
  'manifest-src', 'base-uri', 'form-action', 'frame-ancestors',
  'trusted-types', 'require-trusted-types-for',
];

function format(policy) {
  if (!policy || typeof policy !== 'object') return '';
  const parts = [];
  for (const dir of CSP_DIRECTIVE_ORDER) {
    const vals = policy[dir];
    if (Array.isArray(vals) && vals.length > 0) {
      parts.push(dir + ' ' + vals.join(' '));
    }
  }
  return parts.join('; ');
}

module.exports = Object.freeze({
  derive,
  format,
  originOf,
});

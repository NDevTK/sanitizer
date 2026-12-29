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

const { query, smt: SMT, html: HTML } = require('../src/index.js');
const { assertPlainOptions, resolveTrace } = require('./shared.js');
const V = query.value;

const TRUSTED_TYPE_POLICY_RE = /^[A-Za-z0-9\-#=_/@.%]+$/;
const UNSAFE_CSP_ORIGIN_RE = /[\u0000-\u0020\u007f;,'"`\\]/;
const ALLOWED_NETWORK_SCHEMES = new Set(['http:', 'https:', 'ws:', 'wss:', 'ftp:']);

const CSS_URL_STYLE_PROPS = new Set([
  'background', 'backgroundimage', 'background-image',
  'liststyle', 'liststyleimage', 'list-style', 'list-style-image',
  'mask', 'maskimage', 'mask-image', 'webkitmask', '-webkit-mask', 'webkitmaskimage', '-webkit-mask-image',
  'maskbordersource', 'mask-border-source',
  'borderimage', 'borderimagesource', 'border-image', 'border-image-source',
  'webkitborderimage', '-webkit-border-image',
  'offsetpath', 'offset-path',
  'cursor', 'shapeoutside', 'shape-outside',
  'filter', 'backdropfilter', 'backdrop-filter', 'clippath', 'clip-path', 'content',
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

const CSS_RESOURCE_HINT_RE = /(?:url\s*\(|image-set\s*\(|src\s*\(|@import\b)/i;
const CSS_SCAN_OUTER_RE = /\/\*|["']|@(?:font-face|import)(?![A-Za-z0-9_\-\x80-\uFFFF])|(?:url|src|-webkit-image-set|image-set)\(/gi;
const CSS_SCAN_FONT_RE = /\/\*|["'{};]|@(?:font-face|import)(?![A-Za-z0-9_\-\x80-\uFFFF])|(?:url|src|-webkit-image-set|image-set)\(/gi;

// Iterative CSS lexer extracting `@import` targets, `url(...)`, and
// `image-set(...)` / `-webkit-image-set(...)` resources while ignoring CSS
// comments, ignoring `url(...)` inside CSS string property values (e.g.
// `content: "url(...)"`), handling quoted URLs containing `)` in both
// `@import` and `url()`, and tracking `@font-face` blocks so extensionless
// font URLs route to `font-src`.
function extractCssResources(cssText) {
  const s = String(cssText || '');
  const n = s.length;
  const imports = [];
  const urls = [];
  if (n === 0 || !CSS_RESOURCE_HINT_RE.test(s)) return { imports, urls };
  let i = 0;
  let braceDepth = 0;
  let pendingFontFace = false;
  let fontFaceDepth = null;

  function skipWsAndComments() {
    while (i < n) {
      const c = s.charCodeAt(i);
      if (c === 32 || c === 9 || c === 10 || c === 13 || c === 12) {
        i++;
        continue;
      }
      if (c === 47 && i + 1 < n && s.charCodeAt(i + 1) === 42) {
        const end = s.indexOf('*/', i + 2);
        i = end < 0 ? n : end + 2;
        continue;
      }
      break;
    }
  }

  function skipCssString() {
    const quoteCode = s.charCodeAt(i++);
    while (i < n) {
      const c = s.charCodeAt(i++);
      if (c === 92) {
        if (i < n) i++;
        continue;
      }
      if (c === quoteCode) break;
    }
  }

  function readCssString() {
    const quoteCode = s.charCodeAt(i++);
    let start = i;
    let out = '';
    while (i < n) {
      const c = s.charCodeAt(i);
      if (c === 92) {
        if (i > start) out += s.slice(start, i);
        i++;
        if (i < n) out += s[i++];
        start = i;
        continue;
      }
      if (c === quoteCode) {
        if (i > start) out += s.slice(start, i);
        i++;
        return out;
      }
      i++;
    }
    if (i > start) out += s.slice(start, i);
    return out;
  }

  function matchUrlAt(pos) {
    if (pos + 4 > n) return false;
    const c1 = s.charCodeAt(pos + 1);
    const c2 = s.charCodeAt(pos + 2);
    return (c1 === 114 || c1 === 82) && (c2 === 108 || c2 === 76) && s.charCodeAt(pos + 3) === 40;
  }

  function readSrcStringArg() {
    skipWsAndComments();
    if (i >= n) return null;
    const fc = s.charCodeAt(i);
    if (fc !== 34 && fc !== 39) return null;
    const raw = readCssString().trim();
    skipWsAndComments();
    if (i < n && s.charCodeAt(i) === 41) i++;
    return raw || null;
  }

  function readUrlArg() {
    // Assumes caller already positioned right after `url(`.
    skipWsAndComments();
    if (i >= n) return null;
    let raw = '';
    const fc = s.charCodeAt(i);
    if (fc === 34 || fc === 39) {
      raw = readCssString();
      skipWsAndComments();
      if (i < n && s.charCodeAt(i) === 41) i++;
      else {
        const closeIdx = s.indexOf(')', i);
        i = closeIdx < 0 ? n : closeIdx + 1;
      }
    } else {
      let start = i;
      while (i < n) {
        const c = s.charCodeAt(i);
        if (c === 41) {
          if (i > start) raw += s.slice(start, i);
          i++;
          break;
        }
        if (c === 92 && i + 1 < n) {
          if (i > start) raw += s.slice(start, i);
          raw += s[i + 1];
          i += 2;
          start = i;
          continue;
        }
        if (c === 32 || c === 9 || c === 10 || c === 13 || c === 12) {
          if (i > start) raw += s.slice(start, i);
          skipWsAndComments();
          if (i < n && s.charCodeAt(i) === 41) i++;
          start = i;
          break;
        }
        i++;
      }
      if (i >= n && i > start) raw += s.slice(start, i);
    }
    const trimmed = raw.trim();
    return trimmed || null;
  }

  function readImageSetArgs() {
    // Assumes caller already positioned right after `image-set(` or `-webkit-image-set(`.
    let depth = 1;
    while (i < n && depth > 0) {
      const c = s.charCodeAt(i);
      if (c === 47 && i + 1 < n && s.charCodeAt(i + 1) === 42) {
        const end = s.indexOf('*/', i + 2);
        i = end < 0 ? n : end + 2;
        continue;
      }
      if (c === 41) { depth--; i++; continue; }
      if (c === 40) { depth++; i++; continue; }
      if ((c === 117 || c === 85) && matchUrlAt(i) &&
          (i === 0 || !isIdentCharCode(s.charCodeAt(i - 1)))) {
        i += 4;
        const u = readUrlArg();
        if (u) urls.push({ url: u, inFontFace: fontFaceDepth !== null });
        continue;
      }
      if ((c === 116 || c === 84) && i + 5 <= n &&
          s.charCodeAt(i + 4) === 40 &&
          s.slice(i, i + 5).toLowerCase() === 'type(' &&
          (i === 0 || !isIdentCharCode(s.charCodeAt(i - 1)))) {
        // Skip MIME argument of `type("image/avif")` so it is not read as a URL.
        i += 5;
        let td = 1;
        while (i < n && td > 0) {
          const tc = s.charCodeAt(i);
          if (tc === 34 || tc === 39) skipCssString();
          else if (tc === 40) { td++; i++; }
          else if (tc === 41) { td--; i++; }
          else i++;
        }
        continue;
      }
      if (c === 34 || c === 39) {
        const str = readCssString().trim();
        if (depth === 1 && str) {
          urls.push({ url: str, inFontFace: fontFaceDepth !== null });
        }
        continue;
      }
      i++;
    }
  }

  while (i < n) {
    const re = (pendingFontFace || fontFaceDepth !== null) ? CSS_SCAN_FONT_RE : CSS_SCAN_OUTER_RE;
    re.lastIndex = i;
    const m = re.exec(s);
    if (!m) break;
    i = m.index;
    const c = s.charCodeAt(i);
    if (c === 47) {
      const end = s.indexOf('*/', i + 2);
      i = end < 0 ? n : end + 2;
      continue;
    }
    // Consume standalone CSS string literals so `content: "url(...)"` is ignored.
    if (c === 34 || c === 39) {
      skipCssString();
      continue;
    }
    if (c === 123) {
      braceDepth++;
      if (pendingFontFace) {
        fontFaceDepth = braceDepth;
        pendingFontFace = false;
      }
      i++;
      continue;
    }
    if (c === 125) {
      if (fontFaceDepth !== null && braceDepth === fontFaceDepth) {
        fontFaceDepth = null;
      }
      if (braceDepth > 0) braceDepth--;
      pendingFontFace = false;
      i++;
      continue;
    }
    if (c === 59) {
      pendingFontFace = false;
      i++;
      continue;
    }
    if (c === 64) {
      const tokLen = m[0].length;
      i += tokLen;
      if (tokLen === 10) {
        pendingFontFace = true;
      } else {
        skipWsAndComments();
        if (i < n && (s.charCodeAt(i) === 34 || s.charCodeAt(i) === 39)) {
          const imp = readCssString().trim();
          if (imp) imports.push(imp);
        } else if (i < n && (s.charCodeAt(i) === 117 || s.charCodeAt(i) === 85) && matchUrlAt(i)) {
          i += 4;
          const imp = readUrlArg();
          if (imp) imports.push(imp);
        }
      }
      continue;
    }
    const tokLen = m[0].length;
    if (i > 0 && isIdentCharCode(s.charCodeAt(i - 1))) {
      i += tokLen;
      continue;
    }
    i += tokLen;
    if (tokLen === 4) {
      if (c === 117 || c === 85) {
        const u = readUrlArg();
        if (u) urls.push({ url: u, inFontFace: fontFaceDepth !== null });
      } else {
        const u = readSrcStringArg();
        if (u) urls.push({ url: u, inFontFace: fontFaceDepth !== null });
      }
    } else {
      readImageSetArgs();
    }
  }
  return { imports, urls };
}

function collectConcreteStrings(v, out) {
  const { values } = V.concreteStrings(v);
  for (let i = 0; i < values.length; i++) out.push(values[i]);
}

function resolveDocumentBaseHref(trace, contextUrl) {
  const hr = trace && trace.htmlResources;
  if (!hr || !Array.isArray(hr.directives)) return null;
  for (const d of hr.directives) {
    if (d && !d.fromSrcdoc && d.directive === 'base-uri' && typeof d.url === 'string' && d.url.trim()) {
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
  if (!baseOrOpts) return { contextUrl: null, baseHref: null, parsedContext: null, parsedBase: null };
  if (typeof baseOrOpts === 'string') return { contextUrl: baseOrOpts, baseHref: null, parsedContext: null, parsedBase: null };
  return {
    contextUrl: typeof baseOrOpts.contextUrl === 'string' ? baseOrOpts.contextUrl : null,
    baseHref: typeof baseOrOpts.baseHref === 'string' ? baseOrOpts.baseHref : null,
    parsedContext: baseOrOpts.parsedContext || null,
    parsedBase: baseOrOpts.parsedBase || null,
  };
}

function isSameOriginRelativeUrl(rawUrl, opts) {
  if (typeof rawUrl !== 'string') return false;
  const hasTabOrNl = rawUrl.indexOf('\t') >= 0 || rawUrl.indexOf('\n') >= 0 || rawUrl.indexOf('\r') >= 0;
  let cleaned = hasTabOrNl ? rawUrl.replace(/[\t\n\r]+/g, '') : rawUrl;
  if (cleaned.length > 0 && (cleaned.charCodeAt(0) <= 32 || cleaned.charCodeAt(cleaned.length - 1) <= 32)) {
    cleaned = cleaned.replace(/^[\u0000-\u0020]+|[\u0000-\u0020]+$/g, '');
  }
  if (!cleaned) return false;
  const lowerHead = cleaned.slice(0, 16).toLowerCase();
  if (lowerHead.startsWith('javascript:') ||
      lowerHead.startsWith('vbscript:') ||
      lowerHead.startsWith('about:') ||
      lowerHead.startsWith('mailto:') ||
      lowerHead.startsWith('tel:') ||
      lowerHead.startsWith('file:') ||
      lowerHead.startsWith('data:') ||
      lowerHead.startsWith('blob:') ||
      lowerHead.startsWith('filesystem:') ||
      lowerHead.startsWith('mediastream:')) {
    return false;
  }
  if (cleaned.startsWith('//')) return false;
  if (/^[a-z][a-z0-9+.-]*:/i.test(cleaned)) {
    const o = normalizeOriginOpts(opts);
    if (!o.contextUrl) return false;
    const pc = o.parsedContext || tryParseUrl(o.contextUrl);
    const pu = tryParseUrl(cleaned);
    return !!(pc && pu && pc.origin && pc.origin !== 'null' && pc.origin === pu.origin);
  }
  const o = normalizeOriginOpts(opts);
  if (o.baseHref) {
    const pb = o.parsedBase || tryParseUrl(o.baseHref);
    const pc = o.parsedContext || (o.contextUrl ? tryParseUrl(o.contextUrl) : null);
    if (pb && pc && pb.origin && pc.origin && pb.origin !== pc.origin) return false;
  }
  return true;
}

async function derive(inputOrTrace, options) {
  const trace = await resolveTrace(inputOrTrace, options, 'csp-derive.derive');
  return fromTrace(trace, options);
}

function fromTrace(trace, options) {
  assertPlainOptions('csp-derive.fromTrace', options);
  if (!trace || typeof trace !== 'object') {
    throw new TypeError('csp-derive.fromTrace: trace must be a Trace returned by analyze()');
  }
  options = options || {};

  const contextUrl = (typeof options.contextUrl === 'string' && options.contextUrl)
    ? options.contextUrl
    : (typeof trace.contextUrl === 'string' && trace.contextUrl ? trace.contextUrl : null);
  const parsedContextUrl = contextUrl ? tryParseUrl(contextUrl) : null;
  const contextOrigin = (parsedContextUrl && ALLOWED_NETWORK_SCHEMES.has(parsedContextUrl.protocol) &&
    parsedContextUrl.origin && parsedContextUrl.origin !== 'null') ? parsedContextUrl.origin : null;
  const baseHref = resolveDocumentBaseHref(trace, contextUrl);
  const parsedBaseHref = baseHref ? tryParseUrl(baseHref) : null;
  const originOpts = { contextUrl, baseHref, contextOrigin, parsedContext: parsedContextUrl, parsedBase: parsedBaseHref };
  const baseUriOriginOpts = { contextUrl, baseHref: null, contextOrigin, parsedContext: parsedContextUrl, parsedBase: null };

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
  const allDirectiveSets = Object.assign({
    'base-uri': baseUri,
    'form-action': formAction,
  }, directiveSets);

  const sameOriginDirectives = new Set();
  const SAME_ORIGIN_TRACKED = new Set(['frame-src', 'worker-src', 'object-src', 'manifest-src']);

  const originCache = new Map();
  function cachedOriginOf(rawUrl, optsOverride) {
    if (typeof rawUrl !== 'string') return null;
    const useOpts = optsOverride || originOpts;
    const key = (useOpts.baseHref || '') + '\0' + rawUrl;
    let res = originCache.get(key);
    if (res === undefined) {
      res = originOf(rawUrl, useOpts);
      originCache.set(key, res);
    }
    return res;
  }

  function addStaticOrigin(rawUrl, set, list, site, optsOverride, sourceLabel, directiveName) {
    const useOpts = optsOverride || originOpts;
    const origin = cachedOriginOf(rawUrl, useOpts);
    if (origin) {
      if (contextOrigin && origin === contextOrigin) {
        if (directiveName && SAME_ORIGIN_TRACKED.has(directiveName)) {
          sameOriginDirectives.add(directiveName);
        }
        return;
      }
      set.add(origin);
      list.push({ origin, site, source: sourceLabel || 'html' });
    } else if (directiveName && SAME_ORIGIN_TRACKED.has(directiveName) && isSameOriginRelativeUrl(rawUrl, useOpts)) {
      sameOriginDirectives.add(directiveName);
    }
  }

  function addSrcsetValue(val, site) {
    if (!val) return;
    for (const vr of V.variants(val)) {
      const strs = V.concreteStrings(vr);
      if (strs.complete) {
        for (const s of strs.values) {
          for (const u of HTML.parseSrcsetUrls(s)) {
            const origin = originOf(u, originOpts);
            if (origin && !(contextOrigin && origin === contextOrigin)) {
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
      // When every dynamic slot is provably free of `,`, whitespace, `(`, `:`,
      // and `\` (`hasSafeCssHoles` with exact concat parts), no slot can split
      // into a new srcset candidate or override a locked URL prefix.
      if (pat && pat.exact && Array.isArray(pat.parts) && pat.parts.length > 0 && V.hasSafeCssHoles(vr)) {
        const SLOT = '\u0007JSA_SRCSET_SLOT\u0007';
        const synth = pat.parts.map(p => (p === null ? SLOT : p)).join('');
        const synthUrls = HTML.parseSrcsetUrls(synth);
        if (synthUrls.length > 0) {
          const lockedList = [];
          let allLocked = true;
          for (let ci = 0; ci < synthUrls.length; ci++) {
            const su = synthUrls[ci];
            const si = su.indexOf(SLOT);
            if (si < 0) {
              const origin = cachedOriginOf(su, originOpts);
              if (origin) lockedList.push(origin);
            } else {
              const pref = su.slice(0, si);
              const locked = extractLockedOriginFromPrefix(pref, originOpts) ||
                extractLockedBareRelative(pref, vr, pat, originOpts);
              if (!locked) { allLocked = false; break; }
              if (locked !== "'self'") lockedList.push(locked);
            }
          }
          if (allLocked) {
            for (let li = 0; li < lockedList.length; li++) {
              const origin = lockedList[li];
              if (origin && !(contextOrigin && origin === contextOrigin)) {
                imgSrc.add(origin);
                sources['img-src'].push({ origin, site, source: 'srcset.prefix' });
              }
            }
            continue;
          }
        }
      }
      let prefix = pat ? pat.prefix : '';
      if (!prefix) {
        const fExpr = V.formulaExpr(vr);
        if (fExpr) prefix = SMT.extractStaticPrefix(fExpr);
      }
      if (prefix) {
        const cands = HTML.parseSrcsetUrls(prefix);
        for (let ci = 0; ci < cands.length - 1; ci++) {
          const origin = originOf(cands[ci], originOpts);
          if (origin && !(contextOrigin && origin === contextOrigin)) {
            imgSrc.add(origin);
            sources['img-src'].push({ origin, site, source: 'srcset' });
          }
        }
        if (!/[,\s]/.test(prefix)) {
          const locked = extractLockedOriginFromPrefix(prefix, originOpts);
          if (locked) {
            if (locked !== "'self'" && !(contextOrigin && locked === contextOrigin)) {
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

  function addCssTextOrigins(cssText, site, sourceLabel, forceFont, cssOriginOpts) {
    const srcTag = sourceLabel || 'css';
    const useOpts = cssOriginOpts || originOpts;
    const { imports, urls } = extractCssResources(cssText);
    if (imports.length > 0) {
      const seenImpUrls = imports.length > 1 ? new Set() : null;
      const seenImpOrigins = imports.length > 1 ? new Set() : null;
      for (let i = 0; i < imports.length; i++) {
        const imp = imports[i];
        if (seenImpUrls) {
          if (seenImpUrls.has(imp)) continue;
          seenImpUrls.add(imp);
        }
        const origin = cachedOriginOf(imp, useOpts);
        if (origin && !(contextOrigin && origin === contextOrigin)) {
          if (seenImpOrigins) {
            if (seenImpOrigins.has(origin)) continue;
            seenImpOrigins.add(origin);
          }
          styleSrc.add(origin);
          sources['style-src'].push({ origin, site, source: srcTag });
        }
      }
    }
    if (urls.length > 0) {
      const seenImgUrls = urls.length > 1 ? new Set() : null;
      const seenFontUrls = urls.length > 1 ? new Set() : null;
      const seenImgOrigins = urls.length > 1 ? new Set() : null;
      const seenFontOrigins = urls.length > 1 ? new Set() : null;
      for (let i = 0; i < urls.length; i++) {
        const item = urls[i];
        const isFont = forceFont || item.inFontFace || /\.(woff2?|ttf|otf|eot)(?:[?#]|$)/i.test(item.url);
        const urlSet = isFont ? seenFontUrls : seenImgUrls;
        if (urlSet) {
          if (urlSet.has(item.url)) continue;
          urlSet.add(item.url);
        }
        const origin = cachedOriginOf(item.url, useOpts);
        if (!origin || (contextOrigin && origin === contextOrigin)) continue;
        const origSet = isFont ? seenFontOrigins : seenImgOrigins;
        if (origSet) {
          if (origSet.has(origin)) continue;
          origSet.add(origin);
        }
        if (isFont) {
          fontSrc.add(origin);
          sources['font-src'].push({ origin, site, source: srcTag });
        } else {
          imgSrc.add(origin);
          sources['img-src'].push({ origin, site, source: srcTag });
        }
      }
    }
  }

  function addCssValueOrigins(cssVal, site, sourceLabel, opts) {
    if (!cssVal) return;
    const forceFont = !!(opts && opts.forceFont);
    const urlProp = !!(opts && opts.urlProp);
    const declList = !!(opts && opts.declList);
    const fullRule = !!(opts && opts.fullRule);
    const srcTag = sourceLabel || 'css-api';

    const recordWildcard = (targetSet, targetKey, suffixTag, lbls) => {
      targetSet.add('*');
      if (lbls && lbls.length > 0) {
        sources[targetKey].push({ origin: '*', site, source: srcTag + suffixTag, labels: lbls });
      } else {
        sources[targetKey].push({ origin: '*', site, source: srcTag + suffixTag });
      }
    };
    const recordLocked = (targetSet, targetKey, locked, lbls) => {
      if (!locked || locked === "'self'" || (contextOrigin && locked === contextOrigin)) return;
      targetSet.add(locked);
      if (lbls && lbls.length > 0) {
        sources[targetKey].push({ origin: locked, site, source: srcTag + '.prefix', labels: lbls });
      } else {
        sources[targetKey].push({ origin: locked, site, source: srcTag + '.prefix' });
      }
    };

    for (const vr of V.variants(cssVal)) {
      const prims = V.concretePrimitives(vr);
      if (prims.complete) {
        for (const x of prims.values) {
          if (typeof x === 'string') addCssTextOrigins(x, site, srcTag, forceFont);
        }
        continue;
      }

      const vrLabels = V.labels(vr);
      // Dynamic CSS value (`strPattern`, `opaque`, `top`).
      const pat = V.concatPattern(vr);
      const parts = (pat && Array.isArray(pat.parts) && pat.parts.length > 0) ? pat.parts : null;
      let fallbackPrefix = pat ? pat.prefix : '';
      if (!fallbackPrefix) {
        const fExpr = V.formulaExpr(vr);
        if (fExpr) fallbackPrefix = SMT.extractStaticPrefix(fExpr);
      }

      // Scan every concrete literal segment (not only prefix/suffix) so static
      // `url(...)` / `@import` rules between dynamic interpolations are captured.
      if (parts) {
        for (let pi = 0; pi < parts.length; pi++) {
          if (typeof parts[pi] === 'string' && parts[pi]) {
            addCssTextOrigins(parts[pi], site, srcTag, forceFont);
          }
        }
      } else if (fallbackPrefix) {
        addCssTextOrigins(fallbackPrefix, site, srcTag, forceFont);
      }

      // Inspect the static text immediately before each dynamic hole for an
      // unclosed `@import`, `url(`, `image-set(`, or `src(` fetch construct.
      let anyHoleOutsideCssFetch = false;
      let sawExplicitHole = false;
      if (parts) {
        let staticBefore = '';
        for (let pi = 0; pi < parts.length; pi++) {
          const seg = parts[pi];
          if (typeof seg === 'string') {
            staticBefore += seg;
            continue;
          }
          sawExplicitHole = true;
          const unclosedImport = staticBefore.match(/@import\s+(?:url\(\s*)?["']?([^"')\s;]*)$/i);
          if (unclosedImport) {
            const locked = extractLockedOriginFromPrefix(unclosedImport[1], originOpts);
            if (locked) recordLocked(styleSrc, 'style-src', locked, vrLabels);
            else recordWildcard(styleSrc, 'style-src', '.dynamic', vrLabels);
            continue;
          }
          const unclosedUrl = staticBefore.match(/(?:url|(?:-webkit-)?image-set|src)\(\s*["']?([^"')\s]*)$/i);
          if (unclosedUrl) {
            const inFontFace = forceFont || /@font-face\b[^}]*$/i.test(staticBefore);
            const targetSet = inFontFace ? fontSrc : imgSrc;
            const targetKey = inFontFace ? 'font-src' : 'img-src';
            const locked = extractLockedOriginFromPrefix(unclosedUrl[1], originOpts);
            if (locked) recordLocked(targetSet, targetKey, locked, vrLabels);
            else recordWildcard(targetSet, targetKey, '.dynamic', vrLabels);
            continue;
          }
          anyHoleOutsideCssFetch = true;
        }
      } else {
        const unclosedImport = fallbackPrefix.match(/@import\s+(?:url\(\s*)?["']?([^"')\s;]*)$/i);
        if (unclosedImport) {
          const locked = extractLockedOriginFromPrefix(unclosedImport[1], originOpts);
          if (locked) recordLocked(styleSrc, 'style-src', locked, vrLabels);
          else recordWildcard(styleSrc, 'style-src', '.dynamic', vrLabels);
          continue;
        }
        const unclosedUrl = fallbackPrefix.match(/(?:url|(?:-webkit-)?image-set|src)\(\s*["']?([^"')\s]*)$/i);
        if (unclosedUrl) {
          const inFontFace = forceFont || /@font-face\b[^}]*$/i.test(fallbackPrefix);
          const targetSet = inFontFace ? fontSrc : imgSrc;
          const targetKey = inFontFace ? 'font-src' : 'img-src';
          const locked = extractLockedOriginFromPrefix(unclosedUrl[1], originOpts);
          if (locked) recordLocked(targetSet, targetKey, locked, vrLabels);
          else recordWildcard(targetSet, targetKey, '.dynamic', vrLabels);
          continue;
        }
        anyHoleOutsideCssFetch = true;
      }

      if (pat && pat.complete) continue;
      if (sawExplicitHole && !anyHoleOutsideCssFetch) continue;

      // If the entire string is provably free of `(`, `@`, and `\` (e.g. a
      // numeric/CSS-safe value or loop-built rule with only numeric holes and
      // no resource syntax), OR every static literal segment was exact & scanned
      // above and every dynamic hole is provably CSS-token-safe (`C:safe-holes`),
      // no dynamic hole can introduce `url(...)`, `image-set(...)`, or `@import`.
      if (V.hasNoCssResources(vr)) continue;
      if (pat && pat.exact && V.hasSafeCssHoles(vr)) continue;

      if (forceFont) {
        recordWildcard(fontSrc, 'font-src', '.dynamic', vrLabels);
      } else if (urlProp || declList) {
        recordWildcard(imgSrc, 'img-src', '.dynamic', vrLabels);
      } else if (fullRule) {
        // Dynamic CSS rule text (e.g. `style.textContent = userCss` or
        // `sheet.replaceSync("body { " + userCss + " }")`) may introduce
        // arbitrary `url(...)`, `@import`, or `@font-face` fetches.
        recordWildcard(imgSrc, 'img-src', '.dynamic', vrLabels);
        recordWildcard(styleSrc, 'style-src', '.dynamic', vrLabels);
        recordWildcard(fontSrc, 'font-src', '.dynamic', vrLabels);
      }
    }
  }

  // Pre-scan trace.domMutations to collect `rel` and `as` metadata on each
  // `HTMLLinkElement` instance (keyed by domCell/objId across all variants) so
  // `<link href=...>` routes accurately instead of unconditionally landing in `style-src`.
  const linkMetaByKey = new Map();
  function targetKeysOf(target) {
    if (!target || typeof target !== 'object') return [];
    const keys = [];
    const seen = new Set();
    for (const tv of V.variants(target)) {
      const k = tv && (tv.domCell || tv.objId);
      if (k && !seen.has(k)) { seen.add(k); keys.push(k); }
    }
    return keys;
  }
  function staticLinkMetaForKey(key) {
    if (typeof key !== 'string') return null;
    const idM = /^dom:(?:[A-Za-z]*\.?)?getElementById\(([^()]+)\)$/.exec(key);
    if (idM) {
      const info = trace.htmlResources && trace.htmlResources.linkById && trace.htmlResources.linkById[idM[1]];
      if (info) return { rels: info.rels || [], as: info.as || '' };
    }
    const qsM = /^dom:(?:[A-Za-z]*\.?)?querySelector\((.*)\)$/.exec(key);
    if (qsM) {
      const sel = qsM[1];
      const rels = [];
      let asVal = '';
      const relRe = /\[\s*rel\s*[*~|^$]?=\s*(?:"([^"]*)"|'([^']*)'|([^\s\]"']+))\s*(?:[is])?\]/gi;
      let rm;
      while ((rm = relRe.exec(sel)) !== null) {
        const raw = (rm[1] != null ? rm[1] : (rm[2] != null ? rm[2] : rm[3])).toLowerCase();
        for (const tok of raw.split(/\s+/)) if (tok) rels.push(tok);
      }
      const asRe = /\[\s*as\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s\]"']+))\s*(?:[is])?\]/i;
      const am = asRe.exec(sel);
      if (am) asVal = (am[1] != null ? am[1] : (am[2] != null ? am[2] : am[3])).trim().toLowerCase();
      if (rels.length > 0 || asVal) return { rels, as: asVal };
    }
    return null;
  }
  function recordLinkAttr(target, attrName, val) {
    const keys = targetKeysOf(target);
    if (keys.length === 0) return;
    const a = String(attrName || '').toLowerCase();
    if (a !== 'rel' && a !== 'as') return;
    const strs = V.concreteStrings(val);
    for (let ki = 0; ki < keys.length; ki++) {
      const key = keys[ki];
      let rec = linkMetaByKey.get(key);
      if (!rec) { rec = { rels: new Set(), ases: new Set(), hasDynamicAs: false, hasDynamicRel: false }; linkMetaByKey.set(key, rec); }
      if (a === 'as' && !strs.complete) rec.hasDynamicAs = true;
      if (a === 'rel' && !strs.complete) rec.hasDynamicRel = true;
      for (const s of strs.values) {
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
  }
  for (const m of trace.domMutations || []) {
    if (m.category === 'property-set' && (m.kind === 'rel' || m.kind === 'as')) {
      recordLinkAttr(m.target, m.kind, m.args && m.args[0]);
    } else if (m.category === 'method' && (m.kind === 'setAttribute' || m.kind === 'setAttributeNS')) {
      const attrArg = m.kind === 'setAttributeNS' ? (m.args && m.args[1]) : (m.args && m.args[0]);
      const valArg = m.kind === 'setAttributeNS' ? (m.args && m.args[2]) : (m.args && m.args[1]);
      const attrNames = [];
      collectConcreteStrings(attrArg, attrNames);
      for (const attrStr of attrNames) {
        recordLinkAttr(m.target, attrStr, valArg);
      }
    }
  }

  function routeLinkHref(val, site, target) {
    const keys = targetKeysOf(target);
    const rels = new Set();
    const ases = new Set();
    let hasDynamicAs = false;
    let hasDynamicRel = false;
    let anyKnownMeta = false;
    let anyUnknownVariant = keys.length === 0;
    for (let ki = 0; ki < keys.length; ki++) {
      const key = keys[ki];
      const dyn = linkMetaByKey.get(key);
      const stat = staticLinkMetaForKey(key);
      let variantKnown = false;
      if (dyn && (dyn.rels.size > 0 || dyn.ases.size > 0 || dyn.hasDynamicAs || dyn.hasDynamicRel)) {
        variantKnown = true;
        for (const r of dyn.rels) rels.add(r);
        for (const a of dyn.ases) ases.add(a);
        if (dyn.hasDynamicAs) hasDynamicAs = true;
        if (dyn.hasDynamicRel) hasDynamicRel = true;
      }
      if (stat && (stat.rels.length > 0 || stat.as)) {
        variantKnown = true;
        for (const r of stat.rels) rels.add(r);
        if (stat.as) ases.add(stat.as);
      }
      if (variantKnown) anyKnownMeta = true;
      else anyUnknownVariant = true;
    }
    if (!anyKnownMeta) {
      addOrigins(val, styleSrc, sources['style-src'], site, originOpts);
      return;
    }
    const dirs = new Set();
    if (anyUnknownVariant) dirs.add('style-src');
    for (const asVal of ases) {
      if (asVal === 'script' || asVal === 'audioworklet' || asVal === 'paintworklet') dirs.add('script-src');
      else if (asVal === 'font') dirs.add('font-src');
      else if (asVal === 'style') dirs.add('style-src');
      else if (asVal === 'image') dirs.add('img-src');
      else if (asVal === 'audio' || asVal === 'video' || asVal === 'track') dirs.add('media-src');
      else if (asVal === 'fetch') dirs.add('connect-src');
      else if (asVal === 'worker' || asVal === 'sharedworker' || asVal === 'serviceworker') dirs.add('worker-src');
      else if (asVal === 'document' || asVal === 'iframe') dirs.add('frame-src');
      else if (asVal === 'object' || asVal === 'embed') dirs.add('object-src');
      else if (asVal === 'manifest') dirs.add('manifest-src');
    }
    let sawPreload = false;
    let sawPrefetch = false;
    for (const relVal of rels) {
      if (relVal === 'stylesheet') dirs.add('style-src');
      else if (relVal === 'modulepreload') dirs.add('script-src');
      else if (relVal.indexOf('icon') >= 0) dirs.add('img-src');
      else if (relVal === 'manifest') dirs.add('manifest-src');
      else if (relVal === 'preload') sawPreload = true;
      else if (relVal === 'prefetch') sawPrefetch = true;
    }
    if (dirs.size === 0 && sawPrefetch) {
      dirs.add('connect-src');
    }
    if (hasDynamicAs || hasDynamicRel || (sawPreload && ases.size === 0)) {
      dirs.add('script-src');
      dirs.add('style-src');
      dirs.add('img-src');
      dirs.add('font-src');
      dirs.add('connect-src');
      dirs.add('media-src');
    }
    for (const dir of dirs) {
      const targetSet = directiveSets[dir];
      const targetList = sources[dir];
      if (targetSet && targetList) {
        const onSame = SAME_ORIGIN_TRACKED.has(dir) ? () => sameOriginDirectives.add(dir) : null;
        addOrigins(val, targetSet, targetList, site, originOpts, onSame);
      }
    }
  }

  function addPingValue(val, site) {
    if (!val) return;
    for (const vr of V.variants(val)) {
      const strs = V.concreteStrings(vr);
      if (strs.complete) {
        for (const s of strs.values) {
          for (const tok of s.split(/[\t\n\f\r ]+/)) {
            if (!tok) continue;
            const origin = cachedOriginOf(tok, originOpts);
            if (origin && !(contextOrigin && origin === contextOrigin)) {
              connectSrc.add(origin);
              sources['connect-src'].push({ origin, site, source: 'ping' });
            }
          }
        }
        continue;
      }
      connectSrc.add('*');
      sources['connect-src'].push({ origin: '*', site, source: 'ping.dynamic', labels: V.labels(vr) });
    }
  }

  if ((trace.innerHtmlAssignments || []).length > 0) {
    hasLegacyHtmlWrite = true;
  }

  const TAG_TO_WEBIDL_TYPE = Object.freeze({
    script: 'HTMLScriptElement',
    style: 'HTMLStyleElement',
    iframe: 'HTMLIFrameElement',
    frame: 'HTMLFrameElement',
    img: 'HTMLImageElement',
    image: 'SVGImageElement',
    feimage: 'SVGFEImageElement',
    input: 'HTMLInputElement',
    video: 'HTMLVideoElement',
    audio: 'HTMLAudioElement',
    source: 'HTMLSourceElement',
    track: 'HTMLTrackElement',
    embed: 'HTMLEmbedElement',
    object: 'HTMLObjectElement',
    link: 'HTMLLinkElement',
    base: 'HTMLBaseElement',
    form: 'HTMLFormElement',
    button: 'HTMLButtonElement',
    use: 'SVGUseElement',
  });

  function pushInferredTypesFromTarget(target, pushType) {
    if (!target || typeof target !== 'object') return;
    const tagById = trace.htmlResources && trace.htmlResources.tagById;
    for (const tv of V.variants(target)) {
      if (!tv || typeof tv !== 'object') continue;
      if (typeof tv.domSelfTag === 'string' && tv.domSelfTag) {
        const mapped = TAG_TO_WEBIDL_TYPE[tv.domSelfTag.toLowerCase()];
        if (mapped) pushType(mapped);
      }
      const dc = tv.domCell;
      if (typeof dc !== 'string') continue;
      const idM = /^dom:(?:[A-Za-z]*\.?)?getElementById\(([^()]+)\)$/.exec(dc);
      if (idM && tagById && Object.prototype.hasOwnProperty.call(tagById, idM[1])) {
        const mapped = TAG_TO_WEBIDL_TYPE[tagById[idM[1]]];
        if (mapped) pushType(mapped);
        continue;
      }
      const qsM = /^dom:(?:[A-Za-z]*\.?)?querySelector\((.*)\)$/.exec(dc);
      if (qsM) {
        const selList = qsM[1].split(',');
        for (let si = 0; si < selList.length; si++) {
          const branch = selList[si].trim();
          if (!branch) continue;
          // Extract the rightmost compound selector's leading type selector.
          const lastSeg = branch.split(/[\s>+~]+/).pop() || '';
          const tagM = /^([a-zA-Z][a-zA-Z0-9-]*)/.exec(lastSeg);
          if (tagM) {
            const mapped = TAG_TO_WEBIDL_TYPE[tagM[1].toLowerCase()];
            if (mapped) pushType(mapped);
          } else if (tagById) {
            const idSelM = /^#([A-Za-z0-9_-]+)/.exec(lastSeg);
            if (idSelM && Object.prototype.hasOwnProperty.call(tagById, idSelM[1])) {
              const mapped = TAG_TO_WEBIDL_TYPE[tagById[idSelM[1]]];
              if (mapped) pushType(mapped);
            }
          }
        }
      }
    }
  }

  function collectTargetElementTypes(targetType, target) {
    const types = [];
    const seenTypes = new Set();
    const pushType = (tn) => {
      if (typeof tn === 'string' && tn && !seenTypes.has(tn)) {
        seenTypes.add(tn);
        types.push(tn);
      }
    };
    pushType(targetType);
    if (target) {
      for (const tn of V.typeNames(target)) pushType(tn);
      pushInferredTypesFromTarget(target, pushType);
    }
    if (types.length === 0) types.push('');
    return types;
  }

  function valueHasJavascriptScheme(val) {
    if (!val) return false;
    for (const vr of V.variants(val)) {
      if (!vr) continue;
      const strs = V.concreteStrings(vr);
      for (let si = 0; si < strs.values.length; si++) {
        if (HTML.isJavascriptUrl(strs.values[si])) return true;
      }
      if (!strs.complete) {
        const pat = V.concatPattern(vr);
        let pref = pat ? pat.prefix : '';
        if (!pref) {
          const fExpr = V.formulaExpr(vr);
          if (fExpr) pref = SMT.extractStaticPrefix(fExpr);
        }
        if (pref && HTML.isJavascriptUrl(pref)) return true;
      }
    }
    return false;
  }

  function routeElementUrl(targetType, attrName, val, site, target, nsUri) {
    const rawAttr = String(attrName || '').toLowerCase();
    const colonIdx = rawAttr.indexOf(':');
    const attr = colonIdx >= 0 ? rawAttr.slice(colonIdx + 1) : rawAttr;
    const isXlink = (colonIdx >= 0 && rawAttr.slice(0, colonIdx) === 'xlink') ||
      nsUri === 'http://www.w3.org/1999/xlink';

    // Collect all concrete element types across `target` variants alongside
    // `targetType` so a disjunctive receiver (e.g. `HTMLElement | SVGUseElement`)
    // never hides a specific resource-loading element behind generic `HTMLElement`.
    const types = collectTargetElementTypes(targetType, target);

    if ((attr === 'href' || attr === 'src' || attr === 'action' || attr === 'formaction' || attr === 'data') &&
        valueHasJavascriptScheme(val)) {
      needsUnsafeInlineScript = true;
    }

    if (attr === 'srcset' || attr === 'imagesrcset') {
      addSrcsetValue(val, site);
      return;
    }
    if (attr === 'ping') {
      addPingValue(val, site);
      return;
    }

    const routedDirs = new Set();
    const routeOnce = (dir, set, list, opts, onSame) => {
      if (routedDirs.has(dir)) return;
      routedDirs.add(dir);
      addOrigins(val, set, list, site, opts, onSame);
    };
    let routedLink = false;

    for (let ti = 0; ti < types.length; ti++) {
      const t = types[ti];
      const isGenericEl = t === '' || t === 'HTMLElement' || t === 'Element';

      if (attr === 'src') {
        if (/Script/i.test(t)) routeOnce('script-src', scriptSrc, sources['script-src'], originOpts);
        else if (/Iframe|Frame/i.test(t)) routeOnce('frame-src', frameSrc, sources['frame-src'], originOpts, () => sameOriginDirectives.add('frame-src'));
        else if (/Img|Image|Input/i.test(t)) routeOnce('img-src', imgSrc, sources['img-src'], originOpts);
        else if (/Video|Audio|Media|Source|Track/i.test(t)) routeOnce('media-src', mediaSrc, sources['media-src'], originOpts);
        else if (/Embed/i.test(t)) routeOnce('object-src', objectSrc, sources['object-src'], originOpts, () => sameOriginDirectives.add('object-src'));
        else if (isGenericEl) {
          routeOnce('img-src', imgSrc, sources['img-src'], originOpts);
          routeOnce('media-src', mediaSrc, sources['media-src'], originOpts);
        }
      } else if (attr === 'href') {
        if (/Link/i.test(t)) {
          if (!routedLink) { routedLink = true; routeLinkHref(val, site, target); }
        } else if (/Base/i.test(t)) {
          routeOnce('base-uri', baseUri, sources['base-uri'], baseUriOriginOpts);
        } else if (/Script/i.test(t)) {
          routeOnce('script-src', scriptSrc, sources['script-src'], originOpts);
        } else if (isXlink || /Img|Image|Use/i.test(t)) {
          routeOnce('img-src', imgSrc, sources['img-src'], originOpts);
        }
      } else if (attr === 'data' && /Object/i.test(t)) {
        routeOnce('object-src', objectSrc, sources['object-src'], originOpts, () => sameOriginDirectives.add('object-src'));
      } else if ((attr === 'action' || attr === 'formaction') && (isGenericEl || /Form|Input|Button/i.test(t))) {
        routeOnce('form-action', formAction, sources['form-action'], originOpts);
      } else if (attr === 'poster' && (isGenericEl || /Video/i.test(t))) {
        routeOnce('img-src', imgSrc, sources['img-src'], originOpts);
      } else if (attr === 'background' && (isGenericEl || /Body|Table/i.test(t))) {
        routeOnce('img-src', imgSrc, sources['img-src'], originOpts);
      } else if (attr === 'srcdoc' && (isGenericEl || /Iframe|Frame/i.test(t))) {
        // Static concrete srcdoc values are parsed into trace.htmlResources in finalize.js;
        // only dynamic/opaque srcdoc values require conservative unsafe-inline-script.
        if (!V.concreteStrings(val).complete) {
          needsUnsafeInlineScript = true;
        }
      }
    }
  }

  function handleSetAttribute(targetType, target, methodKind, args, site) {
    const isNS = methodKind === 'setAttributeNS';
    const nsArg = isNS ? (args && args[0]) : null;
    const nsConc = V.asConcrete(nsArg);
    const nsUri = typeof nsConc === 'string' ? nsConc : null;
    const attrArg = isNS ? (args && args[1]) : (args && args[0]);
    const valArg = isNS ? (args && args[2]) : (args && args[1]);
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
        addCssValueOrigins(valArg, site, 'dom-style-attr', { declList: true });
      } else {
        routeElementUrl(targetType, attrName, valArg, site, target, nsUri);
      }
    }
  }

  // --- 1. Call sites: semantic-effect driven via `query.effects(trace)` ---
  const untypedDomAttrCalls = [];
  for (const c of query.effects(trace)) {
    const eff = c.resolved && c.resolved.effect;
    if (!eff) continue;

    if (eff.kind === 'dom-attr-write') {
      // Typed DOM receivers are handled via `trace.domMutations` below; retain
      // calls whose receiver includes an untyped opaque/top variant so resource
      // origins, inline event handlers, and inline styles on untyped elements
      // are never dropped.
      const recvVars = c.thisArg ? V.variants(c.thisArg) : [];
      const hasUntypedRecv = recvVars.length === 0 || recvVars.some(tv =>
        !tv || tv.kind === V.KINDS.TOP ||
        (tv.kind === V.KINDS.OPAQUE && V.typeNames(tv).length === 0));
      if (hasUntypedRecv) {
        untypedDomAttrCalls.push(c);
      }
      continue;
    }

    if (eff.kind === 'network-request' && !eff.xhrOp && !eff.wsOp && !eff.reqOp && typeof eff.urlArg === 'number') {
      const arg = c.args && c.args[eff.urlArg];
      const defaultNodeProto = (eff.transport === 'https.request' || eff.transport === 'https.get')
        ? 'https:'
        : ((eff.transport === 'http.request' || eff.transport === 'http.get') ? 'http:' : null);
      const addNetVal = (nv) => {
        for (const v of V.variants(nv)) {
          if (V.hasType(v, 'Request')) {
            const reqUrl = V.prop(v, 'url');
            addOrigins(reqUrl || v, connectSrc, sources['connect-src'], c.site, originOpts);
          } else if (defaultNodeProto && v && v.kind === V.KINDS.OBJECT && !V.hasType(v, 'URL')) {
            const hostVal = V.prop(v, 'host');
            const hostnameVal = V.prop(v, 'hostname');
            if (hostVal || hostnameVal) {
              const protoVal = V.prop(v, 'protocol');
              const portVal = V.prop(v, 'port');
              const protoStrs = protoVal ? V.concreteStrings(protoVal) : null;
              const proto = (protoStrs && protoStrs.complete && protoStrs.values.length === 1)
                ? protoStrs.values[0] : defaultNodeProto;
              const hostStrs = hostVal ? V.concreteStrings(hostVal) : null;
              const hostnameStrs = hostnameVal ? V.concreteStrings(hostnameVal) : null;
              const portRaw = portVal ? V.asConcrete(portVal) : undefined;
              const portStr = (typeof portRaw === 'number' && Number.isFinite(portRaw))
                ? String(portRaw)
                : (typeof portRaw === 'string' && portRaw ? portRaw : null);
              let addedNodeOrigin = false;
              if (hostStrs && hostStrs.complete && hostStrs.values.length > 0) {
                for (let hi = 0; hi < hostStrs.values.length; hi++) {
                  const orig = originOf(proto + '//' + hostStrs.values[hi] + '/', originOpts);
                  if (orig) {
                    connectSrc.add(orig);
                    sources['connect-src'].push({ origin: orig, site: c.site, source: 'node.options', labels: V.labels(hostVal) });
                    addedNodeOrigin = true;
                  }
                }
              } else if (hostnameStrs && hostnameStrs.complete && hostnameStrs.values.length > 0) {
                for (let hi = 0; hi < hostnameStrs.values.length; hi++) {
                  const auth = portStr != null ? (hostnameStrs.values[hi] + ':' + portStr) : hostnameStrs.values[hi];
                  const orig = originOf(proto + '//' + auth + '/', originOpts);
                  if (orig) {
                    connectSrc.add(orig);
                    sources['connect-src'].push({ origin: orig, site: c.site, source: 'node.options', labels: V.labels(hostnameVal) });
                    addedNodeOrigin = true;
                  }
                }
              }
              if (!addedNodeOrigin) {
                connectSrc.add('*');
                sources['connect-src'].push({ origin: '*', site: c.site, source: 'node.options.dynamic', labels: V.labels(hostVal || hostnameVal || v) });
              }
            }
          } else {
            addOrigins(v, connectSrc, sources['connect-src'], c.site, originOpts);
          }
        }
      };
      if (eff.urlArray) {
        let sawArrElem = false;
        for (const av of V.variants(arg)) {
          if (!av || av.kind !== V.KINDS.OBJECT) continue;
          const props = V.props(av);
          if (props) {
            const idxs = Object.keys(props).filter(k => /^(?:0|[1-9]\d*)$/.test(k)).map(Number).sort((a, b) => a - b);
            if (idxs.length > 0) {
              sawArrElem = true;
              for (let ei = 0; ei < idxs.length; ei++) addNetVal(props[String(idxs[ei])]);
            }
          }
          const widenedElem = V.anyElement(av);
          if (widenedElem) {
            sawArrElem = true;
            addNetVal(widenedElem);
          }
        }
        if (!sawArrElem && arg) {
          connectSrc.add('*');
          sources['connect-src'].push({ origin: '*', site: c.site, source: 'cache.addAll.dynamic', labels: V.labels(arg) });
        }
      } else {
        addNetVal(arg);
      }
      continue;
    }

    if (eff.kind === 'resource-load') {
      if (eff.resourceType === 'font' && typeof eff.cssUrlArg === 'number') {
        const srcArg = c.args && c.args[eff.cssUrlArg];
        if (srcArg) addCssValueOrigins(srcArg, c.site, 'font-face', { forceFont: true });
        continue;
      }
      const dir = eff.resourceType === 'script' ? 'script-src'
        : eff.resourceType === 'worker' ? 'worker-src'
        : eff.resourceType === 'media' ? 'media-src'
        : null;
      const targetSet = dir ? directiveSets[dir] : null;
      const targetSources = dir ? sources[dir] : null;
      if (targetSet && targetSources) {
        const onSame = SAME_ORIGIN_TRACKED.has(dir) ? () => sameOriginDirectives.add(dir) : null;
        if (eff.allArgs) {
          for (const sArg of c.args || []) addOrigins(sArg, targetSet, targetSources, c.site, originOpts, onSame);
        } else if (typeof eff.urlArg === 'number') {
          addOrigins(c.args && c.args[eff.urlArg], targetSet, targetSources, c.site, originOpts, onSame);
        }
      }
      continue;
    }

    if (eff.kind === 'html-write') {
      if (eff.inlineHtml) {
        hasLegacyHtmlWrite = true;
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
        addCssValueOrigins(cssArg, c.site, 'css-api', eff.declList ? { declList: true } : { fullRule: true });
      }
      continue;
    }

    if (eff.kind === 'wasm-compile') {
      scriptSrc.add("'wasm-unsafe-eval'");
      sources['script-src'].push({ origin: "'wasm-unsafe-eval'", site: c.site, source: 'wasm' });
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

  // --- 2. DOM property writes & setAttribute/setAttributeNS/style/node-insert calls via trace.domMutations
  for (const m of trace.domMutations || []) {
    const t = m.targetType || '';
    if (m.category === 'property-set') {
      const prop = m.kind;
      const val = m.args && m.args[0];
      if (prop === 'src' || prop === 'srcset' || prop === 'imageSrcset' || prop === 'imagesrcset' ||
          prop === 'href' || prop === 'data' || prop === 'background' ||
          prop === 'action' || prop === 'formaction' || prop === 'formAction' ||
          prop === 'poster' || prop === 'ping' || prop === 'srcdoc') {
        routeElementUrl(t, prop, val, m.site, m.target, null);
      } else if (prop === 'textContent' || prop === 'text' || prop === 'innerText') {
        const elTypes = collectTargetElementTypes(t, m.target);
        if (elTypes.some(tn => /Script/i.test(tn))) {
          needsUnsafeInlineScript = true;
        }
        if (elTypes.some(tn => /Style/i.test(tn))) {
          needsUnsafeInlineStyle = true;
          addCssValueOrigins(val, m.site, 'dom-style-el', { fullRule: true });
        }
      } else if (t === 'CSSStyleDeclaration') {
        const lowerProp = String(prop || '').toLowerCase();
        if (lowerProp === 'csstext') {
          addCssValueOrigins(val, m.site, 'dom-style', { declList: true });
        } else if (CSS_URL_STYLE_PROPS.has(lowerProp)) {
          addCssValueOrigins(val, m.site, 'dom-style', { urlProp: true });
        }
      }
      continue;
    }
    if (m.category === 'method' && (m.kind === 'setAttribute' || m.kind === 'setAttributeNS')) {
      handleSetAttribute(t, m.target, m.kind, m.args, m.site);
      continue;
    }
    if (m.category === 'method' && t === 'CSSStyleDeclaration' && m.kind === 'setProperty') {
      const propArg = m.args && m.args[0];
      const valArg = m.args && m.args[1];
      const propNames = [];
      collectConcreteStrings(propArg, propNames);
      const extractResourceHintsFromCssVal = () => {
        if (!valArg) return;
        const strs = V.concreteStrings(valArg);
        for (const sv of strs.values) {
          if (CSS_RESOURCE_HINT_RE.test(sv)) {
            addCssTextOrigins(sv, m.site, 'dom-style', false, originOpts);
          }
        }
        if (!strs.complete) {
          let hasDynResourceHint = false;
          for (const vv of V.variants(valArg)) {
            if (!vv) continue;
            const pat = V.concatPattern(vv);
            if (pat && Array.isArray(pat.literals)) {
              for (let li = 0; li < pat.literals.length; li++) {
                if (CSS_RESOURCE_HINT_RE.test(pat.literals[li])) {
                  hasDynResourceHint = true;
                  break;
                }
              }
            }
            if (hasDynResourceHint) break;
          }
          if (hasDynResourceHint) {
            addCssValueOrigins(valArg, m.site, 'dom-style', { urlProp: true });
          }
        }
      };
      let checkedHint = false;
      for (const pn of propNames) {
        const lpn = pn.toLowerCase();
        if (CSS_URL_STYLE_PROPS.has(lpn)) {
          addCssValueOrigins(valArg, m.site, 'dom-style', { urlProp: true });
        } else if (!checkedHint && pn.startsWith('--')) {
          checkedHint = true;
          extractResourceHintsFromCssVal();
        }
      }
      if (propNames.length === 0 && !checkedHint && valArg) {
        // Dynamic property name (`el.style.setProperty(prop, 'url(https://...)')`):
        // extract explicit url()/image-set()/src() origins without wildcarding non-URL values.
        extractResourceHintsFromCssVal();
      }
      continue;
    }
    if (m.category === 'method' && TEXT_INSERT_METHODS.has(m.kind)) {
      const elTypes = collectTargetElementTypes(t, m.target);
      if (elTypes.some(tn => /Script/i.test(tn))) {
        needsUnsafeInlineScript = true;
      }
      if (elTypes.some(tn => /Style/i.test(tn))) {
        needsUnsafeInlineStyle = true;
        for (const arg of m.args || []) {
          if (!arg) continue;
          let cssArg = arg;
          if (V.hasType(arg, 'Text') || V.hasType(arg, 'Node')) {
            cssArg = V.prop(arg, 'data') || V.prop(arg, 'textContent') || arg;
          }
          addCssValueOrigins(cssArg, m.site, 'dom-style-el', { fullRule: true });
        }
      }
    }
  }
  for (let ui = 0; ui < untypedDomAttrCalls.length; ui++) {
    const uc = untypedDomAttrCalls[ui];
    const methodKind = (uc.resolved && uc.resolved.prop) ||
      (uc.callee && uc.callee.methodName) || 'setAttribute';
    if (methodKind === 'setAttribute' || methodKind === 'setAttributeNS') {
      handleSetAttribute('', uc.thisArg, methodKind, uc.args, uc.site);
    }
  }

  // --- 3. Static & dynamic HTML & CSS resources pre-extracted on trace.htmlResources ---
  const hr = trace.htmlResources || null;
  if (hr) {
    // Static `<iframe srcdoc="...">` markup is recursively walked by prepare.js into
    // `hasInlineScript` / `hasInlineHandler` / `hasJavascriptUrl` / `hasInlineStyle`;
    // dynamic `iframe.srcdoc = ...` sets `hasDynamicHtmlWrite`. Per CSP3 §3.1, an
    // inert `srcdoc` with no inline script/handler does not require `unsafe-inline`.
    if (hr.hasInlineScript || hr.hasInlineHandler || hr.hasJavascriptUrl || hr.hasDynamicHtmlWrite) {
      needsUnsafeInlineScript = true;
    }
    if (hr.hasSpeculationRules) {
      scriptSrc.add("'inline-speculation-rules'");
    }
    if (hr.hasInlineStyle || hr.hasDynamicHtmlWrite) {
      needsUnsafeInlineStyle = true;
    }
    for (const d of hr.directives || []) {
      const targetSet = allDirectiveSets[d.directive];
      const targetList = sources[d.directive];
      if (targetSet && targetList) {
        if (d.dynamicWildcard) {
          targetSet.add('*');
          const entry = { origin: '*', site: d.site, source: d.source || 'html.dynamic' };
          if (Array.isArray(d.labels) && d.labels.length > 0) entry.labels = d.labels;
          targetList.push(entry);
        } else {
          const optsForDir = d.directive === 'base-uri' ? baseUriOriginOpts : originOpts;
          addStaticOrigin(d.url, targetSet, targetList, d.site, optsForDir, d.source || 'html', d.directive);
        }
      }
    }
    for (const s of hr.scripts || []) {
      if (s && s.kind === 'es-import') {
        const u = s.resolvedUrl || s.url;
        if (u) addStaticOrigin(u, scriptSrc, sources['script-src'], s.site, originOpts);
      }
    }
    const cssOptsByBase = new Map();
    const seenInlineStyleCss = new Set();
    const seenDynCss = new Set();
    for (const c of hr.cssTexts || []) {
      if (c.source === 'html-inline-style') {
        if (typeof c.css === 'string' && !seenInlineStyleCss.has(c.css)) {
          seenInlineStyleCss.add(c.css);
          const { urls } = extractCssResources(c.css);
          for (const item of urls) {
            addStaticOrigin(item.url, imgSrc, sources['img-src'], c.site, originOpts);
          }
        }
        if (c.dynamic) {
          const dynLabels = Array.isArray(c.labels) && c.labels.length > 0 ? c.labels : null;
          const srcTag = 'html-inline-style.dynamic';
          const siteKey = c.site ? ((c.site.file || '') + ':' + (c.site.pos || 0)) : '';
          const lblKey = dynLabels ? dynLabels.join(',') : '';
          const dk = 'img-src|' + srcTag + '|' + siteKey + '|' + lblKey;
          imgSrc.add('*');
          if (!seenDynCss.has(dk)) {
            seenDynCss.add(dk);
            const ent = { origin: '*', site: c.site, source: srcTag };
            if (dynLabels) ent.labels = dynLabels;
            sources['img-src'].push(ent);
          }
        }
      } else if (c.dynamic && c.value) {
        addCssValueOrigins(c.value, c.site, c.source || 'dom-style-el', { fullRule: true });
      } else {
        // Per CSS Values §4.5 / CSP3, relative URLs inside an external
        // stylesheet resolve against the stylesheet's URL, not the document `<base href>`.
        let cssOpts = originOpts;
        if (c.baseUrl) {
          cssOpts = cssOptsByBase.get(c.baseUrl);
          if (!cssOpts) {
            cssOpts = {
              contextUrl,
              baseHref: c.baseUrl,
              contextOrigin,
              parsedContext: parsedContextUrl,
              parsedBase: tryParseUrl(c.baseUrl),
            };
            cssOptsByBase.set(c.baseUrl, cssOpts);
          }
        } else if (c.source === 'css-file') {
          cssOpts = baseUriOriginOpts;
        }
        if (c.css) addCssTextOrigins(c.css, c.site, c.source || 'css', false, cssOpts);
        if (c.dynamic) {
          const dynLabels = Array.isArray(c.labels) && c.labels.length > 0 ? c.labels : null;
          const srcTag = (c.source || 'css') + '.dynamic';
          const siteKey = c.site ? ((c.site.file || '') + ':' + (c.site.pos || 0)) : '';
          const lblKey = dynLabels ? dynLabels.join(',') : '';
          const pushDyn = (set, key) => {
            set.add('*');
            const dk = key + '|' + srcTag + '|' + siteKey + '|' + lblKey;
            if (seenDynCss.has(dk)) return;
            seenDynCss.add(dk);
            const ent = { origin: '*', site: c.site, source: srcTag };
            if (dynLabels) ent.labels = dynLabels;
            sources[key].push(ent);
          };
          pushDyn(imgSrc, 'img-src');
          pushDyn(styleSrc, 'style-src');
          pushDyn(fontSrc, 'font-src');
        }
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
  if (frameSrc.size > 0 && sameOriginDirectives.has('frame-src')) frameSrc.add("'self'");
  if (workerSrc.size > 0 && sameOriginDirectives.has('worker-src')) workerSrc.add("'self'");
  if (sameOriginDirectives.has('object-src')) objectSrc.add("'self'");
  if (objectSrc.size === 0) objectSrc.add("'none'");

  const needsUnsafeInline = needsUnsafeInlineScript || needsUnsafeInlineStyle || hasLegacyHtmlWrite;

  // Warn when attacker-controlled input widens an active-code or base-URL
  // directive to a wildcard or dangerous scheme (`*`, `data:`, `blob:`,
  // `filesystem:`): the derived policy permits execution of the page as-is,
  // but offers no XSS protection until the dynamic URL in code is fixed.
  const securityWarnings = [];
  const TAINT_WARN_DIRS = ['script-src', 'object-src', 'base-uri', 'worker-src'];
  const TAINT_WARN_ORIGINS = new Set(['*', 'data:', 'blob:', 'filesystem:']);
  for (const dir of TAINT_WARN_DIRS) {
    const entries = sources[dir];
    if (!Array.isArray(entries) || entries.length === 0) continue;
    const byOrigin = new Map();
    for (let i = 0; i < entries.length; i++) {
      const entry = entries[i];
      if (!entry || !TAINT_WARN_ORIGINS.has(entry.origin)) continue;
      if (!Array.isArray(entry.labels) || entry.labels.length === 0) continue;
      let rec = byOrigin.get(entry.origin);
      if (!rec) {
        rec = { labels: new Set(), site: entry.site || null };
        byOrigin.set(entry.origin, rec);
      }
      for (let li = 0; li < entry.labels.length; li++) rec.labels.add(entry.labels[li]);
    }
    for (const [origin, rec] of byOrigin) {
      const labels = Array.from(rec.labels).sort();
      securityWarnings.push({
        severity: 'warning',
        code: 'tainted-csp-directive',
        directive: dir,
        origin,
        labels,
        site: rec.site,
        message: '`' + dir + '` includes `' + origin + '` derived from attacker-controlled input (' +
          labels.join(', ') + ') — this policy offers no XSS protection for that sink; ' +
          'constrain or fix the dynamic URL in code rather than relaxing CSP',
      });
    }
  }
  const baseWarnings = Array.isArray(trace.warnings) ? trace.warnings : [];
  const allWarnings = securityWarnings.length > 0 ? baseWarnings.concat(securityWarnings) : baseWarnings;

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
    warnings: allWarnings,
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

function addOrigins(rootValue, set, sources, site, originOpts, onSameOrigin) {
  if (!rootValue) return;
  const ctxOrigin = originOpts && originOpts.contextOrigin ? originOpts.contextOrigin : null;
  const recordOrigin = (origin, sourceTag, labels) => {
    if (!origin) return;
    if (ctxOrigin && origin === ctxOrigin) {
      if (onSameOrigin) onSameOrigin();
      return;
    }
    set.add(origin);
    if (labels && labels.length > 0) sources.push({ origin, site, source: sourceTag, labels });
    else sources.push({ origin, site, source: sourceTag });
  };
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
            recordOrigin(origin, 'concrete');
          } else if (onSameOrigin && isSameOriginRelativeUrl(x.value, originOpts)) {
            onSameOrigin();
          }
        },
        oneOf: (x) => {
          for (const s of V.concreteStrings(x).values) {
            const origin = originOf(s, originOpts);
            if (origin) {
              recordOrigin(origin, 'oneOf');
            } else if (onSameOrigin && isSameOriginRelativeUrl(s, originOpts)) {
              onSameOrigin();
            }
          }
        },
        strPattern: (x) => {
          const pat = V.concatPattern(x);
          const prefix = pat ? pat.prefix : '';
          if (prefix) {
            const locked = extractLockedOriginFromPrefix(prefix, originOpts) ||
              extractLockedBareRelative(prefix, x, pat, originOpts);
            if (locked) {
              if (locked !== "'self'") {
                recordOrigin(locked, 'strPattern.prefix', V.labels(x));
              } else if (onSameOrigin) {
                onSameOrigin();
              }
              return;
            }
          }
          if (V.isSameOriginProven(x)) {
            if (onSameOrigin) onSameOrigin();
            return;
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
            const locked = extractLockedOriginFromPrefix(pat.prefix, originOpts) ||
              extractLockedBareRelative(pat.prefix, x, pat, originOpts);
            if (locked) {
              if (locked !== "'self'") {
                recordOrigin(locked, 'strPattern.prefix', V.labels(x));
              } else if (onSameOrigin) {
                onSameOrigin();
              }
              return;
            }
          }
          const fExpr = V.formulaExpr(x);
          if (fExpr) {
            const locked = extractLockedOriginFromFormula(fExpr, originOpts);
            if (locked) {
              if (locked !== "'self'") {
                recordOrigin(locked, 'formula.prefix', V.labels(x));
              } else if (onSameOrigin) {
                onSameOrigin();
              }
              return;
            }
          }
          if (V.isSameOriginProven(x)) {
            if (onSameOrigin) onSameOrigin();
            return;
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

function resolveSelfOrigin(relSample, originOpts) {
  if (originOpts && originOpts.baseHref) {
    const resolved = originOf(relSample, originOpts);
    return resolved || "'self'";
  }
  return "'self'";
}

// A bare non-slash relative prefix like `"chunk-" + num + ".js"` locks to the
// document origin when `prefix` contains no `:` or `\` and every dynamic hole
// is provably free of `:` and `\` (e.g. `hasSafeCssHoles` with exact concat parts,
// or `!:` whole-string fact).
function extractLockedBareRelative(prefix, val, pat, originOpts) {
  const cleaned = String(prefix || '')
    .replace(/[\t\n\r]+/g, '')
    .replace(/^[\u0000-\u0020]+/, '');
  if (!cleaned || cleaned[0] === '/' || cleaned[0] === '\\') return null;
  if (cleaned.indexOf(':') >= 0 || cleaned.indexOf('\\') >= 0) return null;
  const san = val && val.sanitizedFor;
  const hasNoColon = !!(san && (san instanceof Set
    ? (san.has('W:!') || san.has('W::') || (san.has('atom') && san.has('!:')))
    : (Array.isArray(san) && (san.indexOf('W::') >= 0 || (san.indexOf('atom') >= 0 && san.indexOf('!:') >= 0)))));
  if (hasNoColon || (pat && pat.exact && V.hasSafeCssHoles(val))) {
    return resolveSelfOrigin(cleaned, originOpts);
  }
  return null;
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
    return resolveSelfOrigin(cleaned, originOpts);
  }
  // WHATWG URL §4.3 (scheme start / scheme / relative states): once `?`, `#`,
  // or any non-scheme character (anything outside `[A-Za-z0-9+.-]`, including
  // `/`, `?`, `#`, `_`, etc.) appears before any `:` or `\`, the parser exits
  // scheme state into relative state and cannot change the base URL's origin
  // regardless of any dynamic suffix (e.g. `vote?id=<*>`, `api/v1/<*>`,
  // `./chunks/<*>`, `chunk_<*>.js`).
  if (cleaned[0] === '?' || cleaned[0] === '#') {
    return resolveSelfOrigin(cleaned, originOpts);
  }
  if (cleaned[0] !== '/' && cleaned[0] !== '\\') {
    const firstNonScheme = cleaned.search(/[^A-Za-z0-9+.-]/);
    if (firstNonScheme >= 0 && cleaned[firstNonScheme] !== ':' && cleaned[firstNonScheme] !== '\\') {
      return resolveSelfOrigin(cleaned, originOpts);
    }
  }
  return null;
}

function flattenSmtConcatAst(node) {
  const out = [];
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.op === 'str.++' && Array.isArray(cur.args)) {
      for (let i = cur.args.length - 1; i >= 0; i--) stack.push(cur.args[i]);
      continue;
    }
    if (cur.lit !== undefined) {
      if (out.length > 0 && out[out.length - 1].lit !== undefined) {
        out[out.length - 1] = { lit: out[out.length - 1].lit + cur.lit };
      } else {
        out.push(cur);
      }
    } else {
      out.push(cur);
    }
  }
  return out;
}

function isSameOriginBaseAst(node) {
  const items = flattenSmtConcatAst(node);
  if (items.length >= 2 && items[0].lit === 'http' &&
      items[1].sym && items[1].sym.startsWith('__sameOriginBase_')) {
    return true;
  }
  if (items.length >= 1 && items[0].sym &&
      /^(?:Location\.origin|Window\.origin|Document\.baseURI|Document\.URL)(?:_\d+)?$/.test(items[0].sym)) {
    return true;
  }
  return false;
}

function staticPrefixOfAst(node) {
  const items = flattenSmtConcatAst(node);
  return (items.length > 0 && items[0].lit !== undefined) ? items[0].lit : '';
}

function lockedOriginFromBaseAst(baseNode, originOpts) {
  if (isSameOriginBaseAst(baseNode)) return resolveSelfOrigin('/', originOpts);
  const pref = staticPrefixOfAst(baseNode);
  if (pref && /^(?:https?|wss?|ftp):\/\//i.test(pref)) {
    const fromPref = extractLockedOriginFromPrefix(pref.endsWith('/') ? pref : (pref + '/'), originOpts);
    if (fromPref) return fromPref;
  }
  return null;
}

// Extract a locked URL origin from an SMT-LIB formula AST. Handles:
//   * Leading concrete string prefixes (`SMT.extractStaticPrefix`)
//   * `js.urlHref(...)` and `new URL(rel, base)` conditional resolution `ite`
//   * Same-origin bases (`location.origin + "/..."`, `window.origin + "/..."`,
//     `document.baseURI + "assets/..."`)
//   * Protocol-inheriting URLs (`location.protocol + "//cdn.example/..."`)
function extractLockedOriginFromFormula(expr, originOpts) {
  const direct = extractLockedOriginFromPrefix(SMT.extractStaticPrefix(expr), originOpts);
  if (direct) return direct;
  const root = SMT.astOf(expr);
  if (!root) return null;

  let cur = root;
  for (let depth = 0; depth < 8 && cur; depth++) {
    if (cur.op === 'js.urlHref' && Array.isArray(cur.args) && cur.args.length === 1) {
      cur = cur.args[0];
      continue;
    }
    // `new URL(raw, base)` resolution `ite(isRootRel, str.++(baseOrigin, raw),
    //   ite(or(hasScheme, isProtoRel), raw, str.++(baseDir, raw)))`.
    if (cur.op === 'ite' && Array.isArray(cur.args) && cur.args.length === 3) {
      const thenItems = flattenSmtConcatAst(cur.args[1]);
      const elseNode = cur.args[2];
      if (thenItems.length >= 2 && elseNode && elseNode.op === 'ite' &&
          Array.isArray(elseNode.args) && elseNode.args.length === 3) {
        const rawNode = elseNode.args[1];
        const rawPref = staticPrefixOfAst(rawNode);
        if (rawPref) {
          const cleaned = rawPref.replace(/[\t\n\r]+/g, '').replace(/^[\u0000-\u0020]+/, '');
          if (cleaned) {
            if (/^(?:(?:data|blob|filesystem|mediastream):|(?:https?|wss?|ftp):\/\/[^/?#\\@]+[/?#])/i.test(cleaned)) {
              return originOf(cleaned, originOpts);
            }
            const isRootRel = cleaned.length >= 2 && cleaned[0] === '/' && cleaned[1] !== '/' && cleaned[1] !== '\\';
            const isRelPath = isRootRel || cleaned[0] === '?' || cleaned[0] === '#' ||
              (cleaned[0] !== '/' && cleaned[0] !== '\\' && (() => {
                const ns = cleaned.search(/[^A-Za-z0-9+.-]/);
                return ns >= 0 && cleaned[ns] !== ':' && cleaned[ns] !== '\\';
              })());
            if (isRelPath) {
              const baseParts = cur.args[1].op === 'str.++' && Array.isArray(cur.args[1].args)
                ? cur.args[1].args[0] : null;
              if (baseParts) {
                const lockedBase = lockedOriginFromBaseAst(baseParts, originOpts);
                if (lockedBase) return lockedBase;
              }
            }
          }
        }
      }
      return null;
    }
    break;
  }

  const items = flattenSmtConcatAst(cur);
  if (items.length === 0) return null;
  const isAuthorityTerminatedTail = (tail) => typeof tail === 'string' && tail.length > 0 &&
    ((tail[0] === '/' && tail[1] !== '/' && tail[1] !== '\\') || tail[0] === '?' || tail[0] === '#');

  if (items[0].lit !== undefined) {
    const fromLit = extractLockedOriginFromPrefix(items[0].lit, originOpts);
    if (fromLit) return fromLit;
    // `str.++("http", __sameOriginBase_N, "/path...")`
    if (items.length >= 3 && items[0].lit === 'http' &&
        items[1].sym && items[1].sym.startsWith('__sameOriginBase_') &&
        items[2].lit !== undefined && isAuthorityTerminatedTail(items[2].lit)) {
      return resolveSelfOrigin(items[2].lit, originOpts);
    }
    // `str.++("wss://", Location.host, "/ws")` / `str.++("https://", Location.hostname, ":8443/api")`
    if (items.length >= 2 && /^(?:https?|wss?):\/\/$/i.test(items[0].lit) && items[1].sym) {
      const parsedCtx = originOpts && originOpts.parsedContext;
      const schemePrefix = items[0].lit.toLowerCase();
      if (/^Location\.host(?:_\d+)?$/.test(items[1].sym)) {
        if (items.length === 2 || (items[2].lit !== undefined && isAuthorityTerminatedTail(items[2].lit))) {
          if (parsedCtx && parsedCtx.host) {
            const orig = originOf(schemePrefix + parsedCtx.host + '/', originOpts);
            if (orig) return (parsedCtx.origin && orig === parsedCtx.origin) ? "'self'" : orig;
          } else {
            return resolveSelfOrigin('/', originOpts);
          }
        }
      } else if (parsedCtx && /^Location\.hostname(?:_\d+)?$/.test(items[1].sym) && parsedCtx.hostname) {
        if (items.length === 2 || (items[2].lit !== undefined && isAuthorityTerminatedTail(items[2].lit))) {
          const orig = originOf(schemePrefix + parsedCtx.hostname + '/', originOpts);
          if (orig) return (parsedCtx.origin && orig === parsedCtx.origin) ? "'self'" : orig;
        } else if (items[2].lit !== undefined) {
          const portM = /^:(\d+)([/?#]|$)/.exec(items[2].lit);
          if (portM && (portM[2] !== '' || items.length === 3)) {
            const orig = originOf(schemePrefix + parsedCtx.hostname + ':' + portM[1] + '/', originOpts);
            if (orig) return (parsedCtx.origin && orig === parsedCtx.origin) ? "'self'" : orig;
          }
        }
      }
    }
    return null;
  }
  if (items[0].sym) {
    const sym = items[0].sym;
    const nextLit = items.length >= 2 && items[1].lit !== undefined ? items[1].lit : null;
    if (/^(?:Location\.origin|Window\.origin)(?:_\d+)?$/.test(sym)) {
      if (nextLit && isAuthorityTerminatedTail(nextLit)) {
        return resolveSelfOrigin(nextLit, originOpts);
      }
      return null;
    }
    if (/^(?:Document\.baseURI|Document\.URL)(?:_\d+)?$/.test(sym)) {
      if (nextLit && nextLit.length > 0 && nextLit[0] !== '@' &&
          !(nextLit[0] === '/' && (nextLit[1] === '/' || nextLit[1] === '\\'))) {
        return resolveSelfOrigin(nextLit, originOpts);
      }
      return null;
    }
    if (/^Location\.protocol(?:_\d+)?$/.test(sym)) {
      if (nextLit && /^\/\/[^/?#\\@\u0000-\u0020]+[/?#]/.test(nextLit)) {
        return originOf(nextLit, originOpts);
      }
      if (nextLit === '//' && items.length >= 3 && items[2].sym &&
          /^Location\.host(?:_\d+)?$/.test(items[2].sym)) {
        if (items.length === 3 || (items[3].lit !== undefined && isAuthorityTerminatedTail(items[3].lit))) {
          return resolveSelfOrigin(items.length === 3 ? '/' : items[3].lit, originOpts);
        }
      }
      return null;
    }
  }
  return null;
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
  const hasTabOrNl = url.indexOf('\t') >= 0 || url.indexOf('\n') >= 0 || url.indexOf('\r') >= 0;
  let cleaned = hasTabOrNl ? url.replace(/[\t\n\r]+/g, '') : url;
  if (cleaned.length > 0 && (cleaned.charCodeAt(0) <= 32 || cleaned.charCodeAt(cleaned.length - 1) <= 32)) {
    cleaned = cleaned.replace(/^[\u0000-\u0020]+|[\u0000-\u0020]+$/g, '');
  }
  if (!cleaned) return null;
  const lowerHead = cleaned.slice(0, 16).toLowerCase();

  // Explicitly reject non-origin/dangerous schemes BEFORE any URL parse.
  if (lowerHead.startsWith('javascript:') ||
      lowerHead.startsWith('vbscript:') ||
      lowerHead.startsWith('about:') ||
      lowerHead.startsWith('mailto:') ||
      lowerHead.startsWith('tel:') ||
      lowerHead.startsWith('file:')) {
    return null;
  }

  // Case-insensitive CSP scheme-sources.
  if (lowerHead.startsWith('data:')) return 'data:';
  if (lowerHead.startsWith('blob:')) return 'blob:';
  if (lowerHead.startsWith('filesystem:')) return 'filesystem:';
  if (lowerHead.startsWith('mediastream:')) return 'mediastream:';

  const opts = normalizeOriginOpts(baseOrOpts);
  const parsedContext = opts.parsedContext || (opts.contextUrl ? tryParseUrl(opts.contextUrl) : null);
  const contextOrigin = (parsedContext && ALLOWED_NETWORK_SCHEMES.has(parsedContext.protocol) &&
    parsedContext.origin && parsedContext.origin !== 'null') ? parsedContext.origin : null;
  const parsedBase = opts.parsedBase || (opts.baseHref ? tryParseUrl(opts.baseHref) : null);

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
  fromTrace,
  format,
  originOf,
});

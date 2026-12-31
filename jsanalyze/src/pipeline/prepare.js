// pipeline/prepare.js — Stage 1 of the analysis pipeline
//
// Normalizes raw JS/HTML input, indexes static HTML DOM attributes and
// resources, extracts inline <script>/srcdoc/on*/javascript: bodies,
// resolves external scripts and static ES imports, and builds the
// topologically ordered list of walk units.

'use strict';

const { applyImportMap, resolveRelativeModulePath } = require('../ir.js');
const { createTokenStream, parseForScan } = require('../parse.js');
const { parseJsonSafe } = require('../json-safe.js');
const { REASONS } = require('../assumptions.js');
const { lookupModule } = require('../typedb.js');
const { tokenize: htmlTokenize } = require('../html/tree-builder.js');
const {
  urlScheme: htmlUrlScheme,
  isJavascriptUrl: htmlIsJavascriptUrl,
  javascriptUrlBody: htmlJavascriptUrlBody,
  parseSrcsetUrls: htmlParseSrcsetUrls,
  sniffHtml: htmlSniffHtml,
} = require('../html/serialize.js');
const HTML = {
  tokenize: htmlTokenize,
  urlScheme: htmlUrlScheme,
  isJavascriptUrl: htmlIsJavascriptUrl,
  javascriptUrlBody: htmlJavascriptUrlBody,
  parseSrcsetUrls: htmlParseSrcsetUrls,
  sniffHtml: htmlSniffHtml,
};
const { createExternalLoader } = require('../external.js');

// countNewlines(src, from, to) — count '\n' characters in
// the half-open range [from, to). Used by the inline-script
// extraction to prepend matching line padding.
function countNewlines(src, from, to) {
  let n = 0;
  for (let i = from; i < to; i++) {
    if (src.charCodeAt(i) === 10) n++;
  }
  return n;
}

// remapLocation(loc, inlineOrigin) — if `loc.file` is a
// synthetic inline-script filename, replace it with the
// originating HTML filename. Line numbers stay as-is
// because the inline extractor already prepended the
// right number of newlines to the script body. Returns a
// new location object or `loc` unchanged when no remap
// applies (non-inline file, or loc is falsy).
function remapLocation(loc, inlineOrigin) {
  if (!loc || !loc.file) return loc;
  const origin = inlineOrigin[loc.file];
  if (!origin) return loc;
  return Object.assign({}, loc, { file: origin });
}

// remapFlowLocations — walk a TaintFlow record and rewrite
// every embedded location's `file` via remapLocation. The
// flow object is mutated in-place; consumers see HTML
// filenames on every location field.
function remapHandlerContext(hc, inlineOrigin) {
  if (!hc || !hc.registrationSite) return hc;
  const remapped = remapLocation(hc.registrationSite, inlineOrigin);
  if (remapped === hc.registrationSite) return hc;
  return Object.assign({}, hc, { registrationSite: remapped });
}

function remapFlowLocations(flow, inlineOrigin) {
  if (flow.sink && flow.sink.location) {
    flow.sink.location = remapLocation(flow.sink.location, inlineOrigin);
  }
  if (Array.isArray(flow.source)) {
    for (const s of flow.source) {
      if (s && s.location) {
        s.location = remapLocation(s.location, inlineOrigin);
      }
      if (s && s.handlerContext) {
        s.handlerContext = remapHandlerContext(s.handlerContext, inlineOrigin);
      }
    }
  }
  if (Array.isArray(flow.via) && flow.via.length > 0) {
    flow.via = flow.via.map((step) => {
      if (!step) return step;
      const wl = step.writeLoc ? remapLocation(step.writeLoc, inlineOrigin) : step.writeLoc;
      const rl = step.readLoc ? remapLocation(step.readLoc, inlineOrigin) : step.readLoc;
      if (wl === step.writeLoc && rl === step.readLoc) return step;
      return Object.freeze(Object.assign({}, step, { writeLoc: wl, readLoc: rl }));
    });
  }
  if (Array.isArray(flow.callStack) && flow.callStack.length > 0) {
    flow.callStack = flow.callStack.map((frame) => {
      if (!frame) return frame;
      const loc = frame.location ? remapLocation(frame.location, inlineOrigin) : frame.location;
      const cs = frame.callSite ? remapLocation(frame.callSite, inlineOrigin) : frame.callSite;
      if (loc === frame.location && cs === frame.callSite) return frame;
      return Object.assign({}, frame, { location: loc, callSite: cs });
    });
  }
  if (Array.isArray(flow.callSites) && flow.callSites.length > 0) {
    flow.callSites = flow.callSites.map((cs) => (cs ? remapLocation(cs, inlineOrigin) : cs));
  }
  if (flow.trigger && flow.trigger.registrationSite) {
    const regLoc = remapLocation(flow.trigger.registrationSite, inlineOrigin);
    if (regLoc !== flow.trigger.registrationSite) {
      flow.trigger = Object.assign({}, flow.trigger, { registrationSite: regLoc });
    }
  }
}

// remapLocationField — helper for mutating an object's
// `location` property in-place when the object has one.
function remapLocationField(obj, inlineOrigin) {
  if (obj && obj.location) {
    obj.location = remapLocation(obj.location, inlineOrigin);
  }
}

// --- Inline event-handler attributes ----------------------------------------
//
// `<div id="x" onclick="CODE">` behaves like
// `x.addEventListener('click', function (event) { CODE })`: the
// handler runs with `this` bound to the ELEMENT. The synthesized
// registration therefore targets the element itself — by id when it
// has one (the same identity `getElementById` yields elsewhere in
// the page), otherwise by tag name so `this` at least has the
// element's type. `<body>` / `<frameset>` handlers for window-level
// events are reflected onto `window`.
//
// Not modelled: the handler's extra scope chain (bare identifiers
// resolving to properties of the element, its form owner and the
// document).
const WINDOW_REFLECTING_BODY_EVENTS = new Set([
  'afterprint', 'beforeprint', 'beforeunload', 'blur', 'error', 'focus', 'hashchange',
  'languagechange', 'load', 'message', 'messageerror', 'offline', 'online', 'pagehide',
  'pageshow', 'popstate', 'rejectionhandled', 'resize', 'scroll', 'storage',
  'unhandledrejection', 'unload',
]);

function inlineHandlerSource(tagName, attrs, evName, code) {
  const tag = String(tagName || '').toLowerCase();
  let target;
  if ((tag === 'body' || tag === 'frameset') && WINDOW_REFLECTING_BODY_EVENTS.has(evName)) {
    target = 'window';
  } else {
    let id = null;
    if (attrs) {
      for (const a of attrs) {
        if (a && a.name && a.name.toLowerCase() === 'id' && a.value) { id = a.value; break; }
      }
    }
    if (id) {
      target = 'document.getElementById(' + JSON.stringify(id) + ')';
    } else if (/^[a-z][a-z0-9-]*$/.test(tag)) {
      target = 'document.querySelector(' + JSON.stringify(tag) + ')';
    } else {
      target = 'document';
    }
  }
  return target + '.addEventListener(' + JSON.stringify(evName) +
    ', function(event) { ' + code + '\n});';
}

const JS_SCRIPT_MIME_TYPES = new Set([
  '',
  'module',
  'text/javascript',
  'application/javascript',
  'application/x-javascript',
  'text/x-javascript',
  'text/ecmascript',
  'application/ecmascript',
  'application/x-ecmascript',
  'text/x-ecmascript',
  'text/jscript',
  'text/livescript',
  'text/javascript1.0',
  'text/javascript1.1',
  'text/javascript1.2',
  'text/javascript1.3',
  'text/javascript1.4',
  'text/javascript1.5',
]);

function findScriptAttrValue(attrs, lowerName) {
  if (!attrs) return undefined;
  if (Array.isArray(attrs)) {
    for (let i = 0; i < attrs.length; i++) {
      const a = attrs[i];
      if (a && typeof a.name === 'string' && a.name.toLowerCase() === lowerName) {
        return a.value;
      }
    }
    return undefined;
  }
  if (typeof attrs === 'object') {
    if (Object.prototype.hasOwnProperty.call(attrs, lowerName)) return attrs[lowerName];
    for (const k in attrs) {
      if (Object.prototype.hasOwnProperty.call(attrs, k) && k.toLowerCase() === lowerName) {
        return attrs[k];
      }
    }
  }
  return undefined;
}

function isExecutableScriptAttrs(attrs) {
  if (!attrs || (Array.isArray(attrs) && attrs.length === 0)) return true;
  const typeVal = findScriptAttrValue(attrs, 'type');
  if (typeVal == null) {
    // Without `type`, a non-empty `language` names the script language:
    // `language="vbscript"` is not run, `language="JavaScript1.2"` is.
    const langVal = findScriptAttrValue(attrs, 'language');
    if (!langVal) return true;
    return JS_SCRIPT_MIME_TYPES.has('text/' + String(langVal).toLowerCase());
  }
  const mime = String(typeVal).split(';')[0].trim().toLowerCase();
  return JS_SCRIPT_MIME_TYPES.has(mime);
}

function isModuleScriptAttrs(attrs) {
  if (!attrs || (Array.isArray(attrs) && attrs.length === 0)) return false;
  const typeVal = findScriptAttrValue(attrs, 'type');
  if (typeVal == null) return false;
  return String(typeVal).split(';')[0].trim().toLowerCase() === 'module';
}

// Per HTML Living Standard §4.12.1.1 and W3C CSP3 §6.1.1, inline `<script>`
// elements with `type="importmap"` are subject to the same `script-src`
// inline CSP check (`'unsafe-inline'` / nonce / hash) as executable JS.
// `<script type="speculationrules">` uses the dedicated CSP3 keyword
// `'inline-speculation-rules'` rather than forcing `'unsafe-inline'`.
function isSpeculationRulesScriptAttrs(attrs) {
  const typeVal = findScriptAttrValue(attrs, 'type');
  if (typeVal == null) return false;
  return String(typeVal).split(';')[0].trim().toLowerCase() === 'speculationrules';
}

function isCspInlineScriptAttrs(attrs) {
  if (isExecutableScriptAttrs(attrs)) return true;
  const typeVal = findScriptAttrValue(attrs, 'type');
  if (typeVal == null) return false;
  const mime = String(typeVal).split(';')[0].trim().toLowerCase();
  return mime === 'importmap';
}

// The URLs in attribute `attrName` of start tag `tok` that a browser
// would run if they are `javascript:` URLs: link activation (`a` /
// `area` href, SVG `a` href / xlink:href, MathML href), form submission
// (action / formaction) and nested browsing contexts (iframe / frame /
// embed src, object data). Other URL attributes — `img src`, `link
// href`, `script src` … — never execute a `javascript:` URL. For an
// SVG animation that targets `href`, every value it can set is a
// candidate.
function scriptUrlCandidates(tok, attrName, value) {
  const tag = tok.tagName;
  if (tok.ns === 'svg') {
    if (tag === 'a') return attrName === 'href' || attrName === 'xlink:href' ? [value] : [];
    if (tag === 'animate' || tag === 'set') {
      if (attrName !== 'to' && attrName !== 'from' && attrName !== 'by' && attrName !== 'values') return [];
      const target = tok.attrs.find(a => a.name === 'attributename');
      const targetName = target ? String(target.value).trim().toLowerCase() : '';
      if (targetName !== 'href' && targetName !== 'xlink:href') return [];
      return attrName === 'values' ? String(value).split(';') : [value];
    }
    return [];
  }
  if (tok.ns === 'mathml') return attrName === 'href' || attrName === 'xlink:href' ? [value] : [];
  switch (attrName) {
    case 'href': return tag === 'a' || tag === 'area' ? [value] : [];
    case 'action': return tag === 'form' ? [value] : [];
    case 'formaction': return tag === 'button' || tag === 'input' ? [value] : [];
    case 'src': return tag === 'iframe' || tag === 'frame' || tag === 'embed' ? [value] : [];
    case 'data': return tag === 'object' ? [value] : [];
    default: return [];
  }
}

// Where a script URL points once the document's `<base href>` is applied.
// `file` is the name relative paths resolve against within the project
// (null when the base is on another origin, so no project file can be
// meant); `url` is what the external loader is asked for.
function scriptUrlWithBase(htmlFilename, baseHref, src) {
  const b = baseHref === null ? '' : String(baseHref).trim();
  if (b === '') return { file: htmlFilename, url: src };
  const scheme = HTML.urlScheme(b);
  if (scheme !== null || b.startsWith('//')) {
    // Only http(s) URLs are usable as a base; anything else is ignored.
    if (scheme !== null && scheme !== 'http' && scheme !== 'https') return { file: htmlFilename, url: src };
    const abs = scheme === null ? 'https:' + b : b;
    const url = typeof URL.canParse === 'function' && URL.canParse(String(src), abs)
      ? new URL(String(src), abs).href
      : src;
    return { file: null, url };
  }
  const parts = b.charAt(0) === '/'
    ? []
    : String(htmlFilename || '').replace(/\\/g, '/').split('/').slice(0, -1);
  const dir = b.replace(/[?#].*$/, '').replace(/\\/g, '/').split('/').slice(0, -1);
  for (const seg of dir) {
    if (!seg || seg === '.') continue;
    if (seg === '..') {
      if (parts.length > 0) parts.pop();
    } else {
      parts.push(seg);
    }
  }
  return { file: parts.concat(['_']).join('/'), url: src };
}

function resolveLocalScriptPath(htmlFilename, srcAttr, files) {
  if (!srcAttr) return null;
  let cleaned = String(srcAttr).trim();
  if (!cleaned || /^(?:[a-z][a-z0-9+.-]*:|\/\/)/i.test(cleaned)) return null;
  const qIdx = cleaned.indexOf('?');
  if (qIdx >= 0) cleaned = cleaned.slice(0, qIdx);
  const hIdx = cleaned.indexOf('#');
  if (hIdx >= 0) cleaned = cleaned.slice(0, hIdx);
  if (!cleaned) return null;
  const isRootRel = cleaned.startsWith('/');
  const htmlParts = isRootRel
    ? []
    : String(htmlFilename || '').replace(/\\/g, '/').split('/').slice(0, -1);
  const relParts = cleaned.replace(/\\/g, '/').split('/');
  const out = htmlParts.slice();
  for (const seg of relParts) {
    if (!seg || seg === '.') continue;
    if (seg === '..') {
      if (out.length > 0) out.pop();
    } else {
      out.push(seg);
    }
  }
  const candidate = out.join('/');
  if (candidate && Object.prototype.hasOwnProperty.call(files, candidate) && !/\.html?$/i.test(candidate)) {
    return candidate;
  }
  if (Object.prototype.hasOwnProperty.call(files, cleaned) && !/\.html?$/i.test(cleaned)) {
    return cleaned;
  }
  return null;
}

// Iterative CSS `@import` scanner (skips comments and string literals) so
// opt-in external fetching can transitively load imported stylesheets without
// recursion or hidden caps.
function extractCssImports(cssText) {
  const s = String(cssText || '');
  const n = s.length;
  const imports = [];
  if (s.indexOf('@') < 0) return imports;
  let i = 0;

  const isIdentCode = (c) =>
    (c >= 48 && c <= 57) || (c >= 65 && c <= 90) ||
    (c >= 97 && c <= 122) || c === 45 || c === 95 || c >= 128;

  const skipWsAndComments = () => {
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
  };

  const readCssString = () => {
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
  };

  const readUrlArg = () => {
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
  };

  while (i < n) {
    const ch = s[i];
    if (ch === '/' && i + 1 < n && s[i + 1] === '*') {
      const end = s.indexOf('*/', i + 2);
      i = end < 0 ? n : end + 2;
      continue;
    }
    if (ch === '"' || ch === "'") {
      readCssString();
      continue;
    }
    if (ch === '@') {
      const start = i + 1;
      let j = start;
      while (j < n && isIdentCode(s.charCodeAt(j))) j++;
      const atName = s.slice(start, j).toLowerCase();
      i = j;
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
      }
      continue;
    }
    i++;
  }
  return imports;
}

// Scan top-level static ES `import` / `export ... from` specifiers using the
// parser's own token stream (`createTokenStream`) so minified forms
// (`import{a}from"..."`, `import*as x from"..."`, `export{a}from"..."`),
// comments, strings, RegExp literals, templates and nested `{ ... }` blocks
// are tokenised exactly as the grammar reads them. The stream never throws:
// for a file that does not parse it ends where the parser stopped (the parse
// error itself is reported when the file is built).
const ES_MODULE_KW_RE = /(?:^|[^A-Za-z0-9_$])(?:import|export)(?![A-Za-z0-9_$])/;
const CJS_REQ_KW_RE = /(?:^|[^A-Za-z0-9_$])require(?![A-Za-z0-9_$])/;

function scanFileModuleSyntax(src, fn, includeRequire, scanCache, sourceTypeHint) {
  if (!src) return { specs: [], hasEsSyntax: false };
  if (scanCache) {
    const exactKey = (includeRequire ? 'R\0' : 'E\0') + fn;
    const hit = scanCache.get(exactKey);
    if (hit && hit.src === src) return hit;
    if (!includeRequire) {
      const reqHit = scanCache.get('R\0' + fn);
      if (reqHit && reqHit.src === src) {
        if (!reqHit.esOnly) {
          reqHit.esOnly = {
            src,
            specs: reqHit.specs.filter(s => !s.isRequire),
            hasEsSyntax: reqHit.hasEsSyntax,
          };
        }
        return reqHit.esOnly;
      }
    }
  }
  const hasEsKw = ES_MODULE_KW_RE.test(src);
  if (!hasEsKw && (!includeRequire || !CJS_REQ_KW_RE.test(src))) {
    const empty = { src, specs: [], hasEsSyntax: false };
    if (scanCache) scanCache.set((includeRequire ? 'R\0' : 'E\0') + fn, empty);
    return empty;
  }
  const initialSourceType = sourceTypeHint === 'module' ? 'module' : 'script';
  let parsed = parseForScan(src, fn, { sourceType: initialSourceType });
  if (parsed.error !== null && initialSourceType !== 'module' && hasEsKw) {
    const modParsed = parseForScan(src, fn, { sourceType: 'module' });
    if (modParsed.error === null && modParsed.program) parsed = modParsed;
  }
  if (parsed.error === null && parsed.program) {
    if (scanCache) {
      if (!scanCache._parsedAsts) scanCache._parsedAsts = new Map();
      if (!scanCache._parsedAsts.has(fn)) {
        scanCache._parsedAsts.set(fn, {
          src,
          sourceType: parsed.sourceType,
          ast: parsed.program,
          regexpLiterals: parsed.regexpLiterals,
        });
      }
    }
    const allSpecs = parsed.moduleSpecs || [];
    const reqEntry = { src, specs: allSpecs, hasEsSyntax: !!parsed.hasEsSyntax };
    if (scanCache) scanCache.set('R\0' + fn, reqEntry);
    if (includeRequire) return reqEntry;
    const esOnly = {
      src,
      specs: allSpecs.filter(s => !s.isRequire),
      hasEsSyntax: !!parsed.hasEsSyntax,
    };
    reqEntry.esOnly = esOnly;
    if (scanCache) scanCache.set('E\0' + fn, esOnly);
    return esOnly;
  }
  const specs = [];
  let hasEsSyntax = false;
  const quoteAt = (pos) => (typeof pos === 'number' && src[pos] === "'" ? "'" : '"');
  const lex = createTokenStream(src, fn);
  let depth = 0;
  let prevLabel = null;
  let tok = lex.getToken();
  while (tok && tok.type.label !== 'eof') {
    const lbl = tok.type.label;
    if (lbl === '{' || lbl === '${') {
      depth++;
      prevLabel = lbl;
      tok = lex.getToken();
      continue;
    }
    if (lbl === '}') {
      if (depth > 0) depth--;
      prevLabel = lbl;
      tok = lex.getToken();
      continue;
    }
    if (includeRequire && lbl === 'name' && tok.value === 'require' &&
        prevLabel !== '.' && prevLabel !== '?.' && prevLabel !== 'function') {
      const startPos = tok.start;
      const t = lex.getToken();
      if (t && t.type.label === '(') {
        const argTok = lex.getToken();
        if (argTok && argTok.type.label === 'string' && typeof argTok.value === 'string') {
          const afterArg = lex.getToken();
          if (afterArg && (afterArg.type.label === ')' || afterArg.type.label === ',')) {
            specs.push({
              spec: argTok.value,
              pos: startPos,
              endPos: afterArg.end,
              specStart: argTok.start,
              specEnd: argTok.end,
              quote: quoteAt(argTok.start),
              isDynamic: false,
              isRequire: true,
              kind: 'cjs-require',
            });
          }
          prevLabel = afterArg ? afterArg.type.label : null;
          tok = afterArg;
          continue;
        }
        prevLabel = '(';
        tok = argTok;
        continue;
      }
      prevLabel = lbl;
      tok = t;
      continue;
    }
    if (lbl === 'import') {
      const wasMember = prevLabel === '.' || prevLabel === '?.';
      const startPos = tok.start;
      let t = lex.getToken();
      // Dynamic `import("literal")` (at any nesting depth, not `obj.import(...)`):
      // record with `isDynamic: true` so local project modules stay in the same ES group.
      if (!wasMember && t && t.type.label === '(') {
        const argTok = lex.getToken();
        if (argTok && argTok.type.label === 'string' && typeof argTok.value === 'string') {
          const afterArg = lex.getToken();
          if (afterArg && (afterArg.type.label === ')' || afterArg.type.label === ',')) {
            specs.push({
              spec: argTok.value,
              pos: startPos,
              endPos: afterArg.end,
              specStart: argTok.start,
              specEnd: argTok.end,
              quote: quoteAt(argTok.start),
              isDynamic: true,
              isRequire: false,
              kind: 'es-dynamic-import',
            });
          }
          prevLabel = afterArg ? afterArg.type.label : null;
          tok = afterArg;
          continue;
        }
        prevLabel = '(';
        tok = argTok;
        continue;
      }
      if (wasMember || depth > 0 || (t && t.type.label === '.')) {
        prevLabel = lbl;
        tok = t;
        continue;
      }
      if (t) hasEsSyntax = true;
      // Bare side-effect import: `import "spec"`.
      if (t && t.type.label === 'string' && typeof t.value === 'string') {
        specs.push({
          spec: t.value,
          pos: startPos,
          endPos: t.end,
          specStart: t.start,
          specEnd: t.end,
          quote: quoteAt(t.start),
          isDynamic: false,
          isRequire: false,
          kind: 'es-import',
        });
        prevLabel = 'string';
        tok = lex.getToken();
        continue;
      }
      let clauseBrace = 0;
      while (t && t.type.label !== 'eof') {
        const tl = t.type.label;
        if (tl === '{') { clauseBrace++; t = lex.getToken(); continue; }
        if (tl === '}') {
          if (clauseBrace > 0) { clauseBrace--; t = lex.getToken(); continue; }
          break;
        }
        if (clauseBrace === 0) {
          if (tl === 'name' && t.value === 'from') {
            const sTok = lex.getToken();
            if (sTok && sTok.type.label === 'string' && typeof sTok.value === 'string') {
              specs.push({
                spec: sTok.value,
                pos: startPos,
                endPos: sTok.end,
                specStart: sTok.start,
                specEnd: sTok.end,
                quote: quoteAt(sTok.start),
                isDynamic: false,
                isRequire: false,
                kind: 'es-import',
              });
            }
            prevLabel = sTok ? sTok.type.label : 'name';
            t = lex.getToken();
            break;
          }
          if (tl === ';' || tl === '=' || tl === '(' ||
              tl === 'function' || tl === 'class' || tl === 'var' ||
              tl === 'let' || tl === 'const' || tl === 'default' ||
              tl === 'import' || tl === 'export') {
            break;
          }
        }
        t = lex.getToken();
      }
      prevLabel = t ? t.type.label : null;
      tok = t;
      continue;
    }
    if (depth === 0 && lbl === 'export' && prevLabel !== '.' && prevLabel !== '?.') {
      hasEsSyntax = true;
      const startPos = tok.start;
      let t = lex.getToken();
      let clauseBrace = 0;
      while (t && t.type.label !== 'eof') {
        const tl = t.type.label;
        if (tl === '{') { clauseBrace++; t = lex.getToken(); continue; }
        if (tl === '}') {
          if (clauseBrace > 0) { clauseBrace--; t = lex.getToken(); continue; }
          break;
        }
        if (clauseBrace === 0) {
          if (tl === 'name' && t.value === 'from') {
            const sTok = lex.getToken();
            if (sTok && sTok.type.label === 'string' && typeof sTok.value === 'string') {
              specs.push({
                spec: sTok.value,
                pos: startPos,
                endPos: sTok.end,
                specStart: sTok.start,
                specEnd: sTok.end,
                quote: quoteAt(sTok.start),
                isDynamic: false,
                isRequire: false,
                kind: 'es-export',
              });
            }
            prevLabel = sTok ? sTok.type.label : 'name';
            t = lex.getToken();
            break;
          }
          if (tl === ';' || tl === '=' || tl === '(' ||
              tl === 'function' || tl === 'class' || tl === 'var' ||
              tl === 'let' || tl === 'const' || tl === 'default' ||
              tl === 'import' || tl === 'export') {
            break;
          }
        }
        t = lex.getToken();
      }
      prevLabel = t ? t.type.label : null;
      tok = t;
      continue;
    }
    prevLabel = lbl;
    tok = lex.getToken();
  }
  const entry = { src, specs, hasEsSyntax };
  if (scanCache) scanCache.set((includeRequire ? 'R\0' : 'E\0') + fn, entry);
  return entry;
}

function scanStaticModuleSpecifiers(src, fn, opts) {
  const includeRequire = !!(opts && opts.includeRequire);
  const scanCache = (opts && opts.scanCache) || null;
  const sourceTypeHint = (opts && opts.sourceTypeHint) || null;
  return scanFileModuleSyntax(src, fn, includeRequire, scanCache, sourceTypeHint).specs;
}

function extractStaticModuleDeps(filename, source, workingFiles, importMap, resolveOpts, scanCache) {
  if (!source || (source.indexOf('import') < 0 && source.indexOf('export') < 0)) return [];
  const deps = [];
  const seen = new Set();
  const found = scanFileModuleSyntax(source, filename, false, scanCache).specs;
  for (let i = 0; i < found.length; i++) {
    const resolved = resolveRelativeModulePath(filename, found[i].spec, workingFiles, importMap, resolveOpts);
    if (resolved && resolved !== filename && !seen.has(resolved)) {
      seen.add(resolved);
      deps.push(resolved);
    }
  }
  return deps;
}

function extractStaticCjsDeps(filename, source, workingFiles, importMap, resolveOpts, scanCache) {
  if (!source || source.indexOf('require') < 0) return [];
  const deps = [];
  const seen = new Set();
  const found = scanFileModuleSyntax(source, filename, true, scanCache).specs;
  for (let i = 0; i < found.length; i++) {
    if (!found[i].isRequire) continue;
    const resolved = resolveRelativeModulePath(filename, found[i].spec, workingFiles, importMap, resolveOpts);
    if (resolved && resolved !== filename && !seen.has(resolved)) {
      seen.add(resolved);
      deps.push(resolved);
    }
  }
  return deps;
}

function hasTopLevelEsModuleSyntax(src, fn, scanCache) {
  if (!src || !ES_MODULE_KW_RE.test(src)) return false;
  if (scanCache) {
    const eHit = scanCache.get('E\0' + fn);
    if (eHit && eHit.src === src) return eHit.hasEsSyntax;
    const rHit = scanCache.get('R\0' + fn);
    if (rHit && rHit.src === src) return rHit.hasEsSyntax;
    return scanFileModuleSyntax(src, fn, false, scanCache).hasEsSyntax;
  }
  const lex = createTokenStream(src, fn);
  let depth = 0;
  let prevLabel = null;
  let tok = lex.getToken();
  while (tok && tok.type.label !== 'eof') {
    const lbl = tok.type.label;
    if (lbl === '{' || lbl === '${') {
      depth++;
      prevLabel = lbl;
      tok = lex.getToken();
      continue;
    }
    if (lbl === '}') {
      if (depth > 0) depth--;
      prevLabel = lbl;
      tok = lex.getToken();
      continue;
    }
    if (depth === 0 && prevLabel !== '.' && prevLabel !== '?.') {
      if (lbl === 'export') return true;
      if (lbl === 'import') {
        const nextTok = lex.getToken();
        if (nextTok && nextTok.type.label !== '(' && nextTok.type.label !== '.') return true;
        prevLabel = lbl;
        tok = nextTok;
        continue;
      }
    }
    prevLabel = lbl;
    tok = lex.getToken();
  }
  return false;
}

function isEsModuleSource(filename, source, options, scanCache) {
  if (options && options.sourceType === 'module') return true;
  if (/\.mjs$/i.test(filename)) return true;
  if (/\.cjs$/i.test(filename)) return false;
  return hasTopLevelEsModuleSyntax(source, filename, scanCache);
}

const NON_JS_ASSET_RE = /\.(css|scss|less|sass|svg|json|txt|md|xml|map|wasm|png|jpe?g|gif|webp|ico|woff2?|ttf|otf|eot)$/i;

function recordDomIndexTag(map, key, tag) {
  if (!key || !tag) return;
  let set = map.get(key);
  if (!set) { set = new Set(); map.set(key, set); }
  set.add(tag);
}

function indexHtmlDomTokens(toks, htmlDomIndex) {
  for (let ti = 0; ti < toks.length; ti++) {
    const tok = toks[ti];
    if (tok.type === 'doctype') {
      if (htmlDomIndex.doctypeNames) {
        const dm = /^\s*doctype\s+([^\s>]+)/i.exec(tok.value || '');
        htmlDomIndex.doctypeNames.add(dm ? dm[1].toLowerCase() : '');
      }
      continue;
    }
    if (!tok.tagName) continue;
    const tagLower = tok.tagName.toLowerCase();
    const isLiveHtmlElem = !tok.ignored && !tok.inert;
    if (tok.type === 'end') {
      if (isLiveHtmlElem && htmlDomIndex.allTagsLower && (tagLower === 'p' || tagLower === 'br')) {
        htmlDomIndex.allTagsLower.add(tagLower);
      }
      continue;
    }
    if (tok.type !== 'start' && tok.type !== 'self') continue;
    if (isLiveHtmlElem && htmlDomIndex.allTagsLower) {
      htmlDomIndex.allTagsLower.add(tagLower);
      if (tagLower === 'image') htmlDomIndex.allTagsLower.add('img');
      if (tagLower === 'table') {
        htmlDomIndex.allTagsLower.add('tbody');
        htmlDomIndex.allTagsLower.add('colgroup');
      }
      if (tagLower === 'tr' || tagLower === 'td' || tagLower === 'th') {
        htmlDomIndex.allTagsLower.add('tbody');
      }
      if (tagLower === 'col') htmlDomIndex.allTagsLower.add('colgroup');
      if (tagLower === 'svg' || tagLower === 'math') htmlDomIndex.hasForeignTags = true;
    }
    if (tagLower === 'frameset' && isLiveHtmlElem) {
      htmlDomIndex.hasFrameset = true;
    }
    if (isLiveHtmlElem && htmlDomIndex.attrsByTag &&
        (tagLower.indexOf('-') > 0 || tagLower === 'html' || tagLower === 'head' || tagLower === 'body')) {
      let tagEntry = htmlDomIndex.attrsByTag.get(tagLower);
      if (!tagEntry) {
        tagEntry = { count: 0, attrs: new Map() };
        htmlDomIndex.attrsByTag.set(tagLower, tagEntry);
      }
      tagEntry.count++;
      if (tok.attrs && tok.attrs.length > 0) {
        const seenTagAttr = new Set();
        for (const attr of tok.attrs) {
          if (!attr || !attr.name) continue;
          const an = attr.name.toLowerCase();
          if (seenTagAttr.has(an)) continue;
          seenTagAttr.add(an);
          let ae = tagEntry.attrs.get(an);
          if (!ae) {
            ae = { values: new Set(), presentCount: 0 };
            tagEntry.attrs.set(an, ae);
          }
          ae.presentCount++;
          ae.values.add(attr.value != null ? String(attr.value) : '');
        }
      }
    }
    if (!tok.attrs || tok.attrs.length === 0) continue;
    let rawStaticId = null;
    for (const attr of tok.attrs) {
      if (!attr || !attr.name || attr.ignored) continue;
      const an = attr.name.toLowerCase();
      if (isLiveHtmlElem && htmlDomIndex.allAttrNames) {
        htmlDomIndex.allAttrNames.add(an);
        if (htmlDomIndex.attrValuesByName) {
          let vs = htmlDomIndex.attrValuesByName.get(an);
          if (!vs) { vs = new Set(); htmlDomIndex.attrValuesByName.set(an, vs); }
          vs.add(attr.value != null ? String(attr.value) : '');
        }
      }
      if (!attr.value) continue;
      if (an === 'id') {
        const trimmedId = attr.value.trim();
        recordDomIndexTag(htmlDomIndex.byId, trimmedId, tagLower);
        if (isLiveHtmlElem && htmlDomIndex.allIdsLower) {
          htmlDomIndex.allIdsLower.add(trimmedId.toLowerCase());
          htmlDomIndex.allIdsLower.add(attr.value.toLowerCase());
        }
        if (rawStaticId === null && attr.value.length > 0) rawStaticId = attr.value;
      } else if (an === 'name') {
        recordDomIndexTag(htmlDomIndex.byName, attr.value.trim(), tagLower);
      } else if (an === 'class') {
        for (const cls of attr.value.trim().split(/\s+/)) {
          if (cls) {
            recordDomIndexTag(htmlDomIndex.byClass, cls, tagLower);
            if (isLiveHtmlElem && htmlDomIndex.allClassNamesLower) {
              htmlDomIndex.allClassNamesLower.add(cls.toLowerCase());
            }
          }
        }
      }
    }
    if (rawStaticId !== null && htmlDomIndex.attrsById && isLiveHtmlElem) {
      if (htmlDomIndex.attrsById.has(rawStaticId)) {
        htmlDomIndex.attrsById.set(rawStaticId, null);
      } else {
        const list = [];
        const seenAttr = new Set();
        for (const attr of tok.attrs) {
          if (!attr || !attr.name) continue;
          const an = attr.name.toLowerCase();
          if (seenAttr.has(an)) continue;
          seenAttr.add(an);
          list.push(Object.freeze({ name: an, value: attr.value != null ? String(attr.value) : '' }));
        }
        htmlDomIndex.attrsById.set(rawStaticId, Object.freeze(list));
      }
    }
  }
}

function buildHtmlLineStarts(src) {
  const starts = [0];
  for (let i = 0; i < src.length; i++) {
    if (src.charCodeAt(i) === 10) starts.push(i + 1);
  }
  return starts;
}

function htmlPosToLineCol(starts, pos) {
  if (!starts || typeof pos !== 'number' || pos < 0) return { line: 0, col: 0 };
  let lo = 0;
  let hi = starts.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (starts[mid] <= pos) lo = mid;
    else hi = mid - 1;
  }
  return { line: lo + 1, col: pos - starts[lo] };
}

function collectHtmlResources(initialFile, initialTokens, htmlResources, opts) {
  const isInitialFragment = !!(opts && opts.isFragment);
  const siteOverride = (opts && opts.siteOverride) || null;
  const srcLabel = (opts && opts.sourceLabel) || 'html';
  const initialSource = (opts && typeof opts.htmlSource === 'string') ? opts.htmlSource : null;
  const htmlQueue = [{
    file: initialFile,
    tokens: initialTokens,
    isFragment: isInitialFragment,
    source: initialSource,
    siteOverride,
  }];
  // Nested srcdoc documents are walked however deep they go: each is
  // strictly smaller than the attribute that holds it, and a document
  // already queued is not queued again.
  const queuedSrcdocs = new Set();
  for (let qi = 0; qi < htmlQueue.length; qi++) {
    const hf = htmlQueue[qi];
    const tokens = hf.tokens || HTML.tokenize(hf.content, { context: hf.isFragment ? 'div' : '#document' });
    const lineStarts = (!hf.siteOverride && typeof hf.source === 'string') ? buildHtmlLineStarts(hf.source) : null;
    for (let ti = 0; ti < tokens.length; ti++) {
      const tok = tokens[ti];
      if (tok.type !== 'start' && tok.type !== 'self') continue;
      // Dropped tags and inert `<template>` contents (without valid
      // `shadowrootmode`) never execute or load resources in browsers.
      if (tok.ignored || tok.inert) continue;
      let site = hf.siteOverride;
      if (!site) {
        const lc = lineStarts ? htmlPosToLineCol(lineStarts, tok.start) : { line: 0, col: 0 };
        site = { file: hf.file, pos: tok.start, endPos: tok.end, line: lc.line, col: lc.col };
      }
      const attrs = Object.create(null);
      for (const a of tok.attrs || []) {
        const aname = a.name ? a.name.toLowerCase() : '';
        if (!aname) continue;
        if (!(aname in attrs)) attrs[aname] = a.value;
        if (aname.length > 2 && aname.slice(0, 2) === 'on') {
          htmlResources.hasInlineHandler = true;
        } else if (aname === 'style') {
          htmlResources.hasInlineStyle = true;
          if (a.value) {
            htmlResources.cssTexts.push({ css: String(a.value), site, source: 'html-inline-style' });
          }
        } else {
          for (const cand of scriptUrlCandidates(tok, aname, a.value)) {
            if (HTML.isJavascriptUrl(cand)) {
              htmlResources.hasJavascriptUrl = true;
              break;
            }
          }
        }
      }
      const tag = tok.tagName ? tok.tagName.toLowerCase() : '';
      if (!hf.isFragment && attrs.id && tag) {
        if (!htmlResources.tagById) htmlResources.tagById = Object.create(null);
        if (!(attrs.id in htmlResources.tagById)) htmlResources.tagById[attrs.id] = tag;
      }
      if (tag === 'script') {
        if (!hf.isFragment) {
          // An SVG <script> is loaded from (xlink:)href, not src.
          const scriptUrl = tok.ns === 'svg' ? (attrs.href || attrs['xlink:href']) : attrs.src;
          if (scriptUrl) {
            htmlResources.directives.push({ directive: 'script-src', url: scriptUrl, site, source: srcLabel });
          } else if (tok.type === 'start' && (isCspInlineScriptAttrs(tok.attrs) || isSpeculationRulesScriptAttrs(tok.attrs))) {
            let body = '';
            for (let k = ti + 1; k < tokens.length; k++) {
              if (tokens[k].type === 'end' && tokens[k].tagName && tokens[k].tagName.toLowerCase() === 'script') break;
              if (tokens[k].type === 'text') body += tokens[k].value;
            }
            if (body.trim().length > 0) {
              if (isSpeculationRulesScriptAttrs(tok.attrs)) htmlResources.hasSpeculationRules = true;
              else htmlResources.hasInlineScript = true;
            }
          }
        }
      } else if (tag === 'style') {
        let body = '';
        for (let k = ti + 1; k < tokens.length; k++) {
          if (tokens[k].type === 'end' && tokens[k].tagName && tokens[k].tagName.toLowerCase() === 'style') break;
          if (tokens[k].type === 'text') body += tokens[k].value;
        }
        if (body.trim().length > 0) {
          htmlResources.hasInlineStyle = true;
          htmlResources.cssTexts.push({ css: body, site, source: 'html-style' });
        }
      } else if (tag === 'link') {
        const rel = String(attrs.rel || '').toLowerCase();
        const relTokens = rel.trim().split(/\s+/).filter(Boolean);
        const asAttr = String(attrs.as || '').toLowerCase().trim();
        if (!(opts && opts.isFragment) && attrs.id && (relTokens.length > 0 || asAttr)) {
          if (!htmlResources.linkById) htmlResources.linkById = Object.create(null);
          htmlResources.linkById[attrs.id] = { rels: relTokens, as: asAttr };
        }
        if (attrs.href) {
          const dirs = new Set();
          if (asAttr === 'font') dirs.add('font-src');
          if (asAttr === 'style' || relTokens.includes('stylesheet')) dirs.add('style-src');
          if (asAttr === 'image' || rel.indexOf('icon') >= 0) dirs.add('img-src');
          if (relTokens.includes('modulepreload') || asAttr === 'script' ||
              asAttr === 'audioworklet' || asAttr === 'paintworklet') dirs.add('script-src');
          if (asAttr === 'audio' || asAttr === 'video' || asAttr === 'track') dirs.add('media-src');
          if (asAttr === 'fetch') dirs.add('connect-src');
          if (asAttr === 'worker' || asAttr === 'sharedworker' || asAttr === 'serviceworker') dirs.add('worker-src');
          if (asAttr === 'document' || asAttr === 'iframe') dirs.add('frame-src');
          if (asAttr === 'object' || asAttr === 'embed') dirs.add('object-src');
          if (asAttr === 'manifest' || relTokens.includes('manifest')) dirs.add('manifest-src');
          if (dirs.size === 0 && relTokens.includes('prefetch')) dirs.add('connect-src');
          for (const dir of dirs) {
            htmlResources.directives.push({ directive: dir, url: attrs.href, site, source: srcLabel });
          }
        }
        if (attrs.imagesrcset) {
          for (const urlPart of HTML.parseSrcsetUrls(attrs.imagesrcset)) {
            htmlResources.directives.push({ directive: 'img-src', url: urlPart, site, source: srcLabel });
          }
        }
      } else if (tag === 'img') {
        if (attrs.src) {
          htmlResources.directives.push({ directive: 'img-src', url: attrs.src, site, source: srcLabel });
        }
        if (attrs.srcset) {
          for (const urlPart of HTML.parseSrcsetUrls(attrs.srcset)) {
            htmlResources.directives.push({ directive: 'img-src', url: urlPart, site, source: srcLabel });
          }
        }
      } else if ((tag === 'image' || tag === 'feimage' || tag === 'use') && tok.ns === 'svg') {
        const imgUrl = attrs.href || attrs['xlink:href'];
        if (imgUrl) {
          htmlResources.directives.push({ directive: 'img-src', url: imgUrl, site, source: srcLabel });
        }
      } else if (tag === 'a' || tag === 'area') {
        if (attrs.ping) {
          for (const pingUrl of String(attrs.ping).split(/[\t\n\f\r ]+/)) {
            if (pingUrl) {
              htmlResources.directives.push({ directive: 'connect-src', url: pingUrl, site, source: srcLabel });
            }
          }
        }
      } else if (tag === 'iframe' || tag === 'frame') {
        if (attrs.src) {
          htmlResources.directives.push({ directive: 'frame-src', url: attrs.src, site, source: srcLabel });
        }
        if ('srcdoc' in attrs) {
          htmlResources.hasSrcdoc = true;
          if (attrs.srcdoc && !queuedSrcdocs.has(String(attrs.srcdoc))) {
            queuedSrcdocs.add(String(attrs.srcdoc));
            htmlQueue.push({ file: hf.file, content: String(attrs.srcdoc), tokens: null, isFragment: false, siteOverride: site, fromSrcdoc: true });
          }
        }
      } else if (tag === 'object' && attrs.data) {
        htmlResources.directives.push({ directive: 'object-src', url: attrs.data, site, source: srcLabel });
      } else if (tag === 'embed' && attrs.src) {
        htmlResources.directives.push({ directive: 'object-src', url: attrs.src, site, source: srcLabel });
      } else if (tag === 'form' && attrs.action) {
        htmlResources.directives.push({ directive: 'form-action', url: attrs.action, site, source: srcLabel });
      } else if (tag === 'button' || tag === 'input') {
        if (attrs.formaction) {
          htmlResources.directives.push({ directive: 'form-action', url: attrs.formaction, site, source: srcLabel });
        }
        if (tag === 'input' && String(attrs.type || '').trim().toLowerCase() === 'image' && attrs.src) {
          htmlResources.directives.push({ directive: 'img-src', url: attrs.src, site, source: srcLabel });
        }
      } else if (tag === 'base' && attrs.href) {
        htmlResources.directives.push({ directive: 'base-uri', url: attrs.href, site, source: srcLabel, fromSrcdoc: !!hf.fromSrcdoc });
      } else if (tag === 'audio' || tag === 'video' || tag === 'source' || tag === 'track') {
        if (attrs.src) {
          htmlResources.directives.push({ directive: 'media-src', url: attrs.src, site, source: srcLabel });
        }
        if (tag === 'source' && attrs.srcset) {
          for (const urlPart of HTML.parseSrcsetUrls(attrs.srcset)) {
            htmlResources.directives.push({ directive: 'img-src', url: urlPart, site, source: srcLabel });
          }
        }
        if (attrs.poster) {
          htmlResources.directives.push({ directive: 'img-src', url: attrs.poster, site, source: srcLabel });
        }
      } else if ((tag === 'body' || tag === 'table' || tag === 'tbody' || tag === 'thead' ||
          tag === 'tfoot' || tag === 'tr' || tag === 'td' || tag === 'th') && attrs.background) {
        htmlResources.directives.push({ directive: 'img-src', url: attrs.background, site, source: srcLabel });
      }
    }
  }
}

function normalizeInputFiles(input, options) {
  // A bare string is HTML when the caller says so (`inputType`) or, absent
  // that, when it starts with markup — which no JavaScript program can
  // (see HTML.sniffHtml for the one `<!--` subtlety).
  const stringIsHtml = options.inputType === 'html' ||
    (options.inputType !== 'js' && typeof input === 'string' && HTML.sniffHtml(input));
  return typeof input === 'string'
    ? (stringIsHtml ? { '<input>.html': input } : { '<input>.js': input })
    : Object.assign(Object.create(null), input);
}

function topoSortModuleDeps(nodes, depMap) {
  const ordered = [];
  const perm = new Set();
  const temp = new Set();
  for (const node of nodes) {
    if (perm.has(node)) continue;
    const dfsStack = [{ name: node, expanded: false }];
    while (dfsStack.length > 0) {
      const item = dfsStack.pop();
      if (item.expanded) {
        if (!perm.has(item.name)) {
          perm.add(item.name);
          temp.delete(item.name);
          ordered.push(item.name);
        }
        continue;
      }
      if (perm.has(item.name) || temp.has(item.name)) continue;
      temp.add(item.name);
      dfsStack.push({ name: item.name, expanded: true });
      const deps = depMap.get(item.name) || [];
      for (let di = deps.length - 1; di >= 0; di--) {
        if (!perm.has(deps[di]) && !temp.has(deps[di])) {
          dfsStack.push({ name: deps[di], expanded: false });
        }
      }
    }
  }
  return ordered;
}

function buildWalkUnits(
  workingFiles,
  htmlScriptGroups,
  options,
  importMap,
  jsonFiles,
  resolvedSpecifiers,
  htmlModuleGroups,
  htmlDomIndicesByFile,
  htmlImportMapsByFile,
  fallbackHtmlDomIndex,
  scanCache
) {
  // Assemble the list of walk units. Each unit is either a single
  // file (`order: null`) or an ordered shared-scope bundle
  // (`order: string[]`) lowered via `buildProjectModule`.
  const isNodePlatform = !!(options && options.platform === 'node');
  const esmResolveOpts = (isNodePlatform || resolvedSpecifiers || jsonFiles)
    ? { nodeModules: isNodePlatform, jsonFiles: jsonFiles || null, resolvedSpecifiers: resolvedSpecifiers || null, condition: 'import' }
    : null;
  const cjsResolveOpts = (isNodePlatform || resolvedSpecifiers || jsonFiles)
    ? { nodeModules: isNodePlatform, jsonFiles: jsonFiles || null, resolvedSpecifiers: resolvedSpecifiers || null, condition: 'require' }
    : null;
  const walkUnits = [];
  if (Array.isArray(options.project)) {
    const expandedOrder = [];
    const seen = new Set();
    let hasHtmlGroup = false;
    const projHtmlFiles = [];
    for (const entry of options.project) {
      let matchedHtml = false;
      if (htmlScriptGroups[entry]) {
        hasHtmlGroup = true;
        matchedHtml = true;
        for (const s of htmlScriptGroups[entry]) {
          if (!seen.has(s)) { seen.add(s); expandedOrder.push(s); }
        }
      }
      if (htmlModuleGroups && htmlModuleGroups[entry]) {
        matchedHtml = true;
        for (const m of htmlModuleGroups[entry]) {
          if (!seen.has(m)) { seen.add(m); expandedOrder.push(m); }
        }
      }
      if (matchedHtml) {
        projHtmlFiles.push(entry);
      } else if (workingFiles[entry] != null) {
        if (!seen.has(entry)) { seen.add(entry); expandedOrder.push(entry); }
      }
    }
    const singleProjHtml = projHtmlFiles.length === 1 ? projHtmlFiles[0] : null;
    const projImportMap = (singleProjHtml && htmlImportMapsByFile && htmlImportMapsByFile[singleProjHtml])
      ? htmlImportMapsByFile[singleProjHtml]
      : importMap;
    const projHtmlDomIndex = (singleProjHtml && htmlDomIndicesByFile && htmlDomIndicesByFile[singleProjHtml])
      ? htmlDomIndicesByFile[singleProjHtml]
      : fallbackHtmlDomIndex;
    if (expandedOrder.length > 0) {
      // Honor static ES module import/re-export dependencies even when the caller
      // lists entry files first in `options.project` (e.g. `['main.js', 'lib.js']`),
      // while preserving exact caller order for classic scripts with no module edges.
      const projSet = new Set(expandedOrder);
      const projDepMap = new Map();
      let hasEsEdge = false;
      for (const fn of expandedOrder) {
        const deps = extractStaticModuleDeps(fn, workingFiles[fn], workingFiles, projImportMap, esmResolveOpts, scanCache)
          .filter(d => projSet.has(d));
        if (deps.length > 0) {
          projDepMap.set(fn, deps);
          hasEsEdge = true;
        }
      }
      if (isNodePlatform && !hasHtmlGroup && !hasEsEdge &&
          !expandedOrder.some(fn => isEsModuleSource(fn, workingFiles[fn], options, scanCache))) {
        // Pull in transitive local & node_modules `require()` targets so passing only
        // the entry file(s) in `options.project` still links all CommonJS dependencies.
        const cjsOrder = expandedOrder.slice();
        const cjsSet = new Set(cjsOrder);
        const requiredByOther = new Set();
        const q = cjsOrder.slice();
        while (q.length > 0) {
          const cur = q.shift();
          const deps = extractStaticCjsDeps(cur, workingFiles[cur], workingFiles, projImportMap, cjsResolveOpts, scanCache);
          for (let di = 0; di < deps.length; di++) {
            const d = deps[di];
            requiredByOther.add(d);
            if (!cjsSet.has(d)) {
              cjsSet.add(d);
              cjsOrder.push(d);
              q.push(d);
            }
          }
        }
        const rootEntries = expandedOrder.filter(fn => !requiredByOther.has(fn));
        const entries = rootEntries.length > 0 ? rootEntries : [expandedOrder[0]];
        walkUnits.push({
          name: entries[0],
          order: cjsOrder,
          entries,
          isEsModuleGroup: false,
          isCjsModuleGroup: true,
        });
        return walkUnits;
      }
      const finalOrder = hasEsEdge ? topoSortModuleDeps(expandedOrder, projDepMap) : expandedOrder;
      const projUnit = {
        name: hasEsEdge ? finalOrder[finalOrder.length - 1] : finalOrder[0],
        order: finalOrder,
        isEsModuleGroup: hasEsEdge && !hasHtmlGroup,
      };
      if (singleProjHtml) {
        projUnit.htmlFile = singleProjHtml;
        if (projHtmlDomIndex !== undefined) projUnit.htmlDomIndex = projHtmlDomIndex;
        projUnit.importMap = projImportMap || null;
      }
      walkUnits.push(projUnit);
    }
    return walkUnits;
  }

  const groupedSynths = new Set();
  for (const htmlFile of Object.keys(htmlScriptGroups)) {
    const grp = htmlScriptGroups[htmlFile];
    if (grp.length > 0) {
      for (const s of grp) groupedSynths.add(s);
      const docDom = (htmlDomIndicesByFile && htmlDomIndicesByFile[htmlFile]) || fallbackHtmlDomIndex;
      const docIm = (htmlImportMapsByFile && htmlImportMapsByFile[htmlFile]) || null;
      const u = {
        name: grp[0],
        order: grp.length > 1 ? grp : null,
        isEsModuleGroup: false,
        htmlFile,
        importMap: docIm,
      };
      if (docDom !== undefined) u.htmlDomIndex = docDom;
      walkUnits.push(u);
    }
  }

  // Group `<script type="module">` roots per HTML document so each page resolves
  // its own `<script type="importmap">` and sees its own document DOM schema.
  if (htmlModuleGroups) {
    for (const htmlFile of Object.keys(htmlModuleGroups)) {
      const roots = htmlModuleGroups[htmlFile];
      if (!roots || roots.length === 0) continue;
      const docDom = (htmlDomIndicesByFile && htmlDomIndicesByFile[htmlFile]) || fallbackHtmlDomIndex;
      const docIm = (htmlImportMapsByFile && htmlImportMapsByFile[htmlFile]) || null;
      const docDepMap = new Map();
      const visited = new Set();
      const q = [];
      for (let ri = 0; ri < roots.length; ri++) {
        const r = roots[ri];
        if (workingFiles[r] != null && !visited.has(r)) {
          visited.add(r);
          q.push(r);
        }
      }
      const reachable = [];
      while (q.length > 0) {
        const cur = q.shift();
        reachable.push(cur);
        const deps = extractStaticModuleDeps(cur, workingFiles[cur], workingFiles, docIm, esmResolveOpts, scanCache);
        if (deps.length > 0) {
          docDepMap.set(cur, deps);
          for (let di = 0; di < deps.length; di++) {
            const d = deps[di];
            if (workingFiles[d] != null && !visited.has(d)) {
              visited.add(d);
              q.push(d);
            }
          }
        }
      }
      if (reachable.length === 0) continue;
      const ordered = topoSortModuleDeps(reachable, docDepMap);
      for (let oi = 0; oi < ordered.length; oi++) groupedSynths.add(ordered[oi]);
      const u = {
        name: ordered[ordered.length - 1],
        order: ordered.length > 1 ? ordered : null,
        isEsModuleGroup: true,
        htmlFile,
        importMap: docIm,
      };
      if (docDom !== undefined) u.htmlDomIndex = docDom;
      walkUnits.push(u);
    }
  }

  // Group ES module files connected by relative `import` / `export ... from`
  // edges into topologically ordered module graphs (dependencies before
  // importers) so cross-file named/default/namespace/re-export bindings wire
  // up automatically without requiring callers to pass `options.project`.
  const depMap = new Map();
  const undir = new Map();
  const esNodes = new Set();
  for (const fn of Object.keys(workingFiles)) {
    if (groupedSynths.has(fn)) continue;
    const deps = extractStaticModuleDeps(fn, workingFiles[fn], workingFiles, importMap, esmResolveOpts, scanCache);
    if (deps.length > 0) {
      const filteredDeps = deps.filter(d => !groupedSynths.has(d));
      if (filteredDeps.length > 0) {
        depMap.set(fn, filteredDeps);
        esNodes.add(fn);
        if (!undir.has(fn)) undir.set(fn, new Set());
        for (const d of filteredDeps) {
          esNodes.add(d);
          undir.get(fn).add(d);
          if (!undir.has(d)) undir.set(d, new Set());
          undir.get(d).add(fn);
        }
      }
    }
  }
  const visitedComp = new Set();
  for (const seed of esNodes) {
    if (visitedComp.has(seed)) continue;
    // Collect connected component via BFS.
    const comp = [];
    const queue = [seed];
    visitedComp.add(seed);
    while (queue.length > 0) {
      const cur = queue.shift();
      comp.push(cur);
      const nbrs = undir.get(cur);
      if (nbrs) {
        for (const nb of nbrs) {
          if (!visitedComp.has(nb)) {
            visitedComp.add(nb);
            queue.push(nb);
          }
        }
      }
    }
    const ordered = topoSortModuleDeps(comp, depMap);
    if (ordered.length > 1) {
      let finalOrder = ordered;
      let cjsFiles = null;
      let esmImportedCjs = null;
      if (isNodePlatform) {
        const directCjs = ordered.filter(m => !isEsModuleSource(m, workingFiles[m], options, scanCache));
        if (directCjs.length > 0) {
          esmImportedCjs = directCjs.slice();
          const allCjs = directCjs.slice();
          const allCjsSet = new Set(allCjs);
          const extraCjs = [];
          const q = directCjs.slice();
          while (q.length > 0) {
            const cur = q.shift();
            const cdeps = extractStaticCjsDeps(cur, workingFiles[cur], workingFiles, importMap, cjsResolveOpts, scanCache);
            for (let di = 0; di < cdeps.length; di++) {
              const d = cdeps[di];
              if (groupedSynths.has(d) || isEsModuleSource(d, workingFiles[d], options, scanCache)) continue;
              if (!allCjsSet.has(d)) {
                allCjsSet.add(d);
                allCjs.push(d);
                if (!ordered.includes(d)) extraCjs.push(d);
                q.push(d);
              }
            }
          }
          cjsFiles = allCjs;
          if (extraCjs.length > 0) finalOrder = extraCjs.concat(ordered);
        }
      }
      for (const m of finalOrder) groupedSynths.add(m);
      walkUnits.push({
        name: ordered[ordered.length - 1],
        order: finalOrder,
        isEsModuleGroup: true,
        cjsFiles,
        esmImportedCjs,
      });
    }
  }

  // In opt-in `platform: 'node'` mode, group remaining non-ESM files connected
  // by CommonJS `require()` edges into CJS project units (including single
  // standalone CJS files so `exports`/`require`/`module`/`__filename`/`__dirname`
  // and top-level `return` work uniformly for 1..N files).
  if (isNodePlatform) {
    const allWorkingKeys = Object.keys(workingFiles);
    const cjsCandidates = [];
    const cjsCandidateSet = new Set();
    for (let i = 0; i < allWorkingKeys.length; i++) {
      const fn = allWorkingKeys[i];
      if (groupedSynths.has(fn)) continue;
      if (isEsModuleSource(fn, workingFiles[fn], options, scanCache)) continue;
      cjsCandidates.push(fn);
      cjsCandidateSet.add(fn);
    }
    const cjsDeps = new Map();
    const cjsUndir = new Map();
    for (let i = 0; i < cjsCandidates.length; i++) {
      const fn = cjsCandidates[i];
      const deps = extractStaticCjsDeps(fn, workingFiles[fn], workingFiles, importMap, cjsResolveOpts, scanCache)
        .filter(d => cjsCandidateSet.has(d));
      cjsDeps.set(fn, deps);
      if (!cjsUndir.has(fn)) cjsUndir.set(fn, new Set());
      for (let di = 0; di < deps.length; di++) {
        const d = deps[di];
        cjsUndir.get(fn).add(d);
        if (!cjsUndir.has(d)) cjsUndir.set(d, new Set());
        cjsUndir.get(d).add(fn);
      }
    }
    const visitedCjs = new Set();
    const keyIndex = new Map();
    for (let i = 0; i < cjsCandidates.length; i++) keyIndex.set(cjsCandidates[i], i);
    for (let i = 0; i < cjsCandidates.length; i++) {
      const seed = cjsCandidates[i];
      if (visitedCjs.has(seed)) continue;
      const comp = [];
      const queue = [seed];
      visitedCjs.add(seed);
      while (queue.length > 0) {
        const cur = queue.shift();
        comp.push(cur);
        const nbrs = cjsUndir.get(cur);
        if (nbrs) {
          for (const nb of nbrs) {
            if (!visitedCjs.has(nb)) {
              visitedCjs.add(nb);
              queue.push(nb);
            }
          }
        }
      }
      comp.sort((a, b) => keyIndex.get(a) - keyIndex.get(b));
      const inDeg = new Map();
      for (let ci = 0; ci < comp.length; ci++) inDeg.set(comp[ci], 0);
      for (let ci = 0; ci < comp.length; ci++) {
        const ds = cjsDeps.get(comp[ci]) || [];
        for (let di = 0; di < ds.length; di++) {
          if (inDeg.has(ds[di])) inDeg.set(ds[di], inDeg.get(ds[di]) + 1);
        }
      }
      const roots = comp.filter(f => inDeg.get(f) === 0);
      const entries = roots.length > 0 ? roots : [comp[0]];
      for (let ci = 0; ci < comp.length; ci++) groupedSynths.add(comp[ci]);
      walkUnits.push({
        name: entries[0],
        order: comp,
        entries,
        isEsModuleGroup: false,
        isCjsModuleGroup: true,
      });
    }
  }

  for (const fn of Object.keys(workingFiles)) {
    if (groupedSynths.has(fn)) continue;
    walkUnits.push({
      name: fn,
      order: null,
      isEsModuleGroup: isNodePlatform && isEsModuleSource(fn, workingFiles[fn], options, scanCache),
    });
  }
  return walkUnits;
}

function createEmptyHtmlDomIndex() {
  return {
    byId: new Map(),
    attrsById: new Map(),
    attrsByTag: new Map(),
    scriptAttrsByKey: new Map(),
    byClass: new Map(),
    byName: new Map(),
    allAttrNames: new Set(),
    attrValuesByName: new Map(),
    allClassNamesLower: new Set(),
    allIdsLower: new Set(),
    allTagsLower: new Set(['html', 'head', 'body']),
    doctypeNames: new Set(),
    hasForeignTags: false,
    baseHref: null,
    isHtmlDocument: false,
    hasFrameset: false,
    hasUnloadedExternalScripts: false,
    loadedScriptFiles: new Set(),
  };
}

function freezeScriptTagMeta(tokAttrs, isModule) {
  const list = [];
  const seen = new Set();
  let rawId = null;
  if (Array.isArray(tokAttrs)) {
    for (let i = 0; i < tokAttrs.length; i++) {
      const a = tokAttrs[i];
      if (!a || !a.name) continue;
      const an = String(a.name).toLowerCase();
      if (seen.has(an)) continue;
      seen.add(an);
      const val = a.value != null ? String(a.value) : '';
      if (an === 'id' && rawId === null && val.length > 0) rawId = val;
      list.push(Object.freeze({ name: an, value: val }));
    }
  }
  return Object.freeze({
    attrs: Object.freeze(list),
    id: rawId,
    isModule: !!isModule,
  });
}

function recordScriptTagMeta(domIdx, key, meta) {
  if (!domIdx || !domIdx.scriptAttrsByKey || !key || !meta) return;
  if (!domIdx.scriptAttrsByKey.has(key)) {
    domIdx.scriptAttrsByKey.set(key, meta);
    return;
  }
  const prev = domIdx.scriptAttrsByKey.get(key);
  if (!prev) return;
  if (prev.isModule !== meta.isModule || prev.id !== meta.id || prev.attrs.length !== meta.attrs.length) {
    domIdx.scriptAttrsByKey.set(key, null);
    return;
  }
  for (let i = 0; i < prev.attrs.length; i++) {
    if (prev.attrs[i].name !== meta.attrs[i].name || prev.attrs[i].value !== meta.attrs[i].value) {
      domIdx.scriptAttrsByKey.set(key, null);
      return;
    }
  }
}

function freezeImportMap(importsObj, scopesObj) {
  Object.freeze(importsObj);
  for (const sk in scopesObj) Object.freeze(scopesObj[sk]);
  Object.freeze(scopesObj);
  return Object.freeze({ imports: importsObj, scopes: scopesObj });
}

function extractLocalSources(files, options, htmlResources, htmlDomIndex, htmlDomIndicesByFile) {
  // Extract inline <script> content from HTML files so the
  // walker sees the JS. Skip non-JS data/template scripts
  // (e.g. type="text/template", "application/ld+json", "importmap").
  // Group multiple inline scripts from the same HTML file so
  // they share global scope in document order just as in a browser.
  const extracted = Object.create(null);
  const jsonFiles = Object.create(null);
  let hasJsonFiles = false;
  const isNodePlatform = !!(options && options.platform === 'node');
  const inlineOrigin = Object.create(null);
  const inlineModuleFiles = new Set();
  const htmlScriptGroups = Object.create(null);
  const htmlModuleGroups = Object.create(null);
  const htmlImportMapsByFile = Object.create(null);
  const pendingExternalScripts = [];
  const pendingExternalStylesheets = [];
  const importMapImports = Object.create(null);
  const importMapScopes = Object.create(null);
  let hasImportMap = false;

  const normalizeImportMapAddr = (docFile, baseHref, rawAddr) => {
    const s = String(rawAddr || '').trim();
    if (!s) return null;
    if (/^https?:\/\//i.test(s) || s.startsWith('//')) return s;
    const target = scriptUrlWithBase(docFile, baseHref, s);
    if (target.file === null) return target.url || s;
    const trailingSlash = s.endsWith('/');
    let rel = target.url || s;
    const qIdx = rel.indexOf('?');
    if (qIdx >= 0) rel = rel.slice(0, qIdx);
    const hIdx = rel.indexOf('#');
    if (hIdx >= 0) rel = rel.slice(0, hIdx);
    const isRoot = rel.startsWith('/');
    const baseParts = isRoot ? [] : String(target.file || '').replace(/\\/g, '/').split('/').slice(0, -1);
    const out = baseParts.slice();
    for (const seg of rel.replace(/\\/g, '/').split('/')) {
      if (!seg || seg === '.') continue;
      if (seg === '..') { if (out.length > 0) out.pop(); }
      else out.push(seg);
    }
    const joined = out.join('/');
    return trailingSlash && joined && !joined.endsWith('/') ? (joined + '/') : (joined || s);
  };

  const mergeImportMapInto = (rec, docFile, baseHref, targetImports, targetScopes) => {
    let wrote = false;
    if (rec.imports && typeof rec.imports === 'object' && !Array.isArray(rec.imports)) {
      for (const spec in rec.imports) {
        if (typeof rec.imports[spec] !== 'string') continue;
        const norm = normalizeImportMapAddr(docFile, baseHref, rec.imports[spec]);
        if (norm) {
          targetImports[spec] = norm;
          wrote = true;
        }
      }
    }
    if (rec.scopes && typeof rec.scopes === 'object' && !Array.isArray(rec.scopes)) {
      for (const scopeKey in rec.scopes) {
        const scObj = rec.scopes[scopeKey];
        if (!scObj || typeof scObj !== 'object' || Array.isArray(scObj)) continue;
        const normScope = normalizeImportMapAddr(docFile, baseHref, scopeKey) || scopeKey;
        if (!targetScopes[normScope]) targetScopes[normScope] = Object.create(null);
        for (const spec in scObj) {
          if (typeof scObj[spec] !== 'string') continue;
          const norm = normalizeImportMapAddr(docFile, baseHref, scObj[spec]);
          if (norm) {
            targetScopes[normScope][spec] = norm;
            wrote = true;
          }
        }
      }
    }
    return wrote;
  };

  if (htmlDomIndex && options && Array.isArray(options.htmlSchemaSources)) {
    for (const hs of options.htmlSchemaSources) {
      if (typeof hs === 'string' && hs.length > 0) {
        htmlDomIndex.isHtmlDocument = true;
        indexHtmlDomTokens(HTML.tokenize(hs), htmlDomIndex);
      }
    }
  }

  for (const filename of Object.keys(files)) {
    if (!/\.html?$/i.test(filename)) {
      if (/\.css$/i.test(filename) && typeof files[filename] === 'string') {
        if (htmlResources) {
          htmlResources.cssTexts.push({
            css: files[filename],
            site: { file: filename, pos: 0, endPos: files[filename].length, line: 1, col: 0 },
            source: 'css-file',
          });
        }
        continue;
      }
      if (isNodePlatform && /\.json$/i.test(filename) && typeof files[filename] === 'string') {
        jsonFiles[filename] = files[filename];
        hasJsonFiles = true;
        continue;
      }
      if (NON_JS_ASSET_RE.test(filename)) continue;
      extracted[filename] = files[filename];
      continue;
    }
    const htmlSource = files[filename];
    const htmlLineStarts = buildHtmlLineStarts(htmlSource);
    if (htmlDomIndex) htmlDomIndex.isHtmlDocument = true;
    const toks = HTML.tokenize(htmlSource, { context: '#document' });
    if (htmlDomIndex) indexHtmlDomTokens(toks, htmlDomIndex);
    let docDomIndex = null;
    if (htmlDomIndicesByFile) {
      docDomIndex = createEmptyHtmlDomIndex();
      docDomIndex.isHtmlDocument = true;
      indexHtmlDomTokens(toks, docDomIndex);
      htmlDomIndicesByFile[filename] = docDomIndex;
    }
    if (htmlResources) collectHtmlResources(filename, toks, htmlResources, { htmlSource });
    let idx = 0;
    let hIdx = 0;
    const base = filename.replace(/\.html?$/i, '');
    const group = [];
    const modGroup = [];
    const handlerSynths = [];
    const docImImports = Object.create(null);
    const docImScopes = Object.create(null);
    let docHasIm = false;
    // The document itself, then — depth first, at the place of its
    // `<iframe>` — every static `srcdoc` document nested in it. Each is
    // tokenized as a document, so one set of rules decides what executes
    // at every level.
    const docStack = [{ toks, at: 0, host: null, seen: null, baseHref: null }];
    while (docStack.length > 0) {
      const doc = docStack[docStack.length - 1];
      if (doc.at >= doc.toks.length) {
        docStack.pop();
        continue;
      }
      const dtoks = doc.toks;
      const i = doc.at++;
      const t = dtoks[i];
      if (t.type !== 'start' && t.type !== 'self') continue;
      // A tag the tree builder dropped creates no element, and the
      // contents of a <template> are inert: neither can run script.
      if (t.ignored || t.inert) continue;
      // Sites inside a srcdoc document are reported at its <iframe> tag.
      const siteTok = doc.host || t;
      const linesBeforeTag = htmlPosToLineCol(htmlLineStarts, siteTok.start || 0).line - 1;
      if (t.tagName === 'base' && !t.ns && doc.baseHref === null) {
        const hrefAttr = t.attrs.find(a => a.name === 'href');
        if (hrefAttr) {
          doc.baseHref = String(hrefAttr.value);
          if (!doc.host) {
            if (htmlDomIndex && htmlDomIndex.baseHref === null) htmlDomIndex.baseHref = doc.baseHref;
            if (docDomIndex && docDomIndex.baseHref === null) docDomIndex.baseHref = doc.baseHref;
          }
        }
      }
      if (t.tagName === 'link' && !t.ns && htmlResources) {
        const relAttr = t.attrs.find(a => a.name === 'rel');
        const hrefAttr = t.attrs.find(a => a.name === 'href');
        if (relAttr && hrefAttr && hrefAttr.value) {
          const relTokens = String(relAttr.value || '').toLowerCase().trim().split(/\s+/);
          const asAttr = t.attrs.find(a => a.name === 'as');
          const isPreloadStyle = relTokens.includes('preload') && asAttr &&
            String(asAttr.value || '').toLowerCase().trim() === 'style';
          if (relTokens.includes('stylesheet') || isPreloadStyle) {
            const cssSite = {
              file: filename,
              pos: siteTok.start || 0,
              endPos: siteTok.end || siteTok.start || 0,
              line: linesBeforeTag + 1,
              col: 0,
            };
            const target = scriptUrlWithBase(filename, doc.baseHref, hrefAttr.value);
            const resolved = target.file !== null
              ? resolveLocalScriptPath(target.file, hrefAttr.value, files)
              : null;
            if (resolved) {
              htmlResources.stylesheets.push({
                url: hrefAttr.value,
                resolvedUrl: null,
                resolvedPath: resolved,
                fromFile: filename,
                kind: 'html-stylesheet',
                status: 'local',
                error: null,
                site: cssSite,
              });
            } else {
              const cssRecordIdx = htmlResources.stylesheets.length;
              htmlResources.stylesheets.push(null);
              pendingExternalStylesheets.push({
                filename,
                targetUrl: target.url,
                hrefValue: hrefAttr.value,
                cssSite,
                cssRecordIdx,
              });
            }
          }
        }
      }
      if (t.tagName === 'script' && t.ns !== 'mathml') {
        // An SVG <script> names its external file with (xlink:)href;
        // `src` means nothing there.
        const srcAttr = t.ns === 'svg'
          ? (t.attrs.find(a => a.name === 'href') || t.attrs.find(a => a.name === 'xlink:href'))
          : t.attrs.find(a => a.name === 'src');
        if (srcAttr) {
          if (isExecutableScriptAttrs(t.attrs)) {
            const isMod = isModuleScriptAttrs(t.attrs);
            const scriptTagMeta = !doc.host ? freezeScriptTagMeta(t.attrs, isMod) : null;
            const integAttr = t.attrs.find(a => a.name === 'integrity');
            const corsAttr = t.attrs.find(a => a.name === 'crossorigin');
            const asyncAttr = t.attrs.find(a => a.name === 'async');
            const deferAttr = t.attrs.find(a => a.name === 'defer');
            const scriptSite = {
              file: filename,
              pos: siteTok.start || 0,
              endPos: siteTok.end || siteTok.start || 0,
              line: linesBeforeTag + 1,
              col: 0,
            };
            // Relative URLs resolve against the document's <base href>.
            const target = scriptUrlWithBase(filename, doc.baseHref, srcAttr.value);
            const resolved = target.file !== null
              ? resolveLocalScriptPath(target.file, srcAttr.value, files)
              : null;
            if (resolved) {
              if (scriptTagMeta) {
                recordScriptTagMeta(htmlDomIndex, resolved, scriptTagMeta);
                recordScriptTagMeta(docDomIndex, resolved, scriptTagMeta);
              }
              if (htmlResources) {
                htmlResources.scripts.push({
                  url: srcAttr.value,
                  resolvedUrl: null,
                  resolvedPath: resolved,
                  fromFile: filename,
                  kind: 'html-script',
                  isModule: isMod,
                  integrity: integAttr ? String(integAttr.value || '') : null,
                  crossorigin: corsAttr ? String(corsAttr.value || '') : null,
                  async: !!asyncAttr,
                  defer: !!deferAttr,
                  status: 'local',
                  error: null,
                  site: scriptSite,
                });
              }
              if (isMod) {
                if (!modGroup.includes(resolved)) modGroup.push(resolved);
              } else if (!group.includes(resolved)) {
                group.push(resolved);
              }
            } else {
              const scriptRecordIdx = htmlResources ? htmlResources.scripts.length : -1;
              if (htmlResources) htmlResources.scripts.push(null);
              const pendingIdx = pendingExternalScripts.length;
              pendingExternalScripts.push({
                filename,
                targetUrl: target.url,
                srcValue: srcAttr.value,
                isMod,
                scriptTagMeta,
                integrity: integAttr ? String(integAttr.value || '') : null,
                crossorigin: corsAttr ? String(corsAttr.value || '') : null,
                async: !!asyncAttr,
                defer: !!deferAttr,
                scriptSite,
                scriptRecordIdx,
              });
              if (isMod) {
                modGroup.push({ pendingExtIdx: pendingIdx });
              } else {
                group.push({ pendingExtIdx: pendingIdx });
              }
            }
          }
          continue;
        }
        const typeAttr = t.attrs.find(a => a.name === 'type');
        const isImportMap = !t.ns && typeAttr && String(typeAttr.value || '').trim().toLowerCase() === 'importmap';
        if (t.type !== 'start' || (!isImportMap && !isExecutableScriptAttrs(t.attrs))) continue;
        // Collect the script's text.
        let body = '';
        let bodyStart = -1;
        let j = i + 1;
        if (t.ns === 'svg') {
          // In foreign content the text is ordinary (entity-decoded)
          // text and CDATA sections, up to the next tag.
          for (; j < dtoks.length; j++) {
            const kind = dtoks[j].type;
            if (kind === 'text' || kind === 'cdata') {
              if (bodyStart < 0) bodyStart = dtoks[j].start;
              body += dtoks[j].value;
            } else if (kind !== 'comment' && kind !== 'ignored') {
              break;
            }
          }
          doc.at = j;
        } else {
          for (; j < dtoks.length; j++) {
            if (dtoks[j].type === 'end' && dtoks[j].tagName === 'script') break;
            if (dtoks[j].type === 'text') {
              if (bodyStart < 0) bodyStart = dtoks[j].start;
              body += dtoks[j].value;
            }
          }
          doc.at = j + 1;
        }
        if (isImportMap) {
          if (body.trim().length > 0) {
            const parsed = parseJsonSafe(body);
            if (parsed.ok && parsed.value && typeof parsed.value === 'object' && !Array.isArray(parsed.value)) {
              if (mergeImportMapInto(parsed.value, filename, doc.baseHref, importMapImports, importMapScopes)) {
                hasImportMap = true;
              }
              if (mergeImportMapInto(parsed.value, filename, doc.baseHref, docImImports, docImScopes)) {
                docHasIm = true;
              }
            }
          }
          continue;
        }
        if (bodyStart >= 0 && (doc.host ? body.trim().length > 0 : body.length > 0)) {
          const linesBeforeBody = doc.host ? linesBeforeTag : (htmlPosToLineCol(htmlLineStarts, bodyStart).line - 1);
          const colBeforeBody = doc.host
            ? 0
            : (bodyStart - (bodyStart > 0 ? (htmlSource.lastIndexOf('\n', bodyStart - 1) + 1) : 0));
          const aligned = '\n'.repeat(linesBeforeBody) + (colBeforeBody > 0 ? ' '.repeat(colBeforeBody) : '') + body;
          const synth = base + (doc.host ? '.inline.srcdoc.' : '.inline.') + idx + '.js';
          idx++;
          extracted[synth] = aligned;
          inlineOrigin[synth] = filename;
          const isMod = isModuleScriptAttrs(t.attrs);
          if (!doc.host) {
            const inlineMeta = freezeScriptTagMeta(t.attrs, isMod);
            recordScriptTagMeta(htmlDomIndex, synth, inlineMeta);
            recordScriptTagMeta(docDomIndex, synth, inlineMeta);
          }
          if (isMod) inlineModuleFiles.add(synth);
          if (doc.host || !isMod) {
            group.push(synth);
          } else {
            modGroup.push(synth);
          }
        }
        continue;
      }
      // Extract inline `on*` event handlers and `javascript:` URLs on elements
      // so XSS in HTML attributes is traced alongside `<script>` blocks.
      let nested = null;
      for (const attr of t.attrs) {
        // `ignored`: an attribute of a repeated <html>/<body> tag that the
        // element already had.
        if (!attr || !attr.name || !attr.value || attr.ignored) continue;
        const aname = attr.name;
        if (/^on[a-z0-9_]+$/.test(aname)) {
          const code = attr.value.trim();
          if (!code) continue;
          const evName = aname.slice(2);
          const wrapped = '\n'.repeat(linesBeforeTag) +
            inlineHandlerSource(t.tagName, t.attrs, evName, code);
          const synth = base + '.inline.handler.' + hIdx + '.js';
          hIdx++;
          extracted[synth] = wrapped;
          inlineOrigin[synth] = filename;
          handlerSynths.push(synth);
        } else if (aname === 'srcdoc' && t.tagName === 'iframe' && !t.ns) {
          // A document seen before inside the same outer srcdoc is not
          // walked again.
          const seen = doc.seen || new Set();
          if (!seen.has(attr.value)) {
            seen.add(attr.value);
            nested = {
              toks: HTML.tokenize(attr.value, { context: '#document' }),
              at: 0, host: siteTok, seen, baseHref: doc.baseHref,
            };
          }
        } else {
          for (const url of scriptUrlCandidates(t, aname, attr.value)) {
            const urlBody = HTML.javascriptUrlBody(url);
            if (urlBody === null) continue;
            const code = urlBody.trim();
            if (!code) continue;
            const wrapped = '\n'.repeat(linesBeforeTag) +
              '(function() { ' + code + '\n})();';
            const synth = base + '.inline.handler.' + hIdx + '.js';
            hIdx++;
            extracted[synth] = wrapped;
            inlineOrigin[synth] = filename;
            handlerSynths.push(synth);
          }
        }
      }
      if (nested !== null) docStack.push(nested);
    }
    // Append inline handlers AFTER `<script>` tags so handlers can invoke
    // functions declared later in the same HTML document.
    for (const hs of handlerSynths) group.push(hs);
    if (group.length > 0) htmlScriptGroups[filename] = group;
    if (modGroup.length > 0) htmlModuleGroups[filename] = modGroup;
    if (docHasIm) htmlImportMapsByFile[filename] = freezeImportMap(docImImports, docImScopes);
  }

  for (const k of Object.keys(files)) {
    if (/\.html?$/i.test(k)) delete extracted[k];
  }
  const importMap = hasImportMap ? freezeImportMap(importMapImports, importMapScopes) : null;

  return {
    workingFiles: extracted,
    jsonFiles,
    hasJsonFiles,
    inlineOrigin,
    inlineModuleFiles,
    htmlScriptGroups,
    htmlModuleGroups,
    htmlImportMapsByFile,
    importMap,
    pendingExternalScripts,
    pendingExternalStylesheets,
  };
}

function finalizeHtmlScriptGroups(htmlScriptGroups, resolvedByPendingIdx) {
  for (const htmlFile of Object.keys(htmlScriptGroups)) {
    const raw = htmlScriptGroups[htmlFile];
    const clean = [];
    for (let i = 0; i < raw.length; i++) {
      const entry = raw[i];
      let resolved = null;
      if (typeof entry === 'string') {
        resolved = entry;
      } else if (entry && typeof entry === 'object' && typeof entry.pendingExtIdx === 'number') {
        resolved = resolvedByPendingIdx ? (resolvedByPendingIdx.get(entry.pendingExtIdx) || null) : null;
      }
      if (resolved && !clean.includes(resolved)) clean.push(resolved);
    }
    if (clean.length > 0) htmlScriptGroups[htmlFile] = clean;
    else delete htmlScriptGroups[htmlFile];
  }
}

function buildSourceUnits(walkUnits, workingFiles, inlineOrigin, inlineModuleFiles, fetchedExternalMeta, options) {
  const seenUnitIds = new Set();
  const sourceUnits = [];
  const explicitModule = !!(options && options.sourceType === 'module');
  for (let ui = 0; ui < walkUnits.length; ui++) {
    const wu = walkUnits[ui];
    const keys = Array.isArray(wu.order) && wu.order.length > 0 ? wu.order : [wu.name];
    for (let ki = 0; ki < keys.length; ki++) {
      const id = keys[ki];
      if (!id || seenUnitIds.has(id)) continue;
      const src = workingFiles[id];
      if (typeof src !== 'string') continue;
      seenUnitIds.add(id);
      const origin = inlineOrigin[id] || null;
      const isInline = origin !== null;
      const isHandler = isInline && /\.inline\.handler\.\d+\.js$/.test(id);
      const extMeta = fetchedExternalMeta ? (fetchedExternalMeta.get(id) || null) : null;
      const isExternal = extMeta !== null || /^https?:\/\//i.test(id);
      const isModule = !!(
        explicitModule ||
        wu.isEsModuleGroup ||
        inlineModuleFiles.has(id) ||
        (extMeta && extMeta.isModule) ||
        /\.mjs$/i.test(id)
      );
      sourceUnits.push(Object.freeze({
        id,
        file: origin || id,
        source: src,
        isModule,
        isInline,
        isHandler,
        isExternal,
      }));
    }
  }
  return Object.freeze(sourceUnits);
}

// Synchronous single-source-of-truth unit extractor shared by `ast.*` multi-file
// queries and any caller that needs the exact same HTML script extraction,
// non-JS filtering, and ES-module grouping as `analyze()` without running the
// abstract interpreter or network fetches. When given an existing `Trace`,
// returns `trace.units` directly (including already-fetched external scripts).
function prepareSyncUnits(inputOrTrace, options) {
  if (inputOrTrace && typeof inputOrTrace === 'object' &&
      inputOrTrace.schemaVersion === '2' && Array.isArray(inputOrTrace.units)) {
    return inputOrTrace.units;
  }
  const opts = options || {};
  const files = normalizeInputFiles(inputOrTrace, opts);
  const local = extractLocalSources(files, opts, null, null, null);
  finalizeHtmlScriptGroups(local.htmlScriptGroups, null);
  finalizeHtmlScriptGroups(local.htmlModuleGroups, null);
  const syncScanCache = new Map();
  const walkUnits = buildWalkUnits(
    local.workingFiles,
    local.htmlScriptGroups,
    opts,
    local.importMap,
    local.hasJsonFiles ? local.jsonFiles : null,
    null,
    local.htmlModuleGroups,
    null,
    local.htmlImportMapsByFile,
    null,
    syncScanCache
  );
  return buildSourceUnits(
    walkUnits, local.workingFiles, local.inlineOrigin, local.inlineModuleFiles, null, opts
  );
}

async function prepareAnalysis(files, options, trace, assumptions, externalCache, profiler, activeTypeDB) {
  const externalLoader = createExternalLoader(options, externalCache, profiler);
  const moduleScanQueue = [];
  const scannedModuleFiles = new Set();

  const htmlDomIndex = createEmptyHtmlDomIndex();
  const htmlDomIndicesByFile = Object.create(null);

  const local = extractLocalSources(files, options, trace.htmlResources, htmlDomIndex, htmlDomIndicesByFile);
  const {
    workingFiles,
    jsonFiles,
    inlineOrigin,
    inlineModuleFiles,
    htmlScriptGroups,
    htmlModuleGroups,
    htmlImportMapsByFile,
    importMap,
    pendingExternalScripts,
    pendingExternalStylesheets,
  } = local;

  const resolvedByPendingIdx = new Map();
  const hasExtStylesheets = !!(trace.htmlResources && pendingExternalStylesheets.length > 0);
  const [scriptOutcomes, styleOutcomes] = await Promise.all([
    pendingExternalScripts.length > 0
      ? Promise.all(pendingExternalScripts.map((p) =>
        externalLoader.resolveAndLoad(p.targetUrl, {
          fromFile: p.filename,
          kind: 'html-script',
          isModule: p.isMod,
          integrity: p.integrity,
          crossorigin: p.crossorigin,
        })
      ))
      : Promise.resolve([]),
    hasExtStylesheets
      ? Promise.all(pendingExternalStylesheets.map((p) =>
        externalLoader.resolveAndLoad(p.targetUrl, {
          fromFile: p.filename,
          kind: 'html-stylesheet',
          isModule: false,
        })
      ))
      : Promise.resolve([]),
  ]);
  for (let pi = 0; pi < pendingExternalScripts.length; pi++) {
    const p = pendingExternalScripts[pi];
    const outcome = scriptOutcomes[pi];
    if (outcome.status === 'fetched' && typeof outcome.source === 'string') {
      const fetchedKey = outcome.resolvedUrl || p.srcValue;
      workingFiles[fetchedKey] = outcome.source;
      if (!(fetchedKey in files)) files[fetchedKey] = outcome.source;
      if (p.scriptTagMeta) {
        recordScriptTagMeta(htmlDomIndex, fetchedKey, p.scriptTagMeta);
        recordScriptTagMeta(htmlDomIndicesByFile[p.filename], fetchedKey, p.scriptTagMeta);
      }
      if (p.scriptRecordIdx >= 0) {
        trace.htmlResources.scripts[p.scriptRecordIdx] = {
          url: p.srcValue,
          resolvedUrl: outcome.resolvedUrl,
          resolvedPath: fetchedKey,
          fromFile: p.filename,
          kind: 'html-script',
          isModule: p.isMod,
          integrity: p.integrity,
          crossorigin: p.crossorigin,
          async: p.async,
          defer: p.defer,
          status: 'fetched',
          error: null,
          site: p.scriptSite,
        };
      }
      resolvedByPendingIdx.set(pi, fetchedKey);
      if (p.isMod) {
        moduleScanQueue.push(fetchedKey);
      }
    } else {
      if (p.scriptRecordIdx >= 0) {
        trace.htmlResources.scripts[p.scriptRecordIdx] = {
          url: p.srcValue,
          resolvedUrl: outcome.resolvedUrl,
          resolvedPath: null,
          fromFile: p.filename,
          kind: 'html-script',
          isModule: p.isMod,
          integrity: p.integrity,
          crossorigin: p.crossorigin,
          async: p.async,
          defer: p.defer,
          status: outcome.status,
          error: outcome.error || null,
          site: p.scriptSite,
        };
      }
      assumptions.raise(
        REASONS.EXTERNAL_MODULE,
        'external script `' + p.srcValue + '` was not analyzed' +
          (outcome.error ? ' (' + outcome.error + ')' : ' (pass fetchExternal: true or loadExternal to analyze)'),
        p.scriptSite
      );
    }
  }
  finalizeHtmlScriptGroups(htmlScriptGroups, resolvedByPendingIdx);
  finalizeHtmlScriptGroups(htmlModuleGroups, resolvedByPendingIdx);

  // Fetch opt-in external `<link rel="stylesheet">` resources and transitive
  // CSS `@import` rules so CSP derivation sees `data:` images, `@font-face`
  // font origins, background `url(...)` origins, and imported stylesheets with
  // exact stylesheet-relative URL resolution. Missing stylesheets never raise
  // JS `EXTERNAL_MODULE` soundness assumptions.
  if (trace.htmlResources) {
    const seenCssUrls = new Set();
    let cssImportWave = [];
    for (let ci = 0; ci < trace.htmlResources.cssTexts.length; ci++) {
      const entry = trace.htmlResources.cssTexts[ci];
      if (!entry || entry.source === 'html-inline-style' || !entry.css) continue;
      cssImportWave.push({
        css: entry.css,
        fromFile: (entry.site && entry.site.file) || '',
        site: entry.site || null,
      });
    }
    if (hasExtStylesheets) {
      for (let pi = 0; pi < pendingExternalStylesheets.length; pi++) {
        const p = pendingExternalStylesheets[pi];
        const outcome = styleOutcomes[pi];
        const resolvedUrl = (outcome && outcome.resolvedUrl) || null;
        if (outcome && outcome.status === 'fetched' && typeof outcome.source === 'string') {
          const cssKey = resolvedUrl || p.targetUrl || p.hrefValue;
          trace.htmlResources.stylesheets[p.cssRecordIdx] = {
            url: p.hrefValue,
            resolvedUrl,
            resolvedPath: null,
            fromFile: p.filename,
            kind: 'html-stylesheet',
            status: 'fetched',
            error: null,
            site: p.cssSite,
          };
          if (!seenCssUrls.has(cssKey)) {
            seenCssUrls.add(cssKey);
            trace.htmlResources.cssTexts.push({
              css: outcome.source,
              site: p.cssSite,
              source: 'external-css',
              baseUrl: resolvedUrl || p.targetUrl,
            });
            cssImportWave.push({
              css: outcome.source,
              fromFile: resolvedUrl || p.targetUrl || p.filename,
              site: p.cssSite,
            });
          }
        } else {
          trace.htmlResources.stylesheets[p.cssRecordIdx] = {
            url: p.hrefValue,
            resolvedUrl,
            resolvedPath: null,
            fromFile: p.filename,
            kind: 'html-stylesheet',
            status: (outcome && outcome.status) || 'external',
            error: (outcome && outcome.error) || null,
            site: p.cssSite,
          };
        }
      }
    }
    if (externalLoader.enabled) {
      while (cssImportWave.length > 0) {
        const curWave = cssImportWave;
        cssImportWave = [];
        const pendingCssLoads = [];
        for (let qi = 0; qi < curWave.length; qi++) {
          const cur = curWave[qi];
          const imports = extractCssImports(cur.css);
          for (let ii = 0; ii < imports.length; ii++) {
            const impUrl = imports[ii];
            if (!impUrl) continue;
            if (cur.fromFile && !/^https?:\/\//i.test(cur.fromFile) &&
                resolveLocalScriptPath(cur.fromFile, impUrl, files)) {
              continue;
            }
            const preKey = cur.fromFile + '\0' + impUrl;
            if (seenCssUrls.has(preKey)) continue;
            seenCssUrls.add(preKey);
            pendingCssLoads.push({ cur, impUrl });
          }
        }
        if (pendingCssLoads.length === 0) break;
        const cssWaveOutcomes = await Promise.all(pendingCssLoads.map(({ cur, impUrl }) =>
          externalLoader.resolveAndLoad(impUrl, {
            fromFile: cur.fromFile,
            kind: 'css-import',
            isModule: false,
          })
        ));
        for (let li = 0; li < pendingCssLoads.length; li++) {
          const { cur, impUrl } = pendingCssLoads[li];
          const outcome = cssWaveOutcomes[li];
          const resolvedUrl = (outcome && outcome.resolvedUrl) || null;
          if (outcome && outcome.status === 'fetched' && typeof outcome.source === 'string') {
            const cssKey = resolvedUrl || impUrl;
            trace.htmlResources.stylesheets.push({
              url: impUrl,
              resolvedUrl,
              resolvedPath: null,
              fromFile: cur.fromFile,
              kind: 'css-import',
              status: 'fetched',
              error: null,
              site: cur.site,
            });
            if (!seenCssUrls.has(cssKey)) {
              seenCssUrls.add(cssKey);
              trace.htmlResources.cssTexts.push({
                css: outcome.source,
                site: cur.site,
                source: 'css-import',
                baseUrl: resolvedUrl || impUrl,
              });
              cssImportWave.push({
                css: outcome.source,
                fromFile: resolvedUrl || impUrl,
                site: cur.site,
              });
            }
          } else if (outcome && outcome.status !== 'external') {
            trace.htmlResources.stylesheets.push({
              url: impUrl,
              resolvedUrl,
              resolvedPath: null,
              fromFile: cur.fromFile,
              kind: 'css-import',
              status: outcome.status,
              error: outcome.error || null,
              site: cur.site,
            });
          }
        }
      }
    }
  }

  // Resolve static ES `import` / `export ... from` and (in `platform: 'node'`)
  // CommonJS `require('...')` specifiers that are not in `workingFiles` or
  // `jsonFiles` (including in-memory `node_modules/`). When `fetchExternal` or
  // `loadExternal` is enabled, newly loaded JS libraries are queued in BFS
  // frontier waves and fetched concurrently via `Promise.all` (applied in
  // deterministic discovery order) so transitive imports/requires are traced
  // without serializing network round-trips (cycles terminate via `scannedModuleFiles`).
  const isNodePlatform = !!(options && options.platform === 'node');
  const explicitModule = !!(options && options.sourceType === 'module');
  const knownModuleFiles = new Set(inlineModuleFiles);
  for (const hf of Object.keys(htmlModuleGroups)) {
    const grp = htmlModuleGroups[hf];
    if (Array.isArray(grp)) {
      for (let gi = 0; gi < grp.length; gi++) {
        if (typeof grp[gi] === 'string') knownModuleFiles.add(grp[gi]);
      }
    }
  }
  const moduleScanCache = new Map();
  const resolvedSpecifiers = new Map();
  let hasJsonFiles = !!local.hasJsonFiles;
  const externalImportSites = new Set();
  const perDocImportMaps = [];
  for (const hf of Object.keys(htmlImportMapsByFile)) {
    perDocImportMaps.push(htmlImportMapsByFile[hf]);
  }
  const hasMultipleDocImportMaps = perDocImportMaps.length > 1;
  for (const fn of Object.keys(workingFiles)) {
    moduleScanQueue.push(fn);
  }
  while (moduleScanQueue.length > 0) {
    const waveFiles = moduleScanQueue.splice(0, moduleScanQueue.length);
    const pendingModuleLoads = [];
    for (let wi = 0; wi < waveFiles.length; wi++) {
      const fn = waveFiles[wi];
      if (scannedModuleFiles.has(fn)) continue;
      scannedModuleFiles.add(fn);
      const src = workingFiles[fn];
      if (!src) continue;
      const hasEsKw = src.indexOf('import') >= 0 || src.indexOf('export') >= 0;
      const hasReqKw = isNodePlatform && src.indexOf('require') >= 0;
      if (!hasEsKw && !hasReqKw) continue;
      const isModHint = explicitModule || knownModuleFiles.has(fn) || /\.mjs$/i.test(fn);
      const foundSpecs = scanStaticModuleSpecifiers(src, fn, {
        includeRequire: isNodePlatform,
        scanCache: moduleScanCache,
        sourceTypeHint: isModHint ? 'module' : 'script',
      });
      for (let si = 0; si < foundSpecs.length; si++) {
        const { spec, pos: impPos, endPos: impEndPos, isDynamic, isRequire } = foundSpecs[si];
        if (!spec || isDynamic) continue;
        if (activeTypeDB && lookupModule(activeTypeDB, spec)) continue;
        const resolveOpts = {
          nodeModules: isNodePlatform,
          jsonFiles: hasJsonFiles ? jsonFiles : null,
          resolvedSpecifiers,
          condition: isRequire ? 'require' : 'import',
        };
        const candidateMaps = (!isRequire && hasMultipleDocImportMaps)
          ? (inlineOrigin[fn] && htmlImportMapsByFile[inlineOrigin[fn]]
              ? [htmlImportMapsByFile[inlineOrigin[fn]]]
              : perDocImportMaps)
          : [importMap];
        const seenMapped = new Set();
        for (let cmi = 0; cmi < candidateMaps.length; cmi++) {
          const curIm = candidateMaps[cmi];
          if (resolveRelativeModulePath(fn, spec, workingFiles, curIm, resolveOpts)) continue;
          if (isRequire && hasJsonFiles &&
              resolveRelativeModulePath(fn, spec, jsonFiles, curIm, Object.assign({ allowJson: true }, resolveOpts))) {
            continue;
          }
          const mappedSpec = (!isRequire && curIm) ? applyImportMap(fn, spec, curIm) : spec;
          if (seenMapped.has(mappedSpec)) continue;
          seenMapped.add(mappedSpec);
          const impSite = remapLocation({
            file: fn,
            pos: impPos,
            endPos: impEndPos,
            line: countNewlines(src, 0, impPos) + 1,
            col: 0,
          }, inlineOrigin);
          const loadKind = isRequire ? 'cjs-require' : 'es-import';
          pendingModuleLoads.push({
            fn,
            spec,
            mappedSpec,
            impPos,
            impSite,
            isRequire,
            loadKind,
            curIm,
          });
        }
      }
    }
    if (pendingModuleLoads.length === 0) continue;
    const waveOutcomes = await Promise.all(pendingModuleLoads.map((req) =>
      externalLoader.resolveAndLoad(req.mappedSpec, {
        fromFile: req.fn,
        kind: req.loadKind,
        isModule: !req.isRequire,
      })
    ));
    for (let li = 0; li < pendingModuleLoads.length; li++) {
      const req = pendingModuleLoads[li];
      const { fn, spec, mappedSpec, impPos, impSite, isRequire, loadKind, curIm } = req;
      const resolveOptsNow = {
        nodeModules: isNodePlatform,
        jsonFiles: hasJsonFiles ? jsonFiles : null,
        resolvedSpecifiers,
        condition: isRequire ? 'require' : 'import',
      };
      // If an earlier item in this same wave already materialized this target
      // into `workingFiles` / `jsonFiles`, match sequential behavior exactly.
      if (resolveRelativeModulePath(fn, spec, workingFiles, curIm, resolveOptsNow)) continue;
      if (isRequire && hasJsonFiles &&
          resolveRelativeModulePath(fn, spec, jsonFiles, curIm, Object.assign({ allowJson: true }, resolveOptsNow))) {
        continue;
      }
      const outcome = waveOutcomes[li];
      if (outcome.status === 'fetched' && typeof outcome.source === 'string') {
        const fetchedKey = outcome.resolvedUrl || mappedSpec;
        if (mappedSpec !== spec) {
          resolvedSpecifiers.set(fn + '\0' + mappedSpec, fetchedKey);
          if (!hasMultipleDocImportMaps) resolvedSpecifiers.set(fn + '\0' + spec, fetchedKey);
        } else {
          resolvedSpecifiers.set(fn + '\0' + spec, fetchedKey);
        }
        if (isNodePlatform && /\.json$/i.test(fetchedKey)) {
          jsonFiles[fetchedKey] = outcome.source;
          hasJsonFiles = true;
        } else {
          if (!(fetchedKey in files)) files[fetchedKey] = outcome.source;
          if (!isRequire) knownModuleFiles.add(fetchedKey);
          if (!(fetchedKey in workingFiles)) {
            workingFiles[fetchedKey] = outcome.source;
            moduleScanQueue.push(fetchedKey);
          }
        }
        trace.htmlResources.scripts.push({
          url: spec,
          resolvedUrl: outcome.resolvedUrl,
          resolvedPath: fetchedKey,
          fromFile: impSite.file,
          kind: loadKind,
          isModule: !isRequire,
          integrity: null,
          crossorigin: null,
          async: false,
          defer: false,
          status: 'fetched',
          error: null,
          site: impSite,
        });
      } else {
        trace.htmlResources.scripts.push({
          url: spec,
          resolvedUrl: outcome.resolvedUrl,
          resolvedPath: null,
          fromFile: impSite.file,
          kind: loadKind,
          isModule: !isRequire,
          integrity: null,
          crossorigin: null,
          async: false,
          defer: false,
          status: outcome.status,
          error: outcome.error || null,
          site: impSite,
        });
        if (!isRequire) {
          externalImportSites.add(fn + ':' + impPos);
          assumptions.raise(
            REASONS.EXTERNAL_MODULE,
            'external ES module `' + spec + '` was not analyzed' +
              (outcome.error ? ' (' + outcome.error + ')' : ' (pass fetchExternal: true or loadExternal to analyze)'),
            impSite
          );
        } else if (outcome.status === 'fetch-failed') {
          assumptions.raise(
            REASONS.EXTERNAL_MODULE,
            'external CommonJS module `' + spec + '` failed to load (' + (outcome.error || 'unknown error') + ')',
            impSite
          );
        }
      }
    }
  }

  const frozenJsonFiles = hasJsonFiles ? Object.freeze(jsonFiles) : null;
  if (trace.htmlResources && Array.isArray(trace.htmlResources.scripts)) {
    for (const sc of trace.htmlResources.scripts) {
      if (!sc || !sc.status) continue;
      const docDom = sc.fromFile ? htmlDomIndicesByFile[sc.fromFile] : null;
      if (sc.status === 'fetched' || sc.status === 'local') {
        if (sc.resolvedPath) {
          htmlDomIndex.loadedScriptFiles.add(sc.resolvedPath);
          if (docDom) docDom.loadedScriptFiles.add(sc.resolvedPath);
        }
      } else {
        htmlDomIndex.hasUnloadedExternalScripts = true;
        if (docDom) docDom.hasUnloadedExternalScripts = true;
      }
    }
  }
  const walkUnits = buildWalkUnits(
    workingFiles,
    htmlScriptGroups,
    options,
    importMap,
    frozenJsonFiles,
    resolvedSpecifiers,
    htmlModuleGroups,
    htmlDomIndicesByFile,
    htmlImportMapsByFile,
    htmlDomIndex,
    moduleScanCache
  );

  // Build normalized analyzed JS unit descriptors once on `trace.units` so
  // core queries (`query.deadCode`, `ast.*`) and consumers never re-tokenize
  // HTML or re-merge local + fetched external sources.
  const fetchedExternalMeta = new Map();
  if (trace.htmlResources && Array.isArray(trace.htmlResources.scripts)) {
    for (const sc of trace.htmlResources.scripts) {
      if (sc && sc.status === 'fetched' && sc.resolvedPath) {
        fetchedExternalMeta.set(sc.resolvedPath, { isModule: !!sc.isModule });
      }
    }
  }
  trace.units = buildSourceUnits(
    walkUnits, workingFiles, inlineOrigin, inlineModuleFiles, fetchedExternalMeta, options
  );

  return {
    workingFiles,
    jsonFiles: frozenJsonFiles,
    resolvedSpecifiers: resolvedSpecifiers.size > 0 ? resolvedSpecifiers : null,
    inlineOrigin,
    htmlDomIndex,
    externalImportSites,
    walkUnits,
    importMap,
    moduleScanCache,
    parsedAstCache: moduleScanCache._parsedAsts || null,
  };
}

module.exports = {
  remapLocation,
  remapHandlerContext,
  remapFlowLocations,
  remapLocationField,
  collectHtmlResources,
  extractStaticModuleDeps,
  scanModuleSpecifiers: scanStaticModuleSpecifiers,
  resolveModulePath: resolveRelativeModulePath,
  isExecutableScriptAttrs,
  isModuleScriptAttrs,
  JS_SCRIPT_MIME_TYPES,
  normalizeInputFiles,
  prepareSyncUnits,
  prepareAnalysis,
};

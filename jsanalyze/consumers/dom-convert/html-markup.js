// dom-convert/html-markup.js — HTML-side CSP conversion (inline script/style
// extraction, inline event handler externalization, javascript: URL rewriting,
// CSS style declaration parsing, and page element-id collection).
//
// Strictly iterative, public ../../src/index.js + sibling ./runtime-helpers.js only.

'use strict';

const { html, ast: AST, parse } = require('../../src/index.js');
const {
  SVG_NS,
  MATHML_NS,
  lineStartsOf,
  isUrlAttr,
  isEventAttr,
  jsSingleQuote,
  isDangerousStaticUrl,
  isDangerousStaticAttrUrl,
  classifyHandlerBody,
} = require('./runtime-helpers.js');

// --- CSS declaration parser ---------------------------------------------
//
// Port of the legacy `parseStyleDecls`. Splits a style
// attribute value like `color: red; background: url(a.png);
// margin: 0 !important` into
// `[{prop, value, important}, …]`, respecting quoted strings,
// CSS comments, and parenthesised function calls.
function parseStyleDecls(styleVal) {
  const parts = [];
  let depth = 0, cur = '', quote = '';
  for (let i = 0; i < styleVal.length; i++) {
    const c = styleVal[i];
    if (quote) {
      cur += c;
      if (c === '\\' && i + 1 < styleVal.length) {
        i++;
        cur += styleVal[i];
      } else if (c === quote) {
        quote = '';
      }
      continue;
    }
    if (c === '/' && styleVal[i + 1] === '*') {
      i += 2;
      while (i < styleVal.length && !(styleVal[i] === '*' && styleVal[i + 1] === '/')) i++;
      if (i < styleVal.length) i++;
      cur += ' ';
      continue;
    }
    if (c === '"' || c === "'") {
      quote = c;
      cur += c;
      continue;
    }
    if (c === '(') depth++;
    else if (c === ')' && depth > 0) depth--;
    if (c === ';' && depth === 0) {
      if (cur.trim()) parts.push(cur.trim());
      cur = '';
    } else {
      cur += c;
    }
  }
  if (cur.trim()) parts.push(cur.trim());

  const result = [];
  for (const d of parts) {
    const colon = d.indexOf(':');
    if (colon < 0) continue;
    const rawProp = d.slice(0, colon).trim();
    if (!rawProp) continue;
    const prop = rawProp.startsWith('--') ? rawProp : rawProp.toLowerCase();
    let val = d.slice(colon + 1).trim();
    let important = false;
    const impMatch = /!\s*important\s*$/i.exec(val);
    if (impMatch) {
      val = val.slice(0, impMatch.index).trim();
      important = true;
    }
    result.push({ prop, value: val, important });
  }
  return result;
}

// --- Filename & relative-path derivation --------------------------------

function dirOf(filePath) {
  const normalized = String(filePath || '').replace(/\\/g, '/');
  const slashIdx = normalized.lastIndexOf('/');
  return slashIdx >= 0 ? normalized.slice(0, slashIdx + 1) : '';
}

function baseNameOf(pagePath) {
  let b = String(pagePath || '').replace(/\\/g, '/');
  const slashIdx = b.lastIndexOf('/');
  if (slashIdx >= 0) b = b.slice(slashIdx + 1);
  const dotIdx = b.lastIndexOf('.');
  if (dotIdx >= 0) b = b.slice(0, dotIdx);
  return b;
}

function resolveRelativePath(baseDir, ref) {
  if (!ref) return null;
  const cleaned = String(ref).trim().split('#')[0].split('?')[0];
  if (!cleaned) return null;
  // External / non-project URLs stay untouched.
  if (/^[a-z][a-z0-9+.-]*:/i.test(cleaned) || cleaned.startsWith('//')) return null;
  const combined = cleaned.startsWith('/')
    ? cleaned.slice(1)
    : (baseDir + cleaned);
  const segs = combined.split('/');
  const out = [];
  for (const seg of segs) {
    if (!seg || seg === '.') continue;
    if (seg === '..') {
      if (out.length > 0) out.pop();
    } else {
      out.push(seg);
    }
  }
  return out.join('/');
}

// --- HTML-side conversion -----------------------------------------------
//
// convertHtmlMarkup(htmlContent, pagePath, reservedIdents?) →
//   { html, handlers, extractedScripts, extractedStyles }
//
// Walks the HTML token stream and applies every HTML-side rewrite:
//   * inline JS <script> (preserving non-JS data/importmap script types)
//   * inline <style>
//   * inline on* handlers, style attrs, and javascript: href/action/src/data
// Escapes all interpolated identifiers/properties so generated handler JS
// is immune to string-breakout code injection, and scopes generated output
// filenames to `pagePath`'s directory to avoid subdirectory collisions.
function convertHtmlMarkup(htmlContent, pagePath, reservedIdents, usedPaths, preTokens, parseFileOnce) {
  const pageDir = dirOf(pagePath || 'page.html');
  const baseName = baseNameOf(pagePath || 'page.html');

  const allocName = (prefix, ext, counter) => {
    for (;;) {
      const idx = counter.n++;
      const rel = idx === 0 ? (prefix + ext) : (prefix + '.' + idx + ext);
      const full = pageDir + rel;
      if (!usedPaths || !usedPaths.has(full)) {
        if (usedPaths) usedPaths.add(full);
        return { rel, full };
      }
    }
  };
  const peekName = (prefix, ext) => {
    for (let idx = 0; ; idx++) {
      const rel = idx === 0 ? (prefix + ext) : (prefix + '.' + idx + ext);
      const full = pageDir + rel;
      if (!usedPaths || !usedPaths.has(full)) return { rel, full };
    }
  };

  const tokens = Array.isArray(preTokens) ? preTokens : html.tokenize(htmlContent);
  // HTML5 §4.2.3: the first live `<base href="...">` outside `<template>` and
  // foreign namespaces sets the document base URL for all relative URLs.
  let baseHrefMode = 'none'; // 'none' | 'same-origin' | 'external'
  let baseHrefTok = null;
  let baseHrefDir = pageDir;
  for (let bi = 0; bi < tokens.length; bi++) {
    const bt = tokens[bi];
    if (!bt || (bt.type !== 'start' && bt.type !== 'self')) continue;
    if (bt.inert || bt.ignored || bt.ns || bt.tagName !== 'base') continue;
    const hrefAttr = Array.isArray(bt.attrs) ? bt.attrs.find(a => a && a.name === 'href') : null;
    if (!hrefAttr || hrefAttr.value == null) continue;
    const rawBase = String(hrefAttr.value).trim();
    if (!rawBase) break;
    baseHrefTok = bt;
    if (/^[a-z][a-z0-9+.-]*:/i.test(rawBase) || rawBase.startsWith('//')) {
      if (/^(?:https?:|\/\/)/i.test(rawBase)) baseHrefMode = 'external';
    } else {
      const cleanedBase = rawBase.replace(/[?#].*$/, '').replace(/\\/g, '/');
      const slash = cleanedBase.lastIndexOf('/');
      const dirPart = slash >= 0 ? cleanedBase.slice(0, slash + 1) : '';
      const resolvedBaseDir = dirPart ? (resolveRelativePath(pageDir, dirPart) || '') : pageDir.replace(/\/$/, '');
      const normBaseDir = resolvedBaseDir ? (resolvedBaseDir.endsWith('/') ? resolvedBaseDir : resolvedBaseDir + '/') : '';
      baseHrefDir = normBaseDir;
      if (normBaseDir !== pageDir) baseHrefMode = 'same-origin';
    }
    break;
  }
  const assetHrefOf = (slot) => (baseHrefMode === 'same-origin' ? ('/' + slot.full) : slot.rel);

  const pageIds = collectPageElementsFromTokens(tokens, Object.create(null));
  const diagnostics = [];
  let lineStarts = null;
  const lineColOf = (offset) => {
    if (!lineStarts) lineStarts = lineStartsOf(htmlContent);
    let lo = 0;
    let hi = lineStarts.length - 1;
    while (lo < hi) {
      const mid = (lo + hi + 1) >> 1;
      if (lineStarts[mid] <= offset) lo = mid; else hi = mid - 1;
    }
    return { line: lo + 1, col: offset - lineStarts[lo] + 1 };
  };
  const report = (kind, code, tok, message, detail) => {
    const start = tok && tok.start != null ? tok.start : 0;
    const end = tok && tok.end != null ? tok.end : start;
    const lc = lineColOf(start);
    const d = {
      kind, code, file: pagePath || 'page.html', line: lc.line, col: lc.col,
      start, end, message,
    };
    if (detail) d.detail = detail;
    diagnostics.push(d);
  };
  let elemCounter = 0;
  const jsLines = [];
  let hasUserHandlerCode = false;
  let hasActiveHandlerCode = false;
  const extractedScripts = [];
  const extractedStyles = [];
  const deferredHeadLinks = [];
  const scriptCounter = { n: 0 };
  const styleCounter = { n: 0 };

  function findRawClose(startIdx, tagName) {
    for (let j = startIdx + 1; j < tokens.length; j++) {
      if (tokens[j].type === 'end' && tokens[j].tagName === tagName) return j;
    }
    return -1;
  }

  function isShadowRootTemplate(tok) {
    if (!tok || !Array.isArray(tok.attrs)) return false;
    for (const a of tok.attrs) {
      if (a && a.name === 'shadowrootmode') {
        const m = String(a.value || '').trim().toLowerCase();
        return m === 'open' || m === 'closed';
      }
    }
    return false;
  }

  // WHATWG HTML §4.2.5.3 (Shared declarative refresh steps): after optional
  // leading whitespace and a numeric delay, the URL may be separated by `;`,
  // `,`, or ASCII whitespace (e.g. `0;url=...`, `0, url=...`, `0 url=...`).
  function extractMetaRefreshUrl(content) {
    const s = String(content || '');
    const n = s.length;
    let i = 0;
    while (i < n && /[\t\n\f\r ]/.test(s[i])) i++;
    const numStart = i;
    while (i < n && s[i] >= '0' && s[i] <= '9') i++;
    if (i < n && s[i] === '.') {
      i++;
      while (i < n && s[i] >= '0' && s[i] <= '9') i++;
    }
    if (i === numStart) return null;
    const afterNum = i;
    while (i < n && /[\t\n\f\r ]/.test(s[i])) i++;
    if (i >= n) return null;
    if (s[i] === ';' || s[i] === ',') {
      i++;
      while (i < n && /[\t\n\f\r ]/.test(s[i])) i++;
    } else if (i === afterNum) {
      // No whitespace, `;`, or `,` after the delay — skip trailing garbage
      // until `;` or `,`, matching WHATWG step 11.
      while (i < n && s[i] !== ';' && s[i] !== ',') i++;
      if (i >= n) return null;
      i++;
      while (i < n && /[\t\n\f\r ]/.test(s[i])) i++;
    }
    let rest = s.slice(i).trim();
    if (!rest) return null;
    if (/^url\s*=/i.test(rest)) {
      rest = rest.replace(/^url\s*=\s*/i, '').trim();
    }
    if (rest.length >= 2 && ((rest[0] === "'" && rest[rest.length - 1] === "'") ||
        (rest[0] === '"' && rest[rest.length - 1] === '"'))) {
      rest = rest.slice(1, -1).trim();
    } else if (rest.length >= 1 && (rest[0] === "'" || rest[0] === '"')) {
      const q = rest[0];
      const end = rest.indexOf(q, 1);
      rest = (end > 0 ? rest.slice(1, end) : rest.slice(1)).trim();
    }
    return rest || null;
  }

  // First walk: extract executable inline <script> and <style> blocks
  // into external files. Non-JS script types (application/json, importmap,
  // application/ld+json, text/template, etc.) are preserved untouched.
  // Content inside inert <template> (`tok.inert`) is skipped, while live
  // Declarative Shadow DOM (`<template shadowrootmode="open"|"closed">`)
  // extracts inline scripts and styles in place so strict CSP is upheld.
  for (let ti = 0; ti < tokens.length; ti++) {
    const tok = tokens[ti];
    if (tok.type !== 'start') continue;

    const inInertTpl1 = !!tok.inert;
    const inSvg = tok.ns === 'svg';

    if (tok.tagName === 'script') {
      const hasExtRef = inSvg
        ? tok.attrs.some(a => a.name === 'href' || a.name === 'xlink:href')
        : tok.attrs.some(a => a.name === 'src');
      if (hasExtRef) continue;
      if (!html.isExecutableScriptAttrs(tok.attrs)) continue;
      const closeIdx = findRawClose(ti, 'script');
      if (closeIdx < 0) continue;
      let bodyRaw = '';
      let rawBodyStart = -1;
      for (let k = ti + 1; k < closeIdx; k++) {
        if (tokens[k].type === 'text' || tokens[k].type === 'cdata') {
          if (rawBodyStart < 0 && typeof tokens[k].start === 'number') rawBodyStart = tokens[k].start;
          bodyRaw += tokens[k].value;
        }
      }
      const body = bodyRaw.trim();
      if (inInertTpl1) {
        if (body) {
          report('unconverted', 'template-content', tok,
            'inline <script> inside <template> left unchanged');
        }
        ti = closeIdx;
        continue;
      }
      if (!body) {
        // Strip empty inline JS <script></script> (when it has no id) cleanly.
        if (!tok.attrs.some(a => a.name === 'id')) {
          for (let k = ti; k <= closeIdx; k++) {
            tokens[k] = { type: 'text', value: '', start: 0, end: 0 };
          }
        }
        ti = closeIdx;
        continue;
      }
      const alloc = allocName(baseName, '.js', scriptCounter);
      let origin = null;
      if (rawBodyStart >= 0 && !inSvg) {
        const countNl = (s, from, to) => {
          let c = 0;
          for (let i = from; i < to; i++) if (s.charCodeAt(i) === 10) c++;
          return c;
        };
        const lc = lineColOf(rawBodyStart);
        const linesBeforeBody = lc.line - 1;
        const colBeforeBody = lc.col - 1;
        const leadWs = bodyRaw.length - bodyRaw.trimStart().length;
        const leadNl = countNl(bodyRaw, 0, leadWs);
        const lastLeadNl = leadWs > 0 ? bodyRaw.lastIndexOf('\n', leadWs - 1) : -1;
        const firstLineLeadCol = leadNl > 0
          ? (leadWs - lastLeadNl - 1)
          : (colBeforeBody + leadWs);
        const bodyNl = countNl(body, 0, body.length);
        const lastBodyNl = bodyNl > 0 ? body.lastIndexOf('\n') : -1;
        const startLine = linesBeforeBody + leadNl + 1;
        const endLine = startLine + bodyNl;
        const startCol = firstLineLeadCol;
        const endCol = bodyNl > 0 ? (body.length - lastBodyNl - 1) : (firstLineLeadCol + body.length);
        origin = {
          file: pagePath || '',
          linesBeforeBody,
          colBeforeBody,
          leadWs,
          leadNl,
          firstLineLeadCol,
          startLine,
          endLine,
          startCol,
          endCol,
          posOffset: linesBeforeBody + colBeforeBody + leadWs,
          bodyLen: body.length,
        };
      }
      const scriptHref = assetHrefOf(alloc);
      extractedScripts.push({ name: alloc.full, relName: alloc.rel, content: body, origin });
      report('converted', 'inline-script', tok, 'inline <script> moved to ' + scriptHref, { file: alloc.full });
      const refAttr = inSvg ? 'href' : 'src';
      tok.attrs.push({ name: refAttr, nameRaw: refAttr, value: scriptHref, quoted: '"', boolean: false });
      for (let k = ti + 1; k < closeIdx; k++) {
        tokens[k] = { type: 'text', value: '', start: 0, end: 0 };
      }
      ti = closeIdx;
      continue;
    }

    if (tok.tagName === 'style') {
      const closeIdx = findRawClose(ti, 'style');
      if (closeIdx < 0) continue;
      let body = '';
      for (let k = ti + 1; k < closeIdx; k++) {
        if (tokens[k].type === 'text' || tokens[k].type === 'cdata') body += tokens[k].value;
      }
      body = body.trim();
      if (inInertTpl1) {
        if (body) {
          report('unconverted', 'template-content', tok,
            'inline <style> inside <template> left unchanged');
        }
        ti = closeIdx;
        continue;
      }
      if (!body) {
        // Strip empty inline <style></style> blocks cleanly so strict
        // `style-src 'self'` never encounters an inline <style> element.
        for (let k = ti; k <= closeIdx; k++) {
          tokens[k] = { type: 'text', value: '', start: 0, end: 0 };
        }
        ti = closeIdx;
        continue;
      }
      const alloc = allocName(baseName, '.css', styleCounter);
      const styleHref = assetHrefOf(alloc);
      extractedStyles.push({ name: alloc.full, relName: alloc.rel, content: body });
      report('converted', 'inline-style', tok, 'inline <style> moved to ' + styleHref, { file: alloc.full });
      const linkAttrs = [
        { name: 'rel', nameRaw: 'rel', value: 'stylesheet', quoted: '"', boolean: false },
        { name: 'href', nameRaw: 'href', value: styleHref, quoted: '"', boolean: false },
      ];
      // HTML5 §4.2.4 / §4.2.6: preserve stylesheet activation & media semantics
      // (`media`, `title`, `disabled`, `blocking`) when converting <style> → <link>.
      for (let ai = 0; ai < tok.attrs.length; ai++) {
        const a = tok.attrs[ai];
        if (!a) continue;
        if (a.name === 'media' || a.name === 'title' || a.name === 'disabled' || a.name === 'blocking') {
          linkAttrs.push(a);
        }
      }
      const linkTok = {
        type: 'self',
        tagName: 'link',
        tagRaw: 'link',
        attrs: linkAttrs,
      };
      if (inSvg) {
        // An HTML <link> inside <svg> is inert; emit it in <head> / document root instead.
        deferredHeadLinks.push(linkTok);
        for (let k = ti; k <= closeIdx; k++) {
          tokens[k] = { type: 'text', value: '', start: 0, end: 0 };
        }
      } else {
        tokens[ti] = linkTok;
        for (let k = ti + 1; k <= closeIdx; k++) {
          tokens[k] = { type: 'text', value: '', start: 0, end: 0 };
        }
      }
      ti = closeIdx;
      continue;
    }
  }

  // Pick free handler filename after scripts/styles have been allocated so they never collide.
  const handlersSlot = peekName(baseName, '.handlers.js');
  const handlersRel = handlersSlot.rel;
  const handlersFull = handlersSlot.full;
  const handlersHref = assetHrefOf(handlersSlot);

  // Pre-scan existing `id` and `data-handler` values outside <template> so
  // generated selectors never collide with duplicate IDs or pre-existing attributes.
  const idCounts = Object.create(null);
  const existingHandlerValues = new Set();
  const existingHandlerCounts = Object.create(null);
  {
    let scanShadowTpl = 0;
    for (const tok of tokens) {
      if (tok.type === 'end') {
        if (tok.tagName === 'template' && scanShadowTpl > 0) scanShadowTpl--;
        continue;
      }
      if (tok.type !== 'start' && tok.type !== 'self') continue;
      if (tok.type === 'start' && tok.tagName === 'template' && !tok.ns && !tok.inert) {
        scanShadowTpl++;
        continue;
      }
      if (!tok.inert && !tok.ignored && scanShadowTpl === 0 && Array.isArray(tok.attrs)) {
        const seen = new Set();
        for (const a of tok.attrs) {
          if (seen.has(a.name)) continue;
          seen.add(a.name);
          if (a.name === 'id' && a.value) {
            idCounts[a.value] = (idCounts[a.value] || 0) + 1;
          } else if (a.name === 'data-handler') {
            existingHandlerValues.add(a.value);
            existingHandlerCounts[a.value] = (existingHandlerCounts[a.value] || 0) + 1;
          }
        }
      }
    }
  }

  // Collect reserved identifiers from caller + extracted scripts to avoid
  // shadowing global `el` in generated IIFE scopes.
  const knownIdents = new Set(reservedIdents || []);
  for (const sc of extractedScripts) {
    const cached = typeof parseFileOnce === 'function' ? parseFileOnce(sc.content, sc.name) : null;
    if (cached && cached.scopes) {
      for (const n of cached.scopes.allNames) knownIdents.add(n);
    } else if (cached === null) {
      try {
        const parsed = AST.analyzeScopes(parse(sc.content, sc.name));
        for (const n of parsed.allNames) knownIdents.add(n);
      } catch (_) {
        const idRe = /[A-Za-z_$][A-Za-z0-9_$]*/g;
        let m;
        while ((m = idRe.exec(sc.content)) !== null) knownIdents.add(m[0]);
      }
    } else {
      const idRe = /[A-Za-z_$][A-Za-z0-9_$]*/g;
      let m;
      while ((m = idRe.exec(sc.content)) !== null) knownIdents.add(m[0]);
    }
  }

  // Second walk: for each start/self tag, extract inline event handlers +
  // style attributes + javascript: URLs (href, action, formaction, src, data,
  // xlink:href, srcset, poster, ping, background), strip srcdoc/unsafe
  // data:/vbscript: URLs and SVG href animations.
  let firstResourceHandlerElem = null;
  let lastHandlerElement = null;
  let shadowTplDepth2 = 0;
  for (let ti = 0; ti < tokens.length; ti++) {
    const tok = tokens[ti];
    if (tok.type === 'end') {
      if (tok.tagName === 'template' && shadowTplDepth2 > 0) shadowTplDepth2--;
      continue;
    }
    if (tok.type !== 'start' && tok.type !== 'self') continue;
    if (tok.type === 'start' && tok.tagName === 'template' && !tok.ns && !tok.inert && isShadowRootTemplate(tok)) {
      shadowTplDepth2++;
      continue;
    }

    // Block `<meta http-equiv="refresh" content="...;url=javascript:...">` (and unsafe data:/vbscript:).
    // Note: `!tok.ns` relies on the HTML5 tree builder so foreign-content breakouts
    // like `<svg><meta http-equiv="refresh" ...></svg>` are correctly seen as HTML.
    if (tok.tagName === 'meta' && !tok.ns) {
      const heAttr = (tok.attrs || []).find(a => a.name === 'http-equiv');
      const contentAttr = (tok.attrs || []).find(a => a.name === 'content');
      if (heAttr && contentAttr && String(heAttr.value || '').trim().toLowerCase() === 'refresh') {
        const refreshUrl = extractMetaRefreshUrl(contentAttr.value);
        if (refreshUrl && isDangerousStaticUrl(refreshUrl)) {
          report('blocked', 'meta-refresh-url', tok,
            'unsafe <meta http-equiv="refresh"> URL removed', { attribute: 'content' });
          tokens[ti] = { type: 'text', value: '', start: 0, end: 0 };
          continue;
        }
      }
    }

    // Block SVG <animate>/<set>/<animateTransform> targeting href / xlink:href.
    if (tok.tagName === 'animate' || tok.tagName === 'set' || tok.tagName === 'animatetransform') {
      const attrNameAttr = (tok.attrs || []).find(a => a.name === 'attributename');
      if (attrNameAttr && /^\s*(?:xlink:)?href\s*$/i.test(attrNameAttr.value || '')) {
        report('blocked', 'unsafe-animation', tok,
          '<' + tok.tagName + ' attributeName=' + JSON.stringify(attrNameAttr.value) + '> removed',
          { tag: tok.tagName });
        if (tok.type === 'start') {
          const closeIdx = findRawClose(ti, tok.tagName);
          const endIdx = closeIdx >= 0 ? closeIdx : ti;
          for (let k = ti; k <= endIdx; k++) {
            tokens[k] = { type: 'text', value: '', start: 0, end: 0 };
          }
          ti = endIdx;
        } else {
          tokens[ti] = { type: 'text', value: '', start: 0, end: 0 };
        }
        continue;
      }
    }

    const inInertTemplate = !!tok.inert;
    const inShadowRoot = !inInertTemplate && shadowTplDepth2 > 0;
    const rawEvents = [];
    let styleVal = null;
    let rawJsHref = null;
    let rawJsAction = null;
    let existingId = null;
    let existingDataHandler = null;
    const hadScriptRef = tok.tagName === 'script' &&
      tok.attrs.some(a => a.name === 'src' || a.name === 'href' || a.name === 'xlink:href');
    const keepAttrs = [];
    const seenAttrNames = new Set();

    for (const attr of tok.attrs) {
      // HTML5 first-wins duplicate attribute semantics: ignore duplicates.
      if (seenAttrNames.has(attr.name)) continue;
      seenAttrNames.add(attr.name);

      if (attr.name === 'srcdoc') {
        report('blocked', 'srcdoc', tok,
          'srcdoc attribute removed from <' + tok.tagName + '>', { attribute: 'srcdoc' });
        continue;
      }
      if (isEventAttr(attr.name)) {
        if (inInertTemplate) {
          report('unconverted', 'template-content', tok,
            attr.name + ' inside <template> cannot be bound with top-level document.querySelector',
            { attribute: attr.name });
          keepAttrs.push(attr);
          continue;
        }
        if (inShadowRoot) {
          report('blocked', 'shadow-root-handler', tok,
            attr.name + ' removed from declarative shadow root <' + tok.tagName + '>',
            { attribute: attr.name });
          continue;
        }
        rawEvents.push({ event: attr.name.slice(2), handler: attr.value });
        continue;
      }
      if (attr.name === 'href') {
        const jsBody = html.javascriptUrlBody(attr.value);
        if (jsBody !== null) {
          if (tok.tagName !== 'a' && tok.tagName !== 'area') {
            report('blocked', 'script-url', tok,
              'href="javascript:…" removed from <' + tok.tagName + '>', { attribute: 'href' });
            continue;
          }
          if (inInertTemplate) {
            report('unconverted', 'template-content', tok,
              'href="javascript:…" inside <template> cannot be bound with top-level document.querySelector',
              { attribute: 'href' });
            keepAttrs.push(attr);
            continue;
          }
          if (inShadowRoot) {
            report('blocked', 'shadow-root-script-url', tok,
              'href="javascript:…" removed from declarative shadow root <' + tok.tagName + '>',
              { attribute: 'href' });
            continue;
          }
          rawJsHref = { attr, body: jsBody };
          continue;
        }
        if (isDangerousStaticUrl(attr.value)) {
          report('blocked', 'script-url', tok,
            'unsafe URL removed from href of <' + tok.tagName + '>', { attribute: 'href' });
          continue;
        }
      }
      if (attr.name === 'action' || attr.name === 'formaction') {
        const jsBody = html.javascriptUrlBody(attr.value);
        if (jsBody !== null) {
          if (inInertTemplate) {
            report('unconverted', 'template-content', tok,
              attr.name + '="javascript:…" inside <template> cannot be bound with top-level document.querySelector',
              { attribute: attr.name });
            keepAttrs.push(attr);
            continue;
          }
          if (inShadowRoot) {
            report('blocked', 'shadow-root-script-url', tok,
              attr.name + '="javascript:…" removed from declarative shadow root <' + tok.tagName + '>',
              { attribute: attr.name });
            continue;
          }
          rawJsAction = { attr: attr.name, body: jsBody };
          continue;
        }
        if (isDangerousStaticUrl(attr.value)) {
          report('blocked', 'script-url', tok,
            'unsafe URL removed from ' + attr.name + ' of <' + tok.tagName + '>', { attribute: attr.name });
          continue;
        }
      }
      if ((attr.name === 'src' || attr.name === 'data' || isUrlAttr(attr.name)) &&
          attr.name !== 'href' && attr.name !== 'action' && attr.name !== 'formaction' &&
          isDangerousStaticAttrUrl(attr.name, attr.value)) {
        // Strip javascript:/vbscript:/unsafe data: from src, data, xlink:href, srcset, poster, ping, background, etc.
        report('blocked', 'script-url', tok,
          attr.name + ' with unsafe URL removed from <' + tok.tagName + '>', { attribute: attr.name });
        continue;
      }
      if (attr.name === 'style') {
        if (inInertTemplate) {
          report('unconverted', 'template-content', tok,
            'style attribute inside <template> cannot be bound with top-level document.querySelector',
            { attribute: 'style' });
          keepAttrs.push(attr);
          continue;
        }
        if (inShadowRoot) {
          report('blocked', 'shadow-root-style', tok,
            'inline style attribute removed from declarative shadow root <' + tok.tagName + '>',
            { attribute: 'style' });
          continue;
        }
        styleVal = attr.value;
        continue;
      }
      if (attr.name === 'id') existingId = attr.value;
      if (attr.name === 'data-handler') existingDataHandler = attr.value;
      keepAttrs.push(attr);
    }

    if (hadScriptRef &&
        !keepAttrs.some(a => a.name === 'src' || a.name === 'href' || a.name === 'xlink:href')) {
      // A `<script>` that originally carried `src`/`href`/`xlink:href` never executed
      // its inline text body. If the unsafe URL attribute was stripped, ALWAYS clear
      // any fallback text body so dead text is never promoted to a live inline script
      // (and remove the element entirely when it has no `id`).
      if (tok.type === 'self') {
        if (!existingId) {
          tokens[ti] = { type: 'text', value: '', start: 0, end: 0 };
          continue;
        }
      } else {
        const closeIdx = findRawClose(ti, 'script');
        if (closeIdx >= 0) {
          for (let k = ti + 1; k < closeIdx; k++) {
            tokens[k] = { type: 'text', value: '', start: 0, end: 0 };
          }
          if (!existingId) {
            tokens[ti] = { type: 'text', value: '', start: 0, end: 0 };
            tokens[closeIdx] = { type: 'text', value: '', start: 0, end: 0 };
            ti = closeIdx;
            continue;
          }
        }
      }
    }

    // Validate and classify extracted handler and javascript: URL bodies via
    // parse() so malformed attributes never break `<page>.handlers.js` and
    // inert no-op handlers (`javascript:;`, `void(0)`, `return false`) are tracked.
    const events = [];
    for (const ev of rawEvents) {
      const cls = classifyHandlerBody(ev.handler);
      if (cls.valid) {
        events.push({ event: ev.event, handler: ev.handler, inert: cls.inert });
      } else {
        report('blocked', 'malformed-handler', tok,
          'malformed on' + ev.event + ' handler on <' + tok.tagName + '> could not be parsed and was omitted',
          { attribute: 'on' + ev.event });
      }
    }
    let jsHref = null;
    let jsHrefInert = true;
    if (rawJsHref !== null) {
      const cls = classifyHandlerBody(rawJsHref.body);
      if (cls.valid) {
        jsHref = rawJsHref.body;
        jsHrefInert = cls.inert;
        // The element stays a link (focusable, :link styling, activation
        // by keyboard); its click listener cancels the "#" navigation.
        keepAttrs.push(Object.assign({}, rawJsHref.attr, { value: '#', quoted: rawJsHref.attr.quoted || '"' }));
      } else {
        report('blocked', 'malformed-handler', tok,
          'malformed href="javascript:…" on <' + tok.tagName + '> could not be parsed and was omitted',
          { attribute: 'href' });
      }
    }
    let jsAction = null;
    let jsActionInert = true;
    if (rawJsAction !== null) {
      const cls = classifyHandlerBody(rawJsAction.body);
      if (cls.valid) {
        jsAction = rawJsAction;
        jsActionInert = cls.inert;
      } else {
        report('blocked', 'malformed-handler', tok,
          'malformed ' + rawJsAction.attr + '="javascript:…" on <' + tok.tagName + '> could not be parsed and was omitted',
          { attribute: rawJsAction.attr });
      }
    }

    if (events.length === 0 && jsHref === null && jsAction === null && !styleVal) {
      tok.attrs = keepAttrs;
      continue;
    }

    // Event handler attributes on <body>/<frameset> for window-reflecting
    // events are handlers of the Window object.
    const reflects = tok.tagName === 'body' || tok.tagName === 'frameset';
    const onWindow = (ev) => reflects && WINDOW_REFLECTING_EVENTS.has(ev.event);
    const styleDecls = styleVal ? parseStyleDecls(styleVal) : [];
    const elementOps = events.filter(ev => !onWindow(ev)).length +
      (jsHref !== null ? 1 : 0) + (jsAction !== null ? 1 : 0) + styleDecls.length;

    // Build the selector expression with safe JS and CSS string escaping.
    let sel = null;
    if (elementOps > 0) {
      if (existingId && idCounts[existingId] === 1) {
        sel = 'document.getElementById(' + jsSingleQuote(existingId) + ')';
      } else if (existingDataHandler !== null && existingHandlerCounts[existingDataHandler] === 1) {
        sel = 'document.querySelector(' + jsSingleQuote('[data-handler=' + cssEscapeAttrString(existingDataHandler) + ']') + ')';
      } else {
        let handlerId;
        do {
          handlerId = String(elemCounter++);
        } while (existingHandlerValues.has(handlerId));
        existingHandlerValues.add(handlerId);
        const attrName = existingDataHandler !== null ? 'data-jsa-handler' : 'data-handler';
        sel = 'document.querySelector(\'[' + attrName + '="' + handlerId + '"]\')';
        keepAttrs.push({
          name: attrName,
          nameRaw: attrName,
          value: handlerId,
          quoted: '"',
          boolean: false,
        });
      }
    }

    const winEvents = [];
    const elemEvents = [];
    for (const ev of events) {
      if (onWindow(ev)) winEvents.push(ev);
      else elemEvents.push(ev);
    }

    for (const ev of winEvents) {
      hasUserHandlerCode = true;
      if (!ev.inert) hasActiveHandlerCode = true;
      const lines = inlineHandlerLines('window', ev.event, ev.handler, true, tok.tagName);
      for (const l of lines) jsLines.push(l);
      report('converted', 'inline-handler', tok,
        'on' + ev.event + ' attribute of <' + tok.tagName + '> moved to ' + handlersRel + ' as a window listener',
        { attribute: 'on' + ev.event, target: 'window' });
    }

    const useVar = elementOps > 0;
    let ref = sel;
    if (useVar) {
      const elemCode = elemEvents.map(e => e.handler).concat(jsHref || '', jsAction ? jsAction.body : '').join('\n');
      const elCollides = knownIdents.has('el') || /\bel\b/.test(elemCode) || /\beval\b/.test(elemCode);
      if (!elCollides) {
        ref = 'el';
      } else {
        let cand = '__jsaEl';
        for (let idx = 1; knownIdents.has(cand) || elemCode.indexOf(cand) >= 0; idx++) {
          cand = '__jsaEl' + idx;
        }
        ref = cand;
      }
      jsLines.push('(function() {');
      jsLines.push('var ' + ref + ' = ' + sel + ';');
      jsLines.push('if (!' + ref + ') return;');
    }

    for (const ev of elemEvents) {
      hasUserHandlerCode = true;
      if (!ev.inert) hasActiveHandlerCode = true;
      let lines = inlineHandlerLines(ref, ev.event, ev.handler, false, tok.tagName);
      if (ev.event === 'load' || ev.event === 'error') {
        // A resource can finish loading (or fail) before this file runs:
        // replay what the early recorder saw for this element.
        lines = withEarlyReplay(lines, ref, ev.event);
        if (!firstResourceHandlerElem) firstResourceHandlerElem = tok;
      }
      for (const l of lines) jsLines.push(l);
      report('converted', 'inline-handler', tok,
        'on' + ev.event + ' attribute of <' + tok.tagName + '> moved to ' + handlersRel + ' as an addEventListener call',
        { attribute: 'on' + ev.event, target: 'element' });
    }

    if (jsHref !== null) {
      hasUserHandlerCode = true;
      if (!jsHrefInert) hasActiveHandlerCode = true;
      for (const l of jsUrlListenerLines(ref, 'click', jsHref)) jsLines.push(l);
      report('converted', 'javascript-url', tok,
        'href="javascript:…" of <' + tok.tagName + '> replaced by href="#" and a click listener in ' + handlersRel +
        ' (the code runs as a function with this = window; a string result does not replace the document)',
        { attribute: 'href' });
    }

    if (jsAction !== null) {
      hasUserHandlerCode = true;
      if (!jsActionInert) hasActiveHandlerCode = true;
      const evName = jsAction.attr === 'action' ? 'submit' : 'click';
      for (const l of jsUrlListenerLines(ref, evName, jsAction.body)) jsLines.push(l);
      report('converted', 'javascript-url', tok,
        jsAction.attr + '="javascript:…" of <' + tok.tagName + '> replaced by a ' + evName + ' listener in ' + handlersRel,
        { attribute: jsAction.attr });
    }

    if (styleDecls.length > 0) {
      for (const d of styleDecls) {
        jsLines.push(ref + '.style.setProperty(' + jsSingleQuote(d.prop) + ', ' +
          jsSingleQuote(d.value) + (d.important ? ', \'important\'' : '') + ');');
      }
      report('converted', 'style-attribute', tok,
        'style attribute of <' + tok.tagName + '> moved to ' + handlersRel + ' as style.setProperty calls',
        { attribute: 'style' });
    }

    if (useVar) {
      jsLines.push('})();');
    }

    tok.attrs = keepAttrs;
    lastHandlerElement = tok;
  }

  // Insert deferred <link rel="stylesheet"> elements extracted from <svg><style>.
  if (deferredHeadLinks.length > 0) {
    let headAt = -1;
    let tplDepth = 0;
    for (let ti = 0; ti < tokens.length; ti++) {
      const t = tokens[ti];
      if (t.type === 'start' && t.tagName === 'template' && !t.ns) { tplDepth++; continue; }
      if (t.type === 'end' && t.tagName === 'template' && tplDepth > 0) { tplDepth--; continue; }
      if (tplDepth === 0 && t.type === 'end' && t.tagName === 'head') { headAt = ti; break; }
    }
    if (headAt < 0) headAt = 0;
    tokens.splice(headAt, 0, ...deferredHeadLinks);
  }

  // Where the handlers script goes: every element it looks up must exist,
  // and it should run before any later script — a script that follows the
  // last element with a handler may trigger events or add listeners of its
  // own, and inline handlers come first. Never insert inside inert <template>
  // or foreign (<svg>/<math>) subtrees.
  if (jsLines.length) {
    if (usedPaths) usedPaths.add(handlersFull);
    const handlerTokens = [
      { type: 'start', tagName: 'script', tagRaw: 'script',
        attrs: [{ name: 'src', nameRaw: 'src', value: handlersHref, quoted: '"', boolean: false }] },
      { type: 'end', tagName: 'script', tagRaw: 'script' },
      { type: 'text', value: '\n' },
    ];
    const from = lastHandlerElement ? tokens.indexOf(lastHandlerElement) : -1;
    let at = -1;
    for (let ti = from + 1; from >= 0 && ti < tokens.length; ti++) {
      const t = tokens[ti];
      if (t.type === 'start' && t.tagName === 'script' && !t.inert && !t.ns && html.isExecutableScriptAttrs(t.attrs)) {
        at = ti;
        break;
      }
    }
    if (at < 0) {
      let tplDepth = 0;
      let lastLiveBodyEnd = -1;
      for (let ti = 0; ti < tokens.length; ti++) {
        const t = tokens[ti];
        if (t.type === 'start' && t.tagName === 'template' && !t.ns) { tplDepth++; continue; }
        if (t.type === 'end' && t.tagName === 'template' && tplDepth > 0) { tplDepth--; continue; }
        if (tplDepth === 0 && t.type === 'end' && t.tagName === 'body') lastLiveBodyEnd = ti;
      }
      if (lastLiveBodyEnd >= 0) at = lastLiveBodyEnd;
    }
    if (at < 0) {
      at = tokens.length;
      for (let ti = tokens.length - 1; ti >= 0; ti--) {
        const t = tokens[ti];
        if (t.type === 'end' && t.tagName === 'html') { at = ti; continue; }
        if (t.type === 'text' && /^\s*$/.test(t.value)) continue;
        break;
      }
    }
    if (firstResourceHandlerElem) jsLines.push('if (window.__jsaEarlyEvents) window.__jsaEarlyEvents.stop();');
    tokens.splice(at, 0, ...handlerTokens);
  }

  // onload / onerror of an element may fire while the document is still
  // being parsed, long before the handlers script runs. A tiny recorder
  // script placed in front of the first such element (outside foreign
  // <svg>/<math> subtrees and inert <template>s) keeps those events.
  let early = null;
  if (firstResourceHandlerElem) {
    const earlySlot = peekName(baseName, '.handlers.early.js');
    if (usedPaths) usedPaths.add(earlySlot.full);
    const earlyRel = earlySlot.rel;
    const earlyHref = assetHrefOf(earlySlot);
    early = { name: earlySlot.full, relName: earlyRel, content: EARLY_RECORDER_SOURCE };
    const firstIdx = tokens.indexOf(firstResourceHandlerElem);
    let at = firstIdx >= 0 ? firstIdx : 0;
    if (firstIdx >= 0 && firstResourceHandlerElem.ns) {
      for (let ti = firstIdx; ti >= 0; ti--) {
        const t = tokens[ti];
        if (t.type === 'start' && !t.inert && (t.tagName === 'svg' || t.tagName === 'math')) {
          at = ti;
          break;
        }
      }
    }
    let tplDepth = 0;
    for (let ti = 0; ti < at; ti++) {
      const t = tokens[ti];
      if (t.type === 'start' && t.tagName === 'template' && !t.ns) { tplDepth++; continue; }
      if (t.type === 'end' && t.tagName === 'template' && tplDepth > 0) { tplDepth--; continue; }
      if (tplDepth === 0 && t.type === 'end' && t.tagName === 'head') { at = ti; break; }
    }
    tokens.splice(at, 0,
      { type: 'start', tagName: 'script', tagRaw: 'script',
        attrs: [{ name: 'src', nameRaw: 'src', value: earlyHref, quoted: '"', boolean: false }] },
      { type: 'end', tagName: 'script', tagRaw: 'script' });
  }

  if (baseHrefMode === 'external' && baseHrefTok &&
      (extractedScripts.length > 0 || extractedStyles.length > 0 || jsLines.length > 0 || early)) {
    report('unconverted', 'base-href-external', baseHrefTok,
      'external <base href> overrides relative URLs of extracted scripts/styles');
  }

  return {
    html: html.serializeTokens(tokens),
    handlers: jsLines.length
      ? {
          name: handlersFull,
          relName: handlersRel,
          content: jsLines.join('\n'),
          styleOnly: !hasUserHandlerCode,
          inertOnly: !hasActiveHandlerCode,
        }
      : null,
    early,
    extractedScripts,
    extractedStyles,
    diagnostics,
    pageIds,
    tokens,
    baseHrefMode,
    baseHrefDir,
  };
}

// Escape a CSS attribute selector quoted string per CSSOM rules so newlines,
// control characters, quotes, and backslashes round-trip identically.
function cssEscapeAttrString(s) {
  const str = String(s == null ? '' : s);
  let out = '"';
  for (let i = 0; i < str.length; i++) {
    const ch = str[i];
    const cc = str.charCodeAt(i);
    if (ch === '"' || ch === '\\') out += '\\' + ch;
    else if (cc === 0) out += '\uFFFD';
    else if (cc <= 0x1F || cc === 0x7F) out += '\\' + cc.toString(16) + ' ';
    else out += ch;
  }
  return out + '"';
}

// Records load / error events of subresources until the handlers file has
// registered the listeners that replace onload / onerror attributes. The
// target is stored next to the event: browsers may clear `event.target` once
// dispatch is over.
const EARLY_RECORDER_SOURCE =
  '(function(){if(window.__jsaEarlyEvents)return;var q=window.__jsaEarlyEvents=[];' +
  'function r(e){q.push({event:e,target:e.target,type:e.type})}document.addEventListener("load",r,true);document.addEventListener("error",r,true);' +
  'q.stop=function(){document.removeEventListener("load",r,true);document.removeEventListener("error",r,true);q.length=0}})();';

// `X.addEventListener(type, FN);` → the same registration, followed by a
// replay of the events of that type the recorder saw on the element.
function withEarlyReplay(lines, ref, eventName) {
  const text = lines.join('\n');
  const head = ref + '.addEventListener(' + jsSingleQuote(eventName) + ', ';
  if (text.indexOf(head) !== 0 || text.slice(-2) !== ');') return lines;
  const fn = text.slice(head.length, -2);
  const ev = jsSingleQuote(eventName);
  return ('(function(el, fn) { el.addEventListener(' + ev + ', fn); ' +
    '(window.__jsaEarlyEvents || []).forEach(function(r) { if (r.target === el && r.type === ' + ev + ') fn.call(el, r.event); }); ' +
    '})(' + ref + ', ' + fn + ');').split('\n');
}

// Window-reflecting event handler attributes of <body> / <frameset>.
const WINDOW_REFLECTING_EVENTS = new Set(('blur error focus load resize scroll afterprint beforeprint ' +
  'beforeunload hashchange languagechange message messageerror offline online pagehide pageshow ' +
  'popstate rejectionhandled storage unhandledrejection unload pagereveal pageswap').split(' '));
const FORM_ASSOCIATED_TAGS = new Set(['button', 'fieldset', 'input', 'object', 'output', 'select', 'textarea']);

function freshIn(code, base) {
  let name = base;
  for (let i = 1; code.indexOf(name) >= 0; i++) name = base + i;
  return name;
}

// inlineHandlerLines — the listener that stands for one inline event handler
// attribute in the generated `<page>.handlers.js` (a classic, sloppy-mode
// script, which is why `with` can be used).
//
// What the HTML Standard specifies for an event handler content attribute
// and how each point is reproduced:
//
//   * the body runs as the body of `function(event)` — for an ErrorEvent on
//     Window, `function(event, source, lineno, colno, error)` called with the
//     event's message, filename, lineno, colno and error;
//   * its scope chain is: the element, the element's form owner (form
//     associated elements only), the document, then the global scope — three
//     nested `with` blocks returning the closure so neither `event` nor `__r`
//     is ever looked up inside `with` (immune to `<input name="event">` /
//     `<input name="__r">` form-control shadowing);
//   * `this` is the event's current target (the element, or window);
//   * return value: `false` cancels the event; for window.onerror `true`
//     cancels; for beforeunload any non-null value cancels and becomes
//     `event.returnValue`;
//   * the listener is registered in attribute order, before the click
//     listener that replaces a `javascript:` href on the same element.
function inlineHandlerLines(target, eventName, rawBody, onWindowObject, tagName) {
  const body = String(rawBody == null ? '' : rawBody).trim();
  const evLit = jsSingleQuote(eventName);
  const r = freshIn(body, '__r');
  const eParam = freshIn(body, '__e');
  const windowError = onWindowObject && eventName === 'error';
  const scopeOpen = onWindowObject
    ? 'with (document) { '
    : 'with (document) { ' + (FORM_ASSOCIATED_TAGS.has(tagName) ? 'with (this.form || {}) { ' : '') + 'with (this) { ';
  const scopeClose = onWindowObject ? ' }' : (FORM_ASSOCIATED_TAGS.has(tagName) ? ' } } }' : ' } }');
  const fnExpr = windowError
    ? 'function(event, source, lineno, colno, error) { ' + body + '\n}'
    : 'function(event) { ' + body + '\n}';
  const param = windowError ? eParam : 'event';
  const callTail = windowError
    ? '.apply(this, (typeof ErrorEvent === \'function\' && ' + eParam + ' instanceof ErrorEvent) ? [' +
      ['message', 'filename', 'lineno', 'colno', 'error'].map(k => eParam + '.' + k).join(', ') +
      '] : [' + eParam + '])'
    : '.call(this, ' + param + ')';
  const invoke = '(function() { ' + scopeOpen + 'return ' + fnExpr + ';' + scopeClose + ' }).call(this)' + callTail;
  if (!/\breturn\b/.test(body)) {
    return [target + '.addEventListener(' + evLit + ', function(' + param + ') { ' + invoke + '; });'];
  }
  let after;
  if (windowError) after = 'if (' + r + ' === true) ' + param + '.preventDefault();';
  else if (eventName === 'beforeunload') {
    after = 'if (' + r + ' != null) { ' + param + '.preventDefault(); if (' + param + '.returnValue === \'\') ' + param + '.returnValue = ' + r + '; }';
  } else after = 'if (' + r + ' === false) ' + param + '.preventDefault();';
  return [
    target + '.addEventListener(' + evLit + ', function(' + param + ') {',
    '  var ' + r + ' = ' + invoke + ';',
    '  ' + after,
    '});',
  ];
}

// A javascript: URL in href/action runs as the element's default action:
// only when no earlier listener cancelled the event, and with this = window.
// A form is only submitted by a real submission (user action, requestSubmit),
// never by a script-made `submit` event, hence the isTrusted check there.
function jsUrlListenerLines(ref, eventName, code) {
  return [
    ref + '.addEventListener(' + jsSingleQuote(eventName) + ', function(event) {',
    '  if (event.defaultPrevented' + (eventName === 'submit' ? ' || !event.isTrusted' : '') + ') return;',
    '  event.preventDefault();',
    '  (function() { ' + String(code).trim() + '\n  }).call(window);',
    '});',
  ];
}


// Elements with an id, per page: { id: { tag, ns } }. Ids that occur twice
// with different element types are dropped. Uses the HTML5 tree builder's
// `tok.ns` and `tok.inert` directly (so foreign-content breakouts, SVG HTML
// integration points, and MathML `<annotation-xml>` encoding rules are exact),
// and skips declarative shadow-root `<template>` contents (which are not
// matched by `document.getElementById`).
function collectPageElementsFromTokens(tokens, into) {
  let shadowTplDepth = 0;
  for (const tok of tokens) {
    if (tok.type === 'end') {
      if (tok.tagName === 'template' && shadowTplDepth > 0) shadowTplDepth--;
      continue;
    }
    if (tok.type !== 'start' && tok.type !== 'self') continue;
    if (tok.type === 'start' && tok.tagName === 'template' && !tok.ns && !tok.inert) {
      shadowTplDepth++;
      continue;
    }
    if (shadowTplDepth > 0 || tok.inert || tok.ignored) continue;
    const ns = tok.ns === 'svg' ? SVG_NS : (tok.ns === 'mathml' ? MATHML_NS : null);
    const idAttr = (tok.attrs || []).find(a => a.name === 'id');
    if (!idAttr || !idAttr.value) continue;
    const info = { tag: tok.tagName, ns };
    if (Object.prototype.hasOwnProperty.call(into, idAttr.value)) {
      const prev = into[idAttr.value];
      if (prev && (prev.tag !== info.tag || prev.ns !== info.ns)) into[idAttr.value] = null;
    } else {
      into[idAttr.value] = info;
    }
  }
  return into;
}

module.exports = {
  parseStyleDecls,
  dirOf,
  resolveRelativePath,
  convertHtmlMarkup,
  inlineHandlerLines,
};

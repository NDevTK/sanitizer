// dom-convert/html-plan.js — HTML5 tree-builder capability probe, foreign
// namespace tables, markup scanner, file rewrite context, HTML expression
// flattener, template planner, skeleton composition, and helper-twin planner.
//
// Strictly iterative, public `../../src/index.js` + sibling helpers only.

'use strict';

const { html, ast: AST } = require('../../src/index.js');
const HtmlTemplates = require('../html-templates.js');
const {
  SVG_NS,
  MATHML_NS,
  XLINK_NS,
  XML_NS,
  XMLNS_NS,
  VOID_TAGS,
  SVG_HTML_INTEGRATION,
  MATHML_TEXT_INTEGRATION,
  lineStartsOf,
  isUrlAttr,
  isEventAttr,
  JSA_HTML_ALLOWED_TAG_SET,
  RUNTIME_HELPERS,
  helperSource,
} = require('./runtime-helpers.js');
const {
  parenthesizeIfSeq,
  applyEditsToSpan,
} = require('./edit-tree.js');
const { parseStyleDecls } = require('./html-markup.js');

const applyReplacements = applyEditsToSpan;

// HTML parser fix-ups for foreign content (HTML §13.2.6.5): the tokenizer
// lowercases every name, then SVG element/attribute names with a canonical
// mixed-case spelling are restored, and a fixed set of prefixed attributes
// is placed in the XLink / XML / XMLNS namespaces.
const SVG_TAG_CASE = html.SVG_TAG_CASE;
const SVG_ATTR_CASE = html.SVG_ATTR_CASE;
const FOREIGN_ATTR_NS = Object.assign(Object.create(null), {
  'xlink:actuate': XLINK_NS, 'xlink:arcrole': XLINK_NS, 'xlink:href': XLINK_NS,
  'xlink:role': XLINK_NS, 'xlink:show': XLINK_NS, 'xlink:title': XLINK_NS,
  'xlink:type': XLINK_NS, 'xml:lang': XML_NS, 'xml:space': XML_NS,
  'xmlns': XMLNS_NS, 'xmlns:xlink': XMLNS_NS,
});

function elementNsFor(tag, parentNs) {
  if (tag === 'svg') return SVG_NS;
  if (tag === 'math') return MATHML_NS;
  return parentNs || null;
}

function childNsFor(tag, elemNs, attrs) {
  if (elemNs === SVG_NS && (tag === 'foreignobject' || tag === 'desc' || tag === 'title')) {
    return null;
  }
  if (elemNs === MATHML_NS && MATHML_TEXT_INTEGRATION.has(tag)) {
    if (tag === 'annotation-xml') {
      const enc = Array.isArray(attrs)
        ? attrs.find(a => a && String(a.name || '').toLowerCase() === 'encoding')
        : null;
      let encVal = '';
      if (enc) {
        if (enc.value != null) encVal = String(enc.value);
        else if (Array.isArray(enc.parts) && enc.parts.every(p => p.lit !== undefined)) {
          encVal = enc.parts.map(p => p.lit).join('');
        }
      }
      const norm = encVal.trim().toLowerCase();
      return (norm === 'text/html' || norm === 'application/xhtml+xml') ? null : elemNs;
    }
    return null;
  }
  return elemNs;
}

function createElementCall(tag, tagRaw, ns) {
  if (ns) {
    const emitTag = ns === SVG_NS ? (SVG_TAG_CASE[tag] || tag) : tag;
    return 'document.createElementNS(' + JSON.stringify(ns) + ', ' + JSON.stringify(emitTag) + ')';
  }
  return 'document.createElement(' + JSON.stringify(tag) + ')';
}

// Attribute name as the HTML parser would store it on an element in `ns`.
function parsedAttrName(name, ns) {
  const lower = String(name || '').toLowerCase();
  if (ns === SVG_NS) return SVG_ATTR_CASE[lower] || lower;
  if (ns === MATHML_NS && lower === 'definitionurl') return 'definitionURL';
  return lower;
}

function setAttrCall(varName, name, ns, valueExpr) {
  const lower = String(name || '').toLowerCase();
  if (ns && FOREIGN_ATTR_NS[lower]) {
    return varName + '.setAttributeNS(' + JSON.stringify(FOREIGN_ATTR_NS[lower]) + ', ' +
      JSON.stringify(lower) + ', ' + valueExpr + ');';
  }
  return varName + '.setAttribute(' + JSON.stringify(parsedAttrName(name, ns)) + ', ' + valueExpr + ');';
}

// emitAdoptedStyleSheetCall(cssExpr, parentExpr) — emit a strict-CSP-safe
// Constructable Stylesheet adoption (`new CSSStyleSheet().replaceSync(css)` +
// `adoptedStyleSheets`), avoiding `document.createElement("style")` which
// violates `style-src 'self'` (`style-src-elem`). Targets the ShadowRoot when
// `parentExpr` lives inside Shadow DOM, falling back to `document`.
function emitAdoptedStyleSheetCall(cssExpr, parentExpr, fc) {
  // An arrow keeps `this` / `arguments` of the CSS expression; the local
  // names are free in the file. Bind `parentExpr` once so side-effecting
  // expressions are never evaluated multiple times.
  const ss = fc ? fc.fixed('__ss') : '__ss';
  const p = fc ? fc.fixed('__p') : '__p';
  const rn = fc ? fc.fixed('__rn') : '__rn';
  const t = fc ? fc.fixed('__t') : '__t';
  return '(()=>{var ' + ss + '=new CSSStyleSheet();' + ss + '.replaceSync(' + cssExpr + ');' +
    'var ' + p + '=' + parentExpr + ',' + rn + '=(' + p + '&&' + p + '.getRootNode)?' + p + '.getRootNode():document;' +
    'var ' + t + '=(' + rn + '&&' + rn + '.adoptedStyleSheets)?' + rn + ':document;' +
    t + '.adoptedStyleSheets=' + t + '.adoptedStyleSheets.concat([' + ss + ']);})();';
}

// emitStyleSetAttrReplacement(recv, valExpr, concreteVal, elVar, fc) — rewrite
// `recv.setAttribute("style", val)` to CSP-safe CSSOM calls (`style.setProperty`
// for concrete declarations, `__jsaStyle(recv, val, 1)` for dynamic values),
// avoiding `style-src-attr` violations and raw `style.cssText` assignments.
function emitStyleSetAttrReplacement(recv, valExpr, concreteVal, elVar, fc) {
  const e = elVar || '__e';
  if (typeof concreteVal === 'string') {
    const decls = parseStyleDecls(concreteVal);
    const stmts = [e + '.removeAttribute("style")'];
    for (const d of decls) {
      stmts.push(e + '.style.setProperty(' + JSON.stringify(d.prop) + ',' +
        JSON.stringify(d.value) + (d.important ? ',"important"' : '') + ')');
    }
    return '((' + e + ')=>{' + stmts.join(';') + '})(' + recv + ')';
  }
  if (fc) {
    return fc.helper('style') + '(' + recv + ',' + valExpr + ',1)';
  }
  return '((' + e + ')=>{' + e + '.removeAttribute("style");' +
    'String(' + valExpr + ').split(";").forEach(function(__d){' +
    'var __i=__d.indexOf(":");if(__i<0)return;' +
    'var __k=__d.slice(0,__i).trim(),__v=__d.slice(__i+1).trim();' +
    'var __m=/!\\s*important\\s*$/i.test(__v);if(__m)__v=__v.replace(/!\\s*important\\s*$/i,"").trim();' +
    'if(__k)' + e + '.style.setProperty(__k.slice(0,2)==="--"?__k:__k.toLowerCase(),__v,__m?"important":"");' +
    '})})(' + recv + ')';
}


// --- HTML tree-builder capabilities ----------------------------------------
//
// `src/html/` is a pragmatic tree builder. Instead of assuming what it can
// and cannot do, probe it once: each flag below is true when the parser
// builds the tree a browser builds for the probe input. Inputs that need a
// capability the parser lacks are not converted statically (they go through
// the runtime fragment helper or are reported as unconverted), so a better
// tree builder is picked up automatically.

function htmlParseWithContext(src, contextTag) {
  return contextTag ? html.parse(src, { context: contextTag }) : html.parse(src);
}

const HTML_CAPS = (() => {
  const kids = (s, ctx) => htmlParseWithContext(s, ctx).children || [];
  const tagAt = (list, i) => (list[i] && list[i].type === 'element' ? list[i].tag : null);
  const caps = {};
  let k = kids('<b><i>x</b>y</i>');
  caps.adoption = k.length === 2 && tagAt(k, 0) === 'b' && tagAt(k, 1) === 'i';
  k = kids('<table>x<tr><td>y</td></tr></table>');
  caps.table = k.length === 2 && k[0].type === 'text' && tagAt(k, 1) === 'table' &&
    tagAt(k[1].children, 0) === 'tbody';
  k = kids('<td>x</td>', 'div');
  caps.context = k.length === 1 && k[0].type === 'text';
  k = kids('<p><span>x<div>y</div>');
  caps.pscope = k.length === 2 && tagAt(k, 1) === 'div';
  k = kids('<p>x<li>y');
  caps.pclose = k.length === 2 && tagAt(k, 1) === 'li';
  k = kids('x</p></br>');
  caps.strayEnd = k.length === 3 && tagAt(k, 1) === 'p' && tagAt(k, 2) === 'br';
  k = kids('<body><p>x</p></body>');
  caps.structural = k.length === 1 && tagAt(k, 0) === 'p';
  k = kids('<a>1<a>2</a></a>');
  caps.nested = k.length === 2 && tagAt(k, 1) === 'a';
  k = kids('<h1>a<h2>b</h2>');
  caps.heading = k.length === 2 && tagAt(k, 1) === 'h2';
  k = kids('<svg><div>x</div></svg>');
  caps.foreignBreakout = k.length === 2 && tagAt(k, 1) === 'div';
  k = kids('<pre>\nx</pre>');
  caps.preNewline = k.length === 1 && k[0].children.length === 1 && k[0].children[0].value === 'x';
  k = kids('<textarea>&amp;</textarea>');
  caps.rcdata = k.length === 1 && k[0].children.length === 1 && k[0].children[0].value === '&';
  k = kids('<div/>x');
  caps.selfClosing = k.length === 1 && tagAt(k, 0) === 'div' && k[0].children.length === 1;
  k = kids('<select><div>x</div></select>');
  caps.select = k.length === 1 && k[0].children.length === 1 && k[0].children[0].type === 'text';
  k = kids('<div><span>x</div>y');
  caps.blockEnd = k.length === 2 && k[1].type === 'text';
  return Object.freeze(caps);
})();

const RAW_TEXT_TAGS = html.RAW_TEXT_ELEMENTS;
const RCDATA_TAGS = html.RCDATA_ELEMENTS;
const FORMATTING_TAGS = new Set(['a', 'b', 'big', 'code', 'em', 'font', 'i', 'nobr', 's', 'small',
  'strike', 'strong', 'tt', 'u']);
const OPTIONAL_END_TAGS = new Set(['li', 'dd', 'dt', 'p', 'option', 'optgroup', 'rb', 'rp', 'rt',
  'rtc', 'tbody', 'thead', 'tfoot', 'tr', 'td', 'th', 'caption', 'colgroup']);
const P_CLOSING_TAGS = new Set(['address', 'article', 'aside', 'blockquote', 'center', 'details',
  'dialog', 'dir', 'div', 'dl', 'fieldset', 'figcaption', 'figure', 'footer', 'form', 'h1', 'h2',
  'h3', 'h4', 'h5', 'h6', 'header', 'hgroup', 'hr', 'li', 'dd', 'dt', 'listing', 'main', 'menu',
  'nav', 'ol', 'p', 'plaintext', 'pre', 'search', 'section', 'summary', 'table', 'ul', 'xmp']);
const BUTTON_SCOPE_BOUNDARY = new Set(['applet', 'caption', 'html', 'table', 'td', 'th', 'marquee',
  'object', 'template', 'button']);
const LIST_ITEM_STOP = new Set(['ul', 'ol', 'dl', 'table', 'td', 'th', 'caption', 'template',
  'button', 'object', 'marquee', 'applet', 'blockquote', 'section', 'article', 'aside', 'nav',
  'header', 'footer', 'main', 'fieldset', 'form', 'details', 'figure', 'li', 'dd', 'dt']);
const HEADING_TAGS = new Set(['h1', 'h2', 'h3', 'h4', 'h5', 'h6']);
const TABLE_PART_PARENTS = {
  caption: ['table'], colgroup: ['table'], tbody: ['table'], thead: ['table'], tfoot: ['table'],
  col: ['colgroup'], tr: ['tbody', 'thead', 'tfoot'], td: ['tr'], th: ['tr'],
};
const TABLE_CONTEXT_TAGS = new Set(['table', 'tbody', 'thead', 'tfoot', 'tr', 'colgroup']);
const TABLE_PASSTHROUGH_TAGS = new Set(['script', 'style', 'template']);
const STRUCTURAL_TAGS = new Set(['html', 'head', 'body', 'frameset', 'frame']);
const UNSUPPORTED_TAGS = new Set(['plaintext', 'xmp', 'listing', 'noembed', 'noframes', 'image',
  'isindex', 'keygen', 'menuitem', 'math_annotation']);
const FOREIGN_BREAKOUT_TAGS = new Set(['b', 'big', 'blockquote', 'body', 'br', 'center', 'code',
  'dd', 'div', 'dl', 'dt', 'em', 'embed', 'h1', 'h2', 'h3', 'h4', 'h5', 'h6', 'head', 'hr', 'i',
  'img', 'li', 'listing', 'menu', 'meta', 'nobr', 'ol', 'p', 'pre', 'ruby', 's', 'small', 'span',
  'strong', 'strike', 'sub', 'sup', 'table', 'tt', 'u', 'ul', 'var', 'font']);
const LEGACY_ENTITY_RE = new RegExp('^(?:' + ('AElig AMP Aacute Acirc Agrave Aring Atilde Auml ' +
  'COPY Ccedil ETH Eacute Ecirc Egrave Euml GT Iacute Icirc Igrave Iuml LT Ntilde Oacute Ocirc ' +
  'Ograve Oslash Otilde Ouml QUOT REG THORN Uacute Ucirc Ugrave Uuml Yacute aacute acirc acute ' +
  'aelig agrave amp aring atilde auml brvbar ccedil cedil cent copy curren deg divide eacute ' +
  'ecirc egrave eth euml frac12 frac14 frac34 gt iacute icirc iexcl igrave iquest iuml laquo lt ' +
  'macr micro middot nbsp not ntilde oacute ocirc ograve ordf ordm oslash otilde ouml para ' +
  'plusmn pound quot raquo reg sect shy sup1 sup2 sup3 szlig thorn times uacute ucirc ugrave ' +
  'uml uuml yacute yen yuml').split(' ').join('|') + ')');

// Placeholders stand in for dynamic pieces while the static skeleton of an
// HTML string is parsed. Private-use code points cannot occur in markup
// syntax, so the tokenizer treats them as ordinary text / name characters.
const PH_OPEN = '\uE000';
const PH_CLOSE = '\uE001';
const PH_RE = /\uE000(\d+)\uE001/g;
const PH_ANY_RE = /[\uE000\uE001]/;

function phText(i) { return PH_OPEN + i + PH_CLOSE; }
function phComment(i) { return '<!--' + PH_OPEN + i + PH_CLOSE + '-->'; }

function isWhitespaceOnly(s) {
  return /^[ \t\n\r\f]*$/.test(s);
}

// Character references the tree builder left undecoded although a browser
// would decode them.
function hasUndecodedEntity(raw) {
  const re = /&([A-Za-z][A-Za-z0-9]*)(;?)/g;
  let m;
  while ((m = re.exec(raw)) !== null) {
    if (html.decodeEntities(m[0], false) !== m[0]) continue;
    if (m[2] === ';' || LEGACY_ENTITY_RE.test(m[1])) return true;
  }
  return false;
}

// scanMarkup(src, chain) — simulate the HTML tree builder over the token
// stream for the subset of markup on which every conforming builder agrees
// (explicitly nested elements plus the classic implied end tags), and report
// the first construct outside that subset.
//
//   chain:   open elements the markup is parsed inside, outermost first:
//            [{ tag, ns }] (empty = unknown context).
//   returns: { hazard, strayEnd, open: [tags left open at EOF],
//              shape: [[depth, tag], …], endsBelow: bool }
//
// `hazard` is null when the simple-subset simulation applies; `shape` is the
// element pre-order it predicts, which callers compare against html.parse.
function scanMarkup(src, chain, opts) {
  const tokens = html.tokenize(src);
  const base = (chain || []).map(c => ({ tag: c.tag, ns: c.ns || null, base: true }));
  const stack = base.slice();
  const res = { hazard: null, strayEnd: false, open: [], shape: [], minDepth: base.length };
  const knownCtx = base.length > 0;
  const top = () => (stack.length ? stack[stack.length - 1] : null);
  const fail = (why) => { if (!res.hazard) res.hazard = why; };
  const inForeign = () => {
    const t = top();
    return !!(t && t.ns && !t.htmlInside);
  };
  const pop = () => {
    stack.pop();
    if (stack.length < res.minDepth) res.minDepth = stack.length;
  };
  let afterNewlineSensitive = false;

  for (let ti = 0; ti < tokens.length && !res.hazard; ti++) {
    const tok = tokens[ti];
    const t = top();
    if (tok.type === 'text' || tok.type === 'cdata') {
      const raw = src.slice(tok.start, tok.end);
      if (tok.type === 'cdata' && !inForeign()) fail('CDATA section outside foreign content');
      if (raw.indexOf('\u0000') >= 0) fail('NUL character');
      if (afterNewlineSensitive && !HTML_CAPS.preNewline && raw[0] === '\n') {
        fail('leading newline after <pre>/<textarea> start tag');
      }
      if (!tok.raw && hasUndecodedEntity(raw)) fail('character reference the tree builder does not know');
      if (tok.raw && t && RCDATA_TAGS.has(t.tag) && !HTML_CAPS.rcdata && raw.indexOf('&') >= 0 &&
          hasUndecodedEntity(raw)) {
        fail('character reference the tree builder does not know');
      }
      if (t && !t.ns && TABLE_CONTEXT_TAGS.has(t.tag) && !isWhitespaceOnly(tok.value) && !HTML_CAPS.table) {
        fail('text directly inside <' + t.tag + '> (foster parenting)');
      }
      afterNewlineSensitive = false;
      continue;
    }
    afterNewlineSensitive = false;
    if (tok.type === 'comment' || tok.type === 'doctype') continue;

    if (tok.type === 'end') {
      const name = tok.tagName;
      let found = -1;
      for (let k = stack.length - 1; k >= 0; k--) {
        if (stack[k].tag === name) { found = k; break; }
      }
      if (found < 0 || stack[found].base) {
        // No open element of this name inside the markup itself.
        if ((name === 'p' || name === 'br') && !HTML_CAPS.strayEnd) fail('stray </' + name + '> creates an element');
        res.strayEnd = true;
        continue;
      }
      if (found !== stack.length - 1) {
        if (FORMATTING_TAGS.has(name) && !HTML_CAPS.adoption) {
          fail('mis-nested formatting element </' + name + '> (adoption agency)');
        }
        for (let k = stack.length - 1; k > found; k--) {
          if (!OPTIONAL_END_TAGS.has(stack[k].tag)) {
            if (FORMATTING_TAGS.has(stack[k].tag) ? !HTML_CAPS.adoption : !HTML_CAPS.blockEnd) {
              fail('</' + name + '> closes <' + stack[k].tag + '> implicitly');
            }
          }
        }
      }
      while (stack.length > found) pop();
      continue;
    }

    // Start / self-closing tag.
    const name = tok.tagName;
    const foreign = inForeign();
    if (PH_ANY_RE.test(name)) { fail('dynamic tag name'); break; }
    if (hasUndecodedEntity(src.slice(tok.start, tok.end))) fail('character reference the tree builder does not know');
    if (foreign) {
      if (FOREIGN_BREAKOUT_TAGS.has(name) && !HTML_CAPS.foreignBreakout) {
        if (name !== 'font' || tok.attrs.some(a => a.name === 'color' || a.name === 'face' || a.name === 'size')) {
          fail('<' + name + '> breaks out of foreign content');
        }
      }
      res.shape.push([stack.length, name]);
      if (tok.type === 'self') continue;
      const el = { tag: name, ns: t.ns };
      if (t.ns === SVG_NS && SVG_HTML_INTEGRATION.has(name)) el.htmlInside = true;
      if (t.ns === MATHML_NS && MATHML_TEXT_INTEGRATION.has(name)) {
        el.htmlInside = true;
        el.mathText = true;
      }
      stack.push(el);
      continue;
    }
    if (t && t.mathText) fail('element inside a MathML text integration point');
    if (STRUCTURAL_TAGS.has(name) && !HTML_CAPS.structural) fail('<' + name + '> inside a fragment');
    if (UNSUPPORTED_TAGS.has(name)) fail('<' + name + '> needs a full HTML tree builder');
    if (tok.type === 'self' && !VOID_TAGS.has(name) && name !== 'svg' && name !== 'math' &&
        !HTML_CAPS.selfClosing) {
      // `<div/>` is a plain start tag in HTML; the element stays open.
      let rest = false;
      for (let k = ti + 1; k < tokens.length; k++) {
        if (tokens[k].type !== 'text' || tokens[k].value !== '') { rest = true; break; }
      }
      if (rest) fail('self-closing syntax on non-void <' + name + '>');
    }

    // Implied end tags for the current node.
    for (;;) {
      const cur = top();
      if (!cur || cur.ns) break;
      const c = cur.tag;
      const closes =
        (c === 'p' && P_CLOSING_TAGS.has(name)) ||
        (c === 'li' && name === 'li') ||
        ((c === 'dt' || c === 'dd') && (name === 'dt' || name === 'dd')) ||
        (c === 'tr' && (name === 'tr' || name === 'tbody' || name === 'thead' || name === 'tfoot')) ||
        ((c === 'td' || c === 'th') && (name === 'td' || name === 'th' || name === 'tr' ||
          name === 'tbody' || name === 'thead' || name === 'tfoot')) ||
        (c === 'option' && (name === 'option' || name === 'optgroup')) ||
        (c === 'optgroup' && name === 'optgroup') ||
        ((c === 'thead' || c === 'tbody' || c === 'tfoot') &&
          (name === 'thead' || name === 'tbody' || name === 'tfoot')) ||
        ((c === 'caption' || c === 'colgroup') && TABLE_PART_PARENTS[name] && name !== 'col');
      if (!closes) break;
      // An element of the enclosing context can never be closed by markup
      // that is built as a separate piece.
      if (cur.base) { fail('<' + name + '> implicitly closes the enclosing <' + c + '>'); break; }
      pop();
    }
    const cur = top();
    // An open <p> (or list item) further down the stack is closed too.
    if (P_CLOSING_TAGS.has(name)) {
      for (let k = stack.length - 1; k >= 0; k--) {
        const s = stack[k];
        if (s.ns || BUTTON_SCOPE_BOUNDARY.has(s.tag)) break;
        if (s.tag === 'p') {
          if (s.base || !HTML_CAPS.pscope) fail('<' + name + '> closes an open <p> through <' + top().tag + '>');
          break;
        }
      }
    }
    if (name === 'li' || name === 'dd' || name === 'dt') {
      for (let k = stack.length - 1; k >= 0; k--) {
        const s = stack[k];
        if (s.ns) break;
        const same = name === 'li' ? s.tag === 'li' : (s.tag === 'dd' || s.tag === 'dt');
        if (same) {
          if (s.base || !HTML_CAPS.pscope) fail('<' + name + '> closes an open <' + s.tag + '> through <' + top().tag + '>');
          break;
        }
        if (LIST_ITEM_STOP.has(s.tag)) break;
      }
    }
    if (HEADING_TAGS.has(name) && cur && !cur.ns && HEADING_TAGS.has(cur.tag) &&
        (cur.base || !HTML_CAPS.heading)) {
      fail('<' + name + '> inside an open heading');
    }
    if (name === 'a' || name === 'button' || name === 'form' || name === 'nobr' || name === 'select') {
      for (let k = stack.length - 1; k >= 0; k--) {
        if (stack[k].ns) break;
        if (stack[k].tag === name) {
          if (stack[k].base || !HTML_CAPS.nested) fail('nested <' + name + '>');
          break;
        }
        if (name === 'button' && BUTTON_SCOPE_BOUNDARY.has(stack[k].tag)) break;
      }
    }
    // Table structure.
    if (TABLE_PART_PARENTS[name]) {
      if (!cur) {
        // A helper's markup is validated again inside each caller's context.
        if (!(opts && opts.anyContext)) {
          res.needsContext = name;
          fail('<' + name + '> at the top level needs the receiver element as parsing context');
        }
      } else if (cur.tag === 'template') {
        // any table part is allowed directly inside a template
      } else if (TABLE_PART_PARENTS[name].indexOf(cur.tag) < 0 || cur.ns) {
        if (cur.base && !cur.ns && cur.tag === 'table' && name === 'tr' && stack.length === base.length) {
          res.impliedTbody = true;
        }
        if (!(HTML_CAPS.table && (cur.base ? HTML_CAPS.context : true))) {
          fail('<' + name + '> inside <' + cur.tag + '> (implied table structure)');
        }
      }
    } else if (cur && !cur.ns && TABLE_CONTEXT_TAGS.has(cur.tag) && !TABLE_PASSTHROUGH_TAGS.has(name)) {
      if (!(name === 'input' && tok.attrs.some(a => a.name === 'type' && a.value.toLowerCase() === 'hidden')) &&
          !HTML_CAPS.table) {
        fail('<' + name + '> directly inside <' + cur.tag + '> (foster parenting)');
      }
    }
    if (cur && !cur.ns && cur.tag === 'select' && !HTML_CAPS.select &&
        name !== 'option' && name !== 'optgroup' && name !== 'hr' && !TABLE_PASSTHROUGH_TAGS.has(name)) {
      fail('<' + name + '> inside <select>');
    }
    if (cur && !cur.ns && cur.tag === 'option' && !HTML_CAPS.select) {
      for (let k = stack.length - 1; k >= 0; k--) {
        if (stack[k].tag === 'select') { fail('<' + name + '> inside <select>'); break; }
      }
    }
    if (cur && !cur.ns && cur.tag === 'optgroup' && !HTML_CAPS.select &&
        name !== 'option' && !TABLE_PASSTHROUGH_TAGS.has(name)) {
      for (let k = stack.length - 1; k >= 0; k--) {
        if (stack[k].tag === 'select') { fail('<' + name + '> inside <select>'); break; }
      }
    }

    res.shape.push([stack.length, name]);
    if (name === 'svg' || name === 'math') {
      if (tok.type !== 'self') stack.push({ tag: name, ns: name === 'svg' ? SVG_NS : MATHML_NS });
      continue;
    }
    if (VOID_TAGS.has(name)) continue;
    if (RAW_TEXT_TAGS.has(name)) {
      // The tokenizer delivers the raw content as one text token followed by
      // the end tag; keep the element open so the end tag matches it.
      stack.push({ tag: name, ns: null });
      afterNewlineSensitive = name === 'textarea';
      continue;
    }
    stack.push({ tag: name, ns: null });
    afterNewlineSensitive = name === 'pre';
  }

  for (let k = base.length; k < stack.length; k++) res.open.push(stack[k].tag);
  res.endsBelow = res.minDepth < base.length;
  if (!knownCtx && !res.hazard) {
    // Unknown receiver: nothing more to check; table parts at the top level
    // were rejected above because their fate depends on the context element.
  }
  return res;
}

function treeShape(root, depth0) {
  const out = [];
  const stack = [];
  const kids = root.children || [];
  for (let i = kids.length - 1; i >= 0; i--) stack.push({ node: kids[i], depth: depth0 });
  while (stack.length > 0) {
    const { node, depth } = stack.pop();
    if (!node || node.type !== 'element') continue;
    out.push([depth, node.tag]);
    const ch = node.children || [];
    for (let i = ch.length - 1; i >= 0; i--) stack.push({ node: ch[i], depth: depth + 1 });
  }
  return out;
}

function sameShape(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) {
    if (a[i][0] !== b[i][0] || a[i][1] !== b[i][1]) return false;
  }
  return true;
}

// The children of the innermost chain element after parsing `src` inside
// `chain`.
function parseInChain(src, chain) {
  const last = chain && chain.length ? chain[chain.length - 1] : null;
  if (!last) return html.parse(src);
  if (HTML_CAPS.context) {
    if (last.ns) {
      const ns = last.ns === SVG_NS ? 'svg' : (last.ns === MATHML_NS ? 'mathml' : 'html');
      return htmlParseWithContext(src, { tag: last.tag, namespace: ns });
    }
    return htmlParseWithContext(src, last.tag);
  }
  if (last.ns) {
    // Foreign content is tokenized differently (self-closing tags, raw
    // text, namespaces): parse inside a foreign root and unwrap it.
    const rootTag = last.ns === SVG_NS ? 'svg' : 'math';
    const root = html.parse('<' + rootTag + '>' + src + '</' + rootTag + '>');
    const wrap = root.children && root.children.length === 1 ? root.children[0] : null;
    if (!wrap || wrap.type !== 'element' || wrap.tag !== rootTag) throw new Error('foreign content escapes its root');
    return { type: 'fragment', children: wrap.children || [] };
  }
  // Without fragment-context support the simple builder is context free for
  // the inputs scanMarkup accepts, so parse the markup on its own.
  return html.parse(src);
}

// checkedParse(src, chain) → { root } | { hazard }
// Parse markup only when the tree builder is known to produce the browser's
// tree for it.
function checkedParse(src, chain, opts) {
  const scan = scanMarkup(src, chain, opts);
  if (scan.hazard) return { hazard: scan.hazard, scan };
  let root;
  try {
    root = parseInChain(src, chain);
  } catch (e) {
    return { hazard: 'HTML parser failed: ' + (e && e.message), scan };
  }
  if (!sameShape(scan.shape, treeShape(root, (chain || []).length))) {
    return { hazard: 'markup needs HTML tree-construction rules the static parser does not implement', scan };
  }
  return { root, scan };
}

// canonTree(root) — canonical string of a parsed tree. Adjacent text is
// concatenated, so trees that differ only in how text is split compare equal.
function canonTree(root) {
  const parts = [];
  const stack = [{ node: root, close: null }];
  while (stack.length > 0) {
    const fr = stack.pop();
    if (fr.close !== null) { parts.push(fr.close); continue; }
    const node = fr.node;
    if (!node) continue;
    if (node.type === 'text') {
      parts.push(node.value.replace(/[\u0001\u0002]/g, ''));
      continue;
    }
    if (node.type === 'comment') { parts.push('\u0001!' + node.value + '\u0002'); continue; }
    if (node.type === 'doctype') continue;
    if (node.type === 'element') {
      let open = '\u0001<' + node.tag + (node.namespace ? '@' + node.namespace : '');
      const seen = new Set();
      for (const a of node.attrList || []) {
        if (seen.has(a.name)) continue;
        seen.add(a.name);
        open += ' ' + a.name + '=' + JSON.stringify(a.value);
      }
      parts.push(open + '\u0002');
      stack.push({ node: null, close: '\u0001/' + node.tag + '\u0002' });
    }
    const ch = node.children || [];
    for (let i = ch.length - 1; i >= 0; i--) stack.push({ node: ch[i], close: null });
  }
  return parts.join('');
}

// --- Per-file conversion context -------------------------------------------

class ConversionRetry extends Error {}


function sliceSynExpr(fc, sp, sliceFn) {
  if (!sp) return '';
  const raw = typeof sliceFn === 'function' ? sliceFn(sp.start, sp.end) : fc.slice(sp.start, sp.end);
  const s = raw.trim();
  return sp.isSeq ? '(' + s + ')' : s;
}

function createFileContext(jsSource, filename, trace, options, carry) {
  const fileTag = filename || '<input>.js';
  const astCache = Object.create(null);
  let ast = null;
  let scopes = null;
  const pre = options && options.preParsed;
  if (pre && (pre.src == null || pre.src === jsSource) && pre.ast && pre.scopes) {
    ast = pre.ast;
    scopes = pre.scopes;
    astCache.ast = ast;
    astCache.scopes = scopes;
  } else {
    const isMod = (options && options.scriptKind === 'module') || /\.mjs$/i.test(fileTag);
    const parsed = AST.parseAndAnalyze(jsSource, fileTag, { trace, sourceType: isMod ? 'module' : 'script' });
    if (parsed) {
      ast = parsed.ast;
      scopes = parsed.scopes;
      astCache.ast = ast;
      astCache.scopes = scopes;
    } else {
      ast = null;
      scopes = null;
    }
  }
  let reserved = null;
  const ensureReserved = () => {
    if (reserved) return reserved;
    reserved = new Set(options.reservedNames || []);
    if (scopes) for (const n of scopes.allNames) reserved.add(n);
    // Names that only occur inside strings or comments are reserved too: a
    // helper named like text in the file would be confusing even when legal.
    // Match only `_`-prefixed identifiers (bounded on the left) instead of
    // scanning every identifier in large minified libraries.
    const idRe = /_[A-Za-z0-9_$]*/g;
    let m;
    while ((m = idRe.exec(jsSource)) !== null) {
      if (m.index > 0) {
        const prev = jsSource.charCodeAt(m.index - 1);
        const isIdPrev = (prev >= 48 && prev <= 57) || (prev >= 65 && prev <= 90) ||
          (prev >= 97 && prev <= 122) || prev === 95 || prev === 36;
        if (isIdPrev) continue;
      }
      reserved.add(m[0]);
    }
    return reserved;
  };
  const identifiers = scopes ? scopes.allNames : ensureReserved();
  const fixedNames = Object.create(null);
  const helpers = Object.create(null);
  const present = Object.create(null);
  let lineStarts = null;

  const fc = {
    src: jsSource,
    file: fileTag,
    filename,
    astCache,
    ast,
    scopes,
    trace,
    options,
    diagnostics: [],
    twins: new Map(),
    twinInserts: [],
    deferredChecks: [],
    blacklist: carry.blacklist,
    staticEnv: scopes ? { scopes, mayBe: (trace && trace.mayBe) || null, budget: 20000 } : null,
    // Conversions of sinks that lie inside code another conversion copies
    // (a callback, a loop body, an interpolated expression): copied source
    // text always carries them.
    innerReps: [],
    addInnerEdit(rep) {
      if (rep) fc.innerReps.push(rep);
      return rep;
    },
    text(node, sliceFn) {
      const raw = typeof sliceFn === 'function' ? sliceFn(node.start, node.end) : fc.slice(node.start, node.end);
      return parenthesizeIfSeq(node, raw);
    },
    slice(start, end) {
      return fc.innerReps.length ? applyReplacements(jsSource, start, end, fc.innerReps) : jsSource.slice(start, end);
    },
    // A name that is free everywhere in this file (and in every other file
    // of the project when the caller supplied `reservedNames`).
    fixed(base) {
      if (fixedNames[base]) return fixedNames[base];
      let name = base;
      // Only identifiers that really occur in code can clash; text in
      // strings/comments does not make `base` unusable.
      for (let i = 1; identifiers.has(name) || (options.reservedNames && options.reservedNames.has &&
          options.reservedNames.has(name)) || isTakenFixed(name); i++) {
        name = base + i;
      }
      fixedNames[base] = name;
      return name;
    },
    isFree(name) { return !ensureReserved().has(name) && !isTakenFixed(name); },
    helper(kind) {
      if (!helpers[kind]) {
        // A previous conversion of this file may already have added the
        // helper: reuse it only when it is, structurally, the same function.
        const base = RUNTIME_HELPERS[kind].base;
        const b = scopes ? scopes.rootScope.vars.get(base) : null;
        if (b && b.kind === 'function' && b.declCount === 1 && b.fnNode &&
            jsSource.slice(b.fnNode.start, b.fnNode.end) === helperSource(kind, base, options)) {
          helpers[kind] = base;
          present[kind] = true;
        } else {
          helpers[kind] = fc.fixed(base);
        }
      }
      return helpers[kind];
    },
    usedHelpers() {
      const out = Object.create(null);
      for (const k in helpers) if (!present[k]) out[k] = helpers[k];
      return out;
    },
    dropHelper(kind) { delete helpers[kind]; },
    pos(offset) {
      if (!lineStarts) lineStarts = lineStartsOf(jsSource);
      let lo = 0;
      let hi = lineStarts.length - 1;
      while (lo < hi) {
        const mid = (lo + hi + 1) >> 1;
        if (lineStarts[mid] <= offset) lo = mid; else hi = mid - 1;
      }
      return { line: lo + 1, col: offset - lineStarts[lo] + 1 };
    },
    diag(kind, code, span, message, detail) {
      const start = span && span.start != null ? span.start : 0;
      const end = span && span.end != null ? span.end : start;
      const p = fc.pos(start);
      const d = { kind, code, file: fileTag, line: p.line, col: p.col, start, end, message };
      if (detail) d.detail = detail;
      fc.diagnostics.push(d);
      return d;
    },
  };
  function isTakenFixed(name) {
    for (const k in fixedNames) if (fixedNames[k] === name) return true;
    return false;
  }
  return fc;
}

// Per-site temporaries: `prefix + n`, skipping every identifier of the file.
function createTempAllocator(fc) {
  const counters = Object.create(null);
  return function temp(prefix) {
    for (;;) {
      const n = counters[prefix] || 0;
      counters[prefix] = n + 1;
      const name = prefix + n;
      if (fc.isFree(name)) return name;
    }
  };
}

// --- HTML-valued expressions → parts -----------------------------------------
//
// An expression whose value reaches an HTML sink is flattened into parts:
//
//   { k: 'lit',  value }
//   { k: 'dyn',  node, hint }            arbitrary expression
//   { k: 'cond', node, mode, test, cons: Part[], alt: Part[] }
//                                         `?:`, `||`, `&&`, `??`
//   { k: 'loop', node, array, cb | helper, thisArg }
//                                         `array.map(cb).join("")`
//   { k: 'call', node, binding }          call of a local function
//
// `hint` records how the original converts the piece to a string: 'default'
// (`+` concatenation) or 'string' (template literal substitution).

function matchMapJoin(fc, node) {
  if (!node || node.type !== 'CallExpression' || node.optional) return null;
  const jc = node.callee;
  if (!jc || jc.type !== 'MemberExpression' || jc.optional || AST.memberName(jc) !== 'join') return null;
  const jArgs = node.arguments || [];
  if (jArgs.length > 1) return null;
  let sep = ',';
  if (jArgs.length === 1) {
    const a0 = jArgs[0];
    if (!a0 || a0.type === 'SpreadElement') return null;
    if (a0.type === 'Identifier' && a0.name === 'undefined' && fc.scopes && fc.scopes.resolve(a0) === null) {
      sep = ',';
    } else {
      const lit = HtmlTemplates.isPureStringLiteral(a0);
      if (lit === null) return null;
      sep = lit;
    }
  }
  const mapCall = jc.object;
  if (!mapCall || mapCall.type !== 'CallExpression' || mapCall.optional) return null;
  const mc = mapCall.callee;
  if (!mc || mc.type !== 'MemberExpression' || mc.optional || mc.computed) return null;
  const mName = AST.memberName(mc);
  const args = mapCall.arguments || [];
  if (args.some(a => a.type === 'SpreadElement')) return null;

  let isArrayFrom = false;
  let arrayNode = null;
  let cb = null;
  let thisArg = null;
  if (mName === 'map') {
    if (args.length < 1 || args.length > 2) return null;
    arrayNode = mc.object;
    cb = args[0];
    thisArg = args[1] || null;
  } else if (mName === 'from' && mc.object && mc.object.type === 'Identifier' &&
      mc.object.name === 'Array' && (!fc.scopes || fc.scopes.resolve(mc.object) === null)) {
    // ECMA-262 §23.1.2.1: Array.from(items, mapfn[, thisArg]).join(sep)
    if (args.length < 2 || args.length > 3) return null;
    isArrayFrom = true;
    arrayNode = args[0];
    cb = args[1];
    thisArg = args[2] || null;
  } else {
    return null;
  }

  if (AST.isFunctionNode(cb)) {
    if (cb.async || cb.generator) return null;
    if (isArrayFrom) {
      const ps = cb.params || [];
      if (ps.length > 2 || ps.some(p => p && p.type === 'RestElement')) return null;
    }
    return { k: 'loop', node, array: arrayNode, cb, helper: null, thisArg, sep, isArrayFrom };
  }
  if (cb && cb.type === 'Identifier' && !thisArg) {
    const b = fc.scopes.resolve(cb);
    if (b && AST.isSingleAssignment(b) && b.fnNode && !fc.blacklist.has(b.fnNode)) {
      return { k: 'loop', node, array: arrayNode, cb: null, helper: b, thisArg: null, sep, isArrayFrom };
    }
  }
  return null;
}

const HTML_ENTITY_LITERAL_RE = /^&(?:#[0-9]{1,7}|#x[0-9a-fA-F]{1,6}|[a-zA-Z][a-zA-Z0-9]{1,31});$/;
const ESCAPER_FOLLOWUP_SAFE_CHARS = new Set(['<', '>', '"', "'", '/', '`']);

function getMutatedPropsByBinding(fc) {
  if (fc.mutatedPropsByBinding) return fc.mutatedPropsByBinding;
  const map = new Map();
  fc.mutatedPropsByBinding = map;
  if (!fc.ast || !fc.scopes) return map;
  const mark = (idNode, prop) => {
    if (!idNode || idNode.type !== 'Identifier') return;
    const b = fc.scopes.resolve(idNode);
    if (!b) return;
    let set = map.get(b);
    if (set === '*') return;
    if (prop === '*') { map.set(b, '*'); return; }
    if (!set) { set = new Set(); map.set(b, set); }
    set.add(prop);
  };
  const stack = [fc.ast];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || typeof n !== 'object') continue;
    if (n.type === 'AssignmentExpression' || n.type === 'UpdateExpression') {
      const target = n.type === 'AssignmentExpression' ? n.left : n.argument;
      if (target && target.type === 'MemberExpression' && target.object && target.object.type === 'Identifier') {
        const pn = AST.memberName(target);
        mark(target.object, pn != null ? pn : '*');
      }
    } else if (n.type === 'UnaryExpression' && n.operator === 'delete' &&
        n.argument && n.argument.type === 'MemberExpression' &&
        n.argument.object && n.argument.object.type === 'Identifier') {
      const pn = AST.memberName(n.argument);
      mark(n.argument.object, pn != null ? pn : '*');
    } else if (n.type === 'CallExpression' && n.callee && n.callee.type === 'MemberExpression' &&
        !n.callee.computed && n.callee.object && n.callee.object.type === 'Identifier' &&
        n.callee.object.name === 'Object' && fc.scopes.resolve(n.callee.object) === null) {
      const om = AST.memberName(n.callee);
      if ((om === 'defineProperty' || om === 'defineProperties' || om === 'assign' || om === 'setPrototypeOf') &&
          n.arguments && n.arguments[0] && n.arguments[0].type === 'Identifier') {
        mark(n.arguments[0], '*');
      }
    }
    const keys = Object.keys(n);
    for (let i = 0; i < keys.length; i++) {
      const k = keys[i];
      if (k === 'parent' || k === 'loc' || k === 'start' || k === 'end') continue;
      const v = n[k];
      if (!v || typeof v !== 'object') continue;
      if (Array.isArray(v)) {
        for (let j = 0; j < v.length; j++) if (v[j] && typeof v[j] === 'object') stack.push(v[j]);
      } else if (typeof v.type === 'string') {
        stack.push(v);
      }
    }
  }
  return map;
}

function isBindingPropMutated(fc, binding, propName) {
  const map = getMutatedPropsByBinding(fc);
  const entry = map.get(binding);
  if (!entry) return false;
  return entry === '*' || entry.has(propName);
}

function parseSimpleEscaperRegex(pattern, flags) {
  if (typeof pattern !== 'string' || typeof flags !== 'string') return null;
  if (flags.indexOf('g') < 0 || flags.indexOf('i') >= 0) return null;
  const out = [];
  const seen = new Set();
  const add = (ch) => {
    if (!seen.has(ch)) { seen.add(ch); out.push(ch); }
  };
  if (pattern.length === 1) {
    if (/[.*+?^${}()|[\]\\]/.test(pattern)) return null;
    add(pattern);
    return out;
  }
  if (pattern.length === 2 && pattern[0] === '\\') {
    const c = pattern[1];
    if (/[dDwWsSbBpPkKuUxXc0-9]/.test(c)) return null;
    add(c);
    return out;
  }
  if (pattern.length >= 3 && pattern[0] === '[' && pattern[pattern.length - 1] === ']') {
    const body = pattern.slice(1, -1);
    if (!body || body[0] === '^') return null;
    for (let i = 0; i < body.length; i++) {
      let ch = body[i];
      if (ch === '\\') {
        if (i + 1 >= body.length) return null;
        const nx = body[++i];
        if (/[dDwWsSbBpPkKuUxXc0-9]/.test(nx)) return null;
        ch = nx;
      } else if (ch === ']' || ch === '[') {
        return null;
      } else if (ch === '-' && i > 0 && i < body.length - 1) {
        return null;
      }
      add(ch);
    }
    return out.length > 0 ? out : null;
  }
  return null;
}

function isValidEntityForChar(ent, ch) {
  if (typeof ent !== 'string' || !HTML_ENTITY_LITERAL_RE.test(ent)) return false;
  return html.decodeEntities(ent, false) === ch;
}

function extractSingleReturnExpr(fnNode) {
  if (!fnNode || !fnNode.body) return null;
  if (fnNode.body.type !== 'BlockStatement') return fnNode.body;
  const stmts = fnNode.body.body || [];
  let ret = null;
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    if (!s || s.type === 'EmptyStatement') continue;
    if (ret !== null) return null;
    if (s.type !== 'ReturnStatement' || !s.argument) return null;
    ret = s.argument;
  }
  return ret;
}

function verifyEscaperReplacement(fc, repNode, matchedChars) {
  if (!repNode || !matchedChars || matchedChars.length === 0) return false;
  if (repNode.type === 'Literal' && typeof repNode.value === 'string') {
    return matchedChars.length === 1 && isValidEntityForChar(repNode.value, matchedChars[0]);
  }
  if (!AST.isFunctionNode(repNode) || repNode.async || repNode.generator) return false;
  const params = repNode.params || [];
  if (params.length !== 1 || !params[0] || params[0].type !== 'Identifier') return false;
  const chName = params[0].name;
  const bodyExpr = extractSingleReturnExpr(repNode);
  if (!bodyExpr) return false;

  // Subcase 1: table lookup `map[c]` (or `({ '&': '&amp;', ... })[c]`).
  if (bodyExpr.type === 'MemberExpression' && bodyExpr.computed && !bodyExpr.optional &&
      bodyExpr.property && bodyExpr.property.type === 'Identifier' && bodyExpr.property.name === chName) {
    let objExpr = null;
    if (bodyExpr.object && bodyExpr.object.type === 'ObjectExpression') {
      objExpr = bodyExpr.object;
    } else if (bodyExpr.object && bodyExpr.object.type === 'Identifier' && fc.scopes) {
      const mb = fc.scopes.resolve(bodyExpr.object);
      if (mb && AST.isSingleAssignment(mb) && mb.initNode && mb.initNode.type === 'ObjectExpression' &&
          !getMutatedPropsByBinding(fc).has(mb)) {
        objExpr = mb.initNode;
      }
    }
    if (!objExpr) return false;
    const table = Object.create(null);
    for (const prop of objExpr.properties || []) {
      if (!prop || prop.type !== 'Property' || prop.kind !== 'init' || prop.computed) return false;
      let keyStr = null;
      if (prop.key && prop.key.type === 'Literal' && typeof prop.key.value === 'string') keyStr = prop.key.value;
      else if (prop.key && prop.key.type === 'Identifier') keyStr = prop.key.name;
      else return false;
      if (!prop.value || prop.value.type !== 'Literal' || typeof prop.value.value !== 'string') return false;
      table[keyStr] = prop.value.value;
    }
    for (let i = 0; i < matchedChars.length; i++) {
      const ch = matchedChars[i];
      if (!Object.prototype.hasOwnProperty.call(table, ch)) return false;
      if (!isValidEntityForChar(table[ch], ch)) return false;
    }
    return true;
  }

  // Subcase 2: conditional chain `c === "&" ? "&amp;" : c === "<" ? "&lt;" : ...`.
  if (bodyExpr.type === 'ConditionalExpression') {
    const remaining = new Set(matchedChars);
    let cur = bodyExpr;
    while (cur && cur.type === 'ConditionalExpression') {
      const t = cur.test;
      if (!t || t.type !== 'BinaryExpression' || (t.operator !== '===' && t.operator !== '==')) return false;
      let litCh = null;
      if (t.left && t.left.type === 'Identifier' && t.left.name === chName &&
          t.right && t.right.type === 'Literal' && typeof t.right.value === 'string') {
        litCh = t.right.value;
      } else if (t.right && t.right.type === 'Identifier' && t.right.name === chName &&
          t.left && t.left.type === 'Literal' && typeof t.left.value === 'string') {
        litCh = t.left.value;
      } else {
        return false;
      }
      if (!cur.consequent || cur.consequent.type !== 'Literal' || typeof cur.consequent.value !== 'string') {
        return false;
      }
      if (!isValidEntityForChar(cur.consequent.value, litCh)) return false;
      remaining.delete(litCh);
      cur = cur.alternate;
    }
    if (remaining.size === 0) return true;
    if (remaining.size === 1 && cur && cur.type === 'Literal' && typeof cur.value === 'string') {
      for (const only of remaining) return isValidEntityForChar(cur.value, only);
    }
    return false;
  }
  return false;
}

function classifyEscaperBase(fc, node, paramName) {
  if (!node) return null;
  if (node.type === 'Identifier' && node.name === paramName) return 'raw';
  if (node.type === 'CallExpression' && !node.optional &&
      node.callee && node.callee.type === 'Identifier' && node.callee.name === 'String' &&
      (!fc.scopes || fc.scopes.resolve(node.callee) === null) &&
      node.arguments && node.arguments.length === 1) {
    const a0 = node.arguments[0];
    if (a0 && a0.type === 'Identifier' && a0.name === paramName) return 'string';
    if (a0 && a0.type === 'LogicalExpression' &&
        a0.left && a0.left.type === 'Identifier' && a0.left.name === paramName &&
        a0.right && a0.right.type === 'Literal' && a0.right.value === '') {
      if (a0.operator === '??') return 'nullishEmpty';
      if (a0.operator === '||') return 'falsyEmpty';
    }
  }
  if (node.type === 'LogicalExpression' &&
      node.left && node.left.type === 'Identifier' && node.left.name === paramName &&
      node.right && node.right.type === 'Literal' && node.right.value === '') {
    if (node.operator === '??') return 'nullishEmpty';
    if (node.operator === '||') return 'falsyEmpty';
  }
  if (node.type === 'BinaryExpression' && node.operator === '+') {
    const emptyLeft = node.left && node.left.type === 'Literal' && node.left.value === '';
    const emptyRight = node.right && node.right.type === 'Literal' && node.right.value === '';
    const other = emptyLeft ? node.right : (emptyRight ? node.left : null);
    if (other) {
      if (other.type === 'Identifier' && other.name === paramName) return 'string';
      if (other.type === 'LogicalExpression' &&
          other.left && other.left.type === 'Identifier' && other.left.name === paramName &&
          other.right && other.right.type === 'Literal' && other.right.value === '') {
        if (other.operator === '??') return 'nullishEmpty';
        if (other.operator === '||') return 'falsyEmpty';
      }
    }
  }
  return null;
}

function analyzeHtmlEscaperFn(fc, fnNode) {
  if (!fnNode || !AST.isFunctionNode(fnNode)) return null;
  const memo = fc.htmlEscaperMemo || (fc.htmlEscaperMemo = new Map());
  if (memo.has(fnNode)) return memo.get(fnNode);
  memo.set(fnNode, null);
  if (fnNode.async || fnNode.generator) return null;
  const params = fnNode.params || [];
  if (params.length !== 1 || !params[0] || params[0].type !== 'Identifier') return null;
  const paramName = params[0].name;
  const retExpr = extractSingleReturnExpr(fnNode);
  if (!retExpr) return null;

  const stepsRev = [];
  let cur = retExpr;
  while (cur && cur.type === 'CallExpression' && !cur.optional &&
      cur.callee && cur.callee.type === 'MemberExpression' && !cur.callee.computed && !cur.callee.optional) {
    const mName = AST.memberName(cur.callee);
    if ((mName !== 'replace' && mName !== 'replaceAll') || !cur.arguments || cur.arguments.length !== 2) break;
    stepsRev.push({ method: mName, pat: cur.arguments[0], rep: cur.arguments[1] });
    cur = cur.callee.object;
  }
  if (stepsRev.length === 0) return null;
  const coercion = classifyEscaperBase(fc, cur, paramName);
  if (!coercion) return null;

  const covered = new Set();
  for (let i = stepsRev.length - 1; i >= 0; i--) {
    const st = stepsRev[i];
    const isFirst = i === stepsRev.length - 1;
    let chars = null;
    if (st.pat && st.pat.type === 'Literal' && st.pat.regex) {
      chars = parseSimpleEscaperRegex(st.pat.regex.pattern, st.pat.regex.flags);
    } else if (st.method === 'replaceAll' && st.pat && st.pat.type === 'Literal' &&
        typeof st.pat.value === 'string' && st.pat.value.length === 1) {
      chars = [st.pat.value];
    }
    if (!chars || chars.length === 0) return null;
    if (!verifyEscaperReplacement(fc, st.rep, chars)) return null;
    if (isFirst) {
      if (chars.indexOf('&') < 0) return null;
    } else {
      for (let ci = 0; ci < chars.length; ci++) {
        if (!ESCAPER_FOLLOWUP_SAFE_CHARS.has(chars[ci])) return null;
      }
    }
    for (let ci = 0; ci < chars.length; ci++) covered.add(chars[ci]);
  }
  if (!covered.has('&') || !covered.has('<')) return null;
  const res = { exactInverse: true, coercion, covered };
  memo.set(fnNode, res);
  return res;
}

function resolveImmutableObjectMethod(fc, memberNode) {
  if (!fc || !fc.scopes || !memberNode || memberNode.type !== 'MemberExpression' ||
      memberNode.computed || memberNode.optional ||
      !memberNode.object || memberNode.object.type !== 'Identifier') {
    return null;
  }
  const b = fc.scopes.resolve(memberNode.object);
  const propName = AST.memberName(memberNode);
  if (!b || !propName || !AST.isSingleAssignment(b) || !b.initNode ||
      b.initNode.type !== 'ObjectExpression' || isBindingPropMutated(fc, b, propName)) {
    return null;
  }
  const props = b.initNode.properties || [];
  let found = null;
  let isShorthandMethod = false;
  for (let i = 0; i < props.length; i++) {
    const pr = props[i];
    if (!pr) continue;
    if (pr.type === 'SpreadElement') { found = null; isShorthandMethod = false; continue; }
    if (pr.type === 'Property' && pr.kind === 'init' && !pr.computed) {
      const kn = pr.key && pr.key.type === 'Identifier' ? pr.key.name
        : (pr.key && pr.key.type === 'Literal' && typeof pr.key.value === 'string' ? pr.key.value : null);
      if (kn === propName) {
        found = AST.isFunctionNode(pr.value) ? pr.value : null;
        isShorthandMethod = !!pr.method;
      }
    }
  }
  if (!found) return null;
  return {
    name: b.name + '_' + propName,
    fnNode: found,
    declStmtRoot: b.declarator || b.initNode,
    isShorthandMethod,
  };
}

function fnUsesThisOrSuper(fnNode) {
  if (!fnNode) return true;
  const stack = [];
  if (Array.isArray(fnNode.params)) {
    for (let i = 0; i < fnNode.params.length; i++) stack.push(fnNode.params[i]);
  }
  if (fnNode.body) stack.push(fnNode.body);
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || typeof n !== 'object') continue;
    if (n.type === 'ThisExpression' || n.type === 'Super') return true;
    if (n !== fnNode && (n.type === 'FunctionDeclaration' || n.type === 'FunctionExpression')) continue;
    const keys = Object.keys(n);
    for (let i = 0; i < keys.length; i++) {
      const k = keys[i];
      if (k === 'parent' || k === 'loc' || k === 'start' || k === 'end') continue;
      const v = n[k];
      if (!v || typeof v !== 'object') continue;
      if (Array.isArray(v)) {
        for (let j = 0; j < v.length; j++) if (v[j] && typeof v[j] === 'object') stack.push(v[j]);
      } else if (typeof v.type === 'string') {
        stack.push(v);
      }
    }
  }
  return false;
}

function matchHtmlEscaperCall(fc, node) {
  if (!node || node.type !== 'CallExpression' || node.optional) return null;
  const args = node.arguments || [];
  if (args.length !== 1 || !args[0] || args[0].type === 'SpreadElement') return null;
  if (!fc.scopes) return null;
  let fnNode = null;
  if (node.callee && node.callee.type === 'Identifier') {
    const b = fc.scopes.resolve(node.callee);
    if (b && AST.isSingleAssignment(b) && b.fnNode) fnNode = b.fnNode;
  } else if (node.callee && node.callee.type === 'MemberExpression') {
    const m = resolveImmutableObjectMethod(fc, node.callee);
    if (m) fnNode = m.fnNode;
  }
  if (!fnNode) return null;
  const info = analyzeHtmlEscaperFn(fc, fnNode);
  if (!info) return null;
  return { arg: args[0], coercion: info.coercion, covered: info.covered };
}

function matchArrayLiteralJoin(fc, node) {
  if (!node || node.type !== 'CallExpression' || node.optional) return null;
  const jc = node.callee;
  if (!jc || jc.type !== 'MemberExpression' || jc.optional || AST.memberName(jc) !== 'join') return null;
  if (!jc.object || jc.object.type !== 'ArrayExpression') return null;
  const elems = jc.object.elements || [];
  for (let i = 0; i < elems.length; i++) {
    if (elems[i] && elems[i].type === 'SpreadElement') return null;
  }
  const args = node.arguments || [];
  if (args.length > 1) return null;
  let sep = ',';
  if (args.length === 1) {
    const a0 = args[0];
    if (!a0 || a0.type === 'SpreadElement') return null;
    if (a0.type === 'Identifier' && a0.name === 'undefined' && fc.scopes.resolve(a0) === null) {
      sep = ',';
    } else {
      const lit = HtmlTemplates.isPureStringLiteral(a0);
      if (lit === null) return null;
      sep = lit;
    }
  }
  return { elements: elems, sep };
}

// isStringExpr(fc, node) — the expression certainly evaluates to a string, so
// a `+` it takes part in is a concatenation (never an addition).
function isStringExpr(fc, rootNode) {
  if (!rootNode) return false;
  const memo = fc.stringMemo || (fc.stringMemo = new Map());
  if (memo.has(rootNode)) return memo.get(rootNode);
  let finalResult = false;
  const stack = [{
    kind: 'eval',
    node: rootNode,
    deliver: (v) => { finalResult = v; },
  }];
  while (stack.length > 0) {
    const fr = stack.pop();
    if (fr.kind === 'eval') {
      const node = fr.node;
      if (!node) { fr.deliver(false); continue; }
      if (memo.has(node)) { fr.deliver(memo.get(node)); continue; }
      memo.set(node, false); // cycles (recursive helpers) count as unknown
      switch (node.type) {
        case 'Literal': {
          const r = typeof node.value === 'string';
          memo.set(node, r);
          fr.deliver(r);
          break;
        }
        case 'TemplateLiteral':
          memo.set(node, true);
          fr.deliver(true);
          break;
        case 'BinaryExpression':
          if (node.operator !== '+') {
            memo.set(node, false);
            fr.deliver(false);
          } else {
            stack.push({
              kind: 'or',
              node,
              children: [node.right, node.left],
              idx: 0,
              lastVal: false,
              deliver: fr.deliver,
            });
          }
          break;
        case 'ConditionalExpression':
          stack.push({
            kind: 'and',
            node,
            children: [node.consequent, node.alternate],
            idx: 0,
            lastVal: true,
            deliver: fr.deliver,
          });
          break;
        case 'AssignmentExpression':
          if (node.operator !== '=') {
            memo.set(node, false);
            fr.deliver(false);
          } else {
            stack.push({
              kind: 'and',
              node,
              children: [node.right],
              idx: 0,
              lastVal: true,
              deliver: fr.deliver,
            });
          }
          break;
        case 'Identifier': {
          const sv = HtmlTemplates.staticValue(node, fc.staticEnv);
          const r = !!(sv && sv.values && sv.values.length > 0 && sv.values.every(v => typeof v === 'string'));
          memo.set(node, r);
          fr.deliver(r);
          break;
        }
        case 'CallExpression': {
          const c = node.callee;
          if (!c || node.optional) {
            memo.set(node, false);
            fr.deliver(false);
            break;
          }
          if (c.type === 'MemberExpression' && !c.optional) {
            const m = AST.memberName(c);
            // Array.prototype.join and String.prototype methods of string receivers.
            if (m === 'join' && node.arguments.length <= 1 &&
                (c.object.type === 'CallExpression' || c.object.type === 'ArrayExpression')) {
              memo.set(node, true);
              fr.deliver(true);
              break;
            }
            if (m === 'toUpperCase' || m === 'toLowerCase' || m === 'trim' || m === 'concat' || m === 'repeat' ||
                m === 'slice' || m === 'replace') {
              stack.push({
                kind: 'and',
                node,
                children: [c.object],
                idx: 0,
                lastVal: true,
                deliver: fr.deliver,
              });
              break;
            }
            memo.set(node, false);
            fr.deliver(false);
            break;
          }
          if (c.type !== 'Identifier') {
            memo.set(node, false);
            fr.deliver(false);
            break;
          }
          const b = fc.scopes.resolve(c);
          if (b === null && c.name === 'String') {
            memo.set(node, true);
            fr.deliver(true);
            break;
          }
          if (!b || !AST.isSingleAssignment(b) || !b.fnNode || b.fnNode.async || b.fnNode.generator || !b.fnNode.body) {
            memo.set(node, false);
            fr.deliver(false);
            break;
          }
          const fn = b.fnNode;
          if (fn.body.type !== 'BlockStatement') {
            stack.push({
              kind: 'and',
              node,
              children: [fn.body],
              idx: 0,
              lastVal: true,
              deliver: fr.deliver,
            });
            break;
          }
          const rets = ownReturnStatements(fn);
          if (rets.length === 0 || !alwaysReturnsValue(fn.body) || !rets.every(x => !!x.argument)) {
            memo.set(node, false);
            fr.deliver(false);
            break;
          }
          stack.push({
            kind: 'and',
            node,
            children: rets.map(x => x.argument),
            idx: 0,
            lastVal: true,
            deliver: fr.deliver,
          });
          break;
        }
        default:
          memo.set(node, false);
          fr.deliver(false);
      }
    } else if (fr.kind === 'or') {
      if (fr.lastVal) {
        memo.set(fr.node, true);
        fr.deliver(true);
        continue;
      }
      if (fr.idx >= fr.children.length) {
        memo.set(fr.node, false);
        fr.deliver(false);
        continue;
      }
      const child = fr.children[fr.idx++];
      stack.push(fr);
      stack.push({
        kind: 'eval',
        node: child,
        deliver: (v) => { fr.lastVal = v; },
      });
    } else if (fr.kind === 'and') {
      if (!fr.lastVal) {
        memo.set(fr.node, false);
        fr.deliver(false);
        continue;
      }
      if (fr.idx >= fr.children.length) {
        memo.set(fr.node, true);
        fr.deliver(true);
        continue;
      }
      const child = fr.children[fr.idx++];
      stack.push(fr);
      stack.push({
        kind: 'eval',
        node: child,
        deliver: (v) => { fr.lastVal = v; },
      });
    }
  }
  return finalResult;
}

// opt.mode says how the consumer of the whole expression converts a
// non-string value: 'value' (an `innerHTML` setter: null → ""), 'join'
// (`Array.prototype.join`: null and undefined → ""), 'concat' (the value is
const LOCATION_READONLY_PROPS = new Set([
  'origin', 'href', 'pathname', 'search', 'hash', 'host', 'hostname', 'protocol', 'port',
]);

function isUnconditionalDeclBefore(binding, useNode) {
  if (!binding || !binding.declarator || !binding.initNode || !binding.scope || !binding.scope.node) return false;
  if (binding.kind !== 'const' && binding.kind !== 'let' && binding.kind !== 'var') return false;
  if (!AST.isSingleAssignment(binding)) return false;
  if (typeof binding.declarator.end !== 'number' || typeof useNode.start !== 'number') return false;
  if (binding.declarator.end >= useNode.start) return false;
  const sn = binding.scope.node;
  if (useNode.start < sn.start || useNode.end > sn.end) return false;
  const body = (sn.type === 'Program' || sn.type === 'BlockStatement')
    ? sn.body
    : (sn.body && sn.body.type === 'BlockStatement' ? sn.body.body : null);
  if (!Array.isArray(body)) return false;
  for (let i = 0; i < body.length; i++) {
    const st = body[i];
    if (!st || st.type !== 'VariableDeclaration') continue;
    const decls = st.declarations || [];
    for (let di = 0; di < decls.length; di++) {
      if (decls[di] === binding.declarator) return true;
    }
  }
  return false;
}

function isSimplePureNode(node) {
  let cur = node;
  while (cur) {
    if (cur.type === 'Identifier' || cur.type === 'Literal' || cur.type === 'ThisExpression') return true;
    if (cur.type === 'MemberExpression' && !cur.computed && !cur.optional) {
      cur = cur.object;
      continue;
    }
    if (cur.type === 'CallExpression' && !cur.optional &&
        cur.callee && cur.callee.type === 'MemberExpression' &&
        !cur.callee.computed && !cur.callee.optional &&
        cur.callee.object && cur.callee.object.type === 'Identifier' && cur.callee.object.name === 'document' &&
        cur.callee.property && cur.callee.property.type === 'Identifier' &&
        (cur.callee.property.name === 'getElementById' || cur.callee.property.name === 'querySelector') &&
        Array.isArray(cur.arguments) && cur.arguments.length === 1 &&
        cur.arguments[0] && cur.arguments[0].type === 'Literal' && typeof cur.arguments[0].value === 'string') {
      return true;
    }
    return false;
  }
  return false;
}

function isImmediatelyPrecedingDecl(fc, binding, useNode) {
  if (!fc || !fc.scopes || !binding || !binding.declarator || !binding.scope || !binding.scope.node || !useNode) {
    return false;
  }
  const sn = binding.scope.node;
  const body = (sn.type === 'Program' || sn.type === 'BlockStatement')
    ? sn.body
    : (sn.body && sn.body.type === 'BlockStatement' ? sn.body.body : null);
  if (!Array.isArray(body) || body.length < 2) return false;
  let declIdx = -1;
  for (let i = 0; i < body.length; i++) {
    const st = body[i];
    if (!st || st.type !== 'VariableDeclaration') continue;
    const decls = st.declarations || [];
    if (decls.length > 0 && decls[decls.length - 1] === binding.declarator) {
      declIdx = i;
      break;
    }
  }
  if (declIdx < 0 || declIdx + 1 >= body.length) return false;
  const nextStmt = body[declIdx + 1];
  if (!nextStmt || nextStmt.type !== 'ExpressionStatement' || !nextStmt.expression) return false;
  if (useNode.start < nextStmt.start || useNode.end > nextStmt.end) return false;
  const expr = nextStmt.expression;
  if (expr.type === 'AssignmentExpression') {
    return isSimplePureNode(expr.left);
  }
  if (expr.type === 'CallExpression' && !expr.optional && isSimplePureNode(expr.callee)) {
    const args = expr.arguments || [];
    for (let i = 0; i < args.length; i++) {
      const a = args[i];
      if (!a) continue;
      if (useNode.start >= a.start && useNode.end <= a.end) return true;
      if (!isSimplePureNode(a)) return false;
    }
  }
  return false;
}

const ATTR_FRAGMENT_LIT_RE = /[A-Za-z_:-]\s*=\s*["']/;

function canInlineHtmlTemplateBinding(fc, binding, useNode) {
  if (!isUnconditionalDeclBefore(binding, useNode)) return false;
  const init = binding.initNode;
  const isConcatShape =
    (init.type === 'BinaryExpression' && init.operator === '+' && isStringExpr(fc, init)) ||
    init.type === 'TemplateLiteral' ||
    init.type === 'ConditionalExpression' ||
    (init.type === 'LogicalExpression' && (init.operator === '||' || init.operator === '&&' || init.operator === '??')) ||
    (init.type === 'CallExpression' && !!matchArrayLiteralJoin(fc, init));
  if (!isConcatShape) return false;
  let hasHtmlLit = false;
  let hasAttrLit = false;
  const stack = [init];
  const seen = new Set();
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || typeof n !== 'object') continue;
    if (seen.has(n)) continue;
    seen.add(n);
    if (n.type === 'Literal') {
      if (n.regex) return false;
      if (typeof n.value === 'string') {
        if (n.value.indexOf('<') >= 0) hasHtmlLit = true;
        if (init.type === 'ConditionalExpression' && ATTR_FRAGMENT_LIT_RE.test(n.value)) hasAttrLit = true;
      }
      continue;
    }
    if (n.type === 'BinaryExpression') {
      if (n.operator !== '+' && n.operator !== '===' && n.operator !== '!==') return false;
      stack.push(n.right, n.left);
      continue;
    }
    if (n.type === 'ConditionalExpression') {
      stack.push(n.alternate, n.consequent, n.test);
      continue;
    }
    if (n.type === 'LogicalExpression') {
      stack.push(n.right, n.left);
      continue;
    }
    if (n.type === 'UnaryExpression') {
      if (n.operator === '!' || n.operator === 'typeof' || n.operator === '+' || n.operator === '-') {
        stack.push(n.argument);
        continue;
      }
      return false;
    }
    if (n.type === 'TemplateLiteral') {
      const qs = n.quasis || [];
      for (let i = 0; i < qs.length; i++) {
        const ck = qs[i] && qs[i].value ? qs[i].value.cooked : '';
        if (typeof ck === 'string') {
          if (ck.indexOf('<') >= 0) hasHtmlLit = true;
          if (init.type === 'ConditionalExpression' && ATTR_FRAGMENT_LIT_RE.test(ck)) hasAttrLit = true;
        }
      }
      const ex = n.expressions || [];
      for (let i = 0; i < ex.length; i++) stack.push(ex[i]);
      continue;
    }
    if (n.type === 'CallExpression') {
      const aj = matchArrayLiteralJoin(fc, n);
      if (aj) {
        if (aj.sep && aj.sep.indexOf('<') >= 0) hasHtmlLit = true;
        for (let i = 0; i < aj.elements.length; i++) {
          if (aj.elements[i] != null) stack.push(aj.elements[i]);
        }
        continue;
      }
      const esc = matchHtmlEscaperCall(fc, n);
      if (esc) {
        stack.push(esc.arg);
        continue;
      }
      if (!n.optional && n.callee && n.callee.type === 'MemberExpression') {
        const m = resolveImmutableObjectMethod(fc, n.callee);
        if (m && !fc.blacklist.has(m.fnNode) && !fnUsesThisOrSuper(m.fnNode) &&
            !(n.arguments || []).some(a => a && a.type === 'SpreadElement')) {
          const fnBody = m.fnNode.body;
          const stmts = fnBody && fnBody.type === 'BlockStatement' ? (fnBody.body || []) : null;
          const simplePure = fnBody && (
            fnBody.type === 'TemplateLiteral' ||
            (stmts && stmts.length > 0 && stmts.length <= 4 &&
              stmts.every(st => st && (st.type === 'VariableDeclaration' || st.type === 'ReturnStatement' || st.type === 'EmptyStatement')) &&
              stmts[stmts.length - 1] && stmts[stmts.length - 1].type === 'ReturnStatement' &&
              stmts[stmts.length - 1].argument &&
              (stmts[stmts.length - 1].argument.type === 'TemplateLiteral' ||
               (stmts[stmts.length - 1].argument.type === 'BinaryExpression' && stmts[stmts.length - 1].argument.operator === '+')))
          );
          if (simplePure) {
            const args = n.arguments || [];
            for (let i = 0; i < args.length; i++) if (args[i]) stack.push(args[i]);
            continue;
          }
        }
      }
      return false;
    }
    if (n.type === 'Identifier') {
      const rb = fc.scopes.resolve(n);
      if (!rb) {
        if (n.name === 'undefined') continue;
        return false;
      }
      if (!AST.isSingleAssignment(rb)) return false;
      if (rb.kind !== 'param' && !isUnconditionalDeclBefore(rb, binding.declarator)) return false;
      const sv = HtmlTemplates.staticValue(n, fc.staticEnv);
      if (sv && sv.values && sv.values.length === 1 && typeof sv.values[0] === 'string') {
        if (sv.values[0].indexOf('<') >= 0) hasHtmlLit = true;
        if (init.type === 'ConditionalExpression' && ATTR_FRAGMENT_LIT_RE.test(sv.values[0])) hasAttrLit = true;
      }
      continue;
    }
    if (n.type === 'MemberExpression') {
      if (n.computed || n.optional) return false;
      if (n.object && n.object.type === 'Identifier' && n.object.name === 'location' &&
          fc.scopes.resolve(n.object) === null &&
          n.property && n.property.type === 'Identifier' &&
          LOCATION_READONLY_PROPS.has(n.property.name)) {
        continue;
      }
      // Allow non-computed, non-optional property chains rooted at a
      // single-assignment local/param or `this` (e.g. `item.title`, `user.profile.name`)
      // when `binding` is declared in the statement immediately preceding
      // `useNode` with no intervening statements that could mutate the object.
      if (isImmediatelyPrecedingDecl(fc, binding, useNode)) {
        let cur = n;
        let chainOk = true;
        while (cur && cur.type === 'MemberExpression') {
          if (cur.computed || cur.optional || !cur.property || cur.property.type !== 'Identifier') {
            chainOk = false;
            break;
          }
          cur = cur.object;
        }
        if (chainOk && cur) {
          if (cur.type === 'ThisExpression') {
            continue;
          }
          if (cur.type === 'Identifier') {
            const rb = fc.scopes.resolve(cur);
            if (rb && AST.isSingleAssignment(rb) &&
                (rb.kind === 'param' || isUnconditionalDeclBefore(rb, binding.declarator))) {
              continue;
            }
          }
        }
      }
      return false;
    }
    return false;
  }
  return hasHtmlLit || hasAttrLit;
}

// concatenated) or 'arg' (a DOMString argument: ToString).
// Pieces below the top level are always in a concatenation.
function flattenHtmlExpr(fc, root, opt) {
  const structure = !opt || opt.structure !== false;
  const rootMode = (opt && opt.mode) || 'value';
  const rootOut = [];
  const tasks = [{
    mode: rootMode,
    out: rootOut,
    stack: [{ node: root, hint: rootMode === 'arg' ? 'tostring' : 'default', top: true }],
  }];
  while (tasks.length > 0) {
    const task = tasks[tasks.length - 1];
    if (task.stack.length === 0) {
      tasks.pop();
      continue;
    }
    const mode = task.mode;
    const out = task.out;
    const stack = task.stack;
    const nullText = (top, v) => {
      const m = top ? mode : 'concat';
      if (v === null) return (m === 'concat' || m === 'arg') ? 'null' : '';
      return m === 'join' ? '' : 'undefined';
    };
    const pushLit = (value) => {
      if (value === '') return;
      const last = out[out.length - 1];
      if (last && last.k === 'lit') last.value += value;
      else out.push({ k: 'lit', value });
    };
    const item = stack.pop();
    if (item.lit !== undefined) { pushLit(item.lit); continue; }
    const { node, hint, top } = item;
    if (!node) continue;
    if (node.type === 'BinaryExpression' && node.operator === '+' && isStringExpr(fc, node)) {
      stack.push({ node: node.right, hint: 'default', top: false });
      stack.push({ node: node.left, hint: 'default', top: false });
      continue;
    }
    if (node.type === 'TemplateLiteral') {
      const quasis = node.quasis || [];
      const exprs = node.expressions || [];
      for (let i = quasis.length - 1; i >= 0; i--) {
        if (i < exprs.length) stack.push({ node: exprs[i], hint: 'string', top: false });
        const cooked = quasis[i] && quasis[i].value ? quasis[i].value.cooked : '';
        stack.push({ lit: cooked == null ? '' : cooked });
      }
      continue;
    }
    const sub = top ? (mode === 'arg' ? 'concat' : mode) : 'concat';
    if (node.type === 'Literal' && !node.regex) {
      if (typeof node.value === 'string') { pushLit(node.value); continue; }
      if (node.value === null) { pushLit(nullText(top, null)); continue; }
      if (typeof node.value === 'number' || typeof node.value === 'boolean') {
        pushLit(String(node.value));
        continue;
      }
    }
    if (structure && node.type === 'ConditionalExpression') {
      const consOut = [];
      const altOut = [];
      out.push({
        k: 'cond', node, mode: '?:', test: node.test, hint, coerce: sub,
        cons: consOut,
        alt: altOut,
      });
      tasks.push({
        mode: sub,
        out: altOut,
        stack: [{ node: node.alternate, hint: sub === 'arg' ? 'tostring' : 'default', top: true }],
      });
      tasks.push({
        mode: sub,
        out: consOut,
        stack: [{ node: node.consequent, hint: sub === 'arg' ? 'tostring' : 'default', top: true }],
      });
      continue;
    }
    if (structure && node.type === 'LogicalExpression' &&
        (node.operator === '||' || node.operator === '&&' || node.operator === '??')) {
      if (node.operator === '||' && node.left && node.left.type !== 'Identifier' &&
          isStringExpr(fc, node.left)) {
        const leftOut = [];
        const rightOut = [];
        out.push({
          k: 'cond', node, mode: '||-tpl', test: node.left, hint, coerce: sub,
          cons: leftOut,
          alt: rightOut,
        });
        tasks.push({
          mode: sub,
          out: rightOut,
          stack: [{ node: node.right, hint: sub === 'arg' ? 'tostring' : 'default', top: true }],
        });
        tasks.push({
          mode: sub,
          out: leftOut,
          stack: [{ node: node.left, hint: sub === 'arg' ? 'tostring' : 'default', top: true }],
        });
        continue;
      }
      const self = {
        k: 'dyn', node: node.left, hint, coerce: sub, tempOf: null,
        falsy: node.operator === '&&', nullish: node.operator === '??' ? false : undefined,
      };
      const restOut = [];
      const part = {
        k: 'cond', node, mode: node.operator, test: node.left, hint, coerce: sub,
        cons: node.operator === '&&' ? restOut : [self],
        alt: node.operator === '&&' ? [self] : restOut,
      };
      self.tempOf = part;
      out.push(part);
      tasks.push({
        mode: sub,
        out: restOut,
        stack: [{ node: node.right, hint: sub === 'arg' ? 'tostring' : 'default', top: true }],
      });
      continue;
    }
    if (node.type === 'CallExpression') {
      const arrJoin = matchArrayLiteralJoin(fc, node);
      if (arrJoin) {
        const elems = arrJoin.elements;
        const sep = arrJoin.sep;
        for (let i = elems.length - 1; i >= 0; i--) {
          if (i < elems.length - 1 && sep !== '') {
            tasks.push({ mode: 'join', out, stack: [{ lit: sep }] });
          }
          if (elems[i] != null) {
            tasks.push({
              mode: 'join',
              out,
              stack: [{ node: elems[i], hint: 'string', top: true }],
            });
          }
        }
        continue;
      }
    }
    if (structure && node.type === 'CallExpression') {
      const loop = matchMapJoin(fc, node);
      if (loop) { loop.hint = hint; loop.coerce = sub; out.push(loop); continue; }
      if (!node.optional && !matchHtmlEscaperCall(fc, node)) {
        if (node.callee && node.callee.type === 'Identifier') {
          const b = fc.scopes.resolve(node.callee);
          if (b && AST.isSingleAssignment(b) && b.fnNode && !fc.blacklist.has(b.fnNode)) {
            out.push({ k: 'call', node, binding: b, hint, coerce: sub });
            continue;
          }
        } else if (node.callee && node.callee.type === 'MemberExpression') {
          const m = resolveImmutableObjectMethod(fc, node.callee);
          if (m && !fc.blacklist.has(m.fnNode) && !fnUsesThisOrSuper(m.fnNode)) {
            out.push({ k: 'call', node, binding: m, hint, coerce: sub });
            continue;
          }
        }
      }
    }
    // A name bound once to a constant (or a pure single-assignment local
    // HTML template concatenation) is part of the static template.
    if (node.type === 'Identifier') {
      const sv = HtmlTemplates.staticValue(node, fc.staticEnv);
      if (sv && sv.values && sv.values.length === 1) {
        const v = sv.values[0];
        // Only when the constant carries characters that mean something to
        // the HTML tokenizer (tags, entities, quotes, or attribute `=`);
        // a plain word stays an ordinary text/attribute expression.
        if (typeof v === 'string' && /[<>&"'`=]/.test(v)) {
          pushLit(v);
          continue;
        }
        if ((v === null || v === undefined) && top && mode !== 'concat' && mode !== 'arg') { pushLit(nullText(top, v)); continue; }
      }
      if (fc.scopes) {
        const b = fc.scopes.resolve(node);
        if (b && canInlineHtmlTemplateBinding(fc, b, node)) {
          stack.push({ node: b.initNode, hint, top });
          continue;
        }
      }
    }
    out.push({ k: 'dyn', node, hint, coerce: sub });
  }
  return rootOut;
}

function partsAreStatic(parts) {
  return parts.every(p => p.k === 'lit');
}

function partsLiteral(parts) {
  return parts.map(p => p.value).join('');
}

function normalizeNewlines(s) {
  return s.indexOf('\r') < 0 ? s : s.replace(/\r\n?/g, '\n');
}

// --- Template construction ---------------------------------------------------
//
// buildTemplate(fc, parts, K) parses the static skeleton of a part list and
// returns a build plan, or { fail, code } when the markup cannot be built
// node by node with a guarantee of producing the browser's tree.
//
// K: {
//   chain:    [{ tag, ns }]   open elements the markup is parsed inside
//   tainted:  bool            the analysis saw untrusted data reach this sink
//   sub:      bool            the markup is one piece of a larger string
//   coerce:   'concat' | 'value' | 'join'
//   scripts:  'inert' | 'live'   innerHTML-style vs document.write-style
// }
//
// Plan nodes:
//   { t: 'el', tag, ns, attrs: [{ name, parts }], kids, raw }
//   { t: 'text', parts }      parts: [{ lit } | { dyn: index }]
//   { t: 'comment', parts }
//   { t: 'slot', index }      markup-producing part (cond / loop / call / runtime)

const UNQUOTED_ATTR_SAFE_RE = /^[^\s"'=<>`]+$/;
// The parser accepts almost any attribute name; setAttribute only XML names.
const SETTABLE_ATTR_NAME_RE = /^[A-Za-z_:][A-Za-z0-9_.:\-]*$/;

function isTaintSensitiveWhere(w) {
  if (!w) return false;
  if (w.w === 'attr') return w.name === 'style' || isUrlAttr(w.name) || isEventAttr(w.name) || w.name === 'srcdoc';
  if (w.w === 'raw') return w.tag === 'style' || w.tag === 'script';
  return false;
}

function classifyDyn(fc, part, K) {
  if (part.falsy) return 'plain';
  const sv = HtmlTemplates.staticValue(part.node, fc.staticEnv);
  part.sv = sv;
  if (K.tainted && isTaintSensitiveWhere(part.where)) return 'untrusted';
  if (HtmlTemplates.isPlainStatic(sv)) return 'plain';
  const esc = matchHtmlEscaperCall(fc, part.node);
  if (esc && part.where) {
    if (part.where.w === 'data' && esc.covered.has('&') && esc.covered.has('<')) {
      part.htmlEscaper = esc;
      return 'plain';
    }
    if (part.where.w === 'attr' &&
        ((part.where.quoted === '"' && esc.covered.has('"')) ||
         (part.where.quoted === "'" && esc.covered.has("'")))) {
      part.htmlEscaper = esc;
      return 'plain';
    }
  }
  if (K.tainted) return 'untrusted';
  return 'markup';
}

function staticMayBeEmpty(sv) {
  if (!sv) return true;
  if (sv.values) return sv.values.some(v => String(v) === '');
  return sv.type === 'string' || !sv.type;
}

const COND_ATTR_FORBIDDEN_TAGS = new Set([
  'script', 'style', 'base', 'meta', 'animate', 'set', 'animatetransform', 'annotation-xml',
]);

function parseCondAttrBranch(fc, branchParts, needLeadWs, needTrailSep, tagName, K) {
  if (!Array.isArray(branchParts)) return null;
  const branchDyn = [];
  let s = '';
  for (let i = 0; i < branchParts.length; i++) {
    const bp = branchParts[i];
    if (!bp) continue;
    if (bp.k === 'lit') {
      s += normalizeNewlines(bp.value);
      continue;
    }
    if (bp.k === 'dyn') {
      s += phText(branchDyn.length);
      branchDyn.push(bp);
      continue;
    }
    return null;
  }
  if (s === '') {
    if (needLeadWs && needTrailSep) return null;
    return { attrs: [], dyn: [] };
  }
  if (branchDyn.length === 0 && isWhitespaceOnly(s)) return { attrs: [], dyn: [] };
  if (needLeadWs && !/^[\t\n\f\r ]/.test(s)) return null;
  if (needTrailSep && !/[\t\n\f\r "']$/.test(s)) return null;
  const probeSrc = '<x ' + s + '>';
  const ptoks = html.tokenize(probeSrc);
  if (ptoks.length !== 1 || ptoks[0].type !== 'start' || ptoks[0].tagName !== 'x' ||
      ptoks[0].end !== probeSrc.length) {
    return null;
  }
  const placed = new Array(branchDyn.length).fill(0);
  const order = [];
  const out = [];
  const seen = new Set();
  for (const a of ptoks[0].attrs || []) {
    if (!a || !a.name || PH_ANY_RE.test(a.name) || !SETTABLE_ATTR_NAME_RE.test(a.name)) return null;
    const dup = seen.has(a.name);
    const attrParts = [];
    let last = 0;
    PH_RE.lastIndex = 0;
    let m;
    while ((m = PH_RE.exec(a.value)) !== null) {
      if (m.index > last) attrParts.push({ lit: a.value.slice(last, m.index) });
      const bi = +m[1];
      if (bi >= branchDyn.length) return null;
      placed[bi]++;
      order.push(bi);
      const dp = branchDyn[bi];
      const w = { w: dup ? 'dupattr' : 'attr', quoted: a.quoted, name: a.name, tag: tagName };
      dp.where = w;
      dp.form = 'text';
      dp.cls = classifyDyn(fc, dp, K);
      if (a.quoted == null) {
        const sv = dp.sv;
        const isOrigin = !!(dp.node && dp.node.type === 'MemberExpression' && !dp.node.computed && !dp.node.optional &&
          dp.node.object && dp.node.object.type === 'Identifier' && dp.node.object.name === 'location' &&
          fc.scopes && fc.scopes.resolve(dp.node.object) === null &&
          dp.node.property && dp.node.property.type === 'Identifier' && dp.node.property.name === 'origin');
        const ok = isOrigin || (sv && (sv.values
          ? sv.values.every(v => UNQUOTED_ATTR_SAFE_RE.test(String(v)))
          : (sv.type === 'number' || sv.type === 'boolean' || sv.type === 'bigint')));
        if (!ok) return null;
      }
      attrParts.push({ dyn: bi });
      last = m.index + m[0].length;
    }
    if (last < a.value.length) attrParts.push({ lit: a.value.slice(last) });
    if (dup) {
      for (const ap of attrParts) {
        if (ap.dyn !== undefined) out.push({ name: null, dropped: true, parts: [ap] });
      }
      continue;
    }
    seen.add(a.name);
    out.push({ name: a.name, quoted: a.quoted, parts: attrParts });
  }
  for (let i = 0; i < branchDyn.length; i++) {
    if (placed[i] !== 1) return null;
  }
  for (let i = 1; i < order.length; i++) {
    if (order[i] < order[i - 1]) return null;
  }
  return { attrs: out, dyn: branchDyn };
}

function tplHasStyleElement(rootTpl) {
  if (!rootTpl) return false;
  const seen = new Set();
  const stack = [rootTpl];
  while (stack.length > 0) {
    const t = stack.pop();
    if (!t || seen.has(t)) continue;
    seen.add(t);
    const nodes = [t.plan || []];
    while (nodes.length > 0) {
      for (const n of nodes.pop()) {
        if (!n || n.t !== 'el') continue;
        if (n.raw === 'style' || String(n.tag || '').toLowerCase() === 'style') return true;
        if (n.kids && n.kids.length) nodes.push(n.kids);
      }
    }
    for (const sub of t.subs || []) {
      if (!sub) continue;
      if (sub.cons) stack.push(sub.cons);
      if (sub.alt) stack.push(sub.alt);
      if (sub.sepTpl) stack.push(sub.sepTpl);
      const inner = sub.body || sub.twin;
      if (inner && Array.isArray(inner.templates)) {
        for (const it of inner.templates) stack.push(it);
      }
    }
  }
  return false;
}

function buildTemplateCore(fc, parts, K) {
  const fail = (why, code) => ({ fail: why, code: code || 'unsupported-markup' });
  const dyn = [];
  const phStart = [];
  let s1 = '';
  for (const p of parts) {
    if (p.k === 'lit') { s1 += normalizeNewlines(p.value); continue; }
    phStart.push(s1.length);
    s1 += phText(dyn.length);
    dyn.push(p);
  }
  if (dyn.length === 0 && s1 === '') {
    return { done: true, tpl: { plan: [], parts, dyn, K, skel: '', empty: true, subs: [] } };
  }

  // Phase 1: where does each piece land in the token stream?
  const where = new Array(dyn.length).fill(null);
  const note = (text, w) => {
    PH_RE.lastIndex = 0;
    let m;
    while ((m = PH_RE.exec(text)) !== null) {
      const i = +m[1];
      if (i < where.length && where[i] === null) where[i] = w;
      else if (i < where.length) where[i] = { w: 'lost' };
    }
  };
  if (dyn.length > 0) {
    let lastStart = null;
    for (const tok of html.tokenize(s1)) {
      if (tok.type === 'text' || tok.type === 'cdata') {
        note(tok.value, tok.raw ? { w: 'raw', tag: lastStart } : { w: 'data' });
      } else if (tok.type === 'comment') {
        // `</` + dynamic piece: the piece supplies an end tag's name (the
        // placeholder itself tokenizes as a bogus comment).
        note(tok.value, tok.bogus && s1.startsWith('</', tok.start) ? { w: 'tag' } : { w: 'comment' });
      } else if (tok.type === 'doctype') {
        note(tok.value, { w: 'lost' });
      } else if (tok.type === 'end') {
        note(s1.slice(tok.start, tok.end), { w: 'tag' });
      } else {
        lastStart = tok.tagName;
        note(tok.tagName, { w: 'tag' });
        const seen = new Set();
        for (const a of tok.attrs || []) {
          const standalone = a.value === '' && a.quoted == null && !seen.has(a.name) &&
            /^\uE000\d+\uE001$/.test(a.name);
          note(a.name, { w: 'attrname', standalone, tag: tok.tagName });
          const dup = seen.has(a.name);
          seen.add(a.name);
          note(a.value, { w: dup ? 'dupattr' : 'attr', quoted: a.quoted, name: a.name, tag: tok.tagName });
        }
      }
    }
  }

  for (let i = 0; i < dyn.length; i++) dyn[i].where = where[i];

  // Phase 2: choose a stand-in per piece and parse the skeleton.
  let s2 = '';
  {
    let di = 0;
    for (const p of parts) {
      if (p.k === 'lit') { s2 += normalizeNewlines(p.value); continue; }
      const i = di++;
      const w = where[i];
      if (!w || w.w === 'lost') return fail('a dynamic piece falls in a position the HTML tokenizer discards');
      if (w.w === 'tag') return fail('dynamic tag name', 'dynamic-tag-name');
      if (w.w === 'attrname') {
        const tagLower = String(w.tag || '').toLowerCase();
        if (w.standalone && p.k === 'cond' && p.mode === '?:' &&
            !COND_ATTR_FORBIDDEN_TAGS.has(tagLower)) {
          const prevCh = phStart[i] > 0 ? s1[phStart[i] - 1] : '';
          const afterIdx = phStart[i] + phText(i).length;
          const nextCh = afterIdx < s1.length ? s1[afterIdx] : '';
          const needLeadWs = prevCh !== '' && !/[\t\n\f\r "']/.test(prevCh);
          const needTrailSep = nextCh !== '' && !/[\t\n\f\r >/]/.test(nextCh);
          const consBr = parseCondAttrBranch(fc, p.cons, needLeadWs, needTrailSep, w.tag, K);
          const altBr = parseCondAttrBranch(fc, p.alt, needLeadWs, needTrailSep, w.tag, K);
          if (consBr && altBr) {
            p.where = w;
            p.form = 'cond-attr';
            p.consAttrs = consBr.attrs;
            p.consDyn = consBr.dyn;
            p.altAttrs = altBr.attrs;
            p.altDyn = altBr.dyn;
            s2 += phText(i);
            continue;
          }
        }
        if (w.standalone && p.k === 'dyn' &&
            !COND_ATTR_FORBIDDEN_TAGS.has(tagLower) &&
            JSA_HTML_ALLOWED_TAG_SET.has(tagLower)) {
          p.where = w;
          p.form = 'dyn-attrs';
          p.cls = classifyDyn(fc, p, K);
          s2 += phText(i);
          continue;
        }
        return fail('dynamic attribute name', 'dynamic-attribute-name');
      }
      p.where = w;
      if (w.w === 'data') {
        if (p.k === 'dyn' && p.forceSlot) {
          p.cls = 'markup';
          p.form = 'slot';
        } else if (p.k === 'dyn') {
          p.cls = classifyDyn(fc, p, K);
          p.form = p.cls === 'markup' ? 'slot' : 'text';
        } else {
          p.form = 'slot';
        }
      } else {
        // Attribute values, comments and raw text take the piece as a string.
        p.form = 'text';
        if (p.k === 'dyn') p.cls = classifyDyn(fc, p, K);
        else {
          p.sv = HtmlTemplates.staticValue(p.node, fc.staticEnv);
          p.cls = (K.tainted && isTaintSensitiveWhere(w))
            ? 'untrusted'
            : (HtmlTemplates.isPlainStatic(p.sv) ? 'plain' : (K.tainted ? 'untrusted' : 'markup'));
        }
        if (w.w === 'attr' && w.quoted == null) {
          const sv = p.sv;
          const isOrigin = !!(p.node && p.node.type === 'MemberExpression' && !p.node.computed && !p.node.optional &&
            p.node.object && p.node.object.type === 'Identifier' && p.node.object.name === 'location' &&
            fc.scopes && fc.scopes.resolve(p.node.object) === null &&
            p.node.property && p.node.property.type === 'Identifier' && p.node.property.name === 'origin');
          const ok = isOrigin || (sv && (sv.values
            ? sv.values.every(v => UNQUOTED_ATTR_SAFE_RE.test(String(v)))
            : (sv.type === 'number' || sv.type === 'boolean' || sv.type === 'bigint')));
          if (!ok) return fail('dynamic piece in an unquoted attribute value', 'dynamic-unquoted-attribute');
        }
        if (w.w === 'comment') {
          const sv = p.sv;
          const ok = sv && (sv.values
            ? sv.values.every(v => !/[<>&]|--/.test(String(v)))
            : (sv.type === 'number' || sv.type === 'boolean' || sv.type === 'bigint'));
          if (!ok) return fail('dynamic piece inside an HTML comment');
        }
        if (w.w === 'raw' && w.tag !== 'script' && w.tag !== 'style' && p.cls === 'markup') {
          return fail('dynamic piece inside <' + w.tag + '> raw text');
        }
      }
      s2 += p.form === 'slot' ? phComment(i) : phText(i);
    }
  }

  const parsed = checkedParse(s2, K.chain, K);
  if (parsed.hazard) {
    const sc = parsed.scan || {};
    const f = fail(parsed.hazard, sc.needsContext ? 'needs-context' : (sc.impliedTbody ? 'needs-tbody' : 'tree-construction'));
    if (sc.needsContext) f.needs = sc.needsContext;
    return f;
  }
  const scan = parsed.scan;
  if (K.sub && scan.strayEnd) return fail('a piece of markup closes an element it did not open', 'unbalanced-piece');
  const hasRuntimeSlot = dyn.some(p => p.k === 'dyn' && p.form === 'slot');
  if (hasRuntimeSlot && (scan.strayEnd || scan.open.some(t => !OPTIONAL_END_TAGS.has(t)))) {
    // `open + text + "</div>"`: the dynamic pieces evidently carry tags that
    // pair with the static ones, so they cannot be parsed on their own.
    return fail('the static markup around a dynamic markup piece is not balanced', 'unbalanced-dynamic-markup');
  }

  // Tree → plan.
  const placed = new Array(dyn.length).fill(0);
  const order = [];
  const splitParts = (value, decode) => {
    const out = [];
    let last = 0;
    PH_RE.lastIndex = 0;
    let m;
    const lit = (s) => { if (s !== '') out.push({ lit: decode ? html.decodeEntities(s, false) : s }); };
    while ((m = PH_RE.exec(value)) !== null) {
      lit(value.slice(last, m.index));
      const i = +m[1];
      placed[i]++;
      order.push(i);
      out.push({ dyn: i });
      last = m.index + m[0].length;
    }
    lit(value.slice(last));
    return out;
  };
  const rootNs = K.chain && K.chain.length ? (K.chain[K.chain.length - 1].ns || null) : null;
  const plan = [];
  let bad = null;
  const work = [{ kids: parsed.root.children || [], idx: 0, out: plan, ns: rootNs, raw: null }];
  while (work.length > 0 && !bad) {
    const fr = work.pop();
    while (fr.idx < fr.kids.length) {
      const child = fr.kids[fr.idx++];
      if (!child) continue;
      if (child.type === 'text') {
        if (child.value === '') continue;
        const decode = fr.raw && RCDATA_TAGS.has(fr.raw) && !HTML_CAPS.rcdata;
        const tp = splitParts(child.value, decode);
        const prev = fr.out[fr.out.length - 1];
        if (prev && prev.t === 'text') prev.parts = prev.parts.concat(tp);
        else if (tp.length) fr.out.push({ t: 'text', parts: tp });
        continue;
      }
      if (child.type === 'comment') {
        PH_RE.lastIndex = 0;
        const whole = PH_RE.exec(child.value);
        if (whole && whole[0].length === child.value.length && dyn[+whole[1]] && dyn[+whole[1]].form === 'slot') {
          placed[+whole[1]]++;
          order.push(+whole[1]);
          fr.out.push({ t: 'slot', index: +whole[1] });
        } else {
          fr.out.push({ t: 'comment', parts: splitParts(child.value, false) });
        }
        continue;
      }
      if (child.type !== 'element') continue;
      if (PH_ANY_RE.test(child.tag)) { bad = fail('dynamic tag name', 'dynamic-tag-name'); break; }
      if (child.tag === 'script' && K.scripts === 'live') {
        bad = fail('the markup contains a <script> element that the original call would execute', 'live-script');
        break;
      }
      const ns = elementNsFor(child.tag, fr.ns);
      const el = { t: 'el', tag: child.tag, ns, attrs: [], kids: [], raw: null };
      const seen = new Set();
      const condAttrNames = new Set();
      for (const a of child.attrList || []) {
        if (PH_ANY_RE.test(a.name)) {
          PH_RE.lastIndex = 0;
          const m = PH_RE.exec(a.name);
          const idx = (m && m[0].length === a.name.length) ? +m[1] : -1;
          const dp = idx >= 0 ? dyn[idx] : null;
          if (dp && dp.form === 'cond-attr' && a.value === '') {
            const filterBranch = (list) => {
              const res = [];
              for (const ba of list) {
                if (ba.dropped) { res.push(ba); continue; }
                if (condAttrNames.has(ba.name)) return null;
                if (seen.has(ba.name)) {
                  for (const bp of ba.parts || []) {
                    if (bp.dyn !== undefined) res.push({ name: null, dropped: true, parts: [bp] });
                  }
                  continue;
                }
                res.push(ba);
              }
              return res;
            };
            const consF = filterBranch(dp.consAttrs);
            const altF = filterBranch(dp.altAttrs);
            if (!consF || !altF) {
              bad = fail('overlapping conditional attributes', 'dynamic-attribute-name');
              break;
            }
            for (const ca of consF) if (!ca.dropped) condAttrNames.add(ca.name);
            for (const aa of altF) if (!aa.dropped) condAttrNames.add(aa.name);
            placed[idx]++;
            order.push(idx);
            el.attrs.push({
              condAttr: true,
              index: idx,
              test: dp.test,
              consAttrs: consF,
              consDyn: dp.consDyn || [],
              altAttrs: altF,
              altDyn: dp.altDyn || [],
            });
            continue;
          }
          if (dp && dp.form === 'dyn-attrs' && a.value === '' && !ns &&
              JSA_HTML_ALLOWED_TAG_SET.has(String(child.tag || '').toLowerCase())) {
            placed[idx]++;
            order.push(idx);
            el.attrs.push({ dynAttrs: true, index: idx });
            continue;
          }
          bad = fail('dynamic attribute name', 'dynamic-attribute-name');
          break;
        }
        if (!SETTABLE_ATTR_NAME_RE.test(a.name)) {
          bad = fail('attribute name ' + JSON.stringify(a.name) + ' cannot be set through setAttribute');
          break;
        }
        if (condAttrNames.has(a.name)) {
          bad = fail('static attribute after conditional attribute with same name', 'dynamic-attribute-name');
          break;
        }
        if (seen.has(a.name)) {
          // Duplicate attribute: the parser drops it, but its pieces are
          // still evaluated by the original expression.
          PH_RE.lastIndex = 0;
          let m;
          while ((m = PH_RE.exec(a.value)) !== null) {
            placed[+m[1]]++;
            order.push(+m[1]);
            el.attrs.push({ name: null, dropped: true, parts: [{ dyn: +m[1] }] });
          }
          continue;
        }
        seen.add(a.name);
        el.attrs.push({ name: a.name, quoted: a.quoted, parts: splitParts(a.value, false) });
      }
      if (bad) break;
      fr.out.push(el);
      if (!ns && RAW_TEXT_TAGS.has(child.tag)) el.raw = child.tag;
      else if (ns && (child.tag === 'script' || child.tag === 'style')) el.raw = child.tag;
      // Depth-first, document order: finish this element before its remaining siblings.
      if (fr.idx < fr.kids.length) work.push(fr);
      const childKids = child.children || [];
      if (childKids.length > 0) {
        work.push({ kids: childKids, idx: 0, out: el.kids, ns: childNsFor(child.tag, ns), raw: el.raw });
      }
      break;
    }
  }
  if (bad) return bad;
  for (let i = 0; i < dyn.length; i++) {
    if (placed[i] !== 1) return fail('a dynamic piece does not survive HTML tokenization unchanged');
  }
  for (let i = 1; i < order.length; i++) {
    if (order[i] < order[i - 1]) {
      return fail('tree construction reorders dynamic pieces', 'tree-construction');
    }
  }

  const tpl = { plan, parts, dyn, K, skel: s2, scan, subs: new Array(dyn.length).fill(null) };

  // Structural pieces: build their own templates and prove that building
  // them separately gives the tree the parser builds for the whole string.
  const slotChains = new Array(dyn.length).fill(null);
  {
    const walk = [{ nodes: plan, chain: K.chain || [] }];
    while (walk.length > 0) {
      const fr = walk.pop();
      for (const n of fr.nodes) {
        if (n.t === 'slot') slotChains[n.index] = fr.chain;
        else if (n.t === 'el') walk.push({ nodes: n.kids, chain: fr.chain.concat([{ tag: n.tag, ns: childNsFor(n.tag, n.ns, n.attrs) }]) });
      }
    }
  }
  return { done: false, tpl, s2, slotChains };
}

function buildTemplate(fc, rootParts, rootK) {
  const fail = (why, code) => ({ fail: why, code: code || 'unsupported-markup' });
  let finalResult = null;
  const stack = [{
    kind: 'build',
    parts: rootParts,
    K: rootK,
    deliver: (v) => { finalResult = v; },
  }];
  while (stack.length > 0) {
    const fr = stack.pop();
    if (fr.kind === 'build') {
      const core = buildTemplateCore(fc, fr.parts, fr.K);
      if (core.fail) return core;
      if (core.done) {
        fr.deliver(core.tpl);
        continue;
      }
      stack.push({
        kind: 'slots',
        tpl: core.tpl,
        s2: core.s2,
        slotChains: core.slotChains,
        parts: fr.parts,
        K: fr.K,
        i: 0,
        deliver: fr.deliver,
      });
      continue;
    }
    if (fr.kind === 'cond_finish') {
      const { tpl, s2, K, i, chain, cons, alt } = fr;
      if (tpl.dyn[i] && tpl.dyn[i].mode === '||-tpl' && tplHasStyleElement(cons)) {
        return fail('left side of || contains a <style> element', 'tree-construction');
      }
      const exC = expandSkeletons(cons);
      const exA = expandSkeletons(alt);
      if (!exC || !exA) return fail('too many markup variants in a conditional', 'tree-construction');
      const bad2 = composeCheck(K, s2, i, exC.concat(exA), chain);
      if (bad2) return fail(bad2, 'tree-construction');
      tpl.subs[i] = { cons, alt };
      continue;
    }
    if (fr.kind === 'slots') {
      const { tpl, s2, slotChains, parts, K } = fr;
      const dyn = tpl.dyn;
      let paused = false;
      while (fr.i < dyn.length) {
        const i = fr.i;
        const p = dyn[i];
        if (p.form !== 'slot') { fr.i++; continue; }
        const chain = slotChains[i];
        if (!chain) return fail('internal: slot without a position');
        const subK = {
          chain, tainted: K.tainted, sub: true, coerce: 'concat', scripts: K.scripts,
          anyContext: K.anyContext && chain.length === 0,
        };
        if (p.k === 'dyn') {
          // Runtime-parsed piece. A table/select/foreign parent parses its
          // content differently, which the helper handles through its context
          // element; nothing to prove statically.
          fr.i++;
          continue;
        }
        if (p.k === 'cond') {
          fr.i++;
          const finish = {
            kind: 'cond_finish',
            tpl,
            s2,
            K,
            i,
            chain,
            cons: null,
            alt: null,
          };
          stack.push(fr);
          stack.push(finish);
          stack.push({
            kind: 'build',
            parts: p.alt,
            K: subK,
            deliver: (v) => { finish.alt = v; },
          });
          stack.push({
            kind: 'build',
            parts: p.cons,
            K: subK,
            deliver: (v) => { finish.cons = v; },
          });
          paused = true;
          break;
        }
        if (p.k === 'loop') {
          const body = p.helper ? twinFor(fc, p.helper, K.tainted, 'join') : inlineCallbackTemplates(fc, p.cb, subK);
          if (!body || body.fail) {
            const f = fail((body && body.fail) || 'map callback does not return an HTML template',
              (body && body.code) || 'unsupported-callback');
            if (body && body.needs) f.needs = body.needs;
            return f;
          }
          const sep = p.sep || '';
          let sepTpl = null;
          if (sep !== '') {
            sepTpl = buildTemplate(fc, [{ k: 'lit', value: sep }], subK);
            if (sepTpl.fail) return fail(sepTpl.fail, sepTpl.code || 'tree-construction');
          }
          const sepSkel = sepTpl ? sepTpl.skel : '';
          const skels = body.skels;
          const combos = [];
          for (const a of skels) {
            combos.push(a + sepSkel + a);
            combos.push(a + sepSkel + a + sepSkel + a);
            for (const b of skels) if (a !== b) combos.push(a + sepSkel + b);
          }
          if (body.pending) {
            fc.deferredChecks.push({ twin: body, K, skel: s2, index: i, chain, loop: true, sepSkel });
          } else {
            const bad2 = composeCheck(K, s2, i, skels.concat(combos), chain);
            if (bad2) return fail(bad2, 'tree-construction');
          }
          if (body.rootRuntime && chainNeedsContext(chain)) {
            return fail('helper output is parsed at run time and needs its parent as context', 'tree-construction');
          }
          tpl.subs[i] = { body, sepTpl };
          fr.i++;
          continue;
        }
        if (p.k === 'call') {
          const twin = twinFor(fc, p.binding, K.tainted, 'concat');
          if (!twin || twin.fail) {
            // Not an HTML helper: its result is an ordinary dynamic string.
            const idx = parts.indexOf(p);
            const demoted = parts.slice();
            demoted[idx] = { k: 'dyn', node: p.node, hint: p.hint, coerce: p.coerce };
            stack.push({
              kind: 'build',
              parts: demoted,
              K,
              deliver: fr.deliver,
            });
            paused = true;
            break;
          }
          if (twin.pending) {
            fc.deferredChecks.push({ twin, K, skel: s2, index: i, chain, loop: false });
          } else {
            const bad2 = composeCheck(K, s2, i, twin.skels, chain);
            if (bad2) return fail(bad2, 'tree-construction');
          }
          if (twin.rootRuntime && chainNeedsContext(chain)) {
            return fail('helper output is parsed at run time and needs its parent as context', 'tree-construction');
          }
          tpl.subs[i] = { twin };
          fr.i++;
          continue;
        }
        fr.i++;
      }
      if (!paused) {
        fr.deliver(tpl);
      }
    }
  }
  return finalResult;
}

// The element a table part must be a child of.
const TABLE_PART_HOME = {
  tr: 'tbody', td: 'tr', th: 'tr', tbody: 'table', thead: 'table', tfoot: 'table',
  caption: 'table', colgroup: 'table', col: 'colgroup',
};

// buildTemplate, and when the receiver's element type is unknown and the
// markup starts with a table part, a second attempt that assumes the
// receiver is the element such markup is written into (`<tr>` → a table
// section). The assumption is recorded on the result as `assumed`.
function buildTemplateAssuming(fc, parts, K, allowAssume) {
  const tpl = buildTemplate(fc, parts, K);
  if (tpl.fail && tpl.code === 'needs-tbody' && K.chain && K.chain.length === 1) {
    // Rows written into a known <table>: the parser wraps them in one
    // implied <tbody>; build them for that tbody and add it at commit.
    const t2 = buildTemplate(fc, parts, Object.assign({}, K, { chain: K.chain.concat([{ tag: 'tbody', ns: null }]) }));
    if (t2.fail) return tpl;
    t2.wrapTbody = true;
    return t2;
  }
  if (!tpl.fail || !allowAssume || tpl.code !== 'needs-context' || (K.chain && K.chain.length) ||
      !TABLE_PART_HOME[tpl.needs]) return tpl;
  const home = TABLE_PART_HOME[tpl.needs];
  const t2 = buildTemplate(fc, parts, Object.assign({}, K, { chain: [{ tag: home, ns: null }] }));
  if (t2.fail) return tpl;
  t2.assumed = home;
  return t2;
}

function chainNeedsContext(chain) {
  const last = chain && chain.length ? chain[chain.length - 1] : null;
  if (!last) return false;
  return !!last.ns || TABLE_CONTEXT_TAGS.has(last.tag) || last.tag === 'select' ||
    RAW_TEXT_TAGS.has(last.tag);
}

// composeCheck — `skel` contains the comment stand-in for piece `index`.
// For every alternative markup string the piece can produce, the tree of the
// whole string must equal the tree of the skeleton with the alternative's own
// tree spliced in at the stand-in. Returns a reason string on mismatch.
function composeCheck(K, skel, index, alternatives, innerChain) {
  const marker = phComment(index);
  const base = checkedParse(skel, K.chain, K);
  if (base.hazard) return base.hazard;
  const baseCanon = canonTree(base.root);
  const markerCanon = '\u0001!' + phText(index) + '\u0002';
  const at = baseCanon.indexOf(markerCanon);
  if (at < 0) return 'internal: stand-in not found';
  const seen = new Set();
  for (const alt of alternatives) {
    if (seen.has(alt)) continue;
    seen.add(alt);
    // Stand-ins inside the alternative use their own numbering; shift them
    // out of the way so they stay opaque markers on both sides.
    const shifted = alt.replace(PH_RE, (m0, d) => PH_OPEN + (100000 + (+d)) + PH_CLOSE);
    const whole = checkedParse(skel.replace(marker, () => shifted), K.chain, K);
    if (whole.hazard) return whole.hazard;
    const piece = checkedParse(shifted, innerChain, innerChain.length === 0 ? K : null);
    if (piece.hazard) return piece.hazard;
    if (piece.scan.strayEnd) return 'a piece of markup closes an element it did not open';
    const expect = baseCanon.slice(0, at) + canonTree(piece.root) + baseCanon.slice(at + markerCanon.length);
    if (canonTree(whole.root) !== expect) {
      return 'a markup piece changes how the surrounding markup is parsed';
    }
  }
  return null;
}

// Every concrete markup string a built template can stand for, with the
// stand-ins of structural pieces expanded (dynamic text / run-time pieces
// stay as opaque markers). Used to prove composition at the use site.
const MAX_SKELETON_VARIANTS = 16;

function expandSkeletons(rootTpl, guard) {
  const active = guard || new Set();
  let finalResult = null;
  const stack = [{
    kind: 'tpl',
    tpl: rootTpl,
    i: 0,
    variants: [rootTpl.skel],
    deliver: (v) => { finalResult = v; },
  }];
  const cleanupActive = () => {
    for (let si = stack.length - 1; si >= 0; si--) {
      if (stack[si].kind === 'apply_alts' && stack[si].leaveBody) {
        active.delete(stack[si].leaveBody);
      }
    }
  };
  while (stack.length > 0) {
    const fr = stack[stack.length - 1];
    if (fr.kind === 'tpl') {
      const tpl = fr.tpl;
      let paused = false;
      while (fr.i < tpl.dyn.length) {
        const i = fr.i;
        const p = tpl.dyn[i];
        if (p.form !== 'slot' || p.k === 'dyn') {
          fr.i++;
          continue;
        }
        const sub = tpl.subs[i];
        fr.i++;
        if (p.k === 'cond') {
          const combineFrame = {
            kind: 'apply_alts',
            tplFrame: fr,
            slotIndex: i,
            isLoop: false,
            leaveBody: null,
            collected: [],
            failed: false,
          };
          stack.push(combineFrame);
          stack.push({
            kind: 'tpl',
            tpl: sub.alt,
            i: 0,
            variants: [sub.alt.skel],
            deliver: (vs) => {
              if (!vs) combineFrame.failed = true;
              else for (let k = 0; k < vs.length; k++) combineFrame.collected.push(vs[k]);
            },
          });
          stack.push({
            kind: 'tpl',
            tpl: sub.cons,
            i: 0,
            variants: [sub.cons.skel],
            deliver: (vs) => {
              if (!vs) combineFrame.failed = true;
              else for (let k = 0; k < vs.length; k++) combineFrame.collected.push(vs[k]);
            },
          });
          paused = true;
          break;
        }
        const body = p.k === 'loop' ? sub.body : sub.twin;
        if (active.has(body)) {
          stack.push({
            kind: 'apply_alts',
            tplFrame: fr,
            slotIndex: i,
            isLoop: false,
            sepSkel: '',
            leaveBody: null,
            collected: [''],
            failed: false,
          });
          paused = true;
          break;
        }
        active.add(body);
        const combineFrame = {
          kind: 'apply_alts',
          tplFrame: fr,
          slotIndex: i,
          isLoop: p.k === 'loop',
          sepSkel: (p.k === 'loop' && sub.sepTpl) ? sub.sepTpl.skel : '',
          leaveBody: body,
          collected: [],
          failed: false,
        };
        stack.push(combineFrame);
        const bodyTpls = body.templates || [];
        for (let ti = bodyTpls.length - 1; ti >= 0; ti--) {
          const bt = bodyTpls[ti];
          stack.push({
            kind: 'tpl',
            tpl: bt,
            i: 0,
            variants: [bt.skel],
            deliver: (vs) => {
              if (!vs) combineFrame.failed = true;
              else for (let k = 0; k < vs.length; k++) combineFrame.collected.push(vs[k]);
            },
          });
        }
        paused = true;
        break;
      }
      if (!paused) {
        stack.pop();
        fr.deliver(fr.variants);
      }
    } else if (fr.kind === 'apply_alts') {
      stack.pop();
      if (fr.leaveBody) active.delete(fr.leaveBody);
      if (fr.failed) {
        cleanupActive();
        return null;
      }
      let alts = fr.collected;
      if (fr.isLoop) {
        const sep = fr.sepSkel || '';
        alts = [''].concat(alts, alts.map(a => a + sep + a));
      }
      const slotIdx = fr.slotIndex;
      alts = Array.from(new Set(alts)).map(a =>
        a.replace(PH_RE, (m0, d) => PH_OPEN + ((slotIdx + 1) * 1000 + (+d % 1000)) + PH_CLOSE));
      const marker = phComment(slotIdx);
      const next = [];
      const curVariants = fr.tplFrame.variants;
      for (const v of curVariants) {
        for (const a of alts) {
          next.push(v.replace(marker, () => a));
          if (next.length > MAX_SKELETON_VARIANTS) {
            cleanupActive();
            return null;
          }
        }
      }
      fr.tplFrame.variants = next;
    }
  }
  return finalResult;
}

// --- Helper functions that return HTML ---------------------------------------
//
// `function row(x) { return "<li>" + x + "</li>"; }` used inside an HTML
// string cannot stay a string producer: its result would have to be parsed
// again. For each such helper a twin is emitted next to it that runs the same
// statements but returns a DocumentFragment built from the returned
// template; converted sinks call the twin instead of the original.

function ownReturnStatements(fn) {
  const out = [];
  AST.traverse(fn.body, (node) => {
    if (node !== fn.body && (AST.isFunctionNode(node) || node.type === 'ClassExpression' ||
        node.type === 'ClassDeclaration')) return false;
    if (node.type === 'ReturnStatement') out.push(node);
  });
  return out;
}

function alwaysReturnsValue(rootStmt) {
  if (!rootStmt) return false;
  const stack = [rootStmt];
  while (stack.length > 0) {
    const stmt = stack.pop();
    if (!stmt) return false;
    if (stmt.type === 'ReturnStatement') {
      if (!stmt.argument) return false;
      continue;
    }
    if (stmt.type === 'ThrowStatement') continue;
    if (stmt.type === 'BlockStatement') {
      const b = stmt.body || [];
      if (b.length === 0) return false;
      stack.push(b[b.length - 1]);
      continue;
    }
    if (stmt.type === 'IfStatement') {
      if (!stmt.alternate) return false;
      stack.push(stmt.alternate, stmt.consequent);
      continue;
    }
    return false;
  }
  return true;
}

function templatesOfFunction(fc, fn, K, mode) {
  const res = { templates: [], returns: [], exprTpl: null, nullSensitive: false, rootRuntime: false };
  const add = (expr) => {
    const parts = flattenHtmlExpr(fc, expr, { mode });
    const tpl = buildTemplate(fc, parts, K);
    if (tpl.fail) return tpl;
    if (parts.length === 1 && parts[0].k === 'dyn') res.nullSensitive = true;
    if (tpl.plan.some(n => n.t === 'slot' && tpl.dyn[n.index].k === 'dyn')) res.rootRuntime = true;
    for (let i = 0; i < tpl.dyn.length; i++) {
      const sub = tpl.subs[i];
      const inner = sub && (sub.twin || sub.body);
      if (inner && inner.rootRuntime && tpl.plan.some(n => n.t === 'slot' && n.index === i)) res.rootRuntime = true;
    }
    res.templates.push(tpl);
    return tpl;
  };
  if (!fn.body) return { fail: 'function has no body' };
  if (fn.body.type !== 'BlockStatement') {
    const tpl = add(fn.body);
    if (tpl.fail) return tpl;
    res.exprTpl = tpl;
    return res;
  }
  for (const ret of ownReturnStatements(fn)) {
    if (!ret.argument) { res.bareReturn = true; continue; }
    const tpl = add(ret.argument);
    if (tpl.fail) return tpl;
    res.returns.push({ node: ret, tpl });
  }
  res.fallsThrough = !alwaysReturnsValue(fn.body);
  return res;
}

function inlineCallbackTemplates(fc, cb, K) {
  const res = templatesOfFunction(fc, cb, K, 'join');
  if (res.fail) return res;
  res.fn = cb;
  res.skels = [];
  for (const t of res.templates) {
    const ex = expandSkeletons(t);
    if (!ex) return { fail: 'too many markup variants in a map callback' };
    res.skels = res.skels.concat(ex);
  }
  // A callback inside the converted statement can use its parent as context.
  res.rootRuntime = false;
  return res;
}

function twinFor(fc, binding, tainted, mode) {
  const fn = binding.fnNode;
  if (!fn || fn.async || fn.generator || !fn.body) return null;
  if (fc.blacklist.has(fn)) return null;
  const key = tainted ? 'tainted' : 'clean';
  let perFn = fc.twins.get(fn);
  if (!perFn) { perFn = {}; fc.twins.set(fn, perFn); }
  let twin = perFn[key];
  if (!twin) {
    twin = perFn[key] = {
      fn, binding, tainted, state: 'building', pending: true, fail: null,
      name: null, templates: [], returns: [], exprTpl: null, skels: [],
    };
    // Where can the twin be declared? Right after the statement that
    // declares the helper, in the same statement list.
    let stmt = binding.declStmtRoot || fn;
    for (;;) {
      const l = fc.scopes.link(stmt);
      const p = l && l.parent;
      if (!p) { stmt = null; break; }
      if (p.type === 'Program' || p.type === 'BlockStatement' || p.type === 'StaticBlock' ||
          p.type === 'SwitchCase') break;
      if (p.type === 'VariableDeclarator' || p.type === 'VariableDeclaration' ||
          p.type === 'ExportNamedDeclaration') { stmt = p; continue; }
      stmt = null;
      break;
    }
    const isDecl = fn.type === 'FunctionDeclaration';
    const declStmt = stmt && !isDecl
      ? (stmt.type === 'ExportNamedDeclaration' ? stmt.declaration : stmt) : null;
    if (!stmt || (!isDecl && (!declStmt || declStmt.type !== 'VariableDeclaration'))) {
      twin.state = 'failed';
      twin.fail = 'helper is not declared in a statement list';
    } else {
      twin.stmt = stmt;
      twin.kind = isDecl ? 'function' : declStmt.kind;
      twin.name = fc.fixed('__frag_' + binding.name + (tainted ? '_text' : ''));
      // The twin's markup is checked against each caller's context, so table
      // parts at its top level are acceptable here.
      const K = { chain: [], anyContext: true, tainted, sub: true, coerce: 'concat', scripts: 'inert' };
      const res = templatesOfFunction(fc, fn, K, 'concat');
      if (res.fail) {
        twin.state = 'failed';
        twin.fail = res.fail;
      } else if (res.bareReturn || res.fallsThrough) {
        twin.state = 'failed';
        twin.fail = 'helper does not return a value on every path';
      } else if (!res.templates.some(t => t.dyn.some(p => p.k !== 'dyn') ||
          t.parts.some(p => p.k === 'lit' && /[<&]/.test(p.value)))) {
        // `function label() { return cfg.label; }` is an ordinary value: it is
        // parsed where it is used, with its parent as context.
        twin.state = 'failed';
        twin.fail = 'helper does not return markup';
      } else {
        Object.assign(twin, res);
        twin.state = 'done';
      }
    }
    twin.pending = false;
    if (twin.state === 'failed') {
      if (twin.usedWhilePending) {
        // Another template already relies on this twin: start over without it.
        fc.blacklist.add(fn);
        throw new ConversionRetry('helper twin failed after use');
      }
    } else {
      for (const t of twin.templates) {
        const ex = expandSkeletons(t);
        if (!ex) {
          twin.state = 'failed';
          twin.fail = 'too many markup variants';
          if (twin.usedWhilePending) {
            fc.blacklist.add(fn);
            throw new ConversionRetry('helper twin failed after use');
          }
          break;
        }
        twin.skels = twin.skels.concat(ex);
      }
    }
  }
  if (twin.state === 'failed') return { fail: twin.fail };
  if (twin.state === 'building') {
    twin.usedWhilePending = true;
    twin.used = true;
    return twin;
  }
  if (mode === 'join' && twin.nullSensitive) {
    return { fail: 'helper may return null/undefined, which join("") and string concatenation render differently' };
  }
  twin.used = true;
  return twin;
}

// --- Plan emission --------------------------------------------------------------



module.exports = {
  elementNsFor,
  childNsFor,
  createElementCall,
  setAttrCall,
  emitAdoptedStyleSheetCall,
  emitStyleSetAttrReplacement,
  RAW_TEXT_TAGS,
  phComment,
  checkedParse,
  ConversionRetry,
  sliceSynExpr,
  createFileContext,
  createTempAllocator,
  isStringExpr,
  flattenHtmlExpr,
  partsAreStatic,
  partsLiteral,
  normalizeNewlines,
  staticMayBeEmpty,
  buildTemplate,
  TABLE_PART_HOME,
  buildTemplateAssuming,
  composeCheck,
  expandSkeletons,
  ownReturnStatements,
};

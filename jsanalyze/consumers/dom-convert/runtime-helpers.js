// dom-convert/runtime-helpers.js — single canonical URL safety policy, shared
// namespace/HTML tag constants, and injected runtime helpers for dom-convert.
//
// Strictly iterative, zero circular requires, public ../../src/index.js only.

'use strict';

const { html, parse } = require('../../src/index.js');

const SVG_NS = 'http://www.w3.org/2000/svg';
const MATHML_NS = 'http://www.w3.org/1998/Math/MathML';
const XLINK_NS = 'http://www.w3.org/1999/xlink';
const XML_NS = 'http://www.w3.org/XML/1998/namespace';
const XMLNS_NS = 'http://www.w3.org/2000/xmlns/';

const VOID_TAGS = new Set(['area', 'base', 'br', 'col', 'embed', 'hr', 'img', 'input', 'link',
  'meta', 'param', 'source', 'track', 'wbr']);
const SVG_HTML_INTEGRATION = new Set(['foreignobject', 'desc', 'title']);
const MATHML_TEXT_INTEGRATION = new Set(['mi', 'mo', 'mn', 'ms', 'mtext', 'annotation-xml']);

function lineStartsOf(source) {
  const starts = [0];
  for (let i = 0; i < source.length; i++) {
    if (source.charCodeAt(i) === 10) starts.push(i + 1);
  }
  return starts;
}

// --- Safety & escaping helpers ------------------------------------------

const URL_ATTRS = new Set([
  'href', 'src', 'action', 'formaction', 'data', 'xlink:href',
  'srcset', 'imagesrcset', 'poster', 'ping', 'background',
]);

function normalizeAttrName(raw) {
  const lower = String(raw || '').toLowerCase();
  const colon = lower.indexOf(':');
  return colon >= 0 ? lower.slice(colon + 1) : lower;
}

function isUrlAttr(name) {
  const lower = String(name || '').toLowerCase();
  if (URL_ATTRS.has(lower)) return true;
  const colon = lower.indexOf(':');
  return colon >= 0 && lower.slice(colon + 1) === 'href';
}

// Active-code and base-URL sinks where arbitrary cross-origin https: URLs
// allow script/plugin execution or relative-URL hijacking; untrusted writes
// must be restricted to same-origin http(s): via __safeOrigin.
function isActiveCodeUrlSink(targetType, elementTag, propName) {
  const t = String(targetType || '');
  const tag = String(elementTag || '').toLowerCase();
  let p = String(propName || '');
  const setAttrM = /^setAttribute(?:NS)?\((.+)\)$/i.exec(p);
  if (setAttrM) p = setAttrM[1];
  const pn = normalizeAttrName(p);
  if (t === 'HTMLScriptElement' || t === 'SVGScriptElement' || tag === 'script') {
    return pn === 'src' || pn === 'href';
  }
  if (t === 'HTMLBaseElement' || tag === 'base') {
    return pn === 'href';
  }
  if (t === 'HTMLObjectElement' || tag === 'object') {
    return pn === 'data';
  }
  if (t === 'HTMLEmbedElement' || tag === 'embed') {
    return pn === 'src';
  }
  return false;
}

function isEventAttr(name) {
  const n = String(name || '').toLowerCase();
  return n.length > 2 && n.slice(0, 2) === 'on';
}

// Escape a JS single-quoted string literal cleanly so untrusted HTML ids,
// attribute names, and CSS properties/values can NEVER break out of quotes.
function jsSingleQuote(s) {
  const str = String(s == null ? '' : s);
  let out = "'";
  for (let i = 0; i < str.length; i++) {
    const c = str[i];
    if (c === '\\') out += '\\\\';
    else if (c === "'") out += "\\'";
    else if (c === '\n') out += '\\n';
    else if (c === '\r') out += '\\r';
    else if (c === '\u2028') out += '\\u2028';
    else if (c === '\u2029') out += '\\u2029';
    else out += c;
  }
  return out + "'";
}

// Normalize a URL attribute value per WHATWG URL parsing rules:
// strip ASCII tabs/newlines/CRs anywhere and trim leading/trailing C0 controls
// and spaces before checking the scheme.
function normalizeUrlSchemeCandidate(val) {
  return String(val == null ? '' : val)
    .replace(/[\t\n\r]+/g, '')
    .replace(/^[\x00-\x20]+/, '');
}

// Single canonical URL scheme allowlist shared by static conversion checks
// (`isDangerousStaticUrl`) and injected runtime helpers (`__safeUrl`, `__jsaHtml`).
// Only explicitly permitted safe schemes (https:, http:, mailto:, tel:), raster
// image data: URLs (png/jpeg/jpg/gif/webp/avif — never svg+xml/html/js), and
// scheme-less relative URLs (no colon or C0 control before '/', '?', or '#')
// are allowed. Every other scheme (javascript:, vbscript:, blob:, file:,
// filesystem:, data:text/html, data:image/svg+xml, custom schemes, etc.) is
// rejected by default.
const ALLOWED_URL_SCHEME_PATTERN_SRC = '^(?:https?|mailto|tel):';
const ALLOWED_MEDIA_URL_SCHEME_PATTERN_SRC = '^https?:';
const SAFE_DATA_IMAGE_PATTERN_SRC = '^data:\\s*image\\/(?:png|jpeg|jpg|gif|webp|avif)(?:\\s*;[^,]*)?,';
const RELATIVE_URL_PATTERN_SRC = '^[^:\\x00-\\x1f/?#]*(?:[/?#]|$)';
const ALLOWED_URL_SCHEME_RE = new RegExp(ALLOWED_URL_SCHEME_PATTERN_SRC, 'i');
const SAFE_DATA_IMAGE_RE = new RegExp(SAFE_DATA_IMAGE_PATTERN_SRC, 'i');
const RELATIVE_URL_RE = new RegExp(RELATIVE_URL_PATTERN_SRC);

// Strict HTML-namespace tag and attribute allowlist for the runtime fragment
// sanitizer (`__jsaHtml`). Blocks active/embedding/form/stylesheet/foreign
// tags (script, style, iframe, object, embed, form, input, link, base, meta,
// svg, math, template, ...) and blocks DOM-clobbering (`id`, `name`),
// CSS-injection (`style`), and handler (`on*`) attributes.
const JSA_HTML_ALLOWED_TAGS =
  'a abbr address article aside audio b bdi bdo blockquote br caption cite code col colgroup ' +
  'data dd del details dfn div dl dt em figcaption figure footer h1 h2 h3 h4 h5 h6 header hgroup ' +
  'hr i img ins kbd li main mark nav ol p picture pre q rp rt ruby s samp search section small ' +
  'source span strong sub summary sup table tbody td tfoot th thead time tr track u ul var video wbr';
const JSA_HTML_ALLOWED_TAG_SET = Object.freeze(new Set(JSA_HTML_ALLOWED_TAGS.split(' ')));
const JSA_HTML_GLOBAL_ATTRS =
  'class title lang dir role hidden tabindex translate spellcheck draggable';
const JSA_SVG_ALLOWED_ATTRS =
  'viewbox width height x y x1 y1 x2 y2 cx cy r rx ry d points transform ' +
  'fill fill-opacity fill-rule stroke stroke-width stroke-opacity stroke-linecap ' +
  'stroke-linejoin stroke-dasharray stroke-dashoffset opacity preserveaspectratio ' +
  'clip-path clip-rule mask marker-start marker-mid marker-end offset stop-color ' +
  'stop-opacity gradientunits gradienttransform patternunits spreadmethod ' +
  'text-anchor dominant-baseline font-family font-size font-weight letter-spacing href';

function isAllowedStaticUrl(val) {
  const norm = normalizeUrlSchemeCandidate(val);
  if (ALLOWED_URL_SCHEME_RE.test(norm)) return true;
  if (SAFE_DATA_IMAGE_RE.test(norm)) return true;
  if (RELATIVE_URL_RE.test(norm)) return true;
  return false;
}

function isDangerousStaticUrl(val) {
  return !isAllowedStaticUrl(val);
}

// Attribute-aware static URL safety check: handles multi-URL attributes
// (`srcset` / `imagesrcset` via WHATWG candidate splitting, `ping` via
// ASCII-whitespace tokens) alongside single-URL attributes.
function isDangerousStaticAttrUrl(attrName, val) {
  const lower = String(attrName || '').toLowerCase();
  if (lower === 'srcset' || lower === 'imagesrcset') {
    const urls = html.parseSrcsetUrls(val);
    return urls.some(u => isDangerousStaticUrl(u));
  }
  if (lower === 'ping') {
    const tokens = String(val == null ? '' : val).split(/[\t\n\f\r ]+/).filter(Boolean);
    return tokens.some(u => isDangerousStaticUrl(u));
  }
  return isDangerousStaticUrl(val);
}

// Validate and classify an extracted inline handler or javascript: URL body
// via `parse()` so a malformed handler never introduces a SyntaxError in
// `<page>.handlers.js`, and benign no-op bodies (`;`, `void(0)`, `return false`,
// `event.preventDefault()`) are identified as inert without re-running analysis.
function isInertHandlerExpr(root) {
  if (!root) return true;
  const stack = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.type === 'Literal' || n.type === 'Identifier' || n.type === 'ThisExpression') {
      continue;
    }
    if (n.type === 'UnaryExpression') {
      if (n.operator === 'void' || n.operator === '!' || n.operator === '+' ||
          n.operator === '-' || n.operator === '~' || n.operator === 'typeof') {
        stack.push(n.argument);
        continue;
      }
      return false;
    }
    if (n.type === 'SequenceExpression' && Array.isArray(n.expressions)) {
      for (let i = 0; i < n.expressions.length; i++) stack.push(n.expressions[i]);
      continue;
    }
    if (n.type === 'CallExpression' && Array.isArray(n.arguments) && n.arguments.length === 0 &&
        n.callee && n.callee.type === 'MemberExpression' && !n.callee.computed &&
        n.callee.object && n.callee.object.type === 'Identifier' && n.callee.object.name === 'event' &&
        n.callee.property && n.callee.property.type === 'Identifier' &&
        (n.callee.property.name === 'preventDefault' ||
         n.callee.property.name === 'stopPropagation' ||
         n.callee.property.name === 'stopImmediatePropagation')) {
      continue;
    }
    return false;
  }
  return true;
}

function classifyHandlerBody(rawBody) {
  const body = String(rawBody == null ? '' : rawBody).trim();
  const wrapped = '(function(event){\n' + body + '\n})';
  try {
    const ast = parse(wrapped, '<handler>.js');
    const st = ast && ast.body && ast.body.length === 1 ? ast.body[0] : null;
    const fn = st && st.type === 'ExpressionStatement' ? st.expression : null;
    if (!(fn && fn.type === 'FunctionExpression' && fn.end >= wrapped.length - 1)) {
      return { valid: false, inert: false };
    }
    const stmts = fn.body && Array.isArray(fn.body.body) ? fn.body.body : null;
    if (!stmts) return { valid: true, inert: false };
    let inert = true;
    for (let i = 0; i < stmts.length; i++) {
      const s = stmts[i];
      if (!s || s.type === 'EmptyStatement') continue;
      if (s.type === 'ExpressionStatement' && isInertHandlerExpr(s.expression)) continue;
      if (s.type === 'ReturnStatement' && isInertHandlerExpr(s.argument)) continue;
      inert = false;
      break;
    }
    return { valid: true, inert };
  } catch (_) {
    return { valid: false, inert: false };
  }
}


// --- Runtime helpers injected into rewritten JS ---------------------------
//
// Each helper is prepended to a rewritten file only when the conversion of
// that file references it. `%NAME%` is replaced by a name that is free in
// the file (see NameAllocator), so a user identifier can never capture or
// replace a helper.

const RUNTIME_HELPERS = {
  // UNTRUSTED URL reaching a navigation or resource-load sink: scheme
  // allowlist. The default list is exactly http: and https: — the set the
  // analyzer itself accepts as a verified navigation guard, so converted
  // code re-analyses with no remaining URL flow. `options.untrustedUrlSchemes`
  // widens it (e.g. ['mailto:', 'tel:', 'sms:', 'blob:']); %EXTRA% is the
  // generated clause. A rejected URL is reported with console.warn and the
  // sink is left untouched.
  nav: {
    base: '__safeNav',
    code: 'function %NAME%(url){var s=String(url);try{var u=new URL(s,location.href);' +
      'if(u.protocol==="https:"||u.protocol==="http:")return s%EXTRA%}catch(e){}' +
      'if(typeof console!=="undefined"&&console.warn)' +
      'console.warn("[dom-convert] blocked untrusted URL (scheme not allowed): "+s.slice(0,64));' +
      'return undefined}',
  },
  // UNTRUSTED URL reaching an active-code or base-URL sink (script.src,
  // base.href, object.data, embed.src, Worker, import, addModule): must be
  // same-origin http(s): so an attacker cannot load cross-origin scripts or
  // hijack relative URLs.
  origin: {
    base: '__safeOrigin',
    code: 'function %NAME%(url){var s=String(url);try{var u=new URL(s,location.href);' +
      'if(u.origin===location.origin&&location.origin!=="null"&&(u.protocol==="https:"||u.protocol==="http:"))return s}catch(e){}' +
      'if(typeof console!=="undefined"&&console.warn)' +
      'console.warn("[dom-convert] blocked untrusted cross-origin active URL: "+s.slice(0,64));' +
      'return undefined}',
  },
  // UNTRUSTED scheme assigned to `.protocol` (location.protocol, a.protocol,
  // area.protocol): `new URL("javascript", location.href)` would treat a
  // scheme-less `"javascript"` string as a relative path with `https:`, so
  // `.protocol` setters require an explicit http/https protocol allowlist.
  protocol: {
    base: '__safeProtocol',
    code: 'function %NAME%(v){var s=String(v).trim();' +
      'if(/^https?:?$/i.test(s))return s;' +
      'if(typeof console!=="undefined"&&console.warn)' +
      'console.warn("[dom-convert] blocked untrusted URL protocol: "+s.slice(0,64));' +
      'return undefined}',
  },
  // Dynamic URL written into a URL attribute of generated markup: strict
  // scheme allowlist permitting only https:, http:, mailto:, tel:, raster
  // image data: URLs (png/jpeg/jpg/gif/webp/avif), and scheme-less relative
  // URLs. Rejects javascript:, vbscript:, blob:, non-raster data:, file:,
  // and any unknown scheme.
  url: {
    base: '__safeUrl',
    code: 'function %NAME%(url){var s=String(url),n=s.replace(/[\\t\\n\\r]+/g,"").replace(/^[\\x00-\\x20]+/,"");' +
      'if(/' + ALLOWED_URL_SCHEME_PATTERN_SRC + '/i.test(n)||/' + SAFE_DATA_IMAGE_PATTERN_SRC + '/i.test(n)||/' + RELATIVE_URL_PATTERN_SRC + '/.test(n))return s;' +
      'if(typeof console!=="undefined"&&console.warn)' +
      'console.warn("[dom-convert] blocked disallowed URL scheme: "+s.slice(0,64));' +
      'return undefined}',
  },
  // UNTRUSTED CSS property value reaching CSSStyleDeclaration.setProperty or
  // a style property assignment: strict token allowlist permitting only ASCII
  // letters, digits, `_`, `#`, `.`, `,`, `%`, `+`, `-`, and space (forbidding
  // `(`, `)`, `;`, `:`, `{`, `}`, `@`, `\`, `/`, `*`, quotes, brackets, and
  // HTML chars). Verified by the engine's general regex alphabet analysis.
  css: {
    base: '__safeCssVal',
    code: 'function %NAME%(v){var s=String(v);' +
      'if(/^[a-zA-Z0-9_#.,%+\\- ]+$/.test(s))return s;' +
      'if(typeof console!=="undefined"&&console.warn)' +
      'console.warn("[dom-convert] blocked untrusted CSS value: "+s.slice(0,64));' +
      'return undefined}',
  },
  // Parse dynamic markup in an inert document in the context of `c` (so
  // subresources do not fetch before sanitization), sanitize with a strict
  // HTML-namespace tag, attribute, and URL-scheme allowlist using prototype
  // getters/methods (immune to HTMLFormElement DOM clobbering and never
  // re-serializing), then adopt back into `d`. Preserves TrustedHTML inputs
  // under `require-trusted-types-for 'script'`.
  html: {
    base: '__jsaHtml',
    code: 'function %NAME%(c,h){' +
      'function gp(p,k){while(p){var o=Object.getOwnPropertyDescriptor(p,k);if(o&&o.get)return o.get;p=Object.getPrototypeOf(p)}}' +
      'function mp(p,k){while(p){var o=Object.getOwnPropertyDescriptor(p,k);if(o&&typeof o.value==="function")return o.value;p=Object.getPrototypeOf(p)}}' +
      'function mk(s){var m=Object.create(null),a=s.split(" "),i;for(i=0;i<a.length;i++)m[a[i]]=1;return m}' +
      'function ss(s){var r=[],i=0,n=s.length,st,u,p;' +
      'while(i<n){while(i<n&&/[\\t\\n\\f\\r ,]/.test(s[i]))i++;if(i>=n)break;' +
      'st=i;while(i<n&&!/[\\t\\n\\f\\r ]/.test(s[i]))i++;u=s.slice(st,i);' +
      'if(u[u.length-1]===","){u=u.replace(/,+$/,"");if(u)r.push(u);continue}' +
      'if(u)r.push(u);p=0;while(i<n){if(s[i]==="(")p++;else if(s[i]===")"&&p>0)p--;else if(s[i]===","&&p===0){i++;break}i++}}return r}' +
      'var TAGS=mk("' + JSA_HTML_ALLOWED_TAGS + '"),' +
      'GATTR=mk("' + JSA_HTML_GLOBAL_ATTRS + '"),' +
      'TATTR={a:mk("href target rel download hreflang type"),' +
      'img:mk("src srcset sizes alt width height loading decoding crossorigin referrerpolicy"),' +
      'source:mk("src srcset sizes type media width height"),' +
      'video:mk("src poster controls loop muted preload width height playsinline crossorigin"),' +
      'audio:mk("src controls loop muted preload crossorigin"),' +
      'track:mk("src kind srclang label default"),' +
      'td:mk("colspan rowspan headers scope abbr"),th:mk("colspan rowspan headers scope abbr"),' +
      'col:mk("span"),colgroup:mk("span"),ol:mk("start reversed type"),li:mk("value"),' +
      'blockquote:mk("cite"),q:mk("cite"),del:mk("cite datetime"),ins:mk("cite datetime"),' +
      'time:mk("datetime"),data:mk("value"),details:mk("open")};' +
      'function okU(u,mode){var vn=String(u).replace(/[\\t\\n\\r]+/g,"").replace(/^[\\x00-\\x20]+/,"");' +
      'if(/' + RELATIVE_URL_PATTERN_SRC + '/.test(vn))return true;' +
      'if(mode==="href")return /' + ALLOWED_URL_SCHEME_PATTERN_SRC + '/i.test(vn);' +
      'if(mode==="media")return /' + ALLOWED_MEDIA_URL_SCHEME_PATTERN_SRC + '/i.test(vn)||/' + SAFE_DATA_IMAGE_PATTERN_SRC + '/i.test(vn);' +
      'return /' + ALLOWED_MEDIA_URL_SCHEME_PATTERN_SRC + '/i.test(vn)}' +
      'var Np=typeof Node==="function"?Node.prototype:null,' +
      'gOd=gp(Np,"ownerDocument"),gNt=gp(Np,"nodeType"),gPn=gp(Np,"parentNode"),' +
      'gLc=gp(Np,"lastChild"),gPs=gp(Np,"previousSibling"),mRc=mp(Np,"replaceChild"),' +
      'd=(c&&(gOd?gOd.call(c):c.ownerDocument))||document,' +
      'imp=(document&&document.implementation)||d.implementation,' +
      'doc=(imp&&imp.createHTMLDocument)?imp.createHTMLDocument(""):d;' +
      'if(!doc||!doc.createRange)doc=d;' +
      'var pr=doc.createElement("div"),Ep=pr&&Object.getPrototypeOf?Object.getPrototypeOf(pr):null,' +
      'gLn=gp(Ep,"localName"),gNs=gp(Ep,"namespaceURI"),gAt=gp(Ep,"attributes"),' +
      'mRa=mp(Ep,"removeAttributeNode");' +
      'gNt=gNt||gp(Ep,"nodeType");gPn=gPn||gp(Ep,"parentNode");gLc=gLc||gp(Ep,"lastChild");' +
      'gPs=gPs||gp(Ep,"previousSibling");mRc=mRc||mp(Ep,"replaceChild");' +
      'function nt(x){return gNt?gNt.call(x):x.nodeType}' +
      'function pn(x){return gPn?gPn.call(x):x.parentNode}' +
      'function ra(x,a){return mRa?mRa.call(x,a):x.removeAttributeNode(a)}' +
      'function rc(p,nw,ol){return mRc?mRc.call(p,nw,ol):p.replaceChild(nw,ol)}' +
      'if(c&&nt(c)!==1)c=pn(c);' +
      'var ctx;if(!c||nt(c)!==1){ctx=doc.createElement("div")}else if(doc===d){ctx=c}' +
      'else{var cn=gLn?gLn.call(c):c.localName,cns=gNs?gNs.call(c):c.namespaceURI;' +
      'ctx=(cns&&doc.createElementNS)?doc.createElementNS(cns,cn):doc.createElement(cn||"div")}' +
      'if(h===null)h="";else if(!(typeof trustedTypes!=="undefined"&&trustedTypes&&typeof trustedTypes.isHTML==="function"&&trustedTypes.isHTML(h)))h=String(h);' +
      'var r=doc.createRange();r.selectNodeContents(ctx);' +
      'var f=r.createContextualFragment(h),q=[f],n,x,i,a,tn,ns,k,v,at,al,ai,am,ta,p2,cm,ps,j;' +
      'while(q.length){n=q.pop();' +
      'if(nt(n)===1){tn=String(gLn?gLn.call(n):n.localName).toLowerCase();' +
      'ns=gNs?gNs.call(n):n.namespaceURI;' +
      'if((ns&&ns!=="http://www.w3.org/1999/xhtml")||!TAGS[tn]){' +
      'p2=pn(n);cm=doc.createComment(tn==="script"?"[inert script removed]":"[blocked: disallowed element removed]");' +
      'if(p2)rc(p2,cm,n);continue}' +
      'ta=TATTR[tn]||null;at=gAt?gAt.call(n):n.attributes;am=at&&Object.getPrototypeOf?Object.getPrototypeOf(at):null;' +
      'al=gp(am,"length");ai=mp(am,"item");' +
      'for(i=(al?al.call(at):at.length)-1;i>=0;i--){a=ai?ai.call(at,i):at[i];' +
      'k=String(a.name).toLowerCase();v=a.value;' +
      'if(!GATTR[k]&&!(ta&&ta[k])&&!/^(?:aria-[a-z0-9-]+|data-[a-z0-9_-]+)$/.test(k)){ra(n,a);continue}' +
      'if(k==="href"){if(!okU(v,"href"))ra(n,a)}' +
      'else if(k==="src"||k==="poster"){if(!okU(v,"media"))ra(n,a)}' +
      'else if(k==="cite"){if(!okU(v,"cite"))ra(n,a)}' +
      'else if(k==="srcset"){ps=ss(String(v));for(j=0;j<ps.length;j++){if(!okU(ps[j],"media")){ra(n,a);break}}}' +
      'else if(k==="target"&&!/^_(?:self|blank|parent|top)$/i.test(String(v).trim())){ra(n,a)}}}' +
      'for(x=gLc?gLc.call(n):n.lastChild;x;x=gPs?gPs.call(x):x.previousSibling)q.push(x)}' +
      'if(doc!==d){if(d.adoptNode)d.adoptNode(f);else if(d.importNode)f=d.importNode(f,true)}' +
      'return f}',
  },
  // Character references in a dynamic attribute piece are decoded the way the
  // HTML parser decodes them inside an attribute value.
  attr: {
    base: '__jsaAttr',
    code: 'function %NAME%(v){v=String(v);if(v.indexOf("&")<0)return v;' +
      'var e=document.createElement("div"),r=document.createRange();r.selectNodeContents(e);' +
      'var n=r.createContextualFragment("<i t=\\""+v.replace(/"/g,"&quot;")+"\\"></i>").firstChild;' +
      'return n&&n.getAttribute?n.getAttribute("t"):v}',
  },
  // Escape an untrusted piece so the HTML parser reads it as text.
  esc: {
    base: '__jsaEsc',
    code: 'function %NAME%(v){return String(v).replace(/[&<>"\']/g,function(c){' +
      'return c==="&"?"&amp;":c==="<"?"&lt;":c===">"?"&gt;":c===\'"\'?"&quot;":"&#39;"})}',
  },
  // Apply a declaration list through the CSSOM (no inline style attribute).
  // When `r` is truthy (e.g. setAttribute("style", v)), clear existing inline
  // properties first via removeAttribute/removeProperty instead of cssText.
  style: {
    base: '__jsaStyle',
    code: 'function %NAME%(e,s,r){if(!e||!e.style)return;' +
      'if(r){if(e.removeAttribute)e.removeAttribute("style");else while(e.style.length)e.style.removeProperty(e.style[0])}' +
      's=String(s);var p=[],c="",q="",d=0,i,h,k,v,m;' +
      'for(i=0;i<s.length;i++){h=s[i];' +
      'if(q){c+=h;if(h==="\\\\"&&i+1<s.length)c+=s[++i];else if(h===q)q="";continue}' +
      'if(h==="/"&&s[i+1]==="*"){i+=2;while(i<s.length&&!(s[i]==="*"&&s[i+1]==="/"))i++;if(i<s.length)i++;c+=" ";continue}' +
      'if(h===\'"\'||h==="\'"){q=h;c+=h;continue}' +
      'if(h==="(")d++;else if(h===")"&&d>0)d--;' +
      'if(h===";"&&d===0){p.push(c);c=""}else c+=h}' +
      'p.push(c);' +
      'for(i=0;i<p.length;i++){k=p[i].indexOf(":");if(k<0)continue;' +
      'v=p[i].slice(k+1).trim();m=/!\\s*important\\s*$/i.test(v);if(m)v=v.replace(/!\\s*important\\s*$/i,"").trim();' +
      'k=p[i].slice(0,k).trim();if(k)e.style.setProperty(k.slice(0,2)==="--"?k:k.toLowerCase(),v,m?"important":"")}}',
  },
  // Parse a standalone dynamic attribute fragment (e.g. `width="130" height="100"`)
  // purely iteratively without HTML parsing, and apply only strictly allowlisted
  // HTML attributes (matching __jsaHtml's TAGS/GATTR/TATTR/okU allowlist) plus
  // strictly allowlisted CSSOM style declarations (matching __safeCssVal).
  attrs: {
    base: '__applySafeAttrs',
    code: 'function %NAME%(e,s){' +
      'if(!e||s==null)return;s=String(s);if(!s)return;' +
      'function mk(x){var m=Object.create(null),a=x.split(" "),i;for(i=0;i<a.length;i++)m[a[i]]=1;return m}' +
      'function ss(x){var r=[],i=0,n=x.length,st,u,p;' +
      'while(i<n){while(i<n&&/[\\t\\n\\f\\r ,]/.test(x[i]))i++;if(i>=n)break;' +
      'st=i;while(i<n&&!/[\\t\\n\\f\\r ]/.test(x[i]))i++;u=x.slice(st,i);' +
      'if(u[u.length-1]===","){u=u.replace(/,+$/,"");if(u)r.push(u);continue}' +
      'if(u)r.push(u);p=0;while(i<n){if(x[i]==="(")p++;else if(x[i]===")"&&p>0)p--;else if(x[i]===","&&p===0){i++;break}i++}}return r}' +
      'var TAGS=mk("' + JSA_HTML_ALLOWED_TAGS + '"),' +
      'GATTR=mk("' + JSA_HTML_GLOBAL_ATTRS + '"),' +
      'TATTR={a:mk("href target rel download hreflang type"),' +
      'img:mk("src srcset sizes alt width height loading decoding crossorigin referrerpolicy"),' +
      'source:mk("src srcset sizes type media width height"),' +
      'video:mk("src poster controls loop muted preload width height playsinline crossorigin"),' +
      'audio:mk("src controls loop muted preload crossorigin"),' +
      'track:mk("src kind srclang label default"),' +
      'td:mk("colspan rowspan headers scope abbr"),th:mk("colspan rowspan headers scope abbr"),' +
      'col:mk("span"),colgroup:mk("span"),ol:mk("start reversed type"),li:mk("value"),' +
      'blockquote:mk("cite"),q:mk("cite"),del:mk("cite datetime"),ins:mk("cite datetime"),' +
      'time:mk("datetime"),data:mk("value"),details:mk("open")};' +
      'var tn=String(e.localName||e.tagName||"").toLowerCase(),ns=e.namespaceURI;' +
      'if((ns&&ns!=="http://www.w3.org/1999/xhtml")||!TAGS[tn])return;' +
      'var ta=Object.prototype.hasOwnProperty.call(TATTR,tn)?TATTR[tn]:null;' +
      'function okU(u,mode){var vn=String(u).replace(/[\\t\\n\\r]+/g,"").replace(/^[\\x00-\\x20]+/,"");' +
      'if(/' + RELATIVE_URL_PATTERN_SRC + '/.test(vn))return true;' +
      'if(mode==="href")return /' + ALLOWED_URL_SCHEME_PATTERN_SRC + '/i.test(vn);' +
      'if(mode==="media")return /' + ALLOWED_MEDIA_URL_SCHEME_PATTERN_SRC + '/i.test(vn)||/' + SAFE_DATA_IMAGE_PATTERN_SRC + '/i.test(vn);' +
      'return /' + ALLOWED_MEDIA_URL_SCHEME_PATTERN_SRC + '/i.test(vn)}' +
      'function dec(t){return t.indexOf("&")<0?t:t.replace(/&(?:#x([0-9a-f]+)|#([0-9]+)|([a-z]+));/gi,function(m,hx,dc,nm){' +
      'if(hx){var c=parseInt(hx,16);return c>0&&c<=0x10ffff?String.fromCodePoint(c):m}' +
      'if(dc){var d=parseInt(dc,10);return d>0&&d<=0x10ffff?String.fromCodePoint(d):m}' +
      'nm=nm.toLowerCase();return nm==="amp"?"&":nm==="lt"?"<":nm==="gt"?">":nm==="quot"?"\\"":nm==="apos"?"\'":m})}' +
      'var i=0,n=s.length,k,v,q,st,ps,j,ok,dp,ci,pk,pv,imp;' +
      'while(i<n){' +
      'while(i<n&&/[\\t\\n\\f\\r \\/]/.test(s[i]))i++;' +
      'if(i>=n||s[i]===">")break;' +
      'st=i;while(i<n&&!/[\\t\\n\\f\\r =\\/>]/.test(s[i]))i++;' +
      'if(i===st){i++;continue}' +
      'k=s.slice(st,i).toLowerCase();v="";' +
      'while(i<n&&/[\\t\\n\\f\\r ]/.test(s[i]))i++;' +
      'if(i<n&&s[i]==="="){i++;while(i<n&&/[\\t\\n\\f\\r ]/.test(s[i]))i++;' +
      'if(i<n&&(s[i]==="\\""||s[i]==="\'")){q=s[i++];st=i;while(i<n&&s[i]!==q)i++;v=dec(s.slice(st,i));if(i<n)i++}' +
      'else{st=i;while(i<n&&!/[\\t\\n\\f\\r >]/.test(s[i]))i++;v=dec(s.slice(st,i))}}' +
      'if(!k||!/^[a-z][a-z0-9_:-]*$/.test(k))continue;' +
      'if(k==="style"){if(!e.style||!e.style.setProperty)continue;dp=v.split(";");' +
      'for(j=0;j<dp.length;j++){ci=dp[j].indexOf(":");if(ci<0)continue;' +
      'pk=dp[j].slice(0,ci).trim();pv=dp[j].slice(ci+1).trim();' +
      'imp=/!\\s*important\\s*$/i.test(pv);if(imp)pv=pv.replace(/!\\s*important\\s*$/i,"").trim();' +
      'pk=pk.slice(0,2)==="--"?pk:pk.toLowerCase();' +
      'if(/^(?:--[a-zA-Z0-9_-]+|[a-z-]+)$/.test(pk)&&/^[a-zA-Z0-9_#.,%+\\- ]+$/.test(pv))e.style.setProperty(pk,pv,imp?"important":"")}continue}' +
      'if(!GATTR[k]&&!(ta&&ta[k])&&!/^(?:aria-[a-z0-9-]+|data-[a-z0-9_-]+)$/.test(k))continue;' +
      'if(k==="href"&&!okU(v,"href"))continue;' +
      'if((k==="src"||k==="poster")&&!okU(v,"media"))continue;' +
      'if(k==="cite"&&!okU(v,"cite"))continue;' +
      'if(k==="srcset"){ok=true;ps=ss(String(v));for(j=0;j<ps.length;j++){if(!okU(ps[j],"media")){ok=false;break}}if(!ok)continue}' +
      'if(k==="target"&&!/^_(?:self|blank|parent|top)$/i.test(String(v).trim()))continue;' +
      'if(!e.hasAttribute||!e.hasAttribute(k))e.setAttribute(k,v)}}',
  },
  // document.write during parsing inserts at the parser's position: right
  // after the running classic script, and after whatever the same script
  // wrote before (remembered on the script element). Outside that situation
  // (deferred/async/module script, after load, or a script in <head> whose
  // output the parser would move into <body>) only clean static markup (with
  // no stripped/sanitized constructs) is handed to the real document.write;
  // sanitized or dynamic fragments are appended to <body> (or on DOMContentLoaded).
  write: {
    base: '__jsaWrite',
    code: 'function %NAME%(f,h){var d=document,s=d.currentScript,p=s&&s.parentNode,a,l;' +
      'if(p&&d.readyState==="loading"&&!s.async&&!(s.defer&&s.src)&&s.type!=="module"&&' +
      'p!==d.head&&p!==d.documentElement){a=s.__jsaTail;if(!a||a.parentNode!==p)a=s;l=f.lastChild;' +
      'p.insertBefore(f,a.nextSibling);if(l)s.__jsaTail=l;return}' +
      'if(typeof h==="string"){d.write(h);return}' +
      'if(typeof console!=="undefined"&&console.warn)' +
      'console.warn("[dom-convert] write() outside of <body> parsing: content appended to <body>");' +
      'if(d.body)d.body.appendChild(f);else if(d.addEventListener)d.addEventListener("DOMContentLoaded",function(){if(d.body)d.body.appendChild(f)},{once:true})}',
  },
  // Strict allowlist runtime guard for setAttribute / setAttributeNS when the
  // attribute name is dynamic (e.g. `cond ? "onclick" : "title"`). Permits
  // only allowlisted HTML global/per-tag attributes, aria-*/data-*, safe SVG
  // presentation/geometry attributes, safe CSSOM style declarations (when
  // untainted), and validated URLs (forcing same-origin http(s): on active-code
  // elements like script/base/object/embed). Blocks id, name, is, on*, srcdoc,
  // meta http-equiv, SVG animation targets, raw cssText, and unlisted attrs.
  setAttr: {
    base: '__jsaSetAttr',
    code: 'function %NAME%(e,ns,a,v,isNs,ug,bs){' +
      'if(!e)return;' +
      'var s=String(a),l=s.toLowerCase(),ci0=l.indexOf(":"),k=isNs&&ci0>=0?l.slice(ci0+1):l,' +
      'tn=String(e.localName||e.tagName||"").toLowerCase(),ens=e.namespaceURI||"";' +
      'if(tn==="animate"||tn==="set"||tn==="animatetransform"||tn==="discard")return;' +
      'if(k==="style"){if(bs||!e.style||!e.style.setProperty)return;' +
      'var dp=String(v).split(";"),di,sc,pk,pv,imp;' +
      'for(di=0;di<dp.length;di++){sc=dp[di].indexOf(":");if(sc<0)continue;' +
      'pk=dp[di].slice(0,sc).trim();pv=dp[di].slice(sc+1).trim();' +
      'imp=/!\\s*important\\s*$/i.test(pv);if(imp)pv=pv.replace(/!\\s*important\\s*$/i,"").trim();' +
      'pk=pk.slice(0,2)==="--"?pk:pk.toLowerCase();' +
      'if(/^(?:--[a-zA-Z0-9_-]+|[a-z-]+)$/.test(pk)&&/^[a-zA-Z0-9_#.,%+\\- ]+$/.test(pv))e.style.setProperty(pk,pv,imp?"important":"")}' +
      'return}' +
      'function mk(x){var m=Object.create(null),r=x.split(" "),i;for(i=0;i<r.length;i++)m[r[i]]=1;return m}' +
      'function ss(x){var r=[],i=0,n=x.length,st,u,p;' +
      'while(i<n){while(i<n&&/[\\t\\n\\f\\r ,]/.test(x[i]))i++;if(i>=n)break;' +
      'st=i;while(i<n&&!/[\\t\\n\\f\\r ]/.test(x[i]))i++;u=x.slice(st,i);' +
      'if(u[u.length-1]===","){u=u.replace(/,+$/,"");if(u)r.push(u);continue}' +
      'if(u)r.push(u);p=0;while(i<n){if(x[i]==="(")p++;else if(x[i]===")"&&p>0)p--;else if(x[i]===","&&p===0){i++;break}i++}}return r}' +
      'var GATTR=mk("' + JSA_HTML_GLOBAL_ATTRS + '"),' +
      'SVGATTR=mk("' + JSA_SVG_ALLOWED_ATTRS + '"),' +
      'GENURL=mk("href src action formaction poster srcset imagesrcset ping cite"),' +
      'TATTR={a:mk("href target rel download hreflang type ping referrerpolicy"),' +
      'area:mk("href target rel download hreflang type ping referrerpolicy alt coords shape"),' +
      'img:mk("src srcset sizes alt width height loading decoding crossorigin referrerpolicy"),' +
      'link:mk("href rel as type media sizes imagesrcset imagesizes crossorigin referrerpolicy"),' +
      'source:mk("src srcset sizes type media width height"),' +
      'video:mk("src poster controls loop muted preload width height playsinline crossorigin"),' +
      'audio:mk("src controls loop muted preload crossorigin"),' +
      'track:mk("src kind srclang label default"),' +
      'iframe:mk("src width height loading referrerpolicy allow sandbox"),' +
      'script:mk("src type async defer crossorigin referrerpolicy nomodule integrity"),' +
      'base:mk("href target"),object:mk("data type width height"),embed:mk("src type width height"),' +
      'form:mk("action method enctype target novalidate autocomplete rel"),' +
      'input:mk("type value placeholder disabled readonly required checked multiple min max step pattern maxlength minlength size autocomplete autofocus list formaction formmethod formtarget alt src width height accept"),' +
      'button:mk("type value disabled formaction formmethod formtarget autofocus"),' +
      'select:mk("disabled multiple required size autocomplete autofocus"),' +
      'option:mk("value disabled selected label"),optgroup:mk("disabled label"),' +
      'textarea:mk("rows cols placeholder disabled readonly required maxlength minlength wrap autocomplete autofocus"),' +
      'label:mk("for"),fieldset:mk("disabled"),progress:mk("value max"),meter:mk("value min max low high optimum"),' +
      'td:mk("colspan rowspan headers scope abbr background"),th:mk("colspan rowspan headers scope abbr background"),' +
      'table:mk("background"),body:mk("background"),col:mk("span"),colgroup:mk("span"),' +
      'ol:mk("start reversed type"),li:mk("value"),blockquote:mk("cite"),q:mk("cite"),' +
      'del:mk("cite datetime"),ins:mk("cite datetime"),time:mk("datetime"),data:mk("value"),' +
      'details:mk("open"),dialog:mk("open"),canvas:mk("width height")};' +
      'var isAriaData=/^(?:aria-[a-z0-9-]+|data-[a-z0-9_-]+)$/.test(k),ok=false;' +
      'if(ens==="http://www.w3.org/2000/svg"){ok=!!(GATTR[k]||SVGATTR[k]||l==="xlink:href"||isAriaData)}' +
      'else if(ens&&ens!=="http://www.w3.org/1999/xhtml"){ok=!!(GATTR[k]||isAriaData)}' +
      'else{var ta=tn?(Object.prototype.hasOwnProperty.call(TATTR,tn)?TATTR[tn]:null):GENURL;ok=!!(GATTR[k]||(ta&&ta[k])||isAriaData)}' +
      'if(!ok)return;' +
      'var isHref=k==="href"||l==="xlink:href"||(ci0>=0&&l.slice(ci0+1)==="href");' +
      'if((tn==="script"&&(k==="src"||isHref))||(tn==="base"&&isHref)||(tn==="object"&&k==="data")||(tn==="embed"&&k==="src")){' +
      'var sv=String(v);try{var u=new URL(sv,location.href);if(u.origin!==location.origin||location.origin==="null"||(u.protocol!=="https:"&&u.protocol!=="http:"))return}catch(ex){return}}' +
      'if(isHref||k==="src"||k==="action"||k==="formaction"||k==="data"||k==="poster"||k==="background"||k==="cite"){' +
      'v=ug(v);if(v===undefined)return}' +
      'else if(k==="ping"){var ps=String(v).split(/[\\t\\n\\f\\r ]+/),pi;for(pi=0;pi<ps.length;pi++)if(ps[pi]&&ug(ps[pi])===undefined)return}' +
      'else if(k==="srcset"||k==="imagesrcset"){var cs=ss(String(v)),ci;for(ci=0;ci<cs.length;ci++){if(ug(cs[ci])===undefined)return}}' +
      'else if(k==="target"&&!/^_(?:self|blank|parent|top)$/i.test(String(v).trim()))return;' +
      'if(isNs)e.setAttributeNS(ns,s,v);else e.setAttribute(s,v)}',
  },
  // Scope chain of an inline event handler: element, form owner, document.
  scope: {
    base: '__jsaScope',
    code: 'function %NAME%(e){var d=e.ownerDocument||document,c=[e];' +
      'if(/^(?:BUTTON|FIELDSET|INPUT|OBJECT|OUTPUT|SELECT|TEXTAREA)$/.test(e.tagName)&&e.form)c.push(e.form);' +
      'c.push(d);function o(k){for(var i=0;i<c.length;i++)if(k in c[i])return c[i];return null}' +
      'return{has:function(k){return o(k)!==null},at:o,' +
      'get:function(k){var x=o(k),v=x[k];return typeof v==="function"?v.bind(x):v}}}',
  },
};


function untrustedSchemeClause(options) {
  const list = Array.isArray(options.untrustedUrlSchemes) ? options.untrustedUrlSchemes : [];
  const ok = list.map(s => String(s).toLowerCase())
    .filter(s => /^[a-z][a-z0-9+.-]*:$/.test(s) && s !== 'javascript:' && s !== 'vbscript:' &&
      s !== 'data:' && s !== 'http:' && s !== 'https:');
  if (ok.length === 0) return '';
  return ';if(' + ok.map(s => 'u.protocol===' + JSON.stringify(s)).join('||') + ')return s';
}

function helperSource(kind, name, options) {
  return RUNTIME_HELPERS[kind].code.replace(/%NAME%/g, name)
    .replace('%EXTRA%', kind === 'nav' ? untrustedSchemeClause(options) : '');
}


Object.freeze(SAFE_DATA_IMAGE_RE);
for (const k of Object.keys(RUNTIME_HELPERS)) Object.freeze(RUNTIME_HELPERS[k]);
Object.freeze(RUNTIME_HELPERS);

module.exports = {
  SVG_NS,
  MATHML_NS,
  XLINK_NS,
  XML_NS,
  XMLNS_NS,
  VOID_TAGS,
  SVG_HTML_INTEGRATION,
  MATHML_TEXT_INTEGRATION,
  JSA_HTML_ALLOWED_TAG_SET,
  lineStartsOf,
  SAFE_DATA_IMAGE_RE,
  normalizeAttrName,
  isUrlAttr,
  isActiveCodeUrlSink,
  isEventAttr,
  jsSingleQuote,
  isDangerousStaticUrl,
  isDangerousStaticAttrUrl,
  classifyHandlerBody,
  RUNTIME_HELPERS,
  untrustedSchemeClause,
  helperSource,
};

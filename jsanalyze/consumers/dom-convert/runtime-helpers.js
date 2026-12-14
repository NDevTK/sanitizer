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
  'srcset', 'poster', 'ping', 'background',
]);

const JS_SCRIPT_TYPES = new Set([
  '',
  'module',
  'text/javascript',
  'application/javascript',
  'application/ecmascript',
  'text/ecmascript',
  'application/x-javascript',
  'application/x-ecmascript',
  'text/javascript1.0',
  'text/javascript1.1',
  'text/javascript1.2',
  'text/javascript1.3',
  'text/javascript1.4',
  'text/javascript1.5',
  'text/jscript',
  'text/livescript',
  'text/x-javascript',
  'text/x-ecmascript',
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

function isJsScriptTag(attrs) {
  if (!Array.isArray(attrs)) return true;
  const typeAttr = attrs.find(a => a.name === 'type');
  if (!typeAttr) return true;
  const mime = String(typeAttr.value || '').split(';')[0].trim().toLowerCase();
  return JS_SCRIPT_TYPES.has(mime);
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

// Single canonical URL blocklist & raster-image data: allowlist shared by
// both static conversion checks (`isDangerousStaticUrl`) and every injected
// runtime helper (`__safeUrl`, `__jsaHtml`).
const DANGEROUS_SCHEME_PATTERN_SRC = '^(?:javascript|vbscript):';
const SAFE_DATA_IMAGE_PATTERN_SRC = '^data:\\s*image\\/(?:png|jpeg|jpg|gif|webp|avif)(?:\\s*;[^,]*)?,';
const DANGEROUS_SCHEME_RE = new RegExp(DANGEROUS_SCHEME_PATTERN_SRC, 'i');
const SAFE_DATA_IMAGE_RE = new RegExp(SAFE_DATA_IMAGE_PATTERN_SRC, 'i');

function isDangerousStaticUrl(val) {
  const norm = normalizeUrlSchemeCandidate(val);
  if (DANGEROUS_SCHEME_RE.test(norm)) return true;
  if (/^data:/i.test(norm)) return !SAFE_DATA_IMAGE_RE.test(norm);
  return false;
}

// Attribute-aware static URL safety check: handles multi-URL attributes
// (`srcset` via WHATWG candidate splitting, `ping` via ASCII-whitespace tokens)
// alongside single-URL attributes (`href`, `src`, `poster`, `background`, ...).
function isDangerousStaticAttrUrl(attrName, val) {
  const lower = String(attrName || '').toLowerCase();
  if (lower === 'srcset') {
    const urls = html.parseSrcsetUrls(val);
    return urls.some(u => isDangerousStaticUrl(u));
  }
  if (lower === 'ping') {
    const tokens = String(val == null ? '' : val).split(/[\t\n\f\r ]+/).filter(Boolean);
    return tokens.some(u => isDangerousStaticUrl(u));
  }
  return isDangerousStaticUrl(val);
}

// Validate an extracted inline handler or javascript: URL body via `parse()`
// so a single malformed handler never introduces a SyntaxError (or breaks out
// of its wrapper) in `<page>.handlers.js`.
function isValidHandlerBody(rawBody) {
  const body = String(rawBody == null ? '' : rawBody).trim();
  const wrapped = '(function(event){\n' + body + '\n})';
  try {
    const ast = parse(wrapped, '<handler>.js');
    const st = ast && ast.body && ast.body.length === 1 ? ast.body[0] : null;
    const fn = st && st.type === 'ExpressionStatement' ? st.expression : null;
    return !!(fn && fn.type === 'FunctionExpression' && fn.end >= wrapped.length - 1);
  } catch (_) {
    return false;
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
  // base.href, object.data, embed.src): must be same-origin http(s): so an
  // attacker cannot load cross-origin scripts/plugins or hijack relative URLs.
  origin: {
    base: '__safeOrigin',
    code: 'function %NAME%(url){var s=String(url);try{var u=new URL(s,location.href);' +
      'if(u.origin===location.origin&&location.origin!=="null"&&(u.protocol==="https:"||u.protocol==="http:"))return s}catch(e){}' +
      'if(typeof console!=="undefined"&&console.warn)' +
      'console.warn("[dom-convert] blocked untrusted cross-origin active URL: "+s.slice(0,64));' +
      'return undefined}',
  },
  // TRUSTED dynamic URL written into a URL attribute of generated markup:
  // treated like a static attribute value, blocking script schemes and all
  // non-raster-image data: URLs (e.g. data:text/html, data:image/svg+xml,
  // data:application/xhtml+xml, data:text/javascript, bare data:,).
  url: {
    base: '__safeUrl',
    code: 'function %NAME%(url){var s=String(url),n=s.replace(/[\\t\\n\\r]+/g,"").replace(/^[\\x00-\\x20]+/,"");' +
      'if(!/' + DANGEROUS_SCHEME_PATTERN_SRC + '/i.test(n)&&(!/^data:/i.test(n)||/' + SAFE_DATA_IMAGE_PATTERN_SRC + '/i.test(n)))return s;' +
      'if(typeof console!=="undefined"&&console.warn)' +
      'console.warn("[dom-convert] blocked script-scheme URL: "+s.slice(0,64));' +
      'return undefined}',
  },
  // Parse trusted markup in an inert document in the context of `c` (so
  // subresources do not fetch before sanitization), sanitize using prototype
  // getters/methods (immune to HTMLFormElement DOM clobbering), strip
  // <script>, <style>, <base>, <meta http-equiv="refresh">, unsafe SVG
  // animations, on* / srcdoc, and unsafe URL schemes, then adopt back into `d`.
  html: {
    base: '__jsaHtml',
    code: 'function %NAME%(c,h){' +
      'function gp(p,k){while(p){var o=Object.getOwnPropertyDescriptor(p,k);if(o&&o.get)return o.get;p=Object.getPrototypeOf(p)}}' +
      'function mp(p,k){while(p){var o=Object.getOwnPropertyDescriptor(p,k);if(o&&typeof o.value==="function")return o.value;p=Object.getPrototypeOf(p)}}' +
      'function badU(u){var vn=String(u).replace(/[\\t\\n\\r]+/g,"").replace(/^[\\x00-\\x20]+/,"");' +
      'return /' + DANGEROUS_SCHEME_PATTERN_SRC + '/i.test(vn)||(/^data:/i.test(vn)&&!/' + SAFE_DATA_IMAGE_PATTERN_SRC + '/i.test(vn))}' +
      'var Np=typeof Node==="function"?Node.prototype:null,' +
      'gOd=gp(Np,"ownerDocument"),gNt=gp(Np,"nodeType"),gPn=gp(Np,"parentNode"),' +
      'gLc=gp(Np,"lastChild"),gPs=gp(Np,"previousSibling"),mRc=mp(Np,"replaceChild"),' +
      'd=(c&&(gOd?gOd.call(c):c.ownerDocument))||document,' +
      'doc=(d.implementation&&d.implementation.createHTMLDocument)?d.implementation.createHTMLDocument(""):d;' +
      'if(!doc||!doc.createRange)doc=d;' +
      'var pr=doc.createElement("div"),Ep=pr&&Object.getPrototypeOf?Object.getPrototypeOf(pr):null,' +
      'gLn=gp(Ep,"localName"),gNs=gp(Ep,"namespaceURI"),gAt=gp(Ep,"attributes"),' +
      'mGa=mp(Ep,"getAttribute"),mRa=mp(Ep,"removeAttributeNode"),' +
      'tp=doc.createElement("template"),gCo=tp&&Object.getPrototypeOf?gp(Object.getPrototypeOf(tp),"content"):null;' +
      'gNt=gNt||gp(Ep,"nodeType");gPn=gPn||gp(Ep,"parentNode");gLc=gLc||gp(Ep,"lastChild");' +
      'gPs=gPs||gp(Ep,"previousSibling");mRc=mRc||mp(Ep,"replaceChild");' +
      'function nt(x){return gNt?gNt.call(x):x.nodeType}' +
      'function pn(x){return gPn?gPn.call(x):x.parentNode}' +
      'function ga(x,k){return mGa?mGa.call(x,k):x.getAttribute(k)}' +
      'function ra(x,a){return mRa?mRa.call(x,a):x.removeAttributeNode(a)}' +
      'function rc(p,nw,ol){return mRc?mRc.call(p,nw,ol):p.replaceChild(nw,ol)}' +
      'if(c&&nt(c)!==1)c=pn(c);' +
      'var ctx;if(!c||nt(c)!==1){ctx=doc.createElement("div")}else if(doc===d){ctx=c}' +
      'else{var cn=gLn?gLn.call(c):c.localName,cns=gNs?gNs.call(c):c.namespaceURI;' +
      'ctx=(cns&&doc.createElementNS)?doc.createElementNS(cns,cn):doc.createElement(cn||"div")}' +
      'h=h===null?"":String(h);var r=doc.createRange();r.selectNodeContents(ctx);' +
      'var f=r.createContextualFragment(h),q=[f],n,x,i,a,tn,k,kl,v,at,al,ai,am,co,st,sg,p2,cm,ps,j;' +
      'while(q.length){n=q.pop();' +
      'if(nt(n)===1){tn=String(gLn?gLn.call(n):n.localName).toLowerCase();' +
      'if(tn==="script"||tn==="style"||tn==="base"||' +
      '(tn==="meta"&&/^\\s*refresh\\s*$/i.test(ga(n,"http-equiv")||""))||' +
      '((tn==="animate"||tn==="set"||tn==="animatetransform")&&/^\\s*(?:xlink:)?href\\s*$/i.test(ga(n,"attributeName")||ga(n,"attributename")||""))){' +
      'p2=pn(n);cm=doc.createComment(tn==="script"?"[inert script removed]":(tn==="style"?"[blocked: inline style removed]":(tn==="base"?"[blocked: unsafe base]":(tn==="meta"?"[blocked: unsafe meta]":"[blocked: unsafe animation]"))));' +
      'if(p2)rc(p2,cm,n);continue}' +
      'at=gAt?gAt.call(n):n.attributes;am=at&&Object.getPrototypeOf?Object.getPrototypeOf(at):null;' +
      'al=gp(am,"length");ai=mp(am,"item");' +
      'for(i=(al?al.call(at):at.length)-1;i>=0;i--){a=ai?ai.call(at,i):at[i];' +
      'k=a.name.toLowerCase();kl=k.indexOf(":")>=0?k.slice(k.indexOf(":")+1):k;v=a.value;' +
      'if(k.slice(0,2)==="on"||k==="srcdoc")ra(n,a);' +
      'else if(kl==="href"||k==="src"||k==="action"||k==="formaction"||k==="data"||k==="poster"||k==="background"){if(badU(v))ra(n,a)}' +
      'else if(k==="ping"){ps=v.split(/[\\t\\n\\f\\r ]+/);for(j=0;j<ps.length;j++)if(ps[j]&&badU(ps[j])){ra(n,a);break}}' +
      'else if(k==="srcset"){ps=v.split(",");for(j=0;j<ps.length;j++){var cu=ps[j].replace(/^[\\t\\n\\f\\r ]+/,"").split(/[\\t\\n\\f\\r ]+/)[0];if(cu&&badU(cu)){ra(n,a);break}}}' +
      'else if(k==="style"){ra(n,a);sg=Object.getPrototypeOf?gp(Object.getPrototypeOf(n),"style"):null;st=sg?sg.call(n):n.style;if(st)st.cssText=v}}' +
      'if(tn==="template"){co=null;try{co=gCo?gCo.call(n):n.content}catch(e){}if(co&&nt(co)===11)q.push(co)}}' +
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
  style: {
    base: '__jsaStyle',
    code: 'function %NAME%(e,s){s=String(s);var p=[],c="",q="",d=0,i,h,k,v,m;' +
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
  // Runtime guard for setAttribute / setAttributeNS when the attribute name is
  // dynamic (e.g. disjunct/oneOf like `cond ? "onclick" : "title"`).
  setAttr: {
    base: '__jsaSetAttr',
    code: 'function %NAME%(e,ns,a,v,isNs,ug,bs){' +
      'var s=String(a),l=s.toLowerCase(),k=isNs&&l.indexOf(":")>=0?l.slice(l.indexOf(":")+1):l,' +
      'tn=e&&e.localName?String(e.localName).toLowerCase():"";' +
      'if(k.slice(0,2)==="on"||k==="srcdoc")return;' +
      'if(tn==="animate"||tn==="set"||tn==="animatetransform"){' +
      'if(k==="attributename"&&/^\\s*(?:xlink:)?href\\s*$/i.test(String(v)))return;' +
      'if((k==="to"||k==="values"||k==="from")&&/^\\s*(?:xlink:)?href\\s*$/i.test(String((e.getAttribute&&(e.getAttribute("attributeName")||e.getAttribute("attributename")))||"")))return}' +
      'if(k==="style"){if(bs)return;if(e&&e.style)e.style.cssText=String(v);return}' +
      'if(k==="href"||k==="src"||k==="action"||k==="formaction"||k==="data"||k==="poster"||k==="background"||l==="xlink:href"||(l.indexOf(":")>=0&&l.slice(l.indexOf(":")+1)==="href")){' +
      'v=ug(v);if(v===undefined)return}' +
      'else if(k==="ping"){var ps=String(v).split(/[\\t\\n\\f\\r ]+/),pi;for(pi=0;pi<ps.length;pi++)if(ps[pi]&&ug(ps[pi])===undefined)return}' +
      'else if(k==="srcset"){var cs=String(v).split(","),ci;for(ci=0;ci<cs.length;ci++){var cu=cs[ci].replace(/^[\\t\\n\\f\\r ]+/,"").split(/[\\t\\n\\f\\r ]+/)[0];if(cu&&ug(cu)===undefined)return}}' +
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
  lineStartsOf,
  SAFE_DATA_IMAGE_RE,
  normalizeAttrName,
  isUrlAttr,
  isActiveCodeUrlSink,
  isEventAttr,
  isJsScriptTag,
  jsSingleQuote,
  isDangerousStaticUrl,
  isDangerousStaticAttrUrl,
  isValidHandlerBody,
  RUNTIME_HELPERS,
  untrustedSchemeClause,
  helperSource,
};

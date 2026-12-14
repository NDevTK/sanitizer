// html/serialize.js — HTML URL scheme/body helpers, lossless token-stream
// serializer, DOM tree serializer, and HTML-vs-JS input sniffer.
// Strictly iterative; zero catch clauses.

'use strict';

const {
  VOID_ELEMENTS, SERIALIZE_AS_VOID, NS_SVG, NS_MATHML,
  isAsciiAlpha, isAsciiAlnum, asciiLower, NUL_RE_G,
  T_DATA, T_RCDATA, T_SCRIPT, T_PLAINTEXT,
  ORIGINAL_VALUE,
} = require('./entities.js');
const {
  cleanName, scanTag, findRawEnd, findScriptEnd, parseDoctype,
  skipLeadingComments, inferContextFromTokens, resolveContext,
  TOK_TEXT, TOK_START, TOK_END, TOK_SELF, TOK_COMMENT, TOK_DOCTYPE, TOK_CDATA, TOK_IGNORED,
} = require('./tokenizer.js');
const {
  TreeBuilder, isClosedComment,
} = require('./tree-builder.js');

// --- URL helpers -----------------------------------------------------------

// The URL parser's preprocessing of its input: remove leading and
// trailing C0 control or space, then every ASCII tab or newline.
function cleanUrl(value) {
  const s = String(value == null ? '' : value);
  let a = 0;
  let b = s.length;
  while (a < b && s.charCodeAt(a) <= 0x20) a++;
  while (b > a && s.charCodeAt(b - 1) <= 0x20) b--;
  const t = a === 0 && b === s.length ? s : s.slice(a, b);
  return /[\t\n\r]/.test(t) ? t.replace(/[\t\n\r]+/g, '') : t;
}

const SCHEME_RE = /^([A-Za-z][A-Za-z0-9+.\-]*):/;

// urlScheme(value) → the lowercase scheme the URL parser would find in
// `value` (e.g. 'javascript' for "java\tscript:alert(1)"), or null for
// a relative reference.
function urlScheme(value) {
  const m = SCHEME_RE.exec(cleanUrl(value));
  return m ? asciiLower(m[1]) : null;
}

function isJavascriptUrl(value) {
  return urlScheme(value) === 'javascript';
}

function hexValue(code) {
  if (code >= 48 && code <= 57) return code - 48;
  if (code >= 65 && code <= 70) return code - 55;
  if (code >= 97 && code <= 102) return code - 87;
  return -1;
}

// Percent-decode `s` and decode the bytes as UTF-8, as a browser does
// before evaluating the body of a `javascript:` URL.
function percentDecode(s) {
  if (s.indexOf('%') < 0) return s;
  const n = s.length;
  const bytes = new Uint8Array(n * 3);
  let k = 0;
  for (let i = 0; i < n; i++) {
    let c = s.charCodeAt(i);
    if (c === 37 /* % */) {
      const hi = hexValue(s.charCodeAt(i + 1));
      const lo = hexValue(s.charCodeAt(i + 2));
      if (hi >= 0 && lo >= 0) {
        bytes[k++] = hi * 16 + lo;
        i += 2;
        continue;
      }
    }
    if (c >= 0xD800 && c <= 0xDBFF) {
      const d = s.charCodeAt(i + 1);
      if (d >= 0xDC00 && d <= 0xDFFF) {
        c = 0x10000 + ((c - 0xD800) << 10) + (d - 0xDC00);
        i++;
      } else {
        c = 0xFFFD;
      }
    } else if (c >= 0xDC00 && c <= 0xDFFF) {
      c = 0xFFFD;
    }
    if (c < 0x80) {
      bytes[k++] = c;
    } else if (c < 0x800) {
      bytes[k++] = 0xC0 | (c >> 6);
      bytes[k++] = 0x80 | (c & 0x3F);
    } else if (c < 0x10000) {
      bytes[k++] = 0xE0 | (c >> 12);
      bytes[k++] = 0x80 | ((c >> 6) & 0x3F);
      bytes[k++] = 0x80 | (c & 0x3F);
    } else {
      bytes[k++] = 0xF0 | (c >> 18);
      bytes[k++] = 0x80 | ((c >> 12) & 0x3F);
      bytes[k++] = 0x80 | ((c >> 6) & 0x3F);
      bytes[k++] = 0x80 | (c & 0x3F);
    }
  }
  return new TextDecoder('utf-8', { ignoreBOM: true }).decode(bytes.subarray(0, k));
}

// javascriptUrlBody(value) → the script source a browser evaluates when
// navigating to `value`, or null when `value` is not a `javascript:`
// URL. The body is percent-decoded (`javascript:alert%281%29` runs
// `alert(1)`).
function javascriptUrlBody(value) {
  const s = cleanUrl(value);
  const m = SCHEME_RE.exec(s);
  if (!m || asciiLower(m[1]) !== 'javascript') return null;
  let rest = s.slice(m[0].length);
  const hash = rest.indexOf('#');
  if (hash >= 0) rest = rest.slice(0, hash);
  return percentDecode(rest);
}

// --- Token-stream serializer -------------------------------------------------
//
// serializeTokens(tokens, options?) → string
//
// Writes a token array (the output of `tokenize`, possibly edited by a
// consumer) back to markup.
//
// Guarantee: re-tokenizing the output (in the same context) yields the
// same tokens — the same tags and attributes, the same text in the same
// kind of content (data, RCDATA, raw text, CDATA), the same comments.
// In particular the output never contains markup that the token array
// did not: text and attribute values are escaped for the context they
// are written into, and that context is tracked with the tree builder,
// not guessed from tag names (`<title>` text is RCDATA in HTML but
// ordinary, escapable text inside `<svg>`).
//
// Source preservation: a token that still says what its `src` says is
// written as `src`, byte for byte, so `serializeTokens(tokenize(x))`
// is `x`. A token is re-synthesised when the consumer changed it (or
// built it from scratch, without `src`):
//
//   * start / self tags: `<` tagRaw attributes `>` (or ` />` for
//     'self'). Attribute values keep their `quoted` style; `&` and the
//     quote character are escaped; an unquoted value that is empty or
//     contains whitespace or any of `"'=<>\`` is written in double
//     quotes. A `boolean` attribute with an empty value is written as
//     the bare name.
//   * text in data content: `&`, `<`, `>` escaped; in RCDATA: `&`, `<`.
//     (Text tokens next to an edited text token are escaped as well, so
//     that pieces can never fuse into a tag or a character reference.)
//   * text in raw-text content (script, style, xmp, iframe, noembed,
//     noframes, noscript, plaintext) cannot be escaped. If edited text
//     would end the element early — it contains the element's end tag,
//     or leaves a script inside an unclosed `<!-- <script>` — the `<`
//     of each offending sequence is written as `\x3C` in `<script>` and
//     `\3C ` in `<style>` (the escapes those languages provide), and as
//     `&lt;` in the other elements. The text is altered but cannot
//     break out. Any other token a consumer places between a raw-text
//     start tag and its end tag is written as the text it would be
//     read as.
//   * comments: `<!--` value `-->`; a value that cannot be a comment's
//     content (it contains `-->` or `--!>`, or starts with `>` or `->`)
//     is altered minimally so it stays one comment.
//   * a tag that was cut off by the end of input ('ignored' token) is
//     kept only while it is still the last token.
//   * `tok.replaceText` on a text token is written verbatim (the
//     consumer vouches for it).
//
// options.context is the parsing context (see `tokenize`), needed for
// the same reason the tokenizer needs it; when omitted it is inferred
// from the first tag token.

function tagMatchesSource(tok, isEnd) {
  const src = tok.src;
  if (typeof src !== 'string' || src.charCodeAt(0) !== 60) return false;
  if (isEnd) {
    if (src.charCodeAt(1) !== 47 || !isAsciiAlpha(src.charCodeAt(2))) return false;
  } else if (!isAsciiAlpha(src.charCodeAt(1))) {
    return false;
  }
  const tag = scanTag(src, 0, isEnd);
  if (!tag.complete || tag.end !== src.length) return false;
  if (tag.tagName !== tok.tagName) return false;
  if (tok.tagRaw != null && tok.tagRaw !== tag.tagRaw) return false;
  if (isEnd) return true;
  const wantSelf = tok.type === TOK_SELF || !!tok.selfClosing;
  if (wantSelf !== !!tag.selfClosing) return false;
  const attrs = tok.attrs;
  if (!Array.isArray(attrs) || attrs.length !== tag.attrs.length) return false;
  for (let k = 0; k < attrs.length; k++) {
    const a = attrs[k];
    const b = tag.attrs[k];
    if (!a || a.name !== b.name || a.value !== b.value) return false;
    if (a.nameRaw != null && a.nameRaw !== b.nameRaw) return false;
    if ((a.quoted == null ? null : a.quoted) !== b.quoted) return false;
    if (!!a.boolean !== b.boolean) return false;
  }
  return true;
}

const UNQUOTED_UNSAFE_RE = /[\t\n\f\r "'=<>`]/;

function writeAttrValue(value, quote) {
  let out = '';
  for (let i = 0; i < value.length; i++) {
    const ch = value[i];
    if (ch === '&') out += '&amp;';
    else if (ch === quote) out += quote === '"' ? '&quot;' : '&#39;';
    else if (ch === '<') out += '&lt;';
    else if (ch === '\r') out += '&#13;';
    else if (ch !== '\0') out += ch;
  }
  return out;
}

const ATTR_NAME_UNSAFE_RE = /[\t\n\f\r \/>\0]/;

function writeStartTag(tok) {
  const tagName = String(tok.tagName);
  const tagRaw = tok.tagRaw != null && asciiLower(String(tok.tagRaw)) === tagName
    ? String(tok.tagRaw) : tagName;
  let out = '<' + tagRaw;
  const attrs = Array.isArray(tok.attrs) ? tok.attrs : [];
  const seen = new Set();
  // Whether the previous attribute was written as a bare name: a bare
  // name followed by a name starting with `=` would read as name=value.
  let bareAt = -1;
  for (const a of attrs) {
    if (!a || a.name == null) continue;
    const name = String(a.name);
    // An attribute name that would not survive a round trip (empty,
    // containing whitespace, `/` or `>`, or `=` after its first
    // character) and repeated names are dropped.
    if (name === '' || ATTR_NAME_UNSAFE_RE.test(name) || name.indexOf('=', 1) >= 0) continue;
    if (seen.has(name)) continue;
    seen.add(name);
    const nameOut = a.nameRaw != null && cleanName(String(a.nameRaw)) === name &&
      !ATTR_NAME_UNSAFE_RE.test(String(a.nameRaw)) ? String(a.nameRaw) : name;
    if (bareAt >= 0 && nameOut.charCodeAt(0) === 61 /* = */) out += '=""';
    bareAt = -1;
    const value = a.value == null ? '' : String(a.value);
    if (value === '' && a.quoted == null && a.boolean) {
      out += ' ' + nameOut;
      bareAt = out.length;
      continue;
    }
    let q = a.quoted === '"' || a.quoted === "'" ? a.quoted : null;
    if (q === null && (value === '' || UNQUOTED_UNSAFE_RE.test(value))) q = '"';
    if (q === null) {
      out += ' ' + nameOut + '=' + writeAttrValue(value, '');
    } else {
      out += ' ' + nameOut + '=' + q + writeAttrValue(value, q) + q;
    }
  }
  return out + ((tok.type === TOK_SELF || !!tok.selfClosing) ? ' />' : '>');
}

function writeEndTag(tok) {
  const tagName = String(tok.tagName);
  const tagRaw = tok.tagRaw != null && asciiLower(String(tok.tagRaw)) === tagName
    ? String(tok.tagRaw) : tagName;
  return '</' + tagRaw + '>';
}

function escapeDataText(s) {
  let out = '';
  for (let i = 0; i < s.length; i++) {
    const ch = s[i];
    if (ch === '&') out += '&amp;';
    else if (ch === '<') out += '&lt;';
    else if (ch === '>') out += '&gt;';
    else if (ch === '\r') out += '&#13;';
    else if (ch !== '\0') out += ch;
  }
  return out;
}

function escapeRcdataText(s) {
  let out = '';
  for (let i = 0; i < s.length; i++) {
    const ch = s[i];
    if (ch === '&') out += '&amp;';
    else if (ch === '<') out += '&lt;';
    else if (ch === '\r') out += '&#13;';
    else if (ch !== '\0') out += ch;
  }
  return out;
}

// Raw text cannot be escaped; make sure edited text does not end its
// element early (see the contract above). `closed` says whether the
// element's end tag follows: then the text must also leave the
// tokenizer in a state in which that end tag counts.
function writeRawText(value, state, endName, closed) {
  const s = String(value);
  if (state === T_PLAINTEXT || endName === null) return s;
  if (state === T_SCRIPT) {
    if (findScriptEnd(closed ? s + '</script>' : s, 0, 'script') === s.length) return s;
    return s.replace(/<(?=!--|\/?script)/gi, '\\x3C');
  }
  if (findRawEnd(closed ? s + '</' + endName + '>' : s, 0, endName) === s.length) return s;
  const re = new RegExp('<(?=/' + endName + ')', 'gi');
  return s.replace(re, endName === 'style' ? '\\3C ' : '&lt;');
}

function writeComment(value) {
  let s = String(value).replace(NUL_RE_G, '\uFFFD');
  if (s.charCodeAt(0) === 62 /* > */ || s.startsWith('->')) s = ' ' + s;
  s = s.replace(/--(!?)>/g, '--$1&gt;');
  return '<!--' + s + '-->';
}

function writeDoctype(value) {
  return '<!' + String(value).replace(/>/g, '') + '>';
}

// Whether `value` is still what `src` decodes to (recorded when the
// token was produced).
function valueIsUnchanged(tok) {
  return typeof tok.src === 'string' && tok[ORIGINAL_VALUE] === tok.value;
}

// Whether data-state source text ends in something a following piece
// of text could complete: `<`, `</`, or a character reference that
// has not been terminated.
function tailIsOpen(src) {
  let i = src.length;
  if (i === 0) return false;
  const last = src.charCodeAt(i - 1);
  if (last === 60 /* < */) return true;
  if (last === 47 /* / */ && src.charCodeAt(i - 2) === 60) return true;
  while (i > 0) {
    const c = src.charCodeAt(i - 1);
    if (isAsciiAlnum(c) || c === 35 /* # */) i--; else break;
  }
  return i > 0 && src.charCodeAt(i - 1) === 38 /* & */;
}

function isTextLike(tok) {
  return tok.type === TOK_TEXT || tok.type === TOK_CDATA;
}

function textValue(tok) {
  if (tok.replaceText != null) return String(tok.replaceText);
  return tok.value == null ? '' : String(tok.value);
}

function shadowAttr(a) {
  return { name: String(a && a.name), value: a && a.value != null ? String(a.value) : '' };
}

function serializeTokens(tokens, options) {
  const list = [];
  for (const tok of tokens) if (tok) list.push(tok);
  const n = list.length;
  const context = resolveContext(options ? options.context : undefined,
    () => inferContextFromTokens(list));
  const builder = new TreeBuilder(0, context, options);
  let state = builder.initialTokState;
  let endName = null;
  const out = [];
  let pend = '';
  let k = 0;
  while (k < n) {
    const tok = list[k];
    const type = tok.type;

    if (state !== T_DATA) {
      // Everything up to the element's end tag is its text.
      let m = k;
      if (state === T_PLAINTEXT) {
        m = n;
      } else {
        while (m < n && !(list[m].type === TOK_END && list[m].tagName === endName)) m++;
      }
      let verbatim = true;
      let source = '';
      let text = '';
      for (let j = k; j < m; j++) {
        const t = list[j];
        const kind = t.type;
        let piece;
        let same = false;
        if (kind === TOK_TEXT) {
          piece = textValue(t);
          same = t.replaceText == null && valueIsUnchanged(t) && t.rawTag === endName &&
            t.raw === true && (state === T_RCDATA) === (t.rcdata === true) &&
            (j === k || list[j - 1].end === t.start);
        } else if (kind === TOK_CDATA) piece = textValue(t);
        else if (kind === TOK_START || kind === TOK_SELF) piece = writeStartTag(t);
        else if (kind === TOK_END) piece = writeEndTag(t);
        else if (kind === TOK_COMMENT) piece = writeComment(t.value == null ? '' : t.value);
        else if (kind === TOK_DOCTYPE) piece = writeDoctype(t.value == null ? '' : t.value);
        else piece = '';
        if (same) source += t.src; else if (piece !== '') verbatim = false;
        text += piece;
      }
      if (state === T_RCDATA) {
        out.push(verbatim ? source : escapeRcdataText(text));
      } else {
        out.push(writeRawText(verbatim ? source : text.replace(NUL_RE_G, '\uFFFD'), state, endName, m < n));
      }
      if (m === n && n > k) {
        // An end tag cut off by the end of input stays where it was.
        const tail = list[n - 1];
        if (tail.type === TOK_IGNORED && tail.kind === 'eof-in-tag' && typeof tail.src === 'string') {
          out.push(tail.src);
        }
      }
      if (m < n) {
        out.push(tagMatchesSource(list[m], true) ? list[m].src : writeEndTag(list[m]));
        builder.endTag({ start: 0, end: 0, tagName: endName });
        state = T_DATA;
        endName = null;
      }
      k = m + 1;
      continue;
    }

    if (isTextLike(tok)) {
      // A run of adjacent text tokens. A token is written from source
      // when it is unchanged and cannot fuse with what follows it: its
      // source does not end in an unfinished `<`, `</` or character
      // reference, or the next piece is the text that followed it in
      // the source. Everything else is escaped.
      let m = k;
      while (m < n && isTextLike(list[m])) m++;
      const escaped = [];
      const eligible = [];
      for (let j = k; j < m; j++) {
        const t = list[j];
        const value = textValue(t);
        let same = t.replaceText == null && valueIsUnchanged(t);
        if (t.type === TOK_CDATA) {
          if (pend !== '') {
            builder.chars(pend, 0, 0);
            pend = '';
          }
          if (builder.cdataAllowed()) {
            escaped.push('<![CDATA[' + value.replace(/\]\]>/g, ']]]]><![CDATA[>') + ']]>');
            if (same && !(t.src.endsWith(']]>') || j === n - 1)) same = false;
          } else {
            escaped.push(escapeDataText(value));
            same = false;
          }
        } else {
          escaped.push(t.replaceText != null ? value : escapeDataText(value));
          if (same && t.raw) same = false;
        }
        eligible.push(same);
        pend += value;
      }
      let nextVerbatim = false;
      for (let j = m - 1; j >= k; j--) {
        const t = list[j];
        let verbatim = eligible[j - k];
        if (verbatim && t.type === TOK_TEXT && tailIsOpen(t.src)) {
          if (j === m - 1) verbatim = m === n || !t.src.endsWith('</');
          else verbatim = nextVerbatim && list[j + 1].start === t.end;
        }
        if (verbatim) escaped[j - k] = t.src;
        nextVerbatim = verbatim;
      }
      for (let j = 0; j < escaped.length; j++) out.push(escaped[j]);
      k = m;
      continue;
    }

    k++;
    if (type === TOK_IGNORED) {
      if (typeof tok.src !== 'string') continue;
      // `</>` produces nothing wherever it stands; a tag cut off by the
      // end of input can only stay at the end.
      if (tok.kind === 'empty-end-tag') out.push('</>');
      else if (k === n) out.push(tok.src);
      continue;
    }
    if (pend !== '') {
      builder.chars(pend, 0, 0);
      pend = '';
    }
    if (type === TOK_START || type === TOK_SELF) {
      out.push(tagMatchesSource(tok, false) ? tok.src : writeStartTag(tok));
      const shadow = {
        start: 0, end: 0, tagName: String(tok.tagName), tagRaw: String(tok.tagName),
        attrs: Array.isArray(tok.attrs) ? tok.attrs.map(shadowAttr) : [],
      };
      if (type === TOK_SELF || tok.selfClosing) shadow.selfClosing = true;
      builder.startTag(shadow);
      if (builder.tokState !== T_DATA) {
        state = builder.tokState;
        endName = shadow.tagName;
      }
    } else if (type === TOK_END) {
      out.push(tagMatchesSource(tok, true) ? tok.src : writeEndTag(tok));
      builder.endTag({ start: 0, end: 0, tagName: String(tok.tagName) });
    } else if (type === TOK_COMMENT) {
      const value = tok.value == null ? '' : String(tok.value);
      // A comment that ran to the end of input has to be closed when
      // something now follows it.
      if (valueIsUnchanged(tok) && (k === n || isClosedComment(tok))) {
        out.push(tok.src);
      } else {
        out.push(writeComment(value));
      }
      builder.comment({ start: 0, end: 0, value });
    } else if (type === TOK_DOCTYPE) {
      const value = tok.value == null ? '' : String(tok.value);
      if (valueIsUnchanged(tok) && (k === n || tok.src.endsWith('>'))) out.push(tok.src);
      else out.push(writeDoctype(value));
      const body = /^doctype/i.test(value) ? value.slice(7) : value;
      const d = parseDoctype(body.replace(/>/g, ''), true);
      builder.doctype({
        start: 0, end: 0, value, name: d.name, publicId: d.publicId, systemId: d.systemId,
        forceQuirks: d.forceQuirks,
      });
    }
  }
  return out.join('');
}

// --- Tree serializer ---------------------------------------------------------
//
// serialize(node, options?) → string. Writes a tree (or subtree) as
// markup, in the format of the standard's fragment serialization
// algorithm: lowercase HTML tag names, case-adjusted SVG names,
// double-quoted attributes, no end tag for void elements.
//
// It is implemented on top of `serializeTokens`, so whether a text
// node is written raw or escaped is decided by what a parser will do
// with the output, not by the parent's tag name: text below an HTML
// `<script>` or `<style>` is raw, text below `<svg><style>` or
// `<svg><title>` (ordinary elements whose text the parser
// entity-decoded) is escaped. Text and attribute values therefore
// never become markup when the output is parsed again.
//
// As the standard notes, a serialize / parse round trip does not always
// reproduce the element structure (a `<p>` holding a `<div>`, nested
// `<form>`s, …).
//
// options.context: the context the output will be parsed in (see
// `tokenize`). By default it is the context the tree was parsed in
// (`parse` records it on the fragment root as `context`); for a
// hand-built tree, '#document' when there is a DOCTYPE or an `html`
// element at the top, otherwise inferred from the first tag.
function serialize(rootNode, options) {
  if (!rootNode) return '';
  const tokens = [];
  let isDocument = false;
  const stack = [{ node: rootNode, end: null, depth: 0 }];
  while (stack.length > 0) {
    const frame = stack.pop();
    if (frame.end !== null) {
      tokens.push(frame.end);
      continue;
    }
    const node = frame.node;
    if (!node) continue;
    if (node.type === 'text') {
      tokens.push({ type: TOK_TEXT, value: frame.lead ? '\n' + node.value : node.value });
      continue;
    }
    if (node.type === 'comment') {
      tokens.push({ type: TOK_COMMENT, value: node.value });
      continue;
    }
    if (node.type === 'doctype') {
      if (frame.depth <= 1) isDocument = true;
      tokens.push({ type: TOK_DOCTYPE, value: node.value });
      continue;
    }
    const ch = node.children || [];
    if (node.type === 'fragment') {
      for (let i = ch.length - 1; i >= 0; i--) {
        stack.push({ node: ch[i], end: null, depth: frame.depth + 1 });
      }
      continue;
    }
    if (node.type !== 'element') continue;
    const foreign = node.namespace === NS_SVG || node.namespace === NS_MATHML ||
      node.namespace === 'foreign';
    const tag = String(node.tag);
    if (!foreign && tag === 'html' && frame.depth <= 1 && rootNode.type === 'fragment') isDocument = true;
    const attrs = [];
    if (node.attrs) {
      let adjusted = null;
      if (foreign && node.attrList) {
        for (const a of node.attrList) {
          if (a && a.adjustedName) {
            if (adjusted === null) adjusted = Object.create(null);
            adjusted[a.name] = a.adjustedName;
          }
        }
      }
      for (const name in node.attrs) {
        if (!Object.prototype.hasOwnProperty.call(node.attrs, name)) continue;
        attrs.push({
          name,
          nameRaw: adjusted !== null && adjusted[name] ? adjusted[name] : name,
          value: node.attrs[name],
          quoted: '"',
        });
      }
    }
    tokens.push({
      type: TOK_START, tagName: tag,
      tagRaw: foreign ? (node.name || node.tagRaw || tag) : tag,
      attrs,
    });
    if (!foreign && (VOID_ELEMENTS.has(tag) || SERIALIZE_AS_VOID.has(tag))) continue;
    stack.push({ node: null, end: { type: TOK_END, tagName: tag, tagRaw: foreign ? (node.name || node.tagRaw || tag) : tag }, depth: 0 });
    // The parser drops one newline right after these start tags.
    const lead = !foreign && (tag === 'pre' || tag === 'textarea' || tag === 'listing') &&
      ch.length > 0 && ch[0] && ch[0].type === 'text' && String(ch[0].value).charCodeAt(0) === 10;
    for (let i = ch.length - 1; i >= 0; i--) {
      stack.push({ node: ch[i], end: null, depth: frame.depth + 1, lead: lead && i === 0 });
    }
  }
  let context = options ? options.context : undefined;
  if ((context === undefined || context === null || context === 'auto') && rootNode.type === 'fragment') {
    context = rootNode.context !== undefined ? rootNode.context : (isDocument ? '#document' : undefined);
  }
  return serializeTokens(tokens, Object.assign({}, options, { context }));
}

// --- Input sniffing ----------------------------------------------------------

// sniffHtml(text) → true when `text` is HTML markup rather than
// JavaScript source.
//
// A JavaScript Program can never begin with `<`, with one exception:
// in a classic script `<!--` starts a single-line comment. So, after a
// BOM, whitespace and any `<!-- … -->` comments, text whose next
// character is `<` followed by a tag-name start character, `!`, `/` or
// `?` is HTML. Text that consists only of `<!--` comments, or whose
// first comment is never closed, or that continues with something
// other than `<`, is treated as JavaScript: that is the reading under
// which the rest of the text can contain code (`<!-- hide` … `//-->`
// around a script body), and under the HTML reading it would contain
// no script at all.
function sniffHtml(text) {
  const s = String(text == null ? '' : text);
  const i = skipLeadingComments(s, true);
  if (i < 0 || s.charCodeAt(i) !== 60 /* < */) return false;
  const c = s.charCodeAt(i + 1);
  return isAsciiAlpha(c) || c === 33 /* ! */ || c === 47 /* / */ || c === 63 /* ? */;
}

function isAsciiWhitespaceCode(c) {
  return c === 0x20 || c === 0x09 || c === 0x0A || c === 0x0C || c === 0x0D;
}

function parseSrcsetUrls(srcsetStr) {
  const s = String(srcsetStr == null ? '' : srcsetStr);
  const n = s.length;
  if (n === 0) return [];
  const out = [];
  // WHATWG HTML §4.8.4.3.6 "Parsing a srcset attribute":
  // ASCII whitespace only (TAB, LF, FF, CR, SPACE — never Unicode NBSP),
  // internal commas preserved unless trailing on the URL, and commas inside
  // parenthesized descriptors ignored via the descriptor tokenizer state machine.
  let i = 0;
  while (i < n) {
    while (i < n && (isAsciiWhitespaceCode(s.charCodeAt(i)) || s.charCodeAt(i) === 0x2C /* , */)) i++;
    if (i >= n) break;
    const urlStart = i;
    while (i < n && !isAsciiWhitespaceCode(s.charCodeAt(i))) i++;
    let url = s.slice(urlStart, i);
    if (url.endsWith(',')) {
      while (url.endsWith(',')) url = url.slice(0, -1);
      if (url) out.push(url);
      continue;
    }
    if (url) out.push(url);
    while (i < n && isAsciiWhitespaceCode(s.charCodeAt(i))) i++;
    // Descriptor tokenizer: 0 = in descriptor, 1 = in parens, 2 = after descriptor.
    let state = 0;
    while (i < n) {
      const c = s.charCodeAt(i);
      if (state === 0) {
        if (isAsciiWhitespaceCode(c)) { state = 2; i++; }
        else if (c === 0x2C /* , */) { i++; break; }
        else if (c === 0x28 /* ( */) { state = 1; i++; }
        else { i++; }
      } else if (state === 1) {
        if (c === 0x29 /* ) */) { state = 0; i++; }
        else { i++; }
      } else {
        if (isAsciiWhitespaceCode(c)) { i++; }
        else { state = 0; }
      }
    }
  }
  return out;
}

module.exports = {
  urlScheme,
  isJavascriptUrl,
  javascriptUrlBody,
  parseSrcsetUrls,
  serializeTokens,
  serialize,
  sniffHtml,
};

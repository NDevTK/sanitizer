// html/tokenizer.js — WHATWG HTML5 tag scanning, DOCTYPE/quirks parsing,
// fragment-context resolution, and iterative streaming tokenizer driver.
// Strictly iterative; zero catch clauses.

'use strict';

const {
  NS_HTML, NS_SVG, NS_MATHML,
  isAsciiAlpha, isWs, isTagNameEnd, asciiLower,
  NON_WS_RE, NUL_RE_G, normalizeNewlines, replaceNul,
  decodeEntities, decodeAttrValue,
  T_DATA, T_RCDATA, T_SCRIPT, T_PLAINTEXT,
  ORIGINAL_VALUE,
} = require('./entities.js');

// --- Tag scanning ----------------------------------------------------------

function cleanName(raw) {
  return replaceNul(asciiLower(raw));
}

// Scan a start tag (`<` at `start`) or end tag (`</` at `start`) whose
// first name character is known to be an ASCII letter, following the
// tokenizer's tag-name / attribute states. `complete` is false when the
// input ends inside the tag, in which case the standard emits nothing.
function scanTag(src, start, isEnd) {
  const n = src.length;
  let i = start + (isEnd ? 2 : 1);
  const nameStart = i;
  while (i < n && !isTagNameEnd(src.charCodeAt(i))) i++;
  const tagRaw = src.slice(nameStart, i);
  const attrs = [];
  let dropped = null;
  let seen = null;
  let selfClosing = false;
  let complete = false;
  // For a tag cut off by the end of input: the part it stopped in, and
  // the attribute being read (even if it is a duplicate).
  let stoppedIn = i >= n ? 'tag-name' : 'between-attributes';
  let lastAttr = null;
  for (;;) {
    // Before attribute name.
    while (i < n && isWs(src.charCodeAt(i))) i++;
    if (i >= n) break;
    let c = src.charCodeAt(i);
    if (c === 62 /* > */) {
      i++;
      complete = true;
      break;
    }
    if (c === 47 /* / */) {
      // Self-closing start tag state: only `/>` closes; a lone `/` is
      // skipped.
      i++;
      if (src.charCodeAt(i) === 62) {
        i++;
        selfClosing = true;
        complete = true;
        break;
      }
      continue;
    }
    // Attribute name. The first character is always part of the name,
    // which is how `=onerror` becomes an attribute called "=onerror".
    const an = i;
    i++;
    while (i < n) {
      c = src.charCodeAt(i);
      if (isWs(c) || c === 47 || c === 62 || c === 61 /* = */) break;
      i++;
    }
    const nameRaw = src.slice(an, i);
    const name = cleanName(nameRaw);
    stoppedIn = i >= n ? 'attribute-name' : 'between-attributes';
    // After attribute name.
    while (i < n && isWs(src.charCodeAt(i))) i++;
    let value = '';
    let quoted = null;
    let isBoolean = true;
    let cutOff = false;
    if (src.charCodeAt(i) === 61 /* = */) {
      isBoolean = false;
      i++;
      // Before attribute value.
      while (i < n && isWs(src.charCodeAt(i))) i++;
      if (i >= n) {
        cutOff = true;
        stoppedIn = 'attribute-value';
      } else {
        c = src.charCodeAt(i);
        if (c === 34 /* " */ || c === 39 /* ' */) {
          quoted = c === 34 ? '"' : "'";
          const close = src.indexOf(quoted, i + 1);
          if (close < 0) {
            value = decodeAttrValue(src.slice(i + 1));
            i = n;
            cutOff = true;
            stoppedIn = 'attribute-value';
          } else {
            value = decodeAttrValue(src.slice(i + 1, close));
            i = close + 1;
          }
        } else if (c !== 62) {
          const vs = i;
          while (i < n) {
            c = src.charCodeAt(i);
            if (isWs(c) || c === 62) break;
            i++;
          }
          value = decodeAttrValue(src.slice(vs, i));
          if (i >= n) {
            cutOff = true;
            stoppedIn = 'attribute-value';
          }
        }
      }
    }
    const attr = { name, nameRaw, value, quoted, boolean: isBoolean };
    lastAttr = attr;
    // Duplicate attributes: the first one wins, later ones are removed
    // from the token.
    let dup = false;
    if (seen !== null) {
      dup = seen.has(name);
      if (!dup) seen.add(name);
    } else {
      for (let k = 0; k < attrs.length; k++) {
        if (attrs[k].name === name) { dup = true; break; }
      }
      if (!dup && attrs.length >= 8) {
        seen = new Set();
        for (let k = 0; k < attrs.length; k++) seen.add(attrs[k].name);
        seen.add(name);
      }
    }
    if (dup) {
      if (dropped === null) dropped = [];
      dropped.push(attr);
    } else {
      attrs.push(attr);
    }
    if (cutOff) break;
  }
  return {
    tagName: cleanName(tagRaw),
    tagRaw,
    attrs,
    dropped,
    selfClosing,
    complete,
    stoppedIn,
    lastAttr: stoppedIn === 'attribute-name' || stoppedIn === 'attribute-value' ? lastAttr : null,
    end: complete ? i : n,
  };
}

function matchesNameAt(src, at, name) {
  for (let k = 0; k < name.length; k++) {
    if ((src.charCodeAt(at + k) | 0x20) !== name.charCodeAt(k)) return false;
  }
  return true;
}

// End of RCDATA / RAWTEXT content starting at `from`: the index of the
// "appropriate end tag" (`</name` followed by whitespace, `/` or `>`),
// or the end of input.
function findRawEnd(src, from, name) {
  const n = src.length;
  if (name === null) return n;
  let p = from;
  for (;;) {
    const k = src.indexOf('</', p);
    if (k < 0) return n;
    if (matchesNameAt(src, k + 2, name) &&
        isTagNameEnd(src.charCodeAt(k + 2 + name.length))) {
      return k;
    }
    p = k + 2;
  }
}

// End of script data starting at `from`, honouring the escaped
// (`<!--`) and double-escaped (`<!-- <script`) states: inside
// `<!-- <script> … </script>` the inner end tag does not close the
// element. Returns the index of the terminating `</script`, or the end
// of input.
function findScriptEnd(src, from, name) {
  const n = src.length;
  if (name === null) return n;
  let mode = 0;       // 0 script data, 1 escaped, 2 double escaped
  let p = from;
  let lt = -2;        // cached next `<` (-2 unknown, -1 none)
  let dash = -2;      // cached next `-->`
  for (;;) {
    if (lt !== -1 && lt < p) lt = src.indexOf('<', p);
    if (lt === -1) return n;
    if (mode !== 0) {
      if (dash !== -1 && dash < p) dash = src.indexOf('-->', p);
      if (dash !== -1 && dash < lt) {
        mode = 0;
        p = dash + 3;
        continue;
      }
    }
    const c = src.charCodeAt(lt + 1);
    if (c === 47 /* / */) {
      if (matchesNameAt(src, lt + 2, 'script') && isTagNameEnd(src.charCodeAt(lt + 8))) {
        if (mode !== 2) return lt;
        mode = 1;
        p = lt + 9;
        continue;
      }
      p = lt + 2;
      continue;
    }
    if (mode === 0) {
      if (c === 33 /* ! */ && src.charCodeAt(lt + 2) === 45 && src.charCodeAt(lt + 3) === 45) {
        mode = 1;
        // The dashes of `<!--` count towards a closing `-->`.
        p = lt + 2;
        continue;
      }
    } else if (mode === 1) {
      if (matchesNameAt(src, lt + 1, 'script') && isTagNameEnd(src.charCodeAt(lt + 7))) {
        mode = 2;
        p = lt + 8;
        continue;
      }
    }
    p = lt + 1;
  }
}

// --- DOCTYPE ---------------------------------------------------------------

// Parse the inside of a DOCTYPE (`body` is the text after `<!DOCTYPE`
// up to, not including, the closing `>`; `closed` is false when the
// input ended first). Follows the DOCTYPE tokenizer states, including
// which malformations set the force-quirks flag.
function parseDoctype(body, closed) {
  const n = body.length;
  let i = 0;
  let name = null;
  let publicId = null;
  let systemId = null;
  function skipWs() {
    while (i < n && isWs(body.charCodeAt(i))) i++;
  }
  function atQuote() {
    return i < n && (body[i] === '"' || body[i] === "'");
  }
  // Reads the quoted identifier at `i`; returns null when it is cut
  // off by the `>` (or end of input) that ended the DOCTYPE.
  function readId() {
    const close = body.indexOf(body[i], i + 1);
    const id = replaceNul(normalizeNewlines(close < 0 ? body.slice(i + 1) : body.slice(i + 1, close)));
    i = close < 0 ? n : close + 1;
    return { id, cut: close < 0 };
  }
  function done(forceQuirks) {
    return { name, publicId, systemId, forceQuirks };
  }
  skipWs();
  if (i >= n) return done(true);
  const ns = i;
  while (i < n && !isWs(body.charCodeAt(i))) i++;
  name = cleanName(body.slice(ns, i));
  skipWs();
  if (i >= n) return done(!closed);
  const keyword = asciiLower(body.slice(i, i + 6));
  if (keyword !== 'public' && keyword !== 'system') return done(true);
  i += 6;
  skipWs();
  if (!atQuote()) return done(true);
  let r = readId();
  if (keyword === 'public') {
    publicId = r.id;
    if (r.cut) return done(true);
    skipWs();
    if (i >= n) return done(!closed);
    if (!atQuote()) return done(true);
    r = readId();
  }
  systemId = r.id;
  if (r.cut) return done(true);
  skipWs();
  // Anything after the system identifier is ignored without forcing
  // quirks mode; only running out of input directly after it does.
  return done(i >= n && !closed);
}

const QUIRKS_PUBLIC_PREFIXES = [
  '+//silmaril//dtd html pro v0r11 19970101//',
  '-//as//dtd html 3.0 aswedit + extensions//',
  '-//advasoft ltd//dtd html 3.0 aswedit + extensions//',
  '-//ietf//dtd html 2.0 level 1//',
  '-//ietf//dtd html 2.0 level 2//',
  '-//ietf//dtd html 2.0 strict level 1//',
  '-//ietf//dtd html 2.0 strict level 2//',
  '-//ietf//dtd html 2.0 strict//',
  '-//ietf//dtd html 2.0//',
  '-//ietf//dtd html 2.1e//',
  '-//ietf//dtd html 3.0//',
  '-//ietf//dtd html 3.2 final//',
  '-//ietf//dtd html 3.2//',
  '-//ietf//dtd html 3//',
  '-//ietf//dtd html level 0//',
  '-//ietf//dtd html level 1//',
  '-//ietf//dtd html level 2//',
  '-//ietf//dtd html level 3//',
  '-//ietf//dtd html strict level 0//',
  '-//ietf//dtd html strict level 1//',
  '-//ietf//dtd html strict level 2//',
  '-//ietf//dtd html strict level 3//',
  '-//ietf//dtd html strict//',
  '-//ietf//dtd html//',
  '-//metrius//dtd metrius presentational//',
  '-//microsoft//dtd internet explorer 2.0 html strict//',
  '-//microsoft//dtd internet explorer 2.0 html//',
  '-//microsoft//dtd internet explorer 2.0 tables//',
  '-//microsoft//dtd internet explorer 3.0 html strict//',
  '-//microsoft//dtd internet explorer 3.0 html//',
  '-//microsoft//dtd internet explorer 3.0 tables//',
  '-//netscape comm. corp.//dtd html//',
  '-//netscape comm. corp.//dtd strict html//',
  "-//o'reilly and associates//dtd html 2.0//",
  "-//o'reilly and associates//dtd html extended 1.0//",
  "-//o'reilly and associates//dtd html extended relaxed 1.0//",
  '-//sq//dtd html 2.0 hotmetal + extensions//',
  '-//softquad software//dtd hotmetal pro 6.0::19990601::extensions to html 4.0//',
  '-//softquad//dtd hotmetal pro 4.0::19971010::extensions to html 4.0//',
  '-//spyglass//dtd html 2.0 extended//',
  '-//sun microsystems corp.//dtd hotjava html//',
  '-//sun microsystems corp.//dtd hotjava strict html//',
  '-//w3c//dtd html 3 1995-03-24//',
  '-//w3c//dtd html 3.2 draft//',
  '-//w3c//dtd html 3.2 final//',
  '-//w3c//dtd html 3.2//',
  '-//w3c//dtd html 3.2s draft//',
  '-//w3c//dtd html 4.0 frameset//',
  '-//w3c//dtd html 4.0 transitional//',
  '-//w3c//dtd html experimental 19960712//',
  '-//w3c//dtd html experimental 970421//',
  '-//w3c//dtd w3 html//',
  '-//w3o//dtd w3 html 3.0//',
  '-//webtechs//dtd mozilla html 2.0//',
  '-//webtechs//dtd mozilla html//',
];

// Whether a DOCTYPE token puts the document in quirks mode (which
// changes one parsing rule: `<table>` does not close an open `<p>`).
function doctypeIsQuirky(tok) {
  if (tok.forceQuirks || tok.name !== 'html') return true;
  const pub = tok.publicId === null ? null : asciiLower(tok.publicId);
  const sys = tok.systemId === null ? null : asciiLower(tok.systemId);
  if (sys === 'http://www.ibm.com/data/dtd/v11/ibmxhtml1-transitional.dtd') return true;
  if (pub === null) return false;
  if (pub === '-//w3o//dtd w3 html strict 3.0//en//' ||
      pub === '-/w3c/dtd html 4.0 transitional/en' ||
      pub === 'html') {
    return true;
  }
  for (let k = 0; k < QUIRKS_PUBLIC_PREFIXES.length; k++) {
    if (pub.startsWith(QUIRKS_PUBLIC_PREFIXES[k])) return true;
  }
  if (sys === null &&
      (pub.startsWith('-//w3c//dtd html 4.01 frameset//') ||
       pub.startsWith('-//w3c//dtd html 4.01 transitional//'))) {
    return true;
  }
  return false;
}

// --- Parsing context -------------------------------------------------------

const AUTO_CONTEXT = new Map([
  ['html', '#document'], ['head', '#document'], ['body', '#document'], ['frameset', '#document'],
  ['tr', 'tbody'], ['td', 'tr'], ['th', 'tr'],
  ['tbody', 'table'], ['thead', 'table'], ['tfoot', 'table'], ['caption', 'table'],
  ['colgroup', 'table'], ['col', 'colgroup'], ['frame', 'frameset'],
]);

// Offset of the first character after leading whitespace, a BOM and
// `<!-- … -->` comments, or -1 when a comment is not closed. With
// `jsSpace` the additional JavaScript white space characters are
// skipped too. The two closing sequences are searched for at most once
// per stretch of input, so many comments stay linear.
function skipLeadingComments(src, jsSpace) {
  const n = src.length;
  let i = 0;
  let ddAt = -2;
  let dbAt = -2;
  for (;;) {
    while (i < n) {
      const c = src.charCodeAt(i);
      if (isWs(c) || c === 0xFEFF ||
          (jsSpace && (c === 0x0B || c === 0xA0 || c === 0x2028 || c === 0x2029))) {
        i++;
      } else {
        break;
      }
    }
    if (!src.startsWith('<!--', i)) return i;
    if (ddAt !== -1 && ddAt < i + 2) ddAt = src.indexOf('-->', i + 2);
    if (dbAt !== -1 && dbAt < i + 4) dbAt = src.indexOf('--!>', i + 4);
    if (ddAt === -1 && dbAt === -1) return -1;
    if (dbAt === -1 || (ddAt !== -1 && ddAt <= dbAt)) i = ddAt + 3;
    else i = dbAt + 4;
  }
}

function inferContext(src) {
  const i = skipLeadingComments(src, false);
  if (i < 0 || src.charCodeAt(i) !== 60 /* < */) return 'div';
  if (src.charCodeAt(i + 1) === 33 /* ! */) {
    return asciiLower(src.slice(i + 2, i + 9)) === 'doctype' ? '#document' : 'div';
  }
  if (!isAsciiAlpha(src.charCodeAt(i + 1))) return 'div';
  let j = i + 1;
  while (j < src.length && !isTagNameEnd(src.charCodeAt(j))) j++;
  return AUTO_CONTEXT.get(asciiLower(src.slice(i + 1, j))) || 'div';
}

function inferContextFromTokens(tokens) {
  for (let k = 0; k < tokens.length; k++) {
    const t = tokens[k];
    if (!t) continue;
    if (t.type === 'comment' || t.type === 'ignored') continue;
    if (t.type === 'text') {
      if (!NON_WS_RE.test(String(t.value == null ? '' : t.value).replace(/\uFEFF/g, ''))) continue;
      return 'div';
    }
    if (t.type === 'doctype') return '#document';
    if (t.type === 'start' || t.type === 'self') {
      return AUTO_CONTEXT.get(String(t.tagName)) || 'div';
    }
    return 'div';
  }
  return 'div';
}

// Normalise options.context: null for a document, { name, ns, attrs }
// for a fragment.
function resolveContext(context, infer) {
  let ctx = context;
  if (ctx === undefined || ctx === null || ctx === 'auto') ctx = infer();
  if (ctx === '#document') return null;
  if (typeof ctx === 'string') {
    const name = asciiLower(ctx);
    if (name === 'svg') return { name, ns: NS_SVG, attrs: [] };
    if (name === 'math') return { name, ns: NS_MATHML, attrs: [] };
    return { name, ns: NS_HTML, attrs: [] };
  }
  const ns = ctx.namespace === NS_SVG || ctx.namespace === NS_MATHML ? ctx.namespace : NS_HTML;
  const attrs = [];
  if (ctx.attrs) {
    for (const key of Object.keys(ctx.attrs)) {
      attrs.push({ name: asciiLower(key), value: String(ctx.attrs[key]) });
    }
  }
  return {
    name: asciiLower(String(ctx.tag || ctx.name || 'div')), ns, attrs,
    insideForm: !!ctx.insideForm,
  };
}

// --- Tokenizer ---------------------------------------------------------------

const TOK_TEXT = 'text';
const TOK_START = 'start';
const TOK_END = 'end';
const TOK_SELF = 'self';
const TOK_COMMENT = 'comment';
const TOK_DOCTYPE = 'doctype';
const TOK_CDATA = 'cdata';
const TOK_IGNORED = 'ignored';

// Run the tokenizer and the tree builder over `src`. Returns the token
// list; the tree is available from the builder.
function run(src, builder) {
  const n = src.length;
  const tokens = [];
  let state = builder.initialTokState;
  let endName = null;          // tag name of the "appropriate end tag"
  let i = 0;

  // Character tokens are handed to the tree builder as one run per
  // stretch of text between two other tokens.
  let pend = '';
  let pendStart = 0;
  let pendEnd = 0;

  // Cached forward searches (each needle is searched for at most once
  // per stretch of input, which keeps inputs like 100k unterminated
  // `<!--` or `<!x` linear).
  let gtAt = -2;
  let ddAt = -2;       // `-->`
  let dbAt = -2;       // `--!>`
  let cdAt = -2;       // `]]>`

  // A byte order mark at the start of a document belongs to its
  // encoding, not to its content: decoding removes it before the
  // tokenizer runs. It is kept as an empty text token so that offsets
  // and source text still line up. (In a fragment — a string handed to
  // innerHTML — U+FEFF is an ordinary character.)
  if (builder.ctx === null && src.charCodeAt(0) === 0xFEFF) {
    tokens.push({ type: TOK_TEXT, start: 0, end: 1, value: '', src: '\uFEFF', [ORIGINAL_VALUE]: '' });
    i = 1;
  }

  while (i < n) {
    if (state !== T_DATA) {
      // RCDATA / RAWTEXT / script data / PLAINTEXT: text up to the
      // appropriate end tag.
      let stop;
      if (state === T_PLAINTEXT) stop = n;
      else if (state === T_SCRIPT) stop = findScriptEnd(src, i, endName);
      else stop = findRawEnd(src, i, endName);
      if (stop > i) {
        const raw = src.slice(i, stop);
        let value = replaceNul(normalizeNewlines(raw));
        const rcdata = state === T_RCDATA;
        if (rcdata) value = decodeEntities(value, false);
        const tok = {
          type: TOK_TEXT, start: i, end: stop, value, src: raw, rawTag: endName,
          [ORIGINAL_VALUE]: value,
        };
        tok.raw = true;
        if (rcdata) tok.rcdata = true;
        tokens.push(tok);
        if (pend === '') pendStart = i;
        pend += value;
        pendEnd = stop;
        i = stop;
      }
      if (i >= n) break;
      const tag = scanTag(src, i, true);
      if (!tag.complete) {
        tokens.push({
          type: TOK_IGNORED, kind: 'eof-in-tag', start: i, end: n, src: src.slice(i),
          partial: { end: true, tagName: tag.tagName, tagRaw: tag.tagRaw, attrs: tag.attrs, stoppedIn: tag.stoppedIn, attr: tag.lastAttr },
        });
        i = n;
        break;
      }
      const tok = {
        type: TOK_END, start: i, end: tag.end, tagName: tag.tagName, tagRaw: tag.tagRaw,
        src: src.slice(i, tag.end),
      };
      tokens.push(tok);
      if (pend !== '') {
        builder.chars(pend, pendStart, pendEnd);
        pend = '';
      }
      builder.endTag(tok);
      state = T_DATA;
      endName = null;
      i = tag.end;
      continue;
    }

    // Data state: text up to the next `<` that opens markup.
    let lt;
    let from = i;
    for (;;) {
      lt = src.indexOf('<', from);
      if (lt < 0) { lt = n; break; }
      const c = src.charCodeAt(lt + 1);
      if (isAsciiAlpha(c) || c === 33 /* ! */ || c === 63 /* ? */) break;
      if (c === 47 /* / */) {
        if (lt + 2 >= n) lt = n;      // `</` at the end of input is text
        break;
      }
      from = lt + 1;
    }
    if (lt > i) {
      const raw = src.slice(i, lt);
      let value = normalizeNewlines(raw);
      if (value.indexOf('&') >= 0) value = decodeEntities(value, false);
      let tokValue = value;
      if (value.indexOf('\0') >= 0) {
        // U+0000 is dropped in HTML content and replaced in foreign
        // content; the tree builder decides which applies.
        if (pend !== '') {
          builder.chars(pend, pendStart, pendEnd);
          pend = '';
        }
        tokValue = builder.charsAreForeign()
          ? value.replace(NUL_RE_G, '\uFFFD')
          : value.replace(NUL_RE_G, '');
      }
      tokens.push({
        type: TOK_TEXT, start: i, end: lt, value: tokValue, src: raw,
        [ORIGINAL_VALUE]: tokValue,
      });
      if (pend === '') pendStart = i;
      pend += value;
      pendEnd = lt;
      i = lt;
      if (i >= n) break;
    }

    const c1 = src.charCodeAt(i + 1);
    if (isAsciiAlpha(c1)) {
      const tag = scanTag(src, i, false);
      if (!tag.complete) {
        tokens.push({
          type: TOK_IGNORED, kind: 'eof-in-tag', start: i, end: n, src: src.slice(i),
          partial: { end: false, tagName: tag.tagName, tagRaw: tag.tagRaw, attrs: tag.attrs, stoppedIn: tag.stoppedIn, attr: tag.lastAttr },
        });
        i = n;
        break;
      }
      const tok = {
        type: TOK_START, start: i, end: tag.end, tagName: tag.tagName, tagRaw: tag.tagRaw,
        attrs: tag.attrs, src: src.slice(i, tag.end),
      };
      if (tag.dropped !== null) tok.droppedAttrs = tag.dropped;
      if (tag.selfClosing) tok.selfClosing = true;
      tokens.push(tok);
      if (pend !== '') {
        builder.chars(pend, pendStart, pendEnd);
        pend = '';
      }
      builder.startTag(tok);
      i = tag.end;
      if (builder.tokState !== T_DATA) {
        state = builder.tokState;
        endName = tag.tagName;
      } else if (tag.selfClosing) {
        tok.type = TOK_SELF;
        // `<div/>`: the slash is ignored and the element stays open.
        if (!builder.ack && !tok.ignored) tok.slashIgnored = true;
      }
      continue;
    }

    if (c1 === 47 /* / */) {
      const c2 = src.charCodeAt(i + 2);
      if (isAsciiAlpha(c2)) {
        const tag = scanTag(src, i, true);
        if (!tag.complete) {
          tokens.push({
            type: TOK_IGNORED, kind: 'eof-in-tag', start: i, end: n, src: src.slice(i),
            partial: { end: true, tagName: tag.tagName, tagRaw: tag.tagRaw, attrs: tag.attrs, stoppedIn: tag.stoppedIn, attr: tag.lastAttr },
          });
          i = n;
          break;
        }
        const tok = {
          type: TOK_END, start: i, end: tag.end, tagName: tag.tagName, tagRaw: tag.tagRaw,
          src: src.slice(i, tag.end),
        };
        tokens.push(tok);
        if (pend !== '') {
          builder.chars(pend, pendStart, pendEnd);
          pend = '';
        }
        builder.endTag(tok);
        i = tag.end;
        continue;
      }
      if (c2 === 62 /* > */) {
        // `</>` emits nothing at all.
        tokens.push({ type: TOK_IGNORED, kind: 'empty-end-tag', start: i, end: i + 3, src: '</>' });
        i += 3;
        continue;
      }
    }

    // Comments, DOCTYPE, CDATA sections and bogus comments.
    let tok;
    if (c1 === 33 && src.charCodeAt(i + 2) === 45 && src.charCodeAt(i + 3) === 45) {
      if (ddAt !== -1 && ddAt < i + 2) ddAt = src.indexOf('-->', i + 2);
      if (dbAt !== -1 && dbAt < i + 4) dbAt = src.indexOf('--!>', i + 4);
      let dataEnd;
      let end;
      if (ddAt === -1 && dbAt === -1) {
        dataEnd = n;
        end = n;
        // An unterminated comment drops a trailing `-`, `--` or `--!`
        // that was on its way to closing it.
        const body = src.slice(i + 4);
        if (body.endsWith('--!')) dataEnd = n - 3;
        else if (body.endsWith('--')) dataEnd = n - 2;
        else if (body.endsWith('-')) dataEnd = n - 1;
        if (dataEnd < i + 4) dataEnd = i + 4;
      } else if (dbAt === -1 || (ddAt !== -1 && ddAt <= dbAt)) {
        dataEnd = ddAt;
        end = ddAt + 3;
      } else {
        dataEnd = dbAt;
        end = dbAt + 4;
      }
      const value = dataEnd > i + 4 ? replaceNul(normalizeNewlines(src.slice(i + 4, dataEnd))) : '';
      tok = {
        type: TOK_COMMENT, start: i, end, value, src: src.slice(i, end),
        [ORIGINAL_VALUE]: value,
      };
    } else if (c1 === 33 && asciiLower(src.slice(i + 2, i + 9)) === 'doctype') {
      if (gtAt !== -1 && gtAt < i) gtAt = src.indexOf('>', i);
      const closed = gtAt !== -1;
      const end = closed ? gtAt + 1 : n;
      const inner = src.slice(i + 9, closed ? gtAt : n);
      const d = parseDoctype(inner, closed);
      const value = src.slice(i + 2, closed ? gtAt : n);
      tok = {
        type: TOK_DOCTYPE, start: i, end, value,
        name: d.name, publicId: d.publicId, systemId: d.systemId, forceQuirks: d.forceQuirks,
        src: src.slice(i, end),
        [ORIGINAL_VALUE]: value,
      };
      tokens.push(tok);
      if (pend !== '') {
        builder.chars(pend, pendStart, pendEnd);
        pend = '';
      }
      builder.doctype(tok);
      i = end;
      continue;
    } else {
      let isCdata = false;
      if (c1 === 33 && src.startsWith('[CDATA[', i + 2)) {
        if (pend !== '') {
          builder.chars(pend, pendStart, pendEnd);
          pend = '';
        }
        isCdata = builder.cdataAllowed();
      }
      if (isCdata) {
        if (cdAt !== -1 && cdAt < i + 9) cdAt = src.indexOf(']]>', i + 9);
        const dataEnd = cdAt === -1 ? n : cdAt;
        const end = cdAt === -1 ? n : cdAt + 3;
        const value = normalizeNewlines(src.slice(i + 9, dataEnd));
        const tokValue = replaceNul(value);
        tokens.push({
          type: TOK_CDATA, start: i, end, value: tokValue, src: src.slice(i, end),
          [ORIGINAL_VALUE]: tokValue,
        });
        if (value !== '') {
          if (pend === '') pendStart = i;
          pend += value;
          pendEnd = end;
        }
        i = end;
        continue;
      }
      // Bogus comment: everything up to the next `>`. The data starts
      // after `<!` or `</`, and at the `?` of `<?`.
      if (gtAt !== -1 && gtAt < i) gtAt = src.indexOf('>', i);
      const dataEnd = gtAt === -1 ? n : gtAt;
      const end = gtAt === -1 ? n : gtAt + 1;
      const value = replaceNul(normalizeNewlines(src.slice(c1 === 63 ? i + 1 : i + 2, dataEnd)));
      tok = {
        type: TOK_COMMENT, start: i, end, value, bogus: true, src: src.slice(i, end),
        [ORIGINAL_VALUE]: value,
      };
    }
    tokens.push(tok);
    if (pend !== '') {
      builder.chars(pend, pendStart, pendEnd);
      pend = '';
    }
    builder.comment(tok);
    i = tok.end;
  }

  if (pend !== '') builder.chars(pend, pendStart, pendEnd);
  builder.finalTokState = state;
  builder.finalEndName = endName;
  builder.finalForeign = builder.charsAreForeign();
  builder.eof(n);
  return tokens;
}

module.exports = {
  cleanName,
  scanTag,
  findRawEnd,
  findScriptEnd,
  parseDoctype,
  doctypeIsQuirky,
  skipLeadingComments,
  inferContext,
  inferContextFromTokens,
  resolveContext,
  TOK_TEXT,
  TOK_START,
  TOK_END,
  TOK_SELF,
  TOK_COMMENT,
  TOK_DOCTYPE,
  TOK_CDATA,
  TOK_IGNORED,
  run,
};

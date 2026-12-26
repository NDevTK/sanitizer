// html/entities.js — HTML element classes, ASCII/newline character utilities,
// WHATWG HTML5 named/numeric character-reference decoding, and shared HTML
// tokenizer/tree-builder constants. Strictly iterative; zero catch clauses.

'use strict';

const ENTITY_DATA = require('../html-entities.js');
const { freezeSet } = require('../immutable.js');

// --- Element classes -----------------------------------------------------

// Void elements per the HTML Standard. Checked lowercase.
const VOID_ELEMENTS = freezeSet([
  'area', 'base', 'br', 'col', 'embed', 'hr', 'img',
  'input', 'link', 'meta', 'param', 'source', 'track', 'wbr',
]);

// Elements the fragment serialization algorithm also writes without an
// end tag.
const SERIALIZE_AS_VOID = freezeSet([
  'basefont', 'bgsound', 'frame', 'keygen',
]);

// HTML elements whose content the tokenizer does not treat as markup
// (when scripting is enabled). Only meaningful for elements in the HTML
// namespace: inside SVG / MathML these names are ordinary elements.
const RCDATA_ELEMENTS = freezeSet(['textarea', 'title']);
const RAWTEXT_ELEMENTS = freezeSet([
  'script', 'style', 'xmp', 'iframe', 'noembed', 'noframes', 'noscript',
  'plaintext',
]);
// Union of the two, kept under its historical name.
const RAW_TEXT_ELEMENTS = freezeSet([...RAWTEXT_ELEMENTS, ...RCDATA_ELEMENTS]);

const NS_HTML = 'html';
const NS_SVG = 'svg';
const NS_MATHML = 'mathml';

// --- Character classes ---------------------------------------------------

function isAsciiAlpha(code) {
  return (code >= 65 && code <= 90) || (code >= 97 && code <= 122);
}
function isAsciiAlnum(code) {
  return (code >= 48 && code <= 57) ||
    (code >= 65 && code <= 90) ||
    (code >= 97 && code <= 122);
}
// Tokenizer whitespace: TAB, LF, FF, SPACE — and CR, which the input
// stream preprocessing turns into LF before the tokenizer sees it.
function isWs(code) {
  return code === 32 || code === 9 || code === 10 || code === 13 || code === 12;
}
function isTagNameEnd(code) {
  return code === 32 || code === 9 || code === 10 || code === 13 || code === 12 ||
    code === 47 /* / */ || code === 62 /* > */;
}

const UPPER_RE = /[A-Z]/;
const UPPER_RE_G = /[A-Z]/g;
function lowerChar(c) { return String.fromCharCode(c.charCodeAt(0) + 32); }
// ASCII-only lowercasing: `String.prototype.toLowerCase` also maps
// non-ASCII characters (U+212A KELVIN SIGN → `k`), which the standard
// does not.
function asciiLower(s) {
  return UPPER_RE.test(s) ? s.replace(UPPER_RE_G, lowerChar) : s;
}

const NON_WS_RE = /[^\t\n\f\r ]/;
const NON_WS_RE_G = /[^\t\n\f\r ]+/g;
const NUL_RE_G = /\0/g;
const CR_RE_G = /\r\n?/g;

function normalizeNewlines(s) {
  return s.indexOf('\r') >= 0 ? s.replace(CR_RE_G, '\n') : s;
}
function replaceNul(s) {
  return s.indexOf('\0') >= 0 ? s.replace(NUL_RE_G, '\uFFFD') : s;
}
function leadingWsLength(s) {
  let k = 0;
  while (k < s.length && isWs(s.charCodeAt(k))) k++;
  return k;
}

// --- Character references ------------------------------------------------

// name → replacement, for every name in the standard's table (without
// the leading `&` and trailing `;`).
const ENTITY_MAP = new Map();
// The legacy names that are also recognised without a semicolon.
const LEGACY_ENTITY_MAP = new Map();
let legacyMaxLength = 0;
let legacyMinLength = Infinity;

(function loadEntityTable() {
  function add(nameField, value) {
    let name = nameField;
    if (name.charCodeAt(name.length - 1) === 33 /* ! */) {
      name = name.slice(0, -1);
      LEGACY_ENTITY_MAP.set(name, value);
      if (name.length > legacyMaxLength) legacyMaxLength = name.length;
      if (name.length < legacyMinLength) legacyMinLength = name.length;
    }
    ENTITY_MAP.set(name, value);
  }
  let cp = 0;
  for (const group of ENTITY_DATA.SINGLE.split(',')) {
    const colon = group.indexOf(':');
    cp += parseInt(group.slice(0, colon), 36);
    const value = String.fromCodePoint(cp);
    for (const name of group.slice(colon + 1).split('/')) add(name, value);
  }
  for (const entry of ENTITY_DATA.MULTI.split(',')) {
    const colon = entry.indexOf(':');
    let value = '';
    for (const part of entry.slice(colon + 1).split('.')) {
      value += String.fromCodePoint(parseInt(part, 36));
    }
    add(entry.slice(0, colon), value);
  }
})();

// Prototype-less name → replacement object, kept for consumers that
// used the old (partial) table.
const NAMED_ENTITIES = Object.create(null);
for (const [name, value] of ENTITY_MAP) NAMED_ENTITIES[name] = value;
Object.freeze(NAMED_ENTITIES);

// Numeric references in the C1 range are remapped as Windows-1252.
const C1_REMAP = [
  0x20AC, 0, 0x201A, 0x0192, 0x201E, 0x2026, 0x2020, 0x2021,
  0x02C6, 0x2030, 0x0160, 0x2039, 0x0152, 0, 0x017D, 0,
  0, 0x2018, 0x2019, 0x201C, 0x201D, 0x2022, 0x2013, 0x2014,
  0x02DC, 0x2122, 0x0161, 0x203A, 0x0153, 0, 0x017E, 0x0178,
];

function numericReference(cp) {
  if (cp === 0 || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return '\uFFFD';
  if (cp >= 0x80 && cp <= 0x9F) {
    const mapped = C1_REMAP[cp - 0x80];
    if (mapped !== 0) cp = mapped;
  }
  return String.fromCodePoint(cp);
}

// decodeEntities(s, inAttribute) — replace character references in `s`
// as the tokenizer does. `inAttribute` selects the attribute-value
// rule: a named reference without `;` that is followed by `=` or an
// ASCII alphanumeric is left alone.
function decodeEntities(s, inAttribute) {
  let amp = s.indexOf('&');
  if (amp < 0) return s;
  const n = s.length;
  let out = '';
  let last = 0;
  while (amp >= 0) {
    const i = amp + 1;
    let rep = null;
    let end = i;
    const c = s.charCodeAt(i);
    if (c === 35 /* # */) {
      let j = i + 1;
      const x = s.charCodeAt(j);
      const hex = x === 120 /* x */ || x === 88 /* X */;
      if (hex) j++;
      const digitsStart = j;
      let cp = 0;
      for (; j < n; j++) {
        const d = s.charCodeAt(j);
        let v;
        if (d >= 48 && d <= 57) v = d - 48;
        else if (hex && d >= 65 && d <= 70) v = d - 55;
        else if (hex && d >= 97 && d <= 102) v = d - 87;
        else break;
        // Saturate instead of overflowing: anything above U+10FFFF
        // decodes to U+FFFD however many digits follow.
        if (cp <= 0x10FFFF) cp = cp * (hex ? 16 : 10) + v;
      }
      if (j > digitsStart) {
        if (s.charCodeAt(j) === 59 /* ; */) j++;
        rep = numericReference(cp);
        end = j;
      }
    } else if (isAsciiAlnum(c)) {
      let j = i + 1;
      while (j < n && isAsciiAlnum(s.charCodeAt(j))) j++;
      if (s.charCodeAt(j) === 59 /* ; */) {
        const value = ENTITY_MAP.get(s.slice(i, j));
        if (value !== undefined) {
          rep = value;
          end = j + 1;
        }
      }
      if (rep === null) {
        // Longest legacy name that is a prefix of the run.
        let len = j - i < legacyMaxLength ? j - i : legacyMaxLength;
        for (; len >= legacyMinLength; len--) {
          const value = LEGACY_ENTITY_MAP.get(s.slice(i, i + len));
          if (value === undefined) continue;
          if (inAttribute) {
            const next = s.charCodeAt(i + len);
            if (next === 61 /* = */ || isAsciiAlnum(next)) break;
          }
          rep = value;
          end = i + len;
          break;
        }
      }
    }
    if (rep !== null) {
      out += s.slice(last, amp) + rep;
      last = end;
      amp = s.indexOf('&', end);
    } else {
      amp = s.indexOf('&', i);
    }
  }
  return last === 0 ? s : out + s.slice(last);
}

// Value of an attribute as the tokenizer computes it from its source
// text: newline normalization, NUL replacement, character references.
function decodeAttrValue(raw) {
  let s = raw;
  if (s.indexOf('\r') >= 0) s = s.replace(CR_RE_G, '\n');
  if (s.indexOf('\0') >= 0) s = s.replace(NUL_RE_G, '\uFFFD');
  return s.indexOf('&') >= 0 ? decodeEntities(s, true) : s;
}

// Tokenizer content states the tree builder can request.
const T_DATA = 0;
const T_RCDATA = 1;
const T_RAWTEXT = 2;
const T_SCRIPT = 3;
const T_PLAINTEXT = 4;

// The value a text / comment / doctype / CDATA token had when it was
// produced, so the serializer can tell whether `src` still describes it.
const ORIGINAL_VALUE = Symbol('jsanalyze.html.originalValue');

// WHATWG HTML Living Standard §8.1.7.2 (`GlobalEventHandlers`,
// `WindowEventHandlers`, `DocumentAndElementEventHandlers`) and standard
// WebIDL `EventHandler` IDL attributes (XHR, WebSocket, MessagePort, Worker,
// EventSource, BroadcastChannel, FileReader, IndexedDB, Navigation, WebRTC,
// ServiceWorker, Media, Pointer/Touch/Animation/Transition).
// Ordinary JS properties that merely begin with `"on"` (e.g. `once`, `only`)
// are NOT event handler IDL attributes and must not register DOM listeners.
const EVENT_HANDLER_IDL_ATTRS = freezeSet([
  // GlobalEventHandlers
  'onabort', 'onauxclick', 'onbeforeinput', 'onbeforematch', 'onbeforetoggle',
  'onblur', 'oncancel', 'oncanplay', 'oncanplaythrough', 'onchange', 'onclick',
  'onclose', 'oncommand', 'oncontentvisibilityautostatechange', 'oncontextlost',
  'oncontextmenu', 'oncontextrestored', 'oncopy', 'oncuechange', 'oncut',
  'ondblclick', 'ondrag', 'ondragend', 'ondragenter', 'ondragexit', 'ondragleave',
  'ondragover', 'ondragstart', 'ondrop', 'ondurationchange', 'onemptied',
  'onended', 'onerror', 'onfocus', 'onfocusin', 'onfocusout', 'onformdata',
  'ongotpointercapture', 'oninput', 'oninvalid', 'onkeydown', 'onkeypress',
  'onkeyup', 'onload', 'onloadeddata', 'onloadedmetadata', 'onloadstart',
  'onlostpointercapture', 'onmousedown', 'onmouseenter', 'onmouseleave',
  'onmousemove', 'onmouseout', 'onmouseover', 'onmouseup', 'onmousewheel',
  'onpaste', 'onpause', 'onplay', 'onplaying', 'onpointercancel', 'onpointerdown',
  'onpointerenter', 'onpointerleave', 'onpointermove', 'onpointerout',
  'onpointerover', 'onpointerrawupdate', 'onpointerup', 'onprogress',
  'onratechange', 'onreset', 'onresize', 'onscroll', 'onscrollend',
  'onscrollsnapchange', 'onscrollsnapchanging', 'onsearch',
  'onsecuritypolicyviolation', 'onseeked', 'onseeking', 'onselect',
  'onselectionchange', 'onselectstart', 'onshow', 'onslotchange', 'onstalled',
  'onsubmit', 'onsuspend', 'ontimeupdate', 'ontoggle', 'ontouchcancel',
  'ontouchend', 'ontouchmove', 'ontouchstart', 'ontransitioncancel',
  'ontransitionend', 'ontransitionrun', 'ontransitionstart', 'onvolumechange',
  'onwaiting', 'onwebkitanimationend', 'onwebkitanimationiteration',
  'onwebkitanimationstart', 'onwebkittransitionend', 'onwheel',
  'onanimationcancel', 'onanimationend', 'onanimationiteration', 'onanimationstart',
  'oncompositionend', 'oncompositionstart', 'oncompositionupdate',
  // WindowEventHandlers & Document
  'onafterprint', 'onappinstalled', 'onbeforeinstallprompt', 'onbeforeprint',
  'onbeforeunload', 'ondevicemotion', 'ondeviceorientation',
  'ondeviceorientationabsolute', 'onfullscreenchange', 'onfullscreenerror',
  'ongamepadconnected', 'ongamepaddisconnected', 'onhashchange',
  'onlanguagechange', 'onmessage', 'onmessageerror', 'onoffline', 'ononline',
  'onpagehide', 'onpagereveal', 'onpageshow', 'onpageswap', 'onpopstate',
  'onreadystate', 'onreadystatechange', 'onrejectionhandled', 'onstorage',
  'onunhandledrejection', 'onunload', 'onvisibilitychange',
  // XHR / FileReader / WebSocket / EventSource / IndexedDB / Navigation / WebRTC / SW
  'onloadend', 'ontimeout', 'onopen', 'onclosing', 'onbufferedamountlow',
  'onsuccess', 'onupgradeneeded', 'onblocked', 'oncomplete', 'onversionchange',
  'onnavigate', 'onnavigatesuccess', 'onnavigateerror', 'oncurrententrychange',
  'onstatechange', 'onupdatefound', 'oncontrollerchange', 'onactivate', 'onfetch',
  'oninstall', 'onpush', 'onsync', 'onnotificationclick', 'onnotificationclose',
  'onicecandidate', 'onicecandidateerror', 'oniceconnectionstatechange',
  'onicegatheringstatechange', 'onconnectionstatechange', 'onsignalingstatechange',
  'onnegotiationneeded', 'ondatachannel', 'ontrack', 'onaddstream', 'onremovestream',
  'onfinish', 'onremove', 'onresourcetimingbufferfull',
]);

module.exports = {
  VOID_ELEMENTS,
  SERIALIZE_AS_VOID,
  RCDATA_ELEMENTS,
  RAWTEXT_ELEMENTS,
  RAW_TEXT_ELEMENTS,
  EVENT_HANDLER_IDL_ATTRS,
  NS_HTML,
  NS_SVG,
  NS_MATHML,
  isAsciiAlpha,
  isAsciiAlnum,
  isWs,
  isTagNameEnd,
  asciiLower,
  NON_WS_RE,
  NON_WS_RE_G,
  NUL_RE_G,
  normalizeNewlines,
  replaceNul,
  leadingWsLength,
  NAMED_ENTITIES,
  decodeEntities,
  decodeAttrValue,
  T_DATA,
  T_RCDATA,
  T_RAWTEXT,
  T_SCRIPT,
  T_PLAINTEXT,
  ORIGINAL_VALUE,
};

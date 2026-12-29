// taint-facts.js — what a sanitizer, escaper or guard PROVES about a
// tainted string, and whether that is enough for the place it lands.
//
// A tainted Value may carry `sanitizedFor`: a frozen Set of FACT TOKENS.
// Every token is a true statement about the value; the abstract domain
// joins token sets by intersection (a statement survives a join only if
// it holds on both sides) and never interprets them. This module is the
// only place that gives tokens a meaning.
//
// Token vocabulary
// ----------------
//
//   Content facts — hold for every attacker-derived character of the
//   value (they survive concatenation with trusted text and taking
//   substrings):
//     '!<' '!>' '!"' "!'" '!&' '!`' '!=' '!:' '!/' '!\\'   the character does not occur
//     '!ws'     no ASCII whitespace (TAB LF FF CR SPACE)
//     'num'     only [0-9A-Za-z.+-] forming number / boolean literal text
//     '&ent'    every '&' starts a character reference written by an
//               escaper (decoding yields only & < > " ' ` = /)
//
//   Shape facts:
//     'atom'    the value is ONE uninterrupted attacker-derived string
//               (no trusted literal text has been concatenated into it)
//     'markup'  the atom is sanitizer-produced well-formed safe markup
//     'U:st:<s>' state of the URL-prefix automaton after the whole value
//     'H:end:<s>' HTML tokenizer state after the whole value (parsed from
//               the data state)
//
//   Sink-class facts — "the WHOLE value is inert at a sink of this
//   class": 'html' (fragment parsed from the data state), 'url' /
//   'navigation' (never a script-scheme URL), 'url-origin' (the URL's
//   origin is not attacker-chosen), 'code', 'css', and
//   'exploit:<shape>'. The sink check (`isInertAtSink`) only ever looks
//   at these; everything else exists so they can be DERIVED when values
//   are combined.
//
// Where facts come from and go
// ----------------------------
//
//   * A guard or sanitizer yields content/shape facts for an atom
//     (`atomFacts`, `factsFromCharSet`, `factsFromLiterals`,
//     `factsFromUrlStates`); `close()` derives the sink-class facts.
//   * EVERY string-building path (`+`, `+=`, template literals, `concat`,
//     `join`, padding) goes through `concatFacts`, which runs the HTML
//     tokenizer and the URL-prefix automaton over the trusted literal
//     text and checks each tainted atom against the context it lands in:
//     an escaper is enough inside element text or a quoted plain
//     attribute, never inside a URL attribute (unless the scheme is
//     proven), an event handler, a script/style body, `srcdoc`, an
//     attribute name or a tag name. The verdict is stored back as the
//     'html' / 'url' / … class facts plus the two end states, so it
//     survives joins and loop widening.
//   * Any other string operation DROPS facts unless it is allowlisted
//     here as preserving them (`propagate`, `replaceFacts`).
//
// Untainted strings
// -----------------
//
// An untainted string is never a finding, but the text in front of a
// tainted piece decides the context that piece lands in. The walk over
// a string under construction therefore never skips a piece:
//
//   * known text (a literal) is tokenized;
//   * an untainted string the engine BUILT (`'<a title="' + cfg.t`) is
//     not concrete any more, so it carries its own summary as tokens —
//     'H:end:<s>' / 'U:st:<s>' (end states when it starts the string)
//     and the content facts '!<' '!>' '!"' "!'" '!ws' its known text
//     satisfies. The domain merges these through `mergePositional`
//     (registered below): two summaries that disagree merge to the
//     UNKNOWN state, they are never dropped;
//   * an untainted value with unknown content and no summary
//     (`document.title`, a config value, a call result) is assumed
//     WELL-FORMED FOR ITS SLOT: element text / a complete fragment in the
//     data state, a value that does not close its attribute inside an
//     attribute value, inert text inside a raw-text element or comment.
//     Where that slot is not known — a tag name, an attribute name,
//     between attributes, a half-read token — the tokenizer state after
//     it is UNKNOWN, and every later tainted piece is reported.
//
// Strictly iterative, catch-free.

'use strict';

const D = require("./domain.js");
const RX = require("./regex.js");
const DEFAULT_TYPEDB = require("./default-typedb.js");
const {
  CHAR_TOKENS, WS_CHARS, PRINTABLE_ASCII_SET, charToken, inertAsText, isContentToken, findPrefixed,
  T_WS, T_NUM, T_IDENT_WS, T_PATH_SEG, T_PATH_CANON, T_PATH_ROOT_CLAMPED, T_PATH_REL_SAFE, T_SHELL_SAFE,
  T_SH_DQUOT_ESC, T_SH_WORD, SH_SQUOT_OPEN, SH_DQUOT_OPEN,
  SH_CMD_SQUOT_OPEN, SH_CMD_DQUOT_OPEN, SH_ARG_END, SH_ARG_SPACE,
  T_CSS_SAFE, CSS_SAFE_VALUE_RE,
  T_JS_IDENT, JS_IDENT_RE, J_BIND, T_JS_BS_EVEN, T_JS_SQUOT_ESC, T_JS_DQUOT_ESC, J_PREFIX,
  T_ENT, T_ATOM, T_MARKUP, U_PREFIX, U_ASCII, H_PREFIX,
  C_HTML, C_URL, C_NAV, C_ORIGIN, C_CODE, C_CODE_PARAM, C_CSS, C_CSS_SAFE_HOLES, C_NO_CSS_RES, CSS_NO_RES_CHAR_RE, WHOLE_HTML_DELIMS, wholeCharToken, C_PATH, C_COMMAND,
  freeze, isLabelled,
  urlStep, urlRun, urlRunAscii, urlPrefixIsAscii, urlStepSet, urlHole, urlTrusted,
  urlFinalSchemeSafe, urlFinalOriginSafe, urlAfterArbitrary, urlBuilt,
  HTML_DATA, HTML_UNKNOWN, htmlRun, htmlHole, htmlSer, htmlDe,
  attrClass, dropTokensViolatedBy,
  endsWithJsBindingDeclKeyword, startsWithJsBindingDeclTail,
  strHasJsBsEven, strHasJsQuoteEsc, scanJsCodeLiteral,
  isTrustedShellCmdPrefix, splitShellCmdOpenQuote, classifyShellTailLiteral,
  TRUSTED_CONTENT, TRUSTED_ATOM,
  litSummary, summaryFromTokens, mergeSummaries, trustedSummary, summaryTokens,
  mergePositional: _mergePositional, leqPositional: _leqPositional, htmlTrusted,
} = require("./domain/positional-facts.js");

// ECMA-262 §15.1 FormalParameters bare-identifier-plus-whitespace alphabet:
// `[A-Za-z0-9_$\s]`. Any string whose characters lie strictly inside this set
// contains zero punctuation (`=`, `(`, `)`, `{`, `}`, `[`, `]`, `,`, `;`, `/`,
// quotes, backticks, `.`) and therefore when parsed as `FormalParameters` can
// ONLY parse as a single `BindingIdentifier` or throw `SyntaxError`.
const JS_IDENT_WS_SET = RX.csUnion(RX.CS_WORD, RX.csUnion(RX.csFromChars('$'), RX.CS_SPACE));
// Strict ASCII JS IdentifierName alphabet (`[A-Za-z0-9_$]`, zero whitespace or
// Unicode line terminators). Safe in binding declaration position (`var <id> =`).
const JS_IDENT_SET = RX.csUnion(RX.CS_WORD, RX.csFromChars('$'));
// W3C CSS Syntax Level 3 token-safe value alphabet (`[A-Za-z0-9_#.,%+- ]`):
// forbids `(`, `)`, `:`, `;`, `{`, `}`, `@`, `\`, `/`, `*`, quotes, brackets,
// HTML delimiters, and controls.
const CSS_SAFE_VALUE_SET = RX.csUnion(RX.CS_WORD, RX.csFromChars('#.,%+- '));

function mergePositional(a, b, base, db) {
  return _mergePositional(a, b, base, db || DEFAULT_TYPEDB);
}

function leqPositional(a, b, db) {
  return _leqPositional(a, b, db || DEFAULT_TYPEDB);
}

// --- Fact construction ------------------------------------------------------


// Derive every implied token for an ATOM from its content / shape facts.
function closeAtom(tokens) {
  const set = new Set(tokens);
  set.add(T_ATOM);
  if (set.has(T_NUM)) {
    for (let i = 0; i < CHAR_TOKENS.length; i++) set.add(charToken(CHAR_TOKENS[i]));
    set.add(T_WS);
    set.add(C_CODE);
    set.add(J_PREFIX + '0');
    set.add(C_CODE_PARAM);
    set.add(C_CSS);
    set.add(C_CSS_SAFE_HOLES);
    set.add(C_NO_CSS_RES);
    set.add(C_PATH);
    set.add(C_COMMAND);
    set.add(T_SH_DQUOT_ESC);
    set.add(T_SH_WORD);
    set.add(T_JS_BS_EVEN);
    set.add(T_JS_SQUOT_ESC);
    set.add(T_JS_DQUOT_ESC);
  }
  if (set.has(T_IDENT_WS)) {
    set.add(C_CODE_PARAM);
  }
  if (set.has(T_JS_IDENT)) {
    set.add(T_JS_BS_EVEN);
    set.add(T_JS_SQUOT_ESC);
    set.add(T_JS_DQUOT_ESC);
  }
  if (set.has(T_PATH_SEG)) {
    set.add(C_PATH);
  }
  if (set.has(T_SHELL_SAFE)) {
    set.add(C_COMMAND);
    set.add(C_PATH);
    set.add(T_SH_DQUOT_ESC);
    set.add(T_SH_WORD);
    set.add(T_JS_BS_EVEN);
    set.add(T_JS_SQUOT_ESC);
    set.add(T_JS_DQUOT_ESC);
  }
  if (set.has(charToken('\\'))) {
    set.add(T_JS_BS_EVEN);
  }
  if (set.has(T_JS_BS_EVEN)) {
    if (set.has(charToken("'"))) set.add(T_JS_SQUOT_ESC);
    if (set.has(charToken('"'))) set.add(T_JS_DQUOT_ESC);
  }
  if (set.has(T_CSS_SAFE)) {
    set.add(C_CSS);
    set.add(C_CSS_SAFE_HOLES);
    set.add(C_NO_CSS_RES);
  }
  // HTML: an atom in the data state.
  if (inertAsText(set) || set.has(T_MARKUP)) {
    set.add(C_HTML);
    set.add(H_PREFIX + 'data');
  }
  // URL: derive the automaton state when the guard did not supply one.
  let ust = findPrefixed(set, U_PREFIX);
  if (ust === null && set.has(charToken(':'))) {
    ust = (set.has(charToken('/')) && set.has(charToken('\\'))) ? 'T' : 'Ts';
    set.add(U_PREFIX + ust);
  }
  if (ust !== null) {
    if (urlFinalSchemeSafe(ust)) { set.add(C_URL); set.add(C_NAV); }
    if (urlFinalOriginSafe(ust)) set.add(C_ORIGIN);
  }
  return freeze(set);
}

// Content tokens for a string whose every character lies in `charSet`
// (a regex.js CharSet; null = unknown).
function charSetTokens(charSet) {
  const tokens = new Set();
  if (charSet === null) return tokens;
  for (let i = 0; i < CHAR_TOKENS.length; i++) {
    if (!RX.csHas(charSet, CHAR_TOKENS[i].charCodeAt(0))) tokens.add(charToken(CHAR_TOKENS[i]));
  }
  let ws = false;
  for (let i = 0; i < WS_CHARS.length; i++) if (RX.csHas(charSet, WS_CHARS.charCodeAt(i))) ws = true;
  if (!ws) tokens.add(T_WS);
  if (RX.csSubset(charSet, RX.CS_DIGIT)) tokens.add(T_NUM);
  if (RX.csSubset(charSet, JS_IDENT_WS_SET)) tokens.add(T_IDENT_WS);
  if (RX.csSubset(charSet, JS_IDENT_SET)) tokens.add(T_JS_IDENT);
  if (!RX.csHas(charSet, 0x2F) && !RX.csHas(charSet, 0x5C) && !RX.csHas(charSet, 0x3A) &&
      !RX.csHas(charSet, 0x2E) && !RX.csHas(charSet, 0x00)) {
    tokens.add(T_PATH_SEG);
  }
  if (RX.csSubset(charSet, RX.CS_WORD)) tokens.add(T_SHELL_SAFE);
  if (RX.csSubset(charSet, CSS_SAFE_VALUE_SET)) tokens.add(T_CSS_SAFE);
  return tokens;
}

// Facts for an atom whose every character lies in `charSet`.
function factsFromCharSet(charSet) {
  return closeAtom(charSetTokens(charSet));
}

// Precomputed ASCII bitmask for CHAR_TOKENS (bits 0..9) + WS_CHARS (bit 10).
const CHAR_MASK_TBL = (() => {
  const tbl = new Uint16Array(128);
  for (let i = 0; i < CHAR_TOKENS.length; i++) {
    const cc = CHAR_TOKENS[i].charCodeAt(0);
    if (cc < 128) tbl[cc] |= (1 << i);
  }
  const wsBit = 1 << CHAR_TOKENS.length;
  for (let i = 0; i < WS_CHARS.length; i++) {
    const cc = WS_CHARS.charCodeAt(i);
    if (cc < 128) tbl[cc] |= wsBit;
  }
  return tbl;
})();
const BS_MASK_BIT = 1 << CHAR_TOKENS.indexOf('\\');
const SQUOT_MASK_BIT = 1 << CHAR_TOKENS.indexOf("'");
const DQUOT_MASK_BIT = 1 << CHAR_TOKENS.indexOf('"');
const WS_MASK_BIT = 1 << CHAR_TOKENS.length;
const ALL_CHAR_WS_MASK = (1 << (CHAR_TOKENS.length + 1)) - 1;
const _factsFromLiteralsArrMemo = new WeakMap();
const _concreteValFactsMemo = new WeakMap();
const _oneOfStrFactsMemo = new WeakMap();

// Facts for an atom known to equal one of `literals` (finite allowlist,
// equality refinement, literal regex alternation).
function factsFromLiterals(literals) {
  if (!Array.isArray(literals) || literals.length === 0) return null;
  const isFrozenArr = Object.isFrozen(literals);
  if (isFrozenArr) {
    const hit = _factsFromLiteralsArrMemo.get(literals);
    if (hit !== undefined) return hit;
  }
  const tokens = new Set();
  let allNum = true;
  let allIdentWs = true;
  let allJsIdent = true;
  let allJsBsEven = true;
  let allJsSquotEsc = true;
  let allJsDquotEsc = true;
  let allPathSeg = true;
  let allShellSafe = true;
  let allCssSafe = true;
  let allAscii = true;
  let seenMask = 0;
  let hasUrlB = false;
  const states = new Set();
  for (let i = 0; i < literals.length; i++) {
    const v = literals[i];
    const s = typeof v === 'string' ? v : String(v);
    const needJsEsc = allJsBsEven || allJsSquotEsc || allJsDquotEsc;
    let strMask = 0;
    if (seenMask !== ALL_CHAR_WS_MASK || needJsEsc) {
      for (let k = 0; k < s.length; k++) {
        const cc = s.charCodeAt(k);
        if (cc < 128) {
          const b = CHAR_MASK_TBL[cc];
          if (b) {
            strMask |= b;
            seenMask |= b;
            if (!needJsEsc && seenMask === ALL_CHAR_WS_MASK) break;
          }
        }
      }
    }
    if (allNum && !(typeof v === 'number' && Number.isFinite(v)) && typeof v !== 'boolean' && !/^\d+$/.test(s)) {
      allNum = false;
    }
    if (allIdentWs && !/^[\w$\s]*$/.test(s)) allIdentWs = false;
    if (allJsIdent && !JS_IDENT_RE.test(s)) allJsIdent = false;
    if (needJsEsc) {
      if ((strMask & BS_MASK_BIT) !== 0) {
        if (allJsBsEven && !strHasJsBsEven(s)) allJsBsEven = false;
        if (allJsSquotEsc && !strHasJsQuoteEsc(s, "'")) allJsSquotEsc = false;
        if (allJsDquotEsc && !strHasJsQuoteEsc(s, '"')) allJsDquotEsc = false;
      } else {
        if (allJsSquotEsc && (strMask & SQUOT_MASK_BIT) !== 0) allJsSquotEsc = false;
        if (allJsDquotEsc && (strMask & DQUOT_MASK_BIT) !== 0) allJsDquotEsc = false;
      }
    }
    if (allPathSeg) {
      if (/[\/\\:\0]|\.\./.test(s) || (s.length > 0 && (s[0] === '.' || s[s.length - 1] === '.'))) {
        allPathSeg = false;
      } else if (s.length > 0) {
        const trimmed = s.trim();
        if (trimmed.length > 0 && (trimmed[0] === '.' || trimmed[trimmed.length - 1] === '.')) {
          allPathSeg = false;
        }
      }
    }
    if (allShellSafe && !/^[A-Za-z0-9_]*$/.test(s)) allShellSafe = false;
    if (allCssSafe && !CSS_SAFE_VALUE_RE.test(s)) allCssSafe = false;
    if (allAscii && !urlPrefixIsAscii(s)) allAscii = false;
    if (!hasUrlB) {
      const st = urlRun('0', s);
      states.add(st);
      if (st === 'B') hasUrlB = true;
    }
    if (seenMask === ALL_CHAR_WS_MASK && hasUrlB &&
        !allNum && !allIdentWs && !allJsIdent && !allJsBsEven &&
        !allJsSquotEsc && !allJsDquotEsc && !allPathSeg &&
        !allShellSafe && !allCssSafe && !allAscii) {
      break;
    }
  }
  for (let i = 0; i < CHAR_TOKENS.length; i++) {
    if ((seenMask & (1 << i)) === 0) tokens.add(charToken(CHAR_TOKENS[i]));
  }
  if ((seenMask & WS_MASK_BIT) === 0) tokens.add(T_WS);
  if (allNum) tokens.add(T_NUM);
  if (allIdentWs) tokens.add(T_IDENT_WS);
  if (allJsIdent) tokens.add(T_JS_IDENT);
  if (allJsBsEven) tokens.add(T_JS_BS_EVEN);
  if (allJsSquotEsc) tokens.add(T_JS_SQUOT_ESC);
  if (allJsDquotEsc) tokens.add(T_JS_DQUOT_ESC);
  if (allPathSeg) tokens.add(T_PATH_SEG);
  if (allShellSafe) tokens.add(T_SHELL_SAFE);
  if (allCssSafe) tokens.add(T_CSS_SAFE);
  if (allAscii) tokens.add(U_ASCII);
  const res = closeAtomWithUrlStates(tokens, states);
  if (isFrozenArr) _factsFromLiteralsArrMemo.set(literals, res);
  return res;
}

function factsOfConcreteStringVal(v) {
  let hit = _concreteValFactsMemo.get(v);
  if (hit !== undefined) return hit;
  hit = factsFromLiterals([String(v.value)]);
  _concreteValFactsMemo.set(v, hit);
  return hit;
}

function factsOfStringifiedOneOfVal(v) {
  let hit = _oneOfStrFactsMemo.get(v);
  if (hit !== undefined) return hit;
  hit = factsFromLiterals(v.values.map(x => String(x)));
  _oneOfStrFactsMemo.set(v, hit);
  return hit;
}

// Collapse the set of URL states a WHOLE string can end in into one
// state token (or null when nothing useful is common to all of them).
// A single state is exact. Several states are summarised by the weakest
// DECIDED verdict that holds for each of them whatever text follows
// ('O' / 'S' are absorbing, so the claim stays true under appending).
function summarizeFinalUrlStates(states) {
  if (!states || states.size === 0) return null;
  if (states.size === 1) {
    for (const s of states) return s === 'B' ? null : s;
  }
  let after = 'O';
  for (const s of states) {
    const a = urlAfterArbitrary(s);
    if (a === 'B') return null;
    if (a === 'S') after = 'S';
  }
  return after;
}

// Build the facts of an atom from content tokens plus the set of URL
// states the WHOLE atom can end in. The whole-value URL class facts are
// taken from the final states themselves (a string that is exactly "/"
// is same-origin even though "/" followed by more text need not be).
function closeAtomWithUrlStates(tokens, states) {
  const t = new Set(tokens);
  const ust = summarizeFinalUrlStates(states);
  if (ust !== null) t.add(U_PREFIX + ust);
  const closed = closeAtom(t);
  if (!states || states.size === 0) return closed;
  let allOrigin = true;
  let allScheme = true;
  for (const s of states) {
    if (!urlFinalOriginSafe(s)) allOrigin = false;
    if (!urlFinalSchemeSafe(s)) allScheme = false;
  }
  if (!allScheme && !allOrigin) return closed;
  const out = new Set(closed);
  if (allScheme) { out.add(C_URL); out.add(C_NAV); }
  if (allOrigin) out.add(C_ORIGIN);
  return freeze(out);
}

// Facts for an atom that has a PREFIX driving the URL automaton into one
// of `states`, followed by arbitrary text (`startsWith`, `^…` regex).
// Pass `asciiDecided = true` when the prefix was proven ASCII-only and
// not decided by a strippable whitespace character (`urlPrefixIsAscii`).
function factsFromUrlPrefixStates(states, asciiDecided) {
  if (!states || states.size === 0) return null;
  let after = 'O';
  for (const s of states) {
    const a = urlAfterArbitrary(s);
    if (a === 'B') return null;
    if (a === 'S') after = 'S';
  }
  const tokens = [U_PREFIX + after];
  if (asciiDecided === true) tokens.push(U_ASCII);
  return closeAtom(tokens);
}

// POSIX path containment theorem: if `valOrFacts` was canonicalized by
// `path.posix.{resolve,join,normalize}` (`T_PATH_CANON` — so any leading-slash
// result has zero `.` / `..` / empty segments) and passes a prefix check
// against a clean concrete directory prefix `prefix` of the form `/<seg>+/`
// (length >= 3, starts and ends with `/`, no `\\`, `\0`, `//`, `.`, or `..`
// segments), then every concrete value of `valOrFacts` lies strictly inside
// `prefix` and is safe at a `path` sink (`C_PATH`).
function factsFromPathPrefix(prefix, valOrFacts) {
  if (typeof prefix !== 'string' || prefix.length < 3) return null;
  if (prefix.charCodeAt(0) !== 47 || prefix.charCodeAt(prefix.length - 1) !== 47) return null;
  if (prefix.indexOf('\\') !== -1 || prefix.indexOf('\0') !== -1 || prefix.indexOf('//') !== -1) return null;
  const inner = prefix.slice(1, -1);
  if (inner.length === 0) return null;
  let segStart = 0;
  for (let i = 0; i <= inner.length; i++) {
    if (i === inner.length || inner.charCodeAt(i) === 47) {
      const segLen = i - segStart;
      if (segLen === 0) return null;
      if (segLen === 1 && inner.charCodeAt(segStart) === 46) return null;
      if (segLen === 2 && inner.charCodeAt(segStart) === 46 && inner.charCodeAt(segStart + 1) === 46) return null;
      segStart = i + 1;
    }
  }
  if (!valOrFacts) return null;
  if (valOrFacts instanceof Set) {
    return valOrFacts.has(T_PATH_CANON) ? freeze(new Set([C_PATH])) : null;
  }
  const variants = D.disjunctVariants(valOrFacts);
  let sawTainted = false;
  for (let i = 0; i < variants.length; i++) {
    const vv = variants[i];
    if (!isLabelled(vv)) continue;
    sawTainted = true;
    const vf = factsOfValue(vv);
    if (!vf || !vf.has(T_PATH_CANON)) return null;
  }
  return sawTainted ? freeze(new Set([C_PATH])) : null;
}

// Facts a successful regex guard establishes about its WHOLE subject.
// `parsed` is a regex.js parse result. Returns a token Set or null.
function factsFromRegexGuard(parsed) {
  if (!parsed || !parsed.ok) return null;
  // A sticky / global regex resumes at lastIndex: not a whole-string
  // check unless the caller proved lastIndex is 0 (callers pass such
  // regexes only then).
  const g = RX.guardSummary(parsed);
  // A merely start-anchored regex (`/^https:\/\//`) constrains a prefix
  // only. Its exact meaning is carried by the branch's SMT path
  // condition (the solver then refutes e.g. a `javascript:` witness);
  // no whole-string fact is drawn from it.
  if (!g.wholeString) return null;
  const nfa = RX.buildNfa(g.body, parsed.flags);
  const states = RX.runTransducer(nfa, ['0'], urlStepSet);
  const tokens = charSetTokens(g.alphabet);
  if (g.alphabet !== null && RX.csSubset(g.alphabet, PRINTABLE_ASCII_SET)) {
    tokens.add(U_ASCII);
  }
  if (!RX.nfaMayAccept(nfa, '__proto__', parsed.flags)) tokens.add('!__proto__');
  if (!RX.nfaMayAccept(nfa, 'constructor', parsed.flags)) tokens.add('!constructor');
  if (!RX.nfaMayAccept(nfa, 'prototype', parsed.flags)) tokens.add('!prototype');
  return closeAtomWithUrlStates(tokens, states);
}

// Facts a FAILED stateless `re.test(s)` establishes about its subject `s`.
// When `re` has neither `g` nor `y` flags (`!RX.isStateful(parsed)`), `lastIndex`
// is never consulted: any unanchored single-character alternative (e.g. `/[&<>"']/`,
// `/<|>|"|'/`, or negated class `/[^a-z0-9]/`) that matches a single character `c`
// guarantees `s` does NOT contain `c`, and any exact unanchored literal alternative
// spelling `'__proto__'`, `'constructor'`, or `'prototype'` guarantees `s` is not
// that string.
function factsFromNegatedRegexTest(parsed) {
  if (!parsed || !parsed.ok || RX.isStateful(parsed.flags)) return null;
  const alts = RX.topAlternatives(parsed.ast);
  if (!alts || alts.length === 0) return null;
  const excludedTokens = new Set();
  const isCaseInsensitive = !!(parsed.flags && parsed.flags.i);
  const unwrapGroup = (node) => {
    let cur = node;
    while (cur && cur.type === 'group') cur = cur.body;
    return cur;
  };
  let excludedCharSet = [];
  const mergeCs = (cs) => {
    if (!cs || cs.length === 0) return;
    excludedCharSet = excludedCharSet.length === 0 ? cs : RX.csUnion(excludedCharSet, cs);
  };
  const exactLiteral = (node) => {
    const n = unwrapGroup(node);
    if (!n) return null;
    if (n.type === 'char') return String.fromCodePoint(n.cp);
    if (n.type === 'seq' && Array.isArray(n.items)) {
      let s = '';
      for (let i = 0; i < n.items.length; i++) {
        const it = unwrapGroup(n.items[i]);
        if (!it || it.type !== 'char') return null;
        s += String.fromCodePoint(it.cp);
      }
      return s;
    }
    return null;
  };
  const boundaryCovers = (node, anchorKind) => {
    let hasAnchor = false;
    let hasSlash = false;
    let hasBackslash = false;
    const stack = [node];
    while (stack.length > 0) {
      const cur = unwrapGroup(stack.pop());
      if (!cur) continue;
      if (cur.type === 'alt' && Array.isArray(cur.alts)) {
        for (let ai = 0; ai < cur.alts.length; ai++) stack.push(cur.alts[ai]);
      } else if (cur.type === 'assert' && cur.kind === anchorKind) {
        hasAnchor = true;
      } else if (cur.type === 'char') {
        if (cur.cp === 47) hasSlash = true;
        else if (cur.cp === 92) hasBackslash = true;
      } else if (cur.type === 'class' && cur.set) {
        const eff = cur.negated ? RX.csNegate(cur.set) : cur.set;
        if (RX.csHas(eff, 47)) hasSlash = true;
        if (RX.csHas(eff, 92)) hasBackslash = true;
      }
    }
    return hasAnchor && hasSlash && hasBackslash;
  };
  for (let i = 0; i < alts.length; i++) {
    const alt = alts[i];
    if (!alt || alt.start || alt.end) continue;
    const n = unwrapGroup(alt.body);
    if (!n) continue;
    if (n.type === 'char') {
      const ch = String.fromCodePoint(n.cp);
      mergeCs([[n.cp, n.cp]]);
      if (isCaseInsensitive) {
        const lo = ch.toLowerCase().codePointAt(0);
        const hi = ch.toUpperCase().codePointAt(0);
        if (lo !== n.cp) mergeCs([[lo, lo]]);
        if (hi !== n.cp) mergeCs([[hi, hi]]);
      }
    } else if (n.type === 'class' && n.set) {
      const eff = n.negated ? RX.csNegate(n.set) : n.set;
      mergeCs(eff);
    } else {
      const lit = exactLiteral(n);
      if (lit === '__proto__' || lit === 'constructor' || lit === 'prototype') {
        excludedTokens.add('!' + lit);
      } else if (lit === '..') {
        excludedTokens.add(T_PATH_ROOT_CLAMPED);
      } else if (n.type === 'seq' && Array.isArray(n.items)) {
        if (n.items.length === 4) {
          const d1 = unwrapGroup(n.items[1]);
          const d2 = unwrapGroup(n.items[2]);
          if (d1 && d1.type === 'char' && d1.cp === 46 &&
              d2 && d2.type === 'char' && d2.cp === 46 &&
              boundaryCovers(n.items[0], 'start') &&
              boundaryCovers(n.items[3], 'end')) {
            excludedTokens.add(T_PATH_ROOT_CLAMPED);
          }
        } else if (n.items.length === 3 && exactLiteral(n.items[1]) === '..' &&
            boundaryCovers(n.items[0], 'start') &&
            boundaryCovers(n.items[2], 'end')) {
          excludedTokens.add(T_PATH_ROOT_CLAMPED);
        }
      }
    }
  }
  if (excludedCharSet.length > 0) {
    for (let i = 0; i < CHAR_TOKENS.length; i++) {
      const ch = CHAR_TOKENS[i];
      const cp = ch.codePointAt(0);
      if (RX.csHas(excludedCharSet, cp) ||
          (isCaseInsensitive &&
            (RX.csHas(excludedCharSet, ch.toLowerCase().codePointAt(0)) ||
             RX.csHas(excludedCharSet, ch.toUpperCase().codePointAt(0))))) {
        excludedTokens.add(charToken(ch));
      }
    }
    let allWsExcluded = true;
    for (let i = 0; i < WS_CHARS.length; i++) {
      if (!RX.csHas(excludedCharSet, WS_CHARS.charCodeAt(i))) {
        allWsExcluded = false;
        break;
      }
    }
    if (allWsExcluded) excludedTokens.add(T_WS);
  }
  if (excludedTokens.size === 0) return null;
  return closeAtom(excludedTokens);
}

// Facts for a capture group's text (always a member of the group body's
// language, regardless of how the whole regex is anchored).
function factsFromRegexNode(node, flags) {
  const alpha = RX.alphabet(node, flags);
  if (alpha === null) return null;
  const nfa = RX.buildNfa(node, flags);
  const states = RX.runTransducer(nfa, ['0'], urlStepSet);
  const tokens = charSetTokens(alpha);
  if (RX.csSubset(alpha, PRINTABLE_ASCII_SET)) {
    tokens.add(U_ASCII);
  }
  if (!RX.nfaMayAccept(nfa, '__proto__', flags)) tokens.add('!__proto__');
  if (!RX.nfaMayAccept(nfa, 'constructor', flags)) tokens.add('!constructor');
  if (!RX.nfaMayAccept(nfa, 'prototype', flags)) tokens.add('!prototype');
  return closeAtomWithUrlStates(tokens, states);
}

const NUM_ATOM = closeAtom([T_NUM]);
// Output alphabets of the standard encoders (ECMA-262 / HTML).
const ENCODE_URI_COMPONENT_SET = RX.csUnion(RX.CS_WORD, RX.csFromChars("-.!~*'()%"));
const ENCODE_URI_SET = RX.csUnion(ENCODE_URI_COMPONENT_SET, RX.csFromChars(';/?:@&=+$,#'));
const ESCAPE_SET = RX.csUnion(RX.CS_WORD, RX.csFromChars('@*+-./%'));
const BASE64_SET = RX.csUnion(RX.CS_WORD.filter(r => r[0] !== 0x5F), RX.csFromChars('+/='));
const URL_SEARCH_PARAMS_SET = RX.csUnion(RX.CS_WORD, RX.csFromChars('*-+.%&='));

// Named fact bundles a TypeDB `sanitizes` list may reference with a
// leading '@' (`sanitizes: ['@encodeURIComponent']`).
const NAMED_FACTS = Object.freeze({
  encodeURIComponent: factsFromCharSet(ENCODE_URI_COMPONENT_SET),
  encodeURI: factsFromCharSet(ENCODE_URI_SET),
  escape: factsFromCharSet(ESCAPE_SET),
  base64: factsFromCharSet(BASE64_SET),
  urlSearchParams: factsFromCharSet(URL_SEARCH_PARAMS_SET),
  cssEscape: closeAtom([C_CSS]),
  markup: closeAtom([T_MARKUP]),
  number: NUM_ATOM,
});

// Expand a TypeDB `sanitizes` list: '@name' entries are replaced by the
// named bundle, other entries are kept verbatim.
function expandSanitizes(list) {
  if (!Array.isArray(list)) return null;
  const plain = new Set();
  let out = null;
  for (let i = 0; i < list.length; i++) {
    const t = list[i];
    if (typeof t === 'string' && t[0] === '@') {
      if (Object.prototype.hasOwnProperty.call(NAMED_FACTS, t.slice(1))) {
        out = unionFacts(out, NAMED_FACTS[t.slice(1)]);
      }
    } else if (typeof t === 'string') {
      plain.add(t);
    }
  }
  return unionFacts(out, freeze(plain));
}

// --- Operand description ----------------------------------------------------

// A tainted value pinned to known finite numbers / booleans: its text is
// inert scalar text. (A merely Number-TYPED unknown value gets no fact
// here; numeric casts are declared in the TypeDB.)
function isInertScalar(v) {
  if (!v) return false;
  if (v.kind === D.V.CONCRETE) {
    const t = typeof v.value;
    return (t === 'number' && Number.isFinite(v.value)) || t === 'boolean' || t === 'bigint';
  }
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values)) {
    return v.values.length > 0 && v.values.every(x =>
      (typeof x === 'number' && Number.isFinite(x)) || typeof x === 'boolean' || typeof x === 'bigint');
  }
  if (v.kind === D.V.OPAQUE && v.typeName === 'Boolean' && !(v.typeNames && v.typeNames.size > 1)) {
    return true;
  }
  // A value whose symbolic denotation is a string LENGTH is a
  // non-negative integer whatever the string was.
  if (v.formula && v.formula.ast && v.formula.ast.op === 'str.len') return true;
  return false;
}

// Expand '@name' bundle tokens of a stored token set (memoised on the
// frozen Set object).
const _expandMemo = new WeakMap();
function storedFacts(set) {
  if (!set || set.size === 0) return null;
  let needs = false;
  for (const t of set) { if (t.charCodeAt(0) === 0x40) { needs = true; break; } }
  if (!needs) return set;
  let out = _expandMemo.get(set);
  if (!out) {
    out = expandSanitizes(Array.from(set));
    if (out) _expandMemo.set(set, out);
  }
  return out;
}

// A value has one URL / HTML end state; when both sides name one, the
// more decided URL state is kept ('O' > 'S' > 'Wo' > 'W' > others).
const URL_STATE_RANK = Object.freeze({ O: 4, S: 3, Wo: 2, W: 1 });

// Merge exact whole-string literal facts with any whole-value facts (sink-class
// facts like `path`/`html`/`url`/`code`/`css`/`command`, HTML/URL end states,
// and prototype-key exclusions) recorded in `stored`. Never import sub-piece
// content tokens (`!<`, `num`, `!ws`, `path-seg`, etc.) from a composite
// `stored` (`!stored.has(T_ATOM)`), because on a compound string like
// `"<" + Boolean(taint)` those describe only the inner tainted operand, not
// the whole folded string `"<false"` / `"<true"`.
function mergeLiteralFactsWithStored(litFacts, stored) {
  if (!stored || stored.size === 0) return litFacts;
  if (!litFacts || litFacts.size === 0) return stored;
  const storedIsAtom = stored.has(T_ATOM);
  let out = null;
  let upgradedUrl = false;
  for (const t of stored) {
    if ((isContentToken(t) && !(storedIsAtom && t === T_ENT)) ||
        t === T_JS_BS_EVEN || t === T_JS_SQUOT_ESC || t === T_JS_DQUOT_ESC) continue;
    if (t === T_ATOM) continue;
    if (t.startsWith(U_PREFIX)) {
      const base = out || litFacts;
      const mine = findPrefixed(base, U_PREFIX);
      if (mine !== null) {
        const theirs = t.slice(U_PREFIX.length);
        if ((URL_STATE_RANK[theirs] || 0) > (URL_STATE_RANK[mine] || 0)) {
          if (!out) out = new Set(litFacts);
          out.delete(U_PREFIX + mine);
          out.add(t);
          upgradedUrl = true;
        }
        continue;
      }
    }
    if (t.startsWith(H_PREFIX) && findPrefixed(out || litFacts, H_PREFIX) !== null) continue;
    if (t.startsWith(J_PREFIX) && findPrefixed(out || litFacts, J_PREFIX) !== null) continue;
    if (litFacts.has(t)) continue;
    if (!out) out = new Set(litFacts);
    out.add(t);
  }
  if (!out) return litFacts;
  if (upgradedUrl && !stored.has(U_ASCII)) out.delete(U_ASCII);
  // A composite string proved HTML-safe by `concatFacts` (e.g. `"<b>" + bool +
  // "</b>"`) is a built HTML fragment, not a plain text atom; drop `T_ATOM` so
  // outer concatenations (`"<div>" + s`) treat it as a built fragment.
  if (!storedIsAtom && stored.has(C_HTML) && !litFacts.has(C_HTML)) out.delete(T_ATOM);
  return freeze(out);
}

// The fact tokens of a tainted value: its `sanitizedFor`, or facts
// derived from what the abstract value pins down (a finite set of known
// strings; a number / boolean).
function factsOfValue(v) {
  if (!isLabelled(v)) return null;
  if (isInertScalar(v)) return NUM_ATOM;
  const stored = storedFacts(v.sanitizedFor);
  if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
    return mergeLiteralFactsWithStored(factsOfConcreteStringVal(v), stored);
  }
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
      v.values.every(x => typeof x === 'string')) {
    return mergeLiteralFactsWithStored(factsFromLiterals(v.values), stored);
  }
  return stored;
}

// Both token sets describe the SAME string: every token of either holds.
function unionFacts(a, b) {
  a = storedFacts(a);
  b = storedFacts(b);
  if (!a || a.size === 0) return b && b.size > 0 ? b : null;
  if (!b || b.size === 0) return a;
  const out = new Set(a);
  let upgradedUrl = false;
  for (const t of b) {
    if (t.startsWith(U_PREFIX)) {
      const mine = findPrefixed(out, U_PREFIX);
      if (mine !== null) {
        const theirs = t.slice(U_PREFIX.length);
        if ((URL_STATE_RANK[theirs] || 0) > (URL_STATE_RANK[mine] || 0)) {
          out.delete(U_PREFIX + mine);
          out.add(t);
          upgradedUrl = true;
        }
        continue;
      }
    }
    if (t.startsWith(H_PREFIX) && findPrefixed(out, H_PREFIX) !== null) continue;
    if (t.startsWith(J_PREFIX) && findPrefixed(out, J_PREFIX) !== null) continue;
    out.add(t);
  }
  if (upgradedUrl && !b.has(U_ASCII)) out.delete(U_ASCII);
  if (out.has(T_ATOM)) return closeAtom(out);
  return freeze(out);
}

function intersectFacts(a, b) {
  if (!a || !b) return null;
  if (a === b) return a;
  const out = new Set();
  for (const t of a) if (b.has(t)) out.add(t);
  return freeze(out);
}

// Describe one operand of a string concatenation as a list of
// alternatives, each one of
//   { k: 'lit', text }          trusted text with known content
//   { k: 'trusted', built, … }  trusted text with unknown content: a
//                               summary as in `trustedSummary` (`num`:
//                               number / boolean text)
//   { k: 'tainted', facts }     attacker-derived (facts may be null)
function trustedOperand(v) {
  const wrap = (v && v.kind === D.V.OPAQUE && v.strPattern && v.strPattern.exactWrap &&
    (v.strPattern.prefix || v.strPattern.suffix))
    ? { prefix: v.strPattern.prefix || '', suffix: v.strPattern.suffix || '' }
    : null;
  const s = v.sanitizedFor ? summaryFromTokens(v.sanitizedFor) : null;
  if (s) {
    const out = {
      k: 'trusted',
      built: true,
      h: s.h,
      u: s.u,
      uAscii: !!s.uAscii,
      js: s.js != null ? s.js : -1,
      jsEscMask: s.jsEscMask || 0,
      content: s.content,
      noDocNamed: !!s.noDocNamed,
      noOnAttr: !!s.noOnAttr,
      cssSafeHoles: !!s.cssSafeHoles,
      noCssRes: !!s.noCssRes,
    };
    if (wrap) out.wrap = wrap;
    return out;
  }
  const num = v.kind === D.V.INTERVAL ||
    (v.kind === D.V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt'));
  const out = { k: 'trusted', built: false, num };
  if (wrap) out.wrap = wrap;
  return out;
}

function describeOperand(root) {
  const out = [];
  const stack = [root];
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || v.kind === D.V.BOTTOM) {
      out.push({ k: 'lit', text: '' });
      continue;
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = v.variants.length - 1; i >= 0; i--) stack.push(v.variants[i]);
      continue;
    }
    if (isLabelled(v)) {
      const wrap = (v.kind === D.V.OPAQUE && v.strPattern && v.strPattern.exactWrap &&
        (v.strPattern.prefix || v.strPattern.suffix))
        ? { prefix: v.strPattern.prefix || '', suffix: v.strPattern.suffix || '' }
        : null;
      const entry = { k: 'tainted', facts: factsOfValue(v) };
      if (wrap) entry.wrap = wrap;
      out.push(entry);
      continue;
    }
    if (v.kind === D.V.CONCRETE) {
      const x = v.value;
      if (x === null || typeof x !== 'object') out.push({ k: 'lit', text: String(x) });
      else out.push({ k: 'trusted', built: false });
      continue;
    }
    if (v.kind === D.V.ONE_OF && Array.isArray(v.values)) {
      if (v.values.length === 0) {
        out.push({ k: 'trusted', built: false });
      } else {
        for (let i = 0; i < v.values.length; i++) {
          const x = v.values[i];
          if (x === null || typeof x !== 'object') out.push({ k: 'lit', text: String(x) });
          else out.push({ k: 'trusted', built: false });
        }
      }
      continue;
    }
    out.push(trustedOperand(v));
  }
  return out;
}

// --- Concatenation ----------------------------------------------------------

// Summary of an operand standing at the START of a string:
//   html: { ok, state|null }   state null = unknown
//   url:  state string
function leadSummary(db, d) {
  if (d.k === 'lit') {
    const s = d._litSum || litSummary(db, d.text);
    if (!s.built) return { htmlOk: true, html: HTML_DATA, url: '0', uAscii: false };
    return { htmlOk: true, html: s.h, url: s.u, uAscii: !!s.uAscii };
  }
  if (d.k === 'trusted') {
    // A built string carries its end states; an unknown value at the
    // start of the string is a complete fragment / benign URL start.
    if (d.built) return { htmlOk: true, html: d.h, url: d.u, uAscii: !!d.uAscii };
    return { htmlOk: true, html: HTML_DATA, url: '0', uAscii: false };
  }
  const f = d.facts;
  const htmlOk = !!(f && f.has(C_HTML));
  const hEnd = htmlOk ? findPrefixed(f, H_PREFIX) : null;
  const uSt = f ? findPrefixed(f, U_PREFIX) : null;
  return {
    htmlOk,
    html: hEnd !== null ? htmlDe(hEnd) : null,
    url: uSt !== null ? uSt : 'B',
    uAscii: !!(f && f.has(U_ASCII)),
  };
}

// Summary of `a + b` for one pair of UNTAINTED operand alternatives.
function concatTrustedPair(db, da, dbb) {
  const sa = da.k === 'lit' ? (da._litSum || litSummary(db, da.text)) : (da.built ? da : TRUSTED_ATOM);
  const sb = dbb.k === 'lit' ? (dbb._litSum || litSummary(db, dbb.text)) : (dbb.built ? dbb : TRUSTED_ATOM);
  // Appending nothing, or one unknown well-formed value to another.
  if (!sa.built && !sb.built) {
    if (da.num && dbb.num) {
      return {
        built: true,
        h: HTML_DATA,
        u: '0',
        uAscii: true,
        js: 0,
        jsEscMask: 7,
        content: new Set(['!<', '!>', '!"', "!'", '!ws']),
        simple: false,
        noDocNamed: true,
        noOnAttr: true,
        cssSafeHoles: true,
        noCssRes: true,
        wholeMask: (1 << WHOLE_HTML_DELIMS.length) - 1,
      };
    }
    return TRUSTED_ATOM;
  }
  if (da.k === 'lit' && da.text === '') return sb;
  if (dbb.k === 'lit' && dbb.text === '') return sa;
  const lead = leadSummary(db, da);
  let h = lead.html;
  let noDocNamed = da.k === 'lit'
    ? (da.text === '' || !!(sa && sa.noDocNamed))
    : (!!da.num || !!(da.built && da.noDocNamed));
  let noOnAttr = da.k === 'lit'
    ? (da.text === '' || !!(sa && sa.noOnAttr))
    : (!!da.num || !!(da.built && da.noOnAttr));
  const cssSafeHoles =
    (da.k === 'lit' || !!da.num || !!(da.built && da.cssSafeHoles)) &&
    (dbb.k === 'lit' || !!dbb.num || !!(dbb.built && dbb.cssSafeHoles));
  const noCssRes =
    (da.k === 'lit' ? !CSS_NO_RES_CHAR_RE.test(da.text) : (!!da.num || !!(da.built && da.noCssRes))) &&
    (dbb.k === 'lit' ? !CSS_NO_RES_CHAR_RE.test(dbb.text) : (!!dbb.num || !!(dbb.built && dbb.noCssRes)));
  const allWholeBits = (1 << WHOLE_HTML_DELIMS.length) - 1;
  const maskOf = (d, s) => {
    if (d.k === 'lit') return s && s.built ? (s.wholeMask || 0) : allWholeBits;
    if (d.num) return allWholeBits;
    return d.built ? (d.wholeMask || 0) : 0;
  };
  const wholeMask = maskOf(da, sa) & maskOf(dbb, sb);
  const holeStaysSafe = (st, contentSet) => {
    if (!contentSet || !st || st.k === 'unknown' || st.k === 'plaintext') return false;
    if (st.k === 'data') return contentSet.has('!<');
    if (st.k === 'val') {
      if (st.q === 'd') return contentSet.has('!"');
      if (st.q === 's') return contentSet.has("!'");
      return contentSet.has(T_WS) && contentSet.has('!>') && contentSet.has('!"') && contentSet.has("!'");
    }
    if (st.k === 'raw') return !st.m && contentSet.has('!<');
    return false;
  };
  const sink = { bad: false, hasDocNamed: false, hasOnAttr: false };
  if (dbb.k === 'lit') {
    h = htmlRun(db, h, dbb.text, sink);
    if (sink.hasDocNamed) noDocNamed = false;
    if (sink.hasOnAttr) noOnAttr = false;
  } else if (dbb.wrap) {
    if (dbb.wrap.prefix) h = htmlRun(db, h, dbb.wrap.prefix, sink);
    const holeSafe = !!(dbb.built && holeStaysSafe(h, dbb.content));
    if (!holeSafe) {
      noDocNamed = false;
      noOnAttr = false;
    }
    h = htmlTrusted(db, h, TRUSTED_ATOM);
    if (dbb.wrap.suffix) h = htmlRun(db, h, dbb.wrap.suffix, sink);
    if (sink.hasDocNamed) noDocNamed = false;
    if (sink.hasOnAttr) noOnAttr = false;
  } else {
    const prevH = h;
    h = htmlTrusted(db, h, dbb);
    if (noDocNamed || noOnAttr) {
      if (dbb.num) {
        if (h.k === 'unknown' || h.k === 'plaintext') {
          noDocNamed = false;
          noOnAttr = false;
        }
      } else if (dbb.built) {
        const okInVal = prevH.k === 'val' && holeStaysSafe(prevH, dbb.content);
        const okInRaw = prevH.k === 'raw' && !prevH.m && dbb.content.has('!<');
        if (noDocNamed) {
          const okInData = prevH.k === 'data' && (dbb.content.has('!<') || (!prevH.fo && !!dbb.noDocNamed));
          if (!okInData && !okInVal && !okInRaw) noDocNamed = false;
        }
        if (noOnAttr) {
          const okInData = prevH.k === 'data' && (dbb.content.has('!<') || (!prevH.fo && !!dbb.noOnAttr));
          if (!okInData && !okInVal && !okInRaw) noOnAttr = false;
        }
      } else {
        noDocNamed = false;
        noOnAttr = false;
      }
    }
  }
  if (h.k === 'unknown' || h.k === 'plaintext') {
    noDocNamed = false;
    noOnAttr = false;
  }
  let u = lead.url;
  let uAscii = !!lead.uAscii;
  if (dbb.k === 'lit') {
    const ur = urlRunAscii(u, uAscii, dbb.text);
    u = ur.u;
    uAscii = ur.ascii;
  } else if (u === '0' && dbb.built) {
    u = dbb.u;
    uAscii = !!dbb.uAscii;
  } else if (u !== 'O' && u !== 'S') {
    const prevAfter = urlAfterArbitrary(u);
    u = dbb.built ? urlBuilt(u, dbb.u) : urlTrusted(u);
    if (prevAfter === 'B' || urlAfterArbitrary(u) !== prevAfter) uAscii = false;
  }
  let js = (da.k === 'lit')
    ? (da.text === '' ? 0 : (sa.built && sa.js != null ? sa.js : -1))
    : (da.num ? 0 : (da.built && da.js != null ? da.js : -1));
  if (js >= 0) {
    if (dbb.k === 'lit') {
      js = scanJsCodeLiteral(dbb.text, js);
    } else if (dbb.num) {
      // Untainted finite number/boolean text preserves JS lexical mode 0/1/2.
    } else if (js === 0 && dbb.built && dbb.js != null && dbb.js >= 0) {
      js = dbb.js;
    } else {
      js = -1;
    }
  }
  const jsEscOf = (d, s) => {
    if (d.k === 'lit') return d.text === '' ? 7 : (s && s.built ? (s.jsEscMask || 0) : 0);
    if (d.num) return 7;
    return d.built ? (d.jsEscMask || 0) : 0;
  };
  const jsEscMask = jsEscOf(da, sa) & jsEscOf(dbb, sb);
  const content = new Set();
  for (let i = 0; i < TRUSTED_CONTENT.length; i++) {
    const t = TRUSTED_CONTENT[i];
    if ((!sa.built || sa.content.has(t)) && (!sb.built || sb.content.has(t))) content.add(t);
  }
  return { built: true, h, u, uAscii, js, jsEscMask, content, simple: false, noDocNamed, noOnAttr, cssSafeHoles, noCssRes, wholeMask };
}

// Facts of `a + b` for one pair of operand alternatives. Returns a token
// Set, null (tainted, no facts), or — when the result is untainted — a
// `{ trusted: summary }` wrapper.
function concatPair(db, da, dbb) {
  const ta = da.k === 'tainted';
  const tb = dbb.k === 'tainted';
  if (!ta && !tb) return { trusted: concatTrustedPair(db, da, dbb) };
  // Concatenating the empty string is the identity.
  if (da.k === 'lit' && da.text === '') return dbb.facts;
  if (dbb.k === 'lit' && dbb.text === '') return da.facts;

  const out = new Set();
  const fa = ta ? da.facts : null;
  const fb = tb ? dbb.facts : null;

  // Content facts: what every attacker-derived character satisfies.
  const contentSrc = (ta && tb) ? intersectFacts(fa, fb) : (ta ? fa : fb);
  const attackerNum = !!(contentSrc && contentSrc.has(T_NUM));
  if (contentSrc) {
    for (const t of contentSrc) if (isContentToken(t)) out.add(t);
  }
  const aAtom = ta && !!fa && fa.has(T_ATOM);
  const bAtom = tb && !!fb && fb.has(T_ATOM);
  // A tainted value without any fact is treated as an atom as well: it
  // satisfies no context requirement, so the verdict is "unsafe"
  // wherever a requirement exists.
  const bIsAtom = tb && (bAtom || !fb);
  if (ta && tb && aAtom && bAtom) {
    out.add(T_ATOM);
    if (fa.has(T_MARKUP) && fb.has(T_MARKUP)) out.add(T_MARKUP);
  } else if ((da.k === 'lit' && bAtom) || (dbb.k === 'lit' && aAtom)) {
    // Plain-text literal (no HTML, attribute, or path delimiters) + tainted
    // atom remains a whole-string atom once every content token violated by the
    // literal (e.g. `!:`, `!&`, `num`, `!ws`, `&ent`) is removed.
    const litText = da.k === 'lit' ? da.text : dbb.text;
    if (!/[<>"'`\/\\=]/.test(litText)) {
      for (let i = 0; i < CHAR_TOKENS.length; i++) {
        if (litText.indexOf(CHAR_TOKENS[i]) !== -1) out.delete(charToken(CHAR_TOKENS[i]));
      }
      for (let i = 0; i < WS_CHARS.length; i++) {
        if (litText.indexOf(WS_CHARS[i]) !== -1) { out.delete(T_WS); break; }
      }
      if (!/^[0-9]*$/.test(litText)) out.delete(T_NUM);
      if (!/^[\w$\s]*$/.test(litText)) out.delete(T_IDENT_WS);
      if (/[\/\\:\0]|\.\./.test(litText) ||
          (litText.length > 0 && (litText[0] === '.' || litText[litText.length - 1] === '.'))) {
        out.delete(T_PATH_SEG);
      }
      if (!/^[A-Za-z0-9_]*$/.test(litText)) out.delete(T_SHELL_SAFE);
      if (!CSS_SAFE_VALUE_RE.test(litText)) out.delete(T_CSS_SAFE);
      if (!JS_IDENT_RE.test(litText)) out.delete(T_JS_IDENT);
      if (litText.indexOf('&') !== -1) out.delete(T_ENT);
      out.add(T_ATOM);
    }
  }

  // --- HTML -----------------------------------------------------------
  const lead = leadSummary(db, da);
  let htmlOk = lead.htmlOk;
  let hState = lead.html;
  if (htmlOk) {
    if (dbb.k === 'lit') {
      if (hState !== null) {
        const sink = { bad: false };
        hState = htmlRun(db, hState, dbb.text, sink);
        if (sink.bad) htmlOk = false;
      }
    } else if (dbb.k === 'trusted') {
      if (hState !== null) {
        if (dbb.wrap) {
          const sink = { bad: false };
          if (dbb.wrap.prefix) hState = htmlRun(db, hState, dbb.wrap.prefix, sink);
          if (sink.bad) htmlOk = false;
          else {
            const wasRawPendingLt = hState.k === 'raw' && hState.m === '<?';
            hState = htmlTrusted(db, hState, TRUSTED_ATOM);
            if (wasRawPendingLt && hState.k === 'unknown') htmlOk = false;
            else if (dbb.wrap.suffix) {
              hState = htmlRun(db, hState, dbb.wrap.suffix, sink);
              if (sink.bad) htmlOk = false;
            }
          }
        } else {
          const wasRawPendingLt = hState.k === 'raw' && hState.m === '<?';
          hState = htmlTrusted(db, hState, dbb);
          if (wasRawPendingLt && hState.k === 'unknown') htmlOk = false;
        }
      }
    } else if (dbb.k === 'tainted') {
      if (hState === null) {
        htmlOk = false;
      } else if (bIsAtom) {
        const r = htmlHole(db, hState, fb);
        htmlOk = r.ok;
        hState = r.state;
      } else if (dbb.wrap) {
        const sink = { bad: false };
        if (dbb.wrap.prefix) hState = htmlRun(db, hState, dbb.wrap.prefix, sink);
        if (sink.bad) {
          htmlOk = false;
        } else {
          const r = htmlHole(db, hState, fb);
          htmlOk = r.ok;
          hState = r.state;
          if (htmlOk && dbb.wrap.suffix) {
            hState = htmlRun(db, hState, dbb.wrap.suffix, sink);
            if (sink.bad) htmlOk = false;
          }
        }
      } else if (hState.k === 'data' && !hState.fo && fb && fb.has(C_HTML)) {
        const e = findPrefixed(fb, H_PREFIX);
        hState = e !== null ? htmlDe(e) : null;
      } else {
        htmlOk = false;
      }
    }
  }
  if (htmlOk) {
    out.add(C_HTML);
    if (hState !== null) out.add(H_PREFIX + htmlSer(hState));
  }

  // --- URL ------------------------------------------------------------
  let u = lead.url;
  let uAscii = !!lead.uAscii;
  if (dbb.k === 'lit') {
    const ur = urlRunAscii(u, uAscii, dbb.text);
    u = ur.u;
    uAscii = ur.ascii;
  } else if (dbb.k === 'trusted') {
    if (u === '0' && dbb.built) {
      u = dbb.u;
      uAscii = !!dbb.uAscii;
    } else if (u !== 'O' && u !== 'S') {
      const prevAfter = urlAfterArbitrary(u);
      u = dbb.built ? urlBuilt(u, dbb.u) : urlTrusted(u);
      if (prevAfter === 'B' || urlAfterArbitrary(u) !== prevAfter) uAscii = false;
    }
  } else if (bIsAtom) {
    const prevU = u;
    const prevAfter = urlAfterArbitrary(u);
    u = urlHole(u, fb, false);
    if (prevU === '0') {
      uAscii = !!(fb && fb.has(U_ASCII));
    } else if (prevAfter === 'B' || urlAfterArbitrary(u) !== prevAfter) {
      uAscii = false;
    }
  } else if (u === '0') {
    const e = fb ? findPrefixed(fb, U_PREFIX) : null;
    u = e !== null ? e : 'B';
    uAscii = !!(fb && fb.has(U_ASCII));
  } else if (u !== 'O' && u !== 'S') {
    const after = urlAfterArbitrary(u);
    if (after === 'B') {
      u = 'B';
      uAscii = false;
    } else {
      u = after;
    }
  }
  if (u !== 'B') {
    out.add(U_PREFIX + u);
    if (uAscii && (u === 'O' || u === 'S' || u === 'W' || u === 'Wo' || urlAfterArbitrary(u) !== 'B')) {
      out.add(U_ASCII);
    }
    if (u === 'J') {
      // Trusted text made this a script URL; it is inert only when every
      // attacker-derived part is inert scalar text.
      if (attackerNum) { out.add(C_URL); out.add(C_NAV); }
    } else {
      if (urlFinalSchemeSafe(u)) { out.add(C_URL); out.add(C_NAV); }
      if (urlFinalOriginSafe(u)) out.add(C_ORIGIN);
    }
  }

  // --- Code / CSS / Path / Command ------------------------------------
  if (attackerNum || ((!ta || (fa && fa.has(C_CODE))) && (!tb || (fb && fb.has(C_CODE))))) {
    out.add(C_CODE);
  } else if (!ta && da.k === 'lit' && tb && bIsAtom && fb && fb.has(T_JS_IDENT) &&
             endsWithJsBindingDeclKeyword(da.text)) {
    out.add(J_BIND);
  } else if (ta && fa && fa.has(J_BIND) && !tb && dbb.k === 'lit' &&
             startsWithJsBindingDeclTail(dbb.text)) {
    out.add(C_CODE);
    const tailJs = scanJsCodeLiteral(dbb.text, 0);
    if (tailJs >= 0) out.add(J_PREFIX + tailJs);
  }
  const pieceJsBsEven = (d, isT, f) => {
    if (isT) return !!(f && (f.has(T_JS_BS_EVEN) || (f.has(T_ATOM) && f.has(charToken('\\')))));
    if (d.k === 'lit') return strHasJsBsEven(d.text);
    return !!(d.num || (d.built && (d.jsEscMask & 1)));
  };
  const pieceJsQuoteEsc = (d, isT, f, q, tok) => {
    if (isT) return !!(f && (f.has(tok) || (f.has(T_ATOM) && f.has(charToken('\\')) && f.has(charToken(q)))));
    if (d.k === 'lit') return strHasJsQuoteEsc(d.text, q);
    return !!(d.num || (d.built && (d.jsEscMask & (q === "'" ? 2 : 4))));
  };
  if (pieceJsBsEven(da, ta, fa) && pieceJsBsEven(dbb, tb, fb)) out.add(T_JS_BS_EVEN);
  if (pieceJsQuoteEsc(da, ta, fa, "'", T_JS_SQUOT_ESC) && pieceJsQuoteEsc(dbb, tb, fb, "'", T_JS_SQUOT_ESC)) {
    out.add(T_JS_SQUOT_ESC);
  }
  if (pieceJsQuoteEsc(da, ta, fa, '"', T_JS_DQUOT_ESC) && pieceJsQuoteEsc(dbb, tb, fb, '"', T_JS_DQUOT_ESC)) {
    out.add(T_JS_DQUOT_ESC);
  }
  // ECMA-262 §12.9.4 JS string-literal lexical automaton (`J:st:<0|1|2>`):
  // tracks whether a string parsed from normal JS code (`0`) enters/stays in
  // `'...'` (`1`) or `"..."` (`2`) across escaped tainted interpolations and
  // closes back to normal code (`0` -> `C_CODE`).
  {
    let jState = -1;
    if (da.k === 'lit') {
      const sa = da._litSum || litSummary(db, da.text);
      jState = da.text === '' ? 0 : (sa.built && sa.js != null ? sa.js : -1);
    } else if (da.k === 'trusted') {
      jState = da.num ? 0 : (da.built && da.js != null ? da.js : -1);
    } else if (fa) {
      const jt = findPrefixed(fa, J_PREFIX);
      if (jt === '0' || jt === '1' || jt === '2') jState = jt.charCodeAt(0) - 48;
    }
    if (jState >= 0) {
      if (dbb.k === 'lit') {
        jState = scanJsCodeLiteral(dbb.text, jState);
      } else if (dbb.k === 'trusted') {
        if (dbb.num) {
          // Untainted finite number/boolean text preserves JS lexical mode 0/1/2.
        } else if (jState === 0 && dbb.built && dbb.js != null && dbb.js >= 0) {
          jState = dbb.js;
        } else {
          jState = -1;
        }
      } else if (tb) {
        if (jState === 0) {
          if (fb && fb.has(C_CODE)) {
            const jtB = findPrefixed(fb, J_PREFIX);
            jState = (jtB === '0' || jtB === '1' || jtB === '2') ? (jtB.charCodeAt(0) - 48) : -1;
          } else {
            jState = -1;
          }
        } else if (jState === 1) {
          if (!pieceJsQuoteEsc(dbb, true, fb, "'", T_JS_SQUOT_ESC)) jState = -1;
        } else if (jState === 2) {
          if (!pieceJsQuoteEsc(dbb, true, fb, '"', T_JS_DQUOT_ESC)) jState = -1;
        }
      }
    }
    if (jState === 0) {
      out.add(J_PREFIX + '0');
      out.add(C_CODE);
    } else if (jState === 1 || jState === 2) {
      out.add(J_PREFIX + jState);
    }
  }
  const pieceIdentWs = (d, isT, f) => {
    if (isT) return !!(f && f.has(C_CODE_PARAM));
    if (d.k === 'lit') return /^[\w$\s]*$/.test(d.text);
    return false;
  };
  if (pieceIdentWs(da, ta, fa) && pieceIdentWs(dbb, tb, fb)) {
    out.add(C_CODE_PARAM);
  }
  if (attackerNum || ((!ta || (fa && fa.has(C_CSS))) && (!tb || (fb && fb.has(C_CSS))))) {
    out.add(C_CSS);
  }
  const pieceCssSafeHoles = (d, isT, f) => {
    if (isT) return !!(f && ((f.has(T_ATOM) && (f.has(T_NUM) || f.has(T_CSS_SAFE))) || f.has(C_CSS_SAFE_HOLES)));
    if (d.k === 'lit') return true;
    return !!(d.num || (d.built && d.cssSafeHoles));
  };
  const pieceNoCssRes = (d, isT, f) => {
    if (isT) return !!(f && ((f.has(T_ATOM) && (f.has(T_NUM) || f.has(T_CSS_SAFE))) || f.has(C_NO_CSS_RES)));
    if (d.k === 'lit') return !CSS_NO_RES_CHAR_RE.test(d.text);
    return !!(d.num || (d.built && d.noCssRes));
  };
  if (pieceCssSafeHoles(da, ta, fa) && pieceCssSafeHoles(dbb, tb, fb)) {
    out.add(C_CSS_SAFE_HOLES);
  }
  if (pieceNoCssRes(da, ta, fa) && pieceNoCssRes(dbb, tb, fb)) {
    out.add(C_NO_CSS_RES);
  }
  for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
    const ch = WHOLE_HTML_DELIMS[wi];
    const bit = 1 << wi;
    const cTok = charToken(ch);
    const wTok = wholeCharToken(ch);
    const pieceLacks = (d, isT, f) => {
      if (isT) return !!(f && ((f.has(T_ATOM) && f.has(cTok)) || f.has(wTok)));
      if (d.k === 'lit') return d.text.indexOf(ch) === -1;
      return !!(d.num || (d.built && ((d.wholeMask || 0) & bit)));
    };
    if (pieceLacks(da, ta, fa) && pieceLacks(dbb, tb, fb)) out.add(wTok);
  }
  const pathSegOk = (f) => !!(f && (f.has(T_PATH_SEG) || f.has(T_NUM) || f.has(T_SHELL_SAFE)));
  const safePathSuffixLit = (d) =>
    d.k === 'lit' && !/(?:^|\/)\.\.?(?:\/|$)|[\\\0]/.test(d.text);
  if (attackerNum ||
      ((!ta || pathSegOk(fa)) && (!tb || pathSegOk(fb))) ||
      (ta && fa && fa.has(C_PATH) && !tb && safePathSuffixLit(dbb))) {
    out.add(C_PATH);
  }
  if (attackerNum || ((!ta || (fa && fa.has(C_COMMAND))) && (!tb || (fb && fb.has(C_COMMAND))))) {
    out.add(C_COMMAND);
  }
  // POSIX /bin/sh (§2.2) word-quoting & argument-position C_COMMAND transitions:
  //   * Single-quoted word (`'...'`) when inner atom provably has `!'`.
  //   * Double-quoted word (`"..."`) when inner atom provably has `sh-dquot-esc`.
  //   * Trusted command word + whitespace (`echo `) followed by a `sh-word`
  //     (and optional subsequent whitespace + `sh-word` / safe tail literals)
  //     cannot inject shell operators, redirections, expansions, or choose the
  //     executable name.
  if (!ta && da.k === 'lit' && tb && bIsAtom && fb) {
    if (da.text === "'" && fb.has(charToken("'"))) {
      out.add(SH_SQUOT_OPEN);
    } else if (da.text === '"' && fb.has(T_SH_DQUOT_ESC)) {
      out.add(SH_DQUOT_OPEN);
    } else {
      const openQ = splitShellCmdOpenQuote(da.text);
      if (openQ === 'squot' && fb.has(charToken("'"))) {
        out.add(SH_CMD_SQUOT_OPEN);
      } else if (openQ === 'dquot' && fb.has(T_SH_DQUOT_ESC)) {
        out.add(SH_CMD_DQUOT_OPEN);
      }
    }
  }
  if (ta && fa && !tb && dbb.k === 'lit') {
    if (fa.has(SH_SQUOT_OPEN) && dbb.text === "'") {
      out.add(T_SH_WORD);
    } else if (fa.has(SH_DQUOT_OPEN) && dbb.text === '"') {
      out.add(T_SH_WORD);
    } else if (fa.has(SH_CMD_SQUOT_OPEN) && dbb.text.length >= 1 && dbb.text[0] === "'") {
      const tailKind = classifyShellTailLiteral(dbb.text.slice(1), false);
      if (tailKind) {
        out.add(C_COMMAND);
        if (tailKind === 'space') out.add(SH_ARG_SPACE);
        else if (tailKind === 'end') out.add(SH_ARG_END);
      }
    } else if (fa.has(SH_CMD_DQUOT_OPEN) && dbb.text.length >= 1 && dbb.text[0] === '"') {
      const tailKind = classifyShellTailLiteral(dbb.text.slice(1), false);
      if (tailKind) {
        out.add(C_COMMAND);
        if (tailKind === 'space') out.add(SH_ARG_SPACE);
        else if (tailKind === 'end') out.add(SH_ARG_END);
      }
    }
  }
  if (!ta && da.k === 'lit' && tb && fb && fb.has(T_SH_WORD) && isTrustedShellCmdPrefix(da.text)) {
    out.add(C_COMMAND);
    out.add(SH_ARG_END);
  } else if (ta && fa && fa.has(C_COMMAND) && fa.has(SH_ARG_SPACE) && tb && fb && fb.has(T_SH_WORD)) {
    out.add(C_COMMAND);
    out.add(SH_ARG_END);
  } else if (ta && fa && fa.has(C_COMMAND) && (fa.has(SH_ARG_END) || fa.has(SH_ARG_SPACE)) &&
             !tb && dbb.k === 'lit') {
    const tailKind = classifyShellTailLiteral(dbb.text, fa.has(SH_ARG_SPACE));
    if (tailKind) {
      out.add(C_COMMAND);
      if (tailKind === 'space') out.add(SH_ARG_SPACE);
      else if (tailKind === 'end') out.add(SH_ARG_END);
    }
  }
  return freeze(out);
}

function litTrustedContentMask(s) {
  let mask = 0;
  if (s && s.built && s.content) {
    for (let i = 0; i < TRUSTED_CONTENT.length; i++) {
      if (s.content.has(TRUSTED_CONTENT[i])) mask |= (1 << i);
    }
  }
  return mask;
}

function litAtomViolationKey(litText) {
  const bindLead = endsWithJsBindingDeclKeyword(litText) ? 1 : 0;
  const jsEsc = (strHasJsBsEven(litText) ? 1 : 0) |
    (strHasJsQuoteEsc(litText, "'") ? 2 : 0) |
    (strHasJsQuoteEsc(litText, '"') ? 4 : 0);
  if (/[<>"'`:\/\\=]/.test(litText)) return 'M:' + bindLead + ':' + jsEsc;
  let mask = 0;
  for (let i = 0; i < CHAR_TOKENS.length; i++) {
    if (litText.indexOf(CHAR_TOKENS[i]) !== -1) mask |= (1 << i);
  }
  let ws = 0;
  for (let i = 0; i < WS_CHARS.length; i++) {
    if (litText.indexOf(WS_CHARS[i]) !== -1) { ws = 1; break; }
  }
  const num = /^[0-9]*$/.test(litText) ? 1 : 0;
  const cssSafe = CSS_SAFE_VALUE_RE.test(litText) ? 1 : 0;
  const jsIdent = JS_IDENT_RE.test(litText) ? 1 : 0;
  const amp = litText.indexOf('&') !== -1 ? 1 : 0;
  return mask + ':' + ws + ':' + num + ':' + cssSafe + ':' + jsIdent + ':' + bindLead + ':' + amp + ':' + jsEsc;
}

function dedupLeftDescriptors(db, das, hasTaintedRight) {
  const seen = new Set();
  const out = [];
  for (let i = 0; i < das.length; i++) {
    const d = das[i];
    if (d.k === 'lit') {
      const s = litSummary(db, d.text);
      const isEmpty = d.text === '' ? 'E' : 'N';
      const baseKey = s.built
        ? ('L|' + isEmpty + '|' + htmlSer(s.h) + '|' + s.u + '|' + (s.uAscii ? 1 : 0) + '|' + (s.js != null ? s.js : -1) + '|' + (s.jsEscMask || 0) + '|' + litTrustedContentMask(s) + '|' + (s.noDocNamed ? 1 : 0) + '|' + (s.noOnAttr ? 1 : 0) + '|' + (s.noCssRes ? 1 : 0) + '|' + (s.wholeMask || 0))
        : ('L|' + isEmpty + '|0');
      const k = hasTaintedRight ? (baseKey + '|' + litAtomViolationKey(d.text)) : baseKey;
      if (!seen.has(k)) {
        seen.add(k);
        out.push({ k: 'lit', text: d.text, _litSum: s });
      }
    } else if (d.k === 'trusted') {
      const k = d.built
        ? ('T|1|' + htmlSer(d.h) + '|' + d.u + '|' + (d.uAscii ? 1 : 0) + '|' + (d.js != null ? d.js : -1) + '|' + (d.jsEscMask || 0) + '|' + litTrustedContentMask(d) + '|' + (d.noDocNamed ? 1 : 0) + '|' + (d.noOnAttr ? 1 : 0) + '|' + (d.wholeMask || 0))
        : ('T|0|' + (d.num ? 1 : 0));
      if (!seen.has(k)) { seen.add(k); out.push(d); }
    } else {
      out.push(d);
    }
  }
  return out;
}

function prepareRightDescriptors(db, dbs) {
  const seenLit = new Set();
  const seenTrusted = new Set();
  const out = [];
  for (let i = 0; i < dbs.length; i++) {
    const d = dbs[i];
    if (d.k === 'lit') {
      if (seenLit.has(d.text)) continue;
      seenLit.add(d.text);
      out.push({ k: 'lit', text: d.text, _litSum: litSummary(db, d.text) });
    } else if (d.k === 'trusted') {
      const wrapKey = d.wrap ? ('|W:' + d.wrap.prefix + '\u0000' + d.wrap.suffix) : '';
      const k = (d.built
        ? ('T|1|' + htmlSer(d.h) + '|' + d.u + '|' + (d.uAscii ? 1 : 0) + '|' + (d.js != null ? d.js : -1) + '|' + (d.jsEscMask || 0) + '|' + litTrustedContentMask(d) + '|' + (d.noDocNamed ? 1 : 0) + '|' + (d.noOnAttr ? 1 : 0))
        : ('T|0|' + (d.num ? 1 : 0))) + wrapKey;
      if (!seenTrusted.has(k)) { seenTrusted.add(k); out.push(d); }
    } else {
      out.push(d);
    }
  }
  return out;
}

// Characters that can appear in any of the three prototype-pollution special
// property names (`__proto__`, `constructor`, `prototype`). Any string proven
// to contain at least one character outside this set (e.g. `.`, `/`, `:`, `-`)
// can never equal any of those three names, and that property is monotonically
// preserved under arbitrary left/right string concatenation.
const T_NONSPECIAL = '~nonspecial';
const SPECIAL_KEY_CHARS = new Set(['_', 'c', 'e', 'n', 'o', 'p', 'r', 's', 't', 'u', 'y']);
const NONSPECIAL_FACTS = freeze(new Set([T_NONSPECIAL, '!__proto__', '!constructor', '!prototype']));

function strHasNonSpecialKeyChar(s) {
  if (typeof s !== 'string' || s.length === 0) return false;
  for (let i = 0; i < s.length; i++) {
    if (!SPECIAL_KEY_CHARS.has(s[i])) return true;
  }
  return false;
}

function valHasNonSpecialKeyChar(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  if (v.kind === D.V.DISJUNCT) {
    return Array.isArray(v.variants) && v.variants.length > 0 &&
      v.variants.every(valHasNonSpecialKeyChar);
  }
  if (v.sanitizedFor && v.sanitizedFor.has(T_NONSPECIAL)) return true;
  if (v.kind === D.V.CONCRETE) {
    return strHasNonSpecialKeyChar(String(v.value));
  }
  if (v.kind === D.V.ONE_OF) {
    return Array.isArray(v.values) && v.values.length > 0 &&
      v.values.every(x => strHasNonSpecialKeyChar(String(x)));
  }
  if (v.kind === D.V.STR_PATTERN) {
    return strHasNonSpecialKeyChar(v.prefix) || strHasNonSpecialKeyChar(v.suffix);
  }
  if (v.strPattern) {
    return strHasNonSpecialKeyChar(v.strPattern.prefix) || strHasNonSpecialKeyChar(v.strPattern.suffix);
  }
  return false;
}

function attachNonSpecialKeyFacts(facts, addNonSpecial) {
  if (!addNonSpecial) return facts;
  if (!facts || facts.size === 0) return NONSPECIAL_FACTS;
  if (facts.has(T_NONSPECIAL) && facts.has('!__proto__') &&
      facts.has('!constructor') && facts.has('!prototype')) {
    return facts;
  }
  const out = new Set(facts);
  out.add(T_NONSPECIAL);
  out.add('!__proto__');
  out.add('!constructor');
  out.add('!prototype');
  return freeze(out);
}

// Facts of the string concatenation `a + b` of two abstract Values.
// Returns a frozen token Set or null. `db` is the active TypeDB.
//
// For an untainted result the tokens are the summary of the built string
// (null when it is indistinguishable from an unknown well-formed value).
function concatFacts(db, a, b) {
  if (!db) db = DEFAULT_TYPEDB;
  const addNonSpecial = valHasNonSpecialKeyChar(a) || valHasNonSpecialKeyChar(b);
  let das = describeOperand(a);
  let dbs = describeOperand(b);
  if (das.length * dbs.length > 16) {
    let hasTaintedRight = false;
    for (let j = 0; j < dbs.length; j++) {
      if (dbs[j].k === 'tainted') { hasTaintedRight = true; break; }
    }
    das = dedupLeftDescriptors(db, das, hasTaintedRight);
    dbs = prepareRightDescriptors(db, dbs);
  }
  let acc;            // undefined = no tainted pair seen yet
  let trusted = null; // merged summary of the untainted pairs
  let trustedOnlyEmpty = true;
  for (let i = 0; i < das.length; i++) {
    for (let j = 0; j < dbs.length; j++) {
      const r = concatPair(db, das[i], dbs[j]);
      if (r === null) return attachNonSpecialKeyFacts(null, addNonSpecial);
      if (!(r instanceof Set)) {
        if (!(das[i].k === 'lit' && das[i].text === '' && dbs[j].k === 'lit' && dbs[j].text === '')) {
          trustedOnlyEmpty = false;
        }
        trusted = trusted === null ? r.trusted : mergeSummaries(trusted, r.trusted);
        continue;
      }
      acc = acc === undefined ? r : intersectFacts(acc, r);
      if (acc === null) return attachNonSpecialKeyFacts(null, addNonSpecial);
    }
  }
  if (acc === undefined) {
    return attachNonSpecialKeyFacts(trusted === null ? null : summaryTokens(trusted), addNonSpecial);
  }
  if (trusted === null) return attachNonSpecialKeyFacts(acc, addNonSpecial);
  // Some alternatives of the result are untainted text: an end state is
  // kept only if they share it.
  const hTok = findPrefixed(acc, H_PREFIX);
  const uTok = findPrefixed(acc, U_PREFIX);
  const jTok = findPrefixed(acc, J_PREFIX);
  const accJsEscMask = (acc.has(T_JS_BS_EVEN) ? 1 : 0) |
    (acc.has(T_JS_SQUOT_ESC) ? 2 : 0) |
    (acc.has(T_JS_DQUOT_ESC) ? 4 : 0);
  const hasUAscii = acc.has(U_ASCII);
  const sh = trusted.built ? htmlSer(trusted.h) : 'data';
  const su = trusted.built ? trusted.u : '0';
  const sj = trusted.built
    ? ((trusted.js != null && trusted.js >= 0) ? String(trusted.js) : null)
    : (trustedOnlyEmpty ? '0' : null);
  const tJsEscMask = trusted.built ? (trusted.jsEscMask || 0) : (trustedOnlyEmpty ? 7 : 0);
  const dropJsEscMask = accJsEscMask & ~tJsEscMask;
  const dropH = hTok !== null && hTok !== sh;
  const dropU = uTok !== null && uTok !== su;
  const dropJ = jTok !== null && jTok !== sj;
  const dropUAscii = hasUAscii && (dropU || !trusted.built || !trusted.uAscii);
  let dropWholeMask = 0;
  const tWhole = trusted.built ? (trusted.wholeMask || 0) : 0;
  for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
    const bit = 1 << wi;
    if (acc.has(wholeCharToken(WHOLE_HTML_DELIMS[wi])) && !(tWhole & bit)) dropWholeMask |= bit;
  }
  if (!dropH && !dropU && !dropJ && dropJsEscMask === 0 && !dropUAscii && dropWholeMask === 0) return attachNonSpecialKeyFacts(acc, addNonSpecial);
  const out = new Set(acc);
  if (dropH) out.delete(H_PREFIX + hTok);
  if (dropU) out.delete(U_PREFIX + uTok);
  if (dropJ) out.delete(J_PREFIX + jTok);
  if (dropJsEscMask & 1) out.delete(T_JS_BS_EVEN);
  if (dropJsEscMask & 2) out.delete(T_JS_SQUOT_ESC);
  if (dropJsEscMask & 4) out.delete(T_JS_DQUOT_ESC);
  if (dropUAscii) out.delete(U_ASCII);
  if (dropWholeMask !== 0) {
    for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
      if (dropWholeMask & (1 << wi)) out.delete(wholeCharToken(WHOLE_HTML_DELIMS[wi]));
    }
  }
  return attachNonSpecialKeyFacts(freeze(out), addNonSpecial);
}

// Facts of joining `parts` (abstract Values, in order) with the trusted
// separator text `sep` between consecutive parts.
function concatAllFacts(db, parts, sepValue) {
  if (!parts || parts.length === 0) return null;
  // Fold left over synthetic carrier values so each step reuses
  // `concatFacts`.
  let acc = parts[0];
  for (let i = 1; i < parts.length; i++) {
    if (sepValue) acc = carrier(acc, sepValue, concatFacts(db, acc, sepValue));
    acc = carrier(acc, parts[i], concatFacts(db, acc, parts[i]));
  }
  if (isLabelled(acc)) return factsOfValue(acc);
  return acc && acc.kind !== D.V.CONCRETE && acc.sanitizedFor ? acc.sanitizedFor : null;
}

// Facts of `Array.prototype.join`.
//
//   exact   the array's length and element order are known: the result
//           is the concatenation part0 + sep + part1 + …, so the trusted
//           separator is positioned by the program.
//   !exact  the number of elements is not known (e.g. the pieces of a
//           `split`): the attacker decides how often the separator is
//           emitted, so only facts that hold for every element AND for
//           the separator text survive, and the result is HTML-safe only
//           if every piece is a complete fragment that leaves the
//           tokenizer in the data state.
function joinFacts(db, parts, sepValue, exact) {
  if (!db) db = DEFAULT_TYPEDB;
  const norm = (v) => {
    if (v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined) && !isLabelled(v)) {
      return D.concrete('', 'string', null);
    }
    return v;
  };
  if (exact) return concatAllFacts(db, parts.map(norm), sepValue);
  let content;                 // undefined until the first tainted piece
  let allHtml = true;
  let allNum = true;
  let allIdentWs = true;
  let allAtom = true;
  let allPathRelSeg = !!(sepValue && sepValue.kind === D.V.CONCRETE && sepValue.value === '/' &&
    (!sepValue.labels || sepValue.labels.size === 0));
  let anyTainted = false;
  let anyBuilt = false;
  let builtContent = null;
  const literalTexts = [];
  const visit2 = (v, isSep) => {
    const ds = describeOperand(norm(v));
    for (let i = 0; i < ds.length; i++) {
      const d = ds[i];
      if (d.k === 'tainted') {
        anyTainted = true;
        const f = d.facts;
        const mine = new Set();
        if (f) for (const t of f) if (isContentToken(t)) mine.add(t);
        if (content === undefined) content = mine;
        else { for (const t of Array.from(content)) if (!mine.has(t)) content.delete(t); }
        if (!(f && f.has(C_HTML) && findPrefixed(f, H_PREFIX) === 'data')) allHtml = false;
        if (!(f && f.has(T_NUM))) allNum = false;
        if (!(f && f.has(C_CODE_PARAM))) allIdentWs = false;
        if (!(f && f.has(T_ATOM))) allAtom = false;
        if (!isSep && !(f && (
            (f.has(T_PATH_REL_SAFE) && f.has(charToken('/')) && f.has(charToken('\\'))) ||
            f.has(T_PATH_SEG) || f.has(T_NUM) || f.has(T_SHELL_SAFE)))) {
          allPathRelSeg = false;
        }
      } else if (d.k === 'lit') {
        const end = htmlRun(db, HTML_DATA, d.text, null);
        if (end.k !== 'data' || end.fo) allHtml = false;
        if (/[<>"'`\/\\=]/.test(d.text)) allAtom = false;
        if (!/^[\w$\s]*$/.test(d.text)) allIdentWs = false;
        if (!isSep && (d.text.indexOf('\\') !== -1 || d.text.startsWith('/') ||
            /(?:^|\/)\.\.(?:\/|$)/.test(d.text))) {
          allPathRelSeg = false;
        }
        if (content !== undefined) dropTokensViolatedBy(content, d.text);
        literalTexts.push(d.text);
      } else if (d.built) {
        // A built untainted piece must itself be a complete fragment.
        if (!(d.h.k === 'data' && !d.h.fo)) allHtml = false;
        allAtom = false;
        allIdentWs = false;
        if (!isSep) allPathRelSeg = false;
        anyBuilt = true;
        if (builtContent === null) builtContent = new Set(d.content);
        else {
          for (const t of Array.from(builtContent)) if (!d.content.has(t)) builtContent.delete(t);
        }
      } else {
        allAtom = false;
        allIdentWs = false;
        if (!isSep) allPathRelSeg = false;
      }
    }
  };
  for (let i = 0; i < parts.length; i++) visit2(parts[i], false);
  if (sepValue) visit2(sepValue, true);
  if (!anyTainted) {
    // Untainted pieces repeated an unknown number of times: a complete
    // fragment only if every piece is one.
    if (literalTexts.every(t => litSummary(db, t).simple !== false) && !anyBuilt) return null;
    const tc = builtContent ? new Set(builtContent) : new Set(TRUSTED_CONTENT);
    for (let i = 0; i < literalTexts.length; i++) dropTokensViolatedBy(tc, literalTexts[i]);
    return summaryTokens({ built: true, h: allHtml ? HTML_DATA : HTML_UNKNOWN, u: 'B', content: tc });
  }
  // Trusted literal text interleaved an unknown number of times counts
  // against content facts whichever order the pieces were visited in.
  for (let i = 0; i < literalTexts.length; i++) dropTokensViolatedBy(content, literalTexts[i]);
  const out = new Set(content);
  if (allAtom) out.add(T_ATOM);
  if (allHtml) { out.add(C_HTML); out.add(H_PREFIX + 'data'); }
  if (allNum && out.has(T_NUM)) { out.add(C_CODE); out.add(C_CODE_PARAM); out.add(C_CSS); out.add(C_PATH); out.add(C_COMMAND); }
  if (allIdentWs && out.has(T_IDENT_WS)) out.add(C_CODE_PARAM);
  if (out.has(T_PATH_SEG)) out.add(C_PATH);
  if (allPathRelSeg) { out.add(C_PATH); out.add(T_PATH_REL_SAFE); out.add(charToken('\\')); }
  if (out.has(T_SHELL_SAFE)) { out.add(C_COMMAND); out.add(C_PATH); }
  if (out.has(T_CSS_SAFE)) out.add(C_CSS);
  return freeze(out);
}


// A stand-in Value for the concatenation of `a` and `b` carrying `facts`
// (labels are the union; the content is opaque unless both are concrete
// trusted text).
function carrier(a, b, facts) {
  const labels = D.unionLabels(a, b);
  if ((!labels || labels.size === 0) &&
      a && b && a.kind === D.V.CONCRETE && b.kind === D.V.CONCRETE &&
      (a.value === null || typeof a.value !== 'object') &&
      (b.value === null || typeof b.value !== 'object')) {
    return D.concrete(String(a.value) + String(b.value), 'string', null);
  }
  let out = D.opaque([], 'String', null, labels);
  if (facts) out = D.withSanitizedFor(out, facts);
  return out;
}

// --- Propagation through string operations ----------------------------------
//
// `mode`:
//   'identity'   the result is the same string (toString, repeat(1))
//   'case'       ASCII punctuation, scheme and host are case-insensitive;
//                Unicode case folding (e.g. U+017F 'ſ' -> 'S') can turn a
//                non-ASCII prefix into an ASCII scheme, so URL prefix states
//                survive only when proven ASCII-decided (U_ASCII) or
//                re-derived from content facts.
//   'trim'       strips leading/trailing Unicode whitespace (e.g. U+FEFF,
//                U+00A0); preserves content facts, and keeps URL prefix states
//                only when proven ASCII-decided (U_ASCII) or re-derived from
//                content facts.
//   'repeat'     0 or >= 2 copies: preserves content facts for atoms and drops
//                positional HTML/URL states.
//   'substring'  any contiguous part (slice, substring, charAt, split
//                pieces, regex match text)
// Anything else drops every fact.
function propagate(mode, facts) {
  facts = storedFacts(facts);
  if (mode === 'path-join') {
    if (facts && (facts.has(C_PATH) || facts.has(T_PATH_REL_SAFE) || facts.has(T_PATH_SEG) || facts.has(T_NUM) || facts.has(T_SHELL_SAFE))) {
      return freeze(new Set([C_PATH, T_PATH_CANON]));
    }
    return freeze(new Set([T_PATH_CANON]));
  }
  if (mode === 'path-canon') {
    if (facts && (facts.has(C_PATH) || facts.has(T_PATH_REL_SAFE))) {
      const s = new Set([C_PATH, T_PATH_CANON]);
      if (facts.has(T_PATH_REL_SAFE)) { s.add(T_PATH_REL_SAFE); s.add(charToken('\\')); }
      return freeze(s);
    }
    return freeze(new Set([T_PATH_CANON]));
  }
  if (mode === 'path-basename') {
    // 1-arg POSIX `path.basename(p)` returns a single existing segment of `p`
    // (or ""). When `p` is proven to contain no `..` segment and no `\\`
    // (T_PATH_REL_SAFE / T_PATH_ROOT_CLAMPED / T_PATH_SEG / T_NUM / T_SHELL_SAFE),
    // the resulting segment cannot be `..`, cannot start with `/`, and contains
    // neither `/` nor `\\`. Raw strings stay unsafe because `basename("..") === ".."`.
    if (facts && (facts.has(T_PATH_REL_SAFE) ||
        (facts.has(T_PATH_ROOT_CLAMPED) && facts.has(charToken('\\'))) ||
        facts.has(T_PATH_SEG) || facts.has(T_NUM) || facts.has(T_SHELL_SAFE))) {
      return freeze(new Set([C_PATH, T_PATH_REL_SAFE, T_PATH_CANON, charToken('/'), charToken('\\')]));
    }
    return null;
  }
  if (mode === 'path-dirname') {
    // POSIX `path.dirname(p)` on a relative traversal-free path (`T_PATH_REL_SAFE`)
    // yields either "." or a strict segment prefix of `p` (never leading `/`,
    // never `..`, never `\\`). On an absolute `C_PATH` it can climb out of the
    // prefix (e.g. `dirname("/tmp") === "/"`), so `C_PATH` alone does not survive.
    if (facts && (facts.has(T_PATH_REL_SAFE) || facts.has(T_PATH_SEG) || facts.has(T_NUM) || facts.has(T_SHELL_SAFE))) {
      return freeze(new Set([C_PATH, T_PATH_REL_SAFE, T_PATH_CANON, charToken('\\')]));
    }
    return null;
  }
  if (!facts || facts.size === 0) return null;
  if (mode === 'identity') return facts;
  if (mode === 'case') {
    const hasMarkup = facts.has(T_MARKUP);
    const ust = findPrefixed(facts, U_PREFIX);
    const dropUrl = ust !== null && !facts.has(U_ASCII) &&
      (ust === 'O' || ust === 'S' || ust === 'W' || ust === 'Wo' || ust === '/' ||
       ust === 'a0' || ust === 'a1' || ust === 'hE' || ust === 'h1' || ust === 'h0');
    const dropPrefixPath = facts.has(C_PATH) &&
      !facts.has(T_PATH_SEG) && !facts.has(T_NUM) && !facts.has(T_SHELL_SAFE);
    if (!hasMarkup && !dropUrl && !dropPrefixPath) return facts;
    const out = new Set(facts);
    if (dropPrefixPath) out.delete(C_PATH);
    if (hasMarkup) {
      out.delete(T_MARKUP);
      // 'html' may have rested on the markup fact alone.
      if (!inertAsText(out)) { out.delete(C_HTML); dropPrefixed(out, H_PREFIX); }
    }
    if (dropUrl) {
      dropPrefixed(out, U_PREFIX);
      out.delete(U_ASCII);
      out.delete(C_URL);
      out.delete(C_NAV);
      out.delete(C_ORIGIN);
      // Re-derive URL facts from content facts for atoms (`!:` -> `T`/`Ts`).
      if (out.has(T_ATOM) && out.has(charToken(':'))) {
        const re = (out.has(charToken('/')) && out.has(charToken('\\'))) ? 'T' : 'Ts';
        out.add(U_PREFIX + re);
        out.add(C_URL);
        out.add(C_NAV);
        if (re === 'T') out.add(C_ORIGIN);
      }
    }
    return freeze(out);
  }
  if (mode === 'trim') {
    const content = new Set();
    for (const t of facts) if (isContentToken(t)) content.add(t);
    if (facts.has(T_JS_BS_EVEN)) content.add(T_JS_BS_EVEN);
    const ust = findPrefixed(facts, U_PREFIX);
    const keepUrl = ust !== null && facts.has(U_ASCII);
    if (keepUrl) {
      content.add(U_PREFIX + ust);
      content.add(U_ASCII);
    }
    if (facts.has(T_ATOM)) {
      if (facts.has(T_MARKUP)) content.add(T_MARKUP);
      return closeAtom(content);
    }
    if (keepUrl) {
      if (urlFinalSchemeSafe(ust)) { content.add(C_URL); content.add(C_NAV); }
      if (urlFinalOriginSafe(ust)) content.add(C_ORIGIN);
    }
    if (facts.has(C_HTML) && findPrefixed(facts, H_PREFIX) === 'data') {
      content.add(C_HTML);
      content.add(H_PREFIX + 'data');
    }
    if (content.has(T_NUM)) { content.add(C_CODE); content.add(C_CODE_PARAM); content.add(C_CSS); content.add(C_PATH); content.add(C_COMMAND); }
    if (content.has(T_IDENT_WS) && facts.has(C_CODE_PARAM)) content.add(C_CODE_PARAM);
    if (content.has(T_PATH_SEG) && facts.has(C_PATH)) content.add(C_PATH);
    if (content.has(T_SHELL_SAFE) && facts.has(C_COMMAND)) content.add(C_COMMAND);
    if (content.has(T_CSS_SAFE) && facts.has(C_CSS)) content.add(C_CSS);
    return freeze(content);
  }
  if (mode === 'repeat') {
    if (!facts.has(T_ATOM)) return null;
    const content = new Set();
    for (const t of facts) if (isContentToken(t)) content.add(t);
    if (facts.has(T_JS_BS_EVEN)) content.add(T_JS_BS_EVEN);
    if (facts.has(T_JS_SQUOT_ESC)) content.add(T_JS_SQUOT_ESC);
    if (facts.has(T_JS_DQUOT_ESC)) content.add(T_JS_DQUOT_ESC);
    return closeAtom(content);
  }
  if (mode === 'substring') {
    const content = new Set();
    for (const t of facts) {
      if (isContentToken(t) && t !== T_ENT && t !== T_PATH_SEG) content.add(t);
      else if (t === '!sub:__proto__' || t === '!sub:constructor' || t === '!sub:prototype') {
        content.add(t);
        const kn = t.slice(5);
        content.add('!' + kn);
        content.add('!str:' + kn);
      }
    }
    if (!facts.has(T_ATOM)) {
      if (content.has(T_IDENT_WS) && facts.has(C_CODE_PARAM)) content.add(C_CODE_PARAM);
      if (content.has(T_SHELL_SAFE) && facts.has(C_COMMAND)) content.add(C_COMMAND);
      if (content.has(T_SHELL_SAFE) && facts.has(C_PATH)) content.add(C_PATH);
      if (content.has(T_CSS_SAFE) && facts.has(C_CSS)) content.add(C_CSS);
      return freeze(content);
    }
    return closeAtom(content);
  }
  return null;
}

function dropPrefixed(set, prefix) {
  for (const t of Array.from(set)) if (t.startsWith(prefix)) set.delete(t);
}

// The character references an HTML escaper writes.
const ESCAPER_ENTITY_RE = /^&(?:amp|lt|gt|quot|apos|#0*39|#[xX]0*27|#0*34|#[xX]0*22|#0*47|#[xX]0*2[fF]|#0*96|#[xX]0*60|#0*61|#[xX]0*3[dD]);$/;
const ESCAPABLE_PUNCT = '&<>"\'`=/';

// Facts after replacing EVERY occurrence of each character in `removed`
// (a string of single characters) by trusted replacement text.
//   replacements: string[]  the possible replacement texts
//   global:       every occurrence is replaced (not just the first)
//   literalRepl:  true when replacements are inserted verbatim (no `$&`/`$1`
//                 substitution, e.g. manual `indexOf`/`substring` loops)
// Pass `removed = null` for a pattern that is not "a set of single
// characters": then nothing is known to be removed.
function replaceFacts(facts, removed, replacements, global, literalRepl) {
  facts = storedFacts(facts);
  const has = (t) => !!(facts && facts.has(t));
  const repls = Array.isArray(replacements) ? replacements : null;
  if (!repls) return null;
  // `$&`, `$1`, … re-insert matched (attacker-derived) text: nothing is
  // known to be removed then (unless replacements are inserted verbatim).
  let hasDollar = false;
  if (!literalRepl) {
    for (let i = 0; i < repls.length; i++) {
      if (repls[i].indexOf('$') !== -1) { removed = null; hasDollar = true; break; }
    }
  }
  const replHas = (ch) => {
    for (let i = 0; i < repls.length; i++) if (repls[i].indexOf(ch) !== -1) return true;
    return false;
  };
  // A pattern that can never match (the value provably lacks every
  // character it matches) leaves the string unchanged.
  if (removed && removed.length > 0) {
    let neverMatches = true;
    for (let i = 0; i < removed.length; i++) {
      const ch = removed[i];
      const tok = WS_CHARS.indexOf(ch) !== -1 ? T_WS : charToken(ch);
      if (!(CHAR_TOKENS.indexOf(ch) !== -1 || WS_CHARS.indexOf(ch) !== -1) || !has(tok)) { neverMatches = false; break; }
    }
    if (neverMatches) return facts || null;
  }
  const out = new Set();
  for (let i = 0; i < CHAR_TOKENS.length; i++) {
    const ch = CHAR_TOKENS[i];
    const gone = has(charToken(ch)) || (global && removed !== null && removed.indexOf(ch) !== -1);
    if (gone && !replHas(ch)) out.add(charToken(ch));
  }
  {
    let wsRemoved = global && removed !== null;
    if (wsRemoved) for (let i = 0; i < WS_CHARS.length; i++) if (removed.indexOf(WS_CHARS[i]) === -1) wsRemoved = false;
    let wsInRepl = false;
    for (let i = 0; i < WS_CHARS.length; i++) if (replHas(WS_CHARS[i])) wsInRepl = true;
    if ((has(T_WS) || wsRemoved) && !wsInRepl) out.add(T_WS);
  }
  if (has(T_NUM) && repls.every(r => /^[0-9]*$/.test(r))) out.add(T_NUM);
  if (has(T_IDENT_WS) && !hasDollar && repls.every(r => /^[\w$\s]*$/.test(r))) out.add(T_IDENT_WS);
  if (has(T_PATH_SEG) && !hasDollar && repls.every(r => r.length > 0 && !/[\/\\:\0.]/.test(r))) out.add(T_PATH_SEG);
  if (has(T_SHELL_SAFE) && !hasDollar && repls.every(r => /^[A-Za-z0-9_]*$/.test(r))) out.add(T_SHELL_SAFE);
  if (has(T_CSS_SAFE) && !hasDollar && repls.every(r => CSS_SAFE_VALUE_RE.test(r))) out.add(T_CSS_SAFE);
  if (has(T_JS_IDENT) && !hasDollar && repls.every(r => JS_IDENT_RE.test(r))) out.add(T_JS_IDENT);
  // ECMA-262 §12.9.4 JS backslash/quote-escaping monoids:
  if (!hasDollar && removed !== null && repls.length > 0) {
    const remHasBs = removed.indexOf('\\') !== -1;
    const bsSafeIn = has(T_JS_BS_EVEN) || has(charToken('\\'));
    if (((global && remHasBs) || (!remHasBs && bsSafeIn)) && repls.every(strHasJsBsEven)) {
      out.add(T_JS_BS_EVEN);
    }
    const remHasSq = removed.indexOf("'") !== -1;
    if (((!remHasBs && bsSafeIn && (has(charToken("'")) || (global && remHasSq))) ||
         (global && remHasBs && remHasSq)) &&
        repls.every(r => strHasJsQuoteEsc(r, "'"))) {
      out.add(T_JS_SQUOT_ESC);
    }
    const remHasDq = removed.indexOf('"') !== -1;
    if (((!remHasBs && bsSafeIn && (has(charToken('"')) || (global && remHasDq))) ||
         (global && remHasBs && remHasDq)) &&
        repls.every(r => strHasJsQuoteEsc(r, '"'))) {
      out.add(T_JS_DQUOT_ESC);
    }
  }
  // Exact non-substring preservation for special property-key exclusions:
  // if `x !== K` and every literal replacement `r` (without `$` substitution)
  // is non-empty and not a substring of `K`, then `x.replace(pat, r)` equals
  // `x` on 0 matches (hence `!== K`) and contains some `r` on >=1 matches
  // (hence `!== K`).
  if (!hasDollar && repls.length > 0) {
    const SPECIAL_KEY_TOKS = ['!__proto__', '!constructor', '!prototype'];
    let allThree = true;
    for (let si = 0; si < SPECIAL_KEY_TOKS.length; si++) {
      const tok = SPECIAL_KEY_TOKS[si];
      const key = tok.slice(1);
      if ((has(tok) || has(T_NONSPECIAL)) && repls.every(r => r.length > 0 && key.indexOf(r) === -1)) {
        out.add(tok);
      } else {
        allThree = false;
      }
    }
    if (allThree) out.add(T_NONSPECIAL);
  }
  // '&ent': every '&' starts an escaper-written reference.
  let punctOnly = removed !== null && removed.length > 0;
  if (punctOnly) for (let i = 0; i < removed.length; i++) if (ESCAPABLE_PUNCT.indexOf(removed[i]) === -1) punctOnly = false;
  const replsEntityOrAmpFree = repls.every(r => r.indexOf('&') === -1 || ESCAPER_ENTITY_RE.test(r));
  const ampHandled = has(T_ENT) || has(charToken('&')) ||
    (global && removed !== null && removed.indexOf('&') !== -1);
  if (punctOnly && replsEntityOrAmpFree && ampHandled && !out.has(charToken('&'))) out.add(T_ENT);
  // Replacing inside an atom yields one attacker-derived string again
  // (a tainted value with no facts at all is such an atom). A composite
  // loses its structure-derived class facts and keeps content facts.
  if (facts && !facts.has(T_ATOM)) return freeze(out);
  // Entity escaping keeps a decided URL prefix decided.
  const ust = facts ? findPrefixed(facts, U_PREFIX) : null;
  const entityEscape = punctOnly && repls.every(r => ESCAPER_ENTITY_RE.test(r));
  if (ust !== null && (ust === 'O' || ust === 'S' || ust === 'W' || ust === 'Wo') && entityEscape) {
    out.add(U_PREFIX + ust);
    if (has(U_ASCII) && removed.indexOf('/') === -1) out.add(U_ASCII);
  }
  return closeAtom(out);
}

const SH_DQUOT_META_CHARS = '"\\$`';
const SH_UNQUOTED_META_CHARS = '|&;()<>$`"\'\\!#*?[]{}=';
const SH_WS_CHECK_CHARS = '\t\n\x0b\f\r ';

function singleCharNodeSet(root, flags) {
  let acc = null;
  const stack = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) return null;
    if (n.type === 'group') {
      stack.push(n.body);
      continue;
    }
    if (n.type === 'alt' && Array.isArray(n.alts) && n.alts.length > 0) {
      for (let i = 0; i < n.alts.length; i++) stack.push(n.alts[i]);
      continue;
    }
    const cs = RX.atomSet(n, flags);
    if (!cs) return null;
    acc = acc ? RX.csUnion(acc, cs) : cs;
  }
  return acc;
}

// Facts after a global simultaneous backslash-escape replacement matching one
// of the exact ECMA-262 §22.2.5.11 forms:
//   * `/C/g`         -> `'\\$&'`
//   * `/(C)/g`       -> `'\\$1'`
//   * `/(P)?(C)/g`   -> `'$1\\$2'`  (optional prefix `P` with alphabet `alpha(P)`)
// Every character `ch` in a target metacharacter set `M` (including `\`) is
// guaranteed to be matched by `C` and emitted as `\ch` iff `ch` is either in
// `C` or provably absent in the input `facts`, AND `alpha(P)` (when present)
// is completely disjoint from `M`.
function backslashEscapeReplaceFacts(facts, patParsed, replStr) {
  if (!patParsed || !patParsed.ok || !patParsed.ast || !patParsed.flags ||
      !patParsed.flags.g || patParsed.flags.y || typeof replStr !== 'string') {
    return null;
  }
  const ast = patParsed.ast;
  const flags = patParsed.flags;
  if (RX.containsKind(ast, { assert: true, look: true, backref: true })) {
    return null;
  }
  let escapedSet = null;
  let prefixSet = null;
  if (replStr === '\\$&') {
    escapedSet = singleCharNodeSet(ast, flags);
  } else if (replStr === '\\$1') {
    if (ast.type !== 'group' || ast.index !== 1) return null;
    escapedSet = singleCharNodeSet(ast.body, flags);
  } else if (replStr === '$1\\$2') {
    if (ast.type !== 'seq' || !Array.isArray(ast.items) || ast.items.length !== 2) return null;
    const it0 = ast.items[0];
    const it1 = ast.items[1];
    const optGroup1 =
      (it0 && it0.type === 'quant' && it0.min === 0 && it0.body && it0.body.type === 'group' && it0.body.index === 1) ||
      (it0 && it0.type === 'group' && it0.index === 1 && it0.body && it0.body.type === 'quant' && it0.body.min === 0);
    if (!optGroup1 || !it1 || it1.type !== 'group' || it1.index !== 2) return null;
    prefixSet = RX.alphabet(it0, flags);
    if (prefixSet === null) return null;
    escapedSet = singleCharNodeSet(it1.body, flags);
  } else {
    return null;
  }
  if (!escapedSet || escapedSet.length === 0) return null;

  facts = storedFacts(facts);
  const has = (t) => !!(facts && facts.has(t));
  const coversAll = (chars) => {
    for (let i = 0; i < chars.length; i++) {
      const ch = chars[i];
      const cp = ch.charCodeAt(0);
      if (prefixSet && RX.csHas(prefixSet, cp)) return false;
      const inEsc = RX.csHas(escapedSet, cp);
      const alreadyAbsent = CHAR_TOKENS.indexOf(ch) !== -1 && has(charToken(ch));
      if (!inEsc && !alreadyAbsent) return false;
    }
    return true;
  };
  const coversJsQuote = (q) => {
    const qCp = q.charCodeAt(0);
    if (prefixSet && (RX.csHas(prefixSet, 0x5C) || RX.csHas(prefixSet, qCp))) return false;
    const bsOk = RX.csHas(escapedSet, 0x5C) || has(charToken('\\')) || has(T_JS_BS_EVEN);
    const qOk = RX.csHas(escapedSet, qCp) || has(charToken(q));
    return bsOk && qOk;
  };
  const out = new Set();
  if (RX.csSize(escapedSet) === 1 && RX.csHas(escapedSet, 0x5C) && !(prefixSet && RX.csHas(prefixSet, 0x5C))) {
    out.add(T_JS_BS_EVEN);
  }
  if (coversJsQuote("'")) out.add(T_JS_SQUOT_ESC);
  if (coversJsQuote('"')) out.add(T_JS_DQUOT_ESC);
  if (coversAll(SH_DQUOT_META_CHARS)) {
    out.add(T_SH_DQUOT_ESC);
  }
  if (has(T_WS) && coversAll(SH_UNQUOTED_META_CHARS)) {
    let prefixHasWs = false;
    if (prefixSet) {
      for (let i = 0; i < SH_WS_CHECK_CHARS.length; i++) {
        if (RX.csHas(prefixSet, SH_WS_CHECK_CHARS.charCodeAt(i))) { prefixHasWs = true; break; }
      }
    }
    if (!prefixHasWs) out.add(T_SH_WORD);
  }
  if (out.size === 0) return null;
  if (facts && !facts.has(T_ATOM)) return freeze(out);
  return closeAtom(out);
}

// Facts of a tainted value serialised as the text content of an element
// and read back as markup (`el.textContent = s; el.innerHTML`): the HTML
// serialiser escapes `&`, `<`, `>` (and nothing else).
function textSerializationFacts(facts) {
  return replaceFacts(facts, '&<>', ['&amp;', '&lt;', '&gt;'], true);
}

// Content-fact propagation for `str.replace(pat, callback)` when `callback`
// returned abstract value `rv`. Unlike string replacements, callback return
// values are inserted verbatim (ECMA-262 §22.1.3.18 — no `$&`/`$1` expansion).
// Any character-exclusion token holding on BOTH the surviving characters of
// `str` AND every variant of `rv` holds on the entire output string.
function replaceCallbackFacts(db, tvFacts, rv, removed, isGlobal) {
  if (!rv || rv.kind === D.V.BOTTOM) return null;
  const facts = storedFacts(tvFacts);
  const has = (t) => !!(facts && facts.has(t));
  const rvVars = D.disjunctVariants(rv);
  if (rvVars.length === 0) return null;
  let concreteRepls = [];
  for (let i = 0; i < rvVars.length; i++) {
    const v = rvVars[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    if (v.kind === D.V.CONCRETE && (typeof v.value !== 'object' || v.value === null) && typeof v.value !== 'symbol') {
      concreteRepls.push(String(v.value));
    } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
        v.values.every(x => (typeof x !== 'object' || x === null) && typeof x !== 'symbol')) {
      for (let j = 0; j < v.values.length; j++) concreteRepls.push(String(v.values[j]));
    } else {
      concreteRepls = null;
      break;
    }
  }
  const out = new Set();
  if (concreteRepls && concreteRepls.length > 0) {
    const SPECIAL_KEY_TOKS = ['!__proto__', '!constructor', '!prototype'];
    let allThree = true;
    for (let si = 0; si < SPECIAL_KEY_TOKS.length; si++) {
      const tok = SPECIAL_KEY_TOKS[si];
      const key = tok.slice(1);
      if ((has(tok) || has(T_NONSPECIAL)) && concreteRepls.every(r => r.length > 0 && key.indexOf(r) === -1)) {
        out.add(tok);
      } else {
        allThree = false;
      }
    }
    if (allThree) out.add(T_NONSPECIAL);
  }
  let rvContent = null;
  for (let i = 0; i < rvVars.length; i++) {
    const v = rvVars[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    let vc = null;
    if (isLabelled(v)) {
      const vf = factsOfValue(v);
      // Content tokens on a composite (`!T_ATOM`) describe only the tainted
      // slice, not surrounding trusted markup (e.g. `"<x>" + num + "</x>"`).
      // Whole-string `W:!c` tokens are explicitly intersected across every
      // trusted and tainted piece, so they remain sound for the full string.
      if (vf && vf.size > 0) {
        if (vf.has(T_ATOM)) {
          vc = vf;
        } else {
          let wSet = null;
          for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
            const ch = WHOLE_HTML_DELIMS[wi];
            if (vf.has(wholeCharToken(ch))) {
              if (!wSet) wSet = new Set();
              wSet.add(charToken(ch));
            }
          }
          if (wSet) vc = wSet;
        }
      }
    } else if (v.kind === D.V.CONCRETE && (typeof v.value !== 'object' || v.value === null) && typeof v.value !== 'symbol') {
      vc = factsOfConcreteStringVal(v);
    } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
        v.values.every(x => (typeof x !== 'object' || x === null) && typeof x !== 'symbol')) {
      vc = factsOfStringifiedOneOfVal(v);
    } else if (isInertScalar(v)) {
      vc = NUM_ATOM;
    } else {
      const s = trustedSummary(db || DEFAULT_TYPEDB, v);
      if (s && s.built) {
        const hasContent = s.content && s.content.size > 0;
        const wMask = s.wholeMask || 0;
        if (hasContent && wMask === 0) {
          vc = s.content;
        } else if (hasContent || wMask !== 0) {
          const combined = hasContent ? new Set(s.content) : new Set();
          for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
            if (wMask & (1 << wi)) combined.add(charToken(WHOLE_HTML_DELIMS[wi]));
          }
          vc = combined;
        }
      }
    }
    if (!vc) { rvContent = null; break; }
    if (rvContent === null) {
      rvContent = new Set();
      for (const t of vc) if (isContentToken(t)) rvContent.add(t);
    } else {
      for (const t of Array.from(rvContent)) {
        if (!vc.has(t)) rvContent.delete(t);
      }
    }
    if (rvContent.size === 0) { rvContent = null; break; }
  }
  if (rvContent && rvContent.size > 0) {
    for (let i = 0; i < CHAR_TOKENS.length; i++) {
      const ch = CHAR_TOKENS[i];
      const tok = charToken(ch);
      const gone = has(tok) || (isGlobal && removed !== null && removed.indexOf(ch) !== -1);
      if (gone && rvContent.has(tok)) out.add(tok);
    }
    {
      let wsRemoved = isGlobal && removed !== null;
      if (wsRemoved) {
        for (let i = 0; i < WS_CHARS.length; i++) {
          if (removed.indexOf(WS_CHARS[i]) === -1) { wsRemoved = false; break; }
        }
      }
      if ((has(T_WS) || wsRemoved) && rvContent.has(T_WS)) out.add(T_WS);
    }
    if (has(T_NUM) && rvContent.has(T_NUM)) out.add(T_NUM);
    if (has(T_IDENT_WS) && rvContent.has(T_IDENT_WS)) out.add(T_IDENT_WS);
    if (has(T_JS_IDENT) && rvContent.has(T_JS_IDENT)) out.add(T_JS_IDENT);
    const ampHandled = has(T_ENT) || has(charToken('&')) ||
      (isGlobal && removed !== null && removed.indexOf('&') !== -1);
    if (ampHandled && !out.has(charToken('&'))) {
      let allEntityOrAmpFree = true;
      for (let i = 0; i < rvVars.length; i++) {
        const v = rvVars[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
          if (v.value.indexOf('&') !== -1 && !ESCAPER_ENTITY_RE.test(v.value)) { allEntityOrAmpFree = false; break; }
        } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values)) {
          for (let j = 0; j < v.values.length; j++) {
            const sv = v.values[j];
            if (typeof sv !== 'string' || (sv.indexOf('&') !== -1 && !ESCAPER_ENTITY_RE.test(sv))) { allEntityOrAmpFree = false; break; }
          }
          if (!allEntityOrAmpFree) break;
        } else if (!rvContent.has(charToken('&')) && !rvContent.has(T_ENT)) {
          allEntityOrAmpFree = false;
          break;
        }
      }
      if (allEntityOrAmpFree) out.add(T_ENT);
    }
  }
  if (out.size === 0) return null;
  if (facts && !facts.has(T_ATOM)) return freeze(out);
  return closeAtom(out);
}

// Extract whole-string character-exclusion facts (`!c`, `T_ATOM`) for an
// untainted value (concrete string, string OneOf, or built summary carrying
// `wholeMask`), returning null for unknown untainted values.
function wholeContentFactsOfUntainted(db, v) {
  if (!v || v.kind === D.V.BOTTOM) return null;
  if (v.kind === D.V.CONCRETE && typeof v.value === 'string') return factsOfConcreteStringVal(v);
  if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
      v.values.every(x => typeof x === 'string')) {
    return factsFromLiterals(v.values);
  }
  const s = trustedSummary(db || DEFAULT_TYPEDB, v);
  if (!s || !s.built || !(s.wholeMask)) return null;
  const toks = new Set();
  for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
    if (s.wholeMask & (1 << wi)) toks.add(charToken(WHOLE_HTML_DELIMS[wi]));
  }
  if (s.content) {
    for (const t of s.content) if (isContentToken(t)) toks.add(t);
  }
  if (toks.size === 0) return null;
  toks.add(T_ATOM);
  return freeze(toks);
}

// Compute untainted positional/wholeMask summary tokens after a global
// single-character-class replacement on an untainted string.
function trustedReplaceSummary(db, tvVal, removed, replacements, isGlobal) {
  const baseFacts = wholeContentFactsOfUntainted(db, tvVal);
  const rf = replaceFacts(baseFacts, removed, replacements, isGlobal);
  if (!rf || rf.size === 0) return null;
  let wholeMask = 0;
  for (let wi = 0; wi < WHOLE_HTML_DELIMS.length; wi++) {
    if (rf.has(charToken(WHOLE_HTML_DELIMS[wi]))) wholeMask |= (1 << wi);
  }
  if (wholeMask === 0) return null;
  const content = new Set();
  for (let i = 0; i < TRUSTED_CONTENT.length; i++) {
    if (rf.has(TRUSTED_CONTENT[i])) content.add(TRUSTED_CONTENT[i]);
  }
  return summaryTokens({
    built: true,
    h: (wholeMask & 3) === 3 ? HTML_DATA : HTML_UNKNOWN,
    u: 'B',
    content,
    wholeMask,
  });
}

function factsFromNegatedRegexValue(reObj) {
  if (!reObj || typeof reObj !== 'object') return null;
  const parsed = RX.parseValue(reObj);
  return parsed && parsed.ok ? factsFromNegatedRegexTest(parsed) : null;
}

// --- Sink check -------------------------------------------------------------

// Which sink-class fact makes a value inert at this sink? Driven by the
// TypeDB sink descriptor: the exploit shape decides between the two URL
// risks, the element type decides what an `html` write means for raw-
// text elements.
function requiredClass(db, sinkInfo, targetType) {
  if (!sinkInfo) return null;
  const type = sinkInfo.type;
  const exploit = sinkInfo.exploit || null;
  if (exploit === 'meta-refresh') return [charToken(':')];
  if ((type === 'url' || type === 'navigation') && (exploit === 'url-script' || exploit === 'ssrf')) return [C_ORIGIN];
  if (type === 'url' || type === 'navigation') return [C_URL, C_NAV];
  if (type === 'code' && sinkInfo.formalParam) return [C_CODE, C_CODE_PARAM];
  if (type === 'html') {
    const raw = db && db.rawTextElementSinks;
    if (raw && targetType && Object.prototype.hasOwnProperty.call(raw, targetType)) return [raw[targetType]];
    return [C_HTML];
  }
  return type ? [type] : null;
}

// A `<meta http-equiv="refresh" content="...">` prefix whose URL already fixes
// an HTTP(S) origin or a non-protocol-relative path after `<delay>;url=` cannot
// be hijacked to `javascript:` / `data:` / cross-origin URLs by appended taint.
const SAFE_META_REFRESH_PREFIX_RE = /^\s*\d+(?:\.\d*)?\s*[;,]\s*(?:url\s*=\s*)?['"]?(?:https?:\/\/[^/?#\\\x00-\x20]+\/|\/[^/\\\x00-\x20])/i;

// True iff `value` (tainted) is provably inert at the sink.
function isInertAtSink(db, sinkInfo, targetType, value) {
  if (!value || !sinkInfo) return false;
  const variants = D.disjunctVariants(value);
  let sawTainted = false;
  for (let i = 0; i < variants.length; i++) {
    const v = variants[i];
    if (!isLabelled(v)) continue;
    sawTainted = true;
    if (sinkInfo.exploit === 'meta-refresh' &&
        v.strPattern && typeof v.strPattern.prefix === 'string' &&
        SAFE_META_REFRESH_PREFIX_RE.test(v.strPattern.prefix)) {
      continue;
    }
    const facts = factsOfValue(v);
    if (!facts) return false;
    if (sinkInfo.exploit && facts.has('exploit:' + sinkInfo.exploit)) continue;
    const req = requiredClass(db, sinkInfo, targetType);
    if (!req) return false;
    let ok = false;
    for (let k = 0; k < req.length; k++) if (facts.has(req[k])) ok = true;
    if (!ok) return false;
  }
  return sawTainted;
}

module.exports = {
  // tokens
  CHAR_TOKENS, charToken, isContentToken,
  T_WS, T_NUM, T_IDENT_WS, T_PATH_SEG, T_PATH_CANON, T_PATH_ROOT_CLAMPED, T_PATH_REL_SAFE, T_JS_BS_EVEN, T_JS_SQUOT_ESC, T_JS_DQUOT_ESC, J_PREFIX,
  T_ENT, T_ATOM, T_MARKUP, U_PREFIX, U_ASCII, H_PREFIX,
  C_HTML, C_URL, C_NAV, C_ORIGIN, C_CODE, C_CODE_PARAM, C_CSS, C_PATH,
  // URL automaton
  urlStep, urlRun, urlRunAscii, urlPrefixIsAscii, urlStepSet, urlHole, urlTrusted,
  urlFinalSchemeSafe, urlFinalOriginSafe, urlAfterArbitrary,
  // HTML tokenizer
  HTML_DATA, htmlRun, htmlHole, htmlSer, htmlDe, attrClass,
  // construction
  closeAtom, factsFromLiterals, factsFromUrlPrefixStates, factsFromPathPrefix,
  factsFromRegexGuard, factsFromNegatedRegexTest, factsFromNegatedRegexValue, factsFromRegexNode, NAMED_FACTS, NUM_ATOM,
  ENCODE_URI_COMPONENT_SET, ENCODE_URI_SET,
  // values
  factsOfValue, unionFacts, isLabelled,
  // operations
  concatFacts, concatAllFacts, joinFacts, propagate, replaceFacts, backslashEscapeReplaceFacts, replaceCallbackFacts,
  wholeContentFactsOfUntainted, trustedReplaceSummary, textSerializationFacts,
  // untainted strings
  trustedSummary, summaryTokens, mergePositional, leqPositional, htmlTrusted, HTML_UNKNOWN,
  // sinks
  isInertAtSink,
};

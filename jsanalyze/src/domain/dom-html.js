// domain/dom-html.js — Exact finite-set HTML5 tag-name lattice (`domHtml`)
// and shared regular-language concatenation piece extraction.
//
// When a detached DOM node or subtree is populated from HTML string(s) whose
// dynamic parts exclude `<` (and where no literal piece ends mid-open-tag
// `/<[a-z0-9-]*$/i` immediately before a dynamic piece), the set of non-implied
// HTML5 element start tags that HTML5 fragment parsing (§13.2.5 / §13.4) can
// produce is strictly contained in the finite set of lowercase tag names
// appearing in the literal pieces (`/<([a-z][a-z0-9-]*)/gi`).
//
// Lattice structure on `domHtml`:
//   - `EMPTY_DOM_HTML` (`tags = ∅`): provably zero child elements (fresh
//     `createElement` / `createDocumentFragment` / `createTextNode` /
//     `textContent = ...`).
//   - `{ tags: ReadonlySet<string>, key: string }`: finite subset of tag names
//     drawn from the program's finite string literals (no numeric cap needed).
//   - `null` / `undefined` (`TOP`): arbitrary unknown DOM tags.
//   - Ordering: `a <= b` iff `b == null` or `a.tags ⊆ b.tags`.
//   - Join / Widen: `a ∪ b` if both non-null, else `null` (`TOP`).
//
// Pure functions; strictly iterative; zero catch clauses; strictly acyclic.

'use strict';

const { V } = require('./kinds.js');
const { freezeSet } = require('../immutable.js');
const SMT = require('../smt.js');

// Complete set of HTML5 tag names that the HTML5 tree builder (§13.2.6) can
// synthesize without an explicit `<tagName` start tag in the source string:
//   - implied wrappers: html, head, body, tbody, colgroup
//   - end-tag-creates-element quirks: p (`</p>`), br (`</br>`)
//   - tag-name alias quirk: img (`<image>`)
//   - legacy alias: isindex
const HTML5_IMPLIED_OR_ALIAS_TAGS = freezeSet([
  'html', 'head', 'body', 'tbody', 'colgroup', 'p', 'br', 'img', 'isindex',
]);

const EMPTY_DOM_HTML = Object.freeze({
  tags: freezeSet(),
  key: '',
});

function addSanitizedExclusions(sanSet, outSet) {
  if (!sanSet || typeof sanSet[Symbol.iterator] !== 'function') return;
  const isAtom = sanSet.has('atom');
  for (const tok of sanSet) {
    if (typeof tok !== 'string') continue;
    if (tok.length === 4 && tok.charCodeAt(0) === 87 /* 'W' */ &&
        tok.charCodeAt(1) === 58 /* ':' */ && tok.charCodeAt(2) === 33 /* '!' */) {
      const cp = tok.charCodeAt(3);
      if (cp < 0xD800 || cp > 0xDFFF) outSet.add(cp);
    } else if (isAtom && tok.length === 2 && tok.charCodeAt(0) === 33 /* '!' */) {
      const cp = tok.charCodeAt(1);
      if (cp < 0xD800 || cp > 0xDFFF) outSet.add(cp);
    }
  }
}

function excludedCodePointsFromAst(rootNode) {
  const chain = [];
  let cur = rootNode;
  while (cur && typeof cur === 'object' && cur.op && Array.isArray(cur.args) && cur.args.length >= 1) {
    if (cur.op === 'str.replace_all' && cur.args.length === 3) {
      chain.push(cur);
      cur = cur.args[0];
    } else if (cur.op === 'str.substr' || cur.op === 'str.at' ||
        cur.op === 'js.toLowerCase' || cur.op === 'js.toUpperCase') {
      chain.push(cur);
      cur = cur.args[0];
    } else {
      break;
    }
  }
  let excl = new Set();
  for (let i = chain.length - 1; i >= 0; i--) {
    const node = chain[i];
    if (node.op === 'str.replace_all') {
      const from = node.args[1];
      const to = node.args[2];
      if (!to || typeof to.lit !== 'string') {
        excl = new Set();
        continue;
      }
      const repStr = to.lit;
      if (excl.size > 0) {
        const next = new Set();
        for (const cp of excl) {
          if (repStr.indexOf(String.fromCharCode(cp)) === -1) next.add(cp);
        }
        excl = next;
      }
      if (from && typeof from.lit === 'string' && from.lit.length === 1) {
        const fcp = from.lit.charCodeAt(0);
        if ((fcp < 0xD800 || fcp > 0xDFFF) && repStr.indexOf(from.lit) === -1) {
          excl.add(fcp);
        }
      }
    } else if (node.op === 'js.toLowerCase') {
      const next = new Set();
      for (const cp of excl) {
        const ch = String.fromCharCode(cp);
        if (ch.toLowerCase() === ch && ch.toUpperCase() === ch) next.add(cp);
      }
      for (let c = 65; c <= 90; c++) next.add(c);
      excl = next;
    } else if (node.op === 'js.toUpperCase') {
      const next = new Set();
      for (const cp of excl) {
        const ch = String.fromCharCode(cp);
        if (ch.toLowerCase() === ch && ch.toUpperCase() === ch) next.add(cp);
      }
      for (let c = 97; c <= 122; c++) next.add(c);
      excl = next;
    }
  }
  return excl;
}

function normalizePieces(rawPieces) {
  const merged = [];
  for (let i = 0; i < rawPieces.length; i++) {
    const p = rawPieces[i];
    if (!p) continue;
    if (p.kind === 'lit' && p.value.length === 0) continue;
    const prev = merged.length > 0 ? merged[merged.length - 1] : null;
    if (p.kind === 'lit' && prev && prev.kind === 'lit') {
      prev.value += p.value;
    } else if (p.kind === 'sym' && prev && prev.kind === 'sym') {
      const inter = new Set();
      for (const cp of prev.excluded) {
        if (p.excluded.has(cp)) inter.add(cp);
      }
      prev.excluded = inter;
    } else if (p.kind === 'lit') {
      merged.push({ kind: 'lit', value: p.value });
    } else {
      merged.push({ kind: 'sym', excluded: p.excluded });
    }
  }
  for (let i = 0; i < merged.length; i++) {
    if (merged[i].kind === 'sym') {
      merged[i] = Object.freeze({ kind: 'sym', excluded: freezeSet(merged[i].excluded) });
    } else {
      merged[i] = Object.freeze(merged[i]);
    }
  }
  return Object.freeze(merged);
}

function extractConcatPiecesForRefutation(v) {
  if (!v || v.kind !== V.OPAQUE) return null;
  const rawPieces = [];
  let hasInfo = false;
  if (v.formula && v.formula.stringResult && !v.formula.witnessOnly && !v.formula.incompatible) {
    const ast = SMT.astOf(v.formula);
    if (ast) {
      const stk = [ast];
      const leaves = [];
      while (stk.length > 0) {
        const n = stk.pop();
        if (!n) continue;
        if (n.op === 'str.++' && Array.isArray(n.args)) {
          for (let i = n.args.length - 1; i >= 0; i--) stk.push(n.args[i]);
        } else {
          leaves.push(n);
        }
      }
      const singleNode = leaves.length === 1;
      for (let i = 0; i < leaves.length; i++) {
        const leaf = leaves[i];
        if (leaf && typeof leaf.lit === 'string') {
          if (leaf.lit.length > 0) {
            rawPieces.push({ kind: 'lit', value: leaf.lit });
            hasInfo = true;
          }
        } else {
          const excl = excludedCodePointsFromAst(leaf);
          if (singleNode && v.sanitizedFor) addSanitizedExclusions(v.sanitizedFor, excl);
          if (excl.size > 0) hasInfo = true;
          rawPieces.push({ kind: 'sym', excluded: excl });
        }
      }
    }
  }
  if (!hasInfo && (v.strPattern || v.sanitizedFor)) {
    rawPieces.length = 0;
    const pre = (v.strPattern && typeof v.strPattern.prefix === 'string') ? v.strPattern.prefix : '';
    const suf = (v.strPattern && typeof v.strPattern.suffix === 'string') ? v.strPattern.suffix : '';
    const excl = new Set();
    if (v.sanitizedFor) addSanitizedExclusions(v.sanitizedFor, excl);
    if (pre.length > 0 || suf.length > 0 || excl.size > 0) {
      if (pre.length > 0) rawPieces.push({ kind: 'lit', value: pre });
      rawPieces.push({ kind: 'sym', excluded: excl });
      if (suf.length > 0) rawPieces.push({ kind: 'lit', value: suf });
      hasInfo = true;
    }
  }
  if (!hasInfo || rawPieces.length === 0) return null;
  const merged = normalizePieces(rawPieces);
  return merged.length > 0 ? merged : null;
}

function makeDomHtmlFromSet(tagSet) {
  if (!tagSet || tagSet.size === 0) return EMPTY_DOM_HTML;
  const sorted = Array.from(tagSet).sort();
  return Object.freeze({
    tags: freezeSet(sorted),
    key: sorted.join(','),
  });
}

function collectLiteralStartTags(str, outSet) {
  const re = /<([a-z][a-z0-9-]*)/gi;
  let m;
  while ((m = re.exec(str)) !== null) {
    outSet.add(m[1].toLowerCase());
  }
}

function domHtmlFromLiteralTag(tagLower) {
  if (!tagLower || typeof tagLower !== 'string') return null;
  if (tagLower.charCodeAt(0) === 35 /* '#' */) return EMPTY_DOM_HTML;
  const t = tagLower.toLowerCase();
  return Object.freeze({
    tags: freezeSet([t]),
    key: t,
  });
}

function domHtmlFromValue(val) {
  if (!val || val.kind === V.BOTTOM) return EMPTY_DOM_HTML;
  const variants = (val.kind === V.DISJUNCT && Array.isArray(val.variants)) ? val.variants : [val];
  const tags = new Set();
  for (let vi = 0; vi < variants.length; vi++) {
    const v = variants[vi];
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.CONCRETE) {
      const s = v.value === null ? 'null'
        : v.value === undefined ? 'undefined'
        : (typeof v.value === 'string' || typeof v.value === 'number' || typeof v.value === 'boolean')
          ? String(v.value) : null;
      if (s === null) return null;
      if (s.indexOf('<') !== -1) collectLiteralStartTags(s, tags);
      continue;
    }
    if (v.kind === V.INTERVAL) {
      continue;
    }
    if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      if (v.typeName === 'number' || v.typeName === 'boolean') continue;
      if (v.typeName === 'string') {
        for (let oi = 0; oi < v.values.length; oi++) {
          const sv = v.values[oi];
          if (typeof sv !== 'string') return null;
          if (sv.indexOf('<') !== -1) collectLiteralStartTags(sv, tags);
        }
        continue;
      }
      return null;
    }
    if (v.kind === V.OPAQUE) {
      if (v.typeName === 'Number' || v.typeName === 'Boolean' ||
          v.typeName === 'Undefined' || v.typeName === 'Null') {
        continue;
      }
      if (v.strPattern && Array.isArray(v.strPattern.exactParts) &&
          Array.isArray(v.strPattern.exactHoleSyms) &&
          v.strPattern.exactParts.length === v.strPattern.exactHoleSyms.length) {
        const parts = v.strPattern.exactParts;
        const syms = v.strPattern.exactHoleSyms;
        let ok = true;
        let rebuilt = '';
        for (let pi = 0; pi < parts.length; pi++) {
          const part = parts[pi];
          if (typeof part === 'string') {
            if (pi + 1 < parts.length && parts[pi + 1] === null && /<[a-z0-9-]*$/i.test(part)) {
              ok = false;
              break;
            }
            rebuilt += part;
          } else if (part === null && typeof syms[pi] === 'string' && /^d\d+$/.test(syms[pi])) {
            rebuilt += '0';
          } else {
            ok = false;
            break;
          }
        }
        if (ok) {
          if (rebuilt.indexOf('<') !== -1) collectLiteralStartTags(rebuilt, tags);
          continue;
        }
      }
      const pieces = extractConcatPiecesForRefutation(v);
      if (!pieces) return null;
      for (let pi = 0; pi < pieces.length; pi++) {
        const p = pieces[pi];
        if (p.kind === 'sym') {
          if (!p.excluded.has(60 /* '<' */)) return null;
        } else {
          // If a literal piece ends mid-open-tag (`<` or `<scr`) directly before
          // a dynamic piece, the dynamic piece could complete an arbitrary tag name.
          if (pi + 1 < pieces.length && pieces[pi + 1].kind === 'sym' &&
              /<[a-z0-9-]*$/i.test(p.value)) {
            return null;
          }
          if (p.value.indexOf('<') !== -1) collectLiteralStartTags(p.value, tags);
        }
      }
      continue;
    }
    return null;
  }
  return makeDomHtmlFromSet(tags);
}

function mergeDomHtml(ha, hb) {
  if (!ha || !hb) return null;
  if (ha === hb || ha.key === hb.key) return ha;
  if (ha.tags.size === 0) return hb;
  if (hb.tags.size === 0) return ha;
  const merged = new Set(ha.tags);
  for (const t of hb.tags) merged.add(t);
  return makeDomHtmlFromSet(merged);
}

function domHtmlLeq(ha, hb) {
  if (!hb) return true;
  if (!ha) return false;
  if (ha === hb || ha.key === hb.key) return true;
  if (ha.tags.size === 0) return true;
  if (ha.tags.size > hb.tags.size) return false;
  for (const t of ha.tags) {
    if (!hb.tags.has(t)) return false;
  }
  return true;
}

function domHtmlCannotContainTag(dh, tagName) {
  if (!dh || typeof tagName !== 'string') return false;
  const lower = tagName.toLowerCase();
  if (!/^[a-z][a-z0-9-]*$/.test(lower)) return false;
  if (HTML5_IMPLIED_OR_ALIAS_TAGS.has(lower)) return false;
  return !dh.tags.has(lower);
}

// --- Closed-world ASCII whitespace-separated token-set lattice (`domTokens`) ---
// Represents strings of the form `(ws* tok (ws+ tok)* ws*)?` where `ws` is HTML
// Infra §4.5 ASCII whitespace (`[ \t\n\f\r]`) and every non-empty token's
// lowercase form belongs to the finite frozen set `tokens`.
//
// Lattice structure:
//   - `EMPTY_DOM_TOKENS` (`tokens = ∅`): only ASCII whitespace (including `""`).
//   - `{ tokens: ReadonlySet<string>, key: string }`: finite token subset drawn
//     from the program's finite HTML / concrete class-token literals.
//   - `null` / `undefined` (`TOP`): arbitrary string.
const EMPTY_DOM_TOKENS = Object.freeze({
  tokens: freezeSet(),
  key: '',
});

function makeDomTokensFromSet(set) {
  if (!set || set.size === 0) return EMPTY_DOM_TOKENS;
  const sorted = Array.from(set).sort();
  return Object.freeze({
    tokens: freezeSet(sorted),
    key: JSON.stringify(sorted),
  });
}

function domTokensFromString(str) {
  if (typeof str !== 'string' || str.length === 0) return EMPTY_DOM_TOKENS;
  const parts = str.split(/[ \t\n\f\r]+/);
  let out = null;
  for (let i = 0; i < parts.length; i++) {
    const p = parts[i];
    if (!p) continue;
    if (!out) out = new Set();
    out.add(p.toLowerCase());
  }
  return out ? makeDomTokensFromSet(out) : EMPTY_DOM_TOKENS;
}

function mergeDomTokens(ta, tb) {
  if (!ta || !tb) return null;
  if (ta === tb || ta.key === tb.key) return ta;
  if (ta.tokens.size === 0) return tb;
  if (tb.tokens.size === 0) return ta;
  const merged = new Set(ta.tokens);
  for (const t of tb.tokens) merged.add(t);
  return makeDomTokensFromSet(merged);
}

function domTokensLeq(ta, tb) {
  if (!tb) return true;
  if (!ta) return false;
  if (ta === tb || ta.key === tb.key) return true;
  if (ta.tokens.size === 0) return true;
  if (ta.tokens.size > tb.tokens.size) return false;
  for (const t of ta.tokens) {
    if (!tb.tokens.has(t)) return false;
  }
  return true;
}

function domTokensCanContain(dt, token) {
  if (!dt || !dt.tokens || typeof token !== 'string' || token.length === 0) return true;
  if (/[ \t\n\f\r]/.test(token)) return true;
  return dt.tokens.has(token.toLowerCase());
}

// Extract a sound `domTokens` upper bound from any abstract value `val`
// (strictly iterative over `V.DISJUNCT`).
// `nullishMode`:
//   - `true`: `null`/`undefined` map to `EMPTY_DOM_TOKENS` (`Array.prototype.join`).
//   - `'string'`: `null`/`undefined` map to `"null"`/`"undefined"` (`ToString`/`DOMString`).
//   - falsy: `null`/`undefined` return `null` (unknown / TOP).
function domTokensFromValue(val, nullishMode) {
  if (!val || val.kind === V.BOTTOM) return null;
  let merged = null;
  const stack = [val];
  let any = false;
  while (stack.length > 0) {
    const v = stack.pop();
    if (!v || v.kind === V.BOTTOM) continue;
    if (v.kind === V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) stack.push(v.variants[i]);
      continue;
    }
    any = true;
    let dt = null;
    if (v.kind === V.OPAQUE) {
      if (v.domTokens) dt = v.domTokens;
      else return null;
    } else if (v.kind === V.CONCRETE) {
      if (v.value === null || v.value === undefined) {
        if (nullishMode === true) dt = EMPTY_DOM_TOKENS;
        else if (nullishMode === 'string') dt = domTokensFromString(v.value === null ? 'null' : 'undefined');
        else return null;
      } else if (typeof v.value === 'string' || typeof v.value === 'number' ||
          typeof v.value === 'boolean' || typeof v.value === 'bigint') {
        dt = domTokensFromString(String(v.value));
      } else {
        return null;
      }
    } else if (v.kind === V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      for (let i = 0; i < v.values.length; i++) {
        const x = v.values[i];
        let xdt = null;
        if (x === null || x === undefined) {
          if (nullishMode === true) xdt = EMPTY_DOM_TOKENS;
          else if (nullishMode === 'string') xdt = domTokensFromString(x === null ? 'null' : 'undefined');
          else return null;
        } else if (typeof x === 'string' || typeof x === 'number' ||
            typeof x === 'boolean' || typeof x === 'bigint') {
          xdt = domTokensFromString(String(x));
        } else {
          return null;
        }
        dt = dt ? mergeDomTokens(dt, xdt) : xdt;
      }
    } else {
      return null;
    }
    merged = merged ? mergeDomTokens(merged, dt) : dt;
  }
  return any ? merged : null;
}

module.exports = {
  EMPTY_DOM_HTML,
  HTML5_IMPLIED_OR_ALIAS_TAGS,
  extractConcatPiecesForRefutation,
  domHtmlFromLiteralTag,
  domHtmlFromValue,
  mergeDomHtml,
  domHtmlLeq,
  domHtmlCannotContainTag,
  EMPTY_DOM_TOKENS,
  makeDomTokensFromSet,
  domTokensFromString,
  domTokensFromValue,
  mergeDomTokens,
  domTokensLeq,
  domTokensCanContain,
};

// transfer/selectors.js — CSS selector TypeDB resolver, capture-group regex
// parser, concrete RegExp constructor helper, and Blob MIME classifier.
// Pure module with zero dependency on transfer.js. Catch-free & iterative.

'use strict';

const D = require('../domain.js');
const RX = require('../regex.js');
const TF = require('../taint-facts.js');

// W3C Selectors Level 4, HTML Living Standard, and CSS Pseudo-Elements Level 4
// standard pseudo-classes and pseudo-elements (lowercase). Vendor-prefixed
// names (`-*`) are also accepted so browser feature probes remain sound.
const STANDARD_PSEUDO_CLASSES = D.freezeSet([
  // Linguistic / location
  'any-link', 'link', 'visited', 'local-link', 'target', 'target-within',
  'scope', 'current', 'past', 'future',
  // User action
  'hover', 'active', 'focus', 'focus-visible', 'focus-within',
  // Tree-structural
  'root', 'empty', 'first-child', 'last-child', 'only-child',
  'first-of-type', 'last-of-type', 'only-of-type',
  // Input / form / HTML Living Standard / Shadow DOM / Display
  'enabled', 'disabled', 'read-only', 'read-write', 'placeholder-shown',
  'autofill', 'default', 'checked', 'indeterminate', 'blank',
  'valid', 'invalid', 'in-range', 'out-of-range', 'required', 'optional',
  'user-valid', 'user-invalid', 'open', 'closed', 'popover-open', 'modal',
  'fullscreen', 'picture-in-picture', 'defined', 'has-slotted', 'host',
  'heading', 'target-current', 'interest-source', 'interest-target',
  'active-view-transition',
  // Resource / media state
  'playing', 'paused', 'seeking', 'buffering', 'stalled', 'muted', 'volume-locked',
  // Legacy CSS2 single-colon pseudo-elements (Selectors Level 4 §14)
  'before', 'after', 'first-line', 'first-letter',
]);

const STANDARD_FUNC_PSEUDO_CLASSES = D.freezeSet([
  'is', 'where', 'not', 'has', 'lang', 'dir',
  'nth-child', 'nth-last-child', 'nth-of-type', 'nth-last-of-type',
  'nth-col', 'nth-last-col', 'host', 'host-context', 'state',
  'heading', 'active-view-transition-type',
]);

const STANDARD_PSEUDO_ELEMENTS = D.freezeSet([
  'before', 'after', 'first-line', 'first-letter',
  'selection', 'target-text', 'spelling-error', 'grammar-error',
  'marker', 'placeholder', 'backdrop', 'file-selector-button',
  'cue', 'cue-region', 'details-content', 'checkmark', 'picker-icon',
  'scroll-marker', 'scroll-marker-group', 'column', 'view-transition',
]);

const STANDARD_FUNC_PSEUDO_ELEMENTS = D.freezeSet([
  'part', 'slotted', 'highlight', 'cue', 'cue-region', 'picker',
  'scroll-button', 'view-transition-group', 'view-transition-image-pair',
  'view-transition-old', 'view-transition-new',
]);

function createSelectors(deps) {
  const { dbType, unwrapPromiseValue } = deps;

  // Summarise a linear capture-group regex (e.g. `/user=([a-z0-9_]+)&bio=(.+)/`,
  // `/[?&]q=([^&]+)/`, `/(?<role>admin|guest):(?<msg>.+)/`) as alternating
  // literal / noncap / capture segments, from the AST produced by the
  // engine's regex front end (src/regex.js). Returns `null` conservatively
  // for anything that is not a top-level sequence of simple pieces
  // (top-level alternation, lookaround, backreferences, nested or
  // quantified capture groups, patterns the front end does not parse).
  //
  // Each capture segment carries `facts`: the sanitizer facts every
  // string the group can match satisfies (src/taint-facts.js).
  function parseSimpleCaptureRegex(pattern, flags) {
    if (typeof pattern !== 'string' || pattern.length === 0) return null;
    flags = typeof flags === 'string' ? flags : '';
    const parsed = RX.parseRegex(pattern, flags);
    if (!parsed.ok || parsed.groupCount === 0) return null;
    const fl = parsed.flags;
    if (parsed.ast.type === 'alt') return null;
    const items = parsed.ast.type === 'seq' ? parsed.ast.items.slice()
      : (parsed.ast.type === 'empty' ? [] : [parsed.ast]);
    let anchoredStart = false;
    let anchoredEnd = false;
    if (!fl.m && items.length > 0 && items[0].type === 'assert' && items[0].kind === 'start') {
      anchoredStart = true;
      items.shift();
    }
    if (!fl.m && items.length > 0 && items[items.length - 1].type === 'assert' &&
        items[items.length - 1].kind === 'end') {
      anchoredEnd = true;
      items.pop();
    }

    // A representative character of a set.
    const sampleCharOf = (set) => {
      if (set === null) return 'a';
      const candidates = ['a', 'x', '1', '_', 'z', ' '];
      for (let c = 0; c < candidates.length; c++) {
        if (RX.csHas(set, candidates[c].charCodeAt(0))) return candidates[c];
      }
      for (let code = 33; code <= 126; code++) {
        if (RX.csHas(set, code)) return String.fromCharCode(code);
      }
      return set.length > 0 ? String.fromCodePoint(set[0][0]) : null;
    };

    // A short string in the language of a capture-free sub-pattern, or
    // null. Explicit stack: each frame evaluates one node into `out`.
    const sampleOf = (root) => {
      const results = new Map();
      const stack = [{ node: root, visited: false }];
      while (stack.length > 0) {
        const top = stack[stack.length - 1];
        const cur = top.node;
        if (!top.visited) {
          top.visited = true;
          if (cur.type === 'seq') for (const it of cur.items) stack.push({ node: it, visited: false });
          else if (cur.type === 'alt') for (const it of cur.alts) stack.push({ node: it, visited: false });
          else if (cur.type === 'group' || cur.type === 'quant') stack.push({ node: cur.body, visited: false });
          continue;
        }
        stack.pop();
        let r = null;
        switch (cur.type) {
          case 'empty': r = ''; break;
          case 'char': r = String.fromCodePoint(cur.cp); break;
          case 'class': r = sampleCharOf(RX.atomSet(cur, fl)); break;
          case 'assert': r = cur.kind === 'nwordb' ? null : ''; break;
          case 'group': r = cur.capture ? null : results.get(cur.body); break;
          case 'quant': {
            const b = results.get(cur.body);
            r = cur.min === 0 ? '' : (b === null || b === undefined ? null : b.repeat(cur.min));
            break;
          }
          case 'seq': {
            r = '';
            for (const it of cur.items) {
              const b = results.get(it);
              if (b === null || b === undefined) { r = null; break; }
              r += b;
            }
            break;
          }
          case 'alt': {
            // `(?:^|&)`: at the start of input the empty alternative holds.
            for (const it of cur.alts) {
              if (it.type === 'assert' && it.kind === 'start') { r = ''; break; }
            }
            if (r === null) {
              for (const it of cur.alts) {
                const b = results.get(it);
                if (b !== null && b !== undefined) { r = b; break; }
              }
            }
            break;
          }
          default: r = null; break;      // look / backref
        }
        results.set(cur, r);
      }
      const res = results.get(root);
      return res === undefined ? null : res;
    };

    const isLiteralish = (node) => {
      const stack = [node];
      while (stack.length > 0) {
        const cur = stack.pop();
        if (cur.type === 'class') {
          const s = RX.atomSet(cur, { i: false });
          if (s === null || RX.csSize(s) !== 1) return false;
        } else if (cur.type === 'seq') { for (const it of cur.items) stack.push(it); }
        else if (cur.type === 'alt') { for (const it of cur.alts) stack.push(it); }
        else if (cur.type === 'group' || cur.type === 'quant') stack.push(cur.body);
        else if (cur.type !== 'char' && cur.type !== 'empty') return false;
      }
      return true;
    };

    // Analyze the body of a capturing group.
    const analyzeCaptureBody = (body) => {
      if (RX.containsKind(body, { group: 1, look: 1, backref: 1, assert: 1 })) {
        // Nested groups are only tolerated when non-capturing.
        const stack = [body];
        while (stack.length > 0) {
          const cur = stack.pop();
          if (cur.type === 'look' || cur.type === 'backref' || cur.type === 'assert') return null;
          if (cur.type === 'group' && cur.capture) return null;
          if (cur.type === 'seq') for (const it of cur.items) stack.push(it);
          else if (cur.type === 'alt') for (const it of cur.alts) stack.push(it);
          else if (cur.type === 'group' || cur.type === 'quant') stack.push(cur.body);
        }
      }
      const facts = TF.factsFromRegexNode(body, fl);
      // Finite literal language `(admin|guest)`.
      if (isLiteralish(body) && !fl.i) {
        const lits = RX.enumerateLanguage(body, RX.REGEX_FINITE_LANGUAGE_LIMIT);
        if (lits && lits.length >= 1) {
          return {
            minLen: 0, maxLen: null, forbidChars: [],
            defaultSample: lits[0], allowedLits: lits, facts,
          };
        }
      }
      // Single atom + optional quantifier.
      let node = body;
      while (node.type === 'group') node = node.body;
      let minLen = 1;
      let maxLen = 1;
      if (node.type === 'quant') {
        minLen = node.min;
        maxLen = node.max === Infinity ? null : node.max;
        node = node.body;
        while (node.type === 'group') node = node.body;
      }
      if (node.type !== 'char' && node.type !== 'class') return null;
      const set = RX.atomSet(node, fl);
      const sampleChar = sampleCharOf(set);
      if (sampleChar === null) return null;
      // Characters the capture can never contain, when that set is small
      // enough to state as SMT `not contains` guards for PoC synthesis.
      const forbidChars = [];
      if (set !== null) {
        const excluded = RX.csNegate(set);
        if (RX.csSize(excluded) <= RX.REGEX_FINITE_LANGUAGE_LIMIT) {
          for (let i = 0; i < excluded.length; i++) {
            for (let cp = excluded[i][0]; cp <= excluded[i][1]; cp++) forbidChars.push(String.fromCodePoint(cp));
          }
        }
      }
      return {
        minLen, maxLen, forbidChars,
        defaultSample: maxLen === 0 ? '' : sampleChar.repeat(Math.max(1, minLen)),
        allowedLits: null, facts,
      };
    };

    const segments = [];
    const pushLit = (s) => {
      if (!s) return;
      if (segments.length > 0 && segments[segments.length - 1].kind === 'lit') {
        segments[segments.length - 1].value += s;
      } else {
        segments.push({ kind: 'lit', value: s });
      }
    };
    let capCount = 0;
    for (let i = 0; i < items.length; i++) {
      const it = items[i];
      if (it.type === 'char') { pushLit(String.fromCodePoint(it.cp)); continue; }
      if (it.type === 'assert') {
        if (it.kind === 'wordb') continue;
        return null;
      }
      if (it.type === 'group' && it.capture) {
        const spec = analyzeCaptureBody(it.body);
        if (!spec) return null;
        capCount++;
        segments.push({
          kind: 'cap',
          index: it.index,
          name: it.name || null,
          minLen: spec.minLen,
          maxLen: spec.maxLen,
          forbidChars: spec.forbidChars,
          defaultSample: spec.defaultSample,
          allowedLits: spec.allowedLits,
          facts: spec.facts,
        });
        continue;
      }
      if (it.type === 'look' || it.type === 'backref') return null;
      // Anything else must be capture-free.
      if (RX.containsKind(it, { backref: 1, look: 1 })) return null;
      if (RX.captureGroups(it).length > 0) return null;
      const sample = sampleOf(it);
      if (sample === null) return null;
      segments.push({ kind: 'noncap', sample });
    }
    if (capCount === 0 || capCount !== parsed.groupCount) return null;
    return { segments, captureCount: capCount, anchoredStart, anchoredEnd, pattern, flags };
  }

  function classifyBlobMime(rawMime) {
    const base = String(rawMime || '').split(';')[0].trim().toLowerCase();
    if (!base) return 'unknown';
    if (base === 'text/html') {
      return 'html';
    }
    if (base === 'application/xhtml+xml' || base === 'image/svg+xml' ||
        base === 'text/xml' || base === 'application/xml') {
      return 'svg-xml';
    }
    if (base === 'text/javascript' || base === 'application/javascript' ||
        base === 'application/x-javascript' || base === 'text/ecmascript' ||
        base === 'application/ecmascript') {
      return 'script';
    }
    // Per Fetch/HTML spec ("should response to request be blocked due to its MIME type"),
    // `audio/*`, `video/*`, raster `image/*`, and `text/csv` are blocked even
    // for `<script src>` (`font/*` is NOT blocked for script destinations).
    if (base === 'text/csv' ||
        base === 'image/png' || base === 'image/jpeg' || base === 'image/gif' ||
        base === 'image/webp' || base === 'image/bmp' || base === 'image/x-icon' ||
        base === 'image/avif' ||
        base.startsWith('audio/') || base.startsWith('video/')) {
      return 'inert-all';
    }
    // Navigating to / embedding `text/plain`, `application/json`, `application/octet-stream`,
    // `text/markdown`, `text/tab-separated-values`, `application/zip` does not execute JS,
    // but `<script src="blob:...">` DOES execute them (blob URLs have no `nosniff` header).
    if (base === 'text/plain' || base === 'text/tab-separated-values' ||
        base === 'text/markdown' || base === 'application/json' ||
        (base.startsWith('application/') && base.endsWith('+json')) ||
        base === 'application/octet-stream' || base === 'application/zip') {
      return 'inert-non-script';
    }
    return 'unknown';
  }

  function isDefiniteRegExpSyntaxError(patStr, flagStr) {
    if (!RX.parseFlags(flagStr)) return true;
    const parsed = RX.parseRegex(patStr, flagStr);
    if (parsed.ok) return false;
    const err = parsed.error || '';
    if (err.startsWith('unsupported') || err === 'quantifier too large') return false;
    if (err === 'nothing to repeat' && flagStr.indexOf('u') === -1 && flagStr.indexOf('v') === -1 &&
        (patStr.indexOf('(?=') !== -1 || patStr.indexOf('(?!') !== -1)) {
      return false;
    }
    return true;
  }

  function buildConcreteRegExpValue(patArg, flagsArg, loc, state) {
    const p = unwrapPromiseValue(patArg);
    const f = flagsArg !== undefined ? unwrapPromiseValue(flagsArg) : null;
    let patStr = null;
    let flagStr = '';
    if (!p || (p.kind === D.V.CONCRETE && p.value === undefined)) {
      patStr = '(?:)';
    } else if (p.kind === D.V.CONCRETE && typeof p.value === 'string') {
      patStr = p.value;
    } else if (p.kind === D.V.CONCRETE && p.value) {
      if (p.value instanceof RegExp) {
        patStr = p.value.source;
        flagStr = p.value.flags;
      } else if (typeof p.value.pattern === 'string') {
        patStr = p.value.pattern;
        flagStr = typeof p.value.flags === 'string' ? p.value.flags : '';
      }
    } else if (p.kind === D.V.OBJECT && p.objId && state && state.heap) {
      const pc = D.overlayGet(state.heap, p.objId);
      if (pc && pc.kind === 'RegExp') {
        const rv = D.cellMeta(pc, 'regexVal');
        if (rv && rv.kind === D.V.CONCRETE && rv.value && typeof rv.value === 'object') {
          const src = RX.regexSourceOf(rv.value);
          if (src) {
            patStr = src.pattern;
            flagStr = src.flags;
          }
        }
      }
    }
    if (patStr === null) return null;
    if (f && !(f.kind === D.V.CONCRETE && f.value === undefined)) {
      if (f.kind !== D.V.CONCRETE || typeof f.value !== 'string') return null;
      flagStr = f.value;
    }
    if (isDefiniteRegExpSyntaxError(patStr, flagStr)) return null;
    const labels = f ? D.unionLabels(p, f) : (p ? p.labels : D.EMPTY_LABELS);
    return D.concrete(Object.freeze({ pattern: patStr, flags: flagStr }), 'RegExp', loc, labels);
  }

  // Split a CSS selector list on top-level commas (outside brackets,
  // parentheses, and quoted attribute values).
  function splitTopLevelSelectorList(sel) {
    const parts = [];
    let start = 0;
    let paren = 0;
    let bracket = 0;
    let quote = null;
    for (let i = 0; i < sel.length; i++) {
      const ch = sel[i];
      if (quote) {
        if (ch === '\\') { i++; continue; }
        if (ch === quote) quote = null;
        continue;
      }
      if (ch === '\'' || ch === '"') { quote = ch; continue; }
      if (ch === '[') { bracket++; continue; }
      if (ch === ']' && bracket > 0) { bracket--; continue; }
      if (ch === '(') { paren++; continue; }
      if (ch === ')' && paren > 0) { paren--; continue; }
      if (ch === ',' && paren === 0 && bracket === 0) {
        parts.push(sel.slice(start, i).trim());
        start = i + 1;
      }
    }
    parts.push(sel.slice(start).trim());
    return parts;
  }

  // Extract the rightmost compound selector of a single complex
  // selector (everything after the last top-level combinator:
  // whitespace, '>', '+', or '~').
  function rightmostCompoundSelector(branch) {
    let lastBreak = -1;
    let paren = 0;
    let bracket = 0;
    let quote = null;
    for (let i = 0; i < branch.length; i++) {
      const ch = branch[i];
      if (quote) {
        if (ch === '\\') { i++; continue; }
        if (ch === quote) quote = null;
        continue;
      }
      if (ch === '\'' || ch === '"') { quote = ch; continue; }
      if (ch === '[') { bracket++; continue; }
      if (ch === ']' && bracket > 0) { bracket--; continue; }
      if (ch === '(') { paren++; continue; }
      if (ch === ')' && paren > 0) { paren--; continue; }
      if (paren === 0 && bracket === 0 &&
          (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r' ||
           ch === '>' || ch === '+' || ch === '~')) {
        lastBreak = i;
      }
    }
    return branch.slice(lastBreak + 1).trim();
  }

  // Look up a CSS tag selector across both HTML (`db.tagMap`) and namespaced
  // SVG/XML elements (`Document.createElementNS.returnType.map`), since CSS
  // type selectors match elements across namespaces (e.g. `svg use`, `svg image`).
  function lookupSelectorTagType(db, tag) {
    if (!db || !tag) return null;
    if (db.tagMap && Object.prototype.hasOwnProperty.call(db.tagMap, tag)) {
      return db.tagMap[tag];
    }
    const ceNS = db.types && db.types.Document && db.types.Document.methods &&
      db.types.Document.methods.createElementNS;
    const nsMap = ceNS && ceNS.returnType && ceNS.returnType.map;
    if (nsMap && Object.prototype.hasOwnProperty.call(nsMap, tag)) {
      return nsMap[tag];
    }
    return null;
  }

  // Resolve a static CSS selector string to the TypeDB element type
  function resolveDomIndexTagSet(db, tagSet) {
    if (!db || !db.tagMap || !tagSet || tagSet.size === 0) return [];
    const types = [];
    const seen = new Set();
    for (const tag of tagSet) {
      const mapped = lookupSelectorTagType(db, tag);
      const t = (mapped && dbType(db, mapped)) ? mapped : 'HTMLElement';
      if (!seen.has(t)) {
        seen.add(t);
        types.push(t);
      }
    }
    return types;
  }

  function intersectTagSets(sets) {
    if (!sets || sets.length === 0) return null;
    let cur = new Set(sets[0]);
    for (let i = 1; i < sets.length; i++) {
      const next = new Set();
      for (const t of cur) {
        if (sets[i].has(t)) next.add(t);
      }
      cur = next;
    }
    return cur;
  }

  // Resolve a CSS selector to the concrete DOM element TypeDB type
  // names it can match (e.g. "a.btn" -> ["HTMLAnchorElement"],
  // "#main > iframe.embed" -> ["HTMLIFrameElement"],
  // "a, iframe" -> ["HTMLAnchorElement", "HTMLIFrameElement"]).
  // When no explicit tag is written in a compound selector (e.g.
  // "#preview", ".sandbox", "[name='login']"), consults the project's
  // `htmlDomIndex` extracted from `.html` files. Returns an empty array
  // when the selector gives no narrower type than generic HTMLElement.
  function resolveSelectorElementTypes(db, selector, htmlDomIndex) {
    if (!db || !db.tagMap || typeof selector !== 'string') return [];
    const queue = splitTopLevelSelectorList(selector);
    const visited = new Set();
    const specific = [];
    const seenTypes = new Set();
    let hasGeneric = false;
    for (let qi = 0; qi < queue.length; qi++) {
      const raw = queue[qi];
      if (!raw || visited.has(raw)) continue;
      visited.add(raw);
      const compound = rightmostCompoundSelector(raw);
      if (!compound) continue;
      // Unwrap top-level `:is(...)` / `:where(...)` compound selectors.
      const isWhere = /^:(?:is|where)\(([\s\S]+)\)$/.exec(compound);
      if (isWhere && isWhere[1].length < raw.length) {
        const innerParts = splitTopLevelSelectorList(isWhere[1]);
        for (const ip of innerParts) {
          if (ip && !visited.has(ip)) queue.push(ip);
        }
        continue;
      }
      // Optional XML namespace prefix (`svg|a`, `*|a`) followed by tag.
      const m = /^(?:(?:[a-zA-Z0-9_-]+|\*)?\|)?([a-zA-Z][a-zA-Z0-9-]*)/.exec(compound);
      if (m) {
        const mapped = lookupSelectorTagType(db, m[1].toLowerCase());
        if (mapped && dbType(db, mapped)) {
          if (!seenTypes.has(mapped)) {
            seenTypes.add(mapped);
            specific.push(mapped);
          }
          continue;
        }
      }
      // Cross-file HTML DOM schema resolution for tagless selectors
      // (`#id`, `.class`, `[name="..."]`).
      if (htmlDomIndex) {
        const candidateSets = [];
        const idMatches = compound.match(/#([a-zA-Z0-9_-]+)/g);
        if (idMatches) {
          for (const tok of idMatches) {
            const ts = htmlDomIndex.byId && htmlDomIndex.byId.get(tok.slice(1));
            if (ts && ts.size > 0) candidateSets.push(ts);
          }
        }
        const clsMatches = compound.match(/\.([a-zA-Z0-9_-]+)/g);
        if (clsMatches) {
          for (const tok of clsMatches) {
            const ts = htmlDomIndex.byClass && htmlDomIndex.byClass.get(tok.slice(1));
            if (ts && ts.size > 0) candidateSets.push(ts);
          }
        }
        const nameAttr = /\[\s*name\s*=\s*(?:"([^"]+)"|'([^']+)'|([^\s\]]+))\s*\]/i.exec(compound);
        if (nameAttr) {
          const nv = nameAttr[1] || nameAttr[2] || nameAttr[3];
          const ts = nv && htmlDomIndex.byName && htmlDomIndex.byName.get(nv);
          if (ts && ts.size > 0) candidateSets.push(ts);
        }
        if (candidateSets.length > 0) {
          const intersected = intersectTagSets(candidateSets);
          const resolved = resolveDomIndexTagSet(db, intersected);
          const hasConcrete = resolved.some(t => t !== 'HTMLElement');
          if (hasConcrete) {
            for (const t of resolved) {
              if (!seenTypes.has(t)) {
                seenTypes.add(t);
                specific.push(t);
              }
            }
            continue;
          }
        }
      }
      hasGeneric = true;
    }
    if (specific.length === 0) return [];
    if (hasGeneric && !seenTypes.has('HTMLElement') && dbType(db, 'HTMLElement')) {
      specific.push('HTMLElement');
    }
    return specific;
  }

  // CSS Syntax Level 3 §4.3.7: unescape a CSS identifier (`ng\:app` -> `ng:app`,
  // `\3a ` -> `:`). Returns null on invalid / unterminated escape sequences.
  function unescapeCssIdent(raw) {
    if (typeof raw !== 'string' || raw.length === 0) return null;
    let out = '';
    for (let i = 0; i < raw.length; i++) {
      const ch = raw[i];
      if (ch !== '\\') {
        out += ch;
        continue;
      }
      if (i + 1 >= raw.length) return null;
      const next = raw[i + 1];
      if (next === '\n' || next === '\r' || next === '\f') return null;
      if (/[0-9a-fA-F]/.test(next)) {
        let j = i + 1;
        while (j < raw.length && j < i + 7 && /[0-9a-fA-F]/.test(raw[j])) j++;
        const cp = parseInt(raw.slice(i + 1, j), 16);
        if (cp === 0 || cp > 0x10ffff || (cp >= 0xd800 && cp <= 0xdfff)) {
          out += '\ufffd';
        } else {
          out += String.fromCodePoint(cp);
        }
        if (j < raw.length && (raw[j] === ' ' || raw[j] === '\t' || raw[j] === '\n' || raw[j] === '\r' || raw[j] === '\f')) {
          if (raw[j] === '\r' && raw[j + 1] === '\n') j += 2;
          else j++;
        }
        i = j - 1;
      } else {
        out += next;
        i++;
      }
    }
    return out.length > 0 ? out : null;
  }

  // Extract top-level required attribute, class, and ID predicates from every
  // comma-separated selector branch in `selector` (strictly outside `(...)`
  // functional pseudo-classes like `:not(...)` / `:is(...)` / `:where(...)`).
  //
  // Any matched element in a document MUST satisfy at least one branch, and to
  // satisfy a branch EVERY top-level `[attr]`, `.class`, or `#id` appearing
  // anywhere in that complex selector (on the subject or an ancestor/sibling)
  // must exist on some element in the document. Returns `null` conservatively
  // if the selector is empty/malformed or if ANY comma-branch has zero
  // extracted top-level predicates.
  function extractRequiredTopLevelSelectorPredicates(selector) {
    if (typeof selector !== 'string') return null;
    const trimmed = selector.trim();
    if (!trimmed) return null;
    const branches = splitTopLevelSelectorList(trimmed);
    if (branches.length === 0) return null;
    const result = [];
    for (let bi = 0; bi < branches.length; bi++) {
      const br = branches[bi];
      if (!br) return null;
      const attrs = [];
      const attrPreds = [];
      const classes = [];
      const ids = [];
      let paren = 0;
      let quote = null;
      let malformed = false;
      for (let i = 0; i < br.length; i++) {
        const ch = br[i];
        if (quote) {
          if (ch === '\\') { i++; continue; }
          if (ch === quote) quote = null;
          continue;
        }
        if (ch === '\'' || ch === '"') { quote = ch; continue; }
        if (ch === '\\') { i++; continue; }
        if (ch === '(') { paren++; continue; }
        if (ch === ')') {
          if (paren === 0) { malformed = true; break; }
          paren--;
          continue;
        }
        if (paren > 0) continue;
        if (ch === '[') {
          // Find matching unquoted `]` while extracting the leading attr name
          // and optional Selectors Level 4 §6.3 matcher (`op`, `value`, `flag`).
          let j = i + 1;
          while (j < br.length && (br[j] === ' ' || br[j] === '\t' || br[j] === '\n' || br[j] === '\r' || br[j] === '\f')) j++;
          const nameStart = j;
          let hasNamespace = false;
          while (j < br.length) {
            const c2 = br[j];
            if (c2 === '\\') { j += 2; continue; }
            if (c2 === ']' || c2 === '=' || c2 === '~' || c2 === '^' || c2 === '$' || c2 === '*' ||
                c2 === ' ' || c2 === '\t' || c2 === '\n' || c2 === '\r' || c2 === '\f') {
              break;
            }
            if (c2 === '|') {
              // `|=` is dash-match operator; `<ns>|<name>` is a namespace prefix.
              if (br[j + 1] === '=') break;
              hasNamespace = true;
              break;
            }
            j++;
          }
          const rawAttrName = br.slice(nameStart, j);
          // Advance to matching `]`, respecting quotes/escapes.
          let endBracket = j;
          let bQuote = null;
          while (endBracket < br.length) {
            const c2 = br[endBracket];
            if (bQuote) {
              if (c2 === '\\') { endBracket += 2; continue; }
              if (c2 === bQuote) bQuote = null;
              endBracket++;
              continue;
            }
            if (c2 === '\'' || c2 === '"') { bQuote = c2; endBracket++; continue; }
            if (c2 === '\\') { endBracket += 2; continue; }
            if (c2 === ']') break;
            endBracket++;
          }
          if (endBracket >= br.length || br[endBracket] !== ']') { malformed = true; break; }
          if (!hasNamespace && rawAttrName.length > 0) {
            const unesc = unescapeCssIdent(rawAttrName);
            if (unesc) {
              const attrLower = unesc.toLowerCase();
              attrs.push(attrLower);
              // Parse optional `[attr op val flag]` strictly inside `[j .. endBracket)`.
              let p = j;
              while (p < endBracket && (br[p] === ' ' || br[p] === '\t' || br[p] === '\n' || br[p] === '\r' || br[p] === '\f')) p++;
              if (p < endBracket) {
                let op = null;
                if (br[p] === '=') {
                  op = '=';
                  p++;
                } else if ((br[p] === '~' || br[p] === '|' || br[p] === '^' || br[p] === '$' || br[p] === '*') &&
                    p + 1 < endBracket && br[p + 1] === '=') {
                  op = br.slice(p, p + 2);
                  p += 2;
                }
                if (op) {
                  while (p < endBracket && (br[p] === ' ' || br[p] === '\t' || br[p] === '\n' || br[p] === '\r' || br[p] === '\f')) p++;
                  let parsedVal = null;
                  if (p < endBracket && (br[p] === '"' || br[p] === '\'')) {
                    const qch = br[p++];
                    const vStart = p;
                    let closed = false;
                    while (p < endBracket) {
                      if (br[p] === '\\') { p += 2; continue; }
                      if (br[p] === qch) { closed = true; break; }
                      p++;
                    }
                    if (closed) {
                      const rawInner = br.slice(vStart, p);
                      p++;
                      parsedVal = rawInner.length === 0 ? '' : unescapeCssIdent(rawInner);
                    }
                  } else if (p < endBracket) {
                    const vStart = p;
                    while (p < endBracket && br[p] !== ' ' && br[p] !== '\t' && br[p] !== '\n' && br[p] !== '\r' && br[p] !== '\f') {
                      if (br[p] === '\\') { p += 2; continue; }
                      p++;
                    }
                    const rawVal = br.slice(vStart, p);
                    if (rawVal.length > 0) parsedVal = unescapeCssIdent(rawVal);
                  }
                  if (parsedVal !== null) {
                    while (p < endBracket && (br[p] === ' ' || br[p] === '\t' || br[p] === '\n' || br[p] === '\r' || br[p] === '\f')) p++;
                    let flag = null;
                    if (p < endBracket && (br[p] === 'i' || br[p] === 'I' || br[p] === 's' || br[p] === 'S')) {
                      flag = br[p].toLowerCase();
                      p++;
                      while (p < endBracket && (br[p] === ' ' || br[p] === '\t' || br[p] === '\n' || br[p] === '\r' || br[p] === '\f')) p++;
                    }
                    if (p === endBracket) {
                      attrPreds.push({ name: attrLower, op, value: parsedVal, flag });
                    }
                  }
                }
              }
            }
          }
          i = endBracket;
          continue;
        }
        if (ch === '.' || ch === '#') {
          let j = i + 1;
          while (j < br.length) {
            const c2 = br[j];
            if (c2 === '\\') { j += 2; continue; }
            if (/[a-zA-Z0-9_\-\u0080-\uffff]/.test(c2)) { j++; continue; }
            break;
          }
          const rawIdent = br.slice(i + 1, j);
          if (rawIdent.length > 0) {
            const unesc = unescapeCssIdent(rawIdent);
            if (unesc) {
              if (ch === '.') classes.push(unesc.toLowerCase());
              else ids.push(unesc.toLowerCase());
            }
          }
          i = j - 1;
          continue;
        }
      }
      if (malformed || paren !== 0 || quote !== null) return null;
      if (attrs.length === 0 && classes.length === 0 && ids.length === 0) return null;
      result.push({ attrs, attrPreds, classes, ids });
    }
    return result;
  }

  // WHATWG DOM §1.3 / W3C CSS Syntax Level 3 / Selectors Level 4 §3
  // ("parse a selector"): returns `true` iff `selector` is syntactically
  // valid as a `<selector-list>` so DOM selector APIs (`querySelector`,
  // `querySelectorAll`, `closest`, `matches`, `webkitMatchesSelector`,
  // `msMatchesSelector`) can accurately raise `DOMException("SyntaxError")`
  // on invalid selectors (including legacy selector-engine feature probes).
  // Strictly iterative and catch-free. Conservative on standard & vendor-
  // prefixed extensions (never rejects valid selectors).
  function isValidCssSelectorList(selector) {
    if (typeof selector !== 'string') return false;

    const isCssWs = (ch) =>
      ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r' || ch === '\f';
    const isIdentStartCode = (code) =>
      (code >= 65 && code <= 90) || (code >= 97 && code <= 122) || code === 95 || code >= 128;
    const isIdentCode = (code) =>
      isIdentStartCode(code) || (code >= 48 && code <= 57) || code === 45;
    const isHexCode = (code) =>
      (code >= 48 && code <= 57) || (code >= 65 && code <= 70) || (code >= 97 && code <= 102);

    const skipWsAndComments = (s, pos) => {
      let sawWs = false;
      while (pos < s.length) {
        if (isCssWs(s[pos])) {
          sawWs = true;
          pos++;
          continue;
        }
        if (s[pos] === '/' && s[pos + 1] === '*') {
          const end = s.indexOf('*/', pos + 2);
          pos = end === -1 ? s.length : end + 2;
          continue;
        }
        break;
      }
      return { pos, sawWs };
    };

    const consumeEscape = (s, pos) => {
      if (pos + 1 >= s.length) return -1;
      const next = s[pos + 1];
      if (next === '\n' || next === '\r' || next === '\f') return -1;
      if (isHexCode(s.charCodeAt(pos + 1))) {
        let j = pos + 1;
        while (j < s.length && j < pos + 7 && isHexCode(s.charCodeAt(j))) j++;
        if (j < s.length && isCssWs(s[j])) {
          if (s[j] === '\r' && s[j + 1] === '\n') j += 2;
          else j++;
        }
        return j;
      }
      return pos + 2;
    };

    // CSS Syntax Level 3 §4.3.10 ("would start an ident sequence").
    const canStartIdent = (s, pos) => {
      if (pos >= s.length) return false;
      const ch = s[pos];
      if (ch === '\\') return consumeEscape(s, pos) !== -1;
      if (ch === '-') {
        if (pos + 1 >= s.length) return false;
        const n = s[pos + 1];
        if (n === '-') return true;
        if (n === '\\') return consumeEscape(s, pos + 1) !== -1;
        return isIdentStartCode(s.charCodeAt(pos + 1));
      }
      return isIdentStartCode(s.charCodeAt(pos));
    };

    const consumeIdent = (s, pos) => {
      if (!canStartIdent(s, pos)) return -1;
      let j = pos;
      if (s[j] === '-') j++;
      while (j < s.length) {
        if (s[j] === '\\') {
          const nextJ = consumeEscape(s, j);
          if (nextJ === -1) return -1;
          j = nextJ;
          continue;
        }
        if (isIdentCode(s.charCodeAt(j))) { j++; continue; }
        break;
      }
      return j > pos ? j : -1;
    };

    const consumeString = (s, pos) => {
      const q = s[pos];
      if (q !== '"' && q !== '\'') return -1;
      let j = pos + 1;
      while (j < s.length) {
        const ch = s[j];
        if (ch === q) return j + 1;
        if (ch === '\n' || ch === '\r' || ch === '\f') return -1;
        if (ch === '\\') {
          if (j + 1 >= s.length) return -1;
          const n = s[j + 1];
          if (n === '\r' && s[j + 2] === '\n') { j += 3; continue; }
          if (n === '\n' || n === '\r' || n === '\f') { j += 2; continue; }
          const nextJ = consumeEscape(s, j);
          if (nextJ === -1) return -1;
          j = nextJ;
          continue;
        }
        j++;
      }
      return -1;
    };

    // Strip CSS comments outside string literals (for An+B microsyntax checks).
    const stripComments = (s) => {
      let out = '';
      let j = 0;
      while (j < s.length) {
        const ch = s[j];
        if (ch === '"' || ch === '\'') {
          const end = consumeString(s, j);
          if (end === -1) return null;
          out += s.slice(j, end);
          j = end;
          continue;
        }
        if (ch === '\\') {
          const end = consumeEscape(s, j);
          if (end === -1) return null;
          out += s.slice(j, end);
          j = end;
          continue;
        }
        if (ch === '/' && s[j + 1] === '*') {
          const end = s.indexOf('*/', j + 2);
          j = end === -1 ? s.length : end + 2;
          continue;
        }
        out += ch;
        j++;
      }
      return out;
    };

    // Match a balanced `(...)` starting at `s[openPos] === '('`, respecting
    // quotes, escapes, comments, and nested brackets/parens.
    const findMatchingParen = (s, openPos) => {
      let parenNest = 1;
      let j = openPos + 1;
      while (j < s.length && parenNest > 0) {
        const ch = s[j];
        if (ch === '"' || ch === '\'') {
          const end = consumeString(s, j);
          if (end === -1) return -1;
          j = end;
          continue;
        }
        if (ch === '\\') {
          const end = consumeEscape(s, j);
          if (end === -1) return -1;
          j = end;
          continue;
        }
        if (ch === '/' && s[j + 1] === '*') {
          const end = s.indexOf('*/', j + 2);
          j = end === -1 ? s.length : end + 2;
          continue;
        }
        if (ch === '(') parenNest++;
        else if (ch === ')') {
          parenNest--;
          if (parenNest === 0) return j;
        }
        j++;
      }
      return -1;
    };

    const isValidAnPlusB = (raw) => {
      const t = raw.trim().toLowerCase();
      if (!t) return false;
      if (t === 'odd' || t === 'even') return true;
      if (/^[+-]?[0-9]+$/.test(t)) return true;
      return /^[+-]?[0-9]*n(?:\s*[+-]\s*[0-9]+)?$/.test(t);
    };

    const work = [{ src: selector, allowRelative: false }];
    while (work.length > 0) {
      const item = work.pop();
      const s = item.src;
      const allowRelative = item.allowRelative;
      let pos = skipWsAndComments(s, 0).pos;
      if (pos >= s.length) return false;

      // Loop over comma-separated complex selectors in `s`.
      while (true) {
        pos = skipWsAndComments(s, pos).pos;
        if (pos >= s.length || s[pos] === ',') return false;

        // Relative selector lists (`:has(> .a, + .b)`) may start with `>`, `+`, or `~`.
        if (allowRelative && (s[pos] === '>' || s[pos] === '+' || s[pos] === '~')) {
          pos = skipWsAndComments(s, pos + 1).pos;
          if (pos >= s.length || s[pos] === ',') return false;
        }

        // Loop over compound selectors in this complex selector.
        while (true) {
          let simpleCount = 0;

          // Optional `<type-selector>` (only valid at the start of a compound selector).
          if (!(s[pos] === '|' && s[pos + 1] === '|')) {
            if (s[pos] === '*') {
              if (s[pos + 1] === '|') {
                pos += 2;
                if (s[pos] === '*') {
                  pos++;
                } else {
                  const idEnd = consumeIdent(s, pos);
                  if (idEnd === -1) return false;
                  pos = idEnd;
                }
              } else {
                pos++;
              }
              simpleCount++;
            } else if (s[pos] === '|') {
              pos++;
              if (s[pos] === '*') {
                pos++;
              } else {
                const idEnd = consumeIdent(s, pos);
                if (idEnd === -1) return false;
                pos = idEnd;
              }
              simpleCount++;
            } else if (canStartIdent(s, pos)) {
              const idEnd = consumeIdent(s, pos);
              if (idEnd === -1) return false;
              pos = idEnd;
              if (s[pos] === '|' && s[pos + 1] !== '|') {
                pos++;
                if (s[pos] === '*') {
                  pos++;
                } else {
                  const tagEnd = consumeIdent(s, pos);
                  if (tagEnd === -1) return false;
                  pos = tagEnd;
                }
              }
              simpleCount++;
            }
          }

          // Zero or more `<subclass-selector>`, `&`, or `<pseudo-element-selector>`.
          while (pos < s.length) {
            const ch = s[pos];
            if (ch === '&') {
              pos++;
              simpleCount++;
              continue;
            }
            if (ch === '#' || ch === '.') {
              const idEnd = consumeIdent(s, pos + 1);
              if (idEnd === -1) return false;
              pos = idEnd;
              simpleCount++;
              continue;
            }
            if (ch === '[') {
              pos = skipWsAndComments(s, pos + 1).pos;
              if (pos >= s.length) return false;
              // Optional namespace prefix + required attribute name.
              if (s[pos] === '*') {
                if (s[pos + 1] !== '|') return false;
                const aEnd = consumeIdent(s, pos + 2);
                if (aEnd === -1) return false;
                pos = aEnd;
              } else if (s[pos] === '|') {
                if (s[pos + 1] === '=') return false;
                const aEnd = consumeIdent(s, pos + 1);
                if (aEnd === -1) return false;
                pos = aEnd;
              } else {
                const aEnd = consumeIdent(s, pos);
                if (aEnd === -1) return false;
                pos = aEnd;
                if (s[pos] === '|' && s[pos + 1] !== '=') {
                  const aEnd2 = consumeIdent(s, pos + 1);
                  if (aEnd2 === -1) return false;
                  pos = aEnd2;
                }
              }
              pos = skipWsAndComments(s, pos).pos;
              if (pos >= s.length) return false;
              if (s[pos] === ']') {
                pos++;
                simpleCount++;
                continue;
              }
              // Selectors Level 4 §6.3 attribute matchers: `=`, `~=`, `|=`, `^=`, `$=`, `*=`.
              const mc = s[pos];
              if (mc === '=') {
                pos++;
              } else if ((mc === '~' || mc === '|' || mc === '^' || mc === '$' || mc === '*') &&
                  s[pos + 1] === '=') {
                pos += 2;
              } else {
                return false;
              }
              pos = skipWsAndComments(s, pos).pos;
              if (pos >= s.length) return false;
              if (s[pos] === '"' || s[pos] === '\'') {
                const strEnd = consumeString(s, pos);
                if (strEnd === -1) return false;
                pos = strEnd;
              } else {
                const valEnd = consumeIdent(s, pos);
                if (valEnd === -1) return false;
                pos = valEnd;
              }
              pos = skipWsAndComments(s, pos).pos;
              // Optional case-sensitivity flag (`i`, `I`, `s`, `S`).
              if (pos < s.length && (s[pos] === 'i' || s[pos] === 'I' || s[pos] === 's' || s[pos] === 'S')) {
                const afterFlag = pos + 1;
                if (afterFlag < s.length && (isCssWs(s[afterFlag]) || s[afterFlag] === ']' ||
                    (s[afterFlag] === '/' && s[afterFlag + 1] === '*'))) {
                  pos = skipWsAndComments(s, afterFlag).pos;
                }
              }
              if (pos >= s.length || s[pos] !== ']') return false;
              pos++;
              simpleCount++;
              continue;
            }
            if (ch === ':') {
              let isDouble = false;
              pos++;
              if (s[pos] === ':') {
                isDouble = true;
                pos++;
                if (s[pos] === ':') return false;
              }
              const nameStart = pos;
              const nameEnd = consumeIdent(s, pos);
              if (nameEnd === -1) return false;
              const unescName = unescapeCssIdent(s.slice(nameStart, nameEnd));
              if (!unescName) return false;
              const name = unescName.toLowerCase();
              pos = nameEnd;
              const isVendor = name.startsWith('-');
              if (s[pos] === '(') {
                const closeParen = findMatchingParen(s, pos);
                if (closeParen === -1) return false;
                const argRaw = s.slice(pos + 1, closeParen);
                pos = closeParen + 1;
                if (isDouble) {
                  if (!isVendor && !STANDARD_FUNC_PSEUDO_ELEMENTS.has(name)) return false;
                  if (name === 'slotted') {
                    work.push({ src: argRaw, allowRelative: false });
                  } else if (!isVendor && skipWsAndComments(argRaw, 0).pos >= argRaw.length) {
                    return false;
                  }
                } else {
                  if (!isVendor && !STANDARD_FUNC_PSEUDO_CLASSES.has(name)) return false;
                  if (name === 'is' || name === 'where') {
                    // Selectors Level 4 §4.2/§4.3 forgiving selector lists:
                    // unknown/invalid inner selectors are dropped without throwing.
                  } else if (name === 'not' || name === 'host' || name === 'host-context') {
                    work.push({ src: argRaw, allowRelative: false });
                  } else if (name === 'has') {
                    work.push({ src: argRaw, allowRelative: true });
                  } else if (name === 'nth-child' || name === 'nth-last-child' ||
                      name === 'nth-of-type' || name === 'nth-last-of-type' ||
                      name === 'nth-col' || name === 'nth-last-col') {
                    const stripped = stripComments(argRaw);
                    if (stripped === null) return false;
                    const allowOf = name === 'nth-child' || name === 'nth-last-child';
                    const ofMatch = allowOf
                      ? /^([\s\S]*?)\s+of(?=[\s.#[:*&|]|$)([\s\S]*)$/i.exec(stripped)
                      : null;
                    if (ofMatch) {
                      if (!isValidAnPlusB(ofMatch[1])) return false;
                      work.push({ src: ofMatch[2], allowRelative: false });
                    } else if (!isValidAnPlusB(stripped)) {
                      return false;
                    }
                  } else if (!isVendor && skipWsAndComments(argRaw, 0).pos >= argRaw.length) {
                    return false;
                  }
                }
              } else {
                if (isDouble) {
                  if (!isVendor && !STANDARD_PSEUDO_ELEMENTS.has(name)) return false;
                } else {
                  if (!isVendor && !STANDARD_PSEUDO_CLASSES.has(name)) return false;
                }
              }
              simpleCount++;
              continue;
            }
            break;
          }

          if (simpleCount === 0) return false;

          const wsRes = skipWsAndComments(s, pos);
          pos = wsRes.pos;
          if (pos >= s.length) break;
          if (s[pos] === ',') break;
          if (s[pos] === '>' || s[pos] === '+' || s[pos] === '~') {
            pos = skipWsAndComments(s, pos + 1).pos;
            if (pos >= s.length || s[pos] === ',') return false;
            continue;
          }
          if (s[pos] === '|' && s[pos + 1] === '|') {
            pos = skipWsAndComments(s, pos + 2).pos;
            if (pos >= s.length || s[pos] === ',') return false;
            continue;
          }
          if (wsRes.sawWs) continue;
          return false;
        }

        if (pos >= s.length) break;
        if (s[pos] === ',') {
          pos++;
          continue;
        }
        return false;
      }
    }
    return true;
  }

  return {
    parseSimpleCaptureRegex,
    classifyBlobMime,
    buildConcreteRegExpValue,
    splitTopLevelSelectorList,
    rightmostCompoundSelector,
    resolveDomIndexTagSet,
    intersectTagSets,
    resolveSelectorElementTypes,
    extractRequiredTopLevelSelectorPredicates,
    isValidCssSelectorList,
  };
}

module.exports = { createSelectors };

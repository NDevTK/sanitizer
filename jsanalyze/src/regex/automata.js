// regex/automata.js — RegExp AST semantic queries, NFA transducer, and ReDoS cost profile.
//
// Strictly iterative (explicit stacks), catch-free.

'use strict';

const {
  csUnion,
  csNegate,
  csHas,
  csIsEmpty,
  csSize,
  csIntersects,
  csCaseClose,
} = require('./charset.js');
const { mkSeq, pushChildren } = require('./parser.js');

// Effective set of code points a `char` / `class` node can match under
// the given flags (case-insensitivity closed before negation).
function atomSet(node, flags) {
  const unicode = !!(flags && (flags.u || flags.v));
  const ignoreCase = !!(flags && flags.i);
  if (node.type === 'char') {
    let set = [[node.cp, node.cp]];
    if (ignoreCase) set = csCaseClose(set, unicode);
    return set;
  }
  if (node.type !== 'class') return null;
  if (node.set === null) return null;
  let set;
  if (node.negBases && node.negBases.length > 0) {
    // Character class containing negated escapes (`\W`, `\D`, `\S`): close
    // positive items and each negated escape's base BEFORE applying inner
    // negation, then apply outer class negation last.
    set = ignoreCase ? csCaseClose(node.posSet, unicode) : node.posSet;
    for (let k = 0; k < node.negBases.length; k++) {
      const base = ignoreCase ? csCaseClose(node.negBases[k], unicode) : node.negBases[k];
      set = csUnion(set, csNegate(base));
    }
  } else {
    set = node.set;
    if (ignoreCase && !node.dot) set = csCaseClose(set, unicode);
  }
  if (node.negated) set = csNegate(set);
  return set;
}

// --- Structural queries --------------------------------------------------

// Strip the leading `^` of a sequence-like node when the node is
// guaranteed to begin with a start-of-input assertion; likewise the
// trailing `$`. Returns { start, end, body } where `body` is the node
// with those assertions removed, or reports start/end = false.
//
// With the `m` flag `^` / `$` also match at line breaks, so they never
// anchor the whole input and are reported as not anchored.
function splitAnchors(node, flags) {
  const multiline = !!(flags && flags.m);
  let items = node.type === 'seq' ? node.items.slice() : (node.type === 'empty' ? [] : [node]);
  let start = false;
  let end = false;
  if (!multiline) {
    while (items.length > 0 && items[0].type === 'assert' && items[0].kind === 'start') {
      start = true;
      items.shift();
    }
    while (items.length > 0 && items[items.length - 1].type === 'assert' &&
           items[items.length - 1].kind === 'end') {
      end = true;
      items.pop();
    }
  }
  return { start, end, body: mkSeq(items) };
}

// Decompose a pattern into its top-level alternatives, looking through
// groups that span an entire alternative (`^(?:a|b)$`, `(^a$)`), and
// report for each whether it is anchored at the start / end of input.
// A group whose alternatives disagree on anchoring is split into one
// entry per alternative only when the group is the whole alternative.
function topAlternatives(ast, flags) {
  const out = [];
  const stack = [{ node: ast, start: false, end: false }];
  while (stack.length > 0) {
    const cur = stack.pop();
    const node = cur.node;
    if (node.type === 'alt') {
      for (let k = node.alts.length - 1; k >= 0; k--) {
        stack.push({ node: node.alts[k], start: cur.start, end: cur.end });
      }
      continue;
    }
    const sp = splitAnchors(node, flags);
    const start = cur.start || sp.start;
    const end = cur.end || sp.end;
    const body = sp.body;
    // A group that is the entire remaining body: look inside it.
    if (body.type === 'group' && (sp.start || sp.end || containsAnchor(body.body))) {
      stack.push({ node: body.body, start, end });
      continue;
    }
    out.push({ start, end, body });
  }
  return out;
}

function containsAnchor(node) {
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur.type === 'assert' && (cur.kind === 'start' || cur.kind === 'end')) return true;
    pushChildren(cur, stack);
  }
  return false;
}

// True iff the subtree contains any node kind in `kinds` (string, Set, or object map).
function containsKind(node, kinds) {
  if (!node || !kinds) return false;
  const isStr = typeof kinds === 'string';
  const isSet = !isStr && kinds instanceof Set;
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (isStr ? cur.type === kinds : (isSet ? kinds.has(cur.type) : !!kinds[cur.type])) {
      return true;
    }
    pushChildren(cur, stack);
  }
  return false;
}

// Alphabet: a superset of the code points that can occur in ANY string
// matched by `node` (the consumed text). Lookarounds and word-boundary
// assertions consume nothing and are ignored; a backreference repeats
// text matched by its group, which is inside the same alphabet as long
// as the group is inside `node` — when it is not, the alphabet is
// unknown. Returns a CharSet or null (unknown).
function alphabet(node, flags) {
  let acc = [];
  const groupsInside = new Set();
  const backrefs = [];
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur.type === 'char' || cur.type === 'class') {
      const s = atomSet(cur, flags);
      if (s === null) return null;
      acc = csUnion(acc, s);
      continue;
    }
    if (cur.type === 'look') continue;
    if (cur.type === 'backref') { backrefs.push(cur.index); continue; }
    if (cur.type === 'group' && cur.capture) groupsInside.add(cur.index);
    pushChildren(cur, stack);
  }
  for (let k = 0; k < backrefs.length; k++) {
    if (!groupsInside.has(backrefs[k])) return null;
  }
  return acc;
}

// Minimum / maximum match length in code points ({min, max}, max may be
// Infinity). Backreferences are [0, Infinity]; lookarounds are [0, 0].
function lengthRange(node) {
  // Post-order evaluation with an explicit stack.
  const results = new Map();
  const stack = [{ node, visited: false }];
  while (stack.length > 0) {
    const top = stack[stack.length - 1];
    const cur = top.node;
    if (!top.visited) {
      top.visited = true;
      if (cur.type !== 'look') {
        const kids = [];
        pushChildren(cur, kids);
        for (let k = 0; k < kids.length; k++) stack.push({ node: kids[k], visited: false });
      }
      continue;
    }
    stack.pop();
    let r;
    switch (cur.type) {
      case 'char':
      case 'class': r = { min: 1, max: 1 }; break;
      case 'empty':
      case 'assert':
      case 'look': r = { min: 0, max: 0 }; break;
      case 'backref': r = { min: 0, max: Infinity }; break;
      case 'group': r = results.get(cur.body); break;
      case 'quant': {
        const b = results.get(cur.body);
        r = {
          min: b.min * cur.min,
          max: (b.max === 0 || cur.max === 0) ? 0 : b.max * cur.max,
        };
        break;
      }
      case 'seq': {
        let mn = 0, mx = 0;
        for (let k = 0; k < cur.items.length; k++) {
          const b = results.get(cur.items[k]);
          mn += b.min; mx += b.max;
        }
        r = { min: mn, max: mx };
        break;
      }
      case 'alt': {
        let mn = Infinity, mx = 0;
        for (let k = 0; k < cur.alts.length; k++) {
          const b = results.get(cur.alts[k]);
          if (b.min < mn) mn = b.min;
          if (b.max > mx) mx = b.max;
        }
        r = { min: mn, max: mx };
        break;
      }
      default: r = { min: 0, max: Infinity }; break;
    }
    results.set(cur, r);
  }
  return results.get(node);
}

// Sound under-approximation of the code points guaranteed to be replaced by
// ECMA-262 §22.2.5.8 `RegExp.prototype[Symbol.replace]` when executed with
// the global (`g`) flag and WITHOUT sticky (`y`):
//
//   1. Every match of the entire regex must consume at least 1 character
//      (`lengthRange(ast).min >= 1`), so `AdvanceStringIndex` can never jump
//      past a character via a zero-width match (e.g. `'<x'.replace(/^|</g, '')`
//      matches `""` at index 0 and skips `'<'`, leaving `'<x'`).
//   2. Any unanchored top-level alternative that is a single `char` / `class`
//      (or a quantifier with `min === 1` over one, through `group` / `alt`)
//      must match at any index `i` not already consumed by an earlier match,
//      so every code point in its `atomSet` is guaranteed to be consumed and
//      replaced.
//   3. Under `/u` or `/v`, UTF-16 surrogates (`0xD800..0xDFFF`) inside a
//      surrogate pair are matched as a single astral code point rather than
//      individually, so surrogates are excluded from the guaranteed set.
function globalRemovedCharSet(ast, flags) {
  if (!ast || (flags && flags.y)) return null;
  const lr = lengthRange(ast);
  if (!lr || lr.min < 1) return null;
  let acc = [];
  const stack = [ast];
  while (stack.length > 0) {
    let cur = stack.pop();
    while (cur && (cur.type === 'group' || (cur.type === 'seq' && cur.items.length === 1))) {
      cur = cur.type === 'group' ? cur.body : cur.items[0];
    }
    if (!cur) continue;
    if (cur.type === 'alt') {
      for (let k = cur.alts.length - 1; k >= 0; k--) stack.push(cur.alts[k]);
      continue;
    }
    if (cur.type === 'quant') {
      if (cur.min === 1 && cur.body) stack.push(cur.body);
      continue;
    }
    if (cur.type === 'char' || cur.type === 'class') {
      const s = atomSet(cur, flags);
      if (s !== null) acc = csUnion(acc, s);
    }
  }
  if (acc.length === 0) return null;
  if (flags && (flags.u || flags.v)) {
    const nonSurr = [];
    for (let k = 0; k < acc.length; k++) {
      const lo = acc[k][0], hi = acc[k][1];
      if (hi < 0xD800 || lo > 0xDFFF) {
        nonSurr.push([lo, hi]);
      } else {
        if (lo < 0xD800) nonSurr.push([lo, 0xD7FF]);
        if (hi > 0xDFFF) nonSurr.push([0xE000, hi]);
      }
    }
    if (nonSurr.length === 0) return null;
    acc = nonSurr;
  }
  return acc;
}

// Number of distinct strings in the language of `node` when it is a
// finite language built only from characters, single-member classes,
// sequences, alternation, groups and bounded quantifiers — an upper
// bound computed arithmetically WITHOUT enumerating. Returns Infinity
// when the language is infinite or uses constructs whose language this
// module does not enumerate (multi-member classes are counted by size).
function finiteLanguageBound(node, flags) {
  const fl = flags || null;
  const results = new Map();
  const stack = [{ node, visited: false }];
  while (stack.length > 0) {
    const top = stack[stack.length - 1];
    const cur = top.node;
    if (!top.visited) {
      top.visited = true;
      const kids = [];
      if (cur.type !== 'look') pushChildren(cur, kids);
      for (let k = 0; k < kids.length; k++) stack.push({ node: kids[k], visited: false });
      continue;
    }
    stack.pop();
    let r;
    switch (cur.type) {
      case 'empty': r = 1; break;
      case 'char':
      case 'class': {
        r = csSize(atomSet(cur, fl));
        break;
      }
      case 'group': r = results.get(cur.body); break;
      case 'seq': {
        r = 1;
        for (let k = 0; k < cur.items.length; k++) r *= results.get(cur.items[k]);
        break;
      }
      case 'alt': {
        r = 0;
        for (let k = 0; k < cur.alts.length; k++) r += results.get(cur.alts[k]);
        break;
      }
      case 'quant': {
        const b = results.get(cur.body);
        if (cur.max === Infinity) { r = (b === 1 && lengthRange(cur.body).max === 0) ? 1 : Infinity; break; }
        // Sum of b^k for k in [min, max].
        r = 0;
        for (let k = cur.min; k <= cur.max; k++) {
          r += Math.pow(b, k);
          if (!Number.isFinite(r)) break;
        }
        break;
      }
      default: r = Infinity; break;      // assert / look / backref
    }
    if (Number.isNaN(r)) r = Infinity;
    results.set(cur, r);
  }
  return results.get(node);
}

// Enumerate the exact finite language of `node` under optional `flags`
// (defaulting to null for raw pattern text). The caller must have checked
// `finiteLanguageBound(node, flags) <= limit` first; this function re-checks
// while building and returns null if `limit` is exceeded or the pattern is
// not enumerable.
function enumerateLanguage(node, limit, flags) {
  const fl = flags || null;
  if (finiteLanguageBound(node, fl) > limit) return null;
  const results = new Map();
  const stack = [{ node, visited: false }];
  while (stack.length > 0) {
    const top = stack[stack.length - 1];
    const cur = top.node;
    if (!top.visited) {
      top.visited = true;
      const kids = [];
      pushChildren(cur, kids);
      for (let k = 0; k < kids.length; k++) stack.push({ node: kids[k], visited: false });
      continue;
    }
    stack.pop();
    let r;
    switch (cur.type) {
      case 'empty': r = ['']; break;
      case 'char':
      case 'class': {
        const set = atomSet(cur, fl);
        if (set === null || csSize(set) > limit) return null;
        r = [];
        for (let a = 0; a < set.length; a++) {
          for (let cp = set[a][0]; cp <= set[a][1]; cp++) r.push(String.fromCodePoint(cp));
        }
        break;
      }
      case 'group': r = results.get(cur.body); break;
      case 'seq': {
        r = [''];
        for (let k = 0; k < cur.items.length; k++) {
          const b = results.get(cur.items[k]);
          const next = [];
          for (let x = 0; x < r.length; x++) for (let y = 0; y < b.length; y++) next.push(r[x] + b[y]);
          if (next.length > limit) return null;
          r = next;
        }
        break;
      }
      case 'alt': {
        r = [];
        for (let k = 0; k < cur.alts.length; k++) {
          const b = results.get(cur.alts[k]);
          for (let y = 0; y < b.length; y++) r.push(b[y]);
          if (r.length > limit) return null;
        }
        break;
      }
      case 'quant': {
        const b = results.get(cur.body);
        if (cur.max === Infinity) {
          if (b.length === 1 && b[0] === '') { r = ['']; break; }
          return null;
        }
        r = [];
        let pow = [''];
        for (let k = 0; k <= cur.max; k++) {
          if (k >= cur.min) {
            for (let y = 0; y < pow.length; y++) r.push(pow[y]);
            if (r.length > limit) return null;
          }
          if (k === cur.max) break;
          const next = [];
          for (let x = 0; x < pow.length; x++) for (let y = 0; y < b.length; y++) next.push(pow[x] + b[y]);
          if (next.length > limit) return null;
          pow = next;
        }
        break;
      }
      default: return null;
    }
    results.set(cur, r);
  }
  const res = results.get(node);
  if (!res) return null;
  // Deduplicate, preserving order.
  const seen = new Set();
  const out = [];
  for (let k = 0; k < res.length; k++) {
    if (!seen.has(res[k])) { seen.add(res[k]); out.push(res[k]); }
  }
  return out;
}

// --- Thompson NFA + abstract transducer runs -----------------------------
//
// The NFA over-approximates the pattern's language: assertions and
// lookarounds are epsilon moves, a backreference is "any text", and a
// counted quantifier {n,m} with m > 1 is a loop (body+ when n >= 1,
// body* when n = 0). Every analysis built on it must therefore be an
// OVER-approximation analysis ("which abstract states can a match end
// in"), which is the sound direction for guard facts.
function buildNfa(node, flags) {
  const eps = [];        // state -> number[]
  const trans = [];      // state -> Array<{ set, to }>
  const newState = () => { eps.push([]); trans.push([]); return eps.length - 1; };
  // Iterative construction: each work item builds `node` between
  // `from` and `to`.
  const start = newState();
  const accept = newState();
  const work = [{ node, from: start, to: accept }];
  while (work.length > 0) {
    const w = work.pop();
    const cur = w.node;
    switch (cur.type) {
      case 'empty':
      case 'assert':
      case 'look':
        eps[w.from].push(w.to);
        break;
      case 'char':
      case 'class':
        trans[w.from].push({ set: atomSet(cur, flags), to: w.to });
        break;
      case 'backref': {
        const mid = newState();
        eps[w.from].push(mid);
        trans[mid].push({ set: null, to: mid });
        eps[mid].push(w.to);
        break;
      }
      case 'group':
        work.push({ node: cur.body, from: w.from, to: w.to });
        break;
      case 'seq': {
        let prev = w.from;
        for (let k = 0; k < cur.items.length; k++) {
          const next = k === cur.items.length - 1 ? w.to : newState();
          work.push({ node: cur.items[k], from: prev, to: next });
          prev = next;
        }
        break;
      }
      case 'alt':
        for (let k = 0; k < cur.alts.length; k++) {
          work.push({ node: cur.alts[k], from: w.from, to: w.to });
        }
        break;
      case 'quant': {
        if (cur.max === 0) { eps[w.from].push(w.to); break; }
        const a = newState();
        const b = newState();
        eps[w.from].push(a);
        eps[b].push(w.to);
        work.push({ node: cur.body, from: a, to: b });
        if (cur.min === 0) eps[w.from].push(w.to);
        if (cur.max > 1) eps[b].push(a);
        break;
      }
      default:
        eps[w.from].push(w.to);
        break;
    }
  }
  return { start, accept, eps, trans };
}

// Run an abstract character transducer over the NFA.
//
//   step(absState, charSet) -> Iterable<absState>
//
// `charSet` is the set of code points one NFA edge can consume (null =
// unknown / any). Abstract states must be strings (or otherwise usable
// as Set members by value). Returns the Set of abstract states reachable
// at the NFA accept state, starting from each of `initial` at the NFA
// start state. Terminates because the product NFA-state x abstract-state
// space is finite for a finite-state `step`.
function runTransducer(nfa, initial, step) {
  const seen = new Set();
  const out = new Set();
  const work = [];
  const push = (q, s) => {
    const key = q + '\u0000' + s;
    if (seen.has(key)) return;
    seen.add(key);
    work.push([q, s]);
  };
  for (const s of initial) push(nfa.start, s);
  while (work.length > 0) {
    const item = work.pop();
    const q = item[0];
    const s = item[1];
    if (q === nfa.accept) out.add(s);
    const e = nfa.eps[q];
    for (let k = 0; k < e.length; k++) push(e[k], s);
    const t = nfa.trans[q];
    for (let k = 0; k < t.length; k++) {
      const nexts = step(s, t[k].set);
      for (const ns of nexts) push(t[k].to, ns);
    }
  }
  return out;
}

// Sound over-approximation: returns true iff `str` is accepted by the
// assertion-relaxed Thompson NFA `nfa = buildNfa(node, flags)`.
// Because `buildNfa` replaces assertions/lookarounds with epsilon moves,
// backreferences with wildcard loops, and `{n,m}` with loops, returning
// `false` proves no match of `node` in any subject string can equal `str`.
// Runs in O(|str| * |NFA|) worst-case time (zero ReDoS risk).
function nfaMayAccept(nfa, str, flags) {
  if (!nfa || typeof str !== 'string') return true;
  const n = nfa.eps.length;
  const epsClose = (seed) => {
    const vis = new Uint8Array(n);
    const stack = [];
    for (let i = 0; i < seed.length; i++) {
      const q = seed[i];
      if (!vis[q]) { vis[q] = 1; stack.push(q); }
    }
    const out = [];
    while (stack.length > 0) {
      const q = stack.pop();
      out.push(q);
      const e = nfa.eps[q];
      for (let k = 0; k < e.length; k++) {
        const nxt = e[k];
        if (!vis[nxt]) { vis[nxt] = 1; stack.push(nxt); }
      }
    }
    return out;
  };
  const unicode = !!(flags && (flags.u || flags.v));
  let cur = epsClose([nfa.start]);
  if (unicode) {
    for (const ch of str) {
      if (cur.length === 0) return false;
      const cp = ch.codePointAt(0);
      const nextSeed = [];
      for (let i = 0; i < cur.length; i++) {
        const t = nfa.trans[cur[i]];
        for (let k = 0; k < t.length; k++) {
          if (t[k].set === null || csHas(t[k].set, cp)) nextSeed.push(t[k].to);
        }
      }
      cur = epsClose(nextSeed);
    }
  } else {
    for (let pos = 0; pos < str.length; pos++) {
      if (cur.length === 0) return false;
      const cp = str.charCodeAt(pos);
      const nextSeed = [];
      for (let i = 0; i < cur.length; i++) {
        const t = nfa.trans[cur[i]];
        for (let k = 0; k < t.length; k++) {
          if (t[k].set === null || csHas(t[k].set, cp)) nextSeed.push(t[k].to);
        }
      }
      cur = epsClose(nextSeed);
    }
  }
  for (let i = 0; i < cur.length; i++) {
    if (cur[i] === nfa.accept) return true;
  }
  return false;
}

// --- Guard summary -------------------------------------------------------
//
// What does a successful `re.test(s)` / `s.match(re)` / `re.exec(s)` /
// `s.search(re) !== -1` say about the WHOLE subject string?
//
//   wholeString  every top-level alternative is anchored at both ends
//                (and the regex is not multiline), so the subject as a
//                whole is in the pattern's language. `alphabet` is then a
//                superset of the subject's characters.
//   startAnchored every alternative is anchored at the start: the
//                subject has a prefix in the language of `prefixBody`.
//
// A sticky or global regex resumes at `lastIndex`; the caller must only
// use this summary when lastIndex is known to be 0 (see `isStateful`).
function guardSummary(parsed) {
  const alts = topAlternatives(parsed.ast, parsed.flags);
  let whole = alts.length > 0;
  let startAnchored = alts.length > 0;
  for (let k = 0; k < alts.length; k++) {
    if (!alts[k].start) { whole = false; startAnchored = false; }
    if (!alts[k].end) whole = false;
  }
  const bodies = alts.map(a => a.body);
  const body = bodies.length === 1 ? bodies[0] : { type: 'alt', alts: bodies };
  // Anchors that remain inside a body (`^a$|b`, `a^b`) are assertions
  // that can only restrict the language further; the body's alphabet and
  // NFA over-approximate it, which is the sound direction.
  return {
    alternatives: alts,
    wholeString: whole,
    startAnchored,
    body,
    alphabet: whole ? alphabet(body, parsed.flags) : null,
  };
}

function isStateful(flags) {
  return !!(flags && (flags.g || flags.y));
}

// --- Capture groups ------------------------------------------------------

// Collect every capturing group node, indexed by group number.
function captureGroups(ast) {
  const out = [];
  const stack = [ast];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (cur.type === 'group' && cur.capture) out[cur.index] = cur;
    pushChildren(cur, stack);
  }
  return out;
}

// --- Native-evaluation safety (ReDoS gate) --------------------------------
//
// A backtracking matcher is only run on a program-supplied regex when the
// pattern is structurally free of super-linear blowup sources:
//
//   * no backreferences (NP-hard matching);
//   * every repetition that can iterate more than once (`*`, `+`, `{n,}`,
//     `{n,m}` with m > 1) has a body with NO inner repetition and NO
//     optional part, and its alternatives — if any — start with pairwise
//     disjoint character sets and have fixed length. Such a body is
//     deterministic: one way to match each iteration, so `(a+)+`,
//     `(a|aa)+`, `(.*a){20}`, `(\w+\s?)*`, `(x+x+)+` are all rejected;
//   * lookarounds contain no repetition and no nested lookaround.
//
// What remains is polynomial. A backtracking search explores at most
//
//     branchFactor * n^costDegree
//
// alternatives, where
//   * `branchFactor` multiplies the arity of every alternation and 2 for
//     every optional (`x?`) — the written-out choice points (this is what
//     bounds `a?a?a?…aaa`);
//   * `costDegree` counts the repetitions that can be backtracked INTO
//     (a repetition with something after it that may fail), plus one for
//     an unanchored, non-sticky search (one attempt per start offset). A
//     repetition at the very end of the pattern (`\s+`, `[^a-z]*`) never
//     re-tries and does not count.
// Callers compare `estimatedSteps(profile, subjectLength)` against
// NATIVE_REGEX_STEP_BUDGET.
function executionProfile(parsed) {
  const ast = parsed.ast;
  const flags = parsed.flags;
  let loops = 0;
  let branchFactor = 1;
  // Explicit-stack walk carrying "inside a repeating body" / "inside a
  // lookaround" / "nothing follows this node" context.
  const stack = [{ node: ast, inLoop: false, inLook: false, tail: true }];
  while (stack.length > 0) {
    const w = stack.pop();
    const cur = w.node;
    switch (cur.type) {
      case 'backref':
        return { safe: false, reason: 'backreference' };
      case 'quant': {
        if (w.inLook) return { safe: false, reason: 'repetition inside lookaround' };
        if (w.inLoop) return { safe: false, reason: 'nested repetition' };
        const repeating = cur.max > 1;
        if (repeating) {
          if (!w.tail) loops++;
          if (!isDeterministicLoopBody(cur.body, flags)) {
            return { safe: false, reason: 'ambiguous repetition body' };
          }
        } else if (cur.min === 0 && cur.max === 1) {
          branchFactor *= 2;
        }
        stack.push({ node: cur.body, inLoop: w.inLoop || repeating, inLook: w.inLook, tail: w.tail && !repeating });
        break;
      }
      case 'look':
        if (w.inLook) return { safe: false, reason: 'nested lookaround' };
        if (w.inLoop) return { safe: false, reason: 'lookaround inside repetition' };
        stack.push({ node: cur.body, inLoop: false, inLook: true, tail: false });
        break;
      case 'group':
        stack.push({ node: cur.body, inLoop: w.inLoop, inLook: w.inLook, tail: w.tail });
        break;
      case 'seq':
        for (let k = 0; k < cur.items.length; k++) {
          stack.push({
            node: cur.items[k], inLoop: w.inLoop, inLook: w.inLook,
            tail: w.tail && k === cur.items.length - 1,
          });
        }
        break;
      case 'alt':
        if (!w.inLoop) branchFactor *= cur.alts.length;
        for (let k = 0; k < cur.alts.length; k++) {
          stack.push({ node: cur.alts[k], inLoop: w.inLoop, inLook: w.inLook, tail: w.tail });
        }
        break;
      default:
        break;
    }
  }
  const alts = topAlternatives(ast, flags);
  let anchored = alts.length > 0;
  for (let k = 0; k < alts.length; k++) if (!alts[k].start) anchored = false;
  return {
    safe: true,
    loops,
    branchFactor,
    costDegree: loops + (anchored || flags.y ? 0 : 1),
  };
}

// A repetition body is deterministic when it is a fixed-length sequence
// of characters / known classes, or an alternation of such sequences
// whose first positions are pairwise disjoint (so the first character
// decides the alternative). Unknown character sets are rejected.
function isDeterministicLoopBody(body, flags) {
  let node = body;
  while (node.type === 'group') node = node.body;
  const alts = node.type === 'alt' ? node.alts : [node];
  const firsts = [];
  for (let k = 0; k < alts.length; k++) {
    let a = alts[k];
    while (a.type === 'group') a = a.body;
    const items = a.type === 'seq' ? a.items : [a];
    if (items.length === 0) return false;
    for (let j = 0; j < items.length; j++) {
      let it = items[j];
      while (it.type === 'group') it = it.body;
      if (it.type !== 'char' && it.type !== 'class') return false;
      const s = atomSet(it, flags);
      if (s === null || csIsEmpty(s)) return false;
      if (j === 0) firsts.push(s);
    }
  }
  for (let a = 0; a < firsts.length; a++) {
    for (let b = a + 1; b < firsts.length; b++) {
      if (csIntersects(firsts[a], firsts[b])) return false;
    }
  }
  return true;
}

// Upper bound on backtracking steps for a profile on a subject of
// `length` code units (Infinity when unsafe).
function estimatedSteps(profile, length) {
  if (!profile || !profile.safe) return Infinity;
  return profile.branchFactor * Math.pow(Math.max(length, 1), Math.max(profile.costDegree, 1));
}

module.exports = {
  atomSet,
  splitAnchors,
  topAlternatives,
  containsAnchor,
  containsKind,
  alphabet,
  lengthRange,
  globalRemovedCharSet,
  finiteLanguageBound,
  enumerateLanguage,
  buildNfa,
  runTransducer,
  nfaMayAccept,
  guardSummary,
  isStateful,
  captureGroups,
  executionProfile,
  estimatedSteps,
};

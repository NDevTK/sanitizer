// regex/prefix-smt.js — Prefix-aware RegExp queries, SMT-LIB translation, and literal affixes.
//
// Strictly iterative (explicit stacks), catch-free.

'use strict';

const {
  MAX_CP,
  csUnion,
  csNegate,
  csHas,
  csIntersects,
} = require('./charset.js');
const { pushChildren } = require('./parser.js');
const {
  atomSet,
  splitAnchors,
  topAlternatives,
  containsAnchor,
  containsKind,
  buildNfa,
  guardSummary,
  isStateful,
  captureGroups,
} = require('./automata.js');

// --- Prefix-aware RegExp analysis over `strPattern` ----------------------
//
// Sound static analysis of `re.test(P + u)` and `re.exec(P + u)` /
// `(P + u).match(re)` where `P` is a known concrete prefix (`strPattern.prefix`)
// and `u` is an arbitrary unknown suffix.

// True when `ast` contains no end-anchor (`$`), word-boundary (`\b`/`\B`),
// or lookaround assertion — i.e., appending characters after a match strictly
// inside `P` can never invalidate that match.
function isSuffixInsensitive(ast) {
  const stack = [ast];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.type === 'look') return false;
    if (cur.type === 'assert' && (cur.kind === 'end' || cur.kind === 'word' || cur.kind === 'notWord')) {
      return false;
    }
    pushChildren(cur, stack);
  }
  return true;
}

// True when `parsed` (start-anchored, non-multiline, stateless) is PROVEN
// never to match any string starting with `prefix`. Uses the over-approximating
// Thompson NFA (`buildNfa`): if the NFA state set becomes empty without ever
// accepting while consuming `prefix`, no suffix can ever produce a match.
function prefixTestRefuted(parsed, prefix) {
  if (!parsed || !parsed.ok || !prefix || parsed.flags.m || isStateful(parsed.flags)) return false;
  const gs = guardSummary(parsed);
  if (!gs || !gs.startAnchored || !gs.body) return false;
  const nfa = buildNfa(gs.body, parsed.flags);
  const epsClose = (seeds) => {
    const set = new Set();
    const q = [];
    for (let i = 0; i < seeds.length; i++) {
      if (!set.has(seeds[i])) { set.add(seeds[i]); q.push(seeds[i]); }
    }
    while (q.length > 0) {
      const s = q.pop();
      const es = nfa.eps[s];
      for (let i = 0; i < es.length; i++) {
        if (!set.has(es[i])) { set.add(es[i]); q.push(es[i]); }
      }
    }
    return set;
  };
  let cur = epsClose([nfa.start]);
  if (cur.has(nfa.accept)) return false;
  const unicode = !!(parsed.flags.u || parsed.flags.v);
  let pos = 0;
  while (pos < prefix.length && cur.size > 0) {
    const cp = unicode ? prefix.codePointAt(pos) : prefix.charCodeAt(pos);
    pos += (unicode && cp > 0xffff) ? 2 : 1;
    const nextSeeds = [];
    for (const s of cur) {
      const trs = nfa.trans[s];
      for (let i = 0; i < trs.length; i++) {
        const t = trs[i];
        if (t.set === null || csHas(t.set, cp)) nextSeeds.push(t.to);
      }
    }
    cur = epsClose(nextSeeds);
    if (cur.has(nfa.accept)) return false;
  }
  return cur.size === 0;
}

// Sound regular-language intersection emptiness check: given a parsed regex and
// a sequence of concatenation pieces `P_0 ... P_{k-1}` where each piece is
// either `{ kind: 'lit', value: string }` or `{ kind: 'sym', excluded: Set<number> }`
// (meaning `(Sigma \ excluded)*`), returns `true` ONLY when `L(re) ∩ L(P_0 ... P_{k-1}) = ∅`
// — proving `re.test(s)` is mathematically guaranteed `false` for every runtime
// string `s` matching the piece pattern.
//
// `buildNfa` strictly over-approximates lookarounds, backreferences, interior
// assertions, and bounded quantifiers, so if the NFA simulation never reaches
// `accept`, no real match can exist. Runs in O(|pieces| * (|V| + |E|)).
function concatPiecesTestRefuted(parsed, pieces) {
  if (!parsed || !parsed.ok || !Array.isArray(pieces) || pieces.length === 0) return false;
  if (parsed.flags.y) return false;
  const sp = splitAnchors(parsed.ast, parsed.flags);
  if (!sp || !sp.body) return false;
  const startAnc = !parsed.flags.m && !!sp.start;
  const endAnc = !parsed.flags.m && !!sp.end;
  const unicode = !!(parsed.flags.u || parsed.flags.v);
  const nfa = buildNfa(sp.body, parsed.flags);
  const epsClose = (seeds) => {
    const set = new Set();
    const q = [];
    for (let i = 0; i < seeds.length; i++) {
      if (!set.has(seeds[i])) { set.add(seeds[i]); q.push(seeds[i]); }
    }
    while (q.length > 0) {
      const s = q.pop();
      const es = nfa.eps[s];
      for (let i = 0; i < es.length; i++) {
        if (!set.has(es[i])) { set.add(es[i]); q.push(es[i]); }
      }
    }
    return set;
  };
  const startClosure = epsClose([nfa.start]);
  const csHasCharOutside = (set, excl) => {
    if (set === null) return true;
    if (!excl || excl.size === 0) return set.length > 0;
    for (let i = 0; i < set.length; i++) {
      const lo = set[i][0];
      const hi = set[i][1];
      if (hi - lo + 1 > excl.size) return true;
      for (let cp = lo; cp <= hi; cp++) {
        if (!excl.has(cp)) return true;
      }
    }
    return false;
  };
  let cur = new Set(startClosure);
  if (!endAnc && cur.has(nfa.accept)) return false;
  for (let pi = 0; pi < pieces.length; pi++) {
    const piece = pieces[pi];
    if (piece.kind === 'lit') {
      const str = piece.value;
      let pos = 0;
      while (pos < str.length) {
        if (!startAnc) {
          for (const sc of startClosure) cur.add(sc);
        }
        const cp = unicode ? str.codePointAt(pos) : str.charCodeAt(pos);
        pos += (unicode && cp > 0xffff) ? 2 : 1;
        const nextSeeds = [];
        for (const s of cur) {
          const trs = nfa.trans[s];
          for (let i = 0; i < trs.length; i++) {
            const t = trs[i];
            if (t.set === null || csHas(t.set, cp)) nextSeeds.push(t.to);
          }
        }
        cur = epsClose(nextSeeds);
        if (!endAnc && cur.has(nfa.accept)) return false;
        if (startAnc && cur.size === 0) return true;
      }
    } else {
      const excl = piece.excluded;
      if (!startAnc) {
        for (const sc of startClosure) cur.add(sc);
      }
      const q = Array.from(cur);
      while (q.length > 0) {
        const s = q.pop();
        const es = nfa.eps[s];
        for (let i = 0; i < es.length; i++) {
          if (!cur.has(es[i])) { cur.add(es[i]); q.push(es[i]); }
        }
        const trs = nfa.trans[s];
        for (let i = 0; i < trs.length; i++) {
          const t = trs[i];
          if (!cur.has(t.to) && csHasCharOutside(t.set, excl)) {
            cur.add(t.to);
            q.push(t.to);
          }
        }
      }
      if (!endAnc && cur.has(nfa.accept)) return false;
    }
  }
  if (!startAnc) {
    for (const sc of startClosure) cur.add(sc);
  }
  return !cur.has(nfa.accept);
}

// Sound prefix-locked capture-group analysis for non-global, non-sticky,
// non-multiline, lookaround/backref/suffix-assert-free RegExps evaluated on
// any string `P + u` starting with concrete `prefix`.
//
// Returns `null` when the match cannot be proven to succeed at index 0 with
// deterministic prefix-locked capture groups, or:
//   {
//     matched: true,
//     groupCount: number,
//     groups: Array<{ kind: 'exact', value: string } |
//                   { kind: 'undefined' } |
//                   { kind: 'prefix', prefix: string } |
//                   { kind: 'opaqueString' } |
//                   { kind: 'maybeString' }>,
//     namedGroups: Array<{ name: string, index: number }>,
//   }
function analyzePrefixLockedExec(parsed, prefix) {
  if (!parsed || !parsed.ok || !prefix) return null;
  const flags = parsed.flags;
  if (flags.g || flags.y || flags.m) return null;
  if (!isSuffixInsensitive(parsed.ast)) return null;
  if (containsKind(parsed.ast, new Set(['look', 'backref']))) return null;
  const sp = splitAnchors(parsed.ast, flags);
  if (sp.end || containsAnchor(sp.body)) return null;
  const unicode = !!(flags.u || flags.v);

  // Check if a sub-AST is guaranteed to succeed on ANY string (empty match
  // always allowed, e.g. `x?`, `x*`, `(?:x?y*)`).
  const alwaysSucceeds = (node) => {
    if (!node || node.type === 'empty') return true;
    if (node.type === 'quant') return node.min === 0 || alwaysSucceeds(node.body);
    if (node.type === 'group') return alwaysSucceeds(node.body);
    if (node.type === 'seq') return node.items.every(alwaysSucceeds);
    if (node.type === 'alt') return node.alts.some(alwaysSucceeds);
    return false;
  };

  // Over-approximate the set of first code points a node can match; returns
  // `{ set, nullable }` where `set === null` means any character.
  const firstSetOf = (node) => {
    if (!node || node.type === 'empty') return { set: [], nullable: true };
    if (node.type === 'char' || node.type === 'class') {
      const s = atomSet(node, flags);
      return { set: s, nullable: false };
    }
    if (node.type === 'group') return firstSetOf(node.body);
    if (node.type === 'quant') {
      if (node.max === 0) return { set: [], nullable: true };
      const inner = firstSetOf(node.body);
      return { set: inner.set, nullable: node.min === 0 || inner.nullable };
    }
    if (node.type === 'seq') {
      let acc = [];
      let allNull = true;
      for (let i = 0; i < node.items.length; i++) {
        const fs = firstSetOf(node.items[i]);
        if (acc !== null) acc = fs.set === null ? null : csUnion(acc, fs.set);
        if (!fs.nullable) { allNull = false; break; }
      }
      return { set: acc, nullable: allNull };
    }
    if (node.type === 'alt') {
      let acc = [];
      let anyNull = false;
      for (let i = 0; i < node.alts.length; i++) {
        const fs = firstSetOf(node.alts[i]);
        if (acc !== null) acc = fs.set === null ? null : csUnion(acc, fs.set);
        if (fs.nullable) anyNull = true;
      }
      return { set: acc, nullable: anyNull };
    }
    return { set: null, nullable: true };
  };

  const firstSetOfSeqTail = (items, fromIdx) => {
    let acc = [];
    let allNull = true;
    for (let i = fromIdx; i < items.length; i++) {
      const fs = firstSetOf(items[i]);
      if (acc !== null) acc = fs.set === null ? null : csUnion(acc, fs.set);
      if (!fs.nullable) { allNull = false; break; }
    }
    return { set: acc, nullable: allNull };
  };

  const collectGroupIndices = (node, out) => {
    const st = [node];
    while (st.length > 0) {
      const cur = st.pop();
      if (!cur) continue;
      if (cur.type === 'group' && cur.capture) out.push(cur.index);
      pushChildren(cur, st);
    }
  };

  const capNodes = captureGroups(parsed.ast);
  let groupCount = 0;
  const namedGroups = [];
  for (let gi = 1; gi < capNodes.length; gi++) {
    if (capNodes[gi]) {
      groupCount = gi;
      if (capNodes[gi].name) namedGroups.push({ name: capNodes[gi].name, index: gi });
    }
  }

  const L = prefix.length;
  const stepChar = (pos) => {
    const cp = unicode ? prefix.codePointAt(pos) : prefix.charCodeAt(pos);
    return { cp, nextPos: pos + (unicode && cp > 0xffff ? 2 : 1) };
  };

  // Match a sequence `items` starting at `pos`, where `tailOk` indicates whether
  // everything following `items` in the enclosing sequence is guaranteed to succeed
  // on any suffix without backtracking, and `afterFirst` is the first-char set of
  // what immediately follows `items`.
  // Returns:
  //   { status: 'exact', pos, captures }     — matched strictly/completely inside prefix
  //   { status: 'open', captures }           — matched through end of prefix (`L`) with
  //                                            guaranteed-succeeding suffix
  //   { status: 'fail' }                     — proven definite mismatch strictly before `L`
  //   { status: 'unknown' }                  — cannot decide without knowing suffix `u`
  const matchSeq = (items, startPos, outerTailOk, outerAfterFirst) => {
    const n = items.length;
    const sufOk = new Array(n + 1);
    sufOk[n] = outerTailOk;
    for (let i = n - 1; i >= 0; i--) {
      sufOk[i] = alwaysSucceeds(items[i]) && sufOk[i + 1];
    }
    let pos = startPos;
    const captures = new Map();

    const markTailGroupsAfter = (fromIdx) => {
      for (let j = fromIdx; j < n; j++) {
        const idxs = [];
        collectGroupIndices(items[j], idxs);
        for (let k = 0; k < idxs.length; k++) {
          if (!captures.has(idxs[k])) captures.set(idxs[k], { kind: 'maybeString' });
        }
      }
    };

    for (let i = 0; i < n; i++) {
      const item = items[i];
      const nextTailOk = sufOk[i + 1];
      const tailFs = firstSetOfSeqTail(items, i + 1);
      let nextFirst;
      if (tailFs.nullable) {
        if (tailFs.set === null || outerAfterFirst.set === null) nextFirst = { set: null, nullable: outerAfterFirst.nullable };
        else nextFirst = { set: csUnion(tailFs.set, outerAfterFirst.set), nullable: outerAfterFirst.nullable };
      } else {
        nextFirst = tailFs;
      }

      const r = matchItem(item, pos, nextTailOk, nextFirst);
      if (r.status === 'fail') return { status: 'fail' };
      if (r.status === 'unknown') return { status: 'unknown' };
      for (const [gi, gv] of r.captures) captures.set(gi, gv);
      if (r.status === 'open') {
        if (!nextTailOk) return { status: 'unknown' };
        markTailGroupsAfter(i + 1);
        return { status: 'open', captures };
      }
      pos = r.pos;
    }
    return { status: 'exact', pos, captures };
  };

  const matchItem = (item, pos, nextTailOk, nextFirst) => {
    if (!item || item.type === 'empty') {
      return { status: 'exact', pos, captures: new Map() };
    }
    if (item.type === 'char' || item.type === 'class') {
      const cs = atomSet(item, flags);
      if (cs === null) return { status: 'unknown' };
      if (pos >= L) return { status: 'unknown' };
      const { cp, nextPos } = stepChar(pos);
      if (csHas(cs, cp)) return { status: 'exact', pos: nextPos, captures: new Map() };
      return { status: 'fail' };
    }
    if (item.type === 'group') {
      const subItems = item.body.type === 'seq' ? item.body.items : [item.body];
      const r = matchSeq(subItems, pos, nextTailOk, nextFirst);
      if (r.status === 'fail' || r.status === 'unknown') return r;
      if (item.capture) {
        if (r.status === 'exact') {
          r.captures.set(item.index, { kind: 'exact', value: prefix.slice(pos, r.pos) });
        } else {
          r.captures.set(item.index, { kind: 'prefix', prefix: prefix.slice(pos, L) });
        }
      }
      return r;
    }
    if (item.type === 'seq') {
      return matchSeq(item.items, pos, nextTailOk, nextFirst);
    }
    if (item.type === 'quant' && !item.lazy) {
      if (item.max === 0) return { status: 'exact', pos, captures: new Map() };
      // Greedy single-atom repetition (`*`, `+`, `{n,m}`, `{n,}`).
      if (item.body.type === 'char' || item.body.type === 'class') {
        const bodyCs = atomSet(item.body, flags);
        if (bodyCs === null) return { status: 'unknown' };
        let cur = pos;
        let count = 0;
        while (cur < L && count < item.max) {
          const { cp, nextPos } = stepChar(cur);
          if (!csHas(bodyCs, cp)) break;
          cur = nextPos;
          count++;
        }
        if (cur < L || count === item.max) {
          // Stopped strictly inside `prefix` (or hit fixed max repetitions).
          if (count < item.min) return { status: 'fail' };
          const canBacktrack = count > item.min && !nextTailOk &&
            (nextFirst.set === null || csIntersects(bodyCs, nextFirst.set));
          if (canBacktrack) return { status: 'unknown' };
          return { status: 'exact', pos: cur, captures: new Map() };
        }
        // Reached end of `prefix` (`cur === L`) with `count < item.max`.
        if (count >= item.min && nextTailOk) {
          return { status: 'open', captures: new Map() };
        }
        return { status: 'unknown' };
      }
      // Greedy optional (`item.body?`, e.g. `([\w+.-]{2,}:)?`, `([^/@]+@)?`, `(\?[^#]*)?`, `(.*)?`).
      if (item.min === 0 && item.max === 1) {
        const subItems = item.body.type === 'seq' ? item.body.items : [item.body];
        const bodyRes = matchSeq(subItems, pos, nextTailOk, nextFirst);
        if (bodyRes.status === 'fail') {
          // Proven definite mismatch inside `prefix`: greedy `?` takes 0 repetitions.
          const caps = new Map();
          const idxs = [];
          collectGroupIndices(item.body, idxs);
          for (let k = 0; k < idxs.length; k++) caps.set(idxs[k], { kind: 'undefined' });
          return { status: 'exact', pos, captures: caps };
        }
        if (bodyRes.status === 'exact') {
          // Only commit the optional match when either everything after it always
          // succeeds OR the immediately following match cannot fail by skipping it.
          // If the caller's remaining sequence later fails, `matchSeq` returns
          // 'fail' / 'unknown' — wait: if taking the optional causes a later
          // required item to fail when skipping the optional would have succeeded,
          // returning 'fail' would falsely claim mismatch. So require either
          // `nextTailOk` OR the body's first-set is disjoint from `nextFirst`.
          const bodyFs = firstSetOf(item.body);
          const disjointFromNext = !bodyFs.nullable && bodyFs.set !== null && nextFirst.set !== null &&
            !csIntersects(bodyFs.set, nextFirst.set);
          if (nextTailOk || disjointFromNext) {
            return bodyRes;
          }
          return { status: 'unknown' };
        }
        if (bodyRes.status === 'open') {
          if (nextTailOk) return bodyRes;
          return { status: 'unknown' };
        }
        return { status: 'unknown' };
      }
    }
    return { status: 'unknown' };
  };

  const topItems = sp.body.type === 'seq' ? sp.body.items : [sp.body];
  const res = matchSeq(topItems, 0, true, { set: [], nullable: true });
  if (res.status !== 'exact' && res.status !== 'open') return null;

  const groups = new Array(groupCount + 1);
  groups[0] = res.status === 'exact'
    ? { kind: 'exact', value: prefix.slice(0, res.pos) }
    : { kind: 'prefix', prefix };
  for (let gi = 1; gi <= groupCount; gi++) {
    groups[gi] = res.captures.has(gi) ? res.captures.get(gi) : { kind: 'undefined' };
  }
  return { matched: true, groupCount, groups, namedGroups };
}

// True iff `node` contains a character class originating from a range (`a-z`),
// shorthand escape (`\d`/`\w`/`\s`/`.`), or negated class. Used structurally
// so small explicit literal classes (`[<>&"']`) stay compact `str.contains`
// disjunctions while range classes (`[a-z]`, `\d`, `\w`) lower directly to
// SMT-LIB 2.6 `(str.in_re ...)` without exploding into dozens of `str.prefixof`s.
function hasRangeClass(node) {
  if (!node) return false;
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.type === 'class' && (cur.hasRange || cur.negated)) return true;
    pushChildren(cur, stack);
  }
  return false;
}

// Compile a pure regular ECMAScript regex (no `/g`, `/y`, `/m`, lookarounds,
// backreferences, or interior assertions) into an SMT-LIB 2.6 regular-expression
// AST (`re.++`, `re.union`, `re.range`, `re.diff`, `str.to_re`, `re.*`, `re.+`,
// `re.opt`, `(_ re.loop m n)`, `re.all`, `re.allchar`, `re.none`).
// Fails closed (returns null) for any construct outside the exact sound fragment.
function regexToSmtReAst(parsed) {
  if (!parsed || !parsed.ok || !parsed.ast || !parsed.flags) return null;
  const fl = parsed.flags;
  if (fl.g || fl.y || fl.m) return null;

  const RE_ALL = Object.freeze({ sym: 're.all' });
  const RE_ALLCHAR = Object.freeze({ sym: 're.allchar' });
  const RE_NONE = Object.freeze({ sym: 're.none' });
  const RE_EMPTY = Object.freeze({ op: 'str.to_re', args: Object.freeze([Object.freeze({ lit: '' })]) });

  const isSafeBmpRange = (lo, hi) =>
    lo >= 0 && hi <= 0xFFFF && (hi < 0xD800 || lo > 0xDFFF);

  const positiveRangesToRe = (ranges) => {
    if (ranges.length === 0) return RE_NONE;
    const pieces = [];
    for (let i = 0; i < ranges.length; i++) {
      const lo = ranges[i][0];
      const hi = ranges[i][1];
      if (!isSafeBmpRange(lo, hi)) return null;
      if (lo === hi) {
        pieces.push({ op: 'str.to_re', args: [{ lit: String.fromCharCode(lo) }] });
      } else {
        pieces.push({ op: 're.range', args: [{ lit: String.fromCharCode(lo) }, { lit: String.fromCharCode(hi) }] });
      }
    }
    return pieces.length === 1 ? pieces[0] : { op: 're.union', args: pieces };
  };

  const charSetToRe = (set) => {
    if (set === null) return null;
    if (set.length === 0) return RE_NONE;
    if (set.length === 1 && set[0][0] === 0 && set[0][1] === MAX_CP) {
      if (fl.u || fl.v) return null;
      return RE_ALLCHAR;
    }
    if (set[set.length - 1][1] === MAX_CP) {
      if (fl.u || fl.v) return null;
      const excl = csNegate(set);
      const exclRe = positiveRangesToRe(excl);
      if (!exclRe) return null;
      return { op: 're.diff', args: [RE_ALLCHAR, exclRe] };
    }
    return positiveRangesToRe(set);
  };

  const compileBody = (root) => {
    const results = new Map();
    const stack = [{ node: root, visited: false }];
    while (stack.length > 0) {
      const top = stack[stack.length - 1];
      const cur = top.node;
      if (!top.visited) {
        top.visited = true;
        if (cur.type === 'assert' || cur.type === 'look' || cur.type === 'backref') return null;
        const kids = [];
        pushChildren(cur, kids);
        for (let k = 0; k < kids.length; k++) stack.push({ node: kids[k], visited: false });
        continue;
      }
      stack.pop();
      let re = null;
      switch (cur.type) {
        case 'empty':
          re = RE_EMPTY;
          break;
        case 'char':
        case 'class': {
          const set = atomSet(cur, fl);
          re = charSetToRe(set);
          break;
        }
        case 'group':
          re = results.get(cur.body);
          break;
        case 'seq': {
          const items = [];
          for (let k = 0; k < cur.items.length; k++) {
            const sub = results.get(cur.items[k]);
            if (!sub) return null;
            if (sub === RE_NONE) { items.length = 0; items.push(RE_NONE); break; }
            if (sub === RE_EMPTY) continue;
            // Coalesce adjacent concrete `str.to_re` literals.
            const prev = items.length > 0 ? items[items.length - 1] : null;
            if (prev && prev.op === 'str.to_re' && sub.op === 'str.to_re' &&
                prev.args[0] && prev.args[0].lit !== undefined &&
                sub.args[0] && sub.args[0].lit !== undefined) {
              items[items.length - 1] = { op: 'str.to_re', args: [{ lit: prev.args[0].lit + sub.args[0].lit }] };
            } else {
              items.push(sub);
            }
          }
          re = items.length === 0 ? RE_EMPTY : (items.length === 1 ? items[0] : { op: 're.++', args: items });
          break;
        }
        case 'alt': {
          const alts = [];
          for (let k = 0; k < cur.alts.length; k++) {
            const sub = results.get(cur.alts[k]);
            if (!sub) return null;
            if (sub === RE_NONE) continue;
            alts.push(sub);
          }
          re = alts.length === 0 ? RE_NONE : (alts.length === 1 ? alts[0] : { op: 're.union', args: alts });
          break;
        }
        case 'quant': {
          const body = results.get(cur.body);
          if (!body) return null;
          if (cur.min === 0 && cur.max === 0) re = RE_EMPTY;
          else if (cur.min === 1 && cur.max === 1) re = body;
          else if (cur.min === 0 && cur.max === 1) re = { op: 're.opt', args: [body] };
          else if (cur.min === 0 && cur.max === Infinity) re = { op: 're.*', args: [body] };
          else if (cur.min === 1 && cur.max === Infinity) re = { op: 're.+', args: [body] };
          else if (cur.max === Infinity) {
            re = {
              op: 're.++',
              args: [
                { op: '(_ re.loop ' + cur.min + ' ' + cur.min + ')', args: [body] },
                { op: 're.*', args: [body] },
              ],
            };
          } else {
            re = { op: '(_ re.loop ' + cur.min + ' ' + cur.max + ')', args: [body] };
          }
          break;
        }
        default:
          return null;
      }
      if (!re) return null;
      results.set(cur, re);
    }
    return results.get(root) || null;
  };

  const alts = topAlternatives(parsed.ast, fl);
  if (!alts || alts.length === 0) return null;
  const altRes = [];
  for (let i = 0; i < alts.length; i++) {
    const alt = alts[i];
    if ((!alt.start || !alt.end) && (fl.u || fl.v)) return null;
    const bodyRe = compileBody(alt.body);
    if (!bodyRe) return null;
    const parts = [];
    if (!alt.start) parts.push(RE_ALL);
    if (bodyRe !== RE_EMPTY || parts.length === 0) parts.push(bodyRe);
    if (!alt.end) parts.push(RE_ALL);
    if (parts.length === 1) altRes.push(parts[0]);
    else altRes.push({ op: 're.++', args: parts });
  }
  return altRes.length === 1 ? altRes[0] : { op: 're.union', args: altRes };
}

// Iterative post-order computation of mandatory literal prefix and suffix
// matched by a regex AST node (ECMA-262 §22.2.2). Respects `/i` by only
// treating case-invariant characters (`ch.toLowerCase() === ch.toUpperCase()`)
// as literal affixes under ignoreCase. Capped at 16 chars per affix to keep
// repeated quantifiers bounded.
function nodeLiteralAffixes(root, flags) {
  if (!root) return { prefix: '', suffix: '', exact: false };
  const ignoreCase = !!(flags && (typeof flags === 'string'
    ? flags.indexOf('i') !== -1
    : (flags.i || flags.ignoreCase)));
  const MAX_AFFIX = 16;
  const results = new WeakMap();
  const stack = [{ node: root, visited: false }];
  const lcp = (a, b) => {
    const n = Math.min(a.length, b.length);
    let i = 0;
    while (i < n && a.charCodeAt(i) === b.charCodeAt(i)) i++;
    return a.slice(0, i);
  };
  const lcs = (a, b) => {
    const n = Math.min(a.length, b.length);
    let i = 0;
    while (i < n && a.charCodeAt(a.length - 1 - i) === b.charCodeAt(b.length - 1 - i)) i++;
    return i === 0 ? '' : a.slice(a.length - i);
  };
  const literalChar = (cp) => {
    if (typeof cp !== 'number' || cp < 0 || cp > 0xFFFF) return null;
    if (ignoreCase) {
      if (cp >= 0x80 || (cp >= 0x41 && cp <= 0x5A) || (cp >= 0x61 && cp <= 0x7A)) return null;
    }
    return String.fromCharCode(cp);
  };
  const EMPTY = { prefix: '', suffix: '', exact: false };
  while (stack.length > 0) {
    const item = stack.pop();
    const node = item.node;
    if (!node) continue;
    if (!item.visited) {
      stack.push({ node, visited: true });
      if (node.type === 'seq' && Array.isArray(node.items)) {
        for (let i = node.items.length - 1; i >= 0; i--) stack.push({ node: node.items[i], visited: false });
      } else if (node.type === 'alt' && Array.isArray(node.alts)) {
        for (let i = node.alts.length - 1; i >= 0; i--) stack.push({ node: node.alts[i], visited: false });
      } else if ((node.type === 'group' || node.type === 'quant') && node.body) {
        stack.push({ node: node.body, visited: false });
      }
      continue;
    }
    let res = EMPTY;
    if (node.type === 'char') {
      const ch = literalChar(node.cp);
      res = ch !== null ? { prefix: ch, suffix: ch, exact: true } : EMPTY;
    } else if (node.type === 'class' && !node.negated && Array.isArray(node.set) &&
        node.set.length === 1 && node.set[0][0] === node.set[0][1]) {
      const ch = literalChar(node.set[0][0]);
      res = ch !== null ? { prefix: ch, suffix: ch, exact: true } : EMPTY;
    } else if (node.type === 'assert' || node.type === 'look') {
      res = { prefix: '', suffix: '', exact: true };
    } else if (node.type === 'group') {
      res = (node.body && results.get(node.body)) || EMPTY;
    } else if (node.type === 'seq') {
      const items = node.items || [];
      let prefix = '';
      let exact = true;
      for (let i = 0; i < items.length; i++) {
        const r = results.get(items[i]) || EMPTY;
        if (prefix.length < MAX_AFFIX && r.prefix) {
          prefix = (prefix + r.prefix).slice(0, MAX_AFFIX);
        }
        if (!r.exact) { exact = false; break; }
      }
      let suffix = '';
      if (exact) {
        suffix = prefix;
      } else {
        for (let i = items.length - 1; i >= 0; i--) {
          const r = results.get(items[i]) || EMPTY;
          if (suffix.length < MAX_AFFIX && r.suffix) {
            const combined = r.suffix + suffix;
            suffix = combined.length > MAX_AFFIX ? combined.slice(combined.length - MAX_AFFIX) : combined;
          }
          if (!r.exact) break;
        }
      }
      res = { prefix, suffix, exact };
    } else if (node.type === 'alt') {
      const alts = node.alts || [];
      if (alts.length > 0) {
        const r0 = results.get(alts[0]) || EMPTY;
        let prefix = r0.prefix;
        let suffix = r0.suffix;
        let allExactSame = r0.exact;
        for (let i = 1; i < alts.length; i++) {
          const ri = results.get(alts[i]) || EMPTY;
          prefix = lcp(prefix, ri.prefix);
          suffix = lcs(suffix, ri.suffix);
          if (!ri.exact || ri.prefix !== r0.prefix) allExactSame = false;
        }
        res = { prefix, suffix, exact: allExactSame };
      }
    } else if (node.type === 'quant') {
      const body = (node.body && results.get(node.body)) || EMPTY;
      const min = typeof node.min === 'number' ? node.min : 0;
      const max = typeof node.max === 'number' ? node.max : Infinity;
      if (min === 0 && max === 0) {
        res = { prefix: '', suffix: '', exact: true };
      } else if (min >= 1) {
        if (body.exact && body.prefix.length > 0) {
          const repCount = Math.min(min, Math.ceil(MAX_AFFIX / body.prefix.length));
          const rep = body.prefix.repeat(repCount);
          const pre = rep.slice(0, MAX_AFFIX);
          const suf = rep.length > MAX_AFFIX ? rep.slice(rep.length - MAX_AFFIX) : rep;
          res = { prefix: pre, suffix: suf, exact: min === max && rep.length <= MAX_AFFIX };
        } else if (body.exact && body.prefix === '') {
          res = { prefix: '', suffix: '', exact: true };
        } else {
          res = { prefix: body.prefix, suffix: body.suffix, exact: false };
        }
      }
    }
    results.set(node, res);
  }
  return results.get(root) || EMPTY;
}

// Sound refutation for whitespace-delimited token-boundary regexes tested
// against strings whose HTML Infra §4.5 ASCII-whitespace-separated tokens all
// have lowercase forms in `domTokens.tokens` (e.g. closed-world `className`).
// Matches `(^|W1) L (W2|$)` (or top-level alternation of such sequences) where:
//   - `L` is a non-empty literal containing no ASCII whitespace (`[ \t\n\f\r]`)
//     and no characters matched by `W1`/`W2`,
//   - `W1`, `W2` are non-negated character classes matching whitespace (either
//     strict subsets of `[ \t\n\f\r]`, or wider whitespace classes such as `\s`
//     when no token in `domTokens.tokens` contains any code unit in `W1`/`W2`),
//   - under `/i`, both `L` and all tokens in `domTokens.tokens` are ASCII-only
//     (avoiding Unicode cross-range case folds such as U+017F / U+212A).
// If every branch requires a literal token `L` whose lowercase is absent from
// `domTokens.tokens`, no string in `gamma(domTokens)` can match.
function tokenSetTestRefuted(parsed, domTokens) {
  if (!parsed || !parsed.ok || !parsed.ast || !domTokens || !domTokens.tokens) return false;
  const fl = parsed.flags || {};
  if (fl.y) return false;
  const isAsciiWsCp = (cp) => cp === 9 || cp === 10 || cp === 12 || cp === 13 || cp === 32;
  const classMatchesCp = (set, cp) => {
    for (let i = 0; i < set.length; i++) {
      if (cp >= set[i][0] && cp <= set[i][1]) return true;
    }
    return false;
  };
  const isAsciiOnlyStr = (s) => {
    for (let i = 0; i < s.length; i++) {
      if (s.charCodeAt(i) >= 0x80) return false;
    }
    return true;
  };
  const allTokensAscii = () => {
    for (const t of domTokens.tokens) {
      if (!isAsciiOnlyStr(t)) return false;
    }
    return true;
  };
  const isPureAsciiWsClass = (set) => {
    if (!Array.isArray(set) || set.length === 0) return false;
    for (let i = 0; i < set.length; i++) {
      const lo = set[i][0];
      const hi = set[i][1];
      for (let cp = lo; cp <= hi; cp++) {
        if (!isAsciiWsCp(cp)) return false;
      }
    }
    return true;
  };
  // Every code point in `set` must be case-invariant (so testing lowercased
  // `domTokens.tokens` is sound for all original casings) and absent from every
  // token in `domTokens.tokens`.
  const classDisjointFromTokens = (set) => {
    if (!Array.isArray(set) || set.length === 0) return false;
    if (isPureAsciiWsClass(set)) return true;
    for (let i = 0; i < set.length; i++) {
      const lo = set[i][0];
      const hi = set[i][1];
      // Only accept well-known case-invariant whitespace code points (`\s`).
      for (let cp = lo; cp <= hi; cp++) {
        if (!((cp >= 9 && cp <= 13) || cp === 32 || cp === 160 || cp === 5760 ||
              (cp >= 8192 && cp <= 8202) || cp === 8232 || cp === 8233 ||
              cp === 8239 || cp === 8287 || cp === 12288 || cp === 65279)) {
          return false;
        }
      }
    }
    for (const t of domTokens.tokens) {
      for (let ci = 0; ci < t.length; ci++) {
        if (classMatchesCp(set, t.charCodeAt(ci))) return false;
      }
    }
    return true;
  };
  if (fl.m) {
    // Under `/m`, `^`/`$` also match around `\u2028`/`\u2029`.
    for (const t of domTokens.tokens) {
      if (t.indexOf('\u2028') !== -1 || t.indexOf('\u2029') !== -1) return false;
    }
  }
  const unwrapGroup = (node) => {
    let cur = node;
    while (cur && cur.type === 'group' && cur.body) cur = cur.body;
    return cur;
  };
  const extractWsClass = (node) => {
    let cur = unwrapGroup(node);
    if (cur && cur.type === 'quant' && cur.min >= 1 && cur.body) {
      cur = unwrapGroup(cur.body);
    }
    if (!cur) return null;
    if (cur.type === 'char' && typeof cur.cp === 'number') {
      return [[cur.cp, cur.cp]];
    }
    if (cur.type === 'class' && !cur.negated && Array.isArray(cur.set) && cur.set.length > 0) {
      return cur.set;
    }
    return null;
  };
  const extractBoundarySet = (node, anchorKind) => {
    const cur = unwrapGroup(node);
    if (!cur) return null;
    if (cur.type === 'assert' && cur.kind === anchorKind) return [];
    const directWs = extractWsClass(cur);
    if (directWs) return classDisjointFromTokens(directWs) ? directWs : null;
    if (cur.type === 'alt' && Array.isArray(cur.alts) && cur.alts.length === 2) {
      const a0 = unwrapGroup(cur.alts[0]);
      const a1 = unwrapGroup(cur.alts[1]);
      let wsNode = null;
      if (a0 && a0.type === 'assert' && a0.kind === anchorKind) wsNode = a1;
      else if (a1 && a1.type === 'assert' && a1.kind === anchorKind) wsNode = a0;
      if (!wsNode) return null;
      const wsSet = extractWsClass(wsNode);
      if (!wsSet || !classDisjointFromTokens(wsSet)) return null;
      return wsSet;
    }
    return null;
  };
  const checkSeqBranch = (branchNode) => {
    const node = unwrapGroup(branchNode);
    if (!node || node.type !== 'seq' || !Array.isArray(node.items) || node.items.length < 3) {
      return false;
    }
    const items = node.items;
    const leftWs = extractBoundarySet(items[0], 'start');
    if (leftWs === null) return false;
    const rightWs = extractBoundarySet(items[items.length - 1], 'end');
    if (rightWs === null) return false;
    let lit = '';
    for (let i = 1; i < items.length - 1; i++) {
      const it = unwrapGroup(items[i]);
      let cp = null;
      if (it && it.type === 'char' && typeof it.cp === 'number') {
        cp = it.cp;
      } else if (it && it.type === 'class' && !it.negated && Array.isArray(it.set) &&
          it.set.length === 1 && it.set[0][0] === it.set[0][1]) {
        cp = it.set[0][0];
      } else {
        return false;
      }
      if (cp < 0 || cp > 0xFFFF || isAsciiWsCp(cp)) return false;
      if (leftWs.length > 0 && classMatchesCp(leftWs, cp)) return false;
      if (rightWs.length > 0 && classMatchesCp(rightWs, cp)) return false;
      lit += String.fromCharCode(cp);
    }
    if (lit.length === 0) return false;
    if (fl.i && (!isAsciiOnlyStr(lit) || !allTokensAscii())) return false;
    return !domTokens.tokens.has(lit.toLowerCase());
  };
  const root = unwrapGroup(parsed.ast);
  if (!root) return false;
  if (root.type === 'alt' && Array.isArray(root.alts) && root.alts.length > 0) {
    for (let i = 0; i < root.alts.length; i++) {
      if (!checkSeqBranch(root.alts[i])) return false;
    }
    return true;
  }
  return checkSeqBranch(root);
}

// Recognize global greedy token-extraction regexes such as `/[^\x20\t\r\n\f]+/g`
// or `/\S+/g` whose delimiter set `W` includes all 5 HTML Infra §4.5 ASCII
// whitespace code points AND is case-invariant whitespace disjoint from every
// token in `domTokens.tokens`. Under those conditions, every element returned
// by `str.match(re)` is a complete ASCII-whitespace token of `str` (so its
// lowercase belongs to `domTokens.tokens`), and if `domTokens.tokens.size === 0`
// then `str.match(re)` is guaranteed to return `null`.
function isAsciiWsTokenExtractRegex(parsed, domTokens) {
  if (!parsed || !parsed.ok || !parsed.ast || !domTokens || !domTokens.tokens) return false;
  const fl = parsed.flags || {};
  if (!fl.g || fl.y) return false;
  if (fl.u || fl.v) {
    for (const t of domTokens.tokens) {
      for (let i = 0; i < t.length; i++) {
        const cu = t.charCodeAt(i);
        if (cu >= 0xD800 && cu <= 0xDFFF) return false;
      }
    }
  }
  let cur = parsed.ast;
  while (cur && cur.type === 'group' && cur.body) cur = cur.body;
  if (!cur || cur.type !== 'quant' || cur.min !== 1 || cur.max !== Infinity || cur.lazy || !cur.body) {
    return false;
  }
  let body = cur.body;
  while (body && body.type === 'group' && body.body) body = body.body;
  if (!body || body.type !== 'class' || !Array.isArray(body.set) || body.set.length === 0) {
    return false;
  }
  const excluded = body.negated ? body.set : csNegate(body.set);
  if (!Array.isArray(excluded) || excluded.length === 0) return false;
  // Must exclude all 5 ASCII whitespace code points so runs cannot merge adjacent tokens.
  if (!csHas(excluded, 9) || !csHas(excluded, 10) || !csHas(excluded, 12) ||
      !csHas(excluded, 13) || !csHas(excluded, 32)) {
    return false;
  }
  // Every excluded code point must be case-invariant whitespace and absent from
  // all tokens in `domTokens.tokens` so runs cannot split a token in half.
  let hasNonAsciiWs = false;
  for (let i = 0; i < excluded.length; i++) {
    const lo = excluded[i][0];
    const hi = excluded[i][1];
    for (let cp = lo; cp <= hi; cp++) {
      if (cp === 9 || cp === 10 || cp === 12 || cp === 13 || cp === 32) continue;
      if (cp === 11 || cp === 160 || cp === 5760 ||
          (cp >= 8192 && cp <= 8202) || cp === 8232 || cp === 8233 ||
          cp === 8239 || cp === 8287 || cp === 12288 || cp === 65279) {
        hasNonAsciiWs = true;
        continue;
      }
      return false;
    }
  }
  if (hasNonAsciiWs) {
    for (const t of domTokens.tokens) {
      for (let ci = 0; ci < t.length; ci++) {
        if (csHas(excluded, t.charCodeAt(ci))) return false;
      }
    }
  }
  return true;
}

module.exports = {
  isSuffixInsensitive,
  prefixTestRefuted,
  concatPiecesTestRefuted,
  tokenSetTestRefuted,
  isAsciiWsTokenExtractRegex,
  analyzePrefixLockedExec,
  hasRangeClass,
  regexToSmtReAst,
  nodeLiteralAffixes,
};

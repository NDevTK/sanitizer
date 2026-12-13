// consumers/poc-oracle.js — sound pre-solve pruning + concrete post-solve
// verification for PoC synthesis.
//
// Two independent, complementary checks used by taint-report.js:
//
//   1. `segmentAlphabetForbidsPayload(valExpr, payload, trigger, pathExpr)`
//      SOUND infeasibility pre-check (no Z3 call). The sink value formula is
//      flattened into a sequence of literal and opaque segments
//      (`(str.++ "<div>" X "</div>")`). Each opaque segment carries a set of
//      characters it can NEVER contain, derived from escaper chains
//      (`str.replace_all X "<" "&lt;"`) and from top-level path guards
//      (`(not (str.contains X "<"))`). An NFA then decides whether the payload
//      can occur at all (as substring / prefix / exact match) in ANY string of
//      that shape. Opaque segments are over-approximated (any string avoiding
//      their forbidden set), so "cannot occur" is a mathematical proof of UNSAT.
//      This replaces multi-second Z3 `unknown` timeouts on `replace_all`
//      escapers with a microsecond decision.
//
//   2. `evalSmtString(expr, witness)` + `htmlPocExecutes(html, exploitName)`
//      Concrete post-solve oracle. Z3's `contains` trigger only guarantees the
//      payload appears SOMEWHERE in the sink string — not that it executes.
//      `" onerror="alert(1)` inside `<div>…</div>` body text, or
//      `<img src=x onerror=alert(1)>` inside a quoted `title="…"` attribute,
//      are inert. The oracle evaluates the sink string under the witness,
//      tokenizes it with the project HTML tokenizer, and only accepts PoCs
//      that actually yield an auto-firing script execution vector.

'use strict';

const { html: HTML, smt: SMT, parse: parseJs } = require('../src/index.js');

// Delegate SMT-LIB s-expression AST parsing and canonical keying to the
// engine's canonical `SMT` module (zero parser duplication).
const parseSmtTree = SMT.parseSmtExpr;
const nodeKey = SMT.nodeKey;

// --- 1. Sound segment-alphabet infeasibility --------------------------------

// Collect single-character non-occurrence guards from top-level path conjuncts:
//   - `(not (str.contains T "c"))`
//   - `(not (or ... (str.contains T "c") ...))` (De Morgan)
//   - `(= (str.contains T "c") false)` / `(= false (str.contains T "c"))`
//   - `(= (str.indexof T "c" 0) (- 1))` / `(< (str.indexof T "c" 0) 0)` /
//     `(<= (str.indexof T "c" 0) (- 1))` / `(not (>= (str.indexof T "c" 0) 0))` /
//     `(not (> (str.indexof T "c" 0) (- 1)))`
function smtIntVal(n) {
  if (!n) return null;
  if (n.int !== undefined) return n.int;
  if (n.op === '-' && n.args.length === 1 && n.args[0].int !== undefined) {
    return -n.args[0].int;
  }
  return null;
}

function indexOfZeroSingleChar(t) {
  if (!t || t.op !== 'str.indexof' || t.args.length !== 3) return null;
  if (t.args[1].lit === undefined || t.args[1].lit.length !== 1) return null;
  if (smtIntVal(t.args[2]) !== 0) return null;
  return { target: t.args[0], ch: t.args[1].lit };
}

function addForbiddenChar(out, targetNode, ch) {
  const k = nodeKey(targetNode);
  if (!out.has(k)) out.set(k, new Set());
  out.get(k).add(ch);
}

function collectCharGuards(rootNode, out) {
  if (!rootNode) return;
  const stack = [rootNode];
  while (stack.length > 0) {
    const pathNode = stack.pop();
    if (!pathNode || !pathNode.op) continue;
    if (pathNode.op === 'and') {
      for (let i = pathNode.args.length - 1; i >= 0; i--) stack.push(pathNode.args[i]);
      continue;
    }
    if (pathNode.op === '=' && pathNode.args.length === 2) {
      const [a0, a1] = pathNode.args;
      // `(= (str.contains T "c") false)` or symmetric
      const cNode = (a0.op === 'str.contains' && a1.bool === false) ? a0
        : ((a1.op === 'str.contains' && a0.bool === false) ? a1 : null);
      if (cNode && cNode.args.length === 2 &&
          cNode.args[1].lit !== undefined && cNode.args[1].lit.length === 1) {
        addForbiddenChar(out, cNode.args[0], cNode.args[1].lit);
        continue;
      }
      // `(= (str.indexof T "c" 0) (- 1))` or symmetric
      const io0 = indexOfZeroSingleChar(a0);
      if (io0 && smtIntVal(a1) === -1) { addForbiddenChar(out, io0.target, io0.ch); continue; }
      const io1 = indexOfZeroSingleChar(a1);
      if (io1 && smtIntVal(a0) === -1) { addForbiddenChar(out, io1.target, io1.ch); continue; }
      continue;
    }
    if ((pathNode.op === '<' || pathNode.op === '<=' || pathNode.op === '>' || pathNode.op === '>=') &&
        pathNode.args.length === 2) {
      const [a0, a1] = pathNode.args;
      const io0 = indexOfZeroSingleChar(a0);
      const io1 = indexOfZeroSingleChar(a1);
      const v0 = smtIntVal(a0);
      const v1 = smtIntVal(a1);
      if (io0 && v1 !== null &&
          ((pathNode.op === '<' && v1 <= 0) || (pathNode.op === '<=' && v1 < 0))) {
        addForbiddenChar(out, io0.target, io0.ch);
        continue;
      }
      if (io1 && v0 !== null &&
          ((pathNode.op === '>' && v0 <= 0) || (pathNode.op === '>=' && v0 < 0))) {
        addForbiddenChar(out, io1.target, io1.ch);
        continue;
      }
      continue;
    }
    if (pathNode.op === 'not' && pathNode.args.length === 1) {
      const inner = pathNode.args[0];
      const addNegated = (t) => {
        if (!t || !t.op) return;
        if (t.op === 'str.contains' && t.args.length === 2 &&
            t.args[1].lit !== undefined && t.args[1].lit.length === 1) {
          addForbiddenChar(out, t.args[0], t.args[1].lit);
          return;
        }
        if ((t.op === '>=' || t.op === '>' || t.op === '<=' || t.op === '<') && t.args.length === 2) {
          const io0 = indexOfZeroSingleChar(t.args[0]);
          const io1 = indexOfZeroSingleChar(t.args[1]);
          const v0 = smtIntVal(t.args[0]);
          const v1 = smtIntVal(t.args[1]);
          if (io0 && v1 !== null &&
              ((t.op === '>=' && v1 <= 0) || (t.op === '>' && v1 < 0))) {
            addForbiddenChar(out, io0.target, io0.ch);
            return;
          }
          if (io1 && v0 !== null &&
              ((t.op === '<=' && v0 <= 0) || (t.op === '<' && v0 < 0))) {
            addForbiddenChar(out, io1.target, io1.ch);
            return;
          }
        }
      };
      const negStack = [inner];
      while (negStack.length > 0) {
        const cur = negStack.pop();
        if (!cur || !cur.op) continue;
        if (cur.op === 'or' && Array.isArray(cur.args)) {
          for (let i = cur.args.length - 1; i >= 0; i--) negStack.push(cur.args[i]);
          continue;
        }
        addNegated(cur);
      }
    }
  }
}

function setMinusChars(set, str) {
  const out = new Set(set);
  for (const ch of str) out.delete(ch);
  return out;
}

function intersectSets(a, b) {
  const out = new Set();
  for (const x of a) if (b.has(x)) out.add(x);
  return out;
}

// Characters the string term `n` can NEVER contain (sound under-approximation
// of the true forbidden set; empty set = "no knowledge").
function forbiddenChars(rootNode, guards) {
  let finalResult = new Set();
  const stack = [{
    kind: 'eval',
    node: rootNode,
    deliver: (s) => { finalResult = s; },
  }];
  const mergeOwn = (n, base) => {
    const own = guards.get(nodeKey(n));
    if (own) for (const ch of own) base.add(ch);
    return base;
  };
  while (stack.length > 0) {
    const fr = stack.pop();
    if (fr.kind === 'eval') {
      const n = fr.node;
      if (!n || !n.op) {
        fr.deliver(mergeOwn(n, new Set()));
        continue;
      }
      const a = n.args;
      switch (n.op) {
        case 'str.substr':
        case 'str.at':
        case 'js.trim':
        case 'js.trimStart':
        case 'js.trimEnd': {
          const finish = { kind: 'unary', mode: 'id', node: n, child: null, deliver: fr.deliver };
          stack.push(finish);
          stack.push({ kind: 'eval', node: a[0], deliver: (s) => { finish.child = s; } });
          break;
        }
        case 'js.toLowerCase':
        case 'js.toUpperCase':
        case 'str.to_lower':
        case 'str.to_upper': {
          // Case mapping never produces a caseless character from a cased one,
          // so caseless forbidden characters stay forbidden.
          const finish = { kind: 'unary', mode: 'caseless', node: n, child: null, deliver: fr.deliver };
          stack.push(finish);
          stack.push({ kind: 'eval', node: a[0], deliver: (s) => { finish.child = s; } });
          break;
        }
        case 'str.replace_all':
        case 'str.replace': {
          if (a.length === 3 && a[1].lit !== undefined && a[2].lit !== undefined) {
            const finish = {
              kind: 'replace',
              node: n,
              needle: a[1].lit,
              repl: a[2].lit,
              isAll: n.op === 'str.replace_all',
              child: null,
              deliver: fr.deliver,
            };
            stack.push(finish);
            stack.push({ kind: 'eval', node: a[0], deliver: (s) => { finish.child = s; } });
          } else {
            fr.deliver(mergeOwn(n, new Set()));
          }
          break;
        }
        case 'str.++': {
          let litChars = '';
          const nonLits = [];
          for (let i = 0; i < a.length; i++) {
            if (a[i].lit !== undefined) litChars += a[i].lit;
            else nonLits.push(a[i]);
          }
          if (nonLits.length === 0) {
            fr.deliver(mergeOwn(n, new Set()));
          } else {
            const finish = {
              kind: 'concat',
              node: n,
              litChars,
              acc: null,
              deliver: fr.deliver,
            };
            stack.push(finish);
            for (let i = nonLits.length - 1; i >= 0; i--) {
              stack.push({
                kind: 'eval',
                node: nonLits[i],
                deliver: (s) => {
                  finish.acc = finish.acc === null ? s : intersectSets(finish.acc, s);
                },
              });
            }
          }
          break;
        }
        case 'js.encodeURIComponent': {
          // RFC 3986 encodeURIComponent NEVER emits HTML/JS/URL delimiters other
          // than [A-Za-z0-9\-_.!~*'()%]; notably `'` `(` `)` `-` ARE emitted!
          const base = new Set();
          for (const ch of '<>"\\;/:=&?#$`{}[] \t\n\r\f\v') base.add(ch);
          fr.deliver(mergeOwn(n, base));
          break;
        }
        case 'js.encodeURI': {
          // RFC 3986 encodeURI preserves URL syntax (`:/?#[]@!$&'()*+,;=`) while
          // always percent-encoding `<>"\`{}[]` and ASCII whitespace.
          const base = new Set();
          for (const ch of '<>"\\`{}[] \t\n\r\f\v') base.add(ch);
          fr.deliver(mergeOwn(n, base));
          break;
        }
        case 'js.jsonStringifyInner': {
          // JSON string bodies always escape raw control characters `\n`, `\r`, `\t`.
          const base = new Set();
          for (const ch of '\n\r\t\f\b') base.add(ch);
          fr.deliver(mergeOwn(n, base));
          break;
        }
        case 'ite': {
          if (a.length === 3) {
            const tLit = a[1].lit !== undefined ? a[1].lit : null;
            const eLit = a[2].lit !== undefined ? a[2].lit : null;
            if (tLit !== null && eLit !== null) {
              fr.deliver(mergeOwn(n, new Set()));
            } else {
              const finish = {
                kind: 'ite',
                node: n,
                tLit,
                eLit,
                tSet: null,
                eSet: null,
                deliver: fr.deliver,
              };
              stack.push(finish);
              if (eLit === null) {
                stack.push({ kind: 'eval', node: a[2], deliver: (s) => { finish.eSet = s; } });
              }
              if (tLit === null) {
                stack.push({ kind: 'eval', node: a[1], deliver: (s) => { finish.tSet = s; } });
              }
            }
          } else {
            fr.deliver(mergeOwn(n, new Set()));
          }
          break;
        }
        default:
          fr.deliver(mergeOwn(n, new Set()));
          break;
      }
    } else if (fr.kind === 'unary') {
      let base;
      if (fr.mode === 'caseless') {
        base = new Set();
        for (const ch of fr.child) {
          if (ch.toLowerCase() === ch && ch.toUpperCase() === ch) base.add(ch);
        }
      } else {
        base = new Set(fr.child);
      }
      fr.deliver(mergeOwn(fr.node, base));
    } else if (fr.kind === 'replace') {
      const base = setMinusChars(fr.child, fr.repl);
      if (fr.isAll && fr.needle.length === 1 && fr.repl.indexOf(fr.needle) < 0) {
        base.add(fr.needle);
      }
      fr.deliver(mergeOwn(fr.node, base));
    } else if (fr.kind === 'concat') {
      const base = fr.acc === null ? new Set() : setMinusChars(fr.acc, fr.litChars);
      fr.deliver(mergeOwn(fr.node, base));
    } else if (fr.kind === 'ite') {
      let base = new Set();
      if (fr.tSet && fr.eSet) base = intersectSets(fr.tSet, fr.eSet);
      else if (fr.tSet) base = setMinusChars(fr.tSet, fr.eLit);
      else if (fr.eSet) base = setMinusChars(fr.eSet, fr.tLit);
      fr.deliver(mergeOwn(fr.node, base));
    }
  }
  return finalResult;
}

function flattenSegments(rootNode, guards, out) {
  const stack = [rootNode];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.lit !== undefined) {
      if (n.lit.length) out.push({ lit: n.lit });
      continue;
    }
    if (n.op === 'str.++') {
      for (let i = n.args.length - 1; i >= 0; i--) stack.push(n.args[i]);
      continue;
    }
    out.push({ forbid: forbiddenChars(n, guards) });
  }
}

// NFA simulation: can `payload` occur in some string matching `segments`?
//   mode 'contains' — anywhere; 'prefixof' — at offset 0; 'equals' — whole string.
function payloadCanOccur(segments, payload, mode) {
  const n = segments.length;
  // State encoding: segIdx * BIG + offset; segIdx === n is the end state.
  const BIG = 1 + segments.reduce((m, s) => Math.max(m, s.lit ? s.lit.length : 1), 1);
  const enc = (i, o) => i * BIG + o;
  const closure = (states) => {
    const stack = Array.from(states);
    while (stack.length) {
      const st = stack.pop();
      const i = Math.floor(st / BIG);
      const o = st % BIG;
      if (i >= n) continue;
      const seg = segments[i];
      if ((seg.lit && o >= seg.lit.length) || !seg.lit) {
        const nx = enc(i + 1, 0);
        if (!states.has(nx)) { states.add(nx); stack.push(nx); }
      }
    }
    return states;
  };
  let cur = new Set();
  if (mode === 'contains') {
    for (let i = 0; i < n; i++) {
      const seg = segments[i];
      if (seg.lit) for (let o = 0; o < seg.lit.length; o++) cur.add(enc(i, o));
      else cur.add(enc(i, 0));
    }
    cur.add(enc(n, 0));
  } else {
    cur.add(enc(0, 0));
  }
  cur = closure(cur);
  for (let p = 0; p < payload.length; p++) {
    const ch = payload[p];
    const next = new Set();
    for (const st of cur) {
      const i = Math.floor(st / BIG);
      const o = st % BIG;
      if (i >= n) continue;
      const seg = segments[i];
      if (seg.lit) {
        if (o < seg.lit.length && seg.lit[o] === ch) next.add(enc(i, o + 1));
      } else if (!seg.forbid.has(ch)) {
        next.add(enc(i, 0));
      }
    }
    if (next.size === 0) return false;
    cur = closure(next);
  }
  if (mode === 'equals') return cur.has(enc(n, 0));
  return cur.size > 0;
}

function segmentAlphabetForbidsPayload(valExpr, payload, trigger, pathExpr) {
  if (typeof valExpr !== 'string' || typeof payload !== 'string' || !payload) return false;
  if (trigger !== 'contains' && trigger !== 'prefixof' && trigger !== 'equals') return false;
  const valNode = parseSmtTree(valExpr);
  if (!valNode) return false;
  const guards = new Map();
  if (typeof pathExpr === 'string') {
    const pathNode = parseSmtTree(pathExpr);
    if (pathNode) collectCharGuards(pathNode, guards);
  }
  const segments = [];
  flattenSegments(valNode, guards, segments);
  if (!segments.some(s => s.lit || s.forbid.size > 0)) return false;
  return !payloadCanOccur(segments, payload, trigger);
}

function smtStringLit(s) {
  let out = '"';
  for (const ch of s) {
    const cp = ch.codePointAt(0);
    if (ch === '"') out += '""';
    else if (cp < 0x20 || cp > 0x7e || ch === '\\') out += '\\u{' + cp.toString(16) + '}';
    else out += ch;
  }
  return out + '"';
}

function nodeToSmt(root) {
  if (!root) return '';
  const out = [];
  const stack = [{ kind: 'node', node: root }];
  while (stack.length > 0) {
    const fr = stack.pop();
    if (fr.kind === 'lit') {
      out.push(fr.text);
      continue;
    }
    const n = fr.node;
    if (!n) continue;
    if (n.lit !== undefined) { out.push(smtStringLit(n.lit)); continue; }
    if (n.int !== undefined) { out.push(String(n.int)); continue; }
    if (n.bool !== undefined) { out.push(String(n.bool)); continue; }
    if (n.sym !== undefined) { out.push('|' + n.sym + '|'); continue; }
    out.push('(' + n.op);
    stack.push({ kind: 'lit', text: ')' });
    if (Array.isArray(n.args)) {
      for (let i = n.args.length - 1; i >= 0; i--) {
        stack.push({ kind: 'node', node: n.args[i] });
        stack.push({ kind: 'lit', text: ' ' });
      }
    }
  }
  return out.join('');
}

// SMT text of every top-level opaque segment of `valExpr` that could hold the
// ENTIRE payload (no forbidden character of the segment occurs in it). Asking
// the solver `segment = payload` is a sound strengthening of
// `contains(value, payload)` (any model of the former is a model of the
// latter) and is dramatically easier for Z3 than unconstrained `contains`.
function viableOpaqueSegments(valExpr, payload, pathExpr) {
  if (typeof valExpr !== 'string' || typeof payload !== 'string' || !payload) return [];
  const valNode = parseSmtTree(valExpr);
  if (!valNode || valNode.op !== 'str.++') return [];
  const guards = new Map();
  if (typeof pathExpr === 'string') {
    const pathNode = parseSmtTree(pathExpr);
    if (pathNode) collectCharGuards(pathNode, guards);
  }
  const parts = [];
  const stack = [valNode];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.op === 'str.++') {
      for (let i = n.args.length - 1; i >= 0; i--) stack.push(n.args[i]);
      continue;
    }
    if (n.lit === undefined) parts.push(n);
  }
  const out = [];
  const seen = new Set();
  for (const p of parts) {
    const forbid = forbiddenChars(p, guards);
    let ok = true;
    for (const ch of payload) if (forbid.has(ch)) { ok = false; break; }
    if (!ok) continue;
    const text = nodeToSmt(p);
    if (!seen.has(text)) { seen.add(text); out.push(text); }
  }
  return out;
}

// Extract top-level opaque `(str.replace INNER NEEDLE REPL)` segments from
// `valExpr` where NEEDLE and REPL are concrete strings and NEEDLE is non-empty.
// Used for sound single-replace bypass strengthening (decoy prefix when NEEDLE
// appears in `payload`, or no-op guard when NEEDLE does not).
function singleReplaceSegments(valExpr) {
  if (typeof valExpr !== 'string' || valExpr.indexOf('(str.replace ') < 0) return [];
  const valNode = parseSmtTree(valExpr);
  if (!valNode) return [];
  const out = [];
  const seen = new Set();
  const stack = [valNode];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.op === 'str.++') {
      for (let i = n.args.length - 1; i >= 0; i--) stack.push(n.args[i]);
      continue;
    }
    if (n.op === 'str.replace' && n.args.length === 3 &&
        n.args[1].lit !== undefined && n.args[1].lit.length > 0 &&
        n.args[2].lit !== undefined) {
      const innerExpr = nodeToSmt(n.args[0]);
      const key = innerExpr + '\0' + n.args[1].lit + '\0' + n.args[2].lit;
      if (!seen.has(key)) {
        seen.add(key);
        out.push({
          segExpr: nodeToSmt(n),
          innerExpr,
          needle: n.args[1].lit,
          repl: n.args[2].lit,
        });
      }
    }
  }
  return out;
}

// Extract top-level opaque `(str.replace_all ...)` chains from `valExpr`.
// Each entry carries `{ innerExpr, ops }` where `ops` lists `{ needle, repl }`
// from innermost to outermost. Used for sound exact-preimage strengthening
// (e.g. inverting `replace(/"/g, '\\"')` on `\\";alert(1);//` -> `\";alert(1);//`).
function replaceAllSegments(valExpr) {
  if (typeof valExpr !== 'string' || valExpr.indexOf('(str.replace_all ') < 0) return [];
  const valNode = parseSmtTree(valExpr);
  if (!valNode) return [];
  const out = [];
  const seen = new Set();
  const stack = [valNode];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.op === 'str.++') {
      for (let i = n.args.length - 1; i >= 0; i--) stack.push(n.args[i]);
      continue;
    }
    if (n.op === 'str.replace_all') {
      const ops = [];
      let cur = n;
      while (cur && cur.op === 'str.replace_all' && cur.args.length === 3 &&
             cur.args[1].lit !== undefined && cur.args[1].lit.length > 0 &&
             cur.args[2].lit !== undefined) {
        ops.unshift({ needle: cur.args[1].lit, repl: cur.args[2].lit });
        cur = cur.args[0];
      }
      if (ops.length > 0) {
        const innerExpr = nodeToSmt(cur);
        const key = innerExpr + '\0' + ops.map(o => o.needle + '\x01' + o.repl).join('\x02');
        if (!seen.has(key)) {
          seen.add(key);
          out.push({ segExpr: nodeToSmt(n), innerExpr, ops });
        }
      }
    }
  }
  return out;
}

// --- 2. Concrete SMT evaluation delegated to `SMT.evalSmtString` ------------

// --- 3. HTML execution oracle -----------------------------------------------

// Event handlers that fire WITHOUT user interaction for a given element.
const AUTO_LOAD_TAGS = new Set(['svg', 'body', 'iframe', 'frameset', 'object', 'embed', 'style', 'link']);
const ANIMATION_TAGS = new Set(['animate', 'set', 'animatetransform', 'animatemotion']);

const EXECUTABLE_SCRIPT_TYPES = new Set([
  '', 'module',
  'text/javascript', 'application/javascript', 'application/ecmascript',
  'application/x-ecmascript', 'application/x-javascript', 'text/ecmascript',
  'text/javascript1.0', 'text/javascript1.1', 'text/javascript1.2',
  'text/javascript1.3', 'text/javascript1.4', 'text/javascript1.5',
  'text/jscript', 'text/livescript', 'text/x-ecmascript', 'text/x-javascript',
]);

const DATA_IFRAME_MIMES = new Set(['text/html', 'application/xhtml+xml', 'image/svg+xml']);
const DATA_OBJECT_MIMES = new Set(['text/html', 'application/xhtml+xml', 'image/svg+xml']);

function attrMap(tok) {
  const m = Object.create(null);
  for (const a of tok.attrs || []) {
    if (!(a.name in m)) m[a.name] = a.value == null ? '' : String(a.value);
  }
  return m;
}

function isFocusableElement(tag, attrs) {
  if ('tabindex' in attrs && String(attrs.tabindex).trim() !== '' && /^-?\d+$/.test(String(attrs.tabindex).trim())) {
    return true;
  }
  if ('contenteditable' in attrs && String(attrs.contenteditable).trim().toLowerCase() !== 'false') {
    return true;
  }
  if (tag === 'input') {
    return String(attrs.type || '').trim().toLowerCase() !== 'hidden' && !('disabled' in attrs);
  }
  if (tag === 'select' || tag === 'textarea' || tag === 'button') {
    return !('disabled' in attrs);
  }
  if (tag === 'a' || tag === 'area') {
    return 'href' in attrs;
  }
  if (tag === 'audio' || tag === 'video') {
    return 'controls' in attrs;
  }
  if (tag === 'iframe' || tag === 'summary') {
    return true;
  }
  return false;
}

function handlerAutoFires(tag, event, attrs, scriptsRun) {
  if ((event === 'onfocus' || event === 'onfocusin') && 'autofocus' in attrs) {
    return isFocusableElement(tag, attrs);
  }
  if (event === 'onerror') {
    if (tag === 'img') return 'src' in attrs || 'srcset' in attrs;
    if (tag === 'image') return 'href' in attrs || 'xlink:href' in attrs || 'src' in attrs;
    if (tag === 'input') return String(attrs.type || '').toLowerCase() === 'image' && 'src' in attrs;
    if (tag === 'object') return 'data' in attrs;
    if (tag === 'video' || tag === 'audio' || tag === 'source' || tag === 'track') return 'src' in attrs;
    if (tag === 'script' && scriptsRun) return 'src' in attrs;
    return false;
  }
  if (event === 'onload') {
    if (tag === 'link') {
      return 'rel' in attrs && attrs.rel.trim() !== '' && 'href' in attrs && attrs.href.trim() !== '';
    }
    return AUTO_LOAD_TAGS.has(tag);
  }
  if (event === 'onbegin' && ANIMATION_TAGS.has(tag)) return true;
  if (event === 'ontoggle' && tag === 'details' && 'open' in attrs) return true;
  if (event === 'onstart' && tag === 'marquee') return true;
  if (event === 'oncontentvisibilityautostatechange') return true;
  if (event === 'onanimationstart') return true;
  return false;
}

function isExecutableScriptType(attrs) {
  if (!('type' in attrs)) return true;
  const raw = String(attrs.type || '').split(';')[0].trim().toLowerCase();
  return EXECUTABLE_SCRIPT_TYPES.has(raw);
}

function isJavascriptUrlExecutes(v) {
  const body = HTML.javascriptUrlBody(v);
  if (body === null) return false;
  return jsCodePocExecutes(body) === true;
}

function decodeDataUrl(v, allowedMimes) {
  const cleaned = String(v == null ? '' : v)
    .replace(/[\t\n\r]/g, '')
    .replace(/^[\u0000-\u0020]+|[\u0000-\u0020]+$/g, '');
  if (cleaned.length < 5 || cleaned.slice(0, 5).toLowerCase() !== 'data:') return null;
  const comma = cleaned.indexOf(',');
  if (comma < 0) return null;
  const meta = cleaned.slice(5, comma);
  const rawPayload = cleaned.slice(comma + 1);
  const metaParts = meta.split(';');
  const mime = (metaParts[0] || '').trim().toLowerCase();
  if (!allowedMimes.has(mime)) return null;
  const isBase64 = metaParts.slice(1).some(p => p.trim().toLowerCase() === 'base64');
  if (isBase64) {
    const pctDec = rawPayload.indexOf('%') >= 0 ? (SMT.decodePercentUtf8(rawPayload, false) || rawPayload) : rawPayload;
    return SMT.decodeBase64Latin1(pctDec.replace(/\s+/g, ''));
  }
  const decoded = SMT.decodePercentUtf8(rawPayload, false);
  return decoded !== null ? decoded : rawPayload;
}

// Does `html` (assigned via `exploitName`'s sink) execute the alert(1) canary?
//   'html-innerHTML'      — fragment parsing; <script>, <body>/<head>/<html> are inert.
//   'html-document-write' — streaming parser; <script> executes.
function htmlPocExecutes(rootHtml, rootExploitName, rootDepth) {
  if (typeof rootHtml !== 'string') return null;
  const worklist = [{ html: rootHtml, exploitName: rootExploitName, depth: rootDepth || 0 }];
  while (worklist.length > 0) {
    const cur = worklist.pop();
    const html = cur.html;
    const exploitName = cur.exploitName;
    const depth = cur.depth;
    if (typeof html !== 'string') continue;
    const isFragment = exploitName === 'html-innerHTML' ||
      exploitName === 'innerHTML' ||
      exploitName === 'outerHTML' ||
      exploitName === 'insertAdjacentHTML';
    const scriptsRun = !isFragment;
    const tokens = HTML.tokenize(html, { context: scriptsRun ? '#document' : 'div' });
    let templateDepth = 0;
    let inSelect = false;

    for (let k = 0; k < tokens.length; k++) {
      const tok = tokens[k];
      if (tok.type === 'end') {
        if (tok.tagName === 'template' && templateDepth > 0) templateDepth--;
        if (tok.tagName === 'select' && templateDepth === 0) inSelect = false;
        continue;
      }
      if (tok.type !== 'start' && tok.type !== 'self') continue;
      const tag = tok.tagName;
      if (tag === 'template') {
        if (tok.type === 'start' && !tok.ignored && !tok.inert) templateDepth++;
        continue;
      }
      if (templateDepth > 0 || tok.inert || tok.ignored) continue;
      if (isFragment && (tag === 'body' || tag === 'head' || tag === 'html')) continue;

      if (inSelect) {
        if (tag === 'select') {
          inSelect = false;
          continue;
        }
        if (tag === 'input' || tag === 'keygen' || tag === 'textarea') {
          inSelect = false;
        } else if (tag !== 'script' && tag !== 'option' && tag !== 'optgroup' && tag !== 'hr') {
          continue;
        }
      }

      const attrs = attrMap(tok);
      if (tag === 'script' && scriptsRun) {
        const hasExternalSrc = tok.ns === 'svg'
          ? ('href' in attrs || 'xlink:href' in attrs)
          : ('src' in attrs);
        if (!hasExternalSrc && isExecutableScriptType(attrs)) {
          let bodyText = '';
          for (let j = k + 1; j < tokens.length; j++) {
            const nt = tokens[j];
            if (nt.type === 'end' && nt.tagName === 'script') break;
            if (nt.type === 'text' || nt.type === 'cdata') bodyText += String(nt.value || '');
          }
          if (bodyText && jsCodePocExecutes(bodyText) === true) return true;
        }
      }
      for (const name of Object.keys(attrs)) {
        if (name.startsWith('on') && attrs[name].indexOf('alert') >= 0 &&
            handlerAutoFires(tag, name, attrs, scriptsRun) &&
            jsCodePocExecutes(attrs[name]) === true) {
          return true;
        }
      }
      if (tag === 'iframe' && 'srcdoc' in attrs && depth < 3) {
        worklist.push({ html: attrs.srcdoc, exploitName: 'html-document-write', depth: depth + 1 });
      }
      if ((tag === 'iframe' || tag === 'frame' || tag === 'embed') && 'src' in attrs) {
        if (isJavascriptUrlExecutes(attrs.src)) return true;
        if (depth < 3) {
          const dataDoc = decodeDataUrl(attrs.src, DATA_IFRAME_MIMES);
          if (dataDoc !== null) {
            worklist.push({ html: dataDoc, exploitName: 'html-document-write', depth: depth + 1 });
          }
        }
      }
      if (tag === 'object' && 'data' in attrs) {
        if (isJavascriptUrlExecutes(attrs.data)) return true;
        if (depth < 3) {
          const dataDoc = decodeDataUrl(attrs.data, DATA_OBJECT_MIMES);
          if (dataDoc !== null) {
            worklist.push({ html: dataDoc, exploitName: 'html-document-write', depth: depth + 1 });
          }
        }
      }
      if (tag === 'select' && tok.type === 'start') {
        inSelect = true;
      }
    }
  }
  return false;
}

function _freezeSet(items) {
  const s = new Set(items);
  const reject = () => { throw new TypeError('Cannot mutate a frozen Set'); };
  Object.defineProperties(s, {
    add: { value: reject, enumerable: false, configurable: false, writable: false },
    delete: { value: reject, enumerable: false, configurable: false, writable: false },
    clear: { value: reject, enumerable: false, configurable: false, writable: false },
  });
  return Object.freeze(s);
}

const _HTML_ORACLE_EXPLOIT_LIST = Object.freeze(['html-innerHTML', 'html-document-write', 'svg-xml']);
const HTML_ORACLE_EXPLOITS = new Set(_HTML_ORACLE_EXPLOIT_LIST);
const PUBLIC_HTML_ORACLE_EXPLOITS = _freezeSet(_HTML_ORACLE_EXPLOIT_LIST);

// --- 4. Static HTML slot context classification & attempt ordering ----------
//
// Substitutes unique sentinel markers for opaque segments of `valExpr` and
// tokenizes with the project HTML tokenizer to identify which HTML context(s)
// the attacker-controlled slot lands in (body text, double/single/unquoted
// attribute, URL attribute on iframe/embed/object, raw-text element, comment).
// Used ONLY to reorder TypeDB exploit attempts so context-appropriate shapes
// are tried on the first Z3 call (100% sound — no attempt is ever dropped).

const RAW_HTML_TAGS = new Set(['script', 'style', 'textarea', 'title', 'iframe', 'noscript', 'xmp', 'noembed', 'noframes', 'plaintext']);
const SLOT_MARKER_PREFIX = 'jsanalyzeslot';
const SLOT_MARKER_RE = /jsanalyzeslot(\d+)end/g;

function buildTemplateWithSlots(valNode) {
  const parts = [];
  const slotNodes = [];
  let hasLit = false;
  const stack = [valNode];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.lit !== undefined) {
      if (n.lit.length) hasLit = true;
      parts.push(n.lit);
      continue;
    }
    if (n.op === 'str.++') {
      for (let i = n.args.length - 1; i >= 0; i--) stack.push(n.args[i]);
      continue;
    }
    const idx = slotNodes.length;
    slotNodes.push(n);
    parts.push(SLOT_MARKER_PREFIX + idx + 'end');
  }
  return { templateStr: parts.join(''), slotNodes, hasLit };
}

function classifyHtmlContexts(valExpr) {
  if (typeof valExpr !== 'string') return [];
  const valNode = parseSmtTree(valExpr);
  if (!valNode) return [];
  const { templateStr, slotNodes, hasLit } = buildTemplateWithSlots(valNode);
  if (!hasLit || slotNodes.length === 0) return [{ kind: 'body' }];

  const tokens = HTML.tokenize(templateStr);
  const contexts = [];
  for (let k = 0; k < tokens.length; k++) {
    const tok = tokens[k];
    if (tok.type === 'text' && String(tok.value).indexOf(SLOT_MARKER_PREFIX) >= 0) {
      const prev = k > 0 ? tokens[k - 1] : null;
      if (prev && prev.type === 'start' && RAW_HTML_TAGS.has(prev.tagName)) {
        contexts.push({ kind: 'raw', tag: prev.tagName });
      } else {
        contexts.push({ kind: 'body' });
      }
    } else if (tok.type === 'comment' && String(tok.value).indexOf(SLOT_MARKER_PREFIX) >= 0) {
      contexts.push({ kind: 'comment' });
    } else if (tok.type === 'start' || tok.type === 'self') {
      if (String(tok.tagName || '').indexOf(SLOT_MARKER_PREFIX) >= 0) {
        contexts.push({ kind: 'tag-name' });
      }
      const attrs = attrMap(tok);
      for (const a of tok.attrs || []) {
        if (String(a.name || '').indexOf(SLOT_MARKER_PREFIX) >= 0) {
          contexts.push({ kind: 'attr-name', tag: tok.tagName });
        }
        if (String(a.value == null ? '' : a.value).indexOf(SLOT_MARKER_PREFIX) >= 0) {
          const isJsUrlAttr =
            ((tok.tagName === 'iframe' || tok.tagName === 'frame' || tok.tagName === 'embed') && a.name === 'src') ||
            (tok.tagName === 'object' && a.name === 'data');
          contexts.push({
            kind: 'attr',
            tag: tok.tagName,
            attr: a.name,
            quoted: a.quoted || null,
            hasAutoErrorSrc: handlerAutoFires(tok.tagName, 'onerror', attrs),
            isJsUrlAttr,
          });
        }
      }
    }
  }
  return contexts;
}

// Sound fast-path proof: returns true ONLY when
//   (1) every symbolic slot in `valExpr` sits strictly in HTML body Data state
//       (not inside any open tag, attribute, tag/attr name, comment, or raw/script tag),
//   (2) every symbolic slot provably cannot emit `<` (via `str.replace_all` or
//       path guards such as `not(contains(T, "<"))` / `indexOf("<") === -1`), and
//   (3) the surrounding literal markup itself does not already execute.
// Under these conditions, NO HTML payload (tag-based or attribute-breakout) can
// ever execute in the rendered markup — avoiding pointless Z3 solver calls.
function htmlSlotsProvablyInert(valExpr, pathExpr, exploitName) {
  if (!HTML_ORACLE_EXPLOITS.has(exploitName)) return false;
  const valNode = parseSmtTree(valExpr);
  if (!valNode) return false;
  const { templateStr, slotNodes } = buildTemplateWithSlots(valNode);
  if (slotNodes.length === 0) return false;
  const guards = new Map();
  if (pathExpr) collectCharGuards(parseSmtTree(pathExpr), guards);
  for (let i = 0; i < slotNodes.length; i++) {
    if (!forbiddenChars(slotNodes[i], guards).has('<')) return false;
  }
  if (htmlPocExecutes(templateStr, exploitName) !== false) return false;
  const tokens = HTML.tokenize(templateStr);
  let openRawTag = null;
  const safeSlots = new Set();
  for (let k = 0; k < tokens.length; k++) {
    const tok = tokens[k];
    if (tok.type === 'start') {
      if (String(tok.tagName || '').indexOf(SLOT_MARKER_PREFIX) >= 0) return false;
      for (const a of tok.attrs || []) {
        if (String(a.name || '').indexOf(SLOT_MARKER_PREFIX) >= 0) return false;
        if (String(a.value == null ? '' : a.value).indexOf(SLOT_MARKER_PREFIX) >= 0) return false;
      }
      if (!openRawTag && RAW_HTML_TAGS.has(tok.tagName)) openRawTag = tok.tagName;
      continue;
    }
    if (tok.type === 'self') {
      if (String(tok.tagName || '').indexOf(SLOT_MARKER_PREFIX) >= 0) return false;
      for (const a of tok.attrs || []) {
        if (String(a.name || '').indexOf(SLOT_MARKER_PREFIX) >= 0) return false;
        if (String(a.value == null ? '' : a.value).indexOf(SLOT_MARKER_PREFIX) >= 0) return false;
      }
      continue;
    }
    if (tok.type === 'end') {
      if (String(tok.tagName || '').indexOf(SLOT_MARKER_PREFIX) >= 0) return false;
      if (openRawTag && tok.tagName === openRawTag) openRawTag = null;
      continue;
    }
    if (tok.type === 'comment' || tok.type === 'doctype') {
      if (String(tok.value || '').indexOf(SLOT_MARKER_PREFIX) >= 0) return false;
      continue;
    }
    if (tok.type === 'text') {
      const txt = String(tok.value || '');
      if (txt.indexOf(SLOT_MARKER_PREFIX) < 0) continue;
      if (tok.raw || openRawTag) return false;
      const prev = k > 0 ? tokens[k - 1] : null;
      if (prev && prev.type === 'start' && RAW_HTML_TAGS.has(prev.tagName)) return false;
      if (prev && prev.type === 'text' && /<[!/?]?$/.test(String(prev.value || ''))) return false;
      SLOT_MARKER_RE.lastIndex = 0;
      let m;
      while ((m = SLOT_MARKER_RE.exec(txt)) !== null) {
        const before = txt.slice(0, m.index);
        if (/<[!/?]?$/.test(before)) return false;
        safeSlots.add(Number(m[1]));
      }
    }
  }
  return safeSlots.size === slotNodes.length;
}

function attemptPriorityForContexts(attempt, contexts) {
  if (!contexts || contexts.length === 0) return 5;
  const p = String(attempt.payload || '');
  let best = 5;
  for (const c of contexts) {
    if (c.kind === 'body') {
      if (p.startsWith('<') && !p.startsWith('</')) best = Math.min(best, 0);
      else best = Math.min(best, 4);
    } else if (c.kind === 'comment') {
      if (p.startsWith('-->')) best = Math.min(best, 0);
    } else if (c.kind === 'raw') {
      if (p.toLowerCase().startsWith('</' + c.tag + '>')) best = Math.min(best, 0);
    } else if (c.kind === 'attr') {
      if (c.attr && c.attr.startsWith('on') && attempt.name === 'html-squote-arith') {
        best = Math.min(best, 0);
      } else if (c.isJsUrlAttr && p.toLowerCase().startsWith('javascript:')) {
        best = Math.min(best, 0);
      }
      if (c.quoted === '"') {
        if (p.startsWith('">')) best = Math.min(best, 0);
        else if (p.startsWith('" ') && p.indexOf('onerror') >= 0) {
          best = Math.min(best, c.hasAutoErrorSrc ? 0 : 3);
        } else if (p.startsWith('" ')) {
          best = Math.min(best, 1);
        }
      } else if (c.quoted === "'") {
        if (p.startsWith("'>")) best = Math.min(best, 0);
        else if (p.startsWith("' ")) best = Math.min(best, 1);
      } else {
        if (p.indexOf('autofocus') >= 0 && !p.startsWith('"') && !p.startsWith("'")) {
          best = Math.min(best, 0);
        } else if (p.startsWith('<')) {
          best = Math.min(best, 2);
        }
      }
    }
  }
  return best;
}

function prioritizeHtmlAttempts(attempts, valExpr) {
  if (!Array.isArray(attempts) || attempts.length <= 1 || typeof valExpr !== 'string') {
    return attempts;
  }
  const contexts = classifyHtmlContexts(valExpr);
  if (contexts.length === 0) return attempts;
  return attempts
    .map((a, idx) => ({ a, idx, prio: attemptPriorityForContexts(a, contexts) }))
    .sort((x, y) => (x.prio - y.prio) || (x.idx - y.idx))
    .map(x => x.a);
}

// --- 5. JS code context oracle & attempt prioritizer ------------------------
//
// Concrete post-solve oracle for `eval`, `new Function`, `setTimeout(str)`,
// `setInterval(str)`, and inline event-handler attributes (`js-expression`).
// Parses the evaluated JS code string with the engine's iterative parser and
// walks the ESTree AST iteratively to verify that an executed `alert(1)` call
// actually exists (rejecting syntax errors, code trapped inside string
// literals/comments, and uninvoked function declarations).

const _JS_ORACLE_EXPLOIT_LIST = Object.freeze(['js-expression']);
const JS_ORACLE_EXPLOITS = new Set(_JS_ORACLE_EXPLOIT_LIST);
const PUBLIC_JS_ORACLE_EXPLOITS = _freezeSet(_JS_ORACLE_EXPLOIT_LIST);

const GLOBAL_ALERT_HOSTS = new Set(['window', 'self', 'globalThis', 'top', 'parent']);

function unwrapSequenceCallee(expr) {
  let cur = expr;
  while (cur && cur.type === 'SequenceExpression' &&
         Array.isArray(cur.expressions) && cur.expressions.length > 0) {
    cur = cur.expressions[cur.expressions.length - 1];
  }
  return cur;
}

function memberPropName(node) {
  if (!node || node.type !== 'MemberExpression') return null;
  if (!node.computed && node.property && node.property.type === 'Identifier') {
    return node.property.name;
  }
  if (node.computed && node.property) {
    if (node.property.type === 'Literal' && typeof node.property.value === 'string') {
      return node.property.value;
    }
    if (node.property.type === 'TemplateLiteral' &&
        Array.isArray(node.property.expressions) && node.property.expressions.length === 0 &&
        Array.isArray(node.property.quasis) && node.property.quasis.length === 1) {
      const q = node.property.quasis[0];
      return q && q.value ? (q.value.cooked != null ? q.value.cooked : q.value.raw) : null;
    }
  }
  return null;
}

function isNamedGlobalCallee(callee, name) {
  const c = unwrapSequenceCallee(callee);
  if (!c) return false;
  if (c.type === 'Identifier' && c.name === name) return true;
  if (c.type === 'MemberExpression' &&
      c.object && c.object.type === 'Identifier' &&
      GLOBAL_ALERT_HOSTS.has(c.object.name) &&
      memberPropName(c) === name) {
    return true;
  }
  return false;
}

function inspectAlertCanaryCall(node) {
  if (!node) return null;
  if (node.type === 'TaggedTemplateExpression') {
    if (!isNamedGlobalCallee(node.tag, 'alert')) return null;
    const quasis = node.quasi && node.quasi.quasis;
    if (Array.isArray(quasis) && quasis.length >= 1 && quasis[0] && quasis[0].value) {
      const raw = quasis[0].value.cooked != null ? quasis[0].value.cooked : quasis[0].value.raw;
      return String(raw) === '1' ? 'hit' : null;
    }
    return null;
  }
  if (node.type !== 'CallExpression') return null;
  const callee = node.callee;
  const args = node.arguments || [];
  if (isNamedGlobalCallee(callee, 'alert')) {
    if (args.length >= 1 && args[0] &&
        args[0].type === 'Literal' && (args[0].value === 1 || args[0].value === '1')) {
      return 'hit';
    }
    return null;
  }
  // `Function("alert(1)")()` / `new Function("alert(1)")()` / `window.Function("alert(1)")()`
  if (callee &&
      (callee.type === 'CallExpression' || callee.type === 'NewExpression') &&
      isNamedGlobalCallee(callee.callee, 'Function')) {
    const fArgs = callee.arguments || [];
    const bodyArg = fArgs.length > 0 ? fArgs[fArgs.length - 1] : null;
    if (bodyArg && bodyArg.type === 'Literal' && typeof bodyArg.value === 'string') {
      return { code: bodyArg.value, allowReturn: true };
    }
  }
  // Direct `eval("alert(1)")`
  if (isNamedGlobalCallee(callee, 'eval') &&
      args.length >= 1 && args[0] && args[0].type === 'Literal' && typeof args[0].value === 'string') {
    return { code: args[0].value, allowReturn: false };
  }
  return null;
}

function constTruthiness(rootExpr) {
  let expr = rootExpr;
  let negate = false;
  while (expr && typeof expr === 'object' && expr.type === 'UnaryExpression' && expr.operator === '!') {
    negate = !negate;
    expr = expr.argument;
  }
  if (!expr || typeof expr !== 'object') return null;
  let val = null;
  if (expr.type === 'Literal') {
    val = expr.regex ? true : Boolean(expr.value);
  } else if (expr.type === 'Identifier' && expr.name === 'undefined') {
    val = false;
  } else if (expr.type === 'UnaryExpression' && expr.operator === 'void') {
    // Only side-effect-free literals can be safely folded without skipping operand execution.
    if (expr.argument && expr.argument.type === 'Literal') val = false;
  }
  return val === null ? null : (negate ? !val : val);
}

function isDefinitelyNonNullishConst(expr) {
  if (!expr || typeof expr !== 'object') return false;
  if (expr.type === 'Literal') return expr.value !== null && expr.value !== undefined;
  return false;
}

function hasTopLevelReturn(ast) {
  const stack = [ast];
  while (stack.length > 0) {
    const node = stack.pop();
    if (!node || typeof node !== 'object') continue;
    if (node.type === 'ReturnStatement') return true;
    if (node.type === 'FunctionDeclaration' ||
        node.type === 'FunctionExpression' ||
        node.type === 'ArrowFunctionExpression') {
      continue;
    }
    const keys = Object.keys(node);
    for (let i = 0; i < keys.length; i++) {
      const k = keys[i];
      if (k === 'type' || k === 'start' || k === 'end' || k === 'loc' || k === 'range') continue;
      const v = node[k];
      if (!v || typeof v !== 'object') continue;
      if (Array.isArray(v)) {
        for (let j = 0; j < v.length; j++) {
          if (v[j] && typeof v[j] === 'object' && v[j].type) stack.push(v[j]);
        }
      } else if (v.type) {
        stack.push(v);
      }
    }
  }
  return false;
}

function isAbruptTerminator(stmt) {
  if (!stmt) return false;
  return stmt.type === 'ReturnStatement' ||
    stmt.type === 'ThrowStatement' ||
    stmt.type === 'BreakStatement' ||
    stmt.type === 'ContinueStatement';
}

// Does `code` parse as valid JavaScript and execute `alert(1)`?
// Uses the engine's own iterative JS parser (`parseJs` from `src/index.js`).
// Returns `true` if valid and executes `alert(1)`, `false` otherwise.
// Strictly iterative: nested `eval("...")` / `Function("...")()` bodies are
// queued onto an explicit work stack rather than recursing on the JS call stack.
function jsCodePocExecutes(code, opts) {
  if (typeof code !== 'string') return null;
  if (typeof parseJs !== 'function') return null;
  const pending = [{ code, allowReturn: !!(opts && opts.allowReturn) }];
  const seen = new Set();

  while (pending.length > 0) {
    const cur = pending.pop();
    const visitKey = (cur.allowReturn ? '1:' : '0:') + cur.code;
    if (seen.has(visitKey)) continue;
    seen.add(visitKey);
    let ast = null;
    try {
      ast = parseJs(cur.code, '<poc>.js');
    } catch (_) {
      continue;
    }
    if (!ast) continue;
    if (!cur.allowReturn && hasTopLevelReturn(ast)) continue;

    // Iterative AST walk over reachable executed regions. Bodies of uninvoked
    // FunctionDeclaration / FunctionExpression / ArrowFunctionExpression are
    // NOT entered unless immediately invoked as an IIFE; obviously dead branches
    // (`if (false) ...`, `false && ...`, statements after `return`/`throw`) are skipped.
    const stack = [{ node: ast, inFunc: false }];
    while (stack.length > 0) {
      const item = stack.pop();
      const node = item.node;
      if (!node || typeof node !== 'object') continue;
      if (!cur.allowReturn && !item.inFunc && node.type === 'ReturnStatement') break;
      const canary = inspectAlertCanaryCall(node);
      if (canary === 'hit') return true;
      if (canary && typeof canary === 'object') {
        pending.push(canary);
      }

      if (node.type === 'Program' || node.type === 'BlockStatement') {
        const list = Array.isArray(node.body) ? node.body : [];
        let endIdx = list.length;
        for (let i = 0; i < list.length; i++) {
          if (isAbruptTerminator(list[i])) {
            endIdx = i + 1;
            break;
          }
        }
        for (let i = endIdx - 1; i >= 0; i--) {
          if (list[i] && typeof list[i] === 'object' && list[i].type) {
            stack.push({ node: list[i], inFunc: item.inFunc });
          }
        }
        continue;
      }

      if (node.type === 'SwitchCase') {
        if (node.test && node.test.type) stack.push({ node: node.test, inFunc: item.inFunc });
        const list = Array.isArray(node.consequent) ? node.consequent : [];
        let endIdx = list.length;
        for (let i = 0; i < list.length; i++) {
          if (isAbruptTerminator(list[i])) {
            endIdx = i + 1;
            break;
          }
        }
        for (let i = endIdx - 1; i >= 0; i--) {
          if (list[i] && typeof list[i] === 'object' && list[i].type) {
            stack.push({ node: list[i], inFunc: item.inFunc });
          }
        }
        continue;
      }

      if (node.type === 'IfStatement' || node.type === 'ConditionalExpression') {
        const tv = constTruthiness(node.test);
        if (tv !== true && node.alternate && node.alternate.type) {
          stack.push({ node: node.alternate, inFunc: item.inFunc });
        }
        if (tv !== false && node.consequent && node.consequent.type) {
          stack.push({ node: node.consequent, inFunc: item.inFunc });
        }
        if (node.test && node.test.type) {
          stack.push({ node: node.test, inFunc: item.inFunc });
        }
        continue;
      }

      if (node.type === 'WhileStatement') {
        const tv = constTruthiness(node.test);
        if (tv !== false && node.body && node.body.type) {
          stack.push({ node: node.body, inFunc: item.inFunc });
        }
        if (node.test && node.test.type) {
          stack.push({ node: node.test, inFunc: item.inFunc });
        }
        continue;
      }

      if (node.type === 'ForStatement') {
        const tv = node.test ? constTruthiness(node.test) : null;
        if (tv !== false) {
          if (node.update && node.update.type) stack.push({ node: node.update, inFunc: item.inFunc });
          if (node.body && node.body.type) stack.push({ node: node.body, inFunc: item.inFunc });
        }
        if (node.test && node.test.type) stack.push({ node: node.test, inFunc: item.inFunc });
        if (node.init && node.init.type) stack.push({ node: node.init, inFunc: item.inFunc });
        continue;
      }

      if (node.type === 'LogicalExpression') {
        const lv = constTruthiness(node.left);
        let visitRight = true;
        if (node.operator === '&&' && lv === false) visitRight = false;
        else if (node.operator === '||' && lv === true) visitRight = false;
        else if (node.operator === '??' && isDefinitelyNonNullishConst(node.left)) visitRight = false;
        if (visitRight && node.right && node.right.type) {
          stack.push({ node: node.right, inFunc: item.inFunc });
        }
        if (node.left && node.left.type) {
          stack.push({ node: node.left, inFunc: item.inFunc });
        }
        continue;
      }

      if (node.type === 'CallExpression' && node.callee &&
          (node.callee.type === 'FunctionExpression' || node.callee.type === 'ArrowFunctionExpression')) {
        if (node.callee.body) stack.push({ node: node.callee.body, inFunc: true });
        if (Array.isArray(node.arguments)) {
          for (let i = 0; i < node.arguments.length; i++) stack.push({ node: node.arguments[i], inFunc: item.inFunc });
        }
        continue;
      }
      if (node.type === 'FunctionDeclaration' ||
          node.type === 'FunctionExpression' ||
          node.type === 'ArrowFunctionExpression') {
        continue;
      }

      const keys = Object.keys(node);
      for (let i = 0; i < keys.length; i++) {
        const k = keys[i];
        if (k === 'type' || k === 'start' || k === 'end' || k === 'loc' || k === 'range') continue;
        const v = node[k];
        if (!v || typeof v !== 'object') continue;
        if (Array.isArray(v)) {
          for (let j = 0; j < v.length; j++) {
            if (v[j] && typeof v[j] === 'object' && v[j].type) stack.push({ node: v[j], inFunc: item.inFunc });
          }
        } else if (v.type) {
          stack.push({ node: v, inFunc: item.inFunc });
        }
      }
    }
  }
  return false;
}

const REGEX_PRECEDING_KEYWORDS = new Set([
  'return', 'throw', 'case', 'typeof', 'void', 'delete',
  'in', 'instanceof', 'new', 'of', 'await', 'yield', 'else', 'do',
]);

const STMT_HEADER_KEYWORDS = new Set(['if', 'while', 'for', 'with']);

const REGEX_PRECEDING_PUNCT = new Set([
  ';', '(', ',', '=', ':', '[', '{', '?', '!', '&', '|', '^', '~', '+', '-', '*', '%', '<', '>',
]);

function isJsIdentStart(ch) {
  const c = ch.charCodeAt(0);
  return (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c === 95 || c === 36;
}

function isJsIdentPart(ch) {
  const c = ch.charCodeAt(0);
  return isJsIdentStart(ch) || (c >= 48 && c <= 57);
}

// Classify the JS lexical context(s) of every symbolic slot in `valExpr`.
// Tracks strings, templates, comments, AND JS RegExp literals `/.../` (with
// character classes `[...]` and previous-token disambiguation vs division).
function classifyJsContexts(valExpr) {
  if (typeof valExpr !== 'string') return [];
  const valNode = parseSmtTree(valExpr);
  if (!valNode) return [];
  const { templateStr, slotNodes, hasLit } = buildTemplateWithSlots(valNode);
  if (!hasLit || slotNodes.length === 0) return [{ kind: 'top', inCall: false }];

  const contexts = [];
  let state = 'code'; // 'code' | 'dquote' | 'squote' | 'template' | 'line-comment' | 'block-comment' | 'regex'
  let inRegexClass = false;
  let expectExpr = true;
  let afterDot = false;
  let lastIdent = null;
  let parenDepth = 0;
  const parenHeaderStack = [];
  const tplBraceStack = [];
  let braceDepth = 0;
  let i = 0;
  const n = templateStr.length;

  while (i < n) {
    if (templateStr.startsWith(SLOT_MARKER_PREFIX, i)) {
      const m = templateStr.slice(i).match(/^jsanalyzeslot\d+end/);
      if (m) {
        if (state === 'dquote') contexts.push({ kind: 'dquote', inCall: parenDepth > 0 });
        else if (state === 'squote') contexts.push({ kind: 'squote', inCall: parenDepth > 0 });
        else if (state === 'template') contexts.push({ kind: 'template', inCall: parenDepth > 0 });
        else if (state === 'line-comment') contexts.push({ kind: 'line-comment', inCall: parenDepth > 0 });
        else if (state === 'block-comment') contexts.push({ kind: 'block-comment', inCall: parenDepth > 0 });
        else if (state === 'regex') contexts.push({ kind: 'regex', inCall: parenDepth > 0 });
        else {
          contexts.push({ kind: parenDepth > 0 ? 'expr' : 'top', inCall: parenDepth > 0 });
          expectExpr = false;
          afterDot = false;
          lastIdent = null;
        }
        i += m[0].length;
        continue;
      }
    }
    const ch = templateStr[i];
    const nx = i + 1 < n ? templateStr[i + 1] : '';
    if (state === 'dquote') {
      if (ch === '\\') { i += 2; continue; }
      if (ch === '"' || ch === '\n' || ch === '\r') {
        state = 'code';
        expectExpr = false;
      }
      i++;
      continue;
    }
    if (state === 'squote') {
      if (ch === '\\') { i += 2; continue; }
      if (ch === "'" || ch === '\n' || ch === '\r') {
        state = 'code';
        expectExpr = false;
      }
      i++;
      continue;
    }
    if (state === 'template') {
      if (ch === '\\') { i += 2; continue; }
      if (ch === '`') { state = 'code'; expectExpr = false; i++; continue; }
      if (ch === '$' && nx === '{') {
        tplBraceStack.push(braceDepth);
        braceDepth++;
        state = 'code';
        expectExpr = true;
        afterDot = false;
        lastIdent = null;
        i += 2;
        continue;
      }
      i++;
      continue;
    }
    if (state === 'line-comment') {
      if (ch === '\n' || ch === '\r') state = 'code';
      i++;
      continue;
    }
    if (state === 'block-comment') {
      if (ch === '*' && nx === '/') { state = 'code'; i += 2; continue; }
      i++;
      continue;
    }
    if (state === 'regex') {
      if (ch === '\\') { i += 2; continue; }
      if (ch === '\n' || ch === '\r') {
        state = 'code';
        inRegexClass = false;
        expectExpr = true;
        i++;
        continue;
      }
      if (inRegexClass) {
        if (ch === ']') inRegexClass = false;
        i++;
        continue;
      }
      if (ch === '[') { inRegexClass = true; i++; continue; }
      if (ch === '/') {
        i++;
        while (i < n && /[a-zA-Z]/.test(templateStr[i])) i++;
        state = 'code';
        expectExpr = false;
        afterDot = false;
        lastIdent = null;
        continue;
      }
      i++;
      continue;
    }

    // state === 'code'
    if (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r' || ch === '\f' || ch === '\v') {
      i++;
      continue;
    }
    if (ch === '"') { state = 'dquote'; afterDot = false; lastIdent = null; i++; continue; }
    if (ch === "'") { state = 'squote'; afterDot = false; lastIdent = null; i++; continue; }
    if (ch === '`') { state = 'template'; afterDot = false; lastIdent = null; i++; continue; }
    if (ch === '/' && nx === '/') { state = 'line-comment'; i += 2; continue; }
    if (ch === '/' && nx === '*') { state = 'block-comment'; i += 2; continue; }
    if (ch === '/') {
      if (expectExpr) {
        state = 'regex';
        inRegexClass = false;
        afterDot = false;
        lastIdent = null;
        i++;
        continue;
      }
      expectExpr = true;
      afterDot = false;
      lastIdent = null;
      i++;
      continue;
    }
    if (ch === '(') {
      parenDepth++;
      parenHeaderStack.push(lastIdent !== null && STMT_HEADER_KEYWORDS.has(lastIdent));
      expectExpr = true;
      afterDot = false;
      lastIdent = null;
      i++;
      continue;
    }
    if (ch === ')') {
      if (parenDepth > 0) parenDepth--;
      const wasHeader = parenHeaderStack.length > 0 ? parenHeaderStack.pop() : false;
      expectExpr = wasHeader;
      afterDot = false;
      lastIdent = null;
      i++;
      continue;
    }
    if (ch === '{') {
      braceDepth++;
      expectExpr = true;
      afterDot = false;
      lastIdent = null;
      i++;
      continue;
    }
    if (ch === '}') {
      if (braceDepth > 0) braceDepth--;
      if (tplBraceStack.length > 0 && tplBraceStack[tplBraceStack.length - 1] === braceDepth) {
        tplBraceStack.pop();
        state = 'template';
      } else {
        expectExpr = true;
      }
      afterDot = false;
      lastIdent = null;
      i++;
      continue;
    }
    if (ch === ']') {
      expectExpr = false;
      afterDot = false;
      lastIdent = null;
      i++;
      continue;
    }
    if (ch === '.') {
      expectExpr = false;
      afterDot = true;
      lastIdent = null;
      i++;
      continue;
    }
    if ((ch === '+' && nx === '+') || (ch === '-' && nx === '-')) {
      afterDot = false;
      lastIdent = null;
      i += 2;
      continue;
    }
    if (REGEX_PRECEDING_PUNCT.has(ch)) {
      expectExpr = true;
      afterDot = false;
      lastIdent = null;
      i++;
      continue;
    }
    if (isJsIdentStart(ch)) {
      const start = i;
      i++;
      while (i < n && isJsIdentPart(templateStr[i])) i++;
      const word = templateStr.slice(start, i);
      if (afterDot) {
        expectExpr = false;
        lastIdent = null;
      } else {
        expectExpr = REGEX_PRECEDING_KEYWORDS.has(word);
        lastIdent = word;
      }
      afterDot = false;
      continue;
    }
    if (ch >= '0' && ch <= '9') {
      i++;
      while (i < n && /[0-9a-zA-Z_.]/.test(templateStr[i])) i++;
      expectExpr = false;
      afterDot = false;
      lastIdent = null;
      continue;
    }
    afterDot = false;
    lastIdent = null;
    i++;
  }
  return contexts;
}

function jsAttemptPriorityForContexts(attempt, contexts) {
  if (!contexts || contexts.length === 0) return 5;
  const name = attempt.name || '';
  const p = String(attempt.payload || '');
  let best = 5;
  for (const c of contexts) {
    if (c.kind === 'top') {
      if (name === 'alert-canary') best = Math.min(best, 0);
      else if (name === 'embedded-semi' || name === 'arg-alert') best = Math.min(best, 1);
    } else if (c.kind === 'expr') {
      if (name === 'arg-alert' || name === 'alert-canary') best = Math.min(best, 0);
      else if (name === 'paren-breakout') best = Math.min(best, 1);
      else if (name === 'embedded-semi') best = Math.min(best, 2);
    } else if (c.kind === 'dquote') {
      if (c.inCall && name === 'dquote-call-breakout') best = Math.min(best, 0);
      else if (!c.inCall && name === 'dquote-breakout') best = Math.min(best, 0);
      else if (name === 'dquote-arith-breakout') best = Math.min(best, 1);
      else if (c.inCall && name === 'dquote-call-bs-bypass') best = Math.min(best, 1);
      else if (!c.inCall && name === 'dquote-bs-bypass') best = Math.min(best, 1);
      else if (name === 'dquote-breakout' || name === 'dquote-call-breakout') best = Math.min(best, 2);
      else if (name === 'dquote-bs-bypass' || name === 'dquote-call-bs-bypass') best = Math.min(best, 2);
    } else if (c.kind === 'squote') {
      if (c.inCall && name === 'squote-call-breakout') best = Math.min(best, 0);
      else if (!c.inCall && name === 'squote-breakout') best = Math.min(best, 0);
      else if (name === 'squote-arith-breakout') best = Math.min(best, 1);
      else if (c.inCall && name === 'squote-call-bs-bypass') best = Math.min(best, 1);
      else if (!c.inCall && name === 'squote-bs-bypass') best = Math.min(best, 1);
      else if (name === 'squote-breakout' || name === 'squote-call-breakout') best = Math.min(best, 2);
      else if (name === 'squote-bs-bypass' || name === 'squote-call-bs-bypass') best = Math.min(best, 2);
    } else if (c.kind === 'template') {
      if (name === 'tpl-interp-breakout') best = Math.min(best, 0);
      else if (name === 'tpl-close-breakout') best = Math.min(best, 1);
    } else if (c.kind === 'line-comment') {
      if (p.startsWith('\n')) best = Math.min(best, 0);
    } else if (c.kind === 'block-comment') {
      if (p.startsWith('*/')) best = Math.min(best, 0);
    }
  }
  return best;
}

function prioritizeJsAttempts(attempts, valExpr) {
  if (!Array.isArray(attempts) || attempts.length <= 1 || typeof valExpr !== 'string') {
    return attempts;
  }
  const contexts = classifyJsContexts(valExpr);
  if (contexts.length === 0) return attempts;
  return attempts
    .map((a, idx) => ({ a, idx, prio: jsAttemptPriorityForContexts(a, contexts) }))
    .sort((x, y) => (x.prio - y.prio) || (x.idx - y.idx))
    .map(x => x.a);
}

// Sound check: does `slotNode` provably prevent closing a JS `quote` (`"` or `'`)
// string literal? True iff either:
//   (a) `quote` is strictly forbidden in `slotNode` (e.g. `replace(/"/g, '')` or
//       `not(contains(T, "\""))`) AND `\\` is strictly forbidden (so it cannot
//       escape the closing literal quote to merge two string literals!), OR
//   (b) `slotNode` is a `str.replace_all` chain preserving the invariant that
//       every `quote` is escaped by an odd number of `\\` and no trailing odd
//       run of `\\` exists (accounting for any later op that strips/alters `\\`
//       or re-escapes `quote`).
function slotCannotBreakJsString(slotNode, quote, guards) {
  if (slotNode && slotNode.op === 'js.jsonStringifyInner' && quote === '"') {
    // JSON.stringify(str) always escapes `\\` -> `\\\\`, `"` -> `\\"`,
    // `\n` -> `\\n`, `\r` -> `\\r` inside its surrounding `"..."` quotes,
    // so no string input can ever break out of the double-quoted JS literal.
    return true;
  }
  const forbid = forbiddenChars(slotNode, guards);
  if (forbid.has(quote) && forbid.has('\\')) return true;
  if (slotNode && slotNode.op === 'str.replace_all') {
    const ops = [];
    let cur = slotNode;
    while (cur && cur.op === 'str.replace_all' && cur.args.length === 3 &&
           cur.args[1].lit !== undefined && cur.args[1].lit.length > 0 &&
           cur.args[2].lit !== undefined) {
      ops.unshift({ needle: cur.args[1].lit, repl: cur.args[2].lit });
      cur = cur.args[0];
    }
    const baseForbid = forbiddenChars(cur, guards);
    let noQuote = baseForbid.has(quote);
    let noBs = baseForbid.has('\\');
    let onlyEvenBs = noBs;
    let safe = noQuote && noBs;

    for (let i = 0; i < ops.length; i++) {
      const { needle, repl } = ops[i];
      const needleHasBs = needle.indexOf('\\') >= 0;
      const needleHasQ = needle.indexOf(quote) >= 0;
      const replHasBs = repl.indexOf('\\') >= 0;
      const replHasQ = repl.indexOf(quote) >= 0;

      if (!needleHasBs && !needleHasQ && !replHasBs && !replHasQ) {
        continue;
      }
      if (needle === '\\') {
        if (noBs) continue;
        if (repl === '\\\\') {
          // Doubling backslashes pairs all `\\` runs, but turns `\"` into `\\"`
          // unless no `quote` characters exist at all.
          onlyEvenBs = true;
          safe = noQuote;
        } else if (!replHasBs && !replHasQ) {
          // Stripping/replacing `\\` destroys any prior `\"` escaping!
          noBs = true;
          onlyEvenBs = true;
          safe = noQuote;
        } else {
          noBs = !replHasBs;
          if (replHasQ) noQuote = false;
          onlyEvenBs = noBs;
          safe = noQuote && noBs;
        }
      } else if (needle === quote) {
        if (noQuote) continue;
        if (repl === '\\' + quote) {
          if (onlyEvenBs) {
            safe = true;
            noQuote = false;
            noBs = false;
            onlyEvenBs = false;
          } else {
            safe = false;
            noQuote = false;
            noBs = false;
            onlyEvenBs = false;
          }
        } else if (!replHasQ && !replHasBs) {
          // Removing `quote` is only safe if no unpaired `\\` (e.g. from prior `\"`) remains!
          noQuote = true;
          safe = onlyEvenBs;
        } else {
          noQuote = !replHasQ;
          if (replHasBs) noBs = false;
          onlyEvenBs = noBs;
          safe = noQuote && noBs;
        }
      } else {
        if (replHasBs) { noBs = false; onlyEvenBs = false; safe = false; }
        if (replHasQ) { noQuote = false; safe = false; }
        if (needleHasBs) { onlyEvenBs = noBs; safe = noQuote && noBs; }
        if (needleHasQ) { safe = noQuote && onlyEvenBs; }
      }
    }
    return safe;
  }
  return false;
}

// Sound fast-path proof for JS string contexts (mirrors `htmlSlotsProvablyInert`):
// returns true ONLY when every symbolic slot in `valExpr` sits strictly inside
// a `"..."` or `'...'` JS string literal (preceded by an even number of `\\`),
// every slot provably cannot break out of its enclosing quote, and the literal
// template itself does not already execute `alert(1)`.
function jsSlotsProvablyInert(valExpr, pathExpr, exploitName, opts) {
  if (!JS_ORACLE_EXPLOITS.has(exploitName)) return false;
  const valNode = parseSmtTree(valExpr);
  if (!valNode) return false;
  const { templateStr, slotNodes, hasLit } = buildTemplateWithSlots(valNode);
  if (!hasLit || slotNodes.length === 0) return false;
  if (jsCodePocExecutes(templateStr, opts) !== false) return false;

  const contexts = classifyJsContexts(valExpr);
  if (contexts.length !== slotNodes.length) return false;

  const guards = new Map();
  if (pathExpr) collectCharGuards(parseSmtTree(pathExpr), guards);

  for (let i = 0; i < slotNodes.length; i++) {
    const c = contexts[i];
    if (!c || (c.kind !== 'dquote' && c.kind !== 'squote' && c.kind !== 'template')) return false;
    const marker = SLOT_MARKER_PREFIX + i + 'end';
    const pos = templateStr.indexOf(marker);
    if (pos < 0) return false;
    // Count consecutive `\` immediately before the slot in the literal template.
    let bs = 0;
    for (let k = pos - 1; k >= 0 && templateStr[k] === '\\'; k--) bs++;
    if (bs % 2 === 1) return false;
    if (c.kind === 'template') {
      const forbid = forbiddenChars(slotNodes[i], guards);
      const prevCh = pos > 0 ? templateStr[pos - 1] : '';
      const cannotInterp = prevCh === '$' ? forbid.has('{') : (forbid.has('$') || forbid.has('{'));
      if (!(forbid.has('`') && forbid.has('\\') && cannotInterp)) return false;
      continue;
    }
    const quote = c.kind === 'dquote' ? '"' : "'";
    if (!slotCannotBreakJsString(slotNodes[i], quote, guards)) return false;
  }
  return true;
}

module.exports = Object.freeze({
  segmentAlphabetForbidsPayload,
  payloadCanOccur,
  viableOpaqueSegments,
  singleReplaceSegments,
  replaceAllSegments,
  htmlPocExecutes,
  classifyHtmlContexts,
  htmlSlotsProvablyInert,
  prioritizeHtmlAttempts,
  HTML_ORACLE_EXPLOITS: PUBLIC_HTML_ORACLE_EXPLOITS,
  jsCodePocExecutes,
  classifyJsContexts,
  jsSlotsProvablyInert,
  prioritizeJsAttempts,
  JS_ORACLE_EXPLOITS: PUBLIC_JS_ORACLE_EXPLOITS,
});

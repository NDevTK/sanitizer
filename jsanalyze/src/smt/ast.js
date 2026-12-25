// smt/ast.js — SMT-LIB2 quoting, sort resolution, AST nodes, hashing, S-exp parser, serializer, and rewriter.
//
// Strictly iterative, catch-free, zero dependencies.

'use strict';

// SMT-LIB quoted symbol name. Z3 accepts pipe-quoted symbols
// containing arbitrary printable characters except `|` and `\`,
// while Emscripten passes C strings terminated by NUL (`\x00`).
// Encode `~`, `|`, `\`, C0 controls (`\x00-\x1f`), DEL (`\x7f`),
// and UTF-16 surrogates injectively so ordinary names (like
// `Location.hash_1`) pass through unchanged while arbitrary
// names never collide, truncate, or break SMT-LIB lexing.
function quoteName(s) {
  const escaped = String(s).replace(/[~|\\]|[\x00-\x1f\x7f\uD800-\uDFFF]/g, (ch) => {
    if (ch === '~') return '~t';
    if (ch === '|') return '~p';
    if (ch === '\\') return '~b';
    const cc = ch.charCodeAt(0);
    if (cc <= 0x7f) {
      const hex = cc.toString(16);
      return hex.length === 1 ? '~x0' + hex : '~x' + hex;
    }
    return '~u' + cc.toString(16).padStart(4, '0');
  });
  return '|' + escaped + '|';
}

function unquoteName(s) {
  let str = String(s);
  if (str.length >= 2 && str[0] === '|' && str[str.length - 1] === '|') {
    str = str.slice(1, -1);
  }
  return str.replace(/~(?:([tpb])|x([0-9a-fA-F]{2})|u([0-9a-fA-F]{4}))/g, (_, c, hex2, hex4) => {
    if (c) return c === 'p' ? '|' : c === 'b' ? '\\' : '~';
    return String.fromCharCode(parseInt(hex2 || hex4, 16));
  });
}

// SMT-LIB v2.6 string literal.
//   * `"` doubles to `""`.
//   * Control chars (< 0x20) and non-ASCII (>= 0x7f) encode as
//     `\u{hex}` per UTF-16 code unit (matching JS `.length` and
//     avoiding embedded NULs or raw newlines).
//   * Literal `\u` sequences escape the backslash as `\u{5c}` so
//     Z3 does not interpret `\u{...}` or `\uHHHH` as escapes.
function quoteString(s) {
  const str = String(s);
  let out = '"';
  for (let i = 0; i < str.length; i++) {
    const ch = str.charCodeAt(i);
    if (ch === 0x22) {
      out += '""';
    } else if (ch === 0x5c && i + 1 < str.length && str.charCodeAt(i + 1) === 0x75) {
      out += '\\u{5c}';
    } else if (ch < 0x20 || ch >= 0x7f) {
      out += '\\u{' + ch.toString(16) + '}';
    } else {
      out += str[i];
    }
  }
  return out + '"';
}

// Merge two sort tables. Returns `{ sorts, conflict }` without ever storing
// sentinel metadata keys inside the `sorts` map itself.
function mergeSorts(a, b) {
  const out = Object.create(null);
  let conflict = false;
  if (a) for (const k in a) out[k] = a[k];
  if (b) for (const k in b) {
    if (out[k] && out[k] !== b[k]) conflict = true;
    out[k] = (out[k] === 'String' || b[k] === 'String') ? 'String' : (out[k] || b[k]);
  }
  return { sorts: out, conflict };
}

// True iff `o` denotes a String-sorted value: a string literal,
// a sym already declared as String, or a string-theory composite
// flagged stringResult.
function isStringSide(o) {
  if (!o) return false;
  if (o.value && o.value.kind === 'str') return true;
  if (o.symName && o.sorts && o.sorts[o.symName] === 'String') return true;
  if (o.stringResult) return true;
  return false;
}

// Effective SMT sort of a Formula: 'Bool' | 'String' | 'Int'.
function sortOf(o) {
  if (!o) return null;
  if (o.isBool) return 'Bool';
  if (isStringSide(o)) return 'String';
  return 'Int';
}

// True iff `o` is a bare symbol still at its default 'Int' sort
// (not yet constrained to 'String' or 'Bool' and not a compound
// expression), so it may be upgraded cleanly to 'String' or 'Bool'.
function isUpgradableBareSym(o) {
  if (!o || !o.symName || o.isBool || o.stringResult || o.incompatible) return false;
  const s = o.sorts && o.sorts[o.symName];
  return !s || s === 'Int';
}

// Build a merged sort map from a list of `{ formula, targetSort }`
// specs, upgrading bare Int-default symbols to `targetSort` without
// spuriously flagging a self-conflict (e.g. `x === x + "a"`).
// Returns `{ sorts, incompatible }`.
function resolveOperandSorts(specs) {
  let sorts = Object.create(null);
  let conflict = false;
  let incompatible = false;
  let witnessOnly = false;

  // Pass 1: merge sorts from non-upgraded operands first so we know
  // every fixed sort constraint before checking upgrades.
  const upgraded = [];
  for (let i = 0; i < specs.length; i++) {
    const { formula: f, targetSort } = specs[i];
    if (!f) { incompatible = true; continue; }
    if (f.incompatible) incompatible = true;
    if (f.witnessOnly) witnessOnly = true;
    const cur = sortOf(f);
    if (targetSort && cur !== targetSort) {
      if (isUpgradableBareSym(f)) {
        upgraded.push({ name: f.symName, sort: targetSort });
        continue;
      }
      incompatible = true;
    }
    const merged = mergeSorts(sorts, f.sorts);
    sorts = merged.sorts;
    if (merged.conflict) conflict = true;
  }

  // Pass 2: install upgraded bare-sym sorts, flagging a conflict
  // only if another operand already fixed that symbol to a
  // different sort.
  for (let i = 0; i < upgraded.length; i++) {
    const { name, sort } = upgraded[i];
    if (sorts[name] && sorts[name] !== sort) {
      conflict = true;
    } else {
      sorts[name] = sort;
    }
  }

  if (conflict) incompatible = true;
  return { sorts, incompatible, witnessOnly };
}

// Exact JS truthiness of a concrete Formula value record.
function concreteTruthiness(valRec) {
  switch (valRec.kind) {
    case 'bool':   return !!valRec.val;
    case 'int':
    case 'num':    return valRec.val !== 0 && !Number.isNaN(valRec.val);
    case 'str':    return valRec.val !== '';
    case 'null':
    case 'undef':  return false;
    case 'bigint': return valRec.val !== 0n;
    default:       return true;
  }
}

const _AST_TRUE  = Object.freeze({ bool: true });
const _AST_FALSE = Object.freeze({ bool: false });
const _AST_ZERO  = Object.freeze({ int: 0 });
const _AST_EMPTY = Object.freeze({ lit: '' });

// Extract the AST of a Formula (O(1) when constructed AST-first) or parse a
// raw SMT-LIB string / legacy `{ expr }` object.
function astOf(f) {
  if (!f) return null;
  if (typeof f === 'string') return parseSmtExpr(f);
  if (f.ast) return f.ast;
  if (typeof f.expr === 'string') return parseSmtExpr(f.expr);
  return null;
}

// Structural 53-bit hash of an AST node (strictly iterative, WeakMap-memoized
// per node). Used as an exact-verified bucket key in `mkAnd` / `mkOr` / `mkOrMany`
// so deduplication and `P ∨ ¬P` / `P ∧ ¬P` detection run in O(N) instead of O(N²)
// without retaining AST nodes or allocating quadratic strings.
const _astHashCache = new WeakMap();
const _NOT_HASH_SEED = 0x9e3779b1;
function _mixHash(h, v) {
  return (Math.imul(h ^ (v | 0), 0x85ebca6b) >>> 0) + ((h * 33) >>> 0);
}
function _strHash(s) {
  let h = 2166136261 >>> 0;
  for (let i = 0; i < s.length; i++) {
    h = Math.imul(h ^ s.charCodeAt(i), 16777619) >>> 0;
  }
  return h;
}
function _notHashOf(innerH) {
  return _mixHash(_NOT_HASH_SEED, innerH);
}
function astHash(root) {
  if (!root || typeof root !== 'object') return 0;
  const cached = _astHashCache.get(root);
  if (cached !== undefined) return cached;
  const stack = [[root, 0]];
  while (stack.length > 0) {
    const top = stack[stack.length - 1];
    const n = top[0];
    if (_astHashCache.has(n)) { stack.pop(); continue; }
    if (n.lit !== undefined) {
      _astHashCache.set(n, _mixHash(1, _strHash(String(n.lit))));
      stack.pop(); continue;
    }
    if (n.int !== undefined) {
      _astHashCache.set(n, _mixHash(2, typeof n.int === 'number' ? (n.int | 0) : _strHash(String(n.int))));
      stack.pop(); continue;
    }
    if (n.bool !== undefined) {
      _astHashCache.set(n, n.bool ? 3 : 4);
      stack.pop(); continue;
    }
    if (n.sym !== undefined) {
      _astHashCache.set(n, _mixHash(n.piped ? 5 : 6, _strHash(String(n.sym))));
      stack.pop(); continue;
    }
    const args = n.args;
    if (!Array.isArray(args)) {
      _astHashCache.set(n, _mixHash(7, _strHash(String(n.op || ''))));
      stack.pop(); continue;
    }
    if (top[1] === 0) {
      top[1] = 1;
      for (let i = args.length - 1; i >= 0; i--) {
        const ch = args[i];
        if (ch && typeof ch === 'object' && !_astHashCache.has(ch)) stack.push([ch, 0]);
      }
      continue;
    }
    let h;
    if (n.op === 'not' && args.length === 1) {
      h = _notHashOf(_astHashCache.get(args[0]) || 0);
    } else {
      h = _mixHash(8 + args.length, _strHash(String(n.op || '')));
      for (let i = 0; i < args.length; i++) {
        h = _mixHash(h, _astHashCache.get(args[i]) || 0);
      }
    }
    _astHashCache.set(n, h);
    stack.pop();
  }
  return _astHashCache.get(root) || 0;
}

// Structural AST equality (strictly iterative).
function astEquals(a, b) {
  if (a === b) return true;
  if (!a || !b) return false;
  if (astHash(a) !== astHash(b)) return false;
  const stack = [[a, b]];
  while (stack.length > 0) {
    const [x, y] = stack.pop();
    if (x === y) continue;
    if (!x || !y) return false;
    if (x.lit !== undefined || y.lit !== undefined) {
      if (x.lit !== y.lit) return false;
      continue;
    }
    if (x.int !== undefined || y.int !== undefined) {
      if (x.int !== y.int) return false;
      continue;
    }
    if (x.bool !== undefined || y.bool !== undefined) {
      if (x.bool !== y.bool) return false;
      continue;
    }
    if (x.sym !== undefined || y.sym !== undefined) {
      if (x.sym !== y.sym || !!x.piped !== !!y.piped) return false;
      continue;
    }
    if (x.op !== y.op || !Array.isArray(x.args) || !Array.isArray(y.args) ||
        x.args.length !== y.args.length) {
      return false;
    }
    for (let i = 0; i < x.args.length; i++) stack.push([x.args[i], y.args[i]]);
  }
  return true;
}

// Construct a frozen Formula record backed by an AST node with a lazy,
// closure-memoized enumerable `.expr` getter (safe on frozen objects).
function _mkFormula(ast, sorts, isBool, extra) {
  if (sorts && typeof sorts === 'object' && !Object.isFrozen(sorts)) {
    Object.freeze(sorts);
  }
  const out = {
    ast,
    sorts,
    isBool: !!isBool,
  };
  if (extra) {
    if (extra.value !== undefined) {
      out.value = (extra.value && typeof extra.value === 'object' && !Object.isFrozen(extra.value))
        ? Object.freeze(extra.value)
        : extra.value;
    }
    if (extra.symName !== undefined) out.symName = extra.symName;
    if (extra.stringResult) out.stringResult = true;
    if (extra.incompatible) out.incompatible = true;
    if (extra.witnessOnly) out.witnessOnly = true;
    if (extra._indexOfZero) out._indexOfZero = extra._indexOfZero;
    if (extra._lastIndexOfZero) out._lastIndexOfZero = extra._lastIndexOfZero;
  }
  let cachedExpr = null;
  Object.defineProperty(out, 'expr', {
    enumerable: true,
    configurable: false,
    get() {
      if (cachedExpr === null) cachedExpr = serializeSmtAst(ast);
      return cachedExpr;
    },
  });
  return Object.freeze(out);
}

// Mark a formula as an under-approximate witness (e.g. a 1-element execution
// of an unknown-length array `join` / `forEach` / `reduce`). Witness-only
// formulas are usable for PoC synthesis (any model is a valid execution) but
// NEVER for branch pruning, path refutation, or origin-check proof.
function mkWitnessOnly(f) {
  if (!f || f.witnessOnly) return f;
  return _mkFormula(astOf(f), f.sorts || Object.create(null), f.isBool, {
    value: f.value,
    symName: f.symName,
    stringResult: f.stringResult,
    incompatible: f.incompatible,
    witnessOnly: true,
    _indexOfZero: f._indexOfZero,
    _lastIndexOfZero: f._lastIndexOfZero,
  });
}

function toBoolAst(o) {
  if (!o) return _AST_TRUE;
  const a = astOf(o);
  if (o.isBool) return a || _AST_TRUE;
  if (o.value) return concreteTruthiness(o.value) ? _AST_TRUE : _AST_FALSE;
  if (isStringSide(o)) {
    return { op: 'not', args: [{ op: '=', args: [a, _AST_EMPTY] }] };
  }
  return { op: 'not', args: [{ op: '=', args: [a, _AST_ZERO] }] };
}

function toBool(o) {
  if (!o) return 'true';
  if (o.isBool) return o.expr;
  if (o.value) {
    return concreteTruthiness(o.value) ? 'true' : 'false';
  }
  if (isStringSide(o)) {
    return '(not (= ' + o.expr + ' ""))';
  }
  return '(not (= ' + o.expr + ' 0))';
}

// --- Canonical SMT-LIB s-expression AST, codecs, prefix/pattern queries & evaluator ---
//
// Single source of truth shared by src/transfer.js, src/z3.js, and consumers
// (eliminates duplicated s-expression parsers across poc-oracle, csp-derive,
// and fetch-trace). Strictly iterative and catch-free.

function _isSmtAtomDelim(ch) {
  return ch === ' ' || ch === ')' || ch === '(' ||
    ch === '\n' || ch === '\t' || ch === '\r' ||
    ch === '"' || ch === '|';
}

function decodeSmtEscapes(raw) {
  if (raw.indexOf('\\u') < 0) return raw;
  return raw.replace(/\\u\{([0-9a-fA-F]{1,5})\}/g, (m, hex) => {
    const cp = parseInt(hex, 16);
    if (cp > 0x2FFFF) return m;
    return cp <= 0xFFFF ? String.fromCharCode(cp) : String.fromCodePoint(cp);
  });
}

function parseSmtStringLit(tok) {
  if (typeof tok !== 'string' || tok.length < 2 || tok[0] !== '"' || tok[tok.length - 1] !== '"') {
    return null;
  }
  let out = '';
  for (let i = 1; i < tok.length - 1; i++) {
    const ch = tok[i];
    if (ch === '"') {
      if (i + 1 < tok.length - 1 && tok[i + 1] === '"') {
        out += '"';
        i++;
        continue;
      }
      return null;
    }
    if (ch === '\\' && tok[i + 1] === 'u' && tok[i + 2] === '{') {
      const end = tok.indexOf('}', i + 3);
      if (end > i + 3 && end < tok.length - 1) {
        const hex = tok.slice(i + 3, end);
        if (/^[0-9a-fA-F]{1,5}$/.test(hex)) {
          const cp = parseInt(hex, 16);
          if (cp >= 0 && cp <= 0x2FFFF) {
            out += cp <= 0xFFFF ? String.fromCharCode(cp) : String.fromCodePoint(cp);
            i = end;
            continue;
          }
        }
      }
    }
    out += ch;
  }
  return out;
}

// Read one balanced SMT-LIB s-expression starting at `start` (skipping leading
// spaces, doubled quotes inside `"..."`, and `|...|` quoted symbols).
function readSmtSexp(str, start) {
  let i = start;
  while (i < str.length && (str[i] === ' ' || str[i] === '\n' || str[i] === '\t' || str[i] === '\r')) i++;
  if (i >= str.length) return null;
  const s = i;
  const ch = str[i];
  if (ch === '"') {
    i++;
    while (i < str.length) {
      if (str[i] === '"') {
        if (i + 1 < str.length && str[i + 1] === '"') { i += 2; continue; }
        i++;
        return { expr: str.slice(s, i), next: i };
      }
      i++;
    }
    return null;
  }
  if (ch === '|') {
    i++;
    while (i < str.length && str[i] !== '|') i++;
    if (i >= str.length) return null;
    i++;
    return { expr: str.slice(s, i), next: i };
  }
  if (ch === '(') {
    let depth = 0;
    while (i < str.length) {
      const c = str[i];
      if (c === '"') {
        i++;
        while (i < str.length) {
          if (str[i] === '"') {
            if (i + 1 < str.length && str[i + 1] === '"') { i += 2; continue; }
            i++;
            break;
          }
          i++;
        }
        continue;
      }
      if (c === '|') {
        i++;
        while (i < str.length && str[i] !== '|') i++;
        if (i < str.length) i++;
        continue;
      }
      if (c === '(') depth++;
      else if (c === ')') {
        depth--;
        if (depth === 0) {
          i++;
          return { expr: str.slice(s, i), next: i };
        }
      }
      i++;
    }
    return null;
  }
  while (i < str.length && !_isSmtAtomDelim(str[i])) i++;
  return { expr: str.slice(s, i), next: i };
}

const _smtTreeCache = new Map();

// Strictly iterative SMT-LIB s-expression AST parser.
// Returns deeply frozen `{ lit } | { int } | { bool } | { sym } | { op, args }` or null.
function parseSmtExpr(expr) {
  if (typeof expr !== 'string') return null;
  if (_smtTreeCache.has(expr)) return _smtTreeCache.get(expr);

  const n = expr.length;
  let i = 0;
  const skipWs = () => {
    while (i < n && (expr[i] === ' ' || expr[i] === '\n' || expr[i] === '\t' || expr[i] === '\r')) i++;
  };

  const frames = [];
  let root = null;
  let ok = true;

  const pushVal = (val) => {
    if (frames.length === 0) {
      if (root !== null) { ok = false; return; }
      root = val;
    } else {
      frames[frames.length - 1].args.push(val);
    }
  };

  while (ok) {
    skipWs();
    if (i >= n) break;
    const ch = expr[i];
    if (ch === ')') {
      if (frames.length === 0) { ok = false; break; }
      const done = frames.pop();
      i++;
      if (done.op === '-' && done.args.length === 1 &&
          done.args[0] && done.args[0].int !== undefined && done.args[0].int >= 0) {
        const neg = done.args[0].int === 0 ? 0 : -done.args[0].int;
        pushVal(neg === 0 ? _AST_ZERO : Object.freeze({ int: neg }));
      } else {
        Object.freeze(done.args);
        Object.freeze(done);
        pushVal(done);
      }
      continue;
    }
    if (ch === '(') {
      i++;
      skipWs();
      if (i >= n || expr[i] === ')' || expr[i] === '"') { ok = false; break; }
      let op = '';
      if (expr[i] === '(') {
        const head = readSmtSexp(expr, i);
        if (!head) { ok = false; break; }
        op = head.expr;
        i = head.next;
      } else if (expr[i] === '|') {
        const end = expr.indexOf('|', i + 1);
        if (end < 0) { ok = false; break; }
        op = expr.slice(i, end + 1);
        i = end + 1;
      } else {
        while (i < n && !_isSmtAtomDelim(expr[i])) {
          op += expr[i++];
        }
        if (!op) { ok = false; break; }
      }
      frames.push({ op, args: [] });
      continue;
    }
    if (ch === '"') {
      i++;
      let out = '';
      let closed = false;
      while (i < n) {
        if (expr[i] === '"') {
          if (i + 1 < n && expr[i + 1] === '"') { out += '"'; i += 2; continue; }
          i++;
          closed = true;
          break;
        }
        out += expr[i++];
      }
      if (!closed) { ok = false; break; }
      const decoded = decodeSmtEscapes(out);
      pushVal(decoded === '' ? _AST_EMPTY : Object.freeze({ lit: decoded }));
      continue;
    }
    if (ch === '|') {
      const end = expr.indexOf('|', i + 1);
      if (end < 0) { ok = false; break; }
      pushVal(Object.freeze({ sym: expr.slice(i + 1, end), piped: true }));
      i = end + 1;
      continue;
    }
    let j = i;
    while (j < n && !_isSmtAtomDelim(expr[j])) j++;
    const atom = expr.slice(i, j);
    i = j;
    if (/^\d+$/.test(atom)) {
      const numVal = Number(atom);
      pushVal(numVal === 0 ? _AST_ZERO : Object.freeze({ int: numVal }));
    } else if (atom === 'true' || atom === 'false') {
      pushVal(atom === 'true' ? _AST_TRUE : _AST_FALSE);
    } else {
      pushVal(Object.freeze({ sym: atom }));
    }
  }

  const parsed = (ok && frames.length === 0 && root !== null) ? root : null;
  if (_smtTreeCache.size > 512) _smtTreeCache.clear();
  _smtTreeCache.set(expr, parsed);
  return parsed;
}

function nodeKey(root) {
  if (!root) return '';
  const stack = [root];
  const out = [];
  while (stack.length > 0) {
    const item = stack.pop();
    if (typeof item === 'string') { out.push(item); continue; }
    if (!item) continue;
    if (item.lit !== undefined) { out.push(JSON.stringify(item.lit)); continue; }
    if (item.int !== undefined) { out.push(String(item.int)); continue; }
    if (item.bool !== undefined) { out.push(String(item.bool)); continue; }
    if (item.sym !== undefined) { out.push('|' + item.sym + '|'); continue; }
    out.push('(' + item.op);
    stack.push(')');
    for (let i = item.args.length - 1; i >= 0; i--) {
      stack.push(item.args[i]);
      stack.push(' ');
    }
  }
  return out.join('');
}

// Strictly iterative serializer converting an SMT AST node back to SMT-LIB.
function serializeSmtAst(root) {
  if (!root) return '';
  const stack = [root];
  const out = [];
  while (stack.length > 0) {
    const item = stack.pop();
    if (typeof item === 'string') { out.push(item); continue; }
    if (!item) continue;
    if (item.lit !== undefined) { out.push(quoteString(item.lit)); continue; }
    if (item.int !== undefined) {
      out.push(item.int < 0 ? '(- ' + (-item.int) + ')' : String(item.int));
      continue;
    }
    if (item.bool !== undefined) { out.push(item.bool ? 'true' : 'false'); continue; }
    if (item.sym !== undefined) {
      out.push(item.piped ? '|' + item.sym + '|' : item.sym);
      continue;
    }
    out.push('(' + item.op);
    stack.push(')');
    for (let i = item.args.length - 1; i >= 0; i--) {
      stack.push(item.args[i]);
      stack.push(' ');
    }
  }
  return out.join('');
}

// Strictly iterative bottom-up AST rewriter. `visitor(node)` is called on each
// node after its children have been rewritten and returns a replacement node
// (or the same node).
function rewriteSmtAst(root, visitor) {
  if (!root) return null;
  const stack = [{ node: root, idx: 0, args: null, changed: false }];
  let lastVal = null;
  while (stack.length > 0) {
    const f = stack[stack.length - 1];
    const n = f.node;
    if (!n || !Array.isArray(n.args)) {
      stack.pop();
      lastVal = visitor(n);
      continue;
    }
    if (!f.args) f.args = new Array(n.args.length);
    if (f.idx > 0) {
      const prevIdx = f.idx - 1;
      f.args[prevIdx] = lastVal;
      if (lastVal !== n.args[prevIdx]) f.changed = true;
    }
    if (f.idx < n.args.length) {
      const child = n.args[f.idx++];
      stack.push({ node: child, idx: 0, args: null, changed: false });
      continue;
    }
    stack.pop();
    const nextNode = f.changed ? { op: n.op, args: f.args } : n;
    lastVal = visitor(nextNode);
  }
  return lastVal;
}

module.exports = Object.freeze({
  quoteName,
  unquoteName,
  quoteString,
  mergeSorts,
  isStringSide,
  sortOf,
  isUpgradableBareSym,
  resolveOperandSorts,
  concreteTruthiness,
  _AST_TRUE,
  _AST_FALSE,
  _AST_ZERO,
  _AST_EMPTY,
  _notHashOf,
  astOf,
  astHash,
  astEquals,
  _mkFormula,
  mkWitnessOnly,
  toBoolAst,
  toBool,
  parseSmtStringLit,
  readSmtSexp,
  parseSmtExpr,
  nodeKey,
  serializeSmtAst,
  rewriteSmtAst,
});

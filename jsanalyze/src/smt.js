// smt.js — AST-first SMT-LIB v2 formula primitives.
//
// Every constructor builds an immutable structural AST node (`.ast`) and
// exposes `.expr` via a lazy, memoized enumerable getter serialized by
// `serializeSmtAst` — avoiding intermediate string concatenation during
// analysis and eliminating re-parsing in AST rewriters & evaluators.
//
// Formula shape:
//   {
//     ast:         SmtAst  -- { lit } | { int } | { bool } | { sym, piped? } | { op, args }
//     expr:        string  -- lazy cached SMT-LIB s-expression
//     sorts:       { [symName]: 'Int' | 'String' | 'Bool' }
//     isBool:      boolean
//     value?:      { kind: 'bool'|'int'|'str'|..., val }
//     symName?:    string
//     stringResult?: bool
//     incompatible?: bool
//   }
//
// All helpers are total, iterative, and catch-free.

'use strict';

// --- Helpers -----------------------------------------------------------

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

// --- Public formula constructors ---------------------------------------

function mkSym(name, sort) {
  const s = sort || 'Int';
  const sorts = Object.create(null);
  sorts[name] = s;
  const quoted = quoteName(name);
  const ast = { sym: quoted.slice(1, -1), piped: true };
  return _mkFormula(ast, sorts, s === 'Bool', {
    symName: name,
    stringResult: s === 'String',
  });
}

const EMPTY_SORTS = Object.freeze(Object.create(null));

// Pre-interned immutable constant formulas for the overwhelmingly common
// concrete values (`true`, `false`, `null`, `undefined`, `""`, small integers)
// so hot transfer/refinement paths avoid allocating & freezing fresh Formula
// records on every constant.
const _CONST_TRUE = _mkFormula(_AST_TRUE, EMPTY_SORTS, true, { value: { kind: 'bool', val: true } });
const _CONST_FALSE = _mkFormula(_AST_FALSE, EMPTY_SORTS, true, { value: { kind: 'bool', val: false } });
const _CONST_EMPTY = _mkFormula(_AST_EMPTY, EMPTY_SORTS, false, { value: { kind: 'str', val: '' }, stringResult: true });
const _CONST_NULL = _mkFormula(_AST_FALSE, EMPTY_SORTS, true, { value: { kind: 'null', val: null }, incompatible: true });
const _CONST_UNDEF = _mkFormula(_AST_FALSE, EMPTY_SORTS, true, { value: { kind: 'undef', val: undefined }, incompatible: true });
const _CONST_SMALL_INTS = new Map();
for (let _ci = -1; _ci <= 64; _ci++) {
  _CONST_SMALL_INTS.set(_ci, _mkFormula(_ci === 0 ? _AST_ZERO : { int: _ci }, EMPTY_SORTS, false, {
    value: { kind: 'int', val: _ci },
  }));
}

function mkConst(value) {
  if (typeof value === 'boolean') {
    return value ? _CONST_TRUE : _CONST_FALSE;
  }
  if (typeof value === 'number') {
    if (!Number.isSafeInteger(value)) {
      return _mkFormula(_AST_ZERO, EMPTY_SORTS, false, {
        value: { kind: 'num', val: value },
        incompatible: true,
      });
    }
    if (value >= -1 && value <= 64 && !Object.is(value, -0)) {
      return _CONST_SMALL_INTS.get(value);
    }
    return _mkFormula(value === 0 ? _AST_ZERO : { int: value }, EMPTY_SORTS, false, {
      value: { kind: 'int', val: value },
    });
  }
  if (typeof value === 'string') {
    if (value === '') return _CONST_EMPTY;
    return _mkFormula({ lit: value }, EMPTY_SORTS, false, {
      value: { kind: 'str', val: value },
      stringResult: true,
    });
  }
  if (value === null) return _CONST_NULL;
  if (value === undefined) return _CONST_UNDEF;
  if (typeof value === 'bigint') {
    return _mkFormula(_AST_ZERO, EMPTY_SORTS, false, {
      value: { kind: 'bigint', val: value },
      incompatible: true,
    });
  }
  return _mkFormula(_AST_TRUE, EMPTY_SORTS, true, {
    value: { kind: 'other', val: value },
    incompatible: true,
  });
}

// General AST-first custom-operator formula builder (e.g. `js.toLowerCase`,
// `js.trim`, `js.atob`, `js.urlProtocol`, `js.decodeURIComponent`).
function mkApp(op, argFormulas, opts) {
  const args = [];
  let sorts = Object.create(null);
  let incompat = false;
  let witnessOnly = false;
  for (let i = 0; i < argFormulas.length; i++) {
    const f = argFormulas[i];
    if (!f) return null;
    if (f.incompatible) incompat = true;
    if (f.witnessOnly) witnessOnly = true;
    const merged = mergeSorts(sorts, f.sorts);
    sorts = merged.sorts;
    if (merged.conflict) incompat = true;
    args.push(astOf(f));
  }
  const o = opts || {};
  return _mkFormula({ op, args }, sorts, !!o.isBool, {
    stringResult: !!o.stringResult,
    incompatible: incompat || !!o.incompatible,
    witnessOnly: witnessOnly || !!o.witnessOnly,
  });
}

function toBoolFormula(o) {
  if (!o) return null;
  if (o.isBool) return o;
  if (o.value) return mkConst(concreteTruthiness(o.value));
  const b = toBoolAst(o);
  return _mkFormula(b, o.sorts, true, {
    incompatible: !!o.incompatible,
    witnessOnly: !!o.witnessOnly,
  });
}

function mkNot(o) {
  if (!o) return null;
  if (o.value) return mkConst(!concreteTruthiness(o.value));
  const b = toBoolAst(o);
  const incompat = !!o.incompatible;
  const witnessOnly = !!o.witnessOnly;
  // Double-negation elimination: `(not (not X))` ≡ `X` for boolean ASTs.
  if (b && b.op === 'not' && b.args && b.args.length === 1) {
    return _mkFormula(b.args[0], o.sorts, true, { incompatible: incompat, witnessOnly });
  }
  return _mkFormula(
    { op: 'not', args: [b] },
    o.sorts,
    true,
    { incompatible: incompat, witnessOnly }
  );
}

// Extract the residual conjunction `delta` such that `extPath ≡ basePath ∧ delta`.
// Returns `{ ok: true, delta }` (with `delta === null` when `extPath ≡ basePath`),
// or `{ ok: false, delta: null }` when `extPath` is not a conjunction extension of `basePath`.
function extractPathDelta(basePath, extPath) {
  if (!extPath) return basePath ? { ok: false, delta: null } : { ok: true, delta: null };
  if (!basePath) return { ok: true, delta: extPath };
  if (extPath === basePath) return { ok: true, delta: null };
  const ta = astOf(basePath);
  const tb = astOf(extPath);
  if (!ta || !tb) return { ok: false, delta: null };
  if (astEquals(ta, tb)) return { ok: true, delta: null };
  const collectConj = (node, out) => {
    const stk = [node];
    while (stk.length > 0) {
      const n = stk.pop();
      if (n && n.op === 'and' && Array.isArray(n.args)) {
        for (let i = n.args.length - 1; i >= 0; i--) stk.push(n.args[i]);
      } else if (n) {
        out.push(n);
      }
    }
  };
  const ca = [];
  const cb = [];
  collectConj(ta, ca);
  collectConj(tb, cb);
  if (cb.length < ca.length) return { ok: false, delta: null };
  const matched = new Array(cb.length).fill(false);
  for (let i = 0; i < ca.length; i++) {
    let found = false;
    for (let j = 0; j < cb.length; j++) {
      if (!matched[j] && astEquals(ca[i], cb[j])) {
        matched[j] = true;
        found = true;
        break;
      }
    }
    if (!found) return { ok: false, delta: null };
  }
  const rest = [];
  for (let j = 0; j < cb.length; j++) {
    if (!matched[j]) rest.push(cb[j]);
  }
  if (rest.length === 0) return { ok: true, delta: null };
  const deltaAst = rest.length === 1 ? rest[0] : { op: 'and', args: rest };
  const delta = _formulaFromAstSubset(deltaAst, extPath);
  return { ok: true, delta };
}

function _formulaFromAstSubset(subAst, srcFormula) {
  const usedSyms = new Set();
  const walkSyms = (n) => {
    if (!n) return;
    if (n.sym !== undefined) { usedSyms.add(n.sym); return; }
    if (n.args) for (let i = 0; i < n.args.length; i++) walkSyms(n.args[i]);
  };
  walkSyms(subAst);
  const subSorts = Object.create(null);
  if (srcFormula && srcFormula.sorts && usedSyms.size > 0) {
    for (const s of usedSyms) {
      if (Object.prototype.hasOwnProperty.call(srcFormula.sorts, s)) {
        subSorts[s] = srcFormula.sorts[s];
      }
    }
    if (Object.keys(subSorts).length < usedSyms.size) {
      for (const k in srcFormula.sorts) {
        const q = quoteName(k).slice(1, -1);
        if (usedSyms.has(q)) subSorts[k] = srcFormula.sorts[k];
      }
    }
  }
  return _mkFormula(subAst, subSorts, true, {
    incompatible: !!(srcFormula && srcFormula.incompatible),
    witnessOnly: !!(srcFormula && srcFormula.witnessOnly),
  });
}

// Factor out top-level `and`-conjuncts shared by both `pathA` and `pathB`,
// returning `{ diffA, diffB }` where `pathA ≡ common ∧ diffA` and
// `pathB ≡ common ∧ diffB`. Under the joined path `common ∧ (diffA ∨ diffB)`,
// `ite(pathA, da, db) ≡ ite(diffA, da, db)`, preventing outer caller path
// conjuncts from leaking into joined heap-cell `ite` formulas.
function diffPathPrefix(pathA, pathB) {
  if (!pathA || !pathB || pathA === pathB) return { diffA: null, diffB: null };
  const ta = astOf(pathA);
  const tb = astOf(pathB);
  if (!ta || !tb) return { diffA: pathA, diffB: pathB };
  if (astEquals(ta, tb)) return { diffA: null, diffB: null };
  const collectConj = (node, out) => {
    const stk = [node];
    while (stk.length > 0) {
      const n = stk.pop();
      if (n && n.op === 'and' && Array.isArray(n.args)) {
        for (let i = n.args.length - 1; i >= 0; i--) stk.push(n.args[i]);
      } else if (n) {
        out.push(n);
      }
    }
  };
  const ca = [];
  const cb = [];
  collectConj(ta, ca);
  collectConj(tb, cb);
  const matchedA = new Uint8Array(ca.length);
  const matchedB = new Uint8Array(cb.length);
  let shared = 0;
  for (let i = 0; i < ca.length; i++) {
    for (let j = 0; j < cb.length; j++) {
      if (!matchedB[j] && astEquals(ca[i], cb[j])) {
        matchedA[i] = 1;
        matchedB[j] = 1;
        shared++;
        break;
      }
    }
  }
  if (shared === 0) return { diffA: pathA, diffB: pathB };
  const remA = [];
  for (let i = 0; i < ca.length; i++) if (!matchedA[i]) remA.push(ca[i]);
  const remB = [];
  for (let j = 0; j < cb.length; j++) if (!matchedB[j]) remB.push(cb[j]);
  const diffA = remA.length === 0
    ? null
    : _formulaFromAstSubset(remA.length === 1 ? remA[0] : { op: 'and', args: remA }, pathA);
  const diffB = remB.length === 0
    ? null
    : _formulaFromAstSubset(remB.length === 1 ? remB[0] : { op: 'and', args: remB }, pathB);
  return { diffA, diffB };
}

function mkAnd(a, b) {
  if (!a) return b;
  if (!b) return a;
  if (a.value) {
    if (concreteTruthiness(a.value)) return b;
    return a.value.kind === 'bool' ? a : mkConst(false);
  }
  if (b.value) {
    if (concreteTruthiness(b.value)) return a;
    return b.value.kind === 'bool' ? b : mkConst(false);
  }
  const { sorts, conflict } = mergeSorts(a.sorts, b.sorts);
  const ta = toBoolAst(a);
  const tb = toBoolAst(b);
  const incompat = !!(a.incompatible || b.incompatible || conflict);
  const witnessOnly = !!(a.witnessOnly || b.witnessOnly);
  if (!incompat) {
    if (astEquals(ta, tb)) return _mkFormula(ta, sorts, true, { witnessOnly });
    if ((ta.op === 'not' && ta.args && ta.args.length === 1 && astEquals(ta.args[0], tb)) ||
        (tb.op === 'not' && tb.args && tb.args.length === 1 && astEquals(tb.args[0], ta))) {
      return witnessOnly ? mkWitnessOnly(mkConst(false)) : mkConst(false);
    }
    // Check top-level conjuncts of `ta` against `tb` (and vice versa) so
    // `(and A B) ∧ A ≡ (and A B)` and `(and A B) ∧ (not A) ≡ false` fold
    // immediately on Layer 2 without spawning redundant or dead path variants.
    const collectConj = (node, out) => {
      const stk = [node];
      while (stk.length > 0) {
        const n = stk.pop();
        if (n && n.op === 'and' && Array.isArray(n.args)) {
          for (let i = n.args.length - 1; i >= 0; i--) stk.push(n.args[i]);
        } else if (n) {
          out.push(n);
        }
      }
    };
    const isNegOf = (x, y) =>
      (x.op === 'not' && x.args && x.args.length === 1 && astEquals(x.args[0], y)) ||
      (y.op === 'not' && y.args && y.args.length === 1 && astEquals(y.args[0], x));
    // Strip tautological `(or X (not X))` conjuncts so `(and (or P (not P)) Q)` ≡ `Q`.
    const isTautOr = (n) => !!(n && n.op === 'or' && Array.isArray(n.args) && n.args.length === 2 &&
      isNegOf(n.args[0], n.args[1]));
    if (isTautOr(ta) && !isTautOr(tb)) return _mkFormula(tb, sorts, true, { witnessOnly });
    if (isTautOr(tb) && !isTautOr(ta)) return _mkFormula(ta, sorts, true, { witnessOnly });
    if (ta.op === 'and' || tb.op === 'and') {
      const ca = [];
      const cb = [];
      collectConj(ta, ca);
      collectConj(tb, cb);
      const caByHash = new Map();
      for (let i = 0; i < ca.length; i++) {
        const h = astHash(ca[i]);
        let bucket = caByHash.get(h);
        if (!bucket) { bucket = []; caByHash.set(h, bucket); }
        bucket.push(ca[i]);
      }
      const extraB = [];
      for (let j = 0; j < cb.length; j++) {
        const bj = cb[j];
        const bh = astHash(bj);
        // Contradiction check: `bj` is `(not x)` where `x ∈ ca`, or `(not bj) ∈ ca`.
        const negTargetH = (bj.op === 'not' && bj.args && bj.args.length === 1)
          ? astHash(bj.args[0])
          : _notHashOf(bh);
        const negBucket = caByHash.get(negTargetH);
        if (negBucket) {
          for (let i = 0; i < negBucket.length; i++) {
            if (isNegOf(negBucket[i], bj)) return witnessOnly ? mkWitnessOnly(mkConst(false)) : mkConst(false);
          }
        }
        // Duplicate check: `bj ∈ ca`.
        let dup = false;
        const eqBucket = caByHash.get(bh);
        if (eqBucket) {
          for (let i = 0; i < eqBucket.length; i++) {
            if (astEquals(eqBucket[i], bj)) { dup = true; break; }
          }
        }
        if (!dup) extraB.push(bj);
      }
      if (extraB.length === 0) return _mkFormula(ta, sorts, true, { witnessOnly });
      if (extraB.length < cb.length) {
        let cur = ta;
        for (let j = 0; j < extraB.length; j++) {
          cur = { op: 'and', args: [cur, extraB[j]] };
        }
        return _mkFormula(cur, sorts, true, { witnessOnly });
      }
    }
  }
  return _mkFormula({ op: 'and', args: [ta, tb] }, sorts, true, { incompatible: incompat, witnessOnly });
}

function mkOrMany(formulas) {
  if (!Array.isArray(formulas) || formulas.length === 0) return null;
  let sorts = Object.create(null);
  let incompat = false;
  let witnessOnly = false;
  const terms = [];
  const seenByHash = new Map();
  const stack = [];
  for (let fi = formulas.length - 1; fi >= 0; fi--) {
    const f = formulas[fi];
    if (!f) continue;
    if (f.value) {
      if (concreteTruthiness(f.value)) return f.value.kind === 'bool' ? f : mkConst(true);
      continue;
    }
    const merged = mergeSorts(sorts, f.sorts);
    sorts = merged.sorts;
    if (merged.conflict || f.incompatible) incompat = true;
    if (f.witnessOnly) witnessOnly = true;
    stack.push(toBoolAst(f));
  }
  if (stack.length === 0) {
    return witnessOnly ? _mkFormula(mkConst(false).ast, sorts, true, { witnessOnly: true }) : mkConst(false);
  }
  if (incompat) {
    let cur = stack[stack.length - 1];
    for (let i = stack.length - 2; i >= 0; i--) {
      cur = { op: 'or', args: [cur, stack[i]] };
    }
    return _mkFormula(cur, sorts, true, { incompatible: true, witnessOnly });
  }
  while (stack.length > 0) {
    const node = stack.pop();
    if (!node) continue;
    if (node.bool === true) return mkConst(true);
    if (node.bool === false) continue;
    if (node.op === 'or' && Array.isArray(node.args)) {
      for (let i = node.args.length - 1; i >= 0; i--) stack.push(node.args[i]);
      continue;
    }
    const nh = astHash(node);
    const negH = (node.op === 'not' && node.args && node.args.length === 1)
      ? astHash(node.args[0])
      : _notHashOf(nh);
    const negBucket = seenByHash.get(negH);
    if (negBucket) {
      for (let i = 0; i < negBucket.length; i++) {
        const prev = negBucket[i];
        if ((prev.op === 'not' && prev.args && prev.args.length === 1 && astEquals(prev.args[0], node)) ||
            (node.op === 'not' && node.args && node.args.length === 1 && astEquals(node.args[0], prev))) {
          return mkConst(true);
        }
      }
    }
    let dup = false;
    let eqBucket = seenByHash.get(nh);
    if (eqBucket) {
      for (let i = 0; i < eqBucket.length; i++) {
        if (astEquals(eqBucket[i], node)) { dup = true; break; }
      }
    }
    if (!dup) {
      terms.push(node);
      if (!eqBucket) { eqBucket = []; seenByHash.set(nh, eqBucket); }
      eqBucket.push(node);
    }
  }
  if (terms.length === 0) {
    return witnessOnly ? _mkFormula(mkConst(false).ast, sorts, true, { witnessOnly: true }) : mkConst(false);
  }
  if (terms.length === 1) return _mkFormula(terms[0], sorts, true, { witnessOnly });
  let cur = terms[0];
  for (let i = 1; i < terms.length; i++) {
    cur = { op: 'or', args: [cur, terms[i]] };
  }
  return _mkFormula(cur, sorts, true, { witnessOnly });
}

function mkOr(a, b) {
  if (!a) return b;
  if (!b) return a;
  if (a.value) {
    if (concreteTruthiness(a.value)) return a.value.kind === 'bool' ? a : mkConst(true);
    return b;
  }
  if (b.value) {
    if (concreteTruthiness(b.value)) return b.value.kind === 'bool' ? b : mkConst(true);
    return a;
  }
  if (!a.incompatible && !b.incompatible) {
    const aa = toBoolAst(a);
    const bb = toBoolAst(b);
    if (aa && bb && (
      (aa.op === 'not' && aa.args && aa.args.length === 1 && astEquals(aa.args[0], bb)) ||
      (bb.op === 'not' && bb.args && bb.args.length === 1 && astEquals(bb.args[0], aa))
    )) {
      return mkConst(true);
    }
  }
  return mkOrMany([a, b]);
}

function mkCmp(op, l, r) {
  if (!l || !r) return null;
  if (l.value && r.value && l.value.kind !== 'other' && r.value.kind !== 'other') {
    const lv = l.value.val;
    const rv = r.value.val;
    let ok;
    switch (op) {
      case '<':   ok = lv < rv; break;
      case '>':   ok = lv > rv; break;
      case '<=':  ok = lv <= rv; break;
      case '>=':  ok = lv >= rv; break;
      case '==':  ok = lv == rv; break;       // eslint-disable-line eqeqeq
      case '===': ok = lv === rv; break;
      case '!=':  ok = lv != rv; break;       // eslint-disable-line eqeqeq
      case '!==': ok = lv !== rv; break;
      default:    return null;
    }
    return mkConst(ok);
  }

  // `_indexOfZero` (from `indexOf(needle)`) and `_lastIndexOfZero` (from
  // `lastIndexOf(needle)`, marked `incompatible: true` so non-presence position
  // comparisons like `=== 2` stay soundly opaque) both lower exact presence
  // comparisons (`=== -1`, `<= -1`, `< 0`, `!== -1`, `> -1`, `>= 0`) to
  // `(not (str.contains h n))` / `(str.contains h n)`.
  let io = null;
  let cmpOp = op;
  let numVal = null;
  if (!r.incompatible && r.value && r.value.kind === 'int') {
    if (!l.incompatible && l._indexOfZero) {
      io = l._indexOfZero;
      numVal = r.value.val;
    } else if (l._lastIndexOfZero) {
      io = l._lastIndexOfZero;
      numVal = r.value.val;
    }
  } else if (!l.incompatible && l.value && l.value.kind === 'int') {
    if (!r.incompatible && r._indexOfZero) {
      io = r._indexOfZero;
      numVal = l.value.val;
    } else if (r._lastIndexOfZero) {
      io = r._lastIndexOfZero;
      numVal = l.value.val;
    }
    if (io !== null) {
      if (op === '<') cmpOp = '>';
      else if (op === '>') cmpOp = '<';
      else if (op === '<=') cmpOp = '>=';
      else if (op === '>=') cmpOp = '<=';
    }
  }
  if (io !== null && numVal !== null) {
    if (((cmpOp === '===' || cmpOp === '==' || cmpOp === '<=') && numVal === -1) ||
        (cmpOp === '<' && numVal === 0)) {
      const res = mkNot(mkContains(io.haystack, io.needle));
      return (l.witnessOnly || r.witnessOnly) ? mkWitnessOnly(res) : res;
    }
    if (((cmpOp === '!==' || cmpOp === '!=' || cmpOp === '>') && numVal === -1) ||
        (cmpOp === '>=' && numVal === 0)) {
      const res = mkContains(io.haystack, io.needle);
      return (l.witnessOnly || r.witnessOnly) ? mkWitnessOnly(res) : res;
    }
  }

  const isOrder = (op === '<' || op === '>' || op === '<=' || op === '>=');
  const isEq = (op === '==' || op === '===' || op === '!=' || op === '!==');
  if (!isOrder && !isEq) return null;

  let targetSort;
  if (isOrder) {
    targetSort = 'Int';
  } else {
    const ls = sortOf(l);
    const rs = sortOf(r);
    if (ls === rs) {
      targetSort = ls;
    } else if (isUpgradableBareSym(l) && !isUpgradableBareSym(r)) {
      targetSort = rs;
    } else if (isUpgradableBareSym(r) && !isUpgradableBareSym(l)) {
      targetSort = ls;
    } else {
      targetSort = ls;
    }
  }

  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: l, targetSort },
    { formula: r, targetSort },
  ]);

  const la = astOf(l);
  const ra = astOf(r);
  if (!incompatible && !witnessOnly && l.expr && l.expr === r.expr) {
    if (op === '==' || op === '===' || op === '<=' || op === '>=') return mkConst(true);
    if (op === '!=' || op === '!==' || op === '<' || op === '>') return mkConst(false);
  }
  if (op === '!=' || op === '!==') {
    return _mkFormula(
      { op: 'not', args: [{ op: '=', args: [la, ra] }] },
      sorts, true, { incompatible, witnessOnly }
    );
  }
  const smtOp = (op === '==' || op === '===') ? '=' : op;
  return _mkFormula({ op: smtOp, args: [la, ra] }, sorts, true, { incompatible, witnessOnly });
}

function coerceConcreteToString(f) {
  if (!f || !f.value) return f;
  if (f.value.kind === 'str') return f;
  if (f.value.kind === 'other' || f.value.kind === 'bigint') return f;
  return mkConst(String(f.value.val));
}

function mkConcat(l, r) {
  if (!l || !r) return null;
  const lc = coerceConcreteToString(l);
  const rc = coerceConcreteToString(r);
  if (lc.value && lc.value.kind === 'str' && rc.value && rc.value.kind === 'str') {
    return mkConst(lc.value.val + rc.value.val);
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: lc, targetSort: 'String' },
    { formula: rc, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.++', args: [astOf(lc), astOf(rc)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkLength(s) {
  if (!s) return null;
  if (s.value && s.value.kind === 'str') return mkConst(s.value.val.length);
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
  ]);
  return _mkFormula({ op: 'str.len', args: [astOf(s)] }, sorts, false, { incompatible, witnessOnly });
}

function mkContains(haystack, needle) {
  if (!haystack || !needle) return null;
  if (haystack.value && haystack.value.kind === 'str' &&
      needle.value && needle.value.kind === 'str') {
    return mkConst(haystack.value.val.indexOf(needle.value.val) >= 0);
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: haystack, targetSort: 'String' },
    { formula: needle, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.contains', args: [astOf(haystack), astOf(needle)] },
    sorts, true, { incompatible, witnessOnly }
  );
}

function mkPrefixOf(prefix, full) {
  if (!prefix || !full) return null;
  if (prefix.value && prefix.value.kind === 'str' &&
      full.value && full.value.kind === 'str') {
    return mkConst(full.value.val.indexOf(prefix.value.val) === 0);
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: prefix, targetSort: 'String' },
    { formula: full, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.prefixof', args: [astOf(prefix), astOf(full)] },
    sorts, true, { incompatible, witnessOnly }
  );
}

function mkSuffixOf(suffix, full) {
  if (!suffix || !full) return null;
  if (suffix.value && suffix.value.kind === 'str' &&
      full.value && full.value.kind === 'str') {
    const sv = suffix.value.val;
    const fv = full.value.val;
    return mkConst(fv.length >= sv.length && fv.slice(fv.length - sv.length) === sv);
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: suffix, targetSort: 'String' },
    { formula: full, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.suffixof', args: [astOf(suffix), astOf(full)] },
    sorts, true, { incompatible, witnessOnly }
  );
}

function mkInRe(s, reAst) {
  if (!s || !reAst) return null;
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.in_re', args: [astOf(s), reAst] },
    sorts, true, { incompatible, witnessOnly }
  );
}

function mkSubstr(s, start, length) {
  if (!s || !start || !length) return null;
  if (s.value && s.value.kind === 'str' &&
      start.value && start.value.kind === 'int' &&
      length.value && length.value.kind === 'int') {
    const sv = s.value.val;
    const a = start.value.val;
    const len = length.value.val;
    if (a < 0 || len <= 0 || a >= sv.length) return mkConst('');
    return mkConst(sv.slice(a, a + len));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
    { formula: start, targetSort: 'Int' },
    { formula: length, targetSort: 'Int' },
  ]);
  return _mkFormula(
    { op: 'str.substr', args: [astOf(s), astOf(start), astOf(length)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkAt(s, i) {
  if (!s || !i) return null;
  if (s.value && s.value.kind === 'str' &&
      i.value && i.value.kind === 'int') {
    return mkConst(s.value.val.charAt(i.value.val));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
    { formula: i, targetSort: 'Int' },
  ]);
  return _mkFormula(
    { op: 'str.at', args: [astOf(s), astOf(i)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkIndexOf(haystack, needle, offset) {
  if (!haystack || !needle) return null;
  let off = offset || mkConst(0);
  if (off.value && off.value.kind === 'int' && off.value.val < 0) {
    off = mkConst(0);
  }
  if (haystack.value && haystack.value.kind === 'str' &&
      needle.value && needle.value.kind === 'str' &&
      off.value && off.value.kind === 'int') {
    return mkConst(haystack.value.val.indexOf(needle.value.val, off.value.val));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: haystack, targetSort: 'String' },
    { formula: needle, targetSort: 'String' },
    { formula: off, targetSort: 'Int' },
  ]);
  const hayAst = astOf(haystack);
  const needleAst = astOf(needle);
  const offAst = astOf(off);
  const offIsConcreteNonNeg = !!(off.value && off.value.kind === 'int' && off.value.val >= 0);
  const offIsConcreteZero = !!(off.value && off.value.kind === 'int' && off.value.val === 0);
  const effOffAst = offIsConcreteNonNeg
    ? offAst
    : { op: 'ite', args: [{ op: '<', args: [offAst, _AST_ZERO] }, _AST_ZERO, offAst] };
  const needleIsConcrete = !!(needle.value && needle.value.kind === 'str');
  const needleIsEmpty = needleIsConcrete && needle.value.val === '';
  const lenAst = { op: 'str.len', args: [hayAst] };

  let ast;
  if (needleIsEmpty) {
    // JS `s.indexOf("", off)` returns `Math.min(Math.max(0, off), s.length)`
    // (never -1), whereas SMT-LIB `(str.indexof s "" off)` returns -1 when `off > s.length`.
    const clampHi = { op: 'ite', args: [{ op: '>', args: [offAst, lenAst] }, lenAst, offAst] };
    ast = offIsConcreteNonNeg
      ? clampHi
      : { op: 'ite', args: [{ op: '<', args: [offAst, _AST_ZERO] }, _AST_ZERO, clampHi] };
  } else if (!needleIsConcrete && !offIsConcreteZero) {
    const emptyBranch = { op: 'ite', args: [{ op: '<', args: [effOffAst, lenAst] }, effOffAst, lenAst] };
    ast = {
      op: 'ite',
      args: [
        { op: '=', args: [needleAst, _AST_EMPTY] },
        emptyBranch,
        { op: 'str.indexof', args: [hayAst, needleAst, effOffAst] },
      ],
    };
  } else {
    ast = { op: 'str.indexof', args: [hayAst, needleAst, effOffAst] };
  }

  const extra = { incompatible, witnessOnly };
  if (!incompatible && offIsConcreteZero) {
    extra._indexOfZero = { haystack, needle };
  }
  return _mkFormula(ast, sorts, false, extra);
}

// `String.prototype.lastIndexOf(needle)` (no fromIndex): returns `-1` iff
// `!(str.contains haystack needle)`. Marked `incompatible: true` so exact
// position comparisons (`=== 2`) remain soundly opaque while presence checks
// (`=== -1` / `!== -1` / `< 0` / `>= 0`) lower cleanly in `mkCmp`.
function mkLastIndexOf(haystack, needle) {
  if (!haystack || !needle) return null;
  if (haystack.value && haystack.value.kind === 'str' &&
      needle.value && needle.value.kind === 'str') {
    return mkConst(haystack.value.val.lastIndexOf(needle.value.val));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: haystack, targetSort: 'String' },
    { formula: needle, targetSort: 'String' },
  ]);
  const extra = { incompatible: true, witnessOnly };
  if (!incompatible) {
    extra._lastIndexOfZero = { haystack, needle };
  }
  return _mkFormula(
    { op: 'js.lastIndexOf', args: [astOf(haystack), astOf(needle)] },
    sorts,
    false,
    extra
  );
}

function mkReplace(s, from, to) {
  if (!s || !from || !to) return null;
  if (s.value && s.value.kind === 'str' &&
      from.value && from.value.kind === 'str' &&
      to.value && to.value.kind === 'str') {
    const sv = s.value.val, fv = from.value.val, tv = to.value.val;
    const i = sv.indexOf(fv);
    return mkConst(i < 0 ? sv : sv.slice(0, i) + tv + sv.slice(i + fv.length));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
    { formula: from, targetSort: 'String' },
    { formula: to, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'str.replace', args: [astOf(s), astOf(from), astOf(to)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkReplaceAll(s, from, to) {
  if (!s || !from || !to) return null;
  if (s.value && s.value.kind === 'str' &&
      from.value && from.value.kind === 'str' &&
      to.value && to.value.kind === 'str') {
    const fv = from.value.val;
    const sv = s.value.val;
    const tv = to.value.val;
    if (fv === '') {
      return mkConst(sv === '' ? tv : tv + sv.split('').join(tv) + tv);
    }
    return mkConst(sv.split(fv).join(tv));
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
    { formula: from, targetSort: 'String' },
    { formula: to, targetSort: 'String' },
  ]);
  // SMT-LIB `str.replace_all(s, "", r)` returns `s`, whereas JS `replaceAll("", r)`
  // inserts `r` between every code unit; require a concrete non-empty needle.
  const emptyOrSymNeedle = !(from.value && from.value.kind === 'str' && from.value.val !== '');
  return _mkFormula(
    { op: 'str.replace_all', args: [astOf(s), astOf(from), astOf(to)] },
    sorts, false, { stringResult: true, incompatible: incompatible || emptyOrSymNeedle, witnessOnly }
  );
}

function mkToLower(s) {
  if (!s) return null;
  if (s.value && s.value.kind === 'str') return mkConst(s.value.val.toLowerCase());
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'js.toLowerCase', args: [astOf(s)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkToUpper(s) {
  if (!s) return null;
  if (s.value && s.value.kind === 'str') return mkConst(s.value.val.toUpperCase());
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: s, targetSort: 'String' },
  ]);
  return _mkFormula(
    { op: 'js.toUpperCase', args: [astOf(s)] },
    sorts, false, { stringResult: true, incompatible, witnessOnly }
  );
}

function mkIte(cond, thenF, elseF) {
  if (!cond || !thenF || !elseF) return null;
  if (cond.value) {
    return concreteTruthiness(cond.value) ? thenF : elseF;
  }
  if (thenF === elseF || (astEquals(astOf(thenF), astOf(elseF)) &&
      sortOf(thenF) === sortOf(elseF) &&
      !thenF.incompatible && !elseF.incompatible)) {
    return (cond.witnessOnly || thenF.witnessOnly || elseF.witnessOnly) ? mkWitnessOnly(thenF) : thenF;
  }
  if (thenF.value && thenF.value.kind === 'bool' &&
      elseF.value && elseF.value.kind === 'bool') {
    if (thenF.value.val === true && elseF.value.val === false) {
      if (cond.isBool) return cond;
      return _mkFormula(toBoolAst(cond), cond.sorts, true, {
        incompatible: !!cond.incompatible,
        witnessOnly: !!cond.witnessOnly,
      });
    }
    if (thenF.value.val === false && elseF.value.val === true) {
      return mkNot(cond);
    }
  }

  const ts = sortOf(thenF);
  const es = sortOf(elseF);
  let branchSort;
  if (ts === es) {
    branchSort = ts;
  } else if (isUpgradableBareSym(thenF) && !isUpgradableBareSym(elseF)) {
    branchSort = es;
  } else if (isUpgradableBareSym(elseF) && !isUpgradableBareSym(thenF)) {
    branchSort = ts;
  } else {
    branchSort = ts;
  }

  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: cond, targetSort: null },
    { formula: thenF, targetSort: branchSort },
    { formula: elseF, targetSort: branchSort },
  ]);

  return _mkFormula(
    { op: 'ite', args: [toBoolAst(cond), astOf(thenF), astOf(elseF)] },
    sorts, branchSort === 'Bool',
    { stringResult: branchSort === 'String', incompatible, witnessOnly }
  );
}

function mkArith(op, l, r) {
  if (!l || !r) return null;
  if (l.value && l.value.kind === 'int' && r.value && r.value.kind === 'int') {
    switch (op) {
      case '+': return mkConst(l.value.val + r.value.val);
      case '-': return mkConst(l.value.val - r.value.val);
      case '*': return mkConst(l.value.val * r.value.val);
      case '/': if (r.value.val !== 0) return mkConst(Math.trunc(l.value.val / r.value.val)); break;
      case '%': if (r.value.val !== 0) { const rem = l.value.val % r.value.val; return mkConst(rem === 0 ? 0 : rem); } break;
    }
  }
  const smtOp = op === '/' ? 'div' : op === '%' ? 'mod' : op;
  if (smtOp !== '+' && smtOp !== '-' && smtOp !== '*' && smtOp !== 'div' && smtOp !== 'mod') {
    return null;
  }
  const { sorts, incompatible, witnessOnly } = resolveOperandSorts([
    { formula: l, targetSort: 'Int' },
    { formula: r, targetSort: 'Int' },
  ]);
  // JS `/` is IEEE-754 float division and JS `%` is truncated remainder
  // (plus `/ 0` and `% 0` yield Infinity/NaN), which diverge from SMT-LIB
  // total Euclidean `div`/`mod` on non-exact or negative operands. Mark
  // symbolic `div`/`mod` incompatible so Z3 never falsely refutes a path.
  const divModIncompat = (smtOp === 'div' || smtOp === 'mod');
  return _mkFormula(
    { op: smtOp, args: [astOf(l), astOf(r)] },
    sorts, false, { incompatible: incompatible || divModIncompat, witnessOnly }
  );
}

// hasSym(o) — true iff the formula references at least one sym.
// Used by the engine to decide whether SMT can possibly help.
function hasSym(o) {
  if (!o || !o.sorts) return false;
  for (const k in o.sorts) {
    return true;
  }
  return false;
}

// emitDeclarations(formula) — return the SMT-LIB declare-const
// lines a solver needs before asserting `formula`. Used by the
// Z3 driver in Phase D.
function emitDeclarations(formula) {
  if (!formula || !formula.sorts) return '';
  const lines = [];
  for (const k in formula.sorts) {
    lines.push('(declare-const ' + quoteName(k) + ' ' + formula.sorts[k] + ')');
  }
  return lines.join('\n');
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

// Extract the leading static string literal prefix of an SMT string expression
// before the first symbolic operand (iteratively walking `str.++` trees).
function extractStaticPrefix(formulaOrExpr) {
  const root = astOf(formulaOrExpr);
  if (!root) return '';
  const stack = [root];
  let prefix = '';
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) break;
    if (n.lit !== undefined) { prefix += n.lit; continue; }
    if (n.op === 'str.++' && Array.isArray(n.args)) {
      for (let i = n.args.length - 1; i >= 0; i--) stack.push(n.args[i]);
      continue;
    }
    break;
  }
  return prefix;
}

// Render an SMT `str.++` tree as a human-readable URL/endpoint pattern with
// `<*>` placeholders for symbolic segments (used by fetch-trace).
function extractConcatPattern(formulaOrExpr) {
  const root = astOf(formulaOrExpr);
  if (!root) return null;
  const parts = [];
  let hasLit = false;
  const stack = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.lit !== undefined) {
      if (n.lit.length > 0) {
        hasLit = true;
        parts.push(n.lit);
      }
      continue;
    }
    if (n.op === 'str.++' && Array.isArray(n.args)) {
      for (let i = n.args.length - 1; i >= 0; i--) stack.push(n.args[i]);
      continue;
    }
    if (parts.length === 0 || parts[parts.length - 1] !== '<*>') {
      parts.push('<*>');
    }
  }
  return hasLit ? parts.join('') : null;
}

// --- Catch-free JS string codecs (shared by evalSmtString & src/z3.js) ---

const _B64_CHARS = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
const _B64_DEC = (() => {
  const t = new Int8Array(128).fill(-1);
  for (let i = 0; i < _B64_CHARS.length; i++) t[_B64_CHARS.charCodeAt(i)] = i;
  return t;
})();

function encodeBase64Latin1(raw) {
  if (typeof raw !== 'string') return null;
  let out = '';
  for (let i = 0; i < raw.length; i += 3) {
    const b0 = raw.charCodeAt(i);
    if (b0 > 255) return null;
    const has1 = i + 1 < raw.length;
    const has2 = i + 2 < raw.length;
    const b1 = has1 ? raw.charCodeAt(i + 1) : 0;
    const b2 = has2 ? raw.charCodeAt(i + 2) : 0;
    if (b1 > 255 || b2 > 255) return null;
    out += _B64_CHARS[b0 >> 2];
    out += _B64_CHARS[((b0 & 3) << 4) | (b1 >> 4)];
    out += has1 ? _B64_CHARS[((b1 & 15) << 2) | (b2 >> 6)] : '=';
    out += has2 ? _B64_CHARS[b2 & 63] : '=';
  }
  return out;
}

function decodeBase64Latin1(raw) {
  if (typeof raw !== 'string') return null;
  const s = raw.replace(/[\t\n\f\r ]+/g, '');
  let clean = s;
  if (clean.length % 4 === 0) {
    if (clean.endsWith('==')) clean = clean.slice(0, -2);
    else if (clean.endsWith('=')) clean = clean.slice(0, -1);
  }
  if (clean.length % 4 === 1) return null;
  if (clean.indexOf('=') >= 0) return null;
  let out = '';
  let buf = 0;
  let bits = 0;
  for (let i = 0; i < clean.length; i++) {
    const cc = clean.charCodeAt(i);
    if (cc >= 128) return null;
    const v = _B64_DEC[cc];
    if (v < 0) return null;
    buf = (buf << 6) | v;
    bits += 6;
    if (bits >= 8) {
      bits -= 8;
      out += String.fromCharCode((buf >> bits) & 0xff);
    }
  }
  return out;
}

function _hexVal(cc) {
  if (cc >= 48 && cc <= 57) return cc - 48;
  if (cc >= 65 && cc <= 70) return cc - 55;
  if (cc >= 97 && cc <= 102) return cc - 87;
  return -1;
}

function _hasLoneSurrogate(s) {
  for (let i = 0; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c >= 0xD800 && c <= 0xDBFF) {
      if (i + 1 >= s.length) return true;
      const nx = s.charCodeAt(i + 1);
      if (nx < 0xDC00 || nx > 0xDFFF) return true;
      i++;
    } else if (c >= 0xDC00 && c <= 0xDFFF) {
      return true;
    }
  }
  return false;
}

function encodePercentUtf8(raw, isUri) {
  if (typeof raw !== 'string' || _hasLoneSurrogate(raw)) return null;
  return isUri ? encodeURI(raw) : encodeURIComponent(raw);
}

const _URI_RESERVED = ';/?:@&=+$,#';

// Catch-free strict UTF-8 percent decoder (matches JS decodeURIComponent / decodeURI).
function decodePercentUtf8(raw, isUri) {
  if (typeof raw !== 'string') return null;
  let out = '';
  for (let i = 0; i < raw.length; i++) {
    if (raw.charCodeAt(i) !== 37) {
      out += raw[i];
      continue;
    }
    if (i + 2 >= raw.length) return null;
    const h1 = _hexVal(raw.charCodeAt(i + 1));
    const h2 = _hexVal(raw.charCodeAt(i + 2));
    if (h1 < 0 || h2 < 0) return null;
    const b0 = (h1 << 4) | h2;
    if (b0 < 0x80) {
      const ch = String.fromCharCode(b0);
      if (isUri && _URI_RESERVED.indexOf(ch) !== -1) {
        out += raw.slice(i, i + 3);
      } else {
        out += ch;
      }
      i += 2;
      continue;
    }
    let count = 0;
    let cp = 0;
    let minCp = 0;
    if ((b0 & 0xE0) === 0xC0) { count = 2; cp = b0 & 0x1F; minCp = 0x80; }
    else if ((b0 & 0xF0) === 0xE0) { count = 3; cp = b0 & 0x0F; minCp = 0x800; }
    else if ((b0 & 0xF8) === 0xF0) { count = 4; cp = b0 & 0x07; minCp = 0x10000; }
    else return null;
    if (i + count * 3 - 1 >= raw.length) return null;
    for (let k = 1; k < count; k++) {
      const off = i + k * 3;
      if (raw.charCodeAt(off) !== 37) return null;
      const a = _hexVal(raw.charCodeAt(off + 1));
      const b = _hexVal(raw.charCodeAt(off + 2));
      if (a < 0 || b < 0) return null;
      const bk = (a << 4) | b;
      if ((bk & 0xC0) !== 0x80) return null;
      cp = (cp << 6) | (bk & 0x3F);
    }
    if (cp < minCp || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return null;
    out += String.fromCodePoint(cp);
    i += count * 3 - 1;
  }
  return out;
}

// Catch-free JSON string body parser + exact round-trip check for `js.jsonStringifyInner`.
function decodeJsonStringInner(raw) {
  if (typeof raw !== 'string') return null;
  let out = '';
  for (let i = 0; i < raw.length; i++) {
    const cc = raw.charCodeAt(i);
    if (cc < 0x20 || cc === 0x22) return null; // unescaped control char or `"`
    if (cc !== 0x5c) {
      out += raw[i];
      continue;
    }
    if (i + 1 >= raw.length) return null;
    const nx = raw[++i];
    if (nx === '"' || nx === '\\' || nx === '/') { out += nx; continue; }
    if (nx === 'b') { out += '\b'; continue; }
    if (nx === 'f') { out += '\f'; continue; }
    if (nx === 'n') { out += '\n'; continue; }
    if (nx === 'r') { out += '\r'; continue; }
    if (nx === 't') { out += '\t'; continue; }
    if (nx === 'u') {
      if (i + 4 >= raw.length) return null;
      let code = 0;
      for (let k = 1; k <= 4; k++) {
        const hv = _hexVal(raw.charCodeAt(i + k));
        if (hv < 0) return null;
        code = (code << 4) | hv;
      }
      out += String.fromCharCode(code);
      i += 4;
      continue;
    }
    return null;
  }
  if (JSON.stringify(out).slice(1, -1) !== raw) return null;
  return out;
}

const _EVAL_UNSUPPORTED = Symbol('smt-eval-unsupported');

// Strictly iterative concrete SMT expression evaluator under `witness`.
// When `strictStandard` is true, only exact standard SMT-LIB 2.6 operators
// (with exact safe-integer arithmetic) are evaluated so any `true` result is
// a mathematically sound witness of satisfiability in Z3.
function _evalSmtAst(root, witness, strictStandard) {
  if (!root || !witness || typeof witness !== 'object') return _EVAL_UNSUPPORTED;

  const stack = [{ node: root, idx: 0, vals: null, sawUnsupported: false }];
  let lastVal = _EVAL_UNSUPPORTED;

  while (stack.length > 0) {
    const f = stack[stack.length - 1];
    const n = f.node;
    if (!n) { lastVal = _EVAL_UNSUPPORTED; stack.pop(); continue; }
    if (n.lit !== undefined) { lastVal = n.lit; stack.pop(); continue; }
    if (n.int !== undefined) { lastVal = n.int; stack.pop(); continue; }
    if (n.bool !== undefined) { lastVal = n.bool; stack.pop(); continue; }
    if (n.sym !== undefined) {
      if (n.piped) {
        const unq = unquoteName(n.sym);
        lastVal = Object.prototype.hasOwnProperty.call(witness, unq)
          ? witness[unq]
          : _EVAL_UNSUPPORTED;
      } else {
        lastVal = Object.prototype.hasOwnProperty.call(witness, n.sym)
          ? witness[n.sym]
          : _EVAL_UNSUPPORTED;
      }
      stack.pop();
      continue;
    }
    if (!Array.isArray(n.args)) { lastVal = _EVAL_UNSUPPORTED; stack.pop(); continue; }

    // Short-circuiting iterative evaluation for `ite`, `and`, `or`, `=>`.
    if (n.op === 'ite') {
      if (n.args.length !== 3) { lastVal = _EVAL_UNSUPPORTED; stack.pop(); continue; }
      if (f.idx === 0) {
        f.idx = 1;
        stack.push({ node: n.args[0], idx: 0, vals: null, sawUnsupported: false });
        continue;
      }
      if (typeof lastVal !== 'boolean') { lastVal = _EVAL_UNSUPPORTED; stack.pop(); continue; }
      stack[stack.length - 1] = {
        node: lastVal ? n.args[1] : n.args[2],
        idx: 0,
        vals: null,
        sawUnsupported: false,
      };
      continue;
    }
    if (n.op === 'and' || n.op === 'or') {
      const shortVal = n.op === 'and' ? false : true;
      if (f.idx > 0) {
        if (lastVal === shortVal) {
          lastVal = shortVal;
          stack.pop();
          continue;
        }
        if (lastVal === _EVAL_UNSUPPORTED) {
          f.sawUnsupported = true;
        } else if (typeof lastVal !== 'boolean') {
          lastVal = _EVAL_UNSUPPORTED;
          stack.pop();
          continue;
        }
      }
      if (f.idx < n.args.length) {
        stack.push({ node: n.args[f.idx++], idx: 0, vals: null, sawUnsupported: false });
        continue;
      }
      lastVal = f.sawUnsupported ? _EVAL_UNSUPPORTED : !shortVal;
      stack.pop();
      continue;
    }
    if (n.op === '=>') {
      if (n.args.length !== 2) { lastVal = _EVAL_UNSUPPORTED; stack.pop(); continue; }
      if (f.idx === 0) {
        f.idx = 1;
        stack.push({ node: n.args[0], idx: 0, vals: null, sawUnsupported: false });
        continue;
      }
      if (f.idx === 1) {
        if (lastVal === false) { lastVal = true; stack.pop(); continue; }
        if (lastVal !== true) { lastVal = _EVAL_UNSUPPORTED; stack.pop(); continue; }
        f.idx = 2;
        stack.push({ node: n.args[1], idx: 0, vals: null, sawUnsupported: false });
        continue;
      }
      lastVal = typeof lastVal === 'boolean' ? lastVal : _EVAL_UNSUPPORTED;
      stack.pop();
      continue;
    }

    if (!f.vals) f.vals = [];
    if (f.idx > 0) {
      if (lastVal === _EVAL_UNSUPPORTED) {
        stack.pop();
        continue;
      }
      f.vals.push(lastVal);
    }
    if (f.idx < n.args.length) {
      const child = n.args[f.idx++];
      stack.push({ node: child, idx: 0, vals: null, sawUnsupported: false });
      continue;
    }
    stack.pop();
    const args = f.vals;
    const str = (k) => typeof args[k] === 'string';
    const num = (k) => typeof args[k] === 'number' && (!strictStandard || Number.isSafeInteger(args[k]));
    let res = _EVAL_UNSUPPORTED;
    switch (n.op) {
      case 'str.++':
        res = args.every(x => typeof x === 'string') ? args.join('') : _EVAL_UNSUPPORTED;
        break;
      case 'str.substr':
        if (str(0) && num(1) && num(2)) {
          res = (args[1] < 0 || args[2] <= 0 || args[1] >= args[0].length)
            ? ''
            : args[0].slice(args[1], args[1] + args[2]);
        }
        break;
      case 'str.at':
        if (str(0) && num(1)) {
          res = (args[1] < 0 || args[1] >= args[0].length) ? '' : args[0][args[1]];
        }
        break;
      case 'str.len':
        res = str(0) ? args[0].length : _EVAL_UNSUPPORTED;
        break;
      case 'str.replace':
        if (str(0) && str(1) && str(2)) {
          if (args[1] === '') res = args[2] + args[0];
          else {
            const p = args[0].indexOf(args[1]);
            res = p < 0 ? args[0] : args[0].slice(0, p) + args[2] + args[0].slice(p + args[1].length);
          }
        }
        break;
      case 'str.replace_all':
        if (str(0) && str(1) && str(2)) {
          res = args[1] === '' ? args[0] : args[0].split(args[1]).join(args[2]);
        }
        break;
      case 'str.indexof':
        if (str(0) && str(1) && num(2)) {
          res = (args[2] < 0 || args[2] > args[0].length) ? -1 : args[0].indexOf(args[1], args[2]);
        }
        break;
      case 'str.contains': res = (str(0) && str(1)) ? args[0].indexOf(args[1]) >= 0 : _EVAL_UNSUPPORTED; break;
      case 'str.prefixof': res = (str(0) && str(1)) ? args[1].startsWith(args[0]) : _EVAL_UNSUPPORTED; break;
      case 'str.suffixof': res = (str(0) && str(1)) ? args[1].endsWith(args[0]) : _EVAL_UNSUPPORTED; break;
      case '+':
        if (args.every((_, k) => num(k))) {
          const sum = args.reduce((a, b) => a + b, 0);
          res = (!strictStandard || Number.isSafeInteger(sum)) ? sum : _EVAL_UNSUPPORTED;
        }
        break;
      case '-':
        if (args.length === 1 && num(0)) {
          const v = -args[0];
          res = (!strictStandard || Number.isSafeInteger(v)) ? v : _EVAL_UNSUPPORTED;
        } else if (args.length === 2 && num(0) && num(1)) {
          const v = args[0] - args[1];
          res = (!strictStandard || Number.isSafeInteger(v)) ? v : _EVAL_UNSUPPORTED;
        }
        break;
      case '*':
        if (args.every((_, k) => num(k))) {
          const prod = args.reduce((a, b) => a * b, 1);
          res = (!strictStandard || Number.isSafeInteger(prod)) ? prod : _EVAL_UNSUPPORTED;
        }
        break;
      case '=': res = args.length === 2 ? args[0] === args[1] : _EVAL_UNSUPPORTED; break;
      case '<': res = (num(0) && num(1)) ? args[0] < args[1] : _EVAL_UNSUPPORTED; break;
      case '<=': res = (num(0) && num(1)) ? args[0] <= args[1] : _EVAL_UNSUPPORTED; break;
      case '>': res = (num(0) && num(1)) ? args[0] > args[1] : _EVAL_UNSUPPORTED; break;
      case '>=': res = (num(0) && num(1)) ? args[0] >= args[1] : _EVAL_UNSUPPORTED; break;
      case 'not': res = typeof args[0] === 'boolean' ? !args[0] : _EVAL_UNSUPPORTED; break;
      case 'div':
        if (num(0) && num(1) && args[1] !== 0) {
          const q = args[1] > 0 ? Math.floor(args[0] / args[1]) : Math.ceil(args[0] / args[1]);
          const v = q === 0 ? 0 : q;
          res = (!strictStandard || Number.isSafeInteger(v)) ? v : _EVAL_UNSUPPORTED;
        }
        break;
      case 'mod':
        if (num(0) && num(1) && args[1] !== 0) {
          const q = args[1] > 0 ? Math.floor(args[0] / args[1]) : Math.ceil(args[0] / args[1]);
          const r = args[0] - args[1] * q;
          const v = r === 0 ? 0 : r;
          res = (!strictStandard || Number.isSafeInteger(v)) ? v : _EVAL_UNSUPPORTED;
        }
        break;
      case 'str.to_lower':
      case 'js.toLowerCase': res = (!strictStandard && str(0)) ? args[0].toLowerCase() : _EVAL_UNSUPPORTED; break;
      case 'str.to_upper':
      case 'js.toUpperCase': res = (!strictStandard && str(0)) ? args[0].toUpperCase() : _EVAL_UNSUPPORTED; break;
      case 'js.trim': res = (!strictStandard && str(0)) ? args[0].trim() : _EVAL_UNSUPPORTED; break;
      case 'js.trimStart': res = (!strictStandard && str(0)) ? args[0].trimStart() : _EVAL_UNSUPPORTED; break;
      case 'js.trimEnd': res = (!strictStandard && str(0)) ? args[0].trimEnd() : _EVAL_UNSUPPORTED; break;
      case 'js.decodeURIComponent': {
        const d = (!strictStandard && str(0)) ? decodePercentUtf8(args[0], false) : null;
        res = d !== null ? d : _EVAL_UNSUPPORTED;
        break;
      }
      case 'js.decodeURI': {
        const d = (!strictStandard && str(0)) ? decodePercentUtf8(args[0], true) : null;
        res = d !== null ? d : _EVAL_UNSUPPORTED;
        break;
      }
      case 'js.encodeURIComponent': {
        const e = (!strictStandard && str(0)) ? encodePercentUtf8(args[0], false) : null;
        res = e !== null ? e : _EVAL_UNSUPPORTED;
        break;
      }
      case 'js.encodeURI': {
        const e = (!strictStandard && str(0)) ? encodePercentUtf8(args[0], true) : null;
        res = e !== null ? e : _EVAL_UNSUPPORTED;
        break;
      }
      case 'js.jsonStringifyInner':
        res = (!strictStandard && str(0)) ? JSON.stringify(args[0]).slice(1, -1) : _EVAL_UNSUPPORTED;
        break;
      case 'js.atob': {
        const b = (!strictStandard && str(0)) ? decodeBase64Latin1(args[0]) : null;
        res = b !== null ? b : _EVAL_UNSUPPORTED;
        break;
      }
      case 'js.urlHref': {
        if (!strictStandard && str(0) && typeof URL === 'function' && typeof URL.canParse === 'function' && URL.canParse(args[0])) {
          res = new URL(args[0]).href;
        } else {
          res = _EVAL_UNSUPPORTED;
        }
        break;
      }
      default:
        res = _EVAL_UNSUPPORTED;
        break;
    }
    lastVal = res;
  }

  return lastVal;
}

function evalSmtString(formulaOrExpr, witness) {
  const root = astOf(formulaOrExpr);
  if (!root) return null;
  const v = _evalSmtAst(root, witness, false);
  return typeof v === 'string' ? v : null;
}

// Sound concrete-witness SAT fast-path for branch feasibility: extracts unit
// equality / string-affix hints from top-level conjuncts and checks two
// concrete valuations under exact SMT-LIB 2.6 semantics. Returns `true` ONLY
// when a concrete valuation provably satisfies `formula` (`∃σ. ⟦φ⟧_σ = true`),
// avoiding unnecessary Z3 WASM invocations on trivially satisfiable branches
// (such as unconstrained `if (str)` or `if (str.replace(...))`).
function tryWitnessSat(formula) {
  if (!formula || formula.incompatible || formula.witnessOnly) return false;
  const sorts = formula.sorts;
  if (!sorts) return false;
  const boolAst = toBoolAst(formula);
  if (!boolAst) return false;
  const eqHints = Object.create(null);
  const strHints = Object.create(null);
  const neqHints = Object.create(null);
  const symEqPairs = [];
  const symOf = (n) => {
    if (!n || n.sym === undefined) return null;
    const name = n.piped ? unquoteName(n.sym) : n.sym;
    return Object.prototype.hasOwnProperty.call(sorts, name) ? name : null;
  };
  const constOf = (n) => {
    if (!n) return undefined;
    if (n.lit !== undefined) return n.lit;
    if (n.int !== undefined) return n.int;
    if (n.bool !== undefined) return n.bool;
    return undefined;
  };
  const noteNeq = (s, c) => {
    let set = neqHints[s];
    if (!set) { set = new Set(); neqHints[s] = set; }
    set.add(c);
  };
  const visitAtom = (n) => {
    if (!n || !Array.isArray(n.args)) return;
    if (n.op === '=' && n.args.length === 2) {
      const s0 = symOf(n.args[0]), c1 = constOf(n.args[1]);
      if (s0 !== null && c1 !== undefined && eqHints[s0] === undefined) { eqHints[s0] = c1; return; }
      const s1 = symOf(n.args[1]), c0 = constOf(n.args[0]);
      if (s1 !== null && c0 !== undefined && eqHints[s1] === undefined) { eqHints[s1] = c0; return; }
      if (s0 !== null && s1 !== null && s0 !== s1) symEqPairs.push([s0, s1]);
    } else if (n.op === 'not' && n.args.length === 1 && n.args[0] && n.args[0].op === '=' &&
               Array.isArray(n.args[0].args) && n.args[0].args.length === 2) {
      const a0 = n.args[0].args[0], a1 = n.args[0].args[1];
      const s0 = symOf(a0), c1 = constOf(a1);
      if (s0 !== null && c1 !== undefined) { noteNeq(s0, c1); return; }
      const s1 = symOf(a1), c0 = constOf(a0);
      if (s1 !== null && c0 !== undefined) { noteNeq(s1, c0); return; }
    } else if ((n.op === 'str.prefixof' || n.op === 'str.suffixof') && n.args.length === 2) {
      const c0 = constOf(n.args[0]), s1 = symOf(n.args[1]);
      if (typeof c0 === 'string' && s1 !== null && strHints[s1] === undefined) strHints[s1] = c0;
    } else if (n.op === 'str.contains' && n.args.length === 2) {
      const s0 = symOf(n.args[0]), c1 = constOf(n.args[1]);
      if (s0 !== null && typeof c1 === 'string' && strHints[s0] === undefined) strHints[s0] = c1;
    }
  };
  const stack = [boolAst];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || !Array.isArray(cur.args)) continue;
    if (cur.op === 'and') {
      for (let i = cur.args.length - 1; i >= 0; i--) stack.push(cur.args[i]);
    } else {
      visitAtom(cur);
    }
  }
  const wNonEmpty = Object.create(null);
  const wZero = Object.create(null);
  for (const name in sorts) {
    const sort = sorts[name];
    const eh = eqHints[name];
    const ehOk = (sort === 'String' && typeof eh === 'string') ||
      (sort === 'Int' && typeof eh === 'number' && Number.isSafeInteger(eh)) ||
      (sort === 'Bool' && typeof eh === 'boolean');
    if (ehOk) {
      wNonEmpty[name] = eh;
      wZero[name] = eh;
    } else if (sort === 'String') {
      wNonEmpty[name] = strHints[name] !== undefined ? strHints[name] : 'a';
      wZero[name] = '';
    } else if (sort === 'Bool') {
      wNonEmpty[name] = true;
      wZero[name] = false;
    } else {
      wNonEmpty[name] = 1;
      wZero[name] = 0;
    }
  }
  if (_evalSmtAst(boolAst, wNonEmpty, true) === true) return true;
  if (_evalSmtAst(boolAst, wZero, true) === true) return true;
  // Distinct-per-equivalence-class witness valuation: discharges
  // `(not (= symA symB))` and `(and (= symA symB) (not (= symA symC)))`
  // constructively without booting Z3.
  const parent = Object.create(null);
  const find = (x) => {
    let r = x;
    while (parent[r] !== undefined && parent[r] !== r) r = parent[r];
    let c = x;
    while (parent[c] !== undefined && parent[c] !== r) {
      const next = parent[c];
      parent[c] = r;
      c = next;
    }
    return r;
  };
  for (let i = 0; i < symEqPairs.length; i++) {
    const ra = find(symEqPairs[i][0]);
    const rb = find(symEqPairs[i][1]);
    if (ra !== rb) parent[rb] = ra;
  }
  const classEq = Object.create(null);
  const classStr = Object.create(null);
  const classNeq = Object.create(null);
  for (const name in sorts) {
    const root = find(name);
    if (eqHints[name] !== undefined && classEq[root] === undefined) classEq[root] = eqHints[name];
    if (strHints[name] !== undefined && classStr[root] === undefined) classStr[root] = strHints[name];
    if (neqHints[name]) {
      let s = classNeq[root];
      if (!s) { s = new Set(); classNeq[root] = s; }
      for (const v of neqHints[name]) s.add(v);
    }
  }
  const classVal = Object.create(null);
  const usedStr = new Set();
  const usedInt = new Set();
  let strIdx = 0;
  let intIdx = 1;
  let boolIdx = 0;
  const wDistinct = Object.create(null);
  for (const name in sorts) {
    const sort = sorts[name];
    const root = find(name);
    if (!Object.prototype.hasOwnProperty.call(classVal, root)) {
      const eh = classEq[root];
      const ehOk = (sort === 'String' && typeof eh === 'string') ||
        (sort === 'Int' && typeof eh === 'number' && Number.isSafeInteger(eh)) ||
        (sort === 'Bool' && typeof eh === 'boolean');
      const blocked = classNeq[root];
      if (ehOk) {
        classVal[root] = eh;
        if (sort === 'String') usedStr.add(eh);
        else if (sort === 'Int') usedInt.add(eh);
      } else if (sort === 'String') {
        const sh = classStr[root];
        let cand = (sh !== undefined && !usedStr.has(sh) && !(blocked && blocked.has(sh))) ? sh : null;
        while (cand === null) {
          const c = 'v' + (strIdx++);
          if (!usedStr.has(c) && !(blocked && blocked.has(c))) cand = c;
        }
        usedStr.add(cand);
        classVal[root] = cand;
      } else if (sort === 'Bool') {
        let cand = (boolIdx++ % 2) === 0;
        if (blocked && blocked.has(cand)) cand = !cand;
        classVal[root] = cand;
      } else {
        let cand = null;
        while (cand === null) {
          const c = intIdx++;
          if (!usedInt.has(c) && !(blocked && blocked.has(c))) cand = c;
        }
        usedInt.add(cand);
        classVal[root] = cand;
      }
    }
    wDistinct[name] = classVal[root];
  }
  if (_evalSmtAst(boolAst, wDistinct, true) === true) return true;
  return false;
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

// Rename symbols of a Formula. `map` is a Map from symbol name to new
// symbol name; symbols not in the map are kept. Returns the same Formula
// object when no symbol of it is renamed. The result has the same sort
// / value / flag metadata with the sort table re-keyed, flagging a sort
// conflict (and `incompatible: true`) if two distinct source keys with
// differing sorts map to the same destination key.
function renameSymbols(f, map) {
  if (!f || !f.sorts || !map || map.size === 0) return f;
  let rootHit = false;
  for (const k in f.sorts) { if (map.has(k)) { rootHit = true; break; } }
  if (!rootHit && !f._indexOfZero && !f._lastIndexOfZero) return f;

  const quoted = new Map();
  for (const [from, to] of map) {
    quoted.set(quoteName(from).slice(1, -1), quoteName(to).slice(1, -1));
  }

  const done = new Map();
  const stack = [f];
  while (stack.length > 0) {
    const cur = stack[stack.length - 1];
    if (!cur || !cur.sorts || done.has(cur)) { stack.pop(); continue; }
    if (cur._indexOfZero || cur._lastIndexOfZero) {
      let pushed = false;
      const pair = cur._indexOfZero || cur._lastIndexOfZero;
      const h = pair.haystack;
      const nd = pair.needle;
      if (h && !done.has(h)) { stack.push(h); pushed = true; }
      if (nd && !done.has(nd)) { stack.push(nd); pushed = true; }
      if (pushed) continue;
    }
    stack.pop();

    let curHit = false;
    for (const k in cur.sorts) { if (map.has(k)) { curHit = true; break; } }
    const nextIo = cur._indexOfZero
      ? {
          haystack: done.get(cur._indexOfZero.haystack) || cur._indexOfZero.haystack,
          needle: done.get(cur._indexOfZero.needle) || cur._indexOfZero.needle,
        }
      : undefined;
    const ioChanged = !!(cur._indexOfZero && (
      nextIo.haystack !== cur._indexOfZero.haystack ||
      nextIo.needle !== cur._indexOfZero.needle
    ));
    const nextLio = cur._lastIndexOfZero
      ? {
          haystack: done.get(cur._lastIndexOfZero.haystack) || cur._lastIndexOfZero.haystack,
          needle: done.get(cur._lastIndexOfZero.needle) || cur._lastIndexOfZero.needle,
        }
      : undefined;
    const lioChanged = !!(cur._lastIndexOfZero && (
      nextLio.haystack !== cur._lastIndexOfZero.haystack ||
      nextLio.needle !== cur._lastIndexOfZero.needle
    ));
    if (!curHit && !ioChanged && !lioChanged) {
      done.set(cur, cur);
      continue;
    }

    const ast = curHit
      ? rewriteSmtAst(astOf(cur), (n) => {
          if (!n || n.sym === undefined) return n;
          if (n.piped && quoted.has(n.sym)) {
            return { sym: quoted.get(n.sym), piped: true };
          }
          if (!n.piped && map.has(n.sym) && Object.prototype.hasOwnProperty.call(cur.sorts, n.sym)) {
            return { sym: quoteName(map.get(n.sym)).slice(1, -1), piped: true };
          }
          return n;
        })
      : astOf(cur);

    const sorts = Object.create(null);
    let conflict = false;
    for (const k in cur.sorts) {
      const dest = map.has(k) ? map.get(k) : k;
      const sort = cur.sorts[k];
      if (sorts[dest] && sorts[dest] !== sort) {
        conflict = true;
        sorts[dest] = (sorts[dest] === 'String' || sort === 'String') ? 'String' : sorts[dest];
      } else {
        sorts[dest] = sort;
      }
    }

    const out = _mkFormula(ast, sorts, cur.isBool, {
      value: cur.value,
      symName: cur.symName !== undefined ? (map.has(cur.symName) ? map.get(cur.symName) : cur.symName) : undefined,
      stringResult: cur.stringResult,
      incompatible: !!(cur.incompatible || conflict),
      witnessOnly: !!cur.witnessOnly,
      _indexOfZero: (cur.incompatible || conflict) ? undefined : nextIo,
      _lastIndexOfZero: conflict ? undefined : nextLio,
    });
    done.set(cur, out);
  }

  return done.get(f) || f;
}

// AST-based no-op reduction for `(str.replace_all INNER NEEDLE REPL)`:
// replaces each call bottom-up with `INNER` and collects the sound guard
// `(not (str.contains INNER NEEDLE))`.
function reduceReplaceAllNoOp(formula) {
  const root = astOf(formula);
  if (!root) return { formula, guards: [] };
  const guards = [];
  const seen = new Set();
  const rewritten = rewriteSmtAst(root, (n) => {
    if (n && n.op === 'str.replace_all' && Array.isArray(n.args) && n.args.length === 3) {
      const innerStr = serializeSmtAst(n.args[0]);
      const needleStr = serializeSmtAst(n.args[1]);
      const guard = '(not (str.contains ' + innerStr + ' ' + needleStr + '))';
      if (!seen.has(guard)) {
        seen.add(guard);
        guards.push(guard);
      }
      return n.args[0];
    }
    return n;
  });
  if (guards.length === 0) return { formula, guards };
  return {
    formula: _mkFormula(rewritten, formula.sorts, formula.isBool, {
      stringResult: formula.stringResult,
      incompatible: formula.incompatible,
      witnessOnly: formula.witnessOnly,
    }),
    guards,
  };
}

// Sound AST check: if `formulaOrExpr` is a direct `(str.replace_all ...)` chain
// where an inner replacement eliminates a single character `c` present in `payload`
// and no outer replacement re-introduces `c`, then `payload` is provably UNSAT.
function replaceAllEliminatesSubstr(formulaOrExpr, payload) {
  if (!formulaOrExpr || typeof payload !== 'string' || !payload) return false;
  let cur = astOf(formulaOrExpr);
  const outerRepls = [];
  while (cur && cur.op === 'str.replace_all' && Array.isArray(cur.args) && cur.args.length === 3) {
    const needle = cur.args[1] && cur.args[1].lit !== undefined ? cur.args[1].lit : null;
    const repl = cur.args[2] && cur.args[2].lit !== undefined ? cur.args[2].lit : null;
    if (needle === null || repl === null) break;
    if (needle.length === 1 &&
        repl.indexOf(needle) === -1 &&
        payload.indexOf(needle) !== -1 &&
        outerRepls.every(r => r.indexOf(needle) === -1)) {
      return true;
    }
    outerRepls.push(repl);
    cur = cur.args[0];
  }
  return false;
}

// Sound iterative AST check: inspect top-level conjuncts of `basePath` for
// `(not (str.contains valExpr lit))` or De Morgan `(not (or ... (str.contains valExpr lit) ...))`.
function pathForbidsPayloadSubstr(basePath, valExpr, payload) {
  if (!basePath || !valExpr || typeof payload !== 'string' || !payload) {
    return false;
  }
  const pathRoot = astOf(basePath);
  const valRoot = astOf(valExpr);
  if (!pathRoot || !valRoot) return false;
  const targetKey = nodeKey(valRoot);
  const targetLowerKey = nodeKey({ op: 'js.toLowerCase', args: [valRoot] });
  const payloadLower = payload.toLowerCase();

  const conjStack = [pathRoot];
  while (conjStack.length > 0) {
    const c = conjStack.pop();
    if (!c) continue;
    if (c.op === 'and' && Array.isArray(c.args)) {
      for (let i = 0; i < c.args.length; i++) conjStack.push(c.args[i]);
      continue;
    }
    if (c.op === 'not' && Array.isArray(c.args) && c.args.length === 1) {
      const negStack = [c.args[0]];
      while (negStack.length > 0) {
        const t = negStack.pop();
        if (!t) continue;
        if (t.op === 'or' && Array.isArray(t.args)) {
          for (let i = 0; i < t.args.length; i++) negStack.push(t.args[i]);
          continue;
        }
        if (t.op === 'str.contains' && Array.isArray(t.args) && t.args.length === 2 &&
            t.args[1] && typeof t.args[1].lit === 'string' && t.args[1].lit.length > 0) {
          const hayKey = nodeKey(t.args[0]);
          const lit = t.args[1].lit;
          if (hayKey === targetKey && payload.indexOf(lit) !== -1) return true;
          if (hayKey === targetLowerKey && lit === lit.toLowerCase() &&
              !/[\u03A3\u03C2\u03C3]/.test(payload) &&
              payloadLower.indexOf(lit) !== -1) return true;
        }
      }
    }
  }
  return false;
}

module.exports = {
  mkSym, mkConst, mkApp, toBoolFormula, extractPathDelta, diffPathPrefix, mkNot, mkAnd, mkOr, mkOrMany, mkCmp,
  mkConcat, mkLength, mkContains, mkPrefixOf, mkSuffixOf, mkInRe, mkSubstr,
  mkAt, mkIndexOf, mkLastIndexOf, mkReplace, mkReplaceAll, mkToLower, mkToUpper,
  mkArith, mkIte, mkWitnessOnly,
  hasSym, emitDeclarations,
  // Canonical AST-first SMT primitives, rewriters, prefix/pattern queries, catch-free codecs & evaluator
  astOf, astEquals, astHash, parseSmtExpr, serializeSmtAst, rewriteSmtAst, renameSymbols, nodeKey, readSmtSexp, parseSmtStringLit,
  extractStaticPrefix, extractConcatPattern, evalSmtString, tryWitnessSat,
  reduceReplaceAllNoOp, replaceAllEliminatesSubstr, pathForbidsPayloadSubstr,
  encodeBase64Latin1, decodeBase64Latin1,
  encodePercentUtf8, decodePercentUtf8, decodeJsonStringInner,
  // Internals exposed for tests
  _internals: { quoteName, unquoteName, quoteString, mergeSorts, toBool, toBoolAst, isStringSide, sortOf, mkFormula: _mkFormula },
};

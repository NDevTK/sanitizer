// smt/transforms.js — Static prefix/pattern extraction, symbol renaming, and replace/path refutation queries.
//
// Strictly iterative, catch-free.

'use strict';

const { quoteName, astOf, _mkFormula, nodeKey, serializeSmtAst, rewriteSmtAst } = require('./ast.js');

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

// Decompose an SMT `str.++` tree into ordered concrete string segments and
// `null` placeholders for symbolic holes (avoiding collision with literal
// `"<*>"` text). Returns `{ parts, complete }` or `null` when no concrete
// string literal segment exists.
function extractConcatParts(formulaOrExpr) {
  const root = astOf(formulaOrExpr);
  if (!root) return null;
  const parts = [];
  let hasLit = false;
  let hasHole = false;
  const stack = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n) continue;
    if (n.lit !== undefined) {
      if (n.lit.length > 0) {
        hasLit = true;
        if (parts.length > 0 && typeof parts[parts.length - 1] === 'string') {
          parts[parts.length - 1] += n.lit;
        } else {
          parts.push(n.lit);
        }
      }
      continue;
    }
    if (n.op === 'js.urlHref' && Array.isArray(n.args) && n.args.length === 1) {
      stack.push(n.args[0]);
      continue;
    }
    // Unwrap `new URL(raw, base)` resolution `ite(isRootRel, str.++(baseOrigin, raw),
    //   ite(or(hasScheme, isProtoRel), raw, str.++(baseDir, raw)))` when `raw`'s
    // static leading prefix decides the resolution branch unambiguously.
    if (n.op === 'ite' && Array.isArray(n.args) && n.args.length === 3) {
      const elseNode = n.args[2];
      if (elseNode && elseNode.op === 'ite' && Array.isArray(elseNode.args) && elseNode.args.length === 3) {
        const rawNode = elseNode.args[1];
        const rawPref = extractStaticPrefix(rawNode);
        if (rawPref) {
          const cleaned = rawPref.replace(/[\t\n\r]+/g, '').replace(/^[\u0000-\u0020]+/, '');
          if (cleaned) {
            if (/^(?:(?:data|blob|filesystem|mediastream):|(?:https?|wss?|ftp):\/\/[^/?#\\@]+[/?#])/i.test(cleaned)) {
              stack.push(rawNode);
              continue;
            }
            if (cleaned.length >= 2 && cleaned[0] === '/' && cleaned[1] !== '/' && cleaned[1] !== '\\') {
              stack.push(n.args[1]);
              continue;
            }
            if (cleaned[0] !== '/' && cleaned[0] !== '\\') {
              const ns = cleaned.search(/[^A-Za-z0-9+.-]/);
              if (ns >= 0 && cleaned[ns] !== ':' && cleaned[ns] !== '\\') {
                stack.push(elseNode.args[2]);
                continue;
              }
            }
          }
        }
      }
    }
    if (n.op === 'str.++' && Array.isArray(n.args)) {
      for (let i = n.args.length - 1; i >= 0; i--) stack.push(n.args[i]);
      continue;
    }
    hasHole = true;
    if (parts.length === 0 || parts[parts.length - 1] !== null) {
      parts.push(null);
    }
  }
  if (!hasLit && !hasHole && root.lit === '') {
    return { parts: [''], complete: true };
  }
  return hasLit ? { parts, complete: !hasHole } : null;
}

// Render an SMT `str.++` tree as a human-readable URL/endpoint pattern with
// `<*>` placeholders for symbolic segments (used by fetch-trace).
function extractConcatPattern(formulaOrExpr) {
  const res = extractConcatParts(formulaOrExpr);
  if (!res) return null;
  let out = '';
  for (let i = 0; i < res.parts.length; i++) {
    out += res.parts[i] === null ? '<*>' : res.parts[i];
  }
  return out;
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

module.exports = Object.freeze({
  extractStaticPrefix, extractConcatParts, extractConcatPattern, renameSymbols,
  reduceReplaceAllNoOp, replaceAllEliminatesSubstr, pathForbidsPayloadSubstr,
});

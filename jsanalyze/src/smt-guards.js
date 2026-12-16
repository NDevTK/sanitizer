// smt-guards.js — Pure SMT-LIB axiom builders, custom-JS-op lowering,
// browser-source invariant generators, and virtual symbol-graph utilities.
//
// Zero Z3 WASM dependency: operates purely on canonical SMT formulas (`smt.js`)
// and Trace symbol tables so both `z3.js` and consumers (e.g. `taint-report.js`)
// share one clean, solver-independent implementation.
// Strictly iterative; zero catch clauses.

"use strict";

const SMT = require("./smt.js");

// Extract all decoded double-quoted SMT string literals appearing in `expr`.
function _extractSmtStringLiterals(expr) {
  const lits = [];
  let i = 0;
  while (i < expr.length) {
    const ch = expr[i];
    if (ch === '|') {
      i++;
      while (i < expr.length && expr[i] !== '|') i++;
      if (i < expr.length) i++;
      continue;
    }
    if (ch === '"') {
      const start = i++;
      while (i < expr.length) {
        if (expr[i] === '"') {
          if (i + 1 < expr.length && expr[i + 1] === '"') { i += 2; continue; }
          i++;
          break;
        }
        i++;
      }
      const lit = SMT.parseSmtStringLit(expr.slice(start, i));
      if (lit !== null) lits.push(lit);
      continue;
    }
    i++;
  }
  return lits;
}

const _SMT_TAB_LIT = SMT.mkConst('\t').expr;
const _SMT_LF_LIT = SMT.mkConst('\n').expr;
const _SMT_CR_LIT = SMT.mkConst('\r').expr;

function _noTabCrLfGuard(tok) {
  return '(not (str.contains ' + tok + ' ' + _SMT_TAB_LIT + ')) ' +
    '(not (str.contains ' + tok + ' ' + _SMT_LF_LIT + ')) ' +
    '(not (str.contains ' + tok + ' ' + _SMT_CR_LIT + '))';
}

// Exact WHATWG URL empty-host axiom for non-special schemes (`javascript:`,
// `vbscript:`, `data:`). After C0/space trim and ASCII tab/CR/LF removal, a
// non-special URL has an authority (non-empty host) ONLY when `//` immediately
// follows `<scheme>:`. Therefore hostname/host is guaranteed `""` when either:
//  1. the character right after `:` is not `/`, `\t`, `\n`, or `\r` (opaque path
//     regardless of any control chars later in the string, e.g. `javascript:alert(1)//...`
//     or `data:text/html,...`), OR
//  2. the URL does not start with `<scheme>://` and contains no `\t`, `\n`, `\r`.
// Crucially, `data://evil.com/x` and `javascript:/\n/evil.com/x` do NOT trigger
// this axiom and are never falsely refuted.
function _nonSpecialEmptyHostAxiom(scheme, matchTok, rawTok, symTok) {
  const ch = '(str.at ' + matchTok + ' ' + scheme.length + ')';
  const opaqueFirstChar = '(and (not (= ' + ch + ' "/")) (not (= ' + ch + ' ' + _SMT_TAB_LIT +
    ')) (not (= ' + ch + ' ' + _SMT_LF_LIT + ')) (not (= ' + ch + ' ' + _SMT_CR_LIT + ')))';
  const noAuthNoCtl = '(and (not (str.prefixof "' + scheme + '//" ' + matchTok + ')) ' +
    _noTabCrLfGuard(rawTok) + ')';
  return '(=> (and (str.prefixof "' + scheme + '" ' + matchTok + ') (or ' +
    opaqueFirstChar + ' ' + noAuthNoCtl + ')) (= ' + symTok + ' ""))';
}

const _URL_NON_SPECIAL_SCHEMES = Object.freeze([
  'javascript:',
  'data:',
  'vbscript:',
]);

const _URL_SPECIAL_HTTP_SCHEMES = Object.freeze([
  Object.freeze({ prefix: 'https://', protocol: 'https:' }),
  Object.freeze({ prefix: 'http://',  protocol: 'http:' }),
]);

// Canonical WHATWG URL axiom builder shared by BOTH `_lowerCustomJsOpsForRefutation`
// (Layer 5 / post-pass refutation) and `_solveWithUrlProtocolAxioms` (PoC witness
// synthesis) so the two paths share one single source of truth for protocol, origin,
// hostname, and host rules and can never drift apart.
//
// `ops` is the list of `{ symName, kind, innerExpr }` entries produced by
// `_replaceUrlOpsAst`.
// `mode` is `'refutation'` (default) or `'witness'`:
//   * `'refutation'`: sound over-approximation matching lowercase prefixes directly
//     (introducing `__ruin_<i>` aliases for compound inner expressions and skipping
//     contrapositive case-splits when `options.expr` has no prefix/equality constraint
//     on the URL argument).
//   * `'witness'`: supports case-insensitive schemes via `(js.toLowerCase inner)`
//     and exact authority-bypass equalities when `options.expr` constrains
//     `(= inner (str.++ "javascript://" (str.++ |__uauth_host| "/%0aalert(1)")))`.
function buildUrlOpAxioms(ops, mode, options) {
  const axioms = [];
  if (!Array.isArray(ops) || ops.length === 0) return axioms;
  const isRefutation = mode !== 'witness';
  const curExpr = (options && typeof options.expr === 'string') ? options.expr : '';
  const sorts = (options && options.sorts) ? options.sorts : null;
  const hasPrefixConstraint = isRefutation && curExpr !== '' &&
    (curExpr.indexOf('(str.prefixof ') !== -1 || curExpr.indexOf('(str.++ ') !== -1);

  const omitHrefFixedPoint = !!(options && options.omitHrefFixedPoint);
  const hrefSymByInner = new Map();
  for (let ei = 0; ei < ops.length; ei++) {
    const e = ops[ei];
    if (e && e.symName && e.kind === 'href') {
      hrefSymByInner.set(e.innerExpr, '|' + e.symName + '|');
    }
  }
  const innerAliasMap = new Map();
  const aliasInner = (innerExpr) => {
    if (!innerExpr || innerExpr[0] !== '(') return innerExpr;
    let tok = innerAliasMap.get(innerExpr);
    if (!tok) {
      const aliasName = (isRefutation ? '__ruin_' : '__wuin_') + innerAliasMap.size;
      if (sorts) sorts[aliasName] = 'String';
      tok = '|' + aliasName + '|';
      innerAliasMap.set(innerExpr, tok);
      axioms.push('(= ' + tok + ' ' + innerExpr + ')');
    }
    return tok;
  };

  for (let ei = 0; ei < ops.length; ei++) {
    const e = ops[ei];
    if (!e || !e.symName) continue;
    if (sorts) sorts[e.symName] = 'String';
    const symTok = '|' + e.symName + '|';

    if (isRefutation && curExpr !== '') {
      // Only attach URL-scheme prefix implications when `curExpr` actually constrains
      // a string prefix/equality — otherwise contrapositive case-splitting across
      // 5 schemes against `(str.substr ...)` + `(str.contains ...)` causes Z3
      // timeouts on trivially SAT branches.
      const innerHasEq = curExpr.indexOf('(= ' + e.innerExpr + ' ') !== -1 ||
        curExpr.indexOf(' ' + e.innerExpr + ')') !== -1;
      if (!hasPrefixConstraint && !innerHasEq) continue;
    }

    if (!isRefutation && !omitHrefFixedPoint && curExpr !== '') {
      const authSuffix = ' (str.++ "javascript://" (str.++ |__uauth_host| "/%0aalert(1)")))';
      const hrefTok = hrefSymByInner.get(e.innerExpr) || null;
      const matchesAuth = curExpr.indexOf('(= ' + e.innerExpr + authSuffix) !== -1 ||
        (hrefTok !== null && curExpr.indexOf('(= ' + hrefTok + authSuffix) !== -1);
      if (matchesAuth) {
        if (e.kind === 'href') {
          axioms.push('(= ' + symTok + ' ' + aliasInner(e.innerExpr) + ')');
        } else if (e.kind === 'protocol') {
          axioms.push('(= ' + symTok + ' "javascript:")');
        } else if (e.kind === 'origin') {
          axioms.push('(= ' + symTok + ' "null")');
        } else {
          axioms.push('(= ' + symTok + ' |__uauth_host|)');
        }
        continue;
      }
    }

    if (e.kind === 'href') {
      // `new URL(raw).href` normalizes scheme/host case, trailing slashes,
      // dot segments, and backslashes, so in refutation mode (or sound-only
      // feasibility re-checks) leave `href` unconstrained wrt `raw`; in witness
      // synthesis try canonical fixed-point `href = raw`.
      if (!isRefutation && !omitHrefFixedPoint) {
        axioms.push('(= ' + symTok + ' ' + aliasInner(e.innerExpr) + ')');
      }
      continue;
    }

    // Sound WHATWG URL.href serialization invariants: a serialized `u.href`
    // is already lowercase-scheme and whitespace-stripped, so its prefix
    // unconditionally determines `u.protocol`, opaque `u.origin`, and
    // opaque-path empty `u.hostname`/`u.host`. Emitting these whenever a
    // sibling `js.urlHref` symbol is present lets Z3 refute infeasible guards
    // directly from the sink payload constraint without expanding `ite`/`toLowerCase`.
    const siblingHrefTok = hrefSymByInner.get(e.innerExpr) || null;
    if (siblingHrefTok && !isRefutation) {
      if (e.kind === 'protocol') {
        for (let i = 0; i < _URL_NON_SPECIAL_SCHEMES.length; i++) {
          const scheme = _URL_NON_SPECIAL_SCHEMES[i];
          axioms.push('(=> (str.prefixof "' + scheme + '" ' + siblingHrefTok + ') (= ' + symTok + ' "' + scheme + '"))');
        }
        for (let i = 0; i < _URL_SPECIAL_HTTP_SCHEMES.length; i++) {
          const spec = _URL_SPECIAL_HTTP_SCHEMES[i];
          axioms.push('(=> (str.prefixof "' + spec.prefix + '" ' + siblingHrefTok + ') (= ' + symTok + ' "' + spec.protocol + '"))');
        }
      } else if (e.kind === 'origin') {
        for (let i = 0; i < _URL_NON_SPECIAL_SCHEMES.length; i++) {
          const scheme = _URL_NON_SPECIAL_SCHEMES[i];
          axioms.push('(=> (str.prefixof "' + scheme + '" ' + siblingHrefTok + ') (= ' + symTok + ' "null"))');
        }
        for (let i = 0; i < _URL_SPECIAL_HTTP_SCHEMES.length; i++) {
          const spec = _URL_SPECIAL_HTTP_SCHEMES[i];
          axioms.push('(=> (str.prefixof "' + spec.prefix + '" ' + siblingHrefTok + ') (str.prefixof "' + spec.prefix + '" ' + symTok + '))');
        }
      } else {
        for (let i = 0; i < _URL_NON_SPECIAL_SCHEMES.length; i++) {
          const scheme = _URL_NON_SPECIAL_SCHEMES[i];
          axioms.push('(=> (and (str.prefixof "' + scheme + '" ' + siblingHrefTok +
            ') (not (str.prefixof "' + scheme + '//' + '" ' + siblingHrefTok + '))) (= ' + symTok + ' ""))');
        }
      }
      continue;
    }

    const innerTok = aliasInner(e.innerExpr);
    const matchTok = isRefutation ? innerTok : ('(js.toLowerCase ' + innerTok + ')');
    const rawTok = innerTok;

    if (e.kind === 'protocol') {
      for (let i = 0; i < _URL_NON_SPECIAL_SCHEMES.length; i++) {
        const scheme = _URL_NON_SPECIAL_SCHEMES[i];
        axioms.push('(=> (str.prefixof "' + scheme + '" ' + matchTok + ') (= ' + symTok + ' "' + scheme + '"))');
      }
      for (let i = 0; i < _URL_SPECIAL_HTTP_SCHEMES.length; i++) {
        const spec = _URL_SPECIAL_HTTP_SCHEMES[i];
        axioms.push('(=> (str.prefixof "' + spec.prefix + '" ' + matchTok + ') (= ' + symTok + ' "' + spec.protocol + '"))');
      }
    } else if (e.kind === 'origin') {
      for (let i = 0; i < _URL_NON_SPECIAL_SCHEMES.length; i++) {
        const scheme = _URL_NON_SPECIAL_SCHEMES[i];
        axioms.push('(=> (str.prefixof "' + scheme + '" ' + matchTok + ') (= ' + symTok + ' "null"))');
      }
      for (let i = 0; i < _URL_SPECIAL_HTTP_SCHEMES.length; i++) {
        const spec = _URL_SPECIAL_HTTP_SCHEMES[i];
        axioms.push('(=> (str.prefixof "' + spec.prefix + '" ' + matchTok + ') (str.prefixof "' + spec.prefix + '" ' + symTok + '))');
      }
    } else {
      // Sound WHATWG opaque-path empty-host axioms (handles tab/CR/LF stripping
      // and authority-bearing `data://` / `javascript://` without false refutations).
      for (let i = 0; i < _URL_NON_SPECIAL_SCHEMES.length; i++) {
        axioms.push(_nonSpecialEmptyHostAxiom(_URL_NON_SPECIAL_SCHEMES[i], matchTok, rawTok, symTok));
      }
    }
  }
  return axioms;
}

// Replace piped SMT symbols (keyed by their encoded inner name without `|`)
// with replacement AST nodes at the AST level so string literals containing
// `|sym|` are never corrupted.
function _substitutePipedSyms(expr, symToAst) {
  if (!symToAst || symToAst.size === 0) return expr;
  const root = SMT.parseSmtExpr(expr);
  if (!root) return expr;
  const rewritten = SMT.rewriteSmtAst(root, (n) => {
    if (n && n.sym !== undefined && n.piped && symToAst.has(n.sym)) {
      return symToAst.get(n.sym);
    }
    return n;
  });
  return SMT.serializeSmtAst(rewritten);
}

// Build sound universal range (and optionally relational length/prefix/char)
// axioms for lowered string normalizer entries without strengthening equalities.
function _buildSoundNormalizerAxioms(entries, curExpr, includeRelational) {
  const axioms = [];
  const lits = _extractSmtStringLiterals(curExpr);
  const upperChars = new Set();
  const lowerChars = new Set();
  const leadWs = new Set();
  const trailWs = new Set();
  for (const s of lits) {
    if (s.length > 0 && s.trimStart() !== s) leadWs.add(s[0]);
    if (s.length > 0 && s.trimEnd() !== s) trailWs.add(s[s.length - 1]);
    for (let i = 0; i < s.length; i++) {
      const c = s[i];
      if (c !== c.toLowerCase()) upperChars.add(c);
      if (c !== c.toUpperCase()) lowerChars.add(c);
    }
  }
  for (const e of entries) {
    const symTok = '|' + e.symName + '|';
    if (e.op === 'toLowerCase') {
      for (const uc of upperChars) {
        axioms.push('(not (str.contains ' + symTok + ' ' + SMT.mkConst(uc).expr + '))');
      }
    } else if (e.op === 'toUpperCase') {
      for (const lc of lowerChars) {
        axioms.push('(not (str.contains ' + symTok + ' ' + SMT.mkConst(lc).expr + '))');
      }
    } else if (e.op === 'trim' || e.op === 'trimStart') {
      for (const ws of leadWs) {
        axioms.push('(not (str.prefixof ' + SMT.mkConst(ws).expr + ' ' + symTok + '))');
      }
    }
    if (e.op === 'trim' || e.op === 'trimEnd') {
      for (const ws of trailWs) {
        axioms.push('(not (str.suffixof ' + SMT.mkConst(ws).expr + ' ' + symTok + '))');
      }
    }
  }

  if (!includeRelational) return axioms;

  // Sound relational axioms linking each normalizer output symbol to its input.
  const byInnerKey = new Map();
  for (const e of entries) {
    const innerAst = SMT.parseSmtExpr(e.innerExpr);
    if (!innerAst) continue;
    const key = SMT.nodeKey(innerAst);
    let list = byInnerKey.get(key);
    if (!list) { list = []; byInnerKey.set(key, list); }
    list.push(e);
    const symTok = '|' + e.symName + '|';
    if (e.op === 'toLowerCase' || e.op === 'toUpperCase') {
      axioms.push('(>= (str.len ' + symTok + ') (str.len ' + e.innerExpr + '))');
    } else if (e.op === 'trim' || e.op === 'trimStart' || e.op === 'trimEnd') {
      axioms.push('(<= (str.len ' + symTok + ') (str.len ' + e.innerExpr + '))');
      axioms.push('(str.contains ' + e.innerExpr + ' ' + symTok + ')');
    }
  }

  const root = SMT.parseSmtExpr(curExpr);
  if (!root || byInnerKey.size === 0) return axioms;

  const seenRel = new Set();
  const addRel = (ax) => {
    if (!seenRel.has(ax)) { seenRel.add(ax); axioms.push(ax); }
  };
  const isPureAscii = (s) => /^[\x00-\x7f]+$/.test(s);
  const leadingAsciiLit = (node) => {
    let cur = node;
    while (cur && cur.op === 'str.++' && Array.isArray(cur.args) && cur.args.length > 0) {
      cur = cur.args[0];
    }
    return (cur && typeof cur.lit === 'string' && cur.lit.length > 0 && isPureAscii(cur.lit))
      ? cur.lit : null;
  };
  const stack = [root];
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || !Array.isArray(n.args)) continue;
    if (n.op === 'str.prefixof' && n.args.length === 2 &&
        n.args[0] && typeof n.args[0].lit === 'string' && n.args[0].lit.length > 0 &&
        isPureAscii(n.args[0].lit)) {
      const targetKey = SMT.nodeKey(n.args[1]);
      const matched = byInnerKey.get(targetKey);
      if (matched) {
        const pLit = n.args[0].lit;
        const pTok = SMT.mkConst(pLit).expr;
        for (const e of matched) {
          const symTok = '|' + e.symName + '|';
          if (e.op === 'toLowerCase') {
            addRel('(=> (str.prefixof ' + pTok + ' ' + e.innerExpr + ') (str.prefixof ' + SMT.mkConst(pLit.toLowerCase()).expr + ' ' + symTok + '))');
          } else if (e.op === 'toUpperCase') {
            addRel('(=> (str.prefixof ' + pTok + ' ' + e.innerExpr + ') (str.prefixof ' + SMT.mkConst(pLit.toUpperCase()).expr + ' ' + symTok + '))');
          }
        }
      }
    } else if (n.op === '=' && n.args.length === 2) {
      let litNode = null;
      let exprNode = null;
      if (n.args[0] && typeof n.args[0].lit === 'string') { litNode = n.args[0]; exprNode = n.args[1]; }
      else if (n.args[1] && typeof n.args[1].lit === 'string') { litNode = n.args[1]; exprNode = n.args[0]; }
      if (litNode && exprNode && (litNode.lit === '' || isPureAscii(litNode.lit))) {
        const matched = byInnerKey.get(SMT.nodeKey(exprNode));
        if (matched) {
          const pLit = litNode.lit;
          const pTok = SMT.mkConst(pLit).expr;
          for (const e of matched) {
            const symTok = '|' + e.symName + '|';
            if (e.op === 'toLowerCase' || e.op === 'toUpperCase' ||
                e.op === 'trim' || e.op === 'trimStart' || e.op === 'trimEnd') {
              addRel('(=> (= ' + e.innerExpr + ' ' + pTok + ') (= ' + symTok + ' ' + SMT.mkConst(_applyJsNormalizer(e.op, pLit)).expr + '))');
            }
          }
        }
      } else {
        // Sound prefix propagation for equalities like `(= inner (str.++ "javascript://" ...))`:
        // pure-ASCII prefixes map homomorphically under toLowerCase / toUpperCase.
        for (let side = 0; side < 2; side++) {
          const matched = byInnerKey.get(SMT.nodeKey(n.args[side]));
          if (!matched) continue;
          const pLit = leadingAsciiLit(n.args[1 - side]);
          if (!pLit) continue;
          const pTok = SMT.mkConst(pLit).expr;
          for (const e of matched) {
            const symTok = '|' + e.symName + '|';
            if (e.op === 'toLowerCase') {
              addRel('(=> (str.prefixof ' + pTok + ' ' + e.innerExpr + ') (str.prefixof ' + SMT.mkConst(pLit.toLowerCase()).expr + ' ' + symTok + '))');
            } else if (e.op === 'toUpperCase') {
              addRel('(=> (str.prefixof ' + pTok + ' ' + e.innerExpr + ') (str.prefixof ' + SMT.mkConst(pLit.toUpperCase()).expr + ' ' + symTok + '))');
            }
          }
        }
      }
    } else if (n.op === 'str.contains' && n.args.length === 2 &&
        n.args[1] && typeof n.args[1].lit === 'string' && n.args[1].lit.length > 0) {
      const matched = byInnerKey.get(SMT.nodeKey(n.args[0]));
      if (matched) {
        const pLit = n.args[1].lit;
        const pTok = SMT.mkConst(pLit).expr;
        const asciiNonLetters = new Set();
        const nonWsChars = new Set();
        for (let ci = 0; ci < pLit.length; ci++) {
          const cc = pLit.charCodeAt(ci);
          const ch = pLit[ci];
          if (cc < 0x80 && !(cc >= 0x41 && cc <= 0x5A) && !(cc >= 0x61 && cc <= 0x7A)) {
            asciiNonLetters.add(ch);
          }
          if (ch.trim() === ch) nonWsChars.add(ch);
        }
        for (const e of matched) {
          const symTok = '|' + e.symName + '|';
          if (e.op === 'toLowerCase' || e.op === 'toUpperCase') {
            for (const ch of asciiNonLetters) {
              addRel('(=> (str.contains ' + e.innerExpr + ' ' + pTok + ') (str.contains ' + symTok + ' ' + SMT.mkConst(ch).expr + '))');
            }
          } else if (e.op === 'trim' || e.op === 'trimStart' || e.op === 'trimEnd') {
            for (const ch of nonWsChars) {
              addRel('(=> (str.contains ' + e.innerExpr + ' ' + pTok + ') (str.contains ' + symTok + ' ' + SMT.mkConst(ch).expr + '))');
            }
          }
        }
      }
    }
    for (let i = n.args.length - 1; i >= 0; i--) stack.push(n.args[i]);
  }
  return axioms;
}

function _buildSoundDecoderCharsetAxioms(entries, curExpr) {
  const axioms = [];
  const lits = _extractSmtStringLiterals(curExpr);
  for (const e of entries) {
    const symTok = '|' + e.symName + '|';
    if (e.op === 'encodeURIComponent' || e.op === 'encodeURI') {
      const allowed = e.op === 'encodeURIComponent'
        ? /[A-Za-z0-9\-_.!~*'()%]/
        : /[A-Za-z0-9\-_.!~*'();/?:@&=+$,#%]/;
      const bad = new Set();
      for (const s of lits) {
        for (let i = 0; i < s.length; i++) {
          if (!allowed.test(s[i])) bad.add(s[i]);
        }
      }
      for (const b of bad) {
        axioms.push('(not (str.contains ' + symTok + ' ' + SMT.mkConst(b).expr + '))');
      }
    } else if (e.op === 'jsonStringifyInner') {
      const bad = new Set();
      for (const s of lits) {
        for (let i = 0; i < s.length; i++) {
          if (s.charCodeAt(i) < 0x20) bad.add(s[i]);
        }
      }
      for (const b of bad) {
        axioms.push('(not (str.contains ' + symTok + ' ' + SMT.mkConst(b).expr + '))');
      }
    }
  }
  return axioms;
}

// Lower custom `js.*` operators into a single sound over-approximation with
// universal range & WHATWG URL axioms so `checkPathSat` refutes impossible
// branches (e.g. `s.toLowerCase() === "ADMIN"`, `s.trim().startsWith(" ")`,
// `encodeURIComponent(s) === "<x>"`, `u.startsWith("javascript:") && new URL(u).protocol === "https:"`)
// in a single model-free Z3 `check()` call without EVER falsely refuting SAT branches.
function _lowerCustomJsOpsForRefutation(expr, origSorts) {
  let cur = expr;
  const sorts = Object.assign(Object.create(null), origSorts);

  // 1. Replace WHATWG URL ops with fresh symbols + exact lowercase prefix axioms.
  //    Merge generated axioms back into `cur` so subsequent steps also lower
  //    any custom ops (normalizers/decoders) nested inside URL arguments.
  if (_hasUrlProtocolOp(cur)) {
    const rep = _replaceUrlOpsAst(cur, '__ru');
    cur = rep.expr;
    const urlAxioms = buildUrlOpAxioms(rep.entries, 'refutation', { expr: cur, sorts });
    if (urlAxioms.length > 0) {
      cur = '(and ' + cur + ' ' + urlAxioms.join(' ') + ')';
    }
  }

  // 2. Replace normalizers with fresh symbols + sound range & relational axioms.
  if (_hasSymbolicNormalizer(cur)) {
    const rep = _replaceInnermostNormalizers(cur);
    cur = rep.expr;
    for (const e of rep.entries) sorts[e.symName] = 'String';
    const normAxioms = _buildSoundNormalizerAxioms(rep.entries, cur, true);
    if (normAxioms.length > 0) {
      cur = '(and ' + cur + ' ' + normAxioms.join(' ') + ')';
    }
  }

  // 3. Replace decoders/encoders with fresh symbols + sound output-charset axioms.
  if (_hasSymbolicDecoder(cur)) {
    const rep = _replaceOutermostDecoder(cur, 0);
    cur = rep.expr;
    for (const e of rep.entries) sorts[e.symName] = 'String';
    const decAxioms = _buildSoundDecoderCharsetAxioms(rep.entries, cur);
    if (decAxioms.length > 0) {
      cur = '(and ' + cur + ' ' + decAxioms.join(' ') + ')';
    }
  }

  const loweredFormula = { expr: cur, sorts, isBool: true };
  return {
    formula: loweredFormula,
    assertText: '(assert ' + cur + ')\n',
  };
}

// --- Custom JS-op exact SMT reduction layer (engine-owned) ----------------
//
// Shared by both `checkPathSat` (Layer 5 / post-pass refutation) and
// `getModelWithStatus` (PoC witness synthesis). Catch-free per no-caps.test.js.

function _hasUrlProtocolOp(expr) {
  return typeof expr === 'string' &&
    (expr.indexOf('(js.urlProtocol ') !== -1 ||
     expr.indexOf('(js.urlOrigin ') !== -1 ||
     expr.indexOf('(js.urlHostname ') !== -1 ||
     expr.indexOf('(js.urlHost ') !== -1 ||
     expr.indexOf('(js.urlHref ') !== -1);
}

const _NORMALIZER_TAGS = [
  { tag: '(js.trim ', op: 'trim' },
  { tag: '(js.trimStart ', op: 'trimStart' },
  { tag: '(js.trimEnd ', op: 'trimEnd' },
  { tag: '(js.toLowerCase ', op: 'toLowerCase' },
  { tag: '(js.toUpperCase ', op: 'toUpperCase' },
];

function _hasSymbolicNormalizer(expr) {
  if (typeof expr !== 'string') return false;
  for (let i = 0; i < _NORMALIZER_TAGS.length; i++) {
    if (expr.indexOf(_NORMALIZER_TAGS[i].tag) !== -1) return true;
  }
  return false;
}

const _DECODER_TAGS = [
  { tag: '(js.atob ', op: 'atob' },
  { tag: '(js.decodeURIComponent ', op: 'decodeURIComponent' },
  { tag: '(js.decodeURI ', op: 'decodeURI' },
  { tag: '(js.encodeURIComponent ', op: 'encodeURIComponent' },
  { tag: '(js.encodeURI ', op: 'encodeURI' },
  { tag: '(js.jsonStringifyInner ', op: 'jsonStringifyInner' },
];

function _hasSymbolicDecoder(expr) {
  if (typeof expr !== 'string') return false;
  for (let i = 0; i < _DECODER_TAGS.length; i++) {
    if (expr.indexOf(_DECODER_TAGS[i].tag) !== -1) return true;
  }
  return false;
}

function _applyJsNormalizer(op, str) {
  const s = typeof str === 'string' ? str : '';
  if (op === 'trim') return s.trim();
  if (op === 'trimStart') return s.trimStart();
  if (op === 'trimEnd') return s.trimEnd();
  if (op === 'toLowerCase') return s.toLowerCase();
  if (op === 'toUpperCase') return s.toUpperCase();
  return s;
}

const _URL_OP_SPEC = Object.freeze({
  'js.urlProtocol': { kind: 'protocol', suffix: 'proto_' },
  'js.urlOrigin':   { kind: 'origin',   suffix: 'orig_' },
  'js.urlHostname': { kind: 'hostname', suffix: 'hostn_' },
  'js.urlHost':     { kind: 'host',     suffix: 'host_' },
  'js.urlHref':     { kind: 'href',     suffix: 'href_' },
});

const _NORMALIZER_OP_MAP = Object.freeze({
  'js.trim': 'trim',
  'js.trimStart': 'trimStart',
  'js.trimEnd': 'trimEnd',
  'js.toLowerCase': 'toLowerCase',
  'js.toUpperCase': 'toUpperCase',
});

const _DECODER_OP_MAP = Object.freeze({
  'js.atob': 'atob',
  'js.decodeURIComponent': 'decodeURIComponent',
  'js.decodeURI': 'decodeURI',
  'js.encodeURIComponent': 'encodeURIComponent',
  'js.encodeURI': 'encodeURI',
  'js.jsonStringifyInner': 'jsonStringifyInner',
});

function _replaceUrlOpsAst(expr, prefixBase) {
  const root = SMT.parseSmtExpr(expr);
  if (!root) return { expr, entries: [] };
  const keyToSym = new Map();
  const entries = [];
  const pfx = prefixBase || '__u';
  const rewritten = SMT.rewriteSmtAst(root, (n) => {
    if (n && n.op && Object.prototype.hasOwnProperty.call(_URL_OP_SPEC, n.op) &&
        Array.isArray(n.args) && n.args.length === 1) {
      const spec = _URL_OP_SPEC[n.op];
      const innerExpr = SMT.serializeSmtAst(n.args[0]);
      const dedupKey = spec.kind + '\0' + innerExpr;
      let symName = keyToSym.get(dedupKey);
      if (!symName) {
        symName = pfx + spec.suffix + entries.length;
        keyToSym.set(dedupKey, symName);
        entries.push({ symName, kind: spec.kind, innerExpr });
      }
      return { sym: symName, piped: true };
    }
    return n;
  });
  return { expr: entries.length > 0 ? SMT.serializeSmtAst(rewritten) : expr, entries };
}

function _replaceInnermostNormalizers(expr) {
  const root = SMT.parseSmtExpr(expr);
  if (!root) return { expr, entries: [] };
  const keyToSym = new Map();
  const entries = [];
  const rewritten = SMT.rewriteSmtAst(root, (n) => {
    if (n && n.op && Object.prototype.hasOwnProperty.call(_NORMALIZER_OP_MAP, n.op) &&
        Array.isArray(n.args) && n.args.length === 1) {
      const op = _NORMALIZER_OP_MAP[n.op];
      const innerExpr = SMT.serializeSmtAst(n.args[0]);
      const dedupKey = op + '\0' + innerExpr;
      let symName = keyToSym.get(dedupKey);
      if (!symName) {
        symName = '__norm_' + entries.length;
        keyToSym.set(dedupKey, symName);
        entries.push({ symName, op, innerExpr });
      }
      return { sym: symName, piped: true };
    }
    return n;
  });
  return { expr: entries.length > 0 ? SMT.serializeSmtAst(rewritten) : expr, entries };
}

// Strictly iterative top-down AST pass replacing outermost `(js.<decoder> INNER)`
// calls without descending into their inner arguments.
function _replaceOutermostDecoder(expr, depth) {
  const root = SMT.parseSmtExpr(expr);
  if (!root) return { expr, entries: [] };
  const keyToSym = new Map();
  const entries = [];
  const stack = [{ node: root, idx: 0, args: null, changed: false }];
  let lastVal = null;
  while (stack.length > 0) {
    const f = stack[stack.length - 1];
    const n = f.node;
    if (n && n.op && Object.prototype.hasOwnProperty.call(_DECODER_OP_MAP, n.op) &&
        Array.isArray(n.args) && n.args.length === 1) {
      const op = _DECODER_OP_MAP[n.op];
      const innerExpr = SMT.serializeSmtAst(n.args[0]);
      const dedupKey = op + '\0' + innerExpr;
      let symName = keyToSym.get(dedupKey);
      if (!symName) {
        symName = '__dec_' + depth + '_' + entries.length;
        keyToSym.set(dedupKey, symName);
        entries.push({ symName, op, innerExpr });
      }
      stack.pop();
      lastVal = { sym: symName, piped: true };
      continue;
    }
    if (!n || !Array.isArray(n.args)) {
      stack.pop();
      lastVal = n;
      continue;
    }
    if (!f.args) f.args = new Array(n.args.length);
    if (f.idx > 0) {
      const prevIdx = f.idx - 1;
      f.args[prevIdx] = lastVal;
      if (lastVal !== n.args[prevIdx]) f.changed = true;
    }
    if (f.idx < n.args.length) {
      stack.push({ node: n.args[f.idx++], idx: 0, args: null, changed: false });
      continue;
    }
    stack.pop();
    lastVal = f.changed ? { op: n.op, args: f.args } : n;
  }
  return { expr: entries.length > 0 ? SMT.serializeSmtAst(lastVal) : expr, entries };
}

function _encodeDecoderCandidates(op, decoded) {
  if (typeof decoded !== 'string') return null;
  if (op === 'atob') {
    const b64 = SMT.encodeBase64Latin1(decoded);
    return b64 === null ? null : [b64];
  }
  if (op === 'decodeURIComponent' || op === 'decodeURI') {
    const encoded = SMT.encodePercentUtf8(decoded, op === 'decodeURI');
    if (encoded === null) return null;
    const candidates = [encoded];
    if (encoded !== decoded && decoded.indexOf('%') === -1) {
      candidates.push(decoded);
    }
    return candidates;
  }
  if (op === 'encodeURIComponent' || op === 'encodeURI') {
    const allowedRe = op === 'encodeURIComponent'
      ? /^[A-Za-z0-9\-_.!~*'()%]*$/
      : /^[A-Za-z0-9\-_.!~*'();/?:@&=+$,#%]*$/;
    if (!allowedRe.test(decoded)) return null;
    const raw = SMT.decodePercentUtf8(decoded, op === 'encodeURI');
    if (raw === null) return null;
    const roundTrip = SMT.encodePercentUtf8(raw, op === 'encodeURI');
    if (roundTrip !== decoded) return null;
    return [raw];
  }
  if (op === 'jsonStringifyInner') {
    const raw = SMT.decodeJsonStringInner(decoded);
    return raw === null ? null : [raw];
  }
  return null;
}

// --- Engine-owned witness solver (browser invariants & virtual decoders) --
//
// Moves all knowledge of engine-internal source metadata (`Location.hash_1`,
// `__json_*`, `__split_*`, `__re_*`) into the engine so consumers never encode
// internal symbol conventions or re-implement virtual-decoder solving.

function buildBrowserSourceInvariants(formula, symbolTable, excludeSyms) {
  if (!formula || !formula.sorts || !symbolTable) return null;
  let acc = null;
  for (const symName of Object.keys(formula.sorts)) {
    if (excludeSyms && excludeSyms.has(symName)) continue;
    if (formula.sorts[symName] !== 'String') continue;
    const meta = symbolTable[symName];
    if (!meta) continue;
    let inv = null;
    const symF = SMT.mkSym(symName, 'String');
    if (meta.prop === 'hash' && meta.delivery === 'location-fragment') {
      inv = SMT.mkPrefixOf(SMT.mkConst('#'), symF);
    } else if (meta.prop === 'search' && meta.delivery === 'location-search' && !meta.queryParam) {
      inv = SMT.mkPrefixOf(SMT.mkConst('?'), symF);
    } else if (meta.prop === 'pathname' && meta.delivery === 'location-pathname') {
      inv = SMT.mkPrefixOf(SMT.mkConst('/'), symF);
    } else if (meta.delivery === 'postMessage:origin' || meta.delivery === 'referrer') {
      inv = SMT.mkPrefixOf(SMT.mkConst('https://'), symF);
    } else if (meta.delivery === 'location-href' &&
        (meta.prop === 'href' || meta.prop === 'origin' ||
         meta.prop === 'URL' || meta.prop === 'documentURI' || meta.prop === 'baseURI')) {
      inv = SMT.mkOr(
        SMT.mkPrefixOf(SMT.mkConst('https://'), symF),
        SMT.mkPrefixOf(SMT.mkConst('http://'), symF)
      );
    }
    if (inv && !inv.incompatible) {
      acc = acc ? SMT.mkAnd(acc, inv) : inv;
    }
  }
  return acc;
}

function addSplitDelimiterGuards(formula, symbolTable) {
  if (!formula || !formula.sorts || !symbolTable) return null;
  let acc = null;
  for (const symName of Object.keys(formula.sorts)) {
    if (formula.sorts[symName] !== 'String') continue;
    const meta = symbolTable[symName];
    if (!meta || typeof meta.splitSep !== 'string' || !meta.splitSep) continue;
    const symF = SMT.mkSym(symName, 'String');
    const contains = SMT.mkContains(symF, SMT.mkConst(meta.splitSep));
    const guard = contains ? SMT.mkNot(contains) : null;
    if (guard && !guard.incompatible) {
      acc = acc ? SMT.mkAnd(acc, guard) : guard;
    }
  }
  return acc;
}

function addRegexCaptureGuards(formula, symbolTable) {
  if (!formula || !formula.sorts || !symbolTable) return null;
  let acc = null;
  const conjoin = (g) => {
    if (g && !g.incompatible) acc = acc ? SMT.mkAnd(acc, g) : g;
  };
  for (const symName of Object.keys(formula.sorts)) {
    if (formula.sorts[symName] !== 'String') continue;
    const meta = symbolTable[symName];
    if (!meta || typeof meta.reGroupIndex !== 'number') continue;
    const symF = SMT.mkSym(symName, 'String');
    if (Array.isArray(meta.reAllowedLits) && meta.reAllowedLits.length > 0) {
      let disj = null;
      for (const lit of meta.reAllowedLits) {
        const eq = SMT.mkCmp('===', symF, SMT.mkConst(lit));
        if (eq && !eq.incompatible) disj = disj ? SMT.mkOr(disj, eq) : eq;
      }
      conjoin(disj);
      continue;
    }
    if (Array.isArray(meta.reForbidChars)) {
      for (const ch of meta.reForbidChars) {
        const c = SMT.mkContains(symF, SMT.mkConst(ch));
        if (c) conjoin(SMT.mkNot(c));
      }
    }
    if (Array.isArray(meta.reForbidLits)) {
      for (const lit of meta.reForbidLits) {
        const c = SMT.mkContains(symF, SMT.mkConst(lit));
        if (c) conjoin(SMT.mkNot(c));
      }
    }
    if (typeof meta.reMinLen === 'number' && meta.reMinLen > 0) {
      const lenF = SMT.mkLength(symF);
      if (lenF) conjoin(SMT.mkCmp('>=', lenF, SMT.mkConst(meta.reMinLen)));
    }
    if (typeof meta.reMaxLen === 'number' && meta.reMaxLen >= 0) {
      const lenF = SMT.mkLength(symF);
      if (lenF) conjoin(SMT.mkCmp('<=', lenF, SMT.mkConst(meta.reMaxLen)));
    }
  }
  return acc;
}

function addVirtualSourceGuards(formula, symbolTable) {
  const splitGuards = addSplitDelimiterGuards(formula, symbolTable);
  const regexGuards = addRegexCaptureGuards(formula, symbolTable);
  if (splitGuards && regexGuards) return SMT.mkAnd(splitGuards, regexGuards);
  return splitGuards || regexGuards || null;
}

function buildChildToParentMap(schema, symbolTable) {
  const map = Object.create(null);
  if (schema) {
    for (const parent in schema) {
      const list = schema[parent];
      if (!Array.isArray(list)) continue;
      for (const c of list) {
        if (c && c.name && c.prop !== undefined) {
          map[c.name] = { parent, prop: String(c.prop) };
        }
      }
    }
  }
  if (symbolTable) {
    for (const sym of Object.keys(symbolTable)) {
      if (map[sym]) continue;
      const meta = symbolTable[sym];
      if (meta && meta.parent && meta.prop !== undefined) {
        map[sym] = { parent: meta.parent, prop: String(meta.prop) };
      }
    }
  }
  return map;
}

function walkSymbolAncestry(sym, childToParent) {
  const path = [];
  let cur = sym;
  const seen = new Set();
  while (cur && !seen.has(cur)) {
    seen.add(cur);
    const link = childToParent[cur];
    if (!link || !link.parent) break;
    path.unshift(link.prop);
    cur = link.parent;
  }
  return { root: cur, path };
}

const _CANONICAL_ARRAY_IDX_RE = /^(?:0|[1-9]\d*)$/;

function materializeNestedTree(entries) {
  const root = { hasValue: false, value: undefined, children: new Map() };
  for (const ent of entries) {
    if (!ent || !Array.isArray(ent.path) || ent.path.length === 0) continue;
    let node = root;
    for (let i = 0; i < ent.path.length; i++) {
      const seg = String(ent.path[i]);
      let next = node.children.get(seg);
      if (!next) {
        next = { hasValue: false, value: undefined, children: new Map() };
        node.children.set(seg, next);
      }
      node = next;
    }
    node.hasValue = true;
    node.value = ent.value;
  }
  const stack = [{ node: root, keys: null, idx: 0, allIdx: true, maxIdx: -1, vals: null }];
  let lastVal = undefined;
  while (stack.length > 0) {
    const f = stack[stack.length - 1];
    const n = f.node;
    if (n.children.size === 0) {
      stack.pop();
      lastVal = n.value;
      continue;
    }
    if (!f.keys) {
      f.keys = Array.from(n.children.keys());
      f.vals = new Array(f.keys.length);
      for (let i = 0; i < f.keys.length; i++) {
        const k = f.keys[i];
        if (!_CANONICAL_ARRAY_IDX_RE.test(k)) { f.allIdx = false; break; }
        const num = Number(k);
        if (!Number.isSafeInteger(num) || num > 32) { f.allIdx = false; break; }
        if (num > f.maxIdx) f.maxIdx = num;
      }
    }
    if (f.idx > 0) {
      f.vals[f.idx - 1] = lastVal;
    }
    if (f.idx < f.keys.length) {
      const child = n.children.get(f.keys[f.idx++]);
      stack.push({ node: child, keys: null, idx: 0, allIdx: true, maxIdx: -1, vals: null });
      continue;
    }
    stack.pop();
    if (f.allIdx && f.maxIdx >= 0) {
      const arr = new Array(f.maxIdx + 1).fill(null);
      for (let i = 0; i < f.keys.length; i++) arr[Number(f.keys[i])] = f.vals[i];
      lastVal = arr;
    } else {
      const obj = {};
      for (let i = 0; i < f.keys.length; i++) {
        Object.defineProperty(obj, f.keys[i], {
          value: f.vals[i],
          enumerable: true,
          writable: true,
          configurable: true,
        });
      }
      lastVal = obj;
    }
  }
  return lastVal;
}

// Strictly iterative polarity-aware AST rewriter that strengthens
// `(str.contains |sym| needle)` to `(str.contains |tail| needle)` ONLY at
// strictly positive boolean positions (`pol === 1`) so negated/non-monotonic
// occurrences and string literals are never corrupted.
function _rewritePositiveContains(root, pfxByEncSym, pfxRewrites, stSorts) {
  if (!root) return root;
  const stack = [{ node: root, pol: 1, idx: 0, args: null, changed: false }];
  let lastVal = null;
  while (stack.length > 0) {
    const f = stack[stack.length - 1];
    const n = f.node;
    if (!n || !Array.isArray(n.args)) {
      stack.pop();
      lastVal = n;
      continue;
    }
    if (f.pol === 1 && n.op === 'str.contains' && n.args.length === 2 &&
        n.args[0] && n.args[0].sym !== undefined && n.args[0].piped) {
      const spec = pfxByEncSym.get(n.args[0].sym);
      if (spec) {
        if (!spec.tailName) {
          spec.tailName = '__pfx_' + pfxRewrites.length;
          stSorts[spec.tailName] = 'String';
          pfxRewrites.push(spec);
        }
        stack.pop();
        lastVal = { op: 'str.contains', args: [{ sym: spec.tailName, piped: true }, n.args[1]] };
        continue;
      }
    }
    if (f.pol === 0) {
      stack.pop();
      lastVal = n;
      continue;
    }
    if (!f.args) f.args = new Array(n.args.length);
    if (f.idx > 0) {
      const prevIdx = f.idx - 1;
      f.args[prevIdx] = lastVal;
      if (lastVal !== n.args[prevIdx]) f.changed = true;
    }
    if (f.idx < n.args.length) {
      const childIdx = f.idx++;
      let childPol = 0;
      if (n.op === 'and' || n.op === 'or') childPol = f.pol;
      else if (n.op === 'not' && n.args.length === 1) childPol = -f.pol;
      else if (n.op === '=>' && n.args.length === 2) childPol = childIdx === 0 ? -f.pol : f.pol;
      else if (n.op === 'ite' && n.args.length === 3) childPol = childIdx === 0 ? 0 : f.pol;
      stack.push({ node: n.args[childIdx], pol: childPol, idx: 0, args: null, changed: false });
      continue;
    }
    stack.pop();
    lastVal = f.changed ? { op: n.op, args: f.args } : n;
  }
  return lastVal;
}

module.exports = {
  buildUrlOpAxioms,
  _substitutePipedSyms,
  _buildSoundNormalizerAxioms,
  _buildSoundDecoderCharsetAxioms,
  _lowerCustomJsOpsForRefutation,
  _hasUrlProtocolOp,
  _hasSymbolicNormalizer,
  _hasSymbolicDecoder,
  _applyJsNormalizer,
  _replaceUrlOpsAst,
  _replaceInnermostNormalizers,
  _replaceOutermostDecoder,
  _encodeDecoderCandidates,
  buildBrowserSourceInvariants,
  addSplitDelimiterGuards,
  addRegexCaptureGuards,
  addVirtualSourceGuards,
  buildChildToParentMap,
  walkSymbolAncestry,
  materializeNestedTree,
  _rewritePositiveContains,
};

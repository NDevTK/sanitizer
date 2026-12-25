// smt/eval.js — Catch-free string codecs, concrete SMT AST evaluator, and witness SAT tester.
//
// Strictly iterative, catch-free.

'use strict';

const { unquoteName, astOf, toBoolAst } = require('./ast.js');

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

module.exports = Object.freeze({
  encodeBase64Latin1, decodeBase64Latin1,
  encodePercentUtf8, decodePercentUtf8, decodeJsonStringInner,
  evalSmtString, tryWitnessSat,
});

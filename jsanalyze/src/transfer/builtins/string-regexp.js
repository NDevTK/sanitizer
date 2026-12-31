// transfer/builtins/string-regexp.js — Core String.prototype builtins,
// Symbol-protocol dispatch, and delegation to string-replace & string-match.
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');
const RX = require('../../regex.js');
const BOUNDS = require('../../bounds.js');
const { OP } = require('../../ir.js');
const { computeBinOp } = require('../operators.js');

const PURE_CONCRETE_STR_METHODS = new Set([
  'trim', 'trimStart', 'trimEnd', 'trimLeft', 'trimRight',
  'toLowerCase', 'toUpperCase', 'slice', 'substring', 'substr',
  'startsWith', 'endsWith', 'includes', 'indexOf', 'lastIndexOf',
  'charAt', 'charCodeAt', 'at', 'repeat', 'padStart', 'padEnd', 'normalize',
]);
const VALID_NORM_FORMS = new Set(['NFC', 'NFD', 'NFKC', 'NFKD']);

// Sound structural check: returns true iff every concrete string produced by
// SMT AST `root` is guaranteed not to contain the single UTF-16 code unit `ch`.
function astExcludesChar(root, ch) {
  if (!root || typeof ch !== 'string' || ch.length !== 1) return false;
  const cp = ch.charCodeAt(0);
  const stack = [root];
  const seen = new Set();
  while (stack.length > 0) {
    const n = stack.pop();
    if (!n || typeof n !== 'object') return false;
    if (seen.has(n)) continue;
    seen.add(n);
    if (typeof n.lit === 'string') {
      if (n.lit.indexOf(ch) !== -1) return false;
      continue;
    }
    if (n.op === 'str.++' && Array.isArray(n.args) && n.args.length > 0) {
      for (let i = 0; i < n.args.length; i++) stack.push(n.args[i]);
      continue;
    }
    if (n.op === 'js.encodeURIComponent') {
      if (RX.csHas(TF.ENCODE_URI_COMPONENT_SET, cp)) return false;
      continue;
    }
    if (n.op === 'js.encodeURI') {
      if (RX.csHas(TF.ENCODE_URI_SET, cp)) return false;
      continue;
    }
    if ((n.op === 'str.substr' || n.op === 'js.trim') && Array.isArray(n.args) && n.args.length >= 1) {
      stack.push(n.args[0]);
      continue;
    }
    if (n.op === 'ite' && Array.isArray(n.args) && n.args.length === 3) {
      stack.push(n.args[1], n.args[2]);
      continue;
    }
    if (n.op === 'int.to.str') {
      if (cp === 0x2D || (cp >= 0x30 && cp <= 0x39)) return false;
      continue;
    }
    return false;
  }
  return true;
}

// Sound structural check: returns true iff every concrete string produced by
// SMT AST `root` is guaranteed not to contain the non-empty concrete substring
// `needle`.
function astCannotContainSubstr(root, needle) {
  if (!root || typeof needle !== 'string' || needle.length === 0) return false;
  for (let i = 0; i < needle.length; i++) {
    if (astExcludesChar(root, needle[i])) return true;
  }
  if (needle.length === 1) return false;
  // Multi-character needle on a concrete-prefix concatenation: if the leading
  // concrete prefix does not contain `needle`, the remaining parts exclude at
  // least one character of `needle`, and no split `needle = p + q` can
  // straddle the prefix/tail boundary, then `needle` cannot occur anywhere.
  const parts = [];
  const flatStack = [root];
  const flatSeen = new Set();
  while (flatStack.length > 0) {
    const cur = flatStack.pop();
    if (!cur || typeof cur !== 'object') return false;
    if (cur.op === 'str.++' && Array.isArray(cur.args) && cur.args.length > 0) {
      if (flatSeen.has(cur)) return false;
      flatSeen.add(cur);
      for (let i = cur.args.length - 1; i >= 0; i--) flatStack.push(cur.args[i]);
    } else {
      parts.push(cur);
    }
  }
  if (parts.length < 2) return false;
  let pre = '';
  let idx = 0;
  while (idx < parts.length && typeof parts[idx].lit === 'string') {
    pre += parts[idx].lit;
    idx++;
  }
  if (idx === 0 || idx === parts.length) return false;
  if (pre.indexOf(needle) !== -1) return false;
  const tailExcludes = (ch) => {
    for (let k = idx; k < parts.length; k++) {
      if (!astExcludesChar(parts[k], ch)) return false;
    }
    return true;
  };
  let tailBlocksWhole = false;
  for (let i = 0; i < needle.length; i++) {
    if (tailExcludes(needle[i])) { tailBlocksWhole = true; break; }
  }
  if (!tailBlocksWhole) return false;
  for (let split = 1; split < needle.length; split++) {
    if (!pre.endsWith(needle.slice(0, split))) continue;
    const rem = needle.slice(split);
    let remBlocked = false;
    for (let j = 0; j < rem.length; j++) {
      if (tailExcludes(rem[j])) { remBlocked = true; break; }
    }
    if (!remBlocked) return false;
  }
  return true;
}

function createStringRegexpBuiltins(deps, helpers, stringReplace, stringMatch) {
  const {
    mergeLabelSets,
    unwrapPromiseValue,
    collectReachableHeapTaint,
    allocChildSym,
    replaceHeapCell,
    invokeCalleeValue,
    propLookupForVariant,
    resolveProxyChain,
    markMayThrow,
    allocArrayFromValues,
    isCallableValue,
  } = deps;
  const {
    concreteToString,
    isSymbolValue,
    isNumericCoercionThrow,
    isCoercionFreeNumericArg,
    coerceStringArgForNoOp,
    nativeRegexFor,
    withinFoldLimit,
    regexValueOf,
  } = helpers;

  function handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // ECMA-262 §22.1.3: String.prototype methods unbox String Exotic Objects
    // (`new String(s)`) via ToString(RequireObjectCoercible(this)).
    if (tv.kind === D.V.OBJECT && tv.objId && m !== 'exec' && m !== 'test') {
      const sc = D.overlayGet(state.heap, tv.objId);
      if (sc && sc.builtinBase === 'String') {
        const bp = D.cellMeta(sc, 'primitiveValue');
        if (bp && bp.kind !== D.V.BOTTOM) tv = bp;
      }
    }
    // Unwrap Proxy-wrapped RegExp targets for `exec` / `test`.
    if ((m === 'exec' || m === 'test') && tv.kind === D.V.OBJECT && tv.objId) {
      const pc = D.overlayGet(state.heap, tv.objId);
      if (pc && pc.kind === 'Proxy') {
        const chain = resolveProxyChain(state, tv, null);
        if (chain.revoked && chain.targets.length === 0) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const reTargets = chain.targets.filter(pt => {
          if (regexValueOf(pt)) return true;
          if (pt && pt.kind === D.V.OBJECT && pt.objId) {
            const ptc = D.overlayGet(state.heap, pt.objId);
            return !!(ptc && ptc.kind === 'RegExp');
          }
          return false;
        });
        if (reTargets.length > 0) {
          return (async () => {
            if (chain.revoked) state = markMayThrow(state);
            const multiWeak = weak || reTargets.length > 1;
            let accVal = null;
            let anyHandled = false;
            for (let ri = 0; ri < reTargets.length; ri++) {
              const r = await handle(ctx, state, instr, reTargets[ri], effectiveArgs, loc, multiWeak, m);
              if (r) {
                anyHandled = true;
                state = r.state;
                if (r.threw) return r;
                if (r.value) accVal = accVal ? D.join(accVal, r.value, ctx.typeDB) : r.value;
              }
            }
            if (anyHandled) return { state, value: accVal || D.concrete(null, 'null', loc) };
            return handlePostSymbol(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
          })();
        }
      }
    }
    // ECMA-262 well-known RegExp Symbol protocols (`Symbol.replace`, `Symbol.match`,
    // `Symbol.matchAll`, `Symbol.split`, `Symbol.search`) on `String.prototype.*`.
    if ((m === 'replace' || m === 'replaceAll' || m === 'match' || m === 'matchAll' ||
         m === 'split' || m === 'search') &&
        (tv.typeName === 'String' || (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
         tv.kind === D.V.STR_PATTERN || tv.kind === D.V.ONE_OF) &&
        effectiveArgs.length >= 1) {
      const arg0 = unwrapPromiseValue(effectiveArgs[0]);
      if (arg0 && arg0.kind !== D.V.BOTTOM) {
        const argVars = D.disjunctVariants(arg0);
        let hasObjOrClosureArg = false;
        for (let vi = 0; vi < argVars.length; vi++) {
          const av = argVars[vi];
          if (av && ((av.kind === D.V.OBJECT && av.objId) || ((av.kind === D.V.CLOSURE || av.boundCall) && av.fnCell))) {
            hasObjOrClosureArg = true;
            break;
          }
        }
        if (hasObjOrClosureArg) {
          const symName = m === 'replaceAll' ? 'replace' : m;
          let needsAsyncSym = false;
          const symEntries = [];
          const nonSymVars = [];
          for (let vi = 0; vi < argVars.length; vi++) {
            const av = argVars[vi];
            let lookupTarget = null;
            if (av && av.kind === D.V.OBJECT && av.objId) lookupTarget = av;
            else if (av && (av.kind === D.V.CLOSURE || av.boundCall) && av.fnCell) {
              lookupTarget = D.objectRef(av.fnCell, 'Object', loc);
            }
            if (!lookupTarget) {
              nonSymVars.push(av);
              continue;
            }
            const ac0 = D.overlayGet(state.heap, lookupTarget.objId);
            if (ac0 && ac0.kind === 'Proxy') {
              needsAsyncSym = true;
              break;
            }
            const symFn = propLookupForVariant(ctx, state, lookupTarget, { propName: symName, propKind: 'symbol' }, loc);
            if (symFn && symFn.kind !== D.V.BOTTOM && isCallableValue(ctx, symFn)) {
              symEntries.push({ recv: av, fn: symFn });
            } else {
              nonSymVars.push(av);
            }
          }
          if (needsAsyncSym || symEntries.length > 0) {
            return (async () => {
              let effSymEntries = symEntries;
              let effNonSymVars = nonSymVars;
              if (needsAsyncSym) {
                effSymEntries = [];
                effNonSymVars = [];
                for (let vi = 0; vi < argVars.length; vi++) {
                  const av = argVars[vi];
                  let lookupTarget = null;
                  if (av && av.kind === D.V.OBJECT && av.objId) lookupTarget = av;
                  else if (av && (av.kind === D.V.CLOSURE || av.boundCall) && av.fnCell) {
                    lookupTarget = D.objectRef(av.fnCell, 'Object', loc);
                  }
                  if (!lookupTarget) {
                    effNonSymVars.push(av);
                    continue;
                  }
                  const ac0 = D.overlayGet(state.heap, lookupTarget.objId);
                  let symFn = null;
                  if (ac0 && ac0.kind === 'Proxy') {
                    const chain = resolveProxyChain(state, lookupTarget, 'get');
                    if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                      if (argVars.length === 1) {
                        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                      }
                      state = markMayThrow(state);
                      continue;
                    }
                    if (chain.revoked) state = markMayThrow(state);
                    const symKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: symName }));
                    for (let ti = 0; ti < chain.traps.length; ti++) {
                      const tr = chain.traps[ti];
                      const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, symKey, lookupTarget], loc);
                      state = r.state;
                      if (r.value && r.value.kind !== D.V.BOTTOM) {
                        symFn = symFn ? D.join(symFn, r.value, ctx.typeDB) : r.value;
                      }
                    }
                    for (let ti = 0; ti < chain.targets.length; ti++) {
                      const v = propLookupForVariant(ctx, state, chain.targets[ti], { propName: symName, propKind: 'symbol' }, loc);
                      if (v && v.kind !== D.V.BOTTOM) symFn = symFn ? D.join(symFn, v, ctx.typeDB) : v;
                    }
                  } else {
                    symFn = propLookupForVariant(ctx, state, lookupTarget, { propName: symName, propKind: 'symbol' }, loc);
                  }
                  if (symFn && symFn.kind !== D.V.BOTTOM && isCallableValue(ctx, symFn)) {
                    effSymEntries.push({ recv: av, fn: symFn });
                  } else {
                    effNonSymVars.push(av);
                  }
                }
              }
              if (effSymEntries.length > 0) {
                const callArgs = [tv].concat(effectiveArgs.slice(1));
                let outState = null;
                let outVal = null;
                for (let si = 0; si < effSymEntries.length; si++) {
                  const r = await invokeCalleeValue(ctx, state, instr, effSymEntries[si].fn, effSymEntries[si].recv, callArgs, loc);
                  outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
                  if (r.value && r.value.kind !== D.V.BOTTOM) {
                    outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
                  }
                }
                for (let ni = 0; ni < effNonSymVars.length; ni++) {
                  const subArgs = [effNonSymVars[ni]].concat(effectiveArgs.slice(1));
                  const r = await handle(ctx, state, instr, tv, subArgs, loc, true, m);
                  if (r) {
                    outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
                    if (r.value && r.value.kind !== D.V.BOTTOM) {
                      outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
                    }
                  } else {
                    outState = outState ? D.joinStates(outState, state, ctx.typeDB) : state;
                    const reached = collectReachableHeapTaint(state, [tv].concat(subArgs));
                    const fv = D.opaque(reached.chainIds, null, loc, reached.labels);
                    outVal = outVal ? D.join(outVal, fv, ctx.typeDB) : fv;
                  }
                }
                return { state: outState || state, value: outVal || D.opaque([], null, loc) };
              }
              return handlePostSymbol(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
            })();
          }
        }
      }
    }
    return handlePostSymbol(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
  }

  function handlePostSymbol(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 7a. Pointwise `OneOf<string>` match-remainder slice (ECMA-262 §22.2.5.2.2) ---
    // When `r = re.exec(s)` matched a finite `OneOf` string `s` at index 0,
    // `s.slice(r[0].length)` evaluates each matched `(s_i, r_i[0])` pair
    // pointwise instead of taking the unsound Cartesian cross-product across
    // distinct lengths (including after `if (r)` narrows `s` to a subset).
    if (m === 'slice' && effectiveArgs.length >= 1 &&
        ((tv.kind === D.V.ONE_OF && Array.isArray(tv.values) && tv.values.length > 0) ||
         (tv.kind === D.V.CONCRETE && typeof tv.value === 'string'))) {
      const a0 = unwrapPromiseValue(effectiveArgs[0]);
      const a1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const a1Undef = !a1 || (a1.kind === D.V.CONCRETE && a1.value === undefined);
      const emp = a0 && a0.execMatchPrefix;
      if (a1Undef && emp && Array.isArray(emp.oneOfPairs) && emp.oneOfPairs.length > 0 &&
          instr && instr.thisArg != null && instr.thisArg === emp.subjectReg) {
        const tvStrs = tv.kind === D.V.CONCRETE ? [tv.value] : tv.values;
        const subjMatches = emp.subjectVal === tv ||
          (emp.subjectVal && emp.subjectVal.kind === D.V.ONE_OF && Array.isArray(emp.subjectVal.values) &&
           tvStrs.every(sv => typeof sv === 'string' && emp.subjectVal.values.indexOf(sv) !== -1));
        if (subjMatches) {
          const curFnE = ctx && ctx.walk && ctx.walk.fnStack && ctx.walk.fnStack.length > 0
            ? ctx.walk.fnStack[ctx.walk.fnStack.length - 1] : null;
          const curActE = ctx && ctx.walk && ctx.walk.actIdStack && ctx.walk.actIdStack.length > 0
            ? ctx.walk.actIdStack[ctx.walk.actIdStack.length - 1] : null;
          const curFnActKey = (curFnE && curActE != null) ? (curFnE.id + '#' + curActE) : null;
          let safeSameIter = !emp.fnActKey || emp.fnActKey === curFnActKey;
          if (safeSameIter && curFnE && Array.isArray(instr.args) && instr.args.length >= 1 &&
              !(instr.spreadIndices && instr.spreadIndices.length > 0)) {
            const isLoopHeaderPhiReg = (reg) => {
              if (reg == null || !curFnE._defs || !curFnE._wlMeta || !curFnE._wlMeta.blockMeta) return false;
              const d = curFnE._defs.get(reg);
              if (!d || d.op !== OP.PHI) return false;
              for (const bm of curFnE._wlMeta.blockMeta.values()) {
                if (bm && bm.backPreds && bm.backPreds.size > 0 && bm.ownPhiRegSet && bm.ownPhiRegSet.has(reg)) {
                  return true;
                }
              }
              return false;
            };
            const defs = curFnE._defs;
            if (defs) {
              const stack = [instr.args[0]];
              const seen = new Set();
              while (stack.length > 0 && safeSameIter) {
                const r = stack.pop();
                if (r == null || r === emp.subjectReg || seen.has(r)) continue;
                seen.add(r);
                const d = defs.get(r);
                if (!d) continue;
                if (d.op === OP.PHI) {
                  if (isLoopHeaderPhiReg(r)) {
                    safeSameIter = false;
                  } else if (Array.isArray(d.incomings)) {
                    for (let ii = 0; ii < d.incomings.length; ii++) {
                      const inc = d.incomings[ii];
                      if (inc && inc.value != null) stack.push(inc.value);
                    }
                  }
                } else if (d.op === OP.GET_PROP) {
                  if (d.propName === 'length' || d.propName === '0') {
                    stack.push(d.object);
                  } else {
                    safeSameIter = false;
                  }
                } else if (d.op === OP.GET_INDEX) {
                  stack.push(d.object);
                } else if (d.op === OP.GET_GLOBAL) {
                  safeSameIter = false;
                } else if (d.op === OP.CAST) {
                  stack.push(d.operand);
                } else if (d.op === OP.CALL) {
                  if ((d.methodName === 'exec' && d.args && d.args[0] === emp.subjectReg) ||
                      (d.methodName === 'match' && d.thisArg === emp.subjectReg)) {
                    continue;
                  }
                  if (d.methodName === 'shift' || d.methodName === 'slice') {
                    if (d.thisArg != null) stack.push(d.thisArg);
                  } else if (Array.isArray(d.args) && d.args.length > 0) {
                    for (let ai = 0; ai < d.args.length; ai++) stack.push(d.args[ai]);
                  } else {
                    safeSameIter = false;
                  }
                }
              }
            }
          }
          if (safeSameIter) {
            const tvSet = new Set(tvStrs);
            const remSet = new Set();
            for (let pi = 0; pi < emp.oneOfPairs.length; pi++) {
              if (tvSet.has(emp.oneOfPairs[pi][0])) remSet.add(emp.oneOfPairs[pi][1]);
            }
            if (remSet.size > 0) {
              const mergedLabels = mergeLabelSets(tv.labels, a0.labels);
              const ids = tv.assumptionIds ? tv.assumptionIds.slice() : [];
              if (a0.assumptionIds) for (let ai = 0; ai < a0.assumptionIds.length; ai++) ids.push(a0.assumptionIds[ai]);
              const subSan = (tv.sanitizedFor && mergedLabels && mergedLabels.size > 0)
                ? TF.propagate('substring', tv.sanitizedFor) : null;
              const parts = [];
              for (const rem of remSet) {
                let rv = D.concrete(rem, 'string', loc, mergedLabels);
                if (ids.length > 0) rv = D.withAssumptionIds(rv, ids);
                if (subSan) rv = D.withSanitizedFor(rv, subSan);
                parts.push(rv);
              }
              return { state, value: D.joinMany(parts, ctx.typeDB) };
            }
          }
        }
      }
    }
    // --- 7b. Finite OneOf<string> pointwise dispatch for pure String.prototype methods ---
    if (tv.kind === D.V.ONE_OF && Array.isArray(tv.values) && tv.values.length > 0 &&
        PURE_CONCRETE_STR_METHODS.has(m) &&
        tv.values.every(x => typeof x === 'string')) {
      const results = [];
      let curState = state;
      let allResolved = true;
      for (let i = 0; i < tv.values.length; i++) {
        let cv = D.concrete(tv.values[i], 'string', loc, tv.labels);
        if (tv.assumptionIds && tv.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, tv.assumptionIds);
        if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) cv = D.withSanitizedFor(cv, tv.sanitizedFor);
        const r = handle(ctx, curState, instr, cv, effectiveArgs, loc, true, m);
        if (r && typeof r.then === 'function') {
          return (async () => {
            const firstR = await r;
            if (!firstR || !firstR.value) return handleConcreteAndTail(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
            curState = firstR.state;
            results.push(firstR.value);
            for (let j = i + 1; j < tv.values.length; j++) {
              let cv2 = D.concrete(tv.values[j], 'string', loc, tv.labels);
              if (tv.assumptionIds && tv.assumptionIds.length > 0) cv2 = D.withAssumptionIds(cv2, tv.assumptionIds);
              if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) cv2 = D.withSanitizedFor(cv2, tv.sanitizedFor);
              const r2 = await handle(ctx, curState, instr, cv2, effectiveArgs, loc, true, m);
              if (!r2 || !r2.value) return handleConcreteAndTail(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
              curState = r2.state;
              results.push(r2.value);
            }
            return { state: curState, value: D.joinMany(results, ctx.typeDB) };
          })();
        }
        if (!r || !r.value) { allResolved = false; break; }
        curState = r.state;
        results.push(r.value);
      }
      if (allResolved && results.length > 0) {
        return { state: curState, value: D.joinMany(results, ctx.typeDB) };
      }
    }
    return handleConcreteAndTail(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
  }

  function handleConcreteAndTail(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 8. Concrete String.prototype methods ---
    if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') {
      // `mode` is the fact-propagation mode of the operation
      // (src/taint-facts.js `propagate`); null drops stored facts (the
      // concrete result's own text still yields its facts at use).
      const wrapConcStr = (strVal, extraLabels, extraIds, mode) => {
        const mergedLabels = extraLabels ? mergeLabelSets(tv.labels, extraLabels) : tv.labels;
        let out = D.concrete(strVal, 'string', loc, mergedLabels);
        const ids = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        if (extraIds) for (const id of extraIds) ids.push(id);
        if (ids.length > 0) out = D.withAssumptionIds(out, ids);
        if (mode && tv.sanitizedFor && mergedLabels && mergedLabels.size > 0) {
          out = D.withSanitizedFor(out, TF.propagate(mode, tv.sanitizedFor));
        }
        return out;
      };
      if (m === 'trim' || m === 'trimStart' || m === 'trimEnd' ||
          m === 'trimLeft' || m === 'trimRight' ||
          m === 'toLowerCase' || m === 'toUpperCase') {
        const resStr = tv.value[m]();
        return { state, value: wrapConcStr(resStr, null, null, (m === 'toLowerCase' || m === 'toUpperCase') ? 'case' : 'trim') };
      }
      if (m === 'normalize') {
        const formArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        if (!formArg || (formArg.kind === D.V.CONCRETE && formArg.value === undefined)) {
          return { state, value: wrapConcStr(tv.value.normalize('NFC'), null, null, null) };
        }
        if (formArg.kind === D.V.CONCRETE && typeof formArg.value === 'string') {
          if (!VALID_NORM_FORMS.has(formArg.value)) {
            return { state, threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
          }
          return { state, value: wrapConcStr(tv.value.normalize(formArg.value), formArg.labels, formArg.assumptionIds, null) };
        }
      }
      const isEmptyIdxSafeArg = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return true;
        const vs = D.disjunctVariants(v);
        for (let i = 0; i < vs.length; i++) {
          const u = vs[i];
          if (!u || u.kind === D.V.BOTTOM) continue;
          if (isCoercionFreeNumericArg(u)) continue;
          if (u.kind === D.V.OPAQUE && (u.typeName === 'Number' || u.typeName === 'String' ||
              u.typeName === 'Boolean' || u.typeName === 'Undefined' || u.typeName === 'Null')) continue;
          if (u.kind === D.V.ONE_OF && (u.typeName === 'number' || u.typeName === 'string' || u.typeName === 'boolean')) continue;
          return false;
        }
        return true;
      };
      if (m === 'slice' || m === 'substring' || m === 'substr') {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const a1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        if (isNumericCoercionThrow(a0) || isNumericCoercionThrow(a1)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (tv.value === '' && isEmptyIdxSafeArg(a0) && isEmptyIdxSafeArg(a1)) {
          return { state, value: wrapConcStr('', null, null, 'substring') };
        }
        const numValsOf = (arg) => {
          if (!arg || (arg.kind === D.V.CONCRETE && arg.value === undefined)) return [undefined];
          if (arg.kind === D.V.CONCRETE && typeof arg.value === 'number') return [arg.value];
          if (arg.kind === D.V.ONE_OF && arg.typeName === 'number' &&
              Array.isArray(arg.values) && arg.values.length > 0 &&
              arg.values.every(x => typeof x === 'number')) {
            return arg.values;
          }
          return null;
        };
        const s0Vals = numValsOf(a0);
        const s1Vals = numValsOf(a1);
        if (s0Vals && s1Vals) {
          if (s0Vals.length === 1 && s1Vals.length === 1) {
            const s0 = s0Vals[0];
            const s1 = s1Vals[0];
            const resStr = s1 !== undefined ? tv.value[m](s0, s1) : (s0 !== undefined ? tv.value[m](s0) : tv.value[m]());
            return { state, value: wrapConcStr(resStr, null, null, 'substring') };
          }
          const outVals = [];
          const seenStr = new Set();
          for (let i0 = 0; i0 < s0Vals.length; i0++) {
            const s0 = s0Vals[i0];
            for (let i1 = 0; i1 < s1Vals.length; i1++) {
              const s1 = s1Vals[i1];
              const resStr = s1 !== undefined ? tv.value[m](s0, s1) : (s0 !== undefined ? tv.value[m](s0) : tv.value[m]());
              if (!seenStr.has(resStr)) {
                seenStr.add(resStr);
                outVals.push(wrapConcStr(resStr, null, null, 'substring'));
              }
            }
          }
          if (outVals.length > 0) {
            return { state, value: D.joinMany(outVals, ctx.typeDB) };
          }
        }
      }
      if (m === 'charAt' || m === 'charCodeAt' || m === 'codePointAt') {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        if (isNumericCoercionThrow(a0)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (tv.value === '' && isEmptyIdxSafeArg(a0)) {
          if (m === 'charAt') return { state, value: wrapConcStr('', null, null, 'substring') };
          if (m === 'charCodeAt') return { state, value: D.concrete(NaN, 'number', loc) };
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (!a0 || (a0.kind === D.V.CONCRETE && (a0.value === undefined || typeof a0.value === 'number'))) {
          const idx = a0 && typeof a0.value === 'number' ? a0.value : 0;
          const res = tv.value[m](idx);
          if (m === 'charAt') return { state, value: wrapConcStr(res, null, null, 'substring') };
          return { state, value: D.concrete(res, res === undefined ? undefined : 'number', loc) };
        }
      }
      if (m === 'includes' || m === 'startsWith' || m === 'endsWith' ||
          m === 'indexOf' || m === 'lastIndexOf') {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const a1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        const ok0 = a0 && a0.kind === D.V.CONCRETE && typeof a0.value === 'string';
        const ok1 = !a1 || (a1.kind === D.V.CONCRETE && (a1.value === undefined || typeof a1.value === 'number'));
        if (ok0 && ok1) {
          const pos = a1 && typeof a1.value === 'number' ? a1.value : undefined;
          const res = pos !== undefined ? tv.value[m](a0.value, pos) : tv.value[m](a0.value);
          return { state, value: D.concrete(res, typeof res === 'boolean' ? 'boolean' : 'number', loc) };
        }
      }
      if (m === 'concat') {
        let allConc = true;
        let acc = tv.value;
        let extraLabels = null;
        const extraIds = [];
        for (const a of effectiveArgs) {
          const u = unwrapPromiseValue(a);
          const cs = concreteToString(u);
          if (!cs) { allConc = false; break; }
          if (cs.threw) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          acc += cs.str;
          if (u.labels && u.labels.size > 0) {
            extraLabels = extraLabels ? mergeLabelSets(extraLabels, u.labels) : u.labels;
          }
          if (u.assumptionIds) for (const id of u.assumptionIds) extraIds.push(id);
        }
        if (allConc) {
          return { state, value: wrapConcStr(acc, extraLabels, extraIds, null) };
        }
      }
      if (m === 'at') {
        const idxArg = unwrapPromiseValue(effectiveArgs[0]);
        if (isNumericCoercionThrow(idxArg)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (tv.value === '' && isEmptyIdxSafeArg(idxArg)) {
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        const idx = (idxArg && idxArg.kind === D.V.CONCRETE && typeof idxArg.value === 'number')
          ? (Number.isNaN(idxArg.value) ? 0 : Math.trunc(idxArg.value))
          : ((effectiveArgs.length === 0 || (idxArg && idxArg.kind === D.V.CONCRETE && idxArg.value === undefined)) ? 0 : null);
        if (idx !== null) {
          const realIdx = idx < 0 ? tv.value.length + idx : idx;
          if (realIdx < 0 || realIdx >= tv.value.length) {
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          let ch = D.concrete(tv.value[realIdx], 'string', loc, tv.labels);
          if (tv.assumptionIds) ch = D.withAssumptionIds(ch, tv.assumptionIds);
          if (tv.sanitizedFor) ch = D.withSanitizedFor(ch, TF.propagate('substring', tv.sanitizedFor));
          return { state, value: ch };
        }
      }
      if (m === 'padStart' || m === 'padEnd') {
        const lenArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const padArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        if (isNumericCoercionThrow(lenArg)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const lenIsNoOp = !lenArg || (lenArg.kind === D.V.CONCRETE && (
          lenArg.value === undefined || lenArg.value === null || lenArg.value === false || lenArg.value === '' ||
          (typeof lenArg.value === 'number' && (Number.isNaN(lenArg.value) || Math.trunc(lenArg.value) <= tv.value.length))
        ));
        if (lenIsNoOp) {
          return { state, value: tv };
        }
        const padIsEmpty = !!(padArg && padArg.kind === D.V.CONCRETE && padArg.value === '');
        if (padIsEmpty && isCoercionFreeNumericArg(lenArg)) {
          return { state, value: tv };
        }
        if (lenArg && lenArg.kind === D.V.CONCRETE && typeof lenArg.value === 'number' &&
            Number.isFinite(lenArg.value) && lenArg.value >= 0 &&
            withinFoldLimit(ctx, loc, lenArg.value)) {
          let padStr = ' ';
          let padFoldable = true;
          if (padArg && !(padArg.kind === D.V.CONCRETE && padArg.value === undefined)) {
            const ps = concreteToString(padArg);
            if (!ps) padFoldable = false;
            else if (ps.threw) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            else padStr = ps.str;
          }
          if (padFoldable) {
            const padded = m === 'padStart'
              ? tv.value.padStart(lenArg.value, padStr)
              : tv.value.padEnd(lenArg.value, padStr);
            const labels = (padArg && padded !== tv.value) ? D.unionLabels(tv, padArg) : tv.labels;
            let out = D.concrete(padded, 'string', loc, labels);
            if (tv.assumptionIds) out = D.withAssumptionIds(out, tv.assumptionIds);
            return { state, value: out };
          }
        }
      }
      if (m === 'repeat') {
        const cntArg = unwrapPromiseValue(effectiveArgs[0]);
        if (cntArg && cntArg.kind === D.V.CONCRETE && typeof cntArg.value === 'number' &&
            Number.isFinite(cntArg.value) && cntArg.value >= 0 &&
            withinFoldLimit(ctx, loc, Math.trunc(cntArg.value) * tv.value.length)) {
          const cnt = Math.trunc(cntArg.value);
          let out = D.concrete(tv.value.repeat(cnt), 'string', loc, tv.labels);
          if (tv.assumptionIds) out = D.withAssumptionIds(out, tv.assumptionIds);
          if (tv.sanitizedFor) out = D.withSanitizedFor(out, TF.propagate(cnt === 1 ? 'identity' : 'repeat', tv.sanitizedFor));
          return { state, value: out };
        }
      }
    }

    // --- 8a0. Empty-result & no-op folding on non-concrete String receivers ---
    // Operations whose concrete arguments mathematically guarantee `""`
    // regardless of the receiver string carry zero attacker bytes, and
    // no-op `padStart`/`padEnd` calls never incorporate `padArg`.
    if (tv.kind !== D.V.CONCRETE &&
        (tv.typeName === 'String' || tv.kind === D.V.STR_PATTERN || tv.kind === D.V.ONE_OF)) {
      const emptyStr = () => D.withFormula(D.concrete('', 'string', loc), SMT.mkConst(''));
      if (m === 'padStart' || m === 'padEnd') {
        const lenArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const padArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        if (isNumericCoercionThrow(lenArg)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const lenIsZeroOrLess = !lenArg || (lenArg.kind === D.V.CONCRETE && (
          lenArg.value === undefined || lenArg.value === null || lenArg.value === false || lenArg.value === '' ||
          (typeof lenArg.value === 'number' && (Number.isNaN(lenArg.value) || Math.trunc(lenArg.value) <= 0))
        ));
        if (lenIsZeroOrLess) {
          return { state, value: tv };
        }
        const padIsEmpty = !!(padArg && padArg.kind === D.V.CONCRETE && padArg.value === '');
        if (padIsEmpty && isCoercionFreeNumericArg(lenArg)) {
          return { state, value: tv };
        }
      } else if (m === 'repeat') {
        if (effectiveArgs.length === 0) return { state, value: emptyStr() };
        const cntArg = unwrapPromiseValue(effectiveArgs[0]);
        if (isNumericCoercionThrow(cntArg)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (cntArg && cntArg.kind === D.V.CONCRETE) {
          if (cntArg.value === undefined || cntArg.value === null || cntArg.value === false || cntArg.value === '') {
            return { state, value: emptyStr() };
          }
          if (typeof cntArg.value === 'number' && (Number.isNaN(cntArg.value) || Math.trunc(cntArg.value) === 0)) {
            return { state, value: emptyStr() };
          }
        }
      } else if (m === 'slice' && effectiveArgs.length >= 2) {
        const a0 = unwrapPromiseValue(effectiveArgs[0]);
        const a1 = unwrapPromiseValue(effectiveArgs[1]);
        if (isNumericCoercionThrow(a0) || isNumericCoercionThrow(a1)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (isCoercionFreeNumericArg(a0) &&
            a1 && a1.kind === D.V.CONCRETE && typeof a1.value === 'number' &&
            (Number.isNaN(a1.value) || Math.trunc(a1.value) === 0)) {
          return { state, value: emptyStr() };
        }
        if (a0 && a1 && a0.kind === D.V.CONCRETE && a1.kind === D.V.CONCRETE &&
            typeof a0.value === 'number' && typeof a1.value === 'number' &&
            Number.isFinite(a0.value) && Number.isFinite(a1.value)) {
          const ts = Math.trunc(a0.value);
          const te = Math.trunc(a1.value);
          if ((ts >= 0 && te >= 0 && ts >= te) || (ts < 0 && te < 0 && ts >= te)) {
            return { state, value: emptyStr() };
          }
        }
      } else if (m === 'substring' && effectiveArgs.length >= 2) {
        const a0 = unwrapPromiseValue(effectiveArgs[0]);
        const a1 = unwrapPromiseValue(effectiveArgs[1]);
        if (isNumericCoercionThrow(a0) || isNumericCoercionThrow(a1)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (a0 && a1 && a0.kind === D.V.CONCRETE && a1.kind === D.V.CONCRETE &&
            typeof a0.value === 'number' && typeof a1.value === 'number') {
          const na = Number.isNaN(a0.value) ? 0 : Math.max(0, Math.trunc(a0.value));
          const nb = Number.isNaN(a1.value) ? 0 : Math.max(0, Math.trunc(a1.value));
          if (na === nb) return { state, value: emptyStr() };
        }
      } else if (m === 'substr' && effectiveArgs.length >= 2) {
        const a0 = unwrapPromiseValue(effectiveArgs[0]);
        const a1 = unwrapPromiseValue(effectiveArgs[1]);
        if (isNumericCoercionThrow(a0) || isNumericCoercionThrow(a1)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (isCoercionFreeNumericArg(a0) &&
            a1 && a1.kind === D.V.CONCRETE && typeof a1.value === 'number' &&
            (Number.isNaN(a1.value) || Math.trunc(a1.value) <= 0)) {
          return { state, value: emptyStr() };
        }
      }
      // Non-concrete `slice` / `substring`: propagate `execMatchPrefix`
      // (`s.slice(m.index)` starts with the match's mandatory literal prefix),
      // `sliceExcl` (`x.slice(p, -q)` recovers guarded key exclusions), and
      // guaranteed non-overlapping `strPattern` prefix/suffix slices.
      if ((m === 'slice' || m === 'substring') && tv.kind === D.V.OPAQUE &&
          (tv.typeName === 'String' || tv.typeName === 'string' || tv.strPattern)) {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const a1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        const a1Undef = !a1 || (a1.kind === D.V.CONCRETE && a1.value === undefined);
        const SPECIAL_SL = ['__proto__', 'constructor', 'prototype'];
        const buildSliceOpaque = (nextSp, extraKeyExcl, formulaOpt) => {
          let outV = D.opaque(tv.assumptionIds ? tv.assumptionIds.slice() : [], 'String', loc, tv.labels);
          if (formulaOpt) outV = D.withFormula(outV, formulaOpt);
          let san = tv.sanitizedFor ? TF.propagate('substring', tv.sanitizedFor) : null;
          if (extraKeyExcl && extraKeyExcl.length > 0) {
            const s = san ? new Set(san) : new Set();
            for (let ki = 0; ki < extraKeyExcl.length; ki++) s.add(extraKeyExcl[ki]);
            san = D.freezeSet(s);
          }
          if (san && san.size > 0) outV = D.withSanitizedFor(outV, san);
          if (nextSp && (nextSp.prefix || nextSp.suffix ||
              nextSp.maxLength !== undefined || nextSp.exactLength !== undefined)) {
            outV = Object.freeze(Object.assign({}, outV, { strPattern: Object.freeze(nextSp) }));
          }
          return outV;
        };
        if (a1Undef && a0 && a0.execMatchPrefix && a0.execMatchPrefix.prefix &&
            a0.execMatchPrefix.subjectVal === tv &&
            instr && instr.thisArg != null && instr.thisArg === a0.execMatchPrefix.subjectReg) {
          const pre = a0.execMatchPrefix.prefix;
          const suf = (tv.strPattern && tv.strPattern.suffix) || '';
          const extraExcl = [];
          for (let si = 0; si < SPECIAL_SL.length; si++) {
            if (!SPECIAL_SL[si].startsWith(pre)) extraExcl.push('!' + SPECIAL_SL[si]);
          }
          return { state, value: buildSliceOpaque({ prefix: pre, suffix: suf }, extraExcl, null) };
        }
        // ECMA-262 §22.1.3.22: `s.slice(-k)` (with omitted/undefined end and
        // finite integer `k >= 1`) returns at most `k` code units, and `s.slice(a, b)`
        // (with finite `0 <= a <= b`) returns at most `b - a` code units.
        if (m === 'slice' && a1Undef && a0 && a0.kind === D.V.CONCRETE &&
            typeof a0.value === 'number' && Number.isInteger(a0.value) && a0.value < 0) {
          const maxLen = -a0.value;
          const prevMax = tv.strPattern
            ? (typeof tv.strPattern.exactLength === 'number' ? tv.strPattern.exactLength
              : (typeof tv.strPattern.maxLength === 'number' ? tv.strPattern.maxLength : null))
            : null;
          const effMax = prevMax !== null ? Math.min(prevMax, maxLen) : maxLen;
          const extraExcl = [];
          for (let si = 0; si < SPECIAL_SL.length; si++) {
            if (effMax < SPECIAL_SL[si].length) extraExcl.push('!' + SPECIAL_SL[si]);
          }
          return {
            state,
            value: buildSliceOpaque({ prefix: '', suffix: '', maxLength: effMax }, extraExcl, null),
          };
        }
        // `s.slice(0, m.index)` / `s.substring(0, m.index)` for a stateless,
        // anchor-free, lookahead-free regex `re` provably does not match `re`
        // (ECMA-262 §22.2.5.2.2: `m.index` is the least match index in `s`).
        if (a0 && a0.kind === D.V.CONCRETE && a0.value === 0 &&
            a1 && a1.execMatchPrefix && a1.execMatchPrefix.noMatchRe &&
            a1.execMatchPrefix.subjectVal === tv &&
            instr && instr.thisArg != null && instr.thisArg === a1.execMatchPrefix.subjectReg) {
          const outNm = buildSliceOpaque(
            (tv.strPattern && tv.strPattern.prefix) ? { prefix: '', suffix: '' } : null,
            null,
            null
          );
          return {
            state,
            value: Object.freeze(Object.assign({}, outNm, { notMatchRe: a1.execMatchPrefix.noMatchRe })),
          };
        }
        if (m === 'slice' && a0 && a1 &&
            a0.kind === D.V.CONCRETE && typeof a0.value === 'number' && Number.isInteger(a0.value) && a0.value >= 0 &&
            a1.kind === D.V.CONCRETE && typeof a1.value === 'number' && Number.isInteger(a1.value) && a1.value < 0) {
          const p = a0.value;
          const q = -a1.value;
          let nextSp = null;
          const extraExcl = [];
          if (tv.sliceExcl && tv.sliceExcl.p === p && tv.sliceExcl.q === q && tv.sliceExcl.keys) {
            for (const k of tv.sliceExcl.keys) extraExcl.push('!' + k);
          }
          if (tv.strPattern) {
            const pre = tv.strPattern.prefix || '';
            const suf = tv.strPattern.suffix || '';
            const lim = Math.min(pre.length, suf.length);
            let ov = 0;
            for (let k = lim; k > 0; k--) {
              if (pre.endsWith(suf.slice(0, k))) { ov = k; break; }
            }
            const minLen = pre.length + suf.length - ov;
            const nPre = (pre.length > p && minLen >= pre.length + q) ? pre.slice(p) : '';
            const nSuf = (suf.length > q && minLen >= p + suf.length) ? suf.slice(0, suf.length - q) : '';
            if (nPre || nSuf) {
              nextSp = { prefix: nPre, suffix: nSuf };
              for (let si = 0; si < SPECIAL_SL.length; si++) {
                const sk = SPECIAL_SL[si];
                if ((nPre && !sk.startsWith(nPre)) || (nSuf && !sk.endsWith(nSuf))) {
                  if (extraExcl.indexOf('!' + sk) === -1) extraExcl.push('!' + sk);
                }
              }
            }
            if (tv.notMatchRe && typeof tv.notMatchRe.source === 'string' &&
                pre.length >= p && suf.length >= q) {
              const parsedNm = RX.parseRegex(tv.notMatchRe.source, tv.notMatchRe.flags || '');
              if (parsedNm && parsedNm.ok && parsedNm.ast) {
                const head = pre.slice(0, p);
                const tail = suf.slice(suf.length - q);
                for (let si = 0; si < SPECIAL_SL.length; si++) {
                  const sk = SPECIAL_SL[si];
                  if (extraExcl.indexOf('!' + sk) !== -1) continue;
                  const cand = head + sk + tail;
                  const bm = RX.createBoundedMatcher(parsedNm, cand, 2000);
                  if (bm && bm.ok && bm.matcher && bm.matcher.exec(cand) !== null) {
                    extraExcl.push('!' + sk);
                  }
                }
              }
            }
          }
          if (nextSp || extraExcl.length > 0) {
            let sliceF = null;
            if (tv.formula) {
              const lenF = SMT.mkLength(tv.formula);
              if (lenF && !lenF.incompatible) {
                const startF = SMT.mkConst(p);
                const endF = SMT.mkArith('-', lenF, SMT.mkConst(q));
                sliceF = SMT.mkSubstr(tv.formula, startF, SMT.mkArith('-', endF, startF));
              }
            }
            return { state, value: buildSliceOpaque(nextSp, extraExcl, sliceF) };
          }
        }
        // ECMA-262 §22.1.3.22 / §22.1.3.25: when both endpoints lie inside the
        // known literal prefix `tv.strPattern.prefix`, the slice is exact.
        if (tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix.length > 0 &&
            a1 && a1.kind === D.V.CONCRETE && typeof a1.value === 'number') {
          const pre = tv.strPattern.prefix;
          const a0Undef = !a0 || (a0.kind === D.V.CONCRETE && a0.value === undefined);
          if (a0Undef || (a0 && a0.kind === D.V.CONCRETE && typeof a0.value === 'number')) {
            const raw0 = a0Undef ? 0 : a0.value;
            const raw1 = a1.value;
            const s0 = Number.isNaN(raw0) ? 0 : Math.trunc(raw0);
            const s1 = Number.isNaN(raw1) ? 0 : Math.trunc(raw1);
            let resStr = null;
            if (m === 'slice') {
              if (Number.isFinite(s0) && Number.isFinite(s1) &&
                  s0 >= 0 && s1 >= 0 && s0 <= pre.length && s1 <= pre.length) {
                resStr = pre.slice(s0, s1);
              }
            } else {
              const na = s0 < 0 ? 0 : s0;
              const nb = s1 < 0 ? 0 : s1;
              if (Number.isFinite(na) && Number.isFinite(nb) &&
                  na <= pre.length && nb <= pre.length) {
                resStr = pre.substring(na, nb);
              }
            }
            if (resStr !== null) {
              let out = D.concrete(resStr, 'string', loc, tv.labels);
              if (tv.assumptionIds && tv.assumptionIds.length > 0) out = D.withAssumptionIds(out, tv.assumptionIds);
              if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) {
                out = D.withSanitizedFor(out, TF.propagate('substring', tv.sanitizedFor));
              }
              return { state, value: D.withFormula(out, SMT.mkConst(resStr)) };
            }
          }
        }
        // ECMA-262 §22.1.3.22 / §22.1.3.25: `s.slice(s0, end)` / `s.substring(s0, end)`
        // where `0 <= s0 < pre.length` and every possible `end` satisfies `end >= pre.length`
        // (e.g. `c = s.indexOf('#'); if (c > -1) s = s.substring(0, c)` when `'#'` is absent
        // from `pre`) preserves `pre.slice(s0)` as the result's static prefix.
        if (tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix.length > 0 &&
            a1 && a1.kind === D.V.INTERVAL && typeof a1.lo === 'number' && a1.lo >= tv.strPattern.prefix.length) {
          const pre = tv.strPattern.prefix;
          const a0Undef = !a0 || (a0.kind === D.V.CONCRETE && a0.value === undefined);
          if (a0Undef || (a0 && a0.kind === D.V.CONCRETE && typeof a0.value === 'number')) {
            const raw0 = a0Undef ? 0 : a0.value;
            const s0 = Number.isNaN(raw0) ? 0 : Math.trunc(raw0);
            const eff0 = (m === 'substring' && s0 < 0) ? 0 : s0;
            if (Number.isFinite(eff0) && eff0 >= 0 && eff0 < pre.length) {
              let out = buildSliceOpaque({ prefix: pre.slice(eff0), suffix: '' }, null, null);
              if (a1.labels && a1.labels.size > 0) {
                out = D.withLabels(out, mergeLabelSets(out.labels, a1.labels));
              }
              return { state, value: out };
            }
          }
        }
        // ECMA-262 §22.1.3.22 / §22.1.3.25: `s.slice(s0)` / `s.substring(s0)`
        // with omitted/undefined `end` and concrete non-negative `s0` shifts
        // `strPattern.prefix` left by `s0` and preserves `strPattern.suffix`
        // whenever `s0 <= prefix.length - overlap(prefix, suffix)`.
        if (a1Undef && tv.strPattern && a0 && a0.kind === D.V.CONCRETE &&
            typeof a0.value === 'number') {
          const pre = tv.strPattern.prefix || '';
          const suf = tv.strPattern.suffix || '';
          const raw0 = a0.value;
          const s0 = Number.isNaN(raw0) ? 0 : Math.trunc(raw0);
          const eff0 = (m === 'substring' && s0 < 0) ? 0 : s0;
          if (Number.isFinite(eff0) && eff0 >= 0 && (pre.length > 0 || suf.length > 0)) {
            const lim = Math.min(pre.length, suf.length);
            let ov = 0;
            for (let k = lim; k > 0; k--) {
              if (pre.endsWith(suf.slice(0, k))) { ov = k; break; }
            }
            const nPre = eff0 < pre.length ? pre.slice(eff0) : '';
            const nSuf = (suf.length > 0 && eff0 <= pre.length - ov) ? suf : '';
            if (nPre || nSuf) {
              const extraExcl = [];
              for (let si = 0; si < SPECIAL_SL.length; si++) {
                const sk = SPECIAL_SL[si];
                if ((nPre && !sk.startsWith(nPre)) || (nSuf && !sk.endsWith(nSuf))) {
                  extraExcl.push('!' + sk);
                }
              }
              let sliceF = null;
              if (tv.formula) {
                const lenF = SMT.mkLength(tv.formula);
                if (lenF && !lenF.incompatible) {
                  const startF = SMT.mkConst(eff0);
                  sliceF = SMT.mkSubstr(tv.formula, startF, SMT.mkArith('-', lenF, startF));
                }
              }
              return { state, value: buildSliceOpaque({ prefix: nPre, suffix: nSuf }, extraExcl, sliceF) };
            }
          }
        }
      }
      if (m === 'substr' && tv.kind === D.V.OPAQUE &&
          tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix.length > 0) {
        const pre = tv.strPattern.prefix;
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const a1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        const a0Undef = !a0 || (a0.kind === D.V.CONCRETE && a0.value === undefined);
        if ((a0Undef || (a0 && a0.kind === D.V.CONCRETE && typeof a0.value === 'number')) &&
            a1 && a1.kind === D.V.CONCRETE && typeof a1.value === 'number') {
          const raw0 = a0Undef ? 0 : a0.value;
          const s0 = Number.isNaN(raw0) ? 0 : Math.trunc(raw0);
          const len = Number.isNaN(a1.value) ? 0 : Math.trunc(a1.value);
          if (Number.isFinite(s0) && Number.isFinite(len) &&
              s0 >= 0 && len >= 0 && s0 + len <= pre.length) {
            const resStr = pre.substr(s0, len);
            let out = D.concrete(resStr, 'string', loc, tv.labels);
            if (tv.assumptionIds && tv.assumptionIds.length > 0) out = D.withAssumptionIds(out, tv.assumptionIds);
            if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) {
              out = D.withSanitizedFor(out, TF.propagate('substring', tv.sanitizedFor));
            }
            return { state, value: D.withFormula(out, SMT.mkConst(resStr)) };
          }
        }
      }
      if ((m === 'charAt' || m === 'charCodeAt' || m === 'codePointAt') && tv.kind === D.V.OPAQUE &&
          tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix.length > 0) {
        const pre = tv.strPattern.prefix;
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        if (isNumericCoercionThrow(a0)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const a0Undef = !a0 || (a0.kind === D.V.CONCRETE && a0.value === undefined);
        if (a0Undef || (a0 && a0.kind === D.V.CONCRETE && typeof a0.value === 'number')) {
          const raw0 = a0Undef ? 0 : a0.value;
          const idx = Number.isNaN(raw0) ? 0 : Math.trunc(raw0);
          if (Number.isFinite(idx) && idx >= 0 && idx < pre.length) {
            if (m === 'charAt') {
              const ch = pre.charAt(idx);
              let out = D.concrete(ch, 'string', loc, tv.labels);
              if (tv.assumptionIds && tv.assumptionIds.length > 0) out = D.withAssumptionIds(out, tv.assumptionIds);
              if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) {
                out = D.withSanitizedFor(out, TF.propagate('substring', tv.sanitizedFor));
              }
              return { state, value: D.withFormula(out, SMT.mkConst(ch)) };
            }
            if (m === 'charCodeAt') {
              const code = pre.charCodeAt(idx);
              return { state, value: D.withFormula(D.concrete(code, 'number', loc), SMT.mkConst(code)) };
            }
            const cu = pre.charCodeAt(idx);
            if (idx + 1 < pre.length || cu < 0xD800 || cu > 0xDBFF) {
              const cp = pre.codePointAt(idx);
              return { state, value: D.withFormula(D.concrete(cp, 'number', loc), SMT.mkConst(cp)) };
            }
          }
        }
      }
    }

    // --- 8a. String.prototype.at on non-concrete string/index: may be OOB (undefined) ---
    if (m === 'at' && (tv.typeName === 'String' || (tv.kind === D.V.CONCRETE && typeof tv.value === 'string'))) {
      let charVal = D.opaque(tv.assumptionIds ? tv.assumptionIds.slice() : [], 'String', loc, tv.labels);
      if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) {
        charVal = D.withSanitizedFor(charVal, TF.propagate('substring', tv.sanitizedFor));
      }
      charVal = Object.freeze(Object.assign({}, charVal, {
        strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
      }));
      return { state, value: D.disjunct([charVal, D.concrete(undefined, 'undefined', loc)], loc) };
    }

    // --- 8b. String.prototype.concat with a non-concrete operand: the
    //     result (labels, formula, sanitizer facts) is exactly that of the
    //     `+` chain, so it goes through the one string-building path.
    if (m === 'concat' && (tv.typeName === 'String' || (tv.kind === D.V.CONCRETE && typeof tv.value === 'string'))) {
      let acc = tv;
      let ok = true;
      for (const a of effectiveArgs) {
        const u = unwrapPromiseValue(a);
        if (isSymbolValue(u)) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        if (!u || u.kind === D.V.BOTTOM) { ok = false; break; }
        let rhs = u;
        if (u.kind === D.V.DISJUNCT) {
          const vs = D.disjunctVariants(u);
          if (vs.length === 0 || vs.some(v =>
            !v || v.kind === D.V.BOTTOM || v.kind === D.V.OBJECT ||
            v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD ||
            isSymbolValue(v) || (v.kind === D.V.CONCRETE && v.value && typeof v.value === 'object')
          )) {
            ok = false;
            break;
          }
        } else if (u.kind === D.V.OBJECT || u.kind === D.V.CLOSURE || u.kind === D.V.BOUND_METHOD) {
          ok = false;
          break;
        } else if (u.kind === D.V.CONCRETE && u.value && typeof u.value === 'object') {
          const cs = concreteToString(u);
          if (!cs) { ok = false; break; }
          rhs = D.concrete(cs.str, 'string', loc, u.labels);
        }
        acc = computeBinOp('+', acc, rhs, loc, ctx.typeDB, ctx);
      }
      if (ok) return { state, value: acc };
    }

    // --- 9. String.prototype.split(sep, limit?) ---
    if (m === 'split' && (
        (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
        (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) && tv.values.length > 0) ||
        tv.typeName === 'String')) {
      const sepArg = unwrapPromiseValue(effectiveArgs[0]);
      const limArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      if (isNumericCoercionThrow(limArg)) {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      if (limArg && limArg.kind === D.V.CONCRETE && typeof limArg.value === 'number' &&
          (limArg.value >>> 0) === 0) {
        // ECMA-262 §22.1.3.23 Step 5: ToString(separator) runs before returning [] when lim === 0.
        if (sepArg && !(sepArg.kind === D.V.CONCRETE && sepArg.value === undefined)) {
          const sc = coerceStringArgForNoOp(ctx, state, instr, sepArg, loc);
          const finishSplitZero = (scRes) => {
            if (scRes.threw) return { state: scRes.state, threw: true, thrownValue: scRes.thrownValue };
            const res = allocArrayFromValues(ctx, scRes.state, instr, 'sp0', [], 0, loc);
            return { state: res.state, value: res.ref };
          };
          return (sc && typeof sc.then === 'function') ? sc.then(finishSplitZero) : finishSplitZero(sc);
        }
        const res = allocArrayFromValues(ctx, state, instr, 'sp0', [], 0, loc);
        return { state: res.state, value: res.ref };
      }
      const sepReValue = regexValueOf(sepArg, state);
      const sepRe = (sepReValue && tv.kind === D.V.CONCRETE && typeof tv.value === 'string')
        ? nativeRegexFor(ctx, sepReValue, tv.value, loc)
        : null;
      if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string' &&
          ((sepArg && sepArg.kind === D.V.CONCRETE && typeof sepArg.value === 'string') || sepRe) &&
          (!limArg || (limArg.kind === D.V.CONCRETE && (limArg.value === undefined || typeof limArg.value === 'number')))) {
        const lim = (limArg && typeof limArg.value === 'number') ? (limArg.value >>> 0) : undefined;
        const realSep = sepRe || sepArg.value;
        const parts = lim !== undefined ? tv.value.split(realSep, lim) : tv.value.split(realSep);
        const elems = parts.map(p => {
          if (p === undefined) return D.concrete(undefined, undefined, loc);
          let cv = D.concrete(p, 'string', loc, tv.labels);
          if (tv.assumptionIds && tv.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, tv.assumptionIds);
          if (tv.sanitizedFor) cv = D.withSanitizedFor(cv, TF.propagate('substring', tv.sanitizedFor));
          return cv;
        });
        const res = allocArrayFromValues(ctx, state, instr, 'spl', elems, elems.length, loc);
        state = res.state;
        if (!sepRe && sepArg && sepArg.kind === D.V.CONCRETE &&
            typeof sepArg.value === 'string' && sepArg.value.length > 0 && lim === undefined) {
          const sc = D.overlayGet(state.heap, res.ref.objId);
          if (sc) {
            state = replaceHeapCell(state, res.ref.objId, D.cellPatchMaps(sc, {
              meta: { splitSource: tv, splitSep: sepArg },
            }), false);
          }
        }
        return { state, value: res.ref };
      }
      if (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) && tv.values.length > 0 &&
          sepArg && sepArg.kind === D.V.CONCRETE && typeof sepArg.value === 'string' &&
          (!limArg || (limArg.kind === D.V.CONCRETE && (limArg.value === undefined || typeof limArg.value === 'number')))) {
        const lim = (limArg && typeof limArg.value === 'number') ? (limArg.value >>> 0) : undefined;
        const realSep = sepArg.value;
        let allStrings = true;
        let minLen = Infinity;
        let maxLen = 0;
        const lenSet = new Set();
        const perIndex = [];
        for (let vi = 0; vi < tv.values.length; vi++) {
          const sv = tv.values[vi];
          if (typeof sv !== 'string') { allStrings = false; break; }
          const parts = lim !== undefined ? sv.split(realSep, lim) : sv.split(realSep);
          if (parts.length < minLen) minLen = parts.length;
          if (parts.length > maxLen) maxLen = parts.length;
          lenSet.add(parts.length);
          for (let pi = 0; pi < parts.length; pi++) {
            let cv = D.concrete(parts[pi], 'string', loc, tv.labels);
            if (tv.assumptionIds && tv.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, tv.assumptionIds);
            if (tv.sanitizedFor) cv = D.withSanitizedFor(cv, TF.propagate('substring', tv.sanitizedFor));
            perIndex[pi] = perIndex[pi] ? D.join(perIndex[pi], cv, ctx.typeDB) : cv;
          }
        }
        if (allStrings) {
          const lens = Array.from(lenSet);
          const exactLen = lens.length === 1 ? lens[0] : null;
          const res = allocArrayFromValues(ctx, state, instr, 'spl', perIndex, exactLen, loc);
          state = res.state;
          const sc = D.overlayGet(state.heap, res.ref.objId);
          if (sc) {
            let nextCell = sc;
            if (exactLen === null) {
              const nf = Object.assign(Object.create(null), sc.fields);
              nf.length = D.oneOf(lens, 'number', loc);
              const ma = new Set();
              for (let pi = minLen; pi < maxLen; pi++) ma.add(String(pi));
              const cellObj = Object.assign({}, sc, { fields: Object.freeze(nf) });
              if (ma.size > 0) cellObj.maybeAbsentFields = D.freezeSet(ma);
              else delete cellObj.maybeAbsentFields;
              if (cellObj.meta) {
                const nm = Object.assign(Object.create(null), cellObj.meta);
                delete nm.widened;
                delete nm.any;
                if (Object.keys(nm).length > 0) cellObj.meta = Object.freeze(nm);
                else delete cellObj.meta;
              }
              nextCell = Object.freeze(cellObj);
            }
            if (realSep.length > 0 && lim === undefined) {
              nextCell = D.cellPatchMaps(nextCell, { meta: { splitSource: tv, splitSep: sepArg } });
            }
            if (nextCell !== sc) {
              state = replaceHeapCell(state, res.ref.objId, nextCell, false);
            }
          }
          return { state, value: res.ref };
        }
      }
      const joinedMeta = (ctx && ctx.caches.joinedSplitMeta && sepArg &&
        sepArg.kind === D.V.CONCRETE && typeof sepArg.value === 'string' &&
        sepArg.value.length > 0 && (!limArg || (limArg.kind === D.V.CONCRETE && limArg.value === undefined)))
        ? ctx.caches.joinedSplitMeta.get(tv)
        : null;
      const joinedElemSan = (joinedMeta && joinedMeta.sep === sepArg.value &&
        joinedMeta.elem && joinedMeta.elem.sanitizedFor && joinedMeta.elem.sanitizedFor.size > 0)
        ? joinedMeta.elem.sanitizedFor
        : null;
      const tvMaxLen = tv.strPattern
        ? (typeof tv.strPattern.exactLength === 'number' ? tv.strPattern.exactLength
          : (typeof tv.strPattern.maxLength === 'number' ? tv.strPattern.maxLength : null))
        : null;
      const limUndef = !limArg || (limArg.kind === D.V.CONCRETE && limArg.value === undefined);
      const limPosInt = (!limUndef && limArg.kind === D.V.CONCRETE && typeof limArg.value === 'number' && (limArg.value >>> 0) >= 1)
        ? (limArg.value >>> 0) : null;
      const sepNonEmpty = !!(sepArg && sepArg.kind === D.V.CONCRETE && typeof sepArg.value === 'string' && sepArg.value.length > 0);
      const splitMaxPieces = (sepNonEmpty && tvMaxLen !== null && (limUndef || limPosInt !== null))
        ? Math.min(Math.floor(tvMaxLen / sepArg.value.length) + 1, limPosInt !== null ? limPosInt : Infinity)
        : null;
      const addShortKeyExcl = (san) => {
        if (tvMaxLen === null || tvMaxLen >= 11) return san;
        const s = san ? new Set(san) : new Set();
        if (tvMaxLen < 9) { s.add('!__proto__'); s.add('!prototype'); }
        if (tvMaxLen < 11) s.add('!constructor');
        return D.freezeSet(s);
      };
      // ECMA-262 §22.1.3.23: when concrete non-empty separator provably cannot
      // occur anywhere in `tv` (e.g. `tv.length < sep.length`, or
      // `"k=" + encodeURIComponent(x)` split on `'&'`) and `limit` is omitted
      // or >= 1, `split` returns the exact 1-element array `[tv]`.
      if (sepNonEmpty && (limUndef || limPosInt !== null) &&
          ((tvMaxLen !== null && tvMaxLen < sepArg.value.length) ||
           (tv.formula && astCannotContainSubstr(SMT.astOf(tv.formula), sepArg.value)))) {
        const res = allocArrayFromValues(ctx, state, instr, 'spl', [tv], 1, loc);
        state = res.state;
        if (limUndef) {
          const sc = D.overlayGet(state.heap, res.ref.objId);
          if (sc) {
            state = replaceHeapCell(state, res.ref.objId, D.cellPatchMaps(sc, {
              meta: { splitSource: tv, splitSep: sepArg },
            }), false);
          }
        }
        return { state, value: res.ref };
      }
      if (sepNonEmpty && tv.formula && tv.formula.expr &&
          tv.labels && tv.labels.size > 0) {
        const splitRootName = '__split_' + instr._id;
        const firstLabel = Array.from(tv.labels)[0] || 'url';
        ctx.symbols.table[splitRootName] = {
          name: splitRootName,
          label: firstLabel,
          delivery: null,
          splitRoot: true,
          splitSep: sepArg.value,
          splitSourceExpr: tv.formula.expr,
          splitSourceSorts: tv.formula.sorts || Object.create(null),
          fnId: ctx.currentFn ? ctx.currentFn.id : null,
        };
        const pieceCount = splitMaxPieces !== null
          ? Math.min(BOUNDS.SPLIT_SYMBOLIC_PIECES, splitMaxPieces)
          : BOUNDS.SPLIT_SYMBOLIC_PIECES;
        const elems = [];
        const maybeAbsent = [];
        const tvPathRelSeg = !!(sepArg.value === '/' && TF.factsOfValue(tv) && TF.factsOfValue(tv).has(TF.T_PATH_REL_SAFE));
        const pathRelSegSet = tvPathRelSeg
          ? D.freezeSet([TF.T_PATH_REL_SAFE, TF.charToken('/'), TF.charToken('\\')])
          : null;
        const tvPre = (tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix.length > 0)
          ? tv.strPattern.prefix : '';
        const preSepIdx = (tvPre && (limUndef || limPosInt !== null)) ? tvPre.indexOf(sepArg.value) : -1;
        for (let i = 0; i < pieceCount; i++) {
          const childSym = allocChildSym(
            ctx, splitRootName + '.' + i, splitRootName, String(i), 'page',
            { splitIndex: i, splitSep: sepArg.value }
          );
          let evSan = TF.propagate('substring', TF.factsOfValue(tv));
          if (joinedElemSan) evSan = TF.unionFacts(joinedElemSan, evSan);
          if (pathRelSegSet) evSan = TF.unionFacts(pathRelSegSet, evSan);
          evSan = addShortKeyExcl(evSan);
          let ev;
          if (i === 0 && tvPre && preSepIdx >= 0) {
            const headStr = tvPre.slice(0, preSepIdx);
            ev = D.concrete(headStr, 'string', loc, tv.labels);
            if (tv.assumptionIds && tv.assumptionIds.length > 0) ev = D.withAssumptionIds(ev, tv.assumptionIds);
            ev = D.withSanitizedFor(ev, evSan);
            ev = D.withFormula(ev, SMT.mkConst(headStr));
          } else {
            ev = D.withFormula(D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels), childSym);
            ev = D.withSanitizedFor(ev, evSan);
            if (i === 0 && tvPre && (limUndef || limPosInt !== null)) {
              const sp0 = tvMaxLen !== null
                ? { prefix: tvPre, suffix: '', maxLength: tvMaxLen }
                : { prefix: tvPre, suffix: '' };
              ev = Object.freeze(Object.assign({}, ev, { strPattern: Object.freeze(sp0) }));
            } else if (tvMaxLen !== null) {
              ev = Object.freeze(Object.assign({}, ev, {
                strPattern: Object.freeze({ prefix: '', suffix: '', maxLength: tvMaxLen }),
              }));
            }
          }
          elems.push(ev);
          if (i >= 1) maybeAbsent.push(String(i));
        }
        const splitOpts = (limUndef || limPosInt !== null)
          ? { lengthVal: D.interval(1, splitMaxPieces !== null ? splitMaxPieces : Infinity, loc, undefined, true), denseUpToLength: true }
          : { denseUpToLength: true };
        const res = allocArrayFromValues(ctx, state, instr, 'spl', elems, null, loc, splitOpts);
        state = res.state;
        // Pieces 1..N-1 may be absent if `sep` occurs fewer than `i` times;
        // record unmutated split provenance (when no `limit` arg is present) so
        // `str.split(needle).join(repl)` folds soundly to `SMT.mkReplaceAll`.
        const sc = D.overlayGet(state.heap, res.ref.objId);
        if (sc) {
          const mapUpd = limUndef ? { meta: { splitSource: tv, splitSep: sepArg } } : null;
          const extra = maybeAbsent.length > 0 ? { maybeAbsentFields: D.freezeSet(maybeAbsent) } : null;
          state = replaceHeapCell(state, res.ref.objId, D.cellPatchMaps(sc, mapUpd, extra), false);
        }
        return { state, value: res.ref };
      }
      if (!sepArg || sepArg.kind === D.V.CONCRETE || sepArg.typeName === 'String' || sepReValue) {
        let elemVal = D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels);
        const tvF = TF.factsOfValue(tv) || tv.sanitizedFor;
        let subFacts = TF.propagate('substring', tvF);
        if (joinedElemSan) subFacts = TF.unionFacts(joinedElemSan, subFacts);
        if (sepArg && sepArg.kind === D.V.CONCRETE && sepArg.value === '/' && tvF && tvF.has(TF.T_PATH_REL_SAFE)) {
          subFacts = TF.unionFacts(D.freezeSet([TF.T_PATH_REL_SAFE, TF.charToken('/'), TF.charToken('\\')]), subFacts);
        }
        if (tvMaxLen !== null) subFacts = addShortKeyExcl(subFacts);
        if (subFacts) elemVal = D.withSanitizedFor(elemVal, subFacts);
        if (sepArg && sepArg.kind === D.V.CONCRETE && sepArg.value === '') {
          elemVal = Object.freeze(Object.assign({}, elemVal, {
            strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
          }));
        } else if (tvMaxLen !== null) {
          elemVal = Object.freeze(Object.assign({}, elemVal, {
            strPattern: Object.freeze({ prefix: '', suffix: '', maxLength: tvMaxLen }),
          }));
        }
        if (sepReValue) {
          const sepParsed = RX.parseValue(sepReValue);
          if (!sepParsed || !sepParsed.ok || (sepParsed.groupCount || 0) > 0) {
            elemVal = D.join(elemVal, D.concrete(undefined, undefined, loc), ctx.typeDB);
          }
        }
        let elem0 = elemVal;
        if (sepNonEmpty && (limUndef || limPosInt !== null) &&
            tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix.length > 0) {
          const tvPre = tv.strPattern.prefix;
          const preSepIdx = tvPre.indexOf(sepArg.value);
          if (preSepIdx >= 0) {
            const headStr = tvPre.slice(0, preSepIdx);
            elem0 = D.concrete(headStr, 'string', loc, tv.labels);
            if (tv.assumptionIds && tv.assumptionIds.length > 0) elem0 = D.withAssumptionIds(elem0, tv.assumptionIds);
            if (subFacts) elem0 = D.withSanitizedFor(elem0, subFacts);
            elem0 = D.withFormula(elem0, SMT.mkConst(headStr));
          } else {
            const sp0 = tvMaxLen !== null
              ? { prefix: tvPre, suffix: '', maxLength: tvMaxLen }
              : { prefix: tvPre, suffix: '' };
            elem0 = Object.freeze(Object.assign({}, elemVal, { strPattern: Object.freeze(sp0) }));
          }
        }
        const splitOpts = (sepNonEmpty && (limUndef || limPosInt !== null))
          ? { lengthVal: D.interval(1, splitMaxPieces !== null ? splitMaxPieces : Infinity, loc, undefined, true), anyElem: elemVal, denseUpToLength: true }
          : { anyElem: elemVal, denseUpToLength: true };
        const res = allocArrayFromValues(ctx, state, instr, 'spl', [elem0], null, loc, splitOpts);
        state = res.state;
        if (sepNonEmpty && limUndef) {
          const sc = D.overlayGet(state.heap, res.ref.objId);
          if (sc) {
            state = replaceHeapCell(state, res.ref.objId, D.cellPatchMaps(sc, {
              meta: { splitSource: tv, splitSep: sepArg },
            }), false);
          }
        }
        return { state, value: res.ref };
      }
    }

    // Prefix/suffix decision on `Opaque('String')` carrying `strPattern`
    // (`"q=<*>".startsWith("?") === false`, `"https://a/<*>".startsWith("https://") === true`,
    // `"https://a/<*>".startsWith("a/", 8) === true`).
    if ((m === 'startsWith' || m === 'endsWith') &&
        tv && tv.kind === D.V.OPAQUE && tv.strPattern &&
        effectiveArgs.length >= 1) {
      const needle = unwrapPromiseValue(effectiveArgs[0]);
      const arg1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const arg1Undef = !arg1 || (arg1.kind === D.V.CONCRETE && arg1.value === undefined);
      if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
        const ns = needle.value;
        if (ns.length === 0) {
          return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
        }
        if (m === 'startsWith' && tv.strPattern.prefix) {
          const pre = tv.strPattern.prefix;
          let pos = null;
          if (arg1Undef) {
            pos = 0;
          } else if (arg1 && arg1.kind === D.V.CONCRETE && typeof arg1.value === 'number') {
            const p = Number.isNaN(arg1.value) ? 0 : Math.trunc(arg1.value);
            pos = p < 0 ? 0 : p;
          }
          if (pos !== null && pos <= pre.length) {
            const tail = pre.slice(pos);
            if (tail.startsWith(ns)) {
              return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
            }
            if (tail.length >= ns.length || !ns.startsWith(tail)) {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
          }
        }
        if (m === 'endsWith' && arg1Undef && tv.strPattern.suffix) {
          const suf = tv.strPattern.suffix;
          if (suf.endsWith(ns)) {
            return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
          }
          if (suf.length >= ns.length || !ns.endsWith(suf)) {
            return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
          }
        }
      }
    }

    // Substring search decision on `Opaque('String')`:
    //  1. If concrete needle already occurs inside `tv.strPattern.prefix` at or
    //     after `fromIndex`, `indexOf` / `includes` are exact regardless of tail.
    //  2. If `astCannotContainSubstr(tv.formula, needle)` proves the non-empty
    //     needle cannot occur anywhere in `tv`, `indexOf`/`lastIndexOf` === -1
    //     and `includes` === false.
    if ((m === 'indexOf' || m === 'includes' || m === 'lastIndexOf') &&
        tv && tv.kind === D.V.OPAQUE &&
        (tv.typeName === 'String' || tv.typeName === 'string' || tv.strPattern) &&
        effectiveArgs.length >= 1) {
      const needle = unwrapPromiseValue(effectiveArgs[0]);
      const arg1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      if (isNumericCoercionThrow(arg1)) {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const arg1Undef = !arg1 || (arg1.kind === D.V.CONCRETE && arg1.value === undefined);
      if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
        const ns = needle.value;
        if ((m === 'indexOf' || m === 'includes') &&
            tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix.length > 0) {
          const pre = tv.strPattern.prefix;
          let pos = null;
          if (arg1Undef) {
            pos = 0;
          } else if (arg1 && arg1.kind === D.V.CONCRETE && typeof arg1.value === 'number') {
            const p = Number.isNaN(arg1.value) ? 0 : Math.trunc(arg1.value);
            pos = p < 0 ? 0 : p;
          }
          if (pos !== null && pos <= pre.length) {
            const idx = pre.indexOf(ns, pos);
            if (idx !== -1) {
              if (m === 'indexOf') {
                return { state, value: D.withFormula(D.concrete(idx, 'number', loc), SMT.mkConst(idx)) };
              }
              return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
            }
          }
        }
        if (ns.length > 0 && (arg1Undef || isCoercionFreeNumericArg(arg1)) &&
            tv.formula && astCannotContainSubstr(SMT.astOf(tv.formula), ns)) {
          if (m === 'includes') {
            return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
          }
          return { state, value: D.withFormula(D.concrete(-1, 'number', loc), SMT.mkConst(-1)) };
        }
        if (tv.domTokens && ns.length >= 3 && (arg1Undef || isCoercionFreeNumericArg(arg1))) {
          const mTok = /^[ \t\n\f\r]+([^ \t\n\f\r]+)[ \t\n\f\r]+$/.exec(ns);
          if (mTok && !D.domTokensCanContain(tv.domTokens, mTok[1])) {
            if (m === 'includes') {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
            return { state, value: D.withFormula(D.concrete(-1, 'number', loc), SMT.mkConst(-1)) };
          }
        }
        if (m === 'indexOf' && ns.length > 0 &&
            tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix.length > 0) {
          const pre = tv.strPattern.prefix;
          let pos = null;
          if (arg1Undef) {
            pos = 0;
          } else if (arg1 && arg1.kind === D.V.CONCRETE && typeof arg1.value === 'number') {
            const p = Number.isNaN(arg1.value) ? 0 : Math.trunc(arg1.value);
            pos = p < 0 ? 0 : p;
          }
          if (pos !== null && pos <= pre.length && pre.indexOf(ns, pos) === -1) {
            const minIdx = Math.max(pos, pre.length - ns.length + 1);
            if (minIdx > 0) {
              const notFound = D.concrete(-1, 'number', loc);
              const foundAfter = D.interval(minIdx, Infinity, loc, undefined, true);
              return { state, value: D.disjunct([notFound, foundAfter], loc) };
            }
          }
        }
      }
    }

    if (m === 'replace' || m === 'replaceAll') {
      return stringReplace.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
    }
    if (m === 'exec' || m === 'test' || m === 'match' || m === 'matchAll' || m === '@@matchAll' || m === 'search' || m === 'raw') {
      return stringMatch.handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m);
    }
    return null;
  }

  return { handle };
}

module.exports = { createStringRegexpBuiltins };

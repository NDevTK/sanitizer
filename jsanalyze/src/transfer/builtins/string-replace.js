// transfer/builtins/string-replace.js — String.prototype.replace & replaceAll
// builtin transfer handlers (string, RegExp, and callback replacers with sound
// sanitizer fact propagation). Strictly iterative, catch-free.

'use strict';

const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');
const RX = require('../../regex.js');
const { effectSummaryOf, snapshotEpochs, epochsChanged } = require('../effects.js');
const { getFunctionById } = require('../primitives.js');
const { computeBinOp } = require('../operators.js');
const { checkBudget } = require('../../pipeline/context.js');

function createStringReplaceBuiltins(deps, helpers) {
  const {
    mergeLabelSets,
    unwrapPromiseValue,
    collectReachableHeapTaint,
    coerceObjectToPrimitive,
    formulaForValue,
    writeHeapCell,
    invokeCalleeValue,
    siteObjId,
    markMayThrow,
    isCallableValue,
  } = deps;
  const {
    isSymbolValue,
    optionalCaptureGroupIndices,
    preserveExactExclusionsOnReplace,
    coerceStringArgForNoOp,
    nativeRegexFor,
    regexValueOf,
    collectRegExpHeapCells,
    updateRegExpCellLastIndex,
    singleCharSetOf,
  } = helpers;

  function finishNoOpReplace(rc, tv) {
    if (rc && typeof rc.then === 'function') {
      return rc.then(r => r.threw ? { state: r.state, threw: true, thrownValue: r.thrownValue } : { state: r.state, value: tv });
    }
    return rc.threw ? { state: rc.state, threw: true, thrownValue: rc.thrownValue } : { state: rc.state, value: tv };
  }

  function handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 9b. String.prototype.replace / replaceAll ---
    //
    // Sanitizer facts of the result are derived by `TF.replaceFacts` from
    // what the pattern provably removes (every occurrence of a set of
    // single characters) and what the replacement text re-introduces. A
    // replace that puts `<` back (`.replace(/&lt;/g, '<')`) loses the
    // "no `<`" fact; anything this code cannot classify falls through to
    // the generic call path, which drops all facts.
    if ((m === 'replace' || m === 'replaceAll') &&
        (tv.typeName === 'String' ||
         (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
         (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) && tv.values.length > 0))) {
      const patArg = unwrapPromiseValue(effectiveArgs[0]);
      const replArg = unwrapPromiseValue(effectiveArgs[1]);
      const heapReEntries = patArg ? collectRegExpHeapCells(state, patArg) : null;
      const hasHeapRePat = !!heapReEntries;
      if (hasHeapRePat) {
        state = updateRegExpCellLastIndex(ctx, state, patArg, m, weak, loc);
      }
      const patReValue = regexValueOf(patArg, state);
      const patParsed = patReValue ? RX.parseValue(patReValue) : null;
      const reInfo = patParsed && patParsed.source
        ? { pattern: patParsed.source.pattern, flags: patParsed.source.flags }
        : null;
      if (m === 'replaceAll') {
        if (reInfo && reInfo.flags.indexOf('g') === -1) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (!reInfo && heapReEntries) {
          const allNonGlobal = heapReEntries.every(e =>
            e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
            e.cell.fields.global.value === false
          );
          if (allNonGlobal) {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const anyNonGlobal = heapReEntries.some(e =>
            !(e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
              e.cell.fields.global.value === true)
          );
          if (anyNonGlobal) state = markMayThrow(state);
        }
      }
      const reOk = !!(patParsed && patParsed.ok);
      const patIsString = !!(patArg && patArg.kind === D.V.CONCRETE && typeof patArg.value === 'string');
      const patReTampered = !!(patReValue && ctx.tamper.receivers && ctx.tamper.receivers.has(patReValue));
      const tvFacts = TF.factsOfValue(tv);
      const tvTainted = !!(tv.labels && tv.labels.size > 0);
      // Concrete receiver + concrete string/RegExp pattern:
      //   1. If pattern does NOT match `tv.value`, run `ToString(replArg)` when
      //      non-callable (ECMA-262 evaluates it before matching) and return `tv`
      //      unchanged even when `replArg` is Opaque (e.g. `"https://a/b".replace(/^\/\//, proto + "//")`).
      //   2. If pattern matches and `replArg` is also a concrete string, fold directly.
      const replIsCallable = !!(replArg && replArg.kind !== D.V.BOTTOM && isCallableValue(ctx, replArg));
      if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string' && patArg) {
        if (patIsString) {
          if (tv.value.indexOf(patArg.value) === -1) {
            return (!replIsCallable && replArg)
              ? finishNoOpReplace(coerceStringArgForNoOp(ctx, state, instr, replArg, loc), tv)
              : { state, value: tv };
          }
          if (replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string') {
            const folded = m === 'replaceAll'
              ? tv.value.replaceAll(patArg.value, replArg.value)
              : tv.value.replace(patArg.value, replArg.value);
            const outLbls = mergeLabelSets(tv.labels, replArg.labels);
            return { state, value: D.concrete(folded, 'string', loc, outLbls) };
          }
          if (replIsCallable) {
            return (async () => {
              const matches = [];
              const needle = patArg.value;
              const src = tv.value;
              if (needle.length === 0) {
                if (m === 'replaceAll') {
                  for (let p = 0; p <= src.length; p++) matches.push({ text: '', index: p });
                } else {
                  matches.push({ text: '', index: 0 });
                }
              } else {
                let pos = 0;
                while (pos <= src.length) {
                  const idx = src.indexOf(needle, pos);
                  if (idx === -1) break;
                  matches.push({ text: needle, index: idx });
                  if (m !== 'replaceAll') break;
                  pos = idx + needle.length;
                }
              }
              let curState = state;
              let outStr = '';
              let accVal = null;
              let lastEnd = 0;
              let exact = true;
              let outLbls = tv.labels;
              let anyMayThrow = false;
              const undefVal = D.concrete(undefined, undefined, loc);
              const appendPiece = (piece) => {
                if (!accVal) {
                  accVal = piece;
                } else {
                  accVal = computeBinOp('+', accVal, piece, loc, ctx.typeDB, ctx);
                }
              };
              for (let mi = 0; mi < matches.length; mi++) {
                const mt = matches[mi];
                const cbArgs = [
                  D.concrete(mt.text, 'string', loc, tv.labels),
                  D.concrete(mt.index, 'number', loc),
                  tv,
                ];
                const savedCbThrew = ctx.step.instrThrew;
                ctx.step.instrThrew = false;
                const r = await invokeCalleeValue(ctx, curState, instr, replArg, undefVal, cbArgs, loc);
                const cbThrew = !!(r.threw || ctx.step.instrThrew || D.isDefiniteThrow(r.state));
                ctx.step.instrThrew = savedCbThrew;
                curState = r.state;
                if (cbThrew) {
                  return { state: curState, threw: true, thrownValue: r.thrownValue || D.pendingThrown(curState) || D.opaque([], 'Error', loc) };
                }
                if (r.mayThrow || D.mayThrow(curState)) anyMayThrow = true;
                let rv = r.value;
                if (rv && (rv.kind === D.V.OBJECT || rv.kind === D.V.DISJUNCT)) {
                  const cr = await coerceObjectToPrimitive(ctx, curState, instr, rv, 'string', loc);
                  curState = cr.state;
                  if (cr.threw || D.isDefiniteThrow(curState)) {
                    return { state: curState, threw: true, thrownValue: D.pendingThrown(curState) || D.opaque([], 'TypeError', loc) };
                  }
                  if (cr.value && cr.value.kind !== D.V.BOTTOM) rv = cr.value;
                }
                if (rv && ((rv.kind === D.V.CONCRETE && typeof rv.value === 'symbol') ||
                    (rv.kind === D.V.OPAQUE && rv.typeName === 'Symbol'))) {
                  return { state: curState, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                const preLbls = outLbls;
                if (rv && rv.labels) outLbls = mergeLabelSets(outLbls, rv.labels);
                if (exact && rv && rv.kind === D.V.CONCRETE && typeof rv.value !== 'symbol') {
                  outStr += src.slice(lastEnd, mt.index) + String(rv.value);
                  lastEnd = mt.index + mt.text.length;
                } else {
                  if (exact) {
                    exact = false;
                    accVal = D.concrete(outStr, 'string', loc, preLbls);
                  }
                  const gap = src.slice(lastEnd, mt.index);
                  if (gap.length > 0) appendPiece(D.concrete(gap, 'string', loc, tv.labels));
                  if (rv && rv.kind !== D.V.BOTTOM) {
                    const piece = (rv.kind === D.V.CONCRETE && typeof rv.value !== 'string')
                      ? D.concrete(String(rv.value), 'string', loc, rv.labels)
                      : rv;
                    appendPiece(piece);
                  } else {
                    appendPiece(D.opaque([], 'String', loc, outLbls));
                  }
                  lastEnd = mt.index + mt.text.length;
                }
              }
              if (anyMayThrow) curState = markMayThrow(curState);
              if (exact) {
                outStr += src.slice(lastEnd);
                return { state: curState, value: D.concrete(outStr, 'string', loc, outLbls) };
              }
              const tail = src.slice(lastEnd);
              if (tail.length > 0) appendPiece(D.concrete(tail, 'string', loc, tv.labels));
              return { state: curState, value: accVal || D.opaque([], 'String', loc, outLbls) };
            })();
          }
        } else if (patReValue && !patReTampered) {
          const reObj = nativeRegexFor(ctx, patReValue, tv.value, loc);
          if (reObj && !(reObj.sticky && !reObj.global)) {
            const matched = reObj.test(tv.value);
            reObj.lastIndex = 0;
            if (!matched) {
              return (!replIsCallable && replArg)
                ? finishNoOpReplace(coerceStringArgForNoOp(ctx, state, instr, replArg, loc), tv)
                : { state, value: tv };
            }
            if (replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string' &&
                (m === 'replace' || reInfo.flags.indexOf('g') !== -1)) {
              const folded = tv.value.replace(reObj, replArg.value);
              reObj.lastIndex = 0;
              const outLbls = mergeLabelSets(tv.labels, replArg.labels);
              return { state, value: D.concrete(folded, 'string', loc, outLbls) };
            }
            if (replIsCallable && (m === 'replace' || reObj.global)) {
              return (async () => {
                const src = tv.value;
                const matches = [];
                reObj.lastIndex = 0;
                if (reObj.global) {
                  const unicodeMode = !!(reObj.unicode || reObj.unicodeSets);
                  let mt;
                  while ((mt = reObj.exec(src)) !== null) {
                    matches.push(mt);
                    if (mt[0].length === 0) {
                      const cp = unicodeMode ? src.codePointAt(reObj.lastIndex) : undefined;
                      reObj.lastIndex += (cp !== undefined && cp > 0xffff) ? 2 : 1;
                      if (reObj.lastIndex > src.length) break;
                    }
                  }
                } else {
                  const mt = reObj.exec(src);
                  if (mt) matches.push(mt);
                }
                reObj.lastIndex = 0;
                let curState = state;
                let outStr = '';
                let accVal = null;
                let lastEnd = 0;
                let exact = true;
                let outLbls = tv.labels;
                let anyMayThrow = false;
                const undefVal = D.concrete(undefined, undefined, loc);
                const appendPiece = (piece) => {
                  if (!accVal) {
                    accVal = piece;
                  } else {
                    accVal = computeBinOp('+', accVal, piece, loc, ctx.typeDB, ctx);
                  }
                };
                for (let mi = 0; mi < matches.length; mi++) {
                  const mt = matches[mi];
                  const cbArgs = [D.concrete(mt[0], 'string', loc, tv.labels)];
                  for (let gi = 1; gi < mt.length; gi++) {
                    cbArgs.push(mt[gi] === undefined ? undefVal : D.concrete(mt[gi], 'string', loc, tv.labels));
                  }
                  cbArgs.push(D.concrete(mt.index, 'number', loc), tv);
                  if (mt.groups) {
                    const gId = siteObjId(ctx, curState, instr, 'rcbg');
                    const gFields = Object.create(null);
                    for (const [gn, gv] of Object.entries(mt.groups)) {
                      gFields[gn] = gv === undefined ? undefVal : D.concrete(gv, 'string', loc, tv.labels);
                    }
                    curState = writeHeapCell(curState, gId, Object.freeze({
                      kind: 'object',
                      fields: Object.freeze(gFields),
                      proto: null,
                      typeName: null,
                      origin: null,
                    }));
                    cbArgs.push(D.objectRef(gId, null, loc));
                  }
                  const savedCbThrew = ctx.step.instrThrew;
                  ctx.step.instrThrew = false;
                  const r = await invokeCalleeValue(ctx, curState, instr, replArg, undefVal, cbArgs, loc);
                  const cbThrew = !!(r.threw || ctx.step.instrThrew || D.isDefiniteThrow(r.state));
                  ctx.step.instrThrew = savedCbThrew;
                  curState = r.state;
                  if (cbThrew) {
                    return { state: curState, threw: true, thrownValue: r.thrownValue || D.pendingThrown(curState) || D.opaque([], 'Error', loc) };
                  }
                  if (r.mayThrow || D.mayThrow(curState)) anyMayThrow = true;
                  let rv = r.value;
                  if (rv && (rv.kind === D.V.OBJECT || rv.kind === D.V.DISJUNCT)) {
                    const cr = await coerceObjectToPrimitive(ctx, curState, instr, rv, 'string', loc);
                    curState = cr.state;
                    if (cr.threw || D.isDefiniteThrow(curState)) {
                      return { state: curState, threw: true, thrownValue: D.pendingThrown(curState) || D.opaque([], 'TypeError', loc) };
                    }
                    if (cr.value && cr.value.kind !== D.V.BOTTOM) rv = cr.value;
                  }
                  if (rv && ((rv.kind === D.V.CONCRETE && typeof rv.value === 'symbol') ||
                      (rv.kind === D.V.OPAQUE && rv.typeName === 'Symbol'))) {
                    return { state: curState, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                  }
                  const preLbls = outLbls;
                  if (rv && rv.labels) outLbls = mergeLabelSets(outLbls, rv.labels);
                  if (exact && rv && rv.kind === D.V.CONCRETE && typeof rv.value !== 'symbol') {
                    outStr += src.slice(lastEnd, mt.index) + String(rv.value);
                    lastEnd = mt.index + mt[0].length;
                  } else {
                    if (exact) {
                      exact = false;
                      accVal = D.concrete(outStr, 'string', loc, preLbls);
                    }
                    const gap = src.slice(lastEnd, mt.index);
                    if (gap.length > 0) appendPiece(D.concrete(gap, 'string', loc, tv.labels));
                    if (rv && rv.kind !== D.V.BOTTOM) {
                      const piece = (rv.kind === D.V.CONCRETE && typeof rv.value !== 'string')
                        ? D.concrete(String(rv.value), 'string', loc, rv.labels)
                        : rv;
                      appendPiece(piece);
                    } else {
                      appendPiece(D.opaque([], 'String', loc, outLbls));
                    }
                    lastEnd = mt.index + mt[0].length;
                  }
                }
                if (anyMayThrow) curState = markMayThrow(curState);
                if (exact) {
                  outStr += src.slice(lastEnd);
                  return { state: curState, value: D.concrete(outStr, 'string', loc, outLbls) };
                }
                const tail = src.slice(lastEnd);
                if (tail.length > 0) appendPiece(D.concrete(tail, 'string', loc, tv.labels));
                return { state: curState, value: accVal || D.opaque([], 'String', loc, outLbls) };
              })();
            }
          }
        }
      }

      if (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) &&
          tv.values.length > 0 && tv.values.every(s => typeof s === 'string') && patArg && !replIsCallable) {
        const outChain = [];
        if (tv.assumptionIds) for (const id of tv.assumptionIds) if (outChain.indexOf(id) < 0) outChain.push(id);
        if (replArg && replArg.assumptionIds) for (const id of replArg.assumptionIds) if (outChain.indexOf(id) < 0) outChain.push(id);
        if (patIsString) {
          if (tv.values.every(s => s.indexOf(patArg.value) === -1)) {
            return replArg
              ? finishNoOpReplace(coerceStringArgForNoOp(ctx, state, instr, replArg, loc), tv)
              : { state, value: tv };
          }
          if (replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string') {
            const outLbls = mergeLabelSets(tv.labels, replArg.labels);
            const foldedVals = tv.values.map(s => {
              const folded = m === 'replaceAll'
                ? s.replaceAll(patArg.value, replArg.value)
                : s.replace(patArg.value, replArg.value);
              let cv = D.concrete(folded, 'string', loc, outLbls);
              if (outChain.length > 0) cv = D.withAssumptionIds(cv, outChain);
              return cv;
            });
            return { state, value: D.joinMany(foldedVals, ctx.typeDB) };
          }
        } else if (patReValue && !patReTampered && (m === 'replace' || (reInfo && reInfo.flags.indexOf('g') !== -1))) {
          let allChecked = true;
          let anyMatched = false;
          const reObjs = [];
          for (let i = 0; i < tv.values.length; i++) {
            const reObj = nativeRegexFor(ctx, patReValue, tv.values[i], loc);
            if (!reObj || (reObj.sticky && !reObj.global)) { allChecked = false; break; }
            const matched = reObj.test(tv.values[i]);
            reObj.lastIndex = 0;
            if (matched) anyMatched = true;
            reObjs.push(reObj);
          }
          if (allChecked) {
            if (!anyMatched) {
              return replArg
                ? finishNoOpReplace(coerceStringArgForNoOp(ctx, state, instr, replArg, loc), tv)
                : { state, value: tv };
            }
            if (replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string') {
              const outLbls = mergeLabelSets(tv.labels, replArg.labels);
              const foldedVals = tv.values.map((s, idx) => {
                const folded = s.replace(reObjs[idx], replArg.value);
                reObjs[idx].lastIndex = 0;
                let cv = D.concrete(folded, 'string', loc, outLbls);
                if (outChain.length > 0) cv = D.withAssumptionIds(cv, outChain);
                return cv;
              });
              return { state, value: D.joinMany(foldedVals, ctx.typeDB) };
            }
          }
        }
      }

      // The exact literal text a regex matches when it is a plain
      // character sequence (no alternation, classes or quantifiers).
      const literalOfRegex = () => {
        if (!reOk) return null;
        let node = patParsed.ast;
        while (node.type === 'group' && !node.capture) node = node.body;
        const items = node.type === 'seq' ? node.items : [node];
        let out = '';
        for (let i = 0; i < items.length; i++) {
          if (items[i].type !== 'char') return null;
          out += String.fromCodePoint(items[i].cp);
        }
        return out.length > 0 ? out : null;
      };

      let tvStaticPrefix = (tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix)
        ? tv.strPattern.prefix
        : ((tv.formula && typeof tv.formula.expr === 'string') ? SMT.extractStaticPrefix(tv.formula.expr) : '');
      if (!tvStaticPrefix && tv.kind === D.V.ONE_OF && tv.typeName === 'string' &&
          Array.isArray(tv.values) && tv.values.length > 0 && tv.values.every(s => typeof s === 'string')) {
        let pre = tv.values[0];
        for (let i = 1; i < tv.values.length && pre.length > 0; i++) {
          const s = tv.values[i];
          let k = 0;
          const lim = Math.min(pre.length, s.length);
          while (k < lim && pre.charCodeAt(k) === s.charCodeAt(k)) k++;
          pre = pre.slice(0, k);
        }
        tvStaticPrefix = pre;
      }
      const regexLiteral = literalOfRegex();
      const evalRegexFirstSet = (rootNode, flags) => {
        const resMap = new Map();
        const work = [{ node: rootNode, expanded: false }];
        while (work.length > 0) {
          const top = work.pop();
          const n = top.node;
          if (!n) return null;
          if (n.type === 'empty') {
            resMap.set(n, { cs: [], nullable: true });
            continue;
          }
          if (n.type === 'char' || n.type === 'class' || n.type === 'dot') {
            const cs = RX.atomSet(n, flags);
            if (cs === null) return null;
            resMap.set(n, { cs, nullable: false });
            continue;
          }
          if (n.type === 'group') {
            if (!n.body) { resMap.set(n, { cs: [], nullable: true }); continue; }
            if (!top.expanded) {
              work.push({ node: n, expanded: true });
              work.push({ node: n.body, expanded: false });
            } else {
              const sub = resMap.get(n.body);
              if (!sub) return null;
              resMap.set(n, sub);
            }
            continue;
          }
          if (n.type === 'quant') {
            if (n.max === 0) { resMap.set(n, { cs: [], nullable: true }); continue; }
            if (!n.body) return null;
            if (!top.expanded) {
              work.push({ node: n, expanded: true });
              work.push({ node: n.body, expanded: false });
            } else {
              const sub = resMap.get(n.body);
              if (!sub) return null;
              resMap.set(n, { cs: sub.cs, nullable: n.min === 0 || sub.nullable });
            }
            continue;
          }
          if (n.type === 'seq') {
            const items = n.items || [];
            const idx = top.seqIdx || 0;
            const acc = top.acc || [];
            if (idx > 0) {
              const sub = resMap.get(items[idx - 1]);
              if (!sub) return null;
              const nextAcc = sub.cs.length > 0
                ? (acc.length === 0 ? sub.cs : RX.csUnion(acc, sub.cs))
                : acc;
              if (!sub.nullable) {
                resMap.set(n, { cs: nextAcc, nullable: false });
                continue;
              }
              if (idx >= items.length) {
                resMap.set(n, { cs: nextAcc, nullable: true });
                continue;
              }
              work.push({ node: n, seqIdx: idx + 1, acc: nextAcc });
              work.push({ node: items[idx], expanded: false });
            } else {
              if (items.length === 0) {
                resMap.set(n, { cs: [], nullable: true });
                continue;
              }
              work.push({ node: n, seqIdx: 1, acc: [] });
              work.push({ node: items[0], expanded: false });
            }
            continue;
          }
          if (n.type === 'alt') {
            const alts = n.alts || [];
            if (!top.expanded) {
              work.push({ node: n, expanded: true });
              for (let k = alts.length - 1; k >= 0; k--) {
                work.push({ node: alts[k], expanded: false });
              }
            } else {
              let acc = [];
              let nullable = false;
              for (let k = 0; k < alts.length; k++) {
                const sub = resMap.get(alts[k]);
                if (!sub) return null;
                if (sub.cs.length > 0) acc = acc.length === 0 ? sub.cs : RX.csUnion(acc, sub.cs);
                if (sub.nullable) nullable = true;
              }
              resMap.set(n, { cs: acc, nullable });
            }
            continue;
          }
          return null;
        }
        return resMap.get(rootNode) || null;
      };
      // Sound no-op short-circuit for anchored-prefix regexes on strings with a
      // known static prefix (e.g. `("https://api.example.com/" + q).replace(/^\/\//, proto + "//")`
      // or `("javascript:..." + q).replace(/^(https?|ftp|wss?)?:+[\/\\]*/i, "$1://")`):
      // if the prefix already disagrees with `^LIT` or its first character lies
      // outside the pattern's non-nullable FIRST character set, the pattern can
      // never match anywhere in the string.
      // Respect `/iu`/`/iv` Unicode case folding (e.g. `\u017f` 'ſ' -> 's', `\u212a` 'K' -> 'k').
      if (tvStaticPrefix && reOk && !patReTampered && !patParsed.flags.m) {
        let provablyDisagrees = false;
        const alts = RX.topAlternatives(patParsed.ast, patParsed.flags);
        if (alts.length === 1 && alts[0].start && !alts[0].end) {
          const ci = patParsed.flags.i;
          const unicodeFold = ci && (patParsed.flags.u || patParsed.flags.v);
          const lang = RX.enumerateLanguage(alts[0].body, unicodeFold ? RX.REGEX_FINITE_LANGUAGE_LIMIT : 1, unicodeFold ? patParsed.flags : undefined);
          if (unicodeFold) {
            if (lang && lang.length > 0 && lang.every(lit => tvStaticPrefix.length >= lit.length && !tvStaticPrefix.startsWith(lit))) {
              provablyDisagrees = true;
            }
          } else {
            const anchoredLit = lang && lang.length === 1 ? lang[0] : null;
            if (anchoredLit && tvStaticPrefix.length >= anchoredLit.length) {
              const head = tvStaticPrefix.slice(0, anchoredLit.length);
              const asciiSafe = !ci || (/^[\x00-\x7f]*$/.test(head) && /^[\x00-\x7f]*$/.test(anchoredLit));
              if (asciiSafe) {
                const hCmp = ci ? head.toLowerCase() : head;
                const lCmp = ci ? anchoredLit.toLowerCase() : anchoredLit;
                if (hCmp !== lCmp) provablyDisagrees = true;
              }
            }
          }
        }
        if (!provablyDisagrees) {
          let anchRoot = patParsed.ast;
          while (anchRoot && anchRoot.type === 'group') anchRoot = anchRoot.body;
          if (anchRoot && anchRoot.type === 'seq' && anchRoot.items && anchRoot.items.length >= 2 &&
              anchRoot.items[0].type === 'assert' && anchRoot.items[0].kind === 'start') {
            const bodyNode = anchRoot.items.length === 2
              ? anchRoot.items[1]
              : { type: 'seq', items: anchRoot.items.slice(1) };
            const firstInfo = evalRegexFirstSet(bodyNode, patParsed.flags);
            if (firstInfo && !firstInfo.nullable) {
              const uMode = !!(patParsed.flags.u || patParsed.flags.v);
              const firstSurrogateSplit = uMode && tvStaticPrefix.length === 1 &&
                tvStaticPrefix.charCodeAt(0) >= 0xD800 && tvStaticPrefix.charCodeAt(0) <= 0xDBFF;
              if (!firstSurrogateSplit) {
                const firstCp = uMode ? tvStaticPrefix.codePointAt(0) : tvStaticPrefix.charCodeAt(0);
                if (!RX.csHas(firstInfo.cs, firstCp)) provablyDisagrees = true;
              }
            }
          }
        }
        if (provablyDisagrees) {
          return (!replIsCallable && replArg)
            ? finishNoOpReplace(coerceStringArgForNoOp(ctx, state, instr, replArg, loc), tv)
            : { state, value: tv };
        }
      }
      // "Every occurrence is replaced": `replaceAll(string)` or a global,
      // NON-sticky regex. With `y` matching stops at the first position
      // where the pattern fails, so the remainder is left untouched.
      const isGlobalReplace = (m === 'replaceAll' && patIsString) ||
        (reOk && patParsed.flags.g && !patParsed.flags.y);
      const caseSensitive = !reOk || !patParsed.flags.i;
      const replIsCleanString = !!(replArg && replArg.kind === D.V.CONCRETE &&
        typeof replArg.value === 'string' &&
        (!replArg.labels || replArg.labels.size === 0));
      const preservedExactSan = (replIsCleanString && !patReTampered && tv.kind !== D.V.CONCRETE)
        ? preserveExactExclusionsOnReplace(tv.sanitizedFor, patIsString, reOk, patParsed, replArg.value)
        : null;

      if (isGlobalReplace && replArg && replArg.kind !== D.V.BOTTOM) {
        const literalNeedle = (m === 'replaceAll' && patIsString) ? patArg.value : regexLiteral;
        const replNoDollar = replIsCleanString && replArg.value.indexOf('$') === -1;

        // Branch A: global single literal (`s.replace(/</g, "&lt;")` or `s.replaceAll("<", "&lt;")`).
        if (literalNeedle !== null && literalNeedle.length > 0 &&
            (caseSensitive || literalNeedle.toLowerCase() === literalNeedle.toUpperCase()) &&
            replNoDollar) {
          const replStr = replArg.value;
          const labels = tv.labels || D.EMPTY_LABELS;
          const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
          let outVal = null;
          if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') {
            outVal = D.concrete(tv.value.split(literalNeedle).join(replStr), 'string', loc, labels);
            if (chainIds.length > 0) outVal = D.withAssumptionIds(outVal, chainIds);
          } else {
            outVal = D.opaque(chainIds, 'String', loc, labels);
            if (tv.strPattern && (tv.strPattern.prefix || tv.strPattern.suffix)) {
              const pre = tv.strPattern.prefix || '';
              const suf = tv.strPattern.suffix || '';
              let nextPre = '';
              let nextSuf = '';
              if (literalNeedle.length === 1) {
                nextPre = pre ? pre.split(literalNeedle).join(replStr) : '';
                nextSuf = suf ? suf.split(literalNeedle).join(replStr) : '';
              } else {
                // Multi-char needle: trim any trailing chars of `pre` that form a
                // non-empty proper prefix of `literalNeedle` (could straddle into tail).
                let safePreLen = pre.length;
                for (let k = Math.min(pre.length, literalNeedle.length - 1); k >= 1; k--) {
                  if (pre.endsWith(literalNeedle.slice(0, k))) {
                    safePreLen = pre.length - k;
                    break;
                  }
                }
                if (safePreLen > 0) nextPre = pre.slice(0, safePreLen).split(literalNeedle).join(replStr);
                let safeSufStart = 0;
                for (let k = Math.min(suf.length, literalNeedle.length - 1); k >= 1; k--) {
                  if (suf.startsWith(literalNeedle.slice(literalNeedle.length - k))) {
                    safeSufStart = k;
                    break;
                  }
                }
                if (safeSufStart < suf.length) nextSuf = suf.slice(safeSufStart).split(literalNeedle).join(replStr);
              }
              if (nextPre || nextSuf) {
                outVal = Object.freeze(Object.assign({}, outVal, {
                  strPattern: Object.freeze({ prefix: nextPre, suffix: nextSuf }),
                }));
              }
            }
            const recvF = formulaForValue(ctx, tv, loc);
            if (recvF && recvF.expr && recvF.stringResult) {
              const repF = SMT.mkReplaceAll(recvF, SMT.mkConst(literalNeedle), SMT.mkConst(replStr));
              if (repF && !repF.incompatible) outVal = D.withFormula(outVal, repF);
            }
            if ((tv.domTokens || tv.kind === D.V.DISJUNCT) &&
                /^[ \t\n\f\r]/.test(literalNeedle) && /[ \t\n\f\r]$/.test(literalNeedle) &&
                replStr.length > 0 && /^[ \t\n\f\r]/.test(replStr) && /[ \t\n\f\r]$/.test(replStr)) {
              const tvDt = D.domTokensFromValue(tv, false);
              if (tvDt) {
                outVal = Object.freeze(Object.assign({}, outVal, {
                  domTokens: D.mergeDomTokens(tvDt, D.domTokensFromString(replStr)),
                }));
              }
            }
          }
          let outFacts = labels.size > 0
            ? TF.replaceFacts(tvFacts, literalNeedle.length === 1 ? literalNeedle : null, [replStr], true)
            : null;
          if (preservedExactSan) outFacts = TF.unionFacts(outFacts, preservedExactSan);
          if (outFacts) outVal = D.withSanitizedFor(outVal, outFacts);
          return { state, value: outVal };
        }

        // Branch B: global single-character class (`s.replace(/[<>&"']/g, c => map[c])`,
        // `s.replace(/[\r\n]/g, '')`). A callback replacement is invoked once per
        // class character with the arguments the runtime passes — the matched
        // character, an UNKNOWN offset and the subject — so a callback whose
        // result depends on the offset is not mistaken for an escaper.
        // (`singleCharSetOf` already closes the class under the `i` flag.)
        const classInfo = (reOk && literalNeedle === null) ? singleCharSetOf(patParsed) : null;
        const classStr = classInfo ? classInfo.chars : null;
        const classIsEscaperLike = classStr !== null &&
          TF.CHAR_TOKENS.some(c => classStr.indexOf(c) !== -1);
        if (classStr !== null && classStr.length > 0 &&
            (replNoDollar || (replArg.kind === D.V.CLOSURE && classIsEscaperLike))) {
          const finishSingleCharClass = (finalState, replByChar) => {
            const labels = tv.labels || D.EMPTY_LABELS;
            const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
            let single = true;
            const allRepls = [];
            for (const texts of replByChar.values()) {
              if (texts.length !== 1 || !texts.every(t => t === texts[0])) single = false;
              for (const t of texts) if (allRepls.indexOf(t) === -1) allRepls.push(t);
            }
            const mapSingleCharClass = (s) => {
              let res = '';
              if (patParsed.flags.u || patParsed.flags.v) {
                for (const ch of s) res += replByChar.has(ch) ? replByChar.get(ch)[0] : ch;
              } else {
                for (let ci = 0; ci < s.length; ci++) {
                  const ch = s[ci];
                  res += replByChar.has(ch) ? replByChar.get(ch)[0] : ch;
                }
              }
              return res;
            };
            let outVal = null;
            if (single && tv.kind === D.V.CONCRETE && typeof tv.value === 'string') {
              outVal = D.concrete(mapSingleCharClass(tv.value), 'string', loc, labels);
              if (chainIds.length > 0) outVal = D.withAssumptionIds(outVal, chainIds);
            } else if (single && tv.kind === D.V.ONE_OF && tv.typeName === 'string' &&
                Array.isArray(tv.values) && tv.values.length > 0 && tv.values.every(s => typeof s === 'string')) {
              const mappedVals = tv.values.map(s => {
                let cv = D.concrete(mapSingleCharClass(s), 'string', loc, labels);
                if (chainIds.length > 0) cv = D.withAssumptionIds(cv, chainIds);
                return cv;
              });
              outVal = D.joinMany(mappedVals, ctx.typeDB);
            } else {
              outVal = D.opaque(chainIds, 'String', loc, labels);
              if (single && tv.strPattern && (tv.strPattern.prefix || tv.strPattern.suffix)) {
                const nextPre = tv.strPattern.prefix ? mapSingleCharClass(tv.strPattern.prefix) : '';
                const nextSuf = tv.strPattern.suffix ? mapSingleCharClass(tv.strPattern.suffix) : '';
                if (nextPre || nextSuf) {
                  outVal = Object.freeze(Object.assign({}, outVal, {
                    strPattern: Object.freeze({ prefix: nextPre, suffix: nextSuf }),
                  }));
                }
              }
              // Attach an exact sequential `str.replace_all` chain when all class
              // chars have one concrete replacement forming a DAG (e.g. `&` before
              // `< > " '` so entity ampersands are never double-escaped).
              if (single) {
                const recvF = formulaForValue(ctx, tv, loc);
                if (recvF && recvF.expr && recvF.stringResult) {
                  const chars = Array.from(classStr);
                  const inDeg = new Map();
                  const adj = new Map();
                  for (const c of chars) { inDeg.set(c, 0); adj.set(c, []); }
                  for (const b of chars) {
                    const rb = replByChar.get(b)[0];
                    for (const a of chars) {
                      if (a !== b && rb.indexOf(a) !== -1) {
                        adj.get(a).push(b);
                        inDeg.set(b, inDeg.get(b) + 1);
                      }
                    }
                  }
                  const queue = [];
                  for (const c of chars) if (inDeg.get(c) === 0) queue.push(c);
                  const topo = [];
                  for (let qi = 0; qi < queue.length; qi++) {
                    const u = queue[qi];
                    topo.push(u);
                    for (const v of adj.get(u)) {
                      const nd = inDeg.get(v) - 1;
                      inDeg.set(v, nd);
                      if (nd === 0) queue.push(v);
                    }
                  }
                  if (topo.length === chars.length) {
                    let curF = recvF;
                    for (const ch of topo) {
                      const nextF = SMT.mkReplaceAll(curF, SMT.mkConst(ch), SMT.mkConst(replByChar.get(ch)[0]));
                      if (!nextF || nextF.incompatible) { curF = null; break; }
                      curF = nextF;
                    }
                    if (curF) outVal = D.withFormula(outVal, curF);
                  }
                }
              }
            }
            let outFacts = labels.size > 0
              ? TF.replaceFacts(tvFacts, classStr, allRepls, true)
              : TF.trustedReplaceSummary(ctx.typeDB, tv, classStr, allRepls, true);
            if (preservedExactSan && replNoDollar) outFacts = TF.unionFacts(outFacts, preservedExactSan);
            if (outFacts) outVal = D.withSanitizedFor(outVal, outFacts);
            return { state: finalState, value: outVal };
          };
          if (replNoDollar) {
            const replByChar = new Map();
            for (const ch of classStr) replByChar.set(ch, [replArg.value]);
            return finishSingleCharClass(state, replByChar);
          }
          return (async () => {
            const replByChar = new Map();
            let allKnown = true;
            let postCbState = state;
            const replFn = replArg.functionId
              ? getFunctionById(ctx.module, replArg.functionId)
              : null;
            const replEff = replFn ? effectSummaryOf(ctx, replFn) : null;
            if (replEff && (replEff.writesGlobalHeap || replEff.writesClosureSlots)) {
              // Statically known to mutate globals or captured closure slots:
              // fast-reject without pretending it is a pure per-char escaper.
              allKnown = false;
            } else {
              const preRegsRaw = D.overlayWithoutReadLog(state.regs);
              const preHeapRaw = D.overlayWithoutReadLog(state.heap);
              const callbackMutated = (afterState, preEp) => {
                if (epochsChanged(preEp, snapshotEpochs(ctx))) return true;
                const afterRegsRaw = D.overlayWithoutReadLog(afterState.regs);
                if (preRegsRaw !== afterRegsRaw) {
                  const rDelta = D.overlaysDelta(preRegsRaw, afterRegsRaw).keys;
                  for (const k of rDelta) {
                    const bv = D.overlayGetRaw(preRegsRaw, k);
                    if (bv !== undefined && D.overlayGetRaw(afterRegsRaw, k) !== bv) return true;
                  }
                }
                const afterHeapRaw = D.overlayWithoutReadLog(afterState.heap);
                if (preHeapRaw !== afterHeapRaw) {
                  const hDelta = D.overlaysDelta(preHeapRaw, afterHeapRaw).keys;
                  for (const k of hDelta) {
                    const bc = D.overlayGetRaw(preHeapRaw, k);
                    const ac = D.overlayGetRaw(afterHeapRaw, k);
                    if (bc !== undefined) {
                      if (ac !== bc) return true;
                    } else if (ac !== undefined && (k.startsWith('dom:') || k.startsWith('env:'))) {
                      return true;
                    }
                  }
                }
                return false;
              };
              let curState = state;
              for (const ch of classStr) {
                const preEp = snapshotEpochs(ctx);
                const chVal = D.concrete(ch, 'string', loc);
                const cbArgs = [chVal];
                for (let gi = 0; gi < classInfo.captureCount; gi++) cbArgs.push(chVal);
                cbArgs.push(D.interval(0, Infinity, loc, undefined, true), tv);
                if (classInfo.namedGroups.length > 0) {
                  const gId = siteObjId(ctx, curState, instr, 'rg:' + ch.codePointAt(0));
                  const gFields = Object.create(null);
                  for (let ni = 0; ni < classInfo.namedGroups.length; ni++) {
                    gFields[classInfo.namedGroups[ni]] = chVal;
                  }
                  curState = writeHeapCell(curState, gId, Object.freeze({
                    kind: 'object',
                    fields: Object.freeze(gFields),
                    proto: null,
                    typeName: null,
                    origin: null,
                  }));
                  cbArgs.push(D.objectRef(gId, null, loc));
                }
                const r = await invokeCalleeValue(
                  ctx, curState, instr, replArg, D.concrete(undefined, undefined, loc),
                  cbArgs, loc
                );
                curState = r.state;
                if (callbackMutated(curState, preEp)) {
                  // Stateful callback (e.g. counter/flag toggling after the
                  // first match): cannot be certified as a pure per-character
                  // escaper; fall through to the conservative callback path.
                  allKnown = false;
                  break;
                }
                const rv = r.value;
                const variants = (rv && rv.kind !== D.V.BOTTOM && !(rv.labels && rv.labels.size > 0))
                  ? D.disjunctVariants(rv) : [];
                const texts = [];
                for (const v of variants) {
                  if (v && v.kind === D.V.CONCRETE && typeof v.value === 'string') texts.push(v.value);
                  else if (v && v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.every(x => typeof x === 'string')) {
                    for (const x of v.values) texts.push(x);
                  } else { texts.length = 0; break; }
                }
                if (variants.length === 0 || texts.length === 0) {
                  allKnown = false;
                  break;
                }
                replByChar.set(ch, texts);
              }
              postCbState = curState;
            }
            if (allKnown) return finishSingleCharClass(postCbState, replByChar);
            return runCallableReplace(state);
          })();
        }
      }

      // A clean replacement string with `$` patterns (`$&`, `$1`, `$\``, …):
      // what gets inserted is the template's literal text plus pieces of the
      // SUBJECT itself, so the subject's content facts survive as far as the
      // template's own characters allow; nothing is known to be removed.
      if (replIsCleanString && replArg.value.indexOf('$') !== -1 && (tvTainted || preservedExactSan) &&
          tv.kind !== D.V.CONCRETE && (patIsString || reOk)) {
        let outFacts = tvTainted ? TF.replaceFacts(tvFacts, null, [replArg.value], false) : null;
        if (tvTainted && reOk && patParsed && patParsed.flags && patParsed.flags.g && !patReTampered) {
          const escFacts = TF.backslashEscapeReplaceFacts(tvFacts, patParsed, replArg.value);
          if (escFacts) outFacts = TF.unionFacts(outFacts, escFacts);
        }
        if (preservedExactSan) outFacts = TF.unionFacts(outFacts, preservedExactSan);
        const outVal = D.withSanitizedFor(
          D.opaque(tv.assumptionIds ? tv.assumptionIds.slice() : [], 'String', loc, tv.labels),
          outFacts
        );
        return { state, value: outVal };
      }

      // Fallback when replacement argument is a callback function (`str.replace(pat, fn)` /
      // `str.replaceAll(pat, fn)`): invoke `fn` synchronously with the exact ECMA-262
      // argument list `(match, p1, ..., pN, offset, string[, groups])` so sinks,
      // outer-variable mutations, positional captures, and named `groups` objects
      // all propagate cleanly.
      function runCallableReplace(initState) {
        return (async () => {
        let st = initState;
        const subMatchFacts = tvTainted
          ? TF.propagate('substring', tvFacts)
          : TF.trustedReplaceSummary(ctx.typeDB, tv, null, [''], false);
        const patMatchFacts = (reOk && patParsed && patParsed.ast && tvTainted)
          ? TF.factsFromRegexNode(patParsed.ast, patParsed.flags)
          : null;
        const matchArg = D.withSanitizedFor(
          D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels),
          TF.unionFacts(patMatchFacts, subMatchFacts)
        );
        const capBaseArg = D.withSanitizedFor(
          D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels),
          subMatchFacts
        );
        const offsetArg = D.interval(0, Infinity, loc, undefined, true);
        const undefArg = D.concrete(undefined, undefined, loc);
        let cbArgs;
        if (reOk && patParsed && patParsed.ast) {
          const grpNodes = RX.captureGroups(patParsed.ast);
          const optGroups = optionalCaptureGroupIndices(patParsed.ast);
          const capCount = patParsed.groupCount || 0;
          cbArgs = [matchArg];
          const namedFields = Object.create(null);
          let hasNamed = false;
          for (let gi = 1; gi <= capCount; gi++) {
            const gNode = grpNodes[gi];
            let capVal = capBaseArg;
            if (gNode && gNode.body && tvTainted) {
              const gFacts = TF.unionFacts(
                TF.factsFromRegexNode(gNode.body, patParsed.flags) || null,
                TF.propagate('substring', tvFacts)
              );
              if (gFacts) {
                capVal = D.withSanitizedFor(
                  D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels),
                  gFacts
                );
              }
            }
            if (optGroups.has(gi)) capVal = D.join(capVal, undefArg);
            cbArgs.push(capVal);
            if (gNode && gNode.name) {
              namedFields[gNode.name] = capVal;
              hasNamed = true;
            }
          }
          cbArgs.push(offsetArg, tv);
          if (hasNamed) {
            const grpId = siteObjId(ctx, st, instr, 'rcg');
            st = writeHeapCell(st, grpId, Object.freeze({
              kind: 'Object',
              fields: Object.freeze(namedFields),
              proto: null,
              typeName: null,
              origin: loc,
            }));
            cbArgs.push(D.objectRef(grpId, null, loc));
          }
        } else if (patIsString) {
          cbArgs = [matchArg, offsetArg, tv];
        } else {
          // Unknown/dynamic RegExp may have 0 or more capture groups (and named groups).
          const p1 = D.join(D.join(matchArg, offsetArg), undefArg);
          const p2 = D.join(D.join(matchArg, offsetArg), D.join(tv, undefArg));
          const p3 = D.join(D.join(offsetArg, tv), D.opaque([], 'Object', loc));
          cbArgs = [matchArg, p1, p2, p3];
        }
        const mayRepeat = isGlobalReplace || hasHeapRePat || (!patIsString && !reOk);
        let curState = st;
        let rvAcc = null;
        if (mayRepeat) {
          let iter = 0;
          while (true) {
            if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
              if (!rvAcc) rvAcc = D.top(loc);
              break;
            }
            const r = await invokeCalleeValue(
              ctx, curState, instr, replArg, D.concrete(undefined, undefined, loc),
              cbArgs, loc
            );
            const nextRv = rvAcc
              ? (iter === 0 ? D.join(rvAcc, r.value, ctx.typeDB) : D.widen(rvAcc, r.value, ctx.typeDB))
              : r.value;
            const nextState = iter === 0
              ? D.joinStates(curState, r.state, ctx.typeDB)
              : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
            const rvConv = rvAcc !== null && D.leq(nextRv, rvAcc, ctx.typeDB);
            const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
            rvAcc = nextRv;
            curState = nextState;
            if (rvConv && stConv) break;
            iter++;
          }
        } else {
          const r = await invokeCalleeValue(
            ctx, curState, instr, replArg, D.concrete(undefined, undefined, loc),
            cbArgs, loc
          );
          // ECMA-262 §22.2.5.8: a non-global `str.replace(pat, fn)` on a
          // non-concrete subject may match 0 times (leaving `curState`
          // untouched) or 1 time (`r.state`), so join both paths soundly.
          curState = D.joinStates(curState, r.state, ctx.typeDB);
          rvAcc = r.value;
        }
        st = curState;
        let rv = rvAcc;
        if (rv && (rv.kind === D.V.OBJECT || rv.kind === D.V.DISJUNCT)) {
          const cr = await coerceObjectToPrimitive(ctx, st, instr, rv, 'string', loc);
          st = cr.state;
          if (cr.threw || D.isDefiniteThrow(st)) {
            return { state: st, threw: true, thrownValue: D.pendingThrown(st) || D.opaque([], 'TypeError', loc) };
          }
          if (cr.value && cr.value.kind !== D.V.BOTTOM) rv = cr.value;
        } else if (isSymbolValue(rv)) {
          return { state: st, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        let outLabels = tv.labels || D.EMPTY_LABELS;
        const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        const reachedRv = collectReachableHeapTaint(st, rv ? [rv, rvAcc] : (rvAcc ? [rvAcc] : []));
        if (reachedRv.labels && reachedRv.labels.size > 0) outLabels = mergeLabelSets(outLabels, reachedRv.labels);
        for (const id of reachedRv.chainIds) if (outChain.indexOf(id) < 0) outChain.push(id);
        let outVal = D.opaque(outChain, 'String', loc, outLabels);
        if (outLabels.size > 0 && rv) {
          const effTvFacts = tvTainted ? tvFacts : TF.wholeContentFactsOfUntainted(ctx.typeDB, tv);
          let removedChars = null;
          if (isGlobalReplace && reOk && patParsed && patParsed.ast) {
            const atomCs = RX.globalRemovedCharSet(patParsed.ast, patParsed.flags);
            if (atomCs !== null) {
              let chars = '';
              for (let ci = 0; ci < TF.CHAR_TOKENS.length; ci++) {
                const ch = TF.CHAR_TOKENS[ci];
                if (RX.csHas(atomCs, ch.charCodeAt(0))) chars += ch;
              }
              if (chars.length > 0) removedChars = chars;
            }
          }
          if (effTvFacts || removedChars) {
            const cbFacts = TF.replaceCallbackFacts(ctx.typeDB, effTvFacts, rv, removedChars, isGlobalReplace);
            if (cbFacts) outVal = D.withSanitizedFor(outVal, cbFacts);
          }
        }
        return { state: st, value: outVal };
        })();
      }
      if (replArg && replArg.kind !== D.V.BOTTOM && isCallableValue(ctx, replArg)) {
        return runCallableReplace(state);
      }

      // Exact prefix/suffix preservation when replacing in a concrete string
      // with a concrete non-global RegExp and an Opaque replacement carrying
      // `strPattern` (per ECMA-262 GetSubstitution: segments without `$` in
      // `prefix`/`suffix` are emitted verbatim around the match span).
      if (tv && tv.kind === D.V.CONCRETE && typeof tv.value === 'string' &&
          reOk && !patParsed.flags.g && !patParsed.flags.y && !patReTampered &&
          replArg && replArg.kind === D.V.OPAQUE && replArg.strPattern &&
          !replIsCallable) {
        const reObj = nativeRegexFor(ctx, patReValue, tv.value, loc);
        if (reObj) {
          const match = reObj.exec(tv.value);
          reObj.lastIndex = 0;
          if (!match) return { state, value: tv };
          const before = tv.value.slice(0, match.index);
          const after = tv.value.slice(match.index + match[0].length);
          const rp = replArg.strPattern.prefix || '';
          const rs = replArg.strPattern.suffix || '';
          const pre = rp.indexOf('$') === -1 ? (before + rp) : before;
          const hasNamedGroups = RX.captureGroups(patParsed.ast).some(g => g && g.name);
          // Guard against dynamic middle ending in `$` (`$`+`&`/`0-9`/`<`) OR
          // ending in `$<` combining with `foo>` in `rs` when named groups exist.
          const rsSafe = rs.indexOf('$') === -1 &&
            (rs.length === 0 || !/^[&`'$<0-9]/.test(rs)) &&
            !(hasNamedGroups && rs.indexOf('>') !== -1);
          const suf = rsSafe ? (rs + after) : after;
          const outLbls = mergeLabelSets(tv.labels, replArg.labels);
          const outChain = (tv.assumptionIds || []).concat(replArg.assumptionIds || []);
          let outVal = Object.freeze(Object.assign({},
            D.opaque(outChain, 'String', loc, outLbls),
            (pre || suf) ? { strPattern: Object.freeze({ prefix: pre, suffix: suf }) } : {}
          ));
          // The result is `before + replacement + after` ONLY when `replArg`
          // is provably free of `$` substitution sequences (`$&`, `` $` ``,
          // `$'`, `$1`), which can splice template markup out of context.
          const replFacts = TF.factsOfValue(replArg);
          const replDollarFree = !!(replFacts && replFacts.has(TF.T_NUM));
          if (replDollarFree && outLbls.size > 0 && !(tv.labels && tv.labels.size > 0)) {
            outVal = D.withSanitizedFor(outVal, TF.concatAllFacts(ctx.typeDB, [
              D.concrete(before, 'string', loc), replArg, D.concrete(after, 'string', loc),
            ], null));
          }
          return { state, value: outVal };
        }
      }

      // Compute guaranteed removed characters for global non-sticky regex
      // replacements with a clean `$`-free string replacement (e.g.
      // `s.replace(/[<>&"']|[\x80-\uFFFF]/g, '')` or `s.replace(/<+/g, '')`).
      let globalCleanRemoved = null;
      if (isGlobalReplace && replIsCleanString && replArg.value.indexOf('$') === -1 &&
          reOk && patParsed && patParsed.ast && !patReTampered && tvTainted && tv.kind !== D.V.CONCRETE) {
        const atomCs = RX.globalRemovedCharSet(patParsed.ast, patParsed.flags);
        if (atomCs !== null) {
          let chars = '';
          for (let ci = 0; ci < TF.CHAR_TOKENS.length; ci++) {
            const ch = TF.CHAR_TOKENS[ci];
            if (RX.csHas(atomCs, ch.charCodeAt(0))) chars += ch;
          }
          if (chars.length > 0) globalCleanRemoved = chars;
        }
      }

      // Anchored start-of-string replacement (`s.replace(/^pat/, repl)` without
      // `/m` and without `$` substitution in `repl`): either `pat` fails to
      // match (result === `s`, keeping `tvFacts`) or it matches at index 0
      // (result === `repl + suffix(s)`). Joining both outcomes soundly
      // preserves prefix invariants (e.g. URL scheme safety on protocol upgrade)
      // through the general `TF.concatAllFacts` automaton.
      let anchoredPrefixSan = null;
      if (tvTainted && tvFacts && tvFacts.size > 0 && tv.kind !== D.V.CONCRETE &&
          reOk && !patReTampered && !patParsed.flags.m && !patParsed.flags.y &&
          replIsCleanString && replArg.value.indexOf('$') === -1) {
        const alts = RX.topAlternatives(patParsed.ast, patParsed.flags);
        if (alts && alts.length > 0 && alts.every(a => a && a.start)) {
          const tailFacts = TF.propagate('substring', tvFacts);
          let tailVal = D.opaque([], 'String', loc, tv.labels || D.EMPTY_LABELS);
          if (tailFacts && tailFacts.size > 0) tailVal = D.withSanitizedFor(tailVal, tailFacts);
          const matchedFacts = TF.concatAllFacts(ctx.typeDB, [
            D.concrete(replArg.value, 'string', loc),
            tailVal,
          ], null);
          if (matchedFacts && matchedFacts.size > 0) {
            const shared = new Set();
            for (const tok of tvFacts) {
              if (matchedFacts.has(tok)) shared.add(tok);
            }
            if (shared.size > 0) anchoredPrefixSan = D.freezeSet(shared);
          }
        }
      }

      let keepFreshExpando = false;
      if (tv && tv.freshExpando && !replIsCallable && reOk && patParsed && patParsed.ast &&
          replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string' &&
          !(replArg.labels && replArg.labels.size > 0)) {
        const expAtomCs = RX.atomSet(patParsed.ast, patParsed.flags);
        if (expAtomCs !== null) {
          let matchesDigit = false;
          for (let cp = 48; cp <= 57; cp++) {
            if (RX.csHas(expAtomCs, cp)) { matchesDigit = true; break; }
          }
          if (!matchesDigit) keepFreshExpando = true;
        }
      }

      // Exact prefix advancement for anchored start-of-string quantifier
      // replacements (`s.replace(/^C+/, repl)` / `s.replace(/^C*/, repl)` without
      // `/m` or `/y` and with a `$`-free concrete replacement): walk `tvStaticPrefix`
      // while characters belong to `C`; if a character strictly inside `tvStaticPrefix`
      // is outside `C`, the match boundary is fixed regardless of the unknown tail.
      if (tvStaticPrefix && reOk && !patReTampered && !patParsed.flags.m && !patParsed.flags.y &&
          !replIsCallable && replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string' &&
          replArg.value.indexOf('$') === -1) {
        let rNode = patParsed.ast;
        while (rNode && rNode.type === 'group' && !rNode.capture) rNode = rNode.body;
        if (rNode && rNode.type === 'seq' && rNode.items.length === 2 &&
            rNode.items[0].type === 'assert' && rNode.items[0].kind === 'start' &&
            rNode.items[1].type === 'quant' && !rNode.items[1].lazy &&
            rNode.items[1].max === Infinity && (rNode.items[1].min === 0 || rNode.items[1].min === 1)) {
          const atomCs = RX.atomSet(rNode.items[1].body, patParsed.flags);
          if (atomCs !== null) {
            const uMode = !!(patParsed.flags.u || patParsed.flags.v);
            let pos = 0;
            let cnt = 0;
            let hitEnd = false;
            while (pos < tvStaticPrefix.length) {
              if (uMode && pos === tvStaticPrefix.length - 1) {
                const cu = tvStaticPrefix.charCodeAt(pos);
                if (cu >= 0xD800 && cu <= 0xDBFF) { hitEnd = true; break; }
              }
              const cp = uMode ? tvStaticPrefix.codePointAt(pos) : tvStaticPrefix.charCodeAt(pos);
              if (!RX.csHas(atomCs, cp)) break;
              pos += (uMode && cp > 0xFFFF) ? 2 : 1;
              cnt++;
            }
            if (!hitEnd && pos < tvStaticPrefix.length) {
              if (cnt < rNode.items[1].min) {
                return { state, value: tv };
              }
              const nextPre = replArg.value + tvStaticPrefix.slice(pos);
              const nextSuf = (tv.strPattern && typeof tv.strPattern.suffix === 'string') ? tv.strPattern.suffix : '';
              const outLbls = mergeLabelSets(tv.labels, replArg.labels);
              const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
              if (replArg.assumptionIds) {
                for (const id of replArg.assumptionIds) outChain.push(id);
              }
              let outVal = Object.freeze(Object.assign({},
                D.opaque(outChain, 'String', loc, outLbls),
                (nextPre || nextSuf) ? { strPattern: Object.freeze({ prefix: nextPre, suffix: nextSuf }) } : {},
                keepFreshExpando ? { freshExpando: true } : {}
              ));
              let outFacts = (outLbls.size > 0 && replIsCleanString)
                ? TF.replaceFacts(tvFacts, globalCleanRemoved, [replArg.value], !!globalCleanRemoved)
                : null;
              if (preservedExactSan) outFacts = TF.unionFacts(outFacts, preservedExactSan);
              if (anchoredPrefixSan) outFacts = TF.unionFacts(outFacts, anchoredPrefixSan);
              if (outFacts) outVal = D.withSanitizedFor(outVal, outFacts);
              return { state, value: outVal };
            }
          }
        }
      }

      // Sound prefix preservation for unanchored regex replacements when the
      // pattern's non-nullable FIRST character set cannot appear anywhere inside
      // `tvStaticPrefix` (e.g. `/[\n\r\t]+/g` on `"javascript:alert(" + q`):
      // any match begins at or after `tvStaticPrefix.length`, so `tvStaticPrefix`
      // is invariant.
      if (tvStaticPrefix && reOk && !patReTampered && !patParsed.flags.y && !replIsCallable) {
        const firstInfo = evalRegexFirstSet(patParsed.ast, patParsed.flags);
        if (firstInfo && !firstInfo.nullable) {
          const uMode = !!(patParsed.flags.u || patParsed.flags.v);
          let prefixCanMatch = false;
          if (uMode) {
            const lastCu = tvStaticPrefix.charCodeAt(tvStaticPrefix.length - 1);
            if (lastCu >= 0xD800 && lastCu <= 0xDBFF) {
              prefixCanMatch = true;
            } else {
              for (const ch of tvStaticPrefix) {
                if (RX.csHas(firstInfo.cs, ch.codePointAt(0))) { prefixCanMatch = true; break; }
              }
            }
          } else {
            for (let pi = 0; pi < tvStaticPrefix.length; pi++) {
              if (RX.csHas(firstInfo.cs, tvStaticPrefix.charCodeAt(pi))) { prefixCanMatch = true; break; }
            }
          }
          if (!prefixCanMatch) {
            const outLbls = mergeLabelSets(tv.labels, replArg && replArg.labels);
            const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
            if (replArg && replArg.assumptionIds) {
              for (const id of replArg.assumptionIds) outChain.push(id);
            }
            let outVal = Object.freeze(Object.assign({},
              D.opaque(outChain, 'String', loc, outLbls),
              { strPattern: Object.freeze({ prefix: tvStaticPrefix, suffix: '' }) },
              keepFreshExpando ? { freshExpando: true } : {}
            ));
            let outFacts = (outLbls.size > 0 && replIsCleanString && replArg.value.indexOf('$') === -1)
              ? TF.replaceFacts(tvFacts, globalCleanRemoved, [replArg.value], !!globalCleanRemoved)
              : null;
            if (preservedExactSan) outFacts = TF.unionFacts(outFacts, preservedExactSan);
            if (anchoredPrefixSan) outFacts = TF.unionFacts(outFacts, anchoredPrefixSan);
            if (outFacts) outVal = D.withSanitizedFor(outVal, outFacts);
            return { state, value: outVal };
          }
        }
      }
      if (keepFreshExpando) {
        const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        if (replArg.assumptionIds) for (const id of replArg.assumptionIds) outChain.push(id);
        const base = D.opaque(outChain, 'String', loc, tv.labels);
        return { state, value: Object.freeze(Object.assign({}, base, { freshExpando: true })) };
      }
      const computePreservedDomTokensReplace = () => {
        if (!tv || tv.kind === D.V.CONCRETE) return null;
        const tvHasDt = !!(tv.domTokens || (tv.kind === D.V.DISJUNCT && D.disjunctVariants(tv).some(x => x && x.domTokens)));
        if (!tvHasDt) return null;
        const tvDt = D.domTokensFromValue(tv, false);
        if (!tvDt) return null;
        if (!replArg || replArg.kind !== D.V.CONCRETE || typeof replArg.value !== 'string' ||
            replArg.value.length === 0 || replArg.value.indexOf('$') !== -1 || replIsCallable) {
          return null;
        }
        const rs = replArg.value;
        if (!/^[ \t\n\f\r]/.test(rs) || !/[ \t\n\f\r]$/.test(rs)) return null;
        const patBoundedAsciiWs = (() => {
          if (patIsString) {
            return patArg.value.length > 0 && /^[ \t\n\f\r]/.test(patArg.value) && /[ \t\n\f\r]$/.test(patArg.value);
          }
          if (!patArg || hasHeapRePat || reOk) return false;
          const pvs = D.disjunctVariants(patArg);
          let any = false;
          for (let i = 0; i < pvs.length; i++) {
            const pv = pvs[i];
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            any = true;
            if (pv.kind === D.V.CONCRETE && typeof pv.value === 'string' &&
                pv.value.length > 0 && /^[ \t\n\f\r]/.test(pv.value) && /[ \t\n\f\r]$/.test(pv.value)) {
              continue;
            }
            if (pv.kind === D.V.ONE_OF && pv.typeName === 'string' && Array.isArray(pv.values) && pv.values.length > 0 &&
                pv.values.every(s => typeof s === 'string' && s.length > 0 && /^[ \t\n\f\r]/.test(s) && /[ \t\n\f\r]$/.test(s))) {
              continue;
            }
            if (pv.kind === D.V.OPAQUE && pv.typeName === 'String' && pv.strPattern &&
                typeof pv.strPattern.prefix === 'string' && /^[ \t\n\f\r]/.test(pv.strPattern.prefix) &&
                typeof pv.strPattern.suffix === 'string' && /[ \t\n\f\r]$/.test(pv.strPattern.suffix)) {
              continue;
            }
            return false;
          }
          return any;
        })();
        if (!patBoundedAsciiWs) return null;
        const dt = D.mergeDomTokens(tvDt, D.domTokensFromString(rs));
        const rFirst = rs[0];
        const rLast = rs[rs.length - 1];
        const tvAllStartWith = (ch) => {
          const tvs = D.disjunctVariants(tv);
          let any = false;
          for (let i = 0; i < tvs.length; i++) {
            const vv = tvs[i];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            any = true;
            if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string' && vv.value.startsWith(ch)) continue;
            if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
                vv.values.every(s => typeof s === 'string' && s.startsWith(ch))) continue;
            if (vv.kind === D.V.OPAQUE && vv.strPattern && typeof vv.strPattern.prefix === 'string' &&
                vv.strPattern.prefix.startsWith(ch)) continue;
            return false;
          }
          return any;
        };
        const tvAllEndWith = (ch) => {
          const tvs = D.disjunctVariants(tv);
          let any = false;
          for (let i = 0; i < tvs.length; i++) {
            const vv = tvs[i];
            if (!vv || vv.kind === D.V.BOTTOM) continue;
            any = true;
            if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string' && vv.value.endsWith(ch)) continue;
            if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
                vv.values.every(s => typeof s === 'string' && s.endsWith(ch))) continue;
            if (vv.kind === D.V.OPAQUE && vv.strPattern && typeof vv.strPattern.suffix === 'string' &&
                vv.strPattern.suffix.endsWith(ch)) continue;
            return false;
          }
          return any;
        };
        const pre = tvAllStartWith(rFirst) ? rFirst : '';
        const suf = tvAllEndWith(rLast) ? rLast : '';
        return { dt, pre, suf };
      };
      const domTokReplaceInfo = computePreservedDomTokensReplace();
      const cleanReplPreserves = !!(replIsCleanString && replArg.value.indexOf('$') === -1 &&
        tvTainted && tvFacts && tvFacts.size > 0 && tv.kind !== D.V.CONCRETE &&
        (patIsString || (reOk && !patReTampered)));
      if (preservedExactSan || globalCleanRemoved || anchoredPrefixSan || cleanReplPreserves || domTokReplaceInfo) {
        const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        if (replArg && replArg.assumptionIds) for (const id of replArg.assumptionIds) outChain.push(id);
        const outLbls = mergeLabelSets(tv.labels || D.EMPTY_LABELS, replArg && replArg.labels);
        let outVal = D.opaque(outChain, 'String', loc, outLbls);
        if (domTokReplaceInfo) {
          const patch = { domTokens: domTokReplaceInfo.dt };
          if (domTokReplaceInfo.pre || domTokReplaceInfo.suf) {
            patch.strPattern = Object.freeze({ prefix: domTokReplaceInfo.pre, suffix: domTokReplaceInfo.suf });
          }
          outVal = Object.freeze(Object.assign({}, outVal, patch));
        }
        let outFacts = (globalCleanRemoved || cleanReplPreserves)
          ? TF.replaceFacts(tvFacts, globalCleanRemoved, [replArg.value], !!globalCleanRemoved)
          : null;
        if (preservedExactSan) outFacts = TF.unionFacts(outFacts, preservedExactSan);
        if (anchoredPrefixSan) outFacts = TF.unionFacts(outFacts, anchoredPrefixSan);
        if (outFacts) outVal = D.withSanitizedFor(outVal, outFacts);
        return { state, value: outVal };
      }
      if (hasHeapRePat) {
        let outLabels = tv.labels || D.EMPTY_LABELS;
        const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        if (replArg && replArg.labels && replArg.labels.size > 0) outLabels = mergeLabelSets(outLabels, replArg.labels);
        if (replArg && replArg.assumptionIds) for (const id of replArg.assumptionIds) outChain.push(id);
        return { state, value: D.opaque(outChain, 'String', loc, outLabels) };
      }
    }
    return null;
  }

  return { handle };
}

module.exports = { createStringReplaceBuiltins };

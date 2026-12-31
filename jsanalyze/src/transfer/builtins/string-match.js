// transfer/builtins/string-match.js — RegExp.prototype.test / exec,
// String.prototype.search / match / matchAll, and String.raw builtin transfer
// handlers. Strictly iterative, catch-free.

'use strict';

const { REASONS } = require('../../assumptions.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');
const RX = require('../../regex.js');

function createStringMatchBuiltins(deps, helpers) {
  const {
    mergeLabelSets,
    unwrapPromiseValue,
    collectReachableHeapTaint,
    coerceObjectToPrimitive,
    allocSourceSym,
    allocChildSym,
    extractValueFormula,
    formulaForValue,
    parseSimpleCaptureRegex,
    writeHeapField,
    writeHeapCell,
    siteObjId,
    markMayThrow,
    inspectArrayCell,
    allocArrayFromValues,
  } = deps;
  const {
    concreteToString,
    isNumericCoercionThrow,
    optionalCaptureGroupIndices,
    nativeRegexFor,
    resolveRegexTarget,
    collectRegExpHeapCells,
    updateRegExpCellLastIndex,
    regexTestPredicate,
    allocRegExpIterator,
    attachMatchMetadata,
  } = helpers;

  function readConcreteLastIndex(heap, objId, cell, loc) {
    if (!cell) {
      return { exact: false, threw: false, idx: 0, prevVal: null };
    }
    if (heap && objId) D.noteAuxMetaRead(heap, objId, D.AUX_META_IS_SUMMARY);
    if (cell.isSummary || D.cellMeta(cell, 'widened') ||
        D.cellMeta(cell, 'computedWrite') || D.cellMeta(cell, 'opaqueSource')) {
      return { exact: false, threw: false, idx: 0, prevVal: null };
    }
    if (cell.getters && Object.prototype.hasOwnProperty.call(cell.getters, 'lastIndex')) {
      return { exact: false, threw: false, idx: 0, prevVal: null };
    }
    const liVal = (cell.fields && Object.prototype.hasOwnProperty.call(cell.fields, 'lastIndex'))
      ? unwrapPromiseValue(cell.fields.lastIndex)
      : D.concrete(0, 'number', loc);
    if (isNumericCoercionThrow(liVal)) {
      return { exact: false, threw: true, idx: 0, prevVal: liVal };
    }
    if (liVal && liVal.kind === D.V.CONCRETE &&
        (typeof liVal.value === 'number' || typeof liVal.value === 'string' ||
         typeof liVal.value === 'boolean' || liVal.value === null || liVal.value === undefined)) {
      const num = Number(liVal.value);
      const idx = (Number.isNaN(num) || num <= 0)
        ? 0
        : (num >= 9007199254740991 ? 9007199254740991 : Math.trunc(num));
      return { exact: true, threw: false, idx, prevVal: liVal };
    }
    return { exact: false, threw: false, idx: 0, prevVal: liVal };
  }

  function writeLastIndex(ctx, state, objId, prevVal, nextNum, weak, loc) {
    const nextVal = D.concrete(nextNum, 'number', loc);
    const finalVal = (weak && prevVal) ? D.join(prevVal, nextVal, ctx.typeDB) : nextVal;
    return writeHeapField(state, objId, 'lastIndex', finalVal);
  }

  function handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 9c. RegExp.prototype.test(str): concrete eval + sound SMT string-theory predicates ---
    const testReTarget = m === 'test' ? resolveRegexTarget(state, tv) : null;
    if (m === 'test' && testReTarget) {
      const reValObj = testReTarget.value;
      const parsed = RX.parseValue(reValObj);
      const strArg = unwrapPromiseValue(effectiveArgs[0]);
      const isStateful = !!(parsed && parsed.ok && RX.isStateful(parsed.flags));
      const isStatefulCell = !!(testReTarget.objId && testReTarget.cell && isStateful);
      if (!testReTarget.objId && isStateful) {
        if (!ctx.tamper.mutatedLastIndexRegexes) ctx.tamper.mutatedLastIndexRegexes = new Set();
        ctx.tamper.mutatedLastIndexRegexes.add(reValObj);
      }
      // The program replaced `test` (on this regex or on the prototype;
      // recorded by the worklist): the builtin's meaning does not apply.
      if ((ctx.tamper.methodNames && ctx.tamper.methodNames.has('test')) ||
          (ctx.tamper.receivers && ctx.tamper.receivers.has(reValObj))) {
        if (isStatefulCell) state = updateRegExpCellLastIndex(ctx, state, tv, 'test', weak, loc);
        return { state, value: D.opaque((strArg && strArg.assumptionIds) || [], 'Boolean', loc) };
      }
      // Exact stateful `/g` or `/y` stepping when `lastIndex` and subject are both concrete.
      if (isStatefulCell && strArg && parsed && parsed.ok) {
        const liInfo = readConcreteLastIndex(state.heap, testReTarget.objId, testReTarget.cell, loc);
        if (liInfo.threw) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (liInfo.exact && strArg.kind === D.V.CONCRETE &&
            (typeof strArg.value === 'string' || strArg.value === null || strArg.value === undefined ||
             typeof strArg.value === 'number' || typeof strArg.value === 'boolean' || typeof strArg.value === 'bigint')) {
          const s = typeof strArg.value === 'string' ? strArg.value : String(strArg.value);
          if (liInfo.idx > s.length) {
            state = writeLastIndex(ctx, state, testReTarget.objId, liInfo.prevVal, 0, weak, loc);
            let bv = D.concrete(false, 'boolean', loc, strArg.labels);
            if (strArg.assumptionIds && strArg.assumptionIds.length > 0) bv = D.withAssumptionIds(bv, strArg.assumptionIds);
            return { state, value: bv };
          }
          const reObj = nativeRegexFor(ctx, reValObj, s, loc);
          if (reObj) {
            reObj.lastIndex = liInfo.idx;
            const res = reObj.test(s);
            const nextLi = reObj.lastIndex;
            reObj.lastIndex = 0;
            state = writeLastIndex(ctx, state, testReTarget.objId, liInfo.prevVal, nextLi, weak, loc);
            let bv = D.concrete(res, 'boolean', loc, strArg.labels);
            if (strArg.assumptionIds && strArg.assumptionIds.length > 0) bv = D.withAssumptionIds(bv, strArg.assumptionIds);
            return { state, value: bv };
          }
        }
      }
      // Stateless regex over Concrete, OneOf, Opaque(strPattern), or Disjunct of them (ReDoS-gated).
      // Per ECMA-262 §22.2.7.2.1 (RegExpBuiltinExec), a global non-sticky (/g, !y) regex whose
      // match fails from lastIndex=0 cannot match from any lastIndex >= 0 (modulo mid-surrogate
      // lastIndex under /u or /v), so definite non-matches fold soundly to `false` regardless of
      // prior `lastIndex`.
      if (strArg && parsed && parsed.ok && !parsed.flags.y) {
        const isGlobalOnly = !!parsed.flags.g;
        const hasUnicodeFlag = !!(parsed.flags.u || parsed.flags.v);
        const variants = D.disjunctVariants(strArg);
        if (variants.length > 0) {
          const fpCell = state && state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
          const fnToStringTampered = !!(
            (ctx.tamper.methodNames && ctx.tamper.methodNames.has('toString')) ||
            (fpCell && ((fpCell.fields && fpCell.fields.toString) || D.cellMeta(fpCell, 'computedWrite')))
          );
          const toConcreteTestStr = (v) => {
            if (v.kind === D.V.CONCRETE) {
              if (typeof v.value === 'string') return v.value;
              if (v.value === null || v.value === undefined ||
                  typeof v.value === 'number' || typeof v.value === 'boolean' || typeof v.value === 'bigint') {
                return String(v.value);
              }
              return null;
            }
            if (!fnToStringTampered) {
              if (v.kind === D.V.BOUND_METHOD && typeof v.methodName === 'string' && v.methodName.length > 0) {
                return 'function ' + v.methodName + '() { [native code] }';
              }
              if (v.kind === D.V.OPAQUE && !v.typeNames && v.typeName) {
                const td = ctx.typeDB && ctx.typeDB.types && ctx.typeDB.types[v.typeName];
                const bn = td && (td.call || td.construct) ? TDB.builtinNameOf(ctx.typeDB, v) : null;
                if (bn) return 'function ' + bn + '() { [native code] }';
              }
            }
            return null;
          };
          const outBools = [];
          let allDecided = true;
          for (let vi = 0; vi < variants.length; vi++) {
            const v = variants[vi];
            if (!v || v.kind === D.V.BOTTOM) continue;
            const cStr = toConcreteTestStr(v);
            if (cStr !== null) {
              if (isGlobalOnly && hasUnicodeFlag && /[\uD800-\uDFFF]/.test(cStr)) {
                allDecided = false; break;
              }
              const reObj = nativeRegexFor(ctx, reValObj, cStr, loc);
              if (!reObj) { allDecided = false; break; }
              const res = reObj.test(cStr);
              reObj.lastIndex = 0;
              if (isGlobalOnly && res) { allDecided = false; break; }
              let bv = D.concrete(res, 'boolean', loc, v.labels);
              if (v.assumptionIds && v.assumptionIds.length > 0) bv = D.withAssumptionIds(bv, v.assumptionIds);
              outBools.push(bv);
            } else if (v.kind === D.V.ONE_OF && v.typeName === 'string' &&
                Array.isArray(v.values) && v.values.length > 0) {
              for (let oi = 0; oi < v.values.length; oi++) {
                const sv = v.values[oi];
                if (typeof sv !== 'string') { allDecided = false; break; }
                if (isGlobalOnly && hasUnicodeFlag && /[\uD800-\uDFFF]/.test(sv)) {
                  allDecided = false; break;
                }
                const reObj = nativeRegexFor(ctx, reValObj, sv, loc);
                if (!reObj) { allDecided = false; break; }
                const res = reObj.test(sv);
                reObj.lastIndex = 0;
                if (isGlobalOnly && res) { allDecided = false; break; }
                let bv = D.concrete(res, 'boolean', loc, v.labels);
                if (v.assumptionIds && v.assumptionIds.length > 0) bv = D.withAssumptionIds(bv, v.assumptionIds);
                outBools.push(bv);
              }
              if (!allDecided) break;
            } else if (v.kind === D.V.OPAQUE) {
              const pieces = !(isGlobalOnly && hasUnicodeFlag) ? D.extractConcatPiecesForRefutation(v) : null;
              if (pieces && RX.concatPiecesTestRefuted(parsed, pieces)) {
                let fv = D.concrete(false, 'boolean', loc, v.labels);
                if (v.assumptionIds && v.assumptionIds.length > 0) fv = D.withAssumptionIds(fv, v.assumptionIds);
                outBools.push(fv);
              } else if (v.domTokens && !(isGlobalOnly && hasUnicodeFlag) &&
                  RX.tokenSetTestRefuted(parsed, v.domTokens)) {
                let fv = D.concrete(false, 'boolean', loc, v.labels);
                if (v.assumptionIds && v.assumptionIds.length > 0) fv = D.withAssumptionIds(fv, v.assumptionIds);
                outBools.push(fv);
              } else if (!isGlobalOnly && v.strPattern &&
                  typeof v.strPattern.prefix === 'string' && v.strPattern.prefix.length > 0 &&
                  !parsed.flags.m) {
                if (RX.prefixTestRefuted(parsed, v.strPattern.prefix)) {
                  let fv = D.concrete(false, 'boolean', loc, v.labels);
                  if (v.assumptionIds && v.assumptionIds.length > 0) fv = D.withAssumptionIds(fv, v.assumptionIds);
                  outBools.push(fv);
                } else if (RX.isSuffixInsensitive(parsed.ast)) {
                  const reObj = nativeRegexFor(ctx, reValObj, v.strPattern.prefix, loc);
                  if (reObj) {
                    const res = reObj.test(v.strPattern.prefix);
                    reObj.lastIndex = 0;
                    if (res) {
                      let tvBool = D.concrete(true, 'boolean', loc, v.labels);
                      if (v.assumptionIds && v.assumptionIds.length > 0) tvBool = D.withAssumptionIds(tvBool, v.assumptionIds);
                      outBools.push(tvBool);
                    } else {
                      allDecided = false; break;
                    }
                  } else {
                    allDecided = false; break;
                  }
                } else {
                  allDecided = false; break;
                }
              } else {
                allDecided = false; break;
              }
            } else {
              allDecided = false;
              break;
            }
          }
          if (allDecided && outBools.length > 0) {
            if (isStatefulCell) {
              const prevLi = testReTarget.cell.fields && testReTarget.cell.fields.lastIndex;
              state = writeLastIndex(ctx, state, testReTarget.objId, prevLi, 0, weak, loc);
            }
            let joined = D.joinMany(outBools, ctx.typeDB);
            if (strArg.assumptionIds && strArg.assumptionIds.length > 0) {
              joined = D.withAssumptionIds(joined, strArg.assumptionIds);
            }
            return { state, value: joined };
          }
        }
      }
      if (isStatefulCell) {
        state = updateRegExpCellLastIndex(ctx, state, tv, 'test', weak, loc, true);
      }
      const strF = strArg ? formulaForValue(ctx, strArg, loc) : null;
      if (parsed && parsed.ok && strF && strF.stringResult) {
        const predF = regexTestPredicate(parsed, strF);
        if (predF && !predF.incompatible) {
          return {
            state,
            value: D.withFormula(D.opaque(strArg.assumptionIds || [], 'Boolean', loc), predF),
          };
        }
        // A finite language too large to expand: the branch carries no
        // formula (kept feasible both ways), and that is recorded.
        if (!RX.isStateful(parsed.flags) && !parsed.flags.m && ctx.assumptions) {
          const lb = RX.finiteLanguageBound(RX.guardSummary(parsed).body);
          if (Number.isFinite(lb) && lb > RX.REGEX_FINITE_LANGUAGE_LIMIT) {
            ctx.assumptions.raise(
              REASONS.UNSOLVABLE_MATH,
              'regex test over a finite language of ' + lb + ' strings not expanded into a path formula: exceeds ' +
                'REGEX_FINITE_LANGUAGE_LIMIT (' + RX.REGEX_FINITE_LANGUAGE_LIMIT + ')',
              loc
            );
          }
        }
      }
      return { state, value: D.opaque((strArg && strArg.assumptionIds) || [], 'Boolean', loc) };
    }
    if (m === 'test' && collectRegExpHeapCells(state, tv)) {
      const strArg = unwrapPromiseValue(effectiveArgs[0]);
      const testUntampered = !(ctx.tamper.methodNames && ctx.tamper.methodNames.has('test'));
      state = updateRegExpCellLastIndex(ctx, state, tv, 'test', weak, loc, testUntampered);
      return { state, value: D.opaque((strArg && strArg.assumptionIds) || [], 'Boolean', loc) };
    }

    // --- 9d. String.raw(template, ...substitutions) tagged template builtin ---
    if (TDB.builtinNameOf(ctx.typeDB, tv) === 'String' && m === 'raw') {
      const tplArg = unwrapPromiseValue(effectiveArgs[0]);
      if (tplArg && tplArg.kind === D.V.OBJECT && tplArg.objId) {
        const tplCell = D.overlayGet(state.heap, tplArg.objId);
        let rawCell = tplCell;
        if (tplCell && tplCell.fields && tplCell.fields.raw &&
            tplCell.fields.raw.kind === D.V.OBJECT && tplCell.fields.raw.objId) {
          rawCell = D.overlayGet(state.heap, tplCell.fields.raw.objId) || tplCell;
        }
        if (rawCell && rawCell.fields) {
          const info = inspectArrayCell(rawCell);
          if (info.exactLen !== null && info.numKeys.length === info.exactLen) {
            return (async () => {
              const seq = [];
              for (let i = 0; i < info.exactLen; i++) {
                const rawPart = info.fields[String(i)] !== undefined
                  ? info.fields[String(i)]
                  : D.concrete(undefined, undefined, loc);
                seq.push(rawPart);
                if (i + 1 < info.exactLen && i + 1 < effectiveArgs.length) {
                  const subPart = unwrapPromiseValue(effectiveArgs[i + 1]);
                  seq.push(subPart !== undefined ? subPart : D.concrete(undefined, undefined, loc));
                }
              }
              const coercedSeq = [];
              let labels = D.EMPTY_LABELS;
              const chainIds = [];
              let allConcrete = true;
              const concreteParts = [];
              let curF = null;
              let allFormulas = true;
              for (let si = 0; si < seq.length; si++) {
                let item = seq[si];
                if (item && (item.kind === D.V.OBJECT || item.kind === D.V.DISJUNCT)) {
                  const cr = await coerceObjectToPrimitive(ctx, state, instr, item, 'string', loc);
                  state = cr.state;
                  if (cr.threw || D.isDefiniteThrow(state)) {
                    return { state, threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                  }
                  const origReached = collectReachableHeapTaint(state, [item]);
                  if (origReached.labels && origReached.labels.size > 0) labels = mergeLabelSets(labels, origReached.labels);
                  for (const id of origReached.chainIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
                  if (cr.value && cr.value.kind !== D.V.BOTTOM) item = cr.value;
                }
                const itemReached = collectReachableHeapTaint(state, item ? [item] : []);
                if (itemReached.labels && itemReached.labels.size > 0) labels = mergeLabelSets(labels, itemReached.labels);
                for (const id of itemReached.chainIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
                const cs = concreteToString(item);
                if (cs) {
                  if (cs.threw) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                  concreteParts.push(cs.str);
                  const strItem = D.concrete(cs.str, 'string', loc, item.labels);
                  coercedSeq.push(item.sanitizedFor ? D.withSanitizedFor(strItem, item.sanitizedFor) : strItem);
                  if (allFormulas) {
                    const sf = SMT.mkConst(cs.str);
                    curF = curF ? SMT.mkConcat(curF, sf) : sf;
                  }
                } else {
                  allConcrete = false;
                  coercedSeq.push(item);
                  const ef = extractValueFormula(item);
                  if (ef && ef.stringResult) {
                    curF = curF ? SMT.mkConcat(curF, ef) : ef;
                  } else {
                    allFormulas = false;
                  }
                }
              }
              // The result is the concatenation of the raw chunks and the
              // substitutions: its sanitizer facts come from the one
              // string-building path.
              const rawFacts = allConcrete && labels.size === 0
                ? null
                : TF.concatAllFacts(ctx.typeDB, coercedSeq, null);
              if (allConcrete) {
                let out = D.concrete(concreteParts.join(''), 'string', loc, labels);
                if (chainIds.length > 0) out = D.withAssumptionIds(out, chainIds);
                return { state, value: out };
              }
              let out = D.opaque(chainIds, 'String', loc, labels);
              if (allFormulas && curF) out = D.withFormula(out, curF);
              if (rawFacts) out = D.withSanitizedFor(out, rawFacts);
              return { state, value: out };
            })();
          }
        }
      }
    }

    // --- 10. RegExp.prototype.exec / String.prototype.match / matchAll:
    //     (a) Exact cookie-name extraction from `document.cookie`,
    //     (b) Concrete folding for constant string + RegExp (with .index/.input/.indices),
    //     (c) Symbolic capture-group virtual decoder (`__re_<id>`) with sound
    //         character-class sanitization and named `.groups` support. ---
    const regexInfoOf = (v) => {
      const tgt = resolveRegexTarget(state, v);
      if (!tgt) return null;
      const src = RX.regexSourceOf(tgt.value);
      return { pattern: src.pattern, flags: src.flags, value: tgt.value, objId: tgt.objId, cell: tgt.cell };
    };

    const tvReInfo = (m === 'exec' || m === '@@matchAll') ? regexInfoOf(tv) : null;

    if (m === '@@matchAll' && !tvReInfo) {
      if ((tv.kind === D.V.CONCRETE && !(tv.value && typeof tv.value === 'object')) ||
          tv.kind === D.V.INTERVAL || tv.kind === D.V.STR_PATTERN ||
          (tv.kind === D.V.OPAQUE && (tv.typeName === 'String' || tv.typeName === 'Number' ||
            tv.typeName === 'Boolean' || tv.typeName === 'BigInt' || tv.typeName === 'Symbol'))) {
        return { state, value: D.bottom(), threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      const strArg = unwrapPromiseValue(effectiveArgs[0]);
      const strLabels = (strArg && strArg.labels) || D.EMPTY_LABELS;
      const chainIds = (strArg && strArg.assumptionIds) ? strArg.assumptionIds.slice() : [];
      let fullVal = D.opaque(chainIds, 'String', loc, strLabels);
      if (strLabels.size > 0) fullVal = D.withSanitizedFor(fullVal, TF.propagate('substring', TF.factsOfValue(strArg)));
      const arr = allocArrayFromValues(ctx, state, instr, 'hrma', [fullVal], null, loc);
      state = arr.state;
      state = writeHeapField(state, arr.ref.objId, 'index', D.interval(0, Infinity, loc, undefined, true));
      state = writeHeapField(state, arr.ref.objId, 'input', strArg || D.opaque([], 'String', loc));
      return allocRegExpIterator(ctx, state, instr, 'rmallu', [arr.ref], false, loc);
    }

    if (m === 'exec' && !tvReInfo &&
        (collectRegExpHeapCells(state, tv) || (tv.kind === D.V.OPAQUE && tv.typeName === 'RegExp'))) {
      const strArg = unwrapPromiseValue(effectiveArgs[0]);
      if (collectRegExpHeapCells(state, tv)) {
        state = updateRegExpCellLastIndex(ctx, state, tv, 'exec', weak, loc);
      }
      const strLabels = (strArg && strArg.labels) || D.EMPTY_LABELS;
      const chainIds = (strArg && strArg.assumptionIds) ? strArg.assumptionIds.slice() : [];
      let fullVal = D.opaque(chainIds, 'String', loc, strLabels);
      if (strLabels.size > 0) fullVal = D.withSanitizedFor(fullVal, TF.propagate('substring', TF.factsOfValue(strArg)));
      const anyCapVal = D.disjunct([fullVal, D.concrete(undefined, undefined, loc)], loc);
      const arr = allocArrayFromValues(ctx, state, instr, 'hre', [fullVal], null, loc, {
        lengthVal: D.interval(1, Infinity, loc, undefined, true),
        anyElem: anyCapVal,
        widened: true,
      });
      state = arr.state;
      const inputVal = (strArg && (strArg.typeName === 'String' || strArg.kind === D.V.STR_PATTERN ||
          (strArg.kind === D.V.CONCRETE && typeof strArg.value === 'string')))
        ? strArg
        : D.opaque(chainIds, 'String', loc, strLabels);
      state = writeHeapField(state, arr.ref.objId, 'index', D.interval(0, Infinity, loc, undefined, true));
      state = writeHeapField(state, arr.ref.objId, 'input', inputVal);
      state = writeHeapField(state, arr.ref.objId, 'groups',
        D.disjunct([D.concrete(undefined, undefined, loc), D.opaque(chainIds, 'Object', loc, strLabels)], loc));
      return { state, value: D.disjunct([arr.ref, D.concrete(null, 'null', loc)], loc) };
    }

    if (m === 'search' &&
        (tv.typeName === 'String' || (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
         (tv.kind === D.V.ONE_OF && tv.typeName === 'string'))) {
      const searchArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      const mergedLabels = mergeLabelSets(tv.labels, searchArg && searchArg.labels);
      const chainIds = [];
      if (tv.assumptionIds) for (const id of tv.assumptionIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
      if (searchArg && searchArg.assumptionIds) for (const id of searchArg.assumptionIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
      let searchReVal = null;
      let searchReTampered = false;
      const reInfo = searchArg ? regexInfoOf(searchArg) : null;
      if (reInfo) {
        searchReVal = reInfo.value;
        searchReTampered = !!(ctx.tamper.receivers && ctx.tamper.receivers.has(reInfo.value));
      } else if (!searchArg || (searchArg.kind === D.V.CONCRETE && searchArg.value === undefined)) {
        // ECMA-262 §22.1.3.20 + §22.2.3.2.1: search(undefined) uses /(?:)/ which always matches at index 0.
        let zero = D.withFormula(D.concrete(0, 'number', loc, mergedLabels), SMT.mkConst(0));
        if (chainIds.length > 0) zero = D.withAssumptionIds(zero, chainIds);
        return { state, value: zero };
      } else if (searchArg.kind === D.V.CONCRETE &&
          (typeof searchArg.value === 'string' || typeof searchArg.value === 'number' ||
           typeof searchArg.value === 'boolean' || searchArg.value === null)) {
        searchReVal = { __regex: true, pattern: String(searchArg.value), flags: '' };
      }
      if (searchReVal && !searchReTampered) {
        if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') {
          const reNative = nativeRegexFor(ctx, searchReVal, tv.value, loc);
          if (reNative) {
            const idx = tv.value.search(reNative);
            reNative.lastIndex = 0;
            let res = D.withFormula(D.concrete(idx, 'number', loc, mergedLabels), SMT.mkConst(idx));
            if (chainIds.length > 0) res = D.withAssumptionIds(res, chainIds);
            return { state, value: res };
          }
        } else if (tv.kind === D.V.ONE_OF && Array.isArray(tv.values) && tv.values.length > 0) {
          const outVals = [];
          let allFolded = true;
          for (let i = 0; i < tv.values.length; i++) {
            const sv = tv.values[i];
            if (typeof sv !== 'string') { allFolded = false; break; }
            const reNative = nativeRegexFor(ctx, searchReVal, sv, loc);
            if (!reNative) { allFolded = false; break; }
            const idx = sv.search(reNative);
            reNative.lastIndex = 0;
            let cv = D.withFormula(D.concrete(idx, 'number', loc, mergedLabels), SMT.mkConst(idx));
            if (chainIds.length > 0) cv = D.withAssumptionIds(cv, chainIds);
            outVals.push(cv);
          }
          if (allFolded && outVals.length > 0) {
            return { state, value: D.joinMany(outVals, ctx.typeDB) };
          }
        } else if (tv.kind === D.V.OPAQUE) {
          const parsedSearch = RX.parseValue(searchReVal);
          const pieces = parsedSearch && parsedSearch.ok ? D.extractConcatPiecesForRefutation(tv) : null;
          if (pieces && RX.concatPiecesTestRefuted(parsedSearch, pieces)) {
            let neg = D.withFormula(D.concrete(-1, 'number', loc, mergedLabels), SMT.mkConst(-1));
            if (chainIds.length > 0) neg = D.withAssumptionIds(neg, chainIds);
            return { state, value: neg };
          }
        }
      }
      let intVal = D.interval(-1, Infinity, loc, mergedLabels, true);
      if (chainIds.length > 0) intVal = D.withAssumptionIds(intVal, chainIds);
      return { state, value: intVal };
    }

    const isMatchStringRecv = tv.typeName === 'String' ||
      (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
      (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) && tv.values.length > 0);
    if ((m === 'match' || m === 'matchAll') && isMatchStringRecv) {
      const matchReArg = unwrapPromiseValue(effectiveArgs[0]);
      const heapMatchRes = matchReArg && !regexInfoOf(matchReArg) ? collectRegExpHeapCells(state, matchReArg) : null;
      if (heapMatchRes) {
        if (m === 'matchAll') {
          const allNonGlobal = heapMatchRes.every(e =>
            e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
            e.cell.fields.global.value === false
          );
          if (allNonGlobal) {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const anyNonGlobal = heapMatchRes.some(e =>
            !(e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
              e.cell.fields.global.value === true)
          );
          if (anyNonGlobal) state = markMayThrow(state);
          const strLabels = tv.labels || D.EMPTY_LABELS;
          const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
          let fullVal = D.opaque(chainIds, 'String', loc, strLabels);
          if (strLabels.size > 0) fullVal = D.withSanitizedFor(fullVal, TF.propagate('substring', TF.factsOfValue(tv)));
          const arr = allocArrayFromValues(ctx, state, instr, 'hrm', [fullVal], null, loc);
          state = arr.state;
          state = writeHeapField(state, arr.ref.objId, 'index', D.interval(0, Infinity, loc, undefined, true));
          state = writeHeapField(state, arr.ref.objId, 'input', tv);
          return allocRegExpIterator(ctx, state, instr, 'hrma', [arr.ref], false, loc);
        }
        state = updateRegExpCellLastIndex(ctx, state, matchReArg, 'match', weak, loc);
        const strLabels = tv.labels || D.EMPTY_LABELS;
        const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        let fullVal = D.opaque(chainIds, 'String', loc, strLabels);
        if (strLabels.size > 0) fullVal = D.withSanitizedFor(fullVal, TF.propagate('substring', TF.factsOfValue(tv)));
        const allGlobal = heapMatchRes.every(e =>
          e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
          e.cell.fields.global.value === true
        );
        const allNonGlobal = heapMatchRes.every(e =>
          e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
          e.cell.fields.global.value === false
        );
        const anyElem = allGlobal ? fullVal : D.disjunct([fullVal, D.concrete(undefined, undefined, loc)], loc);
        const arr = allocArrayFromValues(ctx, state, instr, 'hrm', [fullVal], null, loc, {
          lengthVal: D.interval(1, Infinity, loc, undefined, true),
          anyElem,
          widened: true,
        });
        state = arr.state;
        if (!allGlobal) {
          const idxV = allNonGlobal
            ? D.interval(0, Infinity, loc, undefined, true)
            : D.disjunct([D.interval(0, Infinity, loc, undefined, true), D.concrete(undefined, undefined, loc)], loc);
          const inpV = allNonGlobal ? tv : D.disjunct([tv, D.concrete(undefined, undefined, loc)], loc);
          state = writeHeapField(state, arr.ref.objId, 'index', idxV);
          state = writeHeapField(state, arr.ref.objId, 'input', inpV);
          state = writeHeapField(state, arr.ref.objId, 'groups',
            D.disjunct([D.concrete(undefined, undefined, loc), D.opaque(chainIds, 'Object', loc, strLabels)], loc));
        }
        return { state, value: D.disjunct([arr.ref, D.concrete(null, 'null', loc)], loc) };
      }
    }

    if (((m === 'match' || m === 'matchAll') && isMatchStringRecv) ||
        ((m === 'exec' || m === '@@matchAll') && tvReInfo !== null)) {
      const strVal = (m === 'match' || m === 'matchAll') ? tv : unwrapPromiseValue(effectiveArgs[0]);
      const reTargetVal = (m === 'match' || m === 'matchAll') ? unwrapPromiseValue(effectiveArgs[0]) : tv;
      const reInfo = (m === 'match' || m === 'matchAll') ? regexInfoOf(reTargetVal) : tvReInfo;
      const rePattern = reInfo ? reInfo.pattern : null;
      const reFlags = reInfo ? reInfo.flags : '';
      const isMatchAll = m === 'matchAll' || m === '@@matchAll';
      if (m === 'matchAll' && reInfo && reFlags.indexOf('g') === -1) {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      if (m === 'exec' && tvReInfo !== null && !tvReInfo.objId &&
          (reFlags.indexOf('g') !== -1 || reFlags.indexOf('y') !== -1)) {
        if (!ctx.tamper.mutatedLastIndexRegexes) ctx.tamper.mutatedLastIndexRegexes = new Set();
        ctx.tamper.mutatedLastIndexRegexes.add(tvReInfo.value);
      }
      const reTampered = !!(reInfo && ctx.tamper.receivers && ctx.tamper.receivers.has(reInfo.value));
      const reLastIndexMutated = reTampered ||
        !!(reInfo && !reInfo.objId && ctx.tamper.mutatedLastIndexRegexes && ctx.tamper.mutatedLastIndexRegexes.has(reInfo.value));
      // Host RegExp for concrete folding (ReDoS-gated); null when the
      // subject is not concrete or the pattern may not be run natively.
      const reNative = (reInfo && strVal && strVal.kind === D.V.CONCRETE && typeof strVal.value === 'string')
        ? nativeRegexFor(ctx, reInfo.value, strVal.value, loc)
        : null;
      // The regex may not be evaluated on this concrete subject (see
      // `nativeRegexFor`; the assumption is already raised): the match
      // result is unknown — an array, an iterator, or null.
      if (reInfo && !reNative && strVal && strVal.kind === D.V.CONCRETE && typeof strVal.value === 'string') {
        if (!isMatchAll && reInfo.objId) {
          const canReset = !reTampered && !(ctx.tamper.methodNames && ctx.tamper.methodNames.has(m));
          state = updateRegExpCellLastIndex(ctx, state, reTargetVal, m, weak, loc, canReset);
        }
        return { state, value: D.opaque(strVal.assumptionIds || [], null, loc, strVal.labels) };
      }
      // (a) Cookie-name extraction (kept first for exact cookie delivery).
      // Global `.match(/.../g)` returns full matches only, not capture groups.
      if (!isMatchAll && (m === 'exec' || reFlags.indexOf('g') === -1) &&
          strVal && strVal.labels && strVal.labels.has('cookie') && rePattern !== null) {
        const keyMatch = rePattern.match(/(?:^|\)\s*|\[\^;\]\*|\\b|\s|;)([A-Za-z0-9_.-]+)=\(/);
        if (keyMatch && keyMatch[1]) {
          const cookieKey = keyMatch[1];
          // Compute the actual 1-based capturing group index of the `(` immediately
          // following `cookieKey=`, skipping escapes, character classes, and
          // non-capturing `(?:...)` / lookaround / modifier groups.
          const openParenPos = keyMatch.index + keyMatch[0].length - 1;
          let targetGroupIdx = 0;
          let capCountBefore = 0;
          let inClass = false;
          for (let pi = 0; pi <= openParenPos; pi++) {
            const ch = rePattern[pi];
            if (ch === '\\') { pi++; continue; }
            if (inClass) { if (ch === ']') inClass = false; continue; }
            if (ch === '[') { inClass = true; continue; }
            if (ch === '(') {
              const isNonCap = rePattern[pi + 1] === '?' &&
                (rePattern[pi + 2] !== '<' || rePattern[pi + 3] === '=' || rePattern[pi + 3] === '!');
              if (!isNonCap) {
                capCountBefore++;
                if (pi === openParenPos) targetGroupIdx = capCountBefore;
              }
            }
          }
          if (targetGroupIdx >= 1) {
            if (reInfo && reInfo.objId) {
              const canReset = !reTampered && !(ctx.tamper.methodNames && ctx.tamper.methodNames.has(m));
              state = updateRegExpCellLastIndex(ctx, state, reTargetVal, m, weak, loc, canReset);
            }
            const namedAfter = rePattern.slice(openParenPos).match(/^\(\?<([A-Za-z_$][A-Za-z0-9_$]*)>/);
            const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
            const capSym = allocSourceSym(
              ctx, 'cookie', loc, 'Document.cookie:' + cookieKey, 'String', 'page',
              { delivery: 'cookie', cookieKey, typeName: 'Document', prop: 'cookie' }
            );
            const capVal = D.withFormula(D.opaque(chainIds, 'String', loc, strVal.labels), capSym);
            const fullVal = D.opaque(chainIds, 'String', loc, strVal.labels);
            const elems = [fullVal];
            for (let gi = 1; gi < targetGroupIdx; gi++) {
              elems.push(D.opaque(chainIds, 'String', loc, strVal.labels));
            }
            elems.push(capVal);
            const arr = allocArrayFromValues(ctx, state, instr, 'cm', elems, elems.length, loc);
            state = arr.state;
            if (m === 'exec' || reFlags.indexOf('g') === -1) {
              state = writeHeapField(state, arr.ref.objId, 'index', D.interval(0, Infinity, loc, undefined, true));
              state = writeHeapField(state, arr.ref.objId, 'input', strVal);
            }
            if (namedAfter && namedAfter[1]) {
              const gId = siteObjId(ctx, state, instr, 'cmg');
              const gFields = Object.create(null);
              gFields[namedAfter[1]] = capVal;
              state = writeHeapCell(state, gId, Object.freeze({
                kind: 'Object', fields: Object.freeze(gFields), typeName: null, origin: loc,
              }));
              state = writeHeapField(state, arr.ref.objId, 'groups', D.objectRef(gId, null, loc));
            }
            return { state, value: D.disjunct([arr.ref, D.concrete(null, 'null', loc)], loc) };
          }
        }
      }
      // Helper: materialize a concrete RegExp match result array + metadata.
      const materializeConcreteMatch = (resMatch) => {
        if (resMatch === null) {
          let nv = D.concrete(null, 'null', loc, strVal.labels);
          if (strVal.assumptionIds && strVal.assumptionIds.length > 0) {
            nv = D.withAssumptionIds(nv, strVal.assumptionIds);
          }
          return { state, value: nv };
        }
        const elems = [];
        for (let i = 0; i < resMatch.length; i++) {
          let ev = resMatch[i] === undefined
            ? D.concrete(undefined, 'undefined', loc)
            : D.concrete(resMatch[i], 'string', loc, strVal.labels);
          if (strVal.assumptionIds && strVal.assumptionIds.length > 0 && resMatch[i] !== undefined) {
            ev = D.withAssumptionIds(ev, strVal.assumptionIds);
          }
          if (strVal.sanitizedFor && resMatch[i] !== undefined) {
            ev = D.withSanitizedFor(ev, TF.propagate('substring', strVal.sanitizedFor));
          }
          elems.push(ev);
        }
        const arr = allocArrayFromValues(ctx, state, instr, 'rm', elems, elems.length, loc);
        state = attachMatchMetadata(ctx, arr.state, instr, 'rm', arr.ref, resMatch, strVal, loc);
        return { state, value: arr.ref };
      };
      // (b) Concrete folding when string & RegExp are both concrete.
      if (isMatchAll && reNative && (reNative.global || m === '@@matchAll')) {
        let matchAllStartIdx = 0;
        let matchAllWidened = reLastIndexMutated;
        if (!matchAllWidened && reInfo && reInfo.objId && reInfo.cell) {
          const liInfo = readConcreteLastIndex(state.heap, reInfo.objId, reInfo.cell, loc);
          if (liInfo.threw) {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          if (!liInfo.exact) {
            matchAllWidened = true;
          } else {
            matchAllStartIdx = liInfo.idx;
          }
        }
        if (matchAllWidened) {
          const strLabels = strVal.labels || D.EMPTY_LABELS;
          const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
          let fullVal = D.opaque(chainIds, 'String', loc, strLabels);
          if (strLabels.size > 0) fullVal = D.withSanitizedFor(fullVal, TF.propagate('substring', TF.factsOfValue(strVal)));
          const arr = allocArrayFromValues(ctx, state, instr, 'rmaw', [fullVal], null, loc);
          state = arr.state;
          state = writeHeapField(state, arr.ref.objId, 'index', D.interval(0, Infinity, loc, undefined, true));
          state = writeHeapField(state, arr.ref.objId, 'input', strVal);
          return allocRegExpIterator(ctx, state, instr, 'rmallw', [arr.ref], false, loc);
        }
        // ECMA-262 §22.2.5.8: matchAll clones the RegExp starting at current
        // `lastIndex` and does not mutate the original RegExp's `lastIndex`.
        reNative.lastIndex = matchAllStartIdx;
        let matches;
        if (reNative.global) {
          matches = Array.from(strVal.value.matchAll(reNative));
        } else {
          const one = reNative.exec(strVal.value);
          matches = one ? [one] : [];
        }
        reNative.lastIndex = 0;
        const matchRefs = [];
        for (let mi = 0; mi < matches.length; mi++) {
          const resMatch = matches[mi];
          const elems = [];
          for (let i = 0; i < resMatch.length; i++) {
            let ev = resMatch[i] === undefined
              ? D.concrete(undefined, 'undefined', loc)
              : D.concrete(resMatch[i], 'string', loc, strVal.labels);
            if (strVal.assumptionIds && strVal.assumptionIds.length > 0 && resMatch[i] !== undefined) {
              ev = D.withAssumptionIds(ev, strVal.assumptionIds);
            }
            if (strVal.sanitizedFor && resMatch[i] !== undefined) {
              ev = D.withSanitizedFor(ev, TF.propagate('substring', strVal.sanitizedFor));
            }
            elems.push(ev);
          }
          const arr = allocArrayFromValues(ctx, state, instr, 'rma' + mi, elems, elems.length, loc);
          state = attachMatchMetadata(ctx, arr.state, instr, 'rma' + mi, arr.ref, resMatch, strVal, loc);
          matchRefs.push(arr.ref);
        }
        return allocRegExpIterator(ctx, state, instr, 'rmall', matchRefs, true, loc);
      }
      if (!isMatchAll && reNative && !reTampered &&
          !(m === 'exec' && (reNative.global || reNative.sticky)) &&
          !(m === 'match' && !reNative.global && reNative.sticky)) {
        if (m === 'match' && reInfo && reInfo.objId && reNative.global) {
          const prevLi = reInfo.cell && reInfo.cell.fields && reInfo.cell.fields.lastIndex;
          state = writeLastIndex(ctx, state, reInfo.objId, prevLi, 0, weak, loc);
        }
        const resMatch = m === 'match' ? strVal.value.match(reNative) : reNative.exec(strVal.value);
        reNative.lastIndex = 0;
        return materializeConcreteMatch(resMatch);
      }
      // Exact stateful `/g` or `/y` stepping on concrete strings for `exec` and
      // non-global sticky `match` (ECMA-262 §22.2.5.2.2).
      if (!isMatchAll && reNative && !reTampered && reInfo && reInfo.objId && reInfo.cell &&
          ((m === 'exec' && (reNative.global || reNative.sticky)) ||
           (m === 'match' && !reNative.global && reNative.sticky))) {
        const liInfo = readConcreteLastIndex(state.heap, reInfo.objId, reInfo.cell, loc);
        if (liInfo.threw) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (liInfo.exact) {
          if (liInfo.idx > strVal.value.length) {
            state = writeLastIndex(ctx, state, reInfo.objId, liInfo.prevVal, 0, weak, loc);
            return materializeConcreteMatch(null);
          }
          reNative.lastIndex = liInfo.idx;
          const resMatch = m === 'match' ? strVal.value.match(reNative) : reNative.exec(strVal.value);
          const nextLi = reNative.lastIndex;
          reNative.lastIndex = 0;
          state = writeLastIndex(ctx, state, reInfo.objId, liInfo.prevVal, nextLi, weak, loc);
          return materializeConcreteMatch(resMatch);
        }
      }
      if (!isMatchAll && m === 'exec' && reNative && !reTampered &&
          reNative.global && !reNative.sticky &&
          !((reNative.unicode || reNative.unicodeSets) && /[\uD800-\uDFFF]/.test(strVal.value))) {
        reNative.lastIndex = 0;
        const probeMatch = reNative.exec(strVal.value);
        reNative.lastIndex = 0;
        if (probeMatch === null) {
          if (reInfo && reInfo.objId) {
            const prevLi = reInfo.cell && reInfo.cell.fields && reInfo.cell.fields.lastIndex;
            state = writeLastIndex(ctx, state, reInfo.objId, prevLi, 0, weak, loc);
          }
          let nv = D.concrete(null, 'null', loc, strVal.labels);
          if (strVal.assumptionIds && strVal.assumptionIds.length > 0) {
            nv = D.withAssumptionIds(nv, strVal.assumptionIds);
          }
          return { state, value: nv };
        }
      }
      if (!isMatchAll && reInfo && reInfo.objId) {
        const canReset = !reTampered && !(ctx.tamper.methodNames && ctx.tamper.methodNames.has(m));
        state = updateRegExpCellLastIndex(ctx, state, reTargetVal, m, weak, loc, canReset);
      }
      // (b1) Finite `OneOf` string folding (ReDoS-gated; skip stateful/tampered).
      if (!isMatchAll && reInfo && !reTampered &&
          !(m === 'exec' && (reFlags.indexOf('g') !== -1 || reFlags.indexOf('y') !== -1)) &&
          !(m === 'match' && reFlags.indexOf('g') === -1 && reFlags.indexOf('y') !== -1) &&
          strVal && strVal.kind === D.V.ONE_OF && strVal.typeName === 'string' &&
          Array.isArray(strVal.values) && strVal.values.length > 0) {
        let allFolded = true;
        let anyNull = false;
        const matchedList = [];
        const matchedStrs = [];
        for (let vi = 0; vi < strVal.values.length; vi++) {
          const sv = strVal.values[vi];
          if (typeof sv !== 'string') { allFolded = false; break; }
          const reN = nativeRegexFor(ctx, reInfo.value, sv, loc);
          if (!reN) { allFolded = false; break; }
          const rm = m === 'match' ? sv.match(reN) : reN.exec(sv);
          reN.lastIndex = 0;
          if (rm === null) anyNull = true;
          else { matchedList.push(rm); matchedStrs.push(sv); }
        }
        if (allFolded) {
          const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
          const subSan = strVal.sanitizedFor ? TF.propagate('substring', strVal.sanitizedFor) : null;
          if (matchedList.length === 0) {
            let nv = D.concrete(null, 'null', loc, strVal.labels);
            if (chainIds.length > 0) nv = D.withAssumptionIds(nv, chainIds);
            return { state, value: nv };
          }
          const mkItemVal = (raw) => {
            if (raw === undefined) return D.concrete(undefined, 'undefined', loc);
            let ev = D.concrete(raw, 'string', loc, strVal.labels);
            if (chainIds.length > 0) ev = D.withAssumptionIds(ev, chainIds);
            if (subSan) ev = D.withSanitizedFor(ev, subSan);
            return ev;
          };
          let arrRef;
          if (reFlags.indexOf('g') === -1) {
            const len = matchedList[0].length;
            const elems = new Array(len);
            for (let i = 0; i < len; i++) {
              elems[i] = D.joinMany(matchedList.map(rm => mkItemVal(rm[i])), ctx.typeDB);
            }
            const matchSubjRegO = (m === 'exec')
              ? ((instr && Array.isArray(instr.args) && instr.args.length >= 1 &&
                  !(instr.spreadIndices && instr.spreadIndices.length > 0)) ? instr.args[0] : null)
              : (instr ? instr.thisArg : null);
            let allZeroIdx = matchedList.length > 0 && matchSubjRegO != null &&
              unwrapPromiseValue(D.getReg(state, matchSubjRegO)) === strVal;
            if (allZeroIdx) {
              for (let mi = 0; mi < matchedList.length; mi++) {
                if (matchedList[mi].index !== 0 || typeof matchedList[mi][0] !== 'string') {
                  allZeroIdx = false;
                  break;
                }
              }
            }
            if (allZeroIdx && elems.length > 0 && elems[0] &&
                (elems[0].kind === D.V.ONE_OF || elems[0].kind === D.V.CONCRETE)) {
              const pairMap = new Map();
              for (let mi = 0; mi < matchedList.length; mi++) {
                pairMap.set(matchedStrs[mi], matchedStrs[mi].slice(matchedList[mi][0].length));
              }
              const oneOfPairs = Object.freeze(
                Array.from(pairMap.entries())
                  .sort((a, b) => (a[0] < b[0] ? -1 : (a[0] > b[0] ? 1 : 0)))
                  .map(([sv, rem]) => Object.freeze([sv, rem]))
              );
              const curFnE = ctx && ctx.walk && ctx.walk.fnStack && ctx.walk.fnStack.length > 0
                ? ctx.walk.fnStack[ctx.walk.fnStack.length - 1] : null;
              const curActE = ctx && ctx.walk && ctx.walk.actIdStack && ctx.walk.actIdStack.length > 0
                ? ctx.walk.actIdStack[ctx.walk.actIdStack.length - 1] : null;
              const fnActKey = (curFnE && curActE != null) ? (curFnE.id + '#' + curActE) : null;
              elems[0] = Object.freeze(Object.assign({}, elems[0], {
                execMatchPrefix: Object.freeze({
                  prefix: '',
                  noMatchRe: null,
                  oneOfPairs,
                  subjectReg: matchSubjRegO,
                  subjectVal: strVal,
                  fnActKey,
                }),
              }));
            }
            const arr = allocArrayFromValues(ctx, state, instr, 'rmo', elems, len, loc);
            state = arr.state;
            arrRef = arr.ref;
            const idxVal = D.joinMany(
              matchedList.map(rm => D.concrete(rm.index, 'number', loc)),
              ctx.typeDB
            );
            state = writeHeapField(state, arrRef.objId, 'index', idxVal);
            state = writeHeapField(state, arrRef.objId, 'input', strVal);
            if (matchedList[0].groups) {
              const gId = siteObjId(ctx, state, instr, 'rmog');
              const gFields = Object.create(null);
              for (const gn of Object.keys(matchedList[0].groups)) {
                gFields[gn] = D.joinMany(
                  matchedList.map(rm => mkItemVal(rm.groups ? rm.groups[gn] : undefined)),
                  ctx.typeDB
                );
              }
              state = writeHeapCell(state, gId, Object.freeze({
                kind: 'Object', fields: Object.freeze(gFields), typeName: null, origin: loc,
              }));
              state = writeHeapField(state, arrRef.objId, 'groups', D.objectRef(gId, null, loc));
            }
          } else {
            let minLen = matchedList[0].length;
            let maxLen = matchedList[0].length;
            for (let mi = 1; mi < matchedList.length; mi++) {
              if (matchedList[mi].length < minLen) minLen = matchedList[mi].length;
              if (matchedList[mi].length > maxLen) maxLen = matchedList[mi].length;
            }
            const elems = new Array(maxLen);
            const maybeAbsent = new Set();
            for (let i = 0; i < maxLen; i++) {
              const slotVals = [];
              for (let mi = 0; mi < matchedList.length; mi++) {
                if (i < matchedList[mi].length) slotVals.push(mkItemVal(matchedList[mi][i]));
              }
              elems[i] = D.joinMany(slotVals, ctx.typeDB);
              if (i >= minLen) maybeAbsent.add(String(i));
            }
            const opts = minLen === maxLen
              ? undefined
              : {
                  lengthVal: D.interval(minLen, maxLen, loc, undefined, true),
                  maybeAbsentFields: maybeAbsent,
                  denseBounded: true,
                };
            const arr = allocArrayFromValues(ctx, state, instr, 'rmo', elems, minLen === maxLen ? maxLen : null, loc, opts);
            state = arr.state;
            arrRef = arr.ref;
          }
          if (anyNull) {
            let nv = D.concrete(null, 'null', loc, strVal.labels);
            if (chainIds.length > 0) nv = D.withAssumptionIds(nv, chainIds);
            return { state, value: D.disjunct([arrRef, nv], loc) };
          }
          return { state, value: arrRef };
        }
      }
      // (b1) Sound regular-language intersection emptiness refutation on concat/sanitized Opaque('String').
      if (!isMatchAll && reInfo && !reTampered && strVal && strVal.kind === D.V.OPAQUE) {
        const parsedRef = RX.parseValue(reInfo.value);
        if (parsedRef && parsedRef.ok && !parsedRef.flags.y &&
            !(parsedRef.flags.g && (parsedRef.flags.u || parsedRef.flags.v))) {
          const pieces = D.extractConcatPiecesForRefutation(strVal);
          if (pieces && RX.concatPiecesTestRefuted(parsedRef, pieces)) {
            let nv = D.concrete(null, 'null', loc, strVal.labels);
            if (strVal.assumptionIds && strVal.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, strVal.assumptionIds);
            return { state, value: nv };
          }
        }
      }
      // (b2) Sound prefix-locked evaluation on `Opaque('String')` carrying `strPattern.prefix`.
      if (!isMatchAll && reInfo && !reTampered &&
          strVal && strVal.kind === D.V.OPAQUE && strVal.strPattern &&
          typeof strVal.strPattern.prefix === 'string' && strVal.strPattern.prefix.length > 0) {
        const parsedSp = RX.parseValue(reInfo.value);
        if (parsedSp && parsedSp.ok && !parsedSp.flags.g && !parsedSp.flags.y && !parsedSp.flags.m) {
          if (RX.prefixTestRefuted(parsedSp, strVal.strPattern.prefix)) {
            let nv = D.concrete(null, 'null', loc, strVal.labels);
            if (strVal.assumptionIds && strVal.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, strVal.assumptionIds);
            return { state, value: nv };
          }
          const locked = RX.analyzePrefixLockedExec(parsedSp, strVal.strPattern.prefix);
          if (locked && locked.matched) {
            const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
            const subSan = strVal.sanitizedFor ? TF.propagate('substring', strVal.sanitizedFor) : null;
            const elems = new Array(locked.groupCount + 1);
            for (let gi = 0; gi <= locked.groupCount; gi++) {
              const g = locked.groups[gi];
              let ev;
              if (g.kind === 'exact') {
                ev = D.concrete(g.value, 'string', loc, strVal.labels);
                if (chainIds.length > 0) ev = D.withAssumptionIds(ev, chainIds);
                if (subSan) ev = D.withSanitizedFor(ev, subSan);
              } else if (g.kind === 'undefined') {
                ev = D.concrete(undefined, 'undefined', loc);
              } else if (g.kind === 'prefix') {
                let opq = D.opaque(chainIds, 'String', loc, strVal.labels);
                if (g.prefix) opq = Object.freeze(Object.assign({}, opq, { strPattern: Object.freeze({ prefix: g.prefix, suffix: '' }) }));
                if (subSan) opq = D.withSanitizedFor(opq, subSan);
                ev = opq;
              } else if (g.kind === 'maybeString') {
                let opq = D.opaque(chainIds, 'String', loc, strVal.labels);
                if (subSan) opq = D.withSanitizedFor(opq, subSan);
                ev = D.disjunct([opq, D.concrete(undefined, 'undefined', loc)], loc);
              } else {
                let opq = D.opaque(chainIds, 'String', loc, strVal.labels);
                if (subSan) opq = D.withSanitizedFor(opq, subSan);
                ev = opq;
              }
              elems[gi] = ev;
            }
            const arr = allocArrayFromValues(ctx, state, instr, 'rmp', elems, elems.length, loc);
            state = arr.state;
            state = writeHeapField(state, arr.ref.objId, 'index', D.concrete(0, 'number', loc));
            state = writeHeapField(state, arr.ref.objId, 'input', strVal);
            if (locked.namedGroups && locked.namedGroups.length > 0) {
              const gId = siteObjId(ctx, state, instr, 'rmpg');
              const gFields = Object.create(null);
              for (let ni = 0; ni < locked.namedGroups.length; ni++) {
                const ng = locked.namedGroups[ni];
                gFields[ng.name] = elems[ng.index];
              }
              state = writeHeapCell(state, gId, Object.freeze({
                kind: 'Object', fields: Object.freeze(gFields), typeName: null, origin: loc,
              }));
              state = writeHeapField(state, arr.ref.objId, 'groups', D.objectRef(gId, null, loc));
            }
            return { state, value: arr.ref };
          }
        }
      }
      // (c) Symbolic capture-group virtual decoder (`__re_<id>`).
      if (strVal && strVal.formula && strVal.formula.expr &&
          strVal.labels && strVal.labels.size > 0 &&
          rePattern !== null &&
          (m === 'exec' || isMatchAll || reFlags.indexOf('g') === -1)) {
        const parsedRe = parseSimpleCaptureRegex(rePattern, reFlags);
        if (parsedRe && parsedRe.captureCount >= 1) {
          const reRootName = '__re_' + instr._id;
          const firstLabel = Array.from(strVal.labels)[0] || 'url';
          ctx.symbols.table[reRootName] = {
            name: reRootName,
            label: firstLabel,
            delivery: null,
            regexRoot: true,
            rePattern,
            reFlags,
            reAnchoredStart: parsedRe.anchoredStart,
            reAnchoredEnd: parsedRe.anchoredEnd,
            reSegments: parsedRe.segments,
            reSourceExpr: strVal.formula.expr,
            reSourceSorts: strVal.formula.sorts || Object.create(null),
            fnId: ctx.currentFn ? ctx.currentFn.id : null,
          };
          const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
          const elems = new Array(parsedRe.captureCount + 1);
          const capSyms = Object.create(null);
          const namedVals = Object.create(null);
          let hasNamed = false;
          let allExactForFull = true;
          let fullF = null;
          for (let si = 0; si < parsedRe.segments.length; si++) {
            const seg = parsedRe.segments[si];
            if (seg.kind === 'lit') {
              if (allExactForFull && seg.value.length > 0) {
                const lf = SMT.mkConst(seg.value);
                fullF = fullF ? SMT.mkConcat(fullF, lf) : lf;
              }
            } else if (seg.kind === 'noncap') {
              allExactForFull = false;
            } else if (seg.kind === 'cap') {
              // If this capture group is followed immediately by a literal delimiter
              // and is unconstrained/greedy, forbid that literal delimiter inside
              // the capture to prevent greedy spillover during PoC reconstruction.
              let forbidLits = null;
              if (si + 1 < parsedRe.segments.length && parsedRe.segments[si + 1].kind === 'lit') {
                const nextLit = parsedRe.segments[si + 1].value;
                if (nextLit.length > 0) {
                  const alreadyBlocked = seg.forbidChars && seg.forbidChars.some(ch => nextLit.indexOf(ch) !== -1);
                  if (!alreadyBlocked && !seg.allowedLits) {
                    forbidLits = [nextLit];
                  }
                }
              }
              const childSym = allocChildSym(
                ctx, reRootName + '.' + seg.index, reRootName, String(seg.index), 'page',
                {
                  reGroupIndex: seg.index,
                  reForbidChars: seg.forbidChars && seg.forbidChars.length > 0 ? seg.forbidChars : null,
                  reForbidLits: forbidLits,
                  reMinLen: seg.minLen,
                  reMaxLen: seg.maxLen,
                  reAllowedLits: seg.allowedLits || null,
                }
              );
              capSyms[seg.index] = childSym;
              let cv = D.withFormula(D.opaque(chainIds, 'String', loc, strVal.labels), childSym);
              // A capture is a substring of the subject AND a member of the
              // group body's language.
              cv = D.withSanitizedFor(cv, TF.unionFacts(
                seg.facts || null, TF.propagate('substring', TF.factsOfValue(strVal))
              ));
              elems[seg.index] = cv;
              if (seg.name) {
                namedVals[seg.name] = cv;
                hasNamed = true;
              }
              if (allExactForFull) {
                fullF = fullF ? SMT.mkConcat(fullF, childSym) : childSym;
              }
            }
          }
          const parsedAffixC = reInfo ? RX.parseValue(reInfo.value) : null;
          const m0AffixC = (parsedAffixC && parsedAffixC.ok && parsedAffixC.ast)
            ? RX.nodeLiteralAffixes(parsedAffixC.ast, parsedAffixC.flags)
            : null;
          const grpNodesC = (parsedAffixC && parsedAffixC.ok && parsedAffixC.ast)
            ? RX.captureGroups(parsedAffixC.ast)
            : null;
          const matchSubjReg = (m === 'exec')
            ? ((instr && Array.isArray(instr.args) && instr.args.length >= 1 &&
                !(instr.spreadIndices && instr.spreadIndices.length > 0)) ? instr.args[0] : null)
            : (instr ? instr.thisArg : null);
          const mkIndexVal = (m0Aff, parsedReObj) => {
            let idxVal = D.interval(0, Infinity, loc, undefined, true);
            const pre = (m0Aff && m0Aff.prefix) || '';
            const nmRe = (parsedReObj && parsedReObj.ok && parsedReObj.ast &&
                typeof parsedReObj.pattern === 'string' &&
                !RX.isStateful(parsedReObj) &&
                !RX.containsKind(parsedReObj.ast, { assert: true, look: true, backref: true }))
              ? Object.freeze({ source: parsedReObj.pattern, flags: RX.flagsToString(parsedReObj.flags) })
              : null;
            if ((pre || nmRe) && matchSubjReg != null &&
                unwrapPromiseValue(D.getReg(state, matchSubjReg)) === strVal) {
              idxVal = Object.freeze(Object.assign({}, idxVal, {
                execMatchPrefix: Object.freeze({ prefix: pre, noMatchRe: nmRe, subjectReg: matchSubjReg, subjectVal: strVal }),
              }));
            }
            return idxVal;
          };
          if (grpNodesC) {
            for (let gi = 1; gi < elems.length; gi++) {
              const gn = grpNodesC[gi];
              if (gn && gn.body && elems[gi] && elems[gi].kind === D.V.OPAQUE && !elems[gi].strPattern) {
                const ga = RX.nodeLiteralAffixes(gn.body, parsedAffixC.flags);
                if (ga && (ga.prefix || ga.suffix)) {
                  elems[gi] = Object.freeze(Object.assign({}, elems[gi], {
                    strPattern: Object.freeze({ prefix: ga.prefix, suffix: ga.suffix }),
                  }));
                  if (gn.name && namedVals[gn.name]) namedVals[gn.name] = elems[gi];
                }
              }
            }
          }
          let fullVal = D.opaque(chainIds, 'String', loc, strVal.labels);
          if (allExactForFull && fullF) fullVal = D.withFormula(fullVal, fullF);
          fullVal = D.withSanitizedFor(fullVal, TF.propagate('substring', TF.factsOfValue(strVal)));
          if (m0AffixC && (m0AffixC.prefix || m0AffixC.suffix)) {
            fullVal = Object.freeze(Object.assign({}, fullVal, {
              strPattern: Object.freeze({ prefix: m0AffixC.prefix, suffix: m0AffixC.suffix }),
            }));
          }
          elems[0] = fullVal;
          const arr = allocArrayFromValues(ctx, state, instr, 're', elems, elems.length, loc);
          state = arr.state;
          state = writeHeapField(state, arr.ref.objId, 'index', mkIndexVal(m0AffixC, parsedAffixC));
          state = writeHeapField(state, arr.ref.objId, 'input', strVal);
          if (hasNamed) {
            const gId = siteObjId(ctx, state, instr, 'reg');
            state = writeHeapCell(state, gId, Object.freeze({
              kind: 'Object', fields: Object.freeze(namedVals), typeName: null, origin: loc,
            }));
            state = writeHeapField(state, arr.ref.objId, 'groups', D.objectRef(gId, null, loc));
          }
          if (isMatchAll) {
            return allocRegExpIterator(ctx, state, instr, 'remall', [arr.ref], false, loc);
          }
          return { state, value: D.join(arr.ref, D.concrete(null, 'null', loc)) };
        }
      }
      // (d) Sound structural fallback for non-concrete `String.match(re)` / `RegExp.exec(str)`
      // when no symbolic capture-group formula was attached (e.g. elements of `s.split(/.../)`).
      // ECMA-262 §22.2.5.2 / §22.2.5.8: returns `Array | null` (global `match`: `String[] | null`;
      // non-global `match` / `exec`: `[full, g1, ..., gN]` with `index` and `input`, or `null`).
      if (!isMatchAll && reInfo && !reTampered && strVal) {
        const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
        const subSan = strVal.sanitizedFor ? TF.propagate('substring', strVal.sanitizedFor) : null;
        let baseStr = D.opaque(chainIds, 'String', loc, strVal.labels);
        if (subSan) baseStr = D.withSanitizedFor(baseStr, subSan);
        let nullVal = D.concrete(null, 'null', loc, strVal.labels);
        if (chainIds.length > 0) nullVal = D.withAssumptionIds(nullVal, chainIds);
        const parsedM = RX.parseValue(reInfo.value);
        const m0AffixD = (parsedM && parsedM.ok && parsedM.ast)
          ? RX.nodeLiteralAffixes(parsedM.ast, parsedM.flags)
          : null;
        let matchElem0 = baseStr;
        if (parsedM && parsedM.ok && parsedM.ast && strVal.labels && strVal.labels.size > 0) {
          const m0Facts = TF.unionFacts(
            TF.factsFromRegexNode(parsedM.ast, parsedM.flags) || null,
            subSan
          );
          if (m0Facts) {
            matchElem0 = D.withSanitizedFor(D.opaque(chainIds, 'String', loc, strVal.labels), m0Facts);
          }
        }
        if (m0AffixD && (m0AffixD.prefix || m0AffixD.suffix)) {
          matchElem0 = Object.freeze(Object.assign({}, matchElem0, {
            strPattern: Object.freeze({ prefix: m0AffixD.prefix, suffix: m0AffixD.suffix }),
          }));
        }
        if (m === 'match' && reFlags.indexOf('g') !== -1) {
          const strDt = D.domTokensFromValue(strVal, false);
          if (strDt && parsedM && RX.isAsciiWsTokenExtractRegex(parsedM, strDt)) {
            if (strDt.tokens.size === 0) {
              return { state, value: nullVal };
            }
            matchElem0 = Object.freeze(Object.assign({}, matchElem0, { domTokens: strDt }));
          }
          const arr = allocArrayFromValues(
            ctx, state, instr, 'rmg', [matchElem0], null, loc,
            { lengthVal: D.interval(1, Infinity, loc, undefined, true) }
          );
          return { state: arr.state, value: D.disjunct([arr.ref, nullVal], loc) };
        }
        if (parsedM && parsedM.ok && parsedM.ast) {
          const grpNodes = RX.captureGroups(parsedM.ast);
          const optGroups = optionalCaptureGroupIndices(parsedM.ast);
          const capCount = parsedM.groupCount || 0;
          const elems = new Array(capCount + 1);
          elems[0] = matchElem0;
          const namedFields = Object.create(null);
          let hasNamed = false;
          const undefVal = D.concrete(undefined, 'undefined', loc);
          for (let gi = 1; gi <= capCount; gi++) {
            const gNode = grpNodes[gi];
            let cv = baseStr;
            if (gNode && gNode.body && strVal.labels && strVal.labels.size > 0) {
              const gFacts = TF.unionFacts(
                TF.factsFromRegexNode(gNode.body, parsedM.flags) || null,
                subSan
              );
              if (gFacts) {
                cv = D.withSanitizedFor(D.opaque(chainIds, 'String', loc, strVal.labels), gFacts);
              }
            }
            if (gNode && gNode.body) {
              const ga = RX.nodeLiteralAffixes(gNode.body, parsedM.flags);
              if (ga && (ga.prefix || ga.suffix)) {
                cv = Object.freeze(Object.assign({}, cv, {
                  strPattern: Object.freeze({ prefix: ga.prefix, suffix: ga.suffix }),
                }));
              }
            }
            if (optGroups.has(gi)) {
              cv = D.disjunct([cv, undefVal], loc);
            }
            elems[gi] = cv;
            if (gNode && gNode.name) {
              namedFields[gNode.name] = cv;
              hasNamed = true;
            }
          }
          const arr = allocArrayFromValues(ctx, state, instr, 'rms', elems, elems.length, loc);
          state = arr.state;
          const matchSubjRegD = (m === 'exec')
            ? ((instr && Array.isArray(instr.args) && instr.args.length >= 1 &&
                !(instr.spreadIndices && instr.spreadIndices.length > 0)) ? instr.args[0] : null)
            : (instr ? instr.thisArg : null);
          let idxValD = D.interval(0, Infinity, loc, undefined, true);
          const preD = (m0AffixD && m0AffixD.prefix) || '';
          const nmReD = (typeof parsedM.pattern === 'string' && !RX.isStateful(parsedM) &&
              !RX.containsKind(parsedM.ast, { assert: true, look: true, backref: true }))
            ? Object.freeze({ source: parsedM.pattern, flags: RX.flagsToString(parsedM.flags) })
            : null;
          if ((preD || nmReD) && matchSubjRegD != null &&
              unwrapPromiseValue(D.getReg(state, matchSubjRegD)) === strVal) {
            idxValD = Object.freeze(Object.assign({}, idxValD, {
              execMatchPrefix: Object.freeze({ prefix: preD, noMatchRe: nmReD, subjectReg: matchSubjRegD, subjectVal: strVal }),
            }));
          }
          state = writeHeapField(state, arr.ref.objId, 'index', idxValD);
          state = writeHeapField(state, arr.ref.objId, 'input', strVal);
          if (hasNamed) {
            const gId = siteObjId(ctx, state, instr, 'rmsg');
            state = writeHeapCell(state, gId, Object.freeze({
              kind: 'Object', fields: Object.freeze(namedFields), typeName: null, origin: loc,
            }));
            state = writeHeapField(state, arr.ref.objId, 'groups', D.objectRef(gId, null, loc));
          }
          return { state, value: D.disjunct([arr.ref, nullVal], loc) };
        }
      }
    }
    return null;
  }

  return { handle };
}

module.exports = { createStringMatchBuiltins };

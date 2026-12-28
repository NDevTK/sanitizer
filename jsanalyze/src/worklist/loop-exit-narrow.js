// worklist/loop-exit-narrow.js — post-loop exit narrowing for verified
// array element validation loops and character-scanner sanitizer loops.
//
// Strictly acyclic: depends only on domain.js, taint-facts.js, and worklist/refine.js.

'use strict';

const D = require('../domain.js');
const TF = require('../taint-facts.js');
const { resolveDynRef } = require('./refine.js');

function extractLoopElemGuardSan(val) {
  if (!val || val.kind === D.V.BOTTOM) return null;
  const vs = D.disjunctVariants(val);
  if (vs.length === 0) return null;
  const addNonMagicTokens = (dst, strVal) => {
    if (strVal !== '__proto__') dst.add('!__proto__');
    if (strVal !== 'prototype') dst.add('!prototype');
    if (strVal !== 'constructor') dst.add('!constructor');
  };
  let common = null;
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    let vsan = v.sanitizedFor;
    if (v.kind === D.V.INTERVAL ||
        (v.kind === D.V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'Boolean' || v.typeName === 'BigInt'))) {
      const ns = new Set(['!__proto__', '!prototype', '!constructor']);
      if (vsan) for (const t of vsan) ns.add(t);
      vsan = ns;
    } else if (v.kind === D.V.CONCRETE) {
      const t = typeof v.value;
      if (v.value === null || t === 'undefined' || t === 'boolean' || t === 'number' || t === 'bigint' || t === 'string') {
        const ns = new Set();
        addNonMagicTokens(ns, String(v.value));
        if (vsan) for (const tk of vsan) ns.add(tk);
        vsan = ns;
      }
    } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
      let allPrim = true;
      let hasProto = false, hasPrototype = false, hasCtor = false;
      for (let oi = 0; oi < v.values.length; oi++) {
        const ov = v.values[oi];
        const ot = typeof ov;
        if (!(ov === null || ot === 'undefined' || ot === 'boolean' || ot === 'number' || ot === 'bigint' || ot === 'string')) {
          allPrim = false; break;
        }
        const os = String(ov);
        if (os === '__proto__') hasProto = true;
        if (os === 'prototype') hasPrototype = true;
        if (os === 'constructor') hasCtor = true;
      }
      if (allPrim) {
        const ns = new Set();
        if (!hasProto) ns.add('!__proto__');
        if (!hasPrototype) ns.add('!prototype');
        if (!hasCtor) ns.add('!constructor');
        if (vsan) for (const tk of vsan) ns.add(tk);
        vsan = ns;
      }
    }
    if (!vsan || vsan.size === 0) return null;
    if (common === null) {
      common = new Set(vsan);
    } else {
      for (const t of Array.from(common)) {
        if (!vsan.has(t)) common.delete(t);
      }
      if (common.size === 0) return null;
    }
  }
  return common && common.size > 0 ? common : null;
}

function narrowValidatedArrayOnExit(hdrBid, guardMeta, state, env) {
  const { ctx, typeDB, defs, loopHadOpaqueCall, loopEntryArrCells, loopBackEdgeStates } = env;
  if (ctx.tamper.builtinProtoTouched || loopHadOpaqueCall.has(hdrBid)) return state;
  const arrV = D.getReg(state, guardMeta.arrReg);
  if (!arrV || arrV.kind === D.V.BOTTOM || !state.heap) return state;
  const arrVars = D.disjunctVariants(arrV);
  if (arrVars.length === 0) return state;
  const targetIds = [];
  const targetCells = [];
  const seenTarget = new Set();
  for (let vi = 0; vi < arrVars.length; vi++) {
    const av = arrVars[vi];
    if (!av || av.kind !== D.V.OBJECT || !av.objId) return state;
    if (seenTarget.has(av.objId)) continue;
    const ac = D.overlayGet(state.heap, av.objId);
    if (!ac || ac.kind !== 'Array' || ac.getters || ac.protoUnknown ||
        D.cellMeta(ac, 'summary') || !ac.fields) {
      return state;
    }
    seenTarget.add(av.objId);
    targetIds.push(av.objId);
    targetCells.push(ac);
  }
  const idxV = D.getReg(state, guardMeta.idxReg);
  // Case 1: zero-iteration exit (`!(0 < arr.length)` -> `arr.length === 0`).
  // An ordinary Array with length 0 holds zero index elements.
  if (idxV && idxV.kind === D.V.CONCRETE && idxV.value === 0) {
    let nextHeap = state.heap;
    let anyChanged = false;
    for (let ti = 0; ti < targetIds.length; ti++) {
      const arrCell = targetCells[ti];
      const lenV = arrCell.fields.length;
      // Skip variants whose length is provably > 0 (only zero-length variants
      // can actually take the zero-iteration exit).
      if (lenV && ((lenV.kind === D.V.CONCRETE && typeof lenV.value === 'number' && lenV.value > 0) ||
          (lenV.kind === D.V.INTERVAL && typeof lenV.lo === 'number' && lenV.lo > 0))) {
        continue;
      }
      const nf = Object.create(null);
      for (const k in arrCell.fields) {
        if (/^\d+$/.test(k)) continue;
        nf[k] = arrCell.fields[k];
      }
      nf.length = D.concrete(0, 'number', arrCell.origin);
      let nextCell = Object.assign({}, arrCell, { fields: Object.freeze(nf) });
      if (nextCell.meta && Object.prototype.hasOwnProperty.call(nextCell.meta, 'any')) {
        const nm = Object.assign(Object.create(null), nextCell.meta);
        delete nm.any;
        if (Object.keys(nm).length > 0) nextCell.meta = Object.freeze(nm);
        else delete nextCell.meta;
      }
      delete nextCell.maybeAbsentFields;
      nextHeap = D.overlaySet(nextHeap, targetIds[ti], Object.freeze(nextCell));
      anyChanged = true;
    }
    if (!anyChanged) return state;
    return D.deriveState(state, { heap: nextHeap, dynIdx: state.dynIdx, denseRel: state.denseRel });
  }
  // Case 2: post-loop exit (`i >= arr.length` after >=1 iterations).
  const entryMap = loopEntryArrCells.get(hdrBid);
  if (!entryMap) return state;
  for (let ti = 0; ti < targetIds.length; ti++) {
    if (!entryMap.has(targetIds[ti])) return state;
  }
  const backStates = loopBackEdgeStates.get(hdrBid);
  if (!backStates || backStates.length === 0) return state;
  const extractConcreteArrayElemSan = (heap, arrVarsList) => {
    let arrCommon = null;
    for (let avi = 0; avi < arrVarsList.length; avi++) {
      const av = arrVarsList[avi];
      if (!av || av.kind !== D.V.OBJECT || !av.objId) return null;
      const c = D.overlayGet(heap, av.objId);
      if (!c || c.kind !== 'Array' || c.getters || c.protoUnknown || !c.fields ||
          D.cellMeta(c, 'summary') || D.cellMeta(c, 'widened') || D.cellMeta(c, 'any')) {
        return null;
      }
      const lv = c.fields.length;
      if (!lv || lv.kind !== D.V.CONCRETE || typeof lv.value !== 'number' ||
          !Number.isInteger(lv.value) || lv.value < 0) {
        return null;
      }
      for (let idx = 0; idx < lv.value; idx++) {
        const ev = c.fields[String(idx)];
        const es = extractLoopElemGuardSan(ev !== undefined ? ev : D.concrete(undefined, undefined, c.origin));
        if (!es || es.size === 0) return null;
        if (arrCommon === null) {
          arrCommon = new Set(es);
        } else {
          for (const t of Array.from(arrCommon)) {
            if (!es.has(t)) arrCommon.delete(t);
          }
          if (arrCommon.size === 0) return null;
        }
      }
    }
    return arrCommon && arrCommon.size > 0 ? arrCommon : null;
  };
  let commonSan = null;
  let matchedBack = 0;
  for (let bi = 0; bi < backStates.length; bi++) {
    const bs = backStates[bi];
    if (!bs || !bs.heap) return state;
    const bArrV = D.getReg(bs, guardMeta.arrReg);
    const bArrVars = D.disjunctVariants(bArrV);
    if (bArrVars.length === 0) return state;
    let overlapsTarget = false;
    for (let bvi = 0; bvi < bArrVars.length; bvi++) {
      const bv = bArrVars[bvi];
      if (!bv || bv.kind !== D.V.OBJECT || !bv.objId || seenTarget.has(bv.objId)) {
        overlapsTarget = true;
        break;
      }
    }
    if (!overlapsTarget) continue;
    matchedBack++;
    for (let bvi = 0; bvi < bArrVars.length; bvi++) {
      const bv = bArrVars[bvi];
      if (!bv || bv.kind !== D.V.OBJECT || !bv.objId || !entryMap.has(bv.objId)) return state;
    }
    let bSan = null;
    if (bs.dynIdx) {
      const oRef = resolveDynRef(bs, defs, guardMeta.arrReg);
      const kRef = resolveDynRef(bs, defs, guardMeta.idxReg);
      if (oRef && kRef) {
        const dk = oRef.key + '\0' + kRef.key;
        const dEntry = Object.prototype.hasOwnProperty.call(bs.dynIdx, dk) ? bs.dynIdx[dk] : null;
        if (dEntry && ctx && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(dk)) {
          if (!ctx.walk.entryDynIdxHitKeys) ctx.walk.entryDynIdxHitKeys = new Set();
          ctx.walk.entryDynIdxHitKeys.add(dk);
        }
        if (dEntry && !dEntry.partial && Array.isArray(dEntry.objIds)) {
          let coversAll = true;
          for (let bvi = 0; bvi < bArrVars.length; bvi++) {
            if (dEntry.objIds.indexOf(bArrVars[bvi].objId) === -1) { coversAll = false; break; }
          }
          if (coversAll) bSan = extractLoopElemGuardSan(dEntry.val);
        }
      }
    }
    if (!bSan || bSan.size === 0) {
      bSan = extractConcreteArrayElemSan(bs.heap, bArrVars);
    }
    if (!bSan || bSan.size === 0) return state;
    if (commonSan === null) {
      commonSan = new Set(bSan);
    } else {
      for (const t of Array.from(commonSan)) {
        if (!bSan.has(t)) commonSan.delete(t);
      }
      if (commonSan.size === 0) return state;
    }
  }
  if (matchedBack === 0 || !commonSan || commonSan.size === 0) return state;
  const addSanToElem = (ev) => {
    if (!ev || ev.kind === D.V.BOTTOM) return ev;
    const vs = D.disjunctVariants(ev);
    if (vs.length === 0) return ev;
    const mapped = [];
    let anyMod = false;
    for (let vi = 0; vi < vs.length; vi++) {
      const v = vs[vi];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.CONCRETE && v.value === undefined) {
        mapped.push(v);
        continue;
      }
      const merged = TF.unionFacts(v.sanitizedFor, commonSan);
      const nv = merged ? D.withSanitizedFor(v, merged) : v;
      if (nv !== v) anyMod = true;
      mapped.push(nv);
    }
    if (!anyMod) return ev;
    return mapped.length === 1 ? mapped[0] : D.joinMany(mapped, typeDB);
  };
  let nextHeap = state.heap;
  let anyCellChanged = false;
  for (let ti = 0; ti < targetIds.length; ti++) {
    const arrCell = targetCells[ti];
    const nf = Object.create(null);
    let changed = false;
    for (const k in arrCell.fields) {
      if (/^\d+$/.test(k)) {
        const nextV = addSanToElem(arrCell.fields[k]);
        nf[k] = nextV;
        if (nextV !== arrCell.fields[k]) changed = true;
      } else {
        nf[k] = arrCell.fields[k];
      }
    }
    let nextMeta = arrCell.meta;
    const curAny = D.cellMeta(arrCell, 'any');
    if (curAny) {
      const nextAny = addSanToElem(curAny);
      if (nextAny !== curAny) {
        changed = true;
        const nm = Object.assign(Object.create(null), arrCell.meta || null);
        nm.any = nextAny;
        nextMeta = Object.freeze(nm);
      }
    }
    if (changed) {
      const nextCellObj = Object.assign({}, arrCell, { fields: Object.freeze(nf) });
      if (nextMeta) nextCellObj.meta = nextMeta;
      nextHeap = D.overlaySet(nextHeap, targetIds[ti], Object.freeze(nextCellObj));
      anyCellChanged = true;
    }
  }
  if (!anyCellChanged) return state;
  return D.deriveState(state, { heap: nextHeap, dynIdx: state.dynIdx, denseRel: state.denseRel });
}

function isPrimitiveStringValue(v) {
  if (!v || v.kind === D.V.BOTTOM) return false;
  const vs = D.disjunctVariants(v);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const vv = vs[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') continue;
    if (vv.kind === D.V.STR_PATTERN) continue;
    if (vv.kind === D.V.OPAQUE && vv.typeName === 'String') continue;
    if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
        vv.values.every(x => typeof x === 'string')) continue;
    return false;
  }
  return true;
}

function stringProtoScannerTampered(heap) {
  if (!heap) return false;
  const sp = D.overlayGet(heap, 'builtin:String.prototype');
  if (!sp || !sp.fields) return false;
  const methods = ['charCodeAt', 'codePointAt', 'charAt', 'at', 'substring', 'slice'];
  for (let i = 0; i < methods.length; i++) {
    if (Object.prototype.hasOwnProperty.call(sp.fields, methods[i])) return true;
  }
  return false;
}

function extractValueContentTokens(val, typeDB) {
  if (!val || val.kind === D.V.BOTTOM) return null;
  const vs = D.disjunctVariants(val);
  if (vs.length === 0) return null;
  let common = null;
  for (let i = 0; i < vs.length; i++) {
    const v = vs[i];
    if (!v || v.kind === D.V.BOTTOM) continue;
    let toks = null;
    if (TF.isLabelled(v)) {
      const vf = TF.factsOfValue(v);
      if (vf && vf.size > 0 && vf.has(TF.T_ATOM)) toks = vf;
    } else if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
      toks = TF.factsFromLiterals([v.value]);
    } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
        v.values.every(x => typeof x === 'string')) {
      toks = TF.factsFromLiterals(v.values);
    } else {
      const sum = TF.trustedSummary(typeDB, v);
      if (sum && sum.built && sum.content && sum.content.size > 0) toks = sum.content;
    }
    if (!toks) return null;
    if (common === null) {
      common = new Set();
      for (const t of toks) if (TF.isContentToken(t)) common.add(t);
    } else {
      for (const t of Array.from(common)) {
        if (!toks.has(t)) common.delete(t);
      }
    }
    if (common.size === 0) return null;
  }
  return common && common.size > 0 ? common : null;
}

function narrowCharScannerOnExit(hdrBid, scMeta, state, isZeroIterExit, env) {
  const { typeDB, charScannerRegexes, charScannerBackVisited, charScannerSkipVals, charScannerInitAccs, charScannerFlushRepls } = env;
  if (!state || !state.regs) return state;
  if (stringProtoScannerTampered(state.heap)) return state;
  const strV = D.getReg(state, scMeta.strReg);
  if (!isPrimitiveStringValue(strV)) return state;

  // 1. Content tokens guaranteed absent in `a[0 .. e_0 - 1]`.
  let prefixChars = null;
  if (scMeta.initKind === 'zero') {
    prefixChars = new Set();
    for (let i = 0; i < TF.CHAR_TOKENS.length; i++) prefixChars.add(TF.charToken(TF.CHAR_TOKENS[i]));
    prefixChars.add(TF.T_WS);
  } else {
    const reVals = charScannerRegexes.get(hdrBid);
    if (!reVals || reVals.length === 0) return state;
    for (let ri = 0; ri < reVals.length; ri++) {
      const rv = reVals[ri];
      const rVars = D.disjunctVariants(rv);
      if (rVars.length === 0) return state;
      for (let vi = 0; vi < rVars.length; vi++) {
        const vv = rVars[vi];
        if (!vv || vv.kind !== D.V.CONCRETE || !vv.value || typeof vv.value !== 'object') return state;
        const nf = TF.factsFromNegatedRegexValue(vv.value);
        if (!nf || nf.size === 0) return state;
        if (prefixChars === null) {
          prefixChars = new Set();
          for (const t of nf) if (TF.isContentToken(t)) prefixChars.add(t);
        } else {
          for (const t of Array.from(prefixChars)) {
            if (!nf.has(t)) prefixChars.delete(t);
          }
        }
        if (prefixChars.size === 0) return state;
      }
    }
  }
  if (!prefixChars || prefixChars.size === 0) return state;

  const applyCursorFacts = (st, factsSet) => {
    const curT = D.getReg(st, scMeta.cursorReg);
    if (!curT || curT.kind === D.V.BOTTOM) return st;
    const merged = curT.sanitizedFor ? TF.unionFacts(factsSet, curT.sanitizedFor) : D.freezeSet(factsSet);
    return D.setReg(st, scMeta.cursorReg, D.withSanitizedFor(curT, merged));
  };

  // Zero-iteration exit (`e_0 >= a.length`): `s` is untouched `s_0`, and
  // `a[t .. e - 1]` is `a[0 .. e_0 - 1]`, which strictly satisfies `prefixChars`.
  if (isZeroIterExit) {
    return applyCursorFacts(state, prefixChars);
  }

  // Post-loop exit (`>= 1` iterations): require loop body back-edge & flush
  // observations, intersect `prefixChars` with every skip path's excluded
  // char tokens, and verify `initAcc` + every flush replacement string.
  if (!charScannerBackVisited.has(hdrBid)) return state;
  const charFacts = new Set(prefixChars);
  if (scMeta.skipEdges.length > 0) {
    const skipVals = charScannerSkipVals.get(hdrBid);
    if (skipVals && skipVals.length > 0) {
      for (let si = 0; si < skipVals.length; si++) {
        const sv = skipVals[si];
        const sVars = D.disjunctVariants(sv);
        if (sVars.length === 0) return state;
        for (let vi = 0; vi < sVars.length; vi++) {
          const vv = sVars[vi];
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (!vv.sanitizedFor || vv.sanitizedFor.size === 0) return state;
          for (const t of Array.from(charFacts)) {
            if (!vv.sanitizedFor.has(t)) charFacts.delete(t);
          }
          if (charFacts.size === 0) return state;
        }
      }
    }
  }
  if (charFacts.size === 0) return state;

  const initAccVals = charScannerInitAccs.get(hdrBid);
  if (!initAccVals || initAccVals.length === 0) return state;
  let initAccFacts = null;
  for (let ii = 0; ii < initAccVals.length; ii++) {
    const itoks = extractValueContentTokens(initAccVals[ii], typeDB);
    if (!itoks) return state;
    if (initAccFacts === null) {
      initAccFacts = new Set(itoks);
    } else {
      for (const t of Array.from(initAccFacts)) {
        if (!itoks.has(t)) initAccFacts.delete(t);
      }
    }
    if (initAccFacts.size === 0) return state;
  }

  const flushRepls = charScannerFlushRepls.get(hdrBid);
  if (!flushRepls || flushRepls.length === 0) return state;
  const joinedRepl = flushRepls.length === 1 ? flushRepls[0] : D.joinMany(flushRepls, typeDB);
  let removedChars = '';
  for (let i = 0; i < TF.CHAR_TOKENS.length; i++) {
    const ch = TF.CHAR_TOKENS[i];
    if (charFacts.has(TF.charToken(ch))) removedChars += ch;
  }
  if (charFacts.has(TF.T_WS)) removedChars += '\t\n\f\r ';
  if (removedChars.length === 0) return state;
  const replFacts = TF.replaceCallbackFacts(typeDB, null, joinedRepl, removedChars, true);
  if (!replFacts || replFacts.size === 0) return state;

  const accTokens = new Set();
  for (const t of replFacts) {
    if (!TF.isContentToken(t)) continue;
    if (t === TF.T_ENT) {
      if (initAccFacts.has(TF.T_ENT) || initAccFacts.has(TF.charToken('&'))) accTokens.add(t);
    } else if (initAccFacts.has(t)) {
      accTokens.add(t);
    }
  }
  if (accTokens.size === 0) return state;
  const closedAccFacts = TF.closeAtom(accTokens);

  let nextState = applyCursorFacts(state, charFacts);
  const curAcc = D.getReg(nextState, scMeta.accReg);
  if (curAcc && curAcc.kind !== D.V.BOTTOM) {
    const updatedAcc = D.disjunctMap(curAcc, (vv) => {
      if (!vv || !TF.isLabelled(vv)) return vv;
      return D.withSanitizedFor(vv, TF.unionFacts(closedAccFacts, vv.sanitizedFor));
    });
    if (updatedAcc !== curAcc) {
      nextState = D.setReg(nextState, scMeta.accReg, updatedAcc);
    }
  }
  return nextState;
}

function stringProtoIndexOfTampered(heap) {
  if (!heap) return false;
  const sp = D.overlayGet(heap, 'builtin:String.prototype');
  if (!sp || !sp.fields) return false;
  const methods = ['indexOf', 'substring', 'slice'];
  for (let i = 0; i < methods.length; i++) {
    if (Object.prototype.hasOwnProperty.call(sp.fields, methods[i])) return true;
  }
  return false;
}

function narrowIndexOfReplaceOnExit(ioMeta, state, typeDB) {
  if (!state || !state.regs) return state;
  if (stringProtoIndexOfTampered(state.heap)) return state;
  const srcV = D.getReg(state, ioMeta.srcReg);
  if (!isPrimitiveStringValue(srcV)) return state;
  const findV = D.getReg(state, ioMeta.findReg);
  if (!findV || findV.kind !== D.V.CONCRETE || typeof findV.value !== 'string' ||
      findV.value.length === 0 || TF.isLabelled(findV)) {
    return state;
  }
  const replV = D.getReg(state, ioMeta.replReg);
  if (!replV || TF.isLabelled(replV)) return state;
  let repls = null;
  if (replV.kind === D.V.CONCRETE && typeof replV.value === 'string') {
    repls = [replV.value];
  } else if (replV.kind === D.V.ONE_OF && Array.isArray(replV.values) && replV.values.length > 0 &&
      replV.values.every(x => typeof x === 'string')) {
    repls = replV.values;
  }
  if (!repls) return state;

  const srcVars = D.disjunctVariants(srcV);
  let anyTaintedSrc = false;
  let allSrcAtom = true;
  let commonSrcFacts = null;
  let commonBroken = false;
  for (let i = 0; i < srcVars.length; i++) {
    const vv = srcVars[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    let vf = null;
    if (TF.isLabelled(vv)) {
      anyTaintedSrc = true;
      vf = TF.factsOfValue(vv);
      if (vf && !vf.has(TF.T_ATOM)) allSrcAtom = false;
    } else {
      vf = TF.wholeContentFactsOfUntainted(typeDB, vv);
    }
    if (!vf || vf.size === 0) {
      commonSrcFacts = null;
      commonBroken = true;
    } else if (!commonBroken) {
      if (commonSrcFacts === null) {
        commonSrcFacts = new Set(vf);
      } else {
        for (const t of Array.from(commonSrcFacts)) {
          if (!vf.has(t)) commonSrcFacts.delete(t);
        }
        if (commonSrcFacts.size === 0) {
          commonSrcFacts = null;
          commonBroken = true;
        }
      }
    }
  }
  if (!anyTaintedSrc) return state;

  const find = findV.value;
  const removed = find.length === 1 ? find : null;
  const resFacts = TF.replaceFacts(commonSrcFacts, removed, repls, true, true);

  // Suffix `tail` starts either at index 0 or immediately after an occurrence of
  // `find`, and satisfies `tail.indexOf(find) === -1`.
  const tailSet = new Set();
  const sub = commonSrcFacts ? TF.propagate('substring', commonSrcFacts) : null;
  if (sub) {
    for (const t of sub) tailSet.add(t);
  }
  if (find.length === 1 && TF.CHAR_TOKENS.indexOf(find) !== -1) {
    tailSet.add(TF.charToken(find));
  }
  // Splitting immediately after a character `!== '\\'` never bisects a maximal
  // run of backslashes, so `T_JS_BS_EVEN` is exact on every post-split suffix.
  if (commonSrcFacts && commonSrcFacts.has(TF.T_JS_BS_EVEN) && find[find.length - 1] !== '\\') {
    tailSet.add(TF.T_JS_BS_EVEN);
  }
  const SPECIAL_KEYS = ['__proto__', 'constructor', 'prototype'];
  for (let si = 0; si < SPECIAL_KEYS.length; si++) {
    const sk = SPECIAL_KEYS[si];
    if (sk.indexOf(find) !== -1) {
      tailSet.add('!sub:' + sk);
      tailSet.add('!' + sk);
      tailSet.add('!str:' + sk);
    }
  }
  if (tailSet.has(TF.charToken('\\'))) tailSet.add(TF.T_JS_BS_EVEN);
  if (tailSet.has(TF.T_JS_BS_EVEN)) {
    if (tailSet.has(TF.charToken("'"))) tailSet.add(TF.T_JS_SQUOT_ESC);
    if (tailSet.has(TF.charToken('"'))) tailSet.add(TF.T_JS_DQUOT_ESC);
  }
  const tailFacts = tailSet.size > 0
    ? (allSrcAtom ? TF.closeAtom(tailSet) : D.freezeSet(tailSet))
    : null;

  const untaintedJsEscOf = (f) => {
    if (!f || f.size === 0) return null;
    const s = new Set();
    if (f.has(TF.T_JS_BS_EVEN)) s.add(TF.T_JS_BS_EVEN);
    if (f.has(TF.T_JS_SQUOT_ESC)) s.add(TF.T_JS_SQUOT_ESC);
    if (f.has(TF.T_JS_DQUOT_ESC)) s.add(TF.T_JS_DQUOT_ESC);
    return s.size > 0 ? D.freezeSet(s) : null;
  };
  let nextState = state;
  if (resFacts && resFacts.size > 0) {
    const curRes = D.getReg(nextState, ioMeta.resReg);
    if (curRes && curRes.kind !== D.V.BOTTOM) {
      const untaintedResEsc = untaintedJsEscOf(resFacts);
      const updatedRes = D.disjunctMap(curRes, (vv) => {
        if (!vv || vv.kind === D.V.BOTTOM) return vv;
        if (TF.isLabelled(vv)) {
          return D.withSanitizedFor(vv, TF.unionFacts(resFacts, vv.sanitizedFor));
        }
        if (untaintedResEsc && vv.kind === D.V.OPAQUE && vv.typeName === 'String') {
          return D.withSanitizedFor(vv, TF.unionFacts(untaintedResEsc, vv.sanitizedFor));
        }
        return vv;
      });
      if (updatedRes !== curRes) nextState = D.setReg(nextState, ioMeta.resReg, updatedRes);
    }
  }
  if (tailFacts && tailFacts.size > 0) {
    const curCar = D.getReg(nextState, ioMeta.carrierReg);
    if (curCar && curCar.kind !== D.V.BOTTOM) {
      const updatedCar = ioMeta.mode === 'rem'
        ? D.disjunctMap(curCar, (vv) => {
            if (!vv || vv.kind === D.V.BOTTOM) return vv;
            if (TF.isLabelled(vv)) {
              return D.withSanitizedFor(vv, TF.unionFacts(tailFacts, vv.sanitizedFor));
            }
            if (vv.kind === D.V.OPAQUE && vv.typeName === 'String') {
              return D.withSanitizedFor(vv, TF.unionFacts(tailFacts, vv.sanitizedFor));
            }
            return vv;
          })
        : D.disjunctMap(curCar, (vv) => {
            if (!vv || vv.kind === D.V.BOTTOM) return vv;
            return D.withSanitizedFor(vv, vv.sanitizedFor ? TF.unionFacts(tailFacts, vv.sanitizedFor) : tailFacts);
          });
      if (updatedCar !== curCar) nextState = D.setReg(nextState, ioMeta.carrierReg, updatedCar);
    }
  }
  return nextState;
}

function extractIndexOfTailFacts(carrierVal, mode) {
  if (!carrierVal || carrierVal.kind === D.V.BOTTOM) return null;
  const vs = D.disjunctVariants(carrierVal);
  if (vs.length === 0) return null;
  let common = null;
  for (let i = 0; i < vs.length; i++) {
    const vv = vs[i];
    if (!vv || vv.kind === D.V.BOTTOM) continue;
    let vf = null;
    if (mode === 'pos') {
      vf = vv.sanitizedFor;
    } else if (TF.isLabelled(vv)) {
      vf = TF.factsOfValue(vv);
    } else if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') {
      vf = TF.factsFromLiterals([vv.value]);
    } else if (vv.kind === D.V.OPAQUE && vv.typeName === 'String' && vv.sanitizedFor) {
      vf = vv.sanitizedFor;
    }
    if (!vf || vf.size === 0) return null;
    if (common === null) {
      common = new Set(vf);
    } else {
      for (const t of Array.from(common)) {
        if (!vf.has(t)) common.delete(t);
      }
      if (common.size === 0) return null;
    }
  }
  return common && common.size > 0 ? D.freezeSet(common) : null;
}

module.exports = {
  narrowValidatedArrayOnExit,
  narrowCharScannerOnExit,
  narrowIndexOfReplaceOnExit,
  extractIndexOfTailFacts,
};

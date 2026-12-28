// worklist/refine/tostring-equality.js — special-key inequality and
// Object.prototype.toString / constructor.name guard refinements.
//
// Layer 3 (depends only on Layers 0-2). Strictly iterative; zero catch clauses.

"use strict";

const { OP } = require("../../ir.js");
const D = require("../../domain.js");
const TF = require("../../taint-facts.js");
const {
  SPECIAL_STR_KEY_FACT_SETS,
  exactObjectToStringTag,
  hasCustomToStringTag,
  isGlobalCtorTypeName,
  lookupModuleFn,
  specialKeyFactsFromExcluded,
} = require("./core-helpers.js");
const {
  addGuardFacts,
  builtinMethodTampered,
  calleeIsUserFunction,
  refineArrayElementsExclude,
  refineClosureCellIfRead,
  refineStringContains,
  refineStringNotContains,
} = require("./closure-and-guards.js");
const { extractExactConcreteCollectionValues } = require("./allowlists-and-loops.js");

function refineSpecialAndToStringEq(state, ctx, defs, varReg, lit, op, wantEq, refined, specialFact) {
  if (specialFact && refined && refined.kind !== D.V.BOTTOM) {
    // ECMA-262 §7.2.15 vs §7.1.19: strict inequality `k !== '__proto__'` only
    // rules out `ToPropertyKey(k) === '__proto__'` when `k` is provably a
    // primitive (an Array/Object such as `['__proto__']` satisfies strict
    // `k !== '__proto__'` yet coerces to `'__proto__'` in `obj[k]`, CVE-2026-26021).
    const isDefinitelyPrimitiveKey = (kv) => {
      if (!kv || kv.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(kv);
      if (vs.length === 0) return false;
      for (let vi = 0; vi < vs.length; vi++) {
        const vv = vs[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind === D.V.CONCRETE) {
          if (vv.value === null || typeof vv.value !== 'object') continue;
          return false;
        }
        if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) continue;
        if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
            vv.values.every(x => x === null || typeof x !== 'object')) {
          continue;
        }
        if (vv.kind === D.V.OPAQUE &&
            (vv.typeName === 'String' || vv.typeName === 'Number' || vv.typeName === 'Boolean' ||
             vv.typeName === 'BigInt' || vv.typeName === 'Symbol')) {
          continue;
        }
        return false;
      }
      return true;
    };
    const isStrictCmp = op === '===' || op === '!==';
    if (!isStrictCmp || isDefinitelyPrimitiveKey(refined)) {
      state = addGuardFacts(state, defs, varReg, specialFact);
    } else {
      const strFact = SPECIAL_STR_KEY_FACT_SETS.get(lit);
      if (strFact) state = addGuardFacts(state, defs, varReg, strFact);
      // ECMA-262 §7.2.15 + §7.1.19: inside a Disjunct mixing primitives and
      // objects, every primitive variant (e.g. Opaque('String')) already
      // satisfies `v !== lit => ToPropertyKey(v) !== lit`, while non-primitive
      // variants keep only `!str:<lit>` so coerced `['__proto__']` stays tracked.
      if (refined.kind === D.V.DISJUNCT && Array.isArray(refined.variants)) {
        const curVal = D.getReg(state, varReg);
        if (curVal && curVal.kind === D.V.DISJUNCT) {
          let changed = false;
          const nextVal = D.disjunctMap(curVal, (vv) => {
            if (!vv || vv.kind === D.V.BOTTOM || !isDefinitelyPrimitiveKey(vv)) return vv;
            if ((vv.labels && vv.labels.size > 0) ||
                vv.kind === D.V.OPAQUE || vv.kind === D.V.TOP || vv.kind === D.V.STR_PATTERN) {
              const merged = TF.unionFacts(specialFact, vv.sanitizedFor);
              if (merged !== vv.sanitizedFor) {
                changed = true;
                return D.withSanitizedFor(vv, merged);
              }
            }
            return vv;
          });
          if (changed) {
            state = D.refineReg(state, varReg, nextVal);
            state = refineClosureCellIfRead(state, defs, varReg, nextVal);
          }
        }
      }
    }
  } else if (!wantEq && refined && refined.kind !== D.V.BOTTOM && (op === '===' || op === '!==') &&
      ((typeof lit === 'string' && lit.length === 1) ||
       (typeof lit === 'number' && Number.isInteger(lit) && lit >= 0 && lit <= 0xFFFF))) {
    const rDef = defs.get(varReg);
    const isPrimitiveStringVal = (sv) => {
      if (!sv || sv.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(sv);
      if (vs.length === 0) return false;
      for (let vi = 0; vi < vs.length; vi++) {
        const vv = vs[vi];
        if (!vv || vv.kind === D.V.BOTTOM) continue;
        if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') continue;
        if (vv.kind === D.V.OPAQUE && vv.typeName === 'String') continue;
        if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.length > 0 &&
            vv.values.every(x => typeof x === 'string')) continue;
        return false;
      }
      return true;
    };
    if (typeof lit === 'string' && lit.length === 1 && TF.CHAR_TOKENS.indexOf(lit) !== -1 && rDef) {
      const isSingleCharStr =
        (rDef.op === OP.CALL && (rDef.methodName === 'charAt' || rDef.methodName === 'at') &&
          rDef.thisArg != null && !calleeIsUserFunction(state, rDef) && !builtinMethodTampered(ctx, state, rDef) &&
          isPrimitiveStringVal(D.getReg(state, rDef.thisArg))) ||
        (rDef.op === OP.GET_INDEX && rDef.object != null &&
          isPrimitiveStringVal(D.getReg(state, rDef.object)));
      if (isSingleCharStr) {
        state = addGuardFacts(state, defs, varReg, TF.closeAtom([TF.charToken(lit)]));
      }
    } else if (typeof lit === 'number' && Number.isInteger(lit) && lit >= 0 && lit <= 0xFFFF &&
        rDef && rDef.op === OP.CALL && (rDef.methodName === 'charCodeAt' || rDef.methodName === 'codePointAt') &&
        rDef.thisArg != null && !calleeIsUserFunction(state, rDef) && !builtinMethodTampered(ctx, state, rDef) &&
        isPrimitiveStringVal(D.getReg(state, rDef.thisArg))) {
      const ch = String.fromCharCode(lit);
      if (TF.CHAR_TOKENS.indexOf(ch) !== -1) {
        const curV = D.getReg(state, varReg);
        if (curV && curV.kind !== D.V.BOTTOM) {
          const tok = TF.charToken(ch);
          const nextV = D.disjunctMap(curV, (vv) => {
            if (!vv || vv.kind === D.V.BOTTOM) return vv;
            const merged = vv.sanitizedFor ? D.freezeSet([...vv.sanitizedFor, tok]) : D.freezeSet([tok]);
            return D.withSanitizedFor(vv, merged);
          });
          state = D.refineReg(state, varReg, nextV);
        }
      }
    }
  } else if (wantEq && typeof lit === 'string' && lit.length === 1 && (op === '===' || op === '==')) {
    const cDef = defs.get(varReg);
    if (cDef && cDef.op === OP.CALL && (cDef.methodName === 'charAt' || cDef.methodName === 'at') &&
        cDef.thisArg != null && Array.isArray(cDef.args) && cDef.args.length >= 1 &&
        !calleeIsUserFunction(state, cDef) && !builtinMethodTampered(ctx, state, cDef)) {
      const idxReg = cDef.args[0];
      const idxVal = D.getReg(state, idxReg);
      let isFirstChar = !!(idxVal && idxVal.kind === D.V.CONCRETE && idxVal.value === 0);
      let isLastChar = !!(cDef.methodName === 'at' && idxVal && idxVal.kind === D.V.CONCRETE && idxVal.value === -1);
      if (!isFirstChar && !isLastChar && cDef.methodName === 'charAt') {
        const idxDef = defs.get(idxReg);
        if (idxDef && idxDef.op === OP.BIN_OP && idxDef.operator === '-') {
          const rhsV = D.getReg(state, idxDef.right);
          const lhsDef = defs.get(idxDef.left);
          if (rhsV && rhsV.kind === D.V.CONCRETE && rhsV.value === 1 &&
              lhsDef && lhsDef.op === OP.GET_PROP && lhsDef.propName === 'length' &&
              lhsDef.object === cDef.thisArg) {
            isLastChar = true;
          }
        }
      }
      if (isFirstChar || isLastChar) {
        const sReg = cDef.thisArg;
        const sVal = D.getReg(state, sReg);
        const refineStrEdge = (vv) => {
          if (!vv || vv.kind === D.V.BOTTOM) return vv;
          if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string') {
            if (isFirstChar) return vv.value.charAt(0) === lit ? vv : D.bottom();
            return vv.value.length > 0 && vv.value.charAt(vv.value.length - 1) === lit ? vv : D.bottom();
          }
          if (vv.kind === D.V.ONE_OF && vv.typeName === 'string' && Array.isArray(vv.values)) {
            const kept = vv.values.filter(x => typeof x === 'string' &&
              (isFirstChar ? x.charAt(0) === lit : (x.length > 0 && x.charAt(x.length - 1) === lit)));
            if (kept.length === 0) return D.bottom();
            if (kept.length === vv.values.length) return vv;
            return kept.length === 1 ? D.concrete(kept[0], 'string', vv.provenance, vv.labels, vv.assumptionIds) : D.oneOf(kept, 'string', vv.provenance, vv.labels);
          }
          if (vv.kind === D.V.OPAQUE && (!vv.typeName || vv.typeName === 'String' || vv.typeName === 'string')) {
            const oldSp = vv.strPattern;
            let pre = (oldSp && oldSp.prefix) || '';
            let suf = (oldSp && oldSp.suffix) || '';
            if (isFirstChar) {
              if (pre.length > 0) {
                if (pre.charAt(0) !== lit) return D.bottom();
              } else {
                pre = lit;
              }
            } else {
              if (suf.length > 0) {
                if (suf.charAt(suf.length - 1) !== lit) return D.bottom();
              } else {
                suf = lit;
              }
            }
            if (oldSp && pre === (oldSp.prefix || '') && suf === (oldSp.suffix || '')) return vv;
            const nextSp = oldSp && typeof oldSp.exactLength === 'number'
              ? Object.freeze({ prefix: pre, suffix: suf, exactLength: oldSp.exactLength })
              : Object.freeze({ prefix: pre, suffix: suf });
            const copy = Object.assign({}, vv, { typeName: 'String', strPattern: nextSp });
            if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
            return Object.freeze(copy);
          }
          return vv;
        };
        if (sVal && sVal.kind !== D.V.BOTTOM) {
          const nextS = sVal.kind === D.V.DISJUNCT ? D.disjunctMap(sVal, refineStrEdge) : refineStrEdge(sVal);
          if (nextS !== sVal) {
            state = D.refineReg(state, sReg, nextS);
            state = refineClosureCellIfRead(state, defs, sReg, nextS);
          }
        }
      }
    }
  } else if (typeof lit === 'string' && lit.startsWith('[object ') && lit.endsWith(']')) {
    const peelCopyLocal = (dMap, reg) => {
      let r = reg;
      const seen = new Set();
      while (r != null && !seen.has(r)) {
        seen.add(r);
        const d = dMap && dMap.get(r);
        if (d && d.op === OP.COPY && d.src != null) { r = d.src; continue; }
        break;
      }
      return r;
    };
    const isObjToStringBound = (v) => !!(v && v.kind === D.V.BOUND_METHOD &&
      v.ownerType === 'Object' && v.methodName === 'toString');
    const resolveToStringTargetReg = () => {
      const rootReg = peelCopyLocal(defs, varReg);
      const callDef = defs.get(rootReg);
      if (!callDef || callDef.op !== OP.CALL || !callDef.args || callDef.args.length < 1) return null;
      if (callDef.methodName === 'call' && callDef.thisArg != null &&
          !calleeIsUserFunction(state, callDef) && !builtinMethodTampered(ctx, state, callDef)) {
        const fnVal = D.getReg(state, callDef.thisArg);
        if (isObjToStringBound(fnVal)) return callDef.args[0];
        return null;
      }
      if (callDef.methodName || callDef.callee == null || !ctx || !ctx.module) return null;
      if (ctx.tamper.methodNames && ctx.tamper.methodNames.has('call')) return null;
      const fpCell = state && state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
      if (fpCell && ((fpCell.fields && Object.prototype.hasOwnProperty.call(fpCell.fields, 'call')) ||
          (fpCell.getters && Object.prototype.hasOwnProperty.call(fpCell.getters, 'call')) ||
          (fpCell.deleted && fpCell.deleted.has('call')) ||
          (D.cellMeta(fpCell, 'computedWrite') &&
            !D.keyValueExcludesProp(D.cellMeta(fpCell, 'computedWriteKey'), 'call', '!call')) ||
          D.cellMeta(fpCell, 'any'))) {
        return null;
      }
      const calleeVal = D.getReg(state, callDef.callee);
      if (!calleeVal || calleeVal.kind === D.V.BOTTOM) return null;
      const calleeVars = D.disjunctVariants(calleeVal);
      if (calleeVars.length === 0) return null;
      let agreedParamIdx = -1;
      for (let vi = 0; vi < calleeVars.length; vi++) {
        const cv = calleeVars[vi];
        if (!cv || cv.kind !== D.V.CLOSURE || !cv.functionId) return null;
        const fn = lookupModuleFn(ctx, cv.functionId);
        if (!fn || fn.isAsync || fn.isGenerator || !fn.cfg || !fn.cfg.blocks ||
            fn.cfg.blocks.size === 0 || fn.cfg.blocks.size > 4 || !Array.isArray(fn.params)) {
          return null;
        }
        const fnDefs = fn._defs || (() => {
          const m = new Map();
          for (const [, blk] of fn.cfg.blocks) {
            if (!blk || !Array.isArray(blk.instructions)) continue;
            for (let ii = 0; ii < blk.instructions.length; ii++) {
              const ins = blk.instructions[ii];
              if (ins && ins.dest != null) m.set(ins.dest, ins);
            }
          }
          return m;
        })();
        let retCount = 0;
        for (const [, blk] of fn.cfg.blocks) {
          if (!blk) continue;
          const instrs = blk.instructions || [];
          for (let ii = 0; ii < instrs.length; ii++) {
            const ins = instrs[ii];
            if (!ins) continue;
            if (ins.op !== OP.COPY && ins.op !== OP.GET_PROP && ins.op !== OP.LOAD_CELL &&
                ins.op !== OP.GET_GLOBAL && ins.op !== OP.CALL) {
              return null;
            }
            if (ins.op === OP.CALL && ins.methodName !== 'call') return null;
          }
          const term = blk.terminator;
          if (!term || term.op !== OP.RETURN) continue;
          retCount++;
          const retReg = peelCopyLocal(fnDefs, term.value);
          const innerCall = fnDefs.get(retReg);
          if (!innerCall || innerCall.op !== OP.CALL || innerCall.methodName !== 'call' ||
              innerCall.thisArg == null || !innerCall.args || innerCall.args.length < 1) {
            return null;
          }
          const innerThis = peelCopyLocal(fnDefs, innerCall.thisArg);
          const innerCalleeDef = fnDefs.get(peelCopyLocal(fnDefs, innerCall.callee));
          if (!innerCalleeDef || innerCalleeDef.op !== OP.GET_PROP || innerCalleeDef.propName !== 'call' ||
              peelCopyLocal(fnDefs, innerCalleeDef.object) !== innerThis) {
            return null;
          }
          const arg0Reg = peelCopyLocal(fnDefs, innerCall.args[0]);
          const pIdx = fn.params.indexOf(arg0Reg);
          if (pIdx < 0 || pIdx >= callDef.args.length) return null;
          if (agreedParamIdx === -1) agreedParamIdx = pIdx;
          else if (agreedParamIdx !== pIdx) return null;
          let resolvedToString = false;
          const thisDef = fnDefs.get(innerThis);
          const findCap = (regId) => {
            if (!Array.isArray(cv.captures)) return null;
            for (let ci = 0; ci < cv.captures.length; ci++) {
              if (cv.captures[ci] && cv.captures[ci].innerReg === regId) return cv.captures[ci];
            }
            return null;
          };
          const liveCapIsObjToString = (cap) => {
            if (!cap || cap.boxed) return false;
            let checkedEnv = false;
            if (state && state.heap && cap.slotKey) {
              if (cap.envCellId) {
                const ec = D.overlayGet(state.heap, cap.envCellId);
                if (ec && ec.fields && Object.prototype.hasOwnProperty.call(ec.fields, cap.slotKey)) {
                  if (!isObjToStringBound(ec.fields[cap.slotKey])) return false;
                  checkedEnv = true;
                }
              }
              if (cap.envCellIds && cap.envCellIds.size > 0) {
                for (const eid of cap.envCellIds) {
                  const ec = D.overlayGet(state.heap, eid);
                  if (ec && ec.fields && Object.prototype.hasOwnProperty.call(ec.fields, cap.slotKey)) {
                    if (!isObjToStringBound(ec.fields[cap.slotKey])) return false;
                    checkedEnv = true;
                  }
                }
              }
            }
            return isObjToStringBound(cap.value) || checkedEnv;
          };
          if (thisDef && thisDef.op === OP.LOAD_CELL && thisDef.cell != null) {
            const cellCap = findCap(peelCopyLocal(fnDefs, thisDef.cell));
            if (cellCap && cellCap.value && cellCap.value.kind === D.V.OBJECT && cellCap.value.objId && state && state.heap) {
              const hc = D.overlayGet(state.heap, cellCap.value.objId);
              if (hc && hc.fields && isObjToStringBound(hc.fields.value)) resolvedToString = true;
            }
          } else if (!thisDef) {
            const directCap = findCap(innerThis);
            if (directCap && liveCapIsObjToString(directCap)) resolvedToString = true;
          } else if (thisDef.op === OP.GET_PROP && thisDef.propName === 'toString') {
            const protoDef = fnDefs.get(peelCopyLocal(fnDefs, thisDef.object));
            const globDef = protoDef && protoDef.op === OP.GET_PROP && protoDef.propName === 'prototype'
              ? fnDefs.get(peelCopyLocal(fnDefs, protoDef.object)) : null;
            if (globDef && globDef.op === OP.GET_GLOBAL && globDef.name === 'Object') {
              const opCell = state && state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
              const opBad = !!(opCell && ((opCell.fields && Object.prototype.hasOwnProperty.call(opCell.fields, 'toString')) ||
                (opCell.getters && Object.prototype.hasOwnProperty.call(opCell.getters, 'toString')) ||
                (opCell.deleted && opCell.deleted.has('toString')) ||
                (D.cellMeta(opCell, 'computedWrite') &&
                  !D.keyValueExcludesProp(D.cellMeta(opCell, 'computedWriteKey'), 'toString', '!toString')) ||
                D.cellMeta(opCell, 'any')));
              const goCell = state && state.heap ? D.overlayGet(state.heap, 'dom:global:Object') : null;
              const goBad = !!(goCell && ((goCell.fields && Object.prototype.hasOwnProperty.call(goCell.fields, 'prototype')) ||
                (D.cellMeta(goCell, 'computedWrite') &&
                  !D.keyValueExcludesProp(D.cellMeta(goCell, 'computedWriteKey'), 'prototype', '!prototype')) ||
                D.cellMeta(goCell, 'any')));
              if (!opBad && !goBad && !(ctx.tamper.methodNames && ctx.tamper.methodNames.has('toString'))) {
                resolvedToString = true;
              }
            }
          }
          if (!resolvedToString) return null;
        }
        if (retCount === 0) return null;
      }
      return agreedParamIdx >= 0 ? callDef.args[agreedParamIdx] : null;
    };
    const targetReg = resolveToStringTargetReg();
    if (targetReg != null) {
      const targetVal = D.getReg(state, targetReg);
      const objTagClean = !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Object.prototype')));
      const arrTagClean = objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Array.prototype')));
      const primTagsClean = (includeFn) => objTagClean && !(state && state.heap && (
        hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:String.prototype')) ||
        hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Number.prototype')) ||
        hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Boolean.prototype')) ||
        (includeFn && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Function.prototype')))
      ));
      const opaqueTagClean = !(ctx && ctx.opaque.toStringTagMutated);
      const narrowToStringAtom = (vv) => {
        if (!vv || vv.kind === D.V.BOTTOM) return vv;
        const tag = exactObjectToStringTag(state, vv, ctx);
        if (tag !== null) {
          return (wantEq ? tag === lit : tag !== lit) ? vv : D.bottom();
        }
        if (vv.kind === D.V.OPAQUE && !vv.domCell && vv.typeNames && vv.typeNames.size > 1) {
          const tagOfTypeName = (tn) => {
            if (tn === 'null' || tn === 'Null') return '[object Null]';
            if (tn === 'undefined' || tn === 'Undefined') return '[object Undefined]';
            if (tn === 'String') {
              return (objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:String.prototype'))))
                ? '[object String]' : null;
            }
            if (tn === 'Number') {
              return (objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Number.prototype'))))
                ? '[object Number]' : null;
            }
            if (tn === 'Boolean') {
              return (objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Boolean.prototype'))))
                ? '[object Boolean]' : null;
            }
            if (!opaqueTagClean) return null;
            if (tn === 'Function' || isGlobalCtorTypeName(tn) ||
                (ctx && ctx.typeDB && ctx.typeDB.types && ctx.typeDB.types[tn] &&
                 (ctx.typeDB.types[tn].call || ctx.typeDB.types[tn].construct))) {
              return (objTagClean && !(state && state.heap && hasCustomToStringTag(D.overlayGet(state.heap, 'builtin:Function.prototype'))))
                ? '[object Function]' : null;
            }
            if (tn === 'Array') return arrTagClean ? '[object Array]' : null;
            if (tn === 'RegExp') return '[object RegExp]';
            if (tn === 'Date') return '[object Date]';
            if (tn === 'Map') return '[object Map]';
            if (tn === 'Set') return '[object Set]';
            return null;
          };
          const mkSub = (tn, tns, setNotArray) => {
            const copy = Object.assign({}, vv, { typeName: tn });
            if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
            if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
            if (setNotArray) copy.notArray = true;
            const base = Object.freeze(copy);
            return (tns && tns.length > 1) ? D.withTypeNames(base, tns) : base;
          };
          let anyChanged = false;
          let keepPlainObj = false;
          let keepPlainObjNotArr = !!vv.notArray;
          let keepArr = false;
          const keptOther = [];
          for (const tn of vv.typeNames) {
            if (tn === 'Object' && (vv.jsonDecoded || vv.jsonOrProto) && opaqueTagClean) {
              if (wantEq && lit === '[object Object]' && arrTagClean) {
                keepPlainObj = true;
                keepPlainObjNotArr = true;
                if (!vv.notArray) anyChanged = true;
                continue;
              }
              if (wantEq && lit === '[object Array]' && arrTagClean) {
                if (!vv.notArray) keepArr = true;
                anyChanged = true;
                continue;
              }
              if (!wantEq && lit === '[object Array]' && arrTagClean) {
                keepPlainObj = true;
                keepPlainObjNotArr = true;
                if (!vv.notArray) anyChanged = true;
                continue;
              }
              if (!wantEq && lit === '[object Object]' && vv.jsonDecoded && objTagClean &&
                  !(ctx && ctx.opaque.metaMutated)) {
                if (!vv.notArray) keepArr = true;
                anyChanged = true;
                continue;
              }
              keepPlainObj = true;
              continue;
            }
            const t = tagOfTypeName(tn);
            if (t !== null) {
              if (wantEq ? (t === lit) : (t !== lit)) {
                if (tn === 'Array') keepArr = true;
                else keptOther.push(tn);
              } else {
                anyChanged = true;
              }
            } else {
              keptOther.push(tn);
            }
          }
          if (anyChanged) {
            const parts = [];
            if (keepPlainObj) parts.push(mkSub('Object', null, keepPlainObjNotArr));
            if (keepArr) parts.push(mkSub('Array', null, false));
            if (keptOther.length > 0) parts.push(mkSub(keptOther[0], keptOther, false));
            if (parts.length === 0) return D.bottom();
            return parts.length === 1 ? parts[0] : D.disjunct(parts, vv.provenance);
          }
          return vv;
        }
        // ECMA-262 §20.1.3.6: when no own or built-in @@toStringTag overrides
        // the default tag, an Array always yields "[object Array]", and among
        // JSON (+ proto) values only a non-Array plain Object yields "[object Object]".
        if (vv.kind === D.V.OPAQUE && !vv.domCell && opaqueTagClean &&
            (vv.jsonDecoded || vv.jsonOrProto)) {
          const mkTypedJson = (tn, tns) => {
            const copy = Object.assign({}, vv, { typeName: tn });
            if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
            if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
            if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
            const base = Object.freeze(copy);
            return (tns && tns.length > 1) ? D.withTypeNames(base, tns) : base;
          };
          const mkNullJson = () => {
            let nv = D.concrete(null, 'null', vv.provenance, vv.labels);
            if (vv.assumptionIds && vv.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, vv.assumptionIds);
            if (vv.sanitizedFor && vv.sanitizedFor.size > 0) nv = D.withSanitizedFor(nv, vv.sanitizedFor);
            if (vv._via && vv._via.length > 0) nv = D.withVia(nv, vv._via);
            return nv;
          };
          if (wantEq && lit === '[object Object]' && arrTagClean) {
            if (vv.typeName === 'Object' && !vv.notArray) {
              return Object.freeze(Object.assign({}, vv, { notArray: true }));
            }
            if (!vv.typeName) {
              if (primTagsClean(!!vv.jsonOrProto)) {
                const copy = Object.assign({}, vv, { typeName: 'Object', notArray: true });
                if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
                if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
                if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
                return Object.freeze(copy);
              }
              if (!vv.notArray) {
                return Object.freeze(Object.assign({}, vv, { notArray: true }));
              }
            }
          } else if (wantEq && lit === '[object Array]' && arrTagClean && primTagsClean(!!vv.jsonOrProto)) {
            if (vv.notArray) return D.bottom();
            if (!vv.typeName || vv.typeName === 'Object') {
              return mkTypedJson('Array', null);
            }
          } else if (!wantEq && lit === '[object Array]' && arrTagClean) {
            if ((!vv.typeName || vv.typeName === 'Object') && !vv.notArray) {
              return Object.freeze(Object.assign({}, vv, { notArray: true }));
            }
          } else if (!wantEq && lit === '[object Object]' && vv.jsonDecoded && objTagClean &&
                     !(ctx && ctx.opaque.metaMutated)) {
            // ECMA-262 §25.5.1 + §20.1.3.6: a reviver-free JSON.parse plain Object
            // has [[Prototype]] = Object.prototype and no Symbol.toStringTag, so
            // Object.prototype.toString.call(v) !== "[object Object]" excludes plain
            // Object, leaving only Array / String / Number / Boolean / null.
            if (vv.typeName === 'Object') {
              return vv.notArray ? D.bottom() : mkTypedJson('Array', null);
            }
            if (!vv.typeName) {
              if (vv.objectOrNull) {
                const parts = [];
                if (!vv.notArray) parts.push(mkTypedJson('Array', null));
                if (!vv.notNull) parts.push(mkNullJson());
                return parts.length === 0 ? D.bottom() : (parts.length === 1 ? parts[0] : D.disjunct(parts, vv.provenance));
              }
              const parts = [];
              if (!vv.notArray) parts.push(mkTypedJson('Array', null));
              parts.push(mkTypedJson('String', ['String', 'Number', 'Boolean']));
              if (!vv.notNull) parts.push(mkNullJson());
              return parts.length === 1 ? parts[0] : D.disjunct(parts, vv.provenance);
            }
          }
        }
        return vv;
      };
      if (targetVal && targetVal.kind === D.V.DISJUNCT && Array.isArray(targetVal.variants)) {
        const kept = [];
        let changed = false;
        for (let i = 0; i < targetVal.variants.length; i++) {
          const vv = targetVal.variants[i];
          const nv = narrowToStringAtom(vv);
          if (nv !== vv) changed = true;
          if (nv && nv.kind !== D.V.BOTTOM) kept.push(nv);
        }
        if (changed) {
          const narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, targetVal.provenance);
          state = D.refineReg(state, targetReg, narrowed);
          state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      } else if (targetVal && targetVal.kind !== D.V.BOTTOM) {
        const narrowed = narrowToStringAtom(targetVal);
        if (narrowed !== targetVal) {
          state = D.refineReg(state, targetReg, narrowed);
          state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      }
    }
  } else if (lit === -1) {
    const idxDef = defs.get(varReg);
    if (idxDef && idxDef.op === OP.CALL &&
        (idxDef.methodName === 'indexOf' || idxDef.methodName === 'lastIndexOf') &&
        idxDef.thisArg != null && idxDef.args && idxDef.args.length >= 1 &&
        !calleeIsUserFunction(state, idxDef) && !builtinMethodTampered(ctx, state, idxDef)) {
      if (wantEq && idxDef.args.length === 1) {
        const excluded = extractExactConcreteCollectionValues(state, D.getReg(state, idxDef.thisArg), idxDef.methodName, true);
        const facts = specialKeyFactsFromExcluded(excluded);
        if (facts) {
          state = addGuardFacts(state, defs, idxDef.args[0], facts);
        } else {
          const needle = D.getReg(state, idxDef.args[0]);
          if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
            state = refineArrayElementsExclude(state, D.getReg(state, idxDef.thisArg), needle.value);
            state = refineStringNotContains(state, defs, idxDef.thisArg, needle);
          }
        }
      } else if (!wantEq) {
        const needle = D.getReg(state, idxDef.args[0]);
        if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
          state = refineStringContains(state, defs, idxDef.thisArg, needle);
        }
      }
    }
  }
  return state;
}

module.exports = {
  refineSpecialAndToStringEq,
};

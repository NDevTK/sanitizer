// worklist/refine/call-predicates.js — method-call guard refinements,
// definite own-key exclusion, and `in` / `instanceof` branch narrowing.
//
// Layer 3 (depends only on Layers 0-2). Strictly iterative; zero catch clauses.

"use strict";

const { OP } = require("../../ir.js");
const D = require("../../domain.js");
const TDB = require("../../typedb.js");
const RX = require("../../regex.js");
const TF = require("../../taint-facts.js");
const GEN = require("../../generations.js");
const {
  OBJECT_PROTO_KEYS,
  SPECIAL_KEY_NAMES,
  isDefiniteArray,
  isDefiniteNonArray,
  isGlobalCtorTypeName,
  lookupModuleFn,
  resolveCtorName,
  specialKeyFactsFromExcluded,
} = require("./core-helpers.js");
const {
  addGuardFacts,
  applySpecialStableInequality,
  builtinMethodTampered,
  calleeIsUserFunction,
  fnStrictEqKind,
  isStringReceiver,
  peelStringIdentityReg,
  refineArrayElementsExclude,
  refineClosureCellIfRead,
  refineStringContains,
  refineStringNotContains,
  resetStatefulRegExpLastIndexOnNoMatch,
  resolveDynRef,
} = require("./closure-and-guards.js");
const {
  extractExactConcreteCollectionValues,
  extractExactConcreteObjectKeys,
  isSafeUrlProtocolRegex,
  parsedRegexOf,
  refineByConcreteAllowlist,
  refineUrlObjectSafeProtocol,
  sanitizesForAnchoredRegex,
} = require("./allowlists-and-loops.js");

  // Negated collection membership (`!set.has(x)`, `!arr.includes(x)`, `!map.has(x)`),
  // negated own-property checks (`!Object.hasOwn(obj, 'k')`, `!obj.hasOwnProperty('k')`,
  // `!Object.prototype.hasOwnProperty.call(obj, 'k')`), and failed stateless `re.test(x)`:
  // Helper: collect keys that are DEFINITELY own properties on EVERY variant of
  // `objVal` (e.g. intact `Object.prototype` properties or non-absent own fields
  // of a concrete plain/Array heap cell), and exclude them from primitive `keyReg`.
function excludeDefiniteOwnKeys(curState, defs, objVal, keyReg, includeInheritedObjectProto) {
    if (!objVal || objVal.kind === D.V.BOTTOM || !curState.heap) return curState;
    const keyVal = D.getReg(curState, keyReg);
    if (!keyVal || keyVal.kind === D.V.BOTTOM) return curState;
    const keyVars = D.disjunctVariants(keyVal);
    const keyIsPrim = keyVars.length > 0 && keyVars.every((kv) => {
      if (!kv || kv.kind === D.V.BOTTOM) return true;
      if (kv.kind === D.V.CONCRETE) return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
      if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
      if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
      if (kv.kind === D.V.OPAQUE) {
        return kv.typeName === 'String' || kv.typeName === 'string' ||
          kv.typeName === 'Number' || kv.typeName === 'number' ||
          kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
          kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
          kv.typeName === 'BigInt' || kv.typeName === 'bigint';
      }
      return false;
    });
    if (!keyIsPrim) return curState;
    const intactObjProtoKeys = () => {
      const opCell = D.overlayGet(curState.heap, 'builtin:Object.prototype');
      if (opCell && D.cellMeta(opCell, 'hasDeletedProp')) return null;
      const ks = new Set();
      for (let i = 0; i < D.OBJECT_PROTO_KEYS.length; i++) {
        const k = D.OBJECT_PROTO_KEYS[i];
        if (opCell && opCell.deleted && opCell.deleted.has(k)) continue;
        ks.add(k);
      }
      return ks;
    };
    const objVars = D.disjunctVariants(objVal);
    let commonKeys = null;
    for (let oi = 0; oi < objVars.length; oi++) {
      const ov = objVars[oi];
      if (!ov || ov.kind === D.V.BOTTOM) continue;
      let vKeys = null;
      if (ov.kind === D.V.OBJECT && ov.objId === 'builtin:Object.prototype') {
        vKeys = intactObjProtoKeys();
      } else if (ov.kind === D.V.OBJECT && ov.objId && !ov.objId.startsWith('builtin:')) {
        const hc = D.overlayGet(curState.heap, ov.objId);
        if (hc) D.noteAuxMetaRead(curState.heap, ov.objId, D.AUX_META_IS_SUMMARY);
        if (hc && !hc.isSummary && (hc.kind === 'Object' || hc.kind === 'object' || hc.kind === 'Array') &&
            !D.cellMeta(hc, 'hasDeletedProp')) {
          vKeys = new Set();
          if (hc.fields) {
            for (const fk in hc.fields) {
              if (!hc.maybeAbsentFields || !hc.maybeAbsentFields.has(fk)) vKeys.add(fk);
            }
          }
          if (hc.getters) for (const gk in hc.getters) vKeys.add(gk);
          if (hc.setters) for (const sk in hc.setters) vKeys.add(sk);
          if (includeInheritedObjectProto && !hc.nullProto && !hc.protoUnknown && D.cellProtos(hc).length === 0) {
            const opKs = intactObjProtoKeys();
            if (opKs) for (const pk of opKs) vKeys.add(pk);
          }
        }
      }
      if (!vKeys || vKeys.size === 0) return curState;
      if (commonKeys === null) {
        commonKeys = vKeys;
      } else {
        for (const ck of commonKeys) {
          if (!vKeys.has(ck)) commonKeys.delete(ck);
        }
        if (commonKeys.size === 0) return curState;
      }
    }
    if (!commonKeys || commonKeys.size === 0) return curState;
    const filterAtom = (vv) => {
      if (!vv || vv.kind === D.V.BOTTOM) return vv;
      if (vv.kind === D.V.CONCRETE) {
        return commonKeys.has(String(vv.value)) ? D.bottom() : vv;
      }
      if (vv.kind === D.V.ONE_OF && Array.isArray(vv.values)) {
        const kept = vv.values.filter(x => !commonKeys.has(String(x)));
        if (kept.length === 0) return D.bottom();
        if (kept.length === vv.values.length) return vv;
        if (kept.length === 1) return D.concrete(kept[0], typeof kept[0], vv.provenance, vv.labels, vv.assumptionIds);
        return D.oneOf(kept, vv.typeName, vv.provenance, vv.labels);
      }
      return vv;
    };
    let nextState = curState;
    const narrowedKey = keyVal.kind === D.V.DISJUNCT
      ? (() => {
          const kept = [];
          let ch = false;
          for (let i = 0; i < keyVal.variants.length; i++) {
            const nv = filterAtom(keyVal.variants[i]);
            if (nv !== keyVal.variants[i]) ch = true;
            if (nv && nv.kind !== D.V.BOTTOM) kept.push(nv);
          }
          if (!ch) return keyVal;
          if (kept.length === 0) return D.bottom();
          return kept.length === 1 ? kept[0] : D.disjunct(kept, keyVal.provenance);
        })()
      : filterAtom(keyVal);
    if (narrowedKey !== keyVal) {
      nextState = D.refineReg(nextState, keyReg, narrowedKey);
      if (narrowedKey.kind === D.V.BOTTOM) return nextState;
    }
    const specialExcl = [];
    for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
      if (commonKeys.has(SPECIAL_KEY_NAMES[i])) specialExcl.push('!' + SPECIAL_KEY_NAMES[i]);
    }
    if (specialExcl.length > 0) {
      nextState = addGuardFacts(nextState, defs, keyReg, D.freezeSet(specialExcl));
    }
    return nextState;
}

function narrowOneOfByRegex(state, defs, targetReg, parsed, wantMatch, allowGlobal) {
  if (!parsed || !parsed.ok || targetReg == null) return state;
  if (parsed.flags && (parsed.flags.sticky || (!allowGlobal && parsed.flags.global))) return state;
  const targetVal = D.getReg(state, targetReg);
  if (!targetVal || targetVal.kind === D.V.BOTTOM) return state;
  const hasCandidateStr = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.CONCRETE) return typeof v.value === 'string';
    if (v.kind === D.V.ONE_OF) return v.typeName === 'string' && Array.isArray(v.values) && v.values.length > 0;
    return false;
  };
  if (targetVal.kind === D.V.DISJUNCT) {
    if (!Array.isArray(targetVal.variants) || !targetVal.variants.some(hasCandidateStr)) return state;
  } else if (!hasCandidateStr(targetVal)) {
    return state;
  }
  if (!parsed.profile) parsed.profile = RX.executionProfile(parsed);
  const evalSafeMatch = (s) => {
    const needsVm = !parsed.profile.safe ||
      RX.estimatedSteps(parsed.profile, s.length) > RX.NATIVE_REGEX_STEP_BUDGET;
    if (needsVm) {
      const bm = RX.createBoundedMatcher(parsed, s, RX.REGEX_VM_STEP_BUDGET);
      if (!bm || !bm.ok) return null;
      bm.matcher.lastIndex = 0;
      const hit = bm.matcher.test(s);
      bm.matcher.lastIndex = 0;
      return hit;
    }
    if (!parsed.hostRe) {
      parsed.hostRe = parsed.source.host || new RegExp(parsed.source.pattern, parsed.source.flags);
    }
    parsed.hostRe.lastIndex = 0;
    const hit = parsed.hostRe.test(s);
    parsed.hostRe.lastIndex = 0;
    return hit;
  };
  const filterStrVariant = (v) => {
    if (!v || v.kind === D.V.BOTTOM) return v;
    if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
      const hit = evalSafeMatch(v.value);
      return (hit !== null && hit !== wantMatch) ? D.bottom() : v;
    }
    if (v.kind === D.V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values) && v.values.length > 0) {
      const kept = [];
      for (let i = 0; i < v.values.length; i++) {
        const sv = v.values[i];
        if (typeof sv !== 'string') { kept.push(sv); continue; }
        const hit = evalSafeMatch(sv);
        if (hit === null || hit === wantMatch) kept.push(sv);
      }
      if (kept.length === v.values.length) return v;
      if (kept.length === 0) return D.bottom();
      let nv = kept.length === 1
        ? D.concrete(kept[0], 'string', v.provenance, v.labels)
        : D.oneOf(kept, 'string', v.provenance, v.labels);
      if (v.assumptionIds && v.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, v.assumptionIds);
      if (v.sanitizedFor && v.labels && v.labels.size > 0) nv = D.withSanitizedFor(nv, v.sanitizedFor);
      return nv;
    }
    return v;
  };
  let nextVal;
  if (targetVal.kind === D.V.DISJUNCT) {
    const kept = [];
    let ch = false;
    for (let i = 0; i < targetVal.variants.length; i++) {
      const orig = targetVal.variants[i];
      const nv = filterStrVariant(orig);
      if (nv !== orig) ch = true;
      if (nv && nv.kind !== D.V.BOTTOM) kept.push(nv);
    }
    if (!ch) return state;
    nextVal = kept.length === 0 ? D.bottom() : (kept.length === 1 ? kept[0] : D.disjunct(kept, targetVal.provenance));
  } else {
    nextVal = filterStrVariant(targetVal);
    if (nextVal === targetVal) return state;
  }
  let nextState = D.refineReg(state, targetReg, nextVal);
  nextState = refineClosureCellIfRead(nextState, defs, targetReg, nextVal);
  return nextState;
}

function refineCallPredicates(state, def, defs, curTaken, db, ctx) {
  // --- Guards expressed as method calls -------------------------------
  //
  // Every refinement below first establishes WHAT is being called from
  // the abstract values — a concrete RegExp, a string receiver, an exact
  // Array / Set / Map heap cell — and that the callee is not a function
  // defined by the analysed program (a user object with a method that
  // merely shares the name proves nothing). Unknown receiver → no
  // refinement.
  if (def.op === OP.CALL && curTaken === true) {
    const isUserCallee = calleeIsUserFunction(state, def);
    const isMethodTampered = !isUserCallee && builtinMethodTampered(ctx, state, def);
    if (!isUserCallee && !isMethodTampered) {
      // 1. Regex validation (`re.test(s)` / `re.exec(s)` / `s.match(re)`):
      let reVal = null;
      let targetReg = null;
      if ((def.methodName === 'test' || def.methodName === 'exec') &&
          def.thisArg != null && def.args && def.args.length >= 1) {
        reVal = D.getReg(state, def.thisArg);
        targetReg = def.args[0];
      } else if (def.methodName === 'match' && def.thisArg != null && def.args && def.args.length >= 1 &&
                 isStringReceiver(D.getReg(state, def.thisArg))) {
        reVal = D.getReg(state, def.args[0]);
        targetReg = def.thisArg;
      }
      const parsedRe = reVal && targetReg != null ? parsedRegexOf(reVal, state) : null;
      if (parsedRe) {
        state = narrowOneOfByRegex(state, defs, targetReg, parsedRe, true, def.methodName === 'match');
        const narrowedTv = D.getReg(state, targetReg);
        if (narrowedTv && narrowedTv.kind === D.V.BOTTOM) return state;
        const tDef = defs.get(targetReg);
        if (tDef && tDef.op === OP.GET_PROP && tDef.propName === 'protocol' &&
            isSafeUrlProtocolRegex(reVal, state)) {
          const uState = refineUrlObjectSafeProtocol(state, defs, tDef.object, null, false);
          if (uState !== state) return uState;
        }
        const guardFacts = sanitizesForAnchoredRegex(reVal, state);
        if (guardFacts && guardFacts.length > 0) {
          const next = addGuardFacts(state, defs, targetReg, guardFacts);
          if (next !== state) return next;
        }
      }
      // 2. Prefix check (`s.startsWith(prefix)`): the facts are whatever
      //    the URL-prefix automaton decides for a string beginning with
      //    `prefix` and continuing arbitrarily, plus POSIX root-prefix
      //    containment (`C_PATH`) when `s` carries `T_PATH_CANON`.
      if (def.methodName === 'startsWith' && def.thisArg != null && def.args && def.args.length >= 1 &&
          !(def.spreadIndices && def.spreadIndices.length > 0)) {
        const posArg = def.args.length >= 2 ? D.getReg(state, def.args[1]) : null;
        const posZero = !posArg ||
          (posArg.kind === D.V.CONCRETE && (posArg.value === 0 || posArg.value === undefined));
        if (posZero) {
          const prefVal = D.getReg(state, def.args[0]);
          const recvVal = D.getReg(state, def.thisArg);
          if (prefVal && prefVal.kind === D.V.CONCRETE && typeof prefVal.value === 'string' &&
              (!prefVal.labels || prefVal.labels.size === 0) &&
              isStringReceiver(recvVal)) {
            const prefixFacts = TF.factsFromUrlPrefixStates(
              new Set([TF.urlRun('0', prefVal.value)]),
              TF.urlPrefixIsAscii(prefVal.value)
            );
            const pathFacts = TF.factsFromPathPrefix(prefVal.value, recvVal);
            const combined = (prefixFacts && pathFacts)
              ? TF.unionFacts(prefixFacts, pathFacts)
              : (prefixFacts || pathFacts);
            if (combined) {
              const next = addGuardFacts(state, defs, def.thisArg, combined);
              if (next !== state) return next;
            }
          }
        }
      }
    }
    // 3. Object own-key allowlist (`Object.hasOwn(obj, k)`, `obj.hasOwnProperty(k)`,
    //    `Object.prototype.hasOwnProperty.call(obj, k)`, and user wrapper functions
    //    that return one of these):
    const isPlainObjDefinitelyWithoutCallableHas = (objVal) => {
      if (!objVal || objVal.kind === D.V.BOTTOM || !state.heap) return false;
      const vars = D.disjunctVariants(objVal);
      if (vars.length === 0) return false;
      const isDefNonCallableVal = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return true;
        if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF ||
            v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN || v.kind === D.V.KEY_LIST) {
          return true;
        }
        if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) return false;
        if (v.kind === D.V.OPAQUE) {
          if (v.jsonDecoded && !(ctx && ctx.opaque.metaMutated)) return true;
          const tn = v.typeName;
          return !!(tn && !(v.typeNames && v.typeNames.size > 1) && (
            tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol'
          ));
        }
        if (v.kind === D.V.OBJECT && v.objId) {
          if (v.objId.startsWith('builtin:')) return v.objId !== 'builtin:Function.prototype';
          const c = D.overlayGet(state.heap, v.objId);
          if (!c) return false;
          if (c.kind === 'Proxy') {
            // ECMA-262 §10.5.12: a Proxy has a [[Call]] internal method only if its target does.
            const pt = D.cellMeta(c, 'proxyTarget');
            if (!pt || pt.kind === D.V.BOTTOM) return false;
            const pvs = D.disjunctVariants(pt);
            return pvs.length > 0 && pvs.every((pv) => {
              if (!pv || pv.kind !== D.V.OBJECT || !pv.objId) return false;
              const pc = D.overlayGet(state.heap, pv.objId);
              return !!(pc && (pc.kind === 'Object' || pc.kind === 'object' || pc.kind === 'Array') && !pc.callable);
            });
          }
          return (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array') && !c.callable;
        }
        return false;
      };
      for (let vi = 0; vi < vars.length; vi++) {
        const ov = vars[vi];
        if (!ov || ov.kind === D.V.BOTTOM) continue;
        if (ov.kind !== D.V.OBJECT || !ov.objId || ov.objId.startsWith('builtin:')) return false;
        const hc = D.overlayGet(state.heap, ov.objId);
        if (!hc || (hc.kind !== 'Object' && hc.kind !== 'object' && hc.kind !== 'Array')) return false;
        if (D.cellMeta(hc, 'opaqueSource') || D.cellMeta(hc, 'any')) return false;
        if ((hc.fields && Object.prototype.hasOwnProperty.call(hc.fields, 'has') && !isDefNonCallableVal(hc.fields.has)) ||
            (hc.getters && Object.prototype.hasOwnProperty.call(hc.getters, 'has'))) {
          return false;
        }
        const cw = D.cellMeta(hc, 'computedWrite');
        if (cw && cw.kind !== D.V.BOTTOM && !D.disjunctVariants(cw).every(isDefNonCallableVal)) return false;
        const pSeen = new Set([ov.objId]);
        const pQueue = D.cellProtos(hc).slice();
        if (hc.protoUnknown) return false;
        for (let qi = 0; qi < pQueue.length; qi++) {
          const pid = pQueue[qi];
          if (pid === null) continue;
          if (pSeen.has(pid)) continue;
          pSeen.add(pid);
          if (pid === 'builtin:Object.prototype' || pid === 'builtin:Array.prototype') {
            const bpc = D.overlayGet(state.heap, pid);
            if (bpc && ((bpc.fields && Object.prototype.hasOwnProperty.call(bpc.fields, 'has')) ||
                (bpc.getters && Object.prototype.hasOwnProperty.call(bpc.getters, 'has')) ||
                D.cellMeta(bpc, 'computedWrite') || D.cellMeta(bpc, 'any') || D.cellMeta(bpc, 'opaqueSource'))) {
              return false;
            }
            continue;
          }
          if (pid.startsWith('builtin:')) return false;
          const pc = D.overlayGet(state.heap, pid);
          if (!pc || pc.kind === 'Proxy' || pc.protoUnknown ||
              D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'any') ||
              (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, 'has') && !isDefNonCallableVal(pc.fields.has)) ||
              (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, 'has'))) {
            return false;
          }
          const pcw = D.cellMeta(pc, 'computedWrite');
          if (pcw && pcw.kind !== D.V.BOTTOM && !D.disjunctVariants(pcw).every(isDefNonCallableVal)) return false;
          const nps = D.cellProtos(pc);
          for (let ni = 0; ni < nps.length; ni++) pQueue.push(nps[ni]);
        }
      }
      return true;
    };
    const resolveHasOwnWrapperArgs = (callDef, wantTaken) => {
      if (!ctx || !state.heap || !callDef || callDef.callee == null ||
          !Array.isArray(callDef.args) || callDef.args.length < 2) {
        return null;
      }
      const opCell = D.overlayGet(state.heap, 'builtin:Object.prototype');
      const opCwBreaksHasOwn = (() => {
        if (!opCell) return false;
        const opCw = D.cellMeta(opCell, 'computedWrite');
        if (!opCw || D.keyValueExcludesProp(D.cellMeta(opCell, 'computedWriteKey'), 'hasOwnProperty', '!hasOwnProperty')) {
          return false;
        }
        if (!wantTaken) return true;
        // ECMA-262 §13.3.6.1: if `Object.prototype.hasOwnProperty` were
        // overwritten by a non-callable value that also has no callable `.call`
        // property, invoking `Object.prototype.hasOwnProperty.call(...)` or
        // `obj.hasOwnProperty(...)` definitely throws `TypeError` and can never
        // return a truthy value. Hence on the truthy (`wantTaken`) branch,
        // `Object.prototype.hasOwnProperty` must still be the genuine built-in.
        if (!D.cellMeta(opCell, 'cwCallableTracked')) return true;
        const opCwCk = D.cellMeta(opCell, 'cwCallableKey');
        if (opCwCk && opCwCk.kind !== D.V.BOTTOM) return true;
        if ((opCell.fields && Object.prototype.hasOwnProperty.call(opCell.fields, 'call')) ||
            (opCell.getters && Object.prototype.hasOwnProperty.call(opCell.getters, 'call'))) return true;
        const allowedPrimProtos = {
          'builtin:Object.prototype': true,
          'builtin:Array.prototype': true,
          'builtin:Boolean.prototype': true,
          'builtin:Number.prototype': true,
          'builtin:String.prototype': true,
        };
        const checkedProtos = new Set(['builtin:Object.prototype']);
        const protoHasCallableCall = (pid) => {
          if (checkedProtos.has(pid)) return false;
          checkedProtos.add(pid);
          const pc = D.overlayGet(state.heap, pid);
          if (!pc) return false;
          if ((pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, 'call')) ||
              (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, 'call')) ||
              D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
              D.cellMeta(pc, 'hasAccessor')) return true;
          if (D.cellMeta(pc, 'computedWrite')) {
            if (!D.cellMeta(pc, 'cwCallableTracked')) return true;
            const pcCwCk = D.cellMeta(pc, 'cwCallableKey');
            if (pcCwCk && pcCwCk.kind !== D.V.BOTTOM) return true;
          }
          return false;
        };
        const visitedIds = new Set();
        const stack = D.disjunctVariants(opCw).slice();
        while (stack.length > 0) {
          const vv = stack.pop();
          if (!vv || vv.kind === D.V.BOTTOM) continue;
          if (vv.kind === D.V.CONCRETE) {
            if (vv.value !== null && (typeof vv.value === 'object' || typeof vv.value === 'function')) return true;
            continue;
          }
          if (vv.kind === D.V.ONE_OF) {
            if (!Array.isArray(vv.values) || vv.values.some(x => x !== null && (typeof x === 'object' || typeof x === 'function'))) return true;
            continue;
          }
          if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN || vv.kind === D.V.KEY_LIST) continue;
          if (vv.kind === D.V.OPAQUE) {
            if (vv.jsonDecoded) continue;
            if (vv.typeName === 'String' || vv.typeName === 'Number' || vv.typeName === 'Boolean' ||
                vv.typeName === 'Symbol' || vv.typeName === 'BigInt' || vv.typeName === 'Null' ||
                vv.typeName === 'Undefined') {
              continue;
            }
            return true;
          }
          if (vv.kind === D.V.OBJECT && vv.objId) {
            if (visitedIds.has(vv.objId)) continue;
            visitedIds.add(vv.objId);
            const cc = D.overlayGet(state.heap, vv.objId);
            if (!cc) return true;
            if (cc.kind !== 'Object' && cc.kind !== 'object' && cc.kind !== 'Array' &&
                cc.kind !== 'Boolean' && cc.kind !== 'Number' && cc.kind !== 'String') return true;
            if (cc.getters || D.cellMeta(cc, 'hasAccessor')) return true;
            if (cc.kind !== 'Array') {
              if (D.cellMeta(cc, 'widened')) return true;
              const anyM = D.cellMeta(cc, 'any');
              if (anyM && anyM.kind !== D.V.BOTTOM &&
                  !D.disjunctVariants(anyM).every(p => p && (
                    (p.kind === D.V.OPAQUE && p.jsonDecoded) ||
                    (p.kind === D.V.CONCRETE && (p.value === null || (typeof p.value !== 'object' && typeof p.value !== 'function')))
                  ))) {
                return true;
              }
            }
            const oSrc = D.cellMeta(cc, 'opaqueSource');
            if (oSrc && oSrc.kind !== D.V.BOTTOM &&
                !D.disjunctVariants(oSrc).every(p => p && p.kind === D.V.OPAQUE && p.jsonDecoded)) {
              return true;
            }
            if (cc.fields && Object.prototype.hasOwnProperty.call(cc.fields, 'call')) return true;
            if (D.cellMeta(cc, 'computedWrite')) {
              if (!D.cellMeta(cc, 'cwCallableTracked')) return true;
              const ccCwCk = D.cellMeta(cc, 'cwCallableKey');
              if (ccCwCk && ccCwCk.kind !== D.V.BOTTOM) return true;
            }
            if (cc.protoUnknown) {
              const po = D.cellMeta(cc, 'protoOpaque');
              if (!po || po.kind === D.V.BOTTOM) return true;
              const pVars = D.disjunctVariants(po);
              for (let pvi = 0; pvi < pVars.length; pvi++) {
                const pv = pVars[pvi];
                if (!pv || pv.kind === D.V.BOTTOM) continue;
                if (pv.kind === D.V.OPAQUE && pv.jsonDecoded) continue;
                if (pv.kind === D.V.OBJECT && pv.objId) { stack.push(pv); continue; }
                return true;
              }
            }
            const cps = D.cellProtos(cc);
            for (let pi = 0; pi < cps.length; pi++) {
              const pid = cps[pi];
              if (pid === null) continue;
              if (allowedPrimProtos[pid]) {
                if (protoHasCallableCall(pid)) return true;
              } else {
                stack.push(D.objectRef(pid, 'Object', null));
              }
            }
            continue;
          }
          return true;
        }
        return false;
      })();
      if (opCell && ((opCell.fields && Object.prototype.hasOwnProperty.call(opCell.fields, 'hasOwnProperty')) ||
          (opCell.getters && Object.prototype.hasOwnProperty.call(opCell.getters, 'hasOwnProperty')) ||
          (opCell.deleted && opCell.deleted.has('hasOwnProperty')) ||
          opCwBreaksHasOwn ||
          D.cellMeta(opCell, 'any'))) {
        return null;
      }
      const fpCell = D.overlayGet(state.heap, 'builtin:Function.prototype');
      if (fpCell && ((fpCell.fields && Object.prototype.hasOwnProperty.call(fpCell.fields, 'call')) ||
          (fpCell.getters && Object.prototype.hasOwnProperty.call(fpCell.getters, 'call')) ||
          (fpCell.deleted && fpCell.deleted.has('call')) ||
          (D.cellMeta(fpCell, 'computedWrite') &&
            !D.keyValueExcludesProp(D.cellMeta(fpCell, 'computedWriteKey'), 'call', '!call')) ||
          D.cellMeta(fpCell, 'any'))) {
        return null;
      }
      const goCell = D.overlayGet(state.heap, 'dom:global:Object');
      if (goCell && ((goCell.fields && (Object.prototype.hasOwnProperty.call(goCell.fields, 'prototype') ||
            Object.prototype.hasOwnProperty.call(goCell.fields, 'hasOwn'))) ||
          (goCell.getters && (Object.prototype.hasOwnProperty.call(goCell.getters, 'prototype') ||
            Object.prototype.hasOwnProperty.call(goCell.getters, 'hasOwn'))) ||
          D.cellMeta(goCell, 'any'))) {
        return null;
      }
      const cVal = D.getReg(state, callDef.callee);
      if (!cVal || cVal.kind === D.V.BOTTOM) return null;
      const cVars = D.disjunctVariants(cVal);
      if (cVars.length === 0) return null;
      let agreed = null;
      if (!ctx.caches.hasOwnWrapperSpecs) ctx.caches.hasOwnWrapperSpecs = new Map();
      const getStaticSpec = (fn) => {
        if (ctx.caches.hasOwnWrapperSpecs.has(fn)) return ctx.caches.hasOwnWrapperSpecs.get(fn);
        let spec = null;
        if (fn && !fn.isAsync && !fn.isGenerator && fn.cfg && fn.cfg.blocks &&
            Array.isArray(fn.params) && fn.params.length >= 2) {
          const fnDefs = new Map();
          const defCounts = new Map();
          for (const [, blk] of fn.cfg.blocks) {
            if (!blk || !Array.isArray(blk.instructions)) continue;
            for (let ii = 0; ii < blk.instructions.length; ii++) {
              const ins = blk.instructions[ii];
              if (ins && ins.dest != null) {
                fnDefs.set(ins.dest, ins);
                defCounts.set(ins.dest, (defCounts.get(ins.dest) || 0) + 1);
              }
            }
          }
          const peelCopy = (reg) => {
            let cur = reg;
            const seenC = new Set();
            while (cur != null && !seenC.has(cur)) {
              seenC.add(cur);
              const d = fnDefs.get(cur);
              if (d && (defCounts.get(cur) || 0) === 1 && d.op === OP.COPY && d.src != null) {
                cur = d.src;
                continue;
              }
              break;
            }
            return cur;
          };
          const paramIdxOf = (reg) => {
            const p = peelCopy(reg);
            const idx = fn.params.indexOf(p);
            return (idx >= 0 && idx !== fn.restParamIndex && (defCounts.get(p) || 0) === 0) ? idx : -1;
          };
          let objParam = -1;
          let keyParam = -1;
          let isDirectMethod = false;
          let hasFalsyReturn = false;
          let altHasObjParam = -1;
          let capHasOwnReg = null;
          let ok = true;
          const retStack = [];
          const seenRet = new Set();
          for (const [, blk] of fn.cfg.blocks) {
            if (!blk || !blk.terminator) continue;
            if (blk.terminator.op === OP.RETURN) {
              if (blk.terminator.value == null) {
                hasFalsyReturn = true;
              } else {
                retStack.push(blk.terminator.value);
              }
            }
          }
          while (retStack.length > 0 && ok) {
            const r = peelCopy(retStack.pop());
            if (r == null || seenRet.has(r)) continue;
            seenRet.add(r);
            const d = fnDefs.get(r);
            if (!d) { ok = false; break; }
            if (d.op === OP.PHI && Array.isArray(d.incoming) && d.incoming.length > 0) {
              for (let pi = 0; pi < d.incoming.length; pi++) retStack.push(d.incoming[pi].value);
              continue;
            }
            if (d.op === OP.CONST && !d.value) {
              hasFalsyReturn = true;
              continue;
            }
            if (d.op === OP.CALL) {
              let mObj = -1;
              let mKey = -1;
              let mDirect = false;
              let mCapReg = null;
              if (d.methodName === 'hasOwn' && d.thisArg != null && Array.isArray(d.args) && d.args.length >= 2) {
                const td = fnDefs.get(peelCopy(d.thisArg));
                if (td && td.op === OP.GET_GLOBAL && td.name === 'Object') {
                  mObj = paramIdxOf(d.args[0]);
                  mKey = paramIdxOf(d.args[1]);
                }
              } else if (d.methodName === 'hasOwnProperty' && d.thisArg != null && Array.isArray(d.args) && d.args.length >= 1) {
                mObj = paramIdxOf(d.thisArg);
                mKey = paramIdxOf(d.args[0]);
                mDirect = true;
              } else if (d.methodName === 'call' && d.thisArg != null && Array.isArray(d.args) && d.args.length >= 2) {
                const fnReg = peelCopy(d.thisArg);
                const fd = fnDefs.get(fnReg);
                let isObjHasOwn = false;
                if (fd && fd.op === OP.GET_PROP && fd.propName === 'hasOwnProperty' && fd.object != null) {
                  const pd = fnDefs.get(peelCopy(fd.object));
                  const gd = pd && pd.op === OP.GET_PROP && pd.propName === 'prototype' && pd.object != null
                    ? fnDefs.get(peelCopy(pd.object)) : null;
                  if (gd && gd.op === OP.GET_GLOBAL && gd.name === 'Object') isObjHasOwn = true;
                } else if (!fd) {
                  mCapReg = fnReg;
                  isObjHasOwn = true;
                } else if (fd.op === OP.LOAD_CELL && fd.cell != null) {
                  mCapReg = peelCopy(fd.cell);
                  isObjHasOwn = true;
                }
                if (isObjHasOwn) {
                  mObj = paramIdxOf(d.args[0]);
                  mKey = paramIdxOf(d.args[1]);
                }
              } else if (d.methodName === 'has' && d.thisArg != null && Array.isArray(d.args) && d.args.length >= 1) {
                const hp = paramIdxOf(d.thisArg);
                const hk = paramIdxOf(d.args[0]);
                if (hp >= 0 && hk >= 0 && (altHasObjParam === -1 || altHasObjParam === hp)) {
                  altHasObjParam = hp;
                  if (keyParam === -1) keyParam = hk;
                  else if (keyParam !== hk) { ok = false; break; }
                  continue;
                }
              }
              if (mObj >= 0 && mKey >= 0) {
                if (objParam === -1) objParam = mObj;
                else if (objParam !== mObj) { ok = false; break; }
                if (keyParam === -1) keyParam = mKey;
                else if (keyParam !== mKey) { ok = false; break; }
                if (mDirect) isDirectMethod = true;
                if (mCapReg != null) {
                  if (capHasOwnReg === null) capHasOwnReg = mCapReg;
                  else if (capHasOwnReg !== mCapReg) { ok = false; break; }
                }
                continue;
              }
            }
            ok = false;
            break;
          }
          if (ok && objParam >= 0 && keyParam >= 0 &&
              (altHasObjParam === -1 || altHasObjParam === objParam)) {
            spec = { objParam, keyParam, isDirectMethod, hasFalsyReturn, hasAltHas: altHasObjParam >= 0, capHasOwnReg };
          }
        }
        ctx.caches.hasOwnWrapperSpecs.set(fn, spec);
        return spec;
      };
      for (let vi = 0; vi < cVars.length; vi++) {
        const cv = cVars[vi];
        if (!cv || cv.kind !== D.V.CLOSURE || !cv.functionId) return null;
        const fn = lookupModuleFn(ctx, cv.functionId);
        const spec = getStaticSpec(fn);
        if (!spec) return null;
        if (!wantTaken && spec.hasFalsyReturn) return null;
        if (spec.capHasOwnReg != null) {
          let capVal = null;
          if (Array.isArray(cv.captures)) {
            for (let ci = 0; ci < cv.captures.length; ci++) {
              const cap = cv.captures[ci];
              if (cap && cap.innerReg === spec.capHasOwnReg) {
                capVal = cap.value || null;
                if (cap.envCellId && cap.slotKey) {
                  const ec = D.overlayGet(state.heap, cap.envCellId);
                  if (ec && ec.fields && Object.prototype.hasOwnProperty.call(ec.fields, cap.slotKey)) {
                    capVal = ec.fields[cap.slotKey];
                  }
                }
                if (capVal && capVal.kind === D.V.OBJECT && capVal.objId) {
                  const cc = D.overlayGet(state.heap, capVal.objId);
                  if (cc && cc.kind === 'ClosureCell' && cc.fields && cc.fields.v) {
                    capVal = cc.fields.v;
                  }
                }
                break;
              }
            }
          }
          if (!(capVal && capVal.kind === D.V.BOUND_METHOD &&
              capVal.ownerType === 'Object' && capVal.methodName === 'hasOwnProperty')) {
            return null;
          }
        }
        if (spec.objParam >= callDef.args.length || spec.keyParam >= callDef.args.length) return null;
        if (spec.hasAltHas && !isPlainObjDefinitelyWithoutCallableHas(D.getReg(state, callDef.args[spec.objParam]))) {
          return null;
        }
        if (!agreed) {
          agreed = { objReg: callDef.args[spec.objParam], keyReg: callDef.args[spec.keyParam], isDirectMethod: spec.isDirectMethod };
        } else if (agreed.objReg !== callDef.args[spec.objParam] || agreed.keyReg !== callDef.args[spec.keyParam]) {
          return null;
        } else if (spec.isDirectMethod) {
          agreed.isDirectMethod = true;
        }
      }
      return agreed;
    };
    let hasOwnObjReg = null;
    let hasOwnKeyReg = null;
    let hasOwnIsDirectMethod = false;
    if (!isUserCallee && !isMethodTampered && def.methodName === 'hasOwn' && def.thisArg != null && def.args && def.args.length >= 2) {
      const recvVal = D.getReg(state, def.thisArg);
      if (TDB.builtinNameOf(db, recvVal) === 'Object') {
        hasOwnObjReg = def.args[0];
        hasOwnKeyReg = def.args[1];
      }
    } else if (!isUserCallee && !isMethodTampered && def.methodName === 'hasOwnProperty' && def.thisArg != null && def.args && def.args.length >= 1) {
      hasOwnObjReg = def.thisArg;
      hasOwnKeyReg = def.args[0];
      hasOwnIsDirectMethod = true;
    } else if (!isUserCallee && !isMethodTampered && def.methodName === 'call' && def.thisArg != null && def.args && def.args.length >= 2) {
      const fnDef = defs.get(def.thisArg);
      const fnVal = D.getReg(state, def.thisArg);
      const isHasOwnBound = !!(fnVal && fnVal.kind === D.V.BOUND_METHOD &&
        fnVal.ownerType === 'Object' && fnVal.methodName === 'hasOwnProperty');
      const isHasOwnProp = !!(fnDef && fnDef.op === OP.GET_PROP && fnDef.propName === 'hasOwnProperty' &&
        !(fnVal && D.disjunctVariants(fnVal).some(v => v && v.kind === D.V.CLOSURE)));
      if (isHasOwnBound || isHasOwnProp) {
        hasOwnObjReg = def.args[0];
        hasOwnKeyReg = def.args[1];
      }
    } else if (def.callee != null && def.args && def.args.length >= 2) {
      const cVal = D.getReg(state, def.callee);
      const bc = cVal && cVal.boundCall;
      if (!isUserCallee && !isMethodTampered &&
          bc && bc.target && bc.target.kind === D.V.BOUND_METHOD &&
          bc.target.ownerType === 'Function' && bc.target.methodName === 'call' &&
          bc.thisArg && bc.thisArg.kind === D.V.BOUND_METHOD &&
          bc.thisArg.ownerType === 'Object' && bc.thisArg.methodName === 'hasOwnProperty' &&
          (!bc.args || bc.args.length === 0)) {
        hasOwnObjReg = def.args[0];
        hasOwnKeyReg = def.args[1];
      } else {
        const w = resolveHasOwnWrapperArgs(def, true);
        if (w) {
          hasOwnObjReg = w.objReg;
          hasOwnKeyReg = w.keyReg;
          hasOwnIsDirectMethod = w.isDirectMethod;
        }
      }
    }
    if (hasOwnObjReg != null && hasOwnKeyReg != null) {
      const hasOwnObjVal = D.getReg(state, hasOwnObjReg);
      let nextState = state;
      const hasOwnKeyVal = D.getReg(nextState, hasOwnKeyReg);
      // ECMA-262 §7.1.19 + §25.5.1: `ToPropertyKey(k)` is pure/deterministic when
      // `k` is a primitive OR an untampered `jsonDecoded` value (only JSON primitives,
      // plain objects, and arrays — no stateful custom `toString`/`valueOf`).
      const hasOwnKeyVariants = hasOwnKeyVal ? D.disjunctVariants(hasOwnKeyVal) : [];
      const isPrimKeyVar = (kv) => {
        if (!kv || kv.kind === D.V.BOTTOM) return true;
        if (kv.kind === D.V.CONCRETE) return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
        if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
        if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
        if (kv.kind === D.V.OPAQUE) {
          return kv.typeName === 'String' || kv.typeName === 'string' ||
            kv.typeName === 'Number' || kv.typeName === 'number' ||
            kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
            kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
            kv.typeName === 'BigInt' || kv.typeName === 'bigint';
        }
        return false;
      };
      const hasOwnKeyIsPrim = hasOwnKeyVariants.length > 0 && hasOwnKeyVariants.every(isPrimKeyVar);
      const hasOwnKeyIsPureToPropKey = hasOwnKeyIsPrim || (
        hasOwnKeyVariants.length > 0 && !(ctx && ctx.opaque.metaMutated) &&
        hasOwnKeyVariants.every(kv => isPrimKeyVar(kv) || !!(kv && kv.kind === D.V.OPAQUE && kv.jsonDecoded))
      );
      if (hasOwnKeyIsPrim) {
        const ownKeys = extractExactConcreteObjectKeys(
          nextState, hasOwnObjVal, { includeProto: false }
        );
        if (ownKeys !== null) {
          nextState = refineByConcreteAllowlist(nextState, defs, hasOwnKeyReg, ownKeys, { coerceToString: true });
          const refinedKey = D.getReg(nextState, hasOwnKeyReg);
          if (refinedKey && refinedKey.kind === D.V.BOTTOM) return nextState;
        }
      }
      if (hasOwnKeyIsPureToPropKey) {
        // ECMA-262 §20.1.3.2 / §20.1.2.13: when genuine `hasOwnProperty` /
        // `Object.hasOwn` returns `true` for a pure-ToPropertyKey key on a
        // non-Proxy receiver, `k` is proven to be an own property of `obj` (`ownKeyOf`).
        if (hasOwnObjVal && hasOwnObjVal.kind !== D.V.BOTTOM &&
            !hasOwnIsDirectMethod && !(ctx && ctx.opaque.metaMutated)) {
          const objVarsOwn = D.disjunctVariants(hasOwnObjVal);
          const noProxyObj = objVarsOwn.length > 0 && objVarsOwn.every((ov) => {
            if (!ov || ov.kind === D.V.BOTTOM) return true;
            if (ov.kind === D.V.OBJECT && ov.objId && nextState.heap) {
              const oc = D.overlayGet(nextState.heap, ov.objId);
              if (oc && oc.kind === 'Proxy') return false;
            }
            return true;
          });
          if (noProxyObj) {
            const ownTokens = [];
            if (objVarsOwn.length === 1 && objVarsOwn[0] && objVarsOwn[0].kind === D.V.OBJECT &&
                objVarsOwn[0].objId && nextState.heap) {
              const oc = D.overlayGet(nextState.heap, objVarsOwn[0].objId);
              if (oc) D.noteAuxMetaRead(nextState.heap, objVarsOwn[0].objId, D.AUX_META_IS_SUMMARY);
              if (!oc || !oc.isSummary) ownTokens.push(objVarsOwn[0].objId);
            }
            if (ctx && ctx.walk.fnStack && ctx.walk.fnActStack &&
                ctx.walk.fnStack.length > 0 && ctx.walk.fnStack.length === ctx.walk.fnActStack.length) {
              let curFn = ctx.walk.fnStack[ctx.walk.fnStack.length - 1];
              let curReg = hasOwnObjReg;
              const seenCopy = new Set();
              while (curReg != null && defs && !seenCopy.has(curReg)) {
                seenCopy.add(curReg);
                const dd = defs.get(curReg);
                if (dd && dd.op === OP.COPY && dd.src != null) { curReg = dd.src; continue; }
                break;
              }
              const ld = defs && defs.get(curReg);
              if (ld && ld.op === OP.LOAD_CELL && ld.cell != null) {
                const cv = D.getReg(nextState, ld.cell);
                if (cv && cv.kind === D.V.OBJECT && cv.objId && nextState.heap) {
                  const cc = D.overlayGet(nextState.heap, cv.objId);
                  if (cc) {
                    if (!ctx.caches.ownKeyCellUids) ctx.caches.ownKeyCellUids = new WeakMap();
                    let uid = ctx.caches.ownKeyCellUids.get(cc);
                    if (uid === undefined) {
                      uid = ++ctx.epochs.ownKeyCellUid;
                      ctx.caches.ownKeyCellUids.set(cc, uid);
                    }
                    ownTokens.push('cell:' + cv.objId + '#' + uid);
                  }
                }
              } else if (curReg != null && curFn) {
                const seenCap = new Set();
                while (curFn && curFn.captures && curFn.captures.length > 0 && !seenCap.has(curFn.id)) {
                  seenCap.add(curFn.id);
                  let matched = null;
                  for (let ci = 0; ci < curFn.captures.length; ci++) {
                    const cap = curFn.captures[ci];
                    if (cap && !cap.boxed && cap.innerReg === curReg && cap.definingFn && cap.outerReg) {
                      matched = cap;
                      break;
                    }
                  }
                  if (!matched) break;
                  curFn = matched.definingFn;
                  curReg = matched.outerReg;
                }
                if (curFn) {
                  let actId = null;
                  for (let si = ctx.walk.fnStack.length - 1; si >= 0; si--) {
                    if (ctx.walk.fnStack[si] && ctx.walk.fnStack[si].id === curFn.id) {
                      actId = ctx.walk.fnActStack[si];
                      break;
                    }
                  }
                  if (actId != null) {
                    ownTokens.push('reg:' + curFn.id + '#' + actId + ':' + curReg);
                    if (ctx.epochs) ctx.epochs.actKeyOwnerMint = (ctx.epochs.actKeyOwnerMint || 0) + 1;
                  }
                }
              }
            }
            if (ownTokens.length > 0) {
              const curKey = D.getReg(nextState, hasOwnKeyReg);
              if (curKey && curKey.kind !== D.V.BOTTOM) {
                const addToksToVar = (v) => {
                  if (!v || v.kind === D.V.BOTTOM) return v;
                  const merged = v.ownKeyOf ? new Set(v.ownKeyOf) : new Set();
                  let added = false;
                  for (let ti = 0; ti < ownTokens.length; ti++) {
                    if (!merged.has(ownTokens[ti])) { merged.add(ownTokens[ti]); added = true; }
                  }
                  if (!added && v.keyFresh) return v;
                  return Object.freeze(Object.assign({}, v, { ownKeyOf: D.freezeSet(merged), keyFresh: true }));
                };
                const nextKey = curKey.kind === D.V.DISJUNCT && Array.isArray(curKey.variants)
                  ? D.disjunct(curKey.variants.map(addToksToVar), curKey.provenance)
                  : addToksToVar(curKey);
                if (nextKey !== curKey) {
                  nextState = D.refineReg(nextState, hasOwnKeyReg, nextKey);
                }
              }
            }
          }
        }
      }
      if (hasOwnKeyIsPureToPropKey && hasOwnObjVal && nextState.heap) {
        const objVars = D.disjunctVariants(hasOwnObjVal);
        if (objVars.length > 0) {
          const absentMask = SPECIAL_KEY_NAMES.map(() => true);
          let allPlain = true;
          for (let oi = 0; oi < objVars.length && allPlain; oi++) {
            const ov = objVars[oi];
            if (!ov || ov.kind === D.V.BOTTOM) continue;
            // ECMA-262 §20.1.3.2 + §7.1.18 (ToObject) + §10.4.3 (StringGetOwnProperty):
            // null/undefined throw TypeError; Number/Boolean/Symbol/BigInt wrappers
            // have zero own properties; String wrappers only have own "length" and
            // integer indices — none can ever have own __proto__/constructor/prototype.
            if (ov.kind === D.V.CONCRETE && (ov.value === null || (typeof ov.value !== 'object' && typeof ov.value !== 'function'))) continue;
            if (ov.kind === D.V.ONE_OF && Array.isArray(ov.values) &&
                ov.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
            if (ov.kind === D.V.INTERVAL || ov.kind === D.V.STR_PATTERN) continue;
            if (ov.kind === D.V.OPAQUE && (
                ov.typeName === 'String' || ov.typeName === 'string' ||
                ov.typeName === 'Number' || ov.typeName === 'number' ||
                ov.typeName === 'Boolean' || ov.typeName === 'boolean' ||
                ov.typeName === 'Symbol' || ov.typeName === 'symbol' ||
                ov.typeName === 'BigInt' || ov.typeName === 'bigint')) continue;
            if (ov.kind !== D.V.OBJECT || !ov.objId || ov.objId.startsWith('builtin:')) {
              allPlain = false;
              break;
            }
            const hc = D.overlayGet(nextState.heap, ov.objId);
            if (!hc || (hc.kind !== 'Object' && hc.kind !== 'object' && hc.kind !== 'Array') ||
                D.cellMeta(hc, 'opaqueSource') || (hc.kind !== 'Array' && D.cellMeta(hc, 'any'))) {
              allPlain = false;
              break;
            }
            const hasCw = !!D.cellMeta(hc, 'computedWrite');
            const cwKey = hasCw ? D.cellMeta(hc, 'computedWriteKey') : null;
            // ECMA-262 §10.1.9.1 + Annex B §B.2.2.1.2: a normal computed [[Set]]
            // (`e[k] = v`) on an object whose [[Prototype]] chain always reaches
            // an intact `Object.prototype.__proto__` accessor invokes the setter
            // rather than creating an own `"__proto__"` data property. Only
            // `Object.defineProperty` / computed object-literal / `fromEntries`
            // (`definedOwnProto`), null-prototype chains, or a mutated
            // `Object.prototype.__proto__` can introduce an own `"__proto__"`.
            let canHaveOwnProtoViaCw = false;
            if (hasCw) {
              const opCell = D.overlayGet(nextState.heap, 'builtin:Object.prototype');
              if (hc.nullProto || hc.protoUnknown || D.cellMeta(hc, 'definedOwnProto') ||
                  (opCell && ((opCell.fields && Object.prototype.hasOwnProperty.call(opCell.fields, '__proto__')) ||
                    D.cellMeta(opCell, 'hasDeletedProp') ||
                    (D.cellMeta(opCell, 'computedWrite') &&
                      !D.keyValueExcludesProp(D.cellMeta(opCell, 'computedWriteKey'), '__proto__', '!__proto__')) ||
                    D.cellMeta(opCell, 'opaqueSource')))) {
                canHaveOwnProtoViaCw = true;
              } else {
                const pSeen = new Set([ov.objId]);
                const pQueue = D.cellProtos(hc).slice();
                for (let qi = 0; qi < pQueue.length && !canHaveOwnProtoViaCw; qi++) {
                  const pid = pQueue[qi];
                  if (pid === null) { canHaveOwnProtoViaCw = true; break; }
                  if (pid === 'builtin:Object.prototype' || pSeen.has(pid)) continue;
                  pSeen.add(pid);
                  const pc = D.overlayGet(nextState.heap, pid);
                  if (!pc || pc.nullProto || pc.protoUnknown ||
                      (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, '__proto__')) ||
                      D.cellMeta(pc, 'definedOwnProto') || D.cellMeta(pc, 'opaqueSource')) {
                    canHaveOwnProtoViaCw = true;
                    break;
                  }
                  const nps = D.cellProtos(pc);
                  for (let ni = 0; ni < nps.length; ni++) pQueue.push(nps[ni]);
                }
              }
            }
            for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
              if (!absentMask[i]) continue;
              const sk = SPECIAL_KEY_NAMES[i];
              if ((hc.fields && Object.prototype.hasOwnProperty.call(hc.fields, sk)) ||
                  (hc.getters && Object.prototype.hasOwnProperty.call(hc.getters, sk))) {
                absentMask[i] = false;
                continue;
              }
              if (hasCw) {
                if (sk === '__proto__' && !canHaveOwnProtoViaCw) continue;
                const fact = '!' + sk;
                const excluded = D.keyValueExcludesProp(cwKey, sk, fact);
                if (!excluded) absentMask[i] = false;
              }
            }
          }
          if (allPlain) {
            const ownAbsent = [];
            for (let i = 0; i < SPECIAL_KEY_NAMES.length; i++) {
              if (absentMask[i]) ownAbsent.push('!' + SPECIAL_KEY_NAMES[i]);
            }
            if (ownAbsent.length > 0) {
              nextState = addGuardFacts(nextState, defs, hasOwnKeyReg, D.freezeSet(ownAbsent));
            }
          }
        }
      }
      // ECMA-262 §20.1.3.2: when `hasOwn(obj, k)` is true on ordinary plain
      // object(s) and `k` is a primitive key, `obj[k]` resolves strictly to an
      // OWN property of `obj` (never inherited `Object.prototype.__proto__` or
      // `constructor`).
      const curKeyForOwn = D.getReg(nextState, hasOwnKeyReg);
      const ownVal = D.collectOwnObjectValues(nextState, hasOwnObjVal, db, ctx, curKeyForOwn);
      if (ownVal) {
        if (ownVal.kind === D.V.BOTTOM) {
          return D.refineReg(nextState, hasOwnKeyReg, D.bottom());
        }
        const meta = D.dynIdxKeyAndMeta(
          ctx, nextState, hasOwnObjVal, curKeyForOwn,
          resolveDynRef(nextState, defs, hasOwnObjReg),
          resolveDynRef(nextState, defs, hasOwnKeyReg),
          false, null
        );
        if (meta) {
          nextState = D.setDynIdx(nextState, meta.dynKey, {
            val: ownVal,
            objIds: meta.objIds,
            coveredObjIds: meta.coveredObjIds,
            partial: meta.partial,
            regs: meta.regs,
            cells: meta.cells,
          });
        }
      }
      // Record confirmed own-property presence for concrete primitive keys so
      // subsequent `Object.prototype.propertyIsEnumerable` / `hasOwnProperty`
      // checks on the same receiver stay path-correlated (invalidated on any
      // heap cell mutation via `objIds` or opaque mutation via `refMarker`).
      const curOwnKeyVal = D.getReg(nextState, hasOwnKeyReg);
      if (curOwnKeyVal && curOwnKeyVal.kind === D.V.CONCRETE &&
          curOwnKeyVal.value != null && typeof curOwnKeyVal.value !== 'object' &&
          typeof curOwnKeyVal.value !== 'function') {
        const ownObjRef = resolveDynRef(nextState, defs, hasOwnObjReg);
        if (ownObjRef && ownObjRef.key && hasOwnObjVal) {
          const ksOwn = String(curOwnKeyVal.value);
          const watchedOids = [];
          let hasNonObj = false;
          const ovs = D.disjunctVariants(hasOwnObjVal);
          for (let oi = 0; oi < ovs.length; oi++) {
            const ov = ovs[oi];
            if (!ov || ov.kind === D.V.BOTTOM) continue;
            if (ov.kind === D.V.OBJECT && ov.objId) {
              if (watchedOids.indexOf(ov.objId) === -1) watchedOids.push(ov.objId);
            } else {
              hasNonObj = true;
            }
          }
          let refMarker = null;
          if (hasNonObj && ctx) {
            refMarker = Object.freeze({});
            GEN.noteRefinement(ctx, hasOwnObjVal, refMarker);
          }
          const watchedRegs = [hasOwnObjReg];
          if (ownObjRef.reg != null && watchedRegs.indexOf(ownObjRef.reg) === -1) watchedRegs.push(ownObjRef.reg);
          nextState = D.setDynIdx(nextState, 'own:' + ownObjRef.key + '\0lit:' + ksOwn, {
            val: D.concrete(true, 'boolean', null),
            objIds: watchedOids,
            coveredObjIds: [],
            partial: true,
            regs: watchedRegs,
            cells: ownObjRef.cellId ? [ownObjRef.cellId] : [],
            refMarker,
          });
        }
      }
      if (nextState !== state) return nextState;
    }
    // 4. Collection membership allowlist (`arr.includes(x)` / `set.has(x)` / `map.has(x)`):
    if (!isUserCallee && !isMethodTampered &&
        (def.methodName === 'includes' || def.methodName === 'has') &&
        def.thisArg != null && def.args && def.args.length >= 1) {
      const recvVal = D.getReg(state, def.thisArg);
      const allowed = extractExactConcreteCollectionValues(state, recvVal, def.methodName);
      if (allowed !== null) {
        return refineByConcreteAllowlist(state, defs, def.args[0], allowed);
      }
      if (def.methodName === 'includes') {
        const needle = D.getReg(state, def.args[0]);
        if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
          state = refineStringContains(state, defs, def.thisArg, needle);
        }
      }
    }
  }
  // Array.isArray(x) / detached `var m = Array.isArray; m(x)` narrowing (ECMA-262 §23.1.2.2):
  if (def.op === OP.CALL && def.args && def.args.length >= 1 &&
      !calleeIsUserFunction(state, def) && !builtinMethodTampered(ctx, state, def)) {
    let isArrayCall = false;
    if (def.methodName === 'isArray' && def.thisArg != null) {
      const recvVal = D.getReg(state, def.thisArg);
      if (recvVal && recvVal.typeName === 'GlobalArrayCtor') isArrayCall = true;
    } else if (def.callee != null) {
      const calleeVal = D.getReg(state, def.callee);
      if (calleeVal && calleeVal.kind === D.V.BOUND_METHOD &&
          calleeVal.methodName === 'isArray' &&
          (calleeVal.ownerType === 'GlobalArrayCtor' || calleeVal.ownerType === 'Array' ||
           calleeVal.namespaceName === 'Array')) {
        isArrayCall = true;
      }
    }
    if (isArrayCall) {
      const targetReg = def.args[0];
      const targetVal = D.getReg(state, targetReg);
      const narrowOpaqueArray = (vv) => {
        if (!vv || vv.kind !== D.V.OPAQUE || vv.domCell) return vv;
        if (curTaken) {
          if (vv.notArray) return D.bottom();
          if (vv.typeNames && vv.typeNames.size > 0) {
            if (!vv.typeNames.has('Array') && !vv.typeNames.has('Object')) return D.bottom();
          } else if (vv.typeName && vv.typeName !== 'Object' && vv.typeName !== 'Array') {
            return vv;
          }
          const copy = Object.assign({}, vv, { typeName: 'Array' });
          if (Object.prototype.hasOwnProperty.call(copy, 'typeNames')) delete copy.typeNames;
          if (Object.prototype.hasOwnProperty.call(copy, 'notNull')) delete copy.notNull;
          if (Object.prototype.hasOwnProperty.call(copy, 'notArray')) delete copy.notArray;
          if (Object.prototype.hasOwnProperty.call(copy, 'objectOrNull')) delete copy.objectOrNull;
          return Object.freeze(copy);
        }
        if (vv.typeNames && vv.typeNames.size > 0) {
          if (!vv.typeNames.has('Array') && !vv.typeNames.has('Object')) return vv;
          const kept = [];
          for (const tn of vv.typeNames) {
            if (tn !== 'Array') kept.push(tn);
          }
          if (kept.length === 0) return D.bottom();
          const copy = Object.assign({}, vv, { typeName: kept[0] });
          delete copy.typeNames;
          if (kept.indexOf('Object') !== -1) copy.notArray = true;
          const base = Object.freeze(copy);
          return kept.length === 1 ? base : D.withTypeNames(base, kept);
        }
        if ((!vv.typeName || vv.typeName === 'Object') && !vv.notArray) {
          return Object.freeze(Object.assign({}, vv, { notArray: true }));
        }
        return vv;
      };
      if (targetVal && targetVal.kind === D.V.DISJUNCT && Array.isArray(targetVal.variants)) {
        const kept = [];
        let changed = false;
        for (let i = 0; i < targetVal.variants.length; i++) {
          const vv = targetVal.variants[i];
          if (curTaken ? !isDefiniteNonArray(state, vv) : !isDefiniteArray(state, vv)) {
            const nv = narrowOpaqueArray(vv);
            if (nv !== vv) changed = true;
            if (nv && nv.kind !== D.V.BOTTOM) kept.push(nv);
          } else {
            changed = true;
          }
        }
        if (changed) {
          const narrowed = kept.length === 0 ? D.bottom() : D.disjunct(kept, targetVal.provenance);
          state = D.refineReg(state, targetReg, narrowed);
          return refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      } else if (targetVal && targetVal.kind === D.V.OPAQUE && !targetVal.domCell) {
        const narrowed = narrowOpaqueArray(targetVal);
        if (narrowed !== targetVal) {
          state = D.refineReg(state, targetReg, narrowed);
          return refineClosureCellIfRead(state, defs, targetReg, narrowed);
        }
      }
    }
  }


  if (def.op === OP.CALL && curTaken === false && !calleeIsUserFunction(state, def) &&
      !builtinMethodTampered(ctx, state, def) &&
      def.args && def.args.length >= 1) {
    let negHasOwnObjReg = null;
    let negHasOwnKeyReg = null;
    if (def.methodName === 'hasOwn' && def.thisArg != null && def.args.length >= 2) {
      const recvVal = D.getReg(state, def.thisArg);
      if (TDB.builtinNameOf(db, recvVal) === 'Object') {
        negHasOwnObjReg = def.args[0];
        negHasOwnKeyReg = def.args[1];
      }
    } else if (def.methodName === 'hasOwnProperty' && def.thisArg != null && def.args.length >= 1) {
      negHasOwnObjReg = def.thisArg;
      negHasOwnKeyReg = def.args[0];
    } else if (def.methodName === 'call' && def.thisArg != null && def.args.length >= 2) {
      const fnDef = defs.get(def.thisArg);
      const fnVal = D.getReg(state, def.thisArg);
      const isHasOwnBound = !!(fnVal && fnVal.kind === D.V.BOUND_METHOD &&
        fnVal.ownerType === 'Object' && fnVal.methodName === 'hasOwnProperty');
      const isHasOwnProp = !!(fnDef && fnDef.op === OP.GET_PROP && fnDef.propName === 'hasOwnProperty' &&
        !(fnVal && D.disjunctVariants(fnVal).some(v => v && v.kind === D.V.CLOSURE)));
      if (isHasOwnBound || isHasOwnProp) {
        negHasOwnObjReg = def.args[0];
        negHasOwnKeyReg = def.args[1];
      }
    } else if (def.callee != null && def.args.length >= 2) {
      const cVal = D.getReg(state, def.callee);
      const bc = cVal && cVal.boundCall;
      if (bc && bc.target && bc.target.kind === D.V.BOUND_METHOD &&
          bc.target.ownerType === 'Function' && bc.target.methodName === 'call' &&
          bc.thisArg && bc.thisArg.kind === D.V.BOUND_METHOD &&
          bc.thisArg.ownerType === 'Object' && bc.thisArg.methodName === 'hasOwnProperty' &&
          (!bc.args || bc.args.length === 0)) {
        negHasOwnObjReg = def.args[0];
        negHasOwnKeyReg = def.args[1];
      }
    }
    if (negHasOwnObjReg != null && negHasOwnKeyReg != null && state.heap) {
      const negObjVal = D.getReg(state, negHasOwnObjReg);
      const refinedNegState = excludeDefiniteOwnKeys(state, defs, negObjVal, negHasOwnKeyReg, false);
      if (refinedNegState !== state) {
        state = refinedNegState;
        const rk = D.getReg(state, negHasOwnKeyReg);
        if (rk && rk.kind === D.V.BOTTOM) return state;
      }
      const negKeyVal = D.getReg(state, negHasOwnKeyReg);
      let negKeyStr = null;
      if (negKeyVal && negKeyVal.kind === D.V.CONCRETE &&
          (typeof negKeyVal.value === 'string' || typeof negKeyVal.value === 'number')) {
        negKeyStr = String(negKeyVal.value);
      }
      if (negKeyStr !== null && negObjVal && negObjVal.kind === D.V.OBJECT &&
          negObjVal.objId && !negObjVal.objId.startsWith('builtin:')) {
        const hc = D.overlayGet(state.heap, negObjVal.objId);
        if (hc) D.noteAuxMetaRead(state.heap, negObjVal.objId, D.AUX_META_IS_SUMMARY);
        if (hc && !hc.isSummary && (hc.kind === 'Object' || hc.kind === 'object' || hc.kind === 'Array')) {
          const hasDefOwn = !!(
            (hc.fields && Object.prototype.hasOwnProperty.call(hc.fields, negKeyStr) &&
              !(hc.maybeAbsentFields && hc.maybeAbsentFields.has(negKeyStr))) ||
            (hc.getters && Object.prototype.hasOwnProperty.call(hc.getters, negKeyStr)) ||
            (hc.setters && Object.prototype.hasOwnProperty.call(hc.setters, negKeyStr))
          );
          if (hasDefOwn) {
            return D.refineReg(state, negHasOwnObjReg, D.bottom());
          }
          let nextCell = hc;
          if (nextCell.fields && Object.prototype.hasOwnProperty.call(nextCell.fields, negKeyStr)) {
            nextCell = D.cellDeleteMap(nextCell, 'fields', negKeyStr);
          }
          const nextAo = nextCell.absentOwn ? new Set(nextCell.absentOwn) : new Set();
          if (!nextAo.has(negKeyStr)) {
            nextAo.add(negKeyStr);
            nextCell = Object.freeze(Object.assign({}, nextCell, { absentOwn: D.freezeSet(nextAo) }));
          }
          if (nextCell !== hc) {
            return D.withHeap(state, D.overlaySet(state.heap, negObjVal.objId, nextCell));
          }
        }
      }
      // Disjunct or summary-cell negated `hasOwn(obj, "k")`: we must not mutate
      // a shared summary heap cell for unrelated aliases, so we compute the
      // sound prototype-only value of `obj.k` and bind it strictly to this
      // receiver expression in `state.dynIdx` (invalidated on any write to the
      // receiver, its parent holder, or any walked prototype cell).
      if (negKeyStr !== null && negObjVal && negObjVal.kind !== D.V.BOTTOM &&
          negKeyStr !== '__proto__' && negKeyStr !== 'constructor' &&
          !(db && (TDB.lookupMethod(db, 'Object', negKeyStr) || TDB.lookupProp(db, 'Object', negKeyStr)))) {
        const objVars = D.disjunctVariants(negObjVal);
        const watchedObjIds = new Set(['builtin:Object.prototype']);
        const watchedRegs = new Set([negHasOwnObjReg]);
        const watchedCells = new Set();
        let dynKeyPrefix = null;
        const oRef = resolveDynRef(state, defs, negHasOwnObjReg);
        if (oRef) {
          dynKeyPrefix = oRef.key;
          if (oRef.reg != null) watchedRegs.add(oRef.reg);
          if (oRef.cellId != null) watchedCells.add(oRef.cellId);
        }
        let propPathKeyPrefix = null;
        const objDef = defs ? defs.get(negHasOwnObjReg) : null;
        if (objDef && objDef.op === OP.GET_PROP && objDef.propKind == null &&
            typeof objDef.propName === 'string' && objDef.object != null) {
          const baseVal = D.getReg(state, objDef.object);
          const baseRef = resolveDynRef(state, defs, objDef.object);
          if (baseRef && baseVal && baseVal.kind === D.V.OBJECT && baseVal.objId &&
              !baseVal.objId.startsWith('builtin:')) {
            const bc = D.overlayGet(state.heap, baseVal.objId);
            if (bc) D.noteAuxMetaRead(state.heap, baseVal.objId, D.AUX_META_IS_SUMMARY);
            if (bc && !bc.isSummary && (bc.kind === 'Object' || bc.kind === 'object' || bc.kind === 'Array') &&
                !(bc.getters && Object.prototype.hasOwnProperty.call(bc.getters, objDef.propName)) &&
                !D.cellMeta(bc, 'dynamicGetter')) {
              propPathKeyPrefix = 'p:' + baseRef.key + '.' + objDef.propName;
              watchedObjIds.add(baseVal.objId);
              if (baseRef.reg != null) watchedRegs.add(baseRef.reg);
              if (baseRef.cellId != null) watchedCells.add(baseRef.cellId);
            }
          }
        }
        if ((dynKeyPrefix || propPathKeyPrefix) && objVars.length > 0) {
          let canRefine = true;
          let protoAcc = null;
          let anyReachable = false;
          const inspectProtoChain = (startIds) => {
            const seen = new Set();
            const work = startIds.slice();
            while (work.length > 0) {
              const pid = work.pop();
              if (!pid || seen.has(pid)) continue;
              seen.add(pid);
              watchedObjIds.add(pid);
              const pc = D.overlayGet(state.heap, pid);
              if (!pc) {
                if (pid !== 'builtin:Object.prototype' && pid.startsWith('builtin:') && pid.endsWith('.prototype')) {
                  work.push('builtin:Object.prototype');
                }
                continue;
              }
              if (pc.kind === 'Proxy' || pc.protoUnknown ||
                  (pc.getters && Object.prototype.hasOwnProperty.call(pc.getters, negKeyStr)) ||
                  D.cellMeta(pc, 'dynamicGetter') || D.cellMeta(pc, 'any') || D.cellMeta(pc, 'opaqueSource')) {
                canRefine = false;
                return;
              }
              if (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, negKeyStr)) {
                const fv = pc.fields[negKeyStr];
                if (fv && fv.kind !== D.V.BOTTOM) {
                  protoAcc = protoAcc ? D.join(protoAcc, fv, db) : fv;
                }
                if (!(pc.maybeAbsentFields && pc.maybeAbsentFields.has(negKeyStr))) continue;
              }
              const pcw = D.cellMeta(pc, 'computedWrite');
              if (pcw && pcw.kind !== D.V.BOTTOM) {
                protoAcc = protoAcc ? D.join(protoAcc, pcw, db) : pcw;
              }
              if (pid === 'builtin:Object.prototype') continue;
              const nextPs = D.cellProtos(pc);
              if (nextPs.length > 0) {
                for (let pi = 0; pi < nextPs.length; pi++) {
                  if (nextPs[pi] !== null && !seen.has(nextPs[pi])) work.push(nextPs[pi]);
                }
              } else if (!pc.nullProto) {
                work.push('builtin:Object.prototype');
              }
            }
          };
          for (let vi = 0; vi < objVars.length && canRefine; vi++) {
            const ov = objVars[vi];
            if (!ov || ov.kind === D.V.BOTTOM) continue;
            if (ov.kind === D.V.CONCRETE) {
              if (ov.value === null || ov.value === undefined) continue;
              const pt = typeof ov.value === 'string' ? 'String'
                : (typeof ov.value === 'number' ? 'Number'
                  : (typeof ov.value === 'boolean' ? 'Boolean'
                    : (typeof ov.value === 'bigint' ? 'BigInt' : null)));
              if (!pt || (db && (TDB.lookupMethod(db, pt, negKeyStr) || TDB.lookupProp(db, pt, negKeyStr)))) {
                canRefine = false;
                break;
              }
              anyReachable = true;
              inspectProtoChain(['builtin:' + pt + '.prototype']);
              continue;
            }
            if (ov.kind === D.V.OPAQUE &&
                (ov.typeName === 'String' || ov.typeName === 'Number' ||
                 ov.typeName === 'Boolean' || ov.typeName === 'BigInt')) {
              if (db && (TDB.lookupMethod(db, ov.typeName, negKeyStr) || TDB.lookupProp(db, ov.typeName, negKeyStr))) {
                canRefine = false;
                break;
              }
              anyReachable = true;
              inspectProtoChain(['builtin:' + ov.typeName + '.prototype']);
              continue;
            }
            if (ov.kind === D.V.OBJECT && ov.objId && !ov.objId.startsWith('builtin:')) {
              const hc = D.overlayGet(state.heap, ov.objId);
              if (!hc || (hc.kind !== 'Object' && hc.kind !== 'object' && hc.kind !== 'Array') ||
                  hc.protoUnknown) {
                canRefine = false;
                break;
              }
              if (hc.kind === 'Array' && (negKeyStr === 'length' ||
                  (db && (TDB.lookupMethod(db, 'Array', negKeyStr) || TDB.lookupProp(db, 'Array', negKeyStr))))) {
                canRefine = false;
                break;
              }
              watchedObjIds.add(ov.objId);
              D.noteAuxMetaRead(state.heap, ov.objId, D.AUX_META_IS_SUMMARY);
              if (!hc.isSummary) {
                const hasDefOwn = !!(
                  (hc.fields && Object.prototype.hasOwnProperty.call(hc.fields, negKeyStr) &&
                    !(hc.maybeAbsentFields && hc.maybeAbsentFields.has(negKeyStr))) ||
                  (hc.getters && Object.prototype.hasOwnProperty.call(hc.getters, negKeyStr)) ||
                  (hc.setters && Object.prototype.hasOwnProperty.call(hc.setters, negKeyStr))
                );
                if (hasDefOwn) continue;
              }
              anyReachable = true;
              const startPs = D.cellProtos(hc).filter(p => p !== null);
              if (startPs.length > 0) {
                inspectProtoChain(startPs);
              } else if (!hc.nullProto) {
                inspectProtoChain([hc.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype']);
              }
              continue;
            }
            canRefine = false;
            break;
          }
          if (canRefine && anyReachable) {
            const finalVal = protoAcc
              ? D.join(protoAcc, D.concrete(undefined, undefined, null), db)
              : D.concrete(undefined, undefined, null);
            const entry = {
              val: finalVal,
              objIds: Array.from(watchedObjIds),
              coveredObjIds: [],
              partial: true,
              regs: Array.from(watchedRegs),
              cells: Array.from(watchedCells),
            };
            let nextSt = state;
            if (dynKeyPrefix) {
              nextSt = D.setDynIdx(nextSt, dynKeyPrefix + '\0lit:' + negKeyStr, entry);
            }
            if (propPathKeyPrefix) {
              nextSt = D.setDynIdx(nextSt, propPathKeyPrefix + '\0lit:' + negKeyStr, entry);
            }
            if (nextSt !== state) return nextSt;
          }
        }
      }
    }
    if (def.methodName === 'includes' || def.methodName === 'has') {
      const noFromIndex = def.methodName === 'has' || def.args.length === 1;
      const excluded = noFromIndex
        ? extractExactConcreteCollectionValues(state, D.getReg(state, def.thisArg), def.methodName, true)
        : null;
      if (excluded && excluded.length > 0) {
        let curArgReg = def.args[0];
        const argSeen = new Set();
        while (curArgReg != null && !argSeen.has(curArgReg)) {
          argSeen.add(curArgReg);
          const argVal = D.getReg(state, curArgReg);
          if (argVal && argVal.kind !== D.V.BOTTOM) {
            let nextArg = argVal;
            for (let ei = 0; ei < excluded.length && nextArg.kind !== D.V.BOTTOM; ei++) {
              const ex = excluded[ei];
              nextArg = D.refineNeq(nextArg, ex);
              if (typeof ex === 'string' && nextArg && nextArg.kind !== D.V.BOTTOM) {
                const isExactEx = (v) => !!(v && v.kind === D.V.OPAQUE && v.strPattern &&
                  typeof v.strPattern.exactLength === 'number' &&
                  v.strPattern.exactLength === ex.length &&
                  ((v.strPattern.prefix || '').length === ex.length ? (v.strPattern.prefix || '') === ex :
                   (v.strPattern.suffix || '').length === ex.length && (v.strPattern.suffix || '') === ex));
                if (nextArg.kind === D.V.DISJUNCT && Array.isArray(nextArg.variants)) {
                  const kept = nextArg.variants.filter(v => !isExactEx(v));
                  if (kept.length !== nextArg.variants.length) {
                    nextArg = kept.length === 0 ? D.bottom() : D.disjunct(kept, nextArg.provenance);
                  }
                } else if (isExactEx(nextArg)) {
                  nextArg = D.bottom();
                }
              }
            }
            if (nextArg !== argVal) {
              state = D.refineReg(state, curArgReg, nextArg);
              state = refineClosureCellIfRead(state, defs, curArgReg, nextArg);
            }
            if (nextArg.kind === D.V.BOTTOM) return state;
          }
          curArgReg = peelStringIdentityReg(state, defs, curArgReg);
        }
      }
      const facts = specialKeyFactsFromExcluded(excluded);
      if (facts) {
        return addGuardFacts(state, defs, def.args[0], facts);
      }
      if (def.methodName === 'includes' && def.args.length === 1) {
        const needle = D.getReg(state, def.args[0]);
        if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
          state = refineArrayElementsExclude(state, D.getReg(state, def.thisArg), needle.value);
          state = refineStringNotContains(state, defs, def.thisArg, needle);
        }
      }
    } else if (def.methodName === 'test' || def.methodName === 'exec') {
      state = resetStatefulRegExpLastIndexOnNoMatch(state, ctx, defs, def.dest, def.methodName);
      const parsed = parsedRegexOf(D.getReg(state, def.thisArg), state);
      if (parsed) {
        state = narrowOneOfByRegex(state, defs, def.args[0], parsed, false, false);
        const narrowedTv = D.getReg(state, def.args[0]);
        if (narrowedTv && narrowedTv.kind === D.V.BOTTOM) return state;
        const negFacts = TF.factsFromNegatedRegexTest(parsed);
        if (negFacts && negFacts.size > 0) {
          state = addGuardFacts(state, defs, def.args[0], negFacts);
        }
        if (parsed.ast && typeof parsed.pattern === 'string' && !RX.isStateful(parsed) &&
            !RX.containsKind(parsed.ast, { look: true, backref: true })) {
          const nmRe = Object.freeze({ source: parsed.pattern, flags: RX.flagsToString(parsed.flags) });
          const subjReg = def.args[0];
          const subjVal = D.getReg(state, subjReg);
          const applyNmr = (sv) => {
            if (!sv || sv.kind !== D.V.OPAQUE || (sv.typeName && sv.typeName !== 'String' && sv.typeName !== 'string')) return sv;
            if (sv.notMatchRe && sv.notMatchRe.source === nmRe.source && sv.notMatchRe.flags === nmRe.flags) return sv;
            return Object.freeze(Object.assign({}, sv, { notMatchRe: nmRe }));
          };
          if (subjVal && subjVal.kind !== D.V.BOTTOM) {
            const nextSubj = subjVal.kind === D.V.DISJUNCT
              ? D.disjunctMap(subjVal, applyNmr)
              : applyNmr(subjVal);
            if (nextSubj !== subjVal) {
              state = D.refineReg(state, subjReg, nextSubj);
              state = refineClosureCellIfRead(state, defs, subjReg, nextSubj);
            }
          }
        }
        return state;
      }
      return state;
    } else if (def.methodName === 'match' && def.thisArg != null && def.args && def.args.length >= 1 &&
               isStringReceiver(D.getReg(state, def.thisArg))) {
      const parsed = parsedRegexOf(D.getReg(state, def.args[0]), state);
      if (parsed) {
        state = narrowOneOfByRegex(state, defs, def.thisArg, parsed, false, true);
        return state;
      }
    }
  }

  // ECMA-262 §10.1.8 / §7.2.11 / §7.2.15: on the false branch of `Object.is(a, b)`
  // or a pure 2-argument equality/SameValueZero user helper `eq(a, b)`, if a
  // `dynIdx` entry (full or `specialOnly`) proves `obj["__proto__"]` and/or
  // `obj["constructor"]` did not change between the reads/aliases `a` and `b`,
  // then `eq(a, b) === false` excludes `"__proto__"` / `"constructor"` from the
  // key register.
  if (def.op === OP.CALL && curTaken === false && def.args && def.args.length >= 2 &&
      !(def.spreadIndices && def.spreadIndices.length > 0) && state.dynIdx) {
    let eqKind = null;
    if (!calleeIsUserFunction(state, def) && !builtinMethodTampered(ctx, state, def) &&
        def.methodName === 'is' && def.thisArg != null &&
        TDB.builtinNameOf(db, D.getReg(state, def.thisArg)) === 'Object') {
      eqKind = 'sameValueZero';
    } else if (def.callee != null && ctx && ctx.module) {
      const cv = D.getReg(state, def.callee);
      const cVars = cv ? D.disjunctVariants(cv) : [];
      if (cVars.length > 0) {
        let allSvz = true;
        let allStrict = true;
        for (let ci = 0; ci < cVars.length; ci++) {
          const v = cVars[ci];
          if (!v || v.kind === D.V.BOTTOM) continue;
          if (v.kind !== D.V.CLOSURE || !v.functionId) { allSvz = false; allStrict = false; break; }
          const cfn = lookupModuleFn(ctx, v.functionId);
          const fk = fnStrictEqKind(cfn);
          if (!fk) { allSvz = false; allStrict = false; break; }
          if (fk !== 'sameValueZero') allSvz = false;
        }
        if (allSvz) eqKind = 'sameValueZero';
        else if (allStrict) eqKind = 'strict';
      }
    }
    if (eqKind) {
      state = applySpecialStableInequality(state, defs, def.args[0], def.args[1], eqKind === 'sameValueZero');
    }
  }
  return state;
}

function refineInAndInstanceof(state, def, defs, op, taken, db, ctx) {
  // --- `key in obj` allowlist + Disjunct receiver narrowing (ECMA-262 §13.10.1) ---
  if (op === 'in') {
    if (taken === true) {
      const allowedKeys = extractExactConcreteObjectKeys(
        state, D.getReg(state, def.right), { includeProto: true }
      );
      if (allowedKeys !== null) {
        state = refineByConcreteAllowlist(state, defs, def.left, allowedKeys, { coerceToString: true });
      }
    } else if (taken === false) {
      const negInState = excludeDefiniteOwnKeys(state, defs, D.getReg(state, def.right), def.left, true);
      if (negInState !== state) {
        state = negInState;
        const rk = D.getReg(state, def.left);
        if (rk && rk.kind === D.V.BOTTOM) return state;
      }
    }
    const keyVal = D.getReg(state, def.left);
    const keySymName = (keyVal && keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol' &&
      keyVal.symbolName && keyVal.symbolName !== 'any') ? keyVal.symbolName : null;
    const keyStrName = (keyVal && keyVal.kind === D.V.CONCRETE &&
      (typeof keyVal.value === 'string' || typeof keyVal.value === 'number')) ? String(keyVal.value) : null;
    if (keySymName || keyStrName) {
      const symOnBuiltinProto = (pid, sn) => {
        const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
        if (pc) {
          if (pc.symbols && Object.prototype.hasOwnProperty.call(pc.symbols, sn)) return 'present';
          if (D.cellMeta(pc, 'anySymbol') || pc.protoUnknown) return 'unknown';
          const ps = D.cellProtoIds(pc);
          for (let i = 0; i < ps.length; i++) {
            if (ps[i] && ps[i] !== 'builtin:Object.prototype') return 'unknown';
          }
        }
        if (sn === 'iterator' && (pid === 'builtin:Array.prototype' || pid === 'builtin:String.prototype' ||
            pid === 'builtin:Map.prototype' || pid === 'builtin:Set.prototype')) {
          return 'present';
        }
        if (sn === 'toStringTag' && (pid === 'builtin:Map.prototype' || pid === 'builtin:Set.prototype' ||
            pid === 'builtin:WeakMap.prototype' || pid === 'builtin:WeakSet.prototype' ||
            pid === 'builtin:Promise.prototype' || pid === 'builtin:Generator.prototype' ||
            pid === 'builtin:AsyncGenerator.prototype' || pid === 'builtin:BigInt.prototype' ||
            pid === 'builtin:Symbol.prototype')) {
          return 'present';
        }
        if (pid !== 'builtin:Object.prototype') return symOnBuiltinProto('builtin:Object.prototype', sn);
        return 'absent';
      };
      const cellHasSym = (objId, sn) => {
        if (!state || !state.heap || !objId) return 'unknown';
        const seen = new Set();
        const work = [objId];
        let sawPresent = false;
        let sawAbsent = false;
        while (work.length > 0) {
          const cid = work.pop();
          if (!cid || seen.has(cid)) continue;
          seen.add(cid);
          if (typeof cid === 'string' && cid.startsWith('builtin:') && cid.endsWith('.prototype')) {
            const br = symOnBuiltinProto(cid, sn);
            if (br === 'unknown') return 'unknown';
            if (br === 'present') sawPresent = true;
            else sawAbsent = true;
            continue;
          }
          const c = D.overlayGet(state.heap, cid);
          if (!c) return 'unknown';
          if (c.kind === 'Proxy' || c.protoUnknown || D.cellMeta(c, 'anySymbol')) return 'unknown';
          if (c.symbols && Object.prototype.hasOwnProperty.call(c.symbols, sn)) {
            sawPresent = true;
            continue;
          }
          if (sn === 'iterator' && (c.kind === 'Array' || c.kind === 'Arguments' || c.kind === 'TypedArray' ||
              c.kind === 'Map' || c.kind === 'Set' || c.kind === 'String')) {
            sawPresent = true;
            continue;
          }
          const ps = D.cellProtos(c);
          if (ps.length === 0) {
            if (c.nullProto) { sawAbsent = true; continue; }
            const defPid = c.kind === 'Array' ? 'builtin:Array.prototype'
              : (c.kind === 'String' ? 'builtin:String.prototype'
                : (c.kind === 'Number' ? 'builtin:Number.prototype'
                  : (c.kind === 'Boolean' ? 'builtin:Boolean.prototype'
                    : (c.kind === 'Map' ? 'builtin:Map.prototype'
                      : (c.kind === 'Set' ? 'builtin:Set.prototype' : 'builtin:Object.prototype')))));
            const br = symOnBuiltinProto(defPid, sn);
            if (br === 'unknown') return 'unknown';
            if (br === 'present') sawPresent = true;
            else sawAbsent = true;
            continue;
          }
          for (let i = 0; i < ps.length; i++) {
            const p = ps[i];
            if (p === null) sawAbsent = true;
            else if (typeof p === 'string') work.push(p);
            else return 'unknown';
          }
        }
        if (sawPresent && !sawAbsent) return 'present';
        if (sawAbsent && !sawPresent) return 'absent';
        return 'unknown';
      };
      const variantHasKeyStatus = (v, viaObjectBox) => {
        if (!v || v.kind === D.V.BOTTOM) return 'throws';
        if (keySymName) {
          if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) {
            if (!viaObjectBox) return 'throws';
            if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) {
              return symOnBuiltinProto('builtin:Object.prototype', keySymName);
            }
            const t = v.kind === D.V.INTERVAL ? 'number'
              : (v.kind === D.V.STR_PATTERN ? 'string'
                : (v.kind === D.V.CONCRETE ? typeof v.value : null));
            if (t === 'string') return symOnBuiltinProto('builtin:String.prototype', keySymName);
            if (t === 'number') return symOnBuiltinProto('builtin:Number.prototype', keySymName);
            if (t === 'boolean') return symOnBuiltinProto('builtin:Boolean.prototype', keySymName);
            return 'unknown';
          }
          if (v.kind === D.V.OBJECT && v.objId) return cellHasSym(v.objId, keySymName);
          if (v.kind === D.V.BOUND_METHOD) return symOnBuiltinProto('builtin:Function.prototype', keySymName);
          if (v.kind === D.V.CLOSURE) {
            if (v.fnCell) return cellHasSym(v.fnCell, keySymName);
            return symOnBuiltinProto('builtin:Function.prototype', keySymName);
          }
          if (v.kind === D.V.OPAQUE) {
            if (v.typeName === 'String') return viaObjectBox ? symOnBuiltinProto('builtin:String.prototype', keySymName) : 'throws';
            if (v.typeName === 'Number') return viaObjectBox ? symOnBuiltinProto('builtin:Number.prototype', keySymName) : 'throws';
            if (v.typeName === 'Boolean') return viaObjectBox ? symOnBuiltinProto('builtin:Boolean.prototype', keySymName) : 'throws';
            if (v.typeName === 'Function' || isGlobalCtorTypeName(v.typeName)) {
              return symOnBuiltinProto('builtin:Function.prototype', keySymName);
            }
            if (v.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arrayNonIdxMutated))) {
              const pObj = symOnBuiltinProto('builtin:Object.prototype', keySymName);
              const pArr = symOnBuiltinProto('builtin:Array.prototype', keySymName);
              if (v.typeName === 'Array') return pArr;
              if (v.typeName === 'Object') {
                return pObj === pArr ? pObj : 'unknown';
              }
              if (!v.typeName && viaObjectBox) {
                const pStr = symOnBuiltinProto('builtin:String.prototype', keySymName);
                const pNum = symOnBuiltinProto('builtin:Number.prototype', keySymName);
                const pBool = symOnBuiltinProto('builtin:Boolean.prototype', keySymName);
                if (pObj === pArr && pObj === pStr && pObj === pNum && pObj === pBool) return pObj;
              }
            }
          }
          return 'unknown';
        }
        // Concrete string key narrowing on Disjunct objects:
        if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) {
          return viaObjectBox ? 'unknown' : 'throws';
        }
        if (v.kind === D.V.OPAQUE && (v.typeName === 'String' || v.typeName === 'Number' ||
            v.typeName === 'Boolean' || v.typeName === 'BigInt' || v.typeName === 'Symbol')) {
          return viaObjectBox ? 'unknown' : 'throws';
        }
        if (v.kind === D.V.OBJECT && v.objId && state && state.heap) {
          const c = D.overlayGet(state.heap, v.objId);
          if (c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array') &&
              c.fields && Object.prototype.hasOwnProperty.call(c.fields, keyStrName) &&
              !(c.maybeAbsentFields && c.maybeAbsentFields.has(keyStrName))) {
            return 'present';
          }
          const exactKs = extractExactConcreteObjectKeys(state, v, { includeProto: true });
          if (exactKs !== null) {
            if (exactKs.indexOf(keyStrName) === -1) return 'absent';
            // `exactKs` is a may-superset; membership proves presence only when
            // EVERY [[Prototype]] path reaches a must-present own property (or
            // %Object.prototype% carrying it) — ECMA-262 §10.1.7.1 OrdinaryHasProperty.
            const seenMA = new Set();
            const workMA = [v.objId];
            while (workMA.length > 0) {
              const cid = workMA.pop();
              if (cid === null) return 'unknown';
              if (typeof cid !== 'string') return 'unknown';
              if (seenMA.has(cid)) continue;
              seenMA.add(cid);
              if (cid === 'builtin:Object.prototype') {
                if (OBJECT_PROTO_KEYS.indexOf(keyStrName) === -1) return 'unknown';
                continue;
              }
              const mc = D.overlayGet(state.heap, cid);
              if (!mc) return 'unknown';
              const ownMust = (mc.fields && Object.prototype.hasOwnProperty.call(mc.fields, keyStrName) &&
                  !(mc.maybeAbsentFields && mc.maybeAbsentFields.has(keyStrName))) ||
                (mc.getters && Object.prototype.hasOwnProperty.call(mc.getters, keyStrName)) ||
                (mc.setters && Object.prototype.hasOwnProperty.call(mc.setters, keyStrName));
              if (ownMust) continue;
              const mps = D.cellProtos(mc);
              if (mps.length === 0) {
                if (mc.nullProto) return 'unknown';
                workMA.push('builtin:Object.prototype');
                continue;
              }
              for (let i = 0; i < mps.length; i++) workMA.push(mps[i]);
            }
            return 'present';
          }
        }
        return 'unknown';
      };
      const narrowTargetReg = (targetReg, viaObjectBox) => {
        const tv = D.getReg(state, targetReg);
        if (!tv || tv.kind === D.V.BOTTOM) return;
        const dropStatus = taken ? 'absent' : 'present';
        if (tv.kind === D.V.DISJUNCT && Array.isArray(tv.variants)) {
          const kept = [];
          for (let i = 0; i < tv.variants.length; i++) {
            const st = variantHasKeyStatus(tv.variants[i], viaObjectBox);
            if (st !== 'throws' && st !== dropStatus) kept.push(tv.variants[i]);
          }
          if (kept.length !== tv.variants.length) {
            const narrowed = kept.length === 0 ? D.bottom()
              : (kept.length === 1 ? kept[0] : D.disjunct(kept, tv.provenance));
            state = D.refineReg(state, targetReg, narrowed);
            state = refineClosureCellIfRead(state, defs, targetReg, narrowed);
          }
        } else {
          const st = variantHasKeyStatus(tv, viaObjectBox);
          if (st === 'throws' || st === dropStatus) {
            state = D.refineReg(state, targetReg, D.bottom());
          }
        }
      };
      narrowTargetReg(def.right, false);
      const rhsDef = defs.get(def.right);
      if (rhsDef && rhsDef.op === OP.CALL && rhsDef.calleeName === 'Object' &&
          rhsDef.args && rhsDef.args.length === 1 && !calleeIsUserFunction(state, rhsDef)) {
        narrowTargetReg(rhsDef.args[0], true);
      }
    }
    return state;
  }

  // --- instanceof refinement ---
  if (op === 'instanceof') {
    const varReg = def.left;
    const varValue = D.getReg(state, varReg);
    if (!varValue) return state;
    const cellHasCustomHasInst = (c) => !!(c && (
      (c.symbols && Object.prototype.hasOwnProperty.call(c.symbols, 'hasInstance')) ||
      (c.symbolGetters && Object.prototype.hasOwnProperty.call(c.symbolGetters, 'hasInstance')) ||
      D.cellMeta(c, 'anySymbol') || D.cellMeta(c, 'opaqueSource')
    ));
    const hasGlobalCustomHasInst = !!(state.heap && (
      cellHasCustomHasInst(D.overlayGet(state.heap, 'builtin:Function.prototype')) ||
      cellHasCustomHasInst(D.overlayGet(state.heap, 'builtin:Object.prototype'))
    ));
    const ctorName = resolveCtorName(state, defs, def.right, db);
    if (ctorName) {
      if (hasGlobalCustomHasInst) return state;
      // ECMA-262 §13.10.2 / §10.5.1: pure-typeName instanceof narrowing is
      // unsound for Proxy objects (whose `getPrototypeOf` trap can return
      // anything, including `null` on `new Proxy([], ...)` or `Array.prototype`
      // on `new Proxy({}, ...)`) and for objects/closures whose `[[Prototype]]`
      // was mutated via `Object.setPrototypeOf` / `Object.create` / `__proto__`.
      const hasCustomHeapProto = (v) => {
        if (!v || !state.heap) return false;
        if (v.kind === D.V.OBJECT && v.objId) {
          if (typeof v.objId === 'string' && v.objId.startsWith('builtin:') && v.objId.endsWith('.prototype')) {
            return true;
          }
          const c = D.overlayGet(state.heap, v.objId);
          if (!c) return false;
          if (c.kind === 'Proxy' || c.nullProto || c.protoUnknown || c.builtinBase || c.classChain) return true;
          const pIds = D.cellProtoIds(c);
          if (pIds.length === 0) return false;
          const stdProto = 'builtin:' + (v.typeName || c.typeName || 'Object') + '.prototype';
          return pIds.length > 1 || pIds[0] !== stdProto;
        }
        if (v.kind === D.V.CLOSURE && v.fnCell) {
          const fc = D.overlayGet(state.heap, v.fnCell);
          if (!fc) return false;
          if (fc.nullProto || fc.protoUnknown) return true;
          const pIds = D.cellProtoIds(fc);
          return pIds.length > 1 || (pIds.length === 1 && pIds[0] !== 'builtin:Function.prototype');
        }
        return false;
      };
      // ECMA-262 §7.3.21: evaluate OrdinaryHasInstance(C, v) for heap cells
      // with nullProto / explicit protos / bounded protoOpaque / intrinsic
      // builtin prototypes against builtin constructor `ctorName`.
      const targetBuiltinProto = 'builtin:' + ctorName + '.prototype';
      const isJsonProtoBuiltin = (b) => b === 'Object' || b === 'Array' || b === 'Function' ||
        b === 'String' || b === 'Number' || b === 'Boolean';
      const intrinsicProtoParent = (protoId) => {
        if (protoId === 'builtin:Object.prototype') return null;
        if (typeof protoId !== 'string' || !protoId.startsWith('builtin:') || !protoId.endsWith('.prototype')) {
          return undefined;
        }
        const bt = protoId.slice(8, -10);
        const td = db && db.types ? db.types[bt] : null;
        return (td && typeof td.extends === 'string' && td.extends && td.extends !== bt)
          ? 'builtin:' + td.extends + '.prototype'
          : 'builtin:Object.prototype';
      };
      const builtinMatchesCtor = (bt) => {
        if (!bt) return false;
        if (bt === ctorName) return true;
        if (!db || !db.types) return false;
        let cur = bt;
        const seenT = new Set();
        while (cur && !seenT.has(cur)) {
          seenT.add(cur);
          if (cur === ctorName) return true;
          const td = db.types[cur];
          cur = (td && td.extends) || null;
        }
        return false;
      };
      const evalCustomProtoBuiltin = (v) => {
        const cellId = (v.kind === D.V.CLOSURE && v.fnCell) ? v.fnCell : v.objId;
        const isIntrinsicProto = typeof cellId === 'string' &&
          cellId.startsWith('builtin:') && cellId.endsWith('.prototype');
        const cell = cellId && state.heap ? D.overlayGet(state.heap, cellId) : null;
        if ((!cell && !isIntrinsicProto) || (cell && cell.kind === 'Proxy')) return 'unknown';
        let matched = false;
        let anyUnknown = false;
        let endsAtNull = !!(cell && cell.nullProto);
        let startIds = cell ? D.cellProtoIds(cell) : [];
        if (isIntrinsicProto && startIds.length === 0 && !(cell && (cell.nullProto || cell.protoUnknown))) {
          const defP = intrinsicProtoParent(cellId);
          if (defP === null) endsAtNull = true;
          else if (typeof defP === 'string') startIds = [defP];
        }
        let multiBranch = startIds.length > 1 || (startIds.length > 0 && !!(cell && cell.nullProto));
        const seen = new Set();
        const work = startIds.slice();
        const reachedBuiltins = [];
        const isPrimName = (tn) => tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
          tn === 'BigInt' || tn === 'Symbol' || tn === 'Undefined' || tn === 'Null' ||
          tn === 'undefined' || tn === 'null';
        const targetMatchesFn = builtinMatchesCtor('Function');
        const checkPo = (cObj) => {
          const po = D.cellMeta(cObj, 'protoOpaque');
          if (!po || po.kind === D.V.BOTTOM) { anyUnknown = true; return; }
          const pvs = D.disjunctVariants(po);
          for (let pi = 0; pi < pvs.length; pi++) {
            const pv = pvs[pi];
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.CONCRETE) {
              if (pv.value === null || (typeof pv.value !== 'object' && typeof pv.value !== 'function')) continue;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.ONE_OF) {
              if (Array.isArray(pv.values) && pv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) continue;
            if (pv.kind === D.V.OBJECT && pv.objId) {
              multiBranch = true;
              if (!seen.has(pv.objId)) work.push(pv.objId);
              continue;
            }
            if (pv.kind === D.V.BOUND_METHOD) {
              if (targetMatchesFn) { anyUnknown = true; return; }
              continue;
            }
            if (pv.kind === D.V.CLOSURE) {
              if (pv.fnCell) {
                multiBranch = true;
                if (!seen.has(pv.fnCell)) work.push(pv.fnCell);
              } else if (targetMatchesFn) {
                anyUnknown = true;
                return;
              }
              continue;
            }
            if (pv.kind === D.V.OPAQUE) {
              const tns = (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) ? D.allTypeNames(pv) : null;
              if (tns && tns.size > 0) {
                let allPrim = true;
                for (const tn of tns) {
                  if (!isPrimName(tn)) { allPrim = false; break; }
                }
                if (allPrim) continue;
              }
              if (pv.typeName && !(pv.typeNames && pv.typeNames.size > 1) &&
                  (pv.typeName === 'Function' || isGlobalCtorTypeName(pv.typeName))) {
                if (targetMatchesFn) { anyUnknown = true; return; }
                continue;
              }
              if (pv.jsonDecoded || pv.jsonOrProto) {
                if (!(ctx && ctx.opaque.metaMutated)) {
                  const allowExt = !!pv.jsonOrProto && !pv.jsonDecoded;
                  if (allowExt ? isJsonProtoBuiltin(ctorName) : (ctorName === 'Object' || ctorName === 'Array')) {
                    anyUnknown = true;
                    return;
                  }
                  continue;
                }
                if (!(ctx && ctx.opaque.jsonOrProtoMutated) && !isJsonProtoBuiltin(ctorName)) {
                  continue;
                }
              }
            }
            anyUnknown = true;
            return;
          }
        };
        if (cell && cell.protoUnknown) checkPo(cell);
        while (work.length > 0) {
          const cur = work.pop();
          if (typeof cur !== 'string' || seen.has(cur)) continue;
          seen.add(cur);
          if (cur === targetBuiltinProto) {
            matched = true;
            if (!multiBranch) break;
            continue;
          }
          if (cur.startsWith('builtin:') && cur.endsWith('.prototype')) {
            const bt = cur.slice('builtin:'.length, -'.prototype'.length);
            if (bt) reachedBuiltins.push(bt);
          }
          const pc = D.overlayGet(state.heap, cur);
          if (!pc) {
            const ip = intrinsicProtoParent(cur);
            if (ip === null) { endsAtNull = true; continue; }
            if (typeof ip === 'string') {
              if (!seen.has(ip)) work.push(ip);
              continue;
            }
            if (!cur.startsWith('builtin:') && !cur.endsWith(':proto')) anyUnknown = true;
            continue;
          }
          if (pc.kind === 'Proxy') { anyUnknown = true; continue; }
          if (pc.protoUnknown) checkPo(pc);
          if (pc.nullProto && cur !== 'builtin:Object.prototype') endsAtNull = true;
          const nextIds = D.cellProtoIds(pc);
          if (nextIds.length > 0) {
            for (let ni = 0; ni < nextIds.length; ni++) {
              if (!seen.has(nextIds[ni])) work.push(nextIds[ni]);
            }
          } else if (!pc.nullProto) {
            const ip = intrinsicProtoParent(cur);
            if (ip === null) {
              endsAtNull = true;
            } else if (typeof ip === 'string') {
              if (!seen.has(ip)) work.push(ip);
            } else if (pc.kind && pc.kind !== 'Object' && pc.kind !== 'object') {
              const impBt = (pc.kind === 'array' || pc.kind === 'Array') ? 'Array'
                : (pc.kind === 'Class' ? 'Function' : (pc.typeName || pc.kind));
              if (impBt) {
                const impPid = 'builtin:' + impBt + '.prototype';
                if (!seen.has(impPid)) work.push(impPid);
              }
            }
          }
        }
        if (!matched && !anyUnknown) {
          for (let bi = 0; bi < reachedBuiltins.length; bi++) {
            if (builtinMatchesCtor(reachedBuiltins[bi])) {
              matched = true;
              break;
            }
          }
          if (!matched && !endsAtNull && !isIntrinsicProto && cell && startIds.length === 0) {
            const effType = v.kind === D.V.CLOSURE
              ? 'Function'
              : ((cell.kind === 'array' || cell.kind === 'Array')
                ? 'Array'
                : (cell.kind === 'Class' ? 'Function' : (v.typeName || cell.typeName || 'Object')));
            if (builtinMatchesCtor(effType)) matched = true;
          }
        }
        if (matched && !anyUnknown && !multiBranch && !endsAtNull) return 'true';
        if (!matched && !anyUnknown) return 'false';
        return 'unknown';
      };
      // `D.refineInstanceof` / `D.refineNotInstanceof` distinguish primitive
      // `V.OPAQUE('String'|...)` (never `instanceof` its wrapper) from boxed
      // `V.OBJECT('String'|...)` (always `instanceof` its wrapper).
      const refined = D.disjunctMap(varValue, (v) => {
        if (hasCustomHeapProto(v)) {
          const st = evalCustomProtoBuiltin(v);
          if (taken ? st === 'false' : st === 'true') return D.bottom();
          return v;
        }
        if (v && v.kind === D.V.OPAQUE && (v.jsonDecoded || v.jsonOrProto)) {
          if (!(ctx && ctx.opaque.metaMutated)) {
            const allowFn = !!v.jsonOrProto && !v.jsonDecoded;
            if (ctorName !== 'Object' && ctorName !== 'Array' && (!allowFn || ctorName !== 'Function')) {
              return taken ? D.bottom() : v;
            }
          } else if (!(ctx && ctx.opaque.jsonOrProtoMutated)) {
            if (!isJsonProtoBuiltin(ctorName)) {
              return taken ? D.bottom() : v;
            }
          }
        }
        return taken
          ? D.refineInstanceof(v, ctorName, db)
          : D.refineNotInstanceof(v, ctorName, db);
      });
      if (refined === varValue) return state;
      const nextSt = D.refineReg(state, varReg, refined);
      return refineClosureCellIfRead(nextSt, defs, varReg, refined);
    }
    // ECMA-262 §13.10.2 (OrdinaryHasInstance) narrowing for user constructor
    // functions and classes (`e instanceof ListCache`, `x instanceof MyClass`).
    const rhsVal = D.getReg(state, def.right);
    if (!rhsVal || !state.heap) return state;
    if (hasGlobalCustomHasInst) {
      return state;
    }
    let targetProto = null;
    let targetProtoExtra = null;
    let targetClass = null;
    if (rhsVal.kind === D.V.CLOSURE && rhsVal.fnCell) {
      const fnCell = D.overlayGet(state.heap, rhsVal.fnCell);
      if (cellHasCustomHasInst(fnCell)) return state;
      if (fnCell && (D.cellMeta(fnCell, 'any') || D.cellMeta(fnCell, 'computedWrite'))) return state;
      if (fnCell && fnCell.fields && Object.prototype.hasOwnProperty.call(fnCell.fields, 'prototype')) {
        const cp = fnCell.fields.prototype;
        if (!cp || cp.kind !== D.V.OBJECT || !cp.objId) return state;
        targetProto = cp.objId;
      } else {
        targetProto = rhsVal.fnCell + ':proto';
      }
    } else if (rhsVal.kind === D.V.OBJECT && rhsVal.objId) {
      const clsCell = D.overlayGet(state.heap, rhsVal.objId);
      if (!clsCell || !D.cellMeta(clsCell, 'ctor') || cellHasCustomHasInst(clsCell)) return state;
      if (D.cellMeta(clsCell, 'any') || D.cellMeta(clsCell, 'computedWrite')) return state;
      targetClass = rhsVal.objId;
      targetProto = rhsVal.objId + ':proto';
      if (clsCell.fields && Object.prototype.hasOwnProperty.call(clsCell.fields, 'prototype')) {
        const cp = clsCell.fields.prototype;
        if (!cp || cp.kind !== D.V.OBJECT || !cp.objId) return state;
        targetProtoExtra = cp.objId;
      }
    } else {
      return state;
    }
    const tpc = D.overlayGet(state.heap, targetProto);
    if (tpc && tpc.kind === 'Proxy') return state;
    if (targetProtoExtra) {
      const tpc2 = D.overlayGet(state.heap, targetProtoExtra);
      if (tpc2 && tpc2.kind === 'Proxy') return state;
    }
    const classParentProto = (protoId) => {
      if (typeof protoId !== 'string' || !protoId.endsWith(':proto')) return undefined;
      const cid = protoId.slice(0, -':proto'.length);
      const cc = D.overlayGet(state.heap, cid);
      if (!cc) return undefined;
      const pv = D.cellMeta(cc, 'parent');
      if (!pv || pv.kind === D.V.BOTTOM) return undefined;
      if (pv.kind === D.V.CONCRETE && pv.value === null) return null;
      if (pv.kind === D.V.OBJECT && pv.objId) return pv.objId + ':proto';
      if (pv.kind === D.V.CLOSURE && pv.fnCell) return pv.fnCell + ':proto';
      return 'unknown';
    };
    const isPrimName = (tn) => tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
      tn === 'BigInt' || tn === 'Symbol' || tn === 'Undefined' || tn === 'Null' ||
      tn === 'undefined' || tn === 'null';
    const evalVar = (ov) => {
      if (!ov || ov.kind === D.V.BOTTOM) return 'false';
      if (ov.kind === D.V.CONCRETE) {
        if (ov.value && typeof ov.value === 'object') {
          const isRe = ov.typeName === 'RegExp' || ov.value instanceof RegExp ||
            typeof ov.value.pattern === 'string' || ov.value.value instanceof RegExp;
          return isRe ? 'false' : 'unknown';
        }
        return 'false';
      }
      if (ov.kind === D.V.ONE_OF || ov.kind === D.V.INTERVAL || ov.kind === D.V.STR_PATTERN) return 'false';
      if (ov.kind === D.V.CLOSURE || ov.kind === D.V.BOUND_METHOD) {
        if (ov.kind === D.V.CLOSURE && ov.fnCell) {
          const fc = D.overlayGet(state.heap, ov.fnCell);
          if (fc && (fc.nullProto || fc.protoUnknown || fc.proto || (fc.protos && fc.protos.length > 0))) {
            return 'unknown';
          }
        }
        return (targetProto === 'builtin:Function.prototype' || targetProto === 'builtin:Object.prototype' ||
          targetProtoExtra === 'builtin:Function.prototype' || targetProtoExtra === 'builtin:Object.prototype')
          ? 'true' : 'false';
      }
      if (ov.kind === D.V.OPAQUE) {
        if (ov.typeName && isPrimName(ov.typeName)) return 'false';
        if (ov.jsonDecoded || ov.jsonOrProto) {
          if (!(ctx && ctx.opaque.metaMutated)) {
            const allowFn = !!ov.jsonOrProto && !ov.jsonDecoded;
            const isStd = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
              (allowFn && p === 'builtin:Function.prototype');
            if (!isStd(targetProto) && (!targetProtoExtra || !isStd(targetProtoExtra))) return 'false';
          } else if (!(ctx && ctx.opaque.jsonOrProtoMutated)) {
            const isJsonBuiltinProtoId = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
              p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
              p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype';
            if (typeof targetProto === 'string' && targetProto.startsWith('builtin:') &&
                !isJsonBuiltinProtoId(targetProto) &&
                (!targetProtoExtra || (typeof targetProtoExtra === 'string' && targetProtoExtra.startsWith('builtin:') && !isJsonBuiltinProtoId(targetProtoExtra)))) {
              return 'false';
            }
          }
        }
        return 'unknown';
      }
      if (ov.kind === D.V.OBJECT && ov.objId) {
        const isIntrinsicProto = typeof ov.objId === 'string' &&
          ov.objId.startsWith('builtin:') && ov.objId.endsWith('.prototype');
        const cell = D.overlayGet(state.heap, ov.objId);
        if (!cell && !isIntrinsicProto) return 'unknown';
        // §10.5.1 Proxy [[GetPrototypeOf]] invokes the `getPrototypeOf` trap.
        if (cell && (cell.kind === 'Proxy' || D.cellMeta(cell, 'any'))) return 'unknown';
        if (cell && targetClass && Array.isArray(cell.classChain) && cell.classChain.includes(targetClass)) {
          return 'true';
        }
        const intrinsicParent = (protoId) => {
          if (protoId === 'builtin:Object.prototype') return null;
          if (typeof protoId !== 'string' || !protoId.startsWith('builtin:') || !protoId.endsWith('.prototype')) {
            return undefined;
          }
          const bt = protoId.slice(8, -10);
          const td = db && db.types ? db.types[bt] : null;
          return (td && typeof td.extends === 'string' && td.extends && td.extends !== bt)
            ? 'builtin:' + td.extends + '.prototype'
            : 'builtin:Object.prototype';
        };
        let matched = false;
        let anyUnknown = false;
        let endsAtNull = !!(cell && cell.nullProto);
        let startIds = cell ? D.cellProtoIds(cell) : [];
        if (isIntrinsicProto && startIds.length === 0 && !(cell && (cell.nullProto || cell.protoUnknown))) {
          const defP = intrinsicParent(ov.objId);
          if (defP === null) endsAtNull = true;
          else if (typeof defP === 'string') startIds = [defP];
        }
        let multiBranch = startIds.length > 1 || (startIds.length > 0 && !!(cell && cell.nullProto));
        const seen = new Set();
        const work = startIds.slice();
        const targetMatchesFnProto = !!(
          targetProto === 'builtin:Object.prototype' || targetProto === 'builtin:Function.prototype' ||
          targetProtoExtra === 'builtin:Object.prototype' || targetProtoExtra === 'builtin:Function.prototype'
        );
        const isJsonBuiltinProtoId = (p) => p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
          p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
          p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype';
        const checkProtoOpaqueRef = (cObj) => {
          const po = D.cellMeta(cObj, 'protoOpaque');
          if (!po || po.kind === D.V.BOTTOM) { anyUnknown = true; return; }
          const pvs = D.disjunctVariants(po);
          for (let pi = 0; pi < pvs.length; pi++) {
            const pv = pvs[pi];
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.CONCRETE) {
              if (pv.value === null || (typeof pv.value !== 'object' && typeof pv.value !== 'function')) continue;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.ONE_OF) {
              if (Array.isArray(pv.values) && pv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'))) continue;
              anyUnknown = true;
              return;
            }
            if (pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) continue;
            if (pv.kind === D.V.OBJECT && pv.objId) {
              multiBranch = true;
              if (!seen.has(pv.objId)) work.push(pv.objId);
              continue;
            }
            if (pv.kind === D.V.BOUND_METHOD) {
              if (targetMatchesFnProto) { anyUnknown = true; return; }
              continue;
            }
            if (pv.kind === D.V.CLOSURE) {
              if (pv.fnCell) {
                multiBranch = true;
                if (!seen.has(pv.fnCell)) work.push(pv.fnCell);
              } else if (targetMatchesFnProto) {
                anyUnknown = true;
                return;
              }
              continue;
            }
            if (pv.kind === D.V.OPAQUE) {
              const tns = (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) ? D.allTypeNames(pv) : null;
              if (tns && tns.size > 0) {
                let allPrim = true;
                for (const tn of tns) {
                  if (!isPrimName(tn)) { allPrim = false; break; }
                }
                if (allPrim) continue;
              }
              if (pv.typeName && !(pv.typeNames && pv.typeNames.size > 1) &&
                  (pv.typeName === 'Function' || isGlobalCtorTypeName(pv.typeName))) {
                if (targetMatchesFnProto) { anyUnknown = true; return; }
                continue;
              }
              if (pv.jsonDecoded || pv.jsonOrProto) {
                if (!(ctx && ctx.opaque.metaMutated)) {
                  const allowExt = !!pv.jsonOrProto && !pv.jsonDecoded;
                  const okP = (p) => allowExt ? isJsonBuiltinProtoId(p) : (p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype');
                  if ((targetProto && okP(targetProto)) || (targetProtoExtra && okP(targetProtoExtra))) {
                    anyUnknown = true;
                    return;
                  }
                  continue;
                }
                if (!(ctx && ctx.opaque.jsonOrProtoMutated)) {
                  if (typeof targetProto === 'string' && targetProto.startsWith('builtin:') &&
                      !isJsonBuiltinProtoId(targetProto) &&
                      (!targetProtoExtra || (typeof targetProtoExtra === 'string' && targetProtoExtra.startsWith('builtin:') && !isJsonBuiltinProtoId(targetProtoExtra)))) {
                    continue;
                  }
                }
              }
            }
            anyUnknown = true;
            return;
          }
        };
        if (cell && cell.protoUnknown) checkProtoOpaqueRef(cell);
        while (work.length > 0) {
          const cur = work.pop();
          if (typeof cur !== 'string' || seen.has(cur)) continue;
          seen.add(cur);
          if (cur === targetProto || (targetProtoExtra && cur === targetProtoExtra)) {
            matched = true;
            if (!multiBranch) break;
            continue;
          }
          const pc = D.overlayGet(state.heap, cur);
          if (!pc) {
            const ip = intrinsicParent(cur);
            if (ip === null) { endsAtNull = true; continue; }
            if (typeof ip === 'string') {
              if (!seen.has(ip)) work.push(ip);
              continue;
            }
            const pp = classParentProto(cur);
            if (pp === 'unknown') { anyUnknown = true; continue; }
            if (pp !== undefined) {
              if (pp === null) endsAtNull = true;
              else if (!seen.has(pp)) work.push(pp);
              continue;
            }
            if (!cur.startsWith('builtin:') && !cur.endsWith(':proto')) anyUnknown = true;
            continue;
          }
          if (pc.kind === 'Proxy') { anyUnknown = true; continue; }
          if (pc.protoUnknown) checkProtoOpaqueRef(pc);
          if (pc.nullProto && cur !== 'builtin:Object.prototype') endsAtNull = true;
          const nextIds = D.cellProtoIds(pc);
          if (nextIds.length > 0) {
            for (let ni = 0; ni < nextIds.length; ni++) {
              if (!seen.has(nextIds[ni])) work.push(nextIds[ni]);
            }
          } else if (!pc.nullProto) {
            const ip = intrinsicParent(cur);
            if (ip === null) {
              endsAtNull = true;
            } else if (typeof ip === 'string') {
              if (!seen.has(ip)) work.push(ip);
            } else {
              const pp = classParentProto(cur);
              if (pp === 'unknown') anyUnknown = true;
              else if (pp === null) endsAtNull = true;
              else if (typeof pp === 'string' && !seen.has(pp)) work.push(pp);
              else if (pc.kind && pc.kind !== 'Object' && pc.kind !== 'object') {
                const impBt = (pc.kind === 'array' || pc.kind === 'Array') ? 'Array'
                  : (pc.kind === 'Class' ? 'Function' : (pc.typeName || pc.kind));
                if (impBt) {
                  const impPid = 'builtin:' + impBt + '.prototype';
                  if (!seen.has(impPid)) work.push(impPid);
                }
              }
            }
          }
        }
        if (matched && !anyUnknown && !multiBranch && !endsAtNull) return 'true';
        if (!matched && !anyUnknown) return 'false';
        return 'unknown';
      }
      return 'unknown';
    };
    const vars = D.disjunctVariants(varValue);
    const kept = [];
    let droppedAny = false;
    for (let vi = 0; vi < vars.length; vi++) {
      const st = evalVar(vars[vi]);
      if (taken ? (st !== 'false') : (st !== 'true')) kept.push(vars[vi]);
      else droppedAny = true;
    }
    if (!droppedAny) return state;
    const nextVal = kept.length === 0 ? D.bottom() : (kept.length === 1 ? kept[0] : D.joinMany(kept, db));
    return D.refineReg(state, varReg, nextVal);
  }
  return state;
}

module.exports = {
  refineCallPredicates,
  refineInAndInstanceof,
};

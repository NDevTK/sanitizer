// transfer/props/get-index-opaque.js — D.V.OPAQUE branch of computed index
// lookup (`obj[key]`), covering multi-typeName fan-out, builtin constructors,
// DOM/NamedNodeMap/CSSStyleDeclaration/dataset/HTMLCollection indexing,
// JSON closure / prototype-chain dynamic key matching, and opaque write summaries.
//
// Leaf submodule of `transfer/props/get-index.js`.
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { OP } = require('../../ir.js');
const {
  KNOWN_BUILTIN_CTOR_PROPS,
  PRIMITIVE_OPAQUE_TYPES,
  builtinProtoHasOpaqueMeta,
  builtinProtoHasUnknown,
  cwKeyCouldMatchProp,
  keyDisjointFromPattern,
  narrowComputedWriteForKey,
  numericKeyCouldMatchProp,
  opaqueWriteKeysDisjoint,
  protoRefTypeName,
  readOpaqueWriteSummary,
  strPatternMatches,
  strPatternOfKey,
  tagSpecialFieldImplicitKey,
} = require('./helpers.js');
const { liveDomCollectionInfo, stripLiveChildColSuffix } = require('../detached-dom.js');
const {
  JSON_CALLABLE_KIND,
  NON_CALLABLE_JSON_OR_PROTO_TYPES,
  jsonPropCallableKindsMask,
  jsonPropCallableMayMatchKey,
  narrowJsonOrProtoCallableVal,
  nextJsonDepthForRead,
  protoCellHasNoExoticStringProto,
  protoCellStaysInJsonClosure,
  valueMayBeCallable,
} = require('./json-closure.js');
const { tagProtoPollutionRead } = require('./proto-provenance.js');

function createGetIndexOpaque(deps, hooks) {
  const {
    allocArrayFromValues, dbType, hasOwn, invokeAccessor, isLiveEmptyDomCollection, iteratedElementType,
    mergeLabelSets, recordSourceDelivery, sourceLabelToReason, staticDomAttrsForDomCell,
  } = deps;
  const {
    builtinCtorValue, builtinProtoId, ctorGlobalProtoStart, dynamicProtoChainIds,
    flushDirectIndexOut, inBoundsSetMatchesToken, indexKeyCouldBeSymbol,
    isDefinitelyNumberVal, keyCouldBeSpecial, keyMatchesSpecialOnlyCoerced,
    primIndexLookup, propLookupForVariant, protoOpaqueReadValue,
    pushProtoChainIndexMatches, resolveOwnKeyRefToken, resolveSummaryArrRegToken,
  } = hooks;

  function lookupOpaqueIndex(ctx, state, obj, instr, loc, key, exactKStr) {
    if (!(obj.typeNames && obj.typeNames.size > 1) &&
        (obj.typeName === 'null' || obj.typeName === 'Null' ||
         obj.typeName === 'undefined' || obj.typeName === 'Undefined')) {
      return D.setReg(state, instr.dest, D.bottom());
    }
    if (obj.typeNames && obj.typeNames.size > 1) {
      const tns = Array.from(obj.typeNames).filter(
        tn => tn !== 'null' && tn !== 'Null' && tn !== 'undefined' && tn !== 'Undefined'
      );
      if (tns.length === 0) return D.setReg(state, instr.dest, D.bottom());
      let accState = state;
      const parts = [];
      for (let ti = 0; ti < tns.length; ti++) {
        const copy = Object.assign({}, obj);
        copy.typeName = tns[ti];
        delete copy.typeNames;
        const stRes = lookupOpaqueIndex(ctx, state, Object.freeze(copy), instr, loc, key, exactKStr);
        if (stRes && typeof stRes.then === 'function') {
          return (async () => {
            const stTn0 = await stRes;
            accState = accState === state ? stTn0 : D.joinStates(accState, stTn0, ctx.typeDB);
            const v0 = D.getReg(stTn0, instr.dest);
            if (v0 && v0.kind !== D.V.BOTTOM) parts.push(v0);
            for (let tj = ti + 1; tj < tns.length; tj++) {
              const cp = Object.assign({}, obj);
              cp.typeName = tns[tj];
              delete cp.typeNames;
              const stTn = await lookupOpaqueIndex(ctx, state, Object.freeze(cp), instr, loc, key, exactKStr);
              accState = accState === state ? stTn : D.joinStates(accState, stTn, ctx.typeDB);
              const vTn = D.getReg(stTn, instr.dest);
              if (vTn && vTn.kind !== D.V.BOTTOM) parts.push(vTn);
            }
            return D.setReg(accState, instr.dest, parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom());
          })();
        }
        accState = accState === state ? stRes : D.joinStates(accState, stRes, ctx.typeDB);
        const vTn = D.getReg(stRes, instr.dest);
        if (vTn && vTn.kind !== D.V.BOTTOM) parts.push(vTn);
      }
      return D.setReg(accState, instr.dest, parts.length > 0 ? D.joinMany(parts, ctx.typeDB) : D.bottom());
    }
    const liveColInfo = liveDomCollectionInfo(state, obj, ctx.typeDB);
    const effDomExactLen = typeof obj.domExactLen === 'number'
      ? obj.domExactLen
      : (liveColInfo ? liveColInfo.length : null);
    const elemType = (obj.innerType && dbType(ctx.typeDB, obj.innerType))
      ? obj.innerType
      : ((liveColInfo && liveColInfo.elemType && dbType(ctx.typeDB, liveColInfo.elemType))
          ? liveColInfo.elemType
          : iteratedElementType(ctx, obj.typeName));
    const forInKeySan = (obj.typeName === 'Array' && obj.innerType === 'String' &&
      obj.sanitizedFor && obj.sanitizedFor.size > 0) ? obj.sanitizedFor : null;
    const forInKeyOwners = (obj.typeName === 'Array' && obj.innerType === 'String' &&
      obj.forInOf && obj.forInOf.size > 0) ? obj.forInOf : null;
    const forInKeyFresh = !!(obj.typeName === 'Array' && obj.innerType === 'String' && obj.keyFresh);
    const forInKeySourceSym = (obj.typeName === 'Array' && obj.innerType === 'String' &&
      typeof obj._keySourceSym === 'string' && obj._keySourceSym.length > 0)
      ? obj._keySourceSym : null;
    const attachForInKeySan = (v) => {
      const carryDomHtml = (elemType && obj.domHtml) ? obj.domHtml : null;
      const carryDetachedCell = (elemType && typeof obj.domCell === 'string' && obj.domCell.startsWith('celchild:'))
        ? stripLiveChildColSuffix(obj.domCell) : null;
      const carryDomMainDoc = !!(elemType && obj.domMainDoc && !carryDetachedCell &&
        (elemType === 'Node' || elemType === 'Element' || elemType === 'HTMLElement' ||
         D.typeChainIncludes(ctx.typeDB, elemType, 'Node')));
      if (!forInKeySan && !forInKeyOwners && !forInKeyFresh && !forInKeySourceSym &&
          !carryDomHtml && !carryDetachedCell && !carryDomMainDoc) return v;
      const ex = {};
      if (forInKeySan) ex.sanitizedFor = forInKeySan;
      if (forInKeyOwners) ex.forInOf = forInKeyOwners;
      if (forInKeyFresh) ex.keyFresh = true;
      if (forInKeySourceSym) ex._keySourceSym = forInKeySourceSym;
      if (carryDomHtml) ex.domHtml = carryDomHtml;
      if (carryDetachedCell) ex.domCell = carryDetachedCell;
      if (carryDomMainDoc) ex.domMainDoc = true;
      return Object.freeze(Object.assign({}, v, ex));
    };
    const isWebIdlCollection = !!(elemType && !obj.innerType && iteratedElementType(ctx, obj.typeName));
    const isWebIdlKeyInBounds = (kVal) => {
      if (!isWebIdlCollection || !instr || instr.object == null || !kVal || kVal.kind === D.V.BOTTOM) return false;
      const sTok = resolveSummaryArrRegToken(ctx, instr.object, state);
      const kVars = D.disjunctVariants(kVal);
      if (sTok && kVars.every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTok))) {
        return true;
      }
      const curFn = (ctx && ctx.walk.fnStack && ctx.walk.fnStack.length > 0)
        ? ctx.walk.fnStack[ctx.walk.fnStack.length - 1]
        : null;
      const defs = curFn && curFn._defs;
      if (defs) {
        let curR = instr.object;
        const seenR = new Set();
        while (curR != null && !seenR.has(curR)) {
          seenR.add(curR);
          const rd = defs.get(curR);
          if (rd && rd.op === OP.COPY && rd.src != null) { curR = rd.src; continue; }
          if (rd && rd.op === OP.GET_PROP && rd.object != null && typeof rd.propName === 'string') {
            const ownerTok = resolveSummaryArrRegToken(ctx, rd.object, state);
            if (ownerTok && ownerTok.startsWith('sreg:')) {
              const propTok = 'sprop:' + ownerTok.slice(5) + '.' + rd.propName;
              if (kVars.every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, propTok))) {
                return true;
              }
            }
          }
          break;
        }
      }
      return false;
    };
    // Symbol-keyed read on an Opaque receiver (`o[Symbol.toStringTag]`,
    // `o[Symbol.iterator]`): route through propLookupForVariant's symbol
    // namespace identically to OBJECT/CLOSURE/CONCRETE receivers.
    if (key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol') {
      const v = propLookupForVariant(ctx, state, obj, {
        object: instr.object,
        propName: key.symbolName || 'any',
        propKind: 'symbol',
        dest: instr.dest,
      }, loc);
      return D.setReg(state, instr.dest, v);
    }
    // Concrete key on an Opaque receiver: numeric indexing on a typed
    // iterable (`NodeList[0]`, `HTMLCollection[0]`, `FileList[0]`)
    // yields `iteratesType`; named property access (`document["cookie"]`,
    // `window["eval"]`, `el.dataset["token"]`) routes through
    // propLookupForVariant identically to dotted access.
    const forInKeyProvesOwnOnJson = (keyStr) => {
      if (!obj.jsonDecoded || obj.domCell ||
          (ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated))) return false;
      if (obj.typeName && obj.typeName !== 'Object' && obj.typeName !== 'Array') return false;
      const candProtos = obj.typeName === 'Array'
        ? ['builtin:Array.prototype', 'builtin:Object.prototype']
        : (obj.notArray ? ['builtin:Object.prototype'] : ['builtin:Object.prototype', 'builtin:Array.prototype']);
      if (!obj.typeName && !obj.objectOrNull) {
        candProtos.push('builtin:String.prototype', 'builtin:Number.prototype', 'builtin:Boolean.prototype');
      }
      for (let pi = 0; pi < candProtos.length; pi++) {
        const pid = candProtos[pi];
        const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
        if (!pc) continue;
        if (D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
            D.cellMeta(pc, 'hasAccessor') || D.cellMeta(pc, 'any') ||
            D.cellMeta(pc, 'hasDeletedProp')) {
          return false;
        }
        if (pc.protoUnknown || pc.protos) return false;
        if (pid === 'builtin:Object.prototype') {
          if (pc.proto !== undefined && pc.proto !== null) return false;
        } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
          return false;
        }
        if (pc.fields && hasOwn(pc.fields, keyStr) && !(pc.nonEnum && pc.nonEnum.has(keyStr))) return false;
        if (pc.getters && hasOwn(pc.getters, keyStr) && !(pc.nonEnum && pc.nonEnum.has(keyStr))) return false;
        const cw = D.cellMeta(pc, 'computedWrite');
        if (cw && cw.kind !== D.V.BOTTOM) {
          const skipProtoCw = keyStr === '__proto__' && !D.cellMeta(pc, 'definedOwnProto');
          if (!skipProtoCw && cwKeyCouldMatchProp(D.cellMeta(pc, 'computedWriteKey'), keyStr)) {
            return false;
          }
        }
      }
      return true;
    };
    if (exactKStr !== null) {
      const keyStr = exactKStr;
      if (isLiveEmptyDomCollection(state, obj) && /^\d+$/.test(keyStr)) {
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
      if (typeof effDomExactLen === 'number' && /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) >= effDomExactLen) {
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      }
      if (obj.typeName === 'NamedNodeMap' && obj.domCell && /^(?:0|[1-9]\d*)$/.test(keyStr)) {
        const baseCell = obj.domCell.endsWith('.attributes') ? obj.domCell.slice(0, -'.attributes'.length) : null;
        if (baseCell) {
          const staticAttrs = staticDomAttrsForDomCell(ctx, state, baseCell);
          if (staticAttrs) {
            const idx = Number(keyStr);
            if (idx < staticAttrs.length) {
              return D.setReg(state, instr.dest, D.withDomCell(
                D.opaque(obj.assumptionIds || [], 'Attr', loc, obj.labels),
                obj.domCell + '[' + idx + ']'
              ));
            }
            return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
          }
        }
      }
      if (elemType && /^\d+$/.test(keyStr) &&
          !(obj.formula && obj.formula.symName && obj.labels && obj.labels.size > 0 && obj.typeName === 'Array')) {
        let elemVal = attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels));
        if ((obj.typeName === 'NodeList' || obj.typeName === 'HTMLCollection') &&
            typeof obj.domCell === 'string' && obj.domCell.startsWith('celchild:')) {
          elemVal = D.withDomCell(elemVal, stripLiveChildColSuffix(obj.domCell));
          if (obj.domHtml) elemVal = Object.freeze(Object.assign({}, elemVal, { domHtml: obj.domHtml }));
        } else if (obj.typeName === 'NamedNodeMap' && typeof obj.domCell === 'string' &&
            obj.domCell.startsWith('celchild:celdoc:parsed-html:') && obj.domCell.endsWith('.attributes')) {
          elemVal = D.withDomCell(elemVal, obj.domCell + '[*]');
        }
        const inExactDomBounds = typeof effDomExactLen === 'number' &&
          /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) < effDomExactLen;
        if (isWebIdlCollection && !inExactDomBounds && !isWebIdlKeyInBounds(key)) {
          elemVal = D.join(elemVal, D.concrete(undefined, undefined, loc), ctx.typeDB);
        }
        return D.setReg(state, instr.dest, elemVal);
      }
      const recvRefTok = (obj.jsonDecoded && instr && instr.object != null)
        ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
        : null;
      let isOwnKey = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
      if (!isOwnKey && recvRefTok && key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every(kv => kv && kv.forInOf && kv.forInOf.has(recvRefTok)) &&
          forInKeyProvesOwnOnJson(keyStr)) {
        isOwnKey = true;
      }
      if (!isOwnKey && obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated)) &&
          /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) < 4294967295 &&
          instr && instr.object != null && key && key.kind !== D.V.BOTTOM) {
        const sTok = resolveSummaryArrRegToken(ctx, instr.object);
        if (sTok && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTok))) {
          isOwnKey = true;
        }
      }
      const v = propLookupForVariant(ctx, state, obj, {
        object: instr.object, propName: keyStr, dest: instr.dest, isOwnKey,
      }, loc);
      return D.setReg(state, instr.dest, v);
    }
    if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values) && key.values.length > 0) {
      const recvRefTokOneOf = (obj.jsonDecoded && instr && instr.object != null)
        ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
        : null;
      const oneOfOwnKey = !!(recvRefTokOneOf && key.ownKeyOf && key.ownKeyOf.has(recvRefTokOneOf));
      const oneOfForIn = !oneOfOwnKey && !!(recvRefTokOneOf && key.forInOf && key.forInOf.has(recvRefTokOneOf));
      const sTokOneOf = (obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated)) &&
          instr && instr.object != null)
        ? resolveSummaryArrRegToken(ctx, instr.object)
        : null;
      const oneOfInBounds = !!(sTokOneOf && key.inBoundsOf && inBoundsSetMatchesToken(ctx, key.inBoundsOf, sTokOneOf));
      const staticAttrsOneOf = (obj.typeName === 'NamedNodeMap' && obj.domCell && obj.domCell.endsWith('.attributes'))
        ? staticDomAttrsForDomCell(ctx, state, obj.domCell.slice(0, -'.attributes'.length))
        : null;
      const webIdlOneOfInBounds = isWebIdlKeyInBounds(key);
      const collected = [];
      for (const kv of key.values) {
        const keyStr = String(kv);
        const isOwnOneOf = oneOfOwnKey ||
          (oneOfForIn && forInKeyProvesOwnOnJson(keyStr)) ||
          !!(oneOfInBounds && /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) < 4294967295);
        let v;
        if (isLiveEmptyDomCollection(state, obj) && /^\d+$/.test(keyStr)) {
          v = D.concrete(undefined, undefined, loc);
        } else if (typeof effDomExactLen === 'number' && /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) >= effDomExactLen) {
          v = D.concrete(undefined, undefined, loc);
        } else if (staticAttrsOneOf && /^(?:0|[1-9]\d*)$/.test(keyStr)) {
          const idx = Number(keyStr);
          v = idx < staticAttrsOneOf.length
            ? D.withDomCell(
                D.opaque(obj.assumptionIds || [], 'Attr', loc, obj.labels),
                obj.domCell + '[' + idx + ']'
              )
            : D.concrete(undefined, undefined, loc);
        } else if (elemType && /^\d+$/.test(keyStr)) {
          v = attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels));
          const inExactDomBounds = typeof effDomExactLen === 'number' &&
            /^(?:0|[1-9]\d*)$/.test(keyStr) && Number(keyStr) < effDomExactLen;
          if (isWebIdlCollection && !inExactDomBounds && !webIdlOneOfInBounds) {
            v = D.join(v, D.concrete(undefined, undefined, loc), ctx.typeDB);
          }
        } else {
          v = propLookupForVariant(ctx, state, obj, {
            object: instr.object, propName: keyStr, dest: instr.dest, isOwnKey: isOwnOneOf,
          }, loc);
        }
        if (v && v.kind !== D.V.BOTTOM) collected.push(v);
      }
      if (collected.length > 0) return D.setReg(state, instr.dest, D.joinMany(collected, ctx.typeDB));
    }
    if (isLiveEmptyDomCollection(state, obj) && isDefinitelyNumberVal(key)) {
      return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
    }
    if (typeof effDomExactLen === 'number' && key && key.kind === D.V.INTERVAL && key.lo >= effDomExactLen) {
      return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
    }
    // WHATWG DOM §4.9: numeric/Interval indexing (`attrs[i]`) on a static
    // HTML element's unmutated `NamedNodeMap` can only produce its own
    // `Attr` entries in `[lo, hi]` (or `undefined` when out of bounds).
    if (obj.typeName === 'NamedNodeMap' && obj.domCell && obj.domCell.endsWith('.attributes') && isDefinitelyNumberVal(key)) {
      const staticAttrs = staticDomAttrsForDomCell(ctx, state, obj.domCell.slice(0, -'.attributes'.length));
      if (staticAttrs) {
          let lo = 0;
          let hi = staticAttrs.length - 1;
          let mayOob = true;
          if (key.kind === D.V.INTERVAL) {
            lo = Number.isFinite(key.lo) ? Math.max(0, Math.ceil(key.lo)) : 0;
            hi = Number.isFinite(key.hi) ? Math.min(staticAttrs.length - 1, Math.floor(key.hi)) : staticAttrs.length - 1;
            mayOob = !Number.isFinite(key.lo) || !Number.isFinite(key.hi) ||
              key.lo < 0 || key.hi >= staticAttrs.length || key.isInt === false;
          }
          const out = [];
          for (let idx = lo; idx <= hi; idx++) {
            out.push(D.withDomCell(
              D.opaque(obj.assumptionIds || [], 'Attr', loc, obj.labels),
              obj.domCell + '[' + idx + ']'
            ));
          }
          if (mayOob || out.length === 0) out.push(D.concrete(undefined, undefined, loc));
          return D.setReg(state, instr.dest, D.joinMany(out, ctx.typeDB));
      }
    }
    // Pair-iterable Web APIs (`for (const [k, v] of params/fd/headers)`):
    // synthesize a 2-element `[key, val]` array carrying the collection's
    // source labels so array destructuring receives tainted keys & values.
    if (obj.typeName === 'URLSearchParams' || obj.typeName === 'FormData' || obj.typeName === 'Headers') {
      const srcLabel = obj.typeName === 'URLSearchParams' ? 'url'
        : (obj.typeName === 'FormData' ? 'postMessage' : 'network');
      const pairLabels = mergeLabelSets(obj.labels, D.freezeSet([srcLabel]));
      const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
      if (obj.typeName === 'URLSearchParams') {
        const a = ctx.assumptions.raise(
          sourceLabelToReason('url'),
          'iterating URLSearchParams yields attacker-controlled query entries',
          loc,
          { chain: chainIds.length > 0 ? chainIds : undefined }
        );
        chainIds.push(a.id);
        recordSourceDelivery(ctx, 'url', 'location-search', a.id);
      }
      const kVal = D.opaque(chainIds, 'String', loc, pairLabels);
      const vVal = D.opaque(chainIds, 'String', loc, pairLabels);
      const pair = allocArrayFromValues(ctx, state, instr, 'pe', [kVal, vVal], 2, loc);
      return D.setReg(pair.state, instr.dest, pair.ref);
    }
    if (obj.typeName && PRIMITIVE_OPAQUE_TYPES.has(obj.typeName) &&
        !builtinProtoHasOpaqueMeta(state, obj.typeName)) {
      const primRes = primIndexLookup(ctx, state, obj, obj.typeName, key, loc, true);
      if (primRes) return D.setReg(state, instr.dest, primRes);
    }
    // ECMA-262 §20.1.2: standard built-in constructors (`Object`, `Array`,
    // `Function`, `String`, `Number`, `Boolean`, `Date`) have no built-in
    // numeric own or inherited properties; numeric indexing (`Object[i]`)
    // yields `undefined` joined with any user-written numeric/computed writes.
    if (obj.typeName && KNOWN_BUILTIN_CTOR_PROPS[obj.typeName] &&
        obj.typeName !== 'GlobalRegExpCtor' &&
        !(obj.labels && obj.labels.size > 0) &&
        isDefinitelyNumberVal(key) &&
        !builtinProtoHasOpaqueMeta(state, 'Function')) {
      const tdCtor = dbType(ctx.typeDB, obj.typeName);
      const gc = (state.heap && tdCtor && typeof tdCtor.builtinName === 'string')
        ? D.overlayGet(state.heap, 'dom:global:' + tdCtor.builtinName) : null;
      const gcBad = !!(gc && (D.cellMeta(gc, 'hasAccessor') || D.cellMeta(gc, 'any') ||
        D.cellMeta(gc, 'widened') || D.cellMeta(gc, 'opaqueSource') ||
        (gc.getters && Object.keys(gc.getters).length > 0)));
      if (!gcBad) {
        const out = [D.concrete(undefined, undefined, loc)];
        if (gc && gc.fields) {
          for (const pk in gc.fields) {
            if (!numericKeyCouldMatchProp(key, pk)) continue;
            const fv = gc.fields[pk];
            if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
          }
        }
        if (gc) {
          const gCw = D.cellMeta(gc, 'computedWrite');
          if (gCw && gCw.kind !== D.V.BOTTOM) {
            const gCwKey = D.cellMeta(gc, 'computedWriteKey');
            if (cwKeyCouldMatchProp(gCwKey, '0')) out.push(gCw);
          }
        }
        const untrackedVal = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, null);
        if (untrackedVal && untrackedVal.kind !== D.V.BOTTOM) out.push(untrackedVal);
        if (state.heap) {
          pushProtoChainIndexMatches(ctx, state, ctorGlobalProtoStart(gc, out, loc), key, null, out, loc);
        }
        return D.setReg(state, instr.dest, D.joinMany(out, ctx.typeDB));
      }
    }
    // WHATWG HTML §4.10.3 (`HTMLFormElement`) & §4.10.7 (`HTMLSelectElement`):
    // non-concrete numeric indexing (`el[i]`) on an `HTMLElement` (when no
    // custom elements, labels, or unknown own/prototype writes exist) can only
    // produce a form control `HTMLElement` / `HTMLOptionElement`, `undefined`,
    // or an explicitly written own/untracked numeric property — never untyped `O:?`.
    if (obj.typeName && !(obj.labels && obj.labels.size > 0) &&
        isDefinitelyNumberVal(key) &&
        ctx && ctx.closedWorld !== false &&
        (obj.typeName === 'HTMLElement' || obj.typeName === 'HTMLFormElement' ||
         obj.typeName === 'HTMLSelectElement' ||
         D.typeChainIncludes(ctx.typeDB, obj.typeName, 'HTMLElement')) &&
        !(typeof obj.domCell === 'string' && obj.domCell.startsWith('dom:customElement(')) &&
        !builtinProtoHasUnknown(state, obj.typeName, ctx.typeDB)) {
      const domIdxNum = ctx.htmlDomIndex;
      const hasUnloadedExtNum = !!(ctx.externalScripts &&
        ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
      const hasCustomElNum = !!(ctx.events && Array.isArray(ctx.events.registeredCallbacks) &&
        ctx.events.registeredCallbacks.some(cb =>
          cb && cb.handlerContext && typeof cb.handlerContext.event === 'string' &&
          cb.handlerContext.event.startsWith('customElement:')
        ));
      let subProtoTouchedNum = false;
      if (obj.typeName === 'HTMLElement' && ctx.tamper && ctx.tamper.builtinProtoTouched && state && state.heap) {
        subProtoTouchedNum = true;
      }
      if (!hasUnloadedExtNum && !(domIdxNum && domIdxNum.hasUnloadedExternalScripts) &&
          !hasCustomElNum && !subProtoTouchedNum) {
        const ownC = obj.domCell && state && state.heap ? D.overlayGet(state.heap, obj.domCell) : null;
        const ownBad = !!(ownC && (D.cellMeta(ownC, 'hasAccessor') || D.cellMeta(ownC, 'any') ||
          D.cellMeta(ownC, 'widened') || D.cellMeta(ownC, 'opaqueSource') ||
          (ownC.getters && Object.keys(ownC.getters).length > 0)));
        if (!ownBad) {
          const out = [D.concrete(undefined, undefined, loc)];
          let mayBeForm = false;
          let mayBeSelect = false;
          if (obj.typeName === 'HTMLFormElement') {
            mayBeForm = true;
          } else if (obj.typeName === 'HTMLSelectElement') {
            mayBeSelect = true;
          } else if (obj.typeName === 'HTMLElement') {
            if (typeof obj.domSelfTag === 'string') {
              mayBeForm = obj.domSelfTag === 'form';
              mayBeSelect = obj.domSelfTag === 'select';
            } else if (obj.domHtml && obj.domHtml.tags) {
              mayBeForm = obj.domHtml.tags.has('form');
              mayBeSelect = obj.domHtml.tags.has('select');
            } else {
              mayBeForm = true;
              mayBeSelect = true;
            }
          }
          const chainIdsNum = obj.assumptionIds ? obj.assumptionIds.slice() : [];
          if (mayBeForm) out.push(D.opaque(chainIdsNum, 'HTMLElement', loc));
          else if (mayBeSelect) out.push(D.opaque(chainIdsNum, 'HTMLOptionElement', loc));
          if (ownC && ownC.fields) {
            for (const pk in ownC.fields) {
              if (!numericKeyCouldMatchProp(key, pk)) continue;
              const fv = ownC.fields[pk];
              if (fv && fv.kind !== D.V.BOTTOM) out.push(fv);
            }
          }
          if (ownC) {
            const oCw = D.cellMeta(ownC, 'computedWrite');
            if (oCw && oCw.kind !== D.V.BOTTOM) {
              const oCwKey = D.cellMeta(ownC, 'computedWriteKey');
              if (cwKeyCouldMatchProp(oCwKey, '0')) out.push(oCw);
            }
          }
          const uwNum = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, null);
          if (uwNum && uwNum.kind !== D.V.BOTTOM) out.push(uwNum);
          if (obj.typeName !== 'HTMLElement') {
            const uwHtml = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'HTMLElement', key, null);
            if (uwHtml && uwHtml.kind !== D.V.BOTTOM) out.push(uwHtml);
          }
          const uwEl = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'Element', key, null);
          if (uwEl && uwEl.kind !== D.V.BOTTOM) out.push(uwEl);
          const uwNode = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'Node', key, null);
          if (uwNode && uwNode.kind !== D.V.BOTTOM) out.push(uwNode);
          return D.setReg(state, instr.dest, D.joinMany(out, ctx.typeDB));
        }
      }
    }
    // Opaque receiver with non-concrete key: preserve its label set,
    // mint JSON array element `[0]` when iterating a JSON-decoded array
    // (`for (const x of JSON.parse(h))`), and consult `iteratesType`
    // for typed iterables (NodeList, HTMLCollection, FileList).
    if (obj.jsonDecoded && obj.formula && obj.formula.symName &&
        obj.labels && obj.labels.size > 0 &&
        !(ctx && (ctx.opaque.jsonPropMutated || ctx.opaque.jsonPropCallableWritten))) {
      const recvRefTok = (instr && instr.object != null)
        ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
        : null;
      const keyDelFreshF = !!(key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).every(kv => !!(kv && kv.keyFresh)));
      const keyHasSnapF = !!(key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).some(kv => kv && ((kv.ownKeyOf && kv.ownKeyOf.size > 0) || (kv.forInOf && kv.forInOf.size > 0))));
      let isOwnKey = !!(recvRefTok && keyDelFreshF && key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
      if (!isOwnKey && obj.typeName === 'Array' && !obj.domCell &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated)) &&
          instr && instr.object != null && key && key.kind !== D.V.BOTTOM) {
        const sTok = resolveSummaryArrRegToken(ctx, instr.object);
        if (sTok && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTok))) {
          isOwnKey = true;
        }
      }
      const staleKeyAfterDelete = keyHasSnapF && !keyDelFreshF;
      const canUseForInFormulaShortcut = isOwnKey || !keyHasSnapF || (
        keyDelFreshF &&
        protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', true, false) &&
        (obj.notArray || protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', true, false))
      );
      if (!staleKeyAfterDelete && canUseForInFormulaShortcut) {
        let elem = propLookupForVariant(ctx, state, obj, {
          object: instr.object, propName: '0', dest: instr.dest, isOwnKey,
        }, loc);
        if (!isOwnKey && keyHasSnapF && state && state.heap) {
          let extraLabels = null;
          const scanProtoLabels = (pid) => {
            const pc = D.overlayGet(state.heap, pid);
            if (!pc) return;
            if (pc.fields) {
              for (const fk in pc.fields) {
                if (pc.nonEnum && pc.nonEnum.has(fk)) continue;
                const fv = pc.fields[fk];
                if (fv && fv.labels && fv.labels.size > 0) {
                  extraLabels = extraLabels ? D.unionLabels(extraLabels, fv.labels) : fv.labels;
                }
              }
            }
            const anyV = D.cellMeta(pc, 'any');
            if (anyV && anyV.labels && anyV.labels.size > 0) {
              extraLabels = extraLabels ? D.unionLabels(extraLabels, anyV.labels) : anyV.labels;
            }
            const cwV = D.cellMeta(pc, 'computedWrite');
            if (cwV && cwV.labels && cwV.labels.size > 0) {
              extraLabels = extraLabels ? D.unionLabels(extraLabels, cwV.labels) : cwV.labels;
            }
          };
          scanProtoLabels('builtin:Object.prototype');
          if (!obj.notArray) scanProtoLabels('builtin:Array.prototype');
          if (extraLabels && extraLabels.size > 0) {
            elem = D.withLabels(elem, elem.labels ? D.unionLabels(elem.labels, extraLabels) : extraLabels);
          }
        }
        return D.setReg(state, instr.dest, elem);
      }
    }
    if (obj.elemTypes && obj.typeName === 'Array' && !elemType &&
        !(ctx && ctx.opaque.metaMutated) && key && key.kind !== D.V.BOTTOM &&
        (key.kind === D.V.INTERVAL || (key.kind === D.V.OPAQUE && key.typeName === 'Number'))) {
      const parts = obj.elemTypes.split('|');
      const nextJdE = nextJsonDepthForRead(ctx, state, obj, false);
      const outVars = [];
      for (let pi = 0; pi < parts.length; pi++) {
        let v = D.opaque(obj.assumptionIds, parts[pi], loc, obj.labels);
        if (obj.jsonDecoded && !(ctx && ctx.opaque.jsonPropMutated)) {
          v = Object.freeze(Object.assign({}, v, nextJdE !== null ? { jsonDecoded: true, jsonDepth: nextJdE } : { jsonDecoded: true }));
        } else if ((obj.jsonDecoded || obj.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
          v = Object.freeze(Object.assign({}, v, { jsonOrProto: true }));
        }
        outVars.push(v);
      }
      return D.setReg(state, instr.dest, outVars.length === 1 ? outVars[0] : D.disjunct(outVars, loc));
    }
    let fallbackVal = attachForInKeySan(D.opaque(obj.assumptionIds, elemType, loc, obj.labels));
    if (isWebIdlCollection && !isWebIdlKeyInBounds(key)) {
      fallbackVal = D.join(fallbackVal, D.concrete(undefined, undefined, loc), ctx.typeDB);
    }
    if (!elemType && !fallbackVal._keySourceSym) {
      const srcSym = (typeof obj._keySourceSym === 'string' && obj._keySourceSym.length > 0)
        ? obj._keySourceSym
        : (obj.formula && obj.formula.symName ? obj.formula.symName : null);
      if (srcSym) fallbackVal = Object.freeze(Object.assign({}, fallbackVal, { _keySourceSym: srcSym }));
    }
    if ((obj.jsonDecoded || obj.jsonOrProto) && !elemType) {
      const recvRefTok = (instr && instr.object != null)
        ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
        : null;
      const candTypesJ = obj.typeName === 'Array'
        ? ['Array']
        : ((obj.typeName === 'Object' || obj.objectOrNull)
          ? (obj.notArray ? ['Object'] : ['Object', 'Array'])
          : (obj.notArray ? ['String', 'Object', 'Number', 'Boolean'] : ['String', 'Array', 'Object', 'Number', 'Boolean']));
      const protoCellEmpty = (pid) => {
        const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
        if (!pc) return true;
        if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
            D.cellMeta(pc, 'computedWrite') || D.cellMeta(pc, 'opaqueSource') ||
            D.cellMeta(pc, 'hasAccessor')) return false;
        if ((pc.getters && Object.keys(pc.getters).length > 0) ||
            (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0)) return false;
        if (pc.fields && Object.keys(pc.fields).length > 0) return false;
        if (pc.protoUnknown || pc.protos) return false;
        if (pid === 'builtin:Object.prototype') {
          if (pc.proto !== undefined && pc.proto !== null) return false;
        } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
          return false;
        }
        return true;
      };
      let allCandProtosEmpty = protoCellEmpty('builtin:Object.prototype');
      for (let ci = 0; allCandProtosEmpty && ci < candTypesJ.length; ci++) {
        if (candTypesJ[ci] !== 'Object' && !protoCellEmpty(builtinProtoId(candTypesJ[ci]))) {
          allCandProtosEmpty = false;
        }
      }
      let allCandProtosPureJson = allCandProtosEmpty;
      if (!allCandProtosPureJson) {
        allCandProtosPureJson = protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', true, false);
        for (let ci = 0; allCandProtosPureJson && ci < candTypesJ.length; ci++) {
          if (candTypesJ[ci] !== 'Object' &&
              !protoCellStaysInJsonClosure(state, builtinProtoId(candTypesJ[ci]), true, false)) {
            allCandProtosPureJson = false;
          }
        }
      }
      const keyDelFresh = !!(key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).every(kv => !!(kv && kv.keyFresh)));
      const keyIsStrictOwnInBounds = !!(obj.jsonDecoded && obj.typeName === 'Array' && !obj.domCell &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arraySparseMutated)) &&
        instr && instr.object != null && key && key.kind !== D.V.BOTTOM && (() => {
          const sTokIdx = resolveSummaryArrRegToken(ctx, instr.object);
          return !!(sTokIdx && D.disjunctVariants(key).every(kv => kv && kv.inBoundsOf && inBoundsSetMatchesToken(ctx, kv.inBoundsOf, sTokIdx)));
        })());
      const keyIsStrictOwnKey = !!(recvRefTok && key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(recvRefTok)));
      const objNonFnJsonOrProto = !!(obj.jsonDecoded ||
        (obj.jsonOrProto && !obj.domCell && obj.typeName !== 'Function' &&
          !(obj.typeNames && obj.typeNames.has('Function')) &&
          !(ctx && ctx.opaque.jsonOrProtoMutated)));
      const keyIsForInRaw = !!(objNonFnJsonOrProto &&
        !(ctx && ctx.opaque.metaMutated) && recvRefTok && key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).every(kv => kv && kv.forInOf && kv.forInOf.has(recvRefTok)));
      const keyIsNumRaw = !!(objNonFnJsonOrProto && !(ctx && ctx.opaque.metaMutated) &&
        key && key.kind !== D.V.BOTTOM &&
        D.disjunctVariants(key).every(kv => kv && (
          kv.kind === D.V.INTERVAL ||
          (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') ||
          (kv.kind === D.V.CONCRETE && typeof kv.value === 'number')
        )));
      const keyIsForInJsonClean = keyIsForInRaw && allCandProtosEmpty;
      const keyIsForInPureJson = keyIsForInRaw && allCandProtosPureJson;
      const keyIsNumJsonClean = keyIsNumRaw && allCandProtosEmpty;
      const keyNotDeleted = keyDelFresh || !(ctx && ctx.opaque.jsonPropDeleted);
      const keyIsFreshOwnOrNum = !!(
        keyIsStrictOwnInBounds ||
        (keyIsStrictOwnKey && keyNotDeleted) ||
        (keyIsForInJsonClean && keyNotDeleted) ||
        (keyIsNumJsonClean && !(ctx && ctx.opaque.jsonPropDeleted))
      );
      const keyOwnOrNumShape = !!(objNonFnJsonOrProto && !(ctx && ctx.opaque.metaMutated) &&
        key && key.kind !== D.V.BOTTOM && keyIsFreshOwnOrNum);
      const noJsonPropMut = !(ctx && ctx.opaque.jsonPropMutated);
      const keyIsOwnOrNum = noJsonPropMut && !!(obj.jsonDecoded && !(ctx && ctx.opaque.metaMutated) && (
        keyIsStrictOwnInBounds ||
        (keyIsStrictOwnKey && keyNotDeleted) ||
        (keyIsForInPureJson && keyNotDeleted) ||
        (keyIsNumJsonClean && !(ctx && ctx.opaque.jsonPropDeleted))
      ));
      if (keyIsOwnOrNum) {
        const strictOwnDepth = keyIsFreshOwnOrNum;
        const nextJdK = nextJsonDepthForRead(ctx, state, obj, strictOwnDepth);
        fallbackVal = Object.freeze(Object.assign({}, fallbackVal, nextJdK !== null ? { jsonDecoded: true, jsonDepth: nextJdK } : { jsonDecoded: true }));
        if (!allCandProtosEmpty && keyIsForInPureJson && !keyIsStrictOwnKey && state && state.heap) {
          let extraLabels = null;
          const scanProtoLabels = (pid) => {
            const pc = D.overlayGet(state.heap, pid);
            if (!pc) return;
            if (pc.fields) {
              for (const fk in pc.fields) {
                if (pc.nonEnum && pc.nonEnum.has(fk)) continue;
                const fv = pc.fields[fk];
                if (fv && fv.labels && fv.labels.size > 0) {
                  extraLabels = extraLabels ? D.unionLabels(extraLabels, fv.labels) : fv.labels;
                }
              }
            }
            const anyV = D.cellMeta(pc, 'any');
            if (anyV && anyV.labels && anyV.labels.size > 0) {
              extraLabels = extraLabels ? D.unionLabels(extraLabels, anyV.labels) : anyV.labels;
            }
            const cwV = D.cellMeta(pc, 'computedWrite');
            if (cwV && cwV.labels && cwV.labels.size > 0) {
              extraLabels = extraLabels ? D.unionLabels(extraLabels, cwV.labels) : cwV.labels;
            }
          };
          scanProtoLabels('builtin:Object.prototype');
          for (let ci = 0; ci < candTypesJ.length; ci++) {
            if (candTypesJ[ci] !== 'Object') scanProtoLabels(builtinProtoId(candTypesJ[ci]));
          }
          if (extraLabels && extraLabels.size > 0) {
            fallbackVal = D.withLabels(fallbackVal, fallbackVal.labels ? D.unionLabels(fallbackVal.labels, extraLabels) : extraLabels);
          }
        }
      } else if ((keyOwnOrNumShape || (keyIsForInPureJson && keyDelFresh)) &&
          !(ctx && ctx.opaque.jsonOrProtoMutated)) {
        const objNotFnForNsp = !!(
          obj.typeName === 'Object' || obj.typeName === 'Array' ||
          (obj.typeNames && obj.typeNames.size > 0 &&
            !obj.typeNames.has('Function') &&
            !obj.typeNames.has('GlobalObjectCtor') && !obj.typeNames.has('GlobalArrayCtor') &&
            !obj.typeNames.has('GlobalFunctionCtor') && !obj.typeNames.has('GlobalStringCtor') &&
            !obj.typeNames.has('GlobalNumber') && !obj.typeNames.has('GlobalBoolean'))
        );
        const objPureObjOrArr = !!(
          (obj.typeName === 'Object' || obj.typeName === 'Array') &&
          !(obj.typeNames && obj.typeNames.size > 1)
        );
        const markNspOwn = !!(
          (obj.jsonDecoded || (obj.noStringProto && objNotFnForNsp)) &&
          (objPureObjOrArr || !keyCouldBeSpecial(key, '__proto__', '!__proto__')) &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoExoticWritten)) &&
          protoCellHasNoExoticStringProto(state, 'builtin:Object.prototype') &&
          protoCellHasNoExoticStringProto(state, 'builtin:Array.prototype') &&
          (objPureObjOrArr && obj.jsonDecoded ? true : (
            protoCellHasNoExoticStringProto(state, 'builtin:Boolean.prototype') &&
            protoCellHasNoExoticStringProto(state, 'builtin:Number.prototype') &&
            (objPureObjOrArr ? true : protoCellHasNoExoticStringProto(state, 'builtin:String.prototype'))
          ))
        );
        fallbackVal = Object.freeze(Object.assign({}, fallbackVal, markNspOwn ? { jsonOrProto: true, noStringProto: true } : { jsonOrProto: true }));
        const objNonFnJp = !!(obj.jsonDecoded ||
          (obj.jsonOrProto && !obj.domCell &&
            (obj.typeName === 'Object' || obj.typeName === 'Array' || obj.objectOrNull || objNotFnForNsp)));
        if (objNonFnJp && !(ctx && ctx.opaque.metaMutated) &&
            (keyIsFreshOwnOrNum || (keyIsForInPureJson && keyDelFresh)) &&
            !fallbackVal.typeName && !(fallbackVal.typeNames && fallbackVal.typeNames.size > 0)) {
          if (!jsonPropCallableMayMatchKey(ctx, key, cwKeyCouldMatchProp)) {
            fallbackVal = D.withTypeNames(fallbackVal, NON_CALLABLE_JSON_OR_PROTO_TYPES);
          } else {
            fallbackVal = narrowJsonOrProtoCallableVal(ctx, fallbackVal, loc, builtinCtorValue, jsonPropCallableKindsMask(ctx), true);
          }
        }
      } else {
        // ECMA-262 §25.5.1 + §10.1.8: for a clean JSON-decoded receiver with
        // a non-Symbol key and prototype cells without opaque/accessor/custom
        // chain mutations, every possible read result is either an own JSON
        // value (`jsonDecoded` with strict +1 `jsonDepth`), `undefined`, an
        // inherited prototype method (`Function`), `length` (`Number`), a
        // candidate built-in constructor (`constructor`), a candidate built-in
        // prototype (`__proto__`), OR an ordinary data write inherited from a
        // candidate built-in prototype cell (`fields`/`any`/`computedWrite`,
        // tagged with prototype-pollution provenance). Keeping own JSON values
        // separate from inherited prototype writes preserves `jsonDecoded` and
        // `jsonDepth` even after `Object.prototype` receives ordinary writes.
        const isNonSymPrimTypeName = (tn) =>
          tn === 'String' || tn === 'string' ||
          tn === 'Number' || tn === 'number' ||
          tn === 'Boolean' || tn === 'boolean' ||
          tn === 'BigInt' || tn === 'bigint';
        const keyNoSym = !!(key && key.kind !== D.V.BOTTOM && !key.freshExpando &&
          D.disjunctVariants(key).every((kv) => {
            if (!kv || kv.kind === D.V.BOTTOM) return true;
            if (kv.kind === D.V.CONCRETE) return typeof kv.value !== 'symbol';
            if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => typeof x !== 'symbol');
            if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
            if (kv.kind === D.V.OPAQUE) {
              if (kv.jsonDecoded || (kv.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) return true;
              if (kv.typeNames && kv.typeNames.size > 0) {
                for (const tn of kv.typeNames) if (!isNonSymPrimTypeName(tn)) return false;
                return true;
              }
              return isNonSymPrimTypeName(kv.typeName);
            }
            return false;
          }));
        if (obj.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
            (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array') &&
            keyNoSym && !obj.domCell) {
          const candTypes = candTypesJ;
          const protoSafeForSeparated = (pid) => {
            const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
            if (!pc) return true;
            if (D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
                D.cellMeta(pc, 'hasAccessor')) return false;
            if ((pc.getters && Object.keys(pc.getters).length > 0) ||
                (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0)) return false;
            if (pc.protoUnknown || pc.protos) return false;
            if (pid === 'builtin:Object.prototype') {
              if (pc.proto !== undefined && pc.proto !== null) return false;
            } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
              return false;
            }
            return true;
          };
          let allProtosSafe = protoSafeForSeparated('builtin:Object.prototype');
          for (let ci = 0; allProtosSafe && ci < candTypes.length; ci++) {
            if (candTypes[ci] !== 'Object' && !protoSafeForSeparated(builtinProtoId(candTypes[ci]))) {
              allProtosSafe = false;
            }
          }
          if (allProtosSafe) {
            const readPatJ = strPatternOfKey(key);
            const nextJdClean = nextJsonDepthForRead(ctx, state, obj, true);
            const outJ = [
              Object.freeze(Object.assign({}, fallbackVal, nextJdClean !== null ? { jsonDecoded: true, jsonDepth: nextJdClean } : { jsonDecoded: true })),
            ];
            const keyIsForInLive = keyIsForInRaw && keyNotDeleted;
            const keyIsPrimJ = D.disjunctVariants(key).every((kv) => {
              if (!kv || kv.kind === D.V.BOTTOM) return true;
              if (kv.kind === D.V.CONCRETE) return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
              if (kv.kind === D.V.ONE_OF) return Array.isArray(kv.values) && kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
              if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
              if (kv.kind === D.V.OPAQUE) {
                if (kv.typeNames && kv.typeNames.size > 0) {
                  for (const tn of kv.typeNames) if (!isNonSymPrimTypeName(tn)) return false;
                  return true;
                }
                return isNonSymPrimTypeName(kv.typeName);
              }
              return false;
            });
            if (!keyIsForInLive) {
              outJ.push(D.concrete(undefined, undefined, loc));
              const keyIsNumericOrArrIdx = isDefinitelyNumberVal(key) || (
                key && key.kind !== D.V.BOTTOM &&
                D.disjunctVariants(key).every(kv => !kv || kv.kind === D.V.BOTTOM ||
                  kv.kind === D.V.INTERVAL ||
                  (kv.kind === D.V.OPAQUE && (kv.typeName === 'Number' ||
                    (kv.sanitizedFor && (kv.sanitizedFor.has('arr-idx') || kv.sanitizedFor.has('num'))))))
              );
              if (!keyIsNumericOrArrIdx) {
                outJ.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
              }
              if ((!readPatJ || strPatternMatches(readPatJ, 'length')) &&
                  numericKeyCouldMatchProp(key, 'length') &&
                  (!obj.notArray || !obj.typeName)) {
                outJ.push(D.interval(0, Infinity, loc, undefined, true));
              }
              if (keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                  (!readPatJ || strPatternMatches(readPatJ, 'constructor')) &&
                  numericKeyCouldMatchProp(key, 'constructor')) {
                const cCoerced = keyMatchesSpecialOnlyCoerced(key, 'constructor', '!constructor', obj);
                const cTag = [cCoerced ? 'constructor:coerced' : 'constructor'];
                for (let ci = 0; ci < candTypes.length; ci++) {
                  const cv = builtinCtorValue(ctx, candTypes[ci], loc);
                  if (cv) {
                    const tagged = D.withProtoPath(cv, cTag);
                    outJ.push(keyIsPrimJ ? Object.freeze(Object.assign({}, tagged, { implicitProtoKey: 'constructor' })) : tagged);
                  }
                }
              }
              if (keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
                  (!readPatJ || strPatternMatches(readPatJ, '__proto__')) &&
                  numericKeyCouldMatchProp(key, '__proto__')) {
                const pCoerced = keyMatchesSpecialOnlyCoerced(key, '__proto__', '!__proto__', obj);
                const pTag = [pCoerced ? '__proto__:coerced' : '__proto__'];
                for (let ci = 0; ci < candTypes.length; ci++) {
                  const pr = D.withProtoPath(D.objectRef(builtinProtoId(candTypes[ci]), candTypes[ci], loc), pTag);
                  outJ.push(keyIsPrimJ ? Object.freeze(Object.assign({}, pr, { implicitProtoKey: '__proto__' })) : pr);
                }
              }
            }
            const collectProtoCellJ = (pid, enumOnly) => {
              const pc = state.heap ? D.overlayGet(state.heap, pid) : null;
              if (!pc) return;
              if (pc.fields) {
                for (const pk in pc.fields) {
                  if (enumOnly && pc.nonEnum && pc.nonEnum.has(pk)) continue;
                  if (readPatJ && !strPatternMatches(readPatJ, pk)) continue;
                  if (!numericKeyCouldMatchProp(key, pk)) continue;
                  if (pk === '__proto__' && !keyCouldBeSpecial(key, '__proto__', '!__proto__')) continue;
                  if (pk === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) continue;
                  if (pk === 'prototype' && !keyCouldBeSpecial(key, 'prototype', '!prototype')) continue;
                  const fv = pc.fields[pk];
                  if (fv && fv.kind !== D.V.BOTTOM) {
                    let tv = tagProtoPollutionRead(ctx, fv, pid, pk, loc);
                    if (keyIsPrimJ) tv = tagSpecialFieldImplicitKey(tv, pk, loc, ctx.typeDB);
                    outJ.push(tv);
                  }
                }
              }
              const anyV = D.cellMeta(pc, 'any');
              if (anyV && anyV.kind !== D.V.BOTTOM) {
                outJ.push(tagProtoPollutionRead(ctx, anyV, pid, '*', loc));
              }
              const cw = D.cellMeta(pc, 'computedWrite');
              if (cw && cw.kind !== D.V.BOTTOM) {
                const cwKey = D.cellMeta(pc, 'computedWriteKey');
                const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
                if (!keyDisjointFromPattern(key, readPatJ, cwPat)) {
                  const effCwJ = narrowComputedWriteForKey(pc, cw, key, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
                  if (effCwJ) outJ.push(tagProtoPollutionRead(ctx, effCwJ, pid, '*', loc));
                }
              }
            };
            collectProtoCellJ('builtin:Object.prototype', keyIsForInLive);
            for (let ci = 0; ci < candTypes.length; ci++) {
              if (candTypes[ci] !== 'Object') {
                collectProtoCellJ(builtinProtoId(candTypes[ci]), keyIsForInLive);
              }
            }
            const untrackedJ = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, readPatJ, true);
            if (untrackedJ && untrackedJ.kind !== D.V.BOTTOM) outJ.push(untrackedJ);
            return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, outJ));
          }
        }
        if (!(ctx && ctx.opaque.jsonOrProtoMutated) &&
            (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array' || obj.typeName === 'Function') &&
            key && key.kind !== D.V.BOTTOM &&
            !D.disjunctVariants(key).some(kv => kv && kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') &&
            protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
            protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
            protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
            (obj.typeName ? true : (
              protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)))) {
          const objNotFnForNsp2 = !!(
            obj.typeName === 'Object' || obj.typeName === 'Array' ||
            (obj.typeNames && obj.typeNames.size > 0 &&
              !obj.typeNames.has('Function') &&
              !obj.typeNames.has('GlobalObjectCtor') && !obj.typeNames.has('GlobalArrayCtor') &&
              !obj.typeNames.has('GlobalFunctionCtor') && !obj.typeNames.has('GlobalStringCtor') &&
              !obj.typeNames.has('GlobalNumber') && !obj.typeNames.has('GlobalBoolean'))
          );
          const objPureObjOrArr2 = !!(
            (obj.typeName === 'Object' || obj.typeName === 'Array') &&
            !(obj.typeNames && obj.typeNames.size > 1)
          );
          const markNsp = !!(
            (obj.jsonDecoded || (obj.noStringProto && objNotFnForNsp2)) &&
            (objPureObjOrArr2 || !keyCouldBeSpecial(key, '__proto__', '!__proto__')) &&
            !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoExoticWritten)) &&
            protoCellHasNoExoticStringProto(state, 'builtin:Object.prototype') &&
            protoCellHasNoExoticStringProto(state, 'builtin:Array.prototype') &&
            (objPureObjOrArr2 && obj.jsonDecoded ? true : (
              protoCellHasNoExoticStringProto(state, 'builtin:Boolean.prototype') &&
              protoCellHasNoExoticStringProto(state, 'builtin:Number.prototype') &&
              (objPureObjOrArr2 ? true : protoCellHasNoExoticStringProto(state, 'builtin:String.prototype'))
            ))
          );
          fallbackVal = Object.freeze(Object.assign({}, fallbackVal, markNsp ? { jsonOrProto: true, noStringProto: true } : { jsonOrProto: true }));
          const objNonFnFallback = !!(obj.jsonDecoded || (obj.jsonOrProto && !obj.domCell && objNotFnForNsp2));
          const readPatIdx = strPatternOfKey(key);
          const protoCellHasNoCallableIdx = (pid, enumOnly) => {
            const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
            if (!pc) return true;
            if ((pc.getters && Object.keys(pc.getters).length > 0) ||
                D.cellMeta(pc, 'hasAccessor') || D.cellMeta(pc, 'any') ||
                D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
                pc.protoUnknown) {
              return false;
            }
            if (D.cellProtos(pc).some(p => p !== null && !(pid !== 'builtin:Object.prototype' && p === 'builtin:Object.prototype'))) {
              return false;
            }
            if (pc.fields) {
              for (const fk in pc.fields) {
                if (enumOnly && pc.nonEnum && pc.nonEnum.has(fk)) continue;
                if (readPatIdx && !strPatternMatches(readPatIdx, fk)) continue;
                if (!numericKeyCouldMatchProp(key, fk)) continue;
                if (fk === '__proto__' && !keyCouldBeSpecial(key, '__proto__', '!__proto__')) continue;
                if (fk === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) continue;
                if (fk === 'prototype' && !keyCouldBeSpecial(key, 'prototype', '!prototype')) continue;
                if (valueMayBeCallable(state, pc.fields[fk])) return false;
              }
            }
            if (D.cellMeta(pc, 'computedWrite')) {
              if (!D.cellMeta(pc, 'cwCallableTracked')) return false;
              const cwCk = D.cellMeta(pc, 'cwCallableKey');
              if (cwCk && cwCk.kind !== D.V.BOTTOM) {
                const cwVars = D.disjunctVariants(cwCk);
                for (let ci = 0; ci < cwVars.length; ci++) {
                  const cv = cwVars[ci];
                  if (!cv || cv.kind === D.V.BOTTOM) continue;
                  if (cv.kind === D.V.CONCRETE && (cv.value === null || (typeof cv.value !== 'object' && typeof cv.value !== 'function' && typeof cv.value !== 'symbol'))) {
                    const sk = String(cv.value);
                    if (enumOnly && pc.nonEnum && pc.nonEnum.has(sk)) continue;
                    if (readPatIdx && !strPatternMatches(readPatIdx, sk)) continue;
                    if (!numericKeyCouldMatchProp(key, sk)) continue;
                    if (sk === '__proto__' && !keyCouldBeSpecial(key, '__proto__', '!__proto__')) continue;
                    if (sk === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) continue;
                    if (sk === 'prototype' && !keyCouldBeSpecial(key, 'prototype', '!prototype')) continue;
                    if (cwKeyCouldMatchProp(key, sk)) return false;
                    continue;
                  }
                  if (cv.kind === D.V.ONE_OF && Array.isArray(cv.values) && cv.values.length > 0 &&
                      cv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function' && typeof x !== 'symbol'))) {
                    for (let oi = 0; oi < cv.values.length; oi++) {
                      const sk = String(cv.values[oi]);
                      if (enumOnly && pc.nonEnum && pc.nonEnum.has(sk)) continue;
                      if (readPatIdx && !strPatternMatches(readPatIdx, sk)) continue;
                      if (!numericKeyCouldMatchProp(key, sk)) continue;
                      if (sk === '__proto__' && !keyCouldBeSpecial(key, '__proto__', '!__proto__')) continue;
                      if (sk === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) continue;
                      if (sk === 'prototype' && !keyCouldBeSpecial(key, 'prototype', '!prototype')) continue;
                      if (cwKeyCouldMatchProp(key, sk)) return false;
                    }
                    continue;
                  }
                  return false;
                }
              }
            }
            return true;
          };
          const isForInFallback = !!(keyIsForInRaw && keyNotDeleted);
          const noProtoMethodMatch = isForInFallback || keyIsNumRaw;
          if (objNonFnFallback && !(ctx && ctx.opaque.metaMutated) &&
              !fallbackVal.typeName && !(fallbackVal.typeNames && fallbackVal.typeNames.size > 0) &&
              protoCellHasNoCallableIdx('builtin:Object.prototype', isForInFallback) &&
              protoCellHasNoCallableIdx('builtin:Array.prototype', isForInFallback) &&
              protoCellHasNoCallableIdx('builtin:String.prototype', isForInFallback) &&
              protoCellHasNoCallableIdx('builtin:Number.prototype', isForInFallback) &&
              protoCellHasNoCallableIdx('builtin:Boolean.prototype', isForInFallback)) {
            const ownCallableMask = jsonPropCallableMayMatchKey(ctx, key, cwKeyCouldMatchProp)
              ? jsonPropCallableKindsMask(ctx)
              : 0;
            if (noProtoMethodMatch) {
              fallbackVal = narrowJsonOrProtoCallableVal(ctx, fallbackVal, loc, builtinCtorValue, ownCallableMask, true);
            } else if (!keyCouldBeSpecial(key, 'constructor', '!constructor') &&
                !keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
              fallbackVal = narrowJsonOrProtoCallableVal(ctx, fallbackVal, loc, builtinCtorValue, ownCallableMask | JSON_CALLABLE_KIND.Method);
            }
          }
        }
      }
    }
    // ECMA-262 §20.1.2 / §23.1.2 / §20.2.2: closed standard built-in
    // constructors (`Object`, `Array`, `Function`, `String`, `Number`,
    // `Boolean`) have own static methods (`Function`), `name` (`string`),
    // `length` (`number`), `prototype` (`builtin:<Inst>.prototype`),
    // `Number` numeric constants, inherited `Function.prototype` /
    // `Object.prototype` members, and any user writes on `dom:global:<Name>`
    // or the prototype chain — never an untyped arbitrary object.
    const CLOSED_CTOR_META = {
      GlobalObjectCtor:   { name: 'Object',   inst: 'Object',   numConsts: false },
      GlobalArrayCtor:    { name: 'Array',    inst: 'Array',    numConsts: false },
      GlobalFunctionCtor: { name: 'Function', inst: 'Function', numConsts: false },
      GlobalStringCtor:   { name: 'String',   inst: 'String',   numConsts: false },
      GlobalNumber:       { name: 'Number',   inst: 'Number',   numConsts: true  },
      GlobalBoolean:      { name: 'Boolean',  inst: 'Boolean',  numConsts: false },
    };
    if (obj.typeName && hasOwn(CLOSED_CTOR_META, obj.typeName) && !elemType) {
      const cm = CLOSED_CTOR_META[obj.typeName];
      const gc = state.heap ? D.overlayGet(state.heap, 'dom:global:' + cm.name) : null;
      const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
      const opc = state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
      const cellHasOpaqueAccess = (c) => !!(c && (
        D.cellMeta(c, 'hasAccessor') || D.cellMeta(c, 'opaqueSource') ||
        (c.getters && Object.keys(c.getters).length > 0) ||
        (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)
      ));
      if (!cellHasOpaqueAccess(gc) && !cellHasOpaqueAccess(fpc) && !cellHasOpaqueAccess(opc)) {
        const readPatC = strPatternOfKey(key);
        const keyCouldBeSym = indexKeyCouldBeSymbol(ctx, state, key);
        const ctorRecvRefTok = (instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        const ctorKeyVars = (key && key.kind !== D.V.BOTTOM) ? D.disjunctVariants(key) : [];
        const ctorHasDeleted = !!((gc && D.cellMeta(gc, 'hasDeletedProp')) ||
          (fpc && D.cellMeta(fpc, 'hasDeletedProp')) ||
          (opc && D.cellMeta(opc, 'hasDeletedProp')));
        const ctorIsOwnKey = !ctorHasDeleted && !(ctx && ctx.opaque.metaMutated) &&
          !!ctorRecvRefTok && ctorKeyVars.length > 0 &&
          ctorKeyVars.every((kv) => !!(kv && kv.ownKeyOf && kv.ownKeyOf.has(ctorRecvRefTok)));
        const ctorIsEnumKey = !ctorHasDeleted && !(ctx && ctx.opaque.metaMutated) &&
          !!ctorRecvRefTok && ctorKeyVars.length > 0 &&
          ctorKeyVars.every((kv) => !!(kv && kv.forInOf && kv.forInOf.has(ctorRecvRefTok)));
        const ctorCellHasDynOrFields = (c) => !!(c && (
          D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
          c.protoUnknown || (c.fields && Object.keys(c.fields).length > 0)
        ));
        const skipNonEnumBuiltins = ctorIsEnumKey &&
          !ctorCellHasDynOrFields(gc) && !ctorCellHasDynOrFields(fpc) && !ctorCellHasDynOrFields(opc);
        const out = [D.concrete(undefined, undefined, loc)];
        if (!skipNonEnumBuiltins) {
          out.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc), { jsonOrProto: true })));
          if (cm.inst === 'Array' && keyCouldBeSym) {
            out.push(D.opaque(obj.assumptionIds || [], 'GlobalArrayCtor', loc));
          }
          if ((!readPatC || strPatternMatches(readPatC, 'name')) && numericKeyCouldMatchProp(key, 'name')) {
            out.push(D.concrete(cm.name, 'string', loc));
          }
          if (cm.numConsts) {
            out.push(D.opaque(obj.assumptionIds || [], 'Number', loc));
          } else if ((!readPatC || strPatternMatches(readPatC, 'length')) && numericKeyCouldMatchProp(key, 'length')) {
            out.push(D.concrete(1, 'number', loc));
          }
        }
        const keyIsPrimCtor = !!(key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every((kv) => {
            if (!kv || kv.kind === D.V.BOTTOM) return true;
            if (kv.kind === D.V.CONCRETE) {
              return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
            }
            if (kv.kind === D.V.ONE_OF) {
              return Array.isArray(kv.values) &&
                kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
            }
            if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
            if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
                kv.typeName === 'Number' || kv.typeName === 'number' ||
                kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
                kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
                kv.typeName === 'BigInt' || kv.typeName === 'bigint')) return true;
            return false;
          }));
        const keyMatchesOnlyCoercedCtor = (propName, guardFact) => {
          if (!key || key.kind === D.V.BOTTOM) return false;
          const strExcl = '!str:' + propName;
          const kvs = D.disjunctVariants(key);
          let matched = false;
          for (let ki = 0; ki < kvs.length; ki++) {
            const kv = kvs[ki];
            if (!keyCouldBeSpecial(kv, propName, guardFact)) continue;
            matched = true;
            const exclDirect = !!(
              (kv.sanitizedFor && kv.sanitizedFor.has(strExcl)) ||
              kv.kind === D.V.OBJECT ||
              (kv.kind === D.V.OPAQUE && kv.typeName && kv.typeName !== 'String' && kv.typeName !== 'string')
            );
            if (!exclDirect) return false;
          }
          return matched;
        };
        // ECMA-262 §§20.1.2.15, 20.2.2, 23.1.2.5, 22.1.2, 21.1.2, 20.3.2:
        // `prototype` on standard built-in constructors is non-enumerable
        // and non-configurable, so enumerable key iteration (`Object.keys` /
        // `for..in` on the constructor) can never produce `'prototype'`.
        if (!ctorIsEnumKey && keyCouldBeSpecial(key, 'prototype', '!prototype') &&
            (!readPatC || strPatternMatches(readPatC, 'prototype'))) {
          const objCtorCoerced = !!(obj._protoPath && obj._protoPath.length > 0 &&
            obj._protoPath.every(p => typeof p === 'string' && p.endsWith(':coerced')));
          const propCoerced = objCtorCoerced || keyMatchesOnlyCoercedCtor('prototype', '!prototype');
          const protoPathTag = [propCoerced ? 'constructor.prototype:coerced' : 'constructor.prototype'];
          const protoRef = D.withProtoPath(D.objectRef(builtinProtoId(cm.inst), cm.inst, loc), protoPathTag);
          out.push(keyIsPrimCtor
            ? Object.freeze(Object.assign({}, protoRef, { implicitProtoKey: 'prototype' }))
            : protoRef);
        }
        const cellHasEnumProtoKey = (c) => !!(c && (
          c.protoUnknown || D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'any') ||
          (c.fields && hasOwn(c.fields, '__proto__') && !(c.nonEnum && c.nonEnum.has('__proto__')))
        ));
        const skipInheritedProtoCtor = ctorIsOwnKey ||
          (ctorIsEnumKey && !cellHasEnumProtoKey(gc) && !cellHasEnumProtoKey(fpc) && !cellHasEnumProtoKey(opc));
        if (!skipInheritedProtoCtor && keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
            (!readPatC || strPatternMatches(readPatC, '__proto__'))) {
          const protoCoerced = keyMatchesOnlyCoercedCtor('__proto__', '!__proto__');
          // Annex B `__proto__` getter = [[GetPrototypeOf]] of the constructor.
          const gcProtos = ctorGlobalProtoStart(gc, out, loc);
          for (let gpi = 0; gpi < gcProtos.length; gpi++) {
            const gp = gcProtos[gpi];
            if (gp === null) { out.push(D.concrete(null, 'null', loc)); continue; }
            if (typeof gp !== 'string') continue;
            const fnProtoRef = D.withProtoPath(D.objectRef(gp, protoRefTypeName(state, gp), loc), [protoCoerced ? '__proto__:coerced' : '__proto__']);
            out.push(keyIsPrimCtor
              ? Object.freeze(Object.assign({}, fnProtoRef, { implicitProtoKey: '__proto__' }))
              : fnProtoRef);
          }
        }
        const collectCellMatches = (c, protoIdForTag) => {
          if (!c) return;
          if (c.fields) {
            const fnProtoHasCtor = !(fpc && ((fpc.deleted && fpc.deleted.has('constructor')) || D.cellMeta(fpc, 'hasDeletedProp')));
            for (const pk in c.fields) {
              if (readPatC && !strPatternMatches(readPatC, pk)) continue;
              if (!numericKeyCouldMatchProp(key, pk)) continue;
              if (pk === '__proto__' && !keyCouldBeSpecial(key, '__proto__', '!__proto__')) continue;
              if (pk === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) continue;
              if (pk === 'prototype' && !keyCouldBeSpecial(key, 'prototype', '!prototype')) continue;
              if (protoIdForTag === 'builtin:Object.prototype' && pk === 'constructor' && fnProtoHasCtor) continue;
              const fv = c.fields[pk];
              if (fv && fv.kind !== D.V.BOTTOM) {
                let tv = protoIdForTag ? tagProtoPollutionRead(ctx, fv, protoIdForTag, pk, loc) : fv;
                if (keyIsPrimCtor && (pk === 'constructor' || pk === '__proto__' || pk === 'prototype')) {
                  tv = tagSpecialFieldImplicitKey(tv, pk, loc, ctx.typeDB);
                }
                out.push(tv);
              }
            }
          }
          const anyV = D.cellMeta(c, 'any');
          if (anyV && anyV.kind !== D.V.BOTTOM) {
            out.push(protoIdForTag ? tagProtoPollutionRead(ctx, anyV, protoIdForTag, '*', loc) : anyV);
          }
          const cw = D.cellMeta(c, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM) {
            const cwKey = D.cellMeta(c, 'computedWriteKey');
            const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
            if (!keyDisjointFromPattern(key, readPatC, cwPat)) {
              const effCwC = narrowComputedWriteForKey(c, cw, key, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
              if (effCwC) out.push(protoIdForTag ? tagProtoPollutionRead(ctx, effCwC, protoIdForTag, '*', loc) : effCwC);
            }
          }
          if (keyCouldBeSym) {
            if (c.symbols) {
              for (const sk in c.symbols) {
                const sv = c.symbols[sk];
                if (sv && sv.kind !== D.V.BOTTOM) out.push(sv);
              }
            }
            const anySym = D.cellMeta(c, 'anySymbol');
            if (anySym && anySym.kind !== D.V.BOTTOM) out.push(anySym);
          }
        };
        collectCellMatches(gc, null);
        const ctorChain = ctorIsOwnKey
          ? { ids: [], unknown: false, unbounded: false, opaques: [] }
          : dynamicProtoChainIds(ctx, state, ctorGlobalProtoStart(gc, out, loc, ctx, state, keyCouldBeSym));
        const cDedup = ctx && ctx.step.idxProtoDedup && ctx.step.idxProtoDedup.heap === state.heap &&
          ctx.step.idxProtoDedup.key === key ? ctx.step.idxProtoDedup.seen : null;
        for (let ci = 0; ci < ctorChain.ids.length; ci++) {
          const cid = ctorChain.ids[ci];
          if (cDedup) {
            const dkS = 'C:S:' + cid;
            const dk = keyCouldBeSym ? dkS : ('C:N:' + cid);
            if (cDedup.has(dkS) || (!keyCouldBeSym && cDedup.has(dk))) continue;
            cDedup.add(dk);
          }
          const cc = D.overlayGet(state.heap, cid);
          if (cc && cc.getters && Object.keys(cc.getters).length > 0) out.push(D.opaque([], null, loc));
          collectCellMatches(cc, cid);
        }
        if (ctorChain.unknown) {
          if (ctorChain.unbounded || ctorChain.opaques.length === 0) out.push(D.opaque([], null, loc));
          for (let oi = 0; oi < ctorChain.opaques.length; oi++) {
            out.push(protoOpaqueReadValue(ctx, state, ctorChain.opaques[oi], loc, keyCouldBeSym));
          }
        }
        const untrackedCtor = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, readPatC);
        if (untrackedCtor && untrackedCtor.kind !== D.V.BOTTOM) out.push(untrackedCtor);
        return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, out));
      }
    }
    // ECMA-262 §10.3 / §20.2.4: built-in non-constructor methods (`O:Function:JP`
    // from prototype/static lookups such as `Object.keys`, `Object.prototype.toString`,
    // `Function.prototype.call`) have only own `length` (Number) and `name` (String),
    // `[[Prototype]] === Function.prototype`, plus any user writes recorded on
    // `Function.prototype`, `Object.prototype`, or `dom:__untracked_writes__['Function']`.
    if (obj.jsonOrProto && obj.typeName === 'Function' && !obj.domCell &&
        !(obj.typeNames && obj.typeNames.size > 1) &&
        !(ctx && ctx.opaque.metaMutated) && !elemType) {
      const fpc = state.heap ? D.overlayGet(state.heap, 'builtin:Function.prototype') : null;
      const opc = state.heap ? D.overlayGet(state.heap, 'builtin:Object.prototype') : null;
      const cellHasOpaqueAccessFn = (c) => !!(c && (
        D.cellMeta(c, 'hasAccessor') || D.cellMeta(c, 'opaqueSource') ||
        (c.getters && Object.keys(c.getters).length > 0) ||
        (c.symbolGetters && Object.keys(c.symbolGetters).length > 0)
      ));
      if (!cellHasOpaqueAccessFn(fpc) && !cellHasOpaqueAccessFn(opc)) {
        const readPatF = strPatternOfKey(key);
        const keyCouldBeSymF = indexKeyCouldBeSymbol(ctx, state, key);
        const fnL = obj.labels;
        const fnRecvRefTok = (instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, state, instr.object, false)
          : null;
        const fnKeyVars = (key && key.kind !== D.V.BOTTOM) ? D.disjunctVariants(key) : [];
        const fnHasDeleted = !!(
          (ctx && ctx.opaque.jsonPropDeleted) ||
          (fpc && D.cellMeta(fpc, 'hasDeletedProp')) ||
          (opc && D.cellMeta(opc, 'hasDeletedProp'))
        );
        const fnIsEnumKey = !fnHasDeleted && !(ctx && ctx.opaque.metaMutated) &&
          !!fnRecvRefTok && fnKeyVars.length > 0 &&
          fnKeyVars.every((kv) => !!(kv && kv.keyFresh && kv.forInOf && kv.forInOf.has(fnRecvRefTok)));
        const fnCellHasDynOrFields = (c) => !!(c && (
          D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
          c.protoUnknown || (c.fields && Object.keys(c.fields).length > 0)
        ));
        const skipNonEnumFnBuiltins = fnIsEnumKey &&
          !fnCellHasDynOrFields(fpc) && !fnCellHasDynOrFields(opc);
        const outF = [
          D.concrete(undefined, undefined, loc, fnL),
        ];
        const keyIsPrimFn = !!(key && key.kind !== D.V.BOTTOM &&
          D.disjunctVariants(key).every((kv) => {
            if (!kv || kv.kind === D.V.BOTTOM) return true;
            if (kv.kind === D.V.CONCRETE) {
              return kv.value === null || (typeof kv.value !== 'object' && typeof kv.value !== 'function');
            }
            if (kv.kind === D.V.ONE_OF) {
              return Array.isArray(kv.values) &&
                kv.values.every(x => x === null || (typeof x !== 'object' && typeof x !== 'function'));
            }
            if (kv.kind === D.V.INTERVAL || kv.kind === D.V.STR_PATTERN) return true;
            if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string' ||
                kv.typeName === 'Number' || kv.typeName === 'number' ||
                kv.typeName === 'Boolean' || kv.typeName === 'boolean' ||
                kv.typeName === 'Symbol' || kv.typeName === 'symbol' ||
                kv.typeName === 'BigInt' || kv.typeName === 'bigint')) return true;
            return false;
          }));
        if (!skipNonEnumFnBuiltins) {
          outF.push(Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc, fnL), { jsonOrProto: true })));
          if ((!readPatF || strPatternMatches(readPatF, 'name')) && numericKeyCouldMatchProp(key, 'name')) {
            outF.push(D.opaque(obj.assumptionIds || [], 'String', loc, fnL));
          }
          if ((!readPatF || strPatternMatches(readPatF, 'length')) && numericKeyCouldMatchProp(key, 'length')) {
            outF.push(D.interval(0, Infinity, loc, fnL, true));
          }
          if (keyCouldBeSpecial(key, 'constructor', '!constructor') &&
              (!readPatF || strPatternMatches(readPatF, 'constructor')) &&
              numericKeyCouldMatchProp(key, 'constructor')) {
            const cRef = D.withProtoPath(D.opaque(obj.assumptionIds || [], 'GlobalFunctionCtor', loc, fnL), ['constructor']);
            outF.push(keyIsPrimFn ? Object.freeze(Object.assign({}, cRef, { implicitProtoKey: 'constructor' })) : cRef);
          }
          if (keyCouldBeSpecial(key, '__proto__', '!__proto__') &&
              (!readPatF || strPatternMatches(readPatF, '__proto__')) &&
              numericKeyCouldMatchProp(key, '__proto__')) {
            const pRef = D.withProtoPath(D.objectRef('builtin:Function.prototype', 'Function', loc, fnL), ['__proto__']);
            outF.push(keyIsPrimFn ? Object.freeze(Object.assign({}, pRef, { implicitProtoKey: '__proto__' })) : pRef);
          }
        }
        const collectFnProtoCell = (c, protoIdForTag) => {
          if (!c) return;
          if (c.fields) {
            const fnProtoHasCtorF = !(fpc && ((fpc.deleted && fpc.deleted.has('constructor')) || D.cellMeta(fpc, 'hasDeletedProp')));
            for (const pk in c.fields) {
              if (readPatF && !strPatternMatches(readPatF, pk)) continue;
              if (!numericKeyCouldMatchProp(key, pk)) continue;
              if (pk === '__proto__' && !keyCouldBeSpecial(key, '__proto__', '!__proto__')) continue;
              if (pk === 'constructor' && !keyCouldBeSpecial(key, 'constructor', '!constructor')) continue;
              if (pk === 'prototype' && !keyCouldBeSpecial(key, 'prototype', '!prototype')) continue;
              if (protoIdForTag === 'builtin:Object.prototype' && pk === 'constructor' && fnProtoHasCtorF) continue;
              const fv = c.fields[pk];
              if (fv && fv.kind !== D.V.BOTTOM) {
                let tv = protoIdForTag ? tagProtoPollutionRead(ctx, fv, protoIdForTag, pk, loc) : fv;
                if (keyIsPrimFn && (pk === 'constructor' || pk === '__proto__' || pk === 'prototype')) {
                  tv = tagSpecialFieldImplicitKey(tv, pk, loc, ctx.typeDB);
                }
                outF.push(tv);
              }
            }
          }
          const anyV = D.cellMeta(c, 'any');
          if (anyV && anyV.kind !== D.V.BOTTOM) {
            outF.push(protoIdForTag ? tagProtoPollutionRead(ctx, anyV, protoIdForTag, '*', loc) : anyV);
          }
          const cw = D.cellMeta(c, 'computedWrite');
          if (cw && cw.kind !== D.V.BOTTOM) {
            const cwKey = D.cellMeta(c, 'computedWriteKey');
            const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
            if (!keyDisjointFromPattern(key, readPatF, cwPat)) {
              const effCwF = narrowComputedWriteForKey(c, cw, key, loc, NON_CALLABLE_JSON_OR_PROTO_TYPES);
              if (effCwF) outF.push(protoIdForTag ? tagProtoPollutionRead(ctx, effCwF, protoIdForTag, '*', loc) : effCwF);
            }
          }
          if (keyCouldBeSymF) {
            if (c.symbols) {
              for (const sk in c.symbols) {
                const sv = c.symbols[sk];
                if (sv && sv.kind !== D.V.BOTTOM) outF.push(sv);
              }
            }
            const anySym = D.cellMeta(c, 'anySymbol');
            if (anySym && anySym.kind !== D.V.BOTTOM) outF.push(anySym);
          }
        };
        const fnChain = dynamicProtoChainIds(ctx, state, ['builtin:Function.prototype']);
        for (let ci = 0; ci < fnChain.ids.length; ci++) {
          const cid = fnChain.ids[ci];
          const cc = D.overlayGet(state.heap, cid);
          if (cc && cc.getters && Object.keys(cc.getters).length > 0) outF.push(D.opaque([], null, loc));
          collectFnProtoCell(cc, cid);
        }
        if (fnChain.unknown) {
          if (fnChain.unbounded || fnChain.opaques.length === 0) outF.push(D.opaque([], null, loc));
          for (let oi = 0; oi < fnChain.opaques.length; oi++) {
            outF.push(protoOpaqueReadValue(ctx, state, fnChain.opaques[oi], loc, keyCouldBeSymF));
          }
        }
        const untrackedFn = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'Function', key, readPatF);
        if (untrackedFn && untrackedFn.kind !== D.V.BOTTOM) outF.push(untrackedFn);
        return D.setReg(state, instr.dest, flushDirectIndexOut(ctx, key, outF));
      }
    }
    // Fallback for GlobalObjectCtor when a prototype/global has accessors or `any`.
    // Never tag with `implicitProtoKey: 'prototype'` here: a user-defined getter
    // on `Object` / `Function.prototype` / `Object.prototype` may return
    // `Object.prototype` for non-`'prototype'` keys as well.
    if (obj.typeName === 'GlobalObjectCtor' && keyCouldBeSpecial(key, 'prototype', '!prototype')) {
      const protoPathTag = ['constructor.prototype'];
      const protoRef = D.withProtoPath(D.objectRef('builtin:Object.prototype', 'Object', loc), protoPathTag);
      fallbackVal = D.join(fallbackVal, protoRef, ctx.typeDB);
    }
    // ECMA-262 §10.1.8.1: invoke matching user-defined own getters on
    // built-in constructor global cells (`dom:global:Object`, etc.) so
    // stateful getters returning `Object.prototype` or mutating closures are
    // soundly observed even when `key` excludes `'prototype'`.
    if (obj.typeName && hasOwn(CLOSED_CTOR_META, obj.typeName) && !elemType && state.heap) {
      const gcFallback = D.overlayGet(state.heap, 'dom:global:' + CLOSED_CTOR_META[obj.typeName].name);
      if (gcFallback && gcFallback.getters) {
        const readPatG = strPatternOfKey(key);
        const matchGetters = [];
        for (const gk in gcFallback.getters) {
          if (!hasOwn(gcFallback.getters, gk)) continue;
          if (readPatG && !strPatternMatches(readPatG, gk)) continue;
          if (!numericKeyCouldMatchProp(key, gk)) continue;
          if (!cwKeyCouldMatchProp(key, gk)) continue;
          const gVal = gcFallback.getters[gk];
          if (!gVal || gVal.kind === D.V.BOTTOM) continue;
          const gVars = D.disjunctVariants(gVal);
          for (let gi = 0; gi < gVars.length; gi++) {
            const gv = gVars[gi];
            if (!gv || (gv.kind !== D.V.CLOSURE && !gv.boundCall)) continue;
            matchGetters.push(gv);
          }
        }
        if (matchGetters.length > 0) {
          return (async () => {
            let gAccState = state;
            for (let mi = 0; mi < matchGetters.length; mi++) {
              const r = await invokeAccessor(ctx, state, matchGetters[mi], obj, [], loc);
              if (r && r.state) gAccState = D.joinStates(gAccState, r.state, ctx.typeDB);
              if (r && r.value && r.value.kind !== D.V.BOTTOM) {
                fallbackVal = D.join(fallbackVal, r.value, ctx.typeDB);
              }
            }
            state = gAccState;
            return finishOpaqueIndexTail();
          })();
        }
      }
    }
    return finishOpaqueIndexTail();

    function finishOpaqueIndexTail() {
    const readPat = strPatternOfKey(key);
    const webIdlDomDisjoint = (() => {
      if (!readPat || (!readPat.prefix && !readPat.suffix)) return null;
      if (elemType || (obj.labels && obj.labels.size > 0)) return null;
      if (!ctx || ctx.closedWorld === false) return null;
      const domIdx = ctx.htmlDomIndex;
      if (!domIdx || !domIdx.isHtmlDocument || domIdx.hasUnloadedExternalScripts) return null;
      const db = ctx.typeDB;
      if (!db || !obj.typeName) return null;
      const isDomNodeOrDoc = obj.typeName === 'Node' || obj.typeName === 'Element' ||
        obj.typeName === 'HTMLElement' || obj.typeName === 'Document' ||
        D.typeChainIncludes(db, obj.typeName, 'Node') ||
        D.typeChainIncludes(db, obj.typeName, 'Document');
      if (!isDomNodeOrDoc) return null;
      if (obj.typeName === 'DOMStringMap' || obj.typeName === 'CSSStyleDeclaration' ||
          obj.typeName === 'DOMTokenList' || obj.typeName === 'NamedNodeMap') return null;
      if (builtinProtoHasUnknown(state, obj.typeName) || builtinProtoHasUnknown(state, 'Object')) return null;
      // Reject patterns that could match numeric indices, event handlers, ARIA,
      // or vendor-prefixed properties.
      const pfx = readPat.prefix || '';
      if (pfx.length === 0 || /^\d/.test(pfx)) return null;
      const wildPrefixes = ['on', 'aria', 'webkit', 'moz', 'ms', 'o'];
      for (let wi = 0; wi < wildPrefixes.length; wi++) {
        const wp = wildPrefixes[wi];
        if (wp.startsWith(pfx) || pfx.startsWith(wp)) return null;
      }
      // Cache the union of all WebIDL property/method names declared on Node/Document subtypes.
      let nodeNames = ctx.caches && ctx.caches.nodeWebIdlNames;
      if (!nodeNames && db.types) {
        nodeNames = new Set();
        for (const tn in db.types) {
          if (tn === 'Node' || tn === 'Document' ||
              D.typeChainIncludes(db, tn, 'Node') || D.typeChainIncludes(db, tn, 'Document')) {
            const td = db.types[tn];
            if (td && td.props) for (const p in td.props) nodeNames.add(p);
            if (td && td.methods) for (const m in td.methods) nodeNames.add(m);
          }
        }
        for (const op of D.OBJECT_PROTO_KEYS) nodeNames.add(op);
        if (ctx.caches) ctx.caches.nodeWebIdlNames = nodeNames;
      }
      if (nodeNames) {
        for (const wn of nodeNames) {
          if (strPatternMatches(readPat, wn)) return null;
        }
      }
      const isDocOrGenericNode = obj.typeName === 'Document' || obj.typeName === 'Node' ||
        D.typeChainIncludes(db, obj.typeName, 'Document');
      let mayHaveNamedProps = true;
      if (!isDocOrGenericNode && obj.typeName !== 'HTMLFormElement') {
        if (obj.typeName !== 'Element' && obj.typeName !== 'HTMLElement' &&
            D.typeChainIncludes(db, obj.typeName, 'Element')) {
          mayHaveNamedProps = false;
        } else if (typeof obj.domSelfTag === 'string' && obj.domSelfTag !== 'form') {
          mayHaveNamedProps = false;
        } else if (obj.domHtml && obj.domHtml.tags && !obj.domHtml.tags.has('form')) {
          mayHaveNamedProps = false;
        } else if ((obj.typeName === 'Element' || obj.typeName === 'HTMLElement') &&
            obj.domMainDoc === true && domIdx.allTagsLower && state && state.heap) {
          const dcI = obj.domCell;
          const isExtI = typeof dcI === 'string' && (
            dcI.startsWith('cel:ext:') || dcI.startsWith('celchild:cel:ext:') ||
            dcI.startsWith('celdoc:') || dcI.startsWith('celchild:celdoc:')
          );
          if (!isExtI) {
            const tagS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:*');
            const anyTagS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:*');
            const extS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted');
            const celS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'celAdoptedMain');
            if (!(tagS && tagS.fields && tagS.fields['tag:*']) &&
                !(anyTagS && anyTagS.fields && anyTagS.fields['anyTag:*']) &&
                !(extS && extS.fields && extS.fields.extDocAdopted) &&
                !(celS && celS.fields && celS.fields.celAdoptedMain)) {
              const tf = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:form');
              const atf = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:form');
              if (!domIdx.allTagsLower.has('form') &&
                  !(tf && tf.fields && tf.fields['tag:form']) &&
                  !(atf && atf.fields && atf.fields['anyTag:form'])) {
                mayHaveNamedProps = false;
              }
            }
          }
        }
      } else if (isDocOrGenericNode && domIdx.allTagsLower && state && state.heap &&
          (obj.domCell === 'dom:global:document' || obj.domMainDoc === true)) {
        // WHATWG HTML §3.1.3: `Document` named properties come exclusively
        // from `<embed>`, `<form>`, `<iframe>`, `<img>`, and `<object>` elements
        // (and generic `Node` adds only `<form>`, already in that set).
        const dcI = obj.domCell;
        const isExtI = typeof dcI === 'string' && (
          dcI.startsWith('cel:ext:') || dcI.startsWith('celchild:cel:ext:') ||
          dcI.startsWith('celdoc:') || dcI.startsWith('celchild:celdoc:')
        );
        if (!isExtI) {
          const isExplicitDoc = dcI === 'dom:global:document';
          const tagS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:*');
          const anyTagS = !isExplicitDoc ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:*') : null;
          const extS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted');
          const celS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'celAdoptedMain');
          if (!(tagS && tagS.fields && tagS.fields['tag:*']) &&
              !(anyTagS && anyTagS.fields && anyTagS.fields['anyTag:*']) &&
              !(extS && extS.fields && extS.fields.extDocAdopted) &&
              !(celS && celS.fields && celS.fields.celAdoptedMain)) {
            const docNamedTags = ['embed', 'form', 'iframe', 'img', 'object'];
            let hasAnyDocNamedTag = false;
            for (let dti = 0; dti < docNamedTags.length; dti++) {
              const dt = docNamedTags[dti];
              if (domIdx.allTagsLower.has(dt)) { hasAnyDocNamedTag = true; break; }
              const tf = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:' + dt);
              if (tf && tf.fields && tf.fields['tag:' + dt]) { hasAnyDocNamedTag = true; break; }
              if (!isExplicitDoc) {
                const atf = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:' + dt);
                if (atf && atf.fields && atf.fields['anyTag:' + dt]) { hasAnyDocNamedTag = true; break; }
              }
            }
            if (!hasAnyDocNamedTag) {
              mayHaveNamedProps = false;
            }
          }
        }
      }
      let namedPropOverlap = false;
      if (mayHaveNamedProps) {
        const dirtyNamed = state && state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'named:*') : null;
        if (dirtyNamed && dirtyNamed.fields && dirtyNamed.fields['named:*']) {
          namedPropOverlap = true;
        } else {
          const dirtyStruct = state && state.heap ? D.overlayGetStruct(state.heap, 'dom:__attrsDirty') : null;
          const namedKey = dirtyStruct ? D.cellMeta(dirtyStruct, 'namedKey') : null;
          if (namedKey && !opaqueWriteKeysDisjoint(ctx, key, readPat, namedKey)) {
            namedPropOverlap = true;
          }
        }
        if (!namedPropOverlap && domIdx.byId) {
          for (const sid of domIdx.byId.keys()) {
            if (strPatternMatches(readPat, sid)) { namedPropOverlap = true; break; }
          }
        }
        if (!namedPropOverlap && domIdx.byName) {
          for (const sname of domIdx.byName.keys()) {
            if (strPatternMatches(readPat, sname)) { namedPropOverlap = true; break; }
          }
        }
      }
      if (!namedPropOverlap) return 'fresh';
      // WHATWG HTML §4.10.3 (`HTMLFormElement`) & §3.1.3 (`Document`): when a
      // closed-world DOM key is disjoint from all WebIDL / vendor / prototype
      // members and can only collide with HTML named properties (and no custom
      // element / built-in prototype tamper exists), the fallback value is the
      // spec-defined named-property union rather than untyped `O:?`.
      if (ctx.tamper && ctx.tamper.builtinProtoTouched) return null;
      if (typeof obj.domCell === 'string' && obj.domCell.startsWith('dom:customElement(')) return null;
      const hasCustomElDef = !!(ctx.events && Array.isArray(ctx.events.registeredCallbacks) &&
        ctx.events.registeredCallbacks.some(cb =>
          cb && cb.handlerContext && typeof cb.handlerContext.event === 'string' &&
          cb.handlerContext.event.startsWith('customElement:')
        ));
      if (hasCustomElDef) return null;
      return isDocOrGenericNode ? 'named-doc' : 'named-form';
    })();
    const isFreshKey = !!((key && key.freshExpando && !elemType && !(obj.labels && obj.labels.size > 0)) || webIdlDomDisjoint === 'fresh');
    if (!isFreshKey && (webIdlDomDisjoint === 'named-form' || webIdlDomDisjoint === 'named-doc')) {
      const chainIdsNp = obj.assumptionIds ? obj.assumptionIds.slice() : [];
      const extAdNpCell = state && state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted') : null;
      const extAdNp = !!(extAdNpCell && extAdNpCell.fields && extAdNpCell.fields.extDocAdopted);
      const isMainObjNp = !extAdNp && (
        obj.domMainDoc === true ||
        obj.domCell === 'dom:global:document' ||
        obj.domCell === 'dom:Document.body' ||
        obj.domCell === 'dom:Document.head' ||
        obj.domCell === 'dom:Document.documentElement' ||
        (typeof obj.domCell === 'string' && (
          obj.domCell.startsWith('dom:getElementById(') ||
          obj.domCell.startsWith('dom:querySelector(')
        ))
      );
      const mkNp = (tn) => {
        const base = D.opaque(chainIdsNp, tn, loc);
        return isMainObjNp ? Object.freeze(Object.assign({}, base, { domMainDoc: true })) : base;
      };
      const npParts = [
        mkNp('HTMLElement'),
        mkNp('HTMLCollection'),
        mkNp('NodeList'),
        D.concrete(undefined, undefined, loc),
      ];
      if (webIdlDomDisjoint === 'named-doc') {
        npParts.push(D.opaque(chainIdsNp, 'Window', loc));
      }
      fallbackVal = D.disjunct(npParts, loc, ctx.typeDB);
    }
    const isUnattachedDetachedDom = (() => {
      if (!obj.domCell || typeof obj.domCell !== 'string') return false;
      if (obj.domCell.startsWith('cel:')) {
        const tc = state && state.heap ? D.overlayGet(state.heap, obj.domCell) : null;
        return !(tc && tc.meta && (tc.meta.attachedToDoc || tc.meta.hasForeignChild));
      }
      if (obj.domCell.startsWith('celchild:')) {
        const baseDc = stripLiveChildColSuffix(obj.domCell);
        const selfC = state && state.heap ? D.overlayGet(state.heap, baseDc) : null;
        if (selfC && selfC.meta && selfC.meta.attachedToDoc) return false;
        if (baseDc.startsWith('celchild:cel:')) {
          const rootC = state && state.heap ? D.overlayGet(state.heap, baseDc.slice('celchild:'.length)) : null;
          if (rootC && rootC.meta && (rootC.meta.attachedToDoc || rootC.meta.hasForeignChild)) return false;
        }
        return true;
      }
      return false;
    })();
    const excludeFnUw = !!(
      obj.jsonDecoded ||
      (obj.jsonOrProto && obj.typeName && obj.typeName !== 'Function' &&
        !(obj.typeNames && obj.typeNames.has('Function')))
    );
    const untrackedVal = (!elemType && !isUnattachedDetachedDom)
      ? readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', obj.typeName, key, readPat, excludeFnUw)
      : null;
    if (obj.domCell && !elemType) {
      const dcell = D.overlayGet(state.heap, obj.domCell);
      if (dcell && key && key.singletonKeyId &&
          !ctx.alloc.multiSingletonKeyIds.has(key.singletonKeyId)) {
        const skVal = D.cellMeta(dcell, 'sk:' + key.singletonKeyId);
        if (skVal && skVal.kind !== D.V.BOTTOM) {
          return D.setReg(state, instr.dest, untrackedVal ? D.join(skVal, untrackedVal, ctx.typeDB) : skVal);
        }
      }
      const metaComputed = dcell ? D.cellMeta(dcell, 'computedWrite') : null;
      let matchedWrite = untrackedVal;
      if (metaComputed && metaComputed.kind !== D.V.BOTTOM) {
        const cwKey = D.cellMeta(dcell, 'computedWriteKey');
        if (!opaqueWriteKeysDisjoint(ctx, key, readPat, cwKey)) {
          matchedWrite = matchedWrite ? D.join(matchedWrite, metaComputed, ctx.typeDB) : metaComputed;
        }
      }
      if (isFreshKey) {
        if (dcell && dcell.fields) {
          for (const fk in dcell.fields) {
            if (readPat && !strPatternMatches(readPat, fk)) continue;
            const fv = dcell.fields[fk];
            if (fv && fv.kind !== D.V.BOTTOM) {
              matchedWrite = matchedWrite ? D.join(matchedWrite, fv) : fv;
            }
          }
        }
        const outV = matchedWrite
          ? D.join(matchedWrite, D.concrete(undefined, undefined, loc))
          : D.concrete(undefined, undefined, loc);
        return D.setReg(state, instr.dest, outV);
      }
      if (matchedWrite) {
        return D.setReg(state, instr.dest, D.join(matchedWrite, fallbackVal));
      }
    }
    if (isFreshKey) {
      const outV = untrackedVal
        ? D.join(untrackedVal, D.concrete(undefined, undefined, loc))
        : D.concrete(undefined, undefined, loc);
      return D.setReg(state, instr.dest, outV);
    }
    if (untrackedVal) {
      return D.setReg(state, instr.dest, D.join(untrackedVal, fallbackVal));
    }
    return D.setReg(state, instr.dest, fallbackVal);
    }
  }

  return { lookupOpaqueIndex };
}

module.exports = Object.freeze({ createGetIndexOpaque });

// transfer/props/set-prop.js — static property, computed index, and global
// assignment transfer functions, JSON-closure tracking, sink/DOM write
// mirroring, and dynamic opaque write summaries.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { REASONS } = require('../../assumptions.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');
const { noteAccessorClosures } = require('../effects.js');
const { profilerRecordPrecisionEvent, profilerRecordComputedWrite } = require('../../pipeline/context.js');
const {
  getFunctionById,
  getSaveOnlyGetProps,
  isCleanOwnWritableDataProp,
  noteArrayLengthShrunk,
} = require('../primitives.js');
const {
  BUILTIN_SPECIES_CTORS,
  BUILTIN_TO_STRING_TAG,
  GLOBAL_NON_WRITABLE_CONSTANTS,
  GLOBAL_TO_STRING_TAG,
  PRIMITIVE_OPAQUE_TYPES,
  boundMethodCellKey,
  builtinProtoHasUnknown,
  globalVarAliasGap,
  isDefinitelyNullishVariant,
  isEventHandlerIdlAttr,
  strPatternMatches,
  strPatternOfKey,
} = require('./helpers.js');
const {
  noteOpaquePropWrite,
  valueCanIntroduceCustomProto,
} = require('./json-closure.js');
const { recordProtoPollutionWrite } = require('./proto-provenance.js');
const { materializeSafeTemplateString } = require('../detached-dom.js');

const BUILTIN_PROTO_NATIVE_OBJS = Object.freeze({
  'builtin:Object.prototype': Object.prototype,
  'builtin:Array.prototype': Array.prototype,
  'builtin:Function.prototype': Function.prototype,
  'builtin:String.prototype': String.prototype,
  'builtin:Number.prototype': Number.prototype,
  'builtin:Boolean.prototype': Boolean.prototype,
  'builtin:RegExp.prototype': RegExp.prototype,
  'builtin:Error.prototype': Error.prototype,
  'builtin:Date.prototype': Date.prototype,
  'builtin:Map.prototype': Map.prototype,
  'builtin:Set.prototype': Set.prototype,
  'builtin:Promise.prototype': Promise.prototype,
});

function createSetProp(deps, hooks) {
  const {
    RAW_TEXT_DOM_TYPES, RAW_TEXT_TAG_NAMES, accessorClosures, classProtoParentId, coerceObjectToPrimitive, coerceTypedArrayWriteVal, dbType, domCellSyncDatasetWrite, domExactClearChildren, domExactSetChildren, domPoolKindOfProp, domPoolWrite, domSubtreeClearChild, domSubtreeMutateCell, emitTaintFlow, formulaForValue, hasOwn, implicitCallInstr, instrLoc, intrinsicDefaultParentId, invalidateAllCelDomSubtreeHtml, invalidateAttachedCelDomSubtreeHtml, invalidateParsedDocCell, invokeAccessor, invokeCalleeValue, isDomMutationType, isDomStateHolder, isTrackedDomSubtreeCell, markDefiniteThrow, markDomAttrsDirty, markEscapedArgsValue, markEscapedObjIds, markMayThrow, materializeProtoTargetCell, maybeEmitSinkFlowForWrite, maybeRecordInnerHtmlAssignment, maybeRegisterOnEventHandler, mergeLabelSets, receiverNullishThrowKind, recordDomMutationForWrite, recordStringLiteralSetProp, recordTaintEscape, replaceHeapCell, resolveCallDescriptor, resolveProxyChain, siteObjId, unwrapPromiseValue, writeHeapCell, writeHeapField, writeHeapMap, writeHeapMeta
  } = deps;
  const {
    builtinInstanceTypeOfCtor, closureDefaultProtoId, isIntrinsicGetterOnlyProp
  } = hooks;

  // WHATWG DOM §4.4/§4.9 + HTML + CSSOM-View `readonly attribute` properties
  // (no setter and no `[PutForwards]` across all `Node`/`Element`/`HTMLElement`
  // interfaces). Assigning to them cannot mutate any DOM attribute, tag, or
  // named-element table.
  const READONLY_DOM_IDL_PROPS = new Set([
    'nodeType', 'nodeName', 'baseURI', 'isConnected', 'ownerDocument',
    'parentNode', 'parentElement', 'childNodes', 'firstChild', 'lastChild',
    'previousSibling', 'nextSibling',
    'namespaceURI', 'prefix', 'localName', 'tagName', 'attributes', 'shadowRoot',
    'children', 'firstElementChild', 'lastElementChild', 'childElementCount',
    'previousElementSibling', 'nextElementSibling', 'assignedSlot',
    'dataset', 'isContentEditable',
    'offsetParent', 'offsetTop', 'offsetLeft', 'offsetWidth', 'offsetHeight',
    'clientTop', 'clientLeft', 'clientWidth', 'clientHeight',
    'scrollWidth', 'scrollHeight',
    'form', 'elements', 'options', 'selectedOptions', 'labels',
    'validity', 'validationMessage', 'willValidate', 'sheet',
    'naturalWidth', 'naturalHeight', 'complete', 'currentSrc',
    'contentDocument', 'contentWindow',
    'cells', 'tBodies', 'rowIndex', 'sectionRowIndex', 'cellIndex',
  ]);

  function propCouldMutateDomAttrs(db, variant, propOrKey, isDynamicKey) {
    if (!variant || variant.kind !== D.V.OPAQUE) return false;
    const tn = variant.typeName;
    if (tn === 'Document' || tn === 'Window' || tn === 'NodeGlobal') return false;
    if (isDynamicKey && propOrKey && propOrKey.kind !== D.V.BOTTOM) {
      const kvs = D.disjunctVariants(propOrKey);
      let allSym = kvs.length > 0;
      let allNonIdlExpando = kvs.length > 0;
      for (let ki = 0; ki < kvs.length; ki++) {
        const kv = kvs[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        const isSym = (kv.kind === D.V.CONCRETE && typeof kv.value === 'symbol') ||
          (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol');
        if (!isSym) allSym = false;
        if (!isSym && !(kv.kind === D.V.OPAQUE && kv.freshExpando)) allNonIdlExpando = false;
      }
      if (allSym) return false;
      if (allNonIdlExpando && tn !== 'DOMStringMap' && tn !== 'CSSStyleDeclaration' &&
          tn !== 'DOMTokenList' && tn !== 'NamedNodeMap' && tn !== 'Attr') {
        return false;
      }
    }
    if (tn === 'DOMStringMap' || tn === 'CSSStyleDeclaration' ||
        tn === 'DOMTokenList' || tn === 'NamedNodeMap' || tn === 'Attr') {
      return true;
    }
    if (!tn || !db) return true;
    if (!isDynamicKey && typeof propOrKey === 'string') {
      if (READONLY_DOM_IDL_PROPS.has(propOrKey)) return false;
      if (propOrKey === 'id' || propOrKey === 'className' || propOrKey === 'style' ||
          propOrKey === 'innerHTML' || propOrKey === 'outerHTML' ||
          propOrKey.startsWith('aria')) {
        return true;
      }
      return !!TDB.lookupProp(db, tn, propOrKey);
    }
    const pat = strPatternOfKey(propOrKey);
    if (!pat || (!pat.prefix && !pat.suffix)) return true;
    if (strPatternMatches(pat, 'id') || strPatternMatches(pat, 'className') ||
        strPatternMatches(pat, 'style') || strPatternMatches(pat, 'innerHTML') ||
        strPatternMatches(pat, 'outerHTML') ||
        (pat.prefix.length <= 4 && 'aria'.startsWith(pat.prefix)) ||
        pat.prefix.startsWith('aria')) {
      return true;
    }
    let cur = tn;
    const seen = new Set();
    while (cur && !seen.has(cur)) {
      seen.add(cur);
      const td = dbType(db, cur);
      if (td && td.props) {
        for (const p in td.props) {
          if (READONLY_DOM_IDL_PROPS.has(p)) continue;
          if (strPatternMatches(pat, p)) return true;
        }
      }
      cur = td && td.extends ? td.extends : null;
    }
    return false;
  }

  function coerceForStringSink(ctx, state, val, loc) {
    if (!val || !D.disjunctVariants(val).some(v => v && v.kind === D.V.OBJECT && v.objId)) {
      return { state, value: val };
    }
    return (async () => {
      const r = await coerceObjectToPrimitive(ctx, state, implicitCallInstr(ctx, 'tostr'), val, 'string', loc);
      return { state: r.state, value: (r.value && r.value.kind !== D.V.BOTTOM) ? r.value : val };
    })();
  }

  // Arguments of a call that the callee's TypeDB descriptor marks as
  // sinks, converted as the callee will convert them.
  function coerceSinkArgs(ctx, state, instr, callee, thisValue, args, loc) {
    if (!ctx.typeDB || !args || args.length === 0) return { state, args };
    let hasObjArg = false;
    for (let i = 0; i < args.length; i++) {
      const a = args[i];
      if (!a) continue;
      if (a.kind === D.V.OBJECT && a.objId) { hasObjArg = true; break; }
      if (a.kind === D.V.DISJUNCT && Array.isArray(a.variants)) {
        for (let vi = 0; vi < a.variants.length; vi++) {
          const v = a.variants[vi];
          if (v && v.kind === D.V.OBJECT && v.objId) { hasObjArg = true; break; }
        }
        if (hasObjArg) break;
      }
    }
    if (!hasObjArg) return { state, args };
    const thisVariants = thisValue ? D.disjunctVariants(thisValue) : [null];
    let sinkIndices = null;
    for (let ti = 0; ti < thisVariants.length; ti++) {
      const resolved = resolveCallDescriptor(ctx.typeDB, instr, callee, thisVariants[ti], false);
      const desc = resolved && resolved.desc;
      if (!desc || (desc.effect && desc.effect.kind === 'code-eval' && desc.effect.form === 'eval')) continue;
      // `setAttribute(name, value)`-style writers stringify the value too
      // (whether it is a sink depends on the attribute name).
      const stateValueArg = desc.domStateWrite ? desc.domStateWrite.valueArg : -1;
      for (let i = 0; i < args.length; i++) {
        const ad = (Array.isArray(desc.args) && desc.args[i]) ? desc.args[i] : (desc.restSink || null);
        if (i !== stateValueArg && (!ad || !ad.sink)) continue;
        if (!sinkIndices) sinkIndices = [];
        sinkIndices.push(i);
      }
    }
    if (!sinkIndices) return { state, args };
    return (async () => {
      let out = null;
      for (let si = 0; si < sinkIndices.length; si++) {
        const i = sinkIndices[si];
        const r = await coerceForStringSink(ctx, state, (out || args)[i], loc);
        state = r.state;
        if (r.value !== (out || args)[i]) {
          if (!out) out = args.slice();
          out[i] = r.value;
        }
      }
      return { state, args: out || args };
    })();
  }

  const DIRECT_MAP_BY_PROP_KIND = Object.freeze({
    proto: 'protoFields',
    protoGetter: 'protoGetters',
    protoSetter: 'protoSetters',
    protoPrivate: 'protoPrivates',
    protoPrivateGetter: 'protoPrivateGetters',
    protoPrivateSetter: 'protoPrivateSetters',
    protoSymbol: 'protoSymbols',
    protoSymbolGetter: 'protoSymbolGetters',
    protoSymbolSetter: 'protoSymbolSetters',
    getter: 'getters',
    setter: 'setters',
    privateGetter: 'privateGetters',
    privateSetter: 'privateSetters',
    symbolGetter: 'symbolGetters',
    symbolSetter: 'symbolSetters',
  });

  // Per ECMA-262 §10.1.9.2 (`OrdinarySetWithOwnDescriptor`), when a property
  // write on `target` with a distinct `receiver` (such as `Reflect.set(t, k, v, r)`
  // inside a Proxy `set` trap, or a Proxy without a `set` trap delegating to its
  // target) finds no setter, step 2.e invokes `Receiver.[[DefineOwnProperty]]`
  // rather than `Receiver.[[Set]]` so Proxy `set` traps are never re-entered.
  async function defineOwnDataPropOnReceiver(ctx, state, receiver, propName, val, loc, forceWeak, isSymbol) {
    const rvs = D.disjunctVariants(unwrapPromiseValue(receiver));
    const baseWeak = Boolean(forceWeak) || rvs.length > 1;
    let cur = state;
    const savedInstrThrew = ctx.step.instrThrew;
    const preDefinite = D.isDefiniteThrow(cur);
    let anyNormal = false;
    let anyThrew = false;
    let thrownErr = null;
    let finalized = false;
    const consumeStep = (nextSt) => {
      const defThrew = !!(ctx.step.instrThrew || (!preDefinite && D.isDefiniteThrow(nextSt)));
      ctx.step.instrThrew = false;
      if (defThrew) {
        anyThrew = true;
        const pt = D.pendingThrown(nextSt);
        if (pt) thrownErr = thrownErr ? D.join(thrownErr, pt, ctx.typeDB) : pt;
        cur = D.setMayThrow(D.setDefiniteThrow(nextSt, preDefinite), true);
      } else {
        anyNormal = true;
        cur = nextSt;
      }
    };
    try {
      for (let ri = 0; ri < rvs.length; ri++) {
        const rv = rvs[ri];
        if (!rv) continue;
        if (rv.kind === D.V.OBJECT && rv.objId) {
          const rc = D.overlayGetStruct(cur.heap, rv.objId);
          if (rc && rc.kind === 'Proxy') {
            const chain = resolveProxyChain(cur, rv, 'defineProperty');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              anyThrew = true;
              const te = D.opaque([], 'TypeError', loc);
              thrownErr = thrownErr ? D.join(thrownErr, te, ctx.typeDB) : te;
              cur = markMayThrow(cur);
              continue;
            }
            if (chain.revoked) cur = markMayThrow(cur);
            const multi = baseWeak || (chain.traps.length + chain.targets.length > 1);
            if (chain.traps.length > 0) {
              const descId = siteObjId(
                ctx, cur,
                { _id: 'pdef:' + (loc && loc.pos != null ? loc.pos : 0) + ':' + propName },
                'pdef'
              );
              const df = Object.create(null);
              df.value = val;
              df.writable = D.concrete(true, 'boolean', loc);
              df.enumerable = D.concrete(true, 'boolean', loc);
              df.configurable = D.concrete(true, 'boolean', loc);
              cur = writeHeapCell(cur, descId, Object.freeze({
                kind: 'object', fields: Object.freeze(df), typeName: null, origin: loc,
              }));
              const descRef = D.objectRef(descId, null, loc);
              const keyArg = isSymbol
                ? Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propName }))
                : D.concrete(propName, 'string', loc);
              for (const tr of chain.traps) {
                ctx.step.instrThrew = false;
                const r = await invokeCalleeValue(
                  ctx, cur, { _id: 'proxy_defineProperty' }, tr.trap, tr.handler,
                  [tr.target, keyArg, descRef], loc
                );
                consumeStep(r.state);
              }
            }
            for (const tgt of chain.targets) {
              ctx.step.instrThrew = false;
              consumeStep(await writePropCore(ctx, cur, tgt, propName, val, loc, multi, isSymbol ? 'symbol' : undefined, undefined, true));
            }
            continue;
          }
          ctx.step.instrThrew = false;
          consumeStep(await writePropCore(ctx, cur, rv, propName, val, loc, baseWeak, isSymbol ? 'symbol' : undefined, undefined, true));
        } else if (((rv.kind === D.V.CLOSURE || rv.boundCall) && rv.fnCell) ||
                   (rv.kind === D.V.OPAQUE && rv.domCell)) {
          ctx.step.instrThrew = false;
          consumeStep(await writePropCore(ctx, cur, rv, propName, val, loc, baseWeak, isSymbol ? 'symbol' : undefined, undefined, true));
        } else {
          anyNormal = true;
        }
      }
      finalized = true;
      if (anyThrew && !anyNormal && !forceWeak) {
        ctx.step.instrThrew = savedInstrThrew;
        return markDefiniteThrow(ctx, cur, thrownErr || D.pendingThrown(cur) || D.opaque([], 'TypeError', loc), loc);
      }
      ctx.step.instrThrew = savedInstrThrew;
      if (anyThrew) cur = D.setMayThrow(D.setDefiniteThrow(cur, preDefinite), true);
      return cur;
    } finally {
      if (!finalized) ctx.step.instrThrew = savedInstrThrew;
    }
  }

  function writePropCore(ctx, state, obj, propName, val, loc, forceWeak, propKind, receiverVal, defineOwnOnly, isSelfTagRestore, isSaveOnlyRestore) {
    markEscapedArgsValue(ctx, val);
    obj = unwrapPromiseValue(obj);
    const effReceiver = receiverVal !== undefined ? unwrapPromiseValue(receiverVal) : null;
    const rawVariants = D.disjunctVariants(obj);
    const nonNullishVariants = (obj && obj.kind === D.V.DISJUNCT)
      ? rawVariants.filter(v => !isDefinitelyNullishVariant(v))
      : rawVariants;
    if (nonNullishVariants.length !== rawVariants.length) state = markMayThrow(state);
    const variants = nonNullishVariants.length > 0 ? nonNullishVariants : rawVariants;
    const useWeak = !!forceWeak || variants.length > 1;

    // 1. Disjoint engine metadata write (class `ctor`, `parent`, etc.):
    if (propKind === 'meta') {
      let newState = state;
      for (const variant of variants) {
        if (!variant || variant.kind !== D.V.OBJECT || !variant.objId) continue;
        const cell = D.overlayGet(newState.heap, variant.objId);
        const oldVal = D.cellMeta(cell, propName);
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
        newState = writeHeapMeta(newState, variant.objId, propName, writeVal);
        if (propName === 'parent' && cell && cell.kind === 'Class' && writeVal) {
          const protoSet = new Set();
          let builtinBase = null;
          let builtinBaseMixed = false;
          for (const pv of D.disjunctVariants(writeVal)) {
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.OBJECT && pv.objId) {
              protoSet.add(pv.objId);
              builtinBaseMixed = true;
            } else if (pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
              builtinBaseMixed = true;
            } else if (pv.kind === D.V.OPAQUE && ctx && ctx.typeDB) {
              const bn = TDB.builtinNameOf(ctx.typeDB, pv);
              if (bn) {
                if (builtinBase === null) builtinBase = bn;
                else if (builtinBase !== bn) builtinBaseMixed = true;
              } else {
                builtinBaseMixed = true;
              }
            } else {
              builtinBaseMixed = true;
            }
          }
          const clsNow = D.overlayGet(newState.heap, variant.objId);
          if (clsNow && (protoSet.size > 0 || (builtinBase && !builtinBaseMixed))) {
            const nextCls = Object.assign({}, clsNow);
            if (protoSet.size > 0) D.applyProtoSet(nextCls, protoSet, false);
            if (builtinBase && !builtinBaseMixed) nextCls.builtinBase = builtinBase;
            newState = replaceHeapCell(newState, variant.objId, Object.freeze(nextCls), useWeak);
          }
        }
      }
      return newState;
    }

    // 2. Direct compartment install (class prototype members, accessors, static/instance definitions):
    if (propKind && hasOwn(DIRECT_MAP_BY_PROP_KIND, propKind)) {
      const targetMap = DIRECT_MAP_BY_PROP_KIND[propKind];
      if (targetMap.endsWith('Getters') || targetMap.endsWith('Setters') ||
          targetMap === 'getters' || targetMap === 'setters') {
        const accNs = (targetMap.indexOf('Symbol') !== -1 || targetMap.startsWith('symbol'))
          ? 'symbol'
          : ((targetMap.indexOf('Private') !== -1 || targetMap.startsWith('private')) ? 'private' : 'field');
        noteAccessorClosures(ctx, val, propName, accNs);
      }
      let newState = state;
      for (const variant of variants) {
        const objId = (variant && variant.kind === D.V.OBJECT && variant.objId)
          ? variant.objId
          : ((variant && (variant.kind === D.V.CLOSURE || variant.boundCall) && variant.fnCell) ? variant.fnCell : null);
        if (!objId) continue;
        if (typeof objId === 'string' && objId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
        const cell = D.overlayGet(newState.heap, objId);
        const oldVal = D.cellMapGet(cell, targetMap, propName);
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
        newState = writeHeapMap(newState, objId, targetMap, propName, writeVal);
        if (!useWeak && (propKind === 'getter' || propKind === 'setter')) {
          const nowCell = D.overlayGet(newState.heap, objId);
          if (nowCell && nowCell.fields && hasOwn(nowCell.fields, propName)) {
            newState = replaceHeapCell(newState, objId, D.cellDeleteMap(nowCell, 'fields', propName), false);
          }
        } else if (!useWeak && (propKind === 'symbolGetter' || propKind === 'symbolSetter')) {
          const nowCell = D.overlayGet(newState.heap, objId);
          if (nowCell && nowCell.symbols && hasOwn(nowCell.symbols, propName)) {
            newState = replaceHeapCell(newState, objId, D.cellDeleteMap(nowCell, 'symbols', propName), false);
          }
        }
      }
      return newState;
    }

    const mayHaveAccessorNs = (ns) => !!(ctx && ctx.tamper && ctx.tamper.hasAccessor &&
      (ctx.tamper.accessorPropWildcard ||
        (typeof propName === 'string' && ctx.tamper.accessorPropNames.has(ns + '\0' + propName))));
    const mayHaveProxy = !!(ctx && ctx.tamper && ctx.tamper.hasProxy);

    // 3. Private field / accessor write (`obj.#x = val`):
    if (propKind === 'private') {
      let hasPrivSetter = false;
      if (mayHaveAccessorNs('private')) {
        for (const variant of variants) {
          if (accessorClosures(state, variant, 'set', propName, 'private').length > 0) {
            hasPrivSetter = true;
            break;
          }
        }
      }
      const writePrivFieldsSync = (st, handled) => {
        let newState = st;
        for (const variant of variants) {
          if (handled && handled.has(variant)) continue;
          if (variant && variant.kind === D.V.OBJECT && variant.objId) {
            const cell = D.overlayGet(newState.heap, variant.objId);
            const oldVal = D.cellMapGet(cell, 'privates', propName);
            const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
            newState = writeHeapMap(newState, variant.objId, 'privates', propName, writeVal);
          }
        }
        return newState;
      };
      if (!hasPrivSetter) return writePrivFieldsSync(state, null);
      return (async () => {
        let curSt = state;
        const handledBySetter = new Set();
        for (const variant of variants) {
          const setters = accessorClosures(curSt, variant, 'set', propName, 'private');
          if (setters.length === 0) continue;
          handledBySetter.add(variant);
          for (const setter of setters) {
            const r = await invokeAccessor(ctx, curSt, setter, variant, [val], loc);
            curSt = r.state;
          }
        }
        return writePrivFieldsSync(curSt, handledBySetter);
      })();
    }

    // 4. Symbol-keyed property write (`obj[sym] = val`):
    if (propKind === 'symbol') {
      let symNeedsAsync = false;
      if (!defineOwnOnly) {
        const symAcc = mayHaveAccessorNs('symbol');
        if (symAcc || mayHaveProxy || effReceiver) {
          for (const variant of variants) {
            if (symAcc && accessorClosures(state, variant, 'set', propName, 'symbol').length > 0) {
              symNeedsAsync = true;
              break;
            }
            if (variant && variant.kind === D.V.OBJECT && variant.objId) {
              if (effReceiver && effReceiver !== variant) { symNeedsAsync = true; break; }
              if (mayHaveProxy) {
                const c = D.overlayGetRaw(state.heap, variant.objId);
                if (c && c.kind === 'Proxy') { symNeedsAsync = true; break; }
              }
            }
          }
        }
      }
      const clearSymAbsentOwn = (st, cellId, symKey) => {
        if (!cellId || !symKey || symKey === 'any') return st;
        const c = D.overlayGet(st.heap, cellId);
        const absK = '\x01sym:' + symKey;
        if (!c || !c.absentOwn || !c.absentOwn.has(absK)) return st;
        const nextAo = new Set(c.absentOwn);
        nextAo.delete(absK);
        const nextObj = Object.assign({}, c);
        if (nextAo.size > 0) nextObj.absentOwn = D.freezeSet(nextAo);
        else delete nextObj.absentOwn;
        return replaceHeapCell(st, cellId, Object.freeze(nextObj), false);
      };
      const writeSymNonSpecialVariant = (newState, variant) => {
        if (variant && variant.kind === D.V.OBJECT && variant.objId) {
          const cell = D.overlayGet(newState.heap, variant.objId);
          if (cell) {
            const isExistingOwn = !!(cell.symbols && hasOwn(cell.symbols, propName));
            if (cell.frozen || (cell.nonExtensible && !isExistingOwn)) {
              return markMayThrow(newState);
            }
          }
          if (!defineOwnOnly && propName === 'toStringTag' && typeof variant.objId === 'string' &&
              variant.objId.startsWith('builtin:') && variant.objId.endsWith('.prototype')) {
            const ptName = variant.objId.slice('builtin:'.length, -'.prototype'.length);
            if (hasOwn(BUILTIN_TO_STRING_TAG, ptName) &&
                !(cell && ((cell.absentOwn && cell.absentOwn.has('\x01sym:toStringTag')) ||
                           (cell.symbols && hasOwn(cell.symbols, 'toStringTag'))))) {
              return markMayThrow(newState);
            }
          }
          if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:') && ctx) {
            ctx.tamper.builtinProtoTouched = true;
          }
          const oldVal = D.cellMapGet(cell, 'symbols', propName);
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapMap(newState, variant.objId, 'symbols', propName, writeVal);
          return clearSymAbsentOwn(newState, variant.objId, propName);
        }
        if (variant && (variant.kind === D.V.CLOSURE || variant.boundCall) && variant.fnCell) {
          const cell = D.overlayGet(newState.heap, variant.fnCell);
          const oldVal = D.cellMapGet(cell, 'symbols', propName);
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          return writeHeapMap(newState, variant.fnCell, 'symbols', propName, writeVal);
        }
        if (variant && variant.kind === D.V.BOUND_METHOD) {
          if (ctx) ctx.tamper.builtinProtoTouched = true;
          const bKey = boundMethodCellKey(variant);
          const cell = D.overlayGet(newState.heap, bKey);
          if (propName === 'any') {
            const prevAny = cell ? D.cellMeta(cell, 'anySymbol') : null;
            return writeHeapMeta(newState, bKey, 'anySymbol', prevAny ? D.join(prevAny, val) : val);
          }
          const oldVal = D.cellMapGet(cell, 'symbols', propName);
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapMap(newState, bKey, 'symbols', propName, writeVal);
          return clearSymAbsentOwn(newState, bKey, propName);
        }
        if (variant && variant.kind === D.V.OPAQUE && ctx) {
          let globalBuiltinCell = null;
          if (variant.typeName && variant.typeName.startsWith('Global')) {
            ctx.tamper.builtinProtoTouched = true;
            const tdG = dbType(ctx.typeDB, variant.typeName);
            if (tdG && typeof tdG.builtinName === 'string') {
              globalBuiltinCell = 'dom:global:' + tdG.builtinName;
            }
          }
          const writeSymCell = variant.domCell || globalBuiltinCell;
          if (writeSymCell) {
            const cell = D.overlayGet(newState.heap, writeSymCell);
            if (!defineOwnOnly && globalBuiltinCell && propName === 'toStringTag' &&
                hasOwn(GLOBAL_TO_STRING_TAG, variant.typeName) &&
                !(cell && ((cell.absentOwn && cell.absentOwn.has('\x01sym:toStringTag')) ||
                           (cell.symbols && hasOwn(cell.symbols, 'toStringTag'))))) {
              return markMayThrow(newState);
            }
            if (!defineOwnOnly && globalBuiltinCell && propName === 'species' &&
                BUILTIN_SPECIES_CTORS.has(variant.typeName) &&
                !(cell && ((cell.absentOwn && cell.absentOwn.has('\x01sym:species')) ||
                           (cell.symbols && hasOwn(cell.symbols, 'species')) ||
                           (cell.symbolSetters && hasOwn(cell.symbolSetters, 'species'))))) {
              return markMayThrow(newState);
            }
            if (propName === 'any') {
              const prevAny = cell ? D.cellMeta(cell, 'anySymbol') : null;
              newState = writeHeapMeta(newState, writeSymCell, 'anySymbol', prevAny ? D.join(prevAny, val) : val);
            } else {
              const oldVal = D.cellMapGet(cell, 'symbols', propName);
              const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
              newState = writeHeapMap(newState, writeSymCell, 'symbols', propName, writeVal);
              newState = clearSymAbsentOwn(newState, writeSymCell, propName);
            }
          }
          const mayBeJsonTarget = !variant.domCell &&
            (variant.jsonDecoded || variant.jsonOrProto || !variant.typeName ||
             variant.typeName === 'Object' || variant.typeName === 'Array' || variant.typeName === 'Function');
          const isNoopToStringTag = propName === 'toStringTag' &&
            (isSelfTagRestore || (val && val.kind === D.V.CONCRETE && val.value === undefined));
          if (mayBeJsonTarget && !isNoopToStringTag) {
            if (!ctx.opaque.metaMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, variant, propName, 'symbol-write');
            }
            ctx.opaque.metaMutated = true;
            if (propName === 'any' || propName === 'toStringTag') {
              if (!ctx.opaque.toStringTagMutated && ctx.profiler) {
                profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, variant, propName, 'symbol-write');
              }
              ctx.opaque.toStringTagMutated = true;
            }
          }
        }
        return newState;
      };
      if (symNeedsAsync) {
        return (async () => {
          let curSt = state;
          const savedInstrThrew = ctx.step.instrThrew;
          const preDefinite = D.isDefiniteThrow(curSt);
          let anyNormal = false;
          let anyThrew = false;
          let thrownErr = null;
          let finalized = false;
          const consumeStep = (nextSt) => {
            const defThrew = !!(ctx.step.instrThrew || (!preDefinite && D.isDefiniteThrow(nextSt)));
            ctx.step.instrThrew = false;
            if (defThrew) {
              anyThrew = true;
              const pt = D.pendingThrown(nextSt);
              if (pt) thrownErr = thrownErr ? D.join(thrownErr, pt, ctx.typeDB) : pt;
              return D.setMayThrow(D.setDefiniteThrow(nextSt, preDefinite), true);
            }
            anyNormal = true;
            return nextSt;
          };
          const handledBySetter = new Set();
          try {
            if (!defineOwnOnly) {
              for (const variant of variants) {
                const setters = accessorClosures(curSt, variant, 'set', propName, 'symbol');
                if (setters.length === 0) continue;
                handledBySetter.add(variant);
                for (const setter of setters) {
                  ctx.step.instrThrew = false;
                  const r = await invokeAccessor(ctx, curSt, setter, effReceiver || variant, [val], loc);
                  curSt = consumeStep(r.state);
                }
              }
            }
            let newState = curSt;
            for (const variant of variants) {
              if (handledBySetter.has(variant)) continue;
              if (variant && variant.kind === D.V.OBJECT && variant.objId) {
                const cell = D.overlayGet(newState.heap, variant.objId);
                if (!defineOwnOnly && cell && cell.kind === 'Proxy') {
                  const chain = resolveProxyChain(newState, variant, 'set');
                  if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                    anyThrew = true;
                    const te = D.opaque([], 'TypeError', loc);
                    thrownErr = thrownErr ? D.join(thrownErr, te, ctx.typeDB) : te;
                    newState = markMayThrow(newState);
                    continue;
                  }
                  if (chain.revoked) newState = markMayThrow(newState);
                  const multi = useWeak || (chain.traps.length + chain.targets.length > 1);
                  for (const tr of chain.traps) {
                    const trapKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propName }));
                    ctx.step.instrThrew = false;
                    const r = await invokeCalleeValue(
                      ctx, newState, { _id: 'proxy_set' }, tr.trap, tr.handler,
                      [tr.target, trapKey, val, effReceiver || tr.proxy], loc
                    );
                    newState = consumeStep(r.state);
                  }
                  for (const tgt of chain.targets) {
                    ctx.step.instrThrew = false;
                    newState = consumeStep(await writePropCore(ctx, newState, tgt, propName, val, loc, multi, 'symbol', effReceiver || variant));
                  }
                  continue;
                }
                if (!defineOwnOnly && effReceiver && effReceiver !== variant) {
                  ctx.step.instrThrew = false;
                  newState = consumeStep(await defineOwnDataPropOnReceiver(ctx, newState, effReceiver, propName, val, loc, useWeak, true));
                  continue;
                }
              }
              anyNormal = true;
              newState = writeSymNonSpecialVariant(newState, variant);
            }
            finalized = true;
            if (anyThrew && !anyNormal && !forceWeak) {
              ctx.step.instrThrew = savedInstrThrew;
              return markDefiniteThrow(ctx, newState, thrownErr || D.pendingThrown(newState) || D.opaque([], 'TypeError', loc), loc);
            }
            ctx.step.instrThrew = savedInstrThrew;
            if (anyThrew) newState = D.setMayThrow(D.setDefiniteThrow(newState, preDefinite), true);
            return newState;
          } finally {
            if (!finalized) ctx.step.instrThrew = savedInstrThrew;
          }
        })();
      }
      let newState = state;
      for (const variant of variants) {
        newState = writeSymNonSpecialVariant(newState, variant);
      }
      return newState;
    }

    // 5. Ordinary string property write:
    const inheritsObjectPrototype = (heap, startCell) => {
      if (!startCell) return true;
      if (startCell.nullProto) return false;
      if (startCell.fields && hasOwn(startCell.fields, '__proto__')) return false;
      const seen = new Set();
      const stack = [startCell];
      while (stack.length > 0) {
        const cur = stack.pop();
        if (!cur) return true;
        if (cur.protoUnknown) return true;
        const ps = D.cellProtos(cur);
        if (ps.length === 0) {
          if (!cur.nullProto) return true;
          continue;
        }
        for (let pi = 0; pi < ps.length; pi++) {
          const pid = ps[pi];
          if (pid === null) continue;
          if (pid === 'builtin:Object.prototype') return true;
          if (seen.has(pid)) continue;
          seen.add(pid);
          const pc = D.overlayGetStruct(heap, pid);
          if (!pc) return true;
          stack.push(pc);
        }
      }
      return false;
    };

    const runDomPoolWrites = (curSt, curVal) => {
      for (const variant of variants) {
        if (isDomStateHolder(ctx, variant)) {
          curSt = domPoolWrite(ctx, curSt, domPoolKindOfProp(variant, propName, false), curVal);
          if (propCouldMutateDomAttrs(ctx.typeDB, variant, propName, false)) {
            curSt = markDomAttrsDirty(curSt, variant, propName, false, curVal, ctx);
          }
        } else if (variant && variant.kind === D.V.OPAQUE &&
            (variant.typeName === 'CSSStyleDeclaration' || variant.typeName === 'DOMTokenList' ||
             variant.typeName === 'NamedNodeMap' || variant.typeName === 'Attr')) {
          curSt = markDomAttrsDirty(curSt, variant, propName, false, curVal, ctx);
        }
      }
      return curSt;
    };

    const needSinkCoerce = !!(typeof propName === 'string' && ctx.typeDB &&
      TDB.propIsEverASink(ctx.typeDB, propName) &&
      variants.some(v => v && v.kind === D.V.OPAQUE && v.typeName) &&
      val && D.disjunctVariants(val).some(v => v && v.kind === D.V.OBJECT && v.objId));
    let hasFieldSetter = false;
    if (!defineOwnOnly && mayHaveAccessorNs('field')) {
      for (const variant of variants) {
        if (accessorClosures(state, variant, 'set', propName, 'field').length > 0) {
          hasFieldSetter = true;
          break;
        }
      }
    }
    const isOnPropName = isEventHandlerIdlAttr(ctx, propName);
    const canAcceptOnHandlerType = (variant, tn) => {
      if (!variant) return false;
      if (tn) {
        if (isDomMutationType(ctx, tn)) return true;
        if (tn === 'Function' || tn === 'Array' || tn === 'RegExp' || tn === 'Date' ||
            tn === 'Map' || tn === 'Set' || tn === 'WeakMap' || tn === 'WeakSet' ||
            tn === 'Promise' || tn === 'Error' || tn === 'ArrayBuffer' || tn === 'DataView' ||
            tn === 'TypedArray' || PRIMITIVE_OPAQUE_TYPES.has(tn)) {
          return false;
        }
        return variant.kind === D.V.OPAQUE;
      }
      return variant.kind === D.V.OPAQUE;
    };
    let hasProxyOrEffRecv = false;
    if (!defineOwnOnly && (mayHaveProxy || effReceiver)) {
      for (const variant of variants) {
        if (variant && variant.kind === D.V.OBJECT) {
          if (effReceiver && effReceiver !== variant) { hasProxyOrEffRecv = true; break; }
          if (mayHaveProxy) {
            const c = D.overlayGetRaw(state.heap, variant.objId);
            if (c && c.kind === 'Proxy') { hasProxyOrEffRecv = true; break; }
          }
        }
      }
    }

    if (needSinkCoerce || hasFieldSetter || hasProxyOrEffRecv) {
      return (async () => {
        let curSt = state;
        let curVal = val;
        if (needSinkCoerce) {
          const coerced = await coerceForStringSink(ctx, curSt, curVal, loc);
          curSt = coerced.state;
          curVal = coerced.value;
        }
        const savedInstrThrew = ctx.step.instrThrew;
        const preDefinite = D.isDefiniteThrow(curSt);
        let anyNormal = false;
        let anyThrew = false;
        let thrownErr = null;
        let finalized = false;
        const consumeStep = (nextSt) => {
          const defThrew = !!(ctx.step.instrThrew || (!preDefinite && D.isDefiniteThrow(nextSt)));
          ctx.step.instrThrew = false;
          if (defThrew) {
            anyThrew = true;
            const pt = D.pendingThrown(nextSt);
            if (pt) thrownErr = thrownErr ? D.join(thrownErr, pt, ctx.typeDB) : pt;
            return D.setMayThrow(D.setDefiniteThrow(nextSt, preDefinite), true);
          }
          anyNormal = true;
          return nextSt;
        };
        const handledBySetter = new Set();
        try {
          if (!defineOwnOnly && hasFieldSetter) {
            for (const variant of variants) {
              const setters = accessorClosures(curSt, variant, 'set', propName, 'field');
              if (setters.length === 0) continue;
              if (!setters.mayMiss) handledBySetter.add(variant);
              for (const setter of setters) {
                ctx.step.instrThrew = false;
                const r = await invokeAccessor(ctx, curSt, setter, effReceiver || variant, [curVal], loc);
                curSt = consumeStep(r.state);
              }
            }
          }
          if (ctx.walkedHtmlSites && (propName === 'innerHTML' || propName === 'outerHTML')) {
            ctx.walkedHtmlSites.push({ kind: propName, pos: loc.pos, endPos: loc.endPos, file: loc.file });
            ctx.epochs.sideOutput = (ctx.epochs.sideOutput || 0) + 1;
          }
          let registeredOnHandler = false;
          for (const variant of variants) {
            maybeEmitSinkFlowForWrite(ctx, variant, propName, curVal, loc, curSt);
            maybeRecordInnerHtmlAssignment(ctx, variant, propName, curVal, loc);
            recordDomMutationForWrite(ctx, variant, propName, curVal, loc);
            recordStringLiteralSetProp(ctx, variant, propName, curVal, loc);
            if (isOnPropName && variant) {
              if (variant.typeNames && variant.typeNames.size > 0) {
                for (const tn of D.allTypeNames(variant)) {
                  if (canAcceptOnHandlerType(variant, tn)) {
                    if (maybeRegisterOnEventHandler(ctx, curSt, tn, propName, curVal, loc, variant)) {
                      registeredOnHandler = true;
                    }
                  }
                }
              } else if (canAcceptOnHandlerType(variant, variant.typeName)) {
                if (maybeRegisterOnEventHandler(ctx, curSt, variant.typeName, propName, curVal, loc, variant)) {
                  registeredOnHandler = true;
                }
              }
            }
          }
          curSt = runDomPoolWrites(curSt, curVal);
          let newState = curSt;
          for (const variant of variants) {
            if (handledBySetter.has(variant)) continue;
            if (variant && variant.kind === D.V.OBJECT) {
              const cell = typeof propName === 'string'
                ? D.overlayGetField(newState.heap, variant.objId, propName)
                : D.overlayGet(newState.heap, variant.objId);
              if (!defineOwnOnly && cell && cell.kind === 'Proxy') {
                const chain = resolveProxyChain(newState, variant, 'set');
                if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
                  anyThrew = true;
                  const te = D.opaque([], 'TypeError', loc);
                  thrownErr = thrownErr ? D.join(thrownErr, te, ctx.typeDB) : te;
                  newState = markMayThrow(newState);
                  continue;
                }
                if (chain.revoked) newState = markMayThrow(newState);
                const multi = useWeak || (chain.traps.length + chain.targets.length > 1);
                for (const tr of chain.traps) {
                  ctx.step.instrThrew = false;
                  const r = await invokeCalleeValue(
                    ctx, newState, { _id: 'proxy_set' }, tr.trap, tr.handler,
                    [tr.target, D.concrete(propName, 'string', loc), curVal, effReceiver || tr.proxy], loc
                  );
                  newState = consumeStep(r.state);
                }
                if (propName === '__proto__' && chain.traps.length === 0) {
                  const protoChain = resolveProxyChain(newState, variant, 'setPrototypeOf');
                  if (protoChain.revoked && protoChain.traps.length === 0 && protoChain.targets.length === 0) {
                    anyThrew = true;
                    const te = D.opaque([], 'TypeError', loc);
                    thrownErr = thrownErr ? D.join(thrownErr, te, ctx.typeDB) : te;
                    newState = markMayThrow(newState);
                    continue;
                  }
                  if (protoChain.revoked) newState = markMayThrow(newState);
                  const pMulti = useWeak || (protoChain.traps.length + protoChain.targets.length > 1);
                  for (const tr of protoChain.traps) {
                    ctx.step.instrThrew = false;
                    const r = await invokeCalleeValue(
                      ctx, newState, { _id: 'proxy_set_proto' }, tr.trap, tr.handler,
                      [tr.target, curVal], loc
                    );
                    newState = consumeStep(r.state);
                  }
                  for (const tgt of protoChain.targets) {
                    ctx.step.instrThrew = false;
                    newState = consumeStep(await writePropCore(ctx, newState, tgt, propName, curVal, loc, pMulti, undefined, effReceiver || undefined));
                  }
                  continue;
                }
                for (const tgt of chain.targets) {
                  ctx.step.instrThrew = false;
                  newState = consumeStep(await writePropCore(ctx, newState, tgt, propName, curVal, loc, multi, undefined, effReceiver || variant));
                }
                continue;
              }
              if (!defineOwnOnly && effReceiver && effReceiver !== variant) {
                ctx.step.instrThrew = false;
                newState = consumeStep(await defineOwnDataPropOnReceiver(ctx, newState, effReceiver, propName, curVal, loc, useWeak, false));
                continue;
              }
            }
            ctx.step.instrThrew = false;
            newState = consumeStep(writeOrdinaryVariantsSync(newState, curVal, null, registeredOnHandler, [variant]));
          }
          finalized = true;
          if (anyThrew && !anyNormal && !forceWeak) {
            ctx.step.instrThrew = savedInstrThrew;
            return markDefiniteThrow(ctx, newState, thrownErr || D.pendingThrown(newState) || D.opaque([], 'TypeError', loc), loc);
          }
          ctx.step.instrThrew = savedInstrThrew;
          if (anyThrew) newState = D.setMayThrow(D.setDefiniteThrow(newState, preDefinite), true);
          return newState;
        } finally {
          if (!finalized) ctx.step.instrThrew = savedInstrThrew;
        }
      })();
    }

    if (ctx.walkedHtmlSites && (propName === 'innerHTML' || propName === 'outerHTML')) {
      ctx.walkedHtmlSites.push({ kind: propName, pos: loc.pos, endPos: loc.endPos, file: loc.file });
      ctx.epochs.sideOutput = (ctx.epochs.sideOutput || 0) + 1;
    }
    let registeredOnHandler = false;
    for (const variant of variants) {
      maybeEmitSinkFlowForWrite(ctx, variant, propName, val, loc, state);
      maybeRecordInnerHtmlAssignment(ctx, variant, propName, val, loc);
      recordDomMutationForWrite(ctx, variant, propName, val, loc);
      recordStringLiteralSetProp(ctx, variant, propName, val, loc);
      if (isOnPropName && variant) {
        if (variant.typeNames && variant.typeNames.size > 0) {
          for (const tn of D.allTypeNames(variant)) {
            if (canAcceptOnHandlerType(variant, tn)) {
              if (maybeRegisterOnEventHandler(ctx, state, tn, propName, val, loc, variant)) {
                registeredOnHandler = true;
              }
            }
          }
        } else if (canAcceptOnHandlerType(variant, variant.typeName)) {
          if (maybeRegisterOnEventHandler(ctx, state, variant.typeName, propName, val, loc, variant)) {
            registeredOnHandler = true;
          }
        }
      }
    }
    state = runDomPoolWrites(state, val);
    return writeOrdinaryVariantsSync(state, val, null, registeredOnHandler, variants);

    function writeOrdinaryVariantsSync(newState, val, handledBySetter, registeredOnHandler, varList) {
      for (const variant of varList) {
        if (handledBySetter && handledBySetter.has(variant)) continue;
        if (variant && variant.kind === D.V.OBJECT) {
          const cell = typeof propName === 'string'
            ? D.overlayGetStruct(newState.heap, variant.objId)
            : D.overlayGet(newState.heap, variant.objId);
          if (cell && typeof propName === 'string') {
            D.noteAuxMetaRead(newState.heap, variant.objId, D.AUX_META_HAS_NON_WRITABLE);
            if (propName === '__proto__' || cell.nonExtensible ||
                hasOwn(BUILTIN_PROTO_NATIVE_OBJS, variant.objId)) {
              D.overlayGetField(newState.heap, variant.objId, propName);
            }
          }
          if (cell && typeof propName === 'string' &&
              (cell.kind === 'Array' || variant.typeName === 'Array') &&
              /^\d+$/.test(propName)) {
            D.overlayGetField(newState.heap, variant.objId, 'length');
          }
          if (cell && cell.kind === 'TypedArray' && typeof propName === 'string' && /^\d+$/.test(propName)) {
            D.overlayGetField(newState.heap, variant.objId, 'buffer');
          }
          // `o.__proto__ = p` invokes `Object.prototype.__proto__` setter when `o`
          // inherits from `Object.prototype` (updating `[[Prototype]]` for Object/null
          // values and ignoring primitives), while creating a regular own data
          // property on `Object.create(null)` or when shadowed by an own `__proto__`.
          if (!defineOwnOnly && propName === '__proto__' && inheritsObjectPrototype(newState.heap, cell)) {
          if (cell && (cell.frozen || cell.nonExtensible)) {
            newState = markMayThrow(newState);
            continue;
          }
          const pvRaw = unwrapPromiseValue(val);
          const protoSet = new Set();
          let protoUnknown = false;
          let protoUnbounded = false;
          let protoOpaque = null;
          let protoMayHaveAccessors = false;
          let mayBePrimOrNull = false;
          let hasCyclicProto = false;
          // ECMA-262 §10.1.2.1 step 8: OrdinarySetPrototypeOf rejects any `V`
          // whose prototype chain already contains `O` (including `V === O`).
          // When `O` is a summary heap cell (`isSummary`), two distinct concrete
          // objects allocated at the same site (e.g. loop iterations `obj = {};
          // obj.__proto__ = prev; prev = obj;`) share `targetOid` without forming
          // a runtime cycle — record `hasCyclicProto` (may throw) AND retain the
          // prototype edge.
          if (cell) D.noteAuxMetaRead(newState.heap, variant.objId, D.AUX_META_IS_SUMMARY);
          const targetIsSummary = !!(cell && cell.isSummary);
          const isProtoCycleCandidate = (candId, targetOid) => {
            if (candId === targetOid) return true;
            let curId = candId;
            const seen = new Set();
            while (curId && !seen.has(curId)) {
              seen.add(curId);
              if (curId === 'builtin:Object.prototype') return false;
              const cc = D.overlayGet(newState.heap, curId);
              if (!cc) {
                const defP = intrinsicDefaultParentId(ctx.typeDB, curId);
                if (defP === undefined || defP === null) return false;
                if (defP === targetOid) return true;
                curId = defP;
                continue;
              }
              if (cc.protoUnknown || cc.kind === 'Proxy') return false;
              const cps = D.cellProtos(cc);
              if (cps.length === 0) {
                if (cc.nullProto) return false;
                const defP = intrinsicDefaultParentId(ctx.typeDB, curId) ||
                  (cc.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype');
                if (defP === targetOid) return true;
                curId = defP;
              } else if (cps.length === 1) {
                if (cps[0] === null) return false;
                if (cps[0] === targetOid) return true;
                curId = cps[0];
              } else {
                return false;
              }
            }
            return false;
          };
          for (const pv of D.disjunctVariants(pvRaw)) {
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
              mayBePrimOrNull = true;
            } else if (pv.kind === D.V.OBJECT && pv.objId) {
              if (isProtoCycleCandidate(pv.objId, variant.objId)) {
                hasCyclicProto = true;
                if (targetIsSummary) protoSet.add(pv.objId);
              } else {
                protoSet.add(pv.objId);
              }
            } else if (pv.kind === D.V.CLOSURE || pv.kind === D.V.BOUND_METHOD) {
              protoUnknown = true;
              if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
              protoMayHaveAccessors = true;
            } else if (pv.kind === D.V.TOP || pv.kind === D.V.OPAQUE) {
              mayBePrimOrNull = true;
              if (pv.kind === D.V.OPAQUE && pv.typeName && [...D.allTypeNames(pv)].every(tn => PRIMITIVE_OPAQUE_TYPES.has(tn))) {
                continue;
              }
              protoUnknown = true;
              if (pv.kind === D.V.TOP) protoUnbounded = true;
              else if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
              if (!(pv.kind === D.V.OPAQUE &&
                  (pv.jsonDecoded || pv.typeName === 'Date' || pv.typeName === 'RegExp'))) {
                protoMayHaveAccessors = true;
              }
            } else {
              // Primitive concrete / ONE_OF / INTERVAL / STR_PATTERN — §B.2.2.1.2 step 3 ignores primitives.
              mayBePrimOrNull = true;
            }
          }
          if (variant.objId === 'builtin:Object.prototype') {
            // §10.4.7 %Object.prototype% is an immutable prototype exotic object:
            // [[SetPrototypeOf]] fails (setter throws TypeError) for every non-null object.
            if (protoSet.size > 0 || protoUnknown || hasCyclicProto) {
              if (!useWeak && variants.length === 1 && !mayBePrimOrNull) {
                return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
              }
              if (!(protoSet.size === 1 && protoSet.has(null) && !protoUnknown && !hasCyclicProto)) newState = markMayThrow(newState);
            }
            continue;
          }
          if (hasCyclicProto) {
            if (!useWeak && variants.length === 1 && !mayBePrimOrNull && protoSet.size === 0 && !protoUnknown) {
              return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
            }
            newState = markMayThrow(newState);
          }
          // ECMA-262 §10.1.2.1 step 2: if `SameValue(V, current)` is true for
          // every non-throwing candidate, [[SetPrototypeOf]] is a pure no-op
          // (no heap write, no lazy builtin prototype materialisation).
          if (!protoUnknown && protoSet.size === 1) {
            const onlyP = protoSet.values().next().value;
            let curSingleP;
            if (!cell) {
              curSingleP = intrinsicDefaultParentId(ctx.typeDB, variant.objId);
            } else if (!cell.protoUnknown) {
              const cps = D.cellProtos(cell);
              if (cps.length === 1) curSingleP = cps[0];
              else if (cps.length === 0) {
                if (cell.nullProto) curSingleP = null;
                else {
                  curSingleP = intrinsicDefaultParentId(ctx.typeDB, variant.objId);
                  if (curSingleP === undefined) curSingleP = classProtoParentId(newState, variant.objId);
                  if (curSingleP === undefined) {
                    curSingleP = (cell.kind === 'Array' || variant.typeName === 'Array')
                      ? 'builtin:Array.prototype' : 'builtin:Object.prototype';
                  }
                }
              }
            }
            if (curSingleP !== undefined && curSingleP === onlyP) {
              continue;
            }
          }
          // Lazily-materialised intrinsic / class prototype cells still take the mutation.
          let protoBaseCell = cell;
          if (!protoBaseCell && (protoSet.size > 0 || protoUnknown)) {
            protoBaseCell = materializeProtoTargetCell(ctx, newState, variant.objId, loc);
            // A weak update joins with the spec-default [[Prototype]].
            if (protoBaseCell && useWeak) newState = replaceHeapCell(newState, variant.objId, protoBaseCell, false);
          }
          if (protoBaseCell && (protoSet.size > 0 || protoUnknown)) {
            if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:')) {
              ctx.tamper.builtinProtoTouched = true;
              ctx.opaque.metaMutated = true;
            }
            const nextObj = Object.assign({}, protoBaseCell);
            D.applyProtoSet(nextObj, protoSet, protoUnknown, protoMayHaveAccessors);
            if (protoUnknown && !protoUnbounded && protoOpaque && protoOpaque.kind !== D.V.BOTTOM) {
              const nm = Object.assign(Object.create(null), nextObj.meta || null);
              nm.protoOpaque = protoOpaque;
              nextObj.meta = Object.freeze(nm);
            } else if (nextObj.meta && hasOwn(nextObj.meta, 'protoOpaque')) {
              const nm = Object.assign(Object.create(null), nextObj.meta);
              delete nm.protoOpaque;
              if (Object.keys(nm).length > 0) nextObj.meta = Object.freeze(nm);
              else delete nextObj.meta;
            }
            newState = replaceHeapCell(newState, variant.objId, Object.freeze(nextObj), useWeak);
          }
          continue;
        }
        // Honour Object.freeze / writable:false / Object.preventExtensions on own writes.
        if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:')) {
          ctx.tamper.builtinProtoTouched = true;
        }
        if (cell) {
          const isExistingOwn = !!(cell.fields && hasOwn(cell.fields, propName));
          if (!defineOwnOnly && isIntrinsicGetterOnlyProp(cell, propName)) {
            // ECMA-262 §23-24: `%TypedArray%.prototype.{length,byteLength,byteOffset,buffer}`,
            // `ArrayBuffer.prototype.byteLength`, `DataView.prototype.*`, and `Map`/`Set.prototype.size`
            // are getter-only accessors (`set: undefined`): `[[Set]]` throws TypeError in strict
            // mode and silently no-ops in sloppy mode.
            newState = markMayThrow(newState);
            continue;
          }
          if (cell.frozen ||
              (cell.nonWritable && cell.nonWritable.has(propName)) ||
              (cell.nonExtensible && !isExistingOwn)) {
            newState = markMayThrow(newState);
            continue;
          }
        }
        let effVal = (cell && cell.kind === 'TypedArray' && /^\d+$/.test(propName))
          ? coerceTypedArrayWriteVal(cell, val, loc)
          : val;
        const isArrLengthWrite = propName === 'length' &&
          ((cell && (cell.kind === 'Array' || variant.typeName === 'Array')) ||
            variant.objId === 'builtin:Array.prototype');
        if (isArrLengthWrite && val && val.kind !== D.V.BOTTOM) {
          // ECMA-262 §10.4.2.4 ArraySetLength: newLen = ToUint32(val),
          // numberLen = ToNumber(val); if !SameValueZero(newLen, numberLen)
          // throw RangeError (or TypeError for Symbol/BigInt).
          const lv = unwrapPromiseValue(val);
          const lVars = D.disjunctVariants(lv);
          const validParts = [];
          let mayRangeErr = false;
          let mayTypeErr = false;
          const wrapMeta = (out, src) => {
            let r = out;
            if (src.assumptionIds && src.assumptionIds.length > 0) r = D.withAssumptionIds(r, src.assumptionIds);
            if (src._via && src._via.length > 0) r = D.withVia(r, src._via);
            return r;
          };
          for (let li = 0; li < lVars.length; li++) {
            const x = lVars[li];
            if (!x || x.kind === D.V.BOTTOM) continue;
            if (x.kind === D.V.CONCRETE && (x.value === null || typeof x.value !== 'object')) {
              if (typeof x.value === 'symbol' || typeof x.value === 'bigint') {
                mayTypeErr = true;
              } else {
                const num = Number(x.value);
                const u32 = num >>> 0;
                if (Number.isFinite(num) && num === u32) {
                  validParts.push(wrapMeta(D.concrete(u32, 'number', loc, x.labels), x));
                } else {
                  mayRangeErr = true;
                }
              }
            } else if (x.kind === D.V.ONE_OF && Array.isArray(x.values) &&
                x.values.every(ov => ov === null || typeof ov !== 'object')) {
              const okNums = [];
              for (let oi = 0; oi < x.values.length; oi++) {
                const ov = x.values[oi];
                if (typeof ov === 'symbol' || typeof ov === 'bigint') {
                  mayTypeErr = true;
                } else {
                  const num = Number(ov);
                  const u32 = num >>> 0;
                  if (Number.isFinite(num) && num === u32) {
                    if (okNums.indexOf(u32) === -1) okNums.push(u32);
                  } else {
                    mayRangeErr = true;
                  }
                }
              }
              if (okNums.length === 1) validParts.push(wrapMeta(D.concrete(okNums[0], 'number', loc, x.labels), x));
              else if (okNums.length > 1) validParts.push(wrapMeta(D.oneOf(okNums, 'number', loc, x.labels), x));
            } else if (x.kind === D.V.INTERVAL) {
              if (x.hi < 0 || x.lo > 4294967295) {
                mayRangeErr = true;
              } else {
                const lo = Math.max(0, Math.ceil(x.lo));
                const hi = Math.min(4294967295, Math.floor(x.hi));
                if (x.lo < 0 || x.hi > 4294967295 || !x.isInt) mayRangeErr = true;
                if (lo <= hi) {
                  const iv = (lo === hi)
                    ? D.concrete(lo, 'number', loc, x.labels)
                    : D.interval(lo, hi, loc, x.labels, true);
                  validParts.push(wrapMeta(iv, x));
                } else {
                  mayRangeErr = true;
                }
              }
            } else if (x.kind === D.V.OPAQUE && !(x.typeNames && x.typeNames.size > 1) &&
                (x.typeName === 'Symbol' || x.typeName === 'BigInt')) {
              mayTypeErr = true;
            } else if (x.kind === D.V.OPAQUE && !(x.typeNames && x.typeNames.size > 1) &&
                x.typeName === 'Boolean') {
              validParts.push(wrapMeta(D.oneOf([0, 1], 'number', loc, x.labels), x));
            } else {
              mayRangeErr = true;
              validParts.push(wrapMeta(D.interval(0, 4294967295, loc, x.labels, true), x));
            }
          }
          if (validParts.length === 0) {
            const errType = (mayTypeErr && !mayRangeErr) ? 'TypeError' : 'RangeError';
            if (!useWeak && variants.length === 1) {
              return markDefiniteThrow(ctx, newState, D.opaque([], errType, loc), loc);
            }
            newState = markMayThrow(newState);
            continue;
          }
          if (mayRangeErr || mayTypeErr) newState = markMayThrow(newState);
          effVal = validParts.length === 1 ? validParts[0] : D.joinMany(validParts, ctx ? ctx.typeDB : null);
        }
        if (!useWeak && cell) D.noteAuxMetaRead(newState.heap, variant.objId, D.AUX_META_IS_SUMMARY);
        const cellWeak = useWeak || !!(cell && cell.isSummary);
        const oldVal = (cell && cell.fields) ? cell.fields[propName] : undefined;
        const writeVal = (cellWeak && oldVal !== undefined) ? D.join(oldVal, effVal) : effVal;
        if (defineOwnOnly && cell && ((cell.getters && hasOwn(cell.getters, propName)) ||
            (cell.setters && hasOwn(cell.setters, propName)))) {
          let cleaned = cell;
          if (cleaned.getters && hasOwn(cleaned.getters, propName)) {
            cleaned = D.cellDeleteMap(cleaned, 'getters', propName);
          }
          if (cleaned.setters && hasOwn(cleaned.setters, propName)) {
            cleaned = D.cellDeleteMap(cleaned, 'setters', propName);
          }
          newState = replaceHeapCell(newState, variant.objId, cleaned, cellWeak);
        }
        if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:')) {
          recordProtoPollutionWrite(ctx, variant.objId, variant, propName, null, effVal, loc);
        }
        const skipNoteFw = !!(isSaveOnlyRestore && !cellWeak);
        newState = writeHeapField(newState, variant.objId, propName, writeVal, cellWeak, skipNoteFw);
        if (ctx && ctx.frame && newState.heap && newState.heap._readLog) {
          const bsoKey = variant.objId + '\x00' + propName;
          if (!skipNoteFw && !cellWeak && variants.length === 1 && !defineOwnOnly && !propKind &&
              !D.isDomCellKey(variant.objId) && !variant.objId.startsWith('builtin:') && !variant.objId.startsWith('env:') &&
              isCleanOwnWritableDataProp(cell, propName)) {
            if (!ctx.frame.blockStrongOverwritten) ctx.frame.blockStrongOverwritten = new Set();
            ctx.frame.blockStrongOverwritten.add(bsoKey);
          } else if (ctx.frame.blockStrongOverwritten) {
            ctx.frame.blockStrongOverwritten.delete(bsoKey);
          }
        }
        // ECMA-262 §10.1.9.1 / §17: assigning to an existing intrinsic
        // non-enumerable property of a built-in prototype (e.g.
        // `Object.prototype.constructor = x`) preserves `[[Enumerable]]: false`
        // unless that property was previously deleted or redefined enumerable.
        if (!defineOwnOnly && typeof variant.objId === 'string' &&
            propName !== '__proto__' &&
            hasOwn(BUILTIN_PROTO_NATIVE_OBJS, variant.objId) &&
            hasOwn(BUILTIN_PROTO_NATIVE_OBJS[variant.objId], propName) &&
            !Object.prototype.propertyIsEnumerable.call(BUILTIN_PROTO_NATIVE_OBJS[variant.objId], propName) &&
            !(cell && cell.fields && hasOwn(cell.fields, propName)) &&
            !(cell && ((cell.deleted && cell.deleted.has(propName)) || D.cellMeta(cell, 'hasDeletedProp')))) {
          const updatedCell = D.overlayGet(newState.heap, variant.objId);
          if (updatedCell && !(updatedCell.nonEnum && updatedCell.nonEnum.has(propName))) {
            const nextNe = updatedCell.nonEnum ? new Set(updatedCell.nonEnum) : new Set();
            nextNe.add(propName);
            const nextCell = Object.freeze(Object.assign({}, updatedCell, { nonEnum: D.freezeSet(nextNe) }));
            newState = replaceHeapCell(newState, variant.objId, nextCell, false);
          }
        }
        if (cell && cell.meta && effVal && effVal.kind !== D.V.BOTTOM) {
          for (const mk in cell.meta) {
            if (!mk.startsWith('sk:')) continue;
            const pat = ctx.alloc.singletonKeyPatterns.get(mk.slice(3)) || null;
            if (!pat || strPatternMatches(pat, propName)) {
              newState = writeHeapMeta(newState, variant.objId, mk, D.join(cell.meta[mk], effVal));
            }
          }
        }
        // Propagate numeric index writes on a TypedArray into its backing
        // ArrayBuffer cell (`meta.any` + `meta.writer`) so aliased views and
        // `TextDecoder.decode(buf)` observe the written bytes.
        if (cell && cell.kind === 'TypedArray' && /^\d+$/.test(propName) &&
            cell.fields && cell.fields.buffer && cell.fields.buffer.kind === D.V.OBJECT && cell.fields.buffer.objId) {
          const bc = D.overlayGet(newState.heap, cell.fields.buffer.objId);
          if (bc && bc.kind === 'ArrayBuffer') {
            const bPrevAny = D.cellMeta(bc, 'any');
            const bNextAny = bPrevAny ? D.join(bPrevAny, effVal) : effVal;
            const wVal = D.concrete(variant.objId, 'string', loc);
            const bPrevW = D.cellMeta(bc, 'writer');
            const bNextW = bPrevW ? D.join(bPrevW, wVal) : wVal;
            newState = replaceHeapCell(newState, cell.fields.buffer.objId, D.cellPatchMaps(bc, {
              meta: { any: bNextAny, writer: bNextW },
            }), true);
          }
        }
        // Maintain `.length` (and invalidate any cached split-source metadata)
        // when writing an integer index or `length` to an Array cell.
        if (cell && (cell.kind === 'Array' || variant.typeName === 'Array')) {
          if (D.cellMeta(cell, 'splitSource') || D.cellMeta(cell, 'splitSep')) {
            const curCell = D.overlayGet(newState.heap, variant.objId);
            if (curCell) {
              newState = replaceHeapCell(newState, variant.objId, D.cellDeleteMeta(curCell, 'splitSource', 'splitSep'), false);
            }
          }
          // `arr.length = n` truncates: elements at index >= n cease to
          // exist. Unknown `n` (or a weak update) makes every affected
          // element "maybe gone" rather than leaving it definitely there.
          if (propName === 'length') {
            const curCell = D.overlayGet(newState.heap, variant.objId);
            const nv = unwrapPromiseValue(effVal);
            const exactN = (nv && nv.kind === D.V.CONCRETE && typeof nv.value === 'number' &&
              Number.isInteger(nv.value) && nv.value >= 0) ? nv.value : null;
            const oldLenV = cell.fields && cell.fields.length;
            const oldExactLen = (oldLenV && oldLenV.kind === D.V.CONCRETE && typeof oldLenV.value === 'number' &&
              Number.isInteger(oldLenV.value) && oldLenV.value >= 0) ? oldLenV.value : null;
            let nextArrCell = curCell;
            if (nextArrCell && nextArrCell.fields) {
              let nf = null;
              for (const k in nextArrCell.fields) {
                const n = Number(k);
                if (!Number.isInteger(n) || n < 0 || n >= 0xffffffff || String(n) !== k) continue;
                if (exactN !== null && n < exactN) continue;
                if (!nf) nf = Object.assign(Object.create(null), nextArrCell.fields);
                if (exactN !== null && !cellWeak) delete nf[k];
                else nf[k] = D.join(nextArrCell.fields[k], D.concrete(undefined, undefined, loc));
              }
              if (nf) {
                nextArrCell = Object.freeze(Object.assign({}, nextArrCell, {
                  fields: Object.freeze(nf),
                }));
              }
            }
            if (nextArrCell) {
              if (exactN === null || oldExactLen === null || exactN < oldExactLen) {
                nextArrCell = D.cellWithMeta(nextArrCell, 'lengthShrunk', D.concrete(true, 'boolean', loc));
                noteArrayLengthShrunk(ctx);
              }
              if (exactN === null || oldExactLen === null || exactN > oldExactLen) {
                nextArrCell = D.cellWithMeta(nextArrCell, 'hasHoles', D.concrete(true, 'boolean', loc));
              }
              if (nextArrCell !== curCell) {
                newState = replaceHeapCell(newState, variant.objId, nextArrCell, false);
              }
            }
          }
          const idx = Number(propName);
          if (Number.isInteger(idx) && idx >= 0 && idx < 0xffffffff && String(idx) === propName) {
            const oldLen = cell.fields && cell.fields.length;
            const denseAtIdx = idx === 0 || !!(oldLen && (
              (oldLen.kind === D.V.CONCRETE && typeof oldLen.value === 'number' && idx <= oldLen.value) ||
              (oldLen.kind === D.V.INTERVAL && typeof oldLen.lo === 'number' && idx <= oldLen.lo)
            ));
            if (!denseAtIdx) {
              const curCell = D.overlayGet(newState.heap, variant.objId);
              if (curCell && !D.cellMeta(curCell, 'hasHoles')) {
                newState = replaceHeapCell(newState, variant.objId, D.cellWithMeta(curCell, 'hasHoles', D.concrete(true, 'boolean', loc)), false);
              }
            }
            if (oldLen && oldLen.kind === D.V.CONCRETE && typeof oldLen.value === 'number' &&
                idx + 1 > oldLen.value) {
              const nextLen = D.concrete(idx + 1, 'number', loc);
              newState = writeHeapField(newState, variant.objId, 'length',
                cellWeak ? D.join(oldLen, nextLen) : nextLen);
              if (cell.denseUpToLength && denseAtIdx && !cellWeak) {
                const updatedArr = D.overlayGetRaw(newState.heap, variant.objId);
                if (updatedArr && !updatedArr.denseUpToLength && !D.cellMeta(updatedArr, 'hasHoles')) {
                  newState = replaceHeapCell(
                    newState, variant.objId,
                    Object.freeze(Object.assign({}, updatedArr, { denseUpToLength: true })),
                    false
                  );
                }
              }
            }
          }
        }
        // Maintain URL component consistency and mark `meta.urlMutated` on writes
        // to `.href` or any URL component so downstream reads (`u.pathname`, etc.)
        // observe mutations and `refineUrlObjectSafeProtocol` does not back-propagate
        // a post-mutation protocol check onto the pre-mutation constructor input.
        if (cell && (cell.kind === 'URL' || variant.typeName === 'URL') &&
            propName !== 'searchParams') {
          const curUrlCell = D.overlayGet(newState.heap, variant.objId);
          if (curUrlCell && curUrlCell.fields) {
            const nf = Object.assign(Object.create(null), curUrlCell.fields);
            const vLabels = (val && val.labels) || D.EMPTY_LABELS;
            const vIds = (val && val.assumptionIds) ? val.assumptionIds.slice() : [];
            if (propName === 'href') {
              const URL_COMPONENTS = [
                'origin', 'protocol', 'host', 'hostname', 'pathname',
                'search', 'hash', 'port', 'username', 'password',
              ];
              if (val && val.kind === D.V.CONCRETE && typeof val.value === 'string' &&
                  typeof URL === 'function' && typeof URL.canParse === 'function' && URL.canParse(val.value)) {
                const pu = new URL(val.value);
                for (let ui = 0; ui < URL_COMPONENTS.length; ui++) {
                  const ck = URL_COMPONENTS[ui];
                  let cv = D.concrete(pu[ck], 'string', loc, vLabels);
                  if (vIds.length > 0) cv = D.withAssumptionIds(cv, vIds);
                  nf[ck] = (useWeak && nf[ck] !== undefined) ? D.join(nf[ck], cv) : cv;
                }
              } else {
                const vf = val ? formulaForValue(ctx, val, loc) : null;
                for (let ui = 0; ui < URL_COMPONENTS.length; ui++) {
                  const ck = URL_COMPONENTS[ui];
                  let comp = D.opaque(vIds, 'String', loc, vLabels);
                  if (vf && vf.stringResult) {
                    if (ck === 'protocol') comp = D.withFormula(comp, SMT.mkApp('js.urlProtocol', [vf], { stringResult: true }));
                    else if (ck === 'origin') comp = D.withFormula(comp, SMT.mkApp('js.urlOrigin', [vf], { stringResult: true }));
                    else if (ck === 'hostname') comp = D.withFormula(comp, SMT.mkApp('js.urlHostname', [vf], { stringResult: true }));
                    else if (ck === 'host') comp = D.withFormula(comp, SMT.mkApp('js.urlHost', [vf], { stringResult: true }));
                  }
                  nf[ck] = (useWeak && nf[ck] !== undefined) ? D.join(nf[ck], comp) : comp;
                }
              }
              if (nf.searchParams && nf.searchParams.kind === D.V.OBJECT && nf.searchParams.objId) {
                newState = writeHeapMeta(newState, nf.searchParams.objId, 'tainted', D.concrete(true, 'boolean', loc));
                newState = writeHeapField(newState, nf.searchParams.objId, 'size', D.interval(0, Infinity, loc, undefined, true));
                if (vLabels.size > 0) {
                  let spRef = D.withLabels(nf.searchParams, mergeLabelSets(nf.searchParams.labels, vLabels));
                  if (vIds.length > 0) spRef = D.withAssumptionIds(spRef, vIds);
                  nf.searchParams = spRef;
                }
              }
            } else {
              const prevHref = nf.href || D.opaque([], 'String', loc);
              const mergedLabels = mergeLabelSets(prevHref.labels, vLabels);
              const mergedIds = (prevHref.assumptionIds || []).concat(vIds);
              const SAFE_URL_SETTERS = new Set(['pathname', 'search', 'hash', 'username', 'password']);
              if (!useWeak && SAFE_URL_SETTERS.has(propName) &&
                  prevHref.kind === D.V.CONCRETE && typeof prevHref.value === 'string' &&
                  val && val.kind === D.V.CONCRETE &&
                  (typeof val.value === 'string' || typeof val.value === 'number' || typeof val.value === 'boolean') &&
                  typeof URL === 'function' && typeof URL.canParse === 'function' && URL.canParse(prevHref.value)) {
                const URL_COMPONENTS = [
                  'href', 'origin', 'protocol', 'host', 'hostname', 'pathname',
                  'search', 'hash', 'port', 'username', 'password',
                ];
                const pu = new URL(prevHref.value);
                pu[propName] = String(val.value);
                for (let ui = 0; ui < URL_COMPONENTS.length; ui++) {
                  const ck = URL_COMPONENTS[ui];
                  let cv = D.concrete(pu[ck], 'string', loc, mergedLabels);
                  if (mergedIds.length > 0) cv = D.withAssumptionIds(cv, mergedIds);
                  nf[ck] = cv;
                }
              } else {
                let nextHref = D.opaque(mergedIds, 'String', loc, mergedLabels);
                const SAFE_URL_PROTOCOLS = new Set(['http:', 'https:', 'ws:', 'wss:', 'ftp:']);
                const origVal = nf.origin;
                const protoVal = nf.protocol;
                const prevFacts = TF.factsOfValue(prevHref);
                const origConcreteSafe = !!(origVal && origVal.kind === D.V.CONCRETE &&
                  typeof origVal.value === 'string' && (!origVal.labels || origVal.labels.size === 0) &&
                  TF.urlRun('0', origVal.value + '/') === 'O');
                const protoConcreteSafe = !!(protoVal && protoVal.kind === D.V.CONCRETE &&
                  typeof protoVal.value === 'string' && SAFE_URL_PROTOCOLS.has(protoVal.value.toLowerCase()));
                if (propName === 'pathname' || propName === 'search' || propName === 'hash') {
                  if (origConcreteSafe) {
                    if (mergedLabels.size > 0) {
                      nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set(['O']), true));
                    }
                    nextHref = Object.freeze(Object.assign({}, nextHref, {
                      strPattern: Object.freeze({ prefix: origVal.value + '/', suffix: '' }),
                    }));
                  } else if (mergedLabels.size > 0) {
                    if (prevFacts && prevFacts.has(TF.U_PREFIX + 'O')) {
                      nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set(['O']), prevFacts.has(TF.U_ASCII)));
                    } else if (prevFacts && prevFacts.has(TF.U_PREFIX + 'S')) {
                      nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set(['S']), prevFacts.has(TF.U_ASCII)));
                    } else if (protoConcreteSafe) {
                      const st = (origVal && (!origVal.labels || origVal.labels.size === 0)) ? 'O' : 'S';
                      nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set([st]), true));
                    }
                  }
                } else if (propName === 'host' || propName === 'hostname' || propName === 'port' ||
                           propName === 'username' || propName === 'password') {
                  if (mergedLabels.size > 0 && (protoConcreteSafe ||
                      (prevFacts && (prevFacts.has(TF.U_PREFIX + 'O') || prevFacts.has(TF.U_PREFIX + 'S'))))) {
                    nextHref = D.withSanitizedFor(nextHref, TF.factsFromUrlPrefixStates(new Set(['S']), true));
                  }
                }
                nf.href = nextHref;
                if (propName === 'protocol' || propName === 'host' || propName === 'hostname' || propName === 'port') {
                  nf.origin = D.opaque(mergedIds, 'String', loc, mergedLabels);
                  if (propName === 'host') {
                    nf.hostname = D.opaque(mergedIds, 'String', loc, mergedLabels);
                    nf.port = D.opaque(mergedIds, 'String', loc, mergedLabels);
                  } else if (propName === 'hostname' || propName === 'port') {
                    nf.host = D.opaque(mergedIds, 'String', loc, mergedLabels);
                  }
                }
              }
              if (propName === 'search' && nf.searchParams &&
                  nf.searchParams.kind === D.V.OBJECT && nf.searchParams.objId) {
                newState = writeHeapMeta(newState, nf.searchParams.objId, 'tainted', D.concrete(true, 'boolean', loc));
                newState = writeHeapField(newState, nf.searchParams.objId, 'size', D.interval(0, Infinity, loc, undefined, true));
                if (vLabels.size > 0) {
                  let spRef = D.withLabels(nf.searchParams, mergeLabelSets(nf.searchParams.labels, vLabels));
                  if (vIds.length > 0) spRef = D.withAssumptionIds(spRef, vIds);
                  nf.searchParams = spRef;
                }
              }
            }
            newState = replaceHeapCell(newState, variant.objId, D.cellPatchMaps(curUrlCell, {
              fields: nf,
              meta: { urlMutated: D.concrete(true, 'boolean', loc) },
            }), useWeak);
          }
        }
      } else if (variant && (variant.kind === D.V.CLOSURE || variant.boundCall) && variant.fnCell) {
        const cell = D.overlayGetField(newState.heap, variant.fnCell, propName);
        if (!defineOwnOnly && (propName === 'caller' || propName === 'arguments') &&
            !(cell && cell.fields && hasOwn(cell.fields, propName))) {
          const rFn = (variant.kind === D.V.CLOSURE && variant.functionId && ctx && ctx.module)
            ? getFunctionById(ctx.module, variant.functionId) : null;
          if (variant.boundCall || (rFn && (rFn.isArrow || rFn._strict || rFn.isAsync || rFn.isGenerator || rFn.isMethod))) {
            if (variants.length === 1 && !useWeak) {
              return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
            }
            newState = markMayThrow(newState);
            continue;
          }
        }
        if (!defineOwnOnly && propName === '__proto__' && inheritsObjectPrototype(newState.heap, cell)) {
          if (cell && (cell.frozen || cell.nonExtensible)) {
            newState = markMayThrow(newState);
            continue;
          }
          const pvRaw = unwrapPromiseValue(val);
          const protoSet = new Set();
          let protoUnknown = false;
          let protoUnbounded = false;
          let protoOpaque = null;
          let protoMayHaveAccessors = false;
          for (const pv of D.disjunctVariants(pvRaw)) {
            if (pv && pv.kind === D.V.CONCRETE && pv.value === null) {
              protoSet.add(null);
            } else if (pv && pv.kind === D.V.OBJECT && pv.objId) {
              protoSet.add(pv.objId);
            } else if (pv && (pv.kind === D.V.TOP || pv.kind === D.V.OPAQUE || pv.kind === D.V.CLOSURE || pv.kind === D.V.BOUND_METHOD)) {
              if (pv.kind === D.V.OPAQUE && pv.typeName && [...D.allTypeNames(pv)].every(tn => PRIMITIVE_OPAQUE_TYPES.has(tn))) {
                continue;
              }
              protoUnknown = true;
              if (pv.kind === D.V.TOP) protoUnbounded = true;
              else if (!protoUnbounded) protoOpaque = protoOpaque ? D.join(protoOpaque, pv, ctx.typeDB) : pv;
              if (!(pv.kind === D.V.OPAQUE &&
                  (pv.jsonDecoded || pv.typeName === 'Date' || pv.typeName === 'RegExp'))) {
                protoMayHaveAccessors = true;
              }
            }
          }
          if (protoSet.size > 0 || protoUnknown) {
            let fnBaseCell = cell;
            if (!fnBaseCell) {
              fnBaseCell = Object.freeze({
                kind: 'object',
                fields: Object.freeze(Object.create(null)),
                typeName: 'Function',
                origin: loc,
                proto: closureDefaultProtoId(ctx, variant),
              });
              if (useWeak) newState = replaceHeapCell(newState, variant.fnCell, fnBaseCell, false);
            }
            const nextObj = Object.assign({}, fnBaseCell);
            D.applyProtoSet(nextObj, protoSet, protoUnknown, protoMayHaveAccessors);
            if (protoUnknown && !protoUnbounded && protoOpaque && protoOpaque.kind !== D.V.BOTTOM) {
              const nm = Object.assign(Object.create(null), nextObj.meta || null);
              nm.protoOpaque = protoOpaque;
              nextObj.meta = Object.freeze(nm);
            } else if (nextObj.meta && hasOwn(nextObj.meta, 'protoOpaque')) {
              const nm = Object.assign(Object.create(null), nextObj.meta);
              delete nm.protoOpaque;
              if (Object.keys(nm).length > 0) nextObj.meta = Object.freeze(nm);
              else delete nextObj.meta;
            }
            newState = replaceHeapCell(newState, variant.fnCell, Object.freeze(nextObj), useWeak);
          }
          continue;
        }
        if (cell) {
          const isExistingOwn = !!(cell.fields && hasOwn(cell.fields, propName));
          if (cell.frozen ||
              (cell.nonWritable && cell.nonWritable.has(propName)) ||
              (cell.nonExtensible && !isExistingOwn)) {
            newState = markMayThrow(newState);
            continue;
          }
        }
        const oldVal = (cell && cell.fields) ? cell.fields[propName] : undefined;
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
        newState = writeHeapField(newState, variant.fnCell, propName, writeVal);
      } else if (variant && variant.kind === D.V.BOUND_METHOD) {
        if (ctx) ctx.tamper.builtinProtoTouched = true;
        const bKey = boundMethodCellKey(variant);
        const cell = D.overlayGetField(newState.heap, bKey, propName);
        if (!defineOwnOnly && propKind !== 'symbol' && (propName === 'length' || propName === 'name') &&
            !(cell && ((cell.absentOwn && cell.absentOwn.has(propName)) ||
                       (cell.fields && hasOwn(cell.fields, propName) && !(cell.nonWritable && cell.nonWritable.has(propName)))))) {
          // ECMA-262 §10.2.9 / §10.2.10 / §10.3.3: built-in function `length` and `name`
          // have `{ [[Writable]]: false, [[Enumerable]]: false, [[Configurable]]: true }`.
          newState = markMayThrow(newState);
          continue;
        }
        const oldVal = (cell && cell.fields) ? cell.fields[propName] : undefined;
        const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
        newState = writeHeapField(newState, bKey, propName, writeVal);
        if (propKind !== 'symbol') {
          newState = recordOpaqueWriteSummary(ctx, newState, 'dom:__untracked_writes__', 'Function',
            D.concrete(propName, 'string', loc), val, loc);
        }
      } else if (variant && variant.kind === D.V.OPAQUE) {
        if (!variant.domCell && variant.typeName && PRIMITIVE_OPAQUE_TYPES.has(variant.typeName) &&
            !builtinProtoHasUnknown(newState, variant.typeName)) {
          newState = markMayThrow(newState);
          continue;
        }
        let globalBuiltinCell = null;
        if (ctx && variant.typeName && variant.typeName.startsWith('Global')) {
          ctx.tamper.builtinProtoTouched = true;
          const tdG = dbType(ctx.typeDB, variant.typeName);
          if (tdG && typeof tdG.builtinName === 'string') {
            globalBuiltinCell = 'dom:global:' + tdG.builtinName;
          }
        }
        if (ctx && !variant.domCell &&
            (variant.jsonDecoded || variant.jsonOrProto || !variant.typeName ||
             variant.typeName === 'Object' || variant.typeName === 'Array' || variant.typeName === 'Function')) {
          const mayBeArrTarget = !variant.notArray && (!variant.typeName || variant.typeName === 'Array');
          const arrProtoChanged = propName === '__proto__' && propKind !== 'symbol' && mayBeArrTarget &&
            !D.disjunctVariants(val).every(vv =>
              !vv || vv.kind === D.V.BOTTOM ||
              (vv.kind === D.V.CONCRETE && (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function'))) ||
              (vv.kind === D.V.OBJECT && vv.objId === 'builtin:Array.prototype'));
          const isSymWrite = propKind === 'symbol' &&
            !(propName === 'toStringTag' && val && val.kind === D.V.CONCRETE && val.value === undefined);
          const isToStringTagSymWrite = isSymWrite && (propName === 'any' || propName === 'toStringTag');
          const protoCustomWrite = propName === '__proto__' && propKind !== 'symbol' &&
            valueCanIntroduceCustomProto(newState, val);
          if (protoCustomWrite || isSymWrite) {
            if (!ctx.opaque.metaMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, variant, propName, propKind === 'symbol' ? 'symbol-write' : 'proto-write');
            }
            ctx.opaque.metaMutated = true;
          }
          if (isToStringTagSymWrite || protoCustomWrite) {
            if (!ctx.opaque.toStringTagMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, variant, propName, propKind === 'symbol' ? 'symbol-write' : 'proto-write');
            }
            ctx.opaque.toStringTagMutated = true;
          }
          const isArrIdxProp = /^(?:0|[1-9]\d*)$/.test(propName) && Number(propName) < 4294967295;
          if (mayBeArrTarget && propKind !== 'symbol' &&
              (arrProtoChanged || (propName !== '__proto__' && !isArrIdxProp))) {
            if (!ctx.opaque.arrayNonIdxMutated && ctx.profiler) {
              profilerRecordPrecisionEvent(ctx.profiler, 'opaqueArrayNonIdxMutated', loc, variant, propName, 'set-prop');
            }
            ctx.opaque.arrayNonIdxMutated = true;
          }
          const mayBeSparseArrTarget = !variant.notArray && (!variant.typeName || variant.typeName === 'Object' || variant.typeName === 'Array');
          if (mayBeSparseArrTarget && propKind !== 'symbol' && (propName === 'length' || isArrIdxProp)) {
            ctx.opaque.arraySparseMutated = true;
          }
          if (propKind !== 'symbol') {
            noteOpaquePropWrite(ctx, newState, val, loc, variant, propName);
          }
        }
        if (ctx && !defineOwnOnly && propName === '__proto__' && propKind !== 'symbol' &&
            valueCanIntroduceCustomProto(newState, val)) {
          if (!ctx.opaque.metaMutated && ctx.profiler) {
            profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, variant, propName, 'proto-write');
          }
          ctx.opaque.metaMutated = true;
        }
        // ECMA-262 §19.1.2-19.1.4: global value properties `NaN`, `Infinity`, and
        // `undefined` have `{ [[Writable]]: false, [[Enumerable]]: false, [[Configurable]]: false }`
        // on every realm global object (`Window` / `NodeGlobal`).
        if ((variant.domCell === 'dom:global:window' || variant.typeName === 'Window' || variant.typeName === 'NodeGlobal') &&
            propKind !== 'symbol' &&
            (propName === 'undefined' || propName === 'NaN' || propName === 'Infinity')) {
          newState = markMayThrow(newState);
          continue;
        }
        const writeDomCell = variant.domCell || globalBuiltinCell;
        if (!writeDomCell && (variant.typeName === 'Function' ||
            propName === 'window' || propName === 'document' || propName === 'nodeType') &&
            propKind !== 'symbol') {
          newState = recordOpaqueWriteSummary(ctx, newState, 'dom:__untracked_writes__', variant.typeName || '*',
            D.concrete(propName, 'string', loc), val, loc);
        }
        if (writeDomCell) {
          // ECMA-262 §20.1.2.19 et al.: built-in constructor `.prototype`
          // properties (`Object.prototype`, `Array.prototype`, `String.prototype`,
          // `Number.prototype`, `Boolean.prototype`, `Function.prototype`, ...)
          // are `{ [[Writable]]: false, [[Enumerable]]: false, [[Configurable]]: false }`.
          if (globalBuiltinCell && propKind !== 'symbol' && propName === 'prototype' &&
              builtinInstanceTypeOfCtor(ctx.typeDB, variant)) {
            newState = markMayThrow(newState);
            continue;
          }
          const needsFieldRead = !!(useWeak || (globalBuiltinCell && !defineOwnOnly && propKind !== 'symbol' &&
            (propName === 'length' || propName === 'name')));
          const cell = needsFieldRead
            ? D.overlayGetField(newState.heap, writeDomCell, propName)
            : D.overlayGetStruct(newState.heap, writeDomCell);
          // ECMA-262 §21.1.2 / §21.3.1 / §10.2.9 / §10.2.10: built-in numeric constants
          // (`Math.PI`, `Number.MAX_VALUE`, ...) and built-in constructor/function `length`/`name`
          // are non-writable data properties.
          if (globalBuiltinCell && !defineOwnOnly && propKind !== 'symbol') {
            const nonWConsts = GLOBAL_NON_WRITABLE_CONSTANTS[variant.typeName];
            if (nonWConsts && nonWConsts.has(propName)) {
              newState = markMayThrow(newState);
              continue;
            }
            if (propName === 'length' || propName === 'name') {
              const tdG2 = dbType(ctx.typeDB, variant.typeName);
              if (tdG2 && (tdG2.construct || tdG2.call || tdG2.prototypeName ||
                  builtinInstanceTypeOfCtor(ctx.typeDB, variant)) &&
                  !(cell && ((cell.absentOwn && cell.absentOwn.has(propName)) ||
                             (cell.fields && hasOwn(cell.fields, propName) && !(cell.nonWritable && cell.nonWritable.has(propName)))))) {
                newState = markMayThrow(newState);
                continue;
              }
            }
          }
          if (typeof writeDomCell === 'string' && writeDomCell.startsWith('celchild:celdoc:parsed-html:')) {
            newState = invalidateParsedDocCell(newState, writeDomCell, loc);
          }
          const oldVal = (useWeak && cell && cell.fields) ? cell.fields[propName] : undefined;
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapField(newState, writeDomCell, propName, writeVal, useWeak);
          if (cell && cell.meta && val && val.kind !== D.V.BOTTOM) {
            for (const mk in cell.meta) {
              if (!mk.startsWith('sk:')) continue;
              const pat = ctx.alloc.singletonKeyPatterns.get(mk.slice(3)) || null;
              if (!pat || strPatternMatches(pat, propName)) {
                newState = writeHeapMeta(newState, writeDomCell, mk, D.join(cell.meta[mk], val));
              }
            }
          }
          if (variant.typeName === 'DOMStringMap') {
            newState = domCellSyncDatasetWrite(newState, writeDomCell, propName, val, useWeak, ctx.typeDB);
          }
          if (isTrackedDomSubtreeCell(writeDomCell)) {
            if (propName === 'innerHTML') {
              const dh = D.domHtmlFromValue(val);
              newState = domSubtreeMutateCell(newState, writeDomCell, dh, dh ? 'replace' : 'clear', useWeak, loc, ctx);
              if (!dh) newState = domSubtreeClearChild(newState, writeDomCell, loc, ctx);
              D.noteAuxMetaRead(newState.heap, writeDomCell, D.AUX_META_IS_SUMMARY);
              const ec = D.overlayGetRaw(newState.heap, writeDomCell);
              if (!useWeak && !(ec && ec.isSummary) && materializeSafeTemplateString(val) !== null) {
                newState = domExactSetChildren(newState, writeDomCell, 'H', loc);
              } else {
                newState = domExactClearChildren(newState, writeDomCell);
              }
            } else if (propName === 'outerHTML') {
              newState = domSubtreeClearChild(newState, writeDomCell, loc, ctx);
            }
          } else if (typeof writeDomCell === 'string' && writeDomCell.startsWith('celchild:') &&
              (propName === 'innerHTML' || propName === 'outerHTML')) {
            const writeDh = D.domHtmlFromValue(val);
            if (!writeDh || writeDh.tags.size > 0) {
              if (writeDomCell.startsWith('celchild:cel:')) {
                newState = domSubtreeClearChild(
                  newState, writeDomCell.slice('celchild:'.length), loc, ctx
                );
              } else if (writeDomCell !== 'celchild:clone' &&
                  !(writeDomCell.startsWith('celchild:celdoc:') &&
                    !writeDomCell.startsWith('celchild:celdoc:parsed-html:'))) {
                newState = invalidateAllCelDomSubtreeHtml(newState, ctx, loc);
              }
            }
          } else if (propName === 'innerHTML' || propName === 'outerHTML') {
            const writeDh = D.domHtmlFromValue(val);
            if (!writeDh || writeDh.tags.size > 0) {
              newState = invalidateAttachedCelDomSubtreeHtml(newState, loc, ctx);
            }
          } else if (propName === 'body' && (writeDomCell === 'dom:global:document' ||
              (variant.typeName && D.typeChainIncludes(ctx.typeDB, variant.typeName, 'Document')))) {
            newState = writeHeapField(newState, 'dom:__attrsDirty', 'docRootReplaced', D.concrete(true, 'boolean', loc));
            newState = invalidateAllCelDomSubtreeHtml(newState, ctx, loc);
          }
          // HTML5 text-node serialization (`el.textContent = s; return el.innerHTML`):
          // escapes `&`, `<`, `>` ONLY on normal elements — does NOT escape `"` or `'`,
          // and does NOT escape AT ALL on raw-text / script-data elements (`style`,
          // `script`, `xmp`, `iframe`, `noembed`, `noframes`, `plaintext`, `noscript`).
          // Only DOM elements carrying a `domCell` serialize textContent into innerHTML
          // (never builtin prototypes or non-element globals via `globalBuiltinCell`).
          if (typeof variant.domCell === 'string' &&
              (propName === 'textContent' || propName === 'innerText') && val && val.kind !== D.V.BOTTOM) {
            if (isTrackedDomSubtreeCell(writeDomCell)) {
              newState = domSubtreeMutateCell(newState, writeDomCell, D.EMPTY_DOM_HTML, 'replace', useWeak, loc, ctx);
              D.noteAuxMetaRead(newState.heap, writeDomCell, D.AUX_META_IS_SUMMARY);
              const ec = D.overlayGetRaw(newState.heap, writeDomCell);
              if (!useWeak && !(ec && ec.isSummary)) {
                newState = domExactSetChildren(newState, writeDomCell, '', loc);
              } else {
                newState = domExactClearChildren(newState, writeDomCell);
              }
            }
            let isRawTextElem = !!(
              (variant.typeName && RAW_TEXT_DOM_TYPES.has(variant.typeName)) ||
              (typeof variant.domCell === 'string' &&
               (variant.domCell.startsWith('cel:raw:') || variant.domCell.startsWith('cel:ext:raw:')))
            );
            if (!isRawTextElem && typeof variant.domCell === 'string') {
              const selIdx = variant.domCell.lastIndexOf('sel:');
              if (selIdx !== -1) {
                const selTag = variant.domCell.slice(selIdx + 4).trim().toLowerCase();
                if (RAW_TEXT_TAG_NAMES.has(selTag)) isRawTextElem = true;
              }
            }
            let htmlEscVal = null;
            if (isRawTextElem) {
              htmlEscVal = val;
            } else {
              const vLabels = val.labels || D.EMPTY_LABELS;
              const vChain = val.assumptionIds ? val.assumptionIds.slice() : [];
              if (val.kind === D.V.CONCRETE && typeof val.value === 'string') {
                const escStr = val.value.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
                htmlEscVal = D.concrete(escStr, 'string', loc, vLabels);
                if (vChain.length > 0) htmlEscVal = D.withAssumptionIds(htmlEscVal, vChain);
              } else {
                htmlEscVal = D.opaque(vChain, 'String', loc, vLabels);
                const vf = formulaForValue(ctx, val, loc);
                if (vf && vf.expr && vf.stringResult) {
                  let ef = SMT.mkReplaceAll(vf, SMT.mkConst('&'), SMT.mkConst('&amp;'));
                  if (ef && !ef.incompatible) ef = SMT.mkReplaceAll(ef, SMT.mkConst('<'), SMT.mkConst('&lt;'));
                  if (ef && !ef.incompatible) ef = SMT.mkReplaceAll(ef, SMT.mkConst('>'), SMT.mkConst('&gt;'));
                  if (ef && !ef.incompatible) htmlEscVal = D.withFormula(htmlEscVal, ef);
                }
              }
              if (vLabels.size > 0) {
                htmlEscVal = D.withSanitizedFor(htmlEscVal, TF.textSerializationFacts(TF.factsOfValue(val)));
              }
            }
            let nextIh = htmlEscVal;
            if (useWeak) {
              const ihCell = D.overlayGetField(newState.heap, variant.domCell, 'innerHTML');
              const oldIh = (ihCell && ihCell.fields) ? ihCell.fields.innerHTML : undefined;
              if (oldIh !== undefined) nextIh = D.join(oldIh, htmlEscVal);
            }
            newState = writeHeapField(newState, variant.domCell, 'innerHTML', nextIh, useWeak);
          }
        } else {
          if ((propName === 'innerHTML' || propName === 'outerHTML') &&
              (!variant.typeName || D.typeChainIncludes(ctx.typeDB, variant.typeName, 'Node'))) {
            const writeDh = D.domHtmlFromValue(val);
            if (!writeDh || writeDh.tags.size > 0) {
              newState = invalidateAllCelDomSubtreeHtml(newState, ctx, loc);
            }
          }
          if (!registeredOnHandler) {
            const he = ctx.assumptions.raise(
              REASONS.HEAP_ESCAPE,
              'property write on opaque object — mutation not tracked',
              loc,
              { affects: propName, chain: variant.assumptionIds }
            );
            // Tainted data stored on an object of unknown origin (not a
            // platform type the TypeDB describes) has left the analysed code.
            if (!variant.typeName || !dbType(ctx.typeDB, variant.typeName)) {
              recordTaintEscape(ctx, newState, loc, {
                value: val, role: 'property', argIndex: null,
                callee: (variant.globalName || '<expr>') + '.' + propName,
                reason: REASONS.HEAP_ESCAPE, assumptionId: he.id,
              });
            }
          }
        }
      }
    }
      return newState;
    }
  }

  function maybeStampDenseOnLengthWrite(preDr, postState, obj, valReg, val, preCell) {
    if (!postState || !postState.heap || !obj || obj.kind !== D.V.OBJECT || !obj.objId) {
      return postState;
    }
    const postCell = D.overlayGetRaw(postState.heap, obj.objId);
    if (!postCell || postCell.denseUpToLength || postCell.isDomCell || postCell.frozen ||
        (postCell.kind !== 'Array' && postCell.kind !== 'Object' && postCell.kind !== 'object') ||
        (postCell.getters && hasOwn(postCell.getters, 'length')) ||
        (postCell.setters && hasOwn(postCell.setters, 'length')) ||
        D.cellMeta(postCell, 'hasAccessor')) {
      return postState;
    }
    if (!postCell.fields || !hasOwn(postCell.fields, 'length') ||
        (postCell.maybeAbsentFields && postCell.maybeAbsentFields.has('length'))) {
      return postState;
    }
    let shouldBeDense = false;
    let dependedOnPreDense = false;
    const allOwnUpTo = (limit) => {
      if (limit === 0) return true;
      if (limit < 0 || limit > 64) return false;
      for (let k = 0; k < limit; k++) {
        const ks = String(k);
        if (!hasOwn(postCell.fields, ks) ||
            (postCell.maybeAbsentFields && postCell.maybeAbsentFields.has(ks))) {
          return false;
        }
      }
      return true;
    };
    const prePrefixReg = preDr && preDr.prefix ? preDr.prefix[obj.objId] : null;
    const matchesDensePrefix = !!(prePrefixReg && valReg != null && (
      prePrefixReg === valReg ||
      (preDr.inc && preDr.inc[valReg] === prePrefixReg)
    ));
    if (matchesDensePrefix && D.isNonNegativeIntVal(val)) {
      shouldBeDense = true;
      dependedOnPreDense = true;
    } else if (val && val.kind === D.V.CONCRETE && typeof val.value === 'number' &&
        Number.isInteger(val.value) && val.value >= 0 && val.value < 4294967295) {
      if (allOwnUpTo(val.value)) {
        shouldBeDense = true;
      } else if (preCell && preCell.denseUpToLength && preCell.kind === 'Array' &&
          preCell.fields && preCell.fields.length && preCell.fields.length.kind === D.V.CONCRETE &&
          typeof preCell.fields.length.value === 'number' && val.value <= preCell.fields.length.value) {
        shouldBeDense = true;
        dependedOnPreDense = true;
      }
    } else if (val && val.kind === D.V.ONE_OF && Array.isArray(val.values) && val.values.length > 0) {
      let maxL = 0;
      let allNonNegInt = true;
      for (let vi = 0; vi < val.values.length; vi++) {
        const lv = val.values[vi];
        if (typeof lv !== 'number' || !Number.isInteger(lv) || lv < 0 || lv > 64) {
          allNonNegInt = false;
          break;
        }
        if (lv > maxL) maxL = lv;
      }
      if (allNonNegInt && allOwnUpTo(maxL)) {
        shouldBeDense = true;
      }
    }
    if (!shouldBeDense) return postState;
    if (dependedOnPreDense) D.overlayGet(postState.heap, obj.objId);
    let nextCell = Object.freeze(Object.assign({}, postCell, { denseUpToLength: true }));
    if (D.cellMeta(postCell, 'hasHoles') && matchesDensePrefix) {
      nextCell = D.cellDeleteMeta(nextCell, 'hasHoles');
      if (!nextCell.denseUpToLength) {
        nextCell = Object.freeze(Object.assign({}, nextCell, { denseUpToLength: true }));
      }
    }
    return replaceHeapCell(postState, obj.objId, nextCell, false);
  }

  function applySetProp(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const obj = D.getReg(state, instr.object);
    const val = D.getReg(state, instr.value);
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      return markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    if (!instr.propKind) {
      for (const ov of D.disjunctVariants(obj)) globalVarAliasGap(ctx, ov, instr.propName, loc, true);
    }
    let isSaveOnlyRestore = false;
    if (!instr.superProp && !instr.propKind && !instr.isDefineField &&
        typeof instr.propName === 'string' && state.heap && state.heap._readLog &&
        ctx && ctx.frame && ctx.module && ctx.step.currentFnId != null) {
      const soInfo = getSaveOnlyGetProps(getFunctionById(ctx.module, ctx.step.currentFnId));
      if (soInfo && soInfo.restoreRegs.has(instr.value)) {
        const orig = ctx.frame.saveOnlyRegOrigin ? ctx.frame.saveOnlyRegOrigin.get(instr.value) : null;
        if (orig && obj && obj.kind === D.V.OBJECT && obj.objId === orig.objId &&
            instr.propName === orig.prop &&
            !D.isDomCellKey(obj.objId) && !obj.objId.startsWith('builtin:') && !obj.objId.startsWith('env:') &&
            !(ctx.tamper && (ctx.tamper.hasProxy ||
              (ctx.tamper.hasAccessor &&
                (ctx.tamper.accessorPropWildcard || ctx.tamper.accessorPropNames.has('field\0' + instr.propName)))))) {
          const rawC = D.overlayGetRaw(state.heap, obj.objId);
          if (isCleanOwnWritableDataProp(rawC, instr.propName)) {
            isSaveOnlyRestore = true;
          }
        }
        if (!isSaveOnlyRestore && orig) {
          D.overlayGetField(state.heap, orig.objId, orig.prop);
        }
      }
    }
    const isLengthWrite = instr.propName === 'length' && !instr.propKind &&
      obj && obj.kind === D.V.OBJECT && obj.objId;
    const preDr = isLengthWrite ? state.denseRel : null;
    const preCell = isLengthWrite && state.heap ? D.overlayGetRaw(state.heap, obj.objId) : null;
    const res = writePropCore(ctx, state, obj, instr.propName, val, loc, false, instr.propKind, undefined, !!instr.isDefineField, false, isSaveOnlyRestore);
    if (!isLengthWrite) return res;
    if (res && typeof res.then === 'function') {
      return res.then((st) => maybeStampDenseOnLengthWrite(preDr, st, obj, instr.value, val, preCell));
    }
    return maybeStampDenseOnLengthWrite(preDr, res, obj, instr.value, val, preCell);
  }

  function isPurelyNumericKeyMeta(keyMetaVal) {
    if (!keyMetaVal || keyMetaVal.kind === D.V.BOTTOM) return false;
    const vs = D.disjunctVariants(keyMetaVal);
    if (vs.length === 0) return false;
    let sawNumeric = false;
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.INTERVAL) {
        sawNumeric = true;
      } else if (v.kind === D.V.OPAQUE && (v.typeName === 'Number' || v.typeName === 'BigInt')) {
        sawNumeric = true;
      } else if (v.kind === D.V.CONCRETE && (typeof v.value === 'number' || typeof v.value === 'bigint')) {
        sawNumeric = true;
      } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
          v.values.every(x => typeof x === 'number' || typeof x === 'bigint')) {
        sawNumeric = true;
      } else {
        return false;
      }
    }
    return sawNumeric;
  }

  function untrackedWriteBucket(ctx, writeTypeKey, keyMetaVal) {
    if (!keyMetaVal || keyMetaVal.kind === D.V.BOTTOM) return writeTypeKey;
    if (keyMetaVal.kind === D.V.CONCRETE &&
        (keyMetaVal.value === null || (typeof keyMetaVal.value !== 'object' && typeof keyMetaVal.value !== 'function'))) {
      return writeTypeKey + '\0e:' + String(keyMetaVal.value);
    }
    if (keyMetaVal.kind === D.V.OPAQUE) {
      if (keyMetaVal.singletonKeyId &&
          !(ctx && ctx.alloc && ctx.alloc.multiSingletonKeyIds && ctx.alloc.multiSingletonKeyIds.has(keyMetaVal.singletonKeyId))) {
        return writeTypeKey + '\0s:' + keyMetaVal.singletonKeyId;
      }
      const sp = strPatternOfKey(keyMetaVal);
      if (sp && (sp.prefix || sp.suffix)) {
        return writeTypeKey + '\0p:' + (sp.prefix || '') + '\x01' + (sp.suffix || '');
      }
    }
    if (keyMetaVal.kind === D.V.STR_PATTERN || keyMetaVal.kind === D.V.DISJUNCT) {
      const sp = strPatternOfKey(keyMetaVal);
      if (sp && (sp.prefix || sp.suffix)) {
        return writeTypeKey + '\0p:' + (sp.prefix || '') + '\x01' + (sp.suffix || '');
      }
    }
    if (isPurelyNumericKeyMeta(keyMetaVal)) {
      return writeTypeKey + '\0n';
    }
    return writeTypeKey;
  }

  function recordOpaqueWriteSummary(ctx, state, summaryCellId, writeTypeKey, key, val, loc) {
    const keyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null);
    const isUw = summaryCellId === 'dom:__untracked_writes__';
    const bucketKey = isUw
      ? untrackedWriteBucket(ctx, writeTypeKey, keyMetaVal)
      : writeTypeKey;
    let scell;
    if (isUw) {
      if (state.heap && state.heap._readLog !== undefined) {
        D.noteUntrackedWriteDelta(state.heap, bucketKey, val, keyMetaVal, D.join, ctx ? ctx.typeDB : null);
      }
      scell = D.overlayGetRaw(state.heap, summaryCellId);
    } else {
      scell = D.overlayGet(state.heap, summaryCellId);
    }
    const prevUv = scell && scell.fields ? scell.fields[bucketKey] : null;
    const nextUv = prevUv ? D.join(prevUv, val, ctx.typeDB) : val;
    markEscapedObjIds(ctx, val);
    const prevKey = scell ? D.cellMeta(scell, 'key:' + bucketKey) : null;
    const nextKey = prevUv
      ? (prevKey ? D.join(prevKey, keyMetaVal, ctx ? ctx.typeDB : null) : D.opaque([], 'String', loc))
      : keyMetaVal;
    let cur = state;
    if (isUw) {
      const baseCell = scell || Object.freeze({
        kind: 'object',
        fields: Object.freeze(Object.create(null)),
        typeName: null,
        origin: null,
        isDomCell: true,
      });
      const fPatch = Object.create(null);
      fPatch[bucketKey] = nextUv;
      const mPatch = Object.create(null);
      mPatch['key:' + bucketKey] = nextKey;
      const nextCell = D.cellPatchMaps(baseCell, { fields: fPatch, meta: mPatch });
      if (nextCell !== scell) {
        cur = replaceHeapCell(state, summaryCellId, nextCell, false);
      }
    } else {
      cur = writeHeapField(state, summaryCellId, bucketKey, nextUv);
      cur = writeHeapMeta(cur, summaryCellId, 'key:' + bucketKey, nextKey);
    }
    if (ctx && ctx.profiler && isUw) {
      profilerRecordComputedWrite(ctx.profiler, 'untrackedWrite', bucketKey, nextKey, nextUv, loc);
    }
    return cur;
  }

  function applySetGlobal(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const val = D.getReg(state, instr.value);
    const db = ctx.typeDB;
    if (db) {
      const sinkInfo = TDB.classifySinkByTypeViaDB(db, 'Window', instr.name);
      if (sinkInfo && val && val.labels && val.labels.size > 0) {
        emitTaintFlow(ctx, sinkInfo, loc, val, 'Window');
      }
      recordStringLiteralSetProp(ctx, { typeName: 'Window' }, instr.name, val, loc);
    }
    const finishSetGlobal = () => {
      if (instr.name === 'undefined' || instr.name === 'NaN' || instr.name === 'Infinity') {
        return markMayThrow(state);
      }
      markEscapedObjIds(ctx, val);
      state = markMayThrow(state);
      state = writeHeapField(state, 'dom:global:window', instr.name, val);
      return state;
    };
    const regRes = maybeRegisterOnEventHandler(ctx, state, 'Window', instr.name, val, loc);
    if (regRes && typeof regRes.then === 'function') {
      return regRes.then(finishSetGlobal);
    }
    return finishSetGlobal();
  }

  return {
    applySetGlobal,
    applySetProp,
    coerceForStringSink,
    coerceSinkArgs,
    maybeStampDenseOnLengthWrite,
    propCouldMutateDomAttrs,
    recordOpaqueWriteSummary,
    writePropCore,
  };
}

module.exports = Object.freeze({
  createSetProp,
});

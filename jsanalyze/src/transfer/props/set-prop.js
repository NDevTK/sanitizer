// transfer/props/set-prop.js — static property, computed index, and global
// assignment transfer functions, JSON-closure tracking, sink/DOM write
// mirroring, and dynamic opaque write summaries.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { OP } = require('../../ir.js');
const { REASONS } = require('../../assumptions.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');
const { noteAccessorClosures } = require('../effects.js');
const { profilerRecordPrecisionEvent } = require('../../pipeline/context.js');
const { noteArrayLengthShrunk } = require('../primitives.js');
const {
  PRIMITIVE_OPAQUE_TYPES,
  boundMethodCellKey,
  buildComputedWriteMetaPatch,
  builtinProtoHasUnknown,
  cwKeyCouldMatchProp,
  exactStrKey,
  strPatternMatches,
  strPatternOfKey,
  strPatternsCouldOverlap,
} = require('./helpers.js');

function createSetProp(deps, hooks) {
  const {
    RAW_TEXT_DOM_TYPES, RAW_TEXT_TAG_NAMES, accessorClosures, classProtoParentId, coerceObjectToPrimitive, coerceTypedArrayWriteVal, dbType, domCellSyncDatasetWrite, domPoolKindOfProp, domPoolWrite, domSubtreeMutateCell, emitTaintFlow, extractStringCandidates, formulaForValue, getFunctionById, hasOwn, implicitCallInstr, instrLoc, intrinsicDefaultParentId, invalidateAllCelDomSubtreeHtml, invokeAccessor, invokeCalleeValue, isDomMutationType, isDomStateHolder, isTrackedDomSubtreeCell, markDefiniteThrow, markDomAttrsDirty, markEscapedArgsValue, markEscapedObjIds, markMayThrow, materializeProtoTargetCell, maybeEmitDynamicDomWriteSink, maybeEmitSinkFlowForWrite, maybeRecordInnerHtmlAssignment, maybeRegisterOnEventHandler, mergeLabelSets, receiverNullishThrowKind, recordDomMutationForWrite, recordStringLiteralSetProp, recordTaintEscape, replaceHeapCell, resolveCallDescriptor, resolveProxyChain, siteObjId, unwrapPromiseValue, writeHeapCell, writeHeapField, writeHeapMap, writeHeapMeta
  } = deps;
  const {
    closureDefaultProtoId, indexKeyCouldBeSymbol, isIntrinsicGetterOnlyProp, isKeyInBoundsForDenseArray, keyCouldBeSpecial, recordProtoPollutionWrite, resolveDynRef, resolveOwnKeyRefToken, toProxyTrapKey
  } = hooks;

  function propCouldMutateDomAttrs(db, variant, propOrKey, isDynamicKey) {
    if (!variant || variant.kind !== D.V.OPAQUE) return false;
    const tn = variant.typeName;
    if (tn === 'Document' || tn === 'Window') return false;
    if (tn === 'DOMStringMap' || tn === 'CSSStyleDeclaration' ||
        tn === 'DOMTokenList' || tn === 'NamedNodeMap' || tn === 'Attr') {
      return true;
    }
    if (!tn || !db) return true;
    if (!isDynamicKey && typeof propOrKey === 'string') {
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
          if (strPatternMatches(pat, p)) return true;
        }
      }
      cur = td && td.extends ? td.extends : null;
    }
    return false;
  }

  async function coerceForStringSink(ctx, state, val, loc) {
    if (!val || !D.disjunctVariants(val).some(v => v && v.kind === D.V.OBJECT && v.objId)) {
      return { state, value: val };
    }
    const r = await coerceObjectToPrimitive(ctx, state, implicitCallInstr(ctx, 'tostr'), val, 'string', loc);
    return { state: r.state, value: (r.value && r.value.kind !== D.V.BOTTOM) ? r.value : val };
  }

  // Arguments of a call that the callee's TypeDB descriptor marks as
  // sinks, converted as the callee will convert them.
  async function coerceSinkArgs(ctx, state, instr, callee, thisValue, args, loc) {
    if (!ctx.typeDB || !args || args.length === 0) return { state, args };
    if (!args.some(a => a && D.disjunctVariants(a).some(v => v && v.kind === D.V.OBJECT && v.objId))) {
      return { state, args };
    }
    let out = null;
    for (const tv of (thisValue ? D.disjunctVariants(thisValue) : [null])) {
      const resolved = resolveCallDescriptor(ctx.typeDB, instr, callee, tv, false);
      const desc = resolved && resolved.desc;
      if (!desc || (desc.effect && desc.effect.kind === 'code-eval' && desc.effect.form === 'eval')) continue;
      // `setAttribute(name, value)`-style writers stringify the value too
      // (whether it is a sink depends on the attribute name).
      const stateValueArg = desc.domStateWrite ? desc.domStateWrite.valueArg : -1;
      for (let i = 0; i < args.length; i++) {
        const ad = (Array.isArray(desc.args) && desc.args[i]) ? desc.args[i] : (desc.restSink || null);
        if (i !== stateValueArg && (!ad || !ad.sink)) continue;
        const r = await coerceForStringSink(ctx, state, (out || args)[i], loc);
        state = r.state;
        if (r.value !== (out || args)[i]) {
          if (!out) out = args.slice();
          out[i] = r.value;
        }
      }
    }
    return { state, args: out || args };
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
    for (let ri = 0; ri < rvs.length; ri++) {
      const rv = rvs[ri];
      if (!rv) continue;
      if (rv.kind === D.V.OBJECT && rv.objId) {
        const rc = D.overlayGet(cur.heap, rv.objId);
        if (rc && rc.kind === 'Proxy') {
          const chain = resolveProxyChain(cur, rv, 'defineProperty');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            return markDefiniteThrow(ctx, cur, D.opaque([], 'TypeError', loc), loc);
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
              const r = await invokeCalleeValue(
                ctx, cur, { _id: 'proxy_defineProperty' }, tr.trap, tr.handler,
                [tr.target, keyArg, descRef], loc
              );
              cur = r.state;
            }
          }
          for (const tgt of chain.targets) {
            cur = await writePropCore(ctx, cur, tgt, propName, val, loc, multi, isSymbol ? 'symbol' : undefined, undefined, true);
          }
          continue;
        }
        cur = await writePropCore(ctx, cur, rv, propName, val, loc, baseWeak, isSymbol ? 'symbol' : undefined, undefined, true);
      } else if (((rv.kind === D.V.CLOSURE || rv.boundCall) && rv.fnCell) ||
                 (rv.kind === D.V.OPAQUE && rv.domCell)) {
        cur = await writePropCore(ctx, cur, rv, propName, val, loc, baseWeak, isSymbol ? 'symbol' : undefined, undefined, true);
      }
    }
    return cur;
  }

  async function writePropCore(ctx, state, obj, propName, val, loc, forceWeak, propKind, receiverVal, defineOwnOnly, isSelfTagRestore) {
    markEscapedArgsValue(ctx, val);
    obj = unwrapPromiseValue(obj);
    const effReceiver = receiverVal !== undefined ? unwrapPromiseValue(receiverVal) : null;
    const rawVariants = D.disjunctVariants(obj);
    const nonNullishVariants = (obj && obj.kind === D.V.DISJUNCT)
      ? rawVariants.filter(v => !(v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)))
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
          for (const pv of D.disjunctVariants(writeVal)) {
            if (pv && pv.kind === D.V.OBJECT && pv.objId) protoSet.add(pv.objId);
            else if (pv && pv.kind === D.V.CONCRETE && pv.value === null) protoSet.add(null);
          }
          const clsNow = D.overlayGet(newState.heap, variant.objId);
          if (clsNow && protoSet.size > 0) {
            const nextCls = Object.assign({}, clsNow);
            D.applyProtoSet(nextCls, protoSet, false);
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
        noteAccessorClosures(ctx, val);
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

    // 3. Private field / accessor write (`obj.#x = val`):
    if (propKind === 'private') {
      const handledBySetter = new Set();
      for (const variant of variants) {
        const setters = accessorClosures(state, variant, 'set', propName, 'private');
        if (setters.length === 0) continue;
        handledBySetter.add(variant);
        for (const setter of setters) {
          const r = await invokeAccessor(ctx, state, setter, variant, [val], loc);
          state = r.state;
        }
      }
      let newState = state;
      for (const variant of variants) {
        if (handledBySetter.has(variant)) continue;
        if (variant && variant.kind === D.V.OBJECT && variant.objId) {
          const cell = D.overlayGet(newState.heap, variant.objId);
          const oldVal = D.cellMapGet(cell, 'privates', propName);
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapMap(newState, variant.objId, 'privates', propName, writeVal);
        }
      }
      return newState;
    }

    // 4. Symbol-keyed property write (`obj[sym] = val`):
    if (propKind === 'symbol') {
      const handledBySetter = new Set();
      if (!defineOwnOnly) {
        for (const variant of variants) {
          const setters = accessorClosures(state, variant, 'set', propName, 'symbol');
          if (setters.length === 0) continue;
          handledBySetter.add(variant);
          for (const setter of setters) {
            const r = await invokeAccessor(ctx, state, setter, effReceiver || variant, [val], loc);
            state = r.state;
          }
        }
      }
      let newState = state;
      for (const variant of variants) {
        if (handledBySetter.has(variant)) continue;
        if (variant && variant.kind === D.V.OBJECT && variant.objId) {
          const cell = D.overlayGet(newState.heap, variant.objId);
          if (!defineOwnOnly && cell && cell.kind === 'Proxy') {
            const chain = resolveProxyChain(newState, variant, 'set');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              if (variants.length === 1) {
                return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
              }
              newState = markMayThrow(newState);
              continue;
            }
            if (chain.revoked) newState = markMayThrow(newState);
            const multi = useWeak || (chain.traps.length + chain.targets.length > 1);
            for (const tr of chain.traps) {
              const trapKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: propName }));
              const r = await invokeCalleeValue(
                ctx, newState, { _id: 'proxy_set' }, tr.trap, tr.handler,
                [tr.target, trapKey, val, effReceiver || tr.proxy], loc
              );
              newState = r.state;
            }
            for (const tgt of chain.targets) {
              newState = await writePropCore(ctx, newState, tgt, propName, val, loc, multi, 'symbol', effReceiver || variant);
            }
            continue;
          }
          if (!defineOwnOnly && effReceiver && effReceiver !== variant) {
            newState = await defineOwnDataPropOnReceiver(ctx, newState, effReceiver, propName, val, loc, useWeak, true);
            continue;
          }
          if (cell) {
            const isExistingOwn = !!(cell.symbols && hasOwn(cell.symbols, propName));
            if (cell.frozen || (cell.nonExtensible && !isExistingOwn)) {
              newState = markMayThrow(newState);
              continue;
            }
          }
          if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:') && ctx) {
            ctx.tamper.builtinProtoTouched = true;
          }
          const oldVal = D.cellMapGet(cell, 'symbols', propName);
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapMap(newState, variant.objId, 'symbols', propName, writeVal);
        } else if (variant && (variant.kind === D.V.CLOSURE || variant.boundCall) && variant.fnCell) {
          const cell = D.overlayGet(newState.heap, variant.fnCell);
          const oldVal = D.cellMapGet(cell, 'symbols', propName);
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapMap(newState, variant.fnCell, 'symbols', propName, writeVal);
        } else if (variant && variant.kind === D.V.BOUND_METHOD) {
          if (ctx) ctx.tamper.builtinProtoTouched = true;
          const bKey = boundMethodCellKey(variant);
          const cell = D.overlayGet(newState.heap, bKey);
          if (propName === 'any') {
            const prevAny = cell ? D.cellMeta(cell, 'anySymbol') : null;
            newState = writeHeapMeta(newState, bKey, 'anySymbol', prevAny ? D.join(prevAny, val) : val);
          } else {
            const oldVal = D.cellMapGet(cell, 'symbols', propName);
            const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
            newState = writeHeapMap(newState, bKey, 'symbols', propName, writeVal);
          }
        } else if (variant && variant.kind === D.V.OPAQUE && ctx) {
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
            if (propName === 'any') {
              const prevAny = cell ? D.cellMeta(cell, 'anySymbol') : null;
              newState = writeHeapMeta(newState, writeSymCell, 'anySymbol', prevAny ? D.join(prevAny, val) : val);
            } else {
              const oldVal = D.cellMapGet(cell, 'symbols', propName);
              const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
              newState = writeHeapMap(newState, writeSymCell, 'symbols', propName, writeVal);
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
      }
      return newState;
    }

    // 5. Ordinary string property write:
    // A host object's sink property receives the string form of the value.
    if (typeof propName === 'string' && ctx.typeDB && TDB.propIsEverASink(ctx.typeDB, propName) &&
        variants.some(v => v && v.kind === D.V.OPAQUE && v.typeName)) {
      const coerced = await coerceForStringSink(ctx, state, val, loc);
      state = coerced.state;
      val = coerced.value;
    }

    // Setter path: `o.v = x` where `v` is an accessor runs the
    // setter body with `x` bound to its parameter, so a sink
    // inside the setter fires and any `this.…` the setter writes
    // lands in the heap. Track which variants ran a setter so we
    // do NOT fall through to `writeHeapField` and shadow the setter
    // with a fake data property on subsequent writes.
    const handledBySetter = new Set();
    if (!defineOwnOnly) {
      for (const variant of variants) {
        const setters = accessorClosures(state, variant, 'set', propName, 'field');
        if (setters.length === 0) continue;
        if (!setters.mayMiss) handledBySetter.add(variant);
        for (const setter of setters) {
          const r = await invokeAccessor(ctx, state, setter, effReceiver || variant, [val], loc);
          state = r.state;
        }
      }
    }
    // D11.1 completeness gate: any syntactic innerHTML /
    // outerHTML / insertAdjacentHTML write the walker actually
    // executed — regardless of whether the receiver resolved
    // to a DOM type — lands in `ctx.walkedHtmlSites`.
    if (ctx.walkedHtmlSites &&
        (propName === 'innerHTML' ||
         propName === 'outerHTML')) {
      ctx.walkedHtmlSites.push({
        kind:    propName,
        pos:     loc.pos,
        endPos:  loc.endPos,
        file:    loc.file,
      });
    }
    // Sink classification & trace observations: iterate over every
    // receiver variant so a Disjunct of element types fires once
    // per variant that has a sink descriptor for this property name.
    let registeredOnHandler = false;
    for (const variant of variants) {
      maybeEmitSinkFlowForWrite(ctx, variant, propName, val, loc);
      maybeRecordInnerHtmlAssignment(ctx, variant, propName, val, loc);
      recordDomMutationForWrite(ctx, variant, propName, val, loc);
      recordStringLiteralSetProp(ctx, variant, propName, val, loc);
      if (variant) {
        if (variant.typeNames && variant.typeNames.size > 0) {
          for (const tn of D.allTypeNames(variant)) {
            if (variant.kind === D.V.OPAQUE || isDomMutationType(ctx, tn)) {
              if (await maybeRegisterOnEventHandler(ctx, state, tn, propName, val, loc, variant)) {
                registeredOnHandler = true;
              }
            }
          }
        } else if (variant.kind === D.V.OPAQUE ||
            (variant.typeName && isDomMutationType(ctx, variant.typeName))) {
          if (await maybeRegisterOnEventHandler(ctx, state, variant.typeName, propName, val, loc, variant)) {
            registeredOnHandler = true;
          }
        }
      }
    }
    // Tainted DOM state is also pooled, for reads that reach it by
    // another route (see "DOM state reached by another route").
    for (const variant of variants) {
      if (isDomStateHolder(ctx, variant)) {
        state = domPoolWrite(ctx, state, domPoolKindOfProp(variant, propName, false), val);
        if (propCouldMutateDomAttrs(ctx.typeDB, variant, propName, false)) {
          state = markDomAttrsDirty(state, variant, propName, false, val, ctx);
        }
      } else if (variant && variant.kind === D.V.OPAQUE &&
          (variant.typeName === 'CSSStyleDeclaration' || variant.typeName === 'DOMTokenList' ||
           variant.typeName === 'NamedNodeMap' || variant.typeName === 'Attr')) {
        state = markDomAttrsDirty(state, variant, propName, false, val, ctx);
      }
    }
    // Heap write: fan out over object-ref / domCell variants.
    // Single variant uses strong update; multi-variant Disjuncts
    // (or OneOf index keys) use weak update (`D.join(old, val)`)
    // so writing `"safe"` through an aliased pointer never wipes
    // existing taint on the other aliases.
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
          const pc = D.overlayGet(heap, pid);
          if (!pc) return true;
          stack.push(pc);
        }
      }
      return false;
    };

    let newState = state;
    for (const variant of variants) {
      if (handledBySetter.has(variant)) continue;
      if (variant && variant.kind === D.V.OBJECT) {
        const cell = typeof propName === 'string'
          ? D.overlayGetField(newState.heap, variant.objId, propName)
          : D.overlayGet(newState.heap, variant.objId);
        if (cell && typeof propName === 'string' &&
            (cell.kind === 'Array' || variant.typeName === 'Array') &&
            /^\d+$/.test(propName)) {
          D.overlayGetField(newState.heap, variant.objId, 'length');
        }
        if (!defineOwnOnly && cell && cell.kind === 'Proxy') {
          const chain = resolveProxyChain(newState, variant, 'set');
          if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
            if (variants.length === 1) {
              return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
            }
            newState = markMayThrow(newState);
            continue;
          }
          if (chain.revoked) newState = markMayThrow(newState);
          const multi = useWeak || (chain.traps.length + chain.targets.length > 1);
          for (const tr of chain.traps) {
            const r = await invokeCalleeValue(
              ctx, newState, { _id: 'proxy_set' }, tr.trap, tr.handler,
              [tr.target, D.concrete(propName, 'string', loc), val, effReceiver || tr.proxy], loc
            );
            newState = r.state;
          }
          if (propName === '__proto__' && chain.traps.length === 0) {
            const protoChain = resolveProxyChain(newState, variant, 'setPrototypeOf');
            if (protoChain.revoked && protoChain.traps.length === 0 && protoChain.targets.length === 0) {
              if (variants.length === 1) {
                return markDefiniteThrow(ctx, newState, D.opaque([], 'TypeError', loc), loc);
              }
              newState = markMayThrow(newState);
              continue;
            }
            if (protoChain.revoked) newState = markMayThrow(newState);
            const pMulti = useWeak || (protoChain.traps.length + protoChain.targets.length > 1);
            for (const tr of protoChain.traps) {
              const r = await invokeCalleeValue(
                ctx, newState, { _id: 'proxy_set_proto' }, tr.trap, tr.handler,
                [tr.target, val], loc
              );
              newState = r.state;
            }
            for (const tgt of protoChain.targets) {
              newState = await writePropCore(ctx, newState, tgt, propName, val, loc, pMulti, undefined, effReceiver || undefined);
            }
            continue;
          }
          for (const tgt of chain.targets) {
            newState = await writePropCore(ctx, newState, tgt, propName, val, loc, multi, undefined, effReceiver || variant);
          }
          continue;
        }
        // Per ECMA-262 §10.1.9.2, when `Reflect.set(target, k, v, receiver)` finds
        // no setter on `target`, the own data property write lands on `receiver`
        // via `Receiver.[[DefineOwnProperty]]` (not `Receiver.[[Set]]`).
        if (!defineOwnOnly && effReceiver && effReceiver !== variant) {
          newState = await defineOwnDataPropOnReceiver(ctx, newState, effReceiver, propName, val, loc, useWeak, false);
          continue;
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
            if (typeof variant.objId === 'string' && variant.objId.startsWith('builtin:')) ctx.tamper.builtinProtoTouched = true;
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
        newState = writeHeapField(newState, variant.objId, propName, writeVal);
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
                if (!Number.isInteger(n) || n < 0 || String(n) !== k) continue;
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
          if (Number.isInteger(idx) && idx >= 0 && String(idx) === propName) {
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
        const cell = D.overlayGet(newState.heap, variant.fnCell);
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
        const cell = D.overlayGet(newState.heap, bKey);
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
        const writeDomCell = variant.domCell || globalBuiltinCell;
        if (!writeDomCell && (variant.typeName === 'Function' ||
            propName === 'window' || propName === 'document' || propName === 'nodeType') &&
            propKind !== 'symbol') {
          newState = recordOpaqueWriteSummary(ctx, newState, 'dom:__untracked_writes__', variant.typeName || '*',
            D.concrete(propName, 'string', loc), val, loc);
        }
        if (writeDomCell) {
          const cell = D.overlayGet(newState.heap, writeDomCell);
          const oldVal = (cell && cell.fields) ? cell.fields[propName] : undefined;
          const writeVal = (useWeak && oldVal !== undefined) ? D.join(oldVal, val) : val;
          newState = writeHeapField(newState, writeDomCell, propName, writeVal);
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
              newState = domSubtreeMutateCell(newState, writeDomCell, dh, dh ? 'replace' : 'clear', useWeak, loc);
            } else if (propName === 'outerHTML') {
              newState = domSubtreeMutateCell(newState, writeDomCell, null, 'clear', useWeak, loc);
            }
          } else if (typeof writeDomCell === 'string' && writeDomCell.startsWith('celchild:') &&
              (propName === 'innerHTML' || propName === 'outerHTML')) {
            const writeDh = D.domHtmlFromValue(val);
            if (!writeDh || writeDh.tags.size > 0) {
              if (writeDomCell.startsWith('celchild:cel:')) {
                newState = domSubtreeMutateCell(
                  newState, writeDomCell.slice('celchild:'.length), null, 'clear', true, loc
                );
              } else {
                newState = invalidateAllCelDomSubtreeHtml(newState);
              }
            }
          }
          // HTML5 text-node serialization (`el.textContent = s; return el.innerHTML`):
          // escapes `&`, `<`, `>` ONLY on normal elements — does NOT escape `"` or `'`,
          // and does NOT escape AT ALL on raw-text / script-data elements (`style`,
          // `script`, `xmp`, `iframe`, `noembed`, `noframes`, `plaintext`, `noscript`).
          if ((propName === 'textContent' || propName === 'innerText') && val && val.kind !== D.V.BOTTOM) {
            if (isTrackedDomSubtreeCell(writeDomCell)) {
              newState = domSubtreeMutateCell(newState, writeDomCell, D.EMPTY_DOM_HTML, 'replace', useWeak, loc);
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
            const oldIh = (cell && cell.fields) ? cell.fields.innerHTML : undefined;
            const nextIh = (useWeak && oldIh !== undefined) ? D.join(oldIh, htmlEscVal) : htmlEscVal;
            newState = writeHeapField(newState, variant.domCell, 'innerHTML', nextIh);
          }
        } else {
          if ((propName === 'innerHTML' || propName === 'outerHTML') &&
              (!variant.typeName || D.typeChainIncludes(ctx.typeDB, variant.typeName, 'Node'))) {
            const writeDh = D.domHtmlFromValue(val);
            if (!writeDh || writeDh.tags.size > 0) {
              newState = invalidateAllCelDomSubtreeHtml(newState);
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

  async function applySetProp(ctx, state, instr) {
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
    return await writePropCore(ctx, state, obj, instr.propName, val, loc, false, instr.propKind, undefined, !!instr.isDefineField);
  }

  // A top-level `var` / function declaration IS a property of the global
  // object. The spellings the IR can see (`window.g`, `self.g`,
  // `globalThis["g"]`, top-level `this.g`) are lowered as the variable
  // itself (see global-alias.js). One that reaches the engine as a
  // property access went through a route it could not: an alias
  // (`var w = window; w.g`), a shadowed name. The variable and the
  // property are then tracked separately, which can miss a flow — say so.
  function globalVarAliasGap(ctx, obj, propName, loc, isWrite) {
    const names = ctx.module && ctx.module._globalVarNames;
    if (!names || !obj || obj.domCell !== 'dom:global:window' || typeof propName !== 'string') return null;
    if (!names.has(propName)) return null;
    return ctx.assumptions.raise(
      REASONS.UNIMPLEMENTED,
      'top-level variable `' + propName + '` is ' + (isWrite ? 'written' : 'read') +
        ' as a property of the global object through an alias — the property and the variable are tracked separately',
      loc
    );
  }


  function keyDisjointFromPattern(key, readPat, cwPat) {
    if (!cwPat) return false;
    if (readPat && !strPatternsCouldOverlap(cwPat, readPat)) return true;
    // A purely numeric key (`Interval`, `Opaque('Number')`, numeric `OneOf` or
    // `Concrete(number)`) stringifies only to characters in `[0-9.+-eEInfinityNaN]`,
    // so it can never match a write pattern whose fixed prefix/suffix contains
    // a non-numeric character (such as a jQuery expando `"jQuery..."`).
    if (key && (key.kind === D.V.INTERVAL ||
        (key.kind === D.V.OPAQUE && key.typeName === 'Number') ||
        (key.kind === D.V.CONCRETE && typeof key.value === 'number') ||
        (key.kind === D.V.ONE_OF && key.typeName === 'number'))) {
      if ((cwPat.prefix && /[^0-9.+\-eEInfinityNaN]/.test(cwPat.prefix)) ||
          (cwPat.suffix && /[^0-9.+\-eEInfinityNaN]/.test(cwPat.suffix))) {
        return true;
      }
    }
    return false;
  }

  function readOpaqueWriteSummary(ctx, state, summaryCellId, objTypeName, key, readPat) {
    if (!state.heap) return null;
    const scell = D.overlayGet(state.heap, summaryCellId);
    if (!scell || !scell.fields) return null;
    let acc = null;
    for (const ut in scell.fields) {
      if (ut === '*' || !objTypeName || ut === objTypeName ||
          D.typeChainIncludes(ctx.typeDB, objTypeName, ut) ||
          D.typeChainIncludes(ctx.typeDB, ut, objTypeName)) {
        const cwKey = D.cellMeta(scell, 'key:' + ut);
        const cwPat = cwKey ? strPatternOfKey(cwKey) : null;
        if (keyDisjointFromPattern(key, readPat, cwPat)) continue;
        const uv = scell.fields[ut];
        if (uv && uv.kind !== D.V.BOTTOM) {
          acc = acc ? D.join(acc, uv, ctx.typeDB) : uv;
        }
      }
    }
    return acc;
  }

  function recordOpaqueWriteSummary(ctx, state, summaryCellId, writeTypeKey, key, val, loc) {
    const scell = D.overlayGet(state.heap, summaryCellId);
    const prevUv = scell && scell.fields ? scell.fields[writeTypeKey] : null;
    const nextUv = prevUv ? D.join(prevUv, val, ctx.typeDB) : val;
    markEscapedObjIds(ctx, val);
    let cur = writeHeapField(state, summaryCellId, writeTypeKey, nextUv);
    const keyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null);
    const prevKey = scell ? D.cellMeta(scell, 'key:' + writeTypeKey) : null;
    const nextKey = prevUv
      ? (prevKey ? D.join(prevKey, keyMetaVal, ctx ? ctx.typeDB : null) : D.opaque([], 'String', loc))
      : keyMetaVal;
    cur = writeHeapMeta(cur, summaryCellId, 'key:' + writeTypeKey, nextKey);
    return cur;
  }

  // True iff `val` could introduce a non-plain-JSON `[[Prototype]]` when assigned
  // to `__proto__` (ECMA-262 Annex B §B.2.2.1.2 ignores primitives, and `null`,
  // plain `{}`/`[]` inheriting standard prototypes, or `jsonDecoded` objects
  // can never introduce custom constructor prototypes like Date/RegExp/Buffer).
  function valueCanIntroduceCustomProto(state, val, _seenOids, forToStringTag, diag) {
    if (!val || val.kind === D.V.BOTTOM) return false;
    const seen = _seenOids || new Set();
    const vs = D.disjunctVariants(val);
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.CONCRETE) {
        if (v.value !== null && (typeof v.value === 'object' || typeof v.value === 'function')) {
          if (diag) diag.reason = 'concrete-obj:' + typeof v.value;
          return true;
        }
        continue;
      }
      if (v.kind === D.V.ONE_OF) {
        if (Array.isArray(v.values) && v.values.some(x => x !== null && (typeof x === 'object' || typeof x === 'function'))) {
          if (diag) diag.reason = 'oneOf-obj';
          return true;
        }
        continue;
      }
      if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) continue;
      if (v.kind === D.V.OPAQUE) {
        if (v.jsonDecoded || v.jsonOrProto) continue;
        const tns = (v.typeName || (v.typeNames && v.typeNames.size > 0)) ? D.allTypeNames(v) : null;
        if (tns && tns.size > 0) {
          let allSafe = true;
          for (const tn of tns) {
            if (tn === 'String' || tn === 'Number' || tn === 'Boolean' ||
                tn === 'Symbol' || tn === 'BigInt' || tn === 'Function' ||
                tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
                tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
                tn === 'GlobalNumber' || tn === 'GlobalBoolean') continue;
            allSafe = false;
            break;
          }
          if (allSafe) continue;
        }
        if (diag) diag.reason = 'opaque:' + (v.typeName || '?');
        return true;
      }
      if (v.kind === D.V.BOUND_METHOD || v.boundCall) continue;
      if (v.kind === D.V.OBJECT && v.objId) {
        if (v.objId === 'builtin:Object.prototype' || v.objId === 'builtin:Array.prototype' ||
            v.objId === 'builtin:Function.prototype' || v.objId === 'builtin:String.prototype' ||
            v.objId === 'builtin:Number.prototype' || v.objId === 'builtin:Boolean.prototype') continue;
        if (seen.has(v.objId)) continue;
        seen.add(v.objId);
        const c = state && state.heap ? D.overlayGet(state.heap, v.objId) : null;
        if (c && (c.kind === 'Object' || c.kind === 'object' || c.kind === 'Array' ||
            c.kind === 'String' || c.kind === 'Number' || c.kind === 'Boolean') &&
            !c.classChain) {
          const cMetaClean = forToStringTag
            ? (!D.cellMeta(c, 'anySymbol') &&
               !(c.symbols && (hasOwn(c.symbols, 'toStringTag') || hasOwn(c.symbols, 'any'))) &&
               !(c.symbolGetters && (hasOwn(c.symbolGetters, 'toStringTag') || hasOwn(c.symbolGetters, 'any'))))
            : (!(c.getters && Object.keys(c.getters).length > 0) &&
               !(c.setters && Object.keys(c.setters).length > 0) &&
               !(c.symbolGetters && Object.keys(c.symbolGetters).length > 0) &&
               !(c.symbolSetters && Object.keys(c.symbolSetters).length > 0) &&
               !(c.symbols && Object.keys(c.symbols).length > 0) && !D.cellMeta(c, 'anySymbol'));
          if (cMetaClean) {
            const po = D.cellMeta(c, 'protoOpaque');
            const protoOpaqueOk = c.protoUnknown
              ? !!(po && po.kind !== D.V.BOTTOM && !valueCanIntroduceCustomProto(state, po, seen, forToStringTag, diag))
              : !(po && po.kind !== D.V.BOTTOM && valueCanIntroduceCustomProto(state, po, seen, forToStringTag, diag));
            if (protoOpaqueOk) {
              const ps = D.cellProtos(c);
              let allProtosSafe = true;
              for (let pi = 0; pi < ps.length; pi++) {
                const p = ps[pi];
                if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
                    p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
                    p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype') continue;
                if (typeof p !== 'string' || valueCanIntroduceCustomProto(state, D.objectRef(p, null, null), seen, forToStringTag, diag)) {
                  if (diag && !diag.reason) diag.reason = 'proto:' + String(p);
                  allProtosSafe = false;
                  break;
                }
              }
              if (allProtosSafe) continue;
            } else if (diag) {
              diag.reason = v.objId + '.protoOpaque(' + (diag.reason || 'unbounded') + ')';
            }
          } else if (diag) {
            const syms = c.symbols ? Object.keys(c.symbols).join(',') : '';
            diag.reason = v.objId + '.meta(syms=' + syms + ',anySym=' + !!D.cellMeta(c, 'anySymbol') + ')';
          }
        } else if (diag) {
          diag.reason = v.objId + '.kind=' + (c ? (c.kind + (c.classChain ? '+cls' : '')) : 'missing');
        }
        return true;
      }
      if (diag) diag.reason = 'kind:' + v.kind;
      return true;
    }
    return false;
  }

  function valueStaysInJsonClosure(state, val, allowProtoFn, _seenOids, diag) {
    if (!val || val.kind === D.V.BOTTOM) return true;
    const seen = _seenOids || new Set();
    const vs = D.disjunctVariants(val);
    for (let i = 0; i < vs.length; i++) {
      const vv = vs[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.CONCRETE) {
        if (vv.value !== null && (typeof vv.value === 'object' || typeof vv.value === 'function' ||
            typeof vv.value === 'symbol' || typeof vv.value === 'bigint')) {
          if (diag) diag.reason = 'concrete:' + typeof vv.value;
          return false;
        }
        continue;
      }
      if (vv.kind === D.V.ONE_OF) {
        if (!Array.isArray(vv.values) || !vv.values.every(x =>
            x === null || (typeof x !== 'object' && typeof x !== 'function' &&
            typeof x !== 'symbol' && typeof x !== 'bigint'))) {
          if (diag) diag.reason = 'oneOf-non-json';
          return false;
        }
        continue;
      }
      if (vv.kind === D.V.INTERVAL || vv.kind === D.V.STR_PATTERN) continue;
      if (allowProtoFn && (vv.kind === D.V.BOUND_METHOD || vv.boundCall)) continue;
      if (vv.kind === D.V.OPAQUE) {
        if (vv.jsonDecoded) continue;
        if (allowProtoFn && vv.jsonOrProto) continue;
        const tns = (vv.typeName || (vv.typeNames && vv.typeNames.size > 0)) ? D.allTypeNames(vv) : null;
        if (tns && tns.size > 0) {
          let allOk = true;
          for (const tn of tns) {
            if (tn === 'String' || tn === 'Number' || tn === 'Boolean') continue;
            if (allowProtoFn && (tn === 'Function' ||
                tn === 'GlobalObjectCtor' || tn === 'GlobalArrayCtor' ||
                tn === 'GlobalFunctionCtor' || tn === 'GlobalStringCtor' ||
                tn === 'GlobalNumber' || tn === 'GlobalBoolean')) continue;
            allOk = false;
            break;
          }
          if (allOk) continue;
        }
        if (diag) diag.reason = 'opaque:' + (vv.typeName || '?') + (vv.jsonOrProto ? ':JP' : '');
        return false;
      }
      if (vv.kind === D.V.OBJECT && vv.objId) {
        if (vv.objId === 'builtin:Object.prototype' || vv.objId === 'builtin:Array.prototype' ||
            vv.objId === 'builtin:Function.prototype' || vv.objId === 'builtin:String.prototype' ||
            vv.objId === 'builtin:Number.prototype' || vv.objId === 'builtin:Boolean.prototype') {
          if (allowProtoFn) continue;
          if (diag) diag.reason = 'builtin-proto:' + vv.objId;
          return false;
        }
        if (typeof vv.objId === 'string' && vv.objId.startsWith('builtin:')) {
          if (diag) diag.reason = 'builtin:' + vv.objId;
          return false;
        }
        if (seen.has(vv.objId)) continue;
        seen.add(vv.objId);
        const vc = state && state.heap ? D.overlayGet(state.heap, vv.objId) : null;
        if (!vc || vc.isDomCell) {
          if (diag) diag.reason = vv.objId + ':' + (!vc ? 'missing' : 'domCell');
          return false;
        }
        const okKind = vc.kind === 'Object' || vc.kind === 'object' || vc.kind === 'Array' ||
          (allowProtoFn && (vc.kind === 'String' || vc.kind === 'Number' || vc.kind === 'Boolean'));
        if (!okKind) {
          if (diag) diag.reason = vv.objId + '.kind=' + vc.kind;
          return false;
        }
        if (vc.classChain) {
          if (diag) diag.reason = vv.objId + '.classChain';
          return false;
        }
        if (!allowProtoFn && (vc.frozen || vc.sealed || vc.nonExtensible || vc.nonWritable ||
            (vc.nonWritableFields && vc.nonWritableFields.size > 0) ||
            (vc.meta && vc.meta.hasNonWritable))) {
          if (diag) diag.reason = vv.objId + '.nonWritableOrFrozen';
          return false;
        }
        const po = D.cellMeta(vc, 'protoOpaque');
        if (vc.protoUnknown) {
          if (!po || po.kind === D.V.BOTTOM || !valueStaysInJsonClosure(state, po, allowProtoFn, seen, diag)) {
            if (diag) diag.reason = vv.objId + '.protoOpaque->' + (diag.reason || 'unbounded');
            return false;
          }
        } else if (po && po.kind !== D.V.BOTTOM && !valueStaysInJsonClosure(state, po, allowProtoFn, seen, diag)) {
          if (diag) diag.reason = vv.objId + '.protoOpaque->' + (diag.reason || '?');
          return false;
        }
        const okTypeName = !vc.typeName || vc.typeName === 'Object' || vc.typeName === 'object' || vc.typeName === 'Array' ||
          (allowProtoFn && (vc.typeName === 'String' || vc.typeName === 'Number' || vc.typeName === 'Boolean'));
        if (!okTypeName) {
          if (diag) diag.reason = vv.objId + '.typeName=' + vc.typeName;
          return false;
        }
        if (vc.getters && Object.keys(vc.getters).length > 0) { if (diag) diag.reason = vv.objId + '.getters'; return false; }
        if (vc.setters && Object.keys(vc.setters).length > 0) { if (diag) diag.reason = vv.objId + '.setters'; return false; }
        if (vc.symbolGetters && Object.keys(vc.symbolGetters).length > 0) { if (diag) diag.reason = vv.objId + '.symbolGetters'; return false; }
        if (vc.symbolSetters && Object.keys(vc.symbolSetters).length > 0) { if (diag) diag.reason = vv.objId + '.symbolSetters'; return false; }
        if (D.cellMeta(vc, 'anySymbol')) { if (diag) diag.reason = vv.objId + '.anySymbol'; return false; }
        if (vc.symbols) {
          const sks = Object.keys(vc.symbols);
          if (sks.length > 0) {
            if (!allowProtoFn) { if (diag) diag.reason = vv.objId + '.symbols:' + sks.join(','); return false; }
            for (let si = 0; si < sks.length; si++) {
              const sk = sks[si];
              if (sk !== 'iterator' && sk !== 'unscopables' && sk !== 'hasInstance' && sk !== 'species') {
                if (diag) diag.reason = vv.objId + '.symbol:' + sk;
                return false;
              }
              if (!valueStaysInJsonClosure(state, vc.symbols[sk], true, seen, diag)) {
                if (diag) diag.reason = vv.objId + '.symbol[' + sk + ']->' + (diag.reason || '?');
                return false;
              }
            }
          }
        }
        const ps = D.cellProtoIds(vc);
        for (let pi = 0; pi < ps.length; pi++) {
          const p = ps[pi];
          if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype') continue;
          if (allowProtoFn && (p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
              p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype')) continue;
          if (typeof p !== 'string' || !valueStaysInJsonClosure(state, D.objectRef(p, null, null), allowProtoFn, seen, diag)) {
            if (diag) diag.reason = vv.objId + '.proto(' + String(p) + ')->' + (diag.reason || '?');
            return false;
          }
        }
        if (D.cellMeta(vc, 'any') && !valueStaysInJsonClosure(state, D.cellMeta(vc, 'any'), allowProtoFn, seen, diag)) {
          if (diag) diag.reason = vv.objId + '.any->' + (diag.reason || '?');
          return false;
        }
        if (D.cellMeta(vc, 'computedWrite') && !valueStaysInJsonClosure(state, D.cellMeta(vc, 'computedWrite'), allowProtoFn, seen, diag)) {
          if (diag) diag.reason = vv.objId + '.cw->' + (diag.reason || '?');
          return false;
        }
        if (vc.fields) {
          for (const fk in vc.fields) {
            if (!valueStaysInJsonClosure(state, vc.fields[fk], allowProtoFn, seen, diag)) {
              if (diag) diag.reason = vv.objId + '.field[' + fk + ']->' + (diag.reason || '?');
              return false;
            }
          }
        }
        continue;
      }
      if (diag) diag.reason = 'kind:' + vv.kind;
      return false;
    }
    return true;
  }

  function cellHasCustomProtoForMeta(state, vc, forToStringTag, diag) {
    const po = D.cellMeta(vc, 'protoOpaque');
    if (vc.protoUnknown) {
      if (!po || po.kind === D.V.BOTTOM) {
        if (vc.protoMayHaveAccessors !== false) {
          if (diag) diag.reason = 'protoUnknown(unbounded)';
          return true;
        }
      } else if (valueCanIntroduceCustomProto(state, po, null, forToStringTag, diag)) {
        if (diag) diag.reason = 'protoOpaque->' + (diag.reason || '?');
        return true;
      }
    } else if (po && po.kind !== D.V.BOTTOM && valueCanIntroduceCustomProto(state, po, null, forToStringTag, diag)) {
      if (diag) diag.reason = 'protoOpaque->' + (diag.reason || '?');
      return true;
    }
    const ps = D.cellProtoIds(vc);
    for (let pi = 0; pi < ps.length; pi++) {
      const p = ps[pi];
      if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype' ||
          p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
          p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype') continue;
      if (typeof p !== 'string' || valueCanIntroduceCustomProto(state, D.objectRef(p, null, null), null, forToStringTag, diag)) {
        if (diag) diag.reason = 'proto(' + String(p) + ')->' + (diag.reason || '?');
        return true;
      }
    }
    return false;
  }

  function cellViolatesOpaqueMeta(state, vc, diag) {
    if (!vc) return false;
    if (vc.kind === 'Proxy' || vc.classChain) { if (diag) diag.reason = vc.kind === 'Proxy' ? 'Proxy' : 'classChain'; return true; }
    if (vc.getters && Object.keys(vc.getters).length > 0) { if (diag) diag.reason = 'getters:' + Object.keys(vc.getters).join(','); return true; }
    if (vc.setters && Object.keys(vc.setters).length > 0) { if (diag) diag.reason = 'setters:' + Object.keys(vc.setters).join(','); return true; }
    if (vc.symbolGetters && Object.keys(vc.symbolGetters).length > 0) { if (diag) diag.reason = 'symbolGetters'; return true; }
    if (vc.symbolSetters && Object.keys(vc.symbolSetters).length > 0) { if (diag) diag.reason = 'symbolSetters'; return true; }
    if ((vc.symbols && Object.keys(vc.symbols).length > 0) || D.cellMeta(vc, 'anySymbol')) {
      if (diag) diag.reason = 'symbols:' + (vc.symbols ? Object.keys(vc.symbols).join(',') : 'anySymbol');
      return true;
    }
    if (vc.frozen || vc.sealed || vc.nonExtensible || vc.nonWritable ||
        (vc.nonWritableFields && vc.nonWritableFields.size > 0) ||
        (vc.meta && vc.meta.hasNonWritable)) {
      if (diag) diag.reason = 'frozenOrNonWritable';
      return true;
    }
    return cellHasCustomProtoForMeta(state, vc, false, diag);
  }

  // ECMA-262 §20.1.3.6: Object.prototype.toString / direct @@toStringTag reads
  // depend only on Proxy/exotic internal slots, own/inherited @@toStringTag
  // (or an unknown symbol), and custom [[Prototype]]s — NOT on unrelated
  // concrete symbols (e.g. @@hasInstance, @@iterator) or string getters/frozen flags.
  function cellViolatesToStringTag(state, vc, diag) {
    if (!vc) return false;
    if (vc.kind === 'Proxy' || vc.classChain) { if (diag) diag.reason = vc.kind === 'Proxy' ? 'Proxy' : 'classChain'; return true; }
    if (vc.kind && vc.kind !== 'Object' && vc.kind !== 'object' && vc.kind !== 'Array' &&
        vc.kind !== 'Function' && vc.kind !== 'String' && vc.kind !== 'Number' && vc.kind !== 'Boolean') {
      if (diag) diag.reason = 'kind=' + vc.kind;
      return true;
    }
    if (D.cellMeta(vc, 'anySymbol')) { if (diag) diag.reason = 'anySymbol'; return true; }
    if (vc.symbols && (hasOwn(vc.symbols, 'toStringTag') || hasOwn(vc.symbols, 'any'))) { if (diag) diag.reason = 'symbols:toStringTag'; return true; }
    if (vc.symbolGetters && (hasOwn(vc.symbolGetters, 'toStringTag') || hasOwn(vc.symbolGetters, 'any'))) { if (diag) diag.reason = 'symbolGetters:toStringTag'; return true; }
    return cellHasCustomProtoForMeta(state, vc, true, diag);
  }

  function registerJsonEscapedObjs(ctx, state, seen, pure) {
    if (!ctx || !seen || seen.size === 0) return;
    const idSet = pure ? ctx.opaque.jsonEscapedObjIds : ctx.opaque.jsonOrProtoEscapedObjIds;
    const lastMap = pure ? ctx.opaque.jsonEscapedLastCell : ctx.opaque.jsonOrProtoEscapedLastCell;
    if (!idSet || !lastMap) return;
    for (const oid of seen) {
      if (typeof oid !== 'string' || oid.startsWith('builtin:')) continue;
      idSet.add(oid);
      if (state && state.heap) {
        const c = D.overlayGet(state.heap, oid);
        if (c) lastMap.set(oid, c);
      }
    }
  }

  function verifyJsonEscapedHeapCells(ctx, state, loc) {
    if (!ctx || !state || !state.heap) return;
    const pureSet = ctx.opaque.jsonEscapedObjIds;
    const protoSet = ctx.opaque.jsonOrProtoEscapedObjIds;
    const checkPure = !!(pureSet && pureSet.size > 0 && (!ctx.opaque.jsonPropMutated || !ctx.opaque.metaMutated || !ctx.opaque.toStringTagMutated));
    const checkProto = !!(protoSet && protoSet.size > 0 && (!ctx.opaque.jsonOrProtoMutated || !ctx.opaque.metaMutated || !ctx.opaque.toStringTagMutated));
    if (!checkPure && !checkProto) return;
    const mkDiag = () => (ctx.profiler ? { reason: null } : null);
    if (checkPure) {
      const lastMap = ctx.opaque.jsonEscapedLastCell;
      for (const oid of Array.from(pureSet)) {
        const cur = D.overlayGet(state.heap, oid);
        if (!cur || (lastMap && lastMap.get(oid) === cur)) continue;
        if (!ctx.opaque.metaMutated) {
          const d = mkDiag();
          if (cellViolatesOpaqueMeta(state, cur, d)) {
            ctx.opaque.metaMutated = true;
            if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, oid, null, 'json-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
          }
        }
        if (!ctx.opaque.toStringTagMutated) {
          const d = mkDiag();
          if (cellViolatesToStringTag(state, cur, d)) {
            ctx.opaque.toStringTagMutated = true;
            if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, oid, null, 'json-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
          }
        }
        if (!ctx.opaque.jsonPropMutated) {
          const newlySeen = new Set();
          const d = mkDiag();
          if (valueStaysInJsonClosure(state, D.objectRef(oid, null, null), false, newlySeen, d)) {
            registerJsonEscapedObjs(ctx, state, newlySeen, true);
          } else {
            ctx.opaque.jsonPropMutated = true;
            if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropMutated', loc, oid, null, 'json-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
          }
        }
        if (lastMap) lastMap.set(oid, cur);
      }
    }
    if (checkProto) {
      const lastMap = ctx.opaque.jsonOrProtoEscapedLastCell;
      for (const oid of Array.from(protoSet)) {
        const cur = D.overlayGet(state.heap, oid);
        if (!cur || (lastMap && lastMap.get(oid) === cur)) continue;
        if (!ctx.opaque.metaMutated) {
          const d = mkDiag();
          if (cellViolatesOpaqueMeta(state, cur, d)) {
            ctx.opaque.metaMutated = true;
            if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
          }
        }
        if (!ctx.opaque.toStringTagMutated) {
          const d = mkDiag();
          if (cellViolatesToStringTag(state, cur, d)) {
            ctx.opaque.toStringTagMutated = true;
            if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
          }
        }
        if (!ctx.opaque.jsonOrProtoMutated) {
          const newlySeen = new Set();
          const d = mkDiag();
          if (valueStaysInJsonClosure(state, D.objectRef(oid, null, null), true, newlySeen, d)) {
            registerJsonEscapedObjs(ctx, state, newlySeen, false);
          } else {
            ctx.opaque.jsonOrProtoMutated = true;
            if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, oid, null, 'json-or-proto-escaped-cell' + (d && d.reason ? ' (' + d.reason + ')' : ''));
          }
        }
        if (lastMap) lastMap.set(oid, cur);
      }
    }
  }

  const _protoJsonClosureCache = new WeakMap();
  function protoCellStaysInJsonClosure(state, pid, enumOnly, allowProtoFn) {
    const h = state && state.heap;
    if (!h) return true;
    const useTrieKey = !!(h._trie && !h._mutable && (!h.own || h.own.size === 0));
    const cacheRoot = useTrieKey ? h._trie : h;
    const ver = useTrieKey ? 0 : (h._ver || 0);
    const ck = pid + '|' + (enumOnly ? '1' : '0') + '|' + (allowProtoFn ? '1' : '0');
    let entry = _protoJsonClosureCache.get(cacheRoot);
    if (entry && entry.ver === ver) {
      const hit = entry.map.get(ck);
      if (hit !== undefined) {
        if (h._readLog) {
          const ids = hit.readIds;
          for (let i = 0; i < ids.length; i++) D.overlayMarkFullRead(h, ids[i]);
        }
        return hit.ok;
      }
    } else {
      entry = { ver, map: new Map() };
      _protoJsonClosureCache.set(cacheRoot, entry);
    }
    const seen = new Set([pid]);
    const pc = D.overlayGet(h, pid);
    let ok = true;
    if (pc) {
      if ((pc.getters && Object.keys(pc.getters).length > 0) || D.cellMeta(pc, 'hasAccessor')) {
        ok = false;
      } else if (D.cellMeta(pc, 'any') && !valueStaysInJsonClosure(state, D.cellMeta(pc, 'any'), allowProtoFn, seen)) {
        ok = false;
      } else if (D.cellMeta(pc, 'computedWrite') && !valueStaysInJsonClosure(state, D.cellMeta(pc, 'computedWrite'), allowProtoFn, seen)) {
        ok = false;
      } else {
        const po = D.cellMeta(pc, 'protoOpaque');
        if (pc.protoUnknown) {
          if (!po || po.kind === D.V.BOTTOM || !valueStaysInJsonClosure(state, po, allowProtoFn, seen)) {
            ok = false;
          }
        } else if (po && po.kind !== D.V.BOTTOM && !valueStaysInJsonClosure(state, po, allowProtoFn, seen)) {
          ok = false;
        }
        if (ok) {
          const ps = D.cellProtoIds(pc);
          for (let pi = 0; pi < ps.length; pi++) {
            const p = ps[pi];
            if (p === null || p === 'builtin:Object.prototype' || p === 'builtin:Array.prototype') continue;
            if (allowProtoFn && (p === 'builtin:Function.prototype' || p === 'builtin:String.prototype' ||
                p === 'builtin:Number.prototype' || p === 'builtin:Boolean.prototype')) continue;
            if (typeof p !== 'string' || !valueStaysInJsonClosure(state, D.objectRef(p, null, null), allowProtoFn, seen)) {
              ok = false;
              break;
            }
          }
        }
        if (ok && pc.fields) {
          for (const fk in pc.fields) {
            if (enumOnly && pc.nonEnum && pc.nonEnum.has(fk)) continue;
            if (!valueStaysInJsonClosure(state, pc.fields[fk], allowProtoFn, seen)) {
              ok = false;
              break;
            }
          }
        }
      }
    }
    entry.map.set(ck, { ok, readIds: Array.from(seen) });
    return ok;
  }

  function valCouldBeJsonObj(v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    const vars = D.disjunctVariants(v);
    for (let i = 0; i < vars.length; i++) {
      const vv = vars[i];
      if (!vv || vv.kind === D.V.BOTTOM) continue;
      if (vv.kind === D.V.TOP) return true;
      if (vv.kind !== D.V.OPAQUE) continue;
      const isNonJsonObjType = (tn) => !!(tn && (
        tn === 'String' || tn === 'string' ||
        tn === 'Number' || tn === 'number' ||
        tn === 'Boolean' || tn === 'boolean' ||
        tn === 'Symbol' || tn === 'symbol' ||
        tn === 'BigInt' || tn === 'bigint' ||
        tn === 'undefined' || tn === 'null' ||
        tn === 'Function' || tn === 'RegExp' || tn === 'Date' ||
        tn === 'Map' || tn === 'Set' || tn === 'WeakMap' || tn === 'WeakSet' ||
        tn === 'Error' || tn === 'Promise' ||
        (tn.startsWith('Global') && tn.endsWith('Ctor'))
      ));
      if (vv.typeNames && vv.typeNames.size > 0) {
        let allNonObj = true;
        for (const tn of vv.typeNames) {
          if (!isNonJsonObjType(tn)) { allNonObj = false; break; }
        }
        if (allNonObj) continue;
      } else if (isNonJsonObjType(vv.typeName)) {
        continue;
      }
      return true;
    }
    return false;
  }

  function protoCellHasNoJsonObj(state, pid) {
    const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
    if (!pc) return true;
    if (D.cellMeta(pc, 'any') || D.cellMeta(pc, 'widened') ||
        D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'hasAccessor')) {
      return false;
    }
    if (pc.getters && Object.keys(pc.getters).length > 0) return false;
    if (pc.protoUnknown || pc.protos) return false;
    if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') return false;
    const cw = D.cellMeta(pc, 'computedWrite');
    if (cw && valCouldBeJsonObj(cw)) return false;
    if (pc.fields) {
      for (const fk in pc.fields) {
        if (valCouldBeJsonObj(pc.fields[fk])) return false;
      }
    }
    return true;
  }

  function nextJsonDepthForRead(ctx, state, obj, isStrictOwn) {
    const jd = obj && obj.jsonDecoded ? obj.jsonDepth : null;
    if (!jd || typeof jd.lo !== 'number' || typeof jd.hi !== 'number') return null;
    if (ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.jsonTreeMutated)) return null;
    const maxD = D.JSON_DEPTH_MAX;
    const nextLo = jd.lo >= maxD ? maxD : jd.lo + 1;
    const nextHi = (jd.hi === Infinity || jd.hi >= maxD - 1) ? Infinity : jd.hi + 1;
    if (isStrictOwn) return D.mkJsonDepth(nextLo, nextHi);
    if (!protoCellHasNoJsonObj(state, 'builtin:Object.prototype')) return null;
    if (!obj.notArray && !protoCellHasNoJsonObj(state, 'builtin:Array.prototype')) return null;
    return D.mkJsonDepth(nextLo, nextHi);
  }

  function noteOpaquePropWrite(ctx, state, val, loc, targetVal, keyVal) {
    if (!ctx || !val || val.kind === D.V.BOTTOM) return;
    // ECMA-262 §25.5.1: JSON.parse only creates ordinary Objects / Arrays, so
    // a definitely-callable opaque target (an inherited prototype method) is
    // never a JSON-decoded object; it only affects the `jsonOrProto` closure.
    const tgtMayBeJson = !(targetVal && targetVal.kind === D.V.OPAQUE &&
      targetVal.typeName === 'Function' && !targetVal.jsonDecoded &&
      !(targetVal.typeNames && targetVal.typeNames.size > 1));
    if (tgtMayBeJson && !ctx.opaque.jsonTreeMutated && valCouldBeJsonObj(val)) {
      ctx.opaque.jsonTreeMutated = true;
    }
    if (ctx.opaque.jsonPropMutated && ctx.opaque.jsonOrProtoMutated) return;
    if (tgtMayBeJson && !ctx.opaque.jsonPropMutated) {
      const seenPure = new Set();
      if (valueStaysInJsonClosure(state, val, false, seenPure)) {
        registerJsonEscapedObjs(ctx, state, seenPure, true);
      } else {
        ctx.opaque.jsonPropMutated = true;
        if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonPropMutated', loc, targetVal, keyVal, val);
      }
    }
    if (!ctx.opaque.jsonOrProtoMutated) {
      const seenProto = new Set();
      if (valueStaysInJsonClosure(state, val, true, seenProto)) {
        registerJsonEscapedObjs(ctx, state, seenProto, false);
      } else {
        ctx.opaque.jsonOrProtoMutated = true;
        if (ctx.profiler) profilerRecordPrecisionEvent(ctx.profiler, 'opaqueJsonOrProtoMutated', loc, targetVal, keyVal, val);
      }
    }
  }

  // Record a dynamic-key write onto an `OPAQUE` (DOM/host) target so expando
  // singleton keys (`sk:*`), `computedWrite` / `computedWriteKey`, and untracked
  // alias tracking stay sound across `o[k] = v`, `Object.defineProperty`,
  // `Reflect.set`, and `Object.assign`.
  function recordDynamicOpaqueWrite(ctx, state, variant, key, val, loc, isSingleDomTarget, defineOwnOnly) {
    if (!variant || (variant.kind !== D.V.OPAQUE && variant.kind !== D.V.BOUND_METHOD) || !val || val.kind === D.V.BOTTOM) return state;
    if (variant.kind === D.V.BOUND_METHOD) {
      if (ctx) {
        if (!ctx.tamper.builtinProtoTouched && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'builtinProtoTouched', loc, variant, key, 'bound-method-write');
        }
        ctx.tamper.builtinProtoTouched = true;
      }
      const bKey = boundMethodCellKey(variant);
      let cur = state;
      const dcell = D.overlayGet(cur.heap, bKey);
      const keyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null);
      const cwMetaPatch = buildComputedWriteMetaPatch(dcell, val, keyMetaVal, loc, ctx ? ctx.typeDB : null);
      const baseCell = dcell || Object.freeze({ kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: 'Function', origin: loc });
      cur = replaceHeapCell(cur, bKey, D.cellPatchMaps(baseCell, { meta: cwMetaPatch }), false);
      cur = recordOpaqueWriteSummary(ctx, cur, 'dom:__untracked_writes__', 'Function', key, val, loc);
      return cur;
    }
    let globalBuiltinCell = null;
    if (ctx && variant.typeName && variant.typeName.startsWith('Global')) {
      if (!ctx.tamper.builtinProtoTouched && ctx.profiler) {
        profilerRecordPrecisionEvent(ctx.profiler, 'builtinProtoTouched', loc, variant, key, 'global-ctor-write');
      }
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
      const isCanonArrIdxKey = (kVal) => {
        if (!kVal || kVal.kind === D.V.BOTTOM) return false;
        return D.disjunctVariants(kVal).every((kv) => {
          if (!kv || kv.kind === D.V.BOTTOM) return true;
          if (kv.kind === D.V.CONCRETE) {
            const s = typeof kv.value === 'number' ? String(kv.value) : (typeof kv.value === 'string' ? kv.value : null);
            return !!(s && /^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
          }
          if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
            return kv.values.every((x) => {
              const s = typeof x === 'number' ? String(x) : (typeof x === 'string' ? x : null);
              return !!(s && /^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
            });
          }
          if (kv.kind === D.V.INTERVAL) {
            return !!(kv.isInt && typeof kv.lo === 'number' && kv.lo >= 0 &&
              typeof kv.hi === 'number' && kv.hi <= 4294967294);
          }
          return false;
        });
      };
      const arrProtoChanged = !defineOwnOnly && mayBeArrTarget &&
        (!key || keyCouldBeSpecial(key, '__proto__', '!__proto__')) &&
        !D.disjunctVariants(val).every(vv =>
          !vv || vv.kind === D.V.BOTTOM ||
          (vv.kind === D.V.CONCRETE && (vv.value === null || (typeof vv.value !== 'object' && typeof vv.value !== 'function'))) ||
          (vv.kind === D.V.OBJECT && vv.objId === 'builtin:Array.prototype'));
      const isSymDynWrite = !!(key && D.disjunctVariants(key).some(kv =>
        kv && (kv.kind === D.V.TOP ||
          (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' &&
           !(kv.symbolName === 'toStringTag' && val && val.kind === D.V.CONCRETE && val.value === undefined)))));
      const isToStringTagDynWrite = !!(key && D.disjunctVariants(key).some(kv =>
        kv && (kv.kind === D.V.TOP ||
          (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol' &&
           (!kv.symbolName || kv.symbolName === 'any' || kv.symbolName === 'toStringTag') &&
           !(kv.symbolName === 'toStringTag' && val && val.kind === D.V.CONCRETE && val.value === undefined)))));
      const isProtoDynWrite = !defineOwnOnly && (!key || keyCouldBeSpecial(key, '__proto__', '!__proto__'));
      const protoCustomDynWrite = isProtoDynWrite && valueCanIntroduceCustomProto(state, val);
      const protoCustomTagDynWrite = isProtoDynWrite && valueCanIntroduceCustomProto(state, val, null, true);
      if (protoCustomDynWrite || isSymDynWrite) {
        if (!ctx.opaque.metaMutated && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'opaqueMetaMutated', loc, variant, key, 'dyn-write');
        }
        ctx.opaque.metaMutated = true;
      }
      if (isToStringTagDynWrite || protoCustomTagDynWrite) {
        if (!ctx.opaque.toStringTagMutated && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'opaqueToStringTagMutated', loc, variant, key, 'dyn-write');
        }
        ctx.opaque.toStringTagMutated = true;
      }
      if (mayBeArrTarget && (arrProtoChanged || !isCanonArrIdxKey(key))) {
        if (!ctx.opaque.arrayNonIdxMutated && ctx.profiler) {
          profilerRecordPrecisionEvent(ctx.profiler, 'opaqueArrayNonIdxMutated', loc, variant, key, 'dyn-write');
        }
        ctx.opaque.arrayNonIdxMutated = true;
      }
      const mayBeSparseArrTarget = !variant.notArray && (!variant.typeName || variant.typeName === 'Object' || variant.typeName === 'Array');
      if (mayBeSparseArrTarget) {
        const keyCouldBeLenOrIdx = !key || D.disjunctVariants(key).some((kv) => {
          if (!kv || kv.kind === D.V.BOTTOM) return false;
          if (kv.kind === D.V.CONCRETE) {
            if (typeof kv.value === 'symbol') return false;
            if (kv.value !== null && (typeof kv.value === 'object' || typeof kv.value === 'function')) return true;
            const s = String(kv.value);
            return s === 'length' || (/^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
          }
          if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values) && kv.values.length > 0) {
            return kv.values.some((x) => {
              if (typeof x === 'symbol') return false;
              if (x !== null && (typeof x === 'object' || typeof x === 'function')) return true;
              const s = String(x);
              return s === 'length' || (/^(?:0|[1-9]\d*)$/.test(s) && Number(s) < 4294967295);
            });
          }
          if (kv.kind === D.V.INTERVAL) {
            return !(Number.isFinite(kv.hi) && kv.hi < 0) && !(Number.isFinite(kv.lo) && kv.lo >= 4294967295);
          }
          if (kv.kind === D.V.OPAQUE && (kv.typeName === 'Boolean' || kv.typeName === 'Symbol')) return false;
          return true;
        });
        if (keyCouldBeLenOrIdx) ctx.opaque.arraySparseMutated = true;
      }
      noteOpaquePropWrite(ctx, state, val, loc, variant, key);
    }
    let cur = state;
    const writeDomCell = variant.domCell || globalBuiltinCell;
    if (writeDomCell) {
      const writeSkId = (key && key.singletonKeyId &&
        !(ctx && ctx.alloc && ctx.alloc.multiSingletonKeyIds.has(key.singletonKeyId)))
        ? key.singletonKeyId : null;
      const domWritePat = strPatternOfKey(key);
      const dcell = D.overlayGet(cur.heap, writeDomCell);
      const keyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null);
      const cwMetaPatch = buildComputedWriteMetaPatch(dcell, val, keyMetaVal, loc, ctx ? ctx.typeDB : null);
      const baseDomCell = dcell || Object.freeze({ kind: 'Object', fields: Object.freeze(Object.create(null)), typeName: variant.typeName || 'Object', isDomCell: true, origin: loc });
      cur = replaceHeapCell(cur, writeDomCell, D.cellPatchMaps(baseDomCell, { meta: cwMetaPatch }), false);
      if (dcell && dcell.meta) {
        for (const mk in dcell.meta) {
          if (!mk.startsWith('sk:')) continue;
          const existingSid = mk.slice(3);
          if (writeSkId && isSingleDomTarget && existingSid === writeSkId) continue;
          const existingPat = ctx && ctx.alloc ? ctx.alloc.singletonKeyPatterns.get(existingSid) : null;
          if (strPatternsCouldOverlap(existingPat, domWritePat)) {
            cur = writeHeapMeta(cur, writeDomCell, mk, D.join(dcell.meta[mk], val));
          }
        }
      }
      if (writeSkId && isSingleDomTarget) {
        cur = writeHeapMeta(cur, writeDomCell, 'sk:' + writeSkId, val);
      }
      if (isTrackedDomSubtreeCell(writeDomCell) &&
          (cwKeyCouldMatchProp(key, 'innerHTML') || cwKeyCouldMatchProp(key, 'outerHTML'))) {
        cur = domSubtreeMutateCell(cur, writeDomCell, null, 'clear', true, loc);
      } else if (typeof writeDomCell === 'string' && writeDomCell.startsWith('celchild:') &&
          (cwKeyCouldMatchProp(key, 'innerHTML') || cwKeyCouldMatchProp(key, 'outerHTML'))) {
        if (writeDomCell.startsWith('celchild:cel:')) {
          cur = domSubtreeMutateCell(cur, writeDomCell.slice('celchild:'.length), null, 'clear', true, loc);
        } else {
          cur = invalidateAllCelDomSubtreeHtml(cur);
        }
      }
      if ((isDomStateHolder(ctx, variant) || variant.typeName === 'CSSStyleDeclaration' ||
          variant.typeName === 'DOMTokenList' || variant.typeName === 'NamedNodeMap' ||
          variant.typeName === 'Attr') && propCouldMutateDomAttrs(ctx.typeDB, variant, key, true)) {
        const mayHitHtmlOrId = cwKeyCouldMatchProp(key, 'id') ||
          cwKeyCouldMatchProp(key, 'innerHTML') || cwKeyCouldMatchProp(key, 'outerHTML');
        cur = markDomAttrsDirty(cur, variant, mayHitHtmlOrId ? 'id' : null, false, val, ctx);
      }
    } else if (ctx) {
      if ((!variant.typeName || D.typeChainIncludes(ctx.typeDB, variant.typeName, 'Node')) &&
          (cwKeyCouldMatchProp(key, 'innerHTML') || cwKeyCouldMatchProp(key, 'outerHTML'))) {
        const writeDh = D.domHtmlFromValue(val);
        if (!writeDh || writeDh.tags.size > 0) {
          cur = invalidateAllCelDomSubtreeHtml(cur);
        }
      }
      if ((isDomStateHolder(ctx, variant) || variant.typeName === 'CSSStyleDeclaration' ||
          variant.typeName === 'DOMTokenList' || variant.typeName === 'NamedNodeMap' ||
          variant.typeName === 'Attr') && propCouldMutateDomAttrs(ctx.typeDB, variant, key, true)) {
        cur = markDomAttrsDirty(cur, variant, null, false, val, ctx);
      }
      cur = recordOpaqueWriteSummary(ctx, cur, 'dom:__untracked_writes__', variant.typeName || '*', key, val, loc);
    }
    return cur;
  }

  // ECMA-262 §B.2.2.1.2 / §10.1.2: a dynamic write `o[k] = v` that may hit
  // `k === "__proto__"` on an ordinary object inheriting the Annex B
  // `Object.prototype.__proto__` setter (no own `__proto__`, not null-proto,
  // not %Object.prototype% itself — an immutable-prototype exotic object) may
  // replace `o.[[Prototype]]` with any object/null variant of `v`; opaque or
  // function variants make it unknown (`protoOpaque` bounds it when known).
  // Primitives are ignored by the setter. The update is weak (the key may
  // differ), so the spec-default [[Prototype]] is kept alongside.
  function applyDynamicProtoSetter(ctx, cur, variant, cell, key, val, loc, cellIdOverride) {
    const targetId = cellIdOverride || variant.objId;
    if (targetId === 'builtin:Object.prototype' || cell.nullProto ||
        (cell.fields && hasOwn(cell.fields, '__proto__')) ||
        !keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
      return cur;
    }
    const addedProtos = [];
    let addUnknown = false;
    let addOpaque = null;
    let addMayHaveAccessors = false;
    let hasSelfCycle = false;
    for (const pv of D.disjunctVariants(unwrapPromiseValue(val))) {
      if (!pv) continue;
      if (pv.kind === D.V.CONCRETE && pv.value === null) {
        addedProtos.push(null);
      } else if (pv.kind === D.V.OBJECT && pv.objId) {
        if (pv.objId === targetId) {
          hasSelfCycle = true;
          if (cell && cell.isSummary) addedProtos.push(pv.objId);
        } else {
          addedProtos.push(pv.objId);
        }
      } else if (pv.kind === D.V.TOP || pv.kind === D.V.OPAQUE || pv.kind === D.V.CLOSURE || pv.kind === D.V.BOUND_METHOD) {
        if (pv.kind === D.V.OPAQUE && (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) &&
            [...D.allTypeNames(pv)].every(tn => PRIMITIVE_OPAQUE_TYPES.has(tn))) continue;
        addUnknown = true;
        if (pv.kind !== D.V.TOP) addOpaque = addOpaque ? D.join(addOpaque, pv, ctx.typeDB) : pv;
        if (!(pv.kind === D.V.OPAQUE && (pv.jsonDecoded || pv.typeName === 'Date' || pv.typeName === 'RegExp'))) {
          addMayHaveAccessors = true;
        }
      }
    }
    if (hasSelfCycle) cur = markMayThrow(cur);
    if (addedProtos.length === 0 && !addUnknown) return cur;
    const curCell = D.overlayGet(cur.heap, targetId);
    if (!curCell || curCell.frozen || curCell.nonExtensible || curCell.kind === 'Proxy') return cur;
    const protoSet = new Set(D.cellProtos(curCell));
    const hadExplicit = protoSet.size > 0 || !!curCell.protoUnknown;
    if (!hadExplicit) {
      let dp = cellIdOverride ? closureDefaultProtoId(ctx, variant) : intrinsicDefaultParentId(ctx.typeDB, targetId);
      if (dp === undefined) dp = classProtoParentId(cur, targetId);
      if (dp === undefined) {
        dp = (curCell.kind === 'Array' || variant.typeName === 'Array') ? 'builtin:Array.prototype' : 'builtin:Object.prototype';
      }
      protoSet.add(dp);
    }
    const sizeBefore = protoSet.size;
    for (let pi = 0; pi < addedProtos.length; pi++) protoSet.add(addedProtos[pi]);
    const unknownBefore = !!curCell.protoUnknown;
    const prevPoBefore = unknownBefore ? D.cellMeta(curCell, 'protoOpaque') : null;
    const opaqueAlreadyCovered = !addUnknown || (unknownBefore && (
      !prevPoBefore ||
      (addOpaque && D.leq(addOpaque, prevPoBefore, ctx.typeDB))
    ));
    if (protoSet.size === sizeBefore && !addUnknown) return cur;
    if (protoSet.size === sizeBefore && hadExplicit && opaqueAlreadyCovered) return cur;
    const nextObj = Object.assign({}, curCell);
    const nextUnknown = unknownBefore || addUnknown;
    const nextMayAcc = (unknownBefore && curCell.protoMayHaveAccessors !== false) || (addUnknown && addMayHaveAccessors);
    D.applyProtoSet(nextObj, protoSet, nextUnknown, nextMayAcc ? undefined : false);
    if (addUnknown) {
      const prevPo = D.cellMeta(curCell, 'protoOpaque');
      const unbounded = !addOpaque || (unknownBefore && !prevPo);
      const nm = Object.assign(Object.create(null), nextObj.meta || null);
      if (unbounded) delete nm.protoOpaque;
      else nm.protoOpaque = prevPo ? D.join(prevPo, addOpaque, ctx.typeDB) : addOpaque;
      if (Object.keys(nm).length > 0) nextObj.meta = Object.freeze(nm);
      else delete nextObj.meta;
    }
    return replaceHeapCell(cur, targetId, Object.freeze(nextObj), false);
  }

  async function applySetIndex(ctx, state, instr) {
    const loc = instrLoc(ctx, instr);
    const obj = unwrapPromiseValue(D.getReg(state, instr.object));
    let key = D.getReg(state, instr.key);
    const val = D.getReg(state, instr.value);
    if (key && key.kind === D.V.OBJECT && key.objId) {
      const kr = await coerceObjectToPrimitive(ctx, state, instr, key, 'string', loc);
      state = kr.state;
      if (kr.value && kr.value !== key) key = kr.value;
    }
    // Snapshot pre-write dynIdx entry BEFORE heap mutations run: within a
    // block `state` is transient (`!state._frozen`), so `writeHeapField`/
    // `writeHeapMeta` invalidate `state.dynIdx` in-place during the loop below.
    const preORef = resolveDynRef(ctx, state, instr.object);
    const preKRef = resolveDynRef(ctx, state, instr.key);
    const preDynKey = (state.dynIdx && preORef && preKRef) ? (preORef.key + '\0' + preKRef.key) : null;
    const prevDynEntry = preDynKey ? state.dynIdx[preDynKey] : null;
    if (prevDynEntry && preDynKey && ctx && ctx.walk.entryDynIdxKeys && ctx.walk.entryDynIdxKeys.has(preDynKey)) {
      ctx.walk.entryDynIdxHit = true;
    }
    const nullThrow = receiverNullishThrowKind(obj);
    if (nullThrow === 'definite') {
      return markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
    }
    if (nullThrow === 'may') state = markMayThrow(state);
    markEscapedArgsValue(ctx, val);
    const defineOwnOnly = !!instr.isDefineField;
    if (instr.isProtoMethod || instr.accessorKind) {
      const isSymKey = !!(key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol');
      const rawKeys = isSymKey
        ? [key.symbolName || 'any']
        : extractStringCandidates(key);
      if (rawKeys.length > 0) {
        const weak = rawKeys.length > 1 || (isSymKey && !key.symbolName);
        let propKind;
        if (instr.isProtoMethod) {
          if (isSymKey) {
            propKind = instr.accessorKind === 'get' ? 'protoSymbolGetter'
              : (instr.accessorKind === 'set' ? 'protoSymbolSetter' : 'protoSymbol');
          } else {
            propKind = instr.accessorKind === 'get' ? 'protoGetter'
              : (instr.accessorKind === 'set' ? 'protoSetter' : 'proto');
          }
        } else if (isSymKey) {
          propKind = instr.accessorKind === 'get' ? 'symbolGetter'
            : (instr.accessorKind === 'set' ? 'symbolSetter' : 'symbol');
        } else {
          propKind = instr.accessorKind === 'get' ? 'getter'
            : (instr.accessorKind === 'set' ? 'setter' : undefined);
        }
        for (let ki = 0; ki < rawKeys.length; ki++) {
          state = await writePropCore(ctx, state, obj, rawKeys[ki], val, loc, weak, propKind);
        }
        return state;
      }
    }
    const findCorrelatedCopySource = (st) => {
      if (!st || !st.dynIdx || !instr || instr.key == null || instr.value == null) return null;
      const kRefCopy = resolveDynRef(ctx, st, instr.key);
      if (!kRefCopy || !kRefCopy.key) return null;
      const kSuffix = '\0' + kRefCopy.key;
      for (const dk in st.dynIdx) {
        if (!dk.endsWith(kSuffix)) continue;
        const de = st.dynIdx[dk];
        if (!de || de.partial || de.specialOnly) continue;
        if (!Array.isArray(de.sameValRegs) || de.sameValRegs.indexOf(instr.value) === -1) continue;
        if (!Array.isArray(de.coveredObjIds) || de.coveredObjIds.length !== 1) continue;
        const cid = de.coveredObjIds[0];
        if (typeof cid === 'string' && !cid.startsWith('prim:') && !cid.startsWith('ctor:') &&
            !cid.startsWith('bm:') && cid !== 'fn:jp' &&
            cid !== D.OPAQUE_JSON_COV_ID && cid !== D.OPAQUE_JSON_OR_PROTO_COV_ID) {
          return cid;
        }
      }
      return null;
    };
    const exactKStr = exactStrKey(key);
    if (exactKStr !== null) {
      return await writePropCore(ctx, state, obj, exactKStr, val, loc, false, undefined, undefined, defineOwnOnly);
    }
    if (key && key.kind === D.V.ONE_OF && Array.isArray(key.values) && key.values.length > 0) {
      // Fast batch write when receiver is a single plain heap object or closure
      // without setters/Proxy/freeze (avoids O(|fields| * |keys|) repeated cell copies).
      const variants = D.disjunctVariants(obj);
      if (!defineOwnOnly && variants.length === 1 && variants[0]) {
        const v0 = variants[0];
        const cellId = (v0.kind === D.V.OBJECT && v0.objId)
          ? v0.objId
          : (((v0.kind === D.V.CLOSURE || v0.boundCall) && v0.fnCell) ? v0.fnCell : null);
        if (cellId && !String(cellId).startsWith('builtin:')) {
          const cell = D.overlayGet(state.heap, cellId);
          if (!cell || (cell.kind !== 'Proxy' && cell.kind !== 'Array' && cell.kind !== 'URL' &&
              cell.kind !== 'TypedArray' && cell.kind !== 'ArrayBuffer' && cell.kind !== 'DataView' &&
              cell.kind !== 'Map' && cell.kind !== 'Set' &&
              !cell.frozen && !cell.nonExtensible && !cell.nonWritable)) {
            let hasSetter = false;
            for (let ki = 0; ki < key.values.length; ki++) {
              const ksCheck = String(key.values[ki]);
              if (ksCheck === '__proto__' || (cell && cell.setters && hasOwn(cell.setters, ksCheck))) {
                hasSetter = true; break;
              }
            }
            if (!hasSetter) {
              const baseCell = cell || Object.freeze({
                kind: 'object',
                fields: Object.freeze(Object.create(null)),
                typeName: null,
                origin: null,
              });
              const oldFields = baseCell.fields || Object.create(null);
              const isOrdinaryTarget = !baseCell.getters && !baseCell.setters &&
                !D.cellMeta(baseCell, 'hasAccessor') && !baseCell.sealed;
              const corrSrcId = isOrdinaryTarget ? findCorrelatedCopySource(state) : null;
              const corrSrcCell = corrSrcId ? D.overlayGet(state.heap, corrSrcId) : null;
              const corrSrcValid = !!(corrSrcId && corrSrcCell && corrSrcCell.fields &&
                corrSrcCell.kind !== 'Proxy' && !corrSrcCell.getters &&
                !D.cellMeta(corrSrcCell, 'hasAccessor'));
              const corrSrcPlain = !!(corrSrcValid && !corrSrcCell.protoUnknown &&
                D.cellProtos(corrSrcCell).length === 0 &&
                !D.cellMeta(corrSrcCell, 'computedWrite') &&
                !D.cellMeta(corrSrcCell, 'any') &&
                !D.cellMeta(corrSrcCell, 'opaqueSource'));
              const isRoundTripCopy = !!(corrSrcValid && cell && corrSrcId !== cellId &&
                corrSrcCell.copiedFrom && !corrSrcCell.copiedFromBroken &&
                corrSrcCell.copiedFrom.srcId === cellId &&
                corrSrcCell.copiedFrom.fields === baseCell.fields &&
                !corrSrcCell.protoUnknown && D.cellProtos(corrSrcCell).length === 0);
              const keyProvenOwnOfSrc = !!(corrSrcValid && key.ownKeyOf && key.ownKeyOf.has(corrSrcId));
              const valMayBeUndef = !!(isRoundTripCopy && !keyProvenOwnOfSrc &&
                D.disjunctVariants(val).some(vv => !vv || vv.kind === D.V.TOP ||
                  (vv.kind === D.V.CONCRETE && vv.value === undefined) ||
                  (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.indexOf(undefined) !== -1) ||
                  (vv.kind === D.V.OPAQUE && (!vv.typeName || vv.typeName === 'Undefined'))));
              const canSetCopiedFrom = !!(corrSrcValid && corrSrcId !== cellId && !isRoundTripCopy &&
                !baseCell.copiedFromBroken && (baseCell.kind === 'Object' || baseCell.kind === 'object') &&
                ((baseCell.copiedFrom && baseCell.copiedFrom.srcId === corrSrcId &&
                  baseCell.copiedFrom.fields === corrSrcCell.fields) ||
                 (!baseCell.copiedFrom && D.isCellSubsetOfFields(baseCell, corrSrcCell.fields))));
              const wasSubsetPlain = !!(canSetCopiedFrom && !baseCell.copiedFrom && D.isCellSubsetOfFields(baseCell, corrSrcCell.fields));
              const nf = Object.create(null);
              let anyChanged = false;
              let lastPrev = undefined;
              let lastWriteV = undefined;
              let lastJoined = undefined;
              for (let ki = 0; ki < key.values.length; ki++) {
                const ks = String(key.values[ki]);
                let writeV = val;
                if (corrSrcValid) {
                  if (isRoundTripCopy && hasOwn(oldFields, ks) &&
                      !(baseCell.maybeAbsentFields && baseCell.maybeAbsentFields.has(ks))) {
                    if (!valMayBeUndef) {
                      writeV = oldFields[ks];
                    } else if (D.OBJECT_PROTO_KEYS.indexOf(ks) === -1) {
                      writeV = D.join(oldFields[ks], D.concrete(undefined, undefined, loc));
                    }
                  } else if (hasOwn(corrSrcCell.fields, ks)) {
                    const defOwnOnSrc = !(corrSrcCell.maybeAbsentFields && corrSrcCell.maybeAbsentFields.has(ks)) ||
                      keyProvenOwnOfSrc;
                    if (defOwnOnSrc) {
                      writeV = corrSrcCell.fields[ks];
                    } else if (corrSrcPlain && D.OBJECT_PROTO_KEYS.indexOf(ks) === -1) {
                      writeV = D.join(corrSrcCell.fields[ks], D.concrete(undefined, undefined, loc));
                    }
                  }
                }
                const prev = hasOwn(nf, ks) ? nf[ks] : oldFields[ks];
                if (prev === undefined) {
                  nf[ks] = writeV;
                  anyChanged = true;
                } else if (prev === writeV) {
                  // No-op for this key.
                } else if (prev === lastPrev && writeV === lastWriteV) {
                  if (lastJoined !== prev) {
                    nf[ks] = lastJoined;
                    anyChanged = true;
                  }
                } else {
                  lastPrev = prev;
                  lastWriteV = writeV;
                  lastJoined = D.join(prev, writeV);
                  if (lastJoined !== prev) {
                    nf[ks] = lastJoined;
                    anyChanged = true;
                  }
                }
              }
              const alreadySameCopyMeta = !!(canSetCopiedFrom && baseCell.copiedFrom &&
                baseCell.copiedFrom.srcId === corrSrcId &&
                baseCell.copiedFrom.fields === corrSrcCell.fields);
              if (!anyChanged && (!canSetCopiedFrom || alreadySameCopyMeta) && cell) {
                return state;
              }
              const extraProps = canSetCopiedFrom
                ? { copiedFrom: Object.freeze({ srcId: corrSrcId, fields: corrSrcCell.fields }), copiedFromBroken: false }
                : null;
              const patched = D.cellPatchMaps(baseCell, anyChanged ? { fields: nf } : null, extraProps);
              return replaceHeapCell(state, cellId, patched, !!(wasSubsetPlain && key.values.length > 1));
            }
          }
        }
      }
      let cur = state;
      for (const kv of key.values) {
        cur = await writePropCore(ctx, cur, obj, String(kv), val, loc, true, undefined, undefined, defineOwnOnly);
      }
      return cur;
    }
    // Symbol property writes (`obj[Symbol.iterator] = fn`, `obj[Symbol.toStringTag] = "Tag"`):
    // per ECMA-262, Symbol keys occupy a disjoint key space and can NEVER
    // overwrite string or array-index properties on `obj`.
    if (key && key.kind === D.V.OPAQUE && key.typeName === 'Symbol') {
      let isSelfTagRestore = false;
      if (key.symbolName === 'toStringTag' && instr && instr.object != null && instr.value != null &&
          ctx && ctx.module && ctx.step.currentFnId) {
        const protoHasTag = (pid) => {
          const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
          return !!(pc && ((pc.symbols && hasOwn(pc.symbols, 'toStringTag')) || D.cellMeta(pc, 'anySymbol')));
        };
        if (!protoHasTag('builtin:Object.prototype') && !protoHasTag('builtin:Array.prototype')) {
          const curFn = getFunctionById(ctx.module, ctx.step.currentFnId);
          if (curFn && curFn.cfg && curFn.cfg.blocks) {
            const findDef = (reg) => {
              let curR = reg;
              const seenR = new Set();
              while (curR != null && !seenR.has(curR)) {
                seenR.add(curR);
                let found = null;
                for (const [, blk] of curFn.cfg.blocks) {
                  if (!blk || !blk.instructions) continue;
                  for (let ii = 0; ii < blk.instructions.length; ii++) {
                    if (blk.instructions[ii] && blk.instructions[ii].dest === curR) {
                      found = blk.instructions[ii];
                      break;
                    }
                  }
                  if (found) break;
                }
                if (!found) return { reg: curR, def: null };
                if (found.op === OP.COPY && found.src != null) { curR = found.src; continue; }
                return { reg: curR, def: found };
              }
              return { reg: curR, def: null };
            };
            const valInfo = findDef(instr.value);
            if (valInfo.def && valInfo.def.op === OP.GET_INDEX && valInfo.def.object != null && valInfo.def.key != null) {
              const targetObjReg = findDef(instr.object).reg;
              const readObjReg = findDef(valInfo.def.object).reg;
              const readKeyVal = D.getReg(state, valInfo.def.key);
              if (targetObjReg === readObjReg &&
                  readKeyVal && readKeyVal.kind === D.V.OPAQUE &&
                  readKeyVal.typeName === 'Symbol' && readKeyVal.symbolName === 'toStringTag') {
                isSelfTagRestore = true;
              }
            }
          }
        }
      }
      return await writePropCore(ctx, state, obj, key.symbolName || 'any', val, loc, !key.symbolName, 'symbol', undefined, defineOwnOnly, isSelfTagRestore);
    }
    if (key && key.kind === D.V.DISJUNCT && Array.isArray(key.variants)) {
      const symVars = [];
      const nonSymVars = [];
      for (let ki = 0; ki < key.variants.length; ki++) {
        const kv = key.variants[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        if (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') symVars.push(kv);
        else nonSymVars.push(kv);
      }
      if (symVars.length > 0) {
        const symWeak = nonSymVars.length > 0 || symVars.length > 1;
        for (let si = 0; si < symVars.length; si++) {
          const sv = symVars[si];
          state = await writePropCore(ctx, state, obj, sv.symbolName || 'any', val, loc, symWeak || !sv.symbolName, 'symbol', undefined, defineOwnOnly);
        }
        if (nonSymVars.length === 0) return state;
        const restKey = nonSymVars.length === 1 ? nonSymVars[0] : D.disjunct(nonSymVars, key.provenance);
        const restExact = exactStrKey(restKey);
        if (restExact !== null) {
          return await writePropCore(ctx, state, obj, restExact, val, loc, true, undefined, undefined, defineOwnOnly);
        }
        if (restKey && restKey.kind === D.V.ONE_OF && Array.isArray(restKey.values) && restKey.values.length > 0) {
          let curD = state;
          for (const kv of restKey.values) {
            curD = await writePropCore(ctx, curD, obj, String(kv), val, loc, true, undefined, undefined, defineOwnOnly);
          }
          return curD;
        }
        key = restKey;
      }
    }

    // Unresolved / interval / opaque key: raise assumption and
    // conservatively perform a weak write onto reachable heap
    // cells so taint written via `arr[idx] = h` is never dropped.
    ctx.assumptions.raise(
      REASONS.UNIMPLEMENTED,
      'computed index write with unresolved target or key — may-be lattice did not narrow the dispatch',
      loc
    );
    const keyIsNumeric = !!(key && (key.kind === D.V.INTERVAL ||
      (key.kind === D.V.OPAQUE && key.typeName === 'Number')));
    let cur = state;
    if (!keyIsNumeric && indexKeyCouldBeSymbol(ctx, cur, key)) {
      let symTarget = obj;
      if (!defineOwnOnly && cur && cur.heap) {
        const nonProxyVars = D.disjunctVariants(obj).filter(v => {
          if (!v || v.kind !== D.V.OBJECT || !v.objId) return true;
          const c = D.overlayGet(cur.heap, v.objId);
          return !(c && c.kind === 'Proxy');
        });
        symTarget = nonProxyVars.length === 0
          ? null
          : (nonProxyVars.length === 1 ? nonProxyVars[0] : D.disjunct(nonProxyVars, loc));
      }
      if (symTarget) {
        cur = await writePropCore(ctx, cur, symTarget, 'any', val, loc, true, 'symbol', undefined, defineOwnOnly);
      }
    }
    const objVariants = D.disjunctVariants(obj).slice();
    const seenProxyIds = new Set();
    const isSingleDomTarget = objVariants.length === 1;
    let cachedKeyMetaVal = null;
    const getKeyMetaVal = () => cachedKeyMetaVal || (cachedKeyMetaVal = D.coercePropertyKeyForMeta(key, loc, ctx ? ctx.typeDB : null));
    for (let ovi = 0; ovi < objVariants.length; ovi++) {
      const variant = objVariants[ovi];
      if (!variant) continue;
      if (variant.kind === D.V.BOUND_METHOD) {
        cur = recordDynamicOpaqueWrite(ctx, cur, variant, key, val, loc, isSingleDomTarget);
        continue;
      }
      if (variant.kind === D.V.OPAQUE) {
        if (!variant.domCell && variant.typeName && PRIMITIVE_OPAQUE_TYPES.has(variant.typeName) &&
            !builtinProtoHasUnknown(cur, variant.typeName)) {
          cur = markMayThrow(cur);
          continue;
        }
        if (!keyIsNumeric && variant.typeName) {
          maybeEmitDynamicDomWriteSink(ctx, variant, val, loc, '<dynamic>');
        }
        cur = recordDynamicOpaqueWrite(ctx, cur, variant, key, val, loc, isSingleDomTarget);
        continue;
      }
      const isFnDynTarget = (variant.kind === D.V.CLOSURE || !!variant.boundCall) && !!variant.fnCell;
      if (variant.kind !== D.V.OBJECT && !isFnDynTarget) continue;
      const targetId = isFnDynTarget ? variant.fnCell : variant.objId;
      let cell = D.overlayGet(cur.heap, targetId);
      if (!defineOwnOnly && !isFnDynTarget && cell && cell.kind === 'Proxy') {
        if (seenProxyIds.has(targetId)) continue;
        seenProxyIds.add(targetId);
        const chain = resolveProxyChain(cur, variant, 'set');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          if (objVariants.length === 1) {
            return markDefiniteThrow(ctx, cur, D.opaque([], 'TypeError', loc), loc);
          }
          cur = markMayThrow(cur);
          continue;
        }
        if (chain.revoked) cur = markMayThrow(cur);
        const trapKey = toProxyTrapKey(ctx, cur, key, loc);
        for (const tr of chain.traps) {
          const r = await invokeCalleeValue(
            ctx, cur, { _id: 'proxy_set' }, tr.trap, tr.handler,
            [tr.target, trapKey, val, tr.proxy], loc
          );
          cur = r.state;
        }
        for (const tgt of chain.targets) {
          const tgtVars = D.disjunctVariants(tgt);
          for (let ti = 0; ti < tgtVars.length; ti++) objVariants.push(tgtVars[ti]);
        }
        continue;
      }
      if (isFnDynTarget && !cell) {
        cell = Object.freeze({
          kind: 'object',
          fields: Object.freeze(Object.create(null)),
          typeName: 'Function',
          origin: loc,
        });
        cur = writeHeapCell(cur, targetId, cell);
      } else if (typeof targetId === 'string' && targetId.startsWith('builtin:')) {
        ctx.tamper.builtinProtoTouched = true;
        if (!cell) {
          cell = Object.freeze({
            kind: 'Object',
            fields: Object.freeze(Object.create(null)),
            typeName: 'Object',
            origin: null,
          });
          cur = writeHeapCell(cur, targetId, cell);
        }
      }
      if (!cell || !cell.fields) continue;
      if (cell.frozen) {
        cur = markMayThrow(cur);
        continue;
      }
      if (typeof targetId === 'string' && targetId.startsWith('builtin:') && !cell.nonExtensible) {
        recordProtoPollutionWrite(ctx, targetId, variant, null, key, val, loc);
      }
      const isArr = !isFnDynTarget && (cell.kind === 'Array' || variant.typeName === 'Array');
      const isTypedArr = !isFnDynTarget && cell.kind === 'TypedArray';
      let wroteAny = false;
      if (isArr && (D.cellMeta(cell, 'splitSource') || D.cellMeta(cell, 'splitSep'))) {
        const curCell = D.overlayGet(cur.heap, targetId);
        if (curCell) {
          cell = D.cellDeleteMeta(curCell, 'splitSource', 'splitSep');
          cur = replaceHeapCell(cur, targetId, cell, false);
        }
      }
      const propagateTypedArrayBufAny = (st, c, cId, elemVal) => {
        if (!c || c.kind !== 'TypedArray' || !c.fields || !c.fields.buffer ||
            c.fields.buffer.kind !== D.V.OBJECT || !c.fields.buffer.objId) {
          return st;
        }
        const bc = D.overlayGet(st.heap, c.fields.buffer.objId);
        if (!bc || bc.kind !== 'ArrayBuffer') return st;
        const bPrevAny = D.cellMeta(bc, 'any');
        const bNextAny = bPrevAny ? D.join(bPrevAny, elemVal) : elemVal;
        const wVal = D.concrete(cId, 'string', loc);
        const bPrevW = D.cellMeta(bc, 'writer');
        const bNextW = bPrevW ? D.join(bPrevW, wVal) : wVal;
        return replaceHeapCell(st, c.fields.buffer.objId, D.cellPatchMaps(bc, {
          meta: { any: bNextAny, writer: bNextW },
        }), true);
      };
      const keyProvenInBounds = isArr && isKeyInBoundsForDenseArray(ctx, cell, targetId, instr.object, key);
      if (key && key.kind === D.V.INTERVAL) {
        const ivWriteVal = isTypedArr ? coerceTypedArrayWriteVal(cell, val, loc) : val;
        let nf = null;
        let lastPrev = undefined;
        let lastJoined = undefined;
        for (const k in cell.fields) {
          const n = Number(k);
          if (!Number.isFinite(n) || !Number.isInteger(n) || String(n) !== k) continue;
          if (n < key.lo || n > key.hi) continue;
          if (cell.nonWritable && cell.nonWritable.has(k)) { cur = markMayThrow(cur); continue; }
          const prev = cell.fields[k];
          let nextV;
          if (prev === ivWriteVal) nextV = prev;
          else if (prev === lastPrev) nextV = lastJoined;
          else { lastPrev = prev; lastJoined = D.join(prev, ivWriteVal); nextV = lastJoined; }
          if (nextV !== prev) {
            if (!nf) nf = Object.create(null);
            nf[k] = nextV;
          }
          wroteAny = true;
        }
        if (nf) {
          cell = D.cellPatchMaps(cell, { fields: nf });
          cur = replaceHeapCell(cur, targetId, cell, false);
        }
        if (cell.nonExtensible) {
          cur = markMayThrow(cur);
        } else {
          if (!wroteAny) {
            const slot = Number.isFinite(key.lo) && key.lo >= 0 ? String(Math.floor(key.lo)) : '0';
            const prev = cell.fields[slot];
            cur = writeHeapField(cur, targetId, slot, prev ? D.join(prev, ivWriteVal) : ivWriteVal);
          }
          if (isTypedArr) {
            const prevTaAny = D.cellMeta(cell, 'any');
            cur = writeHeapMeta(cur, targetId, 'any', prevTaAny ? D.join(prevTaAny, ivWriteVal) : ivWriteVal);
            cur = propagateTypedArrayBufAny(cur, cell, targetId, ivWriteVal);
          }
          if (isArr && !keyProvenInBounds) {
            const curCellH = D.overlayGet(cur.heap, targetId);
            if (curCellH && !D.cellMeta(curCellH, 'hasHoles')) {
              cur = replaceHeapCell(cur, targetId, D.cellWithMeta(curCellH, 'hasHoles', D.concrete(true, 'boolean', loc)), false);
            }
          }
        }
      } else {
        const isOrdinaryCopyTarget = !isArr && !isTypedArr && cell &&
          (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Function') &&
          !cell.getters && !cell.setters && !D.cellMeta(cell, 'hasAccessor') &&
          !cell.nonExtensible && !cell.frozen && !cell.sealed &&
          !(cell.nonWritable && cell.nonWritable.size > 0);
        const corrSrcId = isOrdinaryCopyTarget ? findCorrelatedCopySource(cur) : null;
        const corrSrcCell = corrSrcId ? D.overlayGet(cur.heap, corrSrcId) : null;
        const isDirectSelfCopy = !!(corrSrcId && corrSrcId === targetId && corrSrcCell === cell);
        const copiedFromSnap = (corrSrcId && corrSrcId !== targetId && corrSrcCell &&
          corrSrcCell.kind !== 'Proxy' && !corrSrcCell.getters && !D.cellMeta(corrSrcCell, 'hasAccessor') &&
          !corrSrcCell.protoUnknown && D.cellProtos(corrSrcCell).length === 0 &&
          corrSrcCell.copiedFrom && !corrSrcCell.copiedFromBroken &&
          corrSrcCell.copiedFrom.fields) ? corrSrcCell.copiedFrom : null;
        const isRoundTripCopy = !!(copiedFromSnap && copiedFromSnap.srcId === targetId &&
          copiedFromSnap.fields === cell.fields);
        const subsetCopyMeta = (() => {
          if (!isOrdinaryCopyTarget || !corrSrcId || corrSrcId === targetId || !corrSrcCell ||
              !corrSrcCell.fields || corrSrcCell.kind === 'Proxy' || corrSrcCell.getters ||
              D.cellMeta(corrSrcCell, 'hasAccessor') || isRoundTripCopy || cell.copiedFromBroken) {
            return null;
          }
          if (cell.kind !== 'Object' && cell.kind !== 'object') return null;
          const samePrevCopy = !!(cell.copiedFrom &&
            cell.copiedFrom.srcId === corrSrcId &&
            cell.copiedFrom.fields === corrSrcCell.fields);
          if (samePrevCopy) return cell.copiedFrom;
          if (cell.copiedFrom || !D.isCellSubsetOfFields(cell, corrSrcCell.fields)) return null;
          return Object.freeze({ srcId: corrSrcId, fields: corrSrcCell.fields });
        })();
        const targetRefTok = (isDirectSelfCopy && resolveOwnKeyRefToken && instr && instr.object != null)
          ? resolveOwnKeyRefToken(ctx, cur, instr.object, false) : null;
        const keyProvenOwnOfTarget = !!(isDirectSelfCopy && key &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && (
            kv.ownKeyOf.has(targetId) || (targetRefTok && kv.ownKeyOf.has(targetRefTok))
          )));
        const keyProvenOwnOfSrc = !!(copiedFromSnap && key &&
          D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(corrSrcId)));
        const valMayBeUndef = !!(copiedFromSnap && !keyProvenOwnOfSrc &&
          D.disjunctVariants(val).some(vv => !vv || vv.kind === D.V.TOP ||
            (vv.kind === D.V.CONCRETE && vv.value === undefined) ||
            (vv.kind === D.V.ONE_OF && Array.isArray(vv.values) && vv.values.indexOf(undefined) !== -1) ||
            (vv.kind === D.V.OPAQUE && (!vv.typeName || vv.typeName === 'Undefined'))));
        const preserveExistingFields = isDirectSelfCopy || (isRoundTripCopy && !valMayBeUndef) ||
          !!(subsetCopyMeta && (!cell.fields || Object.keys(cell.fields).every(
            fk => hasOwn(corrSrcCell.fields, fk) && cell.fields[fk] === corrSrcCell.fields[fk] &&
              !(corrSrcCell.maybeAbsentFields && corrSrcCell.maybeAbsentFields.has(fk))
          )));
        const skipComputedWrite = (isDirectSelfCopy && keyProvenOwnOfTarget) ||
          (isRoundTripCopy && !valMayBeUndef && keyProvenOwnOfSrc);
        if (skipComputedWrite) {
          // ECMA-262 §10.1.8 / §10.1.9: on an ordinary object with no
          // accessors/non-writable fields, `obj[k] = obj[k]` (or `obj[k] = sub[k]`
          // where every own property of `sub` equals `obj`'s current snapshot)
          // for a proven own key `k` cannot alter any existing property or add
          // a new own property.
          if (!defineOwnOnly) {
            cur = applyDynamicProtoSetter(ctx, cur, variant, cell, key, val, loc, isFnDynTarget ? targetId : null);
          }
        } else {
          const effWriteVal = (isRoundTripCopy && valMayBeUndef) ? D.concrete(undefined, undefined, loc) : val;
          if (!preserveExistingFields) {
            const writeKeyPat = strPatternOfKey(key);
            const taElemVal = isTypedArr ? coerceTypedArrayWriteVal(cell, effWriteVal, loc) : null;
            let nf = null;
            let lastPrev = undefined;
            let lastWriteV = undefined;
            let lastJoined = undefined;
            for (const k in cell.fields) {
              if (isArr && k === 'length') continue;
              if (writeKeyPat && !strPatternMatches(writeKeyPat, k)) continue;
              if (!cwKeyCouldMatchProp(key, k)) continue;
              if (!defineOwnOnly && isIntrinsicGetterOnlyProp(cell, k)) { cur = markMayThrow(cur); continue; }
              if (cell.nonWritable && cell.nonWritable.has(k)) { cur = markMayThrow(cur); continue; }
              let kWriteVal;
              if (copiedFromSnap && hasOwn(copiedFromSnap.fields, k)) {
                const snapV = copiedFromSnap.fields[k];
                if (!valMayBeUndef) {
                  kWriteVal = snapV;
                } else if (D.OBJECT_PROTO_KEYS.indexOf(k) === -1) {
                  kWriteVal = D.join(snapV, D.concrete(undefined, undefined, loc));
                } else {
                  kWriteVal = val;
                }
              } else {
                kWriteVal = (isTypedArr && /^\d+$/.test(k)) ? taElemVal : effWriteVal;
              }
              const prev = cell.fields[k];
              let nextV;
              if (prev === kWriteVal) nextV = prev;
              else if (prev === lastPrev && kWriteVal === lastWriteV) nextV = lastJoined;
              else {
                lastPrev = prev;
                lastWriteV = kWriteVal;
                lastJoined = D.join(prev, kWriteVal);
                nextV = lastJoined;
              }
              if (nextV !== prev) {
                if (!nf) nf = Object.create(null);
                nf[k] = nextV;
              }
              wroteAny = true;
            }
            if (nf) {
              cell = D.cellPatchMaps(cell, { fields: nf });
              cur = replaceHeapCell(cur, targetId, cell, false);
            }
          }
          if (cell.nonExtensible) {
            cur = markMayThrow(cur);
          } else if (isArr) {
            if (!wroteAny) cur = writeHeapField(cur, targetId, '0', val);
            const prevAny = D.cellMeta(cell, 'any');
            cur = writeHeapMeta(cur, targetId, 'any', prevAny ? D.join(prevAny, val) : val);
            const keyMayBeNonIdx = !key || !D.disjunctVariants(key).every(kv => {
              if (!kv || kv.kind === D.V.BOTTOM) return true;
              if (kv.kind === D.V.INTERVAL) return true;
              if (kv.kind === D.V.CONCRETE) {
                return typeof kv.value === 'number' ||
                  (typeof kv.value === 'string' && /^(?:0|[1-9]\d*)$/.test(kv.value) && Number(kv.value) < 4294967295);
              }
              if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
                return kv.values.every(x => typeof x === 'number' ||
                  (typeof x === 'string' && /^(?:0|[1-9]\d*)$/.test(x) && Number(x) < 4294967295));
              }
              if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') return true;
              if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string') &&
                  !(kv.typeNames && kv.typeNames.size > 1) && kv.sanitizedFor && kv.sanitizedFor.has('arr-idx')) return true;
              return false;
            });
            if (keyMayBeNonIdx) {
              const curArrCell = D.overlayGet(cur.heap, targetId) || cell;
              const keyMetaVal = getKeyMetaVal();
              const cwMetaPatch = buildComputedWriteMetaPatch(curArrCell, val, keyMetaVal, loc, ctx ? ctx.typeDB : null);
              const cwCell = D.cellPatchMaps(curArrCell, { meta: cwMetaPatch });
              cur = replaceHeapCell(cur, targetId, cwCell, false);
            }
            if (!keyProvenInBounds) {
              cur = writeHeapMeta(cur, targetId, 'hasHoles', D.concrete(true, 'boolean', loc));
            }
            const curLen = cell.fields.length;
            const minLen = (curLen && curLen.kind === D.V.CONCRETE && typeof curLen.value === 'number' && curLen.value >= 0)
              ? curLen.value
              : ((curLen && curLen.kind === D.V.INTERVAL && Number.isFinite(curLen.lo) && curLen.lo >= 0) ? curLen.lo : 0);
            cur = writeHeapField(cur, targetId, 'length', D.interval(minLen, Infinity, loc, undefined, true));
            if (!defineOwnOnly && keyMayBeNonIdx) cur = applyDynamicProtoSetter(ctx, cur, variant, cell, key, val, loc);
          } else {
            let taKeyMayBeNonIdx = true;
            if (isTypedArr) {
              const taElemVal = coerceTypedArrayWriteVal(cell, effWriteVal, loc);
              const prevTaAny = D.cellMeta(cell, 'any');
              cur = writeHeapMeta(cur, targetId, 'any', prevTaAny ? D.join(prevTaAny, taElemVal) : taElemVal);
              cur = propagateTypedArrayBufAny(cur, cell, targetId, taElemVal);
              taKeyMayBeNonIdx = !key || !D.disjunctVariants(key).every(kv => {
                if (!kv || kv.kind === D.V.BOTTOM) return true;
                if (kv.kind === D.V.INTERVAL) return true;
                if (kv.kind === D.V.CONCRETE) {
                  return typeof kv.value === 'number' ||
                    (typeof kv.value === 'string' && /^(?:0|[1-9]\d*)$/.test(kv.value) && Number(kv.value) < 4294967295);
                }
                if (kv.kind === D.V.ONE_OF && Array.isArray(kv.values)) {
                  return kv.values.every(x => typeof x === 'number' ||
                    (typeof x === 'string' && /^(?:0|[1-9]\d*)$/.test(x) && Number(x) < 4294967295));
                }
                if (kv.kind === D.V.OPAQUE && kv.typeName === 'Number') return true;
                if (kv.kind === D.V.OPAQUE && (kv.typeName === 'String' || kv.typeName === 'string') &&
                    !(kv.typeNames && kv.typeNames.size > 1) && kv.sanitizedFor && kv.sanitizedFor.has('arr-idx')) return true;
                return false;
              });
            }
            if (!isTypedArr || taKeyMayBeNonIdx) {
              const curObjCell = D.overlayGet(cur.heap, targetId) || cell;
              const prevCw = D.cellMeta(curObjCell, 'computedWrite');
              const keyMetaVal = getKeyMetaVal();
              const cwWriteVal = preserveExistingFields ? val : effWriteVal;
              const cwCorrSrcValid = !!(corrSrcId && corrSrcId !== targetId && corrSrcCell && corrSrcCell.fields &&
                corrSrcCell.kind !== 'Proxy' && !corrSrcCell.getters && !D.cellMeta(corrSrcCell, 'hasAccessor'));
              const cwCorrSrcProtos = cwCorrSrcValid ? D.cellProtos(corrSrcCell) : null;
              const cwCorrSrcNoCustomProto = !!(cwCorrSrcValid && !corrSrcCell.protoUnknown &&
                (cwCorrSrcProtos.length === 0 || (cwCorrSrcProtos.length === 1 && cwCorrSrcProtos[0] === null)));
              const cwCorrSrcPlain = !!(cwCorrSrcNoCustomProto &&
                !D.cellMeta(corrSrcCell, 'computedWrite') &&
                !D.cellMeta(corrSrcCell, 'any') &&
                !D.cellMeta(corrSrcCell, 'opaqueSource'));
              const cwKeyOwnOfSrc = !!(cwCorrSrcValid && key &&
                D.disjunctVariants(key).every(kv => kv && kv.ownKeyOf && kv.ownKeyOf.has(corrSrcId)));
              let nextCwCopiedFrom;
              if (cwCorrSrcPlain) {
                if (!prevCw) {
                  nextCwCopiedFrom = Object.freeze({
                    srcId: corrSrcId,
                    fields: corrSrcCell.fields,
                    maybeAbsentFields: corrSrcCell.maybeAbsentFields || null,
                    keyOwnOnly: cwKeyOwnOfSrc,
                    nullProto: !!(corrSrcCell.nullProto && !corrSrcCell.protoUnknown),
                  });
                } else if (curObjCell.cwCopiedFrom &&
                    curObjCell.cwCopiedFrom.srcId === corrSrcId &&
                    curObjCell.cwCopiedFrom.fields === corrSrcCell.fields) {
                  const mergedOwn = !!(curObjCell.cwCopiedFrom.keyOwnOnly && cwKeyOwnOfSrc);
                  nextCwCopiedFrom = (mergedOwn === !!curObjCell.cwCopiedFrom.keyOwnOnly)
                    ? curObjCell.cwCopiedFrom
                    : Object.freeze({
                        srcId: corrSrcId,
                        fields: corrSrcCell.fields,
                        maybeAbsentFields: corrSrcCell.maybeAbsentFields || null,
                        keyOwnOnly: mergedOwn,
                        nullProto: !!curObjCell.cwCopiedFrom.nullProto,
                      });
                }
              }
              const cwMetaPatch = buildComputedWriteMetaPatch(curObjCell, cwWriteVal, keyMetaVal, loc, ctx ? ctx.typeDB : null);
              const extraCp = (subsetCopyMeta || nextCwCopiedFrom) ? {} : null;
              if (subsetCopyMeta) {
                extraCp.copiedFrom = subsetCopyMeta;
                extraCp.copiedFromBroken = false;
              }
              if (nextCwCopiedFrom) {
                extraCp.cwCopiedFrom = nextCwCopiedFrom;
              }
              const cwCell = D.cellPatchMaps(curObjCell, { meta: cwMetaPatch }, extraCp);
              cur = replaceHeapCell(cur, targetId, cwCell, false);
              const prevOmit = D.cellMeta(cell, 'restOmit');
              if (prevOmit && prevOmit.kind === D.V.CONCRETE && typeof prevOmit.value === 'string') {
                const parts = prevOmit.value.split('\0').filter(Boolean);
                const kept = parts.filter(ok => !cwKeyCouldMatchProp(keyMetaVal, ok));
                if (kept.length !== parts.length) {
                  const curCellO = D.overlayGet(cur.heap, targetId);
                  if (curCellO) {
                    const patchedO = kept.length > 0
                      ? D.cellWithMeta(curCellO, 'restOmit', D.concrete('\0' + kept.join('\0') + '\0', 'string', loc))
                      : D.cellDeleteMeta(curCellO, 'restOmit');
                    cur = replaceHeapCell(cur, targetId, patchedO, false);
                  }
                }
              }
              if (defineOwnOnly && keyCouldBeSpecial(key, '__proto__', '!__proto__')) {
                cur = writeHeapMeta(cur, targetId, 'definedOwnProto', D.concrete(true, 'boolean', loc));
              } else if (!defineOwnOnly) {
                cur = applyDynamicProtoSetter(ctx, cur, variant, cell, key, val, loc, isFnDynTarget ? targetId : null);
              }
            }
          }
        }
      }
    }
    if (!defineOwnOnly) {
      const oRef = resolveDynRef(ctx, cur, instr.object);
      const kRef = resolveDynRef(ctx, cur, instr.key);
      const meta = D.dynIdxKeyAndMeta(
        ctx, cur, obj, key,
        oRef, kRef,
        true, val, prevDynEntry ? prevDynEntry.val : null,
        false, prevDynEntry ? prevDynEntry.coveredObjIds : null
      );
      if (meta) {
        cur = D.setDynIdx(cur, meta.dynKey, {
          val: meta.storeVal || val,
          objIds: meta.objIds,
          coveredObjIds: meta.coveredObjIds,
          partial: meta.partial,
          regs: meta.regs,
          cells: meta.cells,
        });
        if (ctx) ctx.step.preservedOpaqueDynKey = meta.dynKey;
      }
    }
    return cur;
  }

  async function applySetGlobal(ctx, state, instr) {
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
    await maybeRegisterOnEventHandler(ctx, state, 'Window', instr.name, val, loc);
    markEscapedObjIds(ctx, val);
    state = markMayThrow(state);
    state = writeHeapField(state, 'dom:global:window', instr.name, val);
    return state;
  }

  return {
    applySetGlobal,
    applySetIndex,
    applySetProp,
    cellHasCustomProtoForMeta,
    coerceForStringSink,
    coerceSinkArgs,
    globalVarAliasGap,
    keyDisjointFromPattern,
    nextJsonDepthForRead,
    noteOpaquePropWrite,
    protoCellStaysInJsonClosure,
    readOpaqueWriteSummary,
    recordDynamicOpaqueWrite,
    valueStaysInJsonClosure,
    verifyJsonEscapedHeapCells,
    writePropCore,
  };
}

module.exports = Object.freeze({
  createSetProp,
});

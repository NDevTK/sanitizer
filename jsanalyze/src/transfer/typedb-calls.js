// transfer/typedb-calls.js — TypeDB-driven call return resolution, call-effect
// writes, taint-escape recording, code-from-data assumptions, and value-to-SMT
// formula / string-candidate extraction.
//
// Extracted from `src/transfer.js` and wired via the shared frozen
// `TransferRegistry` view (`deps`). Strictly iterative; zero catch clauses.

'use strict';

const D = require('../domain.js');
const SMT = require('../smt.js');
const TDB = require('../typedb.js');
const TF = require('../taint-facts.js');
const { REASONS } = require('../assumptions.js');
const { compileDynamicFunction } = require('../ir.js');
const { formulaOf, applySmtCallOp } = require('./operators.js');
const { cwKeyCouldMatchProp } = require('./props/helpers.js');
const {
  isEmptyAttrSelectorList,
  materializeSafeTemplateString,
  buildExactDetachedTree,
  evaluateSelectorOnDetachedTree,
} = require('./detached-dom.js');

function createTypedbCalls(deps) {
  const {
    RAW_TEXT_TAG_NAMES,
    EPHEMERAL_SOURCE_LABELS,
    hasOwn,
    dbType,
    mergeLabelSets,
    unwrapPromiseValue,
    collectReachableHeapTaint,
    iteratedElementTypeForValue,
    siteObjId,
    resolveDomIndexTagSet,
    intersectTagSets,
    resolveSelectorElementTypes,
    allocSourceSym,
    recordSourceDelivery,
    domCellKey,
    domStateField,
    domCellRead,
    readTypeToSort,
    sourceLabelToReason,
    extractValueFormula,
    attributeTaintSources,
    resolveCallDescriptor,
    isClosedShapeCell,
    writeHeapField,
    writeHeapMeta,
    domPoolWrite,
    domAttrFallbackRead,
    domCellSyncAttrWrite,
    domCellDeleteAttr,
    canonicalDomCell,
    isTrackedDomSubtreeCell,
    domSubtreeInitCell,
    domSubtreeMutateCell,
    domSubtreeClearChild,
    domSubtreeLinkChild,
    domExactClearChildren,
    domExactSetChildren,
    domParsedDocSeedBody,
    invalidateParsedDocCell,
    readTrackedDomSubtreeHtml,
    domHtmlOfNodeValue,
    invalidateAllCelDomSubtreeHtml,
    invalidateAttachedCelDomSubtreeHtml,
    extractRequiredTopLevelSelectorPredicates,
    isValidCssSelectorList,
    isDetachedCelCell,
    markDomDocDirty,
    attachDomSubtreeNamedEffects,
    isStaticDocQueryEmpty,
    markDomAttrsDirty,
    flushDetachedAnchorSubtree,
  } = deps;

  // --- Taint escapes -------------------------------------------------------
  //
  // A tainted value handed to code the analysis cannot see — an
  // unresolved callee, a function from a module that was not provided,
  // a property of an object of unknown origin — has LEFT the analysed
  // program. Whether it reaches a sink there is unknowable, so it is
  // neither a finding nor nothing: it is recorded as a first-class
  // `TaintEscape` on the trace (`trace.taintEscapes`), tied to the
  // soundness assumption raised at the same site.
  //
  // One record per (site, role, argument index); later arrivals at the
  // same site merge their sources and disjoin their path.
  function describeCallee(instr, callee, thisValue) {
    if (instr && instr.calleeName) return instr.calleeName;
    const m = (instr && instr.methodName) || (callee && callee.unknownMemberName) || null;
    if (m) {
      const recv = thisValue
        ? (thisValue.globalName || thisValue.typeName || null)
        : null;
      return (recv ? recv : '<expr>') + '.' + m;
    }
    if (callee && callee.globalName) return callee.globalName;
    return '<expr>';
  }

  function recordTaintEscape(ctx, state, loc, spec) {
    if (ctx.taintEnabled === false || !ctx.taintEscapes) return;
    const raw = spec.value;
    if (!raw || raw.kind === D.V.BOTTOM) return;
    // The value itself, or — for a container — an Opaque summarising
    // every label reachable through it.
    let carrier = unwrapPromiseValue(raw);
    if (!carrier.labels || carrier.labels.size === 0 ||
        carrier.kind === D.V.OBJECT || carrier.kind === D.V.DISJUNCT) {
      const reached = collectReachableHeapTaint(state, [raw]);
      if (reached.labels.size === 0) return;
      carrier = D.opaque(reached.chainIds, null,
        (raw.provenance && raw.provenance.length > 0) ? raw.provenance : loc, reached.labels);
    }
    // Pure source attribution (label, location, delivery, handler context)
    // without allocating a flow or mutating `ctx.taintFlows`.
    const proto = attributeTaintSources(ctx, loc, carrier);
    if (!proto) return;
    ctx.epochs.sideOutput = (ctx.epochs.sideOutput || 0) + 1;
    const key = (loc && loc.file ? loc.file : '') + ':' + (loc && loc.pos != null ? loc.pos : -1) +
      '|' + spec.role + '|' + (spec.argIndex != null ? spec.argIndex : '');
    const prev = ctx.dedup.taintEscapesByKey.get(key);
    if (prev) {
      const seen = new Set(prev.source.map(s => s.label + '|' + (s.delivery || '') + '|' + (s.queryParam || '')));
      for (const s of proto.source) {
        const k = s.label + '|' + (s.delivery || '') + '|' + (s.queryParam || '');
        if (!seen.has(k)) { seen.add(k); prev.source.push(s); }
      }
      prev.pathFormula = D.joinPaths(prev.pathFormula, proto.pathFormula);
      const ids = new Set(prev.assumptionIds);
      for (const id of proto.assumptionIds) ids.add(id);
      if (spec.assumptionId != null) ids.add(spec.assumptionId);
      prev.assumptionIds = Array.from(ids);
      return;
    }
    const ids = proto.assumptionIds.slice();
    if (spec.assumptionId != null && ids.indexOf(spec.assumptionId) === -1) ids.push(spec.assumptionId);
    const rec = {
      id: ctx.taintEscapes.length + 1,
      source: proto.source,
      callee: spec.callee,
      role: spec.role,
      argIndex: spec.argIndex != null ? spec.argIndex : null,
      site: loc,
      reason: spec.reason,
      assumptionId: spec.assumptionId != null ? spec.assumptionId : null,
      assumptionIds: ids,
      pathFormula: proto.pathFormula,
    };
    ctx.dedup.taintEscapesByKey.set(key, rec);
    ctx.taintEscapes.push(rec);
  }

  // Record every tainted argument (and a tainted object receiver) of a
  // call whose callee is outside the analysed code.
  function recordCallTaintEscapes(ctx, state, instr, loc, callee, thisValue, args, reason, assumptionId) {
    if (ctx.taintEnabled === false || !ctx.taintEscapes) return;
    const name = describeCallee(instr, callee, thisValue);
    for (let i = 0; i < args.length; i++) {
      recordTaintEscape(ctx, state, loc, {
        value: args[i], role: 'argument', argIndex: i, callee: name, reason, assumptionId,
      });
    }
    // `this`: only a heap object the unknown function can read from.
    const recv = thisValue ? unwrapPromiseValue(thisValue) : null;
    if (recv && D.disjunctVariants(recv).some(v => v && v.kind === D.V.OBJECT)) {
      recordTaintEscape(ctx, state, loc, {
        value: recv, role: 'receiver', argIndex: null, callee: name, reason, assumptionId,
      });
    }
  }

  // Which assumption explains why `callee` is not analysable?
  // `external-module` when the callee value was bound by an import the
  // driver could not resolve (the import statement's site is in
  // `ctx.externalImportSites`); `opaque-call` otherwise.
  function unresolvedCalleeReason(ctx, callee) {
    if (callee && callee.assumptionIds && ctx.assumptions && typeof ctx.assumptions.recordOf === 'function') {
      for (let i = 0; i < callee.assumptionIds.length; i++) {
        const a = ctx.assumptions.recordOf(callee.assumptionIds[i]);
        if (!a) continue;
        if (a.reason === REASONS.EXTERNAL_MODULE) return REASONS.EXTERNAL_MODULE;
        if (ctx.externalImportSites && a.location &&
            ctx.externalImportSites.has(a.location.file + ':' + a.location.pos)) {
          return REASONS.EXTERNAL_MODULE;
        }
      }
    }
    return REASONS.OPAQUE_CALL;
  }

  const NON_CALLABLE_OPAQUE_TYPES = new Set([
    'String', 'Number', 'Boolean', 'BigInt', 'Symbol', 'Array', 'RegExp', 'Date',
    'Map', 'Set', 'WeakMap', 'WeakSet', 'WeakRef', 'FinalizationRegistry',
    'Promise', 'ArrayBuffer', 'SharedArrayBuffer', 'DataView',
    'NodeBuffer', 'TypedArray', 'Int8Array', 'Uint8Array', 'Uint8ClampedArray',
    'Int16Array', 'Uint16Array', 'Int32Array', 'Uint32Array', 'Float16Array',
    'Float32Array', 'Float64Array', 'BigInt64Array', 'BigUint64Array',
    'Iterator', 'ArrayIterator', 'MapIterator', 'SetIterator', 'StringIterator',
    'RegExpStringIterator', 'AsyncIterator', 'Generator', 'AsyncGenerator',
    'Blob', 'File', 'FileList', 'DOMException',
    'Error', 'TypeError', 'RangeError', 'ReferenceError', 'SyntaxError',
    'URIError', 'EvalError', 'AggregateError', 'URL', 'URLSearchParams',
    'Headers', 'Request', 'Response', 'FormData', 'null', 'undefined',
    // WebIDL §3.7: standard DOM, HTML, SVG, CSSOM, BOM, Event, Stream, and
    // namespace objects have no `[[Call]]` / `[[Construct]]` internal method
    // (intentionally excluding `HTMLAllCollection` / `Object` / `Function` / ctors).
    'EventTarget', 'Window', 'Node', 'Document', 'DocumentFragment', 'ShadowRoot',
    'Element', 'HTMLElement', 'SVGElement', 'MathMLElement',
    'CharacterData', 'Text', 'Comment', 'Attr',
    'HTMLCollection', 'NodeList', 'NamedNodeMap', 'DOMTokenList', 'DOMStringMap',
    'CSSStyleDeclaration', 'CSSStyleSheet', 'StyleSheetList',
    'DOMImplementation', 'NodeIterator', 'TreeWalker', 'Selection', 'Range',
    'DOMRect', 'Performance', 'MutationObserver', 'CustomElementRegistry',
    'DOMParser', 'Clipboard', 'Navigator', 'ServiceWorkerContainer',
    'Location', 'History', 'Navigation', 'NavigationHistoryEntry',
    'NavigationDestination', 'Storage', 'SessionStorage', 'Console',
    'TextEncoder', 'TextDecoder', 'AbortSignal', 'AbortController',
    'ReadableStream', 'ReadableStreamDefaultReader', 'ReadableStreamReadResult',
    'WritableStream', 'TransformStream', 'FileReader',
    'Event', 'CustomEvent', 'MessageEvent', 'HashChangeEvent', 'PopStateEvent',
    'ErrorEvent', 'StorageEvent', 'DragEvent', 'ClipboardEvent', 'ProgressEvent',
    'NavigateEvent', 'NavigationCurrentEntryChangeEvent', 'UIEvent', 'MouseEvent',
    'PointerEvent', 'WheelEvent', 'KeyboardEvent', 'InputEvent', 'FocusEvent',
    'TouchEvent', 'DataTransfer', 'ClipboardData',
    'XMLHttpRequest', 'WebSocket', 'EventSource', 'WebTransport',
    'BroadcastChannel', 'MessagePort', 'Worker', 'SharedWorker', 'MessageChannel',
    'IDBObjectStore', 'Cache', 'CacheStorage', 'Worklet', 'AudioContext',
    'CookieListItem', 'CookieStore', 'URLPattern', 'URLPatternResult',
    'URLPatternComponentResult', 'FontFace',
    'TrustedTypePolicyFactory', 'TrustedTypePolicy', 'TrustedHTML',
    'TrustedScript', 'TrustedScriptURL',
    'GlobalMath', 'GlobalJSON', 'GlobalReflect', 'GlobalAtomics',
    'GlobalIntl', 'GlobalWebAssembly', 'GlobalCSS',
  ]);
  const NON_CALLABLE_CELL_KINDS = new Set([
    'Object', 'object', 'Array', 'TypedArray', 'Arguments',
    'Map', 'Set', 'WeakMap', 'WeakSet', 'Date', 'RegExp',
    'Error', 'DOMException', 'Promise', 'Blob', 'ArrayBuffer', 'DataView',
    'Boolean', 'Number', 'String', 'Symbol', 'BigInt',
  ]);

  function isNonCallableValue(state, v) {
    if (!v || v.kind === D.V.BOTTOM || v.boundCall) return false;
    if (v.kind === D.V.DISJUNCT) {
      if (!Array.isArray(v.variants) || v.variants.length === 0) return false;
      let any = false;
      for (let i = 0; i < v.variants.length; i++) {
        const x = v.variants[i];
        if (!x || x.kind === D.V.BOTTOM) continue;
        any = true;
        if (!isNonCallableValue(state, x)) return false;
      }
      return any;
    }
    if (v.kind === D.V.CONCRETE || v.kind === D.V.INTERVAL ||
        v.kind === D.V.STR_PATTERN || v.kind === D.V.ONE_OF || v.kind === D.V.KEY_LIST) {
      return true;
    }
    if (v.kind === D.V.OPAQUE) {
      if (v.jsonDecoded) return true;
      const tns = (v.typeName || (v.typeNames && v.typeNames.size > 0)) ? D.allTypeNames(v) : null;
      if (tns && tns.size > 0) {
        let allNonCallable = true;
        for (const tn of tns) {
          if (NON_CALLABLE_OPAQUE_TYPES.has(tn)) continue;
          if ((tn.startsWith('HTML') || tn.startsWith('SVG')) && tn.endsWith('Element')) continue;
          if (v.jsonOrProto && tn === 'Object') continue;
          allNonCallable = false;
          break;
        }
        if (allNonCallable) return true;
      }
      return false;
    }
    if (v.kind === D.V.OBJECT && v.objId) {
      if (v.typeName === 'Function' || v.objId.startsWith('fn:') || v.objId === 'builtin:Function.prototype') {
        return false;
      }
      // ECMA-262: among built-in prototypes, only Function.prototype has [[Call]].
      // All other built-in prototypes (Object.prototype, Array.prototype, ...) are
      // non-callable even before their lazy heap cell is materialized.
      if (v.objId.startsWith('builtin:') && v.objId.endsWith('.prototype')) {
        return true;
      }
      const c = state && state.heap ? D.overlayGetRaw(state.heap, v.objId) : null;
      if (!c) return false;
      if (c.kind === 'Proxy') {
        // ECMA-262 §10.5.12: a Proxy exotic object has a [[Call]] internal
        // method if and only if its [[ProxyTarget]] is callable.
        const seen = new Set([v.objId]);
        const stack = [D.cellMeta(c, 'proxyTarget')];
        while (stack.length > 0) {
          const cur = stack.pop();
          if (!cur || cur.kind === D.V.BOTTOM) continue;
          const pvs = D.disjunctVariants(cur);
          for (let pi = 0; pi < pvs.length; pi++) {
            const pv = pvs[pi];
            if (!pv || pv.kind === D.V.BOTTOM) continue;
            if (pv.kind === D.V.OBJECT && pv.objId) {
              const pc = D.overlayGetRaw(state.heap, pv.objId);
              if (pc && pc.kind === 'Proxy') {
                if (seen.has(pv.objId)) return false;
                seen.add(pv.objId);
                stack.push(D.cellMeta(pc, 'proxyTarget'));
                continue;
              }
            }
            if (!isNonCallableValue(state, pv)) return false;
          }
        }
        return true;
      }
      if (c.typeName === 'Function' || c.callable) return false;
      return NON_CALLABLE_CELL_KINDS.has(c.kind);
    }
    return false;
  }

  const _knownMethodNamesCache = new WeakMap();
  function isKnownTypeDBMethod(db, methodName) {
    if (!db || !db.types || !methodName) return false;
    let set = _knownMethodNamesCache.get(db);
    if (!set) {
      set = new Set();
      for (const tn in db.types) {
        const t = db.types[tn];
        if (t && t.methods) {
          for (const mn in t.methods) set.add(mn);
        }
      }
      _knownMethodNamesCache.set(db, set);
    }
    return set.has(methodName);
  }

  function valueMayBeMissingMethod(v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.CONCRETE) return v.value === undefined;
    if (v.kind === D.V.ONE_OF) return Array.isArray(v.values) && v.values.indexOf(undefined) !== -1;
    if (v.kind === D.V.OPAQUE) return !!(v.jsonDecoded && !v.typeName);
    if (v.kind === D.V.DISJUNCT) return Array.isArray(v.variants) && v.variants.some(valueMayBeMissingMethod);
    return false;
  }

  // Is `callee` precisely known to be a non-function at this call?
  function isDefinitelyNotCallable(ctx, state, instr, callee, thisValue) {
    if (!isNonCallableValue(state, callee)) return false;
    // ECMA-262 §7.2.3 (IsCallable) + §13.3.6.1 (EvaluateCall): a definite
    // non-undefined non-callable value (primitive string/number/boolean/null,
    // plain Object/Array/KeyList, typed non-callable opaque) always throws
    // TypeError when invoked; only `undefined` (or an untyped jsonDecoded read)
    // could reflect an unmodeled built-in/host method on `thisValue`.
    if (!instr.methodName || !thisValue || !valueMayBeMissingMethod(callee)) return true;
    const variants = D.disjunctVariants(thisValue);
    if (variants.length === 0) return false;
    const knownMethod = isKnownTypeDBMethod(ctx && ctx.typeDB, instr.methodName);
    const isCanonArrayIndexProp = (m) =>
      typeof m === 'string' && /^(?:0|[1-9]\d*)$/.test(m) && Number(m) < 4294967295;
    const cellOwnMaySupplyCallable = (c, m) => {
      if (!c) return false;
      if (c.kind === 'Proxy') return true;
      if (c.getters && hasOwn(c.getters, m)) return true;
      if (c.fields && hasOwn(c.fields, m) && !isNonCallableValue(state, c.fields[m])) return true;
      const cw = D.cellMeta(c, 'computedWrite');
      if (cw && cw.kind !== D.V.BOTTOM &&
          cwKeyCouldMatchProp(D.cellMeta(c, 'computedWriteKey'), m) &&
          !isNonCallableValue(state, cw)) {
        return true;
      }
      const anyV = D.cellMeta(c, 'any');
      if (anyV && anyV.kind !== D.V.BOTTOM &&
          (c.kind !== 'Array' || isCanonArrayIndexProp(m)) &&
          !isNonCallableValue(state, anyV)) {
        return true;
      }
      const os = D.cellMeta(c, 'opaqueSource');
      if (os && os.kind !== D.V.BOTTOM && !isNonCallableValue(state, os)) return true;
      if (D.cellMeta(c, 'widened') && c.kind !== 'Array' &&
          (!anyV || anyV.kind === D.V.BOTTOM) && (!cw || cw.kind === D.V.BOTTOM)) {
        return true;
      }
      return false;
    };
    const enqueueBoundedProtoOpaque = (c, q) => {
      const po = D.cellMeta(c, 'protoOpaque');
      if (!po || po.kind === D.V.BOTTOM) return false;
      const pvs = D.disjunctVariants(po);
      for (let pi = 0; pi < pvs.length; pi++) {
        const pv = pvs[pi];
        if (!pv || pv.kind === D.V.BOTTOM) continue;
        // ECMA-262 §10.1.2 (OrdinarySetPrototypeOf): non-Object values (null or
        // primitives) cannot be installed as an object [[Prototype]] link.
        if (pv.kind === D.V.CONCRETE || pv.kind === D.V.INTERVAL || pv.kind === D.V.STR_PATTERN) continue;
        if (pv.kind === D.V.ONE_OF && Array.isArray(pv.values) &&
            pv.values.every(x => x === null || typeof x !== 'object')) {
          continue;
        }
        if (pv.kind === D.V.OBJECT && pv.objId) {
          q.push(pv.objId);
          continue;
        }
        if (pv.kind === D.V.OPAQUE && !pv.domCell) {
          const tns = (pv.typeName || (pv.typeNames && pv.typeNames.size > 0)) ? D.allTypeNames(pv) : null;
          if (tns && tns.size > 0 && Array.from(tns).every(tn =>
              tn === 'String' || tn === 'Number' || tn === 'Boolean' || tn === 'BigInt' || tn === 'Symbol')) {
            continue;
          }
          if (pv.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated))) {
            q.push('builtin:Object.prototype');
            if (!pv.notArray) q.push('builtin:Array.prototype');
            continue;
          }
          if (pv.jsonOrProto && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)) &&
              tns && tns.size > 0 && !tns.has('Function')) {
            q.push('builtin:Object.prototype');
            if (tns.has('Array') || (!pv.notArray && tns.has('Object'))) q.push('builtin:Array.prototype');
            continue;
          }
        }
        return false;
      }
      return true;
    };
    const protoChainMaySupplyCallable = (startIds, m, initialSeen) => {
      const seen = initialSeen ? new Set(initialSeen) : new Set();
      const q = startIds.slice();
      for (let qi = 0; qi < q.length; qi++) {
        const pid = q[qi];
        if (!pid || seen.has(pid)) continue;
        seen.add(pid);
        if (typeof pid === 'string' && pid.startsWith('builtin:') && pid.endsWith('.prototype')) {
          const bpName = pid.slice(8, -10);
          if (ctx.typeDB && TDB.lookupMethod(ctx.typeDB, bpName, m)) return true;
        }
        const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
        if (cellOwnMaySupplyCallable(pc, m)) return true;
        if (pc) {
          if (pc.protoUnknown && !enqueueBoundedProtoOpaque(pc, q)) return true;
          const nps = D.cellProtos(pc);
          for (let ni = 0; ni < nps.length; ni++) q.push(nps[ni]);
          if (!pc.nullProto && !pc.protoUnknown && nps.length === 0 && pid !== 'builtin:Object.prototype') {
            q.push('builtin:Object.prototype');
          }
        }
      }
      return false;
    };
    const m = instr.methodName;
    const calleeHasUnknownMember = D.disjunctVariants(callee).some(cv => cv && cv.unknownMemberOf);
    for (let i = 0; i < variants.length; i++) {
      const tv = variants[i];
      if (!tv) return false;
      if (tv.kind === D.V.CLOSURE || tv.kind === D.V.BOUND_METHOD) continue;
      if (tv.kind === D.V.KEY_LIST) continue;
      const isClosedJsonTv = !!(tv.kind === D.V.OPAQUE && tv.jsonDecoded &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated || ctx.opaque.jsonPropCallableWritten)));
      const isClosedJpNonFnTv = !isClosedJsonTv && !!(tv.kind === D.V.OPAQUE && tv.jsonOrProto &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)) &&
        tv.typeName && tv.typeName !== 'Function' && !(tv.typeNames && tv.typeNames.has('Function')));
      if ((isClosedJsonTv || isClosedJpNonFnTv) && !calleeHasUnknownMember &&
          (knownMethod || (callee && callee.kind === D.V.OPAQUE && (callee.jsonDecoded || (callee.jsonOrProto && isNonCallableValue(state, callee)))))) {
        const jsonProtoSet = new Set(['Object']);
        if (tv.typeNames && tv.typeNames.size > 1) {
          for (const tn of tv.typeNames) {
            if (tn === 'null' || tn === 'Null' || tn === 'undefined' || tn === 'Undefined') continue;
            jsonProtoSet.add(tn);
            if (tn === 'Object' && !tv.notArray) jsonProtoSet.add('Array');
          }
        } else if (tv.typeName && tv.typeName !== 'Object') {
          jsonProtoSet.add(tv.typeName);
        } else if (tv.typeName === 'Object') {
          if (!tv.notArray) jsonProtoSet.add('Array');
        } else {
          jsonProtoSet.add('String');
          jsonProtoSet.add('Number');
          jsonProtoSet.add('Boolean');
          if (!tv.notArray) jsonProtoSet.add('Array');
        }
        const startIds = [];
        let protoDirty = false;
        for (const jt of jsonProtoSet) {
          if (knownMethod && ctx.typeDB && TDB.lookupMethod(ctx.typeDB, jt, m)) {
            protoDirty = true;
            break;
          }
          startIds.push('builtin:' + jt + '.prototype');
        }
        if (!protoDirty && !protoChainMaySupplyCallable(startIds, m)) continue;
        return false;
      }
      if (tv.kind === D.V.CONCRETE || tv.kind === D.V.INTERVAL || tv.kind === D.V.STR_PATTERN ||
          (tv.kind === D.V.ONE_OF && Array.isArray(tv.values) && tv.values.length > 0 &&
           tv.values.every(x => x === null || typeof x !== 'object'))) {
        if (tv.kind === D.V.CONCRETE && (tv.value === null || tv.value === undefined)) continue;
        if (!knownMethod || (ctx && ctx.opaque.metaMutated)) return false;
        const pTypes = [];
        if (tv.kind === D.V.INTERVAL) pTypes.push('Number');
        else if (tv.kind === D.V.STR_PATTERN) pTypes.push('String');
        else {
          const vs = tv.kind === D.V.CONCRETE ? [tv.value] : tv.values;
          for (let vi = 0; vi < vs.length; vi++) {
            const t = typeof vs[vi];
            const tn = t === 'string' ? 'String' : t === 'number' ? 'Number' :
              t === 'boolean' ? 'Boolean' : t === 'bigint' ? 'BigInt' : t === 'symbol' ? 'Symbol' : null;
            if (tn && pTypes.indexOf(tn) < 0) pTypes.push(tn);
          }
        }
        const startIds = ['builtin:Object.prototype'];
        let dirty = !!(ctx.typeDB && TDB.lookupMethod(ctx.typeDB, 'Object', m));
        for (let pi = 0; !dirty && pi < pTypes.length; pi++) {
          if (ctx.typeDB && TDB.lookupMethod(ctx.typeDB, pTypes[pi], m)) { dirty = true; break; }
          startIds.push('builtin:' + pTypes[pi] + '.prototype');
        }
        if (!dirty && !protoChainMaySupplyCallable(startIds, m)) continue;
        return false;
      }
      if (tv.kind === D.V.OPAQUE && tv.typeName && knownMethod && !(ctx && ctx.opaque.metaMutated)) {
        const bn = ctx.typeDB ? TDB.builtinNameOf(ctx.typeDB, tv) : null;
        const dbMeth = ctx.typeDB ? TDB.lookupMethod(ctx.typeDB, tv.typeName, m) : null;
        const isSealedType = !!bn || NON_CALLABLE_OPAQUE_TYPES.has(tv.typeName) || tv.typeName === 'Function';
        if (isSealedType && !dbMeth) {
          const checkIds = ['builtin:Object.prototype'];
          if (bn) {
            checkIds.push('dom:global:' + bn, 'builtin:Function.prototype');
          } else {
            checkIds.push('builtin:' + tv.typeName + '.prototype');
            if (tv.typeName !== 'Error' && tv.typeName.endsWith('Error')) {
              checkIds.push('builtin:Error.prototype');
            }
          }
          const dirty = !!(ctx.typeDB && TDB.lookupMethod(ctx.typeDB, bn ? 'Function' : 'Object', m)) ||
            protoChainMaySupplyCallable(checkIds, m);
          if (!dirty) continue;
        }
        return false;
      }
      if (tv.kind !== D.V.OBJECT || !tv.objId) return false;
      const cell = D.overlayGet(state.heap, tv.objId);
      if (!cell) continue;
      if (cell.kind === 'Class' || cell.proto === null || cell.nullProto) continue;
      if (cell.fields && hasOwn(cell.fields, m)) continue;
      if (isClosedShapeCell(ctx, state, tv, cell, m)) continue;
      if (knownMethod && (cell.kind === 'Object' || cell.kind === 'object' || cell.kind === 'Array') &&
          !(ctx && ctx.opaque.metaMutated) && !cellOwnMaySupplyCallable(cell, m)) {
        const ownKindOk = cell.kind !== 'Array' || !(ctx.typeDB && TDB.lookupMethod(ctx.typeDB, 'Array', m));
        const protoOk = ownKindOk && !(ctx.typeDB && TDB.lookupMethod(ctx.typeDB, 'Object', m));
        if (protoOk) {
          const q = D.cellProtos(cell).slice();
          let dirty = false;
          if (cell.protoUnknown) {
            if (!enqueueBoundedProtoOpaque(cell, q)) dirty = true;
          } else if (q.length === 0 && tv.objId !== 'builtin:Object.prototype') {
            q.push(cell.kind === 'Array' ? 'builtin:Array.prototype' : 'builtin:Object.prototype');
          }
          if (!dirty && !protoChainMaySupplyCallable(q, m, [tv.objId])) continue;
        }
      }
      return false;
    }
    return true;
  }

  // --- Code from data ------------------------------------------------------
  function codeEvaluatorOf(ctx, callee) {
    if (!callee) return null;
    if (callee.kind === D.V.BOUND_METHOD && (callee.ownerType === 'Window' || callee.ownerType === 'NodeGlobal')) {
      if (callee.methodName === 'eval') return 'eval';
      if (callee.methodName === 'setTimeout' || callee.methodName === 'setInterval') return 'timer';
      return null;
    }
    if (callee.kind !== D.V.OPAQUE || !callee.typeName) return null;
    if (callee.typeName === 'GlobalEval') return 'eval';
    if (callee.typeName === 'GlobalSetTimeout' || callee.typeName === 'GlobalSetInterval') return 'timer';
    const bName = TDB.builtinNameOf(ctx.typeDB, callee);
    return (callee.typeName === 'GlobalFunctionCtor' ||
            callee.typeName === 'GlobalAsyncFunctionCtor' ||
            callee.typeName === 'GlobalGeneratorFunctionCtor' ||
            callee.typeName === 'GlobalAsyncGeneratorFunctionCtor' ||
            bName === 'Function' || bName === 'AsyncFunction' ||
            bName === 'GeneratorFunction' || bName === 'AsyncGeneratorFunction')
      ? 'Function'
      : null;
  }

  function dynamicFunctionKindOf(ctx, callee) {
    if (!callee || callee.kind !== D.V.OPAQUE) return null;
    const bName = TDB.builtinNameOf(ctx.typeDB, callee);
    if (callee.typeName === 'GlobalFunctionCtor' || bName === 'Function') return 'Function';
    if (callee.typeName === 'GlobalAsyncFunctionCtor' || bName === 'AsyncFunction') return 'AsyncFunction';
    if (callee.typeName === 'GlobalGeneratorFunctionCtor' || bName === 'GeneratorFunction') return 'GeneratorFunction';
    if (callee.typeName === 'GlobalAsyncGeneratorFunctionCtor' || bName === 'AsyncGeneratorFunction') return 'AsyncGeneratorFunction';
    return null;
  }

  function canCompileDynamicFunctionArgs(args) {
    if (!Array.isArray(args) || args.length > 16) return false;
    let totalLen = 0;
    for (let i = 0; i < args.length; i++) {
      const v = unwrapPromiseValue(args[i]);
      if (!v || v.kind !== D.V.CONCRETE) return false;
      if (v.labels && v.labels.size > 0) return false;
      if (typeof v.value === 'symbol') return false;
      if (v.value !== null && (typeof v.value === 'object' || typeof v.value === 'function')) return false;
      totalLen += String(v.value).length;
      if (totalLen > 32768) return false;
    }
    return true;
  }

  function tryCompileDynamicFunction(ctx, state, callee, args, loc) {
    if (!ctx || !ctx.module) return null;
    const kind = dynamicFunctionKindOf(ctx, callee);
    if (!kind || !canCompileDynamicFunctionArgs(args)) return null;
    const paramStrs = [];
    for (let i = 0; i < args.length - 1; i++) {
      paramStrs.push(String(unwrapPromiseValue(args[i]).value));
    }
    const bodyStr = args.length > 0 ? String(unwrapPromiseValue(args[args.length - 1]).value) : '';
    const originTag = loc && loc.file ? (loc.file + ':' + (loc.pos || 0)) : '';
    const cacheKey = kind + '\0' + originTag + '\0' + paramStrs.join('\x1f') + '\0' + bodyStr;
    if (!ctx.caches.dynamicFn) ctx.caches.dynamicFn = new Map();
    let entry = ctx.caches.dynamicFn.get(cacheKey);
    if (!entry) {
      entry = compileDynamicFunction(ctx.module, kind, paramStrs, bodyStr, (loc && loc.file) || '<dynamic-function>', loc);
      ctx.caches.dynamicFn.set(cacheKey, entry);
    }
    if (!entry) return null;
    if (entry.syntaxError) return { syntaxError: true, value: null };
    const fnCell = siteObjId(ctx, state, { _id: entry.fn.id }, 'fn');
    return { syntaxError: false, value: D.closure(entry.fn.id, [], loc, undefined, fnCell) };
  }

  function noteCodeFromData(ctx, callee, args, loc) {
    const kind = codeEvaluatorOf(ctx, callee);
    if (!kind || !args || args.length === 0) return null;
    // The literal at this call was inlined beside it: nothing unseen runs.
    const inlinedSites = ctx.module && ctx.module._inlinedCodeSites;
    if (inlinedSites && loc && inlinedSites.has((loc.file || '') + ':' + (loc.pos || 0))) return null;
    if (kind === 'Function' && ctx && ctx.module && dynamicFunctionKindOf(ctx, callee) && canCompileDynamicFunctionArgs(args)) {
      return null;
    }
    const code = unwrapPromiseValue(kind === 'Function' ? args[args.length - 1] : args[0]);
    if (!code || code.kind === D.V.BOTTOM) return null;
    const variants = D.disjunctVariants(code);
    let sawString = false;
    let allConcrete = true;
    for (const v of variants) {
      if (!v) continue;
      if (v.kind === D.V.CONCRETE) {
        if (typeof v.value === 'string') sawString = true;
        continue;
      }
      // A timer's first argument is normally a function; only a value
      // known to be a string is code. `eval` / `Function` evaluate
      // whatever string they are given.
      if (kind === 'timer') {
        if (v.kind === D.V.OPAQUE && (v.typeName === 'String' || v.strPattern)) { sawString = true; allConcrete = false; }
        continue;
      }
      if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD) continue;
      sawString = true;
      allConcrete = false;
    }
    if (!sawString) return null;
    const what = kind === 'eval' ? '`eval`' : (kind === 'Function' ? 'the `Function` constructor' : 'a string timer');
    return ctx.assumptions.raise(
      REASONS.CODE_FROM_DATA,
      allConcrete
        ? what + ' runs a code string that is known but not written as a literal at the call ' +
          '(computed, or reached through an alias) — that code is not analysed'
        : what + ' runs a code string built at run time — the code it runs is not analysed',
      loc
    );
  }

  // Pure JS Node.js `path.posix` concrete folder (zero OS calls, browser-safe).
  // Only folds clean (untainted) concrete string arguments; `resolve` requires at
  // least one absolute (`/...`) segment so results never depend on `process.cwd()`.
  function isCleanConcreteStr(v) {
    return !!(v && v.kind === D.V.CONCRETE && typeof v.value === 'string' &&
      (!v.labels || v.labels.size === 0));
  }

  function posixNormalizeSegments(p, allowAboveRoot) {
    const parts = [];
    let segStart = 0;
    const n = p.length;
    for (let i = 0; i <= n; i++) {
      if (i === n || p.charCodeAt(i) === 47) {
        if (i > segStart) {
          const seg = p.slice(segStart, i);
          if (seg === '..') {
            if (parts.length > 0 && parts[parts.length - 1] !== '..') {
              parts.pop();
            } else if (allowAboveRoot) {
              parts.push('..');
            }
          } else if (seg !== '.') {
            parts.push(seg);
          }
        }
        segStart = i + 1;
      }
    }
    return parts.join('/');
  }

  function posixNormalize(p) {
    if (p.length === 0) return '.';
    const isAbs = p.charCodeAt(0) === 47;
    const trailingSlash = p.charCodeAt(p.length - 1) === 47;
    let res = posixNormalizeSegments(p, !isAbs);
    if (res.length === 0) {
      if (isAbs) return '/';
      return trailingSlash ? './' : '.';
    }
    if (trailingSlash) res += '/';
    return isAbs ? '/' + res : res;
  }

  function posixJoin(args) {
    if (args.length === 0) return '.';
    let joined;
    for (let i = 0; i < args.length; i++) {
      const a = args[i];
      if (a.length > 0) joined = joined === undefined ? a : joined + '/' + a;
    }
    return joined === undefined ? '.' : posixNormalize(joined);
  }

  function posixResolve(args) {
    let resolvedPath = '';
    let resolvedAbsolute = false;
    for (let i = args.length - 1; i >= 0 && !resolvedAbsolute; i--) {
      const a = args[i];
      if (a.length === 0) continue;
      resolvedPath = resolvedPath.length > 0 ? a + '/' + resolvedPath : a;
      resolvedAbsolute = a.charCodeAt(0) === 47;
    }
    if (!resolvedAbsolute) return null;
    const norm = posixNormalizeSegments(resolvedPath, false);
    return norm.length > 0 ? '/' + norm : '/';
  }

  function posixDirname(p) {
    if (p.length === 0) return '.';
    const hasRoot = p.charCodeAt(0) === 47;
    let end = -1;
    let matchedSlash = true;
    for (let i = p.length - 1; i >= 1; --i) {
      if (p.charCodeAt(i) === 47) {
        if (!matchedSlash) { end = i; break; }
      } else {
        matchedSlash = false;
      }
    }
    if (end === -1) return hasRoot ? '/' : '.';
    if (hasRoot && end === 1) return '//';
    return p.slice(0, end);
  }

  function posixBasename(p, suffix) {
    let start = 0;
    let end = -1;
    let matchedSlash = true;
    for (let i = p.length - 1; i >= 0; --i) {
      if (p.charCodeAt(i) === 47) {
        if (!matchedSlash) { start = i + 1; break; }
      } else if (end === -1) {
        matchedSlash = false;
        end = i + 1;
      }
    }
    if (end === -1) return '';
    let base = p.slice(start, end);
    if (typeof suffix === 'string' && suffix.length > 0 &&
        suffix.length <= base.length && base.endsWith(suffix)) {
      base = base.slice(0, base.length - suffix.length);
    }
    return base;
  }

  function posixExtname(p) {
    let startDot = -1;
    let startPart = 0;
    let end = -1;
    let matchedSlash = true;
    let preDotState = 0;
    for (let i = p.length - 1; i >= 0; --i) {
      const code = p.charCodeAt(i);
      if (code === 47) {
        if (!matchedSlash) { startPart = i + 1; break; }
        continue;
      }
      if (end === -1) { matchedSlash = false; end = i + 1; }
      if (code === 46) {
        if (startDot === -1) startDot = i;
        else if (preDotState !== 1) preDotState = 1;
      } else if (startDot !== -1) {
        preDotState = -1;
      }
    }
    if (startDot === -1 || end === -1 || preDotState === 0 ||
        (preDotState === 1 && startDot === end - 1 && startDot === startPart + 1)) {
      return '';
    }
    return p.slice(startDot, end);
  }

  function foldNodePathPosixCall(methodName, argValues) {
    if (methodName === 'join' || methodName === 'resolve') {
      const strs = [];
      for (let i = 0; i < argValues.length; i++) {
        if (!isCleanConcreteStr(argValues[i])) return null;
        strs.push(argValues[i].value);
      }
      return methodName === 'join' ? posixJoin(strs) : posixResolve(strs);
    }
    if (argValues.length < 1 || !isCleanConcreteStr(argValues[0])) return null;
    const p = argValues[0].value;
    if (methodName === 'normalize') return posixNormalize(p);
    if (methodName === 'dirname') return posixDirname(p);
    if (methodName === 'extname') return posixExtname(p);
    if (methodName === 'isAbsolute') return p.length > 0 && p.charCodeAt(0) === 47;
    if (methodName === 'basename') {
      let ext;
      if (argValues.length >= 2) {
        const a1 = argValues[1];
        if (!a1 || a1.kind !== D.V.CONCRETE || (a1.labels && a1.labels.size > 0)) return null;
        if (a1.value !== undefined && typeof a1.value !== 'string') return null;
        ext = a1.value;
      }
      return posixBasename(p, ext);
    }
    return null;
  }

  // --- TypeDB call return & write-effect modelling -------------------------
  const VALID_STD_HTML_TAG_RE = /^[A-Za-z][A-Za-z0-9]*$/;
  const VALID_XML_ATTR_NAME_RE = /^[A-Za-z_:][A-Za-z0-9_.:-]*$/;
  const VALID_DOM_TOKEN_RE = /^[^\t\n\f\r ]+$/;

  function isGuaranteedNoThrowTypeDbCall(ctx, state, thisValue, argValues, desc, callName, isConstruct) {
    if (isConstruct || !desc || !callName) return false;
    if (desc.mayThrow || (Array.isArray(desc.throws) && desc.throws.length > 0)) return false;
    if (desc.effect && desc.effect.kind === 'code-eval') return false;
    if (Array.isArray(argValues)) {
      for (let i = 0; i < argValues.length; i++) {
        if (argValues[i] && argValues[i]._isSpreadTail) return false;
      }
    }
    const args = argValues || [];
    const db = ctx.typeDB;
    const isNoThrowDomString = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(v);
      if (vs.length === 0) return false;
      for (let i = 0; i < vs.length; i++) {
        const x = vs[i];
        if (!x || x.kind === D.V.BOTTOM) continue;
        if (x.kind === D.V.CONCRETE) {
          if (typeof x.value === 'symbol') return false;
        } else if (x.kind === D.V.ONE_OF) {
          if (x.typeName === 'symbol' || !Array.isArray(x.values) ||
              x.values.some(u => typeof u === 'symbol')) return false;
        } else if (x.kind === D.V.INTERVAL || x.kind === D.V.STR_PATTERN) {
          continue;
        } else if (x.kind === D.V.OPAQUE) {
          if (x.typeName !== 'String' && x.typeName !== 'Number' &&
              x.typeName !== 'Boolean' && x.typeName !== 'BigInt') return false;
        } else {
          return false;
        }
      }
      return true;
    };
    const isNoThrowNumber = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(v);
      if (vs.length === 0) return false;
      for (let i = 0; i < vs.length; i++) {
        const x = vs[i];
        if (!x || x.kind === D.V.BOTTOM) continue;
        if (x.kind === D.V.CONCRETE) {
          if (typeof x.value === 'symbol' || typeof x.value === 'bigint') return false;
        } else if (x.kind === D.V.ONE_OF) {
          if (x.typeName !== 'number' && x.typeName !== 'string' && x.typeName !== 'boolean') return false;
        } else if (x.kind === D.V.INTERVAL) {
          continue;
        } else if (x.kind === D.V.OPAQUE) {
          if (x.typeName !== 'Number' && x.typeName !== 'Boolean' && x.typeName !== 'String') return false;
        } else {
          return false;
        }
      }
      return true;
    };
    const isNoThrowPrimBoolOrNullish = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(v);
      if (vs.length === 0) return false;
      for (let i = 0; i < vs.length; i++) {
        const x = vs[i];
        if (!x || x.kind === D.V.BOTTOM) continue;
        if (x.kind === D.V.CONCRETE) {
          if (typeof x.value !== 'boolean' && x.value !== null && x.value !== undefined) return false;
        } else if (x.kind === D.V.ONE_OF) {
          if (x.typeName !== 'boolean') return false;
        } else if (x.kind === D.V.OPAQUE) {
          if (x.typeName !== 'Boolean') return false;
        } else {
          return false;
        }
      }
      return true;
    };
    const isNoThrowEventListener = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(v);
      if (vs.length === 0) return false;
      for (let i = 0; i < vs.length; i++) {
        const x = vs[i];
        if (!x || x.kind === D.V.BOTTOM) continue;
        if (x.kind === D.V.CLOSURE || x.kind === D.V.BOUND_METHOD) continue;
        if (x.kind === D.V.CONCRETE && (x.value === null || x.value === undefined)) continue;
        return false;
      }
      return true;
    };
    const allValidStrings = (v, pred) => {
      if (!v || v.kind === D.V.BOTTOM) return false;
      const vs = D.disjunctVariants(v);
      if (vs.length === 0) return false;
      for (let i = 0; i < vs.length; i++) {
        const x = vs[i];
        if (!x || x.kind === D.V.BOTTOM) continue;
        if (x.kind === D.V.CONCRETE) {
          if (typeof x.value !== 'string' || !pred(x.value)) return false;
        } else if (x.kind === D.V.ONE_OF && x.typeName === 'string' &&
            Array.isArray(x.values) && x.values.length > 0) {
          for (let j = 0; j < x.values.length; j++) {
            if (typeof x.values[j] !== 'string' || !pred(x.values[j])) return false;
          }
        } else {
          return false;
        }
      }
      return true;
    };
    const thisMatches = (iface, allowGlobalNullish) => {
      if (!thisValue) return !!allowGlobalNullish;
      const tvs = D.disjunctVariants(thisValue);
      if (tvs.length === 0) return false;
      for (let i = 0; i < tvs.length; i++) {
        const tv = tvs[i];
        if (!tv || tv.kind === D.V.BOTTOM) continue;
        if (allowGlobalNullish && tv.kind === D.V.CONCRETE && (tv.value === null || tv.value === undefined)) continue;
        if (tv.kind !== D.V.OPAQUE || typeof tv.typeName !== 'string' ||
            !D.typeChainIncludes(db, tv.typeName, iface)) return false;
      }
      return true;
    };
    switch (callName) {
      case 'addEventListener':
      case 'removeEventListener':
        return thisMatches('EventTarget', false) && args.length >= 2 &&
          isNoThrowDomString(args[0]) && isNoThrowEventListener(args[1]) &&
          (args.length < 3 || isNoThrowPrimBoolOrNullish(args[2]));
      case 'createDocumentFragment':
        return thisMatches('Document', false);
      case 'createTextNode':
      case 'createComment':
        return thisMatches('Document', false) && args.length >= 1 && isNoThrowDomString(args[0]);
      case 'createElement':
        return thisMatches('Document', false) && args.length === 1 &&
          allValidStrings(args[0], s => VALID_STD_HTML_TAG_RE.test(s));
      case 'createHTMLDocument':
        return thisMatches('DOMImplementation', false) &&
          (args.length === 0 || isNoThrowDomString(args[0]));
      case 'getElementById':
        return (thisMatches('Document', false) || thisMatches('DocumentFragment', false)) &&
          args.length >= 1 && isNoThrowDomString(args[0]);
      case 'getElementsByName':
        return thisMatches('Document', false) && args.length >= 1 && isNoThrowDomString(args[0]);
      case 'getElementsByTagName':
      case 'getElementsByClassName':
        return (thisMatches('Document', false) || thisMatches('Element', false)) &&
          args.length >= 1 && isNoThrowDomString(args[0]);
      case 'getElementsByTagNameNS':
        return (thisMatches('Document', false) || thisMatches('Element', false)) &&
          args.length >= 2 && isNoThrowDomString(args[0]) && isNoThrowDomString(args[1]);
      case 'getAttribute':
      case 'hasAttribute':
      case 'getAttributeNode':
      case 'removeAttribute':
        return thisMatches('Element', false) && args.length >= 1 && isNoThrowDomString(args[0]);
      case 'setAttribute':
        return thisMatches('Element', false) && args.length >= 2 &&
          allValidStrings(args[0], s => VALID_XML_ATTR_NAME_RE.test(s)) &&
          isNoThrowDomString(args[1]);
      case 'hasAttributes':
      case 'getBoundingClientRect':
      case 'getClientRects':
      case 'remove':
        return thisMatches('Element', false);
      case 'focus':
      case 'blur':
        return thisMatches('HTMLElement', false) && args.length === 0;
      case 'preventDefault':
      case 'stopPropagation':
      case 'stopImmediatePropagation':
        return thisMatches('Event', false);
      case 'hasChildNodes':
      case 'normalize':
        return thisMatches('Node', false);
      case 'contains':
      case 'isSameNode':
      case 'isEqualNode':
        return thisMatches('Node', false) && (args.length === 0 || (
          args[0] && args[0].kind !== D.V.BOTTOM &&
          D.disjunctVariants(args[0]).every(v =>
            v && ((v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) ||
                  (v.kind === D.V.OPAQUE && typeof v.typeName === 'string' && D.typeChainIncludes(db, v.typeName, 'Node')))
          )
        ));
      case 'getRootNode':
        return thisMatches('Node', false) && (args.length === 0 || (
          args[0] && args[0].kind === D.V.CONCRETE && (args[0].value === null || args[0].value === undefined)
        ));
      case 'cloneNode': {
        if (!thisValue) return false;
        const tvs = D.disjunctVariants(thisValue);
        if (tvs.length === 0) return false;
        for (let i = 0; i < tvs.length; i++) {
          const tv = tvs[i];
          if (!tv || tv.kind !== D.V.OPAQUE || typeof tv.typeName !== 'string') return false;
          const ok = D.typeChainIncludes(db, tv.typeName, 'Element') ||
            tv.typeName === 'Document' || tv.typeName === 'HTMLDocument' || tv.typeName === 'XMLDocument' ||
            tv.typeName === 'Text' || tv.typeName === 'Comment' || tv.typeName === 'CharacterData' ||
            (tv.typeName === 'DocumentFragment' && typeof tv.domCell === 'string' &&
             (tv.domCell.startsWith('cel:frag:') || tv.domCell.startsWith('cel:ext:frag:')));
          if (!ok) return false;
        }
        return true;
      }
      case 'querySelector':
      case 'querySelectorAll':
        return (thisMatches('Document', false) || thisMatches('Element', false) ||
                thisMatches('DocumentFragment', false)) &&
          args.length >= 1 && allValidStrings(args[0], s => isValidCssSelectorList(s));
      case 'matches':
      case 'closest':
      case 'webkitMatchesSelector':
      case 'msMatchesSelector':
        return thisMatches('Element', false) && args.length >= 1 &&
          allValidStrings(args[0], s => isValidCssSelectorList(s));
      case 'getComputedStyle':
        return thisMatches('Window', true) && args.length >= 1 &&
          args[0] && args[0].kind !== D.V.BOTTOM &&
          D.disjunctVariants(args[0]).length > 0 &&
          D.disjunctVariants(args[0]).every(v =>
            v && v.kind === D.V.OPAQUE && typeof v.typeName === 'string' && D.typeChainIncludes(db, v.typeName, 'Element')
          ) && (args.length < 2 || isNoThrowDomString(args[1]));
      case 'setTimeout':
      case 'setInterval':
        return thisMatches('Window', true) && args.length >= 1 &&
          args[0] && args[0].kind !== D.V.BOTTOM &&
          D.disjunctVariants(args[0]).length > 0 &&
          D.disjunctVariants(args[0]).every(v => v && (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD)) &&
          (args.length < 2 || isNoThrowNumber(args[1]));
      case 'clearTimeout':
      case 'clearInterval':
      case 'cancelAnimationFrame':
        return thisMatches('Window', true) && (args.length === 0 || isNoThrowNumber(args[0]));
      case 'add':
      case 'remove':
        return thisMatches('DOMTokenList', false) &&
          args.every(a => allValidStrings(a, s => VALID_DOM_TOKEN_RE.test(s)));
      case 'toggle':
        return thisMatches('DOMTokenList', false) && args.length >= 1 &&
          allValidStrings(args[0], s => VALID_DOM_TOKEN_RE.test(s));
      case 'appendChild': {
        if (!thisValue || args.length < 1 || !args[0] || !state || !state.heap) return false;
        const pvs = D.disjunctVariants(thisValue);
        const cvs = D.disjunctVariants(args[0]);
        if (pvs.length !== 1 || cvs.length !== 1) return false;
        const pv = pvs[0];
        const cv = cvs[0];
        if (!pv || pv.kind !== D.V.OPAQUE || typeof pv.typeName !== 'string' || typeof pv.domCell !== 'string') return false;
        const pOk = D.typeChainIncludes(db, pv.typeName, 'Element') ||
          (pv.typeName === 'DocumentFragment' &&
           (pv.domCell.startsWith('cel:frag:') || pv.domCell.startsWith('cel:ext:frag:')));
        if (!pOk) return false;
        const pDistinct = pv.domCell.startsWith('cel:') ||
          pv.domCell === 'dom:Document.body' || pv.domCell === 'dom:Document.head' ||
          pv.domCell === 'dom:Document.documentElement' ||
          pv.domCell.startsWith('dom:getElementById(') || pv.domCell.startsWith('dom:querySelector(') ||
          pv.domCell.startsWith('celchild:celdoc:');
        if (!pDistinct) return false;
        if (!cv || cv.kind !== D.V.OPAQUE || typeof cv.typeName !== 'string' || typeof cv.domCell !== 'string') return false;
        if (cv.domCell === pv.domCell) return false;
        if (cv.domCell.startsWith('celchar:')) {
          return cv.typeName === 'Text' || cv.typeName === 'Comment' || cv.typeName === 'CharacterData';
        }
        if (!cv.domCell.startsWith('cel:') || cv.domCell.startsWith('cel:frag:') || cv.domCell.startsWith('cel:ext:frag:')) {
          return false;
        }
        if (!D.typeChainIncludes(db, cv.typeName, 'Element')) return false;
        const cc = D.overlayGet(state.heap, cv.domCell);
        if (!cc || cc.isSummary || !cc.meta) return false;
        if (cc.meta.attachedToDoc || cc.meta.hasForeignChild || cc.meta.domChildCleared || cc.meta.domSubtreeChildren) {
          return false;
        }
        const dec = cc.meta.domExactChildren;
        return !!(dec && dec.kind === D.V.CONCRETE && dec.value === '');
      }
      default:
        return false;
    }
  }

  function resolveCallReturnViaDB(ctx, state, instr, thisValue, argValues, loc, callee, isConstruct) {
    const out = resolveCallReturnViaDBInner(ctx, state, instr, thisValue, argValues, loc, callee, isConstruct);
    if (out && !out.definiteThrow && !out.mayThrow &&
        isGuaranteedNoThrowTypeDbCall(ctx, state, thisValue, argValues, out.desc, out.callName, isConstruct)) {
      out.noThrow = true;
    }
    return out;
  }

  function resolveCallReturnViaDBInner(ctx, state, instr, thisValue, argValues, loc, callee, isConstruct) {
    const db = ctx.typeDB;
    if (!db) return null;

    // Resolve the descriptor — same logic as the sink classifier.
    const resolved = resolveCallDescriptor(db, instr, callee, thisValue, !!isConstruct);
    if (!resolved) return null;
    const desc = resolved.desc;

    // Compute the return type. Concrete-string args feed
    // dynamic `fromArg` mappings so `createElement('iframe')`
    // returns `HTMLIFrameElement` not the default `HTMLElement`.
    const argStrings = argValues.map(v => {
      if (v && v.kind === D.V.CONCRETE && typeof v.value === 'string') return v.value;
      return null;
    });
    let returnType = TDB.resolveReturnType(desc, argStrings);

    const collectSelectorCandidates = (argVal) => {
      if (!argVal || argVal.kind === D.V.BOTTOM) return null;
      const out = [];
      let hasSym = false;
      const vs = D.disjunctVariants(unwrapPromiseValue(argVal));
      for (let i = 0; i < vs.length; i++) {
        const v = vs[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
          out.push(v.value);
        } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0 &&
            v.values.every(x => typeof x === 'string')) {
          for (let j = 0; j < v.values.length; j++) out.push(v.values[j]);
        } else {
          const mat = materializeSafeTemplateString(v);
          if (!mat) return null;
          out.push(mat.text);
          if (mat.hasSym) hasSym = true;
        }
      }
      return out.length > 0 ? { strings: out, hasSym } : null;
    };

    // Selector, HTML-schema, & tag-name narrowing for DOM queries:
    const callName = resolved.prop || instr.methodName || instr.calleeName || '';
    if (resolved.targetType === 'NodePath' && !isConstruct) {
      const folded = foldNodePathPosixCall(callName, argValues);
      if (folded !== null) {
        const resKind = typeof folded === 'boolean' ? 'boolean' : 'string';
        return { value: D.concrete(folded, resKind, loc), desc, chainIds: [], callName };
      }
    }
    const domIdx = ctx.htmlDomIndex || null;
    let multiReturnTypes = null;
    let inferredInnerTypes = null;
    let staticDocQueryEmpty = false;
    let detachedExactLen = null;
    let selMayThrow = false;
    const isSelectorApiCall =
      callName === 'querySelector' || callName === 'querySelectorAll' ||
      callName === 'closest' || callName === 'matches' ||
      callName === 'webkitMatchesSelector' || callName === 'msMatchesSelector';
    if (isSelectorApiCall && argValues.length >= 1) {
      const selInfo = collectSelectorCandidates(argValues[0]);
      if (selInfo) {
        const selStrings = selInfo.strings;
        const selHasSym = selInfo.hasSym;
        const validSelStrings = [];
        for (let si = 0; si < selStrings.length; si++) {
          const s = selStrings[si];
          const syntaxProbe = selHasSym ? s.replace(/jsaD\d+z/g, '0') : s;
          if (isValidCssSelectorList(syntaxProbe)) {
            validSelStrings.push(s);
          } else {
            selMayThrow = true;
          }
        }
        // WHATWG DOM §1.3 / Selectors Level 4 §3 ("parse a selector"):
        // an invalid CSS selector throws `DOMException("SyntaxError")`.
        if (!selHasSym && validSelStrings.length === 0) {
          return {
            definiteThrow: true,
            thrownValue: D.opaque([], 'DOMException', loc),
            desc,
            chainIds: [],
            callName,
          };
        }
        const isMatchesCall = callName === 'matches' ||
          callName === 'webkitMatchesSelector' || callName === 'msMatchesSelector';
        const isQueryOrMatchCall = callName === 'querySelector' || callName === 'querySelectorAll' ||
          callName === 'closest' || isMatchesCall;
        if (isQueryOrMatchCall &&
            validSelStrings.length > 0 && validSelStrings.length === selStrings.length) {
          // Selectors Level 4 §6.3: `[attr^=""]`, `[attr$=""]`, `[attr*=""]`,
          // `[attr~=""]`, and `[attr~="a b"]` never match any element in any DOM.
          if (validSelStrings.every(s => isEmptyAttrSelectorList(s))) {
            if (callName === 'querySelector' || callName === 'closest') {
              const out = { value: D.concrete(null, 'null', loc), desc, chainIds: [], callName };
              if (selMayThrow) {
                out.mayThrow = true;
                out.thrownValue = D.opaque([], 'DOMException', loc);
              }
              return out;
            }
            if (isMatchesCall) {
              const out = { value: D.concrete(false, 'boolean', loc), desc, chainIds: [], callName };
              if (selMayThrow) {
                out.mayThrow = true;
                out.thrownValue = D.opaque([], 'DOMException', loc);
              }
              return out;
            }
            staticDocQueryEmpty = true;
          }
          if (!staticDocQueryEmpty && !selHasSym) {
            const parsedList = [];
            let allParsed = true;
            for (let si = 0; si < validSelStrings.length; si++) {
              const parsed = extractRequiredTopLevelSelectorPredicates(validSelStrings[si]);
              if (!parsed) { allParsed = false; break; }
              parsedList.push(parsed);
            }
            if (allParsed && isStaticDocQueryEmpty(ctx, state, thisValue, parsedList)) {
              if (callName === 'querySelector' || callName === 'closest') {
                const out = { value: D.concrete(null, 'null', loc), desc, chainIds: [], callName };
                if (selMayThrow) {
                  out.mayThrow = true;
                  out.thrownValue = D.opaque([], 'DOMException', loc);
                }
                return out;
              }
              if (isMatchesCall) {
                const out = { value: D.concrete(false, 'boolean', loc), desc, chainIds: [], callName };
                if (selMayThrow) {
                  out.mayThrow = true;
                  out.thrownValue = D.opaque([], 'DOMException', loc);
                }
                return out;
              }
              staticDocQueryEmpty = true;
            }
          }
          // WHATWG HTML5 + Selectors Level 4 exact evaluation on tracked `cel:` subtrees.
          if (!staticDocQueryEmpty && (callName === 'querySelector' || callName === 'querySelectorAll') &&
              thisValue && thisValue.kind === D.V.OPAQUE &&
              typeof thisValue.domCell === 'string' && isTrackedDomSubtreeCell(thisValue.domCell)) {
            const detTree = buildExactDetachedTree(state, thisValue.domCell, thisValue.domSelfTag);
            if (detTree) {
              let allEvaluated = true;
              let commonCount = null;
              const matchedTagSet = new Set();
              for (let si = 0; si < validSelStrings.length; si++) {
                const ev = evaluateSelectorOnDetachedTree(detTree, validSelStrings[si]);
                if (!ev) { allEvaluated = false; break; }
                if (commonCount === null) commonCount = ev.count;
                else if (commonCount !== ev.count) commonCount = -1;
                for (let ti = 0; ti < ev.tags.length; ti++) matchedTagSet.add(ev.tags[ti]);
              }
              if (allEvaluated) {
                if (commonCount === 0) {
                  if (callName === 'querySelector') {
                    const out = { value: D.concrete(null, 'null', loc), desc, chainIds: [], callName };
                    if (selMayThrow) {
                      out.mayThrow = true;
                      out.thrownValue = D.opaque([], 'DOMException', loc);
                    }
                    return out;
                  }
                  staticDocQueryEmpty = true;
                } else if (callName === 'querySelectorAll' && commonCount > 0) {
                  detachedExactLen = commonCount;
                  if (matchedTagSet.size === 1) {
                    const singleTagTypes = resolveDomIndexTagSet(db, matchedTagSet);
                    if (singleTagTypes.length === 1) inferredInnerTypes = singleTagTypes;
                  }
                }
              }
            }
          }
        }
      }
    }
    if ((callName === 'querySelector' || callName === 'closest') &&
        returnType === 'HTMLElement' && argStrings[0]) {
      const selTypes = resolveSelectorElementTypes(db, argStrings[0], domIdx);
      if (selTypes.length === 1) {
        returnType = selTypes[0];
      } else if (selTypes.length > 1) {
        multiReturnTypes = selTypes;
      }
    } else if (callName === 'getElementById' && returnType === 'HTMLElement' &&
        argStrings[0] && domIdx && domIdx.byId) {
      const tagSet = domIdx.byId.get(argStrings[0]);
      const idTypes = resolveDomIndexTagSet(db, tagSet);
      if (idTypes.length === 1) returnType = idTypes[0];
      else if (idTypes.length > 1) multiReturnTypes = idTypes;
    } else if (callName === 'querySelectorAll' && returnType === 'NodeList' && argStrings[0]) {
      const selTypes = resolveSelectorElementTypes(db, argStrings[0], domIdx);
      if (selTypes.length > 0) inferredInnerTypes = selTypes;
    } else if (callName === 'getElementsByClassName' && returnType === 'HTMLCollection' &&
        argStrings[0] && domIdx && domIdx.byClass) {
      const classes = argStrings[0].trim().split(/\s+/).filter(Boolean);
      const sets = [];
      for (const cls of classes) {
        const ts = domIdx.byClass.get(cls);
        if (ts && ts.size > 0) sets.push(ts);
      }
      if (sets.length > 0) {
        const clsTypes = resolveDomIndexTagSet(db, intersectTagSets(sets));
        if (clsTypes.some(t => t !== 'HTMLElement')) inferredInnerTypes = clsTypes;
      }
    } else if (callName === 'getElementsByName' && returnType === 'NodeList' &&
        argStrings[0] && domIdx && domIdx.byName) {
      const tagSet = domIdx.byName.get(argStrings[0]);
      const nameTypes = resolveDomIndexTagSet(db, tagSet);
      if (nameTypes.some(t => t !== 'HTMLElement')) inferredInnerTypes = nameTypes;
    } else if ((callName === 'getElementsByTagName' || callName === 'getElementsByTagNameNS') &&
        returnType === 'HTMLCollection') {
      const tagArg = callName === 'getElementsByTagNameNS' ? argStrings[1] : argStrings[0];
      const tagType = tagArg && db.tagMap ? db.tagMap[tagArg.toLowerCase()] : null;
      if (tagType && dbType(db, tagType)) inferredInnerTypes = [tagType];
    } else if ((callName === 'item' || callName === 'namedItem') && returnType === 'HTMLElement' && thisValue) {
      const nonNullTv = D.disjunctVariants(thisValue).filter(
        v => !(v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
      );
      if (nonNullTv.length > 0 && nonNullTv.every(v => v && v.kind === D.V.OPAQUE && v.domEmpty)) {
        return { value: D.concrete(null, 'null', loc), desc: desc, chainIds: [], callName };
      }
      const itemTypes = [];
      const seenItem = new Set();
      for (const tv of D.disjunctVariants(thisValue)) {
        const it = iteratedElementTypeForValue(ctx, tv);
        if (it && !seenItem.has(it)) {
          seenItem.add(it);
          itemTypes.push(it);
        }
      }
      if (itemTypes.length === 1) returnType = itemTypes[0];
      else if (itemTypes.length > 1) multiReturnTypes = itemTypes;
    }

    // WHATWG DOM §4.4: `appendChild(node)`, `insertBefore(node, child)`,
    // `removeChild(child)` return their node argument (`arg0`);
    // `replaceChild(node, child)` returns the replaced `child` (`arg1`).
    if ((callName === 'appendChild' || callName === 'insertBefore' ||
         callName === 'removeChild' || callName === 'replaceChild') &&
        returnType === 'Node' && thisValue) {
      const retIdx = callName === 'replaceChild' ? 1 : 0;
      const retArg = argValues[retIdx];
      if (retArg && retArg.kind !== D.V.BOTTOM) {
        const nonNullArgVars = D.disjunctVariants(retArg).filter(
          v => v && v.kind !== D.V.BOTTOM &&
            !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
        );
        if (nonNullArgVars.length > 0 && nonNullArgVars.every(v =>
            v.kind === D.V.OPAQUE || v.kind === D.V.OBJECT)) {
          const retVal = nonNullArgVars.length === 1
            ? nonNullArgVars[0]
            : D.disjunct(nonNullArgVars, loc, db);
          return { value: retVal, desc: desc, chainIds: [], callName };
        }
      }
    }

    // Named DOM-state accessor (`el.getAttribute("data-x")`): when
    // analyzed code wrote that key through the matching writer, the
    // call returns what was written — labels, formula and all —
    // rather than an opaque `dom-state` read.
    const collectFiniteStringKeys = (val) => {
      if (!val || val.kind === D.V.BOTTOM) return null;
      const out = [];
      const seen = new Set();
      const vars = D.disjunctVariants(val);
      for (let i = 0; i < vars.length; i++) {
        const v = vars[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
          if (!seen.has(v.value)) { seen.add(v.value); out.push(v.value); }
        } else if (v.kind === D.V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values) && v.values.length > 0) {
          for (let j = 0; j < v.values.length; j++) {
            const s = v.values[j];
            if (typeof s !== 'string') return null;
            if (!seen.has(s)) { seen.add(s); out.push(s); }
          }
        } else {
          return null;
        }
      }
      return out.length > 0 ? out : null;
    };

    // WebIDL §3.7.4: Element.prototype attribute/selector methods perform an
    // interface brand check on `this` and throw `TypeError` for any receiver
    // whose platform interface is provably disjoint from `Element` (e.g.
    // `Document`, `Window`, `Text`, `Comment`, `DocumentFragment`).
    if ((callName === 'getAttribute' || callName === 'getAttributeNS' ||
         callName === 'hasAttribute' || callName === 'getAttributeNode' ||
         callName === 'matches' || callName === 'webkitMatchesSelector' ||
         callName === 'msMatchesSelector' || callName === 'closest') && thisValue) {
      const brandVars = D.disjunctVariants(thisValue);
      if (brandVars.length > 0 && brandVars.every(v =>
          v && v.kind === D.V.OPAQUE && v.typeName &&
          !D.typeChainIncludes(db, v.typeName, 'Element') &&
          !D.typeChainIncludes(db, 'Element', v.typeName))) {
        return { definiteThrow: true, thrownValue: D.opaque([], 'TypeError', loc), desc, chainIds: [], callName };
      }
    }

    // Named DOM-state accessor (`el.getAttribute("data-x")`): when
    // analyzed code wrote that key through the matching writer, the
    // call returns what was written — labels, formula and all —
    // rather than an opaque `dom-state` read.
    let trackedDomAcc = null;
    let hasUntrackedDom = false;
    if (desc.domStateRead && thisValue) {
      let fields = null;
      const singleField = domStateField(desc.domStateRead, argStrings);
      if (singleField) {
        fields = [singleField];
      } else if (desc.domStateRead.nameArg != null && argValues.length > desc.domStateRead.nameArg) {
        const keyStrs = collectFiniteStringKeys(argValues[desc.domStateRead.nameArg]);
        if (keyStrs) {
          fields = [];
          for (let ki = 0; ki < keyStrs.length; ki++) {
            const tmpArgs = argStrings.slice();
            tmpArgs[desc.domStateRead.nameArg] = keyStrs[ki];
            const f = domStateField(desc.domStateRead, tmpArgs);
            if (!f) { fields = null; break; }
            fields.push(f);
          }
        }
      }
      if (fields && fields.length > 0) {
        const isElemAttrRead = callName === 'getAttribute' || callName === 'getAttributeNS';
        const rawDomVariants = D.disjunctVariants(thisValue);
        const nonNullDomVariants = rawDomVariants.filter((v) => {
          if (v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) return false;
          if (isElemAttrRead && v && v.kind === D.V.OPAQUE && v.typeName &&
              !D.typeChainIncludes(db, v.typeName, 'Element') &&
              !D.typeChainIncludes(db, 'Element', v.typeName)) {
            return false;
          }
          return true;
        });
        const variants = nonNullDomVariants.length > 0 ? nonNullDomVariants : rawDomVariants;
        for (let fi = 0; fi < fields.length && !hasUntrackedDom; fi++) {
          const field = fields[fi];
          for (const variant of variants) {
            let vDomCell = variant.domCell || null;
            if (!vDomCell && variant.kind === D.V.OBJECT && variant.objId && state && state.heap) {
              const vc = D.overlayGetStruct(state.heap, variant.objId);
              const dm = vc ? D.cellMeta(vc, 'domCell') : null;
              if (dm && dm.kind === D.V.CONCRETE && typeof dm.value === 'string') vDomCell = dm.value;
            }
            let tracked = domCellRead(state, vDomCell, field);
            // The same state through its other face (the reflecting
            // property, `dataset`) or through another access path.
            if (!tracked && field.startsWith('attr:')) {
              tracked = domAttrFallbackRead(ctx, state, variant, field.slice('attr:'.length), loc);
            }
            if (tracked) {
              trackedDomAcc = trackedDomAcc ? D.join(trackedDomAcc, tracked, db) : tracked;
            } else {
              hasUntrackedDom = true;
              break;
            }
          }
        }
        if (trackedDomAcc && !hasUntrackedDom) {
          return { value: trackedDomAcc, desc: desc, chainIds: [], callName };
        }
      }
    }

    if (callName === 'hasAttribute' && argValues.length >= 1 && thisValue) {
      const attrKeys = argStrings[0] ? [argStrings[0]] : collectFiniteStringKeys(argValues[0]);
      const rawDomVariants = attrKeys ? D.disjunctVariants(thisValue) : null;
      const nonNullDomVariants = rawDomVariants ? rawDomVariants.filter((v) => {
        if (v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) return false;
        if (v && v.kind === D.V.OPAQUE && v.typeName &&
            !D.typeChainIncludes(db, v.typeName, 'Element') &&
            !D.typeChainIncludes(db, 'Element', v.typeName)) {
          return false;
        }
        return true;
      }) : null;
      if (attrKeys && nonNullDomVariants && nonNullDomVariants.length > 0) {
        let sawTrue = false;
        let sawFalse = false;
        let allKnown = true;
        for (let ki = 0; ki < attrKeys.length && allKnown; ki++) {
          const attrKey = attrKeys[ki];
          const attrField = 'attr:' + attrKey.toLowerCase();
          for (let vi = 0; vi < nonNullDomVariants.length; vi++) {
            const variant = nonNullDomVariants[vi];
            let vDomCell = variant.domCell || null;
            if (!vDomCell && variant.kind === D.V.OBJECT && variant.objId && state && state.heap) {
              const vc = D.overlayGetStruct(state.heap, variant.objId);
              const dm = vc ? D.cellMeta(vc, 'domCell') : null;
              if (dm && dm.kind === D.V.CONCRETE && typeof dm.value === 'string') vDomCell = dm.value;
            }
            let tracked = domCellRead(state, vDomCell, attrField);
            if (!tracked) {
              tracked = domAttrFallbackRead(ctx, state, variant, attrKey, loc);
            }
            if (!tracked || tracked.kind === D.V.BOTTOM) { allKnown = false; break; }
            const tVars = D.disjunctVariants(tracked);
            for (let ti = 0; ti < tVars.length; ti++) {
              const tv = tVars[ti];
              if (!tv || tv.kind === D.V.BOTTOM) continue;
              if (tv.kind === D.V.CONCRETE) {
                if (tv.value === null || tv.value === undefined) sawFalse = true;
                else sawTrue = true;
              } else if (tv.kind === D.V.ONE_OF && Array.isArray(tv.values) && tv.values.length > 0) {
                for (let oi = 0; oi < tv.values.length; oi++) {
                  if (tv.values[oi] === null || tv.values[oi] === undefined) sawFalse = true;
                  else sawTrue = true;
                }
              } else {
                allKnown = false;
                break;
              }
            }
            if (!allKnown) break;
          }
        }
        if (allKnown && (sawTrue || sawFalse)) {
          const resVal = (sawTrue && sawFalse)
            ? D.oneOf([true, false], 'boolean', loc)
            : D.concrete(sawTrue, 'boolean', loc);
          return { value: resVal, desc: desc, chainIds: [], callName };
        }
      }
    }

    if (callName === 'getAttributeNode' && argValues.length >= 1 && thisValue) {
      const attrKeys = argStrings[0] ? [argStrings[0]] : collectFiniteStringKeys(argValues[0]);
      const rawDomVariants = attrKeys ? D.disjunctVariants(thisValue) : null;
      const nonNullDomVariants = rawDomVariants ? rawDomVariants.filter((v) => {
        if (v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) return false;
        if (v && v.kind === D.V.OPAQUE && v.typeName &&
            !D.typeChainIncludes(db, v.typeName, 'Element') &&
            !D.typeChainIncludes(db, 'Element', v.typeName)) {
          return false;
        }
        return true;
      }) : null;
      if (attrKeys && nonNullDomVariants && nonNullDomVariants.length > 0) {
        let allAbsent = true;
        for (let ki = 0; ki < attrKeys.length && allAbsent; ki++) {
          const attrKey = attrKeys[ki];
          const attrField = 'attr:' + attrKey.toLowerCase();
          for (let vi = 0; vi < nonNullDomVariants.length; vi++) {
            const variant = nonNullDomVariants[vi];
            let vDomCell = variant.domCell || null;
            if (!vDomCell && variant.kind === D.V.OBJECT && variant.objId && state && state.heap) {
              const vc = D.overlayGetStruct(state.heap, variant.objId);
              const dm = vc ? D.cellMeta(vc, 'domCell') : null;
              if (dm && dm.kind === D.V.CONCRETE && typeof dm.value === 'string') vDomCell = dm.value;
            }
            let tracked = domCellRead(state, vDomCell, attrField);
            if (!tracked) {
              tracked = domAttrFallbackRead(ctx, state, variant, attrKey, loc);
            }
            if (!(tracked && tracked.kind === D.V.CONCRETE && tracked.value === null)) {
              allAbsent = false;
              break;
            }
          }
        }
        if (allAbsent) {
          return { value: D.concrete(null, 'null', loc), desc: desc, chainIds: [], callName };
        }
      }
    }

    // Compute the labels and context-scoped `sanitizedFor` set that
    // propagate to the return value.
    let resultLabels = D.EMPTY_LABELS;
    let resultSanitizedFor = null;
    const chainIds = [];

    if (desc.sanitizer === true) {
      if (Array.isArray(desc.sanitizes) && desc.sanitizes.length > 0) {
        for (const arg of argValues) {
          if (arg && arg.labels && arg.labels.size > 0) {
            resultLabels = mergeLabelSets(resultLabels, arg.labels);
          }
          if (arg && arg.assumptionIds) {
            for (const id of arg.assumptionIds) chainIds.push(id);
          }
        }
        if (thisValue && thisValue.labels && thisValue.labels.size > 0) {
          resultLabels = mergeLabelSets(resultLabels, thisValue.labels);
        }
        if (thisValue && thisValue.assumptionIds) {
          for (const id of thisValue.assumptionIds) chainIds.push(id);
        }
        if (resultLabels.size > 0) {
          resultSanitizedFor = desc.sanitizes;
        }
      }
    } else {
      const sanContributors = [];
      if (desc.preservesLabelsFromReceiver === true && thisValue) {
        if (thisValue.labels && thisValue.labels.size > 0) {
          resultLabels = mergeLabelSets(resultLabels, thisValue.labels);
        }
        if (thisValue.assumptionIds) {
          for (const id of thisValue.assumptionIds) chainIds.push(id);
        }
        sanContributors.push(thisValue);
      }
      if (desc.preservesLabelsFromArgs === true) {
        for (const arg of argValues) {
          if (!arg) continue;
          if (arg.labels && arg.labels.size > 0) {
            resultLabels = mergeLabelSets(resultLabels, arg.labels);
          }
          if (arg.assumptionIds) {
            for (const id of arg.assumptionIds) chainIds.push(id);
          }
          sanContributors.push(arg);
        }
      }
      if (typeof desc.preservesLabelsFromArg === 'number') {
        const arg = argValues[desc.preservesLabelsFromArg];
        if (arg && (arg.kind === D.V.OBJECT || arg.kind === D.V.DISJUNCT)) {
          const reached = collectReachableHeapTaint(state, [arg]);
          if (reached.labels.size > 0) {
            resultLabels = mergeLabelSets(resultLabels, reached.labels);
          }
          for (const id of reached.chainIds) chainIds.push(id);
        } else {
          if (arg && arg.labels && arg.labels.size > 0) {
            resultLabels = mergeLabelSets(resultLabels, arg.labels);
          }
          if (arg && arg.assumptionIds) {
            for (const id of arg.assumptionIds) chainIds.push(id);
          }
        }
        // Note: decoders (`decodeURIComponent`, `decodeURI`, `atob`)
        // intentionally drop `sanitizedFor` because decoding undoes
        // prior escaping. Canonicalizers (`path.normalize`) establish
        // `T_PATH_CANON` (preserving `C_PATH` if already proven), and POSIX
        // `path.normalize("/" + noBackslash)` establishes `T_PATH_ROOT_CLAMPED`
        // (anchored at `/` with zero `..` and zero `\` so `path.join(base, x)`
        // stays strictly inside `base`, while `path.resolve` still rejects it).
        if (desc.facts === 'path-canon' && resultLabels.size > 0) {
          resultSanitizedFor = TF.propagate('path-canon', arg ? TF.factsOfValue(arg) : null);
          if (resolved.targetType === 'NodePath' && callName === 'normalize' && arg) {
            const argVars = D.disjunctVariants(arg);
            let allRootNoBs = argVars.length > 0;
            for (let vi = 0; vi < argVars.length; vi++) {
              const av = argVars[vi];
              if (!av || av.kind === D.V.BOTTOM) continue;
              if (av.kind === D.V.CONCRETE && typeof av.value === 'string') {
                if (!av.value.startsWith('/') || av.value.indexOf('\\') !== -1) { allRootNoBs = false; break; }
              } else {
                const pre = av.strPattern && typeof av.strPattern.prefix === 'string' ? av.strPattern.prefix : '';
                const f = TF.factsOfValue(av);
                if (!pre.startsWith('/') || !f || !f.has(TF.charToken('\\'))) { allRootNoBs = false; break; }
              }
            }
            if (allRootNoBs) {
              const s = new Set(resultSanitizedFor || []);
              s.add(TF.T_PATH_ROOT_CLAMPED);
              s.add(TF.charToken('\\'));
              resultSanitizedFor = D.freezeSet(s);
            }
          }
        } else if (desc.facts === 'path-basename' && resultLabels.size > 0) {
          // Only sound when no non-empty `suffix` argument is supplied:
          // `basename("..foo", "foo") === ".."` can turn a non-`..` segment into `..`.
          const suffixArg = argValues.length >= 2 ? argValues[1] : null;
          const noSuffix = !suffixArg ||
            (suffixArg.kind === D.V.CONCRETE && (suffixArg.value === undefined || suffixArg.value === ''));
          if (noSuffix) {
            resultSanitizedFor = TF.propagate('path-basename', arg ? TF.factsOfValue(arg) : null);
          }
        } else if (desc.facts === 'path-dirname' && resultLabels.size > 0) {
          resultSanitizedFor = TF.propagate('path-dirname', arg ? TF.factsOfValue(arg) : null);
        }
      } else if (sanContributors.length > 0 && resultLabels.size > 0) {
        // Intersect `sanitizedFor` across all tainted contributors so
        // `"safe-".concat(encodeURIComponent(h))` stays safe for html
        // while `encodeURIComponent(h).replace("a", rawHash)` drops it.
        let carrier = null;
        for (const c of sanContributors) {
          if (!c || !c.labels || c.labels.size === 0) continue;
          if (!carrier) {
            carrier = c;
          } else {
            const mergedSan = D.mergeSanitizedFor(carrier, c, db);
            carrier = mergedSan
              ? D.withSanitizedFor(D.opaque([], null, loc, resultLabels), mergedSan)
              : D.opaque([], null, loc, resultLabels);
          }
        }
        // Facts survive a call only as far as the TypeDB method descriptor
        // declares (`facts: 'identity' | 'case' | 'trim' | 'repeat' | 'substring' | 'path-join' | 'path-canon'`);
        // the default is to drop them.
        if (carrier) {
          let factMode = desc.facts || null;
          if (factMode === 'repeat' && argValues.length >= 1 &&
              argValues[0] && argValues[0].kind === D.V.CONCRETE &&
              Number(argValues[0].value) === 1) {
            factMode = 'identity';
          }
          if ((carrier.sanitizedFor && carrier.sanitizedFor.size > 0) ||
              factMode === 'path-join' || factMode === 'path-canon') {
            resultSanitizedFor = TF.propagate(factMode, TF.factsOfValue(carrier));
          }
        }
        // POSIX `path.join(base, ...rest)` where `base` is an untainted
        // non-root directory (e.g. `"."` or `"/tmp/extract"`, NOT `"/"`) and
        // every subsequent argument is either untainted safe literal or carries
        // `T_PATH_ROOT_CLAMPED` / `T_PATH_REL_SAFE` / `C_PATH` / `T_PATH_SEG`
        // strips leading `/` and produces a path strictly contained under `base`.
        if (resolved.targetType === 'NodePath' && callName === 'join' &&
            argValues.length >= 2 && argValues[0] &&
            argValues[0].kind === D.V.CONCRETE && typeof argValues[0].value === 'string' &&
            (!argValues[0].labels || argValues[0].labels.size === 0)) {
          const base = argValues[0].value;
          const isRelSafeBase = base === '.' || base === './' ||
            (base.length >= 1 && !base.startsWith('/') && base.indexOf('\\') === -1 &&
             !/(?:^|\/)\.\.(?:\/|$)/.test(base));
          const isSafeNonRootBase = isRelSafeBase ||
            (base.length >= 2 && base !== '/' && base.indexOf('\\') === -1 &&
             !/(?:^|\/)\.\.(?:\/|$)/.test(base));
          if (isSafeNonRootBase) {
            let allRestClamped = true;
            let allRestNoBs = true;
            for (let ai = 1; ai < argValues.length; ai++) {
              const av = argValues[ai];
              if (!av || av.kind === D.V.BOTTOM) { allRestClamped = false; break; }
              const vars = D.disjunctVariants(av);
              for (let vi = 0; vi < vars.length; vi++) {
                const vv = vars[vi];
                if (!vv || vv.kind === D.V.BOTTOM) continue;
                if (!vv.labels || vv.labels.size === 0) {
                  if (vv.kind === D.V.CONCRETE && typeof vv.value === 'string' &&
                      vv.value.indexOf('\\') === -1 && !/(?:^|\/)\.\.(?:\/|$)/.test(vv.value)) {
                    continue;
                  }
                  allRestClamped = false;
                  break;
                }
                const vf = TF.factsOfValue(vv);
                if (!vf || !(vf.has(TF.T_PATH_ROOT_CLAMPED) || vf.has(TF.T_PATH_REL_SAFE) ||
                    vf.has(TF.C_PATH) || vf.has(TF.T_PATH_SEG))) {
                  allRestClamped = false;
                  break;
                }
                if (!vf.has(TF.charToken('\\')) &&
                    !vf.has(TF.T_PATH_REL_SAFE) && !vf.has(TF.T_PATH_SEG) &&
                    !vf.has(TF.T_NUM) && !vf.has(TF.T_SHELL_SAFE)) {
                  allRestNoBs = false;
                }
              }
              if (!allRestClamped) break;
            }
            if (allRestClamped) {
              const s = new Set(resultSanitizedFor || []);
              s.add(TF.C_PATH);
              s.add(TF.T_PATH_CANON);
              if (allRestNoBs) s.add(TF.charToken('\\'));
              if (isRelSafeBase && allRestNoBs) s.add(TF.T_PATH_REL_SAFE);
              resultSanitizedFor = D.freezeSet(s);
            }
          }
        }
      }
    }

    let sourceSym = null;
    if (desc.source) {
      const reason = sourceLabelToReason(desc.source);
      const srcCallName = resolved.prop || instr.methodName || instr.calleeName || '<call>';
      const assumption = ctx.assumptions.raise(
        reason,
        'call result of `' + srcCallName + '` carries source label `' + desc.source + '`',
        loc,
        { chain: chainIds.length > 0 ? chainIds : undefined }
      );
      chainIds.push(assumption.id);
      resultLabels = mergeLabelSets(resultLabels, D.freezeSet([desc.source]));
      let cookieKey = null;
      if (desc.delivery === 'cookie') {
        if (argStrings && argStrings[0]) {
          cookieKey = argStrings[0];
        } else if (argValues[0] && argValues[0].kind === D.V.OBJECT && argValues[0].objId) {
          const optCell = D.overlayGet(state.heap, argValues[0].objId);
          const nm = optCell && optCell.fields && optCell.fields.name;
          if (nm && nm.kind === D.V.CONCRETE && typeof nm.value === 'string' && nm.value) {
            cookieKey = nm.value;
          }
        }
      }
      const storageKey = ((desc.delivery === 'localStorage' || desc.delivery === 'sessionStorage') &&
        argStrings && argStrings[0]) ? argStrings[0] : null;
      if (desc.delivery) {
        const delivExtra = (storageKey || cookieKey) ? { storageKey, cookieKey } : null;
        recordSourceDelivery(ctx, desc.source, desc.delivery, assumption.id, null, delivExtra);
      }
      const keyArg0 = argStrings && argStrings[0] ? ':' + argStrings[0] : (cookieKey ? ':' + cookieKey : '');
      const disc = (resolved.targetType ? resolved.targetType + '.' : '') + srcCallName + keyArg0;
      const scope = desc.sourceScope != null
        ? desc.sourceScope
        : (EPHEMERAL_SOURCE_LABELS.has(desc.source) ? 'call' : 'page');
      const symMeta = {
        delivery: desc.delivery || null,
        typeName: resolved.targetType || null,
        prop: srcCallName,
      };
      if (storageKey) {
        symMeta.storageKey = storageKey;
      }
      if (cookieKey) {
        symMeta.cookieKey = cookieKey;
      }
      if (desc.jsonDecoded) {
        symMeta.jsonEncoded = true;
      }
      sourceSym = allocSourceSym(
        ctx, desc.source, loc, disc,
        readTypeToSort(returnType), scope, symMeta
      );
      // Fresh untrusted source is never pre-sanitized.
      resultSanitizedFor = null;
    }

    let result = D.opaque(chainIds, returnType, loc, resultLabels);
    if (isConstruct && resolved.targetType === 'GlobalDateCtor' && argValues.length === 0 &&
        resultLabels.size === 0 && result.kind === D.V.OPAQUE) {
      result = Object.freeze(Object.assign({}, result, { validDateNow: true }));
    }
    if ((callName === 'getTime' || callName === 'valueOf') && returnType === 'Number' &&
        thisValue && thisValue.kind === D.V.OPAQUE && thisValue.validDateNow &&
        resultLabels.size === 0 && !(ctx && ctx.tamper && ctx.tamper.builtinProtoTouched)) {
      result = D.interval(0, 8640000000000000, loc, undefined, true);
    }
    if (resultSanitizedFor && resultLabels.size > 0) {
      result = D.withSanitizedFor(result, resultSanitizedFor);
    }
    if (sourceSym && !desc.smtOp) {
      result = D.withFormula(result, sourceSym);
    }

    if (desc.innerType || desc.jsonDecoded) {
      const extra = {};
      if (desc.innerType) extra.innerType = desc.innerType;
      if (desc.jsonDecoded) extra.jsonDecoded = true;
      result = Object.freeze(Object.assign({}, result, extra));
    }
    if ((callName === 'querySelector' || callName === 'closest') &&
        result && result.kind === D.V.OPAQUE && !result.domSelfTag &&
        typeof argStrings[0] === 'string') {
      const tm = /^\s*([a-zA-Z][a-zA-Z0-9-]*)\s*$/.exec(argStrings[0]);
      if (tm) {
        result = Object.freeze(Object.assign({}, result, { domSelfTag: tm[1].toLowerCase() }));
      }
    }

    const docRecvVars = thisValue ? D.disjunctVariants(thisValue).filter(v =>
      v && v.kind === D.V.OPAQUE && (
        v.typeName === 'Document' || v.typeName === 'HTMLDocument' || v.typeName === 'XMLDocument'
      )
    ) : [];
    const isDocReceiver = docRecvVars.length > 0;
    const allMainDocRecv = isDocReceiver && docRecvVars.every(v => v.domCell === 'dom:global:document');
    const anyMainDocRecv = isDocReceiver && docRecvVars.some(v => v.domCell === 'dom:global:document');
    const allExtHtmlDocRecv = isDocReceiver && !anyMainDocRecv &&
      docRecvVars.every(v => typeof v.domCell === 'string' && v.domCell.startsWith('celdoc:html:'));
    if (desc.domIdentity) {
      const cell = domCellKey(desc.domIdentity,
        (thisValue && thisValue.typeName) || resolved.targetType || instr.calleeName || '',
        resolved.prop || instr.methodName || instr.calleeName || '',
        argStrings,
        thisValue && thisValue.domCell);
      const canonCell = canonicalDomCell(cell, resolved.prop || instr.methodName || instr.calleeName || '',
        argStrings, thisValue && thisValue.domCell);
      if (canonCell) result = D.withDomCell(result, canonCell);
    } else if ((callName === 'createElement' || callName === 'createElementNS') && isDocReceiver) {
      const tagArg = callName === 'createElementNS' ? argStrings[1] : argStrings[0];
      const isRawTag = !tagArg || RAW_TEXT_TAG_NAMES.has(tagArg.toLowerCase());
      const baseSid = siteObjId(ctx, state, instr, 'cel');
      const withTag = (val) => tagArg
        ? Object.freeze(Object.assign({}, val, { domSelfTag: tagArg.toLowerCase() }))
        : val;
      if (allMainDocRecv) {
        result = withTag(D.withDomCell(result, (isRawTag ? 'cel:raw:' : 'cel:') + baseSid));
      } else if (!anyMainDocRecv) {
        const extPref = isRawTag ? 'cel:ext:raw:' : (allExtHtmlDocRecv ? 'cel:ext:html:' : 'cel:ext:');
        result = withTag(D.withDomCell(result, extPref + baseSid));
      } else {
        const mainV = withTag(D.withDomCell(result, (isRawTag ? 'cel:raw:' : 'cel:') + baseSid));
        const extV = withTag(D.withDomCell(result, (isRawTag ? 'cel:ext:raw:' : 'cel:ext:') + baseSid));
        result = D.disjunct([mainV, extV], loc, db);
      }
    } else if (callName === 'createDocumentFragment' && isDocReceiver) {
      const baseSid = siteObjId(ctx, state, instr, 'cel');
      const withFragTag = (val) => Object.freeze(Object.assign({}, val, { domSelfTag: '#document-fragment' }));
      if (allMainDocRecv) {
        result = withFragTag(D.withDomCell(result, 'cel:frag:' + baseSid));
      } else if (!anyMainDocRecv) {
        result = withFragTag(D.withDomCell(result, 'cel:ext:frag:' + baseSid));
      } else {
        result = D.disjunct([
          withFragTag(D.withDomCell(result, 'cel:frag:' + baseSid)),
          withFragTag(D.withDomCell(result, 'cel:ext:frag:' + baseSid)),
        ], loc, db);
      }
    } else if (callName === 'createTextNode' && isDocReceiver) {
      const textEx = { domSelfTag: '#text', domHtml: D.EMPTY_DOM_HTML };
      const txtArg = argValues[0];
      if (txtArg) {
        const sp = txtArg.kind === D.V.STR_PATTERN
          ? (txtArg.pattern && typeof txtArg.pattern === 'object' ? txtArg.pattern : txtArg)
          : txtArg.strPattern;
        if (sp && typeof sp === 'object') textEx.strPattern = sp;
        if (txtArg.sanitizedFor && txtArg.sanitizedFor.size > 0) {
          textEx.sanitizedFor = txtArg.sanitizedFor;
        } else if (txtArg.kind === D.V.INTERVAL ||
            (txtArg.kind === D.V.OPAQUE && (txtArg.typeName === 'Number' || txtArg.typeName === 'Boolean' || txtArg.typeName === 'BigInt'))) {
          textEx.sanitizedFor = D.freezeSet(['C:no-res', 'C:safe-holes']);
        }
        if (txtArg.kind === D.V.CONCRETE && typeof txtArg.value === 'string' && !result.formula) {
          result = D.withFormula(result, SMT.mkConst(txtArg.value));
        }
      }
      const baseText = Object.freeze(Object.assign({}, result, textEx));
      if (allMainDocRecv) {
        result = D.withDomCell(baseText, 'celchar:' + siteObjId(ctx, state, instr, 'cel'));
      } else if (!anyMainDocRecv) {
        result = D.withDomCell(baseText, 'celchild:ext:detached');
      } else {
        result = D.disjunct([
          D.withDomCell(baseText, 'celchar:' + siteObjId(ctx, state, instr, 'cel')),
          D.withDomCell(baseText, 'celchild:ext:detached'),
        ], loc, db);
      }
    } else if (callName === 'createComment' && isDocReceiver) {
      const baseComment = Object.freeze(Object.assign({}, result, { domSelfTag: '#comment', domHtml: D.EMPTY_DOM_HTML }));
      if (allMainDocRecv) {
        result = D.withDomCell(baseComment, 'celchar:' + siteObjId(ctx, state, instr, 'cel'));
      } else if (!anyMainDocRecv) {
        result = D.withDomCell(baseComment, 'celchild:ext:detached');
      } else {
        result = D.disjunct([
          D.withDomCell(baseComment, 'celchar:' + siteObjId(ctx, state, instr, 'cel')),
          D.withDomCell(baseComment, 'celchild:ext:detached'),
        ], loc, db);
      }
    } else if ((callName === 'createHTMLDocument' || callName === 'createDocument' ||
        callName === 'parseFromString' || callName === 'parseHTMLUnsafe') && returnType === 'Document') {
      let docPrefix = 'celdoc:';
      if (callName === 'createHTMLDocument') {
        docPrefix = 'celdoc:html:';
      } else if (callName === 'parseHTMLUnsafe' ||
          (callName === 'parseFromString' && typeof argStrings[1] === 'string' &&
           argStrings[1].toLowerCase() === 'text/html')) {
        docPrefix = 'celdoc:parsed-html:';
      }
      result = D.withDomCell(result, docPrefix + siteObjId(ctx, state, instr, 'cel'));
    } else if (callName === 'createRange' && returnType === 'Range' && thisValue) {
      const docVars = D.disjunctVariants(thisValue);
      if (docVars.length > 0 &&
          docVars.every(v => v && typeof v.domCell === 'string' && v.domCell.startsWith('celdoc:'))) {
        result = D.withDomCell(result, 'celrange:inert');
      }
    }

    // WHATWG DOM §4.9 / Selectors Level 4 §5.1: the universal selector `*`
    // matches every Element (connected or disconnected).
    if ((callName === 'matches' || callName === 'webkitMatchesSelector' ||
         callName === 'msMatchesSelector') && returnType === 'Boolean' &&
        typeof argStrings[0] === 'string' && argStrings[0].trim() === '*' &&
        thisValue && thisValue.kind === D.V.OPAQUE && thisValue.typeName) {
      let curT = thisValue.typeName;
      const seenT = new Set();
      let isElem = false;
      while (curT && !seenT.has(curT)) {
        seenT.add(curT);
        if (curT === 'Element' || curT === 'HTMLElement' || curT === 'SVGElement') { isElem = true; break; }
        const td = dbType(db, curT);
        curT = td && td.extends ? td.extends : null;
      }
      if (isElem) {
        result = D.concrete(true, 'boolean', loc, result.labels);
      }
    }

    // Preserve HTML5 tag-set facet across String case folds (`node.nodeName.toLowerCase()`).
    if ((callName === 'toLowerCase' || callName === 'toUpperCase') &&
        thisValue && thisValue.kind === D.V.OPAQUE && thisValue.domHtml) {
      result = Object.freeze(Object.assign({}, result, { domHtml: thisValue.domHtml }));
    }

    // WHATWG DOM §4.4 (`cloneNode(deep)`): preserve receiver's node document,
    // type, self tag, and (when shallow, empty; when deep/unknown, tracked
    // subtree) HTML5 tag-set across both single and disjunctive Node receivers.
    if (callName === 'cloneNode' && thisValue) {
      const cRawVars = D.disjunctVariants(thisValue).filter(
        v => v && v.kind !== D.V.BOTTOM &&
          !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
      );
      if (cRawVars.length > 0 && cRawVars.every(v => v.kind === D.V.OPAQUE)) {
        const deepArg = argValues.length >= 1 ? argValues[0] : null;
        const isShallow = !deepArg || D.truthiness(deepArg) === false;
        const extCell = state && state.heap
          ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted')
          : null;
        const extAdopted = !!(extCell && extCell.fields && extCell.fields.extDocAdopted);
        const allowFreshTrackedCell = thisValue.kind === D.V.OPAQUE;
        const clonedParts = [];
        for (let ci = 0; ci < cRawVars.length; ci++) {
          const tv = cRawVars[ci];
          const isDocClone = tv.typeName === 'Document' ||
            (tv.typeName && D.typeChainIncludes(ctx.typeDB, tv.typeName, 'Document'));
          const isExtClone = typeof tv.domCell === 'string' && (
            tv.domCell.startsWith('celdoc:') ||
            tv.domCell.startsWith('cel:ext:') ||
            tv.domCell.startsWith('celchild:cel:ext:') ||
            tv.domCell.startsWith('celchild:celdoc:') ||
            tv.domCell === 'celchild:ext:detached' ||
            tv.domCell === 'celchild:ext:clone'
          );
          let isMainDocSource = false;
          if (!isDocClone && !isExtClone) {
            isMainDocSource = tv.domMainDoc === true ||
              tv.domCell === 'dom:Document.body' ||
              tv.domCell === 'dom:Document.head' ||
              tv.domCell === 'dom:Document.documentElement' ||
              tv.domCell === 'celchild:detached' ||
              tv.domCell === 'celchild:clone' ||
              (typeof tv.domCell === 'string' && (
                tv.domCell.startsWith('dom:getElementById(') ||
                tv.domCell.startsWith('dom:querySelector(')
              ));
            if (!isMainDocSource && typeof tv.domCell === 'string' && (
                tv.domCell.startsWith('celchar:') ||
                (tv.domCell.startsWith('cel:') && !tv.domCell.startsWith('cel:ext:')) ||
                (tv.domCell.startsWith('celchild:cel:') && !tv.domCell.startsWith('celchild:cel:ext:')))) {
              const rootCid = tv.domCell.startsWith('celchild:')
                ? tv.domCell.slice('celchild:'.length) : tv.domCell;
              const rc = state && state.heap ? D.overlayGet(state.heap, rootCid) : null;
              if (!(rc && rc.meta && rc.meta.adoptedToExtDoc)) isMainDocSource = true;
            }
          }
          let cloneDomCell = null;
          if (isDocClone) {
            cloneDomCell = (tv.domCell === 'dom:global:document' ||
                (typeof tv.domCell === 'string' &&
                 (tv.domCell.startsWith('celdoc:html:') || tv.domCell.startsWith('celdoc:parsed-html:'))))
              ? 'celdoc:html:clone'
              : 'celdoc:clone';
          } else if (isExtClone) {
            cloneDomCell = 'celchild:ext:clone';
          } else if (isMainDocSource) {
            cloneDomCell = 'celchild:clone';
          }
          if (allowFreshTrackedCell && !isDocClone && typeof tv.domCell === 'string' &&
              isTrackedDomSubtreeCell(tv.domCell) && state && state.heap) {
            const srcCell = D.overlayGet(state.heap, tv.domCell);
            if (srcCell && !srcCell.isSummary && srcCell.meta &&
                !srcCell.meta.hasForeignChild && !srcCell.meta.domChildCleared &&
                !srcCell.meta.any && !srcCell.meta.widened && !srcCell.meta.computedWrite) {
              const candCid = (isExtClone ? 'cel:ext:' : 'cel:') + siteObjId(ctx, state, instr, 'cel');
              if (candCid !== tv.domCell && !D.overlayGetRaw(state.heap, candCid)) {
                cloneDomCell = candCid;
              }
            }
          }
          const cloneEx = {};
          if (cloneDomCell) cloneEx.domCell = cloneDomCell;
          if (isMainDocSource && !extAdopted) cloneEx.domMainDoc = true;
          if (tv.typeName && returnType === 'Node') cloneEx.typeName = tv.typeName;
          if (tv.domSelfTag) cloneEx.domSelfTag = tv.domSelfTag;
          if (isShallow) {
            cloneEx.domHtml = D.EMPTY_DOM_HTML;
          } else {
            const cloneDh = readTrackedDomSubtreeHtml(state, tv);
            if (cloneDh) cloneEx.domHtml = cloneDh;
          }
          clonedParts.push(Object.freeze(Object.assign({}, result, cloneEx)));
        }
        result = clonedParts.length === 1 ? clonedParts[0] : D.disjunct(clonedParts, loc, db);
      }
    }

    // Propagate detached subtree identity across element/collection queries on
    // freshly-created unattached DOM subtrees (`frag.querySelectorAll(...)`,
    // `tip.getElementsByTagName('*')`).
    if ((callName === 'querySelector' || callName === 'querySelectorAll' ||
         callName === 'getElementsByTagName' || callName === 'getElementsByTagNameNS' ||
         callName === 'getElementsByClassName') && thisValue) {
      const qVars = D.disjunctVariants(thisValue).filter(
        v => v && v.kind !== D.V.BOTTOM &&
          !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
      );
      if (qVars.length > 0) {
        let commonDetached = null;
        let querySubDh = D.EMPTY_DOM_HTML;
        for (let qi = 0; qi < qVars.length; qi++) {
          const qv = qVars[qi];
          let dc = null;
          if (qv.kind === D.V.OPAQUE && typeof qv.domCell === 'string') {
            if (isTrackedDomSubtreeCell(qv.domCell)) {
              const tc = D.overlayGet(state.heap, qv.domCell);
              if (!(tc && tc.meta && (tc.meta.hasForeignChild || tc.meta.attachedToDoc))) {
                dc = 'celchild:' + qv.domCell;
              }
            } else if (qv.domCell.startsWith('celchild:')) {
              const rootId = qv.domCell.startsWith('celchild:cel:')
                ? qv.domCell.slice('celchild:'.length)
                : qv.domCell;
              const rtc = D.overlayGet(state.heap, rootId);
              const selfC = rootId !== qv.domCell ? D.overlayGet(state.heap, qv.domCell) : rtc;
              if (!(rtc && rtc.meta && (rtc.meta.hasForeignChild || rtc.meta.attachedToDoc)) &&
                  !(selfC && selfC.meta && selfC.meta.attachedToDoc)) {
                dc = qv.domCell;
              }
            }
          }
          if (!dc) { commonDetached = null; break; }
          if (commonDetached === null) commonDetached = dc;
          else if (commonDetached !== dc) {
            const anyExt = commonDetached.startsWith('celchild:cel:ext:') ||
              commonDetached.startsWith('celchild:celdoc:') ||
              commonDetached === 'celchild:ext:detached' ||
              dc.startsWith('celchild:cel:ext:') ||
              dc.startsWith('celchild:celdoc:') ||
              dc === 'celchild:ext:detached';
            commonDetached = anyExt ? 'celchild:ext:detached' : 'celchild:detached';
          }
          if (querySubDh) {
            const qDh = readTrackedDomSubtreeHtml(state, qv);
            querySubDh = qDh ? D.mergeDomHtml(querySubDh, qDh) : null;
          }
        }
        if (commonDetached) {
          result = D.withDomCell(result, commonDetached);
          if (querySubDh && result && result.kind === D.V.OPAQUE) {
            result = Object.freeze(Object.assign({}, result, { domHtml: querySubDh }));
          }
        } else if (result && result.kind === D.V.OPAQUE && !result.domCell) {
          const extCell = state && state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted') : null;
          const extAdopted = !!(extCell && extCell.fields && extCell.fields.extDocAdopted);
          const isCelNotExtAdopted = (dc) => {
            const rootCid = dc.startsWith('celchild:') ? dc.slice('celchild:'.length) : dc;
            const rc = state && state.heap ? D.overlayGet(state.heap, rootCid) : null;
            return !(rc && rc.meta && rc.meta.adoptedToExtDoc);
          };
          if (!extAdopted && qVars.every(qv => qv && qv.kind === D.V.OPAQUE && (
              qv.domMainDoc === true ||
              qv.domCell === 'dom:global:document' ||
              qv.domCell === 'dom:Document.body' ||
              qv.domCell === 'dom:Document.head' ||
              qv.domCell === 'dom:Document.documentElement' ||
              qv.domCell === 'celchild:detached' ||
              qv.domCell === 'celchild:clone' ||
              (typeof qv.domCell === 'string' && (
                qv.domCell.startsWith('dom:getElementById(') ||
                qv.domCell.startsWith('dom:querySelector(') ||
                ((qv.domCell.startsWith('celchar:') ||
                  (qv.domCell.startsWith('cel:') && !qv.domCell.startsWith('cel:ext:')) ||
                  (qv.domCell.startsWith('celchild:cel:') && !qv.domCell.startsWith('celchild:cel:ext:'))) &&
                 isCelNotExtAdopted(qv.domCell))
              ))))) {
            result = Object.freeze(Object.assign({}, result, { domMainDoc: true }));
          }
        }
      }
    }

    // WHATWG DOM §4.2.2 / §4.4 / §4.9: `Node.prototype.getRootNode` and
    // `Element.prototype.closest` always return an inclusive ancestor in the
    // receiver's node tree, sharing the receiver's node document (`domMainDoc`
    // or `dom:global:document` when no cross-document adoption has occurred).
    if ((callName === 'getRootNode' || callName === 'closest') &&
        result && result.kind === D.V.OPAQUE && !result.domCell && thisValue) {
      const extCell = state && state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted') : null;
      const extAdopted = !!(extCell && extCell.fields && extCell.fields.extDocAdopted);
      if (!extAdopted) {
        const isCelNotExtAdopted = (dc) => {
          const rootCid = dc.startsWith('celchild:') ? dc.slice('celchild:'.length) : dc;
          const rc = state && state.heap ? D.overlayGet(state.heap, rootCid) : null;
          return !(rc && rc.meta && rc.meta.adoptedToExtDoc);
        };
        const rVars = D.disjunctVariants(thisValue).filter(
          v => v && v.kind !== D.V.BOTTOM &&
            !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
        );
        const allMain = rVars.length > 0 && rVars.every(rv => rv && rv.kind === D.V.OPAQUE && (
          rv.domMainDoc === true ||
          rv.domCell === 'dom:global:document' ||
          rv.domCell === 'dom:Document.body' ||
          rv.domCell === 'dom:Document.head' ||
          rv.domCell === 'dom:Document.documentElement' ||
          rv.domCell === 'celchild:detached' ||
          rv.domCell === 'celchild:clone' ||
          (typeof rv.domCell === 'string' && (
            rv.domCell.startsWith('dom:getElementById(') ||
            rv.domCell.startsWith('dom:querySelector(') ||
            ((rv.domCell.startsWith('celchar:') ||
              (rv.domCell.startsWith('cel:') && !rv.domCell.startsWith('cel:ext:')) ||
              (rv.domCell.startsWith('celchild:cel:') && !rv.domCell.startsWith('celchild:cel:ext:'))) &&
             isCelNotExtAdopted(rv.domCell))
          ))
        ));
        if (allMain) {
          if (callName === 'getRootNode') {
            if (rVars.every(rv => rv.domCell === 'dom:global:document')) {
              result = D.withDomCell(D.opaque(chainIds, 'Document', loc, resultLabels), 'dom:global:document');
            } else {
              result = D.disjunct([
                D.withDomCell(D.opaque(chainIds, 'Document', loc, resultLabels), 'dom:global:document'),
                Object.freeze(Object.assign({}, result, { domMainDoc: true })),
              ], loc, db);
            }
          } else {
            result = Object.freeze(Object.assign({}, result, { domMainDoc: true }));
          }
        }
      }
    }

    // HTML5 detached-subtree tag-set emptiness decision for descendant tag
    // queries (`el.getElementsByTagName("script")`, `frag.querySelectorAll("script")`).
    if ((callName === 'getElementsByTagName' || callName === 'getElementsByTagNameNS' ||
         callName === 'querySelectorAll') &&
        (returnType === 'HTMLCollection' || returnType === 'NodeList') && thisValue) {
      let queryTag = null;
      if (callName === 'getElementsByTagName') queryTag = argStrings[0];
      else if (callName === 'getElementsByTagNameNS') queryTag = argStrings[1];
      else if (callName === 'querySelectorAll' && argStrings[0]) {
        const sm = /^\s*([a-z][a-z0-9-]*)\s*$/i.exec(argStrings[0]);
        if (sm) queryTag = sm[1];
      }
      if (queryTag) {
        const rawVars = D.disjunctVariants(thisValue);
        const nonNullVars = rawVars.filter(
          v => v && v.kind !== D.V.BOTTOM &&
            !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
        );
        let allEmpty = nonNullVars.length > 0;
        for (let vi = 0; vi < nonNullVars.length && allEmpty; vi++) {
          const tvDh = readTrackedDomSubtreeHtml(state, nonNullVars[vi]);
          if (!tvDh || !D.domHtmlCannotContainTag(tvDh, queryTag)) {
            allEmpty = false;
            break;
          }
        }
        if (allEmpty) {
          result = Object.freeze(Object.assign({}, result, { domEmpty: true }));
        }
      }
    }
    if (staticDocQueryEmpty && result && result.kind === D.V.OPAQUE && !result.domEmpty) {
      result = Object.freeze(Object.assign({}, result, { domEmpty: true }));
    } else if (typeof detachedExactLen === 'number' && detachedExactLen >= 1 &&
        result && result.kind === D.V.OPAQUE && !result.domEmpty) {
      result = Object.freeze(Object.assign({}, result, { domExactLen: detachedExactLen }));
    }

    if (desc.smtOp) {
      const recvFormula = formulaForValue(ctx, thisValue, loc);
      const argFormulas = argValues.map(v => formulaForValue(ctx, v, loc));
      const upstreamHadFormula =
        !!recvFormula || argFormulas.some(f => !!f);
      if (upstreamHadFormula) {
        const derived = applySmtCallOp(desc.smtOp, recvFormula, argFormulas);
        if (derived) {
          result = D.withFormula(result, derived);
        } else {
          const smtCallName = resolved.prop || instr.methodName || instr.calleeName || '<call>';
          const opLabel = desc.smtOp.indexOf('unmodelled:') === 0
            ? desc.smtOp.slice('unmodelled:'.length)
            : desc.smtOp;
          const a = ctx.assumptions.raise(
            REASONS.UNSOLVABLE_MATH,
            'SMT model for `' + smtCallName + '` (op: ' + opLabel + ') ' +
            'not yet implemented; downstream PoC synthesis on this ' +
            'value will fall back to the demo payload for its sink kind',
            loc,
            { chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(a.id);
          // Preserve innerType, domCell, and sanitizedFor on `result`.
          result = D.withAssumptionIds(result, [a.id]);
        }
      }
    }

    const canRefineInnerType = !!(inferredInnerTypes && inferredInnerTypes.length > 0 && (
      !result.innerType ||
      inferredInnerTypes.every(it => D.typeChainIncludes(db, it, result.innerType))
    ));
    if (multiReturnTypes && multiReturnTypes.length > 1) {
      result = D.disjunct(
        multiReturnTypes.map(tn => Object.freeze(Object.assign({}, result, { typeName: tn }))),
        loc,
        db
      );
    } else if (canRefineInnerType && inferredInnerTypes.length === 1) {
      result = Object.freeze(Object.assign({}, result, { innerType: inferredInnerTypes[0] }));
    } else if (canRefineInnerType && inferredInnerTypes.length > 1) {
      result = D.disjunct(
        inferredInnerTypes.map(it => Object.freeze(Object.assign({}, result, { innerType: it }))),
        loc,
        db
      );
    }

    if (trackedDomAcc && hasUntrackedDom) {
      result = D.join(trackedDomAcc, result, db);
    }
    if (ctx && ctx.tamper.protoWrites && result && result.labels && result.labels.size > 0) {
      let viaAcc = null;
      const collectViaFrom = (v) => {
        if (!v || v.kind === D.V.BOTTOM) return;
        const vv = D.collectVia(v);
        if (vv && vv.length > 0) viaAcc = viaAcc ? viaAcc.concat(vv) : vv.slice();
      };
      if (desc.preservesLabelsFromReceiver === true) collectViaFrom(thisValue);
      if (desc.preservesLabelsFromArgs === true || desc.sanitizes) {
        for (let ai = 0; ai < argValues.length; ai++) collectViaFrom(argValues[ai]);
      } else if (typeof desc.preservesLabelsFromArg === 'number') {
        collectViaFrom(argValues[desc.preservesLabelsFromArg]);
      }
      if (viaAcc && viaAcc.length > 0) {
        result = D.withVia(result, viaAcc);
      }
    }
    if (desc.nullable === true) {
      result = D.disjunct([result, D.concrete(null, 'null', loc)], loc, db);
    }

    const out = { value: result, desc: desc, chainIds: chainIds, callName };
    if (selMayThrow) {
      out.mayThrow = true;
      out.thrownValue = D.opaque([], 'DOMException', loc);
    } else if (desc && (desc.mayThrow || (Array.isArray(desc.throws) && desc.throws.length > 0))) {
      out.mayThrow = true;
      if (Array.isArray(desc.throws) && desc.throws.length > 0) {
        let thAcc = null;
        for (let ti = 0; ti < desc.throws.length; ti++) {
          const ev = D.opaque([], desc.throws[ti], loc);
          thAcc = thAcc ? D.join(thAcc, ev, db) : ev;
        }
        out.thrownValue = thAcc;
      } else {
        out.thrownValue = D.opaque([], 'Error', loc);
      }
    }
    return out;
  }

  function applyCallWrites(ctx, state, thisValue, argValues, desc, loc, callName, resultVal) {
    if (!desc) return state;
    const db = ctx.typeDB;
    if (resultVal && (callName === 'createElement' || callName === 'createElementNS' ||
         callName === 'createDocumentFragment')) {
      let nsFieldVal = null;
      if (callName === 'createElementNS' && argValues && argValues.length >= 1) {
        const nsArg = argValues[0];
        if (nsArg && nsArg.kind === D.V.CONCRETE) {
          if (nsArg.value === null || nsArg.value === undefined || nsArg.value === '') {
            nsFieldVal = D.concrete(null, 'null', loc);
          } else if (typeof nsArg.value === 'string') {
            nsFieldVal = D.concrete(nsArg.value, 'string', loc, nsArg.labels);
          }
        }
      }
      const rvs = D.disjunctVariants(resultVal);
      const isCreateElem = callName === 'createElement' || callName === 'createElementNS';
      const isForeignNs = callName === 'createElementNS' &&
        !(nsFieldVal && nsFieldVal.kind === D.V.CONCRETE && nsFieldVal.value === 'http://www.w3.org/1999/xhtml');
      for (let ri = 0; ri < rvs.length; ri++) {
        const rv = rvs[ri];
        if (rv && rv.kind === D.V.OPAQUE && rv.domCell) {
          state = domSubtreeInitCell(state, rv.domCell, loc, rv.domSelfTag || null);
          if (nsFieldVal) {
            state = writeHeapField(state, rv.domCell, 'namespaceURI', nsFieldVal);
          }
          if (isCreateElem && !rv.domCell.startsWith('cel:ext:') && state && state.heap) {
            const anyStarC = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:*');
            if (!(anyStarC && anyStarC.fields && anyStarC.fields['anyTag:*'])) {
              if (!isForeignNs && typeof rv.domSelfTag === 'string' && rv.domSelfTag.length > 0) {
                const atk = 'anyTag:' + rv.domSelfTag.toLowerCase();
                const curAtk = D.overlayGetField(state.heap, 'dom:__attrsDirty', atk);
                if (!(curAtk && curAtk.fields && curAtk.fields[atk])) {
                  state = writeHeapField(state, 'dom:__attrsDirty', atk, D.concrete(true, 'boolean'));
                }
              } else {
                state = writeHeapField(state, 'dom:__attrsDirty', 'anyTag:*', D.concrete(true, 'boolean'));
              }
            }
          }
        }
      }
    }
    if (callName === 'createProcessingInstruction' || callName === 'createDocumentType') {
      const anyStarC = state && state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:*') : null;
      if (!(anyStarC && anyStarC.fields && anyStarC.fields['anyTag:*'])) {
        state = writeHeapField(state, 'dom:__attrsDirty', 'anyTag:*', D.concrete(true, 'boolean'));
      }
    }
    if (resultVal && (callName === 'parseFromString' || callName === 'parseHTMLUnsafe') &&
        argValues && argValues.length >= 1) {
      const prvs = D.disjunctVariants(resultVal);
      for (let ri = 0; ri < prvs.length; ri++) {
        const rv = prvs[ri];
        if (rv && rv.kind === D.V.OPAQUE && typeof rv.domCell === 'string' &&
            rv.domCell.startsWith('celdoc:parsed-html:')) {
          state = domParsedDocSeedBody(state, 'celchild:' + rv.domCell + ':body', argValues[0], loc);
        }
      }
    }
    if (resultVal && callName === 'cloneNode' && thisValue && thisValue.kind === D.V.OPAQUE &&
        typeof thisValue.domCell === 'string' && isTrackedDomSubtreeCell(thisValue.domCell) &&
        resultVal.kind === D.V.OPAQUE && typeof resultVal.domCell === 'string' &&
        isTrackedDomSubtreeCell(resultVal.domCell) && resultVal.domCell !== thisValue.domCell &&
        state && state.heap) {
      const deepArg = argValues && argValues.length >= 1 ? argValues[0] : null;
      const deepTruth = !deepArg ? false : D.truthiness(deepArg);
      const isShallow = deepTruth === false;
      const isDeep = deepTruth === true;
      const seenSrc = new Set();
      const queue = [{ srcCid: thisValue.domCell, dstCid: resultVal.domCell, parentDst: null, tagHint: resultVal.domSelfTag || null }];
      for (let qi = 0; qi < queue.length; qi++) {
        const item = queue[qi];
        if (seenSrc.has(item.srcCid)) continue;
        seenSrc.add(item.srcCid);
        const srcCell = D.overlayGet(state.heap, item.srcCid);
        const tagMeta = srcCell && srcCell.meta ? srcCell.meta.domExactTag : null;
        const tagStr = (tagMeta && tagMeta.kind === D.V.CONCRETE && typeof tagMeta.value === 'string')
          ? tagMeta.value : item.tagHint;
        state = domSubtreeInitCell(state, item.dstCid, loc, tagStr);
        if (item.parentDst) {
          state = domSubtreeLinkChild(state, item.parentDst, item.dstCid, loc);
        }
        if (!srcCell) continue;
        if (srcCell.fields) {
          const fKeys = Object.keys(srcCell.fields);
          for (let fi = 0; fi < fKeys.length; fi++) {
            const fk = fKeys[fi];
            if (isShallow && (fk === 'innerHTML' || fk === 'outerHTML' || fk === 'textContent' || fk === 'innerText')) {
              continue;
            }
            state = writeHeapField(state, item.dstCid, fk, srcCell.fields[fk]);
          }
        }
        if (srcCell.meta) {
          if (srcCell.meta.celClassAll) {
            state = writeHeapMeta(state, item.dstCid, 'celClassAll', srcCell.meta.celClassAll);
          }
          if (srcCell.meta.celClassVals) {
            state = writeHeapMeta(state, item.dstCid, 'celClassVals', srcCell.meta.celClassVals);
          }
        }
        if (isShallow) continue;
        if (srcCell.meta && srcCell.meta.domSubtreeHtml) {
          state = writeHeapMeta(state, item.dstCid, 'domSubtreeHtml', srcCell.meta.domSubtreeHtml);
        }
        const dec = srcCell.meta && !srcCell.isSummary &&
          !srcCell.meta.hasForeignChild && !srcCell.meta.domChildCleared
          ? srcCell.meta.domExactChildren : null;
        if (isDeep && dec && dec.kind === D.V.CONCRETE && typeof dec.value === 'string') {
          if (dec.value === '') {
            state = domExactSetChildren(state, item.dstCid, '', loc);
          } else {
            const parts = dec.value.split('\n');
            const outParts = [];
            let allOk = true;
            for (let pi = 0; pi < parts.length; pi++) {
              const p = parts[pi];
              if (p === 'H') {
                outParts.push('H');
              } else if (p.startsWith('C:')) {
                const cSrc = p.slice(2);
                const cDst = item.dstCid + ':c' + pi;
                outParts.push('C:' + cDst);
                queue.push({ srcCid: cSrc, dstCid: cDst, parentDst: item.dstCid, tagHint: null });
              } else {
                allOk = false;
                break;
              }
            }
            if (allOk) {
              state = domExactSetChildren(state, item.dstCid, outParts.join('\n'), loc);
            } else {
              state = domExactClearChildren(state, item.dstCid);
            }
          }
        } else {
          state = domExactClearChildren(state, item.dstCid);
        }
      }
    }
    const isUnattachedDetachedParent = (st, pv) => {
      if (!pv || pv.kind !== D.V.OPAQUE || typeof pv.domCell !== 'string') return false;
      if (pv.domCell.startsWith('cel:')) {
        const pc = D.overlayGet(st.heap, pv.domCell);
        return !(pc && pc.meta && pc.meta.attachedToDoc);
      }
      if (pv.domCell.startsWith('celchild:')) {
        const selfC = D.overlayGet(st.heap, pv.domCell);
        if (selfC && selfC.meta && selfC.meta.attachedToDoc) return false;
        const rid = pv.domCell.startsWith('celchild:cel:') ? pv.domCell.slice('celchild:'.length) : pv.domCell;
        const rc = rid !== pv.domCell ? D.overlayGet(st.heap, rid) : selfC;
        return !(rc && rc.meta && rc.meta.attachedToDoc);
      }
      return false;
    };
    const isCelNotAdoptedToExt = (st, dc) => {
      const rootCid = dc.startsWith('celchild:') ? dc.slice('celchild:'.length) : dc;
      const rc = st && st.heap ? D.overlayGet(st.heap, rootCid) : null;
      return !(rc && rc.meta && rc.meta.adoptedToExtDoc);
    };
    const isDefinitelyMainDocNode = (st, v) => !!(v && v.kind === D.V.OPAQUE && (
      v.domMainDoc === true ||
      v.domCell === 'dom:global:document' ||
      v.domCell === 'dom:Document.body' ||
      v.domCell === 'dom:Document.head' ||
      v.domCell === 'dom:Document.documentElement' ||
      v.domCell === 'celchild:detached' ||
      v.domCell === 'celchild:clone' ||
      (typeof v.domCell === 'string' && (
        v.domCell.startsWith('dom:getElementById(') ||
        v.domCell.startsWith('dom:querySelector(') ||
        ((v.domCell.startsWith('celchar:') ||
          (v.domCell.startsWith('cel:') && !v.domCell.startsWith('cel:ext:')) ||
          (v.domCell.startsWith('celchild:cel:') && !v.domCell.startsWith('celchild:cel:ext:'))) &&
         isCelNotAdoptedToExt(st, v.domCell))
      ))
    ));
    const isDefinitelyExtOrNonNode = (v) => {
      if (!v || v.kind === D.V.BOTTOM) return true;
      if (v.kind === D.V.CONCRETE || v.kind === D.V.ONE_OF || v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN) return true;
      if (v.kind === D.V.OPAQUE) {
        if (v.typeName === 'String' || v.typeName === 'Number' || v.typeName === 'Boolean') return true;
        if (typeof v.domCell === 'string' && (
            v.domCell.startsWith('celdoc:') || v.domCell.startsWith('cel:ext:') ||
            v.domCell.startsWith('celchild:cel:ext:') ||
            v.domCell.startsWith('celchild:celdoc:') ||
            v.domCell === 'celchild:ext:detached' ||
            v.domCell === 'celchild:ext:clone')) {
          return true;
        }
      }
      return false;
    };
    const isDomNodeOrDocType = (v) => {
      if (!v || v.kind !== D.V.OPAQUE || !v.typeName) return false;
      if (v.typeName === 'Document' || v.typeName === 'HTMLDocument' || v.typeName === 'XMLDocument' ||
          v.typeName === 'Node' || v.typeName === 'Element' || v.typeName === 'HTMLElement' ||
          v.typeName === 'DocumentFragment' || v.typeName === 'ShadowRoot') return true;
      return D.typeChainIncludes(db, v.typeName, 'Node');
    };
    const collectConcreteStrList = (val) => {
      if (!val || val.kind === D.V.BOTTOM) return [];
      const out = [];
      const vs = D.disjunctVariants(val);
      for (let i = 0; i < vs.length; i++) {
        const v = vs[i];
        if (!v || v.kind === D.V.BOTTOM) continue;
        if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
          out.push(v.value);
        } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.every(x => typeof x === 'string')) {
          for (let j = 0; j < v.values.length; j++) out.push(v.values[j]);
        } else {
          return null;
        }
      }
      return out;
    };
    const collectCleanDetachedCelClosure = (st, rootCid, outSet) => {
      const work = [rootCid];
      const seen = new Set([rootCid]);
      while (work.length > 0) {
        const cid = work.pop();
        const rc = D.overlayGet(st.heap, cid);
        if (rc && rc.meta && (rc.meta.attachedToDoc || rc.meta.hasForeignMainDocChild)) {
          return false;
        }
        outSet.add(cid);
        const chVal = rc && rc.meta ? rc.meta.domSubtreeChildren : null;
        if (chVal && chVal.kind !== D.V.BOTTOM) {
          const chStrs = collectConcreteStrList(chVal);
          if (!chStrs) return false;
          for (let i = 0; i < chStrs.length; i++) {
            const childId = chStrs[i];
            if (!seen.has(childId)) {
              seen.add(childId);
              work.push(childId);
            }
          }
        }
      }
      return true;
    };
    const markExtDocAdoptedIfNeeded = (st, targetV, childVals) => {
      if (!st || !st.heap || !targetV) return st;
      const curFlag = D.overlayGetField(st.heap, 'dom:__attrsDirty', 'extDocAdopted');
      if (curFlag && curFlag.fields && curFlag.fields.extDocAdopted) return st;
      let targetMayBeExt = false;
      const tvs = D.disjunctVariants(targetV);
      for (let ti = 0; ti < tvs.length; ti++) {
        const tv = tvs[ti];
        if (!tv || tv.kind === D.V.BOTTOM ||
            (tv.kind === D.V.CONCRETE && (tv.value === null || tv.value === undefined))) continue;
        // Only a typed DOM Node/Document receiver can adopt a child into an
        // external document; untyped opaque variants (`O:?` from an opaque
        // call, which already raised OPAQUE_CALL) or plain JS objects must
        // not globally poison `ownerDocument === document`.
        if (!isDomNodeOrDocType(tv)) continue;
        if (!isDefinitelyMainDocNode(st, tv)) {
          targetMayBeExt = true;
          break;
        }
      }
      if (!targetMayBeExt) return st;
      if (Array.isArray(childVals) && childVals.length > 0) {
        let childMayBeMain = false;
        let needsGlobalAdopt = false;
        let perCellAdopted = null;
        for (let ci = 0; ci < childVals.length && !needsGlobalAdopt; ci++) {
          const cvs = D.disjunctVariants(childVals[ci]);
          for (let vi = 0; vi < cvs.length; vi++) {
            const cv = cvs[vi];
            if (isDefinitelyExtOrNonNode(cv)) continue;
            // Mirror the receiver guard above: an untyped opaque value (`O:?`
            // from an opaque call that already raised OPAQUE_CALL, carrying no
            // DOM Node type or domCell) must not globally poison main-doc nodes.
            if (cv && cv.kind === D.V.OPAQUE && !cv.typeName && !cv.domCell && !cv.domMainDoc) continue;
            childMayBeMain = true;
            // WHATWG DOM §4.5: adopting a clean detached `cel:` subtree or
            // leaf `celchar:` CharacterData node into an external document
            // only changes the node document of that subtree, not unrelated
            // main-document nodes (`document.body`, `getElementById(...)`).
            const dc = cv && cv.kind === D.V.OPAQUE && typeof cv.domCell === 'string' ? cv.domCell : null;
            if (dc && dc.startsWith('celchar:')) {
              if (!perCellAdopted) perCellAdopted = new Set();
              perCellAdopted.add(dc);
              continue;
            }
            const cleanRootCid = dc && (
              (dc.startsWith('cel:') && !dc.startsWith('cel:ext:'))
                ? dc
                : ((dc.startsWith('celchild:cel:') && !dc.startsWith('celchild:cel:ext:'))
                    ? dc.slice('celchild:'.length) : null)
            );
            if (cleanRootCid) {
              if (!perCellAdopted) perCellAdopted = new Set();
              if (!collectCleanDetachedCelClosure(st, cleanRootCid, perCellAdopted)) {
                needsGlobalAdopt = true;
                break;
              }
            } else {
              needsGlobalAdopt = true;
              break;
            }
          }
        }
        if (!childMayBeMain) return st;
        if (!needsGlobalAdopt && perCellAdopted && perCellAdopted.size > 0) {
          let nextSt = st;
          const tVal = D.concrete(true, 'boolean', loc);
          for (const cid of perCellAdopted) {
            const prev = D.overlayGet(nextSt.heap, cid);
            if (!(prev && prev.meta && prev.meta.adoptedToExtDoc)) {
              nextSt = writeHeapMeta(nextSt, cid, 'adoptedToExtDoc', tVal);
            }
          }
          return nextSt;
        }
      }
      return writeHeapField(st, 'dom:__attrsDirty', 'extDocAdopted', D.concrete(true, 'boolean', loc));
    };
    const clearExactOnParentVal = (st, targetV) => {
      if (!targetV || targetV.kind === D.V.BOTTOM) return st;
      const vs = D.disjunctVariants(targetV);
      for (let i = 0; i < vs.length; i++) {
        const v = vs[i];
        if (!v || v.kind !== D.V.OPAQUE || typeof v.domCell !== 'string') continue;
        if (isTrackedDomSubtreeCell(v.domCell)) {
          st = domExactClearChildren(st, v.domCell);
        } else if (v.domCell.endsWith('.classList')) {
          const ownerCell = v.domCell.slice(0, -'.classList'.length);
          if (isTrackedDomSubtreeCell(ownerCell)) st = domExactClearChildren(st, ownerCell);
        } else if (v.domCell.startsWith('celchild:cel:')) {
          st = domExactClearChildren(st, v.domCell.slice('celchild:'.length));
        }
      }
      return st;
    };
    const clearExactOnCelParents = (st, cellId) => {
      if (!isTrackedDomSubtreeCell(cellId)) return st;
      const cc = D.overlayGet(st.heap, cellId);
      const pVal = cc && cc.meta ? cc.meta.domParentCell : null;
      if (!pVal || pVal.kind === D.V.BOTTOM) return st;
      if (pVal.kind === D.V.CONCRETE && typeof pVal.value === 'string') {
        return domExactClearChildren(st, pVal.value);
      }
      if (pVal.kind === D.V.ONE_OF && pVal.typeName === 'string' && Array.isArray(pVal.values)) {
        for (let i = 0; i < pVal.values.length; i++) st = domExactClearChildren(st, pVal.values[i]);
        return st;
      }
      return invalidateAllCelDomSubtreeHtml(st, ctx, loc);
    };
    const thisMayBeDomNode = !!(thisValue && D.disjunctVariants(thisValue).some(v =>
      v && v.kind === D.V.OPAQUE && (!v.typeName || isDomNodeOrDocType(v))
    ));
    const thisMayBeDomDoc = !!((desc && desc.effect && desc.effect.kind === 'html-write') ||
      (thisValue && D.disjunctVariants(thisValue).some(v =>
        v && v.kind === D.V.OPAQUE && (
          !v.typeName || v.typeName === 'Document' || v.typeName === 'HTMLDocument' ||
          v.typeName === 'XMLDocument' || D.typeChainIncludes(db, v.typeName, 'Document')
        )
      )));
    if (callName === 'adoptNode' && thisMayBeDomDoc) {
      state = markExtDocAdoptedIfNeeded(state, thisValue, argValues.length >= 1 ? [argValues[0]] : null);
    }
    if ((callName === 'appendChild' || callName === 'insertBefore' || callName === 'replaceChild') &&
        thisMayBeDomNode && argValues.length >= 1) {
      state = markExtDocAdoptedIfNeeded(state, thisValue, [argValues[0]]);
      const inserted = argValues[0];
      const childDh = domHtmlOfNodeValue(state, inserted);
      const pVars = D.disjunctVariants(thisValue);
      const weak = pVars.length > 1;
      const insVars = D.disjunctVariants(inserted).filter(
        v => v && v.kind !== D.V.BOTTOM && !(v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
      );
      const docRootReplacedCell = state && state.heap
        ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'docRootReplaced')
        : null;
      const docRootReplaced = !!(docRootReplacedCell && docRootReplacedCell.fields && docRootReplacedCell.fields.docRootReplaced);
      for (let pi = 0; pi < pVars.length; pi++) {
        const pv = pVars[pi];
        if (!pv || pv.kind === D.V.BOTTOM ||
            (pv.kind === D.V.CONCRETE && (pv.value === null || pv.value === undefined))) continue;
        const parentAttached = !isUnattachedDetachedParent(state, pv);
        const isDocRootParent = pv.kind === D.V.OPAQUE && (
          pv.domCell === 'dom:Document.documentElement' ||
          pv.domCell === 'dom:Document.head' ||
          pv.domCell === 'dom:Document.body'
        );
        if (pv.kind === D.V.OPAQUE && pv.domCell) {
          if (isTrackedDomSubtreeCell(pv.domCell)) {
            state = attachDomSubtreeNamedEffects(state, pv, inserted, parentAttached, loc, ctx);
            state = domSubtreeMutateCell(state, pv.domCell, childDh, childDh ? 'append' : 'clear', weak, loc, ctx);
            if (!childDh) {
              state = domSubtreeClearChild(state, pv.domCell, loc, ctx);
            }
            const cVars = D.disjunctVariants(inserted);
            for (let ci = 0; ci < cVars.length; ci++) {
              const cv = cVars[ci];
              if (cv && cv.kind === D.V.OPAQUE && cv.domCell && isTrackedDomSubtreeCell(cv.domCell)) {
                state = clearExactOnCelParents(state, cv.domCell);
                state = domSubtreeLinkChild(state, pv.domCell, cv.domCell, loc);
              } else if (cv && cv.kind === D.V.OPAQUE && typeof cv.domCell === 'string' &&
                  cv.domCell.startsWith('celchild:cel:')) {
                state = domSubtreeLinkChild(state, pv.domCell, cv.domCell.slice('celchild:'.length), loc);
              } else if (cv && cv.kind === D.V.OPAQUE &&
                  cv.typeName !== 'Comment' && cv.typeName !== 'Text' && cv.typeName !== 'CharacterData' &&
                  !(typeof cv.domCell === 'string' && (cv.domCell.startsWith('celchild:') || cv.domCell.startsWith('celchar:')))) {
                state = writeHeapMeta(state, pv.domCell, 'hasForeignChild', D.concrete(true, 'boolean', loc));
                if (isDomNodeOrDocType(cv)) {
                  state = writeHeapMeta(state, pv.domCell, 'hasForeignMainDocChild', D.concrete(true, 'boolean', loc));
                }
              }
            }
            if (callName === 'appendChild' && !weak && insVars.length === 1 &&
                insVars[0].kind === D.V.OPAQUE && insVars[0].domCell !== pv.domCell) {
              D.noteAuxMetaRead(state.heap, pv.domCell, D.AUX_META_DOM_SUBTREE | D.AUX_META_IS_SUMMARY);
              const pc = D.overlayGet(state.heap, pv.domCell);
              const curExact = pc && !pc.isSummary && pc.meta ? pc.meta.domExactChildren : null;
              if (curExact && curExact.kind === D.V.CONCRETE && typeof curExact.value === 'string') {
                if (typeof insVars[0].domCell === 'string' && isTrackedDomSubtreeCell(insVars[0].domCell)) {
                  const entry = 'C:' + insVars[0].domCell;
                  const prevParts = curExact.value === '' ? [] : curExact.value.split('\n');
                  if (prevParts.indexOf(entry) === -1) {
                    const nextList = curExact.value === '' ? entry : (curExact.value + '\n' + entry);
                    state = domExactSetChildren(state, pv.domCell, nextList, loc);
                  } else {
                    state = domExactClearChildren(state, pv.domCell);
                  }
                } else if (curExact.value === '' &&
                    !(pc.meta && (pc.meta.domParentCell || pc.meta.attachedToDoc)) &&
                    insVars[0].typeName && insVars[0].typeName !== 'Node' &&
                    !D.typeChainIncludes(db, insVars[0].typeName, 'DocumentFragment') &&
                    !D.typeChainIncludes(db, insVars[0].typeName, 'Document')) {
                  const isElemChild = D.typeChainIncludes(db, insVars[0].typeName, 'Element');
                  state = domExactSetChildren(state, pv.domCell, isElemChild ? 'E' : 'N', loc);
                } else {
                  state = domExactClearChildren(state, pv.domCell);
                }
              }
            } else {
              state = domExactClearChildren(state, pv.domCell);
            }
          } else if (pv.domCell.startsWith('celchild:')) {
            state = attachDomSubtreeNamedEffects(state, pv, inserted, parentAttached, loc, ctx);
            if (pv.domCell.startsWith('celchild:cel:')) {
              const rootId = pv.domCell.slice('celchild:'.length);
              state = domExactClearChildren(state, rootId);
              if (!childDh || childDh.tags.size > 0) {
                state = domSubtreeClearChild(state, rootId, loc, ctx);
              } else {
                const cVars = D.disjunctVariants(inserted);
                for (let ci = 0; ci < cVars.length; ci++) {
                  const cv = cVars[ci];
                  if (cv && cv.kind === D.V.OPAQUE && cv.domCell && isTrackedDomSubtreeCell(cv.domCell)) {
                    state = clearExactOnCelParents(state, cv.domCell);
                    state = domSubtreeLinkChild(state, rootId, cv.domCell, loc);
                  } else if (cv && cv.kind === D.V.OPAQUE && typeof cv.domCell === 'string' &&
                      cv.domCell.startsWith('celchild:cel:')) {
                    state = domSubtreeLinkChild(state, rootId, cv.domCell.slice('celchild:'.length), loc);
                  }
                }
              }
            } else if (pv.domCell !== 'celchild:clone' &&
                !(pv.domCell.startsWith('celchild:celdoc:') &&
                  !pv.domCell.startsWith('celchild:celdoc:parsed-html:'))) {
              state = invalidateAllCelDomSubtreeHtml(state, ctx, loc);
            }
          } else {
            if (pv.domCell === 'dom:global:document' && !docRootReplaced) {
              state = writeHeapField(state, 'dom:__attrsDirty', 'docRootReplaced', D.concrete(true, 'boolean', loc));
            }
            // Unless documentElement/head/body was replaced, inserting directly
            // into a document root cannot add descendants to any `cel:` cell
            // (moving a `cel:` node inside a `cel:` already set `hasForeignChild`
            // and cleared its subtree; removing a child from an old `cel:` parent
            // only affects `domExactChildren`, handled below).
            if ((!childDh || childDh.tags.size > 0) &&
                !(isDocRootParent && !docRootReplaced)) {
              state = invalidateAttachedCelDomSubtreeHtml(state, loc, ctx);
            }
            for (let ci = 0; ci < insVars.length; ci++) {
              if (insVars[ci].kind === D.V.OPAQUE && typeof insVars[ci].domCell === 'string') {
                state = clearExactOnCelParents(state, insVars[ci].domCell);
              }
            }
            state = attachDomSubtreeNamedEffects(state, pv, inserted, parentAttached, loc, ctx);
          }
        } else if (pv.kind === D.V.OPAQUE && !pv.domCell &&
            (!pv.typeName || D.typeChainIncludes(db, pv.typeName, 'Node'))) {
          if (!childDh || childDh.tags.size > 0) {
            state = invalidateAllCelDomSubtreeHtml(state, ctx, loc);
          }
          state = attachDomSubtreeNamedEffects(state, pv, inserted, parentAttached, loc, ctx);
        } else {
          state = attachDomSubtreeNamedEffects(state, pv, inserted, parentAttached, loc, ctx);
        }
      }
    } else if (callName === 'removeChild' && thisMayBeDomNode) {
      state = clearExactOnParentVal(state, thisValue);
      if (argValues.length >= 1) {
        const rv = D.disjunctVariants(argValues[0]);
        for (let i = 0; i < rv.length; i++) {
          if (rv[i] && rv[i].kind === D.V.OPAQUE && typeof rv[i].domCell === 'string') {
            state = clearExactOnCelParents(state, rv[i].domCell);
          }
        }
      }
    }
    if ((callName === 'click' || callName === 'dispatchEvent' || callName === 'cloneNode') && thisValue) {
      flushDetachedAnchorSubtree(ctx, state, thisValue);
    } else if ((callName === 'importNode' || callName === 'serializeToString') && argValues.length >= 1) {
      flushDetachedAnchorSubtree(ctx, state, argValues[0]);
    }
    if ((callName === 'insertAdjacentHTML' || callName === 'insertAdjacentElement' ||
                callName === 'append' || callName === 'prepend' ||
                callName === 'replaceChildren' || callName === 'setHTMLUnsafe' ||
                callName === 'before' || callName === 'after' || callName === 'replaceWith') &&
               thisMayBeDomNode) {
      if (callName !== 'insertAdjacentHTML' && callName !== 'setHTMLUnsafe') {
        const insArgs = callName === 'insertAdjacentElement' ? argValues.slice(1) : argValues;
        state = markExtDocAdoptedIfNeeded(state, thisValue, insArgs);
      }
      const pVars = D.disjunctVariants(thisValue);
      const weak = pVars.length > 1;
      const drrCell2 = state && state.heap
        ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'docRootReplaced')
        : null;
      const docRootReplaced2 = !!(drrCell2 && drrCell2.fields && drrCell2.fields.docRootReplaced);
      for (let pi = 0; pi < pVars.length; pi++) {
        const pv = pVars[pi];
        if (!pv || pv.kind === D.V.BOTTOM ||
            (pv.kind === D.V.CONCRETE && (pv.value === null || pv.value === undefined))) continue;
        const parentAttached = !isUnattachedDetachedParent(state, pv);
        const isDocRootParent = pv.kind === D.V.OPAQUE && (
          pv.domCell === 'dom:Document.documentElement' ||
          pv.domCell === 'dom:Document.head' ||
          pv.domCell === 'dom:Document.body'
        );
        if (callName === 'insertAdjacentHTML' || callName === 'setHTMLUnsafe') {
          if (parentAttached) {
            const htmlArg = callName === 'insertAdjacentHTML' ? argValues[1] : argValues[0];
            state = markDomAttrsDirty(state, pv, callName, false, htmlArg, ctx);
          }
        } else {
          const startArg = callName === 'insertAdjacentElement' ? 1 : 0;
          const isSiblingInsert = callName === 'before' || callName === 'after' || callName === 'replaceWith';
          if (argValues.length > startArg) {
            for (let ai = startArg; ai < argValues.length; ai++) {
              state = attachDomSubtreeNamedEffects(
                state, isSiblingInsert ? null : pv, argValues[ai], parentAttached, loc, ctx
              );
            }
          } else if (parentAttached && callName !== 'replaceChildren') {
            state = markDomDocDirty(state, false);
          }
        }
        if (pv.kind === D.V.OPAQUE && pv.domCell) {
          if (isTrackedDomSubtreeCell(pv.domCell)) {
            state = domExactClearChildren(state, pv.domCell);
            if (callName === 'before' || callName === 'after' || callName === 'replaceWith') {
              state = clearExactOnCelParents(state, pv.domCell);
            }
            if (callName === 'insertAdjacentHTML' && argValues.length >= 2) {
              const adjDh = D.domHtmlFromValue(argValues[1]);
              state = writeHeapMeta(state, pv.domCell, 'hasAdjHtml', D.concrete(true, 'boolean', loc));
              state = domSubtreeMutateCell(state, pv.domCell, adjDh, adjDh ? 'append' : 'clear', weak, loc, ctx);
              if (!adjDh) state = domSubtreeClearChild(state, pv.domCell, loc, ctx);
            } else {
              if (callName === 'setHTMLUnsafe') {
                state = writeHeapMeta(state, pv.domCell, 'hasAdjHtml', D.concrete(true, 'boolean', loc));
              }
              state = domSubtreeClearChild(state, pv.domCell, loc, ctx);
              if (callName !== 'setHTMLUnsafe') {
                state = writeHeapMeta(state, pv.domCell, 'hasForeignChild', D.concrete(true, 'boolean', loc));
                state = writeHeapMeta(state, pv.domCell, 'hasForeignMainDocChild', D.concrete(true, 'boolean', loc));
                const linkStart = callName === 'insertAdjacentElement' ? 1 : 0;
                const isSib = callName === 'before' || callName === 'after' || callName === 'replaceWith';
                if (!isSib && !parentAttached) {
                  for (let ai = linkStart; ai < argValues.length; ai++) {
                    const cVars = D.disjunctVariants(argValues[ai]);
                    for (let ci = 0; ci < cVars.length; ci++) {
                      const cv = cVars[ci];
                      if (cv && cv.kind === D.V.OPAQUE && cv.domCell && isTrackedDomSubtreeCell(cv.domCell)) {
                        state = domSubtreeLinkChild(state, pv.domCell, cv.domCell, loc);
                      } else if (cv && cv.kind === D.V.OPAQUE && typeof cv.domCell === 'string' &&
                          cv.domCell.startsWith('celchild:cel:')) {
                        state = domSubtreeLinkChild(state, pv.domCell, cv.domCell.slice('celchild:'.length), loc);
                      }
                    }
                  }
                }
              }
            }
          } else if (pv.domCell.startsWith('celchild:')) {
            if (pv.domCell.startsWith('celchild:cel:')) {
              const adjDh = (callName === 'insertAdjacentHTML' && argValues.length >= 2)
                ? D.domHtmlFromValue(argValues[1]) : null;
              if (!adjDh || adjDh.tags.size > 0) {
                state = domSubtreeClearChild(state, pv.domCell.slice('celchild:'.length), loc, ctx);
              }
            } else if (pv.domCell !== 'celchild:clone' &&
                !(pv.domCell.startsWith('celchild:celdoc:') &&
                  !pv.domCell.startsWith('celchild:celdoc:parsed-html:'))) {
              state = invalidateAllCelDomSubtreeHtml(state, ctx, loc);
            }
          } else {
            if ((isDocRootParent && callName === 'replaceWith') || pv.domCell === 'dom:global:document') {
              if (!docRootReplaced2) {
                state = writeHeapField(state, 'dom:__attrsDirty', 'docRootReplaced', D.concrete(true, 'boolean', loc));
              }
            }
            const adjDh = (callName === 'insertAdjacentHTML' && argValues.length >= 2)
              ? D.domHtmlFromValue(argValues[1]) : null;
            const safeDocRootChildOp = isDocRootParent && !docRootReplaced2 &&
              callName !== 'before' && callName !== 'after' && callName !== 'replaceWith';
            if ((!adjDh || adjDh.tags.size > 0) && !safeDocRootChildOp) {
              state = invalidateAttachedCelDomSubtreeHtml(state, loc, ctx);
            }
          }
        } else if (pv.kind === D.V.OPAQUE && !pv.domCell &&
            (!pv.typeName || D.typeChainIncludes(db, pv.typeName, 'Node'))) {
          state = invalidateAllCelDomSubtreeHtml(state, ctx, loc);
        }
      }
    }
    if (desc.domStateWrite && thisValue) {
      const argStrings = argValues.map(v =>
        (v && v.kind === D.V.CONCRETE && typeof v.value === 'string') ? v.value : null);
      const field = domStateField(desc.domStateWrite, argStrings);
      const written = argValues[desc.domStateWrite.valueArg];
      const attrNameForDirty = field && field.startsWith('attr:') ? field.slice(5) : null;
      state = markDomAttrsDirty(state, thisValue, attrNameForDirty, false, written, ctx);
      if (field && written) {
        const variants = D.disjunctVariants(thisValue);
        const weak = variants.length > 1;
        for (const variant of variants) {
          let vDomCell = variant.domCell || null;
          if (!vDomCell && variant.kind === D.V.OBJECT && variant.objId && state && state.heap) {
            const vc = D.overlayGetStruct(state.heap, variant.objId);
            const dm = vc ? D.cellMeta(vc, 'domCell') : null;
            if (dm && dm.kind === D.V.CONCRETE && typeof dm.value === 'string') vDomCell = dm.value;
          }
          if (vDomCell) {
            const prev = weak ? domCellRead(state, vDomCell, field) : null;
            const nextVal = prev ? D.join(prev, written, db) : written;
            state = writeHeapField(state, vDomCell, field, nextVal);
            if (field.startsWith('attr:')) {
              state = domCellSyncAttrWrite(state, vDomCell, field.slice(5), written, weak, db);
            }
          }
        }
        if (field.startsWith('attr:')) state = domPoolWrite(ctx, state, field.toLowerCase(), written);
      } else {
        state = clearExactOnParentVal(state, thisValue);
      }
    }
    if (desc.domStateDelete && thisValue) {
      const argStrings = argValues.map(v =>
        (v && v.kind === D.V.CONCRETE && typeof v.value === 'string') ? v.value : null);
      const field = domStateField(desc.domStateDelete, argStrings);
      const attrNameForDirty = field && field.startsWith('attr:') ? field.slice(5) : null;
      state = markDomAttrsDirty(state, thisValue, attrNameForDirty, false, null, ctx, true);
      if (field && field.startsWith('attr:')) {
        const attrName = field.slice(5);
        const variants = D.disjunctVariants(thisValue);
        const weak = variants.length > 1;
        for (const variant of variants) {
          let vDomCell = (variant && variant.domCell) || null;
          if (!vDomCell && variant && variant.kind === D.V.OBJECT && variant.objId && state && state.heap) {
            const vc = D.overlayGetStruct(state.heap, variant.objId);
            const dm = vc ? D.cellMeta(vc, 'domCell') : null;
            if (dm && dm.kind === D.V.CONCRETE && typeof dm.value === 'string') vDomCell = dm.value;
          }
          if (vDomCell) {
            state = domCellDeleteAttr(state, vDomCell, attrName, weak, loc, db);
          }
        }
      } else {
        state = clearExactOnParentVal(state, thisValue);
      }
    }
    const thisMayBeNamedNodeMap = !!(thisValue && D.disjunctVariants(thisValue).some(v =>
      v && v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'NamedNodeMap')
    ));
    const thisMayBeCssStyle = !!(thisValue && D.disjunctVariants(thisValue).some(v =>
      v && v.kind === D.V.OPAQUE && (!v.typeName || v.typeName === 'CSSStyleDeclaration')
    ));
    if (((callName === 'toggleAttribute' || callName === 'setAttributeNode' ||
          callName === 'setAttributeNodeNS' || callName === 'removeAttributeNode') && thisMayBeDomNode) ||
        ((callName === 'setNamedItem' || callName === 'setNamedItemNS' ||
          callName === 'removeNamedItem' || callName === 'removeNamedItemNS') && thisMayBeNamedNodeMap) ||
        ((callName === 'setProperty' || callName === 'removeProperty') && thisMayBeCssStyle)) {
      const isDeleteAttrCall = callName === 'removeAttributeNode' ||
        callName === 'removeNamedItem' || callName === 'removeNamedItemNS' ||
        callName === 'removeProperty';
      state = markDomAttrsDirty(state, thisValue, null, false, null, ctx, isDeleteAttrCall);
      state = clearExactOnParentVal(state, thisValue);
    } else if ((callName === 'add' || callName === 'remove' || callName === 'toggle' || callName === 'replace') &&
        thisValue && D.disjunctVariants(thisValue).some(v => v && v.typeName === 'DOMTokenList')) {
      const isRemoveToken = callName === 'remove';
      let writtenClassVal = null;
      if (!isRemoveToken && argValues.length >= 1) {
        if (callName === 'add') {
          writtenClassVal = argValues.length === 1 ? argValues[0] : D.joinMany(argValues, db);
        } else if (callName === 'toggle') {
          writtenClassVal = argValues[0];
        } else if (callName === 'replace' && argValues.length >= 2) {
          writtenClassVal = argValues[1];
        }
      }
      state = markDomAttrsDirty(state, thisValue, null, false, writtenClassVal, ctx, isRemoveToken);
      state = clearExactOnParentVal(state, thisValue);
    } else if ((((callName === 'insertAdjacentHTML' || callName === 'setHTMLUnsafe' ||
                  callName === 'replaceChildren' || callName === 'replaceWith' || callName === 'replaceChild' ||
                  callName === 'remove') && thisMayBeDomNode) ||
                ((callName === 'write' || callName === 'writeln' || callName === 'open' ||
                  callName === 'execCommand') && thisMayBeDomDoc))) {
      if (callName === 'remove' && thisValue) {
        const remVars = D.disjunctVariants(thisValue);
        for (let ri = 0; ri < remVars.length; ri++) {
          if (remVars[ri] && remVars[ri].kind === D.V.OPAQUE && typeof remVars[ri].domCell === 'string') {
            state = clearExactOnCelParents(state, remVars[ri].domCell);
          }
        }
      }
      const allDetachedCel = thisValue && D.disjunctVariants(thisValue).every(v =>
        v && v.kind === D.V.OPAQUE && typeof v.domCell === 'string' &&
        (isDetachedCelCell(state, v.domCell) || v.domCell.startsWith('celdoc:')));
      if (!allDetachedCel) {
        const dirtyHtmlVal = callName === 'insertAdjacentHTML'
          ? (argValues.length >= 2 ? argValues[1] : null)
          : (callName === 'setHTMLUnsafe' ? (argValues.length >= 1 ? argValues[0] : null) : null);
        state = markDomAttrsDirty(
          state, thisValue,
          callName === 'insertAdjacentHTML' ? 'insertAdjacentHTML' : 'innerHTML',
          true, dirtyHtmlVal, ctx
        );
      }
    }
    if (callName === 'appendChild' || callName === 'insertBefore' || callName === 'replaceChild' ||
        callName === 'removeChild' || callName === 'append' || callName === 'prepend' ||
        callName === 'before' || callName === 'after' || callName === 'replaceChildren' ||
        callName === 'replaceWith' || callName === 'remove' || callName === 'insertAdjacentHTML' ||
        callName === 'insertAdjacentElement' || callName === 'insertAdjacentText' ||
        callName === 'setHTMLUnsafe' || callName === 'setAttribute' || callName === 'setAttributeNS' ||
        callName === 'removeAttribute' || callName === 'removeAttributeNS' ||
        callName === 'toggleAttribute' || callName === 'setAttributeNode' ||
        callName === 'setAttributeNodeNS' || callName === 'removeAttributeNode' ||
        callName === 'setNamedItem' || callName === 'setNamedItemNS' ||
        callName === 'removeNamedItem' || callName === 'removeNamedItemNS' ||
        callName === 'setProperty' || callName === 'removeProperty' ||
        callName === 'add' || callName === 'toggle' || callName === 'replace') {
      const invalidateParsedVal = (val) => {
        if (!val || val.kind === D.V.BOTTOM) return;
        const vs = D.disjunctVariants(val);
        for (let i = 0; i < vs.length; i++) {
          const v = vs[i];
          if (v && v.kind === D.V.OPAQUE && typeof v.domCell === 'string' &&
              v.domCell.startsWith('celchild:celdoc:parsed-html:')) {
            state = invalidateParsedDocCell(state, v.domCell, loc);
          }
        }
      };
      invalidateParsedVal(thisValue);
      if (argValues) {
        for (let ai = 0; ai < argValues.length; ai++) invalidateParsedVal(argValues[ai]);
      }
    }
    if (!desc.writes || desc.writes.length === 0) return state;
    for (const w of desc.writes) {
      let targetValue = null;
      if (w.target === 'self') {
        targetValue = thisValue;
      } else if (typeof w.target === 'string' && w.target.indexOf('arg:') === 0) {
        const idx = Number(w.target.slice(4));
        if (!Number.isNaN(idx)) targetValue = argValues[idx];
      }
      if (!targetValue || targetValue.kind === D.V.BOTTOM) continue;
      let labels = D.EMPTY_LABELS;
      const chainIds = [];
      if (w.source) {
        labels = D.freezeSet([w.source]);
      }
      if (typeof w.taintFromArg === 'number') {
        const src = argValues[w.taintFromArg];
        if (src && src.labels && src.labels.size > 0) {
          labels = mergeLabelSets(labels, src.labels);
        }
        if (src && src.assumptionIds) {
          for (const id of src.assumptionIds) chainIds.push(id);
        }
      }
      const newVal = D.opaque(chainIds, null, loc, labels);
      const targetVariants = D.disjunctVariants(targetValue);
      const weak = targetVariants.length > 1;
      for (const tv of targetVariants) {
        if (!tv || tv.kind !== D.V.OBJECT || !tv.objId) continue;
        if (weak) {
          const cell = D.overlayGet(state.heap, tv.objId);
          const prev = cell && cell.fields && hasOwn(cell.fields, w.field) ? cell.fields[w.field] : null;
          state = writeHeapField(state, tv.objId, w.field, prev ? D.join(prev, newVal, db) : newVal);
        } else {
          state = writeHeapField(state, tv.objId, w.field, newVal);
        }
      }
    }
    return state;
  }

  // formulaForValue — coerce a Value to its SMT formula.
  // Only returns a formula that is genuinely attached to `value` or
  // derivable from a concrete primitive literal. Never synthesizes a
  // shared page-scoped symbol for an unrelated formula-less opaque
  // value, because doing so would unsoundly alias distinct runtime values
  // (e.g. separate regex capture groups or split elements) in Z3.
  function formulaForValue(ctx, value, loc) {
    if (!value) return null;
    const directF = extractValueFormula(value);
    if (directF) return directF;
    const concrete = formulaOf(value);
    if (concrete) return concrete;
    return null;
  }

  return {
    describeCallee,
    recordTaintEscape,
    recordCallTaintEscapes,
    unresolvedCalleeReason,
    isNonCallableValue,
    isDefinitelyNotCallable,
    codeEvaluatorOf,
    tryCompileDynamicFunction,
    noteCodeFromData,
    resolveCallReturnViaDB,
    applyCallWrites,
    formulaForValue,
  };
}

module.exports = { createTypedbCalls };

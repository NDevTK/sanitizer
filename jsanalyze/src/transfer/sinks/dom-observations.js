// transfer/sinks/dom-observations.js — trace.domMutations, trace.stringLiterals,
// and trace.innerHtmlAssignments recording extracted from transfer/sinks.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const TDB = require('../../typedb.js');

function createDomObservations(deps) {
  const { dbType } = deps;

  // True iff the given TypeDB type name is in the DOM chain.
  // We walk the TypeDB's `extends` links from the given type up
  // to the root; any ancestor in the set below qualifies. The
  // check is cached per-type on the TypeDB object to avoid
  // walking the chain every time.
  // Pure DOM node / style / collection types (excluding generic `EventTarget`
  // hosts like `Window`, `XMLHttpRequest`, `Worker`, `WebSocket`, `AbortSignal`
  // whose arbitrary property writes and non-listener methods are not DOM mutations).
  const DOM_NODE_OR_STYLE_ROOT_TYPES = new Set([
    'Element', 'Node', 'HTMLElement',
    'CSSStyleDeclaration', 'DOMTokenList', 'NamedNodeMap',
    'HTMLCollection', 'NodeList',
  ]);
  // Full DOM + EventTarget chain (still returned by `isDomMutationType` so
  // `set-prop.js` accepts `on*` event handler registrations on `Window`/`XHR`/etc.).
  const DOM_ROOT_TYPES = new Set([
    ...DOM_NODE_OR_STYLE_ROOT_TYPES,
    'EventTarget',       // addEventListener / removeEventListener
  ]);
  const EVENT_TARGET_LISTENER_METHODS = new Set([
    'addEventListener', 'removeEventListener', 'dispatchEvent',
  ]);
  // WHATWG DOM / CSSOM-View / HTML pure read-only query methods: they never
  // mutate the DOM tree, attributes, styles, or event listeners and never
  // contribute CSP directives or DOM-conversion targets.
  const READONLY_DOM_QUERY_METHODS = new Set([
    'contains', 'compareDocumentPosition', 'isSameNode', 'isEqualNode',
    'hasChildNodes', 'getRootNode', 'lookupPrefix', 'lookupNamespaceURI',
    'isDefaultNamespace', 'cloneNode',
    'matches', 'webkitMatchesSelector', 'msMatchesSelector', 'closest',
    'querySelector', 'querySelectorAll', 'getElementById',
    'getElementsByTagName', 'getElementsByTagNameNS',
    'getElementsByClassName', 'getElementsByName',
    'hasAttributes', 'hasAttribute', 'hasAttributeNS',
    'getAttribute', 'getAttributeNS', 'getAttributeNames',
    'getAttributeNode', 'getAttributeNodeNS', 'getHTML',
    'hasFocus', 'getSelection',
    'getBoundingClientRect', 'getClientRects', 'checkVisibility',
    'getComputedStyle', 'getPropertyValue', 'getPropertyPriority',
    'computedStyleMap', 'elementFromPoint', 'elementsFromPoint',
    'getAnimations',
    'item', 'namedItem', 'getNamedItem', 'getNamedItemNS', 'supports',
    // Object / Function / String / Array / RegExp pure non-DOM methods (when a
    // receiver is a disjunction containing a DOM type alongside another type).
    'toString', 'valueOf', 'hasOwnProperty', 'isPrototypeOf',
    'propertyIsEnumerable', 'toLocaleString',
    'call', 'apply', 'bind',
    'split', 'slice', 'indexOf', 'lastIndexOf', 'includes', 'startsWith',
    'endsWith', 'trim', 'toLowerCase', 'toUpperCase', 'match', 'test', 'exec',
    'charAt', 'charCodeAt', 'substring', 'substr',
  ]);

  function isDomNodeOrStyleType(ctx, typeName) {
    if (!typeName) return false;
    if (!ctx.typeDB || !ctx.typeDB.types) return false;
    if (!ctx.caches.domNodeOrStyleType) ctx.caches.domNodeOrStyleType = new Map();
    const cached = ctx.caches.domNodeOrStyleType.get(typeName);
    if (cached !== undefined) return cached;
    let t = typeName;
    const visited = new Set();
    while (t && !visited.has(t)) {
      visited.add(t);
      if (DOM_NODE_OR_STYLE_ROOT_TYPES.has(t)) {
        ctx.caches.domNodeOrStyleType.set(typeName, true);
        return true;
      }
      const desc = dbType(ctx.typeDB, t);
      if (!desc) break;
      t = desc.extends || null;
    }
    ctx.caches.domNodeOrStyleType.set(typeName, false);
    return false;
  }

  // recordDomMutation — push one DomMutation record for every
  // call that mutates a DOM-typed receiver. The TypeDB's type
  // chain is the authority: if `thisValue.typeName` is in the
  // Element / Node / HTMLCollection / NodeList / CSSStyleDeclaration
  // / DOMTokenList / NamedNodeMap chain (or EventTarget for listener
  // operations), the call is a DOM mutation observation and goes
  // into trace.domMutations. Pure read-only DOM/CSSOM queries are
  // skipped so they do not pollute trace.domMutations or mark pure
  // geometry/selector helpers as having side outputs.
  function recordDomMutation(ctx, instr, thisValue, argValues, loc) {
    if (!ctx.domMutations) return;
    if (!thisValue || !instr.methodName) return;
    if (READONLY_DOM_QUERY_METHODS.has(instr.methodName)) return;
    const typeNames = (thisValue.typeNames && thisValue.typeNames.size > 0)
      ? D.allTypeNames(thisValue)
      : (thisValue.typeName ? [thisValue.typeName] : null);
    if (!typeNames) return;
    const isListenerMethod = EVENT_TARGET_LISTENER_METHODS.has(instr.methodName);
    let domType = null;
    for (const tn of typeNames) {
      if (isListenerMethod ? isDomMutationType(ctx, tn) : isDomNodeOrStyleType(ctx, tn)) {
        domType = tn;
        break;
      }
    }
    if (!domType) return;
    ctx.epochs.pathObs = (ctx.epochs.pathObs || 0) + 1;
    ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
    ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
    ctx.epochs.sideOutput = (ctx.epochs.sideOutput || 0) + 1;
    const isSetAttrNS = instr.methodName === 'setAttributeNS';
    const attrIdx = isSetAttrNS ? 1 : 0;
    const argKey = (argValues.length > attrIdx && argValues[attrIdx] && argValues[attrIdx].kind === D.V.CONCRETE)
      ? ('|' + typeof argValues[attrIdx].value + ':' + String(argValues[attrIdx].value))
      : '';
    const nsKey = (isSetAttrNS && argValues.length > 0 && argValues[0] && argValues[0].kind === D.V.CONCRETE)
      ? ('|ns=' + typeof argValues[0].value + ':' + String(argValues[0].value))
      : '';
    const dk = (loc ? (loc.file + ':' + loc.pos) : '?') + '|m|' + domType + '|' + instr.methodName + nsKey + argKey;
    const prev = ctx.dedup.domMutationsByKey.get(dk);
    if (prev) {
      if (thisValue && prev.target !== thisValue && !D.leq(thisValue, prev.target, ctx.typeDB)) {
        prev.target = D.join(prev.target, thisValue, ctx.typeDB);
      }
      const maxLen = Math.max(prev.args.length, argValues.length);
      for (let ai = 0; ai < maxLen; ai++) {
        const pa = ai < prev.args.length ? prev.args[ai] : null;
        const ca = ai < argValues.length ? argValues[ai] : null;
        if (pa === ca) continue;
        if (pa && ca) {
          if (!D.leq(ca, pa, ctx.typeDB)) prev.args[ai] = D.join(pa, ca, ctx.typeDB);
        } else {
          prev.args[ai] = pa || ca;
        }
      }
      const curPath = ctx.frame.path || null;
      if (prev.pathFormula !== curPath) prev.pathFormula = D.joinPaths(prev.pathFormula, curPath);
      return;
    }
    const rec = {
      kind: instr.methodName,
      category: 'method',
      targetType: domType,
      target: thisValue,
      args: argValues.slice(),
      site: loc,
      pathFormula: ctx.frame.path || null,
    };
    ctx.dedup.domMutationsByKey.set(dk, rec);
    ctx.domMutations.push(rec);
  }

  // recordDomMutationForWrite — SetProp analogue of
  // recordDomMutation. Fired from applySetProp. Skips properties
  // already covered by the innerHtmlAssignments channel
  // (innerHTML, outerHTML, insertAdjacentHTML) so consumers
  // don't have to dedupe.
  function recordDomMutationForWrite(ctx, obj, propName, val, loc) {
    if (!ctx.domMutations) return;
    if (!obj) return;
    if (propName === 'innerHTML' || propName === 'outerHTML') return;
    const typeNames = (obj.typeNames && obj.typeNames.size > 0)
      ? D.allTypeNames(obj)
      : (obj.typeName ? [obj.typeName] : null);
    if (!typeNames) return;
    let domType = null;
    for (const tn of typeNames) {
      if (isDomNodeOrStyleType(ctx, tn)) { domType = tn; break; }
    }
    if (!domType) return;
    ctx.epochs.pathObs = (ctx.epochs.pathObs || 0) + 1;
    ctx.epochs.pathPruned = (ctx.epochs.pathPruned || 0) + 1;
    ctx.epochs.sinkObs = (ctx.epochs.sinkObs || 0) + 1;
    ctx.epochs.sideOutput = (ctx.epochs.sideOutput || 0) + 1;
    const dk = (loc ? (loc.file + ':' + loc.pos) : '?') + '|p|' + domType + '|' + propName;
    const prev = ctx.dedup.domMutationsByKey.get(dk);
    if (prev) {
      if (obj && prev.target !== obj && !D.leq(obj, prev.target, ctx.typeDB)) {
        prev.target = D.join(prev.target, obj, ctx.typeDB);
      }
      const pa = prev.args[0];
      if (pa !== val) {
        if (pa && val) {
          if (!D.leq(val, pa, ctx.typeDB)) prev.args[0] = D.join(pa, val, ctx.typeDB);
        } else {
          prev.args[0] = pa || val;
        }
      }
      const curPath = ctx.frame.path || null;
      if (prev.pathFormula !== curPath) prev.pathFormula = D.joinPaths(prev.pathFormula, curPath);
      return;
    }
    const rec = {
      kind: propName,
      category: 'property-set',
      targetType: domType,
      target: obj,
      args: [val],
      site: loc,
      pathFormula: ctx.frame.path || null,
    };
    ctx.dedup.domMutationsByKey.set(dk, rec);
    ctx.domMutations.push(rec);
  }

  function isDomMutationType(ctx, typeName) {
    if (!typeName) return false;
    if (!ctx.typeDB || !ctx.typeDB.types) return false;
    if (!ctx.caches.domType) ctx.caches.domType = new Map();
    const cached = ctx.caches.domType.get(typeName);
    if (cached !== undefined) return cached;
    let t = typeName;
    const visited = new Set();
    while (t && !visited.has(t)) {
      visited.add(t);
      if (DOM_ROOT_TYPES.has(t)) {
        ctx.caches.domType.set(typeName, true);
        return true;
      }
      const desc = dbType(ctx.typeDB, t);
      if (!desc) break;
      t = desc.extends || null;
    }
    ctx.caches.domType.set(typeName, false);
    return false;
  }

  // recordStringLiteralArgs — push a LiteralObservation for
  // every concrete-string argument of a recorded call. The
  // context is built from the callee description so consumers
  // can filter to a specific API (e.g. "every concrete string
  // passed as the first arg of fetch").
  //
  // Shape (LiteralObservation):
  //
  //   {
  //     value: string,
  //     context: string,          -- e.g. 'fetch/0', 'Element.setAttribute/1'
  //     site: Location,
  //     sinkKind: string | null,  -- from sink classification, if any
  //   }
  function recordStringLiteralArgs(ctx, instr, callee, thisValue, argValues, loc) {
    if (!ctx.stringLiterals) return;
    const base = instr.methodName
      ? (thisValue && thisValue.typeName
          ? thisValue.typeName + '.' + instr.methodName
          : instr.methodName)
      : (instr.calleeName || '<anonymous>');
    const locPrefix = loc ? (loc.file + ':' + loc.pos) : '?';
    for (let i = 0; i < argValues.length; i++) {
      const a = argValues[i];
      if (!a || a.kind !== D.V.CONCRETE || typeof a.value !== 'string') continue;
      const context = base + '/' + i;
      const sk = locPrefix + '|' + context + '|' + a.value;
      if (ctx.dedup.stringLiteralKeys.has(sk)) continue;
      ctx.dedup.stringLiteralKeys.add(sk);
      ctx.stringLiterals.push({
        value: a.value,
        context,
        site: loc,
        sinkKind: null,
      });
    }
  }

  // recordStringLiteralSetProp — SetProp analogue: if `val` is
  // a concrete string, record it with context `<type>.<prop>`.
  function recordStringLiteralSetProp(ctx, obj, propName, val, loc) {
    if (!ctx.stringLiterals) return;
    if (!val || val.kind !== D.V.CONCRETE || typeof val.value !== 'string') return;
    const typeName = obj && obj.typeName ? obj.typeName : '<anonymous>';
    const context = typeName + '.' + propName;
    const sk = (loc ? (loc.file + ':' + loc.pos) : '?') + '|' + context + '|' + val.value;
    if (ctx.dedup.stringLiteralKeys.has(sk)) return;
    ctx.dedup.stringLiteralKeys.add(sk);
    ctx.stringLiterals.push({
      value: val.value,
      context,
      site: loc,
      sinkKind: null,
    });
  }

  // Wave 12 / Phase E: record innerHTML-family assignments so the
  // DOM-conversion consumer can iterate them post-walk. Records
  // every write to a property the TypeDB classifies as an 'html'
  // sink — regardless of whether the value is tainted — because
  // the consumer rewrites even concrete assignments into
  // createElement/appendChild trees.
  //
  // Shape (InnerHtmlAssignment):
  //   {
  //     kind: 'innerHTML' | 'outerHTML' | 'insertAdjacentHTML',
  //     targetType: string,          -- receiver's typeName
  //     value: Value,                -- the value written
  //     location: Location,          -- where the assignment sits
  //     labels: string[],            -- taint labels on value
  //   }
  //
  // `kind` is the property name. Consumers that need to
  // distinguish innerHTML from outerHTML check this field.
  function maybeRecordInnerHtmlAssignment(ctx, obj, propName, val, loc) {
    if (!ctx.innerHtmlAssignments) return;
    if (!ctx.typeDB || !obj) return;
    const typeNames = (obj.typeNames && obj.typeNames.size > 0)
      ? D.allTypeNames(obj)
      : (obj.typeName ? [obj.typeName] : null);
    if (!typeNames) return;
    let htmlType = null;
    for (const tn of typeNames) {
      const sinkInfo = TDB.classifySinkByTypeViaDB(ctx.typeDB, tn, propName);
      if (sinkInfo && sinkInfo.type === 'html') { htmlType = tn; break; }
    }
    if (!htmlType) return;
    ctx.epochs.sideOutput = (ctx.epochs.sideOutput || 0) + 1;
    const ihFile = loc ? loc.file : null;
    const ihPos = loc ? loc.pos : null;
    const list = ctx.innerHtmlAssignments;
    for (let i = list.length - 1; i >= 0; i--) {
      const prev = list[i];
      if (!prev || prev.kind !== propName || prev.targetType !== htmlType) continue;
      if ((prev.location ? prev.location.file : null) !== ihFile ||
          (prev.location ? prev.location.pos : null) !== ihPos) continue;
      if (val && prev.value && D.leq(val, prev.value, ctx.typeDB)) return;
    }
    const labels = val && val.labels
      ? Array.from(val.labels).sort()
      : [];
    list.push({
      kind: propName,
      targetType: htmlType,
      value: val,
      location: loc,
      labels,
    });
  }

  return {
    DOM_ROOT_TYPES,
    recordDomMutation,
    recordDomMutationForWrite,
    isDomMutationType,
    recordStringLiteralArgs,
    recordStringLiteralSetProp,
    maybeRecordInnerHtmlAssignment,
  };
}

module.exports = { createDomObservations };

// transfer/cells.js — Lower-layer heap cell writers, collection/array/callable
// cell predicates, and DOM state-pool reflection helpers.
//
// Depends ONLY on `domain.js`, `assumptions.js`, `transfer/primitives`, and
// `transfer/sinks` (`domCellRead`). Extracting these pure cell operations below
// `props`, `eval-ops`, `typedb-calls`, `alloc`, `cast`, `interproc`, `builtins`,
// and `construct` eliminates accidental runtime cycles across TransferRegistry.
//
// Strictly iterative; zero catch clauses.

'use strict';

const D = require('../domain.js');
const BOUNDS = require('../bounds.js');
const SMT = require('../smt.js');
const { REASONS } = require('../assumptions.js');
const { parse: parseHtmlDocument } = require('../html/tree-builder.js');
const { serialize: serializeHtmlNode } = require('../html/serialize.js');
const PRIM = require('./primitives.js');
const { tryRolloverRecencyId } = require('./interproc/recency-fold.js');
const { strPatternOfKey, strPatternMatches } = require('./props/helpers.js');
const { htmlValueHasNoDocNamed, htmlValueHasNoIdOrName, htmlValueHasNoOnAttrs, analyzeInsertedHtmlDomEffects } = require('../domain/positional-facts.js');
const { HTML_CI_ATTRS, matchAttrValue } = require('./detached-dom.js');

// WHATWG HTML §3.1.5: only `<embed>`, `<form>`, `<iframe>`, `<img>`, and
// `<object>` expose named properties on `Document` (generic supertypes included
// conservatively when `domSelfTag` is absent).
const DOC_NAMED_TAG_NAMES = D.freezeSet(['embed', 'form', 'iframe', 'img', 'object']);
const DOC_NAMED_TYPE_NAMES = D.freezeSet([
  'HTMLEmbedElement', 'HTMLFormElement', 'HTMLIFrameElement', 'HTMLImageElement', 'HTMLObjectElement',
  'Node', 'Element', 'HTMLElement', 'Document',
]);
// Element types that may themselves be an `HTMLFormElement` (WHATWG HTML §4.10.3).
const FORM_OR_GENERIC_CONTAINER_TYPES = D.freezeSet([
  'HTMLFormElement', 'Node', 'Element', 'HTMLElement', 'Document',
]);
// WHATWG DOM CharacterData nodes (Text, Comment) never have attributes or element children.
const CHARACTER_DATA_TYPES = D.freezeSet(['CharacterData', 'Text', 'Comment']);

function isCharacterDataVariant(v) {
  return !!(v && v.kind === D.V.OPAQUE && v.typeName && CHARACTER_DATA_TYPES.has(v.typeName));
}

function isDocNamedVariant(v) {
  if (!v) return true;
  if (isCharacterDataVariant(v)) return false;
  if (typeof v.domSelfTag === 'string' && v.domSelfTag.length > 0) {
    return DOC_NAMED_TAG_NAMES.has(v.domSelfTag.toLowerCase());
  }
  return !v.typeName || DOC_NAMED_TYPE_NAMES.has(v.typeName);
}

function isFormOrGenericContainerVariant(v) {
  if (!v) return true;
  if (isCharacterDataVariant(v)) return false;
  if (typeof v.domSelfTag === 'string' && v.domSelfTag.length > 0) {
    return v.domSelfTag.toLowerCase() === 'form';
  }
  return !v.typeName || FORM_OR_GENERIC_CONTAINER_TYPES.has(v.typeName);
}

const DOM_POOL_CELL = 'dom:pool';
const DOM_TEXT_WRITE_PROPS = new Set([
  'textContent', 'innerText', 'outerText', 'innerHTML', 'outerHTML', 'nodeValue', 'data', 'text',
]);
// Reads that return the element's TEXT (markup is serialised escaped
// by `innerHTML` / `outerHTML`, so those do not hand the text back raw).
const DOM_TEXT_READ_PROPS = new Set(['textContent', 'innerText', 'outerText', 'nodeValue', 'data', 'text']);
const DOM_ATTR_OF_PROP = { className: 'class', htmlFor: 'for', httpEquiv: 'http-equiv', acceptCharset: 'accept-charset' };
const DOM_PROP_OF_ATTR = { 'class': 'className', 'for': 'htmlFor', 'http-equiv': 'httpEquiv', 'accept-charset': 'acceptCharset' };
const DOM_NODE_ROOT_TYPES = new Set([
  'Node', 'Element', 'HTMLElement', 'SVGElement', 'Document', 'DocumentFragment', 'ShadowRoot',
  'CharacterData', 'Text', 'Attr',
]);
const CLOSED_ERROR_TYPES = new Set([
  'Error', 'TypeError', 'RangeError', 'ReferenceError', 'SyntaxError',
  'URIError', 'EvalError', 'AggregateError',
]);
const CLOSED_ERROR_PROTOS = new Set(Array.from(CLOSED_ERROR_TYPES, t => 'builtin:' + t + '.prototype'));
const KNOWN_ERROR_PROPS = new Set([
  ...D.OBJECT_PROTO_KEYS,
  'name', 'message', 'stack', 'cause', 'errors',
  'fileName', 'lineNumber', 'columnNumber', 'description', 'number',
]);
// Complete ECMA-262 intrinsic own property sets for closed built-in prototype
// objects (members not in the set and absent from the heap cell are guaranteed
// `undefined`).
const CLOSED_BUILTIN_PROTO_OWN_KEYS = Object.freeze({
  'builtin:Object.prototype': new Set(D.OBJECT_PROTO_KEYS),
  'builtin:Function.prototype': new Set([
    ...D.OBJECT_PROTO_KEYS, 'apply', 'bind', 'call', 'length', 'name', 'arguments', 'caller',
  ]),
  'builtin:Boolean.prototype': new Set([...D.OBJECT_PROTO_KEYS]),
  'builtin:Number.prototype': new Set([
    ...D.OBJECT_PROTO_KEYS, 'toExponential', 'toFixed', 'toPrecision',
  ]),
  'builtin:String.prototype': new Set([
    ...D.OBJECT_PROTO_KEYS, 'length',
    'at', 'charAt', 'charCodeAt', 'codePointAt', 'concat', 'endsWith',
    'includes', 'indexOf', 'isWellFormed', 'lastIndexOf', 'localeCompare',
    'match', 'matchAll', 'normalize', 'padEnd', 'padStart', 'repeat',
    'replace', 'replaceAll', 'search', 'slice', 'split', 'startsWith',
    'substr', 'substring', 'toLocaleLowerCase', 'toLocaleUpperCase',
    'toLowerCase', 'toUpperCase', 'toWellFormed', 'trim', 'trimEnd',
    'trimLeft', 'trimRight', 'trimStart',
    'anchor', 'big', 'blink', 'bold', 'fixed', 'fontcolor', 'fontsize',
    'italics', 'link', 'small', 'strike', 'sub', 'sup',
  ]),
  'builtin:Array.prototype': new Set([
    ...D.OBJECT_PROTO_KEYS, 'length',
    'at', 'concat', 'copyWithin', 'entries', 'every', 'fill', 'filter',
    'find', 'findIndex', 'findLast', 'findLastIndex', 'flat', 'flatMap',
    'forEach', 'includes', 'indexOf', 'join', 'keys', 'lastIndexOf', 'map',
    'pop', 'push', 'reduce', 'reduceRight', 'reverse', 'shift', 'slice',
    'some', 'sort', 'splice', 'toReversed', 'toSorted', 'toSpliced',
    'unshift', 'values', 'with',
  ]),
});

function createCells(deps) {
  const {
    hasOwn,
    dbType,
    siteObjId,
    markEscapedObjIds,
    stateRegsMentionObjId,
    isObjIdDeadGarbage,
    domCellRead,
    flushDetachedAnchorFlows,
    flushDetachedAnchorSubtree,
  } = deps;

  function makeStatefulRegExpCell(reSpec, labels, loc) {
    const fields = Object.create(null);
    fields.lastIndex = D.concrete(0, 'number', loc);
    const meta = Object.create(null);
    meta.regexVal = D.concrete(reSpec, 'RegExp', loc, labels || D.EMPTY_LABELS);
    return Object.freeze({
      kind: 'RegExp',
      fields: Object.freeze(fields),
      meta: Object.freeze(meta),
      typeName: 'RegExp',
      origin: loc,
    });
  }

  // --- Heap cell mutation primitives --------------------------------------

  function writeHeapCell(state, objId, cell, preserveNonSummary) {
    D.noteFieldWritePoison(state.heap, objId, null);
    const tagged = (D.isDomCellKey(objId) && cell && !cell.isDomCell)
      ? Object.freeze(Object.assign({}, cell, { isDomCell: true }))
      : cell;
    const existing = D.overlayGetRaw(state.heap, objId);
    let finalCell;
    if (existing) {
      D.overlayGet(state.heap, objId);
      const rhs = (!preserveNonSummary && tagged && !tagged.isSummary)
        ? Object.freeze(Object.assign({}, tagged, { isSummary: true }))
        : tagged;
      finalCell = D.joinObject(existing, rhs, null, null, null, D.join);
    } else {
      finalCell = tagged;
    }
    if (finalCell === existing) {
      if (!state.dynIdx) return state;
      if (!state._frozen) {
        state.dynIdx = D.invalidateDynIdxForObj(state.dynIdx, objId, existing, finalCell, state.heap);
        return state;
      }
      const nextDyn = D.invalidateDynIdxForObj(state.dynIdx, objId, existing, finalCell, state.heap);
      return nextDyn === state.dynIdx ? state : D.deriveState(state, { dynIdx: nextDyn });
    }
    if (!state._frozen) {
      let own = state.heap.own;
      if (!own) { own = new Map(); state.heap.own = own; }
      own.set(objId, finalCell);
      state.heap._ver = (state.heap._ver || 0) + 1;
      if (state.dynIdx) state.dynIdx = D.invalidateDynIdxForObj(state.dynIdx, objId, existing, finalCell, state.heap);
      if (state.denseRel) state.denseRel = D.invalidateDenseRelForObj(state.denseRel, objId, existing, finalCell);
      return state;
    }
    const newHeap = D.overlaySet(state.heap, objId, finalCell);
    const nextDyn = state.dynIdx ? D.invalidateDynIdxForObj(state.dynIdx, objId, existing, finalCell, newHeap) : null;
    const nextDr = state.denseRel ? D.invalidateDenseRelForObj(state.denseRel, objId, existing, finalCell) : null;
    return D.deriveState(state, { heap: newHeap, dynIdx: nextDyn, denseRel: nextDr });
  }

  function initHeapCell(state, objId, typeName) {
    const existing = D.overlayGetStruct(state.heap, objId);
    if (existing) return state;
    const base = {
      kind: 'object',
      fields: Object.freeze(Object.create(null)),
      typeName: typeName || null,
      origin: null,
      denseUpToLength: true,
    };
    if (D.isDomCellKey(objId)) {
      base.isDomCell = true;
      delete base.denseUpToLength;
    }
    const emptyCell = Object.freeze(base);
    return writeHeapCell(state, objId, emptyCell);
  }

  function replaceHeapCell(state, objId, cell, weak) {
    if (weak) return writeHeapCell(state, objId, cell, true);
    D.noteFieldWritePoison(state.heap, objId, null);
    const prevCell = D.overlayGetRaw(state.heap, objId);
    const tagged = (D.isDomCellKey(objId) && cell && !cell.isDomCell)
      ? Object.freeze(Object.assign({}, cell, { isDomCell: true }))
      : cell;
    if (tagged === prevCell) {
      if (!state.dynIdx) return state;
      if (!state._frozen) {
        state.dynIdx = D.invalidateDynIdxForObj(state.dynIdx, objId, prevCell, tagged, state.heap);
        return state;
      }
      const nextDyn = D.invalidateDynIdxForObj(state.dynIdx, objId, prevCell, tagged, state.heap);
      return nextDyn === state.dynIdx ? state : D.deriveState(state, { dynIdx: nextDyn });
    }
    if (!state._frozen) {
      let own = state.heap.own;
      if (!own) { own = new Map(); state.heap.own = own; }
      own.set(objId, tagged);
      state.heap._ver = (state.heap._ver || 0) + 1;
      if (state.dynIdx) state.dynIdx = D.invalidateDynIdxForObj(state.dynIdx, objId, prevCell, tagged, state.heap);
      if (state.denseRel) state.denseRel = D.invalidateDenseRelForObj(state.denseRel, objId, prevCell, tagged);
      return state;
    }
    const newHeap = D.overlaySet(state.heap, objId, tagged);
    const nextDyn = state.dynIdx ? D.invalidateDynIdxForObj(state.dynIdx, objId, prevCell, tagged, newHeap) : null;
    const nextDr = state.denseRel ? D.invalidateDenseRelForObj(state.denseRel, objId, prevCell, tagged) : null;
    return D.deriveState(state, { heap: newHeap, dynIdx: nextDyn, denseRel: nextDr });
  }

  function writeHeapMap(state, objId, mapName, key, value, weak, skipNoteFieldWrite) {
    const isStrongField = mapName === 'fields' && typeof key === 'string' && !weak;
    const prevCell = isStrongField
      ? D.overlayGetStruct(state.heap, objId)
      : ((mapName === 'fields' && typeof key === 'string')
        ? D.overlayGetField(state.heap, objId, key)
        : D.overlayGet(state.heap, objId));
    if (!skipNoteFieldWrite) {
      if (isStrongField && value) {
        D.noteFieldWrite(state.heap, objId, key, value, D.join, null);
      } else if (mapName === 'fields' && typeof key === 'string') {
        D.noteFieldWritePoison(state.heap, objId, key);
      }
    }
    let cell = prevCell;
    if (!cell) {
      const base = {
        kind: (typeof objId === 'string' && objId.startsWith('builtin:')) ? 'Object' : 'object',
        fields: Object.freeze(Object.create(null)),
        typeName: null,
        origin: null,
      };
      if (D.isDomCellKey(objId)) base.isDomCell = true;
      cell = Object.freeze(base);
    }
    const newCell = D.cellWithMap(cell, mapName, key, value, weak);
    if (prevCell && newCell === prevCell) {
      if (!state.dynIdx) return state;
      if (!state._frozen) {
        state.dynIdx = D.invalidateDynIdxForObj(state.dynIdx, objId, prevCell, newCell, state.heap);
        return state;
      }
      const nextDyn = D.invalidateDynIdxForObj(state.dynIdx, objId, prevCell, newCell, state.heap);
      return nextDyn === state.dynIdx ? state : D.deriveState(state, { dynIdx: nextDyn });
    }
    if (!state._frozen) {
      let own = state.heap.own;
      if (!own) { own = new Map(); state.heap.own = own; }
      own.set(objId, newCell);
      state.heap._ver = (state.heap._ver || 0) + 1;
      if (state.dynIdx) state.dynIdx = D.invalidateDynIdxForObj(state.dynIdx, objId, prevCell, newCell, state.heap);
      if (state.denseRel) state.denseRel = D.invalidateDenseRelForObj(state.denseRel, objId, prevCell, newCell);
      return state;
    }
    const newHeap = D.overlaySet(state.heap, objId, newCell);
    const nextDyn = state.dynIdx ? D.invalidateDynIdxForObj(state.dynIdx, objId, prevCell, newCell, newHeap) : null;
    const nextDr = state.denseRel ? D.invalidateDenseRelForObj(state.denseRel, objId, prevCell, newCell) : null;
    return D.deriveState(state, { heap: newHeap, dynIdx: nextDyn, denseRel: nextDr });
  }

  function writeHeapField(state, objId, field, value, weak, skipNoteFieldWrite) {
    return writeHeapMap(state, objId, 'fields', field, value, weak, skipNoteFieldWrite);
  }

  function writeHeapMeta(state, objId, key, value) {
    return writeHeapMap(state, objId, 'meta', key, value);
  }

  // --- Array / Collection / Callable / Closed-shape predicates ------------

  function isArrayCell(tv, cell) {
    return !!(cell && cell.kind !== 'Proxy' && (cell.kind === 'Array' || cell.typeName === 'Array' || (tv && tv.typeName === 'Array')));
  }

  function inspectArrayCell(cell) {
    const fields = (cell && cell.fields) || Object.create(null);
    const lenVal = fields.length;
    let exactLen = null;
    if (lenVal && lenVal.kind === D.V.CONCRETE &&
        typeof lenVal.value === 'number' &&
        Number.isInteger(lenVal.value) && lenVal.value >= 0) {
      exactLen = lenVal.value;
    }
    const numKeys = [];
    const elemVals = [];
    for (const k in fields) {
      if (k === 'length') continue;
      const v = fields[k];
      if (!v) continue;
      if (/^(?:0|[1-9]\d*)$/.test(k)) {
        const idx = Number(k);
        if (idx < 0xffffffff) {
          numKeys.push(idx);
          elemVals.push(v);
        }
      }
    }
    const anyVal = D.cellMeta(cell, 'any');
    if (anyVal) {
      elemVals.push(anyVal);
    }
    if (exactLen !== null && (anyVal || D.cellMeta(cell, 'widened')) &&
        !(cell && cell.kind === 'TypedArray')) {
      exactLen = null;
    }
    numKeys.sort((a, b) => a - b);
    let _joinedComputed = false;
    let _joinedCache = null;
    return {
      fields,
      exactLen,
      numKeys,
      elemVals,
      get joinedElems() {
        if (!_joinedComputed) {
          _joinedComputed = true;
          _joinedCache = elemVals.length > 0 ? D.joinMany(elemVals) : null;
        }
        return _joinedCache;
      },
    };
  }

  function allocArrayFromValues(ctx, state, instr, tag, values, exactLen, loc, opts) {
    const objId = siteObjId(ctx, state, instr, tag);
    const fields = Object.create(null);
    const definedVals = [];
    for (let i = 0; i < values.length; i++) {
      if (values[i] !== undefined) {
        if (markEscapedObjIds) markEscapedObjIds(ctx, values[i]);
        fields[String(i)] = values[i];
        definedVals.push(values[i]);
      }
    }
    fields.length = (opts && opts.lengthVal)
      ? opts.lengthVal
      : (exactLen != null
        ? D.concrete(exactLen, 'number', loc)
        : D.interval(0, Infinity, loc, undefined, true));
    const cellObj = {
      kind: 'Array',
      fields: Object.freeze(fields),
      typeName: 'Array',
      origin: loc,
    };
    const lenMayExceedValues = fields.length && fields.length.kind === D.V.INTERVAL &&
      typeof fields.length.hi === 'number' && fields.length.hi > values.length;
    let arrMeta = null;
    if (opts && opts.anyElem && opts.anyElem.kind !== D.V.BOTTOM) {
      arrMeta = Object.create(null);
      arrMeta.any = opts.anyElem;
    } else if (exactLen == null && !(opts && opts.denseBounded) && lenMayExceedValues && definedVals.length > 0) {
      const anyElem = definedVals.length === 1
        ? definedVals[0]
        : D.joinMany(definedVals, ctx.typeDB);
      if (anyElem && anyElem.kind !== D.V.BOTTOM) {
        arrMeta = Object.create(null);
        arrMeta.any = anyElem;
      }
    }
    if (exactLen != null && exactLen > 0 && !(arrMeta && arrMeta.any)) {
      let sparse = definedVals.length < exactLen;
      if (!sparse) {
        for (let i = 0; i < exactLen; i++) {
          if (fields[String(i)] === undefined) { sparse = true; break; }
        }
      }
      if (sparse) {
        if (!arrMeta) arrMeta = Object.create(null);
        arrMeta.hasHoles = D.concrete(true, 'boolean', loc);
      }
    }
    if (opts && opts.widened) {
      if (!arrMeta) arrMeta = Object.create(null);
      arrMeta.widened = D.concrete(true, 'boolean', loc);
    }
    if (arrMeta) cellObj.meta = Object.freeze(arrMeta);
    if (opts && opts.maybeAbsentFields && opts.maybeAbsentFields.size > 0) {
      cellObj.maybeAbsentFields = D.freezeSet(opts.maybeAbsentFields);
    }
    if (opts && opts.denseBounded) {
      cellObj.denseBounded = true;
    }
    if (!(arrMeta && arrMeta.hasHoles) && ((opts && (opts.denseBounded || opts.denseUpToLength)) || exactLen != null)) {
      cellObj.denseUpToLength = true;
    }
    const cell = Object.freeze(cellObj);
    const existing = D.overlayGetRaw(state.heap, objId);
    let inRecReentry = false;
    if (existing && ctx && ctx.step.currentFnId && Array.isArray(state.callStack) && state.callStack.length > 1) {
      let seenCur = 0;
      for (let ci = 0; ci < state.callStack.length; ci++) {
        if (state.callStack[ci] && state.callStack[ci].funcId === ctx.step.currentFnId &&
            PRIM.frameMatchesAllocObjId(state.callStack[ci], objId)) {
          seenCur++;
          if (seenCur > 1) { inRecReentry = true; break; }
        }
      }
    }
    const excludeReg = (!inRecReentry && instr && instr.dest) ? instr.dest : null;
    let canStrong = !existing ||
      (!inRecReentry &&
       !ctx.alloc.escapedObjIds.has(objId) &&
       !(stateRegsMentionObjId && stateRegsMentionObjId(state, objId, excludeReg)));
    const isDeadGcTag = !!(tag && (tag === 'rm' || tag === 'rms' || tag === 'hre' || tag === 'hrm' ||
      tag === 'spl' || tag === 'as' || tag === 'ov' || tag.startsWith('ov_') ||
      tag.startsWith('as_') || tag === 'ac' || tag === 'am' || tag === 'af' ||
      tag === 'tr' || tag === 'aw' || tag === 'ts' || tag === 'tsp' || tag === 'sp'));
    if (!canStrong && existing && !inRecReentry && isObjIdDeadGarbage &&
        (isDeadGcTag || objId.indexOf('@t:') !== -1) &&
        isObjIdDeadGarbage(ctx, state, objId, excludeReg)) {
      canStrong = true;
      if (ctx.frame) {
        if (!ctx.frame.deadGcObjIds) ctx.frame.deadGcObjIds = new Set();
        ctx.frame.deadGcObjIds.add(objId);
      }
    }
    let targetObjId = objId;
    if (!canStrong && existing && !inRecReentry &&
        ctx && ctx.frame && ctx.frame.recencyPreHeap &&
        !D.isDomCellKey(objId) &&
        objId.indexOf('#r') === -1 && objId.indexOf('#init') === -1) {
      const recentId = objId + '#r';
      const rawCurHeap = D.overlayWithoutReadLog(state.heap);
      if (!(ctx.alloc && ctx.alloc.leakedRecencyIds && ctx.alloc.leakedRecencyIds.has(recentId))) {
        if (!D.overlayGetRaw(ctx.frame.recencyPreHeap, recentId) &&
            !D.overlayGetRaw(rawCurHeap, recentId)) {
          targetObjId = recentId;
          canStrong = true;
          if (!ctx.frame.recencyAllocs) ctx.frame.recencyAllocs = new Map();
          ctx.frame.recencyAllocs.set(recentId, objId);
          if (!ctx.frame.recencyCleanHeaps) ctx.frame.recencyCleanHeaps = new Map();
          ctx.frame.recencyCleanHeaps.set(recentId, D.overlayFreeze(rawCurHeap));
        } else if (D.overlayGetRaw(rawCurHeap, recentId)) {
          const rolled = tryRolloverRecencyId(ctx, state, recentId, objId, excludeReg, instr);
          if (rolled) {
            state = rolled;
            targetObjId = recentId;
            canStrong = true;
            if (!ctx.frame.recencyAllocs) ctx.frame.recencyAllocs = new Map();
            ctx.frame.recencyAllocs.set(recentId, objId);
          }
        }
      }
    }
    if (!canStrong && existing) {
      D.overlayGet(state.heap, objId);
    } else if (canStrong && targetObjId === objId &&
        !D.isDomCellKey(objId) && !objId.startsWith('builtin:') && !objId.startsWith('env:')) {
      const mrabFnId = (ctx && ctx.frame && ctx.frame.recencyPreHeap && ctx.step && ctx.step.currentFnId)
        ? ctx.step.currentFnId : null;
      D.noteFreshAllocBeforeRead(state.heap, objId, mrabFnId);
    }
    const nextState = canStrong
      ? replaceHeapCell(state, targetObjId, cell, false)
      : writeHeapCell(state, targetObjId, cell);
    return { state: nextState, ref: D.objectRef(targetObjId, 'Array', loc) };
  }

  // Allocate a stateful `kind: 'RegExp'` heap cell for a `/g` or `/y` RegExp
  // literal or `new RegExp` / `RegExp()` call (ECMA-262 §13.2.8.4, §22.2.3.1).
  // Tracks `lastIndex` in `fields.lastIndex` with exact `meta.regexVal`; falls
  // back to summary joining if an earlier live instance from the same site
  // escaped or remains reachable.
  function allocStatefulRegExpCell(ctx, state, instr, tag, reSpec, labels, loc) {
    const objId = siteObjId(ctx, state, instr, tag);
    const cell = makeStatefulRegExpCell(reSpec, labels, loc);
    const existing = D.overlayGetRaw(state.heap, objId);
    let inRecReentry = false;
    if (existing && ctx && ctx.step.currentFnId && Array.isArray(state.callStack) && state.callStack.length > 1) {
      let seenCur = 0;
      for (let ci = 0; ci < state.callStack.length; ci++) {
        if (state.callStack[ci] && state.callStack[ci].funcId === ctx.step.currentFnId &&
            PRIM.frameMatchesAllocObjId(state.callStack[ci], objId)) {
          seenCur++;
          if (seenCur > 1) { inRecReentry = true; break; }
        }
      }
    }
    const excludeReg = (!inRecReentry && instr && instr.dest) ? instr.dest : null;
    let canStrong = !existing ||
      (!inRecReentry &&
       !ctx.alloc.escapedObjIds.has(objId) &&
       !(stateRegsMentionObjId && stateRegsMentionObjId(state, objId, excludeReg)));
    if (!canStrong && existing && !inRecReentry && isObjIdDeadGarbage &&
        isObjIdDeadGarbage(ctx, state, objId, excludeReg)) {
      canStrong = true;
      if (ctx.frame) {
        if (!ctx.frame.deadGcObjIds) ctx.frame.deadGcObjIds = new Set();
        ctx.frame.deadGcObjIds.add(objId);
      }
    }
    if (!canStrong && existing) {
      D.overlayGet(state.heap, objId);
    } else if (canStrong &&
        !D.isDomCellKey(objId) && !objId.startsWith('builtin:') && !objId.startsWith('env:')) {
      D.noteFreshAllocBeforeRead(state.heap, objId);
    }
    const nextState = canStrong
      ? replaceHeapCell(state, objId, cell, false)
      : writeHeapCell(state, objId, cell);
    let ref = D.objectRef(objId, 'RegExp', loc);
    if (labels && labels.size > 0) ref = D.withLabels(ref, labels);
    return { state: nextState, ref };
  }

  function isMapCell(tv, cell) {
    return !!(cell && cell.kind !== 'Proxy' && (cell.kind === 'Map' || cell.kind === 'WeakMap' ||
      cell.typeName === 'Map' || cell.typeName === 'WeakMap' ||
      (tv && (tv.typeName === 'Map' || tv.typeName === 'WeakMap'))));
  }

  function isSetCell(tv, cell) {
    return !!(cell && cell.kind !== 'Proxy' && (cell.kind === 'Set' || cell.typeName === 'Set' || (tv && tv.typeName === 'Set')));
  }

  function isWeakSetCell(tv, cell) {
    return !!(cell && cell.kind !== 'Proxy' && (cell.kind === 'WeakSet' || cell.typeName === 'WeakSet' || (tv && tv.typeName === 'WeakSet')));
  }

  function isGeneratorCell(tv, cell) {
    return !!(cell && cell.kind !== 'Proxy' && (cell.kind === 'Generator' || cell.kind === 'Iterator' ||
      cell.typeName === 'Generator' || cell.typeName === 'Iterator' ||
      (tv && (tv.typeName === 'Generator' || tv.typeName === 'Iterator'))));
  }

  function mapKeyForValue(keyVal) {
    if (!keyVal) return null;
    if (keyVal.kind === D.V.CONCRETE) {
      if (keyVal.value !== null && typeof keyVal.value === 'object') return null;
      if (typeof keyVal.value === 'number' && Object.is(keyVal.value, -0)) return 'number:0';
      return (typeof keyVal.value) + ':' + String(keyVal.value);
    }
    if (keyVal.kind === D.V.OBJECT && keyVal.objId) {
      return 'obj:' + keyVal.objId;
    }
    if ((keyVal.kind === D.V.CLOSURE || keyVal.boundCall) && keyVal.fnCell) {
      return 'fn:' + keyVal.fnCell;
    }
    if (keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol' &&
        keyVal.symbolName && keyVal.symbolName !== 'any') {
      return 'sym:' + keyVal.symbolName;
    }
    return null;
  }

  function weakKeyForValue(keyVal) {
    if (!keyVal) return null;
    if (keyVal.kind === D.V.OBJECT && keyVal.objId) {
      return 'obj:' + keyVal.objId;
    }
    if ((keyVal.kind === D.V.CLOSURE || keyVal.boundCall) && keyVal.fnCell) {
      return 'fn:' + keyVal.fnCell;
    }
    if (keyVal.kind === D.V.OPAQUE && keyVal.typeName === 'Symbol' &&
        keyVal.symbolName && keyVal.symbolName !== 'any' &&
        !keyVal.symbolName.startsWith('for:')) {
      return 'sym:' + keyVal.symbolName;
    }
    return null;
  }

  function collectSetElements(cell) {
    const entries = (cell && cell.entries) || Object.create(null);
    const fields = (cell && cell.fields) || Object.create(null);
    const anyVal = D.cellMeta(cell, 'any');
    const widened = D.cellMeta(cell, 'widened');
    const items = [];
    let joined = null;
    const numKeys = [];
    for (const k in entries) {
      if (/^\d+$/.test(k)) numKeys.push(Number(k));
    }
    numKeys.sort((a, b) => a - b);
    for (let i = 0; i < numKeys.length; i++) {
      const v = entries[String(numKeys[i])];
      if (!v) continue;
      items.push(v);
      joined = joined ? D.join(joined, v) : v;
    }
    if (anyVal) {
      items.push(anyVal);
      joined = joined ? D.join(joined, anyVal) : anyVal;
    }
    const isSet = !!(cell && (cell.kind === 'Set' || cell.typeName === 'Set'));
    const sizeExact = !isSet || !!(fields.size && fields.size.kind === D.V.CONCRETE &&
      typeof fields.size.value === 'number' && Number.isInteger(fields.size.value) &&
      fields.size.value >= 0);
    const exact = sizeExact && !anyVal && !widened;
    return { items, joined, exact };
  }

  function collectMapEntries(cell, loc) {
    const entriesMap = (cell && cell.entries) || Object.create(null);
    const metaKeys = D.cellMeta(cell, 'keys');
    const anyVal = D.cellMeta(cell, 'any');
    const entries = [];
    let joinedVals = null;
    let joinedKeys = metaKeys || null;
    for (const k in entriesMap) {
      const v = entriesMap[k];
      if (!v) continue;
      let keyVal = null;
      if (k.startsWith('string:')) {
        keyVal = D.concrete(k.slice('string:'.length), 'string', loc);
      } else if (k.startsWith('number:')) {
        keyVal = D.concrete(Number(k.slice('number:'.length)), 'number', loc);
      } else if (k.startsWith('boolean:')) {
        keyVal = D.concrete(k.slice('boolean:'.length) === 'true', 'boolean', loc);
      } else if (k === 'object:null') {
        keyVal = D.concrete(null, undefined, loc);
      } else if (k === 'undefined:undefined') {
        keyVal = D.concrete(undefined, undefined, loc);
      } else if (k.startsWith('bigint:')) {
        keyVal = D.concrete(BigInt(k.slice('bigint:'.length)), 'bigint', loc);
      } else if (k.startsWith('sym:')) {
        keyVal = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), {
          symbolName: k.slice('sym:'.length),
        }));
      } else if (k.startsWith('jd:')) {
        keyVal = D.cellMeta(cell, 'jdKey:' + k) || metaKeys || D.opaque([], null, loc);
      } else {
        keyVal = metaKeys || D.opaque([], null, loc);
      }
      entries.push({ key: keyVal, val: v, slot: k });
      joinedVals = joinedVals ? D.join(joinedVals, v) : v;
      joinedKeys = joinedKeys ? D.join(joinedKeys, keyVal) : keyVal;
    }
    if (anyVal) {
      const anyKey = D.cellMeta(cell, 'anyKeys') || metaKeys || D.opaque([], null, loc);
      entries.push({ key: anyKey, val: anyVal, slot: null });
      joinedVals = joinedVals ? D.join(joinedVals, anyVal) : anyVal;
    }
    return { entries, joinedVals, joinedKeys, hasDynamic: !!anyVal };
  }

  function isConcretePrim(v) {
    return !!(v && v.kind === D.V.CONCRETE && (typeof v.value !== 'object' || v.value === null));
  }

  function sameValueZero(a, b) {
    return a === b || (Number.isNaN(a) && Number.isNaN(b));
  }

  function dedupPushSetItem(items, val, loc) {
    if (!isConcretePrim(val)) {
      items.push(val);
      return false;
    }
    let nv = val;
    if (typeof val.value === 'number' && Object.is(val.value, -0)) {
      nv = D.concrete(0, 'number', val.origin || loc, val.labels);
      if (val.assumptionIds && val.assumptionIds.length > 0) {
        nv = D.withAssumptionIds(nv, val.assumptionIds);
      }
    }
    for (let i = 0; i < items.length; i++) {
      if (isConcretePrim(items[i]) && sameValueZero(items[i].value, nv.value)) {
        let merged = items[i];
        if (nv.labels && nv.labels.size > 0) merged = D.withLabels(merged, nv.labels);
        if (nv.assumptionIds && nv.assumptionIds.length > 0) {
          merged = D.withAssumptionIds(merged, nv.assumptionIds);
        }
        items[i] = merged;
        return true;
      }
    }
    items.push(nv);
    return false;
  }

  function computeSetSize(items, exact, loc) {
    if (!exact) return D.interval(0, Infinity, loc, undefined, true);
    if (items.length <= 1) {
      return D.withFormula(D.concrete(items.length, 'number', loc), SMT.mkConst(items.length));
    }
    let concCount = 0;
    let allConc = true;
    for (let i = 0; i < items.length; i++) {
      if (isConcretePrim(items[i])) concCount++;
      else allConc = false;
    }
    if (allConc) {
      return D.withFormula(D.concrete(items.length, 'number', loc), SMT.mkConst(items.length));
    }
    return D.interval(Math.max(1, concCount), items.length, loc, undefined, true);
  }

  function computeMapSize(entries, anyVal, maybeAbsentEntries, loc, meta) {
    const keys = entries ? Object.keys(entries) : [];
    let mustCount = 0;
    let hasUnboundedJd = false;
    for (let i = 0; i < keys.length; i++) {
      const k = keys[i];
      if (k.startsWith('jd:')) {
        const jdK = meta && hasOwn(meta, 'jdKey:' + k) ? meta['jdKey:' + k] : null;
        if (!(jdK && typeof jdK.valId === 'string' && jdK.valId)) hasUnboundedJd = true;
      }
      if (!(maybeAbsentEntries && maybeAbsentEntries.has(k))) mustCount++;
    }
    if (!anyVal && !hasUnboundedJd && mustCount === keys.length) {
      return D.withFormula(D.concrete(mustCount, 'number', loc), SMT.mkConst(mustCount));
    }
    return D.interval(mustCount, (anyVal || hasUnboundedJd) ? Infinity : keys.length, loc, undefined, true);
  }

  function isCallableValue(ctx, v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.boundCall) return true;
    if (v._promiseResolveToken || v._promiseRejectToken) return true;
    if (v.typeName && ctx.typeDB) {
      const td = dbType(ctx.typeDB, v.typeName);
      if (td && (td.call || td.construct)) return true;
    }
    return false;
  }

  // Does the engine know the complete shape of this heap object? True
  // for plain objects, class instances and class constructors whose
  // prototype chain it tracks cell by cell; false as soon as a
  // built-in other than Object.prototype / Function.prototype, or a
  // value it cannot see into, is involved.
  function isClosedShapeCell(ctx, state, obj, cell, propName) {
    if (!cell || !cell.fields) return false;
    if (cell.protoUnknown) return false;
    const isArr = cell.kind === 'Array' &&
      (!obj.typeName || obj.typeName === 'Array') &&
      (!cell.typeName || cell.typeName === 'Array');
    const isArgs = cell.kind === 'Arguments' &&
      (!obj.typeName || obj.typeName === 'Arguments' || obj.typeName === 'Object') &&
      propName !== 'callee';
    const isClosedErrorProp = typeof propName === 'string' && !KNOWN_ERROR_PROPS.has(propName);
    const builtinErrorProtoUnknown = (protoId) => {
      const check = (id) => {
        const c = state && state.heap ? D.overlayGet(state.heap, id) : null;
        return !!(c && (D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
          D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'opaqueSource')));
      };
      return check(protoId) || check('builtin:Error.prototype') || check('builtin:Object.prototype');
    };
    const isErrObj = isClosedErrorProp && (
      CLOSED_ERROR_TYPES.has(obj.typeName) || CLOSED_ERROR_TYPES.has(cell.typeName)
    );
    if (isErrObj && builtinErrorProtoUnknown('builtin:' + (obj.typeName || cell.typeName) + '.prototype')) {
      return false;
    }
    const isClosedCollection = (
      cell.kind === 'Map' || cell.kind === 'Set' ||
      cell.kind === 'WeakMap' || cell.kind === 'WeakSet'
    ) && (!obj.typeName || obj.typeName === cell.kind) &&
      (!cell.typeName || cell.typeName === cell.kind);
    if (isClosedCollection) {
      const checkColProto = (id) => {
        const c = state && state.heap ? D.overlayGet(state.heap, id) : null;
        return !!(c && (D.cellMeta(c, 'any') || D.cellMeta(c, 'widened') ||
          D.cellMeta(c, 'computedWrite') || D.cellMeta(c, 'opaqueSource')));
      };
      if (checkColProto('builtin:' + cell.kind + '.prototype') ||
          checkColProto('builtin:Object.prototype')) {
        return false;
      }
    }
    const closedBpKeys = (typeof obj.objId === 'string' &&
      hasOwn(CLOSED_BUILTIN_PROTO_OWN_KEYS, obj.objId))
      ? CLOSED_BUILTIN_PROTO_OWN_KEYS[obj.objId]
      : null;
    const isClosedBuiltinProto = !!(closedBpKeys && typeof propName === 'string' &&
      !closedBpKeys.has(propName));
    if (!isArr && !isArgs && !isErrObj && !isClosedCollection && !isClosedBuiltinProto &&
        cell.kind !== 'Object' && cell.kind !== 'object') return false;
    // A TypeDB type name other than Object/Array/Arguments (or a spec-closed Error,
    // ES collection, or built-in prototype queried for an absent property) means a
    // built-in instance (Event, DOM, …); user constructor / class names are not in the DB.
    if (!isArr && !isArgs && !isErrObj && !isClosedCollection && !isClosedBuiltinProto) {
      if (obj.typeName && obj.typeName !== 'Object' && dbType(ctx.typeDB, obj.typeName)) return false;
      if (cell.typeName && cell.typeName !== 'Object' && cell.typeName !== obj.typeName &&
          dbType(ctx.typeDB, cell.typeName)) {
        return false;
      }
    }
    if (D.cellMeta(cell, 'opaqueSource') || D.cellMeta(cell, 'urlParamsBacked')) return false;
    if (!isArr && !isArgs && !isClosedCollection && D.cellMeta(cell, 'any')) return false;
    if (cell.builtinBase && !(isClosedErrorProp && CLOSED_ERROR_TYPES.has(cell.builtinBase))) return false;
    if (obj.labels && obj.labels.size > 0) return false;
    const seen = new Set();
    const protoWork = D.cellProtoIds(cell).slice();
    while (protoWork.length > 0) {
      const cur = protoWork.pop();
      if (typeof cur !== 'string' || seen.has(cur)) continue;
      seen.add(cur);
      if (cur.startsWith('builtin:')) {
        if (cur === 'builtin:Object.prototype' || cur === 'builtin:Function.prototype' ||
            (isArr && cur === 'builtin:Array.prototype') ||
            (isClosedCollection && cur === 'builtin:' + cell.kind + '.prototype')) {
          continue;
        }
        if (isClosedErrorProp && CLOSED_ERROR_PROTOS.has(cur) && !builtinErrorProtoUnknown(cur)) {
          continue;
        }
        return false;
      }
      const pc = D.overlayGet(state.heap, cur);
      if (!pc) continue;
      if (pc.protoUnknown || pc.builtinBase || D.cellMeta(pc, 'opaqueSource') || D.cellMeta(pc, 'any')) return false;
      if (pc.kind && pc.kind !== 'Object' && pc.kind !== 'object' && pc.kind !== 'Arguments' &&
          !(isArr && pc.kind === 'Array') && !(isClosedCollection && pc.kind === cell.kind)) {
        return false;
      }
      const nextIds = D.cellProtoIds(pc);
      for (let ni = 0; ni < nextIds.length; ni++) {
        if (!seen.has(nextIds[ni])) protoWork.push(nextIds[ni]);
      }
    }
    return true;
  }

  // --- DOM state pool & attribute/property reflection helpers -------------

  function domAttrOfProp(prop) {
    return hasOwn(DOM_ATTR_OF_PROP, prop) ? DOM_ATTR_OF_PROP[prop] : prop.toLowerCase();
  }
  function domPropOfAttr(attr) {
    const a = attr.toLowerCase();
    return hasOwn(DOM_PROP_OF_ATTR, a) ? DOM_PROP_OF_ATTR[a] : a;
  }
  function datasetKeyOfAttr(attr) {
    const a = attr.toLowerCase();
    if (!a.startsWith('data-') || a.length <= 5) return null;
    const parts = a.slice(5).split('-');
    let out = parts[0];
    for (let i = 1; i < parts.length; i++) out += parts[i].charAt(0).toUpperCase() + parts[i].slice(1);
    return out;
  }
  function attrOfDatasetKey(key) {
    let out = 'data-';
    for (let i = 0; i < key.length; i++) {
      const ch = key.charAt(i);
      out += (ch >= 'A' && ch <= 'Z') ? '-' + ch.toLowerCase() : ch;
    }
    return out;
  }

  // A DOM node (or an element's `dataset`): the things whose state is
  // part of the document. Events, windows, storage are not.
  function isDomStateHolder(ctx, v) {
    if (!v || v.kind !== D.V.OPAQUE || !v.typeName) return false;
    if (v.typeName === 'DOMStringMap') return true;
    if (!ctx.caches.domNodeType) ctx.caches.domNodeType = new Map();
    const cached = ctx.caches.domNodeType.get(v.typeName);
    if (cached !== undefined) return cached;
    let t = v.typeName;
    let isNode = false;
    const visited = new Set();
    while (t && !visited.has(t)) {
      visited.add(t);
      if (DOM_NODE_ROOT_TYPES.has(t)) { isNode = true; break; }
      const desc = dbType(ctx.typeDB, t);
      t = desc ? (desc.extends || null) : null;
    }
    ctx.caches.domNodeType.set(v.typeName, isNode);
    return isNode;
  }

  // Pool kind of a property write / read on `obj`, or null.
  function domPoolKindOfProp(obj, propName, forRead) {
    if (typeof propName !== 'string' || propName.length === 0) return null;
    if (obj.typeName === 'DOMStringMap') return 'attr:' + attrOfDatasetKey(propName);
    if (forRead ? DOM_TEXT_READ_PROPS.has(propName) : DOM_TEXT_WRITE_PROPS.has(propName)) return 'text';
    if (DOM_TEXT_WRITE_PROPS.has(propName)) return null;
    return 'attr:' + domAttrOfProp(propName);
  }

  function domPoolWrite(ctx, state, kind, val) {
    if (!kind || !val || !val.labels || val.labels.size === 0) return state;
    const prevCell = D.overlayGetRaw(state.heap, DOM_POOL_CELL);
    const prev = (prevCell && prevCell.fields) ? prevCell.fields[kind] : null;
    const joined = prev ? D.join(prev, val) : val;
    const nextState = writeHeapField(state, DOM_POOL_CELL, kind, joined, false, true);
    D.noteFieldWrite(nextState.heap, DOM_POOL_CELL, kind, val, D.join, null);
    return nextState;
  }

  // Is `cellId` an identity no OTHER access path can denote — a created
  // element, an element looked up by id, `document.body`?
  function isExactDomIdentity(cellId) {
    if (typeof cellId !== 'string') return false;
    const base = cellId.endsWith('.dataset') ? cellId.slice(0, -'.dataset'.length) : cellId;
    if (base.startsWith('cel:')) return true;
    if (base.indexOf('(') < 0) return true;                 // singleton
    return /^dom:[A-Za-z]*\.?getElementById\([^()]*\)$/.test(base);
  }

  function domPoolRead(ctx, state, obj, kind, loc) {
    if (!kind) return null;
    const cellId = obj.domCell || null;
    if (cellId && cellId.startsWith('cel:')) return null;   // holds only what was put into it
    if (kind !== 'text' && isExactDomIdentity(cellId)) return null;
    const pooled = domCellRead(state, DOM_POOL_CELL, kind);
    if (!pooled || !pooled.labels || pooled.labels.size === 0) return null;
    const a = ctx.assumptions.raise(
      REASONS.DOM_STATE,
      kind === 'text'
        ? 'text read from the DOM after analysed code wrote tainted content into it through another access path — ' +
          'the node read may be, or contain, the node written'
        : 'DOM state `' + kind.slice('attr:'.length) + '` read after analysed code wrote a tainted value to it ' +
          'through another access path — the element read may be the element written',
      loc
    );
    const ids = (pooled.assumptionIds || []).concat([a.id]);
    return D.opaque(ids, 'String', loc, pooled.labels);
  }

  function cellDomCellId(state, obj) {
    if (!obj) return null;
    if (typeof obj.domCell === 'string') return obj.domCell;
    if (obj.kind === D.V.OBJECT && obj.objId && state && state.heap) {
      const c = D.overlayGetStruct(state.heap, obj.objId);
      const dm = c ? D.cellMeta(c, 'domCell') : null;
      if (dm && dm.kind === D.V.CONCRETE && typeof dm.value === 'string') return dm.value;
    }
    return null;
  }

  // A property read on a DOM object that missed its own cell: the other
  // face of the same state, then the pool, then static HTML attribute reflection.
  function domStateFallbackRead(ctx, state, obj, propName, loc) {
    if (!isDomStateHolder(ctx, obj) || typeof propName !== 'string') return null;
    if (obj.domCell) {
      if (obj.typeName === 'DOMStringMap' && obj.domCell.endsWith('.dataset')) {
        const baseCell = obj.domCell.slice(0, -'.dataset'.length);
        const attrName = attrOfDatasetKey(propName);
        const viaAttr = domCellRead(state, baseCell, 'attr:' + attrName);
        if (viaAttr) {
          if (viaAttr.kind === D.V.CONCRETE && viaAttr.value === null) {
            return D.concrete(undefined, undefined, loc);
          }
          return viaAttr;
        }
        const poolVal = domPoolRead(ctx, state, obj, 'attr:' + attrName, loc);
        if (poolVal) return poolVal;
        const staticDs = staticDomAttrForCell(ctx, state, baseCell, attrName, loc, D.concrete(undefined, undefined, loc));
        if (staticDs) return staticDs;
        return null;
      } else if (!DOM_TEXT_WRITE_PROPS.has(propName)) {
        const attrKey = propName === 'defaultChecked' ? 'checked' : domAttrOfProp(propName);
        const viaAttr = domCellRead(state, obj.domCell, 'attr:' + attrKey);
        if (viaAttr) {
          if (propName === 'checked' || propName === 'defaultChecked' || propName === 'disabled' ||
              propName === 'hidden' || propName === 'selected' || propName === 'readOnly' ||
              propName === 'required' || propName === 'multiple' || propName === 'open' ||
              propName === 'autofocus' || propName === 'inert' || propName === 'noModule' ||
              propName === 'async' || propName === 'defer') {
            if (viaAttr.kind === D.V.CONCRETE) {
              return D.concrete(viaAttr.value !== null && viaAttr.value !== undefined, 'boolean', loc);
            }
            return D.opaque(viaAttr.assumptionIds || [], 'Boolean', loc);
          }
          return viaAttr;
        }
      }
    }
    const pooled = domPoolRead(ctx, state, obj, domPoolKindOfProp(obj, propName, true), loc);
    if (pooled) return pooled;
    if (obj.domCell || obj.domMainDoc === true) {
      return staticDomReflectedProp(ctx, state, obj, propName, loc);
    }
    return null;
  }

  // `getAttribute(name)` that missed `attr:name`: the reflecting
  // property / `dataset` entry on the same element, then the pool,
  // then static HTML attribute reflection.
  function domAttrFallbackRead(ctx, state, obj, attrName, loc) {
    if (!obj || typeof attrName !== 'string') return null;
    const domCell = cellDomCellId(state, obj);
    if (domCell) {
      const viaProp = domCellRead(state, domCell, domPropOfAttr(attrName));
      if (viaProp) return viaProp;
      const dsKey = datasetKeyOfAttr(attrName);
      if (dsKey) {
        const viaDataset = domCellRead(state, domCell + '.dataset', dsKey);
        if (viaDataset) {
          if (viaDataset.kind === D.V.CONCRETE && viaDataset.value === undefined) {
            return D.concrete(null, 'null', loc);
          }
          return viaDataset;
        }
      }
    }
    if (!isDomStateHolder(ctx, obj) && !domCell) return null;
    const poolTarget = (domCell && !obj.domCell) ? { domCell } : obj;
    const poolVal = domPoolRead(ctx, state, poolTarget, 'attr:' + attrName.toLowerCase(), loc);
    if (poolVal) return poolVal;
    if (domCell) {
      const staticVal = staticDomAttrForCell(ctx, state, domCell, attrName, loc);
      if (staticVal) return staticVal;
    }
    const attrLower = attrName.toLowerCase();
    // WHATWG DOM §4.9: `Element.prototype.className` reflects the `class`
    // content attribute on non-SVG elements (returning `""` when absent or
    // empty; `SVGElement.prototype.className` is an `SVGAnimatedString`, never
    // a string). When branch refinement has pinned `obj.refinedProps.className`
    // to a concrete string (e.g. `typeof e.className === "string" && !e.className`),
    // `e.getAttribute("class")` is constrained accordingly unless overridden.
    if (attrLower === 'class' && obj.kind === D.V.OPAQUE &&
        obj.refinedProps && obj.refinedProps.className &&
        (!obj.typeName || !D.typeChainIncludes(ctx && ctx.typeDB, obj.typeName, 'SVGElement'))) {
      const rc = obj.refinedProps.className;
      if (rc.kind === D.V.CONCRETE && typeof rc.value === 'string') {
        let protoOverridden = false;
        if (state && state.heap) {
          const ep = D.overlayGetStruct(state.heap, 'builtin:Element.prototype');
          if (ep && ((ep.fields && ep.fields.className) || (ep.getters && ep.getters.className))) {
            protoOverridden = true;
          }
          const hp = !protoOverridden && D.overlayGetStruct(state.heap, 'builtin:HTMLElement.prototype');
          if (hp && ((hp.fields && hp.fields.className) || (hp.getters && hp.getters.className))) {
            protoOverridden = true;
          }
        }
        if (!protoOverridden) {
          if (rc.value === '') {
            return D.disjunct([
              D.concrete(null, 'null', loc),
              D.concrete('', 'string', loc),
            ], loc, ctx ? ctx.typeDB : null);
          }
          return D.concrete(rc.value, 'string', loc);
        }
      }
    }
    // WHATWG DOM §4.9 (`Element.prototype.getAttribute` / `hasAttribute` /
    // `getAttributeNode`): in a closed-world HTML document, if `obj` cannot
    // originate from an external document and neither static HTML nor any
    // dynamic DOM mutation has ever set `attrName`, the attribute is absent;
    // if static HTML defines a finite value set and no mutation has touched
    // `attrName`, `getAttribute` returns either `null` or one of those values.
    if (ctx && ctx.closedWorld !== false && state && state.heap) {
      const domIdx = ctx.htmlDomIndex;
      if (domIdx && domIdx.isHtmlDocument && !domIdx.hasUnloadedExternalScripts && domIdx.allAttrNames) {
        const isExtCell = typeof domCell === 'string' && (
          domCell.startsWith('cel:ext:') || domCell.startsWith('celchild:cel:ext:') ||
          domCell.startsWith('celdoc:') || domCell.startsWith('celchild:celdoc:')
        );
        const isExplicitLiveCell = typeof domCell === 'string' && !isExtCell && (
          domCell === 'dom:Document.documentElement' ||
          domCell === 'dom:Document.head' ||
          domCell === 'dom:Document.body' ||
          domCell.startsWith('dom:getElementById(') ||
          domCell.startsWith('dom:querySelector(') ||
          domCell.startsWith('dom:script(') ||
          domCell.startsWith('dom:customElement(') ||
          ((domCell.startsWith('cel:') || domCell.startsWith('celchild:')) &&
            !isDetachedCelCell(state, domCell))
        );
        const isMainDocEl = !isExtCell && (
          isExplicitLiveCell ||
          obj.domMainDoc === true ||
          (typeof domCell === 'string' && (domCell.startsWith('cel:') || domCell.startsWith('celchild:')))
        );
        const attrClean = isMainDocEl &&
            !isDomAttrDirtyKey(state.heap, '*') &&
            !isDomAttrDirtyKey(state.heap, 'doc:*') &&
            !isDomAttrDirtyKey(state.heap, 'docAttr:' + attrLower) &&
            !isDomAttrDirtyKey(state.heap, 'extDocAdopted') &&
            !isDomAttrDirtyKey(state.heap, 'celAdoptedMain') &&
            (isExplicitLiveCell ||
              (!isDomAttrDirtyKey(state.heap, 'anyAttr:*') &&
               !isDomAttrDirtyKey(state.heap, 'anyAttr:' + attrLower)));
        if (attrClean) {
          if (!domIdx.allAttrNames.has(attrLower)) {
            return D.concrete(null, 'null', loc);
          }
          const vals = domIdx.attrValuesByName && domIdx.attrValuesByName.get(attrLower);
          if (vals && vals.size > 0) {
            let acc = D.concrete(null, 'null', loc);
            for (const sv of vals) {
              acc = D.join(acc, D.concrete(sv, 'string', loc), ctx.typeDB);
            }
            return acc;
          }
        }
        if (isMainDocEl && attrLower === 'class') {
          const dt = closedWorldDomClassTokens(ctx, state, obj, domCell, isExplicitLiveCell);
          if (dt) {
            return D.disjunct([
              D.concrete(null, 'null', loc),
              Object.freeze(Object.assign({}, D.opaque([], 'String', loc), { domTokens: dt })),
            ], loc, ctx.typeDB);
          }
        }
      }
    }
    return null;
  }

  // Keep the `.dataset` face coherent when `setAttribute("data-x", v)` runs.
  function domCellSyncAttrWrite(state, cellId, attrName, written, weak, db) {
    if (!cellId || typeof attrName !== 'string') return state;
    const dsKey = datasetKeyOfAttr(attrName);
    if (dsKey) {
      const dsCellId = cellId + '.dataset';
      const prevDs = weak ? domCellRead(state, dsCellId, dsKey) : null;
      const nextDs = prevDs ? D.join(prevDs, written, db) : written;
      state = writeHeapField(state, dsCellId, dsKey, nextDs);
    }
    const reflProp = domPropOfAttr(attrName);
    if (reflProp && !DOM_TEXT_WRITE_PROPS.has(reflProp)) {
      const prevProp = domCellRead(state, cellId, reflProp);
      if (prevProp) {
        const nextProp = weak ? D.join(prevProp, written, db) : written;
        state = writeHeapField(state, cellId, reflProp, nextProp);
      }
    }
    return state;
  }

  // `el.removeAttribute(attrName)` / `el.removeAttributeNS(ns, attrName)`:
  // clear `attr:<lower>` to `null`, its `.dataset` mirror to `undefined`, and
  // any tracked reflecting property (joining when `weak`).
  function domCellDeleteAttr(state, cellId, attrName, weak, loc, db) {
    if (!cellId || typeof attrName !== 'string') return state;
    const field = 'attr:' + attrName.toLowerCase();
    const nullVal = D.concrete(null, 'null', loc);
    const prevAttr = weak ? domCellRead(state, cellId, field) : null;
    state = writeHeapField(state, cellId, field, prevAttr ? D.join(prevAttr, nullVal, db) : nullVal);
    const dsKey = datasetKeyOfAttr(attrName);
    if (dsKey) {
      const dsCellId = cellId + '.dataset';
      const undefVal = D.concrete(undefined, undefined, loc);
      const prevDs = weak ? domCellRead(state, dsCellId, dsKey) : null;
      state = writeHeapField(state, dsCellId, dsKey, prevDs ? D.join(prevDs, undefVal, db) : undefVal);
    }
    const reflProp = domPropOfAttr(attrName);
    if (reflProp && !DOM_TEXT_WRITE_PROPS.has(reflProp)) {
      const prevProp = domCellRead(state, cellId, reflProp);
      if (prevProp) {
        const emptyStr = D.concrete('', 'string', loc);
        state = writeHeapField(state, cellId, reflProp, weak ? D.join(prevProp, emptyStr, db) : emptyStr);
      }
    }
    return state;
  }

  // Keep parent `attr:data-*` coherent when `el.dataset.x = v` runs.
  function domCellSyncDatasetWrite(state, datasetCellId, propName, written, weak, db) {
    if (!datasetCellId || !datasetCellId.endsWith('.dataset') || typeof propName !== 'string') return state;
    const parentId = datasetCellId.slice(0, -'.dataset'.length);
    const field = 'attr:' + attrOfDatasetKey(propName);
    const prevAttr = weak ? domCellRead(state, parentId, field) : null;
    return writeHeapField(state, parentId, field, prevAttr ? D.join(prevAttr, written, db) : written);
  }

  // `delete el.dataset.x`: clear `.dataset[x]` to `undefined` and parent
  // `attr:data-x` to `null` (joining when `weak`).
  function domCellDeleteDatasetKey(state, datasetCellId, propName, weak, loc, db) {
    if (!datasetCellId || typeof propName !== 'string') return state;
    const undefVal = D.concrete(undefined, undefined, loc);
    const prevDs = weak ? domCellRead(state, datasetCellId, propName) : null;
    state = writeHeapField(state, datasetCellId, propName, prevDs ? D.join(prevDs, undefVal, db) : undefVal);
    if (datasetCellId.endsWith('.dataset')) {
      const parentId = datasetCellId.slice(0, -'.dataset'.length);
      const field = 'attr:' + attrOfDatasetKey(propName);
      const nullVal = D.concrete(null, 'null', loc);
      const prevAttr = weak ? domCellRead(state, parentId, field) : null;
      state = writeHeapField(state, parentId, field, prevAttr ? D.join(prevAttr, nullVal, db) : nullVal);
    }
    return state;
  }

  // `querySelector("#id")` on the document denotes the element
  // `getElementById("id")` does.
  function canonicalDomCell(cell, methodName, argStrings, receiverCell) {
    if (!cell || (receiverCell && receiverCell !== 'dom:global:document') || methodName !== 'querySelector') return cell;
    const sel = argStrings && argStrings[0];
    const m = typeof sel === 'string' ? /^\s*#([A-Za-z_][\w-]*)\s*$/.exec(sel) : null;
    if (!m) return cell;
    const at = cell.lastIndexOf('querySelector(');
    return at < 0 ? cell : cell.slice(0, at) + 'getElementById(' + m[1] + ')';
  }

  function proxyRevokedKind(cell) {
    const rev = D.cellMeta(cell, 'revoked');
    if (!rev || rev.kind === D.V.BOTTOM) return 'no';
    if (rev.kind === D.V.CONCRETE) return rev.value === true ? 'definite' : 'no';
    if (rev.kind === D.V.ONE_OF && Array.isArray(rev.values)) {
      const hasTrue = rev.values.includes(true);
      const hasFalse = rev.values.includes(false);
      if (hasTrue && !hasFalse) return 'definite';
      if (hasTrue) return 'may';
      return 'no';
    }
    return 'may';
  }

  function isRevokedProxy(cell) {
    return proxyRevokedKind(cell) === 'definite';
  }

  function getProxyTrapInfo(state, handlerVal, trapName) {
    if (!handlerVal || handlerVal.kind !== D.V.OBJECT || !handlerVal.objId) {
      return { trap: null, mayFallThrough: true };
    }
    const visited = new Set();
    const queue = [handlerVal.objId];
    let trapAcc = null;
    let mayFallThrough = false;
    while (queue.length > 0) {
      const hid = queue.shift();
      if (!hid || visited.has(hid)) continue;
      visited.add(hid);
      const hc = D.overlayGetField(state.heap, hid, trapName);
      if (!hc) {
        if (hid !== 'builtin:Object.prototype') mayFallThrough = true;
        continue;
      }
      if (hc.fields && Object.prototype.hasOwnProperty.call(hc.fields, trapName)) {
        const raw = hc.fields[trapName];
        const maybeAbs = !!(hc.maybeAbsentFields && hc.maybeAbsentFields.has(trapName));
        if (maybeAbs) mayFallThrough = true;
        if (raw && raw.kind !== D.V.BOTTOM) {
          for (const tv of D.disjunctVariants(raw)) {
            if (!tv || tv.kind === D.V.BOTTOM) continue;
            if (tv.kind === D.V.CONCRETE && tv.value == null) {
              mayFallThrough = true;
            } else if (tv.kind === D.V.TOP || (tv.kind === D.V.OPAQUE && !tv.typeName)) {
              mayFallThrough = true;
              trapAcc = trapAcc ? D.join(trapAcc, tv) : tv;
            } else {
              trapAcc = trapAcc ? D.join(trapAcc, tv) : tv;
            }
          }
        } else {
          mayFallThrough = true;
        }
        continue;
      }
      const cw = D.cellMeta(hc, 'computedWrite');
      if (cw && cw.kind !== D.V.BOTTOM) {
        mayFallThrough = true;
        for (const tv of D.disjunctVariants(cw)) {
          if (tv && (tv.kind === D.V.CLOSURE || tv.kind === D.V.BOUND_METHOD || tv.boundCall)) {
            trapAcc = trapAcc ? D.join(trapAcc, tv) : tv;
          }
        }
      }
      const protos = D.cellProtos(hc);
      if (protos.length > 0) {
        for (let pi = 0; pi < protos.length; pi++) {
          if (protos[pi] === null) mayFallThrough = true;
          else if (protos[pi] === 'builtin:Object.prototype') mayFallThrough = true;
          else if (!visited.has(protos[pi])) queue.push(protos[pi]);
        }
        if (hc.protoUnknown) mayFallThrough = true;
      } else {
        mayFallThrough = true;
      }
    }
    return { trap: trapAcc, mayFallThrough };
  }

  // Strictly iterative, cycle-safe Proxy chain resolver.
  // Walks `meta.proxyTarget` links through any nested, disjunct, or loop-cyclic
  // Proxy cells without revisiting any Proxy `objId`, returning:
  //   { hadProxy, revoked, traps: [{ trap, handler, target, proxy }], targets: Value[] }
  function resolveProxyChain(state, rootVal, trapName) {
    const traps = [];
    const targets = [];
    const seenProxies = new Set();
    let hadProxy = false;
    let revoked = false;
    const stack = D.disjunctVariants(rootVal).slice().reverse();
    while (stack.length > 0) {
      const cur = stack.pop();
      if (!cur || cur.kind === D.V.BOTTOM) continue;
      if (cur.kind === D.V.OBJECT && cur.objId) {
        const rawCell = D.overlayGetRaw(state.heap, cur.objId);
        if (rawCell && rawCell.kind === 'Proxy') {
          const cell = D.overlayGetStruct(state.heap, cur.objId) || rawCell;
          hadProxy = true;
          const rk = proxyRevokedKind(cell);
          if (rk === 'definite') {
            revoked = true;
            continue;
          }
          if (rk === 'may') revoked = true;
          if (seenProxies.has(cur.objId)) continue;
          seenProxies.add(cur.objId);
          const pTarget = D.cellMeta(cell, 'proxyTarget');
          const pHandler = D.cellMeta(cell, 'proxyHandler');
          let mayFallThrough = !trapName || !pHandler;
          if (trapName && pHandler) {
            const hVars = D.disjunctVariants(pHandler);
            if (hVars.length === 0) {
              mayFallThrough = true;
            } else {
              for (let hi = 0; hi < hVars.length; hi++) {
                const hv = hVars[hi];
                const info = getProxyTrapInfo(state, hv, trapName);
                if (info.trap) {
                  traps.push({ trap: info.trap, handler: hv, target: pTarget, proxy: cur });
                }
                if (info.mayFallThrough) mayFallThrough = true;
              }
            }
          }
          if (mayFallThrough && pTarget) {
            const pVars = D.disjunctVariants(pTarget);
            for (let i = pVars.length - 1; i >= 0; i--) {
              stack.push(pVars[i]);
            }
          }
          continue;
        }
      }
      targets.push(cur);
    }
    return { hadProxy, revoked, traps, targets };
  }

  // ECMA-262 §10.4.5.15 (`IntegerIndexedElementSet`): numeric index writes on
  // a TypedArray coerce the stored value to its element type (Number or BigInt),
  // preserving taint labels and assumptions while never storing Object references.
  function coerceTypedArrayWriteVal(cell, v, originLoc) {
    if (!v || v.kind === D.V.BOTTOM) return v;
    const tn = cell && cell.typeName;
    const isBig = tn === 'BigInt64Array' || tn === 'BigUint64Array';
    const vars = D.disjunctVariants(v);
    if (isBig) {
      if (vars.length > 0 && vars.every(x =>
        (x.kind === D.V.CONCRETE && typeof x.value === 'bigint') ||
        (x.kind === D.V.OPAQUE && x.typeName === 'BigInt'))) {
        return v;
      }
      return D.opaque(v.assumptionIds || [], 'BigInt', originLoc, v.labels);
    }
    if (vars.length > 0 && vars.every(x =>
      (x.kind === D.V.CONCRETE && typeof x.value === 'number') ||
      x.kind === D.V.INTERVAL ||
      (x.kind === D.V.ONE_OF && Array.isArray(x.values) && x.values.length > 0 && x.values.every(n => typeof n === 'number')) ||
      (x.kind === D.V.OPAQUE && x.typeName === 'Number'))) {
      return v;
    }
    let out;
    if (tn === 'Uint8Array' || tn === 'Uint8ClampedArray') out = D.interval(0, 255, originLoc, v.labels, true);
    else if (tn === 'Int8Array') out = D.interval(-128, 127, originLoc, v.labels, true);
    else if (tn === 'Uint16Array') out = D.interval(0, 65535, originLoc, v.labels, true);
    else if (tn === 'Int16Array') out = D.interval(-32768, 32767, originLoc, v.labels, true);
    else if (tn === 'Uint32Array') out = D.interval(0, 4294967295, originLoc, v.labels, true);
    else if (tn === 'Int32Array') out = D.interval(-2147483648, 2147483647, originLoc, v.labels, true);
    else out = D.opaque(v.assumptionIds || [], 'Number', originLoc, v.labels);
    if (out.kind === D.V.INTERVAL && v.assumptionIds && v.assumptionIds.length > 0) {
      out = D.withAssumptionIds(out, v.assumptionIds);
    }
    return out;
  }

  // Propagate an `opaque-call` assumption into every reachable mutable heap
  // object passed as `this` or an argument to an unresolved callee: writable
  // own fields and dynamic `computedWrite` join with an unlabelled opaque
  // value carrying `assumptionId`, so subsequent reads are never projected as
  // exact concrete values without the `opaque-call` assumption in their chain.
  function isTrackedDomSubtreeCell(cellId) {
    return typeof cellId === 'string' && cellId.startsWith('cel:') &&
      !cellId.startsWith('cel:raw:') && !cellId.startsWith('cel:ext:raw:');
  }

  function makeDomSubtreeMetaVal(dh, loc) {
    return Object.freeze(Object.assign({}, D.opaque([], 'Node', loc), { domHtml: dh }));
  }

  function clearDomSubtreeMeta(state, cellId) {
    D.noteAuxMetaRead(state.heap, cellId, D.AUX_META_DOM_SUBTREE);
    const c = D.overlayGet(state.heap, cellId);
    if (!c || !c.meta) return state;
    const hasDh = hasOwn(c.meta, 'domSubtreeHtml');
    const hasDec = hasOwn(c.meta, 'domExactChildren');
    if (!hasDh && !hasDec) return state;
    let nextCell = c;
    if (hasDh) nextCell = D.cellDeleteMeta(nextCell, 'domSubtreeHtml');
    if (hasDec) nextCell = D.cellDeleteMeta(nextCell, 'domExactChildren');
    return replaceHeapCell(state, cellId, nextCell, false);
  }

  function domExactClearChildren(state, cellId) {
    if (!isTrackedDomSubtreeCell(cellId)) return state;
    D.noteAuxMetaRead(state.heap, cellId, D.AUX_META_DOM_SUBTREE);
    const c = D.overlayGet(state.heap, cellId);
    if (!c || !c.meta || !hasOwn(c.meta, 'domExactChildren')) return state;
    return replaceHeapCell(state, cellId, D.cellDeleteMeta(c, 'domExactChildren'), false);
  }

  function domExactSetChildren(state, cellId, listStr, loc) {
    if (!isTrackedDomSubtreeCell(cellId)) return state;
    return writeHeapMeta(state, cellId, 'domExactChildren', D.concrete(listStr, 'string', loc));
  }

  function invalidateAllCelDomSubtreeHtml(state, ctx, loc) {
    if (!state || !state.heap) return state;
    if (ctx && ctx.epochs) {
      ctx.epochs.domSubtreeInvalidated = (ctx.epochs.domSubtreeInvalidated || 0) + 1;
    }
    const rawHeap = D.overlayWithoutReadLog(state.heap);
    const toClear = [];
    D.overlayForEach(rawHeap, (cell, key) => {
      if (isTrackedDomSubtreeCell(key) && cell && cell.meta &&
          (hasOwn(cell.meta, 'domSubtreeHtml') || hasOwn(cell.meta, 'domExactChildren') || !hasOwn(cell.meta, 'domChildCleared'))) {
        toClear.push(key);
      }
    });
    for (let i = 0; i < toClear.length; i++) {
      state = clearDomSubtreeMeta(state, toClear[i]);
      const c = D.overlayGetStruct(state.heap, toClear[i]);
      if (!(c && c.meta && c.meta.domChildCleared)) {
        state = writeHeapMeta(state, toClear[i], 'domChildCleared', D.concrete(true, 'boolean', loc));
      }
    }
    return state;
  }

  function invalidateAttachedCelDomSubtreeHtml(state, loc, ctx) {
    if (!state || !state.heap) return state;
    const rawHeap = D.overlayWithoutReadLog(state.heap);
    const toClear = [];
    D.overlayForEach(rawHeap, (cell, key) => {
      if (isTrackedDomSubtreeCell(key) && cell && cell.meta && cell.meta.attachedToDoc &&
          (hasOwn(cell.meta, 'domSubtreeHtml') || hasOwn(cell.meta, 'domExactChildren') || !hasOwn(cell.meta, 'domChildCleared'))) {
        toClear.push(key);
      }
    });
    if (toClear.length === 0) return state;
    if (ctx && ctx.epochs) {
      ctx.epochs.domSubtreeInvalidated = (ctx.epochs.domSubtreeInvalidated || 0) + 1;
    }
    for (let i = 0; i < toClear.length; i++) {
      state = domSubtreeClearChild(state, toClear[i], loc, ctx);
    }
    return state;
  }

  function extractCellIdList(val) {
    if (!val || val.kind === D.V.BOTTOM) return [];
    if (val.kind === D.V.CONCRETE && typeof val.value === 'string') return [val.value];
    if (val.kind === D.V.ONE_OF && val.typeName === 'string' && Array.isArray(val.values)) return val.values;
    return null;
  }

  function domSubtreeClearChild(state, cellId, loc, ctx) {
    if (!isTrackedDomSubtreeCell(cellId)) return state;
    const queue = [cellId];
    const visited = new Set([cellId]);
    while (queue.length > 0) {
      const cid = queue.shift();
      state = clearDomSubtreeMeta(state, cid);
      const c = D.overlayGet(state.heap, cid);
      if (!(c && c.meta && c.meta.domChildCleared)) {
        state = writeHeapMeta(state, cid, 'domChildCleared', D.concrete(true, 'boolean', loc));
      }
      const pVal = c && c.meta ? c.meta.domParentCell : null;
      if (pVal && pVal.kind !== D.V.BOTTOM) {
        const parentIds = extractCellIdList(pVal);
        if (!parentIds) return invalidateAllCelDomSubtreeHtml(state, ctx, loc);
        for (let i = 0; i < parentIds.length; i++) {
          const pid = parentIds[i];
          if (isTrackedDomSubtreeCell(pid) && !visited.has(pid)) {
            visited.add(pid);
            queue.push(pid);
          }
        }
      }
      const kVal = c && c.meta ? c.meta.domSubtreeChildren : null;
      if (kVal && kVal.kind !== D.V.BOTTOM) {
        const kidIds = extractCellIdList(kVal);
        if (!kidIds) return invalidateAllCelDomSubtreeHtml(state, ctx, loc);
        for (let i = 0; i < kidIds.length; i++) {
          const kid = kidIds[i];
          if (isTrackedDomSubtreeCell(kid) && !visited.has(kid)) {
            visited.add(kid);
            queue.push(kid);
          }
        }
      }
    }
    return state;
  }

  function propagateDomSubtreeToAncestors(state, startCellId, addedDh, loc, ctx) {
    const queue = [startCellId];
    const visited = new Set([startCellId]);
    while (queue.length > 0) {
      const cid = queue.shift();
      const c = D.overlayGet(state.heap, cid);
      const pVal = c && c.meta ? c.meta.domParentCell : null;
      if (!pVal || pVal.kind === D.V.BOTTOM) continue;
      let parentIds = null;
      if (pVal.kind === D.V.CONCRETE && typeof pVal.value === 'string') {
        parentIds = [pVal.value];
      } else if (pVal.kind === D.V.ONE_OF && pVal.typeName === 'string' && Array.isArray(pVal.values)) {
        parentIds = pVal.values;
      } else {
        return invalidateAllCelDomSubtreeHtml(state, ctx, loc);
      }
      for (let i = 0; i < parentIds.length; i++) {
        const pid = parentIds[i];
        if (!isTrackedDomSubtreeCell(pid) || visited.has(pid)) continue;
        visited.add(pid);
        D.noteAuxMetaRead(state.heap, pid, D.AUX_META_DOM_SUBTREE);
        const pc = D.overlayGet(state.heap, pid);
        const curMeta = pc && pc.meta ? pc.meta.domSubtreeHtml : null;
        if (curMeta && curMeta.domHtml) {
          if (addedDh) {
            const merged = D.mergeDomHtml(curMeta.domHtml, addedDh);
            if (merged !== curMeta.domHtml) {
              state = merged
                ? writeHeapMeta(state, pid, 'domSubtreeHtml', makeDomSubtreeMetaVal(merged, loc))
                : clearDomSubtreeMeta(state, pid);
            }
          } else {
            state = clearDomSubtreeMeta(state, pid);
          }
        }
        queue.push(pid);
      }
    }
    return state;
  }

  function domSubtreeInitCell(state, cellId, loc, tagName) {
    if (!isTrackedDomSubtreeCell(cellId)) return state;
    const existing = D.overlayGet(state.heap, cellId);
    if (existing) {
      D.noteAuxMetaRead(state.heap, cellId, D.AUX_META_IS_SUMMARY | D.AUX_META_DOM_SUBTREE);
      let nextCell = existing;
      let changed = false;
      if (!nextCell.isSummary) {
        nextCell = Object.freeze(Object.assign({}, nextCell, { isSummary: true }));
        changed = true;
      }
      if (nextCell.meta && hasOwn(nextCell.meta, 'domExactChildren')) {
        nextCell = D.cellDeleteMeta(nextCell, 'domExactChildren');
        changed = true;
      }
      if (changed) state = replaceHeapCell(state, cellId, nextCell, false);
      return state;
    }
    state = writeHeapMeta(state, cellId, 'domSubtreeHtml', makeDomSubtreeMetaVal(D.EMPTY_DOM_HTML, loc));
    state = writeHeapMeta(state, cellId, 'domExactChildren', D.concrete('', 'string', loc));
    if (typeof tagName === 'string' && tagName.length > 0) {
      state = writeHeapMeta(state, cellId, 'domExactTag', D.concrete(tagName.toLowerCase(), 'string', loc));
    }
    return state;
  }

  function domSubtreeMutateCell(state, cellId, dh, mode, weak, loc, ctx) {
    if (!isTrackedDomSubtreeCell(cellId)) return state;
    D.noteAuxMetaRead(state.heap, cellId, D.AUX_META_DOM_SUBTREE | D.AUX_META_IS_SUMMARY);
    const cell = D.overlayGet(state.heap, cellId);
    const prevMeta = cell && cell.meta ? cell.meta.domSubtreeHtml : null;
    const prevDh = prevMeta && prevMeta.domHtml ? prevMeta.domHtml : null;
    const effWeak = !!weak || !!(cell && cell.isSummary);
    let nextDh;
    if (mode === 'clear' || !dh) {
      nextDh = null;
    } else if (mode === 'append') {
      nextDh = prevDh ? D.mergeDomHtml(prevDh, dh) : null;
    } else {
      nextDh = (effWeak && cell) ? (prevDh ? D.mergeDomHtml(prevDh, dh) : null) : dh;
    }
    if (nextDh) {
      if (!prevDh || prevDh.key !== nextDh.key) {
        state = writeHeapMeta(state, cellId, 'domSubtreeHtml', makeDomSubtreeMetaVal(nextDh, loc));
      }
    } else {
      state = clearDomSubtreeMeta(state, cellId);
    }
    if (mode === 'clear' || !dh || dh.tags.size > 0) {
      state = propagateDomSubtreeToAncestors(state, cellId, dh || null, loc, ctx);
    }
    return state;
  }

  function domSubtreeLinkChild(state, parentCellId, childCellId, loc) {
    if (!isTrackedDomSubtreeCell(parentCellId) || !isTrackedDomSubtreeCell(childCellId)) return state;
    if (parentCellId === childCellId) return state;
    const cc = D.overlayGet(state.heap, childCellId);
    const prevP = cc && cc.meta ? cc.meta.domParentCell : null;
    const pRef = D.concrete(parentCellId, 'string', loc);
    const nextP = prevP ? D.join(prevP, pRef) : pRef;
    if (prevP !== nextP) {
      state = writeHeapMeta(state, childCellId, 'domParentCell', nextP);
    }
    const pc = D.overlayGet(state.heap, parentCellId);
    const prevC = pc && pc.meta ? pc.meta.domSubtreeChildren : null;
    const cRef = D.concrete(childCellId, 'string', loc);
    const nextC = prevC ? D.join(prevC, cRef) : cRef;
    if (prevC !== nextC) {
      state = writeHeapMeta(state, parentCellId, 'domSubtreeChildren', nextC);
    }
    return state;
  }

  function domParsedDocSeedBody(state, bodyCellId, htmlArg, loc) {
    if (typeof bodyCellId !== 'string' || !bodyCellId.startsWith('celchild:celdoc:parsed-html:')) return state;
    const existing = D.overlayGet(state.heap, bodyCellId);
    if (!existing && htmlArg && htmlArg.kind === D.V.CONCRETE && typeof htmlArg.value === 'string' &&
        (!htmlArg.labels || htmlArg.labels.size === 0)) {
      const parsedDoc = parseHtmlDocument(htmlArg.value, { context: '#document' });
      let htmlEl = null;
      if (parsedDoc && Array.isArray(parsedDoc.children)) {
        for (let i = 0; i < parsedDoc.children.length; i++) {
          const ch = parsedDoc.children[i];
          if (ch && ch.type === 'element' && ch.tag === 'html') { htmlEl = ch; break; }
        }
      }
      let bodyEl = null;
      if (htmlEl && Array.isArray(htmlEl.children)) {
        for (let i = 0; i < htmlEl.children.length; i++) {
          const ch = htmlEl.children[i];
          if (ch && ch.type === 'element' && ch.tag === 'body') { bodyEl = ch; break; }
        }
      }
      if (bodyEl && Array.isArray(bodyEl.children)) {
        let bodyInner = '';
        for (let i = 0; i < bodyEl.children.length; i++) {
          bodyInner += serializeHtmlNode(bodyEl.children[i]);
        }
        const elemTags = new Set();
        const attrNames = new Set();
        const attrVals = new Set();
        let tagsOverflow = false;
        let attrNamesOverflow = false;
        let attrValsOverflow = false;
        const stack = [];
        for (let i = bodyEl.children.length - 1; i >= 0; i--) stack.push(bodyEl.children[i]);
        while (stack.length > 0) {
          const node = stack.pop();
          if (!node || node.type !== 'element') continue;
          if (typeof node.tag === 'string' && node.tag) {
            elemTags.add(node.tag);
            if (elemTags.size > BOUNDS.MAX_EXACT_LOOP_ITERATIONS) tagsOverflow = true;
          }
          if (Array.isArray(node.attrList)) {
            for (let ai = 0; ai < node.attrList.length; ai++) {
              const a = node.attrList[ai];
              if (!a || typeof a.name !== 'string') continue;
              attrNames.add(a.name);
              if (attrNames.size > BOUNDS.MAX_EXACT_LOOP_ITERATIONS) attrNamesOverflow = true;
              const av = a.value != null ? String(a.value) : '';
              attrVals.add(av);
              if (attrVals.size > BOUNDS.MAX_EXACT_LOOP_ITERATIONS) attrValsOverflow = true;
            }
          }
          if (Array.isArray(node.children)) {
            for (let ci = node.children.length - 1; ci >= 0; ci--) stack.push(node.children[ci]);
          }
        }
        const innerConcrete = D.concrete(bodyInner, 'string', loc);
        state = writeHeapField(state, bodyCellId, 'innerHTML', innerConcrete, false);
        if (!tagsOverflow) {
          const tv = elemTags.size === 0
            ? D.concrete('', 'string', loc)
            : (elemTags.size === 1
                ? D.concrete(elemTags.values().next().value, 'string', loc)
                : D.oneOf(Array.from(elemTags), 'string', loc));
          state = writeHeapMeta(state, bodyCellId, 'domParsedTags', tv);
        }
        if (!attrNamesOverflow) {
          const nv = attrNames.size === 0
            ? D.concrete('', 'string', loc)
            : (attrNames.size === 1
                ? D.concrete(attrNames.values().next().value, 'string', loc)
                : D.oneOf(Array.from(attrNames), 'string', loc));
          state = writeHeapMeta(state, bodyCellId, 'domParsedAttrNames', nv);
        }
        if (!attrValsOverflow) {
          const vv = attrVals.size === 0
            ? D.concrete('', 'string', loc)
            : (attrVals.size === 1
                ? D.concrete(attrVals.values().next().value, 'string', loc)
                : D.oneOf(Array.from(attrVals), 'string', loc));
          state = writeHeapMeta(state, bodyCellId, 'domParsedAttrVals', vv);
        }
        const dh = D.domHtmlFromValue(innerConcrete);
        if (dh) {
          state = writeHeapMeta(state, bodyCellId, 'domSubtreeHtml', makeDomSubtreeMetaVal(dh, loc));
        }
        return state;
      }
    }
    const argLabels = (htmlArg && htmlArg.labels && htmlArg.labels.size > 0) ? htmlArg.labels : D.EMPTY_LABELS;
    const argIds = (htmlArg && htmlArg.assumptionIds) ? htmlArg.assumptionIds : [];
    const opaqInner = D.opaque(argIds, 'String', loc, argLabels);
    if (existing) {
      let nextCell = existing;
      if (!nextCell.isSummary) {
        nextCell = Object.freeze(Object.assign({}, nextCell, { isSummary: true }));
      }
      if (nextCell.meta) {
        if (hasOwn(nextCell.meta, 'domParsedTags')) nextCell = D.cellDeleteMeta(nextCell, 'domParsedTags');
        if (hasOwn(nextCell.meta, 'domParsedAttrNames')) nextCell = D.cellDeleteMeta(nextCell, 'domParsedAttrNames');
        if (hasOwn(nextCell.meta, 'domParsedAttrVals')) nextCell = D.cellDeleteMeta(nextCell, 'domParsedAttrVals');
        if (hasOwn(nextCell.meta, 'domSubtreeHtml')) nextCell = D.cellDeleteMeta(nextCell, 'domSubtreeHtml');
      }
      state = replaceHeapCell(state, bodyCellId, nextCell, false);
      const prevIh = nextCell.fields && hasOwn(nextCell.fields, 'innerHTML') ? nextCell.fields.innerHTML : null;
      if (prevIh || argLabels.size > 0) {
        state = writeHeapField(state, bodyCellId, 'innerHTML', prevIh ? D.join(prevIh, opaqInner) : opaqInner, true);
      }
      return state;
    }
    if (argLabels.size > 0) {
      state = writeHeapField(state, bodyCellId, 'innerHTML', opaqInner, false);
    }
    if (htmlArg) {
      const dh = D.domHtmlFromValue(htmlArg);
      if (dh) state = writeHeapMeta(state, bodyCellId, 'domSubtreeHtml', makeDomSubtreeMetaVal(dh, loc));
    }
    return state;
  }

  function invalidateParsedDocCell(state, domCell, loc) {
    if (typeof domCell !== 'string' || !domCell.startsWith('celchild:celdoc:parsed-html:') || !state || !state.heap) {
      return state;
    }
    const baseCell = domCell.replace(/\.(?:dataset|style|classList|attributes)(?:\[\*\])?$/, '');
    const c = D.overlayGet(state.heap, baseCell);
    if (!c) return state;
    let nextCell = c;
    let changed = false;
    if (nextCell.meta) {
      if (hasOwn(nextCell.meta, 'domParsedTags')) { nextCell = D.cellDeleteMeta(nextCell, 'domParsedTags'); changed = true; }
      if (hasOwn(nextCell.meta, 'domParsedAttrNames')) { nextCell = D.cellDeleteMeta(nextCell, 'domParsedAttrNames'); changed = true; }
      if (hasOwn(nextCell.meta, 'domParsedAttrVals')) { nextCell = D.cellDeleteMeta(nextCell, 'domParsedAttrVals'); changed = true; }
      if (hasOwn(nextCell.meta, 'domSubtreeHtml')) { nextCell = D.cellDeleteMeta(nextCell, 'domSubtreeHtml'); changed = true; }
    }
    if (nextCell.fields && hasOwn(nextCell.fields, 'innerHTML')) {
      const prevIh = nextCell.fields.innerHTML;
      if (prevIh && prevIh.labels && prevIh.labels.size > 0) {
        if (prevIh.kind !== D.V.OPAQUE) {
          nextCell = D.cellDeleteMap(nextCell, 'fields', 'innerHTML');
          changed = true;
          state = replaceHeapCell(state, baseCell, nextCell, false);
          return writeHeapField(state, baseCell, 'innerHTML',
            D.opaque(prevIh.assumptionIds || [], 'String', loc, prevIh.labels), false);
        }
      } else {
        nextCell = D.cellDeleteMap(nextCell, 'fields', 'innerHTML');
        changed = true;
      }
    }
    if (changed) state = replaceHeapCell(state, baseCell, nextCell, false);
    return state;
  }

  function readTrackedDomSubtreeHtml(state, tv) {
    if (!tv || tv.kind !== D.V.OPAQUE) return null;
    if (tv.domCell) {
      if (isTrackedDomSubtreeCell(tv.domCell)) {
        const tc = D.overlayGetStruct(state.heap, tv.domCell);
        D.noteAuxMetaRead(state.heap, tv.domCell, D.AUX_META_DOM_SUBTREE);
        const sub = tc && tc.meta ? tc.meta.domSubtreeHtml : null;
        return (sub && sub.domHtml) ? sub.domHtml : null;
      }
      if (tv.domCell.startsWith('celchild:cel:')) {
        if (!tv.domHtml) return null;
        const rootId = tv.domCell.slice('celchild:'.length);
        if (!isTrackedDomSubtreeCell(rootId)) return null;
        const rtc = D.overlayGetStruct(state.heap, rootId);
        D.noteAuxMetaRead(state.heap, rootId, D.AUX_META_DOM_SUBTREE);
        if (rtc && rtc.meta && rtc.meta.domChildCleared) return null;
        const rsub = rtc && rtc.meta ? rtc.meta.domSubtreeHtml : null;
        if (!rsub || !rsub.domHtml) return null;
        return D.mergeDomHtml(tv.domHtml, rsub.domHtml);
      }
      if (tv.domCell.startsWith('celchild:celdoc:parsed-html:')) {
        const pc = D.overlayGetStruct(state.heap, tv.domCell);
        D.noteAuxMetaRead(state.heap, tv.domCell, D.AUX_META_DOM_SUBTREE);
        const psub = pc && pc.meta ? pc.meta.domSubtreeHtml : null;
        return (psub && psub.domHtml) ? psub.domHtml : null;
      }
      return null;
    }
    if (tv.domHtml) return tv.domHtml;
    if (tv.domSelfTag === '#text' || tv.domSelfTag === '#comment') return D.EMPTY_DOM_HTML;
    return null;
  }

  function isLiveEmptyDomCollection(state, v) {
    if (!v || v.kind !== D.V.OPAQUE) return false;
    if (v.domEmpty === true) return true;
    if ((v.typeName === 'NodeList' || v.typeName === 'HTMLCollection') &&
        typeof v.domCell === 'string' && v.domCell.startsWith('celchild:') &&
        state && state.heap) {
      let parentCid = v.domCell.slice('celchild:'.length);
      if (parentCid.endsWith('.childNodes')) parentCid = parentCid.slice(0, -'.childNodes'.length);
      else if (parentCid.endsWith('.children')) parentCid = parentCid.slice(0, -'.children'.length);
      if (isTrackedDomSubtreeCell(parentCid)) {
        D.noteAuxMetaRead(state.heap, parentCid, D.AUX_META_DOM_SUBTREE | D.AUX_META_IS_SUMMARY);
        const tc = D.overlayGetStruct(state.heap, parentCid);
        const dec = tc && !tc.isSummary && tc.meta &&
          !tc.meta.hasForeignChild && !tc.meta.domChildCleared
          ? tc.meta.domExactChildren : null;
        if (dec && dec.kind === D.V.CONCRETE && dec.value === '') {
          return true;
        }
      }
    }
    return false;
  }

  function domHtmlOfNodeValue(state, val) {
    if (!val || val.kind === D.V.BOTTOM) return D.EMPTY_DOM_HTML;
    const vars = D.disjunctVariants(val);
    let acc = D.EMPTY_DOM_HTML;
    for (let i = 0; i < vars.length; i++) {
      const v = vars[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined)) continue;
      if (v.kind !== D.V.OPAQUE) return null;
      let vDh = readTrackedDomSubtreeHtml(state, v);
      if (!vDh) return null;
      if (v.domCell && !v.domCell.startsWith('celchild:')) {
        if (v.domSelfTag) {
          const selfDh = D.domHtmlFromLiteralTag(v.domSelfTag);
          if (!selfDh) return null;
          vDh = D.mergeDomHtml(vDh, selfDh);
        } else if (v.typeName !== 'DocumentFragment' && v.typeName !== 'ShadowRoot' &&
                   v.typeName !== 'Text' && v.typeName !== 'Comment') {
          return null;
        }
      } else if (v.domSelfTag) {
        const selfDh = D.domHtmlFromLiteralTag(v.domSelfTag);
        if (!selfDh) return null;
        vDh = D.mergeDomHtml(vDh, selfDh);
      }
      if (!vDh) return null;
      acc = D.mergeDomHtml(acc, vDh);
      if (!acc) return null;
    }
    return acc;
  }

  const DOM_ATTRS_DIRTY_CELL = 'dom:__attrsDirty';

  function isDetachedCelCell(state, domCell) {
    if (typeof domCell !== 'string') return false;
    const baseCell = domCell.replace(/\.(?:dataset|style|classList|attributes)$/, '');
    if (baseCell.startsWith('cel:')) {
      const c = state && state.heap ? D.overlayGetStruct(state.heap, baseCell) : null;
      return !(c && c.meta && c.meta.attachedToDoc);
    }
    if (baseCell.startsWith('celchild:cel:')) {
      const selfC = state && state.heap ? D.overlayGetStruct(state.heap, baseCell) : null;
      if (selfC && selfC.meta && selfC.meta.attachedToDoc) return false;
      const rootId = baseCell.slice('celchild:'.length);
      const rc = state && state.heap ? D.overlayGetStruct(state.heap, rootId) : null;
      return !(rc && rc.meta && rc.meta.attachedToDoc);
    }
    if (baseCell === 'celchild:detached' || baseCell === 'celchild:clone' ||
        baseCell.startsWith('celchild:ext:') || baseCell.startsWith('celchild:celdoc:') ||
        baseCell.startsWith('celdoc:')) {
      const c = state && state.heap ? D.overlayGetStruct(state.heap, baseCell) : null;
      return !(c && c.meta && c.meta.attachedToDoc);
    }
    return false;
  }

  const DOM_DIRTY_TRUE = D.concrete(true, 'boolean');

  function isDomAttrDirtyKey(heap, key) {
    if (!heap) return false;
    const c = D.overlayGetField(heap, DOM_ATTRS_DIRTY_CELL, key);
    return !!(c && c.fields && c.fields[key]);
  }

  // Monotonic dirty-flag write on `DOM_ATTRS_DIRTY_CELL`. Calling
  // `writeHeapField` unconditionally (rather than gating on
  // `isDomAttrDirtyKey`) logs ZERO field reads into `_readLog` (preventing
  // spurious `heapCellDiff` summary misses when a helper writes a flag that
  // was `null` on Call #1 and `true` on Call #2), ALWAYS records the field
  // write into `_fieldWrites` (sound when replayed onto a clean caller heap),
  // and returns `state` identically via `cellWithMap`'s `prevVal === value`
  // fast path when the flag is already set.
  function setDomAttrDirtyKey(state, key) {
    return writeHeapField(state, DOM_ATTRS_DIRTY_CELL, key, DOM_DIRTY_TRUE);
  }

  function markDomDocDirty(state, includeNamed) {
    if (!state || !state.heap) return state;
    let cur = setDomAttrDirtyKey(state, 'doc:*');
    if (includeNamed !== false) {
      cur = setDomAttrDirtyKey(cur, 'named:*');
      cur = setDomAttrDirtyKey(cur, 'onAttr:*');
      cur = setDomAttrDirtyKey(cur, 'tag:*');
      cur = setDomAttrDirtyKey(cur, 'tagAttr:*');
    }
    return cur;
  }

  function mergeGlobalNamedKey(st, keyVal, ctx) {
    if (!keyVal || keyVal.kind === D.V.BOTTOM || isDomAttrDirtyKey(st.heap, 'named:*')) return st;
    const cell = D.overlayGetStruct(st.heap, DOM_ATTRS_DIRTY_CELL);
    const prevK = cell ? D.cellMeta(cell, 'namedKey') : null;
    const nextK = prevK ? D.join(prevK, keyVal, ctx ? ctx.typeDB : null) : keyVal;
    return writeHeapMeta(st, DOM_ATTRS_DIRTY_CELL, 'namedKey', nextK);
  }

  function flushCelNamedToGlobal(st, celCell, includeFormNamed, ctx) {
    if (!celCell || !celCell.meta || isDomAttrDirtyKey(st.heap, 'named:*')) return st;
    const m = celCell.meta;
    if (m.hasForeignChild || m.celDocNamedDirty || (includeFormNamed && m.celNamedDirty)) {
      return writeHeapField(st, DOM_ATTRS_DIRTY_CELL, 'named:*', D.concrete(true, 'boolean'));
    }
    if (m.celDocNamedKey) {
      st = mergeGlobalNamedKey(st, m.celDocNamedKey, ctx);
    }
    if (includeFormNamed && m.celNamedKey) {
      st = mergeGlobalNamedKey(st, m.celNamedKey, ctx);
    }
    return st;
  }

  function isNonFormDocRootParent(st, pv) {
    if (!pv || pv.kind !== D.V.OPAQUE || typeof pv.domCell !== 'string') return false;
    if (pv.domCell === 'dom:Document.documentElement' ||
        pv.domCell === 'dom:Document.head' ||
        pv.domCell === 'dom:Document.body') {
      return true;
    }
    if (pv.domCell.startsWith('cel:') && !isFormOrGenericContainerVariant(pv)) {
      const pc = D.overlayGetStruct(st.heap, pv.domCell);
      return !!(pc && pc.meta && pc.meta.attachedDirectToDocRoot && !pc.meta.mayBeInForm && !pc.meta.hasFormAttr);
    }
    return false;
  }

  const SIMPLE_ATTACHED_ATTR_PROPS = new Set([
    'name', 'title', 'lang', 'dir', 'hidden', 'tabIndex', 'type', 'value',
    'href', 'src', 'alt', 'rel', 'target', 'role', 'disabled', 'checked',
    'selected', 'readOnly', 'required', 'placeholder', 'action', 'method',
  ]);
  const NON_ATTR_ATTACHED_PROPS = new Set([
    'textContent', 'innerText', 'nodeValue', 'namespaceURI',
    'tagName', 'nodeName', 'localName',
  ]);

  // Synchronize WHATWG HTML §3.1.5 (`Document`) and §4.10.3 (`HTMLFormElement`)
  // named-property dirtiness when `childVal` is inserted into `parentVariant`.
  // `parentAttached` indicates whether `parentVariant` is attached to the live
  // document (false for unattached detached `cel:` parents).
  function attachDomSubtreeNamedEffects(state, parentVariant, childVal, parentAttached, loc, ctx) {
    if (!state || !state.heap || !childVal || childVal.kind === D.V.BOTTOM) return state;
    let st = state;
    const parentDc = parentVariant && parentVariant.kind === D.V.OPAQUE && typeof parentVariant.domCell === 'string'
      ? parentVariant.domCell : null;
    const parentIsExt = !!(parentDc && (
      parentDc.startsWith('cel:ext:') || parentDc.startsWith('celchild:cel:ext:') ||
      parentDc.startsWith('celdoc:') || parentDc.startsWith('celchild:celdoc:') ||
      parentDc === 'celchild:ext:detached' || parentDc === 'celchild:ext:clone'
    ));
    if (!parentAttached && !parentIsExt && !isDomAttrDirtyKey(st.heap, 'celAdoptedMain')) {
      const cVarsCheck = D.disjunctVariants(childVal);
      for (let ci = 0; ci < cVarsCheck.length; ci++) {
        const cv = cVarsCheck[ci];
        if (!cv || cv.kind === D.V.BOTTOM || isCharacterDataVariant(cv) ||
            (cv.kind === D.V.CONCRETE && (cv.value === null || cv.value === undefined))) {
          continue;
        }
        const cdc = cv.kind === D.V.OPAQUE && typeof cv.domCell === 'string' ? cv.domCell : null;
        const isExtChild = !!(cdc && (
          cdc.startsWith('cel:ext:') || cdc.startsWith('celchild:cel:ext:') ||
          cdc.startsWith('celdoc:') || cdc.startsWith('celchild:celdoc:') ||
          cdc === 'celchild:ext:detached' || cdc === 'celchild:ext:clone'
        ));
        const isTrackedMainDocChild = cv.kind === D.V.OPAQUE && !isExtChild && (
          cv.domMainDoc === true ||
          (cdc && (
            cdc === 'dom:Document.documentElement' || cdc === 'dom:Document.head' || cdc === 'dom:Document.body' ||
            cdc.startsWith('dom:getElementById(') || cdc.startsWith('dom:querySelector(') ||
            cdc.startsWith('dom:script(') || cdc.startsWith('dom:customElement(') ||
            cdc.startsWith('cel:') || cdc.startsWith('celchild:cel:') ||
            cdc === 'celchild:detached' || cdc === 'celchild:clone'
          ))
        );
        if (!isTrackedMainDocChild) {
          st = writeHeapField(st, DOM_ATTRS_DIRTY_CELL, 'celAdoptedMain', D.concrete(true, 'boolean'));
          break;
        }
      }
    }
    const underNonFormDocRoot = parentAttached && isNonFormDocRootParent(st, parentVariant);
    const parentMayBeForm = !underNonFormDocRoot &&
      (parentAttached || (parentVariant && isFormOrGenericContainerVariant(parentVariant)));
    if (!parentAttached && !parentMayBeForm) return st;

    const cwCouldTouchDomAttrs = (meta) => {
      if (!meta || !meta.computedWrite) return false;
      const ck = meta.computedWriteKey;
      if (!ck || ck.kind === D.V.BOTTOM) return true;
      const kvs = D.disjunctVariants(ck);
      for (let ki = 0; ki < kvs.length; ki++) {
        const kv = kvs[ki];
        if (!kv || kv.kind === D.V.BOTTOM) continue;
        if (kv.kind === D.V.OPAQUE && kv.freshExpando) continue;
        if (kv.kind === D.V.CONCRETE && typeof kv.value === 'symbol') continue;
        if (kv.kind === D.V.OPAQUE && kv.typeName === 'Symbol') continue;
        return true;
      }
      return false;
    };
    let needsNamedAll = false;
    const seen = new Set();
    const stack = [];
    const cVars = D.disjunctVariants(childVal);
    for (let i = 0; i < cVars.length; i++) {
      const cv = cVars[i];
      if (!cv || cv.kind === D.V.BOTTOM || isCharacterDataVariant(cv) ||
          (cv.kind === D.V.CONCRETE && (cv.value === null || cv.value === undefined))) {
        continue;
      }
      if (cv.kind === D.V.OPAQUE && typeof cv.domCell === 'string' && cv.domCell.startsWith('cel:')) {
        const cvMayBeForm = parentMayBeForm || isFormOrGenericContainerVariant(cv);
        stack.push({ cid: cv.domCell, mayBeForm: cvMayBeForm });
      } else if (cv.kind === D.V.OPAQUE && typeof cv.domCell === 'string' && cv.domCell.startsWith('celchild:cel:')) {
        const rootCid = cv.domCell.slice('celchild:'.length);
        const rootCell = D.overlayGet(st.heap, rootCid);
        const rm = rootCell && rootCell.meta;
        const canTrackChild = !!(rm && !rm.hasForeignChild && !rm.hasAdjHtml &&
          !rm.celNamedDirty && !rm.celDocNamedDirty &&
          !cwCouldTouchDomAttrs(rm) && !rm.any && !rm.opaqueSource && !rm.widened);
        if (!canTrackChild) needsNamedAll = true;
        stack.push({ cid: cv.domCell, mayBeForm: true, isWrapperChild: canTrackChild });
        stack.push({ cid: rootCid, mayBeForm: true });
      } else {
        needsNamedAll = true;
        if (cv.kind === D.V.OPAQUE && typeof cv.domCell === 'string' && cv.domCell.startsWith('celchild:')) {
          stack.push({ cid: cv.domCell, mayBeForm: true });
        }
      }
    }
    let preciseAttach = parentAttached && !needsNamedAll;
    const attachedTags = preciseAttach ? new Set() : null;
    const attachedAttrs = preciseAttach ? new Set() : null;
    const attachedOnAttrs = preciseAttach ? new Set() : null;
    const attachedClasses = preciseAttach ? new Set() : null;
    let attachedClassesAll = false;
    const attachedIdVals = preciseAttach ? [] : null;
    const addClassTokensFromVal = (cv) => {
      const toks = extractConcreteClassTokens(cv);
      if (toks === null) {
        attachedClassesAll = true;
      } else {
        for (const t of toks) attachedClasses.add(t);
      }
    };
    while (stack.length > 0) {
      const item = stack.pop();
      const cid = item.cid;
      if (seen.has(cid)) continue;
      seen.add(cid);
      const existing = D.overlayGet(st.heap, cid);
      const childMayBeForm = item.mayBeForm || !!(existing && existing.meta && (existing.meta.mayBeInForm || existing.meta.hasFormAttr));
      D.noteAuxMetaRead(st.heap, cid, D.AUX_META_DOM_SUBTREE);
      const kids = existing && existing.meta ? existing.meta.domSubtreeChildren : null;
      const kidList = extractCellIdList(kids);
      if (preciseAttach) {
        const m = existing && existing.meta;
        const tagMeta = m && m.domExactTag;
        const subDh = m && m.domSubtreeHtml && m.domSubtreeHtml.domHtml;
        const isFragCell = cid.startsWith('cel:frag:');
        if (item.isWrapperChild && cid.startsWith('celchild:cel:')) {
          if (existing && (D.overlayGetStruct(st.heap, cid + '.dataset') ||
              D.overlayGetStruct(st.heap, cid + '.attributes') ||
              (m && (m.hasForeignChild || m.hasAdjHtml || cwCouldTouchDomAttrs(m) || m.any || m.opaqueSource || m.widened)))) {
            preciseAttach = false;
          } else {
            if (D.overlayGetStruct(st.heap, cid + '.style')) attachedAttrs.add('style');
            if (D.overlayGetStruct(st.heap, cid + '.classList')) {
              attachedAttrs.add('class');
              attachedClassesAll = true;
            }
            if (m && m.celClassAll) {
              attachedAttrs.add('class');
              attachedClassesAll = true;
            } else if (m && m.celClassVals) {
              attachedAttrs.add('class');
              addClassTokensFromVal(m.celClassVals);
            }
            if (existing && existing.fields) {
              const wfKeys = Object.keys(existing.fields);
              for (let fi = 0; fi < wfKeys.length; fi++) {
                const fk = wfKeys[fi];
                const fv = existing.fields[fk];
                if (fk === 'innerHTML' || fk === 'outerHTML') {
                  const effW = analyzeInsertedHtmlDomEffects(fv, ctx ? ctx.typeDB : null);
                  if (!effW || effW.namedAll) {
                    if (effW && effW.namedAll) needsNamedAll = true;
                    preciseAttach = false;
                    break;
                  }
                  for (const t of effW.tags) attachedTags.add(t);
                  for (const a of effW.attrs) attachedAttrs.add(a);
                  for (const oa of effW.onAttrs) attachedOnAttrs.add(oa);
                  if (effW.classesAll) attachedClassesAll = true;
                  else for (const cls of effW.classes) attachedClasses.add(cls);
                  if (effW.attrs.has('id')) {
                    for (const ns of effW.namedExact) attachedIdVals.push(D.concrete(ns, 'string'));
                    for (const np of effW.namedPrefixes) attachedIdVals.push(D.strPattern({ prefix: np, suffix: '' }));
                  }
                } else if (fk.startsWith('attr:')) {
                  const an = fk.slice(5).toLowerCase();
                  attachedAttrs.add(an);
                  if (an === 'class') addClassTokensFromVal(fv);
                  if (an.startsWith('on')) attachedOnAttrs.add(an);
                  if (an === 'id') attachedIdVals.push(fv);
                } else if (fk === 'className') {
                  attachedAttrs.add('class');
                  addClassTokensFromVal(fv);
                } else if (fk === 'htmlFor') {
                  attachedAttrs.add('for');
                } else if (fk === 'id') {
                  attachedAttrs.add('id');
                  attachedIdVals.push(fv);
                } else if (SIMPLE_ATTACHED_ATTR_PROPS.has(fk)) {
                  attachedAttrs.add(fk.toLowerCase());
                } else if (!NON_ATTR_ATTACHED_PROPS.has(fk)) {
                  preciseAttach = false;
                  break;
                }
              }
            }
          }
        } else if (!cid.startsWith('cel:') || !m ||
            (!isFragCell && !(tagMeta && tagMeta.kind === D.V.CONCRETE && typeof tagMeta.value === 'string')) ||
            (!isFragCell && tagMeta.value.toLowerCase() === 'script') ||
            !subDh ||
            (kids && kids.kind !== D.V.BOTTOM && !kidList) ||
            m.hasForeignChild || m.hasAdjHtml || cwCouldTouchDomAttrs(m) || m.any || m.opaqueSource || m.widened) {
          preciseAttach = false;
        } else {
          if (!isFragCell) attachedTags.add(tagMeta.value.toLowerCase());
          if (D.overlayGetStruct(st.heap, cid + '.style')) attachedAttrs.add('style');
          if (D.overlayGetStruct(st.heap, cid + '.classList')) {
            attachedAttrs.add('class');
            attachedClassesAll = true;
          }
          if (m.celClassAll) {
            attachedAttrs.add('class');
            attachedClassesAll = true;
          } else if (m.celClassVals) {
            attachedAttrs.add('class');
            addClassTokensFromVal(m.celClassVals);
          }
          if (D.overlayGetStruct(st.heap, cid + '.dataset') ||
              D.overlayGetStruct(st.heap, cid + '.attributes')) {
            preciseAttach = false;
          }
          let analyzedInnerHtml = false;
          if (preciseAttach && existing.fields) {
            const fKeys = Object.keys(existing.fields);
            for (let fi = 0; fi < fKeys.length; fi++) {
              const fk = fKeys[fi];
              const fv = existing.fields[fk];
              if (fk === 'innerHTML' || fk === 'outerHTML') {
                if (fv && fv.kind === D.V.CONCRETE && fv.value === '') {
                  continue;
                }
                const eff = analyzeInsertedHtmlDomEffects(fv, ctx ? ctx.typeDB : null);
                if (!eff || eff.namedAll) {
                  if (eff && eff.namedAll) needsNamedAll = true;
                  preciseAttach = false;
                  break;
                }
                analyzedInnerHtml = true;
                for (const t of eff.tags) attachedTags.add(t);
                for (const a of eff.attrs) attachedAttrs.add(a);
                for (const oa of eff.onAttrs) attachedOnAttrs.add(oa);
                if (eff.classesAll) attachedClassesAll = true;
                else for (const cls of eff.classes) attachedClasses.add(cls);
                if (eff.attrs.has('id')) {
                  for (const ns of eff.namedExact) attachedIdVals.push(D.concrete(ns, 'string'));
                  for (const np of eff.namedPrefixes) attachedIdVals.push(D.strPattern({ prefix: np, suffix: '' }));
                }
              } else if (fk.startsWith('attr:')) {
                const an = fk.slice(5).toLowerCase();
                attachedAttrs.add(an);
                if (an === 'class') addClassTokensFromVal(fv);
                if (an.startsWith('on')) attachedOnAttrs.add(an);
                if (an === 'id') attachedIdVals.push(fv);
              } else if (fk === 'className') {
                attachedAttrs.add('class');
                addClassTokensFromVal(fv);
              } else if (fk === 'htmlFor') {
                attachedAttrs.add('for');
              } else if (fk === 'id') {
                attachedAttrs.add('id');
                attachedIdVals.push(fv);
              } else if (SIMPLE_ATTACHED_ATTR_PROPS.has(fk)) {
                attachedAttrs.add(fk.toLowerCase());
              } else if (!NON_ATTR_ATTACHED_PROPS.has(fk)) {
                preciseAttach = false;
                break;
              }
            }
          }
          if (preciseAttach && subDh.tags && subDh.tags.size > 0 &&
              !analyzedInnerHtml && !(kidList && kidList.length > 0)) {
            preciseAttach = false;
          }
        }
      }
      const isFragCid = cid.startsWith('cel:frag:');
      if (parentAttached) {
        flushDetachedAnchorFlows(ctx, cid);
        if (!isFragCid && !(existing && existing.meta && existing.meta.attachedToDoc)) {
          st = writeHeapMeta(st, cid, 'attachedToDoc', D.concrete(true, 'boolean', loc));
        }
      }
      if (!isFragCid) {
        if (underNonFormDocRoot && !childMayBeForm) {
          if (!(existing && existing.meta && existing.meta.attachedDirectToDocRoot)) {
            st = writeHeapMeta(st, cid, 'attachedDirectToDocRoot', D.concrete(true, 'boolean', loc));
          }
        } else if (childMayBeForm) {
          if (!(existing && existing.meta && existing.meta.mayBeInForm)) {
            st = writeHeapMeta(st, cid, 'mayBeInForm', D.concrete(true, 'boolean', loc));
          }
        }
      }
      if (existing) {
        st = flushCelNamedToGlobal(st, existing, childMayBeForm, ctx);
      }
      if (cid.startsWith('cel:')) {
        const wCid = 'celchild:' + cid;
        if (!seen.has(wCid) && (
            (isFragCid && parentAttached) ||
            D.overlayGetStruct(st.heap, wCid) ||
            D.overlayGetStruct(st.heap, wCid + '.style') ||
            D.overlayGetStruct(st.heap, wCid + '.classList') ||
            D.overlayGetStruct(st.heap, wCid + '.dataset') ||
            D.overlayGetStruct(st.heap, wCid + '.attributes'))) {
          stack.push({ cid: wCid, mayBeForm: childMayBeForm, isWrapperChild: true });
        }
      }
      if (kidList && kidList.length > 0) {
        for (let ki = 0; ki < kidList.length; ki++) {
          const kidId = kidList[ki];
          if (typeof kidId === 'string' && !seen.has(kidId)) {
            stack.push({ cid: kidId, mayBeForm: childMayBeForm });
          }
        }
      }
    }
    if (parentAttached) {
      if (preciseAttach && attachedIdVals.length > 0) {
        const attrsMap = ctx && ctx.htmlDomIndex && ctx.htmlDomIndex.attrsById;
        if (attrsMap && attrsMap.size > 0) {
          for (let ii = 0; ii < attachedIdVals.length; ii++) {
            const pat = attachedIdVals[ii] ? strPatternOfKey(attachedIdVals[ii]) : null;
            if (!pat) {
              preciseAttach = false;
              break;
            }
            for (const sid of attrsMap.keys()) {
              if (strPatternMatches(pat, sid)) {
                st = writeHeapField(st, DOM_ATTRS_DIRTY_CELL, 'id:' + sid, D.concrete(true, 'boolean'));
                st = writeHeapField(st, DOM_ATTRS_DIRTY_CELL, 'id:*:' + sid, D.concrete(true, 'boolean'));
              }
            }
          }
        }
      }
      if (preciseAttach) {
        for (const tn of attachedTags) {
          st = setDomAttrDirtyKey(st, 'tag:' + tn);
        }
        for (const an of attachedAttrs) {
          st = setDomAttrDirtyKey(st, 'docAttr:' + an);
          st = setDomAttrDirtyKey(st, 'tagAttr:' + an);
        }
        if (attachedClassesAll) {
          st = setDomAttrDirtyKey(st, 'docClass:*');
        } else {
          for (const cls of attachedClasses) {
            st = setDomAttrDirtyKey(st, 'docClass:' + cls);
          }
        }
        for (const oa of attachedOnAttrs) {
          st = setDomAttrDirtyKey(st, 'onAttr:' + oa);
        }
      } else {
        st = markDomDocDirty(st, needsNamedAll);
      }
    } else if (needsNamedAll) {
      st = setDomAttrDirtyKey(st, 'named:*');
    }
    return st;
  }

  function extractConcreteClassTokens(val) {
    const dt = D.domTokensFromValue(val, 'string');
    return dt ? dt.tokens : null;
  }

  function camelToKebabAttr(prop) {
    return 'data-' + prop.replace(/[A-Z]/g, ch => '-' + ch.toLowerCase()).toLowerCase();
  }

  function typeDbHasNonClassDomTokenList(ctx) {
    const db = ctx && ctx.typeDB;
    if (!db || !db.types) return true;
    if (ctx.caches && ctx.caches.typeDbHasNonClassDomTokenList !== undefined) {
      return ctx.caches.typeDbHasNonClassDomTokenList;
    }
    let found = false;
    for (const tn in db.types) {
      const td = db.types[tn];
      if (!td || !td.props) continue;
      for (const pn in td.props) {
        if (pn === 'classList') continue;
        const pd = td.props[pn];
        if (pd && pd.readType === 'DOMTokenList') { found = true; break; }
      }
      if (found) break;
    }
    if (ctx.caches) ctx.caches.typeDbHasNonClassDomTokenList = found;
    return found;
  }

  function docAttrKeyForWrite(variant, attrOrPropName, ctx) {
    if (variant && variant.typeName === 'CSSStyleDeclaration') return 'docAttr:style';
    if (variant && variant.typeName === 'DOMTokenList') {
      if (variant.domCell && variant.domCell.endsWith('.classList')) return 'docAttr:class';
      return !typeDbHasNonClassDomTokenList(ctx) ? 'docAttr:class' : 'doc:*';
    }
    if (variant && (variant.typeName === 'NamedNodeMap' || variant.typeName === 'Attr')) return 'doc:*';
    if (typeof attrOrPropName !== 'string' || attrOrPropName.length === 0) return 'doc:*';
    if (variant && variant.typeName === 'DOMStringMap') {
      return 'docAttr:' + camelToKebabAttr(attrOrPropName);
    }
    const lower = attrOrPropName.toLowerCase();
    if (lower === 'innerhtml' || lower === 'outerhtml' || lower === 'insertadjacenthtml' ||
        lower === 'sethtmlunsafe') {
      return 'doc:*';
    }
    if (lower === 'classname') return 'docAttr:class';
    if (lower === 'htmlfor') return 'docAttr:for';
    return 'docAttr:' + lower;
  }

  function staticDomAttrsForId(ctx, state, id) {
    if (!id || !ctx || ctx.closedWorld === false) return null;
    const domIdx = ctx.htmlDomIndex;
    if (!domIdx || !domIdx.isHtmlDocument || domIdx.hasUnloadedExternalScripts || !domIdx.attrsById) {
      return null;
    }
    const attrs = domIdx.attrsById.get(id);
    if (!attrs) return null;
    if (state && state.heap &&
        (isDomAttrDirtyKey(state.heap, '*') ||
         isDomAttrDirtyKey(state.heap, 'anyElAttrList') ||
         isDomAttrDirtyKey(state.heap, 'id:' + id))) {
      return null;
    }
    return attrs;
  }

  function staticDomAttrForId(ctx, state, id, attrName, loc) {
    if (!id || typeof attrName !== 'string' || !ctx || ctx.closedWorld === false) return null;
    const domIdx = ctx.htmlDomIndex;
    if (!domIdx || !domIdx.isHtmlDocument || domIdx.hasUnloadedExternalScripts || !domIdx.attrsById) {
      return null;
    }
    const attrs = domIdx.attrsById.get(id);
    if (!attrs) return null;
    const lower = attrName.toLowerCase();
    if (state && state.heap && (
      isDomAttrDirtyKey(state.heap, '*') ||
      isDomAttrDirtyKey(state.heap, 'anyIdAttr:' + lower) ||
      isDomAttrDirtyKey(state.heap, 'id:*:' + id) ||
      isDomAttrDirtyKey(state.heap, 'idAttr:' + id + ':' + lower)
    )) {
      return null;
    }
    for (let i = 0; i < attrs.length; i++) {
      if (attrs[i] && attrs[i].name === lower) {
        return D.concrete(attrs[i].value, 'string', loc);
      }
    }
    return D.concrete(null, 'null', loc);
  }

  function staticDomAttrForTag(ctx, state, tagLower, attrName, loc, missingVal) {
    if (!tagLower || typeof attrName !== 'string' || !ctx || ctx.closedWorld === false) return null;
    const domIdx = ctx.htmlDomIndex;
    if (!domIdx || !domIdx.isHtmlDocument || domIdx.hasUnloadedExternalScripts || !domIdx.attrsByTag) {
      return null;
    }
    const entry = domIdx.attrsByTag.get(tagLower);
    if (!entry || entry.count <= 0) return null;
    const lower = attrName.toLowerCase();
    if (state && state.heap && (
      isDomAttrDirtyKey(state.heap, 'tagAttr:*') ||
      isDomAttrDirtyKey(state.heap, 'tagAttr:' + lower) ||
      isDomAttrDirtyKey(state.heap, 'tag:*') ||
      isDomAttrDirtyKey(state.heap, 'tag:' + tagLower)
    )) {
      return null;
    }
    const absent = missingVal !== undefined ? missingVal : D.concrete(null, 'null', loc);
    const ae = entry.attrs.get(lower);
    if (!ae) return absent;
    let acc = null;
    for (const val of ae.values) {
      const cv = D.concrete(val, 'string', loc);
      acc = acc ? D.join(acc, cv, ctx.typeDB) : cv;
    }
    if (!acc) return absent;
    if (ae.presentCount < entry.count) {
      acc = D.join(acc, absent, ctx.typeDB);
    }
    return acc;
  }

  function staticDomAttrsForScript(ctx, state, scriptKey) {
    if (!scriptKey || !ctx || ctx.closedWorld === false) return null;
    const domIdx = ctx.htmlDomIndex;
    if (!domIdx || !domIdx.isHtmlDocument || domIdx.hasUnloadedExternalScripts || !domIdx.scriptAttrsByKey) {
      return null;
    }
    const meta = domIdx.scriptAttrsByKey.get(scriptKey);
    if (!meta || !meta.attrs) return null;
    if (state && state.heap && (
      isDomAttrDirtyKey(state.heap, '*') ||
      isDomAttrDirtyKey(state.heap, 'anyElAttrList') ||
      isDomAttrDirtyKey(state.heap, 'script:' + scriptKey) ||
      isDomAttrDirtyKey(state.heap, 'tag:*') ||
      isDomAttrDirtyKey(state.heap, 'tag:script') ||
      isDomAttrDirtyKey(state.heap, 'tagAttr:*')
    )) {
      return null;
    }
    return meta.attrs;
  }

  function staticDomAttrForScript(ctx, state, scriptKey, attrName, loc) {
    if (!scriptKey || typeof attrName !== 'string' || !ctx || ctx.closedWorld === false) return null;
    const domIdx = ctx.htmlDomIndex;
    if (!domIdx || !domIdx.isHtmlDocument || domIdx.hasUnloadedExternalScripts || !domIdx.scriptAttrsByKey) {
      return null;
    }
    const meta = domIdx.scriptAttrsByKey.get(scriptKey);
    if (!meta || !meta.attrs) return null;
    const lower = attrName.toLowerCase();
    if (state && state.heap && (
      isDomAttrDirtyKey(state.heap, '*') ||
      isDomAttrDirtyKey(state.heap, 'script:*:' + scriptKey) ||
      isDomAttrDirtyKey(state.heap, 'scriptAttr:' + scriptKey + ':' + lower) ||
      isDomAttrDirtyKey(state.heap, 'tag:*') ||
      isDomAttrDirtyKey(state.heap, 'tag:script') ||
      isDomAttrDirtyKey(state.heap, 'tagAttr:*') ||
      isDomAttrDirtyKey(state.heap, 'tagAttr:' + lower)
    )) {
      return null;
    }
    for (let i = 0; i < meta.attrs.length; i++) {
      if (meta.attrs[i] && meta.attrs[i].name === lower) {
        return D.concrete(meta.attrs[i].value, 'string', loc);
      }
    }
    return D.concrete(null, 'null', loc);
  }

  function staticDomAttrsForDomCell(ctx, state, domCell) {
    if (typeof domCell !== 'string') return null;
    const idMatch = /^dom:getElementById\(([^()]+)\)$/.exec(domCell);
    if (idMatch) return staticDomAttrsForId(ctx, state, idMatch[1]);
    if (domCell.startsWith('dom:script(') && domCell.endsWith(')')) {
      return staticDomAttrsForScript(ctx, state, domCell.slice('dom:script('.length, -1));
    }
    return null;
  }

  function staticDomAttrForCell(ctx, state, baseCell, attrName, loc, missingVal) {
    if (typeof baseCell !== 'string' || !attrName) return null;
    const idMatch = /^dom:getElementById\(([^()]+)\)$/.exec(baseCell);
    if (idMatch) {
      const v = staticDomAttrForId(ctx, state, idMatch[1], attrName, loc);
      if (v && missingVal !== undefined && v.kind === D.V.CONCRETE && v.value === null) {
        return missingVal;
      }
      return v;
    }
    if (baseCell.startsWith('dom:script(') && baseCell.endsWith(')')) {
      const v = staticDomAttrForScript(ctx, state, baseCell.slice('dom:script('.length, -1), attrName, loc);
      if (v && missingVal !== undefined && v.kind === D.V.CONCRETE && v.value === null) {
        return missingVal;
      }
      return v;
    }
    const ceMatch = /^dom:customElement\(([^()]+)\)$/.exec(baseCell);
    if (ceMatch) {
      return staticDomAttrForTag(ctx, state, ceMatch[1], attrName, loc, missingVal);
    }
    if (baseCell === 'dom:Document.documentElement') {
      return staticDomAttrForTag(ctx, state, 'html', attrName, loc, missingVal);
    }
    if (baseCell === 'dom:Document.head') {
      return staticDomAttrForTag(ctx, state, 'head', attrName, loc, missingVal);
    }
    if (baseCell === 'dom:Document.body' &&
        ctx && ctx.htmlDomIndex && !ctx.htmlDomIndex.hasFrameset) {
      return staticDomAttrForTag(ctx, state, 'body', attrName, loc, missingVal);
    }
    return null;
  }

  // HTML Living Standard §2.6.1 reflected IDL attributes for static unmutated
  // HTML elements. URL-reflecting properties resolve against `<base href>` /
  // `ctx.contextUrl` via catch-free `URL.canParse`; plain string-reflecting
  // properties return the content attribute string (or `""` when absent).
  // Live user-mutable / taint-source properties (`value`, `innerHTML`, etc.)
  // are intentionally excluded.
  const STATIC_URL_REFLECT_PROPS = Object.freeze({
    src: Object.freeze({
      attr: 'src',
      types: Object.freeze([
        'HTMLScriptElement', 'HTMLImageElement', 'HTMLIFrameElement',
        'HTMLMediaElement', 'HTMLAudioElement', 'HTMLVideoElement',
        'HTMLSourceElement', 'HTMLTrackElement', 'HTMLEmbedElement', 'HTMLInputElement',
      ]),
    }),
    href: Object.freeze({
      attr: 'href',
      types: Object.freeze(['HTMLAnchorElement', 'HTMLAreaElement', 'HTMLLinkElement']),
    }),
    poster: Object.freeze({
      attr: 'poster',
      types: Object.freeze(['HTMLVideoElement']),
    }),
    data: Object.freeze({
      attr: 'data',
      types: Object.freeze(['HTMLObjectElement']),
    }),
  });
  const STATIC_STR_REFLECT_COMMON = Object.freeze({
    id: 'id',
    className: 'class',
    title: 'title',
    lang: 'lang',
    dir: 'dir',
    slot: 'slot',
  });
  const STATIC_STR_REFLECT_BY_TYPE = Object.freeze({
    HTMLScriptElement: Object.freeze({ type: 'type', integrity: 'integrity', referrerPolicy: 'referrerpolicy' }),
    HTMLMetaElement: Object.freeze({ name: 'name', content: 'content', httpEquiv: 'http-equiv' }),
    HTMLLinkElement: Object.freeze({ rel: 'rel', as: 'as', type: 'type', media: 'media', integrity: 'integrity' }),
    HTMLAnchorElement: Object.freeze({ target: 'target', rel: 'rel', download: 'download', type: 'type', ping: 'ping' }),
    HTMLAreaElement: Object.freeze({ target: 'target', rel: 'rel', download: 'download', type: 'type', ping: 'ping' }),
    HTMLFormElement: Object.freeze({ name: 'name', target: 'target' }),
    HTMLButtonElement: Object.freeze({ name: 'name' }),
    HTMLInputElement: Object.freeze({ name: 'name', placeholder: 'placeholder' }),
    HTMLSelectElement: Object.freeze({ name: 'name' }),
    HTMLTextAreaElement: Object.freeze({ name: 'name', placeholder: 'placeholder' }),
    HTMLImageElement: Object.freeze({ alt: 'alt', sizes: 'sizes', srcset: 'srcset' }),
    HTMLIFrameElement: Object.freeze({ name: 'name', title: 'title', allow: 'allow' }),
  });

  function effectiveDocumentBaseUrl(ctx) {
    if (typeof URL === 'undefined' || typeof URL.canParse !== 'function') return null;
    const ctxUrl = (ctx && typeof ctx.contextUrl === 'string' && ctx.contextUrl) ? ctx.contextUrl : null;
    const baseHref = (ctx && ctx.htmlDomIndex && typeof ctx.htmlDomIndex.baseHref === 'string' && ctx.htmlDomIndex.baseHref)
      ? ctx.htmlDomIndex.baseHref
      : null;
    if (baseHref) {
      if (ctxUrl && URL.canParse(baseHref, ctxUrl)) return new URL(baseHref, ctxUrl).href;
      if (URL.canParse(baseHref)) return new URL(baseHref).href;
      return null;
    }
    if (ctxUrl && URL.canParse(ctxUrl)) return new URL(ctxUrl).href;
    return null;
  }

  function resolveReflectedUrlAttr(rawVal, baseUrl) {
    if (typeof URL === 'undefined' || typeof URL.canParse !== 'function') return null;
    const trimmed = String(rawVal).trim();
    if (baseUrl) {
      return URL.canParse(trimmed, baseUrl) ? new URL(trimmed, baseUrl).href : null;
    }
    if (!trimmed) return null;
    return URL.canParse(trimmed) ? new URL(trimmed).href : null;
  }

  function closedWorldDomClassTokens(ctx, state, obj, domCellOpt, isExplicitLiveOpt) {
    if (!ctx || ctx.closedWorld === false || !state || !state.heap || !obj) return null;
    const domIdx = ctx.htmlDomIndex;
    if (!domIdx || !domIdx.isHtmlDocument || domIdx.hasUnloadedExternalScripts || !domIdx.allClassNamesLower) {
      return null;
    }
    const domCell = domCellOpt !== undefined ? domCellOpt : cellDomCellId(state, obj);
    const isExtCell = typeof domCell === 'string' && (
      domCell.startsWith('cel:ext:') || domCell.startsWith('celchild:cel:ext:') ||
      domCell.startsWith('celdoc:') || domCell.startsWith('celchild:celdoc:')
    );
    if (isExtCell) return null;
    const isExplicitLiveCell = isExplicitLiveOpt !== undefined ? isExplicitLiveOpt : (
      typeof domCell === 'string' && (
        domCell === 'dom:Document.documentElement' ||
        domCell === 'dom:Document.head' ||
        domCell === 'dom:Document.body' ||
        domCell.startsWith('dom:getElementById(') ||
        domCell.startsWith('dom:querySelector(') ||
        domCell.startsWith('dom:script(') ||
        domCell.startsWith('dom:customElement(') ||
        ((domCell.startsWith('cel:') || domCell.startsWith('celchild:')) &&
          !isDetachedCelCell(state, domCell))
      )
    );
    const isMainDocEl = isExplicitLiveCell || obj.domMainDoc === true ||
      (typeof domCell === 'string' && (domCell.startsWith('cel:') || domCell.startsWith('celchild:')));
    if (!isMainDocEl) return null;
    if (isDomAttrDirtyKey(state.heap, '*') ||
        isDomAttrDirtyKey(state.heap, 'doc:*') ||
        isDomAttrDirtyKey(state.heap, 'docClass:*') ||
        isDomAttrDirtyKey(state.heap, 'extDocAdopted') ||
        isDomAttrDirtyKey(state.heap, 'celAdoptedMain')) {
      return null;
    }
    if (!isExplicitLiveCell && (
        isDomAttrDirtyKey(state.heap, 'anyAttr:*') ||
        isDomAttrDirtyKey(state.heap, 'anyClass:*'))) {
      return null;
    }
    const toks = new Set(domIdx.allClassNamesLower);
    const dirtyCell = D.overlayGet(state.heap, DOM_ATTRS_DIRTY_CELL);
    if (dirtyCell && dirtyCell.fields) {
      for (const k in dirtyCell.fields) {
        if (!dirtyCell.fields[k]) continue;
        if (k.startsWith('docClass:') && k !== 'docClass:*') {
          const t = k.slice('docClass:'.length);
          if (t) toks.add(t);
        } else if (!isExplicitLiveCell && k.startsWith('anyClass:') && k !== 'anyClass:*') {
          const t = k.slice('anyClass:'.length);
          if (t) toks.add(t);
        }
      }
    }
    return D.makeDomTokensFromSet(toks);
  }

  function staticDomReflectedProp(ctx, state, obj, propName, loc) {
    if (!obj || (!obj.domCell && obj.domMainDoc !== true) || !obj.typeName || typeof propName !== 'string') return null;
    if (propName === 'src' && obj.typeName === 'HTMLScriptElement' &&
        typeof obj.domCell === 'string' && obj.domCell.startsWith('dom:currentScript:')) {
      const curFile = obj.domCell.slice('dom:currentScript:'.length);
      const resolved = resolveReflectedUrlAttr(curFile, effectiveDocumentBaseUrl(ctx));
      if (resolved !== null) return D.concrete(resolved, 'string', loc);
      return null;
    }
    const db = ctx ? ctx.typeDB : null;
    let isUrl = false;
    let attrName = null;
    if (hasOwn(STATIC_URL_REFLECT_PROPS, propName)) {
      const spec = STATIC_URL_REFLECT_PROPS[propName];
      for (let i = 0; i < spec.types.length; i++) {
        if (obj.typeName === spec.types[i] || (db && D.typeChainIncludes(db, obj.typeName, spec.types[i]))) {
          isUrl = true;
          attrName = spec.attr;
          break;
        }
      }
    }
    if (!attrName && hasOwn(STATIC_STR_REFLECT_COMMON, propName)) {
      if (propName === 'className' &&
          (obj.typeName === 'SVGElement' || (db && D.typeChainIncludes(db, obj.typeName, 'SVGElement')))) {
        return null;
      }
      if (obj.typeName === 'Element' || obj.typeName === 'HTMLElement' ||
          (db && D.typeChainIncludes(db, obj.typeName, 'Element'))) {
        attrName = STATIC_STR_REFLECT_COMMON[propName];
      }
    }
    if (!attrName && hasOwn(STATIC_STR_REFLECT_BY_TYPE, obj.typeName) &&
        hasOwn(STATIC_STR_REFLECT_BY_TYPE[obj.typeName], propName)) {
      attrName = STATIC_STR_REFLECT_BY_TYPE[obj.typeName][propName];
    }
    if (!attrName) return null;
    let staticVal = obj.domCell ? staticDomAttrForCell(ctx, state, obj.domCell, attrName, loc) : null;
    if (!staticVal && !isUrl && obj.domMainDoc === true && !obj.domCell) {
      const fb = domAttrFallbackRead(ctx, state, obj, attrName, loc);
      if (fb && fb.kind === D.V.CONCRETE && fb.value === null) {
        return D.concrete('', 'string', loc);
      }
      if (fb) {
        const fbVars = D.disjunctVariants(fb);
        const allFiniteStrOrNull = fbVars.length > 0 && fbVars.every(v =>
          (v.kind === D.V.CONCRETE && (v.value === null || typeof v.value === 'string')) ||
          (v.kind === D.V.ONE_OF && v.typeName === 'string' && Array.isArray(v.values) && v.values.length > 0));
        if (allFiniteStrOrNull) {
          staticVal = fb;
        } else if (propName === 'className') {
          const dt = closedWorldDomClassTokens(ctx, state, obj, null, false);
          if (dt) {
            return Object.freeze(Object.assign({}, D.opaque([], 'String', loc), { domTokens: dt }));
          }
        }
      }
      if (!staticVal) return null;
    }
    if (!staticVal || staticVal.kind === D.V.BOTTOM) {
      if (propName === 'className') {
        const dt = closedWorldDomClassTokens(ctx, state, obj);
        if (dt) {
          return Object.freeze(Object.assign({}, D.opaque([], 'String', loc), { domTokens: dt }));
        }
      }
      return null;
    }
    const baseUrl = isUrl ? effectiveDocumentBaseUrl(ctx) : null;
    const mapOne = (val) => {
      if (val === null || val === undefined) return '';
      if (typeof val !== 'string') return null;
      return isUrl ? resolveReflectedUrlAttr(val, baseUrl) : val;
    };
    const out = [];
    const vs = D.disjunctVariants(staticVal);
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      if (v.kind === D.V.CONCRETE) {
        const mapped = mapOne(v.value);
        if (mapped === null) return null;
        out.push(D.concrete(mapped, 'string', loc));
      } else if (v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.length > 0) {
        for (let j = 0; j < v.values.length; j++) {
          const mapped = mapOne(v.values[j]);
          if (mapped === null) return null;
          out.push(D.concrete(mapped, 'string', loc));
        }
      } else {
        return null;
      }
    }
    if (out.length === 0) return null;
    return out.length === 1 ? out[0] : D.joinMany(out, db);
  }

  function isStaticDocQueryEmpty(ctx, state, thisValue, requiredBranchesList) {
    if (!ctx || ctx.closedWorld === false || !state || !state.heap) return false;
    const domIdx = ctx.htmlDomIndex;
    if (!domIdx || !domIdx.isHtmlDocument || domIdx.hasUnloadedExternalScripts || !domIdx.allAttrNames) {
      return false;
    }
    if (!Array.isArray(requiredBranchesList) || requiredBranchesList.length === 0) return false;
    if (!thisValue || thisValue.kind === D.V.BOTTOM) return false;
    // Receiver MUST provably belong to the main HTML document (never an
    // off-document `celdoc:` from DOMParser/createHTMLDocument, a detached
    // `cel:`/`celchild:`/DocumentFragment/ShadowRoot, or an untracked node).
    let sawNonNull = false;
    let usedMainDocFlag = false;
    const rVars = D.disjunctVariants(thisValue);
    for (let i = 0; i < rVars.length; i++) {
      const rv = rVars[i];
      if (!rv || rv.kind === D.V.BOTTOM ||
          (rv.kind === D.V.CONCRETE && (rv.value === null || rv.value === undefined))) {
        continue;
      }
      sawNonNull = true;
      if (rv.kind !== D.V.OPAQUE) return false;
      if (typeof rv.domCell === 'string') {
        const dc = rv.domCell;
        if (dc !== 'dom:global:document' &&
            !/^dom:Document\.(?:documentElement|head|body)$/.test(dc) &&
            !/^dom:getElementById\([^()]+\)$/.test(dc)) {
          return false;
        }
      } else if (rv.domMainDoc === true) {
        usedMainDocFlag = true;
      } else {
        return false;
      }
    }
    if (!sawNonNull) return false;
    if (usedMainDocFlag && (isDomAttrDirtyKey(state.heap, 'extDocAdopted') ||
        isDomAttrDirtyKey(state.heap, 'celAdoptedMain') ||
        isDomAttrDirtyKey(state.heap, 'anyAttr:*'))) {
      return false;
    }
    // Read via `D.overlayGetField` (NOT `overlayGetRaw`) so summary-cache and
    // callback `readLog` footprints record ONLY the checked dirty-flag fields.
    if (isDomAttrDirtyKey(state.heap, 'doc:*') || isDomAttrDirtyKey(state.heap, '*')) return false;
    let classDirty = null;
    let idDirty = null;
    for (let qi = 0; qi < requiredBranchesList.length; qi++) {
      const branches = requiredBranchesList[qi];
      if (!Array.isArray(branches) || branches.length === 0) return false;
      for (let bi = 0; bi < branches.length; bi++) {
        const br = branches[bi];
        let branchImpossible = false;
        for (let ai = 0; ai < br.attrs.length; ai++) {
          const an = br.attrs[ai];
          if (!domIdx.allAttrNames.has(an) && !isDomAttrDirtyKey(state.heap, 'docAttr:' + an) &&
              (!usedMainDocFlag || !isDomAttrDirtyKey(state.heap, 'anyAttr:' + an))) {
            branchImpossible = true;
            break;
          }
        }
        if (!branchImpossible && Array.isArray(br.attrPreds) && br.attrPreds.length > 0 &&
            domIdx.attrValuesByName) {
          for (let pi = 0; pi < br.attrPreds.length; pi++) {
            const ap = br.attrPreds[pi];
            if (isDomAttrDirtyKey(state.heap, 'docAttr:' + ap.name) ||
                (usedMainDocFlag && isDomAttrDirtyKey(state.heap, 'anyAttr:' + ap.name))) {
              continue;
            }
            const vals = domIdx.attrValuesByName.get(ap.name);
            if (!vals || vals.size === 0) {
              branchImpossible = true;
              break;
            }
            const ci = ap.flag === 'i' ? true : (ap.flag === 's' ? false : HTML_CI_ATTRS.has(ap.name));
            let anyMatch = false;
            for (const sv of vals) {
              if (matchAttrValue(sv, ap.op, ap.value, ci) !== false) {
                anyMatch = true;
                break;
              }
            }
            if (!anyMatch) {
              branchImpossible = true;
              break;
            }
          }
        }
        if (!branchImpossible && br.classes.length > 0 && domIdx.allClassNamesLower) {
          if (classDirty === null) {
            classDirty = isDomAttrDirtyKey(state.heap, 'docClass:*') ||
              (usedMainDocFlag && isDomAttrDirtyKey(state.heap, 'anyClass:*'));
          }
          if (!classDirty) {
            for (let ci = 0; ci < br.classes.length; ci++) {
              const cls = br.classes[ci];
              if (!domIdx.allClassNamesLower.has(cls) &&
                  !isDomAttrDirtyKey(state.heap, 'docClass:' + cls) &&
                  (!usedMainDocFlag || !isDomAttrDirtyKey(state.heap, 'anyClass:' + cls))) {
                branchImpossible = true;
                break;
              }
            }
          }
        }
        if (!branchImpossible && br.ids.length > 0 && domIdx.allIdsLower) {
          if (idDirty === null) {
            idDirty = isDomAttrDirtyKey(state.heap, 'docAttr:id') ||
              (usedMainDocFlag && isDomAttrDirtyKey(state.heap, 'anyAttr:id'));
          }
          if (!idDirty) {
            for (let ii = 0; ii < br.ids.length; ii++) {
              if (!domIdx.allIdsLower.has(br.ids[ii])) {
                branchImpossible = true;
                break;
              }
            }
          }
        }
        if (!branchImpossible) return false;
      }
    }
    return true;
  }

  function markDomAttrsDirty(state, targetVal, attrOrPropName, forceAll, writtenVal, ctx, isDelete) {
    if (!state || !state.heap) return state;
    const db = ctx ? ctx.typeDB : null;
    const propLower = typeof attrOrPropName === 'string' ? attrOrPropName.toLowerCase() : null;
    const isHtmlProp = propLower === 'innerhtml' || propLower === 'outerhtml' ||
      propLower === 'insertadjacenthtml' || propLower === 'sethtmlunsafe';
    const htmlEff = (isHtmlProp && writtenVal && !isDelete)
      ? analyzeInsertedHtmlDomEffects(writtenVal, db)
      : null;
    let htmlEffNamedKeyCached = undefined;
    const getHtmlEffNamedKey = () => {
      if (htmlEffNamedKeyCached !== undefined) return htmlEffNamedKeyCached;
      if (!htmlEff || htmlEff.namedAll) {
        htmlEffNamedKeyCached = null;
        return null;
      }
      let acc = null;
      for (const ns of htmlEff.namedExact) {
        const cv = D.concrete(ns, 'string');
        acc = acc ? D.join(acc, cv, db) : cv;
      }
      for (const np of htmlEff.namedPrefixes) {
        const pv = D.strPattern({ prefix: np, suffix: '' });
        acc = acc ? D.join(acc, pv, db) : pv;
      }
      htmlEffNamedKeyCached = acc || false;
      return htmlEffNamedKeyCached;
    };
    const markClassDirty = (st, isDetached, classVal, eff) => {
      const pfx = isDetached ? 'anyClass:' : 'docClass:';
      const star = pfx + '*';
      if (eff) {
        if (eff.classesAll) {
          return setDomAttrDirtyKey(st, star);
        }
        for (const cls of eff.classes) {
          st = setDomAttrDirtyKey(st, pfx + cls);
        }
        return st;
      }
      const toks = classVal ? extractConcreteClassTokens(classVal) : null;
      if (toks === null) {
        return setDomAttrDirtyKey(st, star);
      }
      for (const cls of toks) {
        st = setDomAttrDirtyKey(st, pfx + cls);
      }
      return st;
    };
    const applyHtmlEffToDoc = (st, includeNamed, checkIdCollisions) => {
      if (!htmlEff) return st;
      for (const tn of htmlEff.tags) {
        st = setDomAttrDirtyKey(st, 'tag:' + tn);
      }
      for (const an of htmlEff.attrs) {
        st = setDomAttrDirtyKey(st, 'docAttr:' + an);
        st = setDomAttrDirtyKey(st, 'tagAttr:' + an);
      }
      st = markClassDirty(st, false, null, htmlEff);
      for (const oa of htmlEff.onAttrs) {
        st = setDomAttrDirtyKey(st, 'onAttr:' + oa);
      }
      if (includeNamed) {
        if (htmlEff.namedAll) {
          st = setDomAttrDirtyKey(st, 'named:*');
        } else if (htmlEff.hasIdOrName) {
          const nk = getHtmlEffNamedKey();
          if (nk === null) {
            st = setDomAttrDirtyKey(st, 'named:*');
          } else if (nk) {
            st = mergeGlobalNamedKey(st, nk, ctx);
          }
        }
      }
      if (checkIdCollisions && htmlEff.attrs.has('id')) {
        const attrsMap = ctx && ctx.htmlDomIndex && ctx.htmlDomIndex.attrsById;
        if (htmlEff.namedAll) {
          st = setDomAttrDirtyKey(st, '*');
        } else if (attrsMap && attrsMap.size > 0) {
          for (const ns of htmlEff.namedExact) {
            if (attrsMap.has(ns)) {
              st = setDomAttrDirtyKey(st, 'id:' + ns);
              st = setDomAttrDirtyKey(st, 'id:*:' + ns);
            }
          }
          if (htmlEff.namedPrefixes.size > 0) {
            for (const sid of attrsMap.keys()) {
              for (const np of htmlEff.namedPrefixes) {
                if (sid.startsWith(np)) {
                  st = setDomAttrDirtyKey(st, 'id:' + sid);
                  st = setDomAttrDirtyKey(st, 'id:*:' + sid);
                  break;
                }
              }
            }
          }
        }
      }
      return st;
    };
    const markTagDirtyForHtml = (st, htmlVal) => {
      if (htmlEff) {
        for (const tn of htmlEff.tags) {
          st = setDomAttrDirtyKey(st, 'tag:' + tn);
        }
        return st;
      }
      const dh = htmlVal ? D.domHtmlFromValue(htmlVal) : null;
      if (dh && dh.tags) {
        for (const tn of dh.tags) {
          st = setDomAttrDirtyKey(st, 'tag:' + tn);
        }
        return st;
      }
      return setDomAttrDirtyKey(st, 'tag:*');
    };
    const markTagAttrDirty = (st, propLow, docKey, htmlVal) => {
      if (propLow === 'innerhtml' || propLow === 'outerhtml' ||
          propLow === 'insertadjacenthtml' || propLow === 'sethtmlunsafe') {
        return markTagDirtyForHtml(st, htmlVal);
      }
      if (docKey === 'doc:*') {
        return setDomAttrDirtyKey(st, 'tagAttr:*');
      }
      if (docKey && docKey.startsWith('docAttr:')) {
        return setDomAttrDirtyKey(st, 'tagAttr:' + docKey.slice('docAttr:'.length));
      }
      return st;
    };
    const markOnAttrDirty = (st, docKey, propLow) => {
      if (docKey.startsWith('docAttr:on')) {
        return setDomAttrDirtyKey(st, 'onAttr:' + docKey.slice('docAttr:'.length));
      }
      if (propLow && propLow.startsWith('on')) {
        return setDomAttrDirtyKey(st, 'onAttr:' + propLow);
      }
      if (docKey === 'doc:*') {
        if (htmlEff) {
          for (const oa of htmlEff.onAttrs) {
            st = setDomAttrDirtyKey(st, 'onAttr:' + oa);
          }
          return st;
        }
        if ((propLow === 'innerhtml' || propLow === 'outerhtml' ||
             propLow === 'insertadjacenthtml' || propLow === 'sethtmlunsafe') &&
            writtenVal && htmlValueHasNoOnAttrs(writtenVal, db)) {
          return st;
        }
        return setDomAttrDirtyKey(st, 'onAttr:*');
      }
      return st;
    };
    const markNamedDirty = (st, v, docKey, propLow) => {
      const isCel = !!(v && typeof v.domCell === 'string' && v.domCell.startsWith('cel:'));
      if (isCel && (propLow === 'form' || docKey === 'docAttr:form')) {
        if (isDomAttrDirtyKey(st.heap, 'named:*')) return st;
        st = writeHeapMeta(st, v.domCell, 'hasFormAttr', DOM_DIRTY_TRUE);
        st = writeHeapMeta(st, v.domCell, 'mayBeInForm', DOM_DIRTY_TRUE);
        const curCel = D.overlayGetStruct(st.heap, v.domCell);
        return flushCelNamedToGlobal(st, curCel, true, ctx);
      }
      const isNamedAttr = docKey === 'docAttr:id' || docKey === 'docAttr:name' ||
        propLow === 'id' || propLow === 'name';
      if (!isNamedAttr && docKey !== 'doc:*') return st;
      if (isDomAttrDirtyKey(st.heap, 'named:*')) return st;
      const celCell = isCel ? D.overlayGetStruct(st.heap, v.domCell) : null;
      const celDetachedNonForm = !!(isCel && isDetachedCelCell(st, v.domCell) &&
        !isFormOrGenericContainerVariant(v));
      const celDirectRootNonForm = !!(isCel && celCell && celCell.meta &&
        celCell.meta.attachedDirectToDocRoot && !celCell.meta.mayBeInForm && !celCell.meta.hasFormAttr &&
        !isDocNamedVariant(v));
      const recordCelKey = (curSt, cid, metaKey, keyVal) => {
        const cur = D.overlayGetStruct(curSt.heap, cid);
        const prev = cur ? D.cellMeta(cur, metaKey) : null;
        const next = prev ? D.join(prev, keyVal, db) : keyVal;
        return writeHeapMeta(curSt, cid, metaKey, next);
      };
      if (isNamedAttr) {
        let boundedKey = null;
        if (writtenVal && writtenVal.kind !== D.V.BOTTOM) {
          const coerced = D.coercePropertyKeyForMeta(writtenVal, null, db);
          const vars = D.disjunctVariants(coerced);
          const allBounded = vars.length > 0 && vars.every(kv =>
            kv && (kv.kind === D.V.CONCRETE || kv.kind === D.V.ONE_OF || kv.kind === D.V.STR_PATTERN ||
              (kv.kind === D.V.OPAQUE && kv.strPattern && (kv.strPattern.prefix || kv.strPattern.suffix)))
          );
          if (allBounded) boundedKey = coerced;
        }
        if (celDetachedNonForm || celDirectRootNonForm) {
          if (boundedKey) {
            st = recordCelKey(st, v.domCell, 'celNamedKey', boundedKey);
            if (celDetachedNonForm && (propLow === 'id' || docKey === 'docAttr:id' || isDocNamedVariant(v))) {
              st = recordCelKey(st, v.domCell, 'celDocNamedKey', boundedKey);
            } else if (celDirectRootNonForm && (propLow === 'id' || docKey === 'docAttr:id')) {
              st = mergeGlobalNamedKey(st, boundedKey, ctx);
            }
          } else {
            st = writeHeapMeta(st, v.domCell, 'celNamedDirty', DOM_DIRTY_TRUE);
            if (celDetachedNonForm && (propLow === 'id' || docKey === 'docAttr:id' || isDocNamedVariant(v))) {
              st = writeHeapMeta(st, v.domCell, 'celDocNamedDirty', DOM_DIRTY_TRUE);
            } else if (celDirectRootNonForm && (propLow === 'id' || docKey === 'docAttr:id')) {
              st = setDomAttrDirtyKey(st, 'named:*');
            }
          }
          return st;
        }
        if (boundedKey) return mergeGlobalNamedKey(st, boundedKey, ctx);
        return setDomAttrDirtyKey(st, 'named:*');
      }
      if (docKey === 'doc:*') {
        if (htmlEff) {
          if (!htmlEff.hasIdOrName) return st;
          const nk = getHtmlEffNamedKey();
          if (nk) {
            if (celDetachedNonForm) {
              st = recordCelKey(st, v.domCell, 'celNamedKey', nk);
              if (htmlEff.hasDocNamedTag || htmlEff.attrs.has('id')) {
                st = recordCelKey(st, v.domCell, 'celDocNamedKey', nk);
              }
              return st;
            }
            if (celDirectRootNonForm) {
              st = recordCelKey(st, v.domCell, 'celNamedKey', nk);
              if (htmlEff.hasDocNamedTag || htmlEff.attrs.has('id')) {
                st = mergeGlobalNamedKey(st, nk, ctx);
              }
              return st;
            }
            const detachedNonFormChild = !!(v && v.domCell &&
              v.domCell.startsWith('celchild:') &&
              isDetachedCelCell(st, v.domCell) &&
              !isFormOrGenericContainerVariant(v));
            if (detachedNonFormChild) return st;
            return mergeGlobalNamedKey(st, nk, ctx);
          }
        }
        if ((propLow === 'innerhtml' || propLow === 'outerhtml' || propLow === 'insertadjacenthtml') &&
            writtenVal && htmlValueHasNoIdOrName(writtenVal, db)) {
          return st;
        }
        if (celDetachedNonForm || celDirectRootNonForm) {
          if ((propLow === 'innerhtml' || propLow === 'insertadjacenthtml') &&
              writtenVal && htmlValueHasNoDocNamed(writtenVal, db)) {
            return writeHeapMeta(st, v.domCell, 'celNamedDirty', DOM_DIRTY_TRUE);
          }
          if (celDetachedNonForm) {
            st = writeHeapMeta(st, v.domCell, 'celNamedDirty', DOM_DIRTY_TRUE);
            return writeHeapMeta(st, v.domCell, 'celDocNamedDirty', DOM_DIRTY_TRUE);
          }
        }
        const detachedNonFormChild = !!(v && v.domCell &&
          v.domCell.startsWith('celchild:') &&
          isDetachedCelCell(st, v.domCell) &&
          !isFormOrGenericContainerVariant(v));
        if (!detachedNonFormChild) {
          return setDomAttrDirtyKey(st, 'named:*');
        }
      }
      return st;
    };
    const markAll = (st, includeNamed, htmlVal, isInsertOnly) => {
      if (isInsertOnly && htmlEff) {
        return applyHtmlEffToDoc(st, includeNamed, true);
      }
      let cur = st;
      const noIdOrName = !!(isInsertOnly && htmlVal && htmlValueHasNoIdOrName(htmlVal, db));
      const noOnAttrs = !!(isInsertOnly && htmlVal && htmlValueHasNoOnAttrs(htmlVal, db));
      if (!noIdOrName) {
        cur = setDomAttrDirtyKey(cur, '*');
      }
      cur = setDomAttrDirtyKey(cur, 'doc:*');
      if (includeNamed && !noIdOrName) {
        cur = setDomAttrDirtyKey(cur, 'named:*');
      }
      if (includeNamed && !noOnAttrs) {
        cur = setDomAttrDirtyKey(cur, 'onAttr:*');
      }
      if (htmlVal) {
        cur = markTagDirtyForHtml(cur, htmlVal);
      } else {
        cur = setDomAttrDirtyKey(cur, 'tag:*');
        cur = setDomAttrDirtyKey(cur, 'tagAttr:*');
      }
      return cur;
    };
    const markDocKey = (st, key) => {
      if (key === 'docAttr:class') st = markClassDirty(st, false, writtenVal, null);
      return setDomAttrDirtyKey(st, key);
    };
    if (forceAll) return markAll(state, true, writtenVal || null, propLower === 'insertadjacenthtml');
    if (!targetVal || targetVal.kind === D.V.BOTTOM) return state;
    const isHtmlOrId = propLower === 'id' || propLower === 'innerhtml' ||
      propLower === 'outerhtml' || propLower === 'insertadjacenthtml' ||
      propLower === 'sethtmlunsafe';
    const markUnknownElementAttrDirty = (st, vPropLow, docKey, vIsHtmlOrId, vHtmlEff) => {
      if (!isDelete && vHtmlEff) {
        return applyHtmlEffToDoc(st, false, true);
      }
      st = markTagAttrDirty(st, vPropLow, docKey, writtenVal);
      const isSingleNonIdAttr = typeof docKey === 'string' && docKey.startsWith('docAttr:') &&
        docKey !== 'docAttr:id' && !vIsHtmlOrId;
      const isSingleIdAttr = typeof docKey === 'string' && docKey === 'docAttr:id' &&
        vPropLow !== 'innerhtml' && vPropLow !== 'outerhtml' &&
        vPropLow !== 'insertadjacenthtml' && vPropLow !== 'sethtmlunsafe';
      if (isSingleNonIdAttr) {
        const an = docKey.slice('docAttr:'.length);
        st = setDomAttrDirtyKey(st, 'anyIdAttr:' + an);
        st = setDomAttrDirtyKey(st, 'anyElAttrList');
      } else if (isSingleIdAttr && !isDelete) {
        const pat = writtenVal ? strPatternOfKey(writtenVal) : null;
        const attrsMap = ctx && ctx.htmlDomIndex && ctx.htmlDomIndex.attrsById;
        if (pat && attrsMap) {
          st = setDomAttrDirtyKey(st, 'anyIdAttr:id');
          st = setDomAttrDirtyKey(st, 'anyElAttrList');
          for (const sid of attrsMap.keys()) {
            if (strPatternMatches(pat, sid)) {
              st = setDomAttrDirtyKey(st, 'id:' + sid);
              st = setDomAttrDirtyKey(st, 'id:*:' + sid);
            }
          }
        } else {
          st = setDomAttrDirtyKey(st, '*');
        }
      } else {
        const noIdOrNameInsert = !!(vPropLow === 'insertadjacenthtml' &&
          writtenVal && htmlValueHasNoIdOrName(writtenVal, db));
        if (!noIdOrNameInsert) {
          st = setDomAttrDirtyKey(st, '*');
        }
      }
      if (!isDelete) st = markDocKey(st, docKey);
      return st;
    };
    const vars = D.disjunctVariants(targetVal);
    for (let i = 0; i < vars.length; i++) {
      const v = vars[i];
      if (!v || v.kind === D.V.BOTTOM ||
          (v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))) {
        continue;
      }
      const isSubface = !!(v.typeName === 'CSSStyleDeclaration' ||
        v.typeName === 'DOMTokenList' || v.typeName === 'DOMStringMap');
      const vPropLow = isSubface ? null : propLower;
      const vHtmlEff = isSubface ? null : htmlEff;
      const vIsHtmlOrId = !isSubface && isHtmlOrId;
      const docKey = docAttrKeyForWrite(v, attrOrPropName, ctx);
      if (!isDelete && !isSubface) {
        state = markNamedDirty(state, v, docKey, vPropLow);
        state = markOnAttrDirty(state, docKey, vPropLow);
      }
      if (v.domCell) {
        const baseDomCell = v.domCell.replace(/\.(?:dataset|style|classList|attributes)$/, '');
        if (baseDomCell.startsWith('cel:') || baseDomCell.startsWith('celchild:') ||
            baseDomCell.startsWith('celdoc:')) {
          if (!isDetachedCelCell(state, v.domCell)) {
            if (!isDelete && vHtmlEff) {
              state = applyHtmlEffToDoc(state, false, true);
            } else {
              if (!isDelete) state = markDocKey(state, docKey);
              state = markTagAttrDirty(state, vPropLow, docKey, writtenVal);
            }
          } else if (!isDelete &&
              !baseDomCell.startsWith('cel:ext:') &&
              !baseDomCell.startsWith('celchild:cel:ext:') &&
              !baseDomCell.startsWith('celdoc:') &&
              !baseDomCell.startsWith('celchild:celdoc:')) {
            if (vHtmlEff) {
              for (const tn of vHtmlEff.tags) {
                state = setDomAttrDirtyKey(state, 'anyTag:' + tn);
              }
              for (const an of vHtmlEff.attrs) {
                state = setDomAttrDirtyKey(state, 'anyAttr:' + an);
              }
              state = markClassDirty(state, true, null, vHtmlEff);
            } else if (docKey && docKey.startsWith('docAttr:')) {
              if (docKey === 'docAttr:class') {
                state = markClassDirty(state, true, writtenVal, null);
                if (v.domCell.endsWith('.classList')) {
                  const toks = writtenVal ? extractConcreteClassTokens(writtenVal) : null;
                  if (toks === null) {
                    state = writeHeapMeta(state, baseDomCell, 'celClassAll', DOM_DIRTY_TRUE);
                  } else {
                    const prevCel = D.overlayGetStruct(state.heap, baseDomCell);
                    const prevCv = prevCel && prevCel.meta ? prevCel.meta.celClassVals : null;
                    const mergedCv = prevCv ? D.join(prevCv, writtenVal, db) : writtenVal;
                    state = writeHeapMeta(state, baseDomCell, 'celClassVals', mergedCv);
                  }
                }
              }
              state = setDomAttrDirtyKey(state, 'anyAttr:' + docKey.slice('docAttr:'.length));
            } else {
              state = setDomAttrDirtyKey(state, 'anyAttr:*');
              if (!isSubface && isHtmlProp) {
                state = setDomAttrDirtyKey(state, 'anyTag:*');
              }
            }
          }
          if (!isDelete && vPropLow === 'id') {
            const pat = writtenVal ? strPatternOfKey(writtenVal) : null;
            const attrsMap = ctx && ctx.htmlDomIndex && ctx.htmlDomIndex.attrsById;
            if (pat && attrsMap) {
              for (const sid of attrsMap.keys()) {
                if (strPatternMatches(pat, sid)) {
                  state = setDomAttrDirtyKey(state, 'id:' + sid);
                  state = setDomAttrDirtyKey(state, 'id:*:' + sid);
                }
              }
              continue;
            }
            return markAll(state, false);
          }
          continue;
        }
        const m = /^dom:getElementById\(([^()]+)\)(?:\.(?:dataset|style|classList|attributes))?$/.exec(v.domCell);
        if (m) {
          if (vPropLow === 'id' || vPropLow === 'outerhtml') return markAll(state, false, vPropLow === 'outerhtml' ? writtenVal : null);
          state = setDomAttrDirtyKey(state, 'id:' + m[1]);
          if (!isDelete && vHtmlEff) {
            state = applyHtmlEffToDoc(state, false, true);
          } else {
            state = markTagAttrDirty(state, vPropLow, docKey, writtenVal);
            if (docKey === 'doc:*') {
              state = setDomAttrDirtyKey(state, 'id:*:' + m[1]);
            } else if (docKey.startsWith('docAttr:')) {
              state = setDomAttrDirtyKey(state, 'idAttr:' + m[1] + ':' + docKey.slice('docAttr:'.length));
            }
            if (!isDelete) state = markDocKey(state, docKey);
          }
          continue;
        }
        if (v.domCell.startsWith('dom:script(')) {
          const baseSc = v.domCell.replace(/\.(?:dataset|style|classList|attributes)$/, '');
          if (baseSc.endsWith(')')) {
            const sk = baseSc.slice('dom:script('.length, -1);
            if (vPropLow === 'id' || vPropLow === 'outerhtml') return markAll(state, false, vPropLow === 'outerhtml' ? writtenVal : null);
            state = setDomAttrDirtyKey(state, 'script:' + sk);
            if (!isDelete && vHtmlEff) {
              state = applyHtmlEffToDoc(state, false, true);
            } else {
              state = markTagAttrDirty(state, vPropLow, docKey, writtenVal);
              if (docKey === 'doc:*') {
                state = setDomAttrDirtyKey(state, 'script:*:' + sk);
              } else if (docKey.startsWith('docAttr:')) {
                state = setDomAttrDirtyKey(state, 'scriptAttr:' + sk + ':' + docKey.slice('docAttr:'.length));
              }
              if (!isDelete) state = markDocKey(state, docKey);
            }
            continue;
          }
        }
        if (/^dom:Document\.(?:documentElement|head|body)(?:\.(?:dataset|style|classList|attributes))?$/.test(v.domCell)) {
          if (!isDelete && vHtmlEff) {
            state = applyHtmlEffToDoc(state, false, true);
            continue;
          }
          if (vIsHtmlOrId) return markAll(state, false, vPropLow !== 'id' ? writtenVal : null);
          state = markTagAttrDirty(state, vPropLow, docKey, writtenVal);
          if (!isDelete) state = markDocKey(state, docKey);
          continue;
        }
        if (v.domCell === 'dom:global:document' || v.domCell === 'dom:global:window') {
          if (vIsHtmlOrId) return markAll(state, false, vPropLow !== 'id' ? writtenVal : null);
          state = markTagAttrDirty(state, vPropLow, docKey, writtenVal);
          if (!isDelete) state = markDocKey(state, docKey);
          continue;
        }
        state = markUnknownElementAttrDirty(state, vPropLow, docKey, vIsHtmlOrId, vHtmlEff);
        continue;
      }
      state = markUnknownElementAttrDirty(state, vPropLow, docKey, vIsHtmlOrId, vHtmlEff);
    }
    return state;
  }

  function applyOpaqueCallArgEffects(ctx, state, roots, assumptionId, loc) {
    if (!state || !state.heap || assumptionId == null) {
      return state;
    }
    // Arbitrary unanalysed code has ambient access to the global `document`
    // (when the platform provides one) and may insert elements or mutate
    // attributes even with zero arguments.
    if (!ctx || !ctx.typeDB || !ctx.typeDB.roots || ctx.typeDB.roots.document) {
      state = markDomDocDirty(state);
    }
    if (!Array.isArray(roots) || roots.length === 0) {
      return state;
    }
    const opqVal = D.opaque([assumptionId], null, loc);
    const seenIds = new Set();
    const queue = [];
    const celInvalidate = [];
    const domAttrDirty = [];
    const enqueueVal = (val) => {
      if (!val || val.kind === D.V.BOTTOM) return;
      for (const v of D.disjunctVariants(val)) {
        if (!v) continue;
        if (v.kind === D.V.OPAQUE && v.domCell && (isTrackedDomSubtreeCell(v.domCell) || v.domCell.startsWith('celchild:'))) {
          celInvalidate.push(v.domCell);
          if (v.domCell.startsWith('celchild:cel:')) {
            celInvalidate.push(v.domCell.slice('celchild:'.length));
          }
          continue;
        }
        if (v.kind === D.V.OPAQUE && (
            (v.domCell && !v.domCell.startsWith('cel:') && !v.domCell.startsWith('celchild:')) ||
            (!v.domCell && v.typeName && (
              v.typeName === 'Document' || v.typeName === 'Window' ||
              v.typeName === 'DOMStringMap' || v.typeName === 'DOMTokenList' ||
              v.typeName === 'NamedNodeMap' || v.typeName === 'CSSStyleDeclaration' ||
              D.typeChainIncludes(ctx.typeDB, v.typeName, 'Node')
            )))) {
          domAttrDirty.push(v);
          continue;
        }
        if (v.kind !== D.V.OBJECT || !v.objId) continue;
        const oid = v.objId;
        if (seenIds.has(oid)) continue;
        if (oid.startsWith('builtin:') || oid.startsWith('dom:') || oid.startsWith('env:') ||
            oid.startsWith('O:fn:') || oid.startsWith('O:bfn:') || oid.startsWith('O:cls:')) {
          continue;
        }
        seenIds.add(oid);
        queue.push(oid);
      }
    };
    for (let i = 0; i < roots.length; i++) enqueueVal(roots[i]);
    if (queue.length === 0 && celInvalidate.length === 0 && domAttrDirty.length === 0) return state;

    const prevHeap = state.heap;
    const mutatedKeys = new Set();
    let nextState = state;
    for (let qi = 0; qi < queue.length; qi++) {
      const oid = queue[qi];
      const ac = D.overlayGet(nextState.heap, oid);
      if (!ac) continue;
      if (ac.isDomCell || ac.kind === 'ClosureCell' || ac.kind === 'Env' ||
          ac.kind === 'ModuleNamespace' || ac.kind === 'RegExp' || ac.kind === 'Date' ||
          ac.kind === 'Promise' || ac.kind === 'Function' || ac.kind === 'Generator') {
        continue;
      }
      if (ac.kind === 'Proxy') {
        // ECMA-262 §10.5: [[ProxyTarget]] and [[ProxyHandler]] are private
        // internal slots. An opaque callee can never read or mutate
        // [[ProxyHandler]] directly, and cannot mutate [[ProxyTarget]] when
        // every handler variant intercepts writes via `set` / `defineProperty` /
        // `deleteProperty` traps; only a transparent pass-through proxy allows
        // direct mutation of [[ProxyTarget]].
        const hVal = D.cellMeta(ac, 'proxyHandler');
        const tVal = D.cellMeta(ac, 'proxyTarget');
        if (tVal) {
          let hasMutatingTrap = false;
          const hVars = hVal ? D.disjunctVariants(hVal) : [];
          if (hVars.length > 0) {
            hasMutatingTrap = true;
            for (let hi = 0; hi < hVars.length; hi++) {
              const hv = hVars[hi];
              const hc = (hv && hv.kind === D.V.OBJECT && hv.objId)
                ? D.overlayGet(nextState.heap, hv.objId) : null;
              if (!hc || !hc.fields ||
                  (!hc.fields.set && !hc.fields.defineProperty && !hc.fields.deleteProperty)) {
                hasMutatingTrap = false;
                break;
              }
            }
          }
          if (!hasMutatingTrap) enqueueVal(tVal);
        }
        continue;
      }
      D.forEachCellValue(ac, enqueueVal);
      if (ac.frozen) continue;

      const nf = Object.assign(Object.create(null), ac.fields || null);
      if (ac.fields) {
        for (const fk in ac.fields) {
          if (ac.kind === 'Array' && fk === 'length') continue;
          if (ac.nonWritable && ac.nonWritable.has(fk)) continue;
          nf[fk] = D.join(ac.fields[fk], opqVal, ctx.typeDB);
        }
      }
      const nm = Object.assign(Object.create(null), ac.meta || null);
      if (!ac.nonExtensible && !ac.sealed) {
        nm.computedWrite = nm.computedWrite ? D.join(nm.computedWrite, opqVal, ctx.typeDB) : opqVal;
        nm.hasDeletedProp = D.concrete(true, 'boolean', loc);
        for (const mk in nm) {
          if (mk.startsWith('sk:')) delete nm[mk];
        }
      } else {
        for (const mk in nm) {
          if (mk.startsWith('sk:')) nm[mk] = D.join(nm[mk], opqVal, ctx.typeDB);
        }
      }
      if (ac.kind === 'Array') {
        nf.length = D.interval(0, Infinity, loc, undefined, true);
        nm.lengthShrunk = D.concrete(true, 'boolean', loc);
        nm.hasDeletedProp = D.concrete(true, 'boolean', loc);
        PRIM.noteArrayLengthShrunk(ctx);
      }
      const patched = Object.assign({}, ac, {
        fields: Object.freeze(nf),
        meta: Object.freeze(nm),
      });
      if (ac.kind === 'Array') delete patched.denseBounded;
      delete patched.denseUpToLength;
      if (ac.kind === 'Map') {
        const nextMapVals = ac.mapVals ? Object.assign(Object.create(null), ac.mapVals) : null;
        if (nextMapVals) {
          for (const mk in nextMapVals) {
            nextMapVals[mk] = D.join(nextMapVals[mk], opqVal, ctx.typeDB);
          }
          patched.mapVals = Object.freeze(nextMapVals);
        }
        patched.mapAnyVal = ac.mapAnyVal ? D.join(ac.mapAnyVal, opqVal, ctx.typeDB) : opqVal;
      } else if (ac.kind === 'Set') {
        patched.setAnyVal = ac.setAnyVal ? D.join(ac.setAnyVal, opqVal, ctx.typeDB) : opqVal;
      }
      nextState = replaceHeapCell(nextState, oid, Object.freeze(patched), false);
      mutatedKeys.add(oid);
    }
    for (let ci = 0; ci < celInvalidate.length; ci++) {
      flushDetachedAnchorSubtree(ctx, nextState, celInvalidate[ci]);
      nextState = domSubtreeClearChild(nextState, celInvalidate[ci], loc, ctx);
      nextState = writeHeapMeta(nextState, celInvalidate[ci], 'attachedToDoc', D.concrete(true, 'boolean', loc));
    }
    if (domAttrDirty.length > 0) {
      nextState = invalidateAttachedCelDomSubtreeHtml(nextState, loc, ctx);
    }
    for (let di = 0; di < domAttrDirty.length; di++) {
      const dv = domAttrDirty[di];
      const isDocOrWin = dv.typeName === 'Document' || dv.typeName === 'Window' ||
        dv.domCell === 'dom:global:document' || dv.domCell === 'dom:global:window';
      nextState = markDomAttrsDirty(nextState, dv, null, isDocOrWin);
    }
    if (mutatedKeys.size > 0) {
      if (ctx) ctx.epochs.mutCount = (ctx.epochs.mutCount || 0) + 1;
      if (nextState.dynIdx) {
        const nextDyn = D.invalidateDynIdxForHeap(nextState.dynIdx, prevHeap, nextState.heap, mutatedKeys);
        if (nextDyn !== nextState.dynIdx) {
          nextState = D.deriveState(nextState, { dynIdx: nextDyn });
        }
      }
    }
    return nextState;
  }

  return {
    writeHeapCell,
    initHeapCell,
    replaceHeapCell,
    writeHeapMap,
    writeHeapField,
    writeHeapMeta,
    applyOpaqueCallArgEffects,
    isArrayCell,
    inspectArrayCell,
    allocArrayFromValues,
    isMapCell,
    isSetCell,
    isWeakSetCell,
    isGeneratorCell,
    mapKeyForValue,
    weakKeyForValue,
    collectSetElements,
    collectMapEntries,
    isConcretePrim,
    sameValueZero,
    dedupPushSetItem,
    computeSetSize,
    computeMapSize,
    isCallableValue,
    isClosedShapeCell,
    isRevokedProxy,
    resolveProxyChain,
    domAttrOfProp,
    domPropOfAttr,
    datasetKeyOfAttr,
    attrOfDatasetKey,
    isDomStateHolder,
    domPoolKindOfProp,
    domPoolWrite,
    isExactDomIdentity,
    domPoolRead,
    domStateFallbackRead,
    domAttrFallbackRead,
    domCellSyncAttrWrite,
    domCellDeleteAttr,
    domCellSyncDatasetWrite,
    domCellDeleteDatasetKey,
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
    isLiveEmptyDomCollection,
    domHtmlOfNodeValue,
    invalidateAllCelDomSubtreeHtml,
    invalidateAttachedCelDomSubtreeHtml,
    staticDomAttrsForDomCell,
    isDetachedCelCell,
    markDomDocDirty,
    attachDomSubtreeNamedEffects,
    isStaticDocQueryEmpty,
    markDomAttrsDirty,
    coerceTypedArrayWriteVal,
    allocStatefulRegExpCell,
  };
}

module.exports = Object.freeze({ createCells });

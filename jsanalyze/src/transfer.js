// transfer.js — transfer functions per IR instruction kind
//
// Each transfer function maps `(ctx, state, instr)` to an immutable outgoing
// `State` while recording per-run trace observations, assumptions, callback/
// promise registrations, summary caches, and mutation epochs on the supplied
// per-analysis `AnalysisContext` (`ctx`).
//
// Every instruction kind in OP has exactly one transfer function here.
// Unknown kinds throw — the IR builder is responsible for never
// producing them.

'use strict';

const { OP, IMPLICIT_ERR_SENTINEL } = require('./ir.js');
const { createScopedRegistry } = require('./registry.js');
const D = require('./domain.js');
const { REASONS } = require('./assumptions.js');
const TDB = require('./typedb.js');
const RX = require('./regex.js');
const SMT = require('./smt.js');
const { profilerRecordOpaqueCall } = require('./pipeline/context.js');
const {
  computeBinOp, evalJsBinOp,
} = require('./transfer/operators.js');
const { fnReturnsParamIndex } = require('./worklist/refine.js');
const PRIM = require('./transfer/primitives.js');
const {
  ERROR_CTORS,
  CLASS_PROTO_SUFFIX,
  DEFAULT_ITERATOR_METHOD,
  RAW_TEXT_DOM_TYPES,
  RAW_TEXT_TAG_NAMES,
  isStringLikeValue,
  hasOwn,
  dbRoot,
  dbType,
  dbEvent,
  mergeLabelSets,
  unwrapPromiseVariant,
  unwrapPromiseValue,
  collectReachableHeapTaint,
  getAnalyseFunction,
  accessorClosures,
  classPrototypeCells,
  classBodyMember,
  implicitCallInstr,
  iteratedElementType,
  iteratedElementTypeForValue,
  raiseGeneratorThrow,
  getCapturedSlotKeySet,
  currentEnvCellId,
  siteObjId,
  markMayThrow,
  markDefiniteThrow,
  receiverNullishThrowKind,
  markEscapedObjIds,
  stateRegsMentionObjId,
  markEscapedArgsValue,
} = PRIM;
const { createSelectors } = require('./transfer/selectors.js');
const { createCells } = require('./transfer/cells.js');
const { createBuiltins } = require('./transfer/builtins.js');
const { createConstructEs } = require('./transfer/construct-es.js');
const { createConstructWeb } = require('./transfer/construct-web.js');
const { createConstruct } = require('./transfer/construct.js');
const { createSinks } = require('./transfer/sinks.js');
const { createEvalOps } = require('./transfer/eval-ops.js');
const { createTypedbCalls } = require('./transfer/typedb-calls.js');
const { createProps } = require('./transfer/props.js');
const { createInterproc } = require('./transfer/interproc.js');
const { createAlloc } = require('./transfer/alloc.js');
const { createCast } = require('./transfer/cast.js');
const {
  computeModuleEffectSummaries, effectSummaryOf, snapshotEpochs, epochsChanged,
} = require('./transfer/effects.js');




// --- Apply a single non-terminator instruction --------------------------
//
// Returns `Promise<State>`. The function is `async` because
// CALL and NEW walk user functions via `analyseFunction`, which
// is itself async to support Z3 as Layer 5 of the branch
// cascade (D6). Synchronous ops still return a State directly
// from their own helper; the `async` wrapper at this boundary
// auto-wraps those returns in a resolved Promise.
//
// Callers MUST await. Tests that construct a state manually and
// apply one or more instructions do so via:
//
//   state = await applyInstruction(ctx, state, instr);
//
// `ctx` carries the module, assumption tracker, and heap-
// allocation counter.
function finishApplyInstruction(ctx, prevHeap, prevVer, instr, outerInstr, out) {
  ctx.step.currentInstr = outerInstr;
  if (out && out.heap &&
      (out.heap !== prevHeap || (out.heap._ver || 0) !== prevVer) &&
      ((ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.size > 0) ||
       (ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.size > 0))) {
    verifyJsonEscapedHeapCells(ctx, out, instrLoc(ctx, instr));
  }
  return out;
}

async function finishApplyInstructionAsync(ctx, prevHeap, prevVer, instr, outerInstr, promise) {
  let out;
  try {
    out = await promise;
  } finally {
    ctx.step.currentInstr = outerInstr;
  }
  if (out && out.heap &&
      (out.heap !== prevHeap || (out.heap._ver || 0) !== prevVer) &&
      ((ctx.opaque.jsonEscapedObjIds && ctx.opaque.jsonEscapedObjIds.size > 0) ||
       (ctx.opaque.jsonOrProtoEscapedObjIds && ctx.opaque.jsonOrProtoEscapedObjIds.size > 0))) {
    verifyJsonEscapedHeapCells(ctx, out, instrLoc(ctx, instr));
  }
  return out;
}

function applyInstruction(ctx, state, instr) {
  // The instruction being applied, for calls it makes implicitly
  // (accessors, coercions, iterator steps): see implicitCallInstr.
  const outerInstr = ctx.step.currentInstr;
  ctx.step.currentInstr = instr;
  const prevHeap = state && state.heap;
  const prevVer = prevHeap ? (prevHeap._ver || 0) : 0;
  const out = applyInstructionByOp(ctx, state, instr);
  if (out && typeof out.then === 'function') {
    return finishApplyInstructionAsync(ctx, prevHeap, prevVer, instr, outerInstr, out);
  }
  return finishApplyInstruction(ctx, prevHeap, prevVer, instr, outerInstr, out);
}

function applyInstructionByOp(ctx, state, instr) {
  switch (instr.op) {
    case OP.CONST: return applyConst(ctx, state, instr);
    case OP.BIN_OP: return applyBinOp(ctx, state, instr);
    case OP.UN_OP: return applyUnOp(ctx, state, instr);
    case OP.GET_GLOBAL: return applyGetGlobal(ctx, state, instr);
    case OP.GET_PROP: return applyGetProp(ctx, state, instr);
    case OP.GET_INDEX: return applyGetIndex(ctx, state, instr);
    case OP.GET_THIS: return applyGetThis(ctx, state, instr);
    case OP.GET_ARGS: return applyGetArgs(ctx, state, instr);
    case OP.SET_PROP: return applySetProp(ctx, state, instr);
    case OP.SET_INDEX: return applySetIndex(ctx, state, instr);
    case OP.SET_GLOBAL: return applySetGlobal(ctx, state, instr);
    case OP.DELETE_PROP: return applyDeleteProp(ctx, state, instr);
    case OP.DELETE_INDEX: return applyDeleteIndex(ctx, state, instr);
    case OP.ALLOC: return applyAlloc(ctx, state, instr);
    case OP.FUNC: return applyFunc(ctx, state, instr);
    case OP.CALL: return applyCall(ctx, state, instr);
    case OP.NEW: return applyNew(ctx, state, instr);
    case OP.CAST: return applyCast(ctx, state, instr);
    case OP.YIELD: return applyYield(ctx, state, instr);
    case OP.PHI: return state;  // phi is resolved at block-entry join time
    case OP.OPAQUE: return applyOpaqueInstr(ctx, state, instr);
    default:
      throw new Error('transfer: unknown op ' + instr.op);
  }
}

async function applyYield(ctx, state, instr) {
  const loc = instrLoc(ctx, instr);
  const yielded = D.getReg(state, instr.value);
  if (ctx.frame.generatorYields && yielded && yielded.kind !== D.V.BOTTOM) {
    const bag = ctx.frame.generatorYields;
    if (instr.delegate) {
      const variants = D.disjunctVariants(unwrapPromiseValue(yielded));
      for (const v of variants) {
        if (v && v.kind === D.V.OBJECT && v.objId) {
          const cell = D.overlayGet(state.heap, v.objId);
          if (isArrayCell(v, cell)) {
            const info = inspectArrayCell(cell);
            if (info.exactLen !== null) {
              for (let i = 0; i < info.exactLen; i++) {
                bag.items.push(hasOwn(info.fields, String(i))
                  ? info.fields[String(i)]
                  : D.concrete(undefined, undefined, loc));
              }
            } else {
              bag.exact = false;
              if (info.joinedElems) bag.items.push(info.joinedElems);
            }
          } else if (isSetCell(v, cell) || isGeneratorCell(v, cell)) {
            const se = collectSetElements(cell);
            if (!se.exact) bag.exact = false;
            for (const it of se.items) bag.items.push(it);
          } else if (isMapCell(v, cell)) {
            const me = collectMapEntries(cell, loc);
            if (me.hasDynamic) bag.exact = false;
            for (const ent of me.entries) {
              bag.items.push(ent.val);
            }
            if (me.joinedVals && me.entries.length === 0) bag.items.push(me.joinedVals);
          } else {
            const custom = await materializeCustomIterable(ctx, state, instr, v, false, loc);
            if (custom) {
              state = custom.state;
              if (!custom.exact) bag.exact = false;
              for (const it of custom.items) bag.items.push(it);
            } else {
              bag.exact = false;
              const reached = collectReachableHeapTaint(state, [v]);
              bag.items.push(D.opaque(reached.chainIds, null, loc, reached.labels));
            }
          }
        } else if (v && v.kind === D.V.CONCRETE && typeof v.value === 'string') {
          for (let i = 0; i < v.value.length; i++) {
            let ch = D.concrete(v.value[i], 'string', loc, v.labels);
            if (v.assumptionIds) ch = D.withAssumptionIds(ch, v.assumptionIds);
            bag.items.push(ch);
          }
        } else if (v) {
          bag.exact = false;
          const reached = collectReachableHeapTaint(state, [v]);
          bag.items.push(D.opaque(reached.chainIds, null, loc, reached.labels));
        }
      }
    } else {
      bag.items.push(yielded);
    }
  }
  if (ctx.step.currentGeneratorThrowArg && ctx.step.currentGeneratorThrowArg.kind !== D.V.BOTTOM) {
    state = D.addPendingThrown(state, ctx.step.currentGeneratorThrowArg);
  }
  if (ctx.step.currentGeneratorNextArg && ctx.step.currentGeneratorNextArg.kind !== D.V.BOTTOM) {
    return D.setReg(state, instr.dest, ctx.step.currentGeneratorNextArg);
  }
  const a = ctx.assumptions.raise(
    REASONS.UNIMPLEMENTED,
    'value of a `yield` expression is supplied by the generator\'s consumer via next(), which is not modelled',
    loc
  );
  return D.setReg(state, instr.dest, D.opaque([a.id], null, loc));
}

// --- Const --------------------------------------------------------------

function applyConst(ctx, state, instr) {
  const loc = instrLoc(ctx, instr);
  if (instr.value && typeof instr.value === 'object') {
    const reSrc = RX.regexSourceOf(instr.value);
    if (reSrc && (reSrc.flags.indexOf('g') !== -1 || reSrc.flags.indexOf('y') !== -1)) {
      const allocated = allocStatefulRegExpCell(ctx, state, instr, 're', instr.value, D.EMPTY_LABELS, loc);
      return D.setReg(allocated.state, instr.dest, allocated.ref);
    }
  }
  // Concrete literals get an SMT formula immediately so any
  // downstream expression involving this register has a complete
  // symbolic representation. Booleans / numbers / strings all
  // fold to mkConst.
  const v = D.concrete(instr.value, undefined, loc);
  const withForm = D.withFormula(v, SMT.mkConst(instr.value));
  return D.setReg(state, instr.dest, withForm);
}

// (Low-level transfer constants & primitives live in `src/transfer/primitives.js`;
// `OBJECT_PROTO_KEYS`, `forInKeys`, `applyBinOp`, `applyUnOp` live in `src/transfer/eval-ops.js`.)

// --- GetGlobal ----------------------------------------------------------
//
// Resolve a bare identifier against the TypeDB. There are three
// outcomes:
//
//   1. Identifier is a known root (e.g. `location`, `document`,
//      `window`). Emit an Opaque value typed to the root's
//      declared type. If the type carries a `selfSource` (like
//      `localStorage` → `storage`), attach the label and raise
//      the corresponding source assumption.
//
//   2. Identifier is not a root but has a global scope entry in
//      the DB (rare; most are handled by their enclosing type).
//      Same as (1).
//
//   3. Identifier is unknown. Raise an `opaque-call` assumption
//      and return a typeless opaque value.
//
// Source detection on the root itself is important: bare
// `localStorage` carries the `storage` label without any
// further property access, matching the legacy engine.

function applyGetGlobal(ctx, state, instr) {
  const loc = instrLoc(ctx, instr);
  if (instr.isImportMeta) {
    const metaId = siteObjId(ctx, state, instr, 'imeta');
    const rawFile = instr.moduleFile || '';
    let urlStr = rawFile;
    if (rawFile && !/^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(rawFile) &&
        ctx && typeof ctx.contextUrl === 'string' && ctx.contextUrl &&
        typeof URL === 'function' && typeof URL.canParse === 'function' &&
        URL.canParse(rawFile, ctx.contextUrl)) {
      urlStr = new URL(rawFile, ctx.contextUrl).href;
    }
    const metaFields = Object.freeze({
      url: D.withFormula(D.concrete(urlStr, 'string', loc), SMT.mkConst(urlStr)),
    });
    const metaCell = Object.freeze({
      kind: 'Object', fields: metaFields, typeName: 'ImportMeta', origin: loc,
    });
    state = writeHeapCell(state, metaId, metaCell);
    return D.setReg(state, instr.dest, D.objectRef(metaId, 'ImportMeta', loc));
  }
  if (instr.name === 'undefined') {
    return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
  }
  if (instr.name === 'NaN') {
    return D.setReg(state, instr.dest, D.concrete(NaN, 'number', loc));
  }
  if (instr.name === 'Infinity') {
    return D.setReg(state, instr.dest, D.concrete(Infinity, 'number', loc));
  }
  const db = ctx.typeDB;
  const typeName = dbRoot(db, instr.name);
  if (typeName) {
    // Check if the root type carries a selfSource — reading the
    // bare binding already produces a labeled value (e.g.
    // `localStorage` has selfSource: 'storage').
    const typeDesc = dbType(db, typeName);
    const selfSource = typeDesc && typeDesc.selfSource;
    if (!selfSource &&
        instr.name !== 'window' && instr.name !== 'self' && instr.name !== 'globalThis' &&
        instr.name !== 'global' && instr.name !== 'document' && instr.name !== 'location' &&
        instr.name !== 'top' && instr.name !== 'parent' && instr.name !== 'frames') {
      const overridden = domCellRead(state, 'dom:global:window', instr.name);
      if (overridden) return D.setReg(state, instr.dest, overridden);
    }
    if (selfSource) {
      const reason = sourceLabelToReason(selfSource);
      const assumption = ctx.assumptions.raise(
        reason,
        'read from `' + instr.name + '` (TypeDB source: ' + selfSource + ')',
        loc,
        { affects: instr.name }
      );
      // B2: allocate a fresh SMT symbol for this source read so
      // downstream branches and sinks can refer to it. Two
      // reads of the same global (e.g. two bare `localStorage`
      // reads) share the same sym — which is what makes
      // correlation work across multiple read sites. The bare
      // global is the host object itself (Location, Storage,
      // …); when used in a sink context the consumer typically
      // calls toString on it, but the value at the IR level is
      // not a String yet. Default to Int sort here and let
      // sort upgrades occur naturally on the first comparison.
      // Global roots (e.g. `localStorage`) are page-scoped by
      // default — two bare reads observe the same object.
      const scope = typeDesc && typeDesc.sourceScope ? typeDesc.sourceScope : 'page';
      const sym = allocSourceSym(ctx, selfSource, loc, instr.name, undefined, scope,
        { delivery: (typeDesc && typeDesc.delivery) || null,
          typeName, prop: null });
      // Record the delivery declared on the type itself
      // (e.g. selfSource 'storage' → delivery 'localStorage').
      if (typeDesc && typeDesc.delivery) {
        recordSourceDelivery(ctx, selfSource, typeDesc.delivery, assumption.id);
      }
      const v = D.opaque([assumption.id], typeName, loc, [selfSource]);
      return D.setReg(state, instr.dest, D.withFormula(v, sym));
    }
    // Non-source root (e.g. `document`, `window`): return an
    // opaque value with the TypeDB type but no taint label. Attach
    // the shared global heap cell `'dom:global:window'` to the
    // same-frame global aliases (`window`, `self`, `globalThis`) so
    // UMD exports (`window.$ = jQuery`) and implicit globals share
    // state across scripts just like in a browser.
    const rootVal = D.opaque([], typeName, loc);
    if ((typeName === 'Window' &&
        (instr.name === 'window' || instr.name === 'self' || instr.name === 'globalThis')) ||
        (typeName === 'NodeGlobal' &&
        (instr.name === 'global' || instr.name === 'globalThis'))) {
      return D.setReg(state, instr.dest, D.withDomCell(rootVal, 'dom:global:window'));
    }
    if (typeName === 'Document' && instr.name === 'document') {
      return D.setReg(state, instr.dest, D.withDomCell(rootVal, 'dom:global:document'));
    }
    return D.setReg(state, instr.dest, rootVal);
  }
  // Check user-assigned global properties stored on the live global
  // window cell (e.g. `window.$ = jQuery`, `globalThis.App = ...`,
  // or sloppy-mode implicit globals `state = 0`).
  const globalStored = domCellRead(state, 'dom:global:window', instr.name);
  if (globalStored) {
    return D.setReg(state, instr.dest, globalStored);
  }
  if (ctx.module && ctx.module._cjsModules && instr.name === 'require') {
    return D.setReg(state, instr.dest, D.boundMethod('CjsRequire', ctx.module.name || '', loc));
  }
  // Browser global environment is `Window` (which extends `EventTarget`);
  // opt-in Node.js global environment is `NodeGlobal`. Bare calls to methods
  // declared on the active global object resolve to their TypeDB descriptors.
  if (db) {
    const globalObjType = dbType(db, 'Window') ? 'Window'
      : (dbType(db, 'NodeGlobal') ? 'NodeGlobal' : null);
    if (globalObjType) {
      const globalMethod = TDB.lookupMethod(db, globalObjType, instr.name);
      if (globalMethod) {
        return D.setReg(state, instr.dest, D.boundMethod(globalObjType, instr.name, loc));
      }
    }
  }
  // A bare global the TypeDB names as the page's own origin (`origin`,
  // i.e. `window.origin`) is that Window property read.
  const selfOrigins = db && db.originChecks && db.originChecks.selfOrigin;
  if (Array.isArray(selfOrigins) &&
      selfOrigins.some(s => s.type === 'Window' && s.prop === instr.name)) {
    const winProp = propLookupForVariant(ctx, state, D.opaque([], 'Window', loc),
      Object.assign({}, instr, { propName: instr.name }), loc);
    if (winProp) return D.setReg(state, instr.dest, winProp);
  }
  // In a complete browser HTML document (no unloaded external scripts and no
  // DOM element with matching id/name), Node.js/CommonJS (`module`, `exports`,
  // `global`) and AMD (`define`) globals are not defined by the Web platform
  // unless a script in the page explicitly assigned them on `window` (checked
  // above). Returning `undefined` avoids walking dead Node/CommonJS/AMD UMD
  // branches in browser bundles, with an explicit environmental assumption.
  const domIdx = ctx.htmlDomIndex;
  const closedWorldOpt = ctx.closedWorld;
  const isClosedBrowserWorld = closedWorldOpt === true ||
    (closedWorldOpt !== false && !!(domIdx && domIdx.isHtmlDocument && !domIdx.hasUnloadedExternalScripts));
  if (!(ctx.module && ctx.module._cjsModules) &&
      db && dbType(db, 'Window') && !dbType(db, 'NodeGlobal') &&
      isClosedBrowserWorld &&
      (instr.name === 'module' || instr.name === 'exports' || instr.name === 'define' || instr.name === 'global') &&
      !(domIdx && domIdx.byId && domIdx.byId.has(instr.name)) &&
      !(domIdx && domIdx.byName && domIdx.byName.has(instr.name))) {
    state = markMayThrow(state);
    const envA = ctx.assumptions.raise(
      REASONS.ENVIRONMENTAL,
      (closedWorldOpt === true
        ? 'closed-world browser analysis assumes non-Web UMD global `'
        : 'browser HTML document assumes non-Web UMD global `') + instr.name + '` is absent',
      loc,
      { affects: instr.name }
    );
    return D.setReg(state, instr.dest, D.concrete(undefined, [envA.id], loc));
  }
  // Symmetrically, in Node.js mode (`NodeGlobal` without browser `Window`),
  // browser-only globals (`window`, `self`, `document`) and AMD `define` are
  // not defined by the Node.js runtime unless explicitly assigned on `global`
  // (checked via `domCellRead` above).
  if (db && dbType(db, 'NodeGlobal') && !dbType(db, 'Window') &&
      (instr.name === 'window' || instr.name === 'self' || instr.name === 'document' || instr.name === 'define')) {
    state = markMayThrow(state);
    const envA = ctx.assumptions.raise(
      REASONS.ENVIRONMENTAL,
      'Node.js runtime assumes non-Node UMD/browser global `' + instr.name + '` is absent',
      loc,
      { affects: instr.name }
    );
    return D.setReg(state, instr.dest, D.concrete(undefined, [envA.id], loc));
  }
  // Truly unknown identifier (or standard JS builtin under a minimal custom TypeDB).
  // Reading an undeclared global may throw ReferenceError at runtime.
  state = markMayThrow(state);
  if (ctx.profiler) profilerRecordOpaqueCall(ctx.profiler, loc, 'GET_GLOBAL', instr.name);
  const assumption = ctx.assumptions.raise(
    REASONS.OPAQUE_CALL,
    'global identifier `' + instr.name + '` is not in the TypeDB',
    loc,
    { affects: instr.name }
  );
  const v = Object.freeze(Object.assign({}, D.opaque([assumption.id], null, loc), {
    globalName: instr.name,
  }));
  return D.setReg(state, instr.dest, v);
}

function applyGetThis(ctx, state, instr) {
  const loc = instrLoc(ctx, instr);
  if (instr.isNewTarget) {
    return D.setReg(state, instr.dest, ctx.frame.newTarget || D.concrete(undefined, undefined, loc));
  }
  // If the engine is currently walking a constructor / method
  // body that was entered with an explicit `this` value (see
  // applyNew / applyCall), return that. Otherwise `this` at
  // the top level resolves to the module-level this binding,
  // which in script mode is the global — we model that as an
  // opaque with a soundness assumption.
  const refinedThis = D.getReg(state, '__this__');
  if (refinedThis && refinedThis.kind !== D.V.BOTTOM) {
    return D.setReg(state, instr.dest, refinedThis);
  }
  if (ctx.frame.thisValue) {
    return D.setReg(state, instr.dest, ctx.frame.thisValue);
  }
  // Top-level / unbound `this` resolves to the active platform's global object
  // (`Window` in browser mode, `NodeGlobal` in Node.js mode).
  const globalType = (ctx.typeDB && dbType(ctx.typeDB, 'NodeGlobal') && !dbType(ctx.typeDB, 'Window'))
    ? 'NodeGlobal' : 'Window';
  return D.setReg(state, instr.dest,
    D.withDomCell(D.opaque([], globalType, loc), 'dom:global:window'));
}

function applyGetArgs(ctx, state, instr) {
  const loc = instrLoc(ctx, instr);
  if (ctx.frame.effectiveArgs) {
    const objId = siteObjId(ctx, state, instr, 'args');
    const isActive = !!(ctx.walk.activeArgsCount && ctx.walk.activeArgsCount.get(objId) > 0);
    const isEscaped = ctx.alloc.escapedArgsIds.has(objId);
    const spreadTail = getSpreadTail(ctx.frame.effectiveArgs);
    const fields = Object.create(null);
    const cellObj = {
      kind: 'Arguments',
      nonEnum: D.freezeSet(['length']),
      symbols: Object.freeze({ iterator: D.boundMethod('Array', 'values', loc) }),
      nonEnumSymbols: D.freezeSet(['iterator']),
      typeName: 'Object',
      origin: loc,
    };
    if (spreadTail) {
      for (let i = 0; i < spreadTail.tailStart && i < ctx.frame.effectiveArgs.length; i++) {
        fields[String(i)] = ctx.frame.effectiveArgs[i];
      }
      if (spreadTail.exactMaxLen != null) {
        fields.length = D.interval(spreadTail.minLen, spreadTail.exactMaxLen, loc, undefined, true);
        if (spreadTail.minLen < spreadTail.exactMaxLen) {
          const ma = new Set();
          for (let i = spreadTail.minLen; i < spreadTail.exactMaxLen; i++) ma.add(String(i));
          cellObj.maybeAbsentFields = D.freezeSet(ma);
        }
      } else {
        fields.length = D.interval(spreadTail.minLen, Infinity, loc, undefined, true);
        cellObj.meta = Object.freeze({
          widened: D.concrete(true, 'boolean', loc),
          any: spreadTail.tail,
        });
      }
    } else {
      for (let i = 0; i < ctx.frame.effectiveArgs.length; i++) {
        fields[String(i)] = ctx.frame.effectiveArgs[i];
      }
      fields.length = D.concrete(ctx.frame.effectiveArgs.length, 'number', loc);
    }
    cellObj.fields = Object.freeze(fields);
    const cell = Object.freeze(cellObj);
    if (!isActive && !isEscaped) {
      if (!ctx.walk.activeArgsCount) ctx.walk.activeArgsCount = new Map();
      if (!ctx.frame.argsIds) ctx.frame.argsIds = [];
      if (ctx.frame.argsIds.indexOf(objId) === -1) {
        ctx.frame.argsIds.push(objId);
        ctx.walk.activeArgsCount.set(objId, (ctx.walk.activeArgsCount.get(objId) || 0) + 1);
      }
      const nextState = replaceHeapCell(state, objId, cell, false);
      return D.setReg(nextState, instr.dest, D.objectRef(objId, 'Object', loc));
    }
    const nextState = writeHeapCell(state, objId, cell);
    return D.setReg(nextState, instr.dest, D.objectRef(objId, 'Object', loc));
  }
  const a = ctx.assumptions.raise(
    REASONS.UNIMPLEMENTED,
    'arguments object not yet modeled',
    loc
  );
  return D.setReg(state, instr.dest, D.opaque([a.id], null, loc));
}



// (Allocation & closure helpers live in `src/transfer/alloc.js`.)


// (Taint-escape and code-from-data helpers live in `src/transfer/typedb-calls.js`.)

function finishUserCallResult(ctx, state, instr, calleeFn, effectiveArgs, r) {
  if (ctx.step.instrSliced || (r && r.sliced)) {
    ctx.step.instrSliced = true;
    return state;
  }
  const idPi = (!(instr.spreadIndices && instr.spreadIndices.length > 0) &&
    Array.isArray(instr.args) && instr.dest != null) ? fnReturnsParamIndex(calleeFn) : -1;
  const idArgReg = (idPi >= 0 && idPi < instr.args.length && instr.args[idPi] != null &&
    D.getReg(state, instr.args[idPi]) === effectiveArgs[idPi]) ? instr.args[idPi] : null;
  const finishUser = (st, val) => {
    let out = D.setReg(st, instr.dest, val);
    if (idArgReg != null && !D.isDefiniteThrow(out)) {
      out = D.propagateDynIdxSameVal(out, idArgReg, instr.dest);
    }
    return out;
  };
  if (r.splitOutputs && r.splitOutputs.length >= 2) {
    ctx.step.callSplitStates = r.splitOutputs.map(o => finishUser(o.state, o.value));
  }
  return finishUser(r.state, r.value);
}

function applyCall(ctx, state, instr) {
  const loc = instrLoc(ctx, instr);
  const callee = unwrapPromiseValue(D.getReg(state, instr.callee));
  const rawArgValues = instr.args.map(r => D.getReg(state, r));
  if (instr.spreadAt && instr.spreadAt.length > 0) {
    const finishSpread = (spreadRes) => {
      if (spreadRes.threw) return D.setReg(spreadRes.state, instr.dest, D.bottom());
      return applyCallWithArgs(ctx, spreadRes.state, instr, callee, spreadRes.args, loc);
    };
    const expOrP = expandSpreadArgs(ctx, state, instr, rawArgValues, instr.spreadAt, loc);
    if (expOrP && typeof expOrP.then === 'function') return expOrP.then(finishSpread);
    return finishSpread(expOrP);
  }
  return applyCallWithArgs(ctx, state, instr, callee, rawArgValues, loc);
}

function applyCallWithArgs(ctx, state, instr, callee, effectiveArgs, loc) {
  const isPromiseMethod = !!(instr.methodName && PROMISE_METHODS.has(instr.methodName));
  let thisValue = instr.thisArg ? D.getReg(state, instr.thisArg) : null;
  if (thisValue && !isPromiseMethod) {
    thisValue = unwrapPromiseValue(thisValue);
  }
  if (instr.thisArg && !instr.isSuperCtorCall && thisValue && thisValue.kind === D.V.DISJUNCT) {
    const nonNullish = thisValue.variants.filter(
      v => !(v && v.kind === D.V.CONCRETE && (v.value === null || v.value === undefined))
    );
    if (nonNullish.length > 0 && nonNullish.length < thisValue.variants.length) {
      state = markMayThrow(state);
      thisValue = nonNullish.length === 1 ? nonNullish[0] : D.disjunct(nonNullish, loc);
    }
  }

  // Unwrap `.bind()` wrappers for single-variant callees so sink
  // classification, callbacks, and user calls see bound args/this.
  if (callee && callee.boundCall) {
    const bound = unwrapBoundCall(callee, thisValue, effectiveArgs);
    callee = bound.callee;
    thisValue = bound.thisValue;
    effectiveArgs = bound.args;
  }

  if (callee && callee._proxyRevokeTarget) {
    const rPid = callee._proxyRevokeTarget;
    const rCell = D.overlayGet(state.heap, rPid);
    if (rCell) D.noteAuxMetaRead(state.heap, rPid, D.AUX_META_IS_SUMMARY);
    const nextRev = (rCell && rCell.isSummary)
      ? D.join(D.cellMeta(rCell, 'revoked') || D.concrete(false, 'boolean', loc), D.concrete(true, 'boolean', loc))
      : D.concrete(true, 'boolean', loc);
    state = writeHeapMeta(state, rPid, 'revoked', nextRev);
    return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
  }
  noteCodeFromData(ctx, callee, effectiveArgs, loc);
  // `super(args)` in a class whose parent is a built-in
  // (`class HttpError extends Error`): the built-in constructor
  // initialises `this` with exactly these arguments.
  if (instr.isSuperCtorCall && callee && callee.kind !== D.V.CLOSURE && callee.kind !== D.V.OBJECT &&
      thisValue && thisValue.kind === D.V.OBJECT && TDB.builtinNameOf(ctx.typeDB, callee)) {
    return (async () => {
      state = await adoptBuiltinInstance(ctx, state, instr, thisValue, callee, effectiveArgs, loc);
      return D.setReg(state, instr.dest, thisValue);
    })();
  }
  if (callee && callee.kind === D.V.OBJECT && callee.objId) {
    const pCell = D.overlayGet(state.heap, callee.objId);
    if (pCell && pCell.kind === 'Proxy') {
      return (async () => {
        const chain = resolveProxyChain(state, callee, 'apply');
        if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
          state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return D.setReg(state, instr.dest, D.bottom());
        }
        if (chain.revoked) state = markMayThrow(state);
        let outState = null;
        let outVal = null;
        for (const tr of chain.traps) {
          const argArr = allocArrayFromValues(ctx, state, instr, 'pa', effectiveArgs, effectiveArgs.length, loc);
          const r = await invokeCalleeValue(
            ctx, argArr.state, instr, tr.trap, tr.handler,
            [tr.target, thisValue || D.concrete(undefined, undefined, loc), argArr.ref], loc
          );
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
        for (const tgt of chain.targets) {
          const r = await invokeCalleeValue(ctx, state, instr, tgt, thisValue, effectiveArgs, loc);
          outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
          outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
        }
        if (outState) {
          return D.setReg(outState, instr.dest, outVal || D.concrete(undefined, undefined, loc));
        }
        const reached = collectReachableHeapTaint(state, effectiveArgs);
        return D.setReg(state, instr.dest, D.opaque(reached.chainIds, null, loc, reached.labels));
      })();
    }
  }

  // Synthetic `resolve(val)` / `reject(err)` tokens created by
  // `new Promise(executor)` or `Promise.withResolvers()`.
  if (callee && (callee._promiseResolveToken || callee._promiseRejectToken) && ctx.events.promiseResolveBoxes) {
    if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
    const isReject = !callee._promiseResolveToken;
    const box = ctx.events.promiseResolveBoxes.get(callee._promiseResolveToken || callee._promiseRejectToken);
    if (box) {
      return (async () => {
        state = await settlePromiseBox(ctx, state, instr, box, isReject,
          effectiveArgs[0] || D.concrete(undefined, undefined, loc), loc);
        return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
      })();
    }
    return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
  }
  // ECMA-262 §20.2.3: calling Function.prototype accepts any arguments and returns undefined.
  if (callee && callee.kind === D.V.OBJECT && callee.objId === 'builtin:Function.prototype') {
    return D.setReg(state, instr.dest, D.concrete(undefined, undefined, loc));
  }

  // Bare Error(...) / TypeError(...) / AggregateError(...) calls without `new`.
  const bareErrName = TDB.builtinNameOf(ctx.typeDB, callee);
  if (bareErrName && ERROR_CTORS.has(bareErrName)) {
    const errRes = buildErrorObject(ctx, state, instr, bareErrName, effectiveArgs, loc);
    if (errRes && typeof errRes.then === 'function') {
      return errRes.then(r => D.setReg(r.state, instr.dest, r.value));
    }
    return D.setReg(errRes.state, instr.dest, errRes.value);
  }

  // Wave 12b: record every call site on the trace. Consumers
  // (fetch-trace, csp-derive, dom-convert) filter this array
  // via query.calls to find what they care about. The record
  // shape is generic, not consumer-specific.
  recordCallSite(ctx, instr, callee, thisValue, effectiveArgs, loc, state);
  // DOM mutation recording: if the call is a method on a
  // DOM-typed receiver, treat it as a DOM mutation observation.
  // This covers setAttribute / appendChild / replaceChildren /
  // insertBefore / removeChild / style.setProperty /
  // classList.add / addEventListener / etc. — every consumer
  // that wants to rewrite or inventory DOM calls reads from
  // trace.domMutations.
  recordDomMutation(ctx, instr, thisValue, effectiveArgs, loc);
  // String-literal argument recording: if any argument is a
  // concrete string, record it on trace.stringLiterals with
  // the call's context (callee name + arg index). CSP-derive
  // reads this to find concrete origins for script-src /
  // img-src / connect-src / frame-src; fetch-trace reads it
  // to find hardcoded endpoint URLs.
  recordStringLiteralArgs(ctx, instr, callee, thisValue, effectiveArgs, loc);
  if (instr.methodName === 'push' || instr.methodName === 'unshift' ||
      instr.methodName === 'splice' || instr.methodName === 'set' ||
      instr.methodName === 'add' || instr.methodName === 'append' ||
      instr.methodName === 'fill' || instr.methodName === 'with') {
    for (let ai = 0; ai < effectiveArgs.length; ai++) markEscapedObjIds(ctx, effectiveArgs[ai]);
  }

  // Wave 12c7: interprocedural callback walking. Some APIs
  // take a function argument that the runtime invokes later
  // (addEventListener, setTimeout, setInterval, Promise.then,
  // MutationObserver, etc.). Without walking the callback
  // body, sinks inside it are invisible to the engine — the
  // dom-convert consumer can't rewrite a `document.write`
  // inside an `addEventListener('message', ...)` handler,
  // and csp-derive can't see `fetch()` inside a setTimeout
  // callback.
  //
  // The TypeDB declares which args are callbacks via
  // `callbackArgs: [N, ...]`. We look up the descriptor the
  // same way maybeEmitSinkFlowForCall does, then for each
  // callback index resolve the arg to a Closure Value and
  // walk its body with a synthetic initial state. Sinks fired
  // inside land in ctx.taintFlows / ctx.calls / etc. just
  // like any other walked function.
  const savedCallInstr = ctx.step.currentCallInstr;
  ctx.step.currentCallInstr = instr;
  let cbRes;
  let cbDoneSync = false;
  try {
    cbRes = walkCallbackArgs(ctx, state, instr, thisValue, effectiveArgs, loc, callee);
    if (!cbRes || typeof cbRes.then !== 'function') cbDoneSync = true;
  } finally {
    if (cbDoneSync) ctx.step.currentCallInstr = savedCallInstr;
  }
  if (!cbDoneSync) {
    return (async () => {
      let resolvedCb;
      try {
        resolvedCb = await cbRes;
      } finally {
        ctx.step.currentCallInstr = savedCallInstr;
      }
      const nextSt = (resolvedCb && resolvedCb.state) ? resolvedCb.state : state;
      return applyCallPostCallbacks(ctx, nextSt, instr, callee, thisValue, effectiveArgs, loc);
    })();
  }
  const nextSt = (cbRes && cbRes.state) ? cbRes.state : state;
  return applyCallPostCallbacks(ctx, nextSt, instr, callee, thisValue, effectiveArgs, loc);
}

function applyCallPostCallbacks(ctx, state, instr, callee, thisValue, effectiveArgs, loc) {
  // --- Sink classification for the call site ---
  //
  // Fans out across both Disjunct receivers (`(anchor|iframe).method()`)
  // and Disjunct callees (`[eval, safeFn][i](x)`).
  const coerced = coerceSinkArgs(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
  if (coerced && typeof coerced.then === 'function') {
    return coerced.then((c) => applyCallPostCoerce(ctx, c.state, instr, callee, thisValue, c.args, loc));
  }
  return applyCallPostCoerce(ctx, coerced.state, instr, callee, thisValue, coerced.args, loc);
}

function applyCallPostCoerce(ctx, state, instr, callee, thisValue, effectiveArgs, loc) {
  if (thisValue && thisValue.kind === D.V.DISJUNCT) {
    for (const thisVariant of thisValue.variants) {
      maybeEmitSinkFlowForCall(ctx, instr, thisVariant, effectiveArgs, loc, callee, false, state);
    }
  } else {
    maybeEmitSinkFlowForCall(ctx, instr, thisValue, effectiveArgs, loc, callee, false, state);
  }

  if (ctx.onCall) {
    // If the consumer's onCall hook throws, the exception
    // propagates — it is a visible consumer bug, not a silent
    // precision issue. Analyses that want fault tolerance
    // should handle errors inside their own hook.
    const result = ctx.onCall(
      callee, effectiveArgs, thisValue, state, loc, instr
    );
    if (result) return D.setReg(result.state || state, instr.dest, result.value);
  }

  // Sync fast-path for direct user closure calls: neither builtin globals/methods
  // nor Disjunct/BoundMethod dispatch apply to a single V.CLOSURE callee.
  if (callee && callee.kind === D.V.CLOSURE && callee.functionId) {
    const directFn = PRIM.getFunctionById(ctx.module, callee.functionId);
    if (directFn && directFn.cfg) {
      const r = invokeUserFunction(ctx, state, instr, callee, directFn, thisValue, effectiveArgs, loc);
      if (r && typeof r.then === 'function') {
        return r.then((res) => finishUserCallResult(ctx, state, instr, directFn, effectiveArgs, res));
      }
      return finishUserCallResult(ctx, state, instr, directFn, effectiveArgs, r);
    }
  }

  // Sync-first builtin JS methods & statics: `applyBuiltinMethodCall` returns
  // synchronously on the vast majority of builtin calls; avoid wrapping in an
  // `async` function / Promise microtask unless a Promise is actually returned.
  const builtinRes = applyBuiltinMethodCall(
    ctx, state, instr, thisValue, effectiveArgs, loc, callee
  );
  if (builtinRes && typeof builtinRes.then === 'function') {
    return builtinRes.then((res) => {
      if (res) return finishBuiltinCallResult(ctx, state, instr, loc, res);
      return applyCallPostBuiltin(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
    });
  }
  if (builtinRes) return finishBuiltinCallResult(ctx, state, instr, loc, builtinRes);
  return applyCallPostBuiltin(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
}

function finishBuiltinCallResult(ctx, state, instr, loc, builtinRes) {
  if (ctx.step.instrSliced || builtinRes.sliced) {
    ctx.step.instrSliced = true;
    return state;
  }
  if (builtinRes.threw) {
    const nextSt = markDefiniteThrow(
      ctx, builtinRes.state, builtinRes.thrownValue || D.opaque([], 'TypeError', loc), loc
    );
    return D.setReg(nextSt, instr.dest, D.bottom());
  }
  let nextSt = builtinRes.state;
  if (builtinRes.mayThrow) nextSt = markMayThrow(nextSt);
  if (builtinRes.splitOutputs && builtinRes.splitOutputs.length >= 2) {
    ctx.step.callSplitStates = builtinRes.splitOutputs.map(o => {
      const armBase = D.freezeState(o.state);
      if (o.threw) {
        const ev = o.thrownValue || D.opaque([], 'TypeError', loc);
        let ts = D.addPendingThrown(armBase, ev);
        ts = D.setDefiniteThrow(ts, true);
        return D.setReg(ts, instr.dest, D.bottom());
      }
      let s = armBase;
      const mThrow = o.mayThrow !== undefined ? o.mayThrow : builtinRes.mayThrow;
      if (mThrow) s = markMayThrow(s);
      return D.setReg(s, instr.dest, o.value);
    });
  }
  return D.setReg(nextSt, instr.dest, builtinRes.value);
}

function finishBoundMethodResult(ctx, state, instr, loc, bmRes) {
  if (ctx.step.instrSliced || bmRes.sliced) {
    ctx.step.instrSliced = true;
    return state;
  }
  if (bmRes.threw) {
    const nextSt = markDefiniteThrow(
      ctx, bmRes.state, bmRes.thrownValue || D.opaque([], 'TypeError', loc), loc
    );
    return D.setReg(nextSt, instr.dest, D.bottom());
  }
  let nextSt = bmRes.state;
  if (bmRes.mayThrow) nextSt = markMayThrow(nextSt);
  if (bmRes.splitOutputs && bmRes.splitOutputs.length >= 2) {
    ctx.step.callSplitStates = bmRes.splitOutputs.map(o => {
      let s = o.state;
      if (bmRes.mayThrow) s = markMayThrow(s);
      return D.setReg(s, instr.dest, o.value);
    });
  }
  return D.setReg(nextSt, instr.dest, bmRes.value);
}

function applyCallPostBuiltin(ctx, state, instr, callee, thisValue, effectiveArgs, loc) {
  // --- Disjunct callee fan-out (`[f1, f2][i](x)`, `(c ? f1 : f2)(x)`, `obj.m(x)`) ---
  if (callee && callee.kind === D.V.DISJUNCT) {
    return applyCallDisjunctAsync(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
  }

  if (callee && callee.kind === D.V.BOUND_METHOD) {
    const bmRes = dispatchBuiltinBoundMethod(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
    if (bmRes && typeof bmRes.then === 'function') {
      return bmRes.then((resolved) => {
        if (ctx.step.instrSliced) return state;
        if (resolved) return finishBoundMethodResult(ctx, state, instr, loc, resolved);
        return applyCallPostBoundMethod(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
      });
    }
    if (ctx.step.instrSliced) return state;
    if (bmRes) return finishBoundMethodResult(ctx, state, instr, loc, bmRes);
  }

  return applyCallPostBoundMethod(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
}

async function applyCallDisjunctAsync(ctx, state, instr, callee, thisValue, effectiveArgs, loc) {
  // ECMA-262 §13.3.6.1 (EvaluateCall): on a direct member call `obj.m(args)`
  // where `obj` is a Disjunct of multiple receivers (e.g. `ListCache | MapCache`
  // or `Map | Hash`), each receiver variant `tv` only invokes its OWN `tv[m]`
  // method with `this = tv` — never the cross-product `tv1[m].call(tv2, args)`.
  // Only engage when `instr.callee` comes directly from `GET_PROP(instr.thisArg, instr.methodName)`
  // in the same basic block with zero side-effecting instructions in between
  // (preserving §13.3.6.1 left-to-right order if argument evaluation mutates `obj.m`),
  // and no receiver variant is a Proxy or defines a getter for `instr.methodName`.
  let correlatedRes = null;
  if (instr.methodName && instr.thisArg != null && instr.callee != null &&
      thisValue && thisValue.kind === D.V.DISJUNCT &&
      Array.isArray(thisValue.variants) && thisValue.variants.length >= 2 &&
      !(ctx && ctx.step.currentFnId == null)) {
    const curFn = PRIM.getFunctionById(ctx.module, ctx.step.currentFnId);
    const calleeDef = curFn && curFn._defs ? curFn._defs.get(instr.callee) : null;
    const curBlk = curFn && curFn.cfg && ctx.frame.blockId != null
      ? curFn.cfg.blocks.get(ctx.frame.blockId)
      : null;
    if (calleeDef && calleeDef.op === OP.GET_PROP && !calleeDef.superProp &&
        calleeDef.propName === instr.methodName && calleeDef.object === instr.thisArg &&
        curBlk && Array.isArray(curBlk.instructions)) {
      const blkIns = curBlk.instructions;
      const defIdx = blkIns.indexOf(calleeDef);
      const callIdx = blkIns.indexOf(instr);
      let pureBetween = defIdx >= 0 && callIdx > defIdx;
      for (let bi = defIdx + 1; pureBetween && bi < callIdx; bi++) {
        const mid = blkIns[bi];
        if (!mid) { pureBetween = false; break; }
        if (mid.op === OP.CONST || mid.op === OP.MOVE || mid.op === OP.TYPEOF ||
            mid.op === OP.FUNC || mid.op === OP.PHI) {
          continue;
        }
        if (mid.op === OP.GET_PROP && !mid.superProp && mid.propName === 'v' && mid.object != null) {
          const mv = D.getReg(state, mid.object);
          const mc = (mv && mv.kind === D.V.OBJECT && mv.objId && state.heap)
            ? D.overlayGet(state.heap, mv.objId)
            : null;
          if (mc && mc.kind === 'ClosureCell') continue;
        }
        pureBetween = false;
      }
      if (pureBetween) {
        let canCorrelate = true;
        const buckets = [];
        const bucketMap = new Map();
        const throwingThis = [];
        const sameCaptures = (a, b) => {
          if (a === b) return true;
          if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
          for (let i = 0; i < a.length; i++) {
            if (a[i] !== b[i]) return false;
          }
          return true;
        };
        const sameCallee = (a, b) => {
          if (a === b) return true;
          if (!a || !b || a.kind !== b.kind) return false;
          if (a.kind === D.V.CLOSURE) {
            return a.functionId === b.functionId && a.fnCell === b.fnCell &&
              sameCaptures(a.captures, b.captures);
          }
          if (a.kind === D.V.BOUND_METHOD) {
            return a.ownerType === b.ownerType && a.methodName === b.methodName &&
              a.namespaceName === b.namespaceName && a.boundThis === b.boundThis;
          }
          return D.equals(a, b);
        };
        const calleeBucketKey = (c) => {
          if (!c) return '';
          if (c.kind === D.V.CLOSURE) return 'C:' + (c.functionId || '') + ':' + (c.fnCell || '');
          if (c.kind === D.V.BOUND_METHOD) {
            return 'B:' + (c.ownerType || '') + ':' + (c.methodName || '') + ':' + (c.namespaceName || '');
          }
          return 'V:' + D.valueFingerprint(c, true);
        };
        const stripNonCallableVariants = (cv, tv) => {
          if (!cv || cv.kind !== D.V.DISJUNCT || !Array.isArray(cv.variants)) {
            return { callee: cv, hadNonCallable: false };
          }
          let kept = null;
          let hadNonCallable = false;
          for (let ci = 0; ci < cv.variants.length; ci++) {
            const v = cv.variants[ci];
            if (!v || v.kind === D.V.BOTTOM) continue;
            const nonCall = !v.boundCall && !v._proxyRevokeTarget && !v._promiseResolveToken && !v._promiseRejectToken &&
              v.kind !== D.V.CLOSURE && v.kind !== D.V.BOUND_METHOD &&
              !(v.kind === D.V.OPAQUE && v.unknownMemberOf) &&
              !(v.kind === D.V.OBJECT && v.objId && (v.objId === 'builtin:Function.prototype' ||
                (state.heap && D.overlayGet(state.heap, v.objId) && D.overlayGet(state.heap, v.objId).kind === 'Proxy'))) &&
              !TDB.builtinNameOf(ctx.typeDB, v) &&
              isDefinitelyNotCallable(ctx, state, instr, v, tv);
            if (nonCall) {
              hadNonCallable = true;
              if (!kept) kept = cv.variants.slice(0, ci);
            } else if (kept) {
              kept.push(v);
            }
          }
          if (!hadNonCallable) return { callee: cv, hadNonCallable: false };
          if (!kept || kept.length === 0) return { callee: null, hadNonCallable: true };
          return {
            callee: kept.length === 1 ? kept[0] : D.disjunct(kept, cv.provenance),
            hadNonCallable: true,
          };
        };
        const receiverHasGetterOrProxy = (tv) => {
          if (!tv || tv.kind !== D.V.OBJECT || !tv.objId || !state.heap) return false;
          const seen = new Set();
          const work = [tv.objId];
          while (work.length > 0) {
            const cid = work.pop();
            if (typeof cid !== 'string' || seen.has(cid)) continue;
            seen.add(cid);
            const c = D.overlayGet(state.heap, cid);
            if (!c) continue;
            if (c.kind === 'Proxy') return true;
            if (c.getters && hasOwn(c.getters, instr.methodName)) return true;
            const pIds = D.cellProtoIds(c);
            for (let pi = 0; pi < pIds.length; pi++) {
              if (typeof pIds[pi] === 'string' && !seen.has(pIds[pi])) work.push(pIds[pi]);
            }
          }
          return false;
        };
        const isPureUnknownCallableSingle = (v) => !!(
          v && !v.boundCall && !v._proxyRevokeTarget && !v._promiseResolveToken && !v._promiseRejectToken && (
            v.kind === D.V.TOP || (
              v.kind === D.V.OPAQUE && !v.unknownMemberOf && !v.jsonDecoded && !v.domCell &&
              !(v.typeNames && v.typeNames.size > 0) &&
              !TDB.builtinNameOf(ctx.typeDB, v) &&
              (!v.typeName || v.typeName === 'Function' || v.typeName === 'Object')
            )
          )
        );
        const mergeUnknownGroup = (a, b, isJp) => {
          const aIdSet = new Set();
          let lblSet = null;
          let sharedType = undefined;
          const addFrom = (val) => {
            if (!val) return;
            const vs = D.disjunctVariants(val);
            for (let i = 0; i < vs.length; i++) {
              const g = vs[i];
              if (!g) continue;
              if (g.assumptionIds) {
                for (let ai = 0; ai < g.assumptionIds.length; ai++) aIdSet.add(g.assumptionIds[ai]);
              }
              if (g.labels && g.labels.size > 0) {
                if (!lblSet) lblSet = new Set();
                for (const l of g.labels) lblSet.add(l);
              }
              const tn = g.typeName || null;
              if (sharedType === undefined) sharedType = tn;
              else if (sharedType !== tn) sharedType = null;
            }
          };
          addFrom(a);
          addFrom(b);
          let rep = D.opaque(Array.from(aIdSet), sharedType || null, loc, lblSet);
          if (isJp) rep = Object.freeze(Object.assign({}, rep, { jsonOrProto: true }));
          return rep;
        };
        const splitUnknownCallables = (c) => {
          const vs = D.disjunctVariants(c);
          let unkJp = null;
          let unkGen = null;
          let specific = null;
          for (let i = 0; i < vs.length; i++) {
            const v = vs[i];
            if (!v || v.kind === D.V.BOTTOM) continue;
            if (isPureUnknownCallableSingle(v)) {
              if (v.kind === D.V.OPAQUE && v.jsonOrProto) {
                unkJp = unkJp ? mergeUnknownGroup(unkJp, v, true) : v;
              } else {
                unkGen = unkGen ? mergeUnknownGroup(unkGen, v, false) : v;
              }
            } else {
              if (!specific) specific = [v];
              else specific.push(v);
            }
          }
          if (!unkJp && !unkGen) return null;
          const specVal = !specific ? null : (specific.length === 1 ? specific[0] : D.disjunct(specific, c.provenance));
          const bKey = 'M:' + (unkJp ? 'J' : '') + (unkGen ? 'G' : '') + ':' + (specVal ? calleeBucketKey(specVal) : '');
          return { bKey, specVal, unkJp, unkGen };
        };
        const prevCorrDedup = ctx && ctx.step ? ctx.step.propProtoDedup : null;
        if (ctx && ctx.step && thisValue.variants.length >= 4) {
          ctx.step.propProtoDedup = {
            heap: state.heap,
            propName: instr.methodName,
            mapName: 'fields',
            loc,
            builtinProto: new Map(),
            protoChain: new Map(),
          };
        }
        try {
          for (let vi = 0; vi < thisValue.variants.length; vi++) {
            const tv = thisValue.variants[vi];
            if (!tv || tv.kind === D.V.BOTTOM) continue;
            if (receiverHasGetterOrProxy(tv)) { canCorrelate = false; break; }
            if (tv.kind === D.V.CONCRETE && (tv.value === null || tv.value === undefined)) {
              throwingThis.push(tv);
              continue;
            }
            const rawTvCallee = propLookupForVariant(ctx, state, tv, {
              object: instr.thisArg, propName: instr.methodName, dest: instr.dest,
            }, loc);
            if (!rawTvCallee || rawTvCallee.kind === D.V.BOTTOM ||
                isDefinitelyNotCallable(ctx, state, instr, rawTvCallee, tv)) {
              throwingThis.push(tv);
              continue;
            }
            const stripped = stripNonCallableVariants(rawTvCallee, tv);
            if (stripped.hadNonCallable) throwingThis.push(tv);
            const tvCallee = stripped.callee;
            if (!tvCallee) continue;
            const splitU = splitUnknownCallables(tvCallee);
            if (splitU) {
              let candidates = bucketMap.get(splitU.bKey);
              let placed = false;
              if (candidates) {
                for (let bi = 0; bi < candidates.length; bi++) {
                  const cand = candidates[bi];
                  if (cand._splitU &&
                      ((!cand._splitU.specVal && !splitU.specVal) ||
                       (cand._splitU.specVal && splitU.specVal && sameCallee(cand._splitU.specVal, splitU.specVal)))) {
                    if (splitU.unkJp) cand._splitU.unkJp = mergeUnknownGroup(cand._splitU.unkJp, splitU.unkJp, true);
                    if (splitU.unkGen) cand._splitU.unkGen = mergeUnknownGroup(cand._splitU.unkGen, splitU.unkGen, false);
                    cand.receivers.push(tv);
                    placed = true;
                    break;
                  }
                }
              }
              if (!placed) {
                const entry = { callee: null, receivers: [tv], _splitU: splitU };
                buckets.push(entry);
                if (!candidates) { candidates = [entry]; bucketMap.set(splitU.bKey, candidates); }
                else candidates.push(entry);
              }
              continue;
            }
            const bKey = calleeBucketKey(tvCallee);
            let candidates = bucketMap.get(bKey);
            let placed = false;
            if (candidates) {
              for (let bi = 0; bi < candidates.length; bi++) {
                if (!candidates[bi]._splitU && sameCallee(candidates[bi].callee, tvCallee)) {
                  candidates[bi].receivers.push(tv);
                  placed = true;
                  break;
                }
              }
            }
            if (!placed) {
              const entry = { callee: tvCallee, receivers: [tv] };
              buckets.push(entry);
              if (!candidates) { candidates = [entry]; bucketMap.set(bKey, candidates); }
              else candidates.push(entry);
            }
          }
        } finally {
          if (ctx && ctx.step) ctx.step.propProtoDedup = prevCorrDedup;
        }
        for (let bi = 0; bi < buckets.length; bi++) {
          const bk = buckets[bi];
          if (bk._splitU) {
            const parts = [];
            if (bk._splitU.specVal) {
              const svs = D.disjunctVariants(bk._splitU.specVal);
              for (let si = 0; si < svs.length; si++) parts.push(svs[si]);
            }
            if (bk._splitU.unkJp) parts.push(bk._splitU.unkJp);
            if (bk._splitU.unkGen) parts.push(bk._splitU.unkGen);
            bk.callee = parts.length === 1 ? parts[0] : D.disjunct(parts, callee.provenance);
          }
        }
        if (canCorrelate && buckets.length === 0 && throwingThis.length > 0) {
          const nextSt = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
          return D.setReg(nextSt, instr.dest, D.bottom());
        }
        if (canCorrelate && (buckets.length >= 2 || (buckets.length >= 1 && throwingThis.length > 0))) {
          const baseState = D.freezeState(state);
          let outState = null;
          let throwState = null;
          let outVal = null;
          let thrownAcc = null;
          let anyThrew = throwingThis.length > 0;
          let allThrew = true;
          let anyMayThrow = false;
          if (throwingThis.length > 0) {
            throwState = baseState;
            thrownAcc = D.opaque([], 'TypeError', loc);
          }
          const savedInstrThrew = ctx.step.instrThrew;
          for (let bi = 0; bi < buckets.length; bi++) {
            const bk = buckets[bi];
            const bThis = bk.receivers.length === 1
              ? bk.receivers[0]
              : D.joinMany(bk.receivers, ctx.typeDB);
            ctx.step.instrThrew = false;
            const br = await invokeCalleeValue(ctx, baseState, instr, bk.callee, bThis, effectiveArgs, loc);
            if (ctx.step.instrSliced || (br && br.sliced)) {
              ctx.step.instrSliced = true;
              ctx.step.instrThrew = savedInstrThrew;
              return state;
            }
            const bDefThrew = !!(br.threw || ctx.step.instrThrew || D.isDefiniteThrow(br.state));
            if (bDefThrew) {
              anyThrew = true;
              throwState = throwState ? D.joinStates(throwState, br.state, ctx.typeDB) : br.state;
              const bErr = br.thrownValue || D.pendingThrown(br.state) || D.opaque([], 'Error', loc);
              thrownAcc = thrownAcc ? D.join(thrownAcc, bErr, ctx.typeDB) : bErr;
            } else {
              allThrew = false;
              outState = outState ? D.joinStates(outState, br.state, ctx.typeDB) : br.state;
              if (br.mayThrow || D.mayThrow(br.state)) anyMayThrow = true;
              if (br.value && br.value.kind !== D.V.BOTTOM) {
                outVal = outVal ? D.join(outVal, br.value, ctx.typeDB) : br.value;
              }
            }
          }
          ctx.step.instrThrew = savedInstrThrew;
          if (anyThrew && allThrew) {
            const nextSt = markDefiniteThrow(
              ctx, throwState || baseState, thrownAcc || D.opaque([], 'TypeError', loc), loc
            );
            return D.setReg(nextSt, instr.dest, D.bottom());
          }
          let finalSt = outState || baseState;
          if (anyThrew) {
            if (throwState && throwState !== baseState) {
              finalSt = D.joinStates(finalSt, throwState, ctx.typeDB);
            }
            finalSt = D.addPendingThrown(finalSt, thrownAcc || D.opaque([], 'TypeError', loc), ctx.typeDB);
            finalSt = markMayThrow(finalSt);
          } else if (anyMayThrow) {
            finalSt = markMayThrow(finalSt);
          }
          correlatedRes = { state: finalSt, value: outVal || D.concrete(undefined, undefined, loc) };
        }
      }
    }
  }
  const r = correlatedRes || await invokeCalleeValue(ctx, state, instr, callee, thisValue, effectiveArgs, loc);
  if (ctx.step.instrSliced || (r && r.sliced)) {
    ctx.step.instrSliced = true;
    return state;
  }
  let disjIdArgReg = null;
  if (!(instr.spreadIndices && instr.spreadIndices.length > 0) &&
      Array.isArray(instr.args) && instr.dest != null &&
      Array.isArray(callee.variants) && callee.variants.length > 0) {
    let sharedPi = -2;
    for (let vi = 0; vi < callee.variants.length; vi++) {
      const cv = callee.variants[vi];
      if (!cv || cv.kind !== D.V.CLOSURE || !cv.functionId) { sharedPi = -1; break; }
      const cfn = PRIM.getFunctionById(ctx.module, cv.functionId);
      const pi = fnReturnsParamIndex(cfn);
      if (pi < 0) { sharedPi = -1; break; }
      if (sharedPi === -2) sharedPi = pi;
      else if (sharedPi !== pi) { sharedPi = -1; break; }
    }
    if (sharedPi >= 0 && sharedPi < instr.args.length && instr.args[sharedPi] != null &&
        D.getReg(state, instr.args[sharedPi]) === effectiveArgs[sharedPi]) {
      disjIdArgReg = instr.args[sharedPi];
    }
  }
  const finishDisj = (st, val) => {
    let out = D.setReg(st, instr.dest, val);
    if (disjIdArgReg != null && !D.isDefiniteThrow(out)) {
      out = D.propagateDynIdxSameVal(out, disjIdArgReg, instr.dest);
    }
    return out;
  };
  if (r.splitOutputs && r.splitOutputs.length >= 2) {
    ctx.step.callSplitStates = r.splitOutputs.map(o => finishDisj(o.state, o.value));
  }
  return finishDisj(r.state, r.value);
}

function applyCallPostBoundMethod(ctx, state, instr, callee, thisValue, effectiveArgs, loc) {
  // --- Phase C1: walk user function calls ---
  //
  // If the callee resolves to a Closure pointing to a user
  // function in this module, walk that function with the
  // caller's argument values bound to its params. The callee's
  // exit state's return value becomes this call's result.
  //
  // Cycle detection: per D7, the callee's initial state
  // carries a `callStack` list of `(funcId, argsFp)` frames.
  // `D.callStackContains(state, frame)` checks whether this
  // exact (body, args) pair is already on the chain — if so
  // we fall through to the recursion fallback below. Different
  // arg fingerprints for the same body proceed (state-level
  // check, not a ctx-level Set).
  //
  // Sinks fired inside the callee already get appended to
  // ctx.taintFlows because the callee shares ctx with the
  // caller. The callee's per-block path conditions are local
  // to its analysis run; the caller's pathCond at the call
  // site is restored by the worklist's prevPathCond stash
  // when this applyCall returns.
  let calleeFn = null;
  if (callee && callee.kind === D.V.CLOSURE && callee.functionId) {
    calleeFn = PRIM.getFunctionById(ctx.module, callee.functionId);
  } else if (
    instr.calleeName &&
    (!callee || callee.kind === D.V.BOTTOM ||
     (callee.kind === D.V.OPAQUE && !callee.typeName))
  ) {
    // Hoisted-forward-reference or untyped free-reference case:
    // resolve strictly along the lexical ancestor chain so a
    // nested function inside an unrelated scope can never
    // hijack a typed TypeDB global or sibling call.
    calleeFn = resolveUserFunctionByName(ctx, instr.calleeName);
  }
  if (calleeFn && calleeFn.cfg) {
    const r = invokeUserFunction(ctx, state, instr, callee, calleeFn, thisValue, effectiveArgs, loc);
    if (r && typeof r.then === 'function') {
      return r.then((res) => finishUserCallResult(ctx, state, instr, calleeFn, effectiveArgs, res));
    }
    return finishUserCallResult(ctx, state, instr, calleeFn, effectiveArgs, r);
  }

  // --- TypeDB return-type resolution (G3) ---
  //
  // Before falling through to a typeless opaque, see if the
  // TypeDB can tell us the return type and source/label
  // semantics of this call. The IR attached `methodName` /
  // `calleeName` hints at lowering time; we use those to find
  // the descriptor and then `resolveReturnType` to compute the
  // return type (handling the dynamic `{ fromArg, map, default }`
  // form for createElement-style APIs).
  //
  // Three flow paths from the receiver and arguments:
  //
  //   1. The descriptor has `source: 'X'` — the return value
  //      itself is a labeled source (e.g. `decodeURIComponent`
  //      doesn't have this but `crypto.randomUUID` could).
  //      Raise the matching assumption and tag the return.
  //
  //   2. The descriptor has `preservesLabelsFromReceiver: true`
  //      — the return inherits all labels from the receiver
  //      (e.g. `String.prototype.slice` preserves taint).
  //
  //   3. The descriptor has `preservesLabelsFromArg: N` — the
  //      return inherits labels from a specific argument
  //      (e.g. `decodeURIComponent(arg0)` preserves arg0's
  //      labels).
  //
  // The default behaviour (no `preserves*` field) is to NOT
  // inherit argument or receiver labels. This is the standard
  // "function call narrows taint" semantics — pure functions
  // like `parseInt` don't propagate labels even though their
  // arg is tainted. The TypeDB's `sanitizer: true` flag (handled
  // in G5) makes this explicit.
  // Fan out TypeDB resolution across receiver variants. For a
  // Disjunct receiver, each variant has its own typeName and
  // may resolve to a different method descriptor (different
  // return type, different source label, different
  // preservesLabelsFrom* flags). The per-variant return values
  // are combined back into a Disjunct so the per-path type
  // information survives the call.
  let tdbResult = null;
  let tdbDesc = null;
  let tdbCallName = null;
  let tdbMayThrow = false;
  let tdbThrownAcc = null;
  let tdbAllNoThrow = false;
  if (thisValue && thisValue.kind === D.V.DISJUNCT) {
    const perVariantResults = [];
    const perVariantEntries = [];
    let allDefiniteThrow = thisValue.variants.length > 0;
    let allVariantsNoThrow = thisValue.variants.length > 0;
    for (const thisVariant of thisValue.variants) {
      const r = resolveCallReturnViaDB(ctx, state, instr, thisVariant, effectiveArgs, loc, callee, false);
      if (r) {
        if (r.definiteThrow) {
          tdbMayThrow = true;
          allVariantsNoThrow = false;
          const errVal = r.thrownValue || D.opaque([], 'DOMException', loc);
          tdbThrownAcc = tdbThrownAcc ? D.join(tdbThrownAcc, errVal, ctx.typeDB) : errVal;
          continue;
        }
        allDefiniteThrow = false;
        if (r.mayThrow) {
          tdbMayThrow = true;
          allVariantsNoThrow = false;
          if (r.thrownValue) {
            tdbThrownAcc = tdbThrownAcc ? D.join(tdbThrownAcc, r.thrownValue, ctx.typeDB) : r.thrownValue;
          }
        } else if (!r.noThrow) {
          allVariantsNoThrow = false;
        }
        perVariantResults.push(r.value);
        perVariantEntries.push(r);
      } else {
        allDefiniteThrow = false;
        allVariantsNoThrow = false;
      }
    }
    if (allDefiniteThrow && tdbThrownAcc) {
      state = markDefiniteThrow(ctx, state, tdbThrownAcc, loc);
      return D.setReg(state, instr.dest, D.bottom());
    }
    if (perVariantResults.length > 0) {
      tdbResult = perVariantResults.length === 1
        ? perVariantResults[0]
        : D.disjunct(perVariantResults, loc);
      tdbAllNoThrow = allVariantsNoThrow && !tdbMayThrow;
      // Writes from disjunct variants: apply each variant's
      // writes to the state. Soundness over-approximates — a
      // variant whose runtime path isn't actually taken still
      // contributes its writes. This matches how the engine
      // handles other per-variant effects.
      for (const entry of perVariantEntries) {
        state = applyCallWrites(ctx, state, thisValue, effectiveArgs, entry.desc, loc, entry.callName, entry.value);
      }
    }
  } else {
    const r = resolveCallReturnViaDB(ctx, state, instr, thisValue, effectiveArgs, loc, callee, false);
    if (r) {
      if (r.definiteThrow) {
        state = markDefiniteThrow(ctx, state, r.thrownValue || D.opaque([], 'DOMException', loc), loc);
        return D.setReg(state, instr.dest, D.bottom());
      }
      tdbResult = r.value;
      tdbDesc = r.desc;
      tdbCallName = r.callName;
      if (r.mayThrow) {
        tdbMayThrow = true;
        if (r.thrownValue) tdbThrownAcc = r.thrownValue;
      } else if (r.noThrow) {
        tdbAllNoThrow = true;
      }
    }
  }
  if (tdbResult) {
    if (tdbDesc) {
      state = applyCallWrites(ctx, state, thisValue, effectiveArgs, tdbDesc, loc, tdbCallName, tdbResult);
    }
    if (!tdbAllNoThrow) {
      if (tdbMayThrow && tdbThrownAcc) {
        state = D.addPendingThrown(state, tdbThrownAcc, ctx.typeDB);
      } else if (!(tdbDesc && tdbDesc.effect && tdbDesc.effect.kind === 'code-eval')) {
        state = D.addPendingThrown(state, D.opaque([], 'Error', loc), ctx.typeDB);
      }
      state = markMayThrow(state);
    }
    return D.setReg(state, instr.dest, tdbResult);
  }
  // Calling a value that is KNOWN not to be a function is a TypeError.
  // "Known" is the operative word: a callee the engine merely has no
  // model for falls through to the unresolved-call fallback below.
  if (ctx.walk.inRecPass1 > 0 && callee && callee.kind === D.V.BOTTOM) {
    return D.setReg(state, instr.dest, D.bottom());
  }
  if (isDefinitelyNotCallable(ctx, state, instr, callee, thisValue)) {
    state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
    return D.setReg(state, instr.dest, D.bottom());
  }
  // Fallback: truly unresolved callee. We don't know what the
  // function does, so the conservative SOUND behavior is to
  // assume:
  //   1. Any Closure passed as an argument to an unknown external/library
  //      function (e.g. AMD `require(['mod'], fn)`, `define([...], fn)`,
  //      `$(fn)`, `onReady(fn)`) may be invoked — walk it with unlabelled
  //      opaque parameters so sinks, handlers, and calls inside are seen.
  //   2. Any argument's (and reachable heap field's) labels could flow to
  //      the return value AND any argument's assumption chain could carry
  //      forward.
  const reached = collectReachableHeapTaint(
    state, thisValue ? [thisValue, ...effectiveArgs] : effectiveArgs
  );
  const conservativeLabels = reached.labels;
  const conservativeChain = reached.chainIds.slice();
  const unmodelledOwner = (callee && callee.unknownMemberOf) ||
    (instr.methodName && thisValue ? primitiveTypeOfValue(thisValue) : null);
  if (ctx.profiler) {
    profilerRecordOpaqueCall(ctx.profiler, loc, unmodelledOwner ? 'CALL_UNMODELLED' : 'CALL', callee, thisValue, effectiveArgs);
  }
  const a = ctx.assumptions.raise(
    REASONS.OPAQUE_CALL,
    unmodelledOwner
      ? 'call to `' + unmodelledOwner + '.prototype.' + (instr.methodName || callee.unknownMemberName || '?') +
        '`, a built-in member with no model — return value conservatively inherits receiver and argument labels'
      : 'call to unresolved or unanalysed callee — return value conservatively inherits all argument labels',
    loc,
    { chain: conservativeChain.length > 0 ? conservativeChain : undefined }
  );
  conservativeChain.push(a.id);
  const opaqueCbStart = (instr.methodName === 'call' || instr.methodName === 'apply') ? 1 : 0;
  let pendingCallbacks = null;
  for (let ai = opaqueCbStart; ai < effectiveArgs.length; ai++) {
    const av = effectiveArgs[ai];
    if (!av) continue;
    const cbTargets = resolveCallableTargets(ctx, state, av, loc, { listenerObject: false }).targets;
    if (cbTargets.length > 0) {
      if (!pendingCallbacks) pendingCallbacks = [];
      for (let ti = 0; ti < cbTargets.length; ti++) pendingCallbacks.push(cbTargets[ti]);
    }
  }
  if (pendingCallbacks) {
    return (async () => {
      for (let ti = 0; ti < pendingCallbacks.length; ti++) {
        const target = pendingCallbacks[ti];
        await walkCallback(ctx, state, target.closure, loc, null, null, null, null, true, {
          native: target.native,
          thisValue: target.hasBoundThis ? target.thisValue : null,
          boundArgs: target.boundArgs,
          opaqueCallAssumptionId: a.id,
        });
      }
      return finishOpaqueFallbackPostWalk(
        ctx, state, instr, callee, thisValue, effectiveArgs, loc,
        unmodelledOwner, a, conservativeChain, conservativeLabels
      );
    })();
  }
  return finishOpaqueFallbackPostWalk(
    ctx, state, instr, callee, thisValue, effectiveArgs, loc,
    unmodelledOwner, a, conservativeChain, conservativeLabels
  );
}

function finishOpaqueFallbackPostWalk(
  ctx, state, instr, callee, thisValue, effectiveArgs, loc,
  unmodelledOwner, a, conservativeChain, conservativeLabels
) {
  // Tainted data handed to code outside the analysis is recorded as a
  // taint escape. A built-in member that merely lacks a model is not
  // "outside": its result keeps the taint and the flow continues.
  if (!unmodelledOwner) {
    recordCallTaintEscapes(ctx, state, instr, loc, callee, thisValue, effectiveArgs,
      unresolvedCalleeReason(ctx, callee), a.id);
    const argPool = thisValue ? [thisValue, ...effectiveArgs] : effectiveArgs;
    state = applyOpaqueCallArgEffects(ctx, state, argPool, a.id, loc);
  } else if (unmodelledOwner !== 'String' && unmodelledOwner !== 'Number' &&
      unmodelledOwner !== 'Boolean' && unmodelledOwner !== 'Symbol' &&
      unmodelledOwner !== 'BigInt' && unmodelledOwner !== 'Array' &&
      unmodelledOwner !== 'Map' && unmodelledOwner !== 'Set' &&
      unmodelledOwner !== 'WeakMap' && unmodelledOwner !== 'WeakSet' &&
      unmodelledOwner !== 'Date' && unmodelledOwner !== 'RegExp' &&
      unmodelledOwner !== 'Math' && unmodelledOwner !== 'JSON' &&
      unmodelledOwner !== 'Promise' && unmodelledOwner !== 'Error' &&
      unmodelledOwner !== 'ArrayBuffer' && unmodelledOwner !== 'SharedArrayBuffer' &&
      unmodelledOwner !== 'DataView' && unmodelledOwner !== 'Function' &&
      unmodelledOwner !== 'Object' && !unmodelledOwner.endsWith('Array')) {
    state = markDomDocDirty(state);
  }
  state = markMayThrow(state);
  let opaqueRet = D.opaque(conservativeChain, null, loc, conservativeLabels);
  if (callee && callee.kind === D.V.OPAQUE && callee.jsonOrProto &&
      !(ctx && ctx.opaque.jsonOrProtoMutated) &&
      (!thisValue || valueStaysInJsonClosure(state, thisValue, true)) &&
      effectiveArgs.every(av => valueStaysInJsonClosure(state, av, true)) &&
      protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
      protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)) {
    opaqueRet = Object.freeze(Object.assign({}, opaqueRet, { jsonOrProto: true }));
  }
  return D.setReg(state, instr.dest, opaqueRet);
}





// (Cast/await/iteration helpers live in `src/transfer/cast.js`.)

function applyOpaqueInstr(ctx, state, instr) {
  const loc = instrLoc(ctx, instr);
  if (instr.isTryThrowCheck) {
    if (D.isDefiniteThrow(state)) {
      state = D.setDefiniteThrow(state, false);
      return D.setReg(state, instr.dest, D.concrete(true, 'boolean', loc));
    }
    if (D.pendingThrown(state) || D.mayThrow(state)) {
      return D.setReg(state, instr.dest, D.opaque([], 'Boolean', loc));
    }
    return D.setReg(state, instr.dest, D.concrete(false, 'boolean', loc));
  }
  if (instr.isFinallyThrowCheck) {
    if (D.isDefiniteThrow(state)) {
      return D.setReg(state, instr.dest, D.concrete(true, 'boolean', loc));
    }
    return D.setReg(state, instr.dest, D.concrete(false, 'boolean', loc));
  }
  if (instr.isFinallySaveThrow) {
    return D.setReg(state, instr.dest, D.pendingThrown(state) || D.bottom());
  }
  if (instr.isFinallySaveDef) {
    const def = D.isDefiniteThrow(state);
    state = D.setDefiniteThrow(state, false);
    return D.setReg(state, instr.dest,
      def
        ? D.concrete(true, 'boolean', loc)
        : D.concrete(false, 'boolean', loc));
  }
  if (instr.isPostFinallyThrowCheck) {
    const savedDef = instr.savedDefReg != null ? D.getReg(state, instr.savedDefReg) : null;
    const savedThrow = instr.savedThrowReg != null ? D.getReg(state, instr.savedThrowReg) : null;
    const isDef = (savedDef && savedDef.kind === D.V.CONCRETE && savedDef.value === true) ||
      D.isDefiniteThrow(state);
    if (isDef) {
      if (savedThrow && savedThrow.kind !== D.V.BOTTOM) {
        state = D.addPendingThrown(state, savedThrow);
      }
      state = D.setDefiniteThrow(state, true);
      return D.setReg(state, instr.dest, D.concrete(true, 'boolean', loc));
    }
    if (instr.toOuterCatch) {
      if (D.pendingThrown(state) || D.mayThrow(state)) {
        return D.setReg(state, instr.dest, D.opaque([], 'Boolean', loc));
      }
    }
    return D.setReg(state, instr.dest, D.concrete(false, 'boolean', loc));
  }
  if (instr.isRethrowValue) {
    const pending = D.pendingThrown(state);
    const savedThrow = instr.savedThrowReg != null ? D.getReg(state, instr.savedThrowReg) : null;
    const val = pending ||
      ((savedThrow && savedThrow.kind !== D.V.BOTTOM) ? savedThrow : D.opaque([], 'Error', loc));
    return D.setReg(state, instr.dest, val);
  }
  if (instr.isCatchParam) {
    const pending = D.pendingThrown(state);
    state = D.clearThrows(state);
    if (instr.catchClearOnly) return state;
    const rawFb = instr.catchFallbackReg != null ? D.getReg(state, instr.catchFallbackReg) : null;
    // Strip the zero-assumption implicit-error sentinel placed on implicit Phi edges.
    let fb = null;
    if (rawFb && rawFb.kind !== D.V.BOTTOM) {
      if (rawFb.kind === D.V.CONCRETE && rawFb.value === IMPLICIT_ERR_SENTINEL) {
        fb = null;
      } else if (rawFb.kind === D.V.DISJUNCT && Array.isArray(rawFb.variants)) {
        const kept = rawFb.variants.filter(
          v => !(v && v.kind === D.V.CONCRETE && v.value === IMPLICIT_ERR_SENTINEL)
        );
        fb = kept.length === 0 ? null : (kept.length === 1 ? kept[0] : D.disjunct(kept, loc));
      } else {
        fb = rawFb;
      }
    }
    if (pending && pending.kind !== D.V.BOTTOM) {
      const joined = fb ? D.join(fb, pending) : pending;
      return D.setReg(state, instr.dest, joined);
    }
    if (fb) {
      return D.setReg(state, instr.dest, fb);
    }
  }
  if (instr.moduleSpecifier && ctx.typeDB) {
    const modType = TDB.lookupModule(ctx.typeDB, instr.moduleSpecifier);
    if (modType) {
      return D.setReg(state, instr.dest, D.opaque([], modType, loc));
    }
  }
  const a = ctx.assumptions.raise(
    instr.reason || REASONS.UNIMPLEMENTED,
    instr.details || 'opaque value introduced by IR builder',
    loc,
    { affects: instr.affects }
  );
  return D.setReg(state, instr.dest, D.opaque([a.id], null, loc));
}

// --- Capability-Scoped Frozen TransferRegistry ----------------------------
//
// Each transfer submodule registers its exports under a module name and
// receives a strictly scoped read-only Proxy view (`reg.scopedView(name, deps)`)
// restricted to its declared dependency keys. Any access to an undeclared key
// fails loudly at load time, unresolved forward references fail in `finalize()`,
// and `transferModuleGraph` exposes the exact verified submodule dependency DAG.
const _reg = createScopedRegistry('TransferRegistry');

_reg.register('primitives', PRIM);

const {
  classifyBlobMime,
  buildConcreteRegExpValue,
  resolveDomIndexTagSet,
  intersectTagSets,
  resolveSelectorElementTypes,
} = _reg.register('selectors', createSelectors(_reg.scopedView('selectors', [
  'dbType', 'unwrapPromiseValue',
])));

const {
  EPHEMERAL_SOURCE_LABELS,
  DOM_CELL_PREFIX,
  DOM_ROOT_TYPES,
  allocSourceSym,
  recordSourceDelivery,
  instrLoc,
  domCellKey,
  domStateField,
  domCellRead,
  readTypeToSort,
  sourceLabelToReason,
  extractValueFormula,
  attributeTaintSources,
  emitTaintFlow,
  flushEscapedDetachedAnchors,
  maybeEmitSinkFlowForCall,
  resolveCallDescriptor,
  recordCallSite,
  recordDomMutation,
  isDomMutationType,
  recordStringLiteralArgs,
} = _reg.register('sinks', createSinks(_reg.scopedView('sinks', [
  'hasOwn', 'dbRoot', 'dbType', 'unwrapPromiseValue',
  'extractStringCandidates', 'classifyBlobMime',
])));

const {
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
  allocStatefulRegExpCell,
  isMapCell,
  isSetCell,
  isGeneratorCell,
  mapKeyForValue,
  collectSetElements,
  collectMapEntries,
  isCallableValue,
  isClosedShapeCell,
  resolveProxyChain,
  domPoolWrite,
  domAttrFallbackRead,
  canonicalDomCell,
  markDomDocDirty,
} = _reg.register('cells', createCells(_reg.scopedView('cells', [
  'hasOwn', 'dbType', 'siteObjId', 'markEscapedObjIds',
  'stateRegsMentionObjId', 'isObjIdDeadGarbage', 'domCellRead',
  'flushDetachedAnchorFlows', 'flushDetachedAnchorSubtree',
])));

const {
  forInKeys,
  evalObjectHasKey,
  serializeUrlSearchParamsValue,
  evalProtoInstanceof,
  coerceObjectToPrimitive,
  materializeCustomIterable,
  applyBinOp,
  applyUnOp,
} = _reg.register('eval-ops', createEvalOps(_reg.scopedView('eval-ops', [
  'ERROR_CTORS', 'DEFAULT_ITERATOR_METHOD',
  'hasOwn', 'dbType', 'mergeLabelSets', 'unwrapPromiseValue',
  'markMayThrow', 'markDefiniteThrow', 'instrLoc', 'raiseGeneratorThrow',
  'domCellRead', 'extractValueFormula',
  'builtinProtoChain', 'builtinProtoId', 'builtinInstanceTypeOfCtor', 'propLookupForVariant',
  'knownBuiltinCtorProps', 'getFnProtoKeys', 'boundMethodCellKey',
  'strPatternOfKey', 'strPatternMatches',
  'resolveProxyChain', 'invokeCalleeValue', 'isArrayCell', 'inspectArrayCell',
  'isSetCell', 'isGeneratorCell', 'isMapCell',
  'collectSetElements', 'collectMapEntries', 'allocArrayFromValues',
])));

const {
  describeCallee,
  recordTaintEscape,
  recordCallTaintEscapes,
  unresolvedCalleeReason,
  isDefinitelyNotCallable,
  codeEvaluatorOf,
  noteCodeFromData,
  resolveCallReturnViaDB,
  applyCallWrites,
  formulaForValue,
} = _reg.register('typedb-calls', createTypedbCalls(_reg.scopedView('typedb-calls', [
  'RAW_TEXT_TAG_NAMES', 'EPHEMERAL_SOURCE_LABELS', 'hasOwn', 'dbType',
  'mergeLabelSets', 'unwrapPromiseValue', 'collectReachableHeapTaint',
  'iteratedElementTypeForValue', 'siteObjId', 'resolveDomIndexTagSet',
  'intersectTagSets', 'resolveSelectorElementTypes',
  'extractRequiredTopLevelSelectorPredicates', 'isValidCssSelectorList', 'allocSourceSym',
  'recordSourceDelivery', 'domCellKey',
  'domStateField', 'domCellRead', 'readTypeToSort', 'sourceLabelToReason',
  'extractValueFormula', 'attributeTaintSources', 'resolveCallDescriptor',
  'isClosedShapeCell', 'writeHeapField', 'writeHeapMeta', 'domPoolWrite',
  'domAttrFallbackRead', 'domCellSyncAttrWrite', 'domCellDeleteAttr',
  'canonicalDomCell', 'isTrackedDomSubtreeCell', 'domSubtreeInitCell',
  'domSubtreeMutateCell', 'domSubtreeClearChild', 'domSubtreeLinkChild',
  'domExactClearChildren', 'domExactSetChildren',
  'domParsedDocSeedBody', 'invalidateParsedDocCell',
  'readTrackedDomSubtreeHtml', 'domHtmlOfNodeValue',
  'invalidateAllCelDomSubtreeHtml', 'invalidateAttachedCelDomSubtreeHtml',
  'isDetachedCelCell', 'markDomDocDirty',
  'attachDomSubtreeNamedEffects', 'isStaticDocQueryEmpty', 'markDomAttrsDirty',
  'flushDetachedAnchorSubtree',
])));

const {
  PROMISE_METHODS,
  deletePropFromObjectCell,
  applyDeleteProp,
  applyDeleteIndex,
  applyGetProp,
  propLookupForVariant,
  primitiveTypeOfValue,
  builtinProtoId,
  builtinProtoChain,
  lookupUserBuiltinProto,
  highestNumericKey,
  applyGetIndex,
  coerceSinkArgs,
  writePropCore,
  applySetProp,
  applySetIndex,
  applySetGlobal,
  valueStaysInJsonClosure,
  protoCellStaysInJsonClosure,
  verifyJsonEscapedHeapCells,
} = _reg.register('props', createProps(_reg.scopedView('props', [
  'hasOwn', 'dbRoot', 'dbType', 'mergeLabelSets', 'unwrapPromiseValue',
  'accessorClosures', 'CLASS_PROTO_SUFFIX', 'classPrototypeCells',
  'classBodyMember', 'classProtoParentId', 'intrinsicDefaultParentId', 'materializeProtoTargetCell', 'invokeAccessor', 'implicitCallInstr',
  'iteratedElementType', 'iteratedElementTypeForValue',
  'DEFAULT_ITERATOR_METHOD', 'RAW_TEXT_DOM_TYPES', 'RAW_TEXT_TAG_NAMES',
  'markMayThrow', 'markDefiniteThrow',
  'receiverNullishThrowKind', 'coerceObjectToPrimitive',
  'markEscapedObjIds', 'markEscapedArgsValue', 'recordTaintEscape',
  'formulaForValue', 'extractStringCandidates', 'writeHeapCell',
  'allocSourceSym', 'allocChildSym', 'parentScopeFromSym',
  'recordSourceDelivery', 'instrLoc', 'domCellKey', 'domCellRead',
  'readTypeToSort', 'sourceLabelToReason', 'emitTaintFlow', 'flushDetachedAnchorSubtree',
  'maybeEmitSinkFlowForWrite', 'maybeEmitDynamicDomWriteSink',
  'resolveCallDescriptor', 'recordDomMutationForWrite', 'isDomMutationType',
  'recordStringLiteralSetProp', 'maybeRecordInnerHtmlAssignment',
  'isArrayCell', 'collectSetElements', 'collectMapEntries',
  'allocArrayFromValues', 'isClosedShapeCell', 'writeHeapMap',
  'writeHeapField', 'writeHeapMeta', 'isDomStateHolder',
  'domPoolKindOfProp', 'domPoolWrite', 'domStateFallbackRead',
  'domCellSyncDatasetWrite', 'domCellDeleteDatasetKey',
  'isTrackedDomSubtreeCell', 'domSubtreeMutateCell', 'domSubtreeClearChild',
  'domExactClearChildren', 'domExactSetChildren', 'invalidateParsedDocCell',
  'readTrackedDomSubtreeHtml', 'isLiveEmptyDomCollection', 'invalidateAllCelDomSubtreeHtml', 'invalidateAttachedCelDomSubtreeHtml',
  'staticDomAttrsForDomCell', 'markDomAttrsDirty',
  'resolveProxyChain', 'maybeRegisterOnEventHandler', 'replaceHeapCell',
  'invokeCalleeValue', 'siteObjId', 'getFunctionById',
  'coerceTypedArrayWriteVal',
])));

const {
  resolveCallableTargets,
  walkCallbackArgs,
  resolveCaptureValue,
  buildMergedLiveSlots,
  registerEntryPoints,
  walkCallback,
  walkRegisteredCallback,
  buildArgsFingerprint,
  resolveUserFunctionByName,
  unwrapBoundCall,
  wrapPromiseValue,
  promiseBoxFor,
  promiseResolverValues,
  withPromiseBox,
  derivedPromiseBox,
  linkPromisePassThrough,
  promiseResolvedWith,
  settlePromiseBox,
  noteAwaitRead,
  hasStaleAwaitReads,
  promiseBoxRoots,
  invokeAccessor,
  invokeUserFunction,
  dispatchBuiltinBoundMethod,
  maybeRegisterOnEventHandler,
  invokeCalleeValue,
} = _reg.register('interproc', createInterproc(_reg.scopedView('interproc', [
  'hasOwn', 'dbType', 'dbEvent', 'mergeLabelSets', 'unwrapPromiseVariant',
  'unwrapPromiseValue', 'collectReachableHeapTaint', 'getAnalyseFunction',
  'iteratedElementTypeForValue', 'getCapturedSlotKeySet',
  'currentEnvCellId', 'evalObjectHasKey', 'markMayThrow', 'markDefiniteThrow',
  'markEscapedArgsValue', 'recordCallTaintEscapes',
  'unresolvedCalleeReason', 'isNonCallableValue', 'isDefinitelyNotCallable', 'resolveCallReturnViaDB', 'applyCallWrites',
  'siteObjId', 'applyConstructValue', 'getSpreadTail', 'withSpreadTail', 'allocRestArray', 'writeHeapCell',
  'implicitCallInstr',
  'recordSourceDelivery', 'sourceLabelToReason', 'maybeEmitSinkFlowForCall',
  'resolveCallDescriptor', 'isDomMutationType', 'isArrayCell',
  'allocArrayFromValues', 'applyBuiltinMethodCall', 'resolveProxyChain',
  'propLookupForVariant', 'writeHeapMeta',
  'valueStaysInJsonClosure', 'protoCellStaysInJsonClosure', 'cellHasCustomProtoForMeta',
  'resolveOwnKeyRefToken', 'resolveSummaryArrRegToken', 'canonicalSregRoot', 'isObjIdDeadGarbage',
  'applyOpaqueCallArgEffects', 'materializeJsonValue', 'emitTaintFlow', 'replayCachedTaintFlows',
  'allocSourceSym', 'allocChildSym', 'parentScopeFromSym', 'invalidateAllCelDomSubtreeHtml', 'isLiveEmptyDomCollection',
])));

const {
  mergeOpaqueSourceIntoFields,
  enumerableOwnEntries,
  applyObjectSpreadIntoFields,
  collectWebPairEntries,
  applyAlloc,
  applyFunc,
} = _reg.register('alloc', createAlloc(_reg.scopedView('alloc', [
  'hasOwn', 'mergeLabelSets', 'unwrapPromiseValue', 'accessorClosures', 'invokeAccessor',
  'iteratedElementTypeForValue', 'raiseGeneratorThrow', 'markMayThrow', 'implicitCallInstr',
  'extractStringCandidates',
  'currentEnvCellId', 'markEscapedObjIds', 'stateRegsMentionObjId', 'isObjIdDeadGarbage',
  'markEscapedArgsValue', 'siteObjId', 'recordSourceDelivery', 'instrLoc',
  'sourceLabelToReason', 'materializeCustomIterable', 'propLookupForVariant',
  'highestNumericKey', 'collectSetElements', 'collectMapEntries',
  'allocArrayFromValues',
  'resolveProxyChain', 'isArrayCell', 'inspectArrayCell', 'invokeCalleeValue', 'isLiveEmptyDomCollection',
])));

const {
  applyCast,
} = _reg.register('cast', createCast(_reg.scopedView('cast', [
  'hasOwn', 'dbType', 'mergeLabelSets', 'unwrapPromiseValue',
  'iteratedElementType', 'raiseGeneratorThrow',
  'markMayThrow', 'markDefiniteThrow', 'receiverNullishThrowKind',
  'siteObjId', 'recordSourceDelivery', 'instrLoc', 'sourceLabelToReason',
  'forInKeys', 'materializeCustomIterable', 'propLookupForVariant',
  'resolveCallableTargets', 'resolveProxyChain', 'promiseBoxFor', 'promiseResolverValues',
  'noteAwaitRead', 'replaceHeapCell', 'invokeCalleeValue',
  'collectSetElements', 'collectMapEntries', 'allocArrayFromValues',
  'resolveOwnKeyRefToken',
])));

const {
  applyBuiltinOnVariant,
  deepCloneValue,
  serializeConcreteHeapJson,
  isSafeBaseUrlArg,
  constructLiveUrl,
  applyBuiltinGlobalCall,
  applyBuiltinMethodCall,
} = _reg.register('builtins', createBuiltins(_reg.scopedView('builtins', [
  'DEFAULT_ITERATOR_METHOD', 'ERROR_CTORS',
  'PROMISE_METHODS',
  'allocArrayFromValues', 'allocChildSym', 'allocSourceSym', 'allocStatefulRegExpCell', 'applyCallWrites',
  'applyConstructValue', 'buildConcreteRegExpValue', 'builtinInstanceTypeOfCtor', 'builtinProtoId', 'classifyBlobMime', 'tryCompileDynamicFunction',
  'coerceObjectToPrimitive', 'coerceTypedArrayWriteVal', 'collectMapEntries', 'collectReachableHeapTaint',
  'collectSetElements', 'collectWebPairEntries', 'dbType',
  'deletePropFromObjectCell', 'derivedPromiseBox',
  'enumerableOwnEntries', 'evalObjectHasKey', 'expandSpreadArgs',
  'extractStringCandidates', 'extractValueFormula', 'formulaForValue',
  'getSpreadTail', 'hasOwn', 'inspectArrayCell', 'invokeCalleeValue',
  'invokeUserFunction', 'isArrayCell', 'isCallableValue', 'isDefinitelyNotCallable', 'isGeneratorCell', 'isLiveEmptyDomCollection',
  'isMapCell', 'isSetCell', 'isWeakSetCell', 'isStringLikeValue', 'iteratedElementType',
  'iteratedElementTypeForValue', 'linkPromisePassThrough', 'mapKeyForValue', 'weakKeyForValue',
  'isConcretePrim', 'sameValueZero', 'dedupPushSetItem', 'computeSetSize', 'computeMapSize',
  'markDefiniteThrow', 'markMayThrow',
  'materializeCustomIterable', 'maybeEmitDynamicDomWriteSink', 'mergeLabelSets',
  'mergeOpaqueSourceIntoFields', 'parseSimpleCaptureRegex', 'promiseBoxFor',
  'promiseResolvedWith', 'promiseResolverValues', 'propLookupForVariant',
  'resolveDynRef', 'resolveOwnKeyRefToken',
  'raiseGeneratorThrow', 'recordDynamicOpaqueWrite', 'noteOpaquePropWrite', 'recordProtoPollutionWrite', 'recordSourceDelivery', 'replaceHeapCell',
  'resolveCallReturnViaDB', 'resolveProxyChain', 'serializeUrlSearchParamsValue',
  'siteObjId', 'unwrapPromiseValue', 'valueStaysInJsonClosure', 'walkCallback', 'withPromiseBox', 'withSpreadTail',
  'wrapPromiseValue', 'writeHeapCell', 'writeHeapField', 'writePropCore',
])));

const {
  buildErrorObject,
} = _reg.register('construct-es', createConstructEs(_reg.scopedView('construct-es', [
  'ERROR_CTORS', 'hasOwn', 'mergeLabelSets', 'unwrapPromiseValue',
  'wrapPromiseValue', 'collectReachableHeapTaint', 'invokeCalleeValue',
  'buildConcreteRegExpValue', 'allocStatefulRegExpCell', 'isArrayCell', 'isMapCell', 'isSetCell',
  'isGeneratorCell', 'mapKeyForValue', 'weakKeyForValue', 'collectSetElements',
  'collectMapEntries', 'collectWebPairEntries', 'dedupPushSetItem',
  'computeSetSize', 'computeMapSize', 'inspectArrayCell', 'allocArrayFromValues',
  'siteObjId', 'markMayThrow', 'markDefiniteThrow', 'resolveProxyChain',
  'promiseBoxFor', 'promiseResolverValues', 'withPromiseBox', 'settlePromiseBox',
  'writeHeapCell', 'materializeCustomIterable', 'coerceObjectToPrimitive',
  'coerceTypedArrayWriteVal', 'getSpreadTail', 'accessorClosures',
  'evalObjectHasKey', 'propLookupForVariant',
])));

_reg.register('construct-web', createConstructWeb(_reg.scopedView('construct-web', [
  'hasOwn', 'mergeLabelSets', 'unwrapPromiseValue', 'collectReachableHeapTaint',
  'extractValueFormula', 'constructLiveUrl', 'isArrayCell', 'isSetCell',
  'isGeneratorCell', 'collectSetElements', 'inspectArrayCell', 'siteObjId',
  'writeHeapCell', 'materializeCustomIterable',
])));

const {
  applyNew,
  expandSpreadArgs,
  getSpreadTail,
  allocRestArray,
  ctorTypeName,
  adoptBuiltinInstance,
} = _reg.register('construct', createConstruct(_reg.scopedView('construct', [
  'hasOwn', 'unwrapPromiseValue', 'collectReachableHeapTaint', 'instrLoc',
  'getAnalyseFunction', 'buildArgsFingerprint', 'resolveUserFunctionByName',
  'resolveCaptureValue', 'buildMergedLiveSlots', 'readLiveSlotFrame',
  'recordCallSite', 'recordStringLiteralArgs', 'maybeEmitSinkFlowForCall',
  'resolveCallReturnViaDB', 'applyCallWrites', 'invokeCalleeValue',
  'unwrapBoundCall', 'isArrayCell', 'isMapCell', 'isSetCell', 'isGeneratorCell',
  'collectSetElements', 'collectMapEntries', 'collectWebPairEntries',
  'inspectArrayCell', 'allocArrayFromValues', 'siteObjId', 'markMayThrow',
  'markDefiniteThrow', 'resolveProxyChain', 'recordCallTaintEscapes',
  'unresolvedCalleeReason', 'isNonCallableValue', 'replaceHeapCell',
  'writeHeapCell', 'initHeapCell', 'noteCodeFromData',
  'tryCompileDynamicFunction', 'coerceObjectToPrimitive', 'materializeCustomIterable',
  'applyOpaqueCallArgEffects', 'constructEsBuiltin', 'constructWebBuiltin',
  'isDefinitelyNonIterablePrim', 'isLiveEmptyDomCollection', 'resolveCallableTargets', 'walkCallback',
])));

const {
  registry: transferRegistry,
  moduleGraph: transferModuleGraph,
  cycles: transferModuleCycles,
} = _reg.finalize({
  expectedCycles: [['alloc', 'builtins', 'construct', 'construct-es', 'construct-web', 'eval-ops', 'interproc', 'props']],
});

function flushPerIterationSlots(state, fnId, pairs, typeDB, ctx) {
  if (!state || !pairs || pairs.length === 0) return state;
  const envId = currentEnvCellId(state, fnId, ctx);
  const existing = D.overlayGet(state.heap, envId);
  let fields = null;
  for (let i = 0; i < pairs.length; i++) {
    const reg = pairs[i][0];
    const slotKey = pairs[i][1];
    const val = D.getReg(state, reg);
    if (!val || val.kind === D.V.BOTTOM) continue;
    if (!fields) {
      fields = existing && existing.fields ? Object.assign(Object.create(null), existing.fields) : Object.create(null);
    }
    const prev = hasOwn(fields, slotKey) ? fields[slotKey] : null;
    fields[slotKey] = prev ? D.join(prev, val, typeDB) : val;
  }
  if (!fields) return state;
  const nextCell = Object.freeze({
    kind: 'Env',
    fields: Object.freeze(fields),
    proto: null,
    isSummary: true,
  });
  return writeHeapCell(state, envId, nextCell);
}

module.exports = Object.freeze({
  applyInstruction,
  flushPerIterationSlots,
  computeBinOp,
  evalJsBinOp,
  walkRegisteredCallback,
  hasStaleAwaitReads,
  promiseBoxRoots,
  registerEntryPoints,
  flushEscapedDetachedAnchors,
  computeModuleEffectSummaries,
  effectSummaryOf,
  snapshotEpochs,
  epochsChanged,
  transferRegistry,
  transferModuleGraph,
  transferModuleCycles,
});

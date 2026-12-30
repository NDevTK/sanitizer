// transfer/frame-env.js — Explicit per-frame execution environment (FrameEnv)
//
// Centralizes save/restore of every per-call / per-callback / per-constructor
// dynamic execution frame field on `ctx` (path condition, block id, `this`,
// `new.target`, lexical live slots, environment cells, `arguments` array and
// active-argument reference counts, generator yield accumulator, and active
// event-handler context).
//
// Replacing ad-hoc `saved*` variables across `interproc.js` and `construct.js`
// ensures that every call boundary restores the exact same set of frame fields
// and reliably decrements `_activeArgsCount` for `arguments` cells allocated
// in the popped frame. Strictly iterative; zero catch clauses.

'use strict';

/**
 * Canonical list of dynamic per-frame fields stored on `ctx.frame`.
 * @type {readonly string[]}
 */
const FRAME_ENV_KEYS = Object.freeze([
  'path',
  'blockId',
  'fromBlock',
  'activeForInKey',
  'thisValue',
  'newTarget',
  'liveSlots',
  'slotReadLog',
  'branchTestSyms',
  'calleeCalledFns',
  'calleeCalledMemberKeys',
  'calleeCalledUnknownMemberFns',
  'ancRootHeapUsedFns',
  'ancRecFpUsedFns',
  'ancNonCutoffStructFps',
  'ancExtraAncNeededFns',
  'envCells',
  'effectiveArgs',
  'argsIds',
  'generatorYields',
  'handlerContext',
  'callbackTrigger',
  'restEntry',
  'sameValRegPairs',
  'deadGcObjIds',
  'unaliasedObjIds',
  'stackAllocObjIds',
  'recvAllocObjIds',
  'usedRecvAllowDeepFalse',
  'siteAllocDepthFns',
  'siteCtxFlags',
  'usedEnvCellFns',
  'taintReachChecks',
  'shrunkArrLength',
  'lenReadShrinkEpoch',
  'recencyPreHeap',
  'recencyAllocs',
  'recencyCleanHeaps',
  'rolledOverRecencyIds',
  'discardReturn',
  'saveOnlyRegOrigin',
  'blockStrongOverwritten',
  'observedPromiseBox',
  'observedSingletonId',
  'emittedFlows',
  'emittedFlowCalls',
]);

/**
 * @typedef {object} FrameEnvSnapshot
 * @property {object | null | undefined} path
 * @property {string | null | undefined} blockId
 * @property {string | null | undefined} fromBlock
 * @property {string | null | undefined} activeForInKey
 * @property {object | null | undefined} thisValue
 * @property {object | null | undefined} newTarget
 * @property {object | null | undefined} liveSlots
 * @property {Set<string> | null | undefined} slotReadLog
 * @property {Set<string> | null | undefined} branchTestSyms
 * @property {Set<string> | null | undefined} calleeCalledFns
 * @property {Set<string> | null | undefined} calleeCalledMemberKeys
 * @property {Set<string> | null | undefined} calleeCalledUnknownMemberFns
 * @property {Set<string> | null | undefined} ancRootHeapUsedFns
 * @property {Set<string> | null | undefined} ancRecFpUsedFns
 * @property {Map<string, Set<string>> | null | undefined} ancNonCutoffStructFps
 * @property {Set<string> | null | undefined} ancExtraAncNeededFns
 * @property {object | null | undefined} envCells
 * @property {Array<object> | null | undefined} effectiveArgs
 * @property {Array<string> | null | undefined} argsIds
 * @property {object | null | undefined} generatorYields
 * @property {object | null | undefined} handlerContext
 * @property {object | null | undefined} callbackTrigger
 * @property {object | null | undefined} restEntry
 * @property {Set<string> | null | undefined} sameValRegPairs
 * @property {Set<string> | null | undefined} deadGcObjIds
 * @property {Set<string> | null | undefined} unaliasedObjIds
 * @property {Set<string> | null | undefined} stackAllocObjIds
 * @property {Map<string, Set<string>> | null | undefined} recvAllocObjIds
 * @property {boolean} usedRecvAllowDeepFalse
 * @property {Set<string> | null | undefined} siteAllocDepthFns
 * @property {number} siteCtxFlags
 * @property {Set<string> | null | undefined} usedEnvCellFns
 * @property {Map<string, { roots: Array<string>, stopIds: Array<string> | null }> | null | undefined} taintReachChecks
 * @property {boolean} shrunkArrLength
 * @property {Map<string, number> | null | undefined} lenReadShrinkEpoch
 * @property {object | null | undefined} recencyPreHeap
 * @property {Map<string, string> | null | undefined} recencyAllocs
 * @property {Map<string, object> | null | undefined} recencyCleanHeaps
 * @property {Set<string> | null | undefined} rolledOverRecencyIds
 * @property {boolean} discardReturn
 * @property {boolean} observedPromiseBox
 * @property {boolean} observedSingletonId
 * @property {Array<object> | null | undefined} emittedFlows
 * @property {number} emittedFlowCalls
 * @property {boolean} _ownsFrameArgs
 */

/**
 * Snapshot the current dynamic frame fields on `ctx.frame` and install every
 * key explicitly provided on `patch`. Because `ctx.frame` is sealed, passing
 * any unknown key in `patch` throws immediately in strict mode.
 *
 * When `patch` owns a fresh `arguments` scope (`argsIds` present on `patch`,
 * typically `null`), `popFrameEnv` will decrement `ctx.walk.activeArgsCount`
 * for any `arguments` heap cell ids allocated while this frame was active.
 *
 * @param {object} ctx
 * @param {Partial<FrameEnvSnapshot>} [patch]
 * @returns {FrameEnvSnapshot}
 */
function pushFrameEnv(ctx, patch) {
  const frame = ctx.frame;
  const ownsFrameArgs = !!(patch && Object.prototype.hasOwnProperty.call(patch, 'argsIds'));
  const saved = {
    path: frame.path,
    blockId: frame.blockId,
    fromBlock: frame.fromBlock,
    activeForInKey: frame.activeForInKey,
    thisValue: frame.thisValue,
    newTarget: frame.newTarget,
    liveSlots: frame.liveSlots,
    slotReadLog: frame.slotReadLog,
    branchTestSyms: frame.branchTestSyms,
    calleeCalledFns: frame.calleeCalledFns,
    calleeCalledMemberKeys: frame.calleeCalledMemberKeys,
    calleeCalledUnknownMemberFns: frame.calleeCalledUnknownMemberFns,
    ancRootHeapUsedFns: frame.ancRootHeapUsedFns,
    ancRecFpUsedFns: frame.ancRecFpUsedFns,
    ancNonCutoffStructFps: frame.ancNonCutoffStructFps,
    ancExtraAncNeededFns: frame.ancExtraAncNeededFns,
    envCells: frame.envCells,
    effectiveArgs: frame.effectiveArgs,
    argsIds: frame.argsIds,
    generatorYields: frame.generatorYields,
    handlerContext: frame.handlerContext,
    callbackTrigger: frame.callbackTrigger,
    restEntry: frame.restEntry,
    sameValRegPairs: frame.sameValRegPairs,
    deadGcObjIds: frame.deadGcObjIds,
    unaliasedObjIds: frame.unaliasedObjIds,
    stackAllocObjIds: frame.stackAllocObjIds,
    recvAllocObjIds: frame.recvAllocObjIds,
    usedRecvAllowDeepFalse: !!frame.usedRecvAllowDeepFalse,
    siteAllocDepthFns: frame.siteAllocDepthFns,
    siteCtxFlags: frame.siteCtxFlags || 0,
    usedEnvCellFns: frame.usedEnvCellFns,
    taintReachChecks: frame.taintReachChecks,
    shrunkArrLength: !!frame.shrunkArrLength,
    lenReadShrinkEpoch: frame.lenReadShrinkEpoch,
    recencyPreHeap: frame.recencyPreHeap,
    recencyAllocs: frame.recencyAllocs,
    recencyCleanHeaps: frame.recencyCleanHeaps,
    rolledOverRecencyIds: frame.rolledOverRecencyIds,
    discardReturn: !!frame.discardReturn,
    saveOnlyRegOrigin: frame.saveOnlyRegOrigin,
    blockStrongOverwritten: frame.blockStrongOverwritten,
    observedPromiseBox: !!frame.observedPromiseBox,
    observedSingletonId: !!frame.observedSingletonId,
    emittedFlows: frame.emittedFlows,
    emittedFlowCalls: frame.emittedFlowCalls || 0,
    _ownsFrameArgs: ownsFrameArgs,
  };
  if (patch) {
    for (const k in patch) {
      if (Object.prototype.hasOwnProperty.call(patch, k)) {
        frame[k] = patch[k];
      }
    }
  }
  return saved;
}

/**
 * Restore a previously pushed `FrameEnvSnapshot` onto `ctx.frame`, releasing
 * any active `arguments` cell reference counts accumulated in the popped frame.
 *
 * @param {object} ctx
 * @param {FrameEnvSnapshot} saved
 */
function popFrameEnv(ctx, saved) {
  if (!saved) return;
  const frame = ctx.frame;
  if (saved._ownsFrameArgs && frame.argsIds && ctx.walk && ctx.walk.activeArgsCount) {
    for (let i = 0; i < frame.argsIds.length; i++) {
      const aid = frame.argsIds[i];
      const prevCount = ctx.walk.activeArgsCount.get(aid) || 0;
      if (prevCount <= 1) ctx.walk.activeArgsCount.delete(aid);
      else ctx.walk.activeArgsCount.set(aid, prevCount - 1);
    }
  }
  for (let i = 0; i < FRAME_ENV_KEYS.length; i++) {
    const k = FRAME_ENV_KEYS[i];
    frame[k] = saved[k];
  }
}

/**
 * Execute `fn` inside a pushed `FrameEnv` and unconditionally restore the
 * previous frame on completion or throw (via `try / finally`, zero catches).
 *
 * @template T
 * @param {object} ctx
 * @param {Partial<FrameEnvSnapshot>} patch
 * @param {() => Promise<T> | T} fn
 * @returns {Promise<T>}
 */
async function withFrameEnv(ctx, patch, fn) {
  const saved = pushFrameEnv(ctx, patch);
  try {
    return await fn();
  } finally {
    popFrameEnv(ctx, saved);
  }
}

module.exports = {
  FRAME_ENV_KEYS,
  pushFrameEnv,
  popFrameEnv,
  withFrameEnv,
};

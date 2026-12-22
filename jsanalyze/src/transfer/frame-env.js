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
 * Canonical list of dynamic per-frame fields stored on the transfer context.
 * @type {readonly string[]}
 */
const FRAME_ENV_KEYS = Object.freeze([
  'currentPath',
  'currentBlockId',
  '_currentFromBlock',
  '_activeForInKey',
  '_currentThisValue',
  '_currentNewTarget',
  '_liveSlots',
  '_slotReadLog',
  '_branchTestSyms',
  '_calleeCalledFns',
  '_ancRootHeapUsedFns',
  '_envCells',
  '_currentEffectiveArgs',
  '_frameArgsIds',
  '_currentGeneratorYields',
  '_currentHandlerContext',
  '_currentRestEntry',
  '_sameValRegPairs',
  '_deadGcObjIds',
  '_stackAllocObjIds',
  '_frameShrunkArrLength',
  '_lenReadShrinkEpoch',
]);

/**
 * @typedef {object} FrameEnvSnapshot
 * @property {object | null | undefined} currentPath
 * @property {string | null | undefined} currentBlockId
 * @property {string | null | undefined} _currentFromBlock
 * @property {string | null | undefined} _activeForInKey
 * @property {object | null | undefined} _currentThisValue
 * @property {object | null | undefined} _currentNewTarget
 * @property {object | null | undefined} _liveSlots
 * @property {Set<string> | null | undefined} _slotReadLog
 * @property {Set<string> | null | undefined} _branchTestSyms
 * @property {Set<string> | null | undefined} _calleeCalledFns
 * @property {Set<string> | null | undefined} _ancRootHeapUsedFns
 * @property {object | null | undefined} _envCells
 * @property {Array<object> | null | undefined} _currentEffectiveArgs
 * @property {Array<string> | null | undefined} _frameArgsIds
 * @property {object | null | undefined} _currentGeneratorYields
 * @property {object | null | undefined} _currentHandlerContext
 * @property {object | null | undefined} _currentRestEntry
 * @property {Set<string> | null | undefined} _sameValRegPairs
 * @property {Set<string> | null | undefined} _deadGcObjIds
 * @property {Set<string> | null | undefined} _stackAllocObjIds
 * @property {boolean} _frameShrunkArrLength
 * @property {Map<string, number> | null | undefined} _lenReadShrinkEpoch
 * @property {boolean} _ownsFrameArgs
 */

/**
 * Snapshot the current dynamic frame fields on `ctx` and install every key
 * explicitly provided on `patch`.
 *
 * When `patch` owns a fresh `arguments` scope (`_frameArgsIds` present on
 * `patch`, typically `null`), `popFrameEnv` will decrement `_activeArgsCount`
 * for any `arguments` heap cell ids allocated while this frame was active.
 *
 * @param {object} ctx
 * @param {Partial<FrameEnvSnapshot>} [patch]
 * @returns {FrameEnvSnapshot}
 */
function pushFrameEnv(ctx, patch) {
  const ownsFrameArgs = !!(patch && Object.prototype.hasOwnProperty.call(patch, '_frameArgsIds'));
  const saved = {
    currentPath: ctx.currentPath,
    currentBlockId: ctx.currentBlockId,
    _currentFromBlock: ctx._currentFromBlock,
    _activeForInKey: ctx._activeForInKey,
    _currentThisValue: ctx._currentThisValue,
    _currentNewTarget: ctx._currentNewTarget,
    _liveSlots: ctx._liveSlots,
    _slotReadLog: ctx._slotReadLog,
    _branchTestSyms: ctx._branchTestSyms,
    _calleeCalledFns: ctx._calleeCalledFns,
    _ancRootHeapUsedFns: ctx._ancRootHeapUsedFns,
    _envCells: ctx._envCells,
    _currentEffectiveArgs: ctx._currentEffectiveArgs,
    _frameArgsIds: ctx._frameArgsIds,
    _currentGeneratorYields: ctx._currentGeneratorYields,
    _currentHandlerContext: ctx._currentHandlerContext,
    _currentRestEntry: ctx._currentRestEntry,
    _sameValRegPairs: ctx._sameValRegPairs,
    _deadGcObjIds: ctx._deadGcObjIds,
    _stackAllocObjIds: ctx._stackAllocObjIds,
    _frameShrunkArrLength: !!ctx._frameShrunkArrLength,
    _lenReadShrinkEpoch: ctx._lenReadShrinkEpoch,
    _ownsFrameArgs: ownsFrameArgs,
  };
  if (patch) {
    for (let i = 0; i < FRAME_ENV_KEYS.length; i++) {
      const k = FRAME_ENV_KEYS[i];
      if (Object.prototype.hasOwnProperty.call(patch, k)) {
        ctx[k] = patch[k];
      }
    }
  }
  return saved;
}

/**
 * Restore a previously pushed `FrameEnvSnapshot` onto `ctx`, releasing any
 * active `arguments` cell reference counts accumulated in the popped frame.
 *
 * @param {object} ctx
 * @param {FrameEnvSnapshot} saved
 */
function popFrameEnv(ctx, saved) {
  if (!saved) return;
  if (saved._ownsFrameArgs && ctx._frameArgsIds && ctx.walk && ctx.walk.activeArgsCount) {
    for (let i = 0; i < ctx._frameArgsIds.length; i++) {
      const aid = ctx._frameArgsIds[i];
      const prevCount = ctx.walk.activeArgsCount.get(aid) || 0;
      if (prevCount <= 1) ctx.walk.activeArgsCount.delete(aid);
      else ctx.walk.activeArgsCount.set(aid, prevCount - 1);
    }
  }
  for (let i = 0; i < FRAME_ENV_KEYS.length; i++) {
    const k = FRAME_ENV_KEYS[i];
    ctx[k] = saved[k];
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

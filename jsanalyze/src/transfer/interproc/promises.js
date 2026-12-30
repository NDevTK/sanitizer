// transfer/interproc/promises.js — Promise box tracking, reaction chaining,
// await-read staleness detection, and settlement helpers extracted from
// transfer/interproc.js.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { REASONS } = require('../../assumptions.js');
const { checkBudget } = require('../../pipeline/context.js');
const { pushFrameEnv, popFrameEnv } = require('../frame-env.js');

function createPromiseHelpers(deps, hooks) {
  const {
    unwrapPromiseVariant, siteObjId, propLookupForVariant,
  } = deps;
  const { invokeCalleeValue } = hooks;

  function wrapPromiseValue(val, loc, rejVal) {
    if (!val && rejVal) {
      const wrapped = D.opaque(rejVal.assumptionIds || [], 'Promise', loc);
      return Object.freeze(Object.assign({}, wrapped, { rejectionValue: rejVal }));
    }
    const v = val || D.concrete(undefined, undefined, loc);
    if (v.typeName === 'Promise' && (v.resolutionValue || v.rejectionValue || v.innerType)) {
      if (rejVal) {
        const nextRej = v.rejectionValue ? D.join(v.rejectionValue, rejVal) : rejVal;
        return Object.freeze(Object.assign({}, v, { rejectionValue: nextRej }));
      }
      return v;
    }
    let wrapped = D.opaque(v.assumptionIds || [], 'Promise', loc, v.labels);
    if (v.formula) wrapped = D.withFormula(wrapped, v.formula);
    if (v.sanitizedFor && v.labels && v.labels.size > 0) {
      wrapped = D.withSanitizedFor(wrapped, v.sanitizedFor);
    }
    const extra = { resolutionValue: v };
    if (rejVal) extra.rejectionValue = rejVal;
    return Object.freeze(Object.assign({}, wrapped, extra));
  }

  // --- Promise boxes -----------------------------------------------------------
  //
  // A promise created by `new Promise(executor)` (or
  // `Promise.withResolvers()`, or `.then()` on such a promise) is
  // settled by calling its resolver functions — and those are
  // first-class values: stored, passed to `setTimeout`, called from an
  // XHR `onload` three callbacks later. The value the promise resolves
  // to is therefore not known where the promise is created.
  //
  // Each such promise owns a BOX, keyed by its allocation site so that
  // re-walking the site (loop, callback fixpoint) finds the same box.
  // The box holds the JOIN of every value any call of its resolve /
  // reject function has passed, wherever that call happened. That is a
  // flow-insensitive summary, sound because it only grows. The promise
  // value and both resolver values point at the box, and reads of the
  // promise (`await`, `.then` reactions, property access through
  // `unwrapPromiseValue`) consult it at the time of the read.
  //
  // Late resolution is handled by the whole-program fixpoint:
  //   * a `.then` / `.catch` reaction is a registered callback whose
  //     parameter is read from the box each time it is walked;
  //   * the callback's return value settles the DERIVED promise's box,
  //     so chains propagate;
  //   * `ctx.epochs.promise` counts box growth, and the driver keeps
  //     iterating while it changes (and re-walks the top level when a
  //     top-level `await` read a box that later grew).
  function promiseBoxFor(ctx, key, sites) {
    if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
    let box = ctx.events.promiseResolveBoxes.get(key);
    if (!box) {
      box = {
        key,
        value: null,
        rejected: null,
        onFulfilled: [],
        onRejected: [],
        fired: new Set(),
        passFulfil: [],     // boxes that adopt this box's fulfilment unchanged
        passReject: [],     // boxes that adopt this box's rejection unchanged
        sites: sites ? new Set(sites) : new Set(),
        _activeSettling: 0,
        _widenedCycle: false,
      };
      ctx.events.promiseResolveBoxes.set(key, box);
    } else if (sites) {
      for (const s of sites) box.sites.add(s);
    }
    return box;
  }

  function promiseResolverValues(box, loc) {
    const resolveFn = Object.freeze(Object.assign({},
      D.opaque([], 'Function', loc),
      { _promiseResolveToken: box.key, entityId: 'pres:' + box.key }
    ));
    const rejectFn = Object.freeze(Object.assign({},
      D.opaque([], 'Function', loc),
      { _promiseRejectToken: box.key, entityId: 'prej:' + box.key }
    ));
    return { resolveFn, rejectFn };
  }

  // Attach `box` to a promise value (each variant of a Disjunct).
  function withPromiseBox(val, box, loc) {
    const attach = (v) => {
      const base = (v && v.kind === D.V.OPAQUE && v.typeName === 'Promise')
        ? v
        : wrapPromiseValue(v, loc);
      return Object.freeze(Object.assign({}, base, { _promiseBox: box, entityId: 'pbox:' + box.key }));
    };
    if (!val || val.kind === D.V.BOTTOM) return attach(D.opaque([], 'Promise', loc));
    if (val.kind === D.V.DISJUNCT && Array.isArray(val.variants)) {
      let acc = null;
      for (const v of val.variants) {
        const a = attach(v);
        acc = acc ? D.join(acc, a) : a;
      }
      return acc;
    }
    return attach(val);
  }

  // The box a `then` / `catch` call on a boxed promise
  // settles: one per (parent box, call site), folding cyclic chains
  // (`p = p.then(...)` across loops or callbacks) to a canonical
  // per-site box so the set of promise boxes stays strictly finite.
  function derivedPromiseBox(ctx, parentBox, instr) {
    const siteTag = String(instr && instr._id != null ? instr._id : '?');
    if (parentBox && parentBox.sites && parentBox.sites.has(siteTag)) {
      const cyc = promiseBoxFor(ctx, 'then@' + siteTag, [siteTag]);
      cyc._widenedCycle = true;
      return cyc;
    }
    const nextSites = new Set(parentBox && parentBox.sites ? parentBox.sites : null);
    nextSites.add(siteTag);
    return promiseBoxFor(ctx, 'then:' + parentBox.key + '@' + siteTag, nextSites);
  }

  function linkPromisePassThrough(ctx, from, to, kind) {
    if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
    const list = kind === 'reject' ? from.passReject : from.passFulfil;
    if (from === to || list.indexOf(to) !== -1) return;
    list.push(to);
  }

  // The user-defined `then` method of a heap object (a "thenable"), or
  // null. Promises of the engine's own are not heap objects.
  function userThenOf(ctx, state, v, loc) {
    if (!v || v.kind !== D.V.OBJECT || !v.objId) return null;
    const cell = D.overlayGet(state.heap, v.objId);
    if (!cell || !cell.fields) return null;
    const thenVal = propLookupForVariant(ctx, state, v, { propName: 'then' }, loc);
    if (!thenVal) return null;
    const callables = D.disjunctVariants(thenVal).filter(x => x && (x.kind === D.V.CLOSURE || x.boundCall));
    if (callables.length === 0) return null;
    return callables.length === 1 ? callables[0] : D.disjunct(callables, loc);
  }

  // A promise resolved with `value` where `value` is, or may be, a user
  // thenable (`Promise.resolve(th)`, `return th` from an async
  // function): the promise adopts the thenable — its `then` is called
  // with the promise's resolving functions. Returns `{ state, value }`
  // with a boxed promise, or null when no variant of `value` is a
  // thenable and the ordinary representation applies.
  function promiseResolvedWith(ctx, state, instr, value, loc, tag) {
    if (!value || value.kind === D.V.BOTTOM) return null;
    if (!D.disjunctVariants(value).some(v => userThenOf(ctx, state, v, loc))) return null;
    const box = promiseBoxFor(ctx, siteObjId(ctx, state, instr, tag || 'thn'));
    return settlePromiseBox(ctx, state, instr, box, false, value, loc)
      .then((st) => ({ state: st, value: withPromiseBox(null, box, loc) }));
  }

  // settlePromiseBox — record that `box` may be resolved (or rejected)
  // with `val`, then run whatever is already waiting on it. Returns
  // the state after any reactions it ran. Resolving with a promise
  // adopts that promise's own outcome.
  async function settlePromiseBox(ctx, state, instr, box, isReject, val, loc) {
    if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
    const work = [{ box, isReject, val }];
    const linked = new Set();
    const settledInCall = new Set();
    while (work.length > 0) {
      if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
      const item = work.pop();
      const b = item.box;
      let v = item.val || D.concrete(undefined, undefined, loc);
      if (!item.isReject) {
        // Adoption: `resolve(otherPromise)`.
        const pvs = D.disjunctVariants(v);
        let plain = null;
        let adopted = false;
        for (const pv of pvs) {
          if (pv && pv.kind === D.V.OPAQUE && pv.typeName === 'Promise' &&
              (pv.resolutionValue || pv.rejectionValue || pv._promiseBox || pv.innerType)) {
            adopted = true;
            if (pv.resolutionValue) work.push({ box: b, isReject: false, val: pv.resolutionValue });
            if (pv.rejectionValue) work.push({ box: b, isReject: true, val: pv.rejectionValue });
            if (pv._promiseBox && pv._promiseBox !== b) {
              const src = pv._promiseBox;
              linkPromisePassThrough(ctx, src, b, 'fulfil');
              linkPromisePassThrough(ctx, src, b, 'reject');
              if (src.value) work.push({ box: b, isReject: false, val: src.value });
              if (src.rejected) work.push({ box: b, isReject: true, val: src.rejected });
            }
            if (!pv.resolutionValue && !pv._promiseBox && pv.innerType) {
              work.push({ box: b, isReject: false, val: unwrapPromiseVariant(pv) });
            }
          } else if (pv && userThenOf(ctx, state, pv, loc)) {
            // Adoption of a user thenable: `resolve({ then(res, rej) {…} })`
            // calls its `then` with this promise's resolving functions.
            adopted = true;
            const thenKey = b.key + '|' + pv.objId;
            if (!linked.has(thenKey)) {
              linked.add(thenKey);
              const fns = promiseResolverValues(b, loc);
              const tr = await invokeCalleeValue(ctx, state, instr, userThenOf(ctx, state, pv, loc), pv,
                [fns.resolveFn, fns.rejectFn], loc);
              state = tr.state;
            }
          } else if (pv) {
            plain = plain ? D.join(plain, pv) : pv;
          }
        }
        if (adopted) {
          if (!plain) continue;
          v = plain;
        }
      }
      const slot = item.isReject ? 'rejected' : 'value';
      const prev = b[slot];
      const slotTag = b.key + ':' + slot;
      const shouldWiden = !!(prev && (
        ctx.walk.callbackFixpointWidening ||
        (b._activeSettling || 0) > 0 ||
        b._widenedCycle ||
        settledInCall.has(slotTag)
      ));
      settledInCall.add(slotTag);
      const next = prev
        ? (shouldWiden ? D.widen(prev, v, ctx.typeDB) : D.join(prev, v, ctx.typeDB))
        : v;
      const grew = !prev || !D.leq(next, prev, ctx.typeDB, null, true);
      if (grew) {
        b[slot] = next;
        ctx.epochs.promise = (ctx.epochs.promise || 0) + 1;
        if (shouldWiden && ctx.assumptions) {
          ctx.assumptions.raise(
            REASONS.LOOP_WIDENING,
            'promise settlement slot "' + b.key + '.' + slot + '" widened to guarantee lattice termination',
            loc || { file: (ctx.module && ctx.module.name) || '<input>', line: 0, col: 0, pos: 0 }
          );
        }
      } else if (prev && next !== prev) {
        // Semantically subsumed: keep merged assumptionIds without advancing _promiseEpoch.
        const mergedIds = D.unionAssumptionIds ? D.unionAssumptionIds(prev, next) : null;
        if (mergedIds && mergedIds !== prev.assumptionIds) {
          b[slot] = Object.freeze(Object.assign({}, prev, { assumptionIds: mergedIds }));
        }
      }
      // Reactions registered before this settlement run now, in the
      // settling job's state (their own walk as registered callbacks
      // covers the rest).
      const waiters = item.isReject ? b.onRejected : b.onFulfilled;
      if (waiters && waiters.length > 0) {
        const vfp = D.valueFingerprint(b[slot]);
        b._activeSettling = (b._activeSettling || 0) + 1;
        try {
          for (let wi = 0; wi < waiters.length; wi++) {
            if (ctx.budget && checkBudget(ctx.budget, null, null, false)) break;
            const w = waiters[wi];
            const fireKey = (item.isReject ? 'R:' : 'F:') + wi + ':' + vfp;
            if (b.fired.has(fireKey)) continue;
            b.fired.add(fireKey);
            const wLoc = w.loc || loc;
            const savedW = pushFrameEnv(ctx, {
              callbackTrigger: Object.freeze({
                phase: 'promise',
                kind: item.isReject ? 'promise-reject' : 'promise-fulfill',
                name: null,
                event: null,
                calleeName: item.isReject ? 'Promise.catch' : 'Promise.then',
                registrationSite: wLoc || null,
              }),
            });
            try {
              const r = await invokeCalleeValue(
                ctx, state, w.instr || instr, w.cb,
                D.concrete(undefined, undefined, wLoc), [b[slot]], wLoc
              );
              state = r.state;
            } finally {
              popFrameEnv(ctx, savedW);
            }
          }
        } finally {
          b._activeSettling--;
        }
      }
      const pass = item.isReject ? b.passReject : b.passFulfil;
      for (let pi = 0; pi < pass.length; pi++) {
        const lk = b.key + '>' + pass[pi].key + ':' + slot + ':' + D.valueFingerprint(b[slot]);
        if (linked.has(lk)) continue;
        linked.add(lk);
        work.push({ box: pass[pi], isReject: item.isReject, val: b[slot] });
      }
    }
    return state;
  }

  // An `await` (which cannot be re-run on its own) read `box`. Remember
  // what it saw while the top-level job was being walked, so the driver
  // can tell whether a later settlement made that read stale.
  function promiseBoxFingerprint(box) {
    return (box.value ? D.valueFingerprint(box.value) : '-') + '/' +
      (box.rejected ? D.valueFingerprint(box.rejected) : '-');
  }

  function noteAwaitRead(ctx, box) {
    if (ctx && ctx.frame) ctx.frame.observedPromiseBox = true;
    if (!ctx.walk.inTopLevelWalk) return;
    if (!ctx.events.awaitReads) ctx.events.awaitReads = new Map();
    ctx.events.awaitReads.set(box, promiseBoxFingerprint(box));
  }

  // True when some promise box awaited during the top-level walk has
  // since been settled with more than that `await` saw.
  function hasStaleAwaitReads(ctx) {
    const reads = ctx.events.awaitReads;
    if (!reads) return false;
    for (const [box, fp] of reads) {
      if (promiseBoxFingerprint(box) !== fp) return true;
    }
    return false;
  }

  // Values the promise boxes keep alive (heap GC roots for the driver).
  function promiseBoxRoots(ctx) {
    const out = [];
    for (const box of ctx.events.promiseResolveBoxes.values()) {
      if (box.value) out.push(box.value);
      if (box.rejected) out.push(box.rejected);
      for (const w of box.onFulfilled) if (w.cb) out.push(w.cb);
      for (const w of box.onRejected) if (w.cb) out.push(w.cb);
    }
    if (ctx.events.channelMessages && ctx.events.channelMessages.size > 0) {
      for (const msgList of ctx.events.channelMessages.values()) {
        for (let mi = 0; mi < msgList.length; mi++) {
          if (msgList[mi] && msgList[mi].evRef) out.push(msgList[mi].evRef);
        }
      }
    }
    return out;
  }

  return {
    wrapPromiseValue,
    promiseBoxFor,
    promiseResolverValues,
    withPromiseBox,
    derivedPromiseBox,
    linkPromisePassThrough,
    userThenOf,
    promiseResolvedWith,
    settlePromiseBox,
    promiseBoxFingerprint,
    noteAwaitRead,
    hasStaleAwaitReads,
    promiseBoxRoots,
  };
}

module.exports = Object.freeze({
  createPromiseHelpers,
});

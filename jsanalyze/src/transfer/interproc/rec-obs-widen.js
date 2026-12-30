// transfer/interproc/rec-obs-widen.js — Tarski recursion fixpoint pass
// observation, subsumption checking, widening, and summary materialization.
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const { cwKeyCouldMatchProp } = require('../props/helpers.js');
const { valueMayBeCallable } = require('../props/json-closure.js');

function createRecPassObs() {
  return {
    ret: null,
    argWrites: new Map(),
    argWriteKeys: new Map(),
    argCallableWriteKeys: new Map(),
    argWriteTargetOids: new Map(),
    argProtoMutated: new Map(),
    argSymMutated: new Map(),
    seenArgKinds: new Map(),
    cells: new Map(),
    unsafeMeta: false,
    hadNormalReturn: false,
  };
}

function cloneRecPassObs(obs) {
  const argProtoMutated = new Map();
  for (const [pi, pm] of obs.argProtoMutated) {
    argProtoMutated.set(pi, {
      protoIds: new Set(pm.protoIds),
      protoUnknown: !!pm.protoUnknown,
      protoOpaque: pm.protoOpaque || null,
      protoUnbounded: !!pm.protoUnbounded,
    });
  }
  const argSymMutated = new Map();
  for (const [pi, sm] of obs.argSymMutated) {
    argSymMutated.set(pi, {
      syms: new Map(sm.syms),
      anySymbol: sm.anySymbol || null,
    });
  }
  const seenArgKinds = new Map();
  for (const [pi, sk] of obs.seenArgKinds) seenArgKinds.set(pi, new Set(sk));
  const argWriteTargetOids = new Map();
  if (obs.argWriteTargetOids) {
    for (const [pi, s] of obs.argWriteTargetOids) argWriteTargetOids.set(pi, new Set(s));
  }
  return {
    ret: obs.ret,
    argWrites: new Map(obs.argWrites),
    argWriteKeys: new Map(obs.argWriteKeys),
    argCallableWriteKeys: new Map(obs.argCallableWriteKeys || []),
    argWriteTargetOids,
    argProtoMutated,
    argSymMutated,
    seenArgKinds,
    cells: new Map(obs.cells),
    unsafeMeta: !!obs.unsafeMeta,
    hadNormalReturn: !!obs.hadNormalReturn,
  };
}

function mergeRecPassObs(dst, src, typeDB) {
  if (!dst || !src) return;
  if (src.unsafeMeta) dst.unsafeMeta = true;
  if (src.hadNormalReturn) dst.hadNormalReturn = true;
  if (src.ret && src.ret.kind !== D.V.BOTTOM) {
    dst.ret = dst.ret ? D.join(dst.ret, src.ret, typeDB) : src.ret;
  }
  for (const [pi, v] of src.argWrites) {
    const pv = dst.argWrites.get(pi);
    dst.argWrites.set(pi, pv ? D.join(pv, v, typeDB) : v);
  }
  for (const [pi, kv] of src.argWriteKeys) {
    const pk = dst.argWriteKeys.get(pi);
    if (kv === null || pk === null) dst.argWriteKeys.set(pi, null);
    else dst.argWriteKeys.set(pi, pk ? D.join(pk, kv, typeDB) : kv);
  }
  if (src.argCallableWriteKeys) {
    if (!dst.argCallableWriteKeys) dst.argCallableWriteKeys = new Map();
    for (const [pi, ck] of src.argCallableWriteKeys) {
      const pck = dst.argCallableWriteKeys.get(pi);
      if (ck === null || pck === null) dst.argCallableWriteKeys.set(pi, null);
      else dst.argCallableWriteKeys.set(pi, pck ? D.join(pck, ck, typeDB) : ck);
    }
  }
  if (src.argWriteTargetOids) {
    if (!dst.argWriteTargetOids) dst.argWriteTargetOids = new Map();
    for (const [pi, s] of src.argWriteTargetOids) {
      let ds = dst.argWriteTargetOids.get(pi);
      if (!ds) { ds = new Set(); dst.argWriteTargetOids.set(pi, ds); }
      for (const oid of s) ds.add(oid);
    }
  }
  for (const [pi, pm] of src.argProtoMutated) {
    let dm = dst.argProtoMutated.get(pi);
    if (!dm) {
      dm = { protoIds: new Set(pm.protoIds), protoUnknown: !!pm.protoUnknown, protoOpaque: pm.protoOpaque || null, protoUnbounded: !!pm.protoUnbounded };
      dst.argProtoMutated.set(pi, dm);
    } else {
      for (const pid of pm.protoIds) dm.protoIds.add(pid);
      if (pm.protoUnknown) dm.protoUnknown = true;
      if (pm.protoUnbounded) { dm.protoUnbounded = true; dm.protoOpaque = null; }
      else if (!dm.protoUnbounded && pm.protoOpaque && pm.protoOpaque.kind !== D.V.BOTTOM) {
        dm.protoOpaque = dm.protoOpaque ? D.join(dm.protoOpaque, pm.protoOpaque, typeDB) : pm.protoOpaque;
      }
    }
  }
  for (const [pi, sm] of src.argSymMutated) {
    let dm = dst.argSymMutated.get(pi);
    if (!dm) {
      dm = { syms: new Map(sm.syms), anySymbol: sm.anySymbol || null };
      dst.argSymMutated.set(pi, dm);
    } else {
      for (const [sk, sv] of sm.syms) {
        const ps = dm.syms.get(sk);
        dm.syms.set(sk, ps ? D.join(ps, sv, typeDB) : sv);
      }
      if (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM) {
        dm.anySymbol = dm.anySymbol ? D.join(dm.anySymbol, sm.anySymbol, typeDB) : sm.anySymbol;
      }
    }
  }
  for (const [pi, sk] of src.seenArgKinds) {
    let dk = dst.seenArgKinds.get(pi);
    if (!dk) { dk = new Set(); dst.seenArgKinds.set(pi, dk); }
    for (const k of sk) dk.add(k);
  }
  for (const [oid, c] of src.cells) {
    const pc = dst.cells.get(oid);
    dst.cells.set(oid, pc ? D.joinObject(pc, c, null, null, { typeDB }, D.join) : c);
  }
}

function collectRecReachableCells(rootVal, heap, outCells, typeDB) {
  if (!rootVal || !heap) return;
  const valStack = [rootVal];
  const seenVals = new Set();
  const seenOids = new Set();
  while (valStack.length > 0) {
    const v = valStack.pop();
    if (!v || v.kind === D.V.BOTTOM || seenVals.has(v)) continue;
    seenVals.add(v);
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) valStack.push(v.variants[i]);
      continue;
    }
    if (v.kind !== D.V.OBJECT || !v.objId || typeof v.objId !== 'string') continue;
    if (v.objId.startsWith('builtin:') || v.objId.startsWith('dom:') || v.objId.startsWith('env:')) continue;
    if (seenOids.has(v.objId)) continue;
    seenOids.add(v.objId);
    const c = D.overlayGetRaw(heap, v.objId);
    if (!c) continue;
    const prev = outCells.get(v.objId);
    outCells.set(v.objId, prev ? D.joinObject(prev, c, null, null, { typeDB }, D.join) : c);
    if (c.fields) {
      for (const k in c.fields) valStack.push(c.fields[k]);
    }
    if (c.symbols) {
      for (const sk in c.symbols) valStack.push(c.symbols[sk]);
    }
    if (c.meta) {
      if (c.meta.any) valStack.push(c.meta.any);
      if (c.meta.computedWrite) valStack.push(c.meta.computedWrite);
      if (c.meta.protoOpaque) valStack.push(c.meta.protoOpaque);
      if (c.meta.opaqueSource) valStack.push(c.meta.opaqueSource);
      if (c.meta.anySymbol) valStack.push(c.meta.anySymbol);
    }
    const ps = D.cellProtos(c);
    for (let pi = 0; pi < ps.length; pi++) {
      if (typeof ps[pi] === 'string' && !ps[pi].startsWith('builtin:') && !seenOids.has(ps[pi])) {
        valStack.push(D.objectRef(ps[pi], null, null));
      }
    }
  }
}

function recordRecPassObservation(obs, preHeap, exitHeap, thisVal, args, retVal, alwaysThrows, typeDB) {
  if (!obs) return;
  if (!alwaysThrows) {
    obs.hadNormalReturn = true;
    if (retVal && retVal.kind !== D.V.BOTTOM) {
      obs.ret = obs.ret ? D.join(obs.ret, retVal, typeDB) : retVal;
      if (exitHeap) collectRecReachableCells(retVal, exitHeap, obs.cells, typeDB);
    }
  }
  const inspectArg = (pi, argVal) => {
    if (!argVal || argVal.kind === D.V.BOTTOM) return;
    const variants = D.disjunctVariants(argVal);
    for (let vi = 0; vi < variants.length; vi++) {
      const vv = variants[vi];
      if (!vv || vv.kind !== D.V.OBJECT || !vv.objId) continue;
      const oid = vv.objId;
      const preC = preHeap ? D.overlayGetRaw(preHeap, oid) : null;
      const postC = exitHeap ? D.overlayGetRaw(exitHeap, oid) : null;
      const rawKind = (preC && preC.kind) || (postC && postC.kind) || null;
      const kind = rawKind === 'object' ? 'Object' : rawKind;
      if (kind) {
        let sk = obs.seenArgKinds.get(pi);
        if (!sk) { sk = new Set(); obs.seenArgKinds.set(pi, sk); }
        sk.add(kind);
      }
      if (!postC || postC === preC) continue;
      const postHasGetters = !!(postC.getters && Object.keys(postC.getters).length > 0);
      const postHasSetters = !!(postC.setters && Object.keys(postC.setters).length > 0);
      const postHasSymGetters = !!(postC.symbolGetters && Object.keys(postC.symbolGetters).length > 0);
      const postHasSymSetters = !!(postC.symbolSetters && Object.keys(postC.symbolSetters).length > 0);
      const protoChanged = preC
        ? (postC.proto !== preC.proto || postC.protos !== preC.protos || postC.protoUnknown !== preC.protoUnknown ||
           D.cellMeta(postC, 'protoOpaque') !== D.cellMeta(preC, 'protoOpaque'))
        : !!(postC.protoUnknown || D.cellMeta(postC, 'protoOpaque'));
      if ((postHasGetters && postC.getters !== (preC && preC.getters)) ||
          (postHasSetters && postC.setters !== (preC && preC.setters)) ||
          (postHasSymGetters && postC.symbolGetters !== (preC && preC.symbolGetters)) ||
          (postHasSymSetters && postC.symbolSetters !== (preC && preC.symbolSetters)) ||
          (D.cellMeta(postC, 'hasAccessor') && !(preC && D.cellMeta(preC, 'hasAccessor')))) {
        obs.unsafeMeta = true;
      }
      if (obs.argSymMutated) {
        const preSyms = (preC && preC.symbols) || null;
        if (postC.symbols && postC.symbols !== preSyms) {
          for (const sk in postC.symbols) {
            const postSv = postC.symbols[sk];
            const preSv = preSyms ? preSyms[sk] : undefined;
            if (postSv && postSv !== preSv && postSv.kind !== D.V.BOTTOM) {
              let sm = obs.argSymMutated.get(pi);
              if (!sm) { sm = { syms: new Map(), anySymbol: null }; obs.argSymMutated.set(pi, sm); }
              const curSv = sm.syms.get(sk);
              sm.syms.set(sk, curSv ? D.join(curSv, postSv, typeDB) : postSv);
              if (exitHeap) collectRecReachableCells(postSv, exitHeap, obs.cells, typeDB);
            }
          }
        }
        const postAnySym = D.cellMeta(postC, 'anySymbol');
        const preAnySym = preC ? D.cellMeta(preC, 'anySymbol') : undefined;
        if (postAnySym && postAnySym !== preAnySym && postAnySym.kind !== D.V.BOTTOM) {
          let sm = obs.argSymMutated.get(pi);
          if (!sm) { sm = { syms: new Map(), anySymbol: null }; obs.argSymMutated.set(pi, sm); }
          sm.anySymbol = sm.anySymbol ? D.join(sm.anySymbol, postAnySym, typeDB) : postAnySym;
          if (exitHeap) collectRecReachableCells(postAnySym, exitHeap, obs.cells, typeDB);
        }
      }
      if (protoChanged && obs.argProtoMutated) {
        let pm = obs.argProtoMutated.get(pi);
        if (!pm) {
          pm = { protoIds: new Set(), protoUnknown: false, protoUnbounded: false, protoOpaque: null };
          obs.argProtoMutated.set(pi, pm);
        }
        if (postC.protoUnknown) pm.protoUnknown = true;
        const postProtos = D.cellProtos(postC);
        for (let ppi = 0; ppi < postProtos.length; ppi++) pm.protoIds.add(postProtos[ppi]);
        const postPO = D.cellMeta(postC, 'protoOpaque');
        if (postC.protoUnknown && !(postPO && postPO.kind !== D.V.BOTTOM)) {
          pm.protoUnbounded = true;
          pm.protoOpaque = null;
        } else if (!pm.protoUnbounded && postPO && postPO.kind !== D.V.BOTTOM) {
          pm.protoOpaque = pm.protoOpaque ? D.join(pm.protoOpaque, postPO, typeDB) : postPO;
          if (exitHeap) collectRecReachableCells(postPO, exitHeap, obs.cells, typeDB);
        }
      }
      let written = null;
      let writtenKey = null;
      let wroteDynKeyUnknown = false;
      let callableKey = null;
      let callableKeyUnknown = false;
      const exitStateRef = exitHeap ? { heap: exitHeap } : null;
      if (postC.fields && (!preC || postC.fields !== preC.fields)) {
        const preF = preC ? preC.fields : null;
        const diffKeys = preF ? D.findFieldMapDiffKeys(preF, postC.fields) : null;
        if (diffKeys !== null) {
          for (let di = 0; di < diffKeys.length; di++) {
            const k = diffKeys[di];
            if (postC.kind === 'Array' && k === 'length') continue;
            if (!Object.prototype.hasOwnProperty.call(postC.fields, k)) continue;
            const postV = postC.fields[k];
            const preV = preF[k];
            if (postV && postV !== preV && postV.kind !== D.V.BOTTOM) {
              written = written ? D.join(written, postV, typeDB) : postV;
              const kv = D.concrete(k, 'string', postC.origin);
              writtenKey = writtenKey ? D.join(writtenKey, kv, typeDB) : kv;
              if (valueMayBeCallable(exitStateRef, postV)) {
                callableKey = callableKey ? D.join(callableKey, kv, typeDB) : kv;
              }
            }
          }
        } else {
          for (const k in postC.fields) {
            if (postC.kind === 'Array' && k === 'length') continue;
            const postV = postC.fields[k];
            const preV = preF ? preF[k] : undefined;
            if (postV && postV !== preV && postV.kind !== D.V.BOTTOM) {
              written = written ? D.join(written, postV, typeDB) : postV;
              const kv = D.concrete(k, 'string', postC.origin);
              writtenKey = writtenKey ? D.join(writtenKey, kv, typeDB) : kv;
              if (valueMayBeCallable(exitStateRef, postV)) {
                callableKey = callableKey ? D.join(callableKey, kv, typeDB) : kv;
              }
            }
          }
        }
      }
      if (postC.meta) {
        for (let mi = 0; mi < 2; mi++) {
          const mk = mi === 0 ? 'any' : 'computedWrite';
          const postM = postC.meta[mk];
          const preM = (preC && preC.meta) ? preC.meta[mk] : undefined;
          if (postM && postM !== preM && postM.kind !== D.V.BOTTOM) {
            written = written ? D.join(written, postM, typeDB) : postM;
            if (mk === 'computedWrite') {
              const cwk = postC.meta.computedWriteKey;
              if (cwk && cwk.kind !== D.V.BOTTOM) {
                writtenKey = writtenKey ? D.join(writtenKey, cwk, typeDB) : cwk;
              } else {
                wroteDynKeyUnknown = true;
              }
              if (valueMayBeCallable(exitStateRef, postM)) {
                if (postC.meta.cwCallableTracked) {
                  const cCk = postC.meta.cwCallableKey;
                  if (cCk && cCk.kind !== D.V.BOTTOM) {
                    callableKey = callableKey ? D.join(callableKey, cCk, typeDB) : cCk;
                  }
                } else if (cwk && cwk.kind !== D.V.BOTTOM) {
                  callableKey = callableKey ? D.join(callableKey, cwk, typeDB) : cwk;
                } else {
                  callableKeyUnknown = true;
                }
              }
            } else if (valueMayBeCallable(exitStateRef, postM)) {
              callableKeyUnknown = true;
            }
          }
        }
      }
      if (written) {
        const prevW = obs.argWrites.get(pi);
        obs.argWrites.set(pi, prevW ? D.join(prevW, written, typeDB) : written);
        if (obs.argWriteTargetOids && typeof oid === 'string' && !oid.startsWith('builtin:')) {
          let ts = obs.argWriteTargetOids.get(pi);
          if (!ts) { ts = new Set(); obs.argWriteTargetOids.set(pi, ts); }
          ts.add(oid);
        }
        if (obs.argWriteKeys) {
          if (wroteDynKeyUnknown) {
            obs.argWriteKeys.set(pi, null);
          } else if (writtenKey && obs.argWriteKeys.get(pi) !== null) {
            const prevK = obs.argWriteKeys.get(pi);
            obs.argWriteKeys.set(pi, prevK ? D.join(prevK, writtenKey, typeDB) : writtenKey);
          }
        }
        if (obs.argCallableWriteKeys && (callableKeyUnknown || callableKey)) {
          if (callableKeyUnknown) {
            obs.argCallableWriteKeys.set(pi, null);
          } else if (obs.argCallableWriteKeys.get(pi) !== null) {
            const prevCk = obs.argCallableWriteKeys.get(pi);
            obs.argCallableWriteKeys.set(pi, prevCk ? D.join(prevCk, callableKey, typeDB) : callableKey);
          }
        }
        if (exitHeap) collectRecReachableCells(written, exitHeap, obs.cells, typeDB);
      }
    }
  };
  if (thisVal) inspectArg(-1, thisVal);
  if (args) {
    for (let ai = 0; ai < args.length; ai++) inspectArg(ai, args[ai]);
  }
}

function normRecCellKind(kind) {
  return kind === 'object' ? 'Object' : kind;
}

function recValueMapSubsumes(newMap, oldMap, typeDB) {
  if (newMap === oldMap || !newMap) return true;
  if (!oldMap) {
    for (const k in newMap) {
      if (newMap[k] && newMap[k].kind !== D.V.BOTTOM) return false;
    }
    return true;
  }
  for (const k in newMap) {
    const nv = newMap[k];
    if (!nv || nv.kind === D.V.BOTTOM) continue;
    const ov = oldMap[k];
    if (!ov || !D.leq(nv, ov, typeDB, null, true)) return false;
  }
  return true;
}

function recCellSubsumes(newCell, oldCell, typeDB, diag) {
  if (newCell === oldCell) return true;
  if (!newCell) return true;
  if (!oldCell) { if (diag) diag.reason = 'missingOldCell'; return false; }
  const newKind = normRecCellKind(newCell.kind);
  const oldKind = normRecCellKind(oldCell.kind);
  if (newKind !== oldKind) { if (diag) diag.reason = 'kind:' + newCell.kind + '!==' + oldCell.kind; return false; }
  const gOk = recValueMapSubsumes(newCell.getters, oldCell.getters, typeDB);
  const sOk = recValueMapSubsumes(newCell.setters, oldCell.setters, typeDB);
  if (!gOk || !sOk) {
    if (diag) diag.reason = 'metaDiff(g=' + (!gOk) + ',s=' + (!sOk) + ')';
    return false;
  }
  if (newCell.protoUnknown && !oldCell.protoUnknown) {
    if (diag) diag.reason = 'metaDiff(pu=true)';
    return false;
  }
  if (newCell.proto !== oldCell.proto || newCell.protos !== oldCell.protos) {
    const newProtos = D.cellProtos(newCell);
    const oldProtos = D.cellProtos(oldCell);
    for (let pi = 0; pi < newProtos.length; pi++) {
      if (oldProtos.indexOf(newProtos[pi]) === -1) {
        if (diag) diag.reason = 'metaDiff(p=true)';
        return false;
      }
    }
  }
  const newPo = newCell.meta && newCell.meta.protoOpaque;
  const oldPo = oldCell.meta && oldCell.meta.protoOpaque;
  const oldUnboundedProto = !!(oldCell.protoUnknown && !oldPo);
  if (newPo && newPo.kind !== D.V.BOTTOM) {
    if (!oldUnboundedProto && (!oldPo || !D.leq(newPo, oldPo, typeDB, null, true))) {
      if (diag) diag.reason = 'meta:protoOpaque';
      return false;
    }
  }
  const oldCwKey = oldCell.meta && oldCell.meta.computedWriteKey;
  if (newCell.fields) {
    for (const k in newCell.fields) {
      const nv = newCell.fields[k];
      if (!nv || nv.kind === D.V.BOTTOM) continue;
      const ov = oldCell.fields ? oldCell.fields[k] : undefined;
      if (ov) {
        if (!D.leq(nv, ov, typeDB, null, true)) { if (diag) diag.reason = 'field:' + k; return false; }
      } else {
        const isArrIdx = (oldKind === 'Array' || oldKind === 'TypedArray' || oldKind === 'Arguments') &&
          /^(?:0|[1-9]\d*)$/.test(k) && Number(k) < 4294967295;
        const anyVal = oldCell.meta && (isArrIdx || oldCell.meta.widened) ? oldCell.meta.any : null;
        const cw = oldCell.meta && oldCell.meta.computedWrite;
        const cwCoversKey = !!(cw && (!oldCwKey || cwKeyCouldMatchProp(oldCwKey, k)) &&
          D.leq(nv, cw, typeDB, null, true));
        const covered = (anyVal && D.leq(nv, anyVal, typeDB, null, true)) || cwCoversKey;
        if (!covered) { if (diag) diag.reason = 'newField:' + k; return false; }
      }
    }
  }
  if (newCell.meta) {
    for (let mi = 0; mi < 2; mi++) {
      const mk = mi === 0 ? 'any' : 'computedWrite';
      const nm = newCell.meta[mk];
      if (!nm || nm.kind === D.V.BOTTOM) continue;
      const om = oldCell.meta ? oldCell.meta[mk] : undefined;
      if (!om || !D.leq(nm, om, typeDB, null, true)) { if (diag) diag.reason = 'meta:' + mk; return false; }
      if (mk === 'computedWrite' && oldCwKey && oldCwKey.kind !== D.V.BOTTOM) {
        const newCwKey = newCell.meta.computedWriteKey;
        if (!newCwKey || newCwKey.kind === D.V.BOTTOM || !D.leq(newCwKey, oldCwKey, typeDB, null, true)) {
          if (diag) diag.reason = 'meta:computedWriteKey';
          return false;
        }
      }
    }
  }
  return true;
}

function recSummarySubsumes(obs, prevSummary, typeDB, diag) {
  if (!obs || !prevSummary || obs.unsafeMeta) {
    if (diag) diag.reason = obs && obs.unsafeMeta ? 'unsafeMeta' : 'noSummary';
    return false;
  }
  if (obs.ret && obs.ret.kind !== D.V.BOTTOM) {
    if (!prevSummary.ret || !D.leq(obs.ret, prevSummary.ret, typeDB, null, true)) {
      if (diag) diag.reason = 'retNotSubsumed';
      return false;
    }
  }
  for (const [pi, v] of obs.argWrites) {
    const pv = prevSummary.argWrites.get(pi);
    if (!pv || !D.leq(v, pv, typeDB, null, true)) {
      if (diag) diag.reason = 'argWrite:' + pi;
      return false;
    }
  }
  if (obs.argCallableWriteKeys) {
    for (const [pi, ck] of obs.argCallableWriteKeys) {
      if (!prevSummary.argCallableWriteKeys || !prevSummary.argCallableWriteKeys.has(pi)) {
        if (diag) diag.reason = 'argCallableWriteKey:' + pi;
        return false;
      }
      const pck = prevSummary.argCallableWriteKeys.get(pi);
      if (pck !== null) {
        if (ck === null || !D.leq(ck, pck, typeDB, null, true)) {
          if (diag) diag.reason = 'argCallableWriteKey:' + pi;
          return false;
        }
      }
    }
  }
  if (obs.argProtoMutated) {
    for (const [pi, pm] of obs.argProtoMutated) {
      const prevPm = prevSummary.argProtoMutated && prevSummary.argProtoMutated.get(pi);
      if (!prevPm) { if (diag) diag.reason = 'argProto:' + pi; return false; }
      if (pm.protoUnknown && !prevPm.protoUnknown) { if (diag) diag.reason = 'argProtoUnknown:' + pi; return false; }
      if (pm.protoUnbounded && !prevPm.protoUnbounded) { if (diag) diag.reason = 'argProtoUnbounded:' + pi; return false; }
      for (const pid of pm.protoIds) {
        if (!prevPm.protoIds.has(pid)) { if (diag) diag.reason = 'argProtoId:' + pi; return false; }
      }
      if (!prevPm.protoUnbounded && pm.protoOpaque && pm.protoOpaque.kind !== D.V.BOTTOM) {
        if (!prevPm.protoOpaque || !D.leq(pm.protoOpaque, prevPm.protoOpaque, typeDB, null, true)) {
          if (diag) diag.reason = 'argProtoOpaque:' + pi;
          return false;
        }
      }
    }
  }
  if (obs.argSymMutated) {
    for (const [pi, sm] of obs.argSymMutated) {
      const prevSm = prevSummary.argSymMutated && prevSummary.argSymMutated.get(pi);
      if (!prevSm) { if (diag) diag.reason = 'argSym:' + pi; return false; }
      for (const [sk, sv] of sm.syms) {
        const psv = prevSm.syms && prevSm.syms.get(sk);
        const coveredByKey = !!(psv && D.leq(sv, psv, typeDB, null, true));
        const coveredByAny = !!(prevSm.anySymbol && prevSm.anySymbol.kind !== D.V.BOTTOM &&
          D.leq(sv, prevSm.anySymbol, typeDB, null, true));
        if (!coveredByKey && !coveredByAny) {
          if (diag) diag.reason = 'argSymKey:' + pi + ':' + sk;
          return false;
        }
      }
      if (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM) {
        if (!prevSm.anySymbol || !D.leq(sm.anySymbol, prevSm.anySymbol, typeDB, null, true)) {
          if (diag) diag.reason = 'argAnySym:' + pi;
          return false;
        }
      }
    }
  }
  for (const [oid, c] of obs.cells) {
    const pc = prevSummary.cells.get(oid);
    if (!pc) {
      if (diag) diag.reason = 'newCell:' + oid;
      return false;
    }
    const cDiag = diag ? { reason: null } : null;
    if (!recCellSubsumes(c, pc, typeDB, cDiag)) {
      if (diag) diag.reason = 'cell:' + oid + ':' + cDiag.reason;
      return false;
    }
  }
  return true;
}

function isEmptyPlainRecCell(c) {
  if (!c) return true;
  if (c.meta && (c.meta.any || c.meta.computedWrite)) return false;
  if (c.fields) {
    for (const k in c.fields) {
      if (c.kind === 'Array' && k === 'length') {
        const lv = c.fields.length;
        if (lv && lv.kind === D.V.CONCRETE && lv.value === 0) continue;
      }
      return false;
    }
  }
  return true;
}

function widenRecSummary(prev, obs, typeDB, widenState) {
  const combineVal = (oldV, newV) => {
    if (!oldV || oldV.kind === D.V.BOTTOM) return newV || null;
    if (!newV || newV.kind === D.V.BOTTOM) return oldV;
    if (D.leq(newV, oldV, typeDB, null, true)) return oldV;
    return D.widen(oldV, newV, typeDB);
  };
  const ret = combineVal(prev.ret, obs.ret);
  const argWrites = new Map();
  for (const [pi, v] of prev.argWrites) argWrites.set(pi, v);
  for (const [pi, v] of obs.argWrites) argWrites.set(pi, combineVal(argWrites.get(pi), v));
  const argWriteKeys = new Map();
  if (prev.argWriteKeys) {
    for (const [pi, k] of prev.argWriteKeys) argWriteKeys.set(pi, k);
  }
  if (obs.argWriteKeys) {
    for (const [pi, k] of obs.argWriteKeys) {
      if (k === null || argWriteKeys.get(pi) === null) argWriteKeys.set(pi, null);
      else argWriteKeys.set(pi, combineVal(argWriteKeys.get(pi), k));
    }
  }
  const argCallableWriteKeys = new Map();
  if (prev.argCallableWriteKeys) {
    for (const [pi, k] of prev.argCallableWriteKeys) argCallableWriteKeys.set(pi, k);
  }
  if (obs.argCallableWriteKeys) {
    for (const [pi, k] of obs.argCallableWriteKeys) {
      if (k === null || argCallableWriteKeys.get(pi) === null) argCallableWriteKeys.set(pi, null);
      else argCallableWriteKeys.set(pi, combineVal(argCallableWriteKeys.get(pi), k));
    }
  }
  const argProtoMutated = new Map();
  const mergePm = (pi, pm) => {
    const pmUnbounded = !!(pm.protoUnbounded || (pm.protoUnknown && !(pm.protoOpaque && pm.protoOpaque.kind !== D.V.BOTTOM)));
    let dst = argProtoMutated.get(pi);
    if (!dst) {
      dst = {
        protoIds: new Set(pm.protoIds),
        protoUnknown: !!pm.protoUnknown,
        protoUnbounded: pmUnbounded,
        protoOpaque: pmUnbounded ? null : (pm.protoOpaque || null),
      };
      argProtoMutated.set(pi, dst);
      return;
    }
    if (pm.protoUnknown) dst.protoUnknown = true;
    for (const pid of pm.protoIds) dst.protoIds.add(pid);
    if (pmUnbounded) {
      dst.protoUnbounded = true;
      dst.protoOpaque = null;
    } else if (!dst.protoUnbounded) {
      dst.protoOpaque = combineVal(dst.protoOpaque, pm.protoOpaque);
    }
  };
  if (prev.argProtoMutated) for (const [pi, pm] of prev.argProtoMutated) mergePm(pi, pm);
  if (obs.argProtoMutated) for (const [pi, pm] of obs.argProtoMutated) mergePm(pi, pm);
  const argSymMutated = new Map();
  const mergeSm = (pi, sm) => {
    let dst = argSymMutated.get(pi);
    if (!dst) {
      dst = { syms: new Map(), anySymbol: null };
      argSymMutated.set(pi, dst);
    }
    for (const [sk, sv] of sm.syms) {
      dst.syms.set(sk, combineVal(dst.syms.get(sk), sv));
    }
    if (sm.anySymbol && sm.anySymbol.kind !== D.V.BOTTOM) {
      dst.anySymbol = combineVal(dst.anySymbol, sm.anySymbol);
    }
  };
  if (prev.argSymMutated) for (const [pi, sm] of prev.argSymMutated) mergeSm(pi, sm);
  if (obs.argSymMutated) {
    for (const [pi, sm] of obs.argSymMutated) {
      const prevSm = prev.argSymMutated && prev.argSymMutated.get(pi);
      let addedNewSymKey = false;
      if (prevSm && sm.syms) {
        for (const [sk, sv] of sm.syms) {
          if (!sv || sv.kind === D.V.BOTTOM) continue;
          if (prevSm.syms && prevSm.syms.has(sk)) continue;
          if (prevSm.anySymbol && prevSm.anySymbol.kind !== D.V.BOTTOM &&
              D.leq(sv, prevSm.anySymbol, typeDB, null, true)) continue;
          addedNewSymKey = true;
          break;
        }
      }
      mergeSm(pi, sm);
      if (addedNewSymKey && widenState && widenState.symKeyGrownParams) {
        if (widenState.symKeyGrownParams.has(pi)) {
          const dst = argSymMutated.get(pi);
          if (dst && dst.syms.size > 0) {
            for (const [, sv] of dst.syms) {
              dst.anySymbol = combineVal(dst.anySymbol, sv);
            }
            dst.syms.clear();
          }
        } else {
          widenState.symKeyGrownParams.add(pi);
        }
      }
    }
  }
  const seenArgKinds = new Map();
  for (const [pi, sk] of prev.seenArgKinds) seenArgKinds.set(pi, new Set(sk));
  for (const [pi, sk] of obs.seenArgKinds) {
    let dst = seenArgKinds.get(pi);
    if (!dst) { dst = new Set(); seenArgKinds.set(pi, dst); }
    for (const k of sk) dst.add(k);
  }
  let unsafeMeta = !!(prev.unsafeMeta || obs.unsafeMeta);
  const cells = new Map();
  for (const [oid, c] of prev.cells) cells.set(oid, c);
  for (const [oid, c] of obs.cells) {
    let pc = cells.get(oid);
    let fromPeer = false;
    if ((!pc || isEmptyPlainRecCell(pc)) && typeof oid === 'string' && oid.endsWith('~1')) {
      const basePc = cells.get(oid.slice(0, -2));
      if (basePc && !isEmptyPlainRecCell(basePc)) { pc = basePc; fromPeer = true; }
    }
    if (!pc || isEmptyPlainRecCell(pc)) {
      cells.set(oid, c);
    } else if (!recCellSubsumes(c, pc, typeDB)) {
      const pcKind = normRecCellKind(pc.kind);
      const cKind = normRecCellKind(c.kind);
      if (pcKind !== cKind) {
        unsafeMeta = true;
        continue;
      }
      const isArrLike = pcKind === 'Array' || pcKind === 'TypedArray' || pcKind === 'Arguments';
      const pcCwKey = pc.meta && pc.meta.computedWriteKey;
      let addedNewFieldKey = false;
      if (c.fields) {
        for (const fk in c.fields) {
          if (isArrLike && fk === 'length') continue;
          const nv = c.fields[fk];
          if (!nv || nv.kind === D.V.BOTTOM) continue;
          if (pc.fields && Object.prototype.hasOwnProperty.call(pc.fields, fk)) continue;
          const isIdx = isArrLike && /^(?:0|[1-9]\d*)$/.test(fk) && Number(fk) < 4294967295;
          const anyVal = pc.meta && (isIdx || pc.meta.widened) ? pc.meta.any : null;
          const cwVal = pc.meta && pc.meta.computedWrite;
          const coveredByAny = !!(anyVal && D.leq(nv, anyVal, typeDB, null, true));
          const coveredByCw = !!(cwVal && (!pcCwKey || cwKeyCouldMatchProp(pcCwKey, fk)) &&
            D.leq(nv, cwVal, typeDB, null, true));
          if (!coveredByAny && !coveredByCw) {
            addedNewFieldKey = true;
            break;
          }
        }
      }
      let nextCell = D.joinObject(pc, c, null, null, { typeDB }, D.widen);
      const eitherUnboundedProto = !!(
        (pc.protoUnknown && !(pc.meta && pc.meta.protoOpaque)) ||
        (c.protoUnknown && !(c.meta && c.meta.protoOpaque))
      );
      if (eitherUnboundedProto && nextCell.meta && Object.prototype.hasOwnProperty.call(nextCell.meta, 'protoOpaque')) {
        const nm = Object.assign(Object.create(null), nextCell.meta);
        delete nm.protoOpaque;
        const copy = Object.assign({}, nextCell);
        if (Object.keys(nm).length > 0) copy.meta = Object.freeze(nm);
        else delete copy.meta;
        nextCell = Object.freeze(copy);
      }
      if (addedNewFieldKey && widenState && widenState.keyGrownOids) {
        if (widenState.keyGrownOids.has(oid)) {
          let foldedAny = (nextCell.meta && nextCell.meta.any) || null;
          let foldedCw = (nextCell.meta && nextCell.meta.computedWrite) || null;
          const nextFields = Object.create(null);
          if (pc.fields) {
            for (const fk in pc.fields) {
              nextFields[fk] = (nextCell.fields && Object.prototype.hasOwnProperty.call(nextCell.fields, fk))
                ? nextCell.fields[fk]
                : pc.fields[fk];
            }
          }
          if (nextCell.fields) {
            for (const fk in nextCell.fields) {
              if (isArrLike && fk === 'length') continue;
              const fv = nextCell.fields[fk];
              if (!fv || fv.kind === D.V.BOTTOM) continue;
              const isIdx = isArrLike && /^(?:0|[1-9]\d*)$/.test(fk) && Number(fk) < 4294967295;
              if (isIdx) {
                foldedAny = combineVal(foldedAny, fv);
              } else {
                foldedCw = combineVal(foldedCw, fv);
              }
            }
          }
          const nextMeta = Object.assign(Object.create(null), nextCell.meta || null);
          if (isArrLike && foldedAny) {
            nextMeta.any = foldedAny;
            nextMeta.widened = D.concrete(true, 'boolean', nextCell.origin || null);
            nextFields.length = D.interval(0, Infinity, nextCell.origin || null, undefined, true);
          }
          if (foldedCw) {
            nextMeta.computedWrite = foldedCw;
            delete nextMeta.computedWriteKey;
            delete nextMeta.cwSpecialTracked;
            delete nextMeta.cwProto;
            delete nextMeta.cwCtor;
            delete nextMeta.cwPrototype;
            delete nextMeta.cwCallableTracked;
            delete nextMeta.cwCallableKey;
          }
          const copy = Object.assign({}, nextCell, {
            fields: Object.freeze(nextFields),
            meta: Object.freeze(nextMeta),
          });
          if (foldedCw) delete copy.cwCopiedFrom;
          if (isArrLike && foldedAny) delete copy.denseBounded;
          if ((isArrLike && foldedAny) || foldedCw) delete copy.denseUpToLength;
          nextCell = Object.freeze(copy);
        } else {
          widenState.keyGrownOids.add(oid);
        }
      }
      cells.set(oid, nextCell);
    } else if (fromPeer) {
      cells.set(oid, pc);
    }
  }
  const argWriteTargetOids = new Map();
  const mergeTargets = (src) => {
    if (!src) return;
    for (const [pi, s] of src) {
      let ds = argWriteTargetOids.get(pi);
      if (!ds) { ds = new Set(); argWriteTargetOids.set(pi, ds); }
      for (const oid of s) ds.add(oid);
    }
  };
  mergeTargets(prev.argWriteTargetOids);
  mergeTargets(obs.argWriteTargetOids);

  // Close dynamic-key `argWrites` directly into non-builtin recipient cells
  // that already carry dynamic-write summaries (`computedWrite`/`any`) and
  // were observed as mutated targets of parameter `pi`, avoiding multi-pass
  // hop-by-hop propagation through recursive cutoff summaries.
  for (const [pi, targets] of argWriteTargetOids) {
    if (argWriteKeys.get(pi) !== null) continue;
    const awVal = argWrites.get(pi);
    if (!awVal || awVal.kind === D.V.BOTTOM) continue;
    for (const targetOid of targets) {
      if (typeof targetOid !== 'string' || targetOid.startsWith('builtin:')) continue;
      const peerOid = targetOid.endsWith('~1') ? targetOid.slice(0, -2) : (targetOid + '~1');
      for (let ti = 0; ti < 2; ti++) {
        const curOid = ti === 0 ? targetOid : peerOid;
        const c = cells.get(curOid);
        if (!c || !c.meta) continue;
        const k = normRecCellKind(c.kind);
        const isArrLike = k === 'Array' || k === 'TypedArray' || k === 'Arguments';
        const curCw = c.meta.computedWrite || null;
        const curAny = isArrLike ? (c.meta.any || null) : null;
        if (!curCw && !curAny) continue;
        const needCw = !!(curCw && !D.leq(awVal, curCw, typeDB, null, true));
        const needAny = !!(curAny && !D.leq(awVal, curAny, typeDB, null, true));
        if (!needCw && !needAny) continue;
        const nextMeta = Object.assign(Object.create(null), c.meta);
        if (needCw) {
          nextMeta.computedWrite = combineVal(curCw, awVal);
          delete nextMeta.computedWriteKey;
          delete nextMeta.cwSpecialTracked;
          delete nextMeta.cwProto;
          delete nextMeta.cwCtor;
          delete nextMeta.cwPrototype;
          delete nextMeta.cwCallableTracked;
          delete nextMeta.cwCallableKey;
        }
        if (needAny) {
          nextMeta.any = combineVal(curAny, awVal);
        }
        const copy = Object.assign({}, c, { meta: Object.freeze(nextMeta) });
        if (needCw) delete copy.cwCopiedFrom;
        cells.set(curOid, Object.freeze(copy));
      }
    }
  }

  // Unify recency `~1` peer cells with their base allocation site cell when
  // both are present with the same cell kind so base and summary peers reach
  // fixpoint in the same Tarski pass instead of lagging by one full pass.
  for (const [oid, peerCell] of cells) {
    if (typeof oid !== 'string' || !oid.endsWith('~1') || !peerCell) continue;
    const baseId = oid.slice(0, -2);
    const baseCell = cells.get(baseId);
    if (!baseCell || baseCell === peerCell) continue;
    if (normRecCellKind(baseCell.kind) !== normRecCellKind(peerCell.kind)) continue;
    const baseSubPeer = recCellSubsumes(baseCell, peerCell, typeDB);
    const peerSubBase = recCellSubsumes(peerCell, baseCell, typeDB);
    if (baseSubPeer && peerSubBase) continue;
    const unified = baseSubPeer
      ? peerCell
      : (peerSubBase ? baseCell : D.joinObject(baseCell, peerCell, null, null, { typeDB }, D.widen));
    cells.set(baseId, unified);
    cells.set(oid, unified);
  }

  return {
    ret,
    argWrites,
    argWriteKeys,
    argCallableWriteKeys,
    argWriteTargetOids,
    argProtoMutated,
    argSymMutated,
    seenArgKinds,
    cells,
    unsafeMeta,
    hadNormalReturn: !!(prev.hadNormalReturn || obs.hadNormalReturn),
  };
}

function materializeRecSummaryVal(state, val, cells, recChain, extraLabels) {
  if (!val || val.kind === D.V.BOTTOM) return { state, value: val };
  let outVal = val;
  if (recChain && recChain.length > 0) {
    outVal = D.withAssumptionIds(outVal, recChain);
  }
  // Seed any missing cross-branch cells referenced by `val` into `state.heap`,
  // and collect labels already present in `val` / its reachable cells so we
  // only stamp `extraLabels` that are genuinely new (avoiding spurious taint
  // on clean ObjectRefs when taint is already carried on their payload).
  const presentLabels = new Set();
  const valStack = [outVal];
  const seenVals = new Set();
  const seenOids = new Set();
  while (valStack.length > 0) {
    const v = valStack.pop();
    if (!v || v.kind === D.V.BOTTOM || seenVals.has(v)) continue;
    seenVals.add(v);
    if (v.labels && v.labels.size > 0) {
      for (const l of v.labels) presentLabels.add(l);
    }
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants)) {
      for (let i = 0; i < v.variants.length; i++) valStack.push(v.variants[i]);
      continue;
    }
    if (v.kind !== D.V.OBJECT || !v.objId || seenOids.has(v.objId)) continue;
    seenOids.add(v.objId);
    let c = D.overlayGetRaw(state.heap, v.objId);
    if (!c && cells && cells.has(v.objId)) {
      c = cells.get(v.objId);
      state = D.withHeap(state, D.overlaySet(state.heap, v.objId, c));
    }
    if (c) {
      if (c.fields) {
        for (const k in c.fields) valStack.push(c.fields[k]);
      }
      if (c.symbols) {
        for (const sk in c.symbols) valStack.push(c.symbols[sk]);
      }
      if (c.meta) {
        if (c.meta.any) valStack.push(c.meta.any);
        if (c.meta.computedWrite) valStack.push(c.meta.computedWrite);
        if (c.meta.protoOpaque) valStack.push(c.meta.protoOpaque);
        if (c.meta.opaqueSource) valStack.push(c.meta.opaqueSource);
        if (c.meta.anySymbol) valStack.push(c.meta.anySymbol);
      }
      const ps = D.cellProtos(c);
      for (let pi = 0; pi < ps.length; pi++) {
        if (typeof ps[pi] === 'string' && !ps[pi].startsWith('builtin:') && !seenOids.has(ps[pi])) {
          valStack.push(D.objectRef(ps[pi], null, null));
        }
      }
    }
  }
  if (extraLabels && extraLabels.size > 0) {
    let missing = null;
    for (const l of extraLabels) {
      if (!presentLabels.has(l)) {
        if (!missing) missing = new Set();
        missing.add(l);
      }
    }
    if (missing && missing.size > 0) {
      outVal = D.withLabels(outVal, missing);
    }
  }
  return { state, value: outVal };
}

module.exports = Object.freeze({
  createRecPassObs,
  cloneRecPassObs,
  mergeRecPassObs,
  recordRecPassObservation,
  recSummarySubsumes,
  widenRecSummary,
  materializeRecSummaryVal,
});

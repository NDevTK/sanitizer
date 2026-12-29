// transfer/construct-web.js — Web-API built-in constructor models
// (Blob, File, URL, Request, Response, AbortController, Event, CustomEvent,
// Headers, FormData, URLSearchParams, XMLHttpRequest, MessageChannel, BroadcastChannel).
// Strictly iterative, catch-free TransferRegistry module.

'use strict';

const D = require('../domain.js');
const SMT = require('../smt.js');
const { noteObjectAllocation } = require('./primitives.js');

function createConstructWeb(deps) {
  const {
    hasOwn, mergeLabelSets, unwrapPromiseValue, collectReachableHeapTaint, extractValueFormula,
    constructLiveUrl, isArrayCell, isSetCell, isGeneratorCell, collectSetElements,
    inspectArrayCell, siteObjId, writeHeapCell, materializeCustomIterable,
  } = deps;

  async function constructLiveHeaders(ctx, state, instr, initArg, tag, taintRoots, loc) {
    const hId = siteObjId(ctx, state, instr, tag);
    const hEntries = Object.create(null);
    const lowerToSlot = Object.create(null);
    const hMeta = Object.create(null);
    const hMaybeAbsent = new Set();
    let initTainted = false;
    const initVars = (initArg && initArg.kind !== D.V.BOTTOM &&
        !(initArg.kind === D.V.CONCRETE && (initArg.value === undefined || initArg.value === null)))
      ? D.disjunctVariants(initArg) : [];
    const multiInit = initVars.length > 1;
    const addHeaderEntry = (rawKey, vVal, isMaybeAbsent) => {
      const lk = rawKey.toLowerCase();
      const existingSlot = lowerToSlot[lk] || null;
      const slot = existingSlot || rawKey;
      if (!existingSlot) lowerToSlot[lk] = slot;
      if (existingSlot && hEntries[existingSlot]) {
        const prev = hEntries[existingSlot];
        if (!multiInit && !isMaybeAbsent && !hMaybeAbsent.has(existingSlot) &&
            prev.kind === D.V.CONCRETE && typeof prev.value === 'string' &&
            vVal && vVal.kind === D.V.CONCRETE && typeof vVal.value === 'string') {
          hEntries[existingSlot] = D.concrete(prev.value + ', ' + vVal.value, 'string', loc,
            mergeLabelSets(prev.labels, vVal.labels));
        } else {
          hEntries[existingSlot] = D.join(prev, vVal);
        }
      } else {
        hEntries[slot] = vVal;
        if (multiInit || isMaybeAbsent) hMaybeAbsent.add(slot);
      }
    };
    const addPairItem = async (entry) => {
      if (!entry || entry.kind !== D.V.OBJECT || !entry.objId) return;
      const ec = D.overlayGet(state.heap, entry.objId);
      let kVal = null;
      let vVal = null;
      if (ec && ec.kind === 'Proxy') {
        const pm = await materializeCustomIterable(ctx, state, instr, entry, false, loc);
        if (pm) {
          state = pm.state;
          if (pm.exact && pm.items.length >= 2) { kVal = pm.items[0]; vVal = pm.items[1]; }
          else if (pm.items.length > 0) { vVal = pm.items[0]; }
        }
      } else if (ec && ec.fields) {
        kVal = ec.fields['0'];
        vVal = ec.fields['1'];
      }
      vVal = vVal || D.concrete('', 'string', loc);
      if (kVal && kVal.kind === D.V.CONCRETE && kVal.value != null) {
        addHeaderEntry(String(kVal.value), vVal, false);
      } else {
        hMeta.any = hMeta.any ? D.join(hMeta.any, vVal) : vVal;
        if (kVal) hMeta.keys = hMeta.keys ? D.join(hMeta.keys, kVal) : kVal;
      }
    };
    for (const iv of initVars) {
      if (!iv || iv.kind === D.V.BOTTOM ||
          (iv.kind === D.V.CONCRETE && (iv.value === undefined || iv.value === null))) {
        continue;
      }
      if (iv.kind === D.V.OBJECT && iv.objId) {
        const ic = D.overlayGet(state.heap, iv.objId);
        if (ic && ic.kind === 'Headers') {
          if (D.cellMeta(ic, 'tainted')) initTainted = true;
          const icAny = D.cellMeta(ic, 'any');
          if (icAny) hMeta.any = hMeta.any ? D.join(hMeta.any, icAny) : icAny;
          const icKeys = D.cellMeta(ic, 'keys');
          if (icKeys) hMeta.keys = hMeta.keys ? D.join(hMeta.keys, icKeys) : icKeys;
          if (ic.entries) {
            for (const k in ic.entries) {
              const ma = !!(ic.maybeAbsentEntries && ic.maybeAbsentEntries.has(k));
              addHeaderEntry(k, ic.entries[k], ma);
            }
          }
        } else if (ic && isArrayCell(iv, ic) && ic.fields) {
          const icAny = D.cellMeta(ic, 'any') || D.cellMeta(ic, 'opaqueSource');
          if (icAny) hMeta.any = hMeta.any ? D.join(hMeta.any, icAny) : icAny;
          for (const idx in ic.fields) {
            if (!/^\d+$/.test(idx)) continue;
            await addPairItem(ic.fields[idx]);
          }
        } else {
          const cust = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
          if (cust) {
            state = cust.state;
            for (let ci = 0; ci < cust.items.length; ci++) {
              await addPairItem(cust.items[ci]);
            }
          } else if (ic && ic.fields) {
            const icAny = D.cellMeta(ic, 'any');
            const icOpaque = D.cellMeta(ic, 'opaqueSource');
            const icComputed = D.cellMeta(ic, 'computedWrite');
            if (icAny) hMeta.any = hMeta.any ? D.join(hMeta.any, icAny) : icAny;
            if (icOpaque) hMeta.any = hMeta.any ? D.join(hMeta.any, icOpaque) : icOpaque;
            if (icComputed) hMeta.any = hMeta.any ? D.join(hMeta.any, icComputed) : icComputed;
            if (D.cellMeta(ic, 'widened') && !hMeta.any) {
              hMeta.any = D.opaque([], 'String', loc);
            }
            for (const k in ic.fields) {
              if (ic.nonEnum && ic.nonEnum.has(k)) continue;
              const ma = !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
              addHeaderEntry(k, ic.fields[k], ma);
            }
          } else {
            initTainted = true;
          }
        }
      } else {
        initTainted = true;
      }
    }
    if (initTainted) {
      hMeta.tainted = D.concrete(true, 'boolean', loc);
    }
    const hCellObj = {
      kind: 'Headers',
      fields: Object.freeze(Object.create(null)),
      typeName: 'Headers',
      origin: loc,
    };
    if (Object.keys(hEntries).length > 0) hCellObj.entries = Object.freeze(hEntries);
    if (Object.keys(hMeta).length > 0) hCellObj.meta = Object.freeze(hMeta);
    if (hMaybeAbsent.size > 0) hCellObj.maybeAbsentEntries = D.freezeSet(hMaybeAbsent);
    state = writeHeapCell(state, hId, Object.freeze(hCellObj));
    let hRef = D.objectRef(hId, 'Headers', loc);
    const reached = taintRoots && taintRoots.length > 0 ? collectReachableHeapTaint(state, taintRoots) : null;
    if (reached && reached.labels.size > 0) {
      hRef = D.withLabels(hRef, reached.labels);
      if (reached.chainIds.length > 0) hRef = D.withAssumptionIds(hRef, reached.chainIds);
    }
    return { state, value: hRef };
  }

  async function constructWebBuiltin(ctx, state, instr, ctorValue, ctorBuiltin, effectiveArgs, loc) {
    // Builtin `new Blob(parts, options?)` / `new File(parts, name, options?)` —
    // track MIME type and concatenated content formula so `URL.createObjectURL(blob)`
    // suppresses false positives on inert downloads (`text/plain`, `text/csv`,
    // `application/json`, raster images) and synthesizes real HTML/JS payloads for
    // active `text/html` / `image/svg+xml` / `text/javascript` Blob XSS.
    if (ctorValue && (
        ctorValue.typeName === 'GlobalBlobCtor' || ctorValue.globalName === 'Blob' ||
        ctorValue.typeName === 'GlobalFileCtor' || ctorValue.globalName === 'File')) {
      const isFile = ctorValue.typeName === 'GlobalFileCtor' || ctorValue.globalName === 'File';
      const partsArg = unwrapPromiseValue(effectiveArgs[0]);
      const nameArg = isFile ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const optsArg = unwrapPromiseValue(effectiveArgs[isFile ? 2 : 1]);
      let mimeVal = D.concrete('', 'string', loc);
      let mimeKnown = true;
      if (optsArg && !(optsArg.kind === D.V.CONCRETE && optsArg.value == null)) {
        if (optsArg.kind === D.V.OBJECT && optsArg.objId) {
          const oc = D.overlayGet(state.heap, optsArg.objId);
          if (oc && oc.fields && oc.fields.type !== undefined) {
            const tvType = unwrapPromiseValue(oc.fields.type);
            if (tvType && tvType.kind === D.V.CONCRETE && tvType.value != null) {
              mimeVal = D.concrete(String(tvType.value).toLowerCase(), 'string', loc);
            } else if (tvType && tvType.kind === D.V.CONCRETE && tvType.value === undefined) {
              mimeVal = D.concrete('', 'string', loc);
            } else if (tvType && tvType.kind === D.V.ONE_OF && Array.isArray(tvType.values) && tvType.values.length > 0) {
              const norms = tvType.values.map(v => v == null ? '' : String(v).toLowerCase());
              mimeVal = D.oneOf(norms, 'string', loc);
            } else {
              mimeKnown = false;
            }
          }
        } else {
          mimeKnown = false;
        }
      }
      let contentVal = D.concrete('', 'string', loc);
      if (partsArg) {
        let builtFromArray = false;
        if (partsArg.kind === D.V.OBJECT && partsArg.objId) {
          const pc = D.overlayGet(state.heap, partsArg.objId);
          let partItems = null;
          let partsExact = false;
          if (pc && isArrayCell(partsArg, pc)) {
            const info = inspectArrayCell(pc);
            if (info.exactLen !== null && info.numKeys.length === info.exactLen) {
              partItems = [];
              for (let i = 0; i < info.exactLen; i++) partItems.push(info.fields[String(i)]);
              partsExact = true;
            }
          } else if (pc && (isSetCell(partsArg, pc) || isGeneratorCell(partsArg, pc))) {
            const se = collectSetElements(pc);
            partItems = se.items.slice();
            partsExact = se.exact;
          } else if (pc) {
            const customIt = await materializeCustomIterable(ctx, state, instr, partsArg, false, loc);
            if (customIt) {
              state = customIt.state;
              partItems = customIt.items.slice();
              partsExact = customIt.exact;
            }
          }
          if (partItems !== null) {
            let labels = D.EMPTY_LABELS;
            const chainIds = [];
            let curF = null;
            let allFormulas = partsExact;
            let allConcrete = partsExact;
            const cParts = [];
            for (let i = 0; i < partItems.length; i++) {
              let ev = unwrapPromiseValue(partItems[i]);
              if (!ev) continue;
              if (ev.kind === D.V.OBJECT && ev.objId) {
                const subBlob = D.overlayGet(state.heap, ev.objId);
                const subContent = subBlob && subBlob.kind === 'Blob' ? D.cellMeta(subBlob, 'blobContent') : null;
                if (subContent) {
                  ev = subContent;
                } else {
                  const subReached = collectReachableHeapTaint(state, [ev]);
                  if (subReached.labels.size > 0) labels = mergeLabelSets(labels, subReached.labels);
                  for (const id of subReached.chainIds) {
                    if (chainIds.indexOf(id) < 0) chainIds.push(id);
                  }
                }
              }
              if (ev.labels && ev.labels.size > 0) labels = mergeLabelSets(labels, ev.labels);
              if (ev.assumptionIds) {
                for (const id of ev.assumptionIds) {
                  if (chainIds.indexOf(id) < 0) chainIds.push(id);
                }
              }
              if (ev.kind === D.V.CONCRETE) {
                const s = String(ev.value);
                cParts.push(s);
                if (allFormulas) {
                  const sf = SMT.mkConst(s);
                  curF = curF ? SMT.mkConcat(curF, sf) : sf;
                }
              } else {
                allConcrete = false;
                const ef = extractValueFormula(ev);
                if (ef && ef.stringResult) {
                  curF = curF ? SMT.mkConcat(curF, ef) : ef;
                } else {
                  allFormulas = false;
                }
              }
            }
            if (allConcrete) {
              contentVal = D.concrete(cParts.join(''), 'string', loc, labels);
              if (chainIds.length > 0) contentVal = D.withAssumptionIds(contentVal, chainIds);
            } else {
              contentVal = D.opaque(chainIds, 'String', loc, labels);
              if (allFormulas && curF) contentVal = D.withFormula(contentVal, curF);
            }
            builtFromArray = true;
          }
        }
        if (!builtFromArray) {
          const reached = collectReachableHeapTaint(state, [partsArg]);
          contentVal = D.opaque(reached.chainIds, 'String', loc, reached.labels);
        }
      }
      const blobId = siteObjId(ctx, state, instr, isFile ? 'nfile' : 'nblob');
      const bFields = Object.create(null);
      bFields.type = mimeKnown ? mimeVal : D.opaque([], 'String', loc);
      if (isFile && nameArg) bFields.name = nameArg;
      const bMeta = Object.freeze({
        blobContent: contentVal,
        blobMimeKnown: D.concrete(mimeKnown, 'boolean', loc),
      });
      state = writeHeapCell(state, blobId, Object.freeze({
        kind: 'Blob',
        fields: Object.freeze(bFields),
        meta: bMeta,
        typeName: isFile ? 'File' : 'Blob',
        origin: loc,
      }));
      let ref = D.objectRef(blobId, isFile ? 'File' : 'Blob', loc);
      if (contentVal.labels && contentVal.labels.size > 0) ref = D.withLabels(ref, contentVal.labels);
      if (contentVal.assumptionIds && contentVal.assumptionIds.length > 0) {
        ref = D.withAssumptionIds(ref, contentVal.assumptionIds);
      }
      return { state, value: ref };
    }
  
    // Builtin `new URL(input, base?)` — live URL cell linked to its `searchParams`
    // cell so `u.searchParams.set('q', tainted)` propagates taint back to `u.href`,
    // `u.search`, and `u.toString()` without introducing false positives on safe URLs.
    if (ctorValue && (ctorValue.typeName === 'GlobalURLCtor' || ctorValue.globalName === 'URL')) {
      const urlArg = unwrapPromiseValue(effectiveArgs[0]);
      const baseArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      return constructLiveUrl(ctx, state, instr, urlArg, baseArg, loc, false);
    }
  
    // Builtin `new Request(input, init?)` — live Request cell storing `url`,
    // `method`, `headers`, and `body` so `req.url` works in JS and `fetch(req)`
    // resolves exact origins and metadata in fetch-trace and csp-derive.
    if (ctorValue && (ctorValue.typeName === 'GlobalRequestCtor' || ctorValue.globalName === 'Request')) {
      const inputArg = unwrapPromiseValue(effectiveArgs[0]);
      const initArg = unwrapPromiseValue(effectiveArgs[1]);
      const reqId = siteObjId(ctx, state, instr, 'nreq');
      const reqFields = Object.create(null);
      let baseUrl = null, baseMethod = null, baseHeaders = null, baseBody = null;
      const inputVars = inputArg ? D.disjunctVariants(inputArg) : [];
      for (let vi = 0; vi < inputVars.length; vi++) {
        const iv = inputVars[vi];
        let uv = iv;
        if (iv && iv.kind === D.V.OBJECT && iv.objId) {
          const c = D.overlayGet(state.heap, iv.objId);
          if (c && c.fields && (c.kind === 'Request' || iv.typeName === 'Request')) {
            uv = c.fields.url || D.opaque([], 'String', loc);
            if (c.fields.method) baseMethod = baseMethod ? D.join(baseMethod, c.fields.method) : c.fields.method;
            if (c.fields.headers) baseHeaders = baseHeaders ? D.join(baseHeaders, c.fields.headers) : c.fields.headers;
            if (c.fields.body) baseBody = baseBody ? D.join(baseBody, c.fields.body) : c.fields.body;
          } else if (c && c.fields && (c.kind === 'URL' || iv.typeName === 'URL') && c.fields.href) {
            uv = c.fields.href;
          }
        }
        if (uv && uv.kind !== D.V.BOTTOM) baseUrl = baseUrl ? D.join(baseUrl, uv) : uv;
      }
      reqFields.url = baseUrl || D.opaque([], 'String', loc);
      reqFields.method = baseMethod || D.concrete('GET', 'string', loc);
      let rawReqHeaders = baseHeaders || null;
      if (baseBody) reqFields.body = baseBody;
      const isDefVal = (v) => !!(v && v.kind !== D.V.BOTTOM &&
        !(v.kind === D.V.CONCRETE && v.value === undefined));
      if (initArg && initArg.kind !== D.V.BOTTOM) {
        const ivs = D.disjunctVariants(initArg);
        let initMethod = null, initHeaders = null, initBody = null;
        for (let i = 0; i < ivs.length; i++) {
          const iv = ivs[i];
          if (iv && iv.kind === D.V.OBJECT && iv.objId) {
            const ic = D.overlayGet(state.heap, iv.objId);
            if (ic && ic.fields) {
              const mv = isDefVal(ic.fields.method) ? ic.fields.method : reqFields.method;
              initMethod = initMethod ? D.join(initMethod, mv) : mv;
              if (isDefVal(ic.fields.headers)) {
                initHeaders = initHeaders ? D.join(initHeaders, ic.fields.headers) : ic.fields.headers;
              } else if (baseHeaders) {
                initHeaders = initHeaders ? D.join(initHeaders, baseHeaders) : baseHeaders;
              }
              if (isDefVal(ic.fields.body)) {
                initBody = initBody ? D.join(initBody, ic.fields.body) : ic.fields.body;
              } else if (baseBody) {
                initBody = initBody ? D.join(initBody, baseBody) : baseBody;
              }
            }
          }
        }
        if (initMethod) reqFields.method = initMethod;
        if (initHeaders) rawReqHeaders = initHeaders;
        if (initBody) reqFields.body = initBody;
      }
      const reqHdrRes = await constructLiveHeaders(
        ctx, state, instr, rawReqHeaders, 'reqh', rawReqHeaders ? [rawReqHeaders] : [], loc
      );
      state = reqHdrRes.state;
      reqFields.headers = reqHdrRes.value;
      const reqCell = Object.freeze({
        kind: 'Request',
        fields: Object.freeze(reqFields),
        typeName: 'Request',
        origin: loc,
      });
      state = writeHeapCell(state, reqId, reqCell);
      const reached = collectReachableHeapTaint(state, initArg ? [inputArg, initArg] : [inputArg]);
      let reqRef = D.objectRef(reqId, 'Request', loc);
      if (reached.labels.size > 0) {
        reqRef = D.withLabels(reqRef, reached.labels);
        if (reached.chainIds.length > 0) reqRef = D.withAssumptionIds(reqRef, reached.chainIds);
      }
      return { state, value: reqRef };
    }

    // Builtin `new Response(body?, init?)` — live Response cell storing `body`,
    // `status`, `statusText`, `ok`, and `headers` so `res.text()/json()/blob()`
    // preserve exact constructor body taint (and avoid spurious `network` taint
    // on constant strings) while `fetch()`'s opaque Response retains `network`.
    if (ctorValue && (ctorValue.typeName === 'GlobalResponseCtor' || ctorValue.globalName === 'Response')) {
      const bodyArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const initArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const resId = siteObjId(ctx, state, instr, 'nres');
      const resFields = Object.create(null);
      const isDefVal = (v) => !!(v && v.kind !== D.V.BOTTOM &&
        !(v.kind === D.V.CONCRETE && (v.value === undefined || v.value === null)));
      if (isDefVal(bodyArg)) resFields.body = bodyArg;
      let statusVal = null;
      let statusTextVal = null;
      let headersVal = null;
      if (initArg && initArg.kind !== D.V.BOTTOM) {
        const ivs = D.disjunctVariants(initArg);
        for (let i = 0; i < ivs.length; i++) {
          const iv = ivs[i];
          if (iv && iv.kind === D.V.OBJECT && iv.objId) {
            const ic = D.overlayGet(state.heap, iv.objId);
            if (ic && ic.fields) {
              const st = isDefVal(ic.fields.status) ? ic.fields.status : D.concrete(200, 'number', loc);
              const stt = isDefVal(ic.fields.statusText) ? ic.fields.statusText : D.concrete('', 'string', loc);
              statusVal = statusVal ? D.join(statusVal, st) : st;
              statusTextVal = statusTextVal ? D.join(statusTextVal, stt) : stt;
              if (isDefVal(ic.fields.headers)) {
                headersVal = headersVal ? D.join(headersVal, ic.fields.headers) : ic.fields.headers;
              }
            }
          }
        }
      }
      resFields.status = statusVal || D.concrete(200, 'number', loc);
      resFields.statusText = statusTextVal || D.concrete('', 'string', loc);
      const resHdrRes = await constructLiveHeaders(
        ctx, state, instr, headersVal, 'resh', headersVal ? [headersVal] : [], loc
      );
      state = resHdrRes.state;
      resFields.headers = resHdrRes.value;
      resFields.ok = (resFields.status.kind === D.V.CONCRETE && typeof resFields.status.value === 'number')
        ? D.withFormula(D.concrete(resFields.status.value >= 200 && resFields.status.value < 300, 'boolean', loc),
            SMT.mkConst(resFields.status.value >= 200 && resFields.status.value < 300))
        : D.opaque([], 'Boolean', loc);
      resFields.redirected = D.concrete(false, 'boolean', loc);
      resFields.bodyUsed = D.concrete(false, 'boolean', loc);
      state = writeHeapCell(state, resId, Object.freeze({
        kind: 'Response',
        fields: Object.freeze(resFields),
        typeName: 'Response',
        origin: loc,
      }));
      const reached = collectReachableHeapTaint(state, initArg ? [bodyArg, initArg] : [bodyArg]);
      let resRef = D.objectRef(resId, 'Response', loc);
      if (reached.labels.size > 0) {
        resRef = D.withLabels(resRef, reached.labels);
        if (reached.chainIds.length > 0) resRef = D.withAssumptionIds(resRef, reached.chainIds);
      }
      return { state, value: resRef };
    }

    // Builtin `new FileReader()` — live FileReader cell tracking W3C File API
    // `readyState` (`0` EMPTY -> `2` DONE on `readAs*`), `error`, and `result`.
    // Leave `fields.result` unset until a `readAs*` call writes it so direct
    // `.result` reads on an un-triggered reader still fall through to TypeDB
    // `FileReader.props.result` (`source: 'file'`).
    if (ctorValue && (ctorValue.typeName === 'GlobalFileReaderCtor' || ctorValue.globalName === 'FileReader')) {
      const frId = siteObjId(ctx, state, instr, 'nfr');
      const frFields = Object.create(null);
      frFields.readyState = D.concrete(0, 'number', loc);
      frFields.error = D.concrete(null, 'null', loc);
      state = writeHeapCell(state, frId, Object.freeze({
        kind: 'FileReader',
        fields: Object.freeze(frFields),
        typeName: 'FileReader',
        origin: loc,
      }));
      return { state, value: D.objectRef(frId, 'FileReader', loc) };
    }

    // Builtin `new AbortController()` — live AbortController paired with its
    // live AbortSignal cell so `ac.abort(reason)` updates `ac.signal.aborted`
    // and `ac.signal.reason`.
    if (ctorValue && (ctorValue.typeName === 'GlobalAbortControllerCtor' || ctorValue.globalName === 'AbortController')) {
      const sigId = siteObjId(ctx, state, instr, 'asig');
      const sigFields = Object.create(null);
      sigFields.aborted = D.concrete(false, 'boolean', loc);
      sigFields.reason = D.concrete(undefined, undefined, loc);
      state = writeHeapCell(state, sigId, Object.freeze({
        kind: 'AbortSignal',
        fields: Object.freeze(sigFields),
        typeName: 'AbortSignal',
        origin: loc,
      }));
      const sigRef = D.objectRef(sigId, 'AbortSignal', loc);
      const acId = siteObjId(ctx, state, instr, 'actl');
      const acFields = Object.create(null);
      acFields.signal = sigRef;
      state = writeHeapCell(state, acId, Object.freeze({
        kind: 'AbortController',
        fields: Object.freeze(acFields),
        typeName: 'AbortController',
        origin: loc,
      }));
      return { state, value: D.objectRef(acId, 'AbortController', loc) };
    }

    // Builtin `new CustomEvent(type, { detail })` / `new Event(type)`.
    if (ctorBuiltin === 'CustomEvent' || ctorBuiltin === 'Event') {
      const evCtorName = ctorBuiltin;
      const typeArg = unwrapPromiseValue(effectiveArgs[0]) || D.concrete('', 'string', loc);
      const initArg = unwrapPromiseValue(effectiveArgs[1]);
      const evFields = Object.create(null);
      evFields.type = typeArg;
      if (evCtorName === 'CustomEvent') {
        let detailVal = null;
        if (initArg && initArg.kind !== D.V.BOTTOM) {
          for (const iv of D.disjunctVariants(initArg)) {
            if (iv && iv.kind === D.V.OBJECT && iv.objId) {
              const ic = D.overlayGet(state.heap, iv.objId);
              if (ic && ic.fields && ic.fields.detail !== undefined) {
                detailVal = detailVal ? D.join(detailVal, ic.fields.detail) : ic.fields.detail;
              }
            }
          }
        }
        evFields.detail = detailVal || D.concrete(null, 'null', loc);
      }
      const evId = siteObjId(ctx, state, instr, 'cev');
      const evCell = Object.freeze({
        kind: 'Event',
        fields: Object.freeze(evFields),
        typeName: evCtorName,
        origin: loc,
      });
      state = writeHeapCell(state, evId, evCell);
      let evRef = D.objectRef(evId, evCtorName, loc);
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      if (reached.labels.size > 0) {
        evRef = D.withLabels(evRef, reached.labels);
        if (reached.chainIds.length > 0) evRef = D.withAssumptionIds(evRef, reached.chainIds);
      }
      return { state, value: evRef };
    }
  
    // Builtin `new Headers(init?)` — live case-insensitive header store.
    if (ctorValue && (ctorValue.typeName === 'GlobalHeadersCtor' || ctorValue.globalName === 'Headers')) {
      const initArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      return constructLiveHeaders(ctx, state, instr, initArg, 'nhdr', effectiveArgs, loc);
    }
  
    // Builtin `new FormData(form?)` — empty safe store for 0-arg `new FormData()`,
    // form-tainted store when initialized from a DOM `<form>` element.
    if (ctorValue && (ctorValue.typeName === 'GlobalFormDataCtor' || ctorValue.globalName === 'FormData')) {
      const formArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const fdId = siteObjId(ctx, state, instr, 'nfd');
      const hasFormArg = !!(formArg && formArg.kind !== D.V.BOTTOM &&
        !(formArg.kind === D.V.CONCRETE && (formArg.value === undefined || formArg.value === null)));
      const fdCellObj = {
        kind: 'FormData',
        fields: Object.freeze(Object.create(null)),
        typeName: 'FormData',
        origin: loc,
      };
      if (hasFormArg) {
        fdCellObj.meta = Object.freeze({ tainted: D.concrete(true, 'boolean', loc) });
      }
      state = writeHeapCell(state, fdId, Object.freeze(fdCellObj));
      let fdRef = D.objectRef(fdId, 'FormData', loc);
      if (hasFormArg) {
        const reached = collectReachableHeapTaint(state, [formArg]);
        const labels = mergeLabelSets(reached.labels, D.freezeSet(['postMessage']));
        fdRef = D.withLabels(fdRef, labels);
        if (reached.chainIds.length > 0) fdRef = D.withAssumptionIds(fdRef, reached.chainIds);
      }
      return { state, value: fdRef };
    }
  
    // Builtin `new URLSearchParams(init?)` — live heap cell supporting exact
    // concrete string / object / pair-array initialization and `.set()`/`.delete()`
    // overrides alongside tainted `location.search` query-param attribution.
    if (ctorValue && (ctorValue.typeName === 'GlobalURLSearchParamsCtor' || ctorValue.globalName === 'URLSearchParams')) {
      const initArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const spId = siteObjId(ctx, state, instr, 'nusp');
      const spEntries = Object.create(null);
      const spMeta = Object.create(null);
      const spMaybeAbsent = new Set();
      let initTainted = false;
      let sizeExact = true;
      let pairCount = 0;
      let hasDupKeys = false;
      const initVars = initArg ? D.disjunctVariants(initArg) : [];
      const multiInit = initVars.length > 1;
      if (multiInit) sizeExact = false;
      const recordEntry = (slot, vVal, isMaybeAbsent) => {
        pairCount++;
        if (hasOwn(spEntries, slot)) {
          hasDupKeys = true;
          spEntries[slot] = D.join(spEntries[slot], vVal);
        } else {
          spEntries[slot] = vVal;
          if (multiInit || isMaybeAbsent) spMaybeAbsent.add(slot);
        }
      };
      const addSpPairItem = async (entry) => {
        if (!entry || entry.kind !== D.V.OBJECT || !entry.objId) { sizeExact = false; return; }
        const ec = D.overlayGet(state.heap, entry.objId);
        let kVal = null;
        let vVal = null;
        if (ec && ec.kind === 'Proxy') {
          const pm = await materializeCustomIterable(ctx, state, instr, entry, false, loc);
          if (pm) {
            state = pm.state;
            if (pm.exact && pm.items.length >= 2) { kVal = pm.items[0]; vVal = pm.items[1]; }
            else { sizeExact = false; if (pm.items.length > 0) vVal = pm.items[0]; }
          } else {
            sizeExact = false;
          }
        } else if (ec && ec.fields) {
          kVal = ec.fields['0'];
          vVal = ec.fields['1'];
        } else {
          sizeExact = false;
        }
        vVal = vVal || D.concrete('', 'string', loc);
        if (kVal && kVal.kind === D.V.CONCRETE && kVal.value != null) {
          recordEntry(String(kVal.value), vVal, false);
        } else {
          sizeExact = false;
          spMeta.any = spMeta.any ? D.join(spMeta.any, vVal) : vVal;
          if (kVal) spMeta.keys = spMeta.keys ? D.join(spMeta.keys, kVal) : kVal;
        }
      };
      for (let ivi = 0; ivi < initVars.length; ivi++) {
        const iv = initVars[ivi];
        if (!iv || iv.kind === D.V.BOTTOM ||
            (iv.kind === D.V.CONCRETE && (iv.value === undefined || iv.value === null))) {
          continue;
        }
        if (iv.kind === D.V.CONCRETE && typeof iv.value === 'string') {
          const parsedSp = new URLSearchParams(iv.value);
          for (const pair of parsedSp) {
            const slot = pair[0];
            let v = D.concrete(pair[1], 'string', loc, iv.labels);
            if (iv.assumptionIds && iv.assumptionIds.length > 0) {
              v = D.withAssumptionIds(v, iv.assumptionIds);
            }
            recordEntry(slot, v, false);
          }
        } else if (iv.kind === D.V.OBJECT && iv.objId) {
          const ic = D.overlayGet(state.heap, iv.objId);
          if (ic && ic.kind === 'URLSearchParams') {
            if (D.cellMeta(ic, 'tainted')) { initTainted = true; sizeExact = false; }
            if (D.cellMeta(ic, 'dupKeys')) hasDupKeys = true;
            const icAny = D.cellMeta(ic, 'any');
            if (icAny) { spMeta.any = spMeta.any ? D.join(spMeta.any, icAny) : icAny; sizeExact = false; }
            const icKeys = D.cellMeta(ic, 'keys');
            if (icKeys) { spMeta.keys = spMeta.keys ? D.join(spMeta.keys, icKeys) : icKeys; sizeExact = false; }
            const icSize = ic.fields && ic.fields.size;
            if (icSize && icSize.kind === D.V.CONCRETE && typeof icSize.value === 'number') {
              pairCount += icSize.value;
            } else {
              sizeExact = false;
            }
            if (ic.entries) {
              for (const k in ic.entries) {
                const ma = !!(ic.maybeAbsentEntries && ic.maybeAbsentEntries.has(k));
                if (ma) { spMaybeAbsent.add(k); sizeExact = false; }
                spEntries[k] = spEntries[k] ? D.join(spEntries[k], ic.entries[k]) : ic.entries[k];
                if (multiInit) spMaybeAbsent.add(k);
              }
            }
          } else if (ic && isArrayCell(iv, ic)) {
            const info = inspectArrayCell(ic);
            const icAny = D.cellMeta(ic, 'any') || D.cellMeta(ic, 'opaqueSource');
            if (info.exactLen === null || info.numKeys.length !== info.exactLen || icAny) {
              sizeExact = false;
              if (icAny) spMeta.any = spMeta.any ? D.join(spMeta.any, icAny) : icAny;
            }
            for (const k in info.fields) {
              if (k === 'length') continue;
              await addSpPairItem(info.fields[k]);
            }
          } else {
            const cust = await materializeCustomIterable(ctx, state, instr, iv, false, loc);
            if (cust) {
              state = cust.state;
              if (!cust.exact) sizeExact = false;
              for (let ci = 0; ci < cust.items.length; ci++) {
                await addSpPairItem(cust.items[ci]);
              }
            } else if (ic && ic.fields) {
              const icAny = D.cellMeta(ic, 'any');
              const icOpaque = D.cellMeta(ic, 'opaqueSource');
              const icComputed = D.cellMeta(ic, 'computedWrite');
              if (icAny) {
                sizeExact = false;
                spMeta.any = spMeta.any ? D.join(spMeta.any, icAny) : icAny;
              }
              if (icOpaque) {
                sizeExact = false;
                spMeta.any = spMeta.any ? D.join(spMeta.any, icOpaque) : icOpaque;
              }
              if (icComputed) {
                sizeExact = false;
                spMeta.any = spMeta.any ? D.join(spMeta.any, icComputed) : icComputed;
              }
              if (D.cellMeta(ic, 'widened')) {
                sizeExact = false;
                if (!spMeta.any) spMeta.any = D.opaque([], 'String', loc);
              }
              for (const k in ic.fields) {
                if (ic.nonEnum && ic.nonEnum.has(k)) continue;
                const ma = !!(ic.maybeAbsentFields && ic.maybeAbsentFields.has(k));
                if (ma) sizeExact = false;
                recordEntry(k, ic.fields[k], ma);
              }
            } else {
              initTainted = true;
              sizeExact = false;
            }
          }
        } else {
          initTainted = true;
          sizeExact = false;
        }
      }
      if (initTainted) {
        spMeta.tainted = D.concrete(true, 'boolean', loc);
      }
      if (hasDupKeys) {
        spMeta.dupKeys = D.concrete(true, 'boolean', loc);
      }
      const spFields = Object.create(null);
      spFields.size = sizeExact
        ? D.withFormula(D.concrete(pairCount, 'number', loc), SMT.mkConst(pairCount))
        : D.interval(0, Infinity, loc, undefined, true);
      const spCellObj = {
        kind: 'URLSearchParams',
        fields: Object.freeze(spFields),
        typeName: 'URLSearchParams',
        origin: loc,
      };
      if (Object.keys(spEntries).length > 0) spCellObj.entries = Object.freeze(spEntries);
      if (Object.keys(spMeta).length > 0) spCellObj.meta = Object.freeze(spMeta);
      if (spMaybeAbsent.size > 0) spCellObj.maybeAbsentEntries = D.freezeSet(spMaybeAbsent);
      state = writeHeapCell(state, spId, Object.freeze(spCellObj));
      let spRef = D.objectRef(spId, 'URLSearchParams', loc);
      const reached = collectReachableHeapTaint(state, effectiveArgs);
      if (reached.labels.size > 0) {
        spRef = D.withLabels(spRef, reached.labels);
        if (reached.chainIds.length > 0) spRef = D.withAssumptionIds(spRef, reached.chainIds);
      }
      return { state, value: spRef };
    }
  
    // Builtin `new XMLHttpRequest()` — unique live cell so `open`,
    // `setRequestHeader`, and `send` correlate per-instance via `thisArg.objId`.
    if (ctorValue && (ctorValue.typeName === 'GlobalXMLHttpRequestCtor' || ctorValue.globalName === 'XMLHttpRequest')) {
      const xhrId = siteObjId(ctx, state, instr, 'nxhr');
      noteObjectAllocation(ctx, state, xhrId);
      const xhrFields = Object.create(null);
      xhrFields.responseType = D.concrete('', 'string', loc);
      xhrFields.withCredentials = D.concrete(false, 'boolean', loc);
      xhrFields.timeout = D.concrete(0, 'number', loc);
      const xhrCell = Object.freeze({
        kind: 'XMLHttpRequest',
        fields: Object.freeze(xhrFields),
        typeName: 'XMLHttpRequest',
        origin: loc,
      });
      state = writeHeapCell(state, xhrId, xhrCell);
      const xhrRef = D.withLabels(
        D.objectRef(xhrId, 'XMLHttpRequest', loc),
        D.freezeSet(['network'])
      );
      return { state, value: xhrRef };
    }

    // Builtin `new WebSocket(url, protocols?)` — unique live cell with WHATWG
    // `url`, `binaryType`, and `readyState` fields so `ws.send(...)` correlates
    // per-instance with its constructing `new WebSocket(url)` site.
    if (ctorValue && (ctorValue.typeName === 'GlobalWebSocketCtor' || ctorValue.globalName === 'WebSocket')) {
      const wsId = siteObjId(ctx, state, instr, 'nws');
      noteObjectAllocation(ctx, state, wsId);
      const wsFields = Object.create(null);
      wsFields.url = effectiveArgs[0] || D.opaque([], 'String', loc);
      wsFields.binaryType = D.concrete('blob', 'string', loc);
      wsFields.readyState = D.concrete(0, 'number', loc);
      const wsCell = Object.freeze({
        kind: 'WebSocket',
        fields: Object.freeze(wsFields),
        typeName: 'WebSocket',
        origin: loc,
      });
      state = writeHeapCell(state, wsId, wsCell);
      const wsRef = D.withLabels(
        D.objectRef(wsId, 'WebSocket', loc),
        D.freezeSet(['network'])
      );
      return { state, value: wsRef };
    }
  
    // Builtin `new MessageChannel()` — allocates linked `port1` and `port2` cells
    // so `port1.postMessage(x)` delivers directly to `port2.onmessage` / listeners.
    if (ctorValue && (ctorValue.typeName === 'GlobalMessageChannelCtor' || ctorValue.globalName === 'MessageChannel')) {
      const mcId = siteObjId(ctx, state, instr, 'nmc');
      const p1Id = siteObjId(ctx, state, instr, 'mp1');
      const p2Id = siteObjId(ctx, state, instr, 'mp2');
      const p1Cell = Object.freeze({
        kind: 'MessagePort',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({ peerPort: D.concrete(p2Id, 'string', loc) }),
        typeName: 'MessagePort',
        origin: loc,
      });
      const p2Cell = Object.freeze({
        kind: 'MessagePort',
        fields: Object.freeze(Object.create(null)),
        meta: Object.freeze({ peerPort: D.concrete(p1Id, 'string', loc) }),
        typeName: 'MessagePort',
        origin: loc,
      });
      state = writeHeapCell(state, p1Id, p1Cell);
      state = writeHeapCell(state, p2Id, p2Cell);
      const mcCell = Object.freeze({
        kind: 'MessageChannel',
        fields: Object.freeze({
          port1: D.objectRef(p1Id, 'MessagePort', loc),
          port2: D.objectRef(p2Id, 'MessagePort', loc),
        }),
        typeName: 'MessageChannel',
        origin: loc,
      });
      state = writeHeapCell(state, mcId, mcCell);
      return { state, value: D.objectRef(mcId, 'MessageChannel', loc) };
    }
  
    // Builtin `new BroadcastChannel(name)` — live cell keyed by channel name so
    // `tx.postMessage(x)` delivers to peer `BroadcastChannel(name)` instances.
    if (ctorValue && (ctorValue.typeName === 'GlobalBroadcastChannelCtor' || ctorValue.globalName === 'BroadcastChannel')) {
      const nameArg = unwrapPromiseValue(effectiveArgs[0]) || D.concrete('', 'string', loc);
      const bcId = siteObjId(ctx, state, instr, 'nbc');
      const bcFields = Object.create(null);
      bcFields.name = nameArg;
      const bcCell = Object.freeze({
        kind: 'BroadcastChannel',
        fields: Object.freeze(bcFields),
        meta: Object.freeze({ channelName: nameArg }),
        typeName: 'BroadcastChannel',
        origin: loc,
      });
      state = writeHeapCell(state, bcId, bcCell);
      return { state, value: D.objectRef(bcId, 'BroadcastChannel', loc) };
    }
    return null;
  }

  return {
    constructWebBuiltin,
  };
}

module.exports = { createConstructWeb };

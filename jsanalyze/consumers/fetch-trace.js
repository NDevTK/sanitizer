// fetch-trace.js — fetch/XHR call-site discovery consumer
// (Wave 12 / Phase E, D11)
//
// Walks a completed trace and extracts every fetch / XHR /
// Beacon / WebSocket / EventSource / WebTransport call site, resolving:
//
//   * URL (concrete string, OneOf union of strings, or
//     tainted opaque)
//   * HTTP method (default GET)
//   * Headers object (when passable as a concrete literal)
//   * Body shape (when the body is a concrete string or
//     FormData / Blob constructor call)
//   * Query-parameter keys, when the URL contains a `?`
//
// The point of this consumer is "discovers APIs that haven't
// been called yet, including URLs, methods, headers, body
// structure, and query params." — the bundle is analyzed
// interprocedurally, so call sites inside functions that
// haven't been reached from the top-level still surface
// (because trace.calls is populated unconditionally during
// the walk).
//
// Public API:
//
//   const ft = require('jsanalyze/consumers/fetch-trace');
//   const sites = await ft.trace(input, options?);
//     // returns Array<FetchCallSite>
//
//   type FetchCallSite = {
//     api: 'fetch' | 'XMLHttpRequest' | 'Beacon' | 'WebSocket' |
//          'EventSource' | 'WebTransport' | 'Request';
//     url: string | null;           // concrete URL if known
//     urlValue: Value;              // raw Value from the trace
//     method: string;               // 'GET' / 'POST' / …
//     headers: Record<string, string> | null;
//     body: string | null;          // concrete body if known
//     bodyValue: Value | null;      // raw Value
//     queryKeys: string[];          // parsed from URL when known
//     site: Location;
//     // Reachability from the function entry — 'reachable' for
//     // every call the engine walked (which is all of them,
//     // interprocedurally).
//     reachable: boolean;
//     // Taint labels on the URL Value (for consumers that
//     // want to filter out call sites whose URL is built
//     // from attacker input).
//     urlLabels: string[];
//   };
//
// Design notes
// ------------
//
//   * Everything comes from trace.calls — no walker reach-in.
//   * Inter-proc tracing is free because the engine walks
//     user functions via applyCall. A `fetch()` inside an
//     event handler that the top-level never triggers still
//     gets analyzed and shows up in trace.calls.
//   * `options.accept` is passed through to the analyser so
//     consumers can reject performance shortcuts (e.g.
//     reject 'summary-reused' for full context sensitivity
//     on fetch-building helpers that get called from many
//     sites).

'use strict';

const { query, smt: SMT } = require('../src/index.js');
const { assertPlainOptions, resolveTrace } = require('./shared.js');
const V = query.value;

// Read the TypeDB-resolved semantic effect attached to `CallInfo.resolved`
// by the engine. Never matches bare function/method names (so shadowed local
// functions like `function fetch()` or `function Request()` produce zero FPs).
function matchFetchApi(callInfo) {
  const eff = callInfo && callInfo.resolved && callInfo.resolved.effect;
  if (!eff || eff.kind !== 'network-request' || eff.xhrOp || eff.wsOp || eff.reqOp) return null;
  return {
    api: eff.transport || 'fetch',
    urlArgIdx: eff.urlArg,
    initArgIdx: eff.initArg,
    methodArgIdx: eff.methodArg,
    bodyArgIdx: eff.bodyArg,
    urlArray: !!eff.urlArray,
  };
}

function buildNodeHttpOptionsUrl(optObj, defaultProtocol) {
  if (!optObj || optObj.kind !== V.KINDS.OBJECT) return null;
  const hostVal = readInitFieldRaw(optObj, 'host');
  const hostnameVal = readInitFieldRaw(optObj, 'hostname');
  if (!hostVal && !hostnameVal) return null;
  const protoVal = readInitFieldRaw(optObj, 'protocol');
  const portVal = readInitFieldRaw(optObj, 'port');
  const pathVal = readInitFieldRaw(optObj, 'path');
  const protoStr = concreteString(protoVal) || defaultProtocol || 'http:';
  const hostStr = concreteString(hostVal);
  const hostnameStr = concreteString(hostnameVal);
  const portRaw = portVal ? V.asConcrete(portVal) : undefined;
  const portStr = (typeof portRaw === 'number' && Number.isFinite(portRaw))
    ? String(portRaw)
    : (typeof portRaw === 'string' && portRaw ? portRaw : null);
  const pathStr = pathVal ? concreteString(pathVal) : '/';
  let authority = hostStr;
  if (authority == null) {
    if (hostnameStr == null) return null;
    authority = portStr != null ? (hostnameStr + ':' + portStr) : hostnameStr;
  }
  const suffix = pathStr != null ? (pathStr.startsWith('/') ? pathStr : '/' + pathStr) : '/<*>';
  const full = protoStr + '//' + authority + suffix;
  return pathStr != null
    ? { concrete: full, pattern: null }
    : { concrete: null, pattern: full };
}

function makeSyntheticDisjunct(variants) {
  const labelSet = new Set();
  const idSet = new Set();
  for (let i = 0; i < variants.length; i++) {
    const v = variants[i];
    if (!v) continue;
    for (const l of valueLabels(v)) labelSet.add(l);
    for (const id of V.assumptionIds(v)) idSet.add(id);
  }
  return Object.freeze({
    kind: V.KINDS.DISJUNCT,
    variants: Object.freeze(variants.slice()),
    labels: labelSet,
    assumptionIds: Array.from(idSet).sort((a, b) => a - b),
  });
}

function collectAssumptionIdsDeep(values) {
  const seen = new Set();
  const visited = new Set();
  const stack = [];
  for (let i = 0; i < values.length; i++) {
    if (values[i] && typeof values[i] === 'object') stack.push(values[i]);
  }
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || typeof cur !== 'object' || visited.has(cur)) continue;
    visited.add(cur);
    for (const id of V.assumptionIds(cur)) seen.add(id);
    const vs = V.variants(cur);
    for (let i = 0; i < vs.length; i++) {
      const v = vs[i];
      if (!v || v === cur) continue;
      if (!visited.has(v)) stack.push(v);
    }
    const ps = V.props(cur);
    if (ps) {
      for (const k in ps) {
        if (ps[k] && typeof ps[k] === 'object' && !visited.has(ps[k])) stack.push(ps[k]);
      }
    }
    const ents = V.entries(cur);
    if (ents) {
      for (let i = 0; i < ents.length; i++) {
        const ev = ents[i] && ents[i].value;
        if (ev && typeof ev === 'object' && !visited.has(ev)) stack.push(ev);
      }
    }
    const dyn = V.dynamicEntries(cur);
    if (dyn) {
      if (dyn.keyValue && !visited.has(dyn.keyValue)) stack.push(dyn.keyValue);
      if (dyn.value && !visited.has(dyn.value)) stack.push(dyn.value);
    }
    const bc = V.blobContent(cur);
    if (bc && !visited.has(bc)) stack.push(bc);
  }
  return Array.from(seen).sort((a, b) => a - b);
}

async function trace(inputOrTrace, options) {
  const t = await resolveTrace(inputOrTrace, options, 'fetch-trace.trace');
  return fromTrace(t, options);
}

function fromTrace(t, options) {
  assertPlainOptions('fetch-trace.fromTrace', options);
  if (!t || typeof t !== 'object') {
    throw new TypeError('fetch-trace.fromTrace: trace must be a Trace returned by analyze()');
  }

  // Correlate XMLHttpRequest.setRequestHeader/send per `open()` epoch and
  // WebSocket.send payloads with `new WebSocket(url)` by owning `objId` / site.
  const networkCalls = query.effects(t, 'network-request');
  const xhrEpochByOpenCall = new Map();
  const activeXhrEpochsByObjId = new Map();
  const wsBodiesBySiteKey = new Map();
  const nodeReqBySiteKey = new Map();
  for (const c of networkCalls) {
    const eff = c && c.resolved && c.resolved.effect;
    if (!eff) continue;
    const args = Array.isArray(c.args) ? c.args : [];
    if (eff.transport === 'NodeClientRequest' && eff.reqOp) {
      const seenKeys = new Set();
      for (const tv of V.variants(c.thisArg)) {
        const provs = tv && Array.isArray(tv.provenance) ? tv.provenance : null;
        if (!provs) continue;
        for (let pi = 0; pi < provs.length; pi++) {
          const p = provs[pi];
          if (!p || p.pos == null || p.endPos == null) continue;
          const sk = (p.file || '') + ':' + p.pos + ':' + p.endPos;
          if (seenKeys.has(sk)) continue;
          seenKeys.add(sk);
          let entry = nodeReqBySiteKey.get(sk);
          if (!entry) {
            entry = {
              headers: Object.create(null),
              lowerKeyToCanon: Object.create(null),
              bodies: [],
              extraValues: [],
            };
            nodeReqBySiteKey.set(sk, entry);
          }
          if (eff.reqOp === 'setHeader') {
            const kVal = args[0];
            const vVal = args[1];
            const kStr = concreteString(kVal);
            const vStr = formatFieldValue(vVal, true);
            if (kStr != null && vStr != null) {
              const lk = kStr.toLowerCase();
              const canon = entry.lowerKeyToCanon[lk] || kStr;
              entry.lowerKeyToCanon[lk] = canon;
              entry.headers[canon] = vStr;
            }
            if (kVal) entry.extraValues.push(kVal);
            if (vVal) entry.extraValues.push(vVal);
          } else if (eff.reqOp === 'write' || eff.reqOp === 'end') {
            const payload = args[0];
            const isCallbackOrNullish = !payload ||
              payload.kind === V.KINDS.CLOSURE ||
              payload.kind === V.KINDS.BOUND_METHOD ||
              V.hasType(payload, 'Function') ||
              (payload.kind === V.KINDS.CONCRETE && (payload.value === undefined || payload.value === null));
            if (!isCallbackOrNullish) {
              if (entry.bodies.indexOf(payload) < 0) entry.bodies.push(payload);
              entry.extraValues.push(payload);
            }
          }
        }
      }
      continue;
    }
    if (eff.transport === 'WebSocket' && eff.wsOp === 'send') {
      const payload = args[0];
      if (!payload) continue;
      const seenKeys = new Set();
      for (const tv of V.variants(c.thisArg)) {
        const provs = tv && Array.isArray(tv.provenance) ? tv.provenance : null;
        if (!provs) continue;
        for (let pi = 0; pi < provs.length; pi++) {
          const p = provs[pi];
          if (!p || p.pos == null || p.endPos == null) continue;
          const sk = (p.file || '') + ':' + p.pos + ':' + p.endPos;
          if (seenKeys.has(sk)) continue;
          seenKeys.add(sk);
          let list = wsBodiesBySiteKey.get(sk);
          if (!list) { list = []; wsBodiesBySiteKey.set(sk, list); }
          if (list.indexOf(payload) < 0) list.push(payload);
        }
      }
      continue;
    }
    if (eff.transport !== 'XMLHttpRequest') continue;
    const objIds = [];
    for (const tv of V.variants(c.thisArg)) {
      if (tv && tv.kind === V.KINDS.OBJECT && tv.objId && objIds.indexOf(tv.objId) < 0) {
        objIds.push(tv.objId);
      }
    }
    if (objIds.length === 0) continue;
    const curPath = (c.pathFormula && c.pathFormula.expr) || null;
    if (!eff.xhrOp) {
      const epoch = {
        openPath: curPath,
        headers: Object.create(null),
        lowerKeyToCanon: Object.create(null),
        headerPaths: Object.create(null),
        headerPathSets: Object.create(null),
        headerObjIds: Object.create(null),
        bodies: [],
        extraValues: [],
      };
      xhrEpochByOpenCall.set(c, epoch);
      for (const oid of objIds) {
        const prevList = activeXhrEpochsByObjId.get(oid) || [];
        // Keep mutually-exclusive branch epochs alive so `if (c) x.open(a); else x.open(b); x.send(p);`
        // correlates headers/body to BOTH branches, while sequential `open()` calls start a new epoch.
        const nextList = [];
        for (let ei = 0; ei < prevList.length; ei++) {
          const pe = prevList[ei];
          if (curPath && pe.openPath && pathsMutuallyExclusive(pe.openPath, curPath)) {
            nextList.push(pe);
          }
        }
        nextList.push(epoch);
        activeXhrEpochsByObjId.set(oid, nextList);
      }
      continue;
    }
    const seenEpochs = new Set();
    for (const oid of objIds) {
      const epochList = activeXhrEpochsByObjId.get(oid);
      if (!epochList || epochList.length === 0) continue;
      for (let ei = 0; ei < epochList.length; ei++) {
        const epoch = epochList[ei];
        if (!epoch || seenEpochs.has(epoch)) continue;
        if (curPath && epoch.openPath && pathsMutuallyExclusive(epoch.openPath, curPath)) continue;
        seenEpochs.add(epoch);
        if (eff.xhrOp === 'setRequestHeader') {
          if (args[0]) epoch.extraValues.push(args[0]);
          if (args[1]) epoch.extraValues.push(args[1]);
          const keyStrs = V.concreteStrings(args[0]);
          const vStr = formatFieldValue(args[1], false);
          if (keyStrs.values.length > 0 && vStr != null) {
            for (let ki = 0; ki < keyStrs.values.length; ki++) {
              const k = keyStrs.values[ki];
              const lk = k.toLowerCase();
              const prevPaths = epoch.headerPaths[lk];
              const prevOids = epoch.headerObjIds[lk];
              const disjointOids = !!(prevOids && prevOids.size > 0 &&
                objIds.every(id => !prevOids.has(id)));
              const exclusive = disjointOids || !!(curPath && Array.isArray(prevPaths) &&
                prevPaths.length > 0 && prevPaths.every(pp => pp && pathsMutuallyExclusive(pp, curPath)));
              if (exclusive && epoch.lowerKeyToCanon[lk]) {
                const canon = epoch.lowerKeyToCanon[lk];
                epoch.headers[canon] = mergeDistinctParts(epoch.headers[canon], vStr, ' | ');
              } else {
                appendCaseInsensitiveHeader(epoch.headers, epoch.lowerKeyToCanon, k, vStr);
              }
              if (!epoch.headerPaths[lk]) {
                epoch.headerPaths[lk] = [];
                epoch.headerPathSets[lk] = new Set();
              }
              if (!epoch.headerObjIds[lk]) epoch.headerObjIds[lk] = new Set();
              for (let oi = 0; oi < objIds.length; oi++) epoch.headerObjIds[lk].add(objIds[oi]);
              const pKey = curPath || '';
              if (!epoch.headerPathSets[lk].has(pKey)) {
                epoch.headerPathSets[lk].add(pKey);
                epoch.headerPaths[lk].push(curPath);
              }
            }
          }
          if (!keyStrs.complete && args[0] && vStr != null) {
            appendCaseInsensitiveHeader(epoch.headers, epoch.lowerKeyToCanon, '<dynamic>', vStr);
          }
        } else if (eff.xhrOp === 'send') {
          if (args.length > 0 && args[0]) {
            const prim = V.concretePrimitives(args[0]);
            const isOnlyNullish = prim.complete && prim.values.every(x => x === null || x === undefined);
            if (!isOnlyNullish && epoch.bodies.indexOf(args[0]) < 0) {
              epoch.bodies.push(args[0]);
            }
          }
        }
      }
    }
  }

  const out = [];
  for (const c of networkCalls) {
    const desc = matchFetchApi(c);
    if (!desc) continue;

    const args = Array.isArray(c.args) ? c.args : [];
    const rawArg0 = args[desc.urlArgIdx] || null;

    // Cache.addAll(urls): expand concrete array elements into individual requests.
    let targetUrlArgs = [rawArg0];
    if (desc.urlArray && rawArg0) {
      const expanded = [];
      const seenConc = new Set();
      for (const av of V.variants(rawArg0)) {
        const props = av && av.kind === V.KINDS.OBJECT ? V.props(av) : null;
        if (!props) continue;
        const idxs = Object.keys(props).filter(k => /^(?:0|[1-9]\d*)$/.test(k)).map(Number).sort((a, b) => a - b);
        for (let ei = 0; ei < idxs.length; ei++) {
          const el = props[String(idxs[ei])];
          const cs = concreteString(el);
          if (cs != null) {
            if (seenConc.has(cs)) continue;
            seenConc.add(cs);
          }
          expanded.push(el);
        }
      }
      if (expanded.length > 0) targetUrlArgs = expanded;
    }

    for (let uai = 0; uai < targetUrlArgs.length; uai++) {
      const rawUrlArg = targetUrlArgs[uai];
      const rawVars = V.variants(rawUrlArg);
      const isReqObj = rawVars.some(rv => rv.kind === V.KINDS.OBJECT && V.hasType(rv, 'Request'));
      const isNodeHttpsApi = desc.api === 'https.request' || desc.api === 'https.get';
      const isNodeHttpApi = isNodeHttpsApi || desc.api === 'http.request' || desc.api === 'http.get';
      let urlValue = rawUrlArg;
      const reqMethods = [];
      let anyReqDynamicMethod = false;
      let anyUnwrapped = false;
      const unwrappedUrls = [];
      let nodeOptsObj = null;
      let nodeOptsUrl = null;
      // Iteratively unwrap Request / URL wrappers (handles `new Request(new URL(...))`).
      const unwrapStack = rawVars.slice().reverse();
      const unwrapSeen = new Set();
      while (unwrapStack.length > 0) {
        const rv = unwrapStack.pop();
        if (!rv || unwrapSeen.has(rv)) continue;
        unwrapSeen.add(rv);
        if (rv.kind === V.KINDS.OBJECT && V.hasType(rv, 'Request')) {
          anyUnwrapped = true;
          const u = readInitFieldRaw(rv, 'url');
          if (u) {
            const uVars = V.variants(u);
            for (let ui = uVars.length - 1; ui >= 0; ui--) unwrapStack.push(uVars[ui]);
          }
          const rawRm = readInitFieldRaw(rv, 'method');
          const rm = extractMethodString(rawRm);
          if (rm && typeof rm === 'string') {
            for (const part of rm.split(' | ')) {
              const up = part.trim().toUpperCase();
              if (up && reqMethods.indexOf(up) === -1) reqMethods.push(up);
            }
            if (hasDynamicMethodVariant(rawRm)) anyReqDynamicMethod = true;
          } else if (hasDynamicMethodVariant(rawRm)) {
            anyReqDynamicMethod = true;
          }
        } else if (rv.kind === V.KINDS.OBJECT && V.hasType(rv, 'URL')) {
          anyUnwrapped = true;
          const u = readInitFieldRaw(rv, 'href');
          if (u) unwrappedUrls.push(u);
        } else if (isNodeHttpApi && rv.kind === V.KINDS.OBJECT && !nodeOptsUrl) {
          const built = buildNodeHttpOptionsUrl(rv, isNodeHttpsApi ? 'https:' : 'http:');
          if (built) {
            nodeOptsObj = rv;
            nodeOptsUrl = built;
            continue;
          }
          unwrappedUrls.push(rv);
        } else {
          unwrappedUrls.push(rv);
        }
      }
      const mergedUrlLabelSet = new Set(valueLabels(rawUrlArg));
      for (let ui = 0; ui < unwrappedUrls.length; ui++) {
        for (const l of valueLabels(unwrappedUrls[ui])) mergedUrlLabelSet.add(l);
      }
      if (anyUnwrapped && unwrappedUrls.length > 0) {
        urlValue = unwrappedUrls.length === 1
          ? unwrappedUrls[0]
          : makeSyntheticDisjunct(unwrappedUrls);
      }
      const url = nodeOptsUrl ? nodeOptsUrl.concrete : concreteString(urlValue);
      const urlPattern = nodeOptsUrl ? nodeOptsUrl.pattern : (url != null ? null : extractUrlPattern(urlValue));
      const queryKeys = extractQueryKeysForValue(url, urlValue);
      const urlLabels = Array.from(mergedUrlLabelSet).sort();

      let method;
      if (reqMethods.length > 0) {
        const list = reqMethods.slice().sort();
        if (anyReqDynamicMethod) list.push('<dynamic>');
        method = list.join(' | ');
      } else if (anyReqDynamicMethod) {
        method = '<dynamic>';
      } else {
        method = 'GET';
      }
      const effectiveInitArg = nodeOptsObj || (desc.initArgIdx != null ? args[desc.initArgIdx] : null);
      if (desc.methodArgIdx != null) {
        const mArg = args[desc.methodArgIdx];
        const m = extractMethodString(mArg);
        const dyn = hasDynamicMethodVariant(mArg);
        if (m) method = dyn ? (m + ' | <dynamic>') : m;
        else if (dyn) method = '<dynamic>';
      } else if (effectiveInitArg != null) {
        const initVars = V.variants(effectiveInitArg);
        const mSet = new Set();
        let anyOmitsMethod = false;
        let anyDynMethod = false;
        for (let vi = 0; vi < initVars.length; vi++) {
          const iv = initVars[vi];
          const rawM = readInitFieldRaw(iv, 'method');
          const m = extractMethodString(rawM);
          const dyn = hasDynamicMethodVariant(rawM);
          if (m) {
            for (const part of m.split(' | ')) mSet.add(part);
            if (dyn) anyDynMethod = true;
            if (V.variants(rawM).some(v => v.kind === V.KINDS.CONCRETE && v.value === undefined)) {
              anyOmitsMethod = true;
            }
          } else if (dyn) {
            anyDynMethod = true;
            if (V.variants(rawM).some(v => v.kind === V.KINDS.CONCRETE && v.value === undefined)) {
              anyOmitsMethod = true;
            }
          } else if (iv.kind === V.KINDS.OPAQUE || iv.kind === V.KINDS.TOP) {
            // An opaque/unknown init argument may specify any HTTP method or omit it (default GET).
            anyDynMethod = true;
            anyOmitsMethod = true;
          } else if (iv.kind === V.KINDS.OBJECT || (iv.kind === V.KINDS.CONCRETE && (iv.value === undefined || iv.value === null))) {
            anyOmitsMethod = true;
          }
        }
        if (mSet.size > 0 || anyDynMethod) {
          if (anyOmitsMethod) {
            if (reqMethods.length > 0) {
              for (const rm of reqMethods) mSet.add(rm);
            } else if (!anyReqDynamicMethod) {
              mSet.add('GET');
            }
          }
          const parts = Array.from(mSet).sort();
          if (anyDynMethod || (anyOmitsMethod && anyReqDynamicMethod)) parts.push('<dynamic>');
          method = parts.join(' | ');
        }
      }
      if (desc.api === 'Beacon') method = 'POST';

      const xhrEpoch = desc.api === 'XMLHttpRequest' ? xhrEpochByOpenCall.get(c) : null;
      const nodeReqEntry = (isNodeHttpApi && c.site)
        ? nodeReqBySiteKey.get((c.site.file || '') + ':' + c.site.pos + ':' + c.site.endPos)
        : null;
      let headers = isReqObj ? canonicalizeHeaders(readInitFieldRaw(rawUrlArg, 'headers')) : null;
      if (effectiveInitArg != null) {
        const h = readInitFieldRaw(effectiveInitArg, 'headers');
        const parsed = canonicalizeHeaders(h);
        if (parsed) {
          headers = parsed;
        } else if (h != null) {
          const hVars = V.variants(h);
          const allExplicitNonNullish = hVars.length > 0 && hVars.every(hv =>
            hv && hv.kind === V.KINDS.OBJECT
          );
          if (allExplicitNonNullish) headers = null;
        }
      } else if (xhrEpoch && Object.keys(xhrEpoch.headers).length > 0) {
        headers = Object.assign(Object.create(null), xhrEpoch.headers);
      }
      if (nodeReqEntry && Object.keys(nodeReqEntry.headers).length > 0) {
        const merged = Object.create(null);
        const lowerToCanon = Object.create(null);
        if (headers) {
          for (const hk in headers) {
            lowerToCanon[hk.toLowerCase()] = hk;
            merged[hk] = headers[hk];
          }
        }
        for (const hk in nodeReqEntry.headers) {
          const lk = hk.toLowerCase();
          const canon = lowerToCanon[lk] || hk;
          lowerToCanon[lk] = canon;
          merged[canon] = nodeReqEntry.headers[hk];
        }
        headers = merged;
      }

      let bodyValue = isReqObj ? readInitFieldRaw(rawUrlArg, 'body') : null;
      if (effectiveInitArg != null) {
        const initBody = readInitFieldRaw(effectiveInitArg, 'body');
        if (initBody != null) bodyValue = initBody;
      } else if (desc.bodyArgIdx != null) {
        bodyValue = args[desc.bodyArgIdx] || null;
      } else if (xhrEpoch && xhrEpoch.bodies.length > 0) {
        bodyValue = xhrEpoch.bodies.length === 1
          ? xhrEpoch.bodies[0]
          : makeSyntheticDisjunct(xhrEpoch.bodies);
      } else if (desc.api === 'WebSocket' && c.site) {
        const wsKey = (c.site.file || '') + ':' + c.site.pos + ':' + c.site.endPos;
        const payloads = wsBodiesBySiteKey.get(wsKey);
        if (payloads && payloads.length === 1) {
          bodyValue = payloads[0];
        } else if (payloads && payloads.length > 1) {
          bodyValue = makeSyntheticDisjunct(payloads);
        }
      }
      if (!bodyValue && nodeReqEntry && nodeReqEntry.bodies.length > 0) {
        bodyValue = nodeReqEntry.bodies.length === 1
          ? nodeReqEntry.bodies[0]
          : makeSyntheticDisjunct(nodeReqEntry.bodies);
      }
      const body = extractBodyString(bodyValue);
      const bodyFields = canonicalizeBodyFields(bodyValue) || parseStringBodyFields(body, bodyValue, headers);
      const assumptionSources = [rawUrlArg, urlValue, effectiveInitArg, bodyValue, c.thisArg, c.callee && c.callee.value];
      if (xhrEpoch && xhrEpoch.extraValues.length > 0) {
        for (let xi = 0; xi < xhrEpoch.extraValues.length; xi++) assumptionSources.push(xhrEpoch.extraValues[xi]);
      }
      if (nodeReqEntry && nodeReqEntry.extraValues.length > 0) {
        for (let xi = 0; xi < nodeReqEntry.extraValues.length; xi++) assumptionSources.push(nodeReqEntry.extraValues[xi]);
      }
      const assumptionIds = collectAssumptionIdsDeep(assumptionSources);

      out.push({
        api: desc.api,
        url,
        urlPattern,
        urlValue,
        method,
        headers,
        body,
        bodyFields,
        bodyValue,
        queryKeys,
        site: c.site,
        reachable: c.reachability !== 'unreachable',
        urlLabels,
        assumptionIds,
      });
    }
  }

  return out;
}

function splitTopConjuncts(expr) {
  const s = String(expr || '').trim();
  if (!s.startsWith('(and ') || !s.endsWith(')')) return [s];
  const inner = s.slice(5, -1).trim();
  const out = [];
  let i = 0;
  const n = inner.length;
  while (i < n) {
    while (i < n && inner[i] === ' ') i++;
    if (i >= n) break;
    const start = i;
    if (inner[i] === '(') {
      let d = 0;
      let inStr = false;
      while (i < n) {
        const ch = inner[i++];
        if (inStr) {
          if (ch === '"' && inner[i] === '"') { i++; continue; }
          if (ch === '"') inStr = false;
          continue;
        }
        if (ch === '"') inStr = true;
        else if (ch === '(') d++;
        else if (ch === ')') { d--; if (d === 0) break; }
      }
    } else {
      while (i < n && inner[i] !== ' ') i++;
    }
    out.push(inner.slice(start, i));
  }
  return out;
}

function pathsMutuallyExclusive(exprA, exprB) {
  if (!exprA || !exprB || exprA === exprB) return false;
  const ca = splitTopConjuncts(exprA);
  const cb = splitTopConjuncts(exprB);
  const setB = new Set(cb);
  for (let i = 0; i < ca.length; i++) {
    const a = ca[i];
    if (setB.has('(not ' + a + ')')) return true;
    if (a.startsWith('(not ') && a.endsWith(')') && setB.has(a.slice(5, -1).trim())) return true;
    const eqA = /^\(=\s+(\S+)\s+("[^"]*"|-?\d+(?:\.\d+)?)\)$/.exec(a);
    if (eqA) {
      for (let j = 0; j < cb.length; j++) {
        const eqB = /^\(=\s+(\S+)\s+("[^"]*"|-?\d+(?:\.\d+)?)\)$/.exec(cb[j]);
        if (eqB && eqB[1] === eqA[1] && eqB[2] !== eqA[2]) return true;
      }
    }
  }
  return false;
}

function hasDynamicMethodVariant(v) {
  if (!v) return false;
  const vs = V.variants(v);
  for (let i = 0; i < vs.length; i++) {
    const x = vs[i];
    if (!x || x.kind === V.KINDS.BOTTOM) continue;
    if (x.kind === V.KINDS.CONCRETE) continue;
    if (x.kind === V.KINDS.ONE_OF) {
      if (!V.concreteStrings(x).complete) return true;
      continue;
    }
    return true;
  }
  return false;
}

function concreteString(v) {
  const c = V.asConcrete(v);
  return typeof c === 'string' ? c : null;
}

function extractMethodString(v) {
  if (!v) return null;
  const single = concreteString(v);
  if (single) return single.toUpperCase();
  const { values } = V.concreteStrings(v);
  if (values.length === 0) return null;
  const seen = new Set();
  const methods = [];
  for (let i = 0; i < values.length; i++) {
    const m = values[i].toUpperCase();
    if (!seen.has(m)) { seen.add(m); methods.push(m); }
  }
  methods.sort();
  return methods.join(' | ');
}

function splitUrlBaseQueryHash(p) {
  const hashIdx = p.indexOf('#');
  const beforeHash = hashIdx >= 0 ? p.slice(0, hashIdx) : p;
  const hashPart = hashIdx >= 0 ? p.slice(hashIdx) : '';
  const qIdx = beforeHash.indexOf('?');
  const base = qIdx >= 0 ? beforeHash.slice(0, qIdx) : beforeHash;
  const query = qIdx >= 0 ? beforeHash.slice(qIdx + 1) : null;
  return { base, query, hashPart };
}

function patternSubsumes(broader, narrower) {
  if (broader === narrower) return true;
  if (broader === '<*>') return true;
  if (broader.indexOf('<*>') < 0) return false;
  const bParts = broader.split('<*>');
  const nParts = narrower.indexOf('<*>') < 0 ? [narrower] : narrower.split('<*>');
  const bFirst = bParts[0];
  const bLast = bParts[bParts.length - 1];
  const nFirst = nParts[0];
  const nLast = nParts[nParts.length - 1];
  if (!nFirst.startsWith(bFirst) || !nLast.endsWith(bLast)) return false;
  if (nParts.length === 1) {
    if (nFirst.length < bFirst.length + bLast.length) return false;
    let cursor = bFirst.length;
    const limit = nFirst.length - bLast.length;
    for (let i = 1; i < bParts.length - 1; i++) {
      const mid = bParts[i];
      if (!mid) continue;
      const found = nFirst.indexOf(mid, cursor);
      if (found < 0 || found + mid.length > limit) return false;
      cursor = found + mid.length;
    }
    return true;
  }
  // Multi-wildcard narrower: every middle literal segment of `broader` must
  // appear in order inside the concrete literal pieces of `narrower`.
  let ni = 0;
  let offset = bFirst.length;
  for (let i = 1; i < bParts.length - 1; i++) {
    const mid = bParts[i];
    if (!mid) continue;
    let matched = false;
    while (ni < nParts.length) {
      const piece = nParts[ni];
      const limit = ni === nParts.length - 1 ? piece.length - bLast.length : piece.length;
      const found = piece.indexOf(mid, offset);
      if (found >= 0 && found + mid.length <= limit) {
        offset = found + mid.length;
        matched = true;
        break;
      }
      ni++;
      offset = 0;
    }
    if (!matched) return false;
  }
  return true;
}

function factorQueryGroup(base, hashPart, entries, strictExact) {
  const paramOrder = [];
  const paramMap = new Map();
  let anyQuery = false;
  let hasWildcardParam = false;
  const uniqueRaw = strictExact ? new Set() : null;
  for (let i = 0; i < entries.length; i++) {
    if (uniqueRaw) {
      if (uniqueRaw.has(entries[i].raw)) return null;
      uniqueRaw.add(entries[i].raw);
    }
    const q = entries[i].query;
    if (q === null) continue;
    anyQuery = true;
    if (q === '') continue;
    const pairs = q.split('&');
    const seenInVariant = new Set();
    for (let pi = 0; pi < pairs.length; pi++) {
      const pair = pairs[pi];
      if (!pair) continue;
      if (pair === '<*>' || pair === '<*>=<*>') {
        hasWildcardParam = true;
        continue;
      }
      const eq = pair.indexOf('=');
      const hasEq = eq >= 0;
      const key = hasEq ? pair.slice(0, eq) : pair;
      const val = hasEq ? pair.slice(eq + 1) : null;
      if (!key || key.indexOf('<*>') >= 0 || seenInVariant.has(key)) return null;
      seenInVariant.add(key);
      let rec = paramMap.get(key);
      if (!rec) {
        rec = { key, count: 0, hasEq: false, hasNoEq: false, values: new Set() };
        paramMap.set(key, rec);
        paramOrder.push(rec);
      }
      rec.count++;
      if (hasEq) {
        rec.hasEq = true;
        rec.values.add(val);
      } else {
        rec.hasNoEq = true;
      }
    }
  }
  if (!anyQuery || (paramOrder.length === 0 && !hasWildcardParam)) return null;
  const renderPair = (rec) => {
    if (!rec.hasEq) return rec.key;
    if (rec.values.size === 1) {
      for (const only of rec.values) return rec.key + '=' + only;
    }
    if (rec.values.has('<*>')) return rec.key + '=<*>';
    const vals = Array.from(rec.values);
    const kept = [];
    for (let i = 0; i < vals.length; i++) {
      let subsumed = false;
      for (let j = 0; j < vals.length; j++) {
        if (i === j) continue;
        if (patternSubsumes(vals[j], vals[i]) &&
            !(patternSubsumes(vals[i], vals[j]) && j > i)) {
          subsumed = true;
          break;
        }
      }
      if (!subsumed) kept.push(vals[i]);
    }
    if (kept.length === 1) return rec.key + '=' + kept[0];
    if (kept.length > 2) return rec.key + '=<*>';
    return rec.key + '=' + kept.join('|');
  };
  const required = [];
  const optional = [];
  const requiredRecs = [];
  const optionalRecs = [];
  for (let i = 0; i < paramOrder.length; i++) {
    const rec = paramOrder[i];
    if (rec.count === entries.length) {
      required.push(renderPair(rec));
      requiredRecs.push(rec);
    } else {
      optional.push(renderPair(rec));
      optionalRecs.push(rec);
    }
  }
  if (hasWildcardParam) optional.push('<*>');
  if (strictExact) {
    // Lossless subset compaction for 2-3 entries: require no wildcard param,
    // exactly one optional param, identical single value on every required
    // param, and exact cardinality `1 + optValues === entries.length` so the
    // factored pattern represents the exact same URL set as the input entries.
    if (hasWildcardParam || optionalRecs.length !== 1) return null;
    for (let i = 0; i < requiredRecs.length; i++) {
      const r = requiredRecs[i];
      if (r.hasEq && r.hasNoEq) return null;
      if (r.hasEq && r.values.size !== 1) return null;
    }
    const opt = optionalRecs[0];
    if (opt.hasEq && opt.hasNoEq) return null;
    const optChoices = opt.hasEq ? opt.values.size : 1;
    if (opt.hasEq && opt.values.has('<*>') && optChoices > 1) return null;
    if (optChoices > 2 || opt.count !== optChoices || (1 + optChoices) !== entries.length) {
      return null;
    }
  }
  let out = base;
  if (required.length > 0) {
    out += '?' + required.join('&');
    for (let i = 0; i < optional.length; i++) out += '[&' + optional[i] + ']';
  } else {
    for (let i = 0; i < optional.length; i++) {
      out += (i === 0 ? '[?' : '[&') + optional[i] + ']';
    }
  }
  return out + hashPart;
}

function compactUrlPatternParts(parts) {
  if (parts.length < 2) return parts;
  const groups = new Map();
  const order = [];
  for (let i = 0; i < parts.length; i++) {
    const p = parts[i];
    const parsed = splitUrlBaseQueryHash(p);
    const key = (parsed.base && parsed.base !== '<*>')
      ? (parsed.base + '\0' + parsed.hashPart)
      : null;
    if (!key) {
      order.push({ kind: 'single', raw: p });
      continue;
    }
    let grp = groups.get(key);
    if (!grp) {
      grp = { kind: 'group', base: parsed.base, hashPart: parsed.hashPart, entries: [] };
      groups.set(key, grp);
      order.push(grp);
    }
    grp.entries.push({ raw: p, query: parsed.query });
  }
  const out = [];
  const seen = new Set();
  const emit = (s) => {
    if (s && !seen.has(s)) {
      seen.add(s);
      out.push(s);
    }
  };
  for (let i = 0; i < order.length; i++) {
    const item = order[i];
    if (item.kind === 'single') {
      emit(item.raw);
      continue;
    }
    if (item.entries.length >= 2) {
      const factored = factorQueryGroup(
        item.base, item.hashPart, item.entries,
        item.entries.length < 4
      );
      if (factored) {
        emit(factored);
        continue;
      }
    }
    for (let j = 0; j < item.entries.length; j++) emit(item.entries[j].raw);
  }
  return out;
}

function extractUrlPatternVariant(target) {
  const strs = V.concreteStrings(target);
  if (strs.complete && strs.values.length > 0) {
    return compactUrlPatternParts(strs.values).join(' | ');
  }
  // Prefer the full SMT concat pattern (which preserves middle literal segments
  // like `&limit=` in `"/api/search?q=" + x + "&limit=" + y + "&sort=asc"`)
  // before falling back to prefix/suffix-only `strPattern`.
  const fExpr = V.formulaExpr(target);
  if (fExpr) {
    const fPat = SMT.extractConcatPattern(fExpr);
    if (fPat) return fPat;
  }
  const pat = V.concatPattern(target);
  if (pat && Array.isArray(pat.parts) && pat.parts.length > 0 && pat.literals && pat.literals.length > 0) {
    return pat.parts.map(p => (p === null ? '<*>' : p)).join('');
  }
  return null;
}

function extractUrlPattern(v) {
  if (!v) return null;
  const vs = V.variants(v);
  if (vs.length > 1) {
    const parts = [];
    const seen = new Set();
    const pushPart = (p) => {
      if (p && !seen.has(p)) {
        seen.add(p);
        parts.push(p);
      }
    };
    for (let i = 0; i < vs.length; i++) {
      const variant = vs[i];
      const c = concreteString(variant);
      if (c != null) {
        pushPart(c);
        continue;
      }
      const strs = V.concreteStrings(variant);
      if (strs.complete && strs.values.length > 0) {
        for (let si = 0; si < strs.values.length; si++) pushPart(strs.values[si]);
        continue;
      }
      pushPart(extractUrlPatternVariant(variant) || '<*>');
    }
    if (parts.length > 0) return compactUrlPatternParts(parts).join(' | ');
  }
  return extractUrlPatternVariant(vs.length === 1 ? vs[0] : v);
}

function valueLabels(v) {
  return V.labels(v).slice().sort();
}

function safeDecodeURIComponent(s) {
  try {
    return decodeURIComponent(s);
  } catch (_) {
    return s;
  }
}

function extractQueryKeys(url) {
  if (!url || typeof url !== 'string') return [];
  const withoutHash = url.split('#')[0];
  const qIdx = withoutHash.indexOf('?');
  if (qIdx < 0) return [];
  const queryStr = withoutHash.slice(qIdx + 1);
  const keys = new Set();
  for (const pair of queryStr.split('&')) {
    const eq = pair.indexOf('=');
    const key = eq >= 0 ? pair.slice(0, eq) : pair;
    if (key && key.indexOf('<*>') < 0) {
      keys.add(safeDecodeURIComponent(key.replace(/\+/g, ' ')));
    }
  }
  return Array.from(keys).sort();
}

function extractQueryKeysForValue(url, urlValue) {
  if (url) return extractQueryKeys(url);
  if (!urlValue) return [];
  const all = new Set();
  for (const v of V.variants(urlValue)) {
    const strs = V.concreteStrings(v);
    if (strs.complete) {
      for (const s of strs.values) {
        for (const k of extractQueryKeys(s)) all.add(k);
      }
      continue;
    }
    const fExpr = V.formulaExpr(v);
    if (fExpr) {
      const fPat = SMT.extractConcatPattern(fExpr);
      if (fPat) {
        for (const k of extractQueryKeys(fPat)) all.add(k);
      }
    }
    const pat = V.concatPattern(v);
    if (pat && Array.isArray(pat.parts) && pat.parts.length > 0 && pat.literals && pat.literals.length > 0) {
      const rendered = pat.parts.map(p => (p === null ? '<*>' : p)).join('');
      for (const k of extractQueryKeys(rendered)) all.add(k);
    }
  }
  return Array.from(all).sort();
}

function readInitFieldRaw(initValue, fieldName) {
  return V.prop(initValue, fieldName);
}

function formatFieldValueVariant(target, allowUndefinedFallback) {
  const prims = V.concretePrimitives(target);
  if (prims.complete) {
    if (prims.values.length === 1 && prims.values[0] === undefined) {
      return allowUndefinedFallback ? '<dynamic>' : null;
    }
    const parts = [];
    for (let i = 0; i < prims.values.length; i++) {
      const x = prims.values[i];
      if (x !== undefined) {
        const s = x === null ? 'null' : String(x);
        if (parts.indexOf(s) < 0) parts.push(s);
      }
    }
    if (parts.length > 0) return parts.join(' | ');
  }
  const labs = valueLabels(target);
  const pat = extractUrlPatternVariant(target);
  if (labs.length > 0) {
    const tag = '<tainted:' + labs.join(',') + '>';
    return pat ? pat.replace(/<\*>/g, tag) : tag;
  }
  if (pat) return pat;
  return '<dynamic>';
}

function formatFieldValue(v, allowUndefinedFallback) {
  if (!v) return allowUndefinedFallback ? '<dynamic>' : null;
  const vs = V.variants(v);
  if (vs.length > 1) {
    const parts = [];
    for (let i = 0; i < vs.length; i++) {
      const s = formatFieldValueVariant(vs[i], allowUndefinedFallback);
      if (s != null) {
        for (const piece of s.split(' | ')) {
          if (parts.indexOf(piece) < 0) parts.push(piece);
        }
      }
    }
    if (parts.length > 0) return parts.join(' | ');
  }
  return formatFieldValueVariant(vs.length === 1 ? vs[0] : v, allowUndefinedFallback);
}

function appendCaseInsensitiveHeader(map, lowerToCanon, key, valStr) {
  const lk = key.toLowerCase();
  if (lowerToCanon[lk]) {
    const canon = lowerToCanon[lk];
    map[canon] = map[canon] + ', ' + valStr;
  } else {
    lowerToCanon[lk] = key;
    map[key] = valStr;
  }
}

function mergeDistinctParts(existing, incoming, sep) {
  const parts = existing.split(sep);
  for (const piece of incoming.split(sep)) {
    if (parts.indexOf(piece) < 0) parts.push(piece);
  }
  return parts.join(sep);
}

function canonicalizeHeadersVariant(hv) {
  if (!hv || hv.kind !== V.KINDS.OBJECT) return null;
  const out = Object.create(null);
  const lowerToCanon = Object.create(null);
  const isHeaders = V.hasType(hv, 'Headers');
  const headerEntries = isHeaders ? V.entries(hv) : null;
  const headerDyn = isHeaders ? V.dynamicEntries(hv) : null;
  if (isHeaders && (headerEntries || headerDyn)) {
    if (headerEntries) {
      for (const ent of headerEntries) {
        if (!ent || typeof ent.key !== 'string') continue;
        const valStr = formatFieldValue(ent.value, false);
        if (valStr != null) {
          appendCaseInsensitiveHeader(out, lowerToCanon, ent.key, valStr);
        }
      }
    }
    if (headerDyn) {
      const dynVal = headerDyn.value
        ? formatFieldValue(headerDyn.value, true)
        : (headerDyn.tainted ? '<tainted:network>' : '<dynamic>');
      appendCaseInsensitiveHeader(out, lowerToCanon, '<dynamic>', dynVal || '<dynamic>');
    }
    return Object.keys(out).length > 0 ? out : null;
  }
  const props = V.props(hv);
  if (!props) return null;
  if (V.hasType(hv, 'Array')) {
    // Array of `[name, value]` tuples.
    for (const idx in props) {
      if (!/^\d+$/.test(idx)) continue;
      const entry = props[idx];
      const ep = V.props(entry);
      if (!ep) continue;
      const k = concreteString(ep['0']);
      const valStr = formatFieldValue(ep['1'], false);
      if (k != null && valStr != null) {
        appendCaseInsensitiveHeader(out, lowerToCanon, k, valStr);
      }
    }
  } else {
    for (const k in props) {
      if (k === 'length') continue;
      const valStr = formatFieldValue(props[k], false);
      if (valStr != null) {
        appendCaseInsensitiveHeader(out, lowerToCanon, k, valStr);
      }
    }
  }
  return Object.keys(out).length > 0 ? out : null;
}

function canonicalizeHeaders(headersValue) {
  const vs = V.variants(headersValue);
  if (vs.length === 0) return null;
  if (vs.length === 1) return canonicalizeHeadersVariant(vs[0]);
  const merged = Object.create(null);
  const lowerToCanon = Object.create(null);
  for (let i = 0; i < vs.length; i++) {
    const sub = canonicalizeHeadersVariant(vs[i]);
    if (sub) {
      for (const k in sub) {
        const lk = k.toLowerCase();
        if (!lowerToCanon[lk]) {
          lowerToCanon[lk] = k;
          merged[k] = sub[k];
        } else {
          const canon = lowerToCanon[lk];
          if (merged[canon] !== sub[k]) {
            merged[canon] = mergeDistinctParts(merged[canon], sub[k], ' | ');
          }
        }
      }
    }
  }
  return Object.keys(merged).length > 0 ? merged : null;
}

function canonicalizeBodyFieldsVariant(bv) {
  if (!bv || bv.kind !== V.KINDS.OBJECT) return null;
  if (!V.hasType(bv, 'FormData') && !V.hasType(bv, 'URLSearchParams')) return null;
  const ents = V.entries(bv);
  const dyn = V.dynamicEntries(bv);
  if (!ents && !dyn) return null;
  const out = Object.create(null);
  if (ents) {
    for (const ent of ents) {
      if (!ent || typeof ent.key !== 'string') continue;
      const formatted = formatFieldValue(ent.value, true);
      if (ent.key in out) {
        out[ent.key] = mergeDistinctParts(out[ent.key], formatted, ', ');
      } else {
        out[ent.key] = formatted;
      }
    }
  }
  if (dyn) {
    const fallbackLabel = V.hasType(bv, 'URLSearchParams') ? '<tainted:url>' : '<tainted:postMessage>';
    const formatted = dyn.value
      ? formatFieldValue(dyn.value, true)
      : (dyn.tainted ? fallbackLabel : '<dynamic>');
    const valStr = formatted || '<dynamic>';
    if ('<dynamic>' in out) {
      out['<dynamic>'] = mergeDistinctParts(out['<dynamic>'], valStr, ', ');
    } else {
      out['<dynamic>'] = valStr;
    }
  }
  return Object.keys(out).length > 0 ? out : null;
}

function canonicalizeBodyFields(bodyValue) {
  const vs = V.variants(bodyValue);
  if (vs.length === 0) return null;
  if (vs.length === 1) return canonicalizeBodyFieldsVariant(vs[0]);
  const merged = Object.create(null);
  for (let i = 0; i < vs.length; i++) {
    const sub = canonicalizeBodyFieldsVariant(vs[i]);
    if (!sub) continue;
    for (const k in sub) {
      if (!(k in merged)) merged[k] = sub[k];
      else if (merged[k] !== sub[k]) merged[k] = mergeDistinctParts(merged[k], sub[k], ' | ');
    }
  }
  return Object.keys(merged).length > 0 ? merged : null;
}

function parseFormEncodedString(str) {
  if (typeof str !== 'string' || !str) return null;
  const out = Object.create(null);
  const parts = str.split('&');
  for (let i = 0; i < parts.length; i++) {
    const part = parts[i];
    if (!part) continue;
    const eq = part.indexOf('=');
    if (eq <= 0) return null;
    const rawK = part.slice(0, eq).replace(/\+/g, ' ');
    const rawV = part.slice(eq + 1).replace(/\+/g, ' ');
    let k = rawK;
    let v = rawV;
    try { k = decodeURIComponent(rawK); } catch (_) { /* keep raw */ }
    try { v = decodeURIComponent(rawV); } catch (_) { /* keep raw */ }
    if (k in out) out[k] = mergeDistinctParts(out[k], v, ', ');
    else out[k] = v;
  }
  return Object.keys(out).length > 0 ? out : null;
}

function parseStringBodyFields(body, bodyValue, headers) {
  let contentType = '';
  if (headers) {
    for (const hk in headers) {
      if (hk.toLowerCase() === 'content-type') {
        contentType = String(headers[hk] || '').toLowerCase();
        break;
      }
    }
  }
  if (typeof body === 'string' && body.length > 0) {
    const trimmed = body.trim();
    if (trimmed.startsWith('{') && trimmed.endsWith('}')) {
      try {
        const parsed = JSON.parse(trimmed);
        if (parsed && typeof parsed === 'object' && !Array.isArray(parsed)) {
          const out = Object.create(null);
          const keys = Object.keys(parsed);
          for (let i = 0; i < keys.length; i++) {
            const k = keys[i];
            const val = parsed[k];
            out[k] = (val !== null && typeof val === 'object') ? JSON.stringify(val) : String(val);
          }
          if (Object.keys(out).length > 0) return out;
        }
      } catch (_) {
        // Not valid JSON; fall through to form check.
      }
    }
    const isFormCt = contentType.indexOf('application/x-www-form-urlencoded') !== -1;
    if (body.indexOf(' | ') < 0 && (isFormCt || /^[^=&\s]+=[^&]*(?:&[^=&\s]+=[^&]*)*$/.test(trimmed))) {
      const form = parseFormEncodedString(trimmed);
      if (form) return form;
    }
  }
  if (bodyValue) {
    const vs = V.variants(bodyValue);
    const out = Object.create(null);
    for (let i = 0; i < vs.length; i++) {
      const bv = vs[i];
      if (!bv) continue;
      const pat = V.concatPattern(bv);
      const labs = valueLabels(bv);
      const dynTag = labs.length > 0 ? '<tainted:' + labs.join(',') + '>' : '<dynamic>';
      let combined = '';
      if (pat && Array.isArray(pat.parts) && pat.parts.length > 0) {
        for (let pi = 0; pi < pat.parts.length; pi++) {
          combined += typeof pat.parts[pi] === 'string' ? pat.parts[pi] : dynTag;
        }
      } else if (pat && pat.prefix) {
        combined = pat.prefix + dynTag + (pat.suffix || '');
      } else {
        const fExpr = V.formulaExpr(bv);
        const fPat = fExpr ? SMT.extractConcatPattern(fExpr) : null;
        if (typeof fPat === 'string' && fPat) {
          combined = fPat.replace(/<\*>/g, dynTag);
        }
      }
      if (!combined) continue;
      const cTrim = combined.trim();
      if (cTrim.startsWith('{') && cTrim.indexOf(':') > 0) {
        // Extract top-level `"key": value` entries from a dynamic JSON-like
        // body pattern (e.g. `JSON.stringify({ a: dyn, b: 1 })` →
        // `{"a":"<dynamic>","b":1}`) without mutating concrete JSON parsing.
        const jsonPairRe = /"([^"\\]+)"\s*:\s*("(?:[^"\\]|\\.)*"|true|false|null|-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|<tainted:[^>]+>|<dynamic>)/g;
        let jm;
        let matchedJson = false;
        while ((jm = jsonPairRe.exec(cTrim)) !== null) {
          const jk = jm[1];
          let jv = jm[2];
          if (jv.length >= 2 && jv[0] === '"' && jv[jv.length - 1] === '"') {
            jv = jv.slice(1, -1);
          }
          if (jk in out) out[jk] = mergeDistinctParts(out[jk], jv, ' | ');
          else out[jk] = jv;
          matchedJson = true;
        }
        if (matchedJson) continue;
      }
      if (combined.indexOf('=') < 0) continue;
      const parts = combined.split('&');
      for (let pi = 0; pi < parts.length; pi++) {
        const part = parts[pi];
        const eq = part.indexOf('=');
        if (eq <= 0) continue;
        const rawK = part.slice(0, eq).replace(/\+/g, ' ');
        if (rawK.indexOf('<dynamic>') >= 0 || rawK.indexOf('<tainted:') >= 0) continue;
        const rawV = part.slice(eq + 1).replace(/\+/g, ' ');
        let k = rawK;
        try { k = decodeURIComponent(rawK); } catch (_) { /* keep raw */ }
        let v = rawV;
        if (rawV.indexOf('<dynamic>') < 0 && rawV.indexOf('<tainted:') < 0) {
          try { v = decodeURIComponent(rawV); } catch (_) { /* keep raw */ }
        }
        if (k in out) out[k] = mergeDistinctParts(out[k], v, ' | ');
        else out[k] = v;
      }
    }
    if (Object.keys(out).length > 0) return out;
  }
  return null;
}

function extractBodyStringVariant(bv, allowOpaqueFallback) {
  if (!bv) return null;
  const strs = V.concreteStrings(bv);
  if (strs.complete && strs.values.length > 0) {
    return strs.values.join(' | ');
  }
  if (bv.kind === V.KINDS.OPAQUE || bv.kind === V.KINDS.STR_PATTERN) {
    const pat = extractUrlPatternVariant(bv);
    const labs = valueLabels(bv);
    const tag = labs.length > 0 ? '<tainted:' + labs.join(',') + '>' : '<dynamic>';
    if (pat) return pat.replace(/<\*>/g, tag);
    if (allowOpaqueFallback) return tag;
    return null;
  }
  if (bv.kind !== V.KINDS.OBJECT) return null;
  if (V.hasType(bv, 'URLSearchParams')) {
    const ents = V.entries(bv);
    if (ents && ents.length > 0) {
      const pairs = [];
      for (const ent of ents) {
        if (!ent || typeof ent.key !== 'string') return null;
        const cv = concreteString(ent.value);
        if (cv == null) return null;
        pairs.push([ent.key, cv]);
      }
      if (typeof URLSearchParams === 'function') {
        return new URLSearchParams(pairs).toString();
      }
      return pairs.map(([k, v]) => encodeURIComponent(k) + '=' + encodeURIComponent(v)).join('&');
    }
  }
  if (V.hasType(bv, 'Blob') || V.hasType(bv, 'File')) {
    const contentVal = V.blobContent(bv);
    if (contentVal) {
      const c = concreteString(contentVal);
      if (c != null) return c;
    }
    const attrs = [];
    const nameProp = V.hasType(bv, 'File') ? V.prop(bv, 'name') : null;
    if (nameProp) {
      const nameStr = concreteString(nameProp);
      if (nameStr) attrs.push('name=' + JSON.stringify(nameStr));
    }
    const typeProp = V.prop(bv, 'type');
    if (typeProp) {
      const mimeStr = formatFieldValue(typeProp, false);
      if (mimeStr && mimeStr !== '<dynamic>') attrs.push('type=' + JSON.stringify(mimeStr));
    }
    const labs = valueLabels(bv);
    if (labs.length > 0) attrs.push('tainted:' + labs.join(','));
    return '<' + (bv.typeName || 'Blob') + (attrs.length > 0 ? ' ' + attrs.join(' ') : '') + '>';
  }
  return null;
}

function extractBodyString(bodyValue) {
  if (!bodyValue) return null;
  const strs = V.concreteStrings(bodyValue);
  if (strs.complete && strs.values.length > 0) return strs.values.join(' | ');
  const vs = V.variants(bodyValue);
  if (vs.length > 1) {
    const firstPass = new Array(vs.length);
    let anyKnown = false;
    for (let i = 0; i < vs.length; i++) {
      firstPass[i] = extractBodyStringVariant(vs[i], false);
      if (firstPass[i] != null) anyKnown = true;
    }
    if (!anyKnown) return null;
    const parts = [];
    const addPiece = (s) => {
      if (s == null) return;
      for (const piece of s.split(' | ')) {
        if (parts.indexOf(piece) < 0) parts.push(piece);
      }
    };
    for (let i = 0; i < vs.length; i++) {
      if (firstPass[i] != null) {
        addPiece(firstPass[i]);
      } else {
        const vv = vs[i];
        const isNullishConcrete = vv && vv.kind === V.KINDS.CONCRETE &&
          (vv.value === undefined || vv.value === null);
        if (!isNullishConcrete) {
          addPiece(extractBodyStringVariant(vv, true));
        }
      }
    }
    return parts.length > 0 ? parts.join(' | ') : null;
  }
  return extractBodyStringVariant(vs.length === 1 ? vs[0] : bodyValue, false);
}

module.exports = Object.freeze({
  trace,
  fromTrace,
});

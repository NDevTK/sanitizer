// transfer/builtins/web.js — DOM & Web-API builtin models (URL, Headers, FormData, DOMParser, TrustedTypes, Channels)
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const { REASONS } = require('../../assumptions.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');

function createWebBuiltins(deps) {
  const {
    hasOwn, mergeLabelSets, unwrapPromiseValue, wrapPromiseValue,
    collectReachableHeapTaint, allocSourceSym, recordSourceDelivery,
    formulaForValue, classifyBlobMime,
    writeHeapField, replaceHeapCell, writeHeapCell,
    collectWebPairEntries, invokeCalleeValue, walkCallback, siteObjId,
    serializeUrlSearchParamsValue, allocArrayFromValues, isCallableValue,
    resolveProxyChain, markMayThrow, markDefiniteThrow,
  } = deps;

  function isStaticRelativeUrlString(s) {
    if (typeof s !== 'string') return false;
    // WHATWG URL §4.3: strip ASCII tabs/newlines and leading/trailing C0 controls + space.
    const cleaned = s.replace(/[\t\n\r]+/g, '').replace(/^[\u0000-\u0020]+|[\u0000-\u0020]+$/g, '');
    if (cleaned.length === 0) return true;
    // Reject protocol-relative (`//`, `/\`, `\/`, `\\`) which can redirect to an arbitrary host.
    if ((cleaned[0] === '/' || cleaned[0] === '\\') && (cleaned[1] === '/' || cleaned[1] === '\\')) {
      return false;
    }
    // Reject absolute schemes (`scheme:`) and leading backslashes.
    if (/^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(cleaned) || cleaned[0] === '\\') return false;
    return true;
  }

  function isStaticRelativeUrlVal(urlArg) {
    if (!urlArg || urlArg.kind === D.V.BOTTOM) return false;
    if (urlArg.kind === D.V.CONCRETE && typeof urlArg.value === 'string') {
      return isStaticRelativeUrlString(urlArg.value);
    }
    if (urlArg.kind === D.V.ONE_OF && urlArg.typeName === 'string' &&
        Array.isArray(urlArg.values) && urlArg.values.length > 0) {
      return urlArg.values.every(isStaticRelativeUrlString);
    }
    return false;
  }

  function isSameOriginScriptSrcVariant(ctx, v, meta) {
    if (v.labels && v.labels.size > 0) return false;
    if (!meta || meta.typeName !== 'HTMLScriptElement' || meta.prop !== 'src') return false;
    const ofile = (typeof meta.file === 'string' && meta.file) ||
      (v.origin && typeof v.origin.file === 'string' && v.origin.file) ||
      (meta.location && typeof meta.location.file === 'string' && meta.location.file) || '';
    if (/^https?:\/\//i.test(ofile)) {
      const ctxUrl = ctx && typeof ctx.contextUrl === 'string' ? ctx.contextUrl : '';
      if (!ctxUrl || typeof URL !== 'function' || typeof URL.canParse !== 'function') return false;
      if (!URL.canParse(ofile) || !URL.canParse(ctxUrl)) return false;
      return new URL(ofile).origin === new URL(ctxUrl).origin;
    }
    return true;
  }

  function isSafeBaseUrlVariant(ctx, v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
      return /^https?:\/\//i.test(v.value.trim());
    }
    if (v.kind === D.V.ONE_OF && v.typeName === 'string' &&
        Array.isArray(v.values) && v.values.length > 0) {
      return v.values.every(s => typeof s === 'string' && /^https?:\/\//i.test(s.trim()));
    }
    if (v.sanitizedFor && (v.sanitizedFor.has('url') || v.sanitizedFor.has('navigation'))) {
      return true;
    }
    if (v.formula && v.formula.symName && ctx && ctx.symbols) {
      const meta = ctx.symbols.table[v.formula.symName];
      if (meta && ((meta.typeName === 'Location' && (meta.prop === 'origin' || meta.prop === 'href')) ||
          (meta.typeName === 'Window' && meta.prop === 'origin') ||
          (meta.typeName === 'Document' && (meta.prop === 'baseURI' || meta.prop === 'URL')) ||
          (meta.typeName === 'HTMLScriptElement' && meta.prop === 'src' && !(v.labels && v.labels.size > 0)))) {
        return true;
      }
    }
    return false;
  }

  function isSameOriginBaseUrlVariant(ctx, v) {
    if (!v || v.kind === D.V.BOTTOM) return false;
    if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
      const ctxUrl = ctx && typeof ctx.contextUrl === 'string' ? ctx.contextUrl : '';
      if (!ctxUrl || typeof URL !== 'function' || typeof URL.canParse !== 'function') return false;
      if (!URL.canParse(v.value) || !URL.canParse(ctxUrl)) return false;
      return new URL(v.value).origin === new URL(ctxUrl).origin;
    }
    if (v.formula && v.formula.symName && ctx && ctx.symbols) {
      const meta = ctx.symbols.table[v.formula.symName];
      if (meta && ((meta.typeName === 'Location' && (meta.prop === 'origin' || meta.prop === 'href')) ||
          (meta.typeName === 'Window' && meta.prop === 'origin') ||
          (meta.typeName === 'Document' && (meta.prop === 'baseURI' || meta.prop === 'URL')) ||
          isSameOriginScriptSrcVariant(ctx, v, meta))) {
        return true;
      }
    }
    return false;
  }

  function isSafeBaseUrlArg(ctx, baseArg) {
    if (!baseArg || baseArg.kind === D.V.BOTTOM) return false;
    const vars = D.disjunctVariants(baseArg);
    if (!vars || vars.length === 0) return false;
    let sawAny = false;
    for (let i = 0; i < vars.length; i++) {
      const v = vars[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      sawAny = true;
      if (!isSafeBaseUrlVariant(ctx, v)) return false;
    }
    return sawAny;
  }

  function isSameOriginBaseUrlArg(ctx, baseArg) {
    if (!baseArg || baseArg.kind === D.V.BOTTOM) return false;
    const vars = D.disjunctVariants(baseArg);
    if (!vars || vars.length === 0) return false;
    let sawAny = false;
    for (let i = 0; i < vars.length; i++) {
      const v = vars[i];
      if (!v || v.kind === D.V.BOTTOM) continue;
      sawAny = true;
      if (!isSameOriginBaseUrlVariant(ctx, v)) return false;
    }
    return sawAny;
  }

function constructLiveUrl(ctx, state, instr, urlArg, baseArg, loc, isParse) {
    const reached = collectReachableHeapTaint(state, baseArg ? [urlArg, baseArg] : [urlArg]);
    const isInputTainted = reached.labels.size > 0;
    const isBaseUndefined = !baseArg || (baseArg.kind === D.V.CONCRETE && baseArg.value === undefined);
    const isConcreteUrl = !isInputTainted &&
      urlArg && urlArg.kind === D.V.CONCRETE && typeof urlArg.value === 'string' &&
      (isBaseUndefined || (baseArg.kind === D.V.CONCRETE && typeof baseArg.value === 'string'));
  
    let parsedUrl = null;
    let resolvedHref = isConcreteUrl ? urlArg.value : null;
    if (isConcreteUrl && typeof URL === 'function' && typeof URL.canParse === 'function') {
      const baseStr = isBaseUndefined ? undefined : baseArg.value;
      if (URL.canParse(urlArg.value, baseStr)) {
        parsedUrl = baseStr !== undefined
          ? new URL(urlArg.value, baseStr)
          : new URL(urlArg.value);
        resolvedHref = parsedUrl.href;
      } else if (isParse) {
        return { state, value: D.concrete(null, 'null', loc) };
      } else {
        state = markDefiniteThrow(ctx, state, D.opaque([], 'TypeError', loc), loc);
        return { state, value: D.bottom() };
      }
    }
  
    const urlId = siteObjId(ctx, state, instr, 'nurl');
    const spId = siteObjId(ctx, state, instr, 'nusp');
    const spFields = Object.create(null);
    const spMeta = Object.create(null);
    spMeta.ownerUrl = D.concrete(urlId, 'string', loc);
    let spEntries = null;
    let pairCount = 0;
    let hasDupKeys = false;
    if (isConcreteUrl && parsedUrl && parsedUrl.searchParams) {
      for (const [pk, pv] of parsedUrl.searchParams) {
        pairCount++;
        if (!spEntries) spEntries = Object.create(null);
        if (!hasOwn(spEntries, pk)) {
          spEntries[pk] = D.concrete(pv, 'string', loc);
        } else {
          hasDupKeys = true;
          spEntries[pk] = D.join(spEntries[pk], D.concrete(pv, 'string', loc));
        }
      }
      spFields.size = D.withFormula(D.concrete(pairCount, 'number', loc), SMT.mkConst(pairCount));
    } else {
      spFields.size = D.interval(0, Infinity, loc, undefined, true);
    }
    if (hasDupKeys) {
      spMeta.dupKeys = D.concrete(true, 'boolean', loc);
    }
    if (isInputTainted || !isConcreteUrl) {
      spMeta.tainted = D.concrete(true, 'boolean', loc);
    }
    const spCellObj = {
      kind: 'URLSearchParams',
      fields: Object.freeze(spFields),
      meta: Object.freeze(spMeta),
      typeName: 'URLSearchParams',
      origin: loc,
    };
    if (spEntries) spCellObj.entries = Object.freeze(spEntries);
    const spCell = Object.freeze(spCellObj);
    state = writeHeapCell(state, spId, spCell);
    let spRef = D.objectRef(spId, 'URLSearchParams', loc);
    if (isInputTainted) {
      spRef = D.withLabels(spRef, reached.labels);
      if (reached.chainIds.length > 0) spRef = D.withAssumptionIds(spRef, reached.chainIds);
    }
  
    const urlFields = Object.create(null);
    urlFields.searchParams = spRef;
    if (isConcreteUrl) {
      urlFields.href = D.concrete(resolvedHref, 'string', loc);
      if (parsedUrl) {
        urlFields.origin = D.concrete(parsedUrl.origin, 'string', loc);
        urlFields.protocol = D.concrete(parsedUrl.protocol, 'string', loc);
        urlFields.host = D.concrete(parsedUrl.host, 'string', loc);
        urlFields.hostname = D.concrete(parsedUrl.hostname, 'string', loc);
        urlFields.port = D.concrete(parsedUrl.port, 'string', loc);
        urlFields.username = D.concrete(parsedUrl.username, 'string', loc);
        urlFields.password = D.concrete(parsedUrl.password, 'string', loc);
        urlFields.pathname = D.concrete(parsedUrl.pathname, 'string', loc);
        urlFields.search = D.concrete(parsedUrl.search, 'string', loc);
        urlFields.hash = D.concrete(parsedUrl.hash, 'string', loc);
      }
    } else {
      const hasBase = !isBaseUndefined;
      const safeBase = hasBase && isSafeBaseUrlArg(ctx, baseArg);
      const isUntaintedStaticRel = !isInputTainted && safeBase && isStaticRelativeUrlVal(urlArg);
      const urlLabels = isInputTainted
        ? reached.labels
        : (isUntaintedStaticRel ? D.EMPTY_LABELS : D.freezeSet(['url']));
      const rawF = urlArg ? formulaForValue(ctx, urlArg, loc) : null;
      const rawPat = urlArg
        ? (urlArg.kind === D.V.STR_PATTERN ? (urlArg.pattern || urlArg) : urlArg.strPattern)
        : null;
      const fPref = rawF ? SMT.extractStaticPrefix(rawF) : '';
      const pPref = (rawPat && typeof rawPat.prefix === 'string') ? rawPat.prefix : '';
      const staticPref = pPref.length > fPref.length ? pPref : fPref;
      const isProvenAbsolute = /^[a-zA-Z][a-zA-Z0-9+.-]*:/.test(staticPref);
      let hrefVal = D.opaque(reached.chainIds, 'String', loc, urlLabels);
      let protoVal = D.opaque(reached.chainIds, 'String', loc, urlLabels);
      let originVal = D.opaque(reached.chainIds, 'String', loc, urlLabels);
      let hostnameVal = D.opaque(reached.chainIds, 'String', loc, urlLabels);
      let hostVal = D.opaque(reached.chainIds, 'String', loc, urlLabels);
      let resolvedF = null;
      let concreteBaseOrigin = null;
      let concreteBaseDir = null;
      let baseIsSameOrigin = false;
      if (hasBase && baseArg && baseArg.kind === D.V.CONCRETE && typeof baseArg.value === 'string' &&
          typeof URL === 'function' && typeof URL.canParse === 'function' && URL.canParse(baseArg.value)) {
        const parsedBase = new URL(baseArg.value);
        if (parsedBase.origin && parsedBase.origin !== 'null') {
          concreteBaseOrigin = parsedBase.origin;
          const basePath = parsedBase.pathname || '/';
          const slashIdx = basePath.lastIndexOf('/');
          const dirPath = slashIdx >= 0 ? basePath.slice(0, slashIdx + 1) : '/';
          concreteBaseDir = parsedBase.origin + dirPath;
        }
      } else if (hasBase && isSameOriginBaseUrlArg(ctx, baseArg)) {
        baseIsSameOrigin = true;
      }
      if (rawF && rawF.stringResult) {
        if (!hasBase || isProvenAbsolute) {
          resolvedF = rawF;
        } else {
          // `new URL(rel, base)` resolves relative paths against `base` while
          // leaving absolute-scheme URLs unchanged; do NOT attach `rawF`
          // verbatim to `u.href` (which would make `rel.startsWith("/") &&
          // u.href.startsWith("https://...")` UNSAT).
          let baseOriginF = null;
          let baseDirF = null;
          if (concreteBaseOrigin && concreteBaseDir) {
            baseOriginF = SMT.mkConst(concreteBaseOrigin);
            baseDirF = SMT.mkConst(concreteBaseDir);
          } else if (baseIsSameOrigin) {
            // Safe page origin (`location.href` / `location.origin` / `document.baseURI`):
            // always `http:` or `https:`, so prefixing a dedicated same-origin symbol
            // with `"http"` covers both `http://...` and `https://...` for Z3 while
            // letting CSP consumers identify same-origin resolution cleanly.
            const seq = (ctx.epochs.baseUrlSym = (ctx.epochs.baseUrlSym || 0) + 1);
            const restSym = SMT.mkSym('__sameOriginBase_' + seq, 'String');
            baseOriginF = SMT.mkConcat(SMT.mkConst('http'), restSym);
            baseDirF = SMT.mkConcat(baseOriginF, SMT.mkConst('/'));
          }
          if (baseOriginF && baseDirF) {
            const isProtoRel = SMT.mkOr(
              SMT.mkOr(SMT.mkPrefixOf(SMT.mkConst('//'), rawF), SMT.mkPrefixOf(SMT.mkConst('/\\'), rawF)),
              SMT.mkOr(SMT.mkPrefixOf(SMT.mkConst('\\/'), rawF), SMT.mkPrefixOf(SMT.mkConst('\\\\'), rawF))
            );
            const isRootRel = SMT.mkAnd(
              SMT.mkOr(SMT.mkPrefixOf(SMT.mkConst('/'), rawF), SMT.mkPrefixOf(SMT.mkConst('\\'), rawF)),
              SMT.mkNot(isProtoRel)
            );
            const hasScheme = SMT.mkContains(rawF, SMT.mkConst(':'));
            const rootResolved = SMT.mkConcat(baseOriginF, rawF);
            const bareResolved = SMT.mkConcat(baseDirF, rawF);
            const nonRootF = SMT.mkIte(SMT.mkOr(hasScheme, isProtoRel), rawF, bareResolved);
            const fullIte = SMT.mkIte(isRootRel, rootResolved, nonRootF);
            if (fullIte && !fullIte.incompatible) resolvedF = fullIte;
          }
        }
      }
      if (resolvedF && resolvedF.stringResult) {
        hrefVal = D.withFormula(hrefVal, SMT.mkApp('js.urlHref', [resolvedF], { stringResult: true }));
        protoVal = D.withFormula(protoVal, SMT.mkApp('js.urlProtocol', [resolvedF], { stringResult: true }));
        originVal = D.withFormula(originVal, SMT.mkApp('js.urlOrigin', [resolvedF], { stringResult: true }));
        hostnameVal = D.withFormula(hostnameVal, SMT.mkApp('js.urlHostname', [resolvedF], { stringResult: true }));
        hostVal = D.withFormula(hostVal, SMT.mkApp('js.urlHost', [resolvedF], { stringResult: true }));
      }
      // Attach an exact runtime `strPattern` prefix onto `u.href` whenever the
      // resolved URL's concrete prefix is known (absolute prefix, or relative
      // prefix resolved against a concrete base URL).
      let lockedHrefPrefix = null;
      let resolvedFromRawPref = false;
      if (staticPref) {
        if (/^(?:(?:data|blob|filesystem|mediastream):|(?:https?|wss?|ftp):\/\/[^/?#\\@\u0000-\u0020]+[/?#])/i.test(staticPref)) {
          lockedHrefPrefix = staticPref;
          resolvedFromRawPref = true;
        } else if (concreteBaseOrigin && concreteBaseDir) {
          if (staticPref.length >= 2 && staticPref[0] === '/' && staticPref[1] !== '/' && staticPref[1] !== '\\') {
            lockedHrefPrefix = concreteBaseOrigin + staticPref;
            resolvedFromRawPref = true;
          } else if (staticPref[0] === '?' || staticPref[0] === '#') {
            lockedHrefPrefix = concreteBaseDir;
          } else if (staticPref[0] !== '/' && staticPref[0] !== '\\') {
            const ns = staticPref.search(/[^A-Za-z0-9+.-]/);
            if (ns >= 0 && staticPref[ns] !== ':' && staticPref[ns] !== '\\') {
              lockedHrefPrefix = concreteBaseOrigin + '/';
            }
          }
        }
      }
      if (lockedHrefPrefix) {
        const isSafeUrlTail = (s) => typeof s === 'string' && s.length > 0 &&
          /^[\x21-\x7e]+$/.test(s) && !/[\\<>"{}|^`]/.test(s) &&
          !/(?:^|\/)\.{1,2}(?:\/|[?#]|$)/.test(s);
        let hrefSuffix = '';
        let hrefExactParts = null;
        if (resolvedFromRawPref && rawPat) {
          if (isSafeUrlTail(rawPat.suffix)) hrefSuffix = rawPat.suffix;
          if (Array.isArray(rawPat.exactParts) && rawPat.exactParts.length >= 2 &&
              typeof rawPat.exactParts[0] === 'string' && rawPat.exactParts[0] === staticPref) {
            let allTailsSafe = true;
            for (let pi = 1; pi < rawPat.exactParts.length; pi++) {
              const seg = rawPat.exactParts[pi];
              if (seg !== null && !isSafeUrlTail(seg)) { allTailsSafe = false; break; }
            }
            if (allTailsSafe) {
              hrefExactParts = Object.freeze([lockedHrefPrefix].concat(rawPat.exactParts.slice(1)));
            }
          }
        }
        const patObj = hrefExactParts
          ? { prefix: lockedHrefPrefix, suffix: hrefSuffix, exactParts: hrefExactParts }
          : { prefix: lockedHrefPrefix, suffix: hrefSuffix };
        hrefVal = Object.freeze(Object.assign({}, hrefVal, {
          strPattern: Object.freeze(patObj),
        }));
      }
      // Relative-path / http(s)-prefix URL scheme & origin soundness (WHATWG URL §4.3):
      //   - `new URL('/items/' + x, location.origin)` (prefix `/[^/\\\x00-\x20]` or `[?#]`
      //     with a safe `http:`/`https:` base) is guaranteed to inherit the base's
      //     `http:`/`https:` scheme and cannot ever produce `javascript:`/`data:`.
      //   - `new URL('https://...' + x)` is already `http:`/`https:`.
      //   - An untainted static relative URL (no scheme, not protocol-relative `//`)
      //     resolved against a guaranteed same-origin or concrete `http(s):` base
      //     inherits that exact scheme AND origin (`U:O`, `U:ascii`, and `U:same-origin`
      //     when same-origin), proving it origin-locked for URL/script/navigation sinks
      //     while keeping HTML/raw-text taint soundness intact when `base` is `document.baseURI`.
      const urlArgTainted = isInputTainted
        ? (collectReachableHeapTaint(state, [urlArg]).labels.size > 0)
        : false;
      const staticRelOriginLocked = !urlArgTainted && hasBase && isStaticRelativeUrlVal(urlArg) &&
        (baseIsSameOrigin || !!(concreteBaseOrigin && /^https?:\/\//i.test(concreteBaseOrigin)));
      const safePrefixScheme = /^https?:\/\//i.test(staticPref) ||
        ((/^\/[^/\\\x00-\x20]/.test(staticPref) || /^[?#]/.test(staticPref)) && safeBase);
      if (staticRelOriginLocked) {
        const lockTokens = [TF.U_PREFIX + 'O', TF.U_ASCII];
        if (baseIsSameOrigin) lockTokens.push('U:same-origin');
        const lockFacts = TF.closeAtom(lockTokens);
        hrefVal = D.withSanitizedFor(hrefVal, TF.unionFacts(lockFacts, hrefVal.sanitizedFor));
        protoVal = D.withSanitizedFor(protoVal, TF.unionFacts(lockFacts, protoVal.sanitizedFor));
      } else if (safePrefixScheme && urlLabels && urlLabels.size > 0) {
        hrefVal = D.withSanitizedFor(hrefVal, ['url', 'navigation']);
        protoVal = D.withSanitizedFor(protoVal, ['url', 'navigation']);
      }
      urlFields.href = hrefVal;
      urlFields.protocol = protoVal;
      urlFields.origin = originVal;
      urlFields.hostname = hostnameVal;
      urlFields.host = hostVal;
      urlFields.search = D.opaque(reached.chainIds, 'String', loc, urlLabels);
      urlFields.hash = D.opaque(reached.chainIds, 'String', loc, urlLabels);
      urlFields.pathname = D.opaque(reached.chainIds, 'String', loc, urlLabels);
    }
    const urlCell = Object.freeze({
      kind: 'URL',
      fields: Object.freeze(urlFields),
      typeName: 'URL',
      origin: loc,
    });
    state = writeHeapCell(state, urlId, urlCell);
    let urlRef = D.objectRef(urlId, 'URL', loc);
    if (isInputTainted) {
      urlRef = D.withLabels(urlRef, reached.labels);
      if (reached.chainIds.length > 0) urlRef = D.withAssumptionIds(urlRef, reached.chainIds);
      if (urlFields.href && urlFields.href.sanitizedFor && urlFields.href.sanitizedFor.has('url')) {
        urlRef = D.withSanitizedFor(urlRef, ['url', 'navigation']);
      }
    }
    if (!isConcreteUrl) {
      if (isParse) {
        return { state, value: D.disjunct([urlRef, D.concrete(null, 'null', loc)], loc) };
      }
      state = markMayThrow(state);
    }
    return { state, value: urlRef };
  }

  async function handleMessaging(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 4b2. EventTarget.dispatchEvent(ev) ---
    if (m === 'dispatchEvent' && effectiveArgs.length >= 1) {
      const evArg = unwrapPromiseValue(effectiveArgs[0]);
      for (const evVar of D.disjunctVariants(evArg)) {
        let evType = null;
        let detailFp = '';
        if (evVar && evVar.kind === D.V.OBJECT && evVar.objId) {
          const ec = D.overlayGet(state.heap, evVar.objId);
          const typeField = ec && ec.fields && ec.fields.type;
          if (typeField && typeField.kind === D.V.CONCRETE && typeof typeField.value === 'string') {
            evType = typeField.value;
          }
          if (ec && ec.fields && ec.fields.detail) {
            detailFp = ':' + D.valueFingerprint(ec.fields.detail);
          }
        }
        if (!evType) continue;
        const evs = ctx.events;
        const prevEv = evs.dispatchedEvents.get(evType);
        evs.dispatchedEvents.set(evType, prevEv ? D.join(prevEv, evVar) : evVar);
        ctx.epochs.dispatchedEvent++;
        if (evs.customEventListeners.has(evType)) {
          const listeners = evs.customEventListeners.get(evType);
          const evFp = D.valueFingerprint(evVar) + detailFp;
          for (let li = 0; li < listeners.length; li++) {
            const item = listeners[li];
            const fireKey = evType + ':' + item.cb.functionId + ':' + evFp;
            if (evs.dispatchedFired.has(fireKey)) continue;
            evs.dispatchedFired.add(fireKey);
            const r = await invokeCalleeValue(
              ctx, state, item.instr || instr, item.cb,
              item.thisValue || tv || D.concrete(undefined, undefined, loc),
              [evVar], item.loc || loc
            );
            state = r.state;
          }
        }
      }
      return { state, value: D.opaque([], 'Boolean', loc) };
    }

    // --- 4b2b. Node EventEmitter.prototype.emit(eventName, ...args) ---
    if (m === 'emit' && effectiveArgs.length >= 1) {
      const nameArg = unwrapPromiseValue(effectiveArgs[0]);
      const evNames = [];
      for (const nv of D.disjunctVariants(nameArg)) {
        if (!nv || nv.kind === D.V.BOTTOM) continue;
        if (nv.kind === D.V.CONCRETE && typeof nv.value === 'string') {
          if (evNames.indexOf(nv.value) === -1) evNames.push(nv.value);
        } else if (nv.kind === D.V.ONE_OF && Array.isArray(nv.values)) {
          for (let i = 0; i < nv.values.length; i++) {
            if (typeof nv.values[i] === 'string' && evNames.indexOf(nv.values[i]) === -1) {
              evNames.push(nv.values[i]);
            }
          }
        }
      }
      if (evNames.length > 0) {
        const emitArgs = effectiveArgs.slice(1);
        const argsFp = emitArgs.map(a => D.valueFingerprint(a)).join(',');
        const tvObjId = (tv && tv.kind === D.V.OBJECT && tv.objId) ? tv.objId : null;
        let thisFp = D.valueFingerprint(tv);
        if (tvObjId && state && state.heap) {
          const tc = D.overlayGetStruct(state.heap, tvObjId);
          if (tc && tc.fields) {
            const fks = Object.keys(tc.fields);
            const fParts = [];
            for (let fi = 0; fi < fks.length && fi < 16; fi++) {
              const fk = fks[fi];
              const fv = tc.fields[fk];
              if (fv && fv.kind !== D.V.BOTTOM) fParts.push(fk + '=' + D.valueFingerprint(fv));
            }
            if (fParts.length > 0) thisFp += '{' + fParts.join(';') + '}';
          }
        }
        const evs = ctx.events;
        for (let ei = 0; ei < evNames.length; ei++) {
          const evName = evNames[ei];
          const prevEm = evs.emittedEventArgs.get(evName);
          if (!prevEm) {
            evs.emittedEventArgs.set(evName, { args: emitArgs.slice(), thisValue: tv });
            ctx.epochs.dispatchedEvent++;
          } else {
            let changed = false;
            const maxLen = Math.max(prevEm.args.length, emitArgs.length);
            for (let ai = 0; ai < maxLen; ai++) {
              const curA = ai < emitArgs.length ? emitArgs[ai] : D.concrete(undefined, undefined, loc);
              const oldA = ai < prevEm.args.length ? prevEm.args[ai] : null;
              const nextA = oldA ? D.join(oldA, curA, ctx.typeDB) : curA;
              if (!oldA || !D.leq(nextA, oldA, ctx.typeDB)) {
                prevEm.args[ai] = nextA;
                changed = true;
              }
            }
            if (tv && (!prevEm.thisValue || !D.leq(tv, prevEm.thisValue, ctx.typeDB))) {
              prevEm.thisValue = prevEm.thisValue ? D.join(prevEm.thisValue, tv, ctx.typeDB) : tv;
              changed = true;
            }
            if (changed) ctx.epochs.dispatchedEvent++;
          }
          if (evs.customEventListeners.has(evName)) {
            const listeners = evs.customEventListeners.get(evName);
            for (let li = 0; li < listeners.length; li++) {
              const item = listeners[li];
              if (!item || !item.cb || !item.cb.functionId) continue;
              if (tvObjId && item.targetObjId && item.targetObjId !== tvObjId) continue;
              if (state.callStack && state.callStack.some(f => f.funcId === item.cb.functionId)) continue;
              const fireKey = 'emit:' + evName + ':' + (tvObjId || '') + ':' + item.cb.functionId + ':' + argsFp + ':' + thisFp;
              if (evs.dispatchedFired.has(fireKey)) continue;
              evs.dispatchedFired.add(fireKey);
              const cbThis = item.hasBoundThis
                ? item.thisValue
                : (tv || item.thisValue || D.concrete(undefined, undefined, loc));
              const r = await invokeCalleeValue(
                ctx, state, item.instr || instr, item.cb,
                cbThis, emitArgs, item.loc || loc
              );
              state = r.state;
            }
          }
        }
      }
      return { state, value: D.opaque([], 'Boolean', loc) };
    }

    // --- 4b3. MessagePort / BroadcastChannel postMessage(payload) ---
    if (m === 'postMessage' && effectiveArgs.length >= 1 && tv.kind === D.V.OBJECT && tv.objId) {
      const chCell = D.overlayGet(state.heap, tv.objId);
      let targetChanKey = null;
      let isBroadcast = false;
      const peer = chCell && chCell.kind === 'MessagePort' ? D.cellMeta(chCell, 'peerPort') : null;
      const cn = chCell && chCell.kind === 'BroadcastChannel' ? D.cellMeta(chCell, 'channelName') : null;
      if (peer) {
        if (peer.kind === D.V.CONCRETE && typeof peer.value === 'string') {
          targetChanKey = 'port:' + peer.value;
        }
      } else if (cn) {
        if (cn.kind === D.V.CONCRETE && typeof cn.value === 'string') {
          targetChanKey = 'bc:' + cn.value;
          isBroadcast = true;
        }
      }
      if (targetChanKey) {
        const payload = unwrapPromiseValue(effectiveArgs[0]) || D.concrete(undefined, undefined, loc);
        const evId = siteObjId(ctx, state, instr, 'mev');
        const evFields = Object.create(null);
        evFields.type = D.concrete('message', 'string', loc);
        evFields.data = payload;
        const evCell = Object.freeze({
          kind: 'Event',
          fields: Object.freeze(evFields),
          typeName: 'MessageEvent',
          origin: loc,
        });
        state = writeHeapCell(state, evId, evCell);
        let evRef = D.objectRef(evId, 'MessageEvent', loc);
        const reached = collectReachableHeapTaint(state, [payload]);
        if (reached.labels.size > 0) {
          evRef = D.withLabels(evRef, reached.labels);
          if (reached.chainIds.length > 0) evRef = D.withAssumptionIds(evRef, reached.chainIds);
        }
        const fp = D.valueFingerprint(payload);
        const evs = ctx.events;
        let msgList = evs.channelMessages.get(targetChanKey);
        if (!msgList) { msgList = []; evs.channelMessages.set(targetChanKey, msgList); }
        if (!msgList.some(entry => entry.senderObjId === tv.objId && entry.fp === fp)) {
          msgList.push({ evRef, senderObjId: tv.objId, fp });
          ctx.epochs.channelMsg++;
        }
        if (evs.channelListeners.has(targetChanKey)) {
          const listeners = evs.channelListeners.get(targetChanKey);
          const calleeName = isBroadcast ? 'BroadcastChannel.onmessage' : 'MessagePort.onmessage';
          for (let li = 0; li < listeners.length; li++) {
            const item = listeners[li];
            if (isBroadcast && item.ownerObjId === tv.objId) continue;
            const fireKey = targetChanKey + ':' + item.cb.functionId + ':' + fp;
            if (evs.channelFired.has(fireKey)) continue;
            evs.channelFired.add(fireKey);
            // WHATWG HTML §9.5.3 / §9.4: posting a message on a MessagePort
            // or BroadcastChannel queues a task on the event loop; it never
            // invokes peer listeners synchronously inside postMessage().
            const handlerContext = {
              event: 'message',
              registrationSite: item.loc || loc,
              calleeName,
            };
            await walkCallback(
              ctx, state, item.cb, item.loc || loc, 'MessageEvent', handlerContext,
              evRef, null, false,
              {
                thisValue: item.thisValue || null,
                eventTarget: item.eventTarget || null,
                calleeName,
                channelDelivery: true,
              }
            );
          }
        }
        return { state, value: D.concrete(undefined, undefined, loc) };
      }
    }
    return null;
  }

  async function handleInstances(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    if (tv.typeName === 'HTMLCanvasElement' && m === 'toDataURL') {
      const dataUrlSym = SMT.mkSym('__canvas_data_url_' + instr._id, 'String');
      const dataUrlFormula = SMT.mkConcat(SMT.mkConst('data:'), dataUrlSym);
      const out = Object.freeze(Object.assign({}, D.withFormula(D.opaque([], 'String', loc), dataUrlFormula), {
        strPattern: Object.freeze({ prefix: 'data:', suffix: '' }),
      }));
      return { state, value: out };
    }
    if ((tv.typeName === 'Request' || tv.typeName === 'Response') && m === 'clone') {
      return { state, value: tv };
    }
    // --- 4a0. Static `data:` URL Response body readers (no network taint) ---
    if (tv.typeName === 'Response' && tv.staticDataUrl) {
      if (m === 'blob' || m === 'text' || m === 'json' || m === 'arrayBuffer' || m === 'formData' || m === 'bytes') {
        const inner = m === 'blob' ? 'Blob'
          : (m === 'text' ? 'String'
            : (m === 'json' ? 'Object'
              : (m === 'formData' ? 'FormData'
                : (m === 'bytes' ? 'Uint8Array' : 'ArrayBuffer'))));
        return { state, value: wrapPromiseValue(D.opaque([], inner, loc), loc) };
      }
    }

    // --- 4a1. `TextEncoder.prototype.encodeInto(source, destination)` ---
    if (tv.typeName === 'TextEncoder' && m === 'encodeInto') {
      const srcArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete('', 'string', loc);
      const dstArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const reached = collectReachableHeapTaint(state, srcArg ? [srcArg] : []);
      const byteVal = D.opaque(reached.chainIds, 'Number', loc, reached.labels);
      const dstVars = dstArg ? D.disjunctVariants(dstArg) : [];
      const multiWeak = weak || dstVars.length > 1;
      let exactRead = null;
      let exactWritten = null;
      const srcConcreteStr = (srcArg && srcArg.kind === D.V.CONCRETE && typeof srcArg.value === 'string')
        ? srcArg.value : null;
      for (let di = 0; di < dstVars.length; di++) {
        const dv = dstVars[di];
        if (!dv || dv.kind !== D.V.OBJECT || !dv.objId) continue;
        const dc = D.overlayGet(state.heap, dv.objId);
        if (!dc || dc.kind !== 'TypedArray') continue;
        const prevAny = D.cellMeta(dc, 'any');
        const nextAny = prevAny ? D.join(prevAny, byteVal) : byteVal;
        const nf = Object.assign(Object.create(null), dc.fields);
        for (const k in nf) {
          if (/^\d+$/.test(k)) nf[k] = D.join(nf[k], byteVal);
        }
        state = replaceHeapCell(state, dv.objId, D.cellPatchMaps(dc, {
          fields: nf,
          meta: { any: nextAny },
        }), multiWeak);
        // Propagate into the backing ArrayBuffer cell so views (`new DataView(buf)`,
        // `new TextDecoder().decode(buf.buffer)`) observe the written bytes.
        const bufRef = dc.fields && dc.fields.buffer;
        if (bufRef && bufRef.kind === D.V.OBJECT && bufRef.objId) {
          const bc = D.overlayGet(state.heap, bufRef.objId);
          if (bc && bc.kind === 'ArrayBuffer') {
            const bPrevAny = D.cellMeta(bc, 'any');
            const bNextAny = bPrevAny ? D.join(bPrevAny, byteVal) : byteVal;
            const wVal = D.concrete(dv.objId, 'string', loc);
            const bPrevW = D.cellMeta(bc, 'writer');
            const bNextW = bPrevW ? D.join(bPrevW, wVal) : wVal;
            state = replaceHeapCell(state, bufRef.objId, D.cellPatchMaps(bc, {
              meta: { any: bNextAny, writer: bNextW },
            }), true);
          }
        }
        if (dstVars.length === 1 && srcConcreteStr !== null &&
            dc.fields && dc.fields.length && dc.fields.length.kind === D.V.CONCRETE &&
            typeof dc.fields.length.value === 'number' && dc.fields.length.value >= 0) {
          const cap = Math.trunc(dc.fields.length.value);
          let readUnits = 0;
          let writtenBytes = 0;
          for (let si = 0; si < srcConcreteStr.length; ) {
            const cp = srcConcreteStr.codePointAt(si);
            const units = cp > 0xffff ? 2 : 1;
            const bytes = cp <= 0x7f ? 1 : (cp <= 0x7ff ? 2 : (cp <= 0xffff ? 3 : 4));
            if (writtenBytes + bytes > cap) break;
            writtenBytes += bytes;
            readUnits += units;
            si += units;
          }
          exactRead = readUnits;
          exactWritten = writtenBytes;
        }
      }
      const resId = siteObjId(ctx, state, instr, 'teio');
      const resFields = Object.create(null);
      resFields.read = exactRead !== null
        ? D.withFormula(D.concrete(exactRead, 'number', loc), SMT.mkConst(exactRead))
        : D.interval(0, Infinity, loc, undefined, true);
      resFields.written = exactWritten !== null
        ? D.withFormula(D.concrete(exactWritten, 'number', loc), SMT.mkConst(exactWritten))
        : D.interval(0, Infinity, loc, undefined, true);
      state = writeHeapCell(state, resId, Object.freeze({
        kind: 'Object',
        fields: Object.freeze(resFields),
        typeName: 'Object',
        origin: loc,
      }));
      return { state, value: D.objectRef(resId, 'Object', loc) };
    }

    if (tv.kind === D.V.OBJECT && tv.objId) {
      const mCell = D.overlayGet(state.heap, tv.objId);
      if (mCell && mCell.kind === 'Proxy') {
        const chain = resolveProxyChain(state, tv, null);
        if (chain.revoked && chain.targets.length === 0) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const liveKinds = new Set([
          'URL', 'URLSearchParams', 'Headers', 'FormData',
          'Request', 'Response', 'FileReader', 'AbortController', 'AbortSignal', 'TrustedTypePolicy',
        ]);
        const webTargets = [];
        for (let ti = 0; ti < chain.targets.length; ti++) {
          const pt = chain.targets[ti];
          if (pt && pt.kind === D.V.OBJECT && pt.objId) {
            const ptc = D.overlayGet(state.heap, pt.objId);
            if (ptc && liveKinds.has(ptc.kind)) webTargets.push(pt);
          }
        }
        if (webTargets.length > 0) {
          if (chain.revoked) state = markMayThrow(state);
          const multiWeak = weak || webTargets.length > 1;
          let accVal = null;
          let anyHandled = false;
          for (let wi = 0; wi < webTargets.length; wi++) {
            const r = await handleInstances(ctx, state, instr, webTargets[wi], effectiveArgs, loc, multiWeak, m);
            if (r) {
              anyHandled = true;
              state = r.state;
              if (r.threw) return r;
              if (r.value) accVal = accVal ? D.join(accVal, r.value, ctx.typeDB) : r.value;
            }
          }
          if (anyHandled) return { state, value: accVal || D.concrete(undefined, undefined, loc) };
        }
      }
      // --- 4d3. Live URL instance methods (`toString()`, `toJSON()`) ---
      if (mCell && (mCell.kind === 'URL' || tv.typeName === 'URL') && (m === 'toString' || m === 'toJSON')) {
        const hrefVal = (mCell.fields && mCell.fields.href) || D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels);
        return { state, value: hrefVal };
      }

      // --- 4d3a. Live Request / Response body readers (`text`, `json`, `blob`, `arrayBuffer`, `formData`, `bytes`) ---
      if (mCell && (mCell.kind === 'Request' || mCell.kind === 'Response') &&
          (m === 'text' || m === 'json' || m === 'blob' || m === 'arrayBuffer' || m === 'formData' || m === 'bytes')) {
        const bodyVal = mCell.fields && mCell.fields.body;
        let textVal;
        if (!bodyVal || (bodyVal.kind === D.V.CONCRETE && (bodyVal.value === undefined || bodyVal.value === null))) {
          textVal = D.concrete('', 'string', loc);
        } else if (bodyVal.kind === D.V.OBJECT && bodyVal.objId) {
          const bc = D.overlayGet(state.heap, bodyVal.objId);
          if (bc && bc.kind === 'Blob') {
            textVal = D.cellMeta(bc, 'blobContent') || D.opaque(bodyVal.assumptionIds || [], 'String', loc, bodyVal.labels);
          } else {
            const reached = collectReachableHeapTaint(state, [bodyVal]);
            textVal = D.opaque(reached.chainIds, 'String', loc, reached.labels);
          }
        } else if ((bodyVal.kind === D.V.CONCRETE && typeof bodyVal.value === 'string') ||
            bodyVal.typeName === 'String' || bodyVal.kind === D.V.STR_PATTERN || bodyVal.kind === D.V.ONE_OF) {
          textVal = bodyVal;
        } else {
          const reached = collectReachableHeapTaint(state, [bodyVal]);
          textVal = D.opaque(reached.chainIds, 'String', loc, reached.labels);
        }
        if (m === 'text') {
          return { state, value: wrapPromiseValue(textVal, loc) };
        }
        if (m === 'blob') {
          const blobId = siteObjId(ctx, state, instr, 'rqb');
          const bFields = Object.create(null);
          bFields.type = D.concrete('', 'string', loc);
          bFields.size = (textVal.kind === D.V.CONCRETE && typeof textVal.value === 'string')
            ? D.concrete(textVal.value.length, 'number', loc)
            : D.interval(0, Infinity, loc, undefined, true);
          const bMeta = Object.create(null);
          bMeta.blobContent = textVal;
          bMeta.blobType = D.concrete('', 'string', loc);
          state = writeHeapCell(state, blobId, Object.freeze({
            kind: 'Blob',
            fields: Object.freeze(bFields),
            meta: Object.freeze(bMeta),
            typeName: 'Blob',
            origin: loc,
          }));
          let blobRef = D.objectRef(blobId, 'Blob', loc);
          if (textVal.labels && textVal.labels.size > 0) {
            blobRef = D.withLabels(blobRef, textVal.labels);
            if (textVal.assumptionIds && textVal.assumptionIds.length > 0) {
              blobRef = D.withAssumptionIds(blobRef, textVal.assumptionIds);
            }
          }
          return { state, value: wrapPromiseValue(blobRef, loc) };
        }
        const inner = m === 'json' ? 'Object'
          : (m === 'arrayBuffer' ? 'ArrayBuffer'
            : (m === 'formData' ? 'FormData' : 'Uint8Array'));
        const reached = collectReachableHeapTaint(state, bodyVal ? [bodyVal] : []);
        return { state, value: wrapPromiseValue(D.opaque(reached.chainIds, inner, loc, reached.labels), loc) };
      }

      // --- 4d3a1. Live FileReader instance methods (W3C File API §8.5) ---
      if (mCell && (mCell.kind === 'FileReader' || tv.typeName === 'FileReader')) {
        if (m === 'abort') {
          const nf = Object.assign(Object.create(null), mCell.fields || {});
          nf.readyState = weak ? D.opaque([], 'Number', loc) : D.concrete(2, 'number', loc);
          state = replaceHeapCell(state, tv.objId, Object.freeze(Object.assign({}, mCell, {
            fields: Object.freeze(nf),
          })), weak);
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (m === 'readAsDataURL' || m === 'readAsText' || m === 'readAsArrayBuffer' || m === 'readAsBinaryString') {
          const blobArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
          const reached = collectReachableHeapTaint(state, blobArg ? [blobArg] : []);
          const labs = mergeLabelSets(reached.labels, D.freezeSet(['file']));
          let resVal = null;
          if (m === 'readAsArrayBuffer') {
            resVal = D.opaque(reached.chainIds, 'ArrayBuffer', loc, labs);
          } else if (m === 'readAsDataURL') {
            let mimePrefix = '';
            let singleMime = null;
            let allHaveMime = true;
            if (blobArg && blobArg.kind !== D.V.BOTTOM) {
              const bVars = D.disjunctVariants(blobArg);
              for (let bi = 0; bi < bVars.length; bi++) {
                const bv = bVars[bi];
                if (bv && bv.kind === D.V.OBJECT && bv.objId) {
                  const bc = D.overlayGet(state.heap, bv.objId);
                  const bt = bc && bc.kind === 'Blob' ? D.cellMeta(bc, 'blobType') : null;
                  if (bt && bt.kind === D.V.CONCRETE && typeof bt.value === 'string' && bt.value.length > 0) {
                    if (singleMime === null) singleMime = bt.value;
                    else if (singleMime !== bt.value) { allHaveMime = false; break; }
                  } else {
                    allHaveMime = false;
                    break;
                  }
                } else {
                  allHaveMime = false;
                  break;
                }
              }
            } else {
              allHaveMime = false;
            }
            if (allHaveMime && singleMime) mimePrefix = singleMime + ';base64,';
            resVal = Object.freeze(Object.assign(
              {},
              D.opaque(reached.chainIds, 'String', loc, labs),
              { strPattern: Object.freeze({ prefix: 'data:' + mimePrefix, suffix: '' }) }
            ));
          } else {
            // readAsText / readAsBinaryString: preserve exact Blob content when available
            let blobText = null;
            if (blobArg && blobArg.kind !== D.V.BOTTOM) {
              const bVars = D.disjunctVariants(blobArg);
              let allBlobText = bVars.length > 0;
              for (let bi = 0; bi < bVars.length; bi++) {
                const bv = bVars[bi];
                if (bv && bv.kind === D.V.OBJECT && bv.objId) {
                  const bc = D.overlayGet(state.heap, bv.objId);
                  const content = bc && bc.kind === 'Blob' ? D.cellMeta(bc, 'blobContent') : null;
                  if (content) {
                    blobText = blobText ? D.join(blobText, content) : content;
                    continue;
                  }
                }
                allBlobText = false;
                break;
              }
              if (allBlobText && blobText) {
                resVal = D.withLabels(blobText, labs);
                if (reached.chainIds.length > 0) resVal = D.withAssumptionIds(resVal, reached.chainIds);
              }
            }
            if (!resVal) {
              resVal = D.opaque(reached.chainIds, 'String', loc, labs);
            }
          }
          const nf = Object.assign(Object.create(null), mCell.fields || {});
          nf.readyState = weak ? D.opaque([], 'Number', loc) : D.concrete(2, 'number', loc);
          nf.result = (weak && nf.result) ? D.join(nf.result, resVal) : resVal;
          state = replaceHeapCell(state, tv.objId, Object.freeze(Object.assign({}, mCell, {
            fields: Object.freeze(nf),
          })), weak);
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
      }

      // --- 4d3a2. Live AbortController / AbortSignal instance methods ---
      if (mCell && (mCell.kind === 'AbortController' || tv.typeName === 'AbortController') && m === 'abort') {
        const arg0 = effectiveArgs.length >= 1 ? effectiveArgs[0] : null;
        const reasonVal = (arg0 && arg0.kind !== D.V.BOTTOM &&
            !(arg0.kind === D.V.CONCRETE && arg0.value === undefined))
          ? arg0
          : D.opaque([], 'DOMException', loc);
        const sigRef = mCell.fields && mCell.fields.signal;
        if (sigRef && sigRef.kind === D.V.OBJECT && sigRef.objId) {
          const sc = D.overlayGet(state.heap, sigRef.objId);
          if (sc) {
            const nf = Object.assign(Object.create(null), sc.fields || {});
            nf.aborted = weak ? D.opaque([], 'Boolean', loc) : D.concrete(true, 'boolean', loc);
            nf.reason = (weak && nf.reason) ? D.join(nf.reason, reasonVal) : reasonVal;
            state = replaceHeapCell(state, sigRef.objId, Object.freeze(Object.assign({}, sc, {
              fields: Object.freeze(nf),
            })), weak);
          }
        }
        return { state, value: D.concrete(undefined, undefined, loc) };
      }
      if (mCell && (mCell.kind === 'AbortSignal' || tv.typeName === 'AbortSignal') && m === 'throwIfAborted') {
        const abortedVal = mCell.fields && mCell.fields.aborted;
        const reasonVal = (mCell.fields && mCell.fields.reason) || D.opaque([], 'DOMException', loc);
        if (abortedVal && abortedVal.kind === D.V.CONCRETE && abortedVal.value === true) {
          return { state, threw: true, thrownValue: reasonVal };
        }
        if (abortedVal && abortedVal.kind === D.V.CONCRETE && abortedVal.value === false) {
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        return {
          state: D.addPendingThrown(markMayThrow(state), reasonVal),
          value: D.concrete(undefined, undefined, loc),
          mayThrow: true,
        };
      }

      // --- 4d3b. Live TrustedTypePolicy instance methods (`createHTML`, `createScript`, `createScriptURL`) ---
      if (mCell && (mCell.kind === 'TrustedTypePolicy' || tv.typeName === 'TrustedTypePolicy') &&
          (m === 'createHTML' || m === 'createScript' || m === 'createScriptURL')) {
        const expectedType = m === 'createHTML' ? 'TrustedHTML'
          : (m === 'createScript' ? 'TrustedScript' : 'TrustedScriptURL');
        const cb = D.cellMeta(mCell, m);
        if (cb && isCallableValue(ctx, cb)) {
          const r = await invokeCalleeValue(ctx, state, instr, cb, tv, effectiveArgs, loc);
          const outVal = r.value ? D.withTypeNames(r.value, [expectedType]) : D.opaque([], expectedType, loc);
          return { state: r.state, value: outVal };
        }
        if (D.cellMeta(mCell, 'hasRules')) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
      }

      // --- 4d4. Live URLSearchParams instance mutations (`set`, `append`, `delete`, `toString`) ---
      if (mCell && (mCell.kind === 'URLSearchParams' || tv.typeName === 'URLSearchParams')) {
        const prevEntries = mCell.entries || Object.create(null);
        const isTainted = !!D.cellMeta(mCell, 'tainted');
        const prevAny = D.cellMeta(mCell, 'any');
        const prevDup = !!D.cellMeta(mCell, 'dupKeys');
        const prevSize = mCell.fields && mCell.fields.size;
        const exactPrevSize = (prevSize && prevSize.kind === D.V.CONCRETE && typeof prevSize.value === 'number')
          ? prevSize.value : null;
        if (m === 'set' || m === 'append') {
          const keyArg = unwrapPromiseValue(effectiveArgs[0]);
          const valArg = effectiveArgs[1] || D.concrete('', 'string', loc);
          const patch = {};
          const metaPatch = {};
          let hasMetaPatch = false;
          let nextSizeVal = D.interval(0, Infinity, loc, undefined, true);
          if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null) {
            const rawKey = String(keyArg.value);
            const existed = hasOwn(prevEntries, rawKey);
            let nextVal;
            if (m === 'set' && !weak) {
              nextVal = valArg;
            } else if (!existed && isTainted) {
              const priorTaint = D.opaque(tv.assumptionIds || [], 'String', loc,
                mergeLabelSets(tv.labels, D.freezeSet(['url'])));
              nextVal = D.join(priorTaint, valArg);
            } else {
              nextVal = prevEntries[rawKey] ? D.join(prevEntries[rawKey], valArg) : valArg;
            }
            patch.entries = { [rawKey]: nextVal };
            if ((m === 'append' && (existed || isTainted || prevAny)) || (weak && isTainted)) {
              metaPatch.dupKeys = D.concrete(true, 'boolean', loc);
              hasMetaPatch = true;
            }
            if (!weak && exactPrevSize !== null) {
              if (m === 'append') {
                const n = exactPrevSize + 1;
                nextSizeVal = D.withFormula(D.concrete(n, 'number', loc), SMT.mkConst(n));
              } else if (!existed) {
                const n = exactPrevSize + 1;
                nextSizeVal = D.withFormula(D.concrete(n, 'number', loc), SMT.mkConst(n));
              } else if (!prevDup) {
                nextSizeVal = D.withFormula(D.concrete(exactPrevSize, 'number', loc), SMT.mkConst(exactPrevSize));
              }
            }
          } else {
            metaPatch.any = prevAny ? D.join(prevAny, valArg) : valArg;
            if (keyArg && keyArg.kind !== D.V.BOTTOM) {
              const prevKeys = D.cellMeta(mCell, 'keys');
              metaPatch.keys = prevKeys ? D.join(prevKeys, keyArg) : keyArg;
            }
            hasMetaPatch = true;
          }
          patch.fields = { size: nextSizeVal };
          if (hasMetaPatch) patch.meta = metaPatch;
          const nc = D.cellPatchMaps(mCell, patch);
          state = replaceHeapCell(state, tv.objId, nc, weak);
          const syncOwnerUrlFromSearchParams = (curState, spCell, extraVals) => {
            const ownerIdVal = D.cellMeta(spCell, 'ownerUrl');
            if (!ownerIdVal || ownerIdVal.kind !== D.V.CONCRETE || typeof ownerIdVal.value !== 'string') return curState;
            const ownerCell = D.overlayGet(curState.heap, ownerIdVal.value);
            if (!ownerCell || !ownerCell.fields) return curState;
            const prevHref = ownerCell.fields.href || D.opaque([], 'String', loc);
            const prevSearch = ownerCell.fields.search || D.opaque([], 'String', loc);
            const ser = (!weak && serializeUrlSearchParamsValue)
              ? serializeUrlSearchParamsValue(curState, tv, loc)
              : null;
            let nextSearch;
            if (ser && ser.kind === D.V.CONCRETE && typeof ser.value === 'string') {
              const sStr = ser.value ? ('?' + ser.value) : '';
              nextSearch = D.withFormula(D.concrete(sStr, 'string', loc, ser.labels), SMT.mkConst(sStr));
              if (ser.assumptionIds && ser.assumptionIds.length > 0) {
                nextSearch = D.withAssumptionIds(nextSearch, ser.assumptionIds);
              }
            } else {
              const searchReached = collectReachableHeapTaint(curState, [prevSearch].concat(extraVals));
              nextSearch = D.opaque(searchReached.chainIds, 'String', loc, searchReached.labels);
            }
            let nextHref = null;
            if (prevHref.kind === D.V.CONCRETE && typeof prevHref.value === 'string') {
              const hIdx = prevHref.value.indexOf('#');
              const beforeHash = hIdx >= 0 ? prevHref.value.slice(0, hIdx) : prevHref.value;
              const hashPart = hIdx >= 0 ? prevHref.value.slice(hIdx) : '';
              const qIdx = beforeHash.indexOf('?');
              const basePart = qIdx >= 0 ? beforeHash.slice(0, qIdx) : beforeHash;
              if (nextSearch.kind === D.V.CONCRETE && typeof nextSearch.value === 'string') {
                const fullHref = basePart + nextSearch.value + hashPart;
                const mergedLbls = mergeLabelSets(prevHref.labels, nextSearch.labels);
                nextHref = D.withFormula(D.concrete(fullHref, 'string', loc, mergedLbls), SMT.mkConst(fullHref));
                const ids = (prevHref.assumptionIds || []).concat(nextSearch.assumptionIds || []);
                if (ids.length > 0) nextHref = D.withAssumptionIds(nextHref, ids);
              } else {
                const reached = collectReachableHeapTaint(curState, [prevHref].concat(extraVals));
                nextHref = D.opaque(reached.chainIds, 'String', loc, reached.labels);
                if (basePart || hashPart) {
                  nextHref = Object.freeze(Object.assign({}, nextHref, {
                    strPattern: Object.freeze({ prefix: basePart, suffix: hashPart }),
                  }));
                }
              }
            } else {
              let prevPre = (prevHref.strPattern && typeof prevHref.strPattern.prefix === 'string')
                ? prevHref.strPattern.prefix : '';
              if (!prevPre && ownerCell.fields.origin && ownerCell.fields.origin.kind === D.V.CONCRETE &&
                  typeof ownerCell.fields.origin.value === 'string' && ownerCell.fields.origin.value !== 'null') {
                const pth = (ownerCell.fields.pathname && ownerCell.fields.pathname.kind === D.V.CONCRETE &&
                  typeof ownerCell.fields.pathname.value === 'string') ? ownerCell.fields.pathname.value : '/';
                prevPre = ownerCell.fields.origin.value + pth;
              }
              const cut = prevPre ? prevPre.search(/[?#]/) : -1;
              const lockedPre = cut >= 0 ? prevPre.slice(0, cut) : prevPre;
              const reached = collectReachableHeapTaint(curState, [prevHref].concat(extraVals));
              nextHref = D.opaque(reached.chainIds, 'String', loc, reached.labels);
              if (lockedPre) {
                nextHref = Object.freeze(Object.assign({}, nextHref, {
                  strPattern: Object.freeze({ prefix: lockedPre, suffix: '' }),
                }));
              }
            }
            curState = writeHeapField(curState, ownerIdVal.value, 'href', nextHref);
            curState = writeHeapField(curState, ownerIdVal.value, 'search', nextSearch);
            return curState;
          };
          // Propagate query updates from `u.searchParams.set/append(...)` back to the owning `URL` object.
          state = syncOwnerUrlFromSearchParams(state, mCell, [keyArg, valArg]);
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (m === 'delete') {
          const keyArg = unwrapPromiseValue(effectiveArgs[0]);
          const hasValueFilter = effectiveArgs.length >= 2 &&
            !(effectiveArgs[1] && effectiveArgs[1].kind === D.V.CONCRETE && effectiveArgs[1].value === undefined);
          const valFilter = hasValueFilter ? unwrapPromiseValue(effectiveArgs[1]) : null;
          let mutated = false;
          if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null) {
            const rawKey = String(keyArg.value);
            if (!hasValueFilter) {
              if (hasOwn(prevEntries, rawKey)) {
                let nc = D.cellDeleteMap(mCell, 'entries', rawKey);
                const exactDec = !weak && exactPrevSize !== null && !prevDup &&
                  !(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(rawKey));
                const nextSize = exactDec
                  ? D.withFormula(D.concrete(Math.max(0, exactPrevSize - 1), 'number', loc), SMT.mkConst(Math.max(0, exactPrevSize - 1)))
                  : D.interval(0, Infinity, loc, undefined, true);
                nc = D.cellPatchMaps(nc, { fields: { size: nextSize } });
                state = replaceHeapCell(state, tv.objId, nc, weak);
                mutated = true;
              } else if (isTainted || prevAny) {
                const nc = D.cellPatchMaps(mCell, { fields: { size: D.interval(0, Infinity, loc, undefined, true) } });
                state = replaceHeapCell(state, tv.objId, nc, weak);
                mutated = true;
              }
            } else if (hasOwn(prevEntries, rawKey)) {
              const prevV = prevEntries[rawKey];
              const exactSingle = !weak && !prevDup && !isTainted && !prevAny &&
                !(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(rawKey)) &&
                prevV && prevV.kind === D.V.CONCRETE && valFilter && valFilter.kind === D.V.CONCRETE;
              if (exactSingle) {
                if (String(prevV.value) === String(valFilter.value)) {
                  let nc = D.cellDeleteMap(mCell, 'entries', rawKey);
                  const nextSize = exactPrevSize !== null
                    ? D.withFormula(D.concrete(Math.max(0, exactPrevSize - 1), 'number', loc), SMT.mkConst(Math.max(0, exactPrevSize - 1)))
                    : D.interval(0, Infinity, loc, undefined, true);
                  nc = D.cellPatchMaps(nc, { fields: { size: nextSize } });
                  state = replaceHeapCell(state, tv.objId, nc, false);
                  mutated = true;
                }
              } else {
                const nextMa = new Set(mCell.maybeAbsentEntries || []);
                nextMa.add(rawKey);
                const nc = D.cellPatchMaps(
                  mCell,
                  { fields: { size: D.interval(0, Infinity, loc, undefined, true) } },
                  { maybeAbsentEntries: D.freezeSet(nextMa) }
                );
                state = replaceHeapCell(state, tv.objId, nc, weak);
                mutated = true;
              }
            } else if (isTainted || prevAny) {
              const nc = D.cellPatchMaps(mCell, { fields: { size: D.interval(0, Infinity, loc, undefined, true) } });
              state = replaceHeapCell(state, tv.objId, nc, weak);
              mutated = true;
            }
          } else {
            const existingKeys = Object.keys(prevEntries);
            const extra = existingKeys.length > 0
              ? { maybeAbsentEntries: D.freezeSet(new Set(existingKeys)) }
              : null;
            const nc = D.cellPatchMaps(
              mCell,
              { fields: { size: D.interval(0, Infinity, loc, undefined, true) } },
              extra
            );
            state = replaceHeapCell(state, tv.objId, nc, weak);
            mutated = true;
          }
          if (mutated) {
            const ownerIdVal = D.cellMeta(mCell, 'ownerUrl');
            if (ownerIdVal && ownerIdVal.kind === D.V.CONCRETE && typeof ownerIdVal.value === 'string') {
              const ownerCell = D.overlayGet(state.heap, ownerIdVal.value);
              if (ownerCell && ownerCell.fields) {
                const prevHref = ownerCell.fields.href || D.opaque([], 'String', loc);
                const prevSearch = ownerCell.fields.search || D.opaque([], 'String', loc);
                const ser = (!weak && serializeUrlSearchParamsValue)
                  ? serializeUrlSearchParamsValue(state, tv, loc)
                  : null;
                let nextSearch;
                if (ser && ser.kind === D.V.CONCRETE && typeof ser.value === 'string') {
                  const sStr = ser.value ? ('?' + ser.value) : '';
                  nextSearch = D.withFormula(D.concrete(sStr, 'string', loc, ser.labels), SMT.mkConst(sStr));
                  if (ser.assumptionIds && ser.assumptionIds.length > 0) {
                    nextSearch = D.withAssumptionIds(nextSearch, ser.assumptionIds);
                  }
                } else {
                  const searchReached = collectReachableHeapTaint(state, [prevSearch]);
                  nextSearch = D.opaque(searchReached.chainIds, 'String', loc, searchReached.labels);
                }
                let nextHref;
                if (prevHref.kind === D.V.CONCRETE && typeof prevHref.value === 'string') {
                  const hIdx = prevHref.value.indexOf('#');
                  const beforeHash = hIdx >= 0 ? prevHref.value.slice(0, hIdx) : prevHref.value;
                  const hashPart = hIdx >= 0 ? prevHref.value.slice(hIdx) : '';
                  const qIdx = beforeHash.indexOf('?');
                  const basePart = qIdx >= 0 ? beforeHash.slice(0, qIdx) : beforeHash;
                  if (nextSearch.kind === D.V.CONCRETE && typeof nextSearch.value === 'string') {
                    const fullHref = basePart + nextSearch.value + hashPart;
                    nextHref = D.withFormula(D.concrete(fullHref, 'string', loc, mergeLabelSets(prevHref.labels, nextSearch.labels)), SMT.mkConst(fullHref));
                    const ids = (prevHref.assumptionIds || []).concat(nextSearch.assumptionIds || []);
                    if (ids.length > 0) nextHref = D.withAssumptionIds(nextHref, ids);
                  } else {
                    const reached = collectReachableHeapTaint(state, [prevHref]);
                    nextHref = D.opaque(reached.chainIds, 'String', loc, reached.labels);
                    if (basePart || hashPart) {
                      nextHref = Object.freeze(Object.assign({}, nextHref, {
                        strPattern: Object.freeze({ prefix: basePart, suffix: hashPart }),
                      }));
                    }
                  }
                } else {
                  let prevPre = (prevHref.strPattern && typeof prevHref.strPattern.prefix === 'string')
                    ? prevHref.strPattern.prefix : '';
                  const cut = prevPre ? prevPre.search(/[?#]/) : -1;
                  const lockedPre = cut >= 0 ? prevPre.slice(0, cut) : prevPre;
                  const reached = collectReachableHeapTaint(state, [prevHref]);
                  nextHref = D.opaque(reached.chainIds, 'String', loc, reached.labels);
                  if (lockedPre) {
                    nextHref = Object.freeze(Object.assign({}, nextHref, {
                      strPattern: Object.freeze({ prefix: lockedPre, suffix: '' }),
                    }));
                  }
                }
                state = writeHeapField(state, ownerIdVal.value, 'href', nextHref);
                state = writeHeapField(state, ownerIdVal.value, 'search', nextSearch);
              }
            }
          }
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (m === 'has') {
          const keyArg = unwrapPromiseValue(effectiveArgs[0]);
          const hasValueFilter = effectiveArgs.length >= 2 &&
            !(effectiveArgs[1] && effectiveArgs[1].kind === D.V.CONCRETE && effectiveArgs[1].value === undefined);
          const valFilter = hasValueFilter ? unwrapPromiseValue(effectiveArgs[1]) : null;
          if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null) {
            const rawKey = String(keyArg.value);
            if (hasOwn(prevEntries, rawKey)) {
              if (hasValueFilter) {
                const prevV = prevEntries[rawKey];
                if (!prevDup && !isTainted && !prevAny &&
                    !(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(rawKey)) &&
                    prevV && prevV.kind === D.V.CONCRETE && valFilter && valFilter.kind === D.V.CONCRETE) {
                  const eq = String(prevV.value) === String(valFilter.value);
                  return { state, value: D.withFormula(D.concrete(eq, 'boolean', loc), SMT.mkConst(eq)) };
                }
                return { state, value: D.opaque([], 'Boolean', loc) };
              }
              if (mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(rawKey)) {
                return { state, value: D.opaque([], 'Boolean', loc) };
              }
              return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
            }
            if (!isTainted && !prevAny) {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
          }
          return { state, value: D.opaque([], 'Boolean', loc) };
        }
        if (m === 'keys' || m === 'values' || m === 'entries') {
          const items = [];
          for (const k in prevEntries) {
            const kVal = D.concrete(k, 'string', loc);
            const vVal = prevEntries[k];
            if (m === 'keys') items.push(kVal);
            else if (m === 'values') items.push(vVal);
            else {
              const pair = allocArrayFromValues(ctx, state, instr, 'spe', [kVal, vVal], 2, loc);
              state = pair.state;
              items.push(pair.ref);
            }
          }
          const prevKeys = D.cellMeta(mCell, 'keys');
          if (prevAny || prevKeys) {
            const anyK = prevKeys || D.opaque([], 'String', loc);
            const anyV = prevAny || D.opaque([], 'String', loc);
            if (m === 'keys') items.push(anyK);
            else if (m === 'values') items.push(anyV);
            else {
              const pair = allocArrayFromValues(ctx, state, instr, 'spe', [anyK, anyV], 2, loc);
              state = pair.state;
              items.push(pair.ref);
            }
          }
          if (isTainted) {
            const tvVal = D.opaque(tv.assumptionIds || [], 'String', loc,
              mergeLabelSets(tv.labels, D.freezeSet(['url'])));
            if (m === 'keys' || m === 'values') items.push(tvVal);
            else {
              const pair = allocArrayFromValues(ctx, state, instr, 'spe', [tvVal, tvVal], 2, loc);
              state = pair.state;
              items.push(pair.ref);
            }
          }
          const hasDyn = !!(prevAny || prevKeys || isTainted || (mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.size > 0));
          const arr = allocArrayFromValues(ctx, state, instr, 'spi', items, hasDyn ? null : items.length, loc);
          return { state: arr.state, value: arr.ref };
        }
        if (m === 'toString') {
          if (serializeUrlSearchParamsValue) {
            const ser = serializeUrlSearchParamsValue(state, tv, loc);
            if (ser) return { state, value: ser };
          }
          const vals = [tv];
          for (const k in prevEntries) vals.push(prevEntries[k]);
          if (prevAny) vals.push(prevAny);
          const prevKeys = D.cellMeta(mCell, 'keys');
          if (prevKeys) vals.push(prevKeys);
          const reached = collectReachableHeapTaint(state, vals);
          if (isTainted) {
            const labels = mergeLabelSets(reached.labels, D.freezeSet(['url']));
            return { state, value: D.opaque(reached.chainIds, 'String', loc, labels) };
          }
          return { state, value: D.opaque(reached.chainIds, 'String', loc, reached.labels) };
        }
      }

      // --- 4d5. Live Headers & FormData instance methods ---
      if (mCell && (mCell.kind === 'Headers' || mCell.kind === 'FormData')) {
        const isHeaders = mCell.kind === 'Headers';
        const fallbackLabel = isHeaders ? 'network' : 'postMessage';
        const entries = mCell.entries || Object.create(null);
        const anyVal = D.cellMeta(mCell, 'any');
        const keysVal = D.cellMeta(mCell, 'keys');
        const isTainted = !!D.cellMeta(mCell, 'tainted');
        const findSlot = (rawName) => {
          if (hasOwn(entries, rawName)) return rawName;
          if (!isHeaders) return null;
          const lower = rawName.toLowerCase();
          for (const k in entries) {
            if (k.toLowerCase() === lower) return k;
          }
          return null;
        };
        if (m === 'set' || m === 'append') {
          const keyArg = unwrapPromiseValue(effectiveArgs[0]);
          const valArg = effectiveArgs[1] || D.concrete('', 'string', loc);
          let nc;
          if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null) {
            const rawKey = String(keyArg.value);
            const existing = findSlot(rawKey);
            const slot = existing || rawKey;
            const entryPatch = Object.create(null);
            const patch = { entries: entryPatch };
            if (m === 'set' && !weak) {
              if (existing && existing !== rawKey) entryPatch[existing] = undefined;
              entryPatch[rawKey] = valArg;
            } else if (m === 'append' && isHeaders && !weak && existing &&
                !(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(existing)) &&
                entries[existing] && entries[existing].kind === D.V.CONCRETE && typeof entries[existing].value === 'string' &&
                valArg && valArg.kind === D.V.CONCRETE && typeof valArg.value === 'string') {
              entryPatch[existing] = D.concrete(entries[existing].value + ', ' + valArg.value, 'string', loc);
            } else {
              entryPatch[slot] = entries[slot] ? D.join(entries[slot], valArg) : valArg;
              if (m === 'append' && !isHeaders && existing) {
                patch.meta = { dupKeys: D.concrete(true, 'boolean', loc) };
              }
            }
            nc = D.cellPatchMaps(mCell, patch);
          } else {
            const metaPatch = { any: anyVal ? D.join(anyVal, valArg) : valArg };
            if (keyArg && keyArg.kind !== D.V.BOTTOM) {
              metaPatch.keys = keysVal ? D.join(keysVal, keyArg) : keyArg;
            }
            nc = D.cellPatchMaps(mCell, { meta: metaPatch });
          }
          state = replaceHeapCell(state, tv.objId, nc, weak);
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (m === 'delete') {
          const keyArg = unwrapPromiseValue(effectiveArgs[0]);
          if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null) {
            const existing = findSlot(String(keyArg.value));
            if (existing) {
              const nc = D.cellDeleteMap(mCell, 'entries', existing);
              state = replaceHeapCell(state, tv.objId, nc, weak);
            }
          } else {
            const existingKeys = Object.keys(entries);
            if (existingKeys.length > 0) {
              const nc = D.cellPatchMaps(mCell, null, { maybeAbsentEntries: D.freezeSet(new Set(existingKeys)) });
              state = replaceHeapCell(state, tv.objId, nc, weak);
            }
          }
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
        if (m === 'has') {
          const keyArg = unwrapPromiseValue(effectiveArgs[0]);
          if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null) {
            const existing = findSlot(String(keyArg.value));
            if (existing) {
              if (mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(existing)) {
                return { state, value: D.opaque([], 'Boolean', loc) };
              }
              return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
            }
            if (!isTainted && !anyVal) {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
          }
          return { state, value: D.opaque([], 'Boolean', loc) };
        }
        if (m === 'get' || (!isHeaders && m === 'getAll')) {
          const keyArg = unwrapPromiseValue(effectiveArgs[0]);
          let res = null;
          if (keyArg && keyArg.kind === D.V.CONCRETE && keyArg.value != null) {
            const existing = findSlot(String(keyArg.value));
            if (existing) res = entries[existing];
            if (anyVal) res = res ? D.join(res, anyVal) : anyVal;
            const guaranteedPresent = !!(existing && !weak &&
              !(mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.has(existing)));
            if (isTainted) {
              const fallback = D.opaque(tv.assumptionIds || [], 'String', loc,
                mergeLabelSets(tv.labels, D.freezeSet([fallbackLabel])));
              res = res ? D.join(res, fallback) : fallback;
            }
            if (m === 'getAll') {
              const hasDup = !!D.cellMeta(mCell, 'dupKeys');
              const elems = res ? [res] : [];
              const exactLen = (guaranteedPresent && !anyVal && !isTainted && !hasDup) ? elems.length : null;
              const arr = allocArrayFromValues(ctx, state, instr, 'fdga', elems, exactLen, loc);
              return { state: arr.state, value: arr.ref };
            }
            if (!res) return { state, value: D.concrete(null, 'null', loc) };
            return { state, value: guaranteedPresent ? res : D.disjunct([res, D.concrete(null, 'null', loc)], loc) };
          } else {
            for (const k in entries) {
              res = res ? D.join(res, entries[k]) : entries[k];
            }
            if (anyVal) res = res ? D.join(res, anyVal) : anyVal;
          }
          if (isTainted) {
            const fallback = D.opaque(tv.assumptionIds || [], 'String', loc,
              mergeLabelSets(tv.labels, D.freezeSet([fallbackLabel])));
            res = res ? D.join(res, fallback) : fallback;
          }
          if (m === 'getAll') {
            const elems = res ? [res] : [];
            const arr = allocArrayFromValues(ctx, state, instr, 'fdga', elems, null, loc);
            return { state: arr.state, value: arr.ref };
          }
          return { state, value: res ? D.disjunct([res, D.concrete(null, 'null', loc)], loc) : D.concrete(null, 'null', loc) };
        }
        if (m === 'keys' || m === 'values' || m === 'entries') {
          const items = [];
          for (const k in entries) {
            const kVal = D.concrete(k, 'string', loc);
            const vVal = entries[k];
            if (m === 'keys') items.push(kVal);
            else if (m === 'values') items.push(vVal);
            else {
              const pair = allocArrayFromValues(ctx, state, instr, 'hfe', [kVal, vVal], 2, loc);
              state = pair.state;
              items.push(pair.ref);
            }
          }
          if (anyVal || keysVal) {
            const anyK = keysVal || D.opaque([], 'String', loc);
            const anyV = anyVal || D.opaque([], 'String', loc);
            if (m === 'keys') items.push(anyK);
            else if (m === 'values') items.push(anyV);
            else {
              const pair = allocArrayFromValues(ctx, state, instr, 'hfe', [anyK, anyV], 2, loc);
              state = pair.state;
              items.push(pair.ref);
            }
          }
          if (isTainted) {
            const tvVal = D.opaque(tv.assumptionIds || [], 'String', loc,
              mergeLabelSets(tv.labels, D.freezeSet([fallbackLabel])));
            if (m === 'keys' || m === 'values') items.push(tvVal);
            else {
              const pair = allocArrayFromValues(ctx, state, instr, 'hfe', [tvVal, tvVal], 2, loc);
              state = pair.state;
              items.push(pair.ref);
            }
          }
          const hasDyn = !!(anyVal || keysVal || isTainted || (mCell.maybeAbsentEntries && mCell.maybeAbsentEntries.size > 0));
          const arr = allocArrayFromValues(ctx, state, instr, 'hfi', items, hasDyn ? null : items.length, loc);
          return { state: arr.state, value: arr.ref };
        }
      }
    }
    // --- 4e0. Synchronous `forEach` on URLSearchParams / Headers / FormData ---
    // In JS, `.forEach(cb)` runs synchronously, so any closure-captured outer
    // variable mutated inside `cb` (e.g. `p.forEach(v => { h += v; })`) must
    // propagate back into the caller's heap state immediately.
    if (m === 'forEach' &&
        (tv.typeName === 'URLSearchParams' || tv.typeName === 'Headers' || tv.typeName === 'FormData')) {
      const cb = effectiveArgs[0];
      const cbThis = effectiveArgs[1] || D.concrete(undefined, undefined, loc);
      if (cb && cb.kind !== D.V.BOTTOM && isCallableValue(ctx, cb)) {
        const pairInfo = collectWebPairEntries(ctx, state, tv, loc);
        if (pairInfo) {
          for (let i = 0; i < pairInfo.entries.length; i++) {
            const e = pairInfo.entries[i];
            const r = await invokeCalleeValue(ctx, state, instr, cb, cbThis, [e.val, e.key, tv], loc);
            state = r.state;
          }
          if (pairInfo.hasTainted) {
            const tvVal = D.opaque(pairInfo.chainIds, 'String', loc, pairInfo.taintedLabels);
            const tvKey = D.opaque(pairInfo.chainIds, 'String', loc, pairInfo.taintedLabels);
            const r = await invokeCalleeValue(ctx, state, instr, cb, cbThis, [tvVal, tvKey, tv], loc);
            state = r.state;
          }
          return { state, value: D.concrete(undefined, undefined, loc) };
        }
      }
    }

    // --- 4e. URLSearchParams.prototype.get(name) / getAll(name) named query-param model ---
    if (tv.typeName === 'URLSearchParams' && (m === 'get' || m === 'getAll')) {
      const keyArg = unwrapPromiseValue(effectiveArgs[0]);
      if (keyArg && keyArg.kind === D.V.CONCRETE && typeof keyArg.value === 'string') {
        const paramName = keyArg.value;
        let storedVal = null;
        let maybeAbsent = false;
        let spAny = null;
        let hasDup = false;
        let isFromSafeHeap = false;
        if (tv.kind === D.V.OBJECT && tv.objId) {
          const spCell = D.overlayGet(state.heap, tv.objId);
          if (spCell) {
            storedVal = D.cellMapGet(spCell, 'entries', paramName);
            maybeAbsent = !!(spCell.maybeAbsentEntries && spCell.maybeAbsentEntries.has(paramName));
            spAny = D.cellMeta(spCell, 'any') || null;
            hasDup = !!D.cellMeta(spCell, 'dupKeys');
            if (!D.cellMeta(spCell, 'tainted')) {
              isFromSafeHeap = true;
            }
          }
        }
        if (storedVal) {
          const valOut = spAny ? D.join(storedVal, spAny) : storedVal;
          if (m === 'getAll') {
            const arr = allocArrayFromValues(ctx, state, instr, 'spga', [valOut], (maybeAbsent || spAny || hasDup) ? null : 1, loc);
            return { state: arr.state, value: arr.ref };
          }
          return { state, value: maybeAbsent ? D.disjunct([valOut, D.concrete(null, 'null', loc)], loc) : valOut };
        }
        if (isFromSafeHeap) {
          if (spAny) {
            if (m === 'getAll') {
              const arr = allocArrayFromValues(ctx, state, instr, 'spga', [spAny], null, loc);
              return { state: arr.state, value: arr.ref };
            }
            return { state, value: D.disjunct([spAny, D.concrete(null, 'null', loc)], loc) };
          }
          if (m === 'getAll') {
            const arr = allocArrayFromValues(ctx, state, instr, 'spga', [], 0, loc);
            return { state: arr.state, value: arr.ref };
          }
          return { state, value: D.concrete(null, 'null', loc) };
        }
        if (paramName.length > 0) {
          const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
          const assumption = ctx.assumptions.raise(
            REASONS.ATTACKER_INPUT,
            'URLSearchParams.' + m + '(' + JSON.stringify(paramName) + ') reads attacker-controlled query parameter',
            loc,
            { affects: paramName, chain: chainIds.length > 0 ? chainIds : undefined }
          );
          chainIds.push(assumption.id);
          const deliv = 'location-search';
          recordSourceDelivery(ctx, 'url', deliv, assumption.id, paramName);
          const sym = allocSourceSym(
            ctx, 'url', loc, 'URLSearchParams.' + m + ':' + paramName, 'String', 'page',
            { delivery: deliv, queryParam: paramName, typeName: 'URLSearchParams', prop: m }
          );
          const out = D.withFormula(D.opaque(chainIds, 'String', loc, ['url']), sym);
          if (m === 'getAll') {
            const arr = allocArrayFromValues(ctx, state, instr, 'spga', [out], null, loc);
            return { state: arr.state, value: arr.ref };
          }
          return { state, value: D.disjunct([out, D.concrete(null, 'null', loc)], loc) };
        }
      } else if (tv.kind === D.V.OBJECT && tv.objId) {
        const spCell = D.overlayGet(state.heap, tv.objId);
        if (spCell) {
          let joined = null;
          if (spCell.entries) {
            for (const k in spCell.entries) {
              joined = joined ? D.join(joined, spCell.entries[k]) : spCell.entries[k];
            }
          }
          const spAny = D.cellMeta(spCell, 'any');
          if (spAny) joined = joined ? D.join(joined, spAny) : spAny;
          if (D.cellMeta(spCell, 'tainted')) {
            const fb = D.opaque(tv.assumptionIds || [], 'String', loc,
              mergeLabelSets(tv.labels, D.freezeSet(['url'])));
            joined = joined ? D.join(joined, fb) : fb;
          }
          if (m === 'getAll') {
            const arr = allocArrayFromValues(ctx, state, instr, 'spga', joined ? [joined] : [], joined ? null : 0, loc);
            return { state: arr.state, value: arr.ref };
          }
          return { state, value: joined ? D.disjunct([joined, D.concrete(null, 'null', loc)], loc) : D.concrete(null, 'null', loc) };
        }
      }
    }
    if (tv.typeName === 'URLSearchParams' && m === 'toString') {
      const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
      const assumption = ctx.assumptions.raise(
        REASONS.ATTACKER_INPUT,
        'URLSearchParams.toString() serialises attacker-controlled query parameters',
        loc,
        { chain: chainIds.length > 0 ? chainIds : undefined }
      );
      chainIds.push(assumption.id);
      const deliv = 'location-search';
      recordSourceDelivery(ctx, 'url', deliv, assumption.id);
      const sym = allocSourceSym(
        ctx, 'url', loc, 'URLSearchParams.toString', 'String', 'page',
        { delivery: deliv, typeName: 'URLSearchParams', prop: 'toString' }
      );
      const labels = mergeLabelSets(tv.labels, D.freezeSet(['url']));
      let out = D.withFormula(D.opaque(chainIds, 'String', loc, labels), sym);
      out = D.withSanitizedFor(out, TF.NAMED_FACTS.urlSearchParams);
      return { state, value: out };
    }
    return null;
  }

  async function handleStatics(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // --- 7b. TrustedTypePolicyFactory (`trustedTypes.createPolicy`, `isHTML`/`isScript`/`isScriptURL`) ---
    if (tv.typeName === 'TrustedTypePolicyFactory' || tv.globalName === 'trustedTypes') {
      if (m === 'createPolicy') {
        const nameArg = unwrapPromiseValue(effectiveArgs[0]);
        const rulesArg = unwrapPromiseValue(effectiveArgs[1]);
        const polId = siteObjId(ctx, state, instr, 'ttp');
        const polFields = Object.create(null);
        polFields.name = nameArg || D.concrete('', 'string', loc);
        let polMeta = null;
        if (rulesArg && rulesArg.kind === D.V.OBJECT && rulesArg.objId) {
          const rCell = D.overlayGet(state.heap, rulesArg.objId);
          if (rCell && rCell.fields) {
            polMeta = Object.create(null);
            polMeta.hasRules = D.concrete(true, 'boolean', loc);
            for (const k of ['createHTML', 'createScript', 'createScriptURL']) {
              if (hasOwn(rCell.fields, k) && rCell.fields[k]) {
                polMeta[k] = rCell.fields[k];
              }
            }
          }
        }
        const polCellObj = {
          kind: 'TrustedTypePolicy',
          fields: Object.freeze(polFields),
          typeName: 'TrustedTypePolicy',
          origin: loc,
        };
        if (polMeta) polCellObj.meta = Object.freeze(polMeta);
        const polCell = Object.freeze(polCellObj);
        state = writeHeapCell(state, polId, polCell);
        return { state, value: D.objectRef(polId, 'TrustedTypePolicy', loc) };
      }
      if (m === 'isHTML' || m === 'isScript' || m === 'isScriptURL') {
        const arg = unwrapPromiseValue(effectiveArgs[0]);
        const expected = m === 'isHTML' ? 'TrustedHTML'
          : (m === 'isScript' ? 'TrustedScript' : 'TrustedScriptURL');
        if (arg && arg.kind !== D.V.BOTTOM) {
          const vars = D.disjunctVariants(arg);
          let allMatch = vars.length > 0;
          let allNonMatch = vars.length > 0;
          for (let i = 0; i < vars.length; i++) {
            const v = vars[i];
            const isMatch = !!(v && (v.typeName === expected || (v.typeNames && v.typeNames.has(expected))));
            if (isMatch) {
              allNonMatch = false;
            } else {
              allMatch = false;
              const knownOther = !!(v && (
                v.kind === D.V.CONCRETE || v.kind === D.V.INTERVAL ||
                v.kind === D.V.STR_PATTERN || v.kind === D.V.ONE_OF ||
                v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD || v.kind === D.V.KEY_LIST ||
                (v.kind === D.V.OBJECT && v.typeName && v.typeName !== 'Object') ||
                (v.kind === D.V.OPAQUE && v.typeName && v.typeName !== 'Object' && v.typeName !== 'unknown' && v.typeName !== 'any')
              ));
              if (!knownOther) allNonMatch = false;
            }
          }
          if (allMatch) {
            return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
          }
          if (allNonMatch) {
            return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
          }
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
    }

    // --- 7. URL static methods (`URL.parse`, `URL.canParse`, `URL.createObjectURL`) ---
    if (tv.typeName === 'GlobalURLCtor' || tv.globalName === 'URL') {
      if (m === 'createObjectURL') {
        const blobArg = unwrapPromiseValue(effectiveArgs[0]);
        const blobUrlSym = SMT.mkSym('__blob_url_' + instr._id, 'String');
        const blobUrlFormula = SMT.mkConcat(SMT.mkConst('blob:'), blobUrlSym);
        if (blobArg && blobArg.kind === D.V.OBJECT && blobArg.objId) {
          const bCell = D.overlayGet(state.heap, blobArg.objId);
          if (bCell && bCell.kind === 'Blob') {
            const contentVal = D.cellMeta(bCell, 'blobContent');
            const mimeVal = bCell.fields && bCell.fields.type;
            const mimeKnown = D.cellMeta(bCell, 'blobMimeKnown');
            if (!contentVal || !contentVal.labels || contentVal.labels.size === 0) {
              return { state, value: D.withFormula(D.opaque([], 'String', loc), blobUrlFormula) };
            }
            let mimeCls = 'unknown';
            if (mimeKnown && mimeKnown.kind === D.V.CONCRETE && mimeKnown.value === true && mimeVal) {
              if (mimeVal.kind === D.V.CONCRETE && typeof mimeVal.value === 'string') {
                mimeCls = classifyBlobMime(mimeVal.value);
              } else if (mimeVal.kind === D.V.ONE_OF && Array.isArray(mimeVal.values) && mimeVal.values.length > 0) {
                let acc = null;
                for (let mi = 0; mi < mimeVal.values.length; mi++) {
                  const v = mimeVal.values[mi];
                  if (typeof v !== 'string') { acc = 'unknown'; break; }
                  const c = classifyBlobMime(v);
                  if (!acc || acc === c) { acc = c; continue; }
                  if ((acc === 'inert-all' && c === 'inert-non-script') ||
                      (acc === 'inert-non-script' && c === 'inert-all')) {
                    acc = 'inert-non-script';
                  } else if ((acc === 'inert-all' || acc === 'inert-non-script') && c === 'script') {
                    acc = 'script';
                  } else if (acc === 'script' && (c === 'inert-all' || c === 'inert-non-script')) {
                    acc = 'script';
                  } else if (c === 'html' || acc === 'html') {
                    acc = 'html';
                  } else if (c === 'svg-xml' || acc === 'svg-xml') {
                    acc = 'svg-xml';
                  } else {
                    acc = 'unknown';
                  }
                }
                mimeCls = acc || 'unknown';
              }
            }
            const contentFormula = contentVal.formula || null;
            let out = D.withFormula(
              D.opaque(contentVal.assumptionIds || [], 'String', loc, contentVal.labels),
              blobUrlFormula
            );
            if (mimeCls === 'inert-all') {
              return {
                state,
                value: D.withSanitizedFor(out, ['html', 'url', 'navigation', 'url-origin', 'code']),
              };
            }
            if (mimeCls === 'inert-non-script' || mimeCls === 'script') {
              // Navigating to or embedding `text/plain`, `application/json`, or
              // `text/javascript` blob URLs does not execute JS, but `<script src>`,
              // `importScripts`, and `new Worker` DO execute JS from them.
              out = D.withSanitizedFor(out, ['html', 'navigation', 'exploit:url-javascript-scheme']);
              return {
                state,
                value: Object.freeze(Object.assign({}, out, {
                  blobInfo: Object.freeze({ kind: mimeCls, contentFormula }),
                })),
              };
            }
            return {
              state,
              value: Object.freeze(Object.assign({}, out, {
                blobInfo: Object.freeze({ kind: mimeCls, contentFormula }),
              })),
            };
          }
        }
        if (blobArg && blobArg.labels && blobArg.labels.size > 0) {
          const out = D.withFormula(
            D.opaque(blobArg.assumptionIds || [], 'String', loc, blobArg.labels),
            blobUrlFormula
          );
          return {
            state,
            value: Object.freeze(Object.assign({}, out, {
              blobInfo: Object.freeze({ kind: 'unknown', contentFormula: blobArg.formula || null }),
            })),
          };
        }
        return { state, value: D.withFormula(D.opaque([], 'String', loc), blobUrlFormula) };
      }
      if (m === 'parse') {
        const urlArg = unwrapPromiseValue(effectiveArgs[0]);
        const baseArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        return constructLiveUrl(ctx, state, instr, urlArg, baseArg, loc, true);
      }
      if (m === 'canParse') {
        const urlArg = unwrapPromiseValue(effectiveArgs[0]);
        const baseArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        const baseUndef = !baseArg || (baseArg.kind === D.V.CONCRETE && baseArg.value === undefined);
        if (urlArg && urlArg.kind === D.V.CONCRETE && typeof urlArg.value === 'string' &&
            (baseUndef || (baseArg.kind === D.V.CONCRETE && typeof baseArg.value === 'string')) &&
            typeof URL === 'function' && typeof URL.canParse === 'function') {
          const ok = !baseUndef ? URL.canParse(urlArg.value, baseArg.value) : URL.canParse(urlArg.value);
          return { state, value: D.withFormula(D.concrete(ok, 'boolean', loc), SMT.mkConst(ok)) };
        }
        return { state, value: D.opaque([], 'Boolean', loc) };
      }
    }
    if (tv.typeName === 'GlobalAbortSignalCtor' || tv.globalName === 'AbortSignal') {
      if (m === 'abort') {
        const arg0 = effectiveArgs.length >= 1 ? effectiveArgs[0] : null;
        const reasonVal = (arg0 && arg0.kind !== D.V.BOTTOM &&
            !(arg0.kind === D.V.CONCRETE && arg0.value === undefined))
          ? arg0
          : D.opaque([], 'DOMException', loc);
        const sigId = siteObjId(ctx, state, instr, 'asab');
        const sigFields = Object.create(null);
        sigFields.aborted = D.concrete(true, 'boolean', loc);
        sigFields.reason = reasonVal;
        state = writeHeapCell(state, sigId, Object.freeze({
          kind: 'AbortSignal',
          fields: Object.freeze(sigFields),
          typeName: 'AbortSignal',
          origin: loc,
        }));
        const reached = collectReachableHeapTaint(state, [reasonVal]);
        let sigRef = D.objectRef(sigId, 'AbortSignal', loc);
        if (reached.labels.size > 0) {
          sigRef = D.withLabels(sigRef, reached.labels);
          if (reached.chainIds.length > 0) sigRef = D.withAssumptionIds(sigRef, reached.chainIds);
        }
        return { state, value: sigRef };
      }
      if (m === 'any') {
        const listArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const sigId = siteObjId(ctx, state, instr, 'asan');
        let anyAborted = false;
        let allAbortedKnownFalse = true;
        let joinedReason = null;
        if (listArg && listArg.kind === D.V.OBJECT && listArg.objId) {
          const lc = D.overlayGet(state.heap, listArg.objId);
          if (lc && (D.cellMeta(lc, 'any') || D.cellMeta(lc, 'widened') || D.cellMeta(lc, 'opaqueSource'))) {
            allAbortedKnownFalse = false;
          }
          if (lc && lc.fields) {
            for (const k in lc.fields) {
              if (k === 'length') continue;
              const sv = unwrapPromiseValue(lc.fields[k]);
              for (const v of D.disjunctVariants(sv)) {
                if (!v || v.kind !== D.V.OBJECT || !v.objId) { allAbortedKnownFalse = false; continue; }
                const sc = D.overlayGet(state.heap, v.objId);
                if (!sc || !sc.fields) { allAbortedKnownFalse = false; continue; }
                const ab = sc.fields.aborted;
                if (ab && ab.kind === D.V.CONCRETE && ab.value === true) {
                  anyAborted = true;
                  if (sc.fields.reason) joinedReason = joinedReason ? D.join(joinedReason, sc.fields.reason) : sc.fields.reason;
                } else if (!(ab && ab.kind === D.V.CONCRETE && ab.value === false)) {
                  allAbortedKnownFalse = false;
                  if (sc.fields.reason) joinedReason = joinedReason ? D.join(joinedReason, sc.fields.reason) : sc.fields.reason;
                }
              }
            }
          }
        } else {
          allAbortedKnownFalse = false;
        }
        const sigFields = Object.create(null);
        sigFields.aborted = anyAborted
          ? D.concrete(true, 'boolean', loc)
          : (allAbortedKnownFalse ? D.concrete(false, 'boolean', loc) : D.opaque([], 'Boolean', loc));
        sigFields.reason = joinedReason || D.concrete(undefined, undefined, loc);
        state = writeHeapCell(state, sigId, Object.freeze({
          kind: 'AbortSignal',
          fields: Object.freeze(sigFields),
          typeName: 'AbortSignal',
          origin: loc,
        }));
        const reached = collectReachableHeapTaint(state, joinedReason ? [joinedReason] : []);
        let sigRef = D.objectRef(sigId, 'AbortSignal', loc);
        if (reached.labels.size > 0) {
          sigRef = D.withLabels(sigRef, reached.labels);
          if (reached.chainIds.length > 0) sigRef = D.withAssumptionIds(sigRef, reached.chainIds);
        }
        return { state, value: sigRef };
      }
    }
    if ((tv.typeName === 'GlobalResponseCtor' || tv.globalName === 'Response') && m === 'json') {
      const dataArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
      const initArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const reached = collectReachableHeapTaint(state, initArg ? [dataArg, initArg] : (dataArg ? [dataArg] : []));
      const resId = siteObjId(ctx, state, instr, 'resj');
      const resFields = Object.create(null);
      resFields.body = D.opaque(reached.chainIds, 'String', loc, reached.labels);
      const isDefVal = (v) => !!(v && v.kind !== D.V.BOTTOM &&
        !(v.kind === D.V.CONCRETE && (v.value === undefined || v.value === null)));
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
      if (headersVal) resFields.headers = headersVal;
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
      let resRef = D.objectRef(resId, 'Response', loc);
      if (reached.labels.size > 0) {
        resRef = D.withLabels(resRef, reached.labels);
        if (reached.chainIds.length > 0) resRef = D.withAssumptionIds(resRef, reached.chainIds);
      }
      return { state, value: resRef };
    }
    return null;
  }

  return {
    isSafeBaseUrlArg,
    constructLiveUrl,
    handleMessaging,
    handleInstances,
    handleStatics,
  };
}

module.exports = { createWebBuiltins };

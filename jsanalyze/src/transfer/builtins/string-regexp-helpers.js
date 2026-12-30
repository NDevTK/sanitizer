// transfer/builtins/string-regexp-helpers.js — Shared String/RegExp coercion,
// ReDoS-bounded regex evaluation, lastIndex update, and match metadata helpers.
// Strictly iterative, catch-free.

'use strict';

const { REASONS } = require('../../assumptions.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TF = require('../../taint-facts.js');
const RX = require('../../regex.js');
const BOUNDS = require('../../bounds.js');

function createStringRegexpHelpers(deps) {
  const {
    coerceObjectToPrimitive,
    writeHeapField,
    writeHeapCell,
    siteObjId,
    resolveProxyChain,
    allocArrayFromValues,
  } = deps;

  function concreteToString(v) {
    if (!v) return null;
    if (v.kind === D.V.OPAQUE && v.typeName === 'Symbol') return { threw: true };
    if (v.kind !== D.V.CONCRETE) return null;
    if (typeof v.value === 'symbol') return { threw: true };
    if (v.value && typeof v.value === 'object') {
      const src = RX.regexSourceOf(v.value);
      if (src) return { str: '/' + (src.pattern || '(?:)') + '/' + (src.flags || '') };
      return null;
    }
    return { str: String(v.value) };
  }

  function isSymbolValue(v) {
    return !!(v && ((v.kind === D.V.CONCRETE && typeof v.value === 'symbol') ||
      (v.kind === D.V.OPAQUE && v.typeName === 'Symbol')));
  }

  function isNumericCoercionThrow(v) {
    return !!(v && (
      (v.kind === D.V.CONCRETE && (typeof v.value === 'symbol' || typeof v.value === 'bigint')) ||
      (v.kind === D.V.OPAQUE && (v.typeName === 'Symbol' || v.typeName === 'BigInt'))
    ));
  }

  function isCoercionFreeNumericArg(v) {
    if (!v || v.kind === D.V.BOTTOM) return true;
    if (v.kind === D.V.INTERVAL) return true;
    if (v.kind === D.V.CONCRETE) {
      return typeof v.value !== 'symbol' && typeof v.value !== 'bigint' &&
        !(v.value && typeof v.value === 'object');
    }
    return false;
  }

  // Strictly iterative AST walk returning the set of 1-based capture group
  // indices that sit inside an alternation or an optional quantifier (`min === 0`)
  // and may therefore evaluate to `undefined` on a successful match.
  function optionalCaptureGroupIndices(ast) {
    const opt = new Set();
    if (!ast) return opt;
    let idx = 0;
    const stack = [{ node: ast, underOpt: false }];
    while (stack.length > 0) {
      const fr = stack.pop();
      const n = fr.node;
      if (!n) continue;
      if (n.type === 'group') {
        if (n.capture) {
          idx++;
          if (fr.underOpt) opt.add(idx);
        }
        if (n.body) stack.push({ node: n.body, underOpt: fr.underOpt });
      } else if (n.type === 'seq' && Array.isArray(n.items)) {
        for (let i = n.items.length - 1; i >= 0; i--) {
          stack.push({ node: n.items[i], underOpt: fr.underOpt });
        }
      } else if (n.type === 'alt' && Array.isArray(n.alts)) {
        for (let i = n.alts.length - 1; i >= 0; i--) {
          stack.push({ node: n.alts[i], underOpt: true });
        }
      } else if (n.type === 'quant') {
        const nextOpt = fr.underOpt || n.min === 0;
        if (n.body) stack.push({ node: n.body, underOpt: nextOpt });
      } else if (n.type === 'look') {
        const nextOpt = fr.underOpt || !!n.negate;
        if (n.body) stack.push({ node: n.body, underOpt: nextOpt });
      }
    }
    return opt;
  }

  // Exact property-key exclusions carried in `sanitizedFor` (`!__proto__`,
  // `!prototype`, `!constructor`). Under `s.replace(pat, replStr)` (or
  // `replaceAll`) with a concrete clean replacement string (ECMA-262 §22.1.3.18
  // `GetSubstitution`): if `pat` does not match `s`, the output equals `s` (so
  // `!magic` still holds); if `pat` matches at least once, the output contains
  // at least one evaluated copy of `replStr`. If every evaluation of `replStr`
  // is guaranteed to emit at least one character disjoint from `magic` — either
  // a literal character outside `$` sequences or a mandatory non-empty capture
  // group (`min >= 1`, not under alternation/optional/negated lookaround) whose
  // `RX.alphabet` is disjoint from `magic` — then `!magic` provably survives.
  const EXACT_PROTO_EXCLUSIONS = Object.freeze([
    ['!__proto__', '__proto__'],
    ['!prototype', 'prototype'],
    ['!constructor', 'constructor'],
  ]);

  function preserveExactExclusionsOnReplace(tvSan, patIsString, reOk, patParsed, replStr) {
    if (!tvSan || tvSan.size === 0 || typeof replStr !== 'string') return null;
    if (!patIsString && !(reOk && patParsed && patParsed.ast)) return null;
    let hasAny = false;
    for (let i = 0; i < EXACT_PROTO_EXCLUSIONS.length; i++) {
      if (tvSan.has(EXACT_PROTO_EXCLUSIONS[i][0])) { hasAny = true; break; }
    }
    if (!hasAny) return null;
    const capCount = (reOk && patParsed) ? (patParsed.groupCount || 0) : 0;
    let litChars = '';
    const refGroups = [];
    for (let i = 0; i < replStr.length; i++) {
      const ch = replStr[i];
      if (ch !== '$') { litChars += ch; continue; }
      const next = replStr[i + 1];
      if (next === undefined) { litChars += '$'; break; }
      if (next === '$') { litChars += '$'; i++; continue; }
      if (next === '&' || next === '`' || next === "'") { i++; continue; }
      if (next === '<') {
        const gt = replStr.indexOf('>', i + 2);
        if (gt !== -1) i = gt;
        continue;
      }
      if (next >= '0' && next <= '9') {
        const d2c = replStr[i + 2];
        const twoDigit = (d2c >= '0' && d2c <= '9') ? Number(next + d2c) : -1;
        const oneDigit = Number(next);
        if (twoDigit >= 1 && twoDigit <= capCount) {
          refGroups.push(twoDigit);
          i += 2;
        } else if (oneDigit >= 1 && oneDigit <= capCount) {
          refGroups.push(oneDigit);
          i += 1;
        } else {
          i += (twoDigit >= 0 ? 2 : 1);
        }
        continue;
      }
      litChars += '$';
    }
    let grpNodes = null;
    let optGroups = null;
    const out = new Set();
    for (let ei = 0; ei < EXACT_PROTO_EXCLUSIONS.length; ei++) {
      const tok = EXACT_PROTO_EXCLUSIONS[ei][0];
      const magic = EXACT_PROTO_EXCLUSIONS[ei][1];
      if (!tvSan.has(tok)) continue;
      let proved = false;
      for (let li = 0; li < litChars.length; li++) {
        if (magic.indexOf(litChars[li]) === -1) { proved = true; break; }
      }
      if (!proved && reOk && patParsed && patParsed.ast && refGroups.length > 0) {
        if (!grpNodes) {
          grpNodes = RX.captureGroups(patParsed.ast);
          optGroups = optionalCaptureGroupIndices(patParsed.ast);
        }
        for (let ri = 0; ri < refGroups.length; ri++) {
          const gi = refGroups[ri];
          if (optGroups.has(gi)) continue;
          const gNode = grpNodes[gi];
          if (!gNode || !gNode.body) continue;
          const lenRange = RX.lengthRange(gNode.body);
          if (!lenRange || lenRange.min < 1) continue;
          const alpha = RX.alphabet(gNode.body, patParsed.flags);
          if (alpha === null || alpha.length === 0) continue;
          let overlaps = false;
          for (let mi = 0; mi < magic.length; mi++) {
            if (RX.csHas(alpha, magic.charCodeAt(mi))) { overlaps = true; break; }
          }
          if (!overlaps) { proved = true; break; }
        }
      }
      if (proved) out.add(tok);
    }
    return out.size > 0 ? out : null;
  }

  // Run `ToString(v)` side effects/throws for a non-callable string argument
  // before a no-op short-circuit (ECMA-262 evaluates `ToString` prior to match).
  function coerceStringArgForNoOp(ctx, state, instr, v, loc) {
    if (!v || v.kind === D.V.BOTTOM) return { state, ok: true };
    if (isSymbolValue(v)) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
    if (v.kind === D.V.CONCRETE) {
      if (v.value && typeof v.value === 'object' && !RX.regexSourceOf(v.value)) {
        return { state, ok: false };
      }
      return { state, ok: true };
    }
    if (v.kind === D.V.INTERVAL || v.kind === D.V.STR_PATTERN || v.kind === D.V.ONE_OF ||
        (v.kind === D.V.OPAQUE && (v.typeName === 'String' || v.typeName === 'Number' ||
          v.typeName === 'Boolean' || v.typeName === 'BigInt'))) {
      return { state, ok: true };
    }
    if (v.kind === D.V.OBJECT || v.kind === D.V.DISJUNCT) {
      const cr = coerceObjectToPrimitive(ctx, state, instr, v, 'string', loc);
      const after = (crRes) => {
        const st = crRes.state;
        if (crRes.threw || D.isDefiniteThrow(st)) {
          return { state: st, threw: true, thrownValue: D.pendingThrown(st) || D.opaque([], 'TypeError', loc) };
        }
        if (crRes.value && isSymbolValue(crRes.value)) {
          return { state: st, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        return { state: st, ok: true };
      };
      return (cr && typeof cr.then === 'function') ? cr.then(after) : after(cr);
    }
    return { state, ok: false };
  }

  // --- Native evaluation of program regexes (ReDoS gate) -------------------
  //
  // A regex taken from the analysed program is run on a concrete string
  // with the host RegExp engine ONLY when the engine's own regex front end
  // parsed it and its structural profile rules out super-linear
  // backtracking (src/regex.js `executionProfile`), and the polynomial
  // step estimate for this subject stays below
  // `RX.NATIVE_REGEX_STEP_BUDGET`. Otherwise the caller produces its
  // opaque / symbolic result (taint preserved) and the skipped evaluation
  // is recorded as a precision assumption. Returns a host RegExp with
  // `lastIndex` 0, or null.
  function nativeRegexFor(ctx, regexValue, subject, loc) {
    const parsed = RX.parseValue(regexValue);
    if (!parsed) return null;
    const describe = () => '/' + String(parsed.source ? parsed.source.pattern : '').slice(0, 60) + '/' +
      (parsed.source ? parsed.source.flags : '');
    if (!parsed.ok) {
      noteRegexNotEvaluated(ctx, loc, describe() + ' is outside the regex front end (' + parsed.error + ')');
      return null;
    }
    if (!parsed.profile) parsed.profile = RX.executionProfile(parsed);
    const len = typeof subject === 'string' ? subject.length : 0;
    const needsBoundedVm = !parsed.profile.safe ||
      RX.estimatedSteps(parsed.profile, len) > RX.NATIVE_REGEX_STEP_BUDGET;
    if (needsBoundedVm) {
      let vmExceeded = false;
      if (typeof subject === 'string') {
        const bm = RX.createBoundedMatcher(parsed, subject, RX.REGEX_VM_STEP_BUDGET);
        if (bm && bm.ok) return bm.matcher;
        if (bm && bm.exceeded) vmExceeded = true;
      }
      const vmSuffix = vmExceeded
        ? ' and exceeded REGEX_VM_STEP_BUDGET (' + RX.REGEX_VM_STEP_BUDGET + ' VM steps)'
        : '';
      if (!parsed.profile.safe) {
        noteRegexNotEvaluated(ctx, loc, describe() + ' can backtrack super-linearly (' + parsed.profile.reason + ')' + vmSuffix);
      } else {
        noteRegexNotEvaluated(ctx, loc, describe() + ' on a ' + len +
          '-character string exceeds NATIVE_REGEX_STEP_BUDGET (' + RX.NATIVE_REGEX_STEP_BUDGET + ' steps)' + vmSuffix);
      }
      return null;
    }
    if (!parsed.hostRe) {
      parsed.hostRe = parsed.source.host || new RegExp(parsed.source.pattern, parsed.source.flags);
    }
    parsed.hostRe.lastIndex = 0;
    return parsed.hostRe;
  }

  // Concrete `repeat` / `pad*` folding materialises the result string
  // only up to CONCRETE_STRING_FOLD_LIMIT characters; beyond that the
  // call is left to the symbolic path and the skip is recorded.
  function withinFoldLimit(ctx, loc, length) {
    if (length <= BOUNDS.CONCRETE_STRING_FOLD_LIMIT) return true;
    BOUNDS.bounded(
      ctx, REASONS.UNSOLVABLE_MATH, 'CONCRETE_STRING_FOLD_LIMIT',
      'concrete string of ' + length + ' characters not materialised: exceeds CONCRETE_STRING_FOLD_LIMIT (' +
        BOUNDS.CONCRETE_STRING_FOLD_LIMIT + ') — the result is treated as unknown (taint preserved)',
      loc
    );
    return false;
  }

  function noteRegexNotEvaluated(ctx, loc, why) {
    if (!ctx || !ctx.assumptions) return;
    ctx.assumptions.raise(
      REASONS.UNSOLVABLE_MATH,
      'program regex not evaluated on a concrete string: ' + why +
        ' — the result is treated as unknown (taint preserved)',
      loc
    );
  }

  // Resolve a concrete RegExp target from either a stateless `D.V.CONCRETE`
  // RegExp value or a single-target `kind: 'RegExp'` heap cell carrying
  // `meta.regexVal`. Returns `{ value, objId, cell }` or null.
  function resolveRegexTarget(state, v) {
    if (!v) return null;
    if (v.kind === D.V.CONCRETE && v.value && typeof v.value === 'object') {
      return RX.regexSourceOf(v.value) ? { value: v.value, objId: null, cell: null } : null;
    }
    if (v.kind === D.V.OBJECT && v.objId && state && state.heap) {
      const cell = D.overlayGet(state.heap, v.objId);
      if (cell && cell.kind === 'RegExp') {
        const rm = D.cellMeta(cell, 'regexVal');
        if (rm && rm.kind === D.V.CONCRETE && rm.value && typeof rm.value === 'object' &&
            RX.regexSourceOf(rm.value)) {
          return { value: rm.value, objId: v.objId, cell };
        }
      }
    }
    return null;
  }

  // The concrete regex value object behind an abstract Value, or null.
  // Also handles a Disjunct whose non-bottom variants all resolve to concrete
  // RegExp objects with the exact same `pattern` and `flags` (e.g. a RegExp
  // literal allocated at different call sites in recursion).
  function regexValueOf(v, state) {
    if (v && v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
      let firstVal = null;
      let firstSrc = null;
      let count = 0;
      for (let i = 0; i < v.variants.length; i++) {
        const u = v.variants[i];
        if (!u || u.kind === D.V.BOTTOM) continue;
        const tgt = resolveRegexTarget(state, u);
        if (!tgt) return null;
        if (tgt.cell && tgt.cell.fields && Object.prototype.hasOwnProperty.call(tgt.cell.fields, 'exec')) {
          return null;
        }
        const src = RX.regexSourceOf(tgt.value);
        if (!src) return null;
        if (!firstSrc) {
          firstVal = tgt.value;
          firstSrc = src;
        } else {
          if (src.pattern !== firstSrc.pattern || src.flags !== firstSrc.flags) return null;
          if (!tgt.objId && tgt.value !== firstVal) return null;
        }
        count++;
      }
      return count > 0 ? firstVal : null;
    }
    const tgt = resolveRegexTarget(state, v);
    return tgt ? tgt.value : null;
  }

  // Heap-allocated `kind: 'RegExp'` cell helper (for stateful `/g`/`/y` and `new RegExp(dyn, flags)`):
  // per ECMA-262, `.test()` / `.exec()` advance or reset `lastIndex` when global
  // or sticky, while `String.prototype.match/replace/replaceAll` reset `lastIndex`
  // to 0 for global regexes and advance/reset it for non-global sticky regexes.
  function collectRegExpHeapCellsSingle(state, v) {
    if (!v || v.kind !== D.V.OBJECT || !v.objId) return null;
    const cell = D.overlayGet(state.heap, v.objId);
    if (!cell) return null;
    if (cell.kind === 'RegExp') return [{ objId: v.objId, cell }];
    if (cell.kind === 'Proxy') {
      const chain = resolveProxyChain(state, v, null);
      const out = [];
      for (let i = 0; i < chain.targets.length; i++) {
        const t = chain.targets[i];
        if (t && t.kind === D.V.OBJECT && t.objId) {
          const tc = D.overlayGet(state.heap, t.objId);
          if (tc && tc.kind === 'RegExp') out.push({ objId: t.objId, cell: tc });
        }
      }
      return out.length > 0 ? out : null;
    }
    return null;
  }

  function collectRegExpHeapCells(state, v) {
    if (!v) return null;
    if (v.kind === D.V.DISJUNCT && Array.isArray(v.variants) && v.variants.length > 0) {
      const out = [];
      let count = 0;
      for (let i = 0; i < v.variants.length; i++) {
        const u = v.variants[i];
        if (!u || u.kind === D.V.BOTTOM) continue;
        const sub = collectRegExpHeapCellsSingle(state, u);
        if (!sub) return null;
        for (let j = 0; j < sub.length; j++) out.push(sub[j]);
        count++;
      }
      return count > 0 ? out : null;
    }
    return collectRegExpHeapCellsSingle(state, v);
  }

  function updateRegExpCellLastIndex(ctx, state, reVal, op, weak, loc, allowNoMatchReset) {
    const entries = collectRegExpHeapCells(state, reVal);
    if (!entries) return state;
    const multiWeak = weak || entries.length > 1;
    for (let i = 0; i < entries.length; i++) {
      const { objId, cell } = entries[i];
      const flgVal = cell.fields && cell.fields.flags;
      let isGlobal = null;
      let isSticky = null;
      if (flgVal && flgVal.kind === D.V.CONCRETE && typeof flgVal.value === 'string') {
        isGlobal = flgVal.value.indexOf('g') !== -1;
        isSticky = flgVal.value.indexOf('y') !== -1;
      } else {
        const rm = D.cellMeta(cell, 'regexVal');
        if (rm && rm.kind === D.V.CONCRETE && rm.value && typeof rm.value === 'object') {
          const src = RX.regexSourceOf(rm.value);
          if (src) {
            isGlobal = src.flags.indexOf('g') !== -1;
            isSticky = src.flags.indexOf('y') !== -1;
          }
        }
      }
      const prev = (cell.fields && cell.fields.lastIndex) || D.concrete(0, 'number', loc);
      let next = null;
      if (op === 'test' || op === 'exec') {
        if (isGlobal === false && isSticky === false) continue;
        next = D.interval(0, Infinity, loc, undefined, true);
      } else if (op === 'match' || op === 'replace' || op === 'replaceAll') {
        if (isGlobal === true) {
          next = D.concrete(0, 'number', loc);
        } else if (isGlobal === false && isSticky === false) {
          continue;
        } else {
          next = D.interval(0, Infinity, loc, undefined, true);
        }
      }
      if (!next) continue;
      const finalVal = multiWeak ? D.join(prev, next, ctx.typeDB) : next;
      state = writeHeapField(state, objId, 'lastIndex', finalVal);
      if (allowNoMatchReset && !multiWeak && (op === 'test' || op === 'exec') &&
          (isGlobal === true || isSticky === true) &&
          finalVal.kind === D.V.INTERVAL) {
        D.noteAuxMetaRead(state.heap, objId, D.AUX_META_IS_SUMMARY);
      }
      if (allowNoMatchReset && !multiWeak && (op === 'test' || op === 'exec') &&
          (isGlobal === true || isSticky === true) &&
          finalVal.kind === D.V.INTERVAL &&
          !cell.isSummary && !D.cellMeta(cell, 'widened') && !D.cellMeta(cell, 'computedWrite') &&
          !D.cellMeta(cell, 'hasAccessor') &&
          !(cell.nonWritable && cell.nonWritable.has('lastIndex')) &&
          !(cell.setters && Object.prototype.hasOwnProperty.call(cell.setters, 'lastIndex')) &&
          ctx && ctx.caches && ctx.step && ctx.step.currentInstr && ctx.step.currentInstr._id != null) {
        const afterCell = D.overlayGetRaw(state.heap, objId);
        if (afterCell) {
          if (!ctx.caches.regExpLastIndexCells) ctx.caches.regExpLastIndexCells = new WeakMap();
          ctx.caches.regExpLastIndexCells.set(afterCell, Object.freeze({
            objId,
            instrId: ctx.step.currentInstr._id,
            op,
          }));
        }
      }
    }
    return state;
  }

  // If `node` matches exactly one character from a known set (possibly
  // through groups), return `{ chars, captureCount, namedGroups }` when the
  // character set is small; else null.
  function singleCharSetOf(parsed) {
    let node = parsed.ast;
    let captureCount = 0;
    const namedGroups = [];
    while (node.type === 'group') {
      if (node.capture) {
        captureCount++;
        if (node.name) namedGroups.push(node.name);
      }
      node = node.body;
    }
    if (node.type !== 'char' && node.type !== 'class') return null;
    const set = RX.atomSet(node, parsed.flags);
    if (set === null || RX.csSize(set) > RX.REGEX_FINITE_LANGUAGE_LIMIT) return null;
    let out = '';
    for (let i = 0; i < set.length; i++) {
      for (let cp = set[i][0]; cp <= set[i][1]; cp++) out += String.fromCodePoint(cp);
    }
    return { chars: out, captureCount, namedGroups };
  }

  // SMT predicate equivalent to `re.test(s)` for a NON-stateful regex,
  // built from the regex AST: each top-level alternative contributes
  // equality / prefix / suffix / containment over its exact finite
  // language according to how it is anchored (`/^a|b$/` is
  // "starts with a OR ends with b"). Returns null when the pattern is
  // not expressible this way (then the test result carries no formula).
  function regexTestPredicate(parsed, strF) {
    const flags = parsed.flags;
    if (flags.g || flags.y || flags.m) return null;
    const ci = flags.i;
    const alts = RX.topAlternatives(parsed.ast, flags);
    // `^[^chars]*$` / `^[set]+$` whose complement is a small set: "contains
    // none of the excluded characters".
    if (alts.length === 1 && alts[0].start && alts[0].end) {
      let body = alts[0].body;
      while (body.type === 'group') body = body.body;
      if (body.type === 'quant' && body.max === Infinity && body.min <= 1) {
        let atom = body.body;
        while (atom.type === 'group') atom = atom.body;
        const set = (atom.type === 'class' || atom.type === 'char') ? RX.atomSet(atom, flags) : null;
        if (set !== null) {
          const excluded = RX.csNegate(set);
          if (RX.csSize(excluded) <= RX.REGEX_FINITE_LANGUAGE_LIMIT) {
            let acc = body.min === 1 ? SMT.mkCmp('>', SMT.mkLength(strF), SMT.mkConst(0)) : SMT.mkConst(true);
            for (let i = 0; i < excluded.length; i++) {
              for (let cp = excluded[i][0]; cp <= excluded[i][1]; cp++) {
                const nc = SMT.mkNot(SMT.mkContains(strF, SMT.mkConst(String.fromCodePoint(cp))));
                if (!nc || nc.incompatible) return null;
                acc = SMT.mkAnd(acc, nc);
              }
            }
            return acc;
          }
        }
      }
    }
    // Character-class ranges (`[a-z]`, `\d`, `\w`) with finite languages
    // (e.g. `/^[a-z]:/i`, `/^[0-9a-f]{8}$/`) and whole-string single-class
    // allowlist guards (`^[a-z0-9_-]+$`, `^\d+$`) lower directly to SMT-LIB 2.6
    // `(str.in_re ...)` so Z3 compiles them to a compact DFA instead of
    // splitting dozens of `str.prefixof` / `str.contains` disjunctions, without
    // attaching megabyte ASTs from multi-clause parser grammar regexes to paths.
    const isWholeStringAtomGuard = (() => {
      if (alts.length !== 1 || !alts[0].start || !alts[0].end) return false;
      let body = alts[0].body;
      while (body && body.type === 'group') body = body.body;
      if (!body || body.type !== 'quant') return false;
      let atom = body.body;
      while (atom && atom.type === 'group') atom = atom.body;
      return !!(atom && (atom.type === 'class' || atom.type === 'char'));
    })();
    const allFinite = alts.every(a => Number.isFinite(RX.finiteLanguageBound(a.body, flags)));
    if ((allFinite && (RX.hasRangeClass(parsed.ast) || ci)) || isWholeStringAtomGuard) {
      const reAst = RX.regexToSmtReAst(parsed);
      if (reAst) return SMT.mkInRe(strF, reAst);
    }
    // First attempt exact finite-language enumeration WITH `flags` so `/i`
    // and `/iu` case-folding (including U+017F 'ſ', U+212A 'K', non-ASCII
    // letters) is emitted as exact disjunctions directly over `strF`.
    let total = 0;
    const preds = [];
    let exactOk = true;
    for (let i = 0; i < alts.length; i++) {
      const alt = alts[i];
      const lang = RX.enumerateLanguage(alt.body, RX.REGEX_FINITE_LANGUAGE_LIMIT, flags);
      if (!lang) { exactOk = false; break; }
      total += lang.length;
      if (total > RX.REGEX_FINITE_LANGUAGE_LIMIT) { exactOk = false; break; }
      for (let k = 0; k < lang.length; k++) {
        const litF = SMT.mkConst(lang[k]);
        let p;
        if (alt.start && alt.end) p = SMT.mkCmp('===', strF, litF);
        else if (alt.start) p = SMT.mkPrefixOf(litF, strF);
        else if (alt.end) p = SMT.mkSuffixOf(litF, strF);
        else p = SMT.mkContains(strF, litF);
        if (!p || p.incompatible) return null;
        preds.push(p);
      }
    }
    if (exactOk) return SMT.mkOrMany(preds);
    // Fallback for ASCII non-Unicode `/i` patterns whose case expansion
    // exceeds `REGEX_FINITE_LANGUAGE_LIMIT` (e.g. `/^javascript:/i`):
    // ECMA-262 non-Unicode `/i` never folds non-ASCII to ASCII, matching
    // `js.toLowerCase`. Under `/iu` or `/iv`, U+017F ('ſ') folds to 's'
    // and U+212A ('K') folds to 'k', so `js.toLowerCase` is unsound.
    if (!ci || flags.u || flags.v) return null;
    const targetF = SMT.mkApp('js.toLowerCase', [strF], { stringResult: true });
    total = 0;
    const ciPreds = [];
    for (let i = 0; i < alts.length; i++) {
      const alt = alts[i];
      const lang = RX.enumerateLanguage(alt.body, RX.REGEX_FINITE_LANGUAGE_LIMIT);
      if (!lang) return null;
      total += lang.length;
      if (total > RX.REGEX_FINITE_LANGUAGE_LIMIT) return null;
      for (let k = 0; k < lang.length; k++) {
        let lit = lang[k];
        if (/[^\x00-\x7f]/.test(lit)) return null;
        lit = lit.toLowerCase();
        const litF = SMT.mkConst(lit);
        let p;
        if (alt.start && alt.end) p = SMT.mkCmp('===', targetF, litF);
        else if (alt.start) p = SMT.mkPrefixOf(litF, targetF);
        else if (alt.end) p = SMT.mkSuffixOf(litF, targetF);
        else p = SMT.mkContains(targetF, litF);
        if (!p || p.incompatible) return null;
        ciPreds.push(p);
      }
    }
    return SMT.mkOrMany(ciPreds);
  }

  function allocRegExpIterator(ctx, state, instr, tag, items, exact, loc) {
    const itId = siteObjId(ctx, state, instr, tag);
    const itEntries = Object.create(null);
    for (let i = 0; i < items.length; i++) itEntries[String(i)] = items[i];
    const itMeta = Object.create(null);
    itMeta.genCursor = D.concrete(0, 'number', loc);
    if (!exact) itMeta.widened = D.concrete(true, 'boolean', loc);
    const cellObj = {
      kind: 'Iterator',
      fields: Object.freeze(Object.create(null)),
      meta: Object.freeze(itMeta),
      typeName: 'RegExpStringIterator',
      origin: loc,
    };
    if (items.length > 0) cellObj.entries = Object.freeze(itEntries);
    state = writeHeapCell(state, itId, Object.freeze(cellObj));
    return { state, value: D.objectRef(itId, 'RegExpStringIterator', loc) };
  }

  function attachMatchMetadata(ctx, state, instr, tag, arrRef, resMatch, strVal, loc) {
    if (typeof resMatch.index === 'number') {
      state = writeHeapField(
        state, arrRef.objId, 'index',
        D.withFormula(D.concrete(resMatch.index, 'number', loc), SMT.mkConst(resMatch.index))
      );
      state = writeHeapField(state, arrRef.objId, 'input', strVal);
    }
    if (resMatch.groups && typeof resMatch.groups === 'object') {
      const gId = siteObjId(ctx, state, instr, tag + 'g');
      const gFields = Object.create(null);
      for (const gk of Object.keys(resMatch.groups)) {
        const gv = resMatch.groups[gk];
        let ev = gv === undefined
          ? D.concrete(undefined, 'undefined', loc)
          : D.concrete(gv, 'string', loc, strVal.labels);
        if (strVal.assumptionIds && strVal.assumptionIds.length > 0 && gv !== undefined) {
          ev = D.withAssumptionIds(ev, strVal.assumptionIds);
        }
        if (strVal.sanitizedFor && gv !== undefined) {
          ev = D.withSanitizedFor(ev, TF.propagate('substring', strVal.sanitizedFor));
        }
        gFields[gk] = ev;
      }
      state = writeHeapCell(state, gId, Object.freeze({
        kind: 'Object', fields: Object.freeze(gFields), typeName: null, origin: loc,
      }));
      state = writeHeapField(state, arrRef.objId, 'groups', D.objectRef(gId, null, loc));
    }
    if (Array.isArray(resMatch.indices)) {
      const indElems = [];
      for (let ii = 0; ii < resMatch.indices.length; ii++) {
        const span = resMatch.indices[ii];
        if (!span) {
          indElems.push(D.concrete(undefined, 'undefined', loc));
        } else {
          const pair = allocArrayFromValues(
            ctx, state, instr, tag + 'i' + ii,
            [
              D.withFormula(D.concrete(span[0], 'number', loc), SMT.mkConst(span[0])),
              D.withFormula(D.concrete(span[1], 'number', loc), SMT.mkConst(span[1])),
            ],
            2, loc
          );
          state = pair.state;
          indElems.push(pair.ref);
        }
      }
      const indArr = allocArrayFromValues(ctx, state, instr, tag + 'ind', indElems, indElems.length, loc);
      state = indArr.state;
      if (resMatch.indices.groups && typeof resMatch.indices.groups === 'object') {
        const igId = siteObjId(ctx, state, instr, tag + 'ig');
        const igFields = Object.create(null);
        let igIdx = 0;
        for (const gk of Object.keys(resMatch.indices.groups)) {
          const span = resMatch.indices.groups[gk];
          if (!span) {
            igFields[gk] = D.concrete(undefined, 'undefined', loc);
          } else {
            const pair = allocArrayFromValues(
              ctx, state, instr, tag + 'ig' + (igIdx++),
              [
                D.withFormula(D.concrete(span[0], 'number', loc), SMT.mkConst(span[0])),
                D.withFormula(D.concrete(span[1], 'number', loc), SMT.mkConst(span[1])),
              ],
              2, loc
            );
            state = pair.state;
            igFields[gk] = pair.ref;
          }
        }
        state = writeHeapCell(state, igId, Object.freeze({
          kind: 'Object', fields: Object.freeze(igFields), typeName: null, origin: loc,
        }));
        state = writeHeapField(state, indArr.ref.objId, 'groups', D.objectRef(igId, null, loc));
      }
      state = writeHeapField(state, arrRef.objId, 'indices', indArr.ref);
    }
    return state;
  }

  return {
    concreteToString,
    isSymbolValue,
    isNumericCoercionThrow,
    isCoercionFreeNumericArg,
    optionalCaptureGroupIndices,
    preserveExactExclusionsOnReplace,
    coerceStringArgForNoOp,
    nativeRegexFor,
    withinFoldLimit,
    resolveRegexTarget,
    regexValueOf,
    collectRegExpHeapCells,
    updateRegExpCellLastIndex,
    singleCharSetOf,
    regexTestPredicate,
    allocRegExpIterator,
    attachMatchMetadata,
  };
}

module.exports = { createStringRegexpHelpers };

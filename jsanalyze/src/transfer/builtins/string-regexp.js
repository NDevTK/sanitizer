// transfer/builtins/string-regexp.js — String.prototype, String.raw & RegExp.prototype builtins
// Strictly iterative, catch-free builtin transfer handlers.

'use strict';

const { REASONS } = require('../../assumptions.js');
const D = require('../../domain.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');
const RX = require('../../regex.js');
const BOUNDS = require('../../bounds.js');
const { computeBinOp } = require('../operators.js');
const { effectSummaryOf, snapshotEpochs, epochsChanged } = require('../effects.js');
const { getFunctionById } = require('../primitives.js');
const { checkBudget } = require('../../pipeline/context.js');

function createStringRegexpBuiltins(deps) {
  const {
    mergeLabelSets, unwrapPromiseValue,
    collectReachableHeapTaint, coerceObjectToPrimitive,
    allocSourceSym, allocChildSym,
    extractValueFormula, formulaForValue, parseSimpleCaptureRegex,
    writeHeapField, writeHeapCell, replaceHeapCell,
    invokeCalleeValue, siteObjId, propLookupForVariant,
    resolveProxyChain, markMayThrow,
    inspectArrayCell, allocArrayFromValues, isCallableValue,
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
  async function coerceStringArgForNoOp(ctx, state, instr, v, loc) {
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
      const cr = await coerceObjectToPrimitive(ctx, state, instr, v, 'string', loc);
      state = cr.state;
      if (cr.threw || D.isDefiniteThrow(state)) {
        return { state, threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
      }
      if (cr.value && isSymbolValue(cr.value)) {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      return { state, ok: true };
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
    if (ctx && ctx.assumptions) {
      ctx.assumptions.raise(
        REASONS.UNSOLVABLE_MATH,
        'concrete string of ' + length + ' characters not materialised: exceeds CONCRETE_STRING_FOLD_LIMIT (' +
          BOUNDS.CONCRETE_STRING_FOLD_LIMIT + ') — the result is treated as unknown (taint preserved)',
        loc
      );
    }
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

  // The concrete regex value object behind an abstract Value, or null.
  function regexValueOf(v) {
    if (!v || v.kind !== D.V.CONCRETE || !v.value || typeof v.value !== 'object') return null;
    return RX.regexSourceOf(v.value) ? v.value : null;
  }

  // Heap-allocated `kind: 'RegExp'` cell helper (for `new RegExp(dyn, flags)`):
  // per ECMA-262, `.test()` / `.exec()` advance or reset `lastIndex` when global
  // or sticky, while `String.prototype.match/replace/replaceAll` reset `lastIndex`
  // to 0 for global regexes and advance/reset it for non-global sticky regexes.
  function collectRegExpHeapCells(state, v) {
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

  function updateRegExpCellLastIndex(ctx, state, reVal, op, weak, loc) {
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

  const PURE_CONCRETE_STR_METHODS = new Set([
    'trim', 'trimStart', 'trimEnd', 'trimLeft', 'trimRight',
    'toLowerCase', 'toUpperCase', 'slice', 'substring', 'substr',
    'startsWith', 'endsWith', 'includes', 'indexOf', 'lastIndexOf',
    'charAt', 'charCodeAt', 'at', 'repeat', 'padStart', 'padEnd', 'normalize',
  ]);
  const VALID_NORM_FORMS = new Set(['NFC', 'NFD', 'NFKC', 'NFKD']);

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
      typeName: 'Iterator',
      origin: loc,
    };
    if (items.length > 0) cellObj.entries = Object.freeze(itEntries);
    state = writeHeapCell(state, itId, Object.freeze(cellObj));
    return { state, value: D.objectRef(itId, 'Iterator', loc) };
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

  async function handle(ctx, state, instr, tv, effectiveArgs, loc, weak, m) {
    // ECMA-262 §22.1.3: String.prototype methods unbox String Exotic Objects
    // (`new String(s)`) via ToString(RequireObjectCoercible(this)).
    if (tv.kind === D.V.OBJECT && tv.objId && m !== 'exec' && m !== 'test') {
      const sc = D.overlayGet(state.heap, tv.objId);
      if (sc && sc.builtinBase === 'String') {
        const bp = D.cellMeta(sc, 'primitiveValue');
        if (bp && bp.kind !== D.V.BOTTOM) tv = bp;
      }
    }
    // Unwrap Proxy-wrapped RegExp targets for `exec` / `test`.
    if ((m === 'exec' || m === 'test') && tv.kind === D.V.OBJECT && tv.objId) {
      const pc = D.overlayGet(state.heap, tv.objId);
      if (pc && pc.kind === 'Proxy') {
        const chain = resolveProxyChain(state, tv, null);
        if (chain.revoked && chain.targets.length === 0) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const reTargets = chain.targets.filter(pt => {
          if (regexValueOf(pt)) return true;
          if (pt && pt.kind === D.V.OBJECT && pt.objId) {
            const ptc = D.overlayGet(state.heap, pt.objId);
            return !!(ptc && ptc.kind === 'RegExp');
          }
          return false;
        });
        if (reTargets.length > 0) {
          if (chain.revoked) state = markMayThrow(state);
          const multiWeak = weak || reTargets.length > 1;
          let accVal = null;
          let anyHandled = false;
          for (let ri = 0; ri < reTargets.length; ri++) {
            const r = await handle(ctx, state, instr, reTargets[ri], effectiveArgs, loc, multiWeak, m);
            if (r) {
              anyHandled = true;
              state = r.state;
              if (r.threw) return r;
              if (r.value) accVal = accVal ? D.join(accVal, r.value, ctx.typeDB) : r.value;
            }
          }
          if (anyHandled) return { state, value: accVal || D.concrete(null, 'null', loc) };
        }
      }
    }
    // ECMA-262 well-known RegExp Symbol protocols (`Symbol.replace`, `Symbol.match`,
    // `Symbol.matchAll`, `Symbol.split`, `Symbol.search`) on `String.prototype.*`.
    if ((m === 'replace' || m === 'replaceAll' || m === 'match' || m === 'matchAll' ||
         m === 'split' || m === 'search') &&
        (tv.typeName === 'String' || (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
         tv.kind === D.V.STR_PATTERN || tv.kind === D.V.ONE_OF) &&
        effectiveArgs.length >= 1) {
      const arg0 = unwrapPromiseValue(effectiveArgs[0]);
      if (arg0 && arg0.kind !== D.V.BOTTOM) {
        const symName = m === 'replaceAll' ? 'replace' : m;
        const argVars = D.disjunctVariants(arg0);
        const symEntries = [];
        const nonSymVars = [];
        for (let vi = 0; vi < argVars.length; vi++) {
          const av = argVars[vi];
          let lookupTarget = null;
          if (av && av.kind === D.V.OBJECT && av.objId) lookupTarget = av;
          else if (av && (av.kind === D.V.CLOSURE || av.boundCall) && av.fnCell) {
            lookupTarget = D.objectRef(av.fnCell, 'Object', loc);
          }
          if (!lookupTarget) {
            nonSymVars.push(av);
            continue;
          }
          const ac0 = D.overlayGet(state.heap, lookupTarget.objId);
          let symFn = null;
          if (ac0 && ac0.kind === 'Proxy') {
            const chain = resolveProxyChain(state, lookupTarget, 'get');
            if (chain.revoked && chain.traps.length === 0 && chain.targets.length === 0) {
              if (argVars.length === 1) {
                return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              state = markMayThrow(state);
              continue;
            }
            if (chain.revoked) state = markMayThrow(state);
            const symKey = Object.freeze(Object.assign({}, D.opaque([], 'Symbol', loc), { symbolName: symName }));
            for (let ti = 0; ti < chain.traps.length; ti++) {
              const tr = chain.traps[ti];
              const r = await invokeCalleeValue(ctx, state, instr, tr.trap, tr.handler, [tr.target, symKey, lookupTarget], loc);
              state = r.state;
              if (r.value && r.value.kind !== D.V.BOTTOM) {
                symFn = symFn ? D.join(symFn, r.value, ctx.typeDB) : r.value;
              }
            }
            for (let ti = 0; ti < chain.targets.length; ti++) {
              const v = propLookupForVariant(ctx, state, chain.targets[ti], { propName: symName, propKind: 'symbol' }, loc);
              if (v && v.kind !== D.V.BOTTOM) symFn = symFn ? D.join(symFn, v, ctx.typeDB) : v;
            }
          } else {
            symFn = propLookupForVariant(ctx, state, lookupTarget, { propName: symName, propKind: 'symbol' }, loc);
          }
          if (symFn && symFn.kind !== D.V.BOTTOM && isCallableValue(ctx, symFn)) {
            symEntries.push({ recv: av, fn: symFn });
          } else {
            nonSymVars.push(av);
          }
        }
        if (symEntries.length > 0) {
          const callArgs = [tv].concat(effectiveArgs.slice(1));
          let outState = null;
          let outVal = null;
          for (let si = 0; si < symEntries.length; si++) {
            const r = await invokeCalleeValue(ctx, state, instr, symEntries[si].fn, symEntries[si].recv, callArgs, loc);
            outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
            if (r.value && r.value.kind !== D.V.BOTTOM) {
              outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
            }
          }
          for (let ni = 0; ni < nonSymVars.length; ni++) {
            const subArgs = [nonSymVars[ni]].concat(effectiveArgs.slice(1));
            const r = await handle(ctx, state, instr, tv, subArgs, loc, true, m);
            if (r) {
              outState = outState ? D.joinStates(outState, r.state, ctx.typeDB) : r.state;
              if (r.value && r.value.kind !== D.V.BOTTOM) {
                outVal = outVal ? D.join(outVal, r.value, ctx.typeDB) : r.value;
              }
            } else {
              outState = outState ? D.joinStates(outState, state, ctx.typeDB) : state;
              const reached = collectReachableHeapTaint(state, [tv].concat(subArgs));
              const fv = D.opaque(reached.chainIds, null, loc, reached.labels);
              outVal = outVal ? D.join(outVal, fv, ctx.typeDB) : fv;
            }
          }
          return { state: outState || state, value: outVal || D.opaque([], null, loc) };
        }
      }
    }
    // --- 7b. Finite OneOf<string> pointwise dispatch for pure String.prototype methods ---
    if (tv.kind === D.V.ONE_OF && Array.isArray(tv.values) && tv.values.length > 0 &&
        PURE_CONCRETE_STR_METHODS.has(m) &&
        tv.values.every(x => typeof x === 'string')) {
      const results = [];
      let curState = state;
      let allResolved = true;
      for (let i = 0; i < tv.values.length; i++) {
        let cv = D.concrete(tv.values[i], 'string', loc, tv.labels);
        if (tv.assumptionIds && tv.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, tv.assumptionIds);
        if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) cv = D.withSanitizedFor(cv, tv.sanitizedFor);
        const r = await handle(ctx, curState, instr, cv, effectiveArgs, loc, true, m);
        if (!r || !r.value) { allResolved = false; break; }
        curState = r.state;
        results.push(r.value);
      }
      if (allResolved && results.length > 0) {
        return { state: curState, value: D.joinMany(results, ctx.typeDB) };
      }
    }
    // --- 8. Concrete String.prototype methods ---
    if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') {
      // `mode` is the fact-propagation mode of the operation
      // (src/taint-facts.js `propagate`); null drops stored facts (the
      // concrete result's own text still yields its facts at use).
      const wrapConcStr = (strVal, extraLabels, extraIds, mode) => {
        const mergedLabels = extraLabels ? mergeLabelSets(tv.labels, extraLabels) : tv.labels;
        let out = D.concrete(strVal, 'string', loc, mergedLabels);
        const ids = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        if (extraIds) for (const id of extraIds) ids.push(id);
        if (ids.length > 0) out = D.withAssumptionIds(out, ids);
        if (mode && tv.sanitizedFor && mergedLabels && mergedLabels.size > 0) {
          out = D.withSanitizedFor(out, TF.propagate(mode, tv.sanitizedFor));
        }
        return out;
      };
      if (m === 'trim' || m === 'trimStart' || m === 'trimEnd' ||
          m === 'trimLeft' || m === 'trimRight' ||
          m === 'toLowerCase' || m === 'toUpperCase') {
        const resStr = tv.value[m]();
        return { state, value: wrapConcStr(resStr, null, null, (m === 'toLowerCase' || m === 'toUpperCase') ? 'case' : 'trim') };
      }
      if (m === 'normalize') {
        const formArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        if (!formArg || (formArg.kind === D.V.CONCRETE && formArg.value === undefined)) {
          return { state, value: wrapConcStr(tv.value.normalize('NFC'), null, null, null) };
        }
        if (formArg.kind === D.V.CONCRETE && typeof formArg.value === 'string') {
          if (!VALID_NORM_FORMS.has(formArg.value)) {
            return { state, threw: true, thrownValue: D.opaque([], 'RangeError', loc) };
          }
          return { state, value: wrapConcStr(tv.value.normalize(formArg.value), formArg.labels, formArg.assumptionIds, null) };
        }
      }
      if (m === 'slice' || m === 'substring' || m === 'substr') {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const a1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        const ok0 = !a0 || (a0.kind === D.V.CONCRETE && (a0.value === undefined || typeof a0.value === 'number'));
        const ok1 = !a1 || (a1.kind === D.V.CONCRETE && (a1.value === undefined || typeof a1.value === 'number'));
        if (ok0 && ok1) {
          const s0 = a0 && typeof a0.value === 'number' ? a0.value : undefined;
          const s1 = a1 && typeof a1.value === 'number' ? a1.value : undefined;
          const resStr = s1 !== undefined ? tv.value[m](s0, s1) : (s0 !== undefined ? tv.value[m](s0) : tv.value[m]());
          return { state, value: wrapConcStr(resStr, null, null, 'substring') };
        }
      }
      if (m === 'charAt' || m === 'charCodeAt' || m === 'codePointAt') {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        if (!a0 || (a0.kind === D.V.CONCRETE && (a0.value === undefined || typeof a0.value === 'number'))) {
          const idx = a0 && typeof a0.value === 'number' ? a0.value : 0;
          const res = tv.value[m](idx);
          if (m === 'charAt') return { state, value: wrapConcStr(res, null, null, 'substring') };
          return { state, value: D.concrete(res, res === undefined ? undefined : 'number', loc) };
        }
      }
      if (m === 'includes' || m === 'startsWith' || m === 'endsWith' ||
          m === 'indexOf' || m === 'lastIndexOf') {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const a1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        const ok0 = a0 && a0.kind === D.V.CONCRETE && typeof a0.value === 'string';
        const ok1 = !a1 || (a1.kind === D.V.CONCRETE && (a1.value === undefined || typeof a1.value === 'number'));
        if (ok0 && ok1) {
          const pos = a1 && typeof a1.value === 'number' ? a1.value : undefined;
          const res = pos !== undefined ? tv.value[m](a0.value, pos) : tv.value[m](a0.value);
          return { state, value: D.concrete(res, typeof res === 'boolean' ? 'boolean' : 'number', loc) };
        }
      }
      if (m === 'concat') {
        let allConc = true;
        let acc = tv.value;
        let extraLabels = null;
        const extraIds = [];
        for (const a of effectiveArgs) {
          const u = unwrapPromiseValue(a);
          const cs = concreteToString(u);
          if (!cs) { allConc = false; break; }
          if (cs.threw) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          acc += cs.str;
          if (u.labels && u.labels.size > 0) {
            extraLabels = extraLabels ? mergeLabelSets(extraLabels, u.labels) : u.labels;
          }
          if (u.assumptionIds) for (const id of u.assumptionIds) extraIds.push(id);
        }
        if (allConc) {
          return { state, value: wrapConcStr(acc, extraLabels, extraIds, null) };
        }
      }
      if (m === 'at') {
        const idxArg = unwrapPromiseValue(effectiveArgs[0]);
        if (isNumericCoercionThrow(idxArg)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const idx = (idxArg && idxArg.kind === D.V.CONCRETE && typeof idxArg.value === 'number')
          ? (Number.isNaN(idxArg.value) ? 0 : Math.trunc(idxArg.value))
          : ((effectiveArgs.length === 0 || (idxArg && idxArg.kind === D.V.CONCRETE && idxArg.value === undefined)) ? 0 : null);
        if (idx !== null) {
          const realIdx = idx < 0 ? tv.value.length + idx : idx;
          if (realIdx < 0 || realIdx >= tv.value.length) {
            return { state, value: D.concrete(undefined, undefined, loc) };
          }
          let ch = D.concrete(tv.value[realIdx], 'string', loc, tv.labels);
          if (tv.assumptionIds) ch = D.withAssumptionIds(ch, tv.assumptionIds);
          if (tv.sanitizedFor) ch = D.withSanitizedFor(ch, TF.propagate('substring', tv.sanitizedFor));
          return { state, value: ch };
        }
      }
      if (m === 'padStart' || m === 'padEnd') {
        const lenArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const padArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        if (isNumericCoercionThrow(lenArg)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const lenIsNoOp = !lenArg || (lenArg.kind === D.V.CONCRETE && (
          lenArg.value === undefined || lenArg.value === null || lenArg.value === false || lenArg.value === '' ||
          (typeof lenArg.value === 'number' && (Number.isNaN(lenArg.value) || Math.trunc(lenArg.value) <= tv.value.length))
        ));
        if (lenIsNoOp) {
          return { state, value: tv };
        }
        const padIsEmpty = !!(padArg && padArg.kind === D.V.CONCRETE && padArg.value === '');
        if (padIsEmpty && isCoercionFreeNumericArg(lenArg)) {
          return { state, value: tv };
        }
        if (lenArg && lenArg.kind === D.V.CONCRETE && typeof lenArg.value === 'number' &&
            Number.isFinite(lenArg.value) && lenArg.value >= 0 &&
            withinFoldLimit(ctx, loc, lenArg.value)) {
          let padStr = ' ';
          let padFoldable = true;
          if (padArg && !(padArg.kind === D.V.CONCRETE && padArg.value === undefined)) {
            const ps = concreteToString(padArg);
            if (!ps) padFoldable = false;
            else if (ps.threw) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
            else padStr = ps.str;
          }
          if (padFoldable) {
            const padded = m === 'padStart'
              ? tv.value.padStart(lenArg.value, padStr)
              : tv.value.padEnd(lenArg.value, padStr);
            const labels = (padArg && padded !== tv.value) ? D.unionLabels(tv, padArg) : tv.labels;
            let out = D.concrete(padded, 'string', loc, labels);
            if (tv.assumptionIds) out = D.withAssumptionIds(out, tv.assumptionIds);
            return { state, value: out };
          }
        }
      }
      if (m === 'repeat') {
        const cntArg = unwrapPromiseValue(effectiveArgs[0]);
        if (cntArg && cntArg.kind === D.V.CONCRETE && typeof cntArg.value === 'number' &&
            Number.isFinite(cntArg.value) && cntArg.value >= 0 &&
            withinFoldLimit(ctx, loc, Math.trunc(cntArg.value) * tv.value.length)) {
          const cnt = Math.trunc(cntArg.value);
          let out = D.concrete(tv.value.repeat(cnt), 'string', loc, tv.labels);
          if (tv.assumptionIds) out = D.withAssumptionIds(out, tv.assumptionIds);
          if (tv.sanitizedFor) out = D.withSanitizedFor(out, TF.propagate(cnt === 1 ? 'identity' : 'repeat', tv.sanitizedFor));
          return { state, value: out };
        }
      }
    }

    // --- 8a0. Empty-result & no-op folding on non-concrete String receivers ---
    // Operations whose concrete arguments mathematically guarantee `""`
    // regardless of the receiver string carry zero attacker bytes, and
    // no-op `padStart`/`padEnd` calls never incorporate `padArg`.
    if (tv.kind !== D.V.CONCRETE &&
        (tv.typeName === 'String' || tv.kind === D.V.STR_PATTERN || tv.kind === D.V.ONE_OF)) {
      const emptyStr = () => D.withFormula(D.concrete('', 'string', loc), SMT.mkConst(''));
      if (m === 'padStart' || m === 'padEnd') {
        const lenArg = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const padArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        if (isNumericCoercionThrow(lenArg)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        const lenIsZeroOrLess = !lenArg || (lenArg.kind === D.V.CONCRETE && (
          lenArg.value === undefined || lenArg.value === null || lenArg.value === false || lenArg.value === '' ||
          (typeof lenArg.value === 'number' && (Number.isNaN(lenArg.value) || Math.trunc(lenArg.value) <= 0))
        ));
        if (lenIsZeroOrLess) {
          return { state, value: tv };
        }
        const padIsEmpty = !!(padArg && padArg.kind === D.V.CONCRETE && padArg.value === '');
        if (padIsEmpty && isCoercionFreeNumericArg(lenArg)) {
          return { state, value: tv };
        }
      } else if (m === 'repeat') {
        if (effectiveArgs.length === 0) return { state, value: emptyStr() };
        const cntArg = unwrapPromiseValue(effectiveArgs[0]);
        if (isNumericCoercionThrow(cntArg)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (cntArg && cntArg.kind === D.V.CONCRETE) {
          if (cntArg.value === undefined || cntArg.value === null || cntArg.value === false || cntArg.value === '') {
            return { state, value: emptyStr() };
          }
          if (typeof cntArg.value === 'number' && (Number.isNaN(cntArg.value) || Math.trunc(cntArg.value) === 0)) {
            return { state, value: emptyStr() };
          }
        }
      } else if (m === 'slice' && effectiveArgs.length >= 2) {
        const a0 = unwrapPromiseValue(effectiveArgs[0]);
        const a1 = unwrapPromiseValue(effectiveArgs[1]);
        if (isNumericCoercionThrow(a0) || isNumericCoercionThrow(a1)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (isCoercionFreeNumericArg(a0) &&
            a1 && a1.kind === D.V.CONCRETE && typeof a1.value === 'number' &&
            (Number.isNaN(a1.value) || Math.trunc(a1.value) === 0)) {
          return { state, value: emptyStr() };
        }
        if (a0 && a1 && a0.kind === D.V.CONCRETE && a1.kind === D.V.CONCRETE &&
            typeof a0.value === 'number' && typeof a1.value === 'number' &&
            Number.isFinite(a0.value) && Number.isFinite(a1.value)) {
          const ts = Math.trunc(a0.value);
          const te = Math.trunc(a1.value);
          if ((ts >= 0 && te >= 0 && ts >= te) || (ts < 0 && te < 0 && ts >= te)) {
            return { state, value: emptyStr() };
          }
        }
      } else if (m === 'substring' && effectiveArgs.length >= 2) {
        const a0 = unwrapPromiseValue(effectiveArgs[0]);
        const a1 = unwrapPromiseValue(effectiveArgs[1]);
        if (isNumericCoercionThrow(a0) || isNumericCoercionThrow(a1)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (a0 && a1 && a0.kind === D.V.CONCRETE && a1.kind === D.V.CONCRETE &&
            typeof a0.value === 'number' && typeof a1.value === 'number') {
          const na = Number.isNaN(a0.value) ? 0 : Math.max(0, Math.trunc(a0.value));
          const nb = Number.isNaN(a1.value) ? 0 : Math.max(0, Math.trunc(a1.value));
          if (na === nb) return { state, value: emptyStr() };
        }
      } else if (m === 'substr' && effectiveArgs.length >= 2) {
        const a0 = unwrapPromiseValue(effectiveArgs[0]);
        const a1 = unwrapPromiseValue(effectiveArgs[1]);
        if (isNumericCoercionThrow(a0) || isNumericCoercionThrow(a1)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (isCoercionFreeNumericArg(a0) &&
            a1 && a1.kind === D.V.CONCRETE && typeof a1.value === 'number' &&
            (Number.isNaN(a1.value) || Math.trunc(a1.value) <= 0)) {
          return { state, value: emptyStr() };
        }
      }
      // Non-concrete `slice` / `substring`: propagate `execMatchPrefix`
      // (`s.slice(m.index)` starts with the match's mandatory literal prefix),
      // `sliceExcl` (`x.slice(p, -q)` recovers guarded key exclusions), and
      // guaranteed non-overlapping `strPattern` prefix/suffix slices.
      if ((m === 'slice' || m === 'substring') && tv.kind === D.V.OPAQUE &&
          (tv.typeName === 'String' || tv.typeName === 'string' || tv.strPattern)) {
        const a0 = effectiveArgs.length >= 1 ? unwrapPromiseValue(effectiveArgs[0]) : null;
        const a1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
        const a1Undef = !a1 || (a1.kind === D.V.CONCRETE && a1.value === undefined);
        const SPECIAL_SL = ['__proto__', 'constructor', 'prototype'];
        const buildSliceOpaque = (nextSp, extraKeyExcl, formulaOpt) => {
          let outV = D.opaque(tv.assumptionIds ? tv.assumptionIds.slice() : [], 'String', loc, tv.labels);
          if (formulaOpt) outV = D.withFormula(outV, formulaOpt);
          let san = tv.sanitizedFor ? TF.propagate('substring', tv.sanitizedFor) : null;
          if (extraKeyExcl && extraKeyExcl.length > 0) {
            const s = san ? new Set(san) : new Set();
            for (let ki = 0; ki < extraKeyExcl.length; ki++) s.add(extraKeyExcl[ki]);
            san = D.freezeSet(s);
          }
          if (san && san.size > 0) outV = D.withSanitizedFor(outV, san);
          if (nextSp && (nextSp.prefix || nextSp.suffix)) {
            outV = Object.freeze(Object.assign({}, outV, { strPattern: Object.freeze(nextSp) }));
          }
          return outV;
        };
        if (a1Undef && a0 && a0.execMatchPrefix && a0.execMatchPrefix.prefix &&
            a0.execMatchPrefix.subjectVal === tv &&
            instr && instr.thisArg != null && instr.thisArg === a0.execMatchPrefix.subjectReg) {
          const pre = a0.execMatchPrefix.prefix;
          const suf = (tv.strPattern && tv.strPattern.suffix) || '';
          const extraExcl = [];
          for (let si = 0; si < SPECIAL_SL.length; si++) {
            if (!SPECIAL_SL[si].startsWith(pre)) extraExcl.push('!' + SPECIAL_SL[si]);
          }
          return { state, value: buildSliceOpaque({ prefix: pre, suffix: suf }, extraExcl, null) };
        }
        // `s.slice(0, m.index)` / `s.substring(0, m.index)` for a stateless,
        // anchor-free, lookahead-free regex `re` provably does not match `re`
        // (ECMA-262 §22.2.5.2.2: `m.index` is the least match index in `s`).
        if (a0 && a0.kind === D.V.CONCRETE && a0.value === 0 &&
            a1 && a1.execMatchPrefix && a1.execMatchPrefix.noMatchRe &&
            a1.execMatchPrefix.subjectVal === tv &&
            instr && instr.thisArg != null && instr.thisArg === a1.execMatchPrefix.subjectReg) {
          const outNm = buildSliceOpaque(
            (tv.strPattern && tv.strPattern.prefix) ? { prefix: '', suffix: '' } : null,
            null,
            null
          );
          return {
            state,
            value: Object.freeze(Object.assign({}, outNm, { notMatchRe: a1.execMatchPrefix.noMatchRe })),
          };
        }
        if (m === 'slice' && a0 && a1 &&
            a0.kind === D.V.CONCRETE && typeof a0.value === 'number' && Number.isInteger(a0.value) && a0.value >= 0 &&
            a1.kind === D.V.CONCRETE && typeof a1.value === 'number' && Number.isInteger(a1.value) && a1.value < 0) {
          const p = a0.value;
          const q = -a1.value;
          let nextSp = null;
          const extraExcl = [];
          if (tv.sliceExcl && tv.sliceExcl.p === p && tv.sliceExcl.q === q && tv.sliceExcl.keys) {
            for (const k of tv.sliceExcl.keys) extraExcl.push('!' + k);
          }
          if (tv.strPattern) {
            const pre = tv.strPattern.prefix || '';
            const suf = tv.strPattern.suffix || '';
            const lim = Math.min(pre.length, suf.length);
            let ov = 0;
            for (let k = lim; k > 0; k--) {
              if (pre.endsWith(suf.slice(0, k))) { ov = k; break; }
            }
            const minLen = pre.length + suf.length - ov;
            const nPre = (pre.length > p && minLen >= pre.length + q) ? pre.slice(p) : '';
            const nSuf = (suf.length > q && minLen >= p + suf.length) ? suf.slice(0, suf.length - q) : '';
            if (nPre || nSuf) {
              nextSp = { prefix: nPre, suffix: nSuf };
              for (let si = 0; si < SPECIAL_SL.length; si++) {
                const sk = SPECIAL_SL[si];
                if ((nPre && !sk.startsWith(nPre)) || (nSuf && !sk.endsWith(nSuf))) {
                  if (extraExcl.indexOf('!' + sk) === -1) extraExcl.push('!' + sk);
                }
              }
            }
            if (tv.notMatchRe && typeof tv.notMatchRe.source === 'string' &&
                pre.length >= p && suf.length >= q) {
              const parsedNm = RX.parseRegex(tv.notMatchRe.source, tv.notMatchRe.flags || '');
              if (parsedNm && parsedNm.ok && parsedNm.ast) {
                const head = pre.slice(0, p);
                const tail = suf.slice(suf.length - q);
                for (let si = 0; si < SPECIAL_SL.length; si++) {
                  const sk = SPECIAL_SL[si];
                  if (extraExcl.indexOf('!' + sk) !== -1) continue;
                  const cand = head + sk + tail;
                  const bm = RX.createBoundedMatcher(parsedNm, cand, 2000);
                  if (bm && bm.ok && bm.matcher && bm.matcher.exec(cand) !== null) {
                    extraExcl.push('!' + sk);
                  }
                }
              }
            }
          }
          if (nextSp || extraExcl.length > 0) {
            let sliceF = null;
            if (tv.formula) {
              const lenF = SMT.mkLength(tv.formula);
              if (lenF && !lenF.incompatible) {
                const startF = SMT.mkConst(p);
                const endF = SMT.mkArith('-', lenF, SMT.mkConst(q));
                sliceF = SMT.mkSubstr(tv.formula, startF, SMT.mkArith('-', endF, startF));
              }
            }
            return { state, value: buildSliceOpaque(nextSp, extraExcl, sliceF) };
          }
        }
      }
    }

    // --- 8a. String.prototype.at on non-concrete string/index: may be OOB (undefined) ---
    if (m === 'at' && (tv.typeName === 'String' || (tv.kind === D.V.CONCRETE && typeof tv.value === 'string'))) {
      let charVal = D.opaque(tv.assumptionIds ? tv.assumptionIds.slice() : [], 'String', loc, tv.labels);
      if (tv.sanitizedFor && tv.labels && tv.labels.size > 0) {
        charVal = D.withSanitizedFor(charVal, TF.propagate('substring', tv.sanitizedFor));
      }
      charVal = Object.freeze(Object.assign({}, charVal, {
        strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
      }));
      return { state, value: D.disjunct([charVal, D.concrete(undefined, 'undefined', loc)], loc) };
    }

    // --- 8b. String.prototype.concat with a non-concrete operand: the
    //     result (labels, formula, sanitizer facts) is exactly that of the
    //     `+` chain, so it goes through the one string-building path.
    if (m === 'concat' && (tv.typeName === 'String' || (tv.kind === D.V.CONCRETE && typeof tv.value === 'string'))) {
      let acc = tv;
      let ok = true;
      for (const a of effectiveArgs) {
        const u = unwrapPromiseValue(a);
        if (isSymbolValue(u)) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        if (!u || u.kind === D.V.BOTTOM) { ok = false; break; }
        let rhs = u;
        if (u.kind === D.V.DISJUNCT) {
          const vs = D.disjunctVariants(u);
          if (vs.length === 0 || vs.some(v =>
            !v || v.kind === D.V.BOTTOM || v.kind === D.V.OBJECT ||
            v.kind === D.V.CLOSURE || v.kind === D.V.BOUND_METHOD ||
            isSymbolValue(v) || (v.kind === D.V.CONCRETE && v.value && typeof v.value === 'object')
          )) {
            ok = false;
            break;
          }
        } else if (u.kind === D.V.OBJECT || u.kind === D.V.CLOSURE || u.kind === D.V.BOUND_METHOD) {
          ok = false;
          break;
        } else if (u.kind === D.V.CONCRETE && u.value && typeof u.value === 'object') {
          const cs = concreteToString(u);
          if (!cs) { ok = false; break; }
          rhs = D.concrete(cs.str, 'string', loc, u.labels);
        }
        acc = computeBinOp('+', acc, rhs, loc, ctx.typeDB, ctx);
      }
      if (ok) return { state, value: acc };
    }

    // --- 9. String.prototype.split(sep, limit?) ---
    if (m === 'split' && (
        (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
        (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) && tv.values.length > 0) ||
        tv.typeName === 'String')) {
      const sepArg = unwrapPromiseValue(effectiveArgs[0]);
      const limArg = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      if (isNumericCoercionThrow(limArg)) {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      if (limArg && limArg.kind === D.V.CONCRETE && typeof limArg.value === 'number' &&
          (limArg.value >>> 0) === 0) {
        // ECMA-262 §22.1.3.23 Step 5: ToString(separator) runs before returning [] when lim === 0.
        if (sepArg && !(sepArg.kind === D.V.CONCRETE && sepArg.value === undefined)) {
          const sc = await coerceStringArgForNoOp(ctx, state, instr, sepArg, loc);
          state = sc.state;
          if (sc.threw) return { state, threw: true, thrownValue: sc.thrownValue };
        }
        const res = allocArrayFromValues(ctx, state, instr, 'sp0', [], 0, loc);
        return { state: res.state, value: res.ref };
      }
      const sepReValue = regexValueOf(sepArg);
      const sepRe = (sepReValue && tv.kind === D.V.CONCRETE && typeof tv.value === 'string')
        ? nativeRegexFor(ctx, sepReValue, tv.value, loc)
        : null;
      if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string' &&
          sepArg && sepArg.kind === D.V.CONCRETE &&
          (typeof sepArg.value === 'string' || sepRe) &&
          (!limArg || (limArg.kind === D.V.CONCRETE && (limArg.value === undefined || typeof limArg.value === 'number')))) {
        const lim = (limArg && typeof limArg.value === 'number') ? (limArg.value >>> 0) : undefined;
        const realSep = sepRe || sepArg.value;
        const parts = lim !== undefined ? tv.value.split(realSep, lim) : tv.value.split(realSep);
        const elems = parts.map(p => {
          if (p === undefined) return D.concrete(undefined, undefined, loc);
          let cv = D.concrete(p, 'string', loc, tv.labels);
          if (tv.assumptionIds && tv.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, tv.assumptionIds);
          if (tv.sanitizedFor) cv = D.withSanitizedFor(cv, TF.propagate('substring', tv.sanitizedFor));
          return cv;
        });
        const res = allocArrayFromValues(ctx, state, instr, 'spl', elems, elems.length, loc);
        return { state: res.state, value: res.ref };
      }
      if (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) && tv.values.length > 0 &&
          sepArg && sepArg.kind === D.V.CONCRETE && typeof sepArg.value === 'string' &&
          (!limArg || (limArg.kind === D.V.CONCRETE && (limArg.value === undefined || typeof limArg.value === 'number')))) {
        const lim = (limArg && typeof limArg.value === 'number') ? (limArg.value >>> 0) : undefined;
        const realSep = sepArg.value;
        let allStrings = true;
        let minLen = Infinity;
        let maxLen = 0;
        const lenSet = new Set();
        const perIndex = [];
        for (let vi = 0; vi < tv.values.length; vi++) {
          const sv = tv.values[vi];
          if (typeof sv !== 'string') { allStrings = false; break; }
          const parts = lim !== undefined ? sv.split(realSep, lim) : sv.split(realSep);
          if (parts.length < minLen) minLen = parts.length;
          if (parts.length > maxLen) maxLen = parts.length;
          lenSet.add(parts.length);
          for (let pi = 0; pi < parts.length; pi++) {
            let cv = D.concrete(parts[pi], 'string', loc, tv.labels);
            if (tv.assumptionIds && tv.assumptionIds.length > 0) cv = D.withAssumptionIds(cv, tv.assumptionIds);
            if (tv.sanitizedFor) cv = D.withSanitizedFor(cv, TF.propagate('substring', tv.sanitizedFor));
            perIndex[pi] = perIndex[pi] ? D.join(perIndex[pi], cv, ctx.typeDB) : cv;
          }
        }
        if (allStrings) {
          const lens = Array.from(lenSet);
          const exactLen = lens.length === 1 ? lens[0] : null;
          const res = allocArrayFromValues(ctx, state, instr, 'spl', perIndex, exactLen, loc);
          state = res.state;
          if (exactLen === null) {
            const sc = D.overlayGet(state.heap, res.ref.objId);
            if (sc) {
              const nf = Object.assign(Object.create(null), sc.fields);
              nf.length = D.oneOf(lens, 'number', loc);
              const ma = new Set();
              for (let pi = minLen; pi < maxLen; pi++) ma.add(String(pi));
              const nextCell = Object.assign({}, sc, { fields: Object.freeze(nf) });
              if (ma.size > 0) nextCell.maybeAbsentFields = D.freezeSet(ma);
              else delete nextCell.maybeAbsentFields;
              if (nextCell.meta) {
                const nm = Object.assign(Object.create(null), nextCell.meta);
                delete nm.widened;
                delete nm.any;
                if (Object.keys(nm).length > 0) nextCell.meta = Object.freeze(nm);
                else delete nextCell.meta;
              }
              state = replaceHeapCell(state, res.ref.objId, Object.freeze(nextCell), false);
            }
          }
          return { state, value: res.ref };
        }
      }
      const joinedMeta = (ctx && ctx._joinedSplitMeta && sepArg &&
        sepArg.kind === D.V.CONCRETE && typeof sepArg.value === 'string' &&
        sepArg.value.length > 0 && (!limArg || (limArg.kind === D.V.CONCRETE && limArg.value === undefined)))
        ? ctx._joinedSplitMeta.get(tv)
        : null;
      const joinedElemSan = (joinedMeta && joinedMeta.sep === sepArg.value &&
        joinedMeta.elem && joinedMeta.elem.sanitizedFor && joinedMeta.elem.sanitizedFor.size > 0)
        ? joinedMeta.elem.sanitizedFor
        : null;
      if (sepArg && sepArg.kind === D.V.CONCRETE && typeof sepArg.value === 'string' &&
          sepArg.value.length > 0 && tv.formula && tv.formula.expr &&
          tv.labels && tv.labels.size > 0) {
        const splitRootName = '__split_' + instr._id;
        const firstLabel = Array.from(tv.labels)[0] || 'url';
        if (!ctx._symbolTable) ctx._symbolTable = Object.create(null);
        ctx._symbolTable[splitRootName] = {
          name: splitRootName,
          label: firstLabel,
          delivery: null,
          splitRoot: true,
          splitSep: sepArg.value,
          splitSourceExpr: tv.formula.expr,
          splitSourceSorts: tv.formula.sorts || Object.create(null),
          fnId: ctx.currentFn ? ctx.currentFn.id : null,
        };
        const elems = [];
        const maybeAbsent = [];
        for (let i = 0; i < BOUNDS.SPLIT_SYMBOLIC_PIECES; i++) {
          const childSym = allocChildSym(
            ctx, splitRootName + '.' + i, splitRootName, String(i), 'page',
            { splitIndex: i, splitSep: sepArg.value }
          );
          let ev = D.withFormula(D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels), childSym);
          let evSan = TF.propagate('substring', TF.factsOfValue(tv));
          if (joinedElemSan) evSan = TF.unionFacts(joinedElemSan, evSan);
          ev = D.withSanitizedFor(ev, evSan);
          elems.push(ev);
          if (i >= 1) maybeAbsent.push(String(i));
        }
        const res = allocArrayFromValues(ctx, state, instr, 'spl', elems, null, loc);
        state = res.state;
        // Pieces 1..N-1 may be absent if `sep` occurs fewer than `i` times;
        // record unmutated split provenance (when no `limit` arg is present) so
        // `str.split(needle).join(repl)` folds soundly to `SMT.mkReplaceAll`.
        const sc = D.overlayGet(state.heap, res.ref.objId);
        if (sc) {
          const noLimit = !limArg || (limArg.kind === D.V.CONCRETE && limArg.value === undefined);
          const mapUpd = noLimit ? { meta: { splitSource: tv, splitSep: sepArg } } : null;
          const extra = maybeAbsent.length > 0 ? { maybeAbsentFields: D.freezeSet(maybeAbsent) } : null;
          state = replaceHeapCell(state, res.ref.objId, D.cellPatchMaps(sc, mapUpd, extra), false);
        }
        return { state, value: res.ref };
      }
      if (!sepArg || sepArg.kind === D.V.CONCRETE || sepArg.typeName === 'String' || sepReValue) {
        let elemVal = D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels);
        let subFacts = TF.propagate('substring', TF.factsOfValue(tv) || tv.sanitizedFor);
        if (joinedElemSan) subFacts = TF.unionFacts(joinedElemSan, subFacts);
        if (subFacts) elemVal = D.withSanitizedFor(elemVal, subFacts);
        if (sepArg && sepArg.kind === D.V.CONCRETE && sepArg.value === '') {
          elemVal = Object.freeze(Object.assign({}, elemVal, {
            strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
          }));
        }
        if (sepReValue) {
          const sepParsed = RX.parseValue(sepReValue);
          if (!sepParsed || !sepParsed.ok || (sepParsed.groupCount || 0) > 0) {
            elemVal = D.join(elemVal, D.concrete(undefined, undefined, loc), ctx.typeDB);
          }
        }
        const res = allocArrayFromValues(ctx, state, instr, 'spl', [elemVal], null, loc);
        state = res.state;
        if (sepArg && sepArg.kind === D.V.CONCRETE && typeof sepArg.value === 'string' &&
            sepArg.value.length > 0 && (!limArg || (limArg.kind === D.V.CONCRETE && limArg.value === undefined))) {
          const sc = D.overlayGet(state.heap, res.ref.objId);
          if (sc) {
            state = replaceHeapCell(state, res.ref.objId, D.cellPatchMaps(sc, {
              meta: { splitSource: tv, splitSep: sepArg },
            }), false);
          }
        }
        return { state, value: res.ref };
      }
    }

    // Prefix/suffix decision on `Opaque('String')` carrying `strPattern`
    // (`"q=<*>".startsWith("?") === false`, `"https://a/<*>".startsWith("https://") === true`,
    // `"https://a/<*>".startsWith("a/", 8) === true`).
    if ((m === 'startsWith' || m === 'endsWith') &&
        tv && tv.kind === D.V.OPAQUE && tv.strPattern &&
        effectiveArgs.length >= 1) {
      const needle = unwrapPromiseValue(effectiveArgs[0]);
      const arg1 = effectiveArgs.length >= 2 ? unwrapPromiseValue(effectiveArgs[1]) : null;
      const arg1Undef = !arg1 || (arg1.kind === D.V.CONCRETE && arg1.value === undefined);
      if (needle && needle.kind === D.V.CONCRETE && typeof needle.value === 'string') {
        const ns = needle.value;
        if (ns.length === 0) {
          return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
        }
        if (m === 'startsWith' && tv.strPattern.prefix) {
          const pre = tv.strPattern.prefix;
          let pos = null;
          if (arg1Undef) {
            pos = 0;
          } else if (arg1 && arg1.kind === D.V.CONCRETE && typeof arg1.value === 'number') {
            const p = Number.isNaN(arg1.value) ? 0 : Math.trunc(arg1.value);
            pos = p < 0 ? 0 : p;
          }
          if (pos !== null && pos <= pre.length) {
            const tail = pre.slice(pos);
            if (tail.startsWith(ns)) {
              return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
            }
            if (tail.length >= ns.length || !ns.startsWith(tail)) {
              return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
            }
          }
        }
        if (m === 'endsWith' && arg1Undef && tv.strPattern.suffix) {
          const suf = tv.strPattern.suffix;
          if (suf.endsWith(ns)) {
            return { state, value: D.withFormula(D.concrete(true, 'boolean', loc), SMT.mkConst(true)) };
          }
          if (suf.length >= ns.length || !ns.endsWith(suf)) {
            return { state, value: D.withFormula(D.concrete(false, 'boolean', loc), SMT.mkConst(false)) };
          }
        }
      }
    }

    // --- 9b. String.prototype.replace / replaceAll ---
    //
    // Sanitizer facts of the result are derived by `TF.replaceFacts` from
    // what the pattern provably removes (every occurrence of a set of
    // single characters) and what the replacement text re-introduces. A
    // replace that puts `<` back (`.replace(/&lt;/g, '<')`) loses the
    // "no `<`" fact; anything this code cannot classify falls through to
    // the generic call path, which drops all facts.
    if ((m === 'replace' || m === 'replaceAll') &&
        (tv.typeName === 'String' ||
         (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
         (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) && tv.values.length > 0))) {
      const patArg = unwrapPromiseValue(effectiveArgs[0]);
      const replArg = unwrapPromiseValue(effectiveArgs[1]);
      const heapReEntries = patArg ? collectRegExpHeapCells(state, patArg) : null;
      const hasHeapRePat = !!heapReEntries;
      if (hasHeapRePat) {
        state = updateRegExpCellLastIndex(ctx, state, patArg, m, weak, loc);
      }
      const patReValue = regexValueOf(patArg);
      const patParsed = patReValue ? RX.parseValue(patReValue) : null;
      const reInfo = patParsed && patParsed.source
        ? { pattern: patParsed.source.pattern, flags: patParsed.source.flags }
        : null;
      if (m === 'replaceAll') {
        if (reInfo && reInfo.flags.indexOf('g') === -1) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        if (heapReEntries) {
          const allNonGlobal = heapReEntries.every(e =>
            e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
            e.cell.fields.global.value === false
          );
          if (allNonGlobal) {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const anyNonGlobal = heapReEntries.some(e =>
            !(e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
              e.cell.fields.global.value === true)
          );
          if (anyNonGlobal) state = markMayThrow(state);
        }
      }
      const reOk = !!(patParsed && patParsed.ok);
      const patIsString = !!(patArg && patArg.kind === D.V.CONCRETE && typeof patArg.value === 'string');
      const patReTampered = !!(patReValue && ctx._tamperedReceivers && ctx._tamperedReceivers.has(patReValue));
      const tvFacts = TF.factsOfValue(tv);
      const tvTainted = !!(tv.labels && tv.labels.size > 0);
      // Concrete receiver + concrete string/RegExp pattern:
      //   1. If pattern does NOT match `tv.value`, run `ToString(replArg)` when
      //      non-callable (ECMA-262 evaluates it before matching) and return `tv`
      //      unchanged even when `replArg` is Opaque (e.g. `"https://a/b".replace(/^\/\//, proto + "//")`).
      //   2. If pattern matches and `replArg` is also a concrete string, fold directly.
      const replIsCallable = !!(replArg && replArg.kind !== D.V.BOTTOM && isCallableValue(ctx, replArg));
      if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string' && patArg) {
        if (patIsString) {
          if (tv.value.indexOf(patArg.value) === -1) {
            if (!replIsCallable && replArg) {
              const rc = await coerceStringArgForNoOp(ctx, state, instr, replArg, loc);
              state = rc.state;
              if (rc.threw) return { state, threw: true, thrownValue: rc.thrownValue };
            }
            return { state, value: tv };
          }
          if (replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string') {
            const folded = m === 'replaceAll'
              ? tv.value.replaceAll(patArg.value, replArg.value)
              : tv.value.replace(patArg.value, replArg.value);
            const outLbls = mergeLabelSets(tv.labels, replArg.labels);
            return { state, value: D.concrete(folded, 'string', loc, outLbls) };
          }
          if (replIsCallable) {
            const matches = [];
            const needle = patArg.value;
            const src = tv.value;
            if (needle.length === 0) {
              if (m === 'replaceAll') {
                for (let p = 0; p <= src.length; p++) matches.push({ text: '', index: p });
              } else {
                matches.push({ text: '', index: 0 });
              }
            } else {
              let pos = 0;
              while (pos <= src.length) {
                const idx = src.indexOf(needle, pos);
                if (idx === -1) break;
                matches.push({ text: needle, index: idx });
                if (m !== 'replaceAll') break;
                pos = idx + needle.length;
              }
            }
            let curState = state;
            let outStr = '';
            let lastEnd = 0;
            let exact = true;
            let outLbls = tv.labels;
            let anyMayThrow = false;
            const undefVal = D.concrete(undefined, undefined, loc);
            for (let mi = 0; mi < matches.length; mi++) {
              const mt = matches[mi];
              const cbArgs = [
                D.concrete(mt.text, 'string', loc, tv.labels),
                D.concrete(mt.index, 'number', loc),
                tv,
              ];
              const savedCbThrew = ctx._instrThrew;
              ctx._instrThrew = false;
              const r = await invokeCalleeValue(ctx, curState, instr, replArg, undefVal, cbArgs, loc);
              const cbThrew = !!(r.threw || ctx._instrThrew || D.isDefiniteThrow(r.state));
              ctx._instrThrew = savedCbThrew;
              curState = r.state;
              if (cbThrew) {
                return { state: curState, threw: true, thrownValue: r.thrownValue || D.pendingThrown(curState) || D.opaque([], 'Error', loc) };
              }
              if (r.mayThrow || D.mayThrow(curState)) anyMayThrow = true;
              const rv = r.value;
              if (rv && rv.kind === D.V.CONCRETE && typeof rv.value === 'symbol') {
                return { state: curState, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
              }
              if (rv && rv.labels) outLbls = mergeLabelSets(outLbls, rv.labels);
              if (exact && rv && rv.kind === D.V.CONCRETE && typeof rv.value !== 'symbol') {
                outStr += src.slice(lastEnd, mt.index) + String(rv.value);
                lastEnd = mt.index + mt.text.length;
              } else {
                exact = false;
              }
            }
            if (anyMayThrow) curState = markMayThrow(curState);
            if (exact) {
              outStr += src.slice(lastEnd);
              return { state: curState, value: D.concrete(outStr, 'string', loc, outLbls) };
            }
            return { state: curState, value: D.opaque([], 'String', loc, outLbls) };
          }
        } else if (patReValue && !patReTampered) {
          const reObj = nativeRegexFor(ctx, patReValue, tv.value, loc);
          if (reObj && !(reObj.sticky && !reObj.global)) {
            const matched = reObj.test(tv.value);
            reObj.lastIndex = 0;
            if (!matched) {
              if (!replIsCallable && replArg) {
                const rc = await coerceStringArgForNoOp(ctx, state, instr, replArg, loc);
                state = rc.state;
                if (rc.threw) return { state, threw: true, thrownValue: rc.thrownValue };
              }
              return { state, value: tv };
            }
            if (replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string' &&
                (m === 'replace' || reInfo.flags.indexOf('g') !== -1)) {
              const folded = tv.value.replace(reObj, replArg.value);
              reObj.lastIndex = 0;
              const outLbls = mergeLabelSets(tv.labels, replArg.labels);
              return { state, value: D.concrete(folded, 'string', loc, outLbls) };
            }
            if (replIsCallable && (m === 'replace' || reObj.global)) {
              const src = tv.value;
              const matches = [];
              reObj.lastIndex = 0;
              if (reObj.global) {
                const unicodeMode = !!(reObj.unicode || reObj.unicodeSets);
                let mt;
                while ((mt = reObj.exec(src)) !== null) {
                  matches.push(mt);
                  if (mt[0].length === 0) {
                    const cp = unicodeMode ? src.codePointAt(reObj.lastIndex) : undefined;
                    reObj.lastIndex += (cp !== undefined && cp > 0xffff) ? 2 : 1;
                    if (reObj.lastIndex > src.length) break;
                  }
                }
              } else {
                const mt = reObj.exec(src);
                if (mt) matches.push(mt);
              }
              reObj.lastIndex = 0;
              let curState = state;
              let outStr = '';
              let lastEnd = 0;
              let exact = true;
              let outLbls = tv.labels;
              let anyMayThrow = false;
              const undefVal = D.concrete(undefined, undefined, loc);
              for (let mi = 0; mi < matches.length; mi++) {
                const mt = matches[mi];
                const cbArgs = [D.concrete(mt[0], 'string', loc, tv.labels)];
                for (let gi = 1; gi < mt.length; gi++) {
                  cbArgs.push(mt[gi] === undefined ? undefVal : D.concrete(mt[gi], 'string', loc, tv.labels));
                }
                cbArgs.push(D.concrete(mt.index, 'number', loc), tv);
                if (mt.groups) {
                  const gId = siteObjId(ctx, curState, instr, 'rcbg');
                  const gFields = Object.create(null);
                  for (const [gn, gv] of Object.entries(mt.groups)) {
                    gFields[gn] = gv === undefined ? undefVal : D.concrete(gv, 'string', loc, tv.labels);
                  }
                  curState = writeHeapCell(curState, gId, Object.freeze({
                    kind: 'object',
                    fields: Object.freeze(gFields),
                    proto: null,
                    typeName: null,
                    origin: null,
                  }));
                  cbArgs.push(D.objectRef(gId, null, loc));
                }
                const savedCbThrew = ctx._instrThrew;
                ctx._instrThrew = false;
                const r = await invokeCalleeValue(ctx, curState, instr, replArg, undefVal, cbArgs, loc);
                const cbThrew = !!(r.threw || ctx._instrThrew || D.isDefiniteThrow(r.state));
                ctx._instrThrew = savedCbThrew;
                curState = r.state;
                if (cbThrew) {
                  return { state: curState, threw: true, thrownValue: r.thrownValue || D.pendingThrown(curState) || D.opaque([], 'Error', loc) };
                }
                if (r.mayThrow || D.mayThrow(curState)) anyMayThrow = true;
                const rv = r.value;
                if (rv && ((rv.kind === D.V.CONCRETE && typeof rv.value === 'symbol') ||
                    (rv.kind === D.V.OPAQUE && rv.typeName === 'Symbol'))) {
                  return { state: curState, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                }
                if (rv && rv.labels) outLbls = mergeLabelSets(outLbls, rv.labels);
                if (exact && rv && rv.kind === D.V.CONCRETE && typeof rv.value !== 'symbol') {
                  outStr += src.slice(lastEnd, mt.index) + String(rv.value);
                  lastEnd = mt.index + mt[0].length;
                } else {
                  exact = false;
                }
              }
              if (anyMayThrow) curState = markMayThrow(curState);
              if (exact) {
                outStr += src.slice(lastEnd);
                return { state: curState, value: D.concrete(outStr, 'string', loc, outLbls) };
              }
              return { state: curState, value: D.opaque([], 'String', loc, outLbls) };
            }
          }
        }
      }

      if (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) &&
          tv.values.length > 0 && tv.values.every(s => typeof s === 'string') && patArg && !replIsCallable) {
        const outChain = [];
        if (tv.assumptionIds) for (const id of tv.assumptionIds) if (outChain.indexOf(id) < 0) outChain.push(id);
        if (replArg && replArg.assumptionIds) for (const id of replArg.assumptionIds) if (outChain.indexOf(id) < 0) outChain.push(id);
        if (patIsString) {
          if (tv.values.every(s => s.indexOf(patArg.value) === -1)) {
            if (replArg) {
              const rc = await coerceStringArgForNoOp(ctx, state, instr, replArg, loc);
              state = rc.state;
              if (rc.threw) return { state, threw: true, thrownValue: rc.thrownValue };
            }
            return { state, value: tv };
          }
          if (replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string') {
            const outLbls = mergeLabelSets(tv.labels, replArg.labels);
            const foldedVals = tv.values.map(s => {
              const folded = m === 'replaceAll'
                ? s.replaceAll(patArg.value, replArg.value)
                : s.replace(patArg.value, replArg.value);
              let cv = D.concrete(folded, 'string', loc, outLbls);
              if (outChain.length > 0) cv = D.withAssumptionIds(cv, outChain);
              return cv;
            });
            return { state, value: D.joinMany(foldedVals, ctx.typeDB) };
          }
        } else if (patReValue && !patReTampered && (m === 'replace' || (reInfo && reInfo.flags.indexOf('g') !== -1))) {
          let allChecked = true;
          let anyMatched = false;
          const reObjs = [];
          for (let i = 0; i < tv.values.length; i++) {
            const reObj = nativeRegexFor(ctx, patReValue, tv.values[i], loc);
            if (!reObj || (reObj.sticky && !reObj.global)) { allChecked = false; break; }
            const matched = reObj.test(tv.values[i]);
            reObj.lastIndex = 0;
            if (matched) anyMatched = true;
            reObjs.push(reObj);
          }
          if (allChecked) {
            if (!anyMatched) {
              if (replArg) {
                const rc = await coerceStringArgForNoOp(ctx, state, instr, replArg, loc);
                state = rc.state;
                if (rc.threw) return { state, threw: true, thrownValue: rc.thrownValue };
              }
              return { state, value: tv };
            }
            if (replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string') {
              const outLbls = mergeLabelSets(tv.labels, replArg.labels);
              const foldedVals = tv.values.map((s, idx) => {
                const folded = s.replace(reObjs[idx], replArg.value);
                reObjs[idx].lastIndex = 0;
                let cv = D.concrete(folded, 'string', loc, outLbls);
                if (outChain.length > 0) cv = D.withAssumptionIds(cv, outChain);
                return cv;
              });
              return { state, value: D.joinMany(foldedVals, ctx.typeDB) };
            }
          }
        }
      }

      // The exact literal text a regex matches when it is a plain
      // character sequence (no alternation, classes or quantifiers).
      const literalOfRegex = () => {
        if (!reOk) return null;
        let node = patParsed.ast;
        while (node.type === 'group' && !node.capture) node = node.body;
        const items = node.type === 'seq' ? node.items : [node];
        let out = '';
        for (let i = 0; i < items.length; i++) {
          if (items[i].type !== 'char') return null;
          out += String.fromCodePoint(items[i].cp);
        }
        return out.length > 0 ? out : null;
      };

      let tvStaticPrefix = (tv.strPattern && typeof tv.strPattern.prefix === 'string' && tv.strPattern.prefix)
        ? tv.strPattern.prefix
        : ((tv.formula && typeof tv.formula.expr === 'string') ? SMT.extractStaticPrefix(tv.formula.expr) : '');
      if (!tvStaticPrefix && tv.kind === D.V.ONE_OF && tv.typeName === 'string' &&
          Array.isArray(tv.values) && tv.values.length > 0 && tv.values.every(s => typeof s === 'string')) {
        let pre = tv.values[0];
        for (let i = 1; i < tv.values.length && pre.length > 0; i++) {
          const s = tv.values[i];
          let k = 0;
          const lim = Math.min(pre.length, s.length);
          while (k < lim && pre.charCodeAt(k) === s.charCodeAt(k)) k++;
          pre = pre.slice(0, k);
        }
        tvStaticPrefix = pre;
      }
      const regexLiteral = literalOfRegex();
      // Sound no-op short-circuit for anchored-prefix regexes on strings with a
      // known static prefix (e.g. `("https://api.example.com/" + q).replace(/^\/\//, proto + "//")`):
      // if the prefix already disagrees with `^LIT`, the pattern can never match.
      // Respect `/iu`/`/iv` Unicode case folding (e.g. `\u017f` 'ſ' -> 's', `\u212a` 'K' -> 'k').
      if (tvStaticPrefix && reOk && !patParsed.flags.m) {
        const alts = RX.topAlternatives(patParsed.ast, patParsed.flags);
        if (alts.length === 1 && alts[0].start && !alts[0].end) {
          const ci = patParsed.flags.i;
          const unicodeFold = ci && (patParsed.flags.u || patParsed.flags.v);
          const lang = RX.enumerateLanguage(alts[0].body, unicodeFold ? RX.REGEX_FINITE_LANGUAGE_LIMIT : 1, unicodeFold ? patParsed.flags : undefined);
          let provablyDisagrees = false;
          if (unicodeFold) {
            if (lang && lang.length > 0 && lang.every(lit => tvStaticPrefix.length >= lit.length && !tvStaticPrefix.startsWith(lit))) {
              provablyDisagrees = true;
            }
          } else {
            const anchoredLit = lang && lang.length === 1 ? lang[0] : null;
            if (anchoredLit && tvStaticPrefix.length >= anchoredLit.length) {
              const head = tvStaticPrefix.slice(0, anchoredLit.length);
              const asciiSafe = !ci || (/^[\x00-\x7f]*$/.test(head) && /^[\x00-\x7f]*$/.test(anchoredLit));
              if (asciiSafe) {
                const hCmp = ci ? head.toLowerCase() : head;
                const lCmp = ci ? anchoredLit.toLowerCase() : anchoredLit;
                if (hCmp !== lCmp) provablyDisagrees = true;
              }
            }
          }
          if (provablyDisagrees) {
            if (!replIsCallable && replArg) {
              const rc = await coerceStringArgForNoOp(ctx, state, instr, replArg, loc);
              state = rc.state;
              if (rc.threw) return { state, threw: true, thrownValue: rc.thrownValue };
            }
            return { state, value: tv };
          }
        }
      }
      // "Every occurrence is replaced": `replaceAll(string)` or a global,
      // NON-sticky regex. With `y` matching stops at the first position
      // where the pattern fails, so the remainder is left untouched.
      const isGlobalReplace = (m === 'replaceAll' && patIsString) ||
        (reOk && patParsed.flags.g && !patParsed.flags.y);
      const caseSensitive = !reOk || !patParsed.flags.i;
      const replIsCleanString = !!(replArg && replArg.kind === D.V.CONCRETE &&
        typeof replArg.value === 'string' &&
        (!replArg.labels || replArg.labels.size === 0));
      const preservedExactSan = (replIsCleanString && !patReTampered && tv.kind !== D.V.CONCRETE)
        ? preserveExactExclusionsOnReplace(tv.sanitizedFor, patIsString, reOk, patParsed, replArg.value)
        : null;

      if (isGlobalReplace && replArg && replArg.kind !== D.V.BOTTOM) {
        const literalNeedle = (m === 'replaceAll' && patIsString) ? patArg.value : regexLiteral;
        const replNoDollar = replIsCleanString && replArg.value.indexOf('$') === -1;

        // Branch A: global single literal (`s.replace(/</g, "&lt;")` or `s.replaceAll("<", "&lt;")`).
        if (literalNeedle !== null && literalNeedle.length > 0 &&
            (caseSensitive || literalNeedle.toLowerCase() === literalNeedle.toUpperCase()) &&
            replNoDollar) {
          const replStr = replArg.value;
          const labels = tv.labels || D.EMPTY_LABELS;
          const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
          let outVal = null;
          if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') {
            outVal = D.concrete(tv.value.split(literalNeedle).join(replStr), 'string', loc, labels);
            if (chainIds.length > 0) outVal = D.withAssumptionIds(outVal, chainIds);
          } else {
            outVal = D.opaque(chainIds, 'String', loc, labels);
            if (tv.strPattern && (tv.strPattern.prefix || tv.strPattern.suffix)) {
              const pre = tv.strPattern.prefix || '';
              const suf = tv.strPattern.suffix || '';
              let nextPre = '';
              let nextSuf = '';
              if (literalNeedle.length === 1) {
                nextPre = pre ? pre.split(literalNeedle).join(replStr) : '';
                nextSuf = suf ? suf.split(literalNeedle).join(replStr) : '';
              } else {
                // Multi-char needle: trim any trailing chars of `pre` that form a
                // non-empty proper prefix of `literalNeedle` (could straddle into tail).
                let safePreLen = pre.length;
                for (let k = Math.min(pre.length, literalNeedle.length - 1); k >= 1; k--) {
                  if (pre.endsWith(literalNeedle.slice(0, k))) {
                    safePreLen = pre.length - k;
                    break;
                  }
                }
                if (safePreLen > 0) nextPre = pre.slice(0, safePreLen).split(literalNeedle).join(replStr);
                let safeSufStart = 0;
                for (let k = Math.min(suf.length, literalNeedle.length - 1); k >= 1; k--) {
                  if (suf.startsWith(literalNeedle.slice(literalNeedle.length - k))) {
                    safeSufStart = k;
                    break;
                  }
                }
                if (safeSufStart < suf.length) nextSuf = suf.slice(safeSufStart).split(literalNeedle).join(replStr);
              }
              if (nextPre || nextSuf) {
                outVal = Object.freeze(Object.assign({}, outVal, {
                  strPattern: Object.freeze({ prefix: nextPre, suffix: nextSuf }),
                }));
              }
            }
            const recvF = formulaForValue(ctx, tv, loc);
            if (recvF && recvF.expr && recvF.stringResult) {
              const repF = SMT.mkReplaceAll(recvF, SMT.mkConst(literalNeedle), SMT.mkConst(replStr));
              if (repF && !repF.incompatible) outVal = D.withFormula(outVal, repF);
            }
          }
          let outFacts = labels.size > 0
            ? TF.replaceFacts(tvFacts, literalNeedle.length === 1 ? literalNeedle : null, [replStr], true)
            : null;
          if (preservedExactSan) outFacts = TF.unionFacts(outFacts, preservedExactSan);
          if (outFacts) outVal = D.withSanitizedFor(outVal, outFacts);
          return { state, value: outVal };
        }

        // Branch B: global single-character class (`s.replace(/[<>&"']/g, c => map[c])`,
        // `s.replace(/[\r\n]/g, '')`). A callback replacement is invoked once per
        // class character with the arguments the runtime passes — the matched
        // character, an UNKNOWN offset and the subject — so a callback whose
        // result depends on the offset is not mistaken for an escaper.
        // (`singleCharSetOf` already closes the class under the `i` flag.)
        const classInfo = (reOk && literalNeedle === null) ? singleCharSetOf(patParsed) : null;
        const classStr = classInfo ? classInfo.chars : null;
        const classIsEscaperLike = classStr !== null &&
          TF.CHAR_TOKENS.some(c => classStr.indexOf(c) !== -1);
        if (classStr !== null && classStr.length > 0 &&
            (replNoDollar || (replArg.kind === D.V.CLOSURE && classIsEscaperLike))) {
          const replByChar = new Map();          // char -> string[] of possible replacements
          let allKnown = true;
          let postCbState = state;
          if (replNoDollar) {
            for (const ch of classStr) replByChar.set(ch, [replArg.value]);
          } else {
            const replFn = replArg.functionId
              ? getFunctionById(ctx.module, replArg.functionId)
              : null;
            const replEff = replFn ? effectSummaryOf(ctx, replFn) : null;
            if (replEff && (replEff.writesGlobalHeap || replEff.writesClosureSlots)) {
              // Statically known to mutate globals or captured closure slots:
              // fast-reject without pretending it is a pure per-char escaper.
              allKnown = false;
            } else {
              const baseRegs = D.overlayFlatten(state.regs);
              const baseHeap = D.overlayFlatten(state.heap);
              const callbackMutated = (afterState, preEp) => {
                if (epochsChanged(preEp, snapshotEpochs(ctx))) return true;
                if (state.regs !== afterState.regs) {
                  for (const [k, bv] of baseRegs) {
                    if (D.overlayGet(afterState.regs, k) !== bv) return true;
                  }
                }
                if (state.heap !== afterState.heap) {
                  for (const [k, bc] of baseHeap) {
                    if (D.overlayGet(afterState.heap, k) !== bc) return true;
                  }
                  const aHeap = D.overlayFlatten(afterState.heap);
                  for (const [k] of aHeap) {
                    if (!baseHeap.has(k) && (k.startsWith('dom:') || k.startsWith('env:'))) return true;
                  }
                }
                return false;
              };
              let curState = state;
              for (const ch of classStr) {
                const preEp = snapshotEpochs(ctx);
                const chVal = D.concrete(ch, 'string', loc);
                const cbArgs = [chVal];
                for (let gi = 0; gi < classInfo.captureCount; gi++) cbArgs.push(chVal);
                cbArgs.push(D.interval(0, Infinity, loc, undefined, true), tv);
                if (classInfo.namedGroups.length > 0) {
                  const gId = siteObjId(ctx, curState, instr, 'rg:' + ch.codePointAt(0));
                  const gFields = Object.create(null);
                  for (let ni = 0; ni < classInfo.namedGroups.length; ni++) {
                    gFields[classInfo.namedGroups[ni]] = chVal;
                  }
                  curState = writeHeapCell(curState, gId, Object.freeze({
                    kind: 'object',
                    fields: Object.freeze(gFields),
                    proto: null,
                    typeName: null,
                    origin: null,
                  }));
                  cbArgs.push(D.objectRef(gId, null, loc));
                }
                const r = await invokeCalleeValue(
                  ctx, curState, instr, replArg, D.concrete(undefined, undefined, loc),
                  cbArgs, loc
                );
                curState = r.state;
                if (callbackMutated(curState, preEp)) {
                  // Stateful callback (e.g. counter/flag toggling after the
                  // first match): cannot be certified as a pure per-character
                  // escaper; fall through to the conservative callback path.
                  allKnown = false;
                  break;
                }
                const rv = r.value;
                const variants = (rv && rv.kind !== D.V.BOTTOM && !(rv.labels && rv.labels.size > 0))
                  ? D.disjunctVariants(rv) : [];
                const texts = [];
                for (const v of variants) {
                  if (v && v.kind === D.V.CONCRETE && typeof v.value === 'string') texts.push(v.value);
                  else if (v && v.kind === D.V.ONE_OF && Array.isArray(v.values) && v.values.every(x => typeof x === 'string')) {
                    for (const x of v.values) texts.push(x);
                  } else { texts.length = 0; break; }
                }
                if (variants.length === 0 || texts.length === 0) {
                  allKnown = false;
                  break;
                }
                replByChar.set(ch, texts);
              }
              postCbState = curState;
            }
          }
          if (allKnown) {
            state = postCbState;
            const labels = tv.labels || D.EMPTY_LABELS;
            const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
            let single = true;
            const allRepls = [];
            for (const texts of replByChar.values()) {
              if (texts.length !== 1 || !texts.every(t => t === texts[0])) single = false;
              for (const t of texts) if (allRepls.indexOf(t) === -1) allRepls.push(t);
            }
            const mapSingleCharClass = (s) => {
              let res = '';
              if (patParsed.flags.u || patParsed.flags.v) {
                for (const ch of s) res += replByChar.has(ch) ? replByChar.get(ch)[0] : ch;
              } else {
                for (let ci = 0; ci < s.length; ci++) {
                  const ch = s[ci];
                  res += replByChar.has(ch) ? replByChar.get(ch)[0] : ch;
                }
              }
              return res;
            };
            let outVal = null;
            if (single && tv.kind === D.V.CONCRETE && typeof tv.value === 'string') {
              outVal = D.concrete(mapSingleCharClass(tv.value), 'string', loc, labels);
              if (chainIds.length > 0) outVal = D.withAssumptionIds(outVal, chainIds);
            } else if (single && tv.kind === D.V.ONE_OF && tv.typeName === 'string' &&
                Array.isArray(tv.values) && tv.values.length > 0 && tv.values.every(s => typeof s === 'string')) {
              const mappedVals = tv.values.map(s => {
                let cv = D.concrete(mapSingleCharClass(s), 'string', loc, labels);
                if (chainIds.length > 0) cv = D.withAssumptionIds(cv, chainIds);
                return cv;
              });
              outVal = D.joinMany(mappedVals, ctx.typeDB);
            } else {
              outVal = D.opaque(chainIds, 'String', loc, labels);
              if (single && tv.strPattern && (tv.strPattern.prefix || tv.strPattern.suffix)) {
                const nextPre = tv.strPattern.prefix ? mapSingleCharClass(tv.strPattern.prefix) : '';
                const nextSuf = tv.strPattern.suffix ? mapSingleCharClass(tv.strPattern.suffix) : '';
                if (nextPre || nextSuf) {
                  outVal = Object.freeze(Object.assign({}, outVal, {
                    strPattern: Object.freeze({ prefix: nextPre, suffix: nextSuf }),
                  }));
                }
              }
              // Attach an exact sequential `str.replace_all` chain when all class
              // chars have one concrete replacement forming a DAG (e.g. `&` before
              // `< > " '` so entity ampersands are never double-escaped).
              if (single) {
                const recvF = formulaForValue(ctx, tv, loc);
                if (recvF && recvF.expr && recvF.stringResult) {
                  const chars = Array.from(classStr);
                  const inDeg = new Map();
                  const adj = new Map();
                  for (const c of chars) { inDeg.set(c, 0); adj.set(c, []); }
                  for (const b of chars) {
                    const rb = replByChar.get(b)[0];
                    for (const a of chars) {
                      if (a !== b && rb.indexOf(a) !== -1) {
                        adj.get(a).push(b);
                        inDeg.set(b, inDeg.get(b) + 1);
                      }
                    }
                  }
                  const queue = [];
                  for (const c of chars) if (inDeg.get(c) === 0) queue.push(c);
                  const topo = [];
                  for (let qi = 0; qi < queue.length; qi++) {
                    const u = queue[qi];
                    topo.push(u);
                    for (const v of adj.get(u)) {
                      const nd = inDeg.get(v) - 1;
                      inDeg.set(v, nd);
                      if (nd === 0) queue.push(v);
                    }
                  }
                  if (topo.length === chars.length) {
                    let curF = recvF;
                    for (const ch of topo) {
                      const nextF = SMT.mkReplaceAll(curF, SMT.mkConst(ch), SMT.mkConst(replByChar.get(ch)[0]));
                      if (!nextF || nextF.incompatible) { curF = null; break; }
                      curF = nextF;
                    }
                    if (curF) outVal = D.withFormula(outVal, curF);
                  }
                }
              }
            }
            let outFacts = labels.size > 0
              ? TF.replaceFacts(tvFacts, classStr, allRepls, true)
              : null;
            if (preservedExactSan && replNoDollar) outFacts = TF.unionFacts(outFacts, preservedExactSan);
            if (outFacts) outVal = D.withSanitizedFor(outVal, outFacts);
            return { state, value: outVal };
          }
        }
      }

      // A clean replacement string with `$` patterns (`$&`, `$1`, `$\``, …):
      // what gets inserted is the template's literal text plus pieces of the
      // SUBJECT itself, so the subject's content facts survive as far as the
      // template's own characters allow; nothing is known to be removed.
      if (replIsCleanString && replArg.value.indexOf('$') !== -1 && (tvTainted || preservedExactSan) &&
          tv.kind !== D.V.CONCRETE && (patIsString || reOk)) {
        let outFacts = tvTainted ? TF.replaceFacts(tvFacts, null, [replArg.value], false) : null;
        if (preservedExactSan) outFacts = TF.unionFacts(outFacts, preservedExactSan);
        const outVal = D.withSanitizedFor(
          D.opaque(tv.assumptionIds ? tv.assumptionIds.slice() : [], 'String', loc, tv.labels),
          outFacts
        );
        return { state, value: outVal };
      }

      // Fallback when replacement argument is a callback function (`str.replace(pat, fn)` /
      // `str.replaceAll(pat, fn)`): invoke `fn` synchronously with the exact ECMA-262
      // argument list `(match, p1, ..., pN, offset, string[, groups])` so sinks,
      // outer-variable mutations, positional captures, and named `groups` objects
      // all propagate cleanly.
      if (replArg && replArg.kind !== D.V.BOTTOM && isCallableValue(ctx, replArg)) {
        const subMatchFacts = tvTainted ? TF.propagate('substring', tvFacts) : null;
        const patMatchFacts = (reOk && patParsed && patParsed.ast && tvTainted)
          ? TF.factsFromRegexNode(patParsed.ast, patParsed.flags)
          : null;
        const matchArg = D.withSanitizedFor(
          D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels),
          TF.unionFacts(patMatchFacts, subMatchFacts)
        );
        const capBaseArg = D.withSanitizedFor(
          D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels),
          subMatchFacts
        );
        const offsetArg = D.interval(0, Infinity, loc, undefined, true);
        const undefArg = D.concrete(undefined, undefined, loc);
        let cbArgs;
        if (reOk && patParsed && patParsed.ast) {
          const grpNodes = RX.captureGroups(patParsed.ast);
          const optGroups = optionalCaptureGroupIndices(patParsed.ast);
          const capCount = patParsed.groupCount || 0;
          cbArgs = [matchArg];
          const namedFields = Object.create(null);
          let hasNamed = false;
          for (let gi = 1; gi <= capCount; gi++) {
            const gNode = grpNodes[gi];
            let capVal = capBaseArg;
            if (gNode && gNode.body && tvTainted) {
              const gFacts = TF.unionFacts(
                TF.factsFromRegexNode(gNode.body, patParsed.flags) || null,
                TF.propagate('substring', tvFacts)
              );
              if (gFacts) {
                capVal = D.withSanitizedFor(
                  D.opaque(tv.assumptionIds || [], 'String', loc, tv.labels),
                  gFacts
                );
              }
            }
            if (optGroups.has(gi)) capVal = D.join(capVal, undefArg);
            cbArgs.push(capVal);
            if (gNode && gNode.name) {
              namedFields[gNode.name] = capVal;
              hasNamed = true;
            }
          }
          cbArgs.push(offsetArg, tv);
          if (hasNamed) {
            const grpId = siteObjId(ctx, state, instr, 'rcg');
            state = writeHeapCell(state, grpId, Object.freeze({
              kind: 'Object',
              fields: Object.freeze(namedFields),
              proto: null,
              typeName: null,
              origin: loc,
            }));
            cbArgs.push(D.objectRef(grpId, null, loc));
          }
        } else if (patIsString) {
          cbArgs = [matchArg, offsetArg, tv];
        } else {
          // Unknown/dynamic RegExp may have 0 or more capture groups (and named groups).
          const p1 = D.join(D.join(matchArg, offsetArg), undefArg);
          const p2 = D.join(D.join(matchArg, offsetArg), D.join(tv, undefArg));
          const p3 = D.join(D.join(offsetArg, tv), D.opaque([], 'Object', loc));
          cbArgs = [matchArg, p1, p2, p3];
        }
        const mayRepeat = isGlobalReplace || hasHeapRePat || (!patIsString && !reOk);
        let curState = state;
        let rvAcc = null;
        if (mayRepeat) {
          let iter = 0;
          while (true) {
            if (ctx.budget && checkBudget(ctx.budget, null, null, false)) {
              if (!rvAcc) rvAcc = D.top(loc);
              break;
            }
            const r = await invokeCalleeValue(
              ctx, curState, instr, replArg, D.concrete(undefined, undefined, loc),
              cbArgs, loc
            );
            const nextRv = rvAcc
              ? (iter === 0 ? D.join(rvAcc, r.value, ctx.typeDB) : D.widen(rvAcc, r.value, ctx.typeDB))
              : r.value;
            const nextState = iter === 0
              ? D.joinStates(curState, r.state, ctx.typeDB)
              : D.widenStates(curState, r.state, { typeDB: ctx.typeDB });
            const rvConv = rvAcc !== null && D.leq(nextRv, rvAcc, ctx.typeDB);
            const stConv = D.stateLeq(nextState, curState, ctx.typeDB);
            rvAcc = nextRv;
            curState = nextState;
            if (rvConv && stConv) break;
            iter++;
          }
        } else {
          const r = await invokeCalleeValue(
            ctx, curState, instr, replArg, D.concrete(undefined, undefined, loc),
            cbArgs, loc
          );
          // ECMA-262 §22.2.5.8: a non-global `str.replace(pat, fn)` on a
          // non-concrete subject may match 0 times (leaving `curState`
          // untouched) or 1 time (`r.state`), so join both paths soundly.
          curState = D.joinStates(curState, r.state, ctx.typeDB);
          rvAcc = r.value;
        }
        state = curState;
        let rv = rvAcc;
        if (rv && (rv.kind === D.V.OBJECT || rv.kind === D.V.DISJUNCT)) {
          const cr = await coerceObjectToPrimitive(ctx, state, instr, rv, 'string', loc);
          state = cr.state;
          if (cr.threw || D.isDefiniteThrow(state)) {
            return { state, threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
          }
          if (cr.value && cr.value.kind !== D.V.BOTTOM) rv = cr.value;
        } else if (isSymbolValue(rv)) {
          return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
        }
        let outLabels = tv.labels || D.EMPTY_LABELS;
        const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        const reachedRv = collectReachableHeapTaint(state, rv ? [rv, rvAcc] : (rvAcc ? [rvAcc] : []));
        if (reachedRv.labels && reachedRv.labels.size > 0) outLabels = mergeLabelSets(outLabels, reachedRv.labels);
        for (const id of reachedRv.chainIds) if (outChain.indexOf(id) < 0) outChain.push(id);
        let outVal = D.opaque(outChain, 'String', loc, outLabels);
        if (outLabels.size > 0 && tvTainted && rv) {
          let removedChars = null;
          if (isGlobalReplace && reOk && patParsed && patParsed.ast) {
            const atomCs = RX.globalRemovedCharSet(patParsed.ast, patParsed.flags);
            if (atomCs !== null) {
              let chars = '';
              for (let ci = 0; ci < TF.CHAR_TOKENS.length; ci++) {
                const ch = TF.CHAR_TOKENS[ci];
                if (RX.csHas(atomCs, ch.charCodeAt(0))) chars += ch;
              }
              if (chars.length > 0) removedChars = chars;
            }
          }
          const cbFacts = TF.replaceCallbackFacts(ctx.typeDB, tvFacts, rv, removedChars, isGlobalReplace);
          if (cbFacts) outVal = D.withSanitizedFor(outVal, cbFacts);
        }
        return { state, value: outVal };
      }

      // Exact prefix/suffix preservation when replacing in a concrete string
      // with a concrete non-global RegExp and an Opaque replacement carrying
      // `strPattern` (per ECMA-262 GetSubstitution: segments without `$` in
      // `prefix`/`suffix` are emitted verbatim around the match span).
      if (tv && tv.kind === D.V.CONCRETE && typeof tv.value === 'string' &&
          reOk && !patParsed.flags.g && !patParsed.flags.y && !patReTampered &&
          replArg && replArg.kind === D.V.OPAQUE && replArg.strPattern &&
          !replIsCallable) {
        const reObj = nativeRegexFor(ctx, patReValue, tv.value, loc);
        if (reObj) {
          const match = reObj.exec(tv.value);
          reObj.lastIndex = 0;
          if (!match) return { state, value: tv };
          const before = tv.value.slice(0, match.index);
          const after = tv.value.slice(match.index + match[0].length);
          const rp = replArg.strPattern.prefix || '';
          const rs = replArg.strPattern.suffix || '';
          const pre = rp.indexOf('$') === -1 ? (before + rp) : before;
          const hasNamedGroups = RX.captureGroups(patParsed.ast).some(g => g && g.name);
          // Guard against dynamic middle ending in `$` (`$`+`&`/`0-9`/`<`) OR
          // ending in `$<` combining with `foo>` in `rs` when named groups exist.
          const rsSafe = rs.indexOf('$') === -1 &&
            (rs.length === 0 || !/^[&`'$<0-9]/.test(rs)) &&
            !(hasNamedGroups && rs.indexOf('>') !== -1);
          const suf = rsSafe ? (rs + after) : after;
          const outLbls = mergeLabelSets(tv.labels, replArg.labels);
          const outChain = (tv.assumptionIds || []).concat(replArg.assumptionIds || []);
          let outVal = Object.freeze(Object.assign({},
            D.opaque(outChain, 'String', loc, outLbls),
            (pre || suf) ? { strPattern: Object.freeze({ prefix: pre, suffix: suf }) } : {}
          ));
          // The result is `before + replacement + after` ONLY when `replArg`
          // is provably free of `$` substitution sequences (`$&`, `` $` ``,
          // `$'`, `$1`), which can splice template markup out of context.
          const replFacts = TF.factsOfValue(replArg);
          const replDollarFree = !!(replFacts && replFacts.has(TF.T_NUM));
          if (replDollarFree && outLbls.size > 0 && !(tv.labels && tv.labels.size > 0)) {
            outVal = D.withSanitizedFor(outVal, TF.concatAllFacts(ctx.typeDB, [
              D.concrete(before, 'string', loc), replArg, D.concrete(after, 'string', loc),
            ], null));
          }
          return { state, value: outVal };
        }
      }

      // Compute guaranteed removed characters for global non-sticky regex
      // replacements with a clean `$`-free string replacement (e.g.
      // `s.replace(/[<>&"']|[\x80-\uFFFF]/g, '')` or `s.replace(/<+/g, '')`).
      let globalCleanRemoved = null;
      if (isGlobalReplace && replIsCleanString && replArg.value.indexOf('$') === -1 &&
          reOk && patParsed && patParsed.ast && !patReTampered && tvTainted && tv.kind !== D.V.CONCRETE) {
        const atomCs = RX.globalRemovedCharSet(patParsed.ast, patParsed.flags);
        if (atomCs !== null) {
          let chars = '';
          for (let ci = 0; ci < TF.CHAR_TOKENS.length; ci++) {
            const ch = TF.CHAR_TOKENS[ci];
            if (RX.csHas(atomCs, ch.charCodeAt(0))) chars += ch;
          }
          if (chars.length > 0) globalCleanRemoved = chars;
        }
      }

      // Sound prefix preservation for regex/string replace when the pattern's
      // mandatory leading literal character cannot appear anywhere inside
      // `tvStaticPrefix` (e.g. stripping `#.*$` from `"https://api.example.com/..." + q`):
      // any match must begin at or after `tvStaticPrefix.length`, so the static
      // prefix is invariant. Uses `RX.atomSet` so `/i`, `/iu`, `/iv` Unicode case
      // folding (`\u017f` 'ſ', `\u212a` 'K') is exact.
      if (tvStaticPrefix && reOk && !replIsCallable) {
        let firstSet = null;
        if (patParsed.ast.type !== 'alt') {
          const items = patParsed.ast.type === 'seq' ? patParsed.ast.items : [patParsed.ast];
          if (items.length > 0 && items[0].type === 'char') {
            firstSet = RX.atomSet(items[0], patParsed.flags);
          }
        }
        if (firstSet !== null) {
          let prefixCanMatch = false;
          if (patParsed.flags.u || patParsed.flags.v) {
            for (const ch of tvStaticPrefix) {
              if (RX.csHas(firstSet, ch.codePointAt(0))) { prefixCanMatch = true; break; }
            }
          } else {
            for (let pi = 0; pi < tvStaticPrefix.length; pi++) {
              if (RX.csHas(firstSet, tvStaticPrefix.charCodeAt(pi))) { prefixCanMatch = true; break; }
            }
          }
          if (!prefixCanMatch) {
            const outLbls = mergeLabelSets(tv.labels, replArg && replArg.labels);
            const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
            if (replArg && replArg.assumptionIds) {
              for (const id of replArg.assumptionIds) outChain.push(id);
            }
            let outVal = Object.freeze(Object.assign({},
              D.opaque(outChain, 'String', loc, outLbls),
              { strPattern: Object.freeze({ prefix: tvStaticPrefix, suffix: '' }) }
            ));
            let outFacts = (outLbls.size > 0 && replIsCleanString)
              ? TF.replaceFacts(tvFacts, globalCleanRemoved, [replArg.value], !!globalCleanRemoved)
              : null;
            if (preservedExactSan) outFacts = TF.unionFacts(outFacts, preservedExactSan);
            if (outFacts) outVal = D.withSanitizedFor(outVal, outFacts);
            return { state, value: outVal };
          }
        }
      }
      if (tv && tv.freshExpando && !replIsCallable && reOk && patParsed && patParsed.ast &&
          replArg && replArg.kind === D.V.CONCRETE && typeof replArg.value === 'string' &&
          !(replArg.labels && replArg.labels.size > 0)) {
        const atomCs = RX.atomSet(patParsed.ast, patParsed.flags);
        if (atomCs !== null) {
          let matchesDigit = false;
          for (let cp = 48; cp <= 57; cp++) {
            if (RX.csHas(atomCs, cp)) { matchesDigit = true; break; }
          }
          if (!matchesDigit) {
            const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
            if (replArg.assumptionIds) for (const id of replArg.assumptionIds) outChain.push(id);
            const base = D.opaque(outChain, 'String', loc, tv.labels);
            return { state, value: Object.freeze(Object.assign({}, base, { freshExpando: true })) };
          }
        }
      }
      if (preservedExactSan || globalCleanRemoved) {
        const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        if (replArg && replArg.assumptionIds) for (const id of replArg.assumptionIds) outChain.push(id);
        let outFacts = globalCleanRemoved
          ? TF.replaceFacts(tvFacts, globalCleanRemoved, [replArg.value], true)
          : null;
        if (preservedExactSan) outFacts = TF.unionFacts(outFacts, preservedExactSan);
        return {
          state,
          value: D.withSanitizedFor(D.opaque(outChain, 'String', loc, tv.labels || D.EMPTY_LABELS), outFacts),
        };
      }
      if (hasHeapRePat) {
        let outLabels = tv.labels || D.EMPTY_LABELS;
        const outChain = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        if (replArg && replArg.labels && replArg.labels.size > 0) outLabels = mergeLabelSets(outLabels, replArg.labels);
        if (replArg && replArg.assumptionIds) for (const id of replArg.assumptionIds) outChain.push(id);
        return { state, value: D.opaque(outChain, 'String', loc, outLabels) };
      }
    }

    // --- 9c. RegExp.prototype.test(str): concrete eval + sound SMT string-theory predicates ---
    if (m === 'test' && regexValueOf(tv)) {
      const parsed = RX.parseValue(tv.value);
      const strArg = unwrapPromiseValue(effectiveArgs[0]);
      if (parsed && parsed.ok && RX.isStateful(parsed.flags)) {
        if (!ctx._mutatedLastIndexRegexes) ctx._mutatedLastIndexRegexes = new Set();
        ctx._mutatedLastIndexRegexes.add(tv.value);
      }
      // The program replaced `test` (on this regex or on the prototype;
      // recorded by the worklist): the builtin's meaning does not apply.
      if ((ctx._tamperedMethodNames && ctx._tamperedMethodNames.has('test')) ||
          (ctx._tamperedReceivers && ctx._tamperedReceivers.has(tv.value))) {
        return { state, value: D.opaque((strArg && strArg.assumptionIds) || [], 'Boolean', loc) };
      }
      // Stateless regex over Concrete, OneOf, Opaque(strPattern), or Disjunct of them (ReDoS-gated).
      if (strArg && parsed && parsed.ok && !RX.isStateful(parsed.flags)) {
        const variants = D.disjunctVariants(strArg);
        if (variants.length > 0) {
          const outBools = [];
          let allDecided = true;
          for (let vi = 0; vi < variants.length; vi++) {
            const v = variants[vi];
            if (!v || v.kind === D.V.BOTTOM) continue;
            if (v.kind === D.V.CONCRETE && typeof v.value === 'string') {
              const reObj = nativeRegexFor(ctx, tv.value, v.value, loc);
              if (!reObj) { allDecided = false; break; }
              const res = reObj.test(v.value);
              reObj.lastIndex = 0;
              let bv = D.concrete(res, 'boolean', loc, v.labels);
              if (v.assumptionIds && v.assumptionIds.length > 0) bv = D.withAssumptionIds(bv, v.assumptionIds);
              outBools.push(bv);
            } else if (v.kind === D.V.ONE_OF && v.typeName === 'string' &&
                Array.isArray(v.values) && v.values.length > 0) {
              for (let oi = 0; oi < v.values.length; oi++) {
                const sv = v.values[oi];
                if (typeof sv !== 'string') { allDecided = false; break; }
                const reObj = nativeRegexFor(ctx, tv.value, sv, loc);
                if (!reObj) { allDecided = false; break; }
                const res = reObj.test(sv);
                reObj.lastIndex = 0;
                let bv = D.concrete(res, 'boolean', loc, v.labels);
                if (v.assumptionIds && v.assumptionIds.length > 0) bv = D.withAssumptionIds(bv, v.assumptionIds);
                outBools.push(bv);
              }
              if (!allDecided) break;
            } else if (v.kind === D.V.OPAQUE && v.strPattern &&
                typeof v.strPattern.prefix === 'string' && v.strPattern.prefix.length > 0 &&
                !parsed.flags.m) {
              if (RX.prefixTestRefuted(parsed, v.strPattern.prefix)) {
                let fv = D.concrete(false, 'boolean', loc, v.labels);
                if (v.assumptionIds && v.assumptionIds.length > 0) fv = D.withAssumptionIds(fv, v.assumptionIds);
                outBools.push(fv);
              } else if (RX.isSuffixInsensitive(parsed.ast)) {
                const reObj = nativeRegexFor(ctx, tv.value, v.strPattern.prefix, loc);
                if (reObj) {
                  const res = reObj.test(v.strPattern.prefix);
                  reObj.lastIndex = 0;
                  if (res) {
                    let tvBool = D.concrete(true, 'boolean', loc, v.labels);
                    if (v.assumptionIds && v.assumptionIds.length > 0) tvBool = D.withAssumptionIds(tvBool, v.assumptionIds);
                    outBools.push(tvBool);
                  } else {
                    allDecided = false; break;
                  }
                } else {
                  allDecided = false; break;
                }
              } else {
                allDecided = false; break;
              }
            } else {
              allDecided = false;
              break;
            }
          }
          if (allDecided && outBools.length > 0) {
            let joined = D.joinMany(outBools, ctx.typeDB);
            if (strArg.assumptionIds && strArg.assumptionIds.length > 0) {
              joined = D.withAssumptionIds(joined, strArg.assumptionIds);
            }
            return { state, value: joined };
          }
        }
      }
      const strF = strArg ? formulaForValue(ctx, strArg, loc) : null;
      if (parsed && parsed.ok && strF && strF.stringResult) {
        const predF = regexTestPredicate(parsed, strF);
        if (predF && !predF.incompatible) {
          return {
            state,
            value: D.withFormula(D.opaque(strArg.assumptionIds || [], 'Boolean', loc), predF),
          };
        }
        // A finite language too large to expand: the branch carries no
        // formula (kept feasible both ways), and that is recorded.
        if (!RX.isStateful(parsed.flags) && !parsed.flags.m && ctx.assumptions) {
          const lb = RX.finiteLanguageBound(RX.guardSummary(parsed).body);
          if (Number.isFinite(lb) && lb > RX.REGEX_FINITE_LANGUAGE_LIMIT) {
            ctx.assumptions.raise(
              REASONS.UNSOLVABLE_MATH,
              'regex test over a finite language of ' + lb + ' strings not expanded into a path formula: exceeds ' +
                'REGEX_FINITE_LANGUAGE_LIMIT (' + RX.REGEX_FINITE_LANGUAGE_LIMIT + ')',
              loc
            );
          }
        }
      }
      return { state, value: D.opaque((strArg && strArg.assumptionIds) || [], 'Boolean', loc) };
    }
    if (m === 'test' && collectRegExpHeapCells(state, tv)) {
      const strArg = unwrapPromiseValue(effectiveArgs[0]);
      state = updateRegExpCellLastIndex(ctx, state, tv, 'test', weak, loc);
      return { state, value: D.opaque((strArg && strArg.assumptionIds) || [], 'Boolean', loc) };
    }

    // --- 9d. String.raw(template, ...substitutions) tagged template builtin ---
    if (TDB.builtinNameOf(ctx.typeDB, tv) === 'String' && m === 'raw') {
      const tplArg = unwrapPromiseValue(effectiveArgs[0]);
      if (tplArg && tplArg.kind === D.V.OBJECT && tplArg.objId) {
        const tplCell = D.overlayGet(state.heap, tplArg.objId);
        let rawCell = tplCell;
        if (tplCell && tplCell.fields && tplCell.fields.raw &&
            tplCell.fields.raw.kind === D.V.OBJECT && tplCell.fields.raw.objId) {
          rawCell = D.overlayGet(state.heap, tplCell.fields.raw.objId) || tplCell;
        }
        if (rawCell && rawCell.fields) {
          const info = inspectArrayCell(rawCell);
          if (info.exactLen !== null && info.numKeys.length === info.exactLen) {
            const seq = [];
            for (let i = 0; i < info.exactLen; i++) {
              const rawPart = info.fields[String(i)] !== undefined
                ? info.fields[String(i)]
                : D.concrete(undefined, undefined, loc);
              seq.push(rawPart);
              if (i + 1 < info.exactLen && i + 1 < effectiveArgs.length) {
                const subPart = unwrapPromiseValue(effectiveArgs[i + 1]);
                seq.push(subPart !== undefined ? subPart : D.concrete(undefined, undefined, loc));
              }
            }
            const coercedSeq = [];
            let labels = D.EMPTY_LABELS;
            const chainIds = [];
            let allConcrete = true;
            const concreteParts = [];
            let curF = null;
            let allFormulas = true;
            for (let si = 0; si < seq.length; si++) {
              let item = seq[si];
              if (item && (item.kind === D.V.OBJECT || item.kind === D.V.DISJUNCT)) {
                const cr = await coerceObjectToPrimitive(ctx, state, instr, item, 'string', loc);
                state = cr.state;
                if (cr.threw || D.isDefiniteThrow(state)) {
                  return { state, threw: true, thrownValue: D.pendingThrown(state) || D.opaque([], 'TypeError', loc) };
                }
                const origReached = collectReachableHeapTaint(state, [item]);
                if (origReached.labels && origReached.labels.size > 0) labels = mergeLabelSets(labels, origReached.labels);
                for (const id of origReached.chainIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
                if (cr.value && cr.value.kind !== D.V.BOTTOM) item = cr.value;
              }
              const itemReached = collectReachableHeapTaint(state, item ? [item] : []);
              if (itemReached.labels && itemReached.labels.size > 0) labels = mergeLabelSets(labels, itemReached.labels);
              for (const id of itemReached.chainIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
              const cs = concreteToString(item);
              if (cs) {
                if (cs.threw) return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
                concreteParts.push(cs.str);
                const strItem = D.concrete(cs.str, 'string', loc, item.labels);
                coercedSeq.push(item.sanitizedFor ? D.withSanitizedFor(strItem, item.sanitizedFor) : strItem);
                if (allFormulas) {
                  const sf = SMT.mkConst(cs.str);
                  curF = curF ? SMT.mkConcat(curF, sf) : sf;
                }
              } else {
                allConcrete = false;
                coercedSeq.push(item);
                const ef = extractValueFormula(item);
                if (ef && ef.stringResult) {
                  curF = curF ? SMT.mkConcat(curF, ef) : ef;
                } else {
                  allFormulas = false;
                }
              }
            }
            // The result is the concatenation of the raw chunks and the
            // substitutions: its sanitizer facts come from the one
            // string-building path.
            const rawFacts = allConcrete && labels.size === 0
              ? null
              : TF.concatAllFacts(ctx.typeDB, coercedSeq, null);
            if (allConcrete) {
              let out = D.concrete(concreteParts.join(''), 'string', loc, labels);
              if (chainIds.length > 0) out = D.withAssumptionIds(out, chainIds);
              return { state, value: out };
            }
            let out = D.opaque(chainIds, 'String', loc, labels);
            if (allFormulas && curF) out = D.withFormula(out, curF);
            if (rawFacts) out = D.withSanitizedFor(out, rawFacts);
            return { state, value: out };
          }
        }
      }
    }

    // --- 10. RegExp.prototype.exec / String.prototype.match / matchAll:
    //     (a) Exact cookie-name extraction from `document.cookie`,
    //     (b) Concrete folding for constant string + RegExp (with .index/.input/.indices),
    //     (c) Symbolic capture-group virtual decoder (`__re_<id>`) with sound
    //         character-class sanitization and named `.groups` support. ---
    const regexInfoOf = (v) => {
      const rv = regexValueOf(v);
      if (!rv) return null;
      const src = RX.regexSourceOf(rv);
      return { pattern: src.pattern, flags: src.flags, value: rv };
    };

    const tvReInfo = m === 'exec' ? regexInfoOf(tv) : null;

    if (m === 'exec' && !tvReInfo && collectRegExpHeapCells(state, tv)) {
      const strArg = unwrapPromiseValue(effectiveArgs[0]);
      state = updateRegExpCellLastIndex(ctx, state, tv, 'exec', weak, loc);
      const strLabels = (strArg && strArg.labels) || D.EMPTY_LABELS;
      const chainIds = (strArg && strArg.assumptionIds) ? strArg.assumptionIds.slice() : [];
      let arrVal = D.opaque(chainIds, 'Array', loc, strLabels);
      if (strLabels.size > 0) arrVal = D.withSanitizedFor(arrVal, TF.propagate('substring', TF.factsOfValue(strArg)));
      return { state, value: D.disjunct([arrVal, D.concrete(null, 'null', loc)], loc) };
    }

    if (m === 'search' &&
        (tv.typeName === 'String' || (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
         (tv.kind === D.V.ONE_OF && tv.typeName === 'string'))) {
      const searchArg = effectiveArgs.length > 0 ? unwrapPromiseValue(effectiveArgs[0]) : D.concrete(undefined, undefined, loc);
      const mergedLabels = mergeLabelSets(tv.labels, searchArg && searchArg.labels);
      const chainIds = [];
      if (tv.assumptionIds) for (const id of tv.assumptionIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
      if (searchArg && searchArg.assumptionIds) for (const id of searchArg.assumptionIds) if (chainIds.indexOf(id) < 0) chainIds.push(id);
      let searchReVal = null;
      let searchReTampered = false;
      const reInfo = searchArg ? regexInfoOf(searchArg) : null;
      if (reInfo) {
        searchReVal = reInfo.value;
        searchReTampered = !!(ctx._tamperedReceivers && ctx._tamperedReceivers.has(reInfo.value));
      } else if (!searchArg || (searchArg.kind === D.V.CONCRETE && searchArg.value === undefined)) {
        // ECMA-262 §22.1.3.20 + §22.2.3.2.1: search(undefined) uses /(?:)/ which always matches at index 0.
        let zero = D.withFormula(D.concrete(0, 'number', loc, mergedLabels), SMT.mkConst(0));
        if (chainIds.length > 0) zero = D.withAssumptionIds(zero, chainIds);
        return { state, value: zero };
      } else if (searchArg.kind === D.V.CONCRETE &&
          (typeof searchArg.value === 'string' || typeof searchArg.value === 'number' ||
           typeof searchArg.value === 'boolean' || searchArg.value === null)) {
        searchReVal = { __regex: true, pattern: String(searchArg.value), flags: '' };
      }
      if (searchReVal && !searchReTampered) {
        if (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') {
          const reNative = nativeRegexFor(ctx, searchReVal, tv.value, loc);
          if (reNative) {
            const idx = tv.value.search(reNative);
            reNative.lastIndex = 0;
            let res = D.withFormula(D.concrete(idx, 'number', loc, mergedLabels), SMT.mkConst(idx));
            if (chainIds.length > 0) res = D.withAssumptionIds(res, chainIds);
            return { state, value: res };
          }
        } else if (tv.kind === D.V.ONE_OF && Array.isArray(tv.values) && tv.values.length > 0) {
          const outVals = [];
          let allFolded = true;
          for (let i = 0; i < tv.values.length; i++) {
            const sv = tv.values[i];
            if (typeof sv !== 'string') { allFolded = false; break; }
            const reNative = nativeRegexFor(ctx, searchReVal, sv, loc);
            if (!reNative) { allFolded = false; break; }
            const idx = sv.search(reNative);
            reNative.lastIndex = 0;
            let cv = D.withFormula(D.concrete(idx, 'number', loc, mergedLabels), SMT.mkConst(idx));
            if (chainIds.length > 0) cv = D.withAssumptionIds(cv, chainIds);
            outVals.push(cv);
          }
          if (allFolded && outVals.length > 0) {
            return { state, value: D.joinMany(outVals, ctx.typeDB) };
          }
        }
      }
      let intVal = D.interval(-1, Infinity, loc, mergedLabels, true);
      if (chainIds.length > 0) intVal = D.withAssumptionIds(intVal, chainIds);
      return { state, value: intVal };
    }

    const isMatchStringRecv = tv.typeName === 'String' ||
      (tv.kind === D.V.CONCRETE && typeof tv.value === 'string') ||
      (tv.kind === D.V.ONE_OF && tv.typeName === 'string' && Array.isArray(tv.values) && tv.values.length > 0);
    if ((m === 'match' || m === 'matchAll') && isMatchStringRecv) {
      const matchReArg = unwrapPromiseValue(effectiveArgs[0]);
      const heapMatchRes = matchReArg ? collectRegExpHeapCells(state, matchReArg) : null;
      if (heapMatchRes) {
        if (m === 'matchAll') {
          const allNonGlobal = heapMatchRes.every(e =>
            e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
            e.cell.fields.global.value === false
          );
          if (allNonGlobal) {
            return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
          }
          const anyNonGlobal = heapMatchRes.some(e =>
            !(e.cell.fields && e.cell.fields.global && e.cell.fields.global.kind === D.V.CONCRETE &&
              e.cell.fields.global.value === true)
          );
          if (anyNonGlobal) state = markMayThrow(state);
          const strLabels = tv.labels || D.EMPTY_LABELS;
          const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
          let fullVal = D.opaque(chainIds, 'String', loc, strLabels);
          if (strLabels.size > 0) fullVal = D.withSanitizedFor(fullVal, TF.propagate('substring', TF.factsOfValue(tv)));
          const arr = allocArrayFromValues(ctx, state, instr, 'hrm', [fullVal], null, loc);
          state = arr.state;
          state = writeHeapField(state, arr.ref.objId, 'index', D.interval(0, Infinity, loc, undefined, true));
          state = writeHeapField(state, arr.ref.objId, 'input', tv);
          return allocRegExpIterator(ctx, state, instr, 'hrma', [arr.ref], false, loc);
        }
        state = updateRegExpCellLastIndex(ctx, state, matchReArg, 'match', weak, loc);
        const strLabels = tv.labels || D.EMPTY_LABELS;
        const chainIds = tv.assumptionIds ? tv.assumptionIds.slice() : [];
        let arrVal = D.opaque(chainIds, 'Array', loc, strLabels);
        if (strLabels.size > 0) arrVal = D.withSanitizedFor(arrVal, TF.propagate('substring', TF.factsOfValue(tv)));
        return { state, value: D.disjunct([arrVal, D.concrete(null, 'null', loc)], loc) };
      }
    }

    if (((m === 'match' || m === 'matchAll') && isMatchStringRecv) ||
        (m === 'exec' && tvReInfo !== null)) {
      const strVal = (m === 'match' || m === 'matchAll') ? tv : unwrapPromiseValue(effectiveArgs[0]);
      const reInfo = (m === 'match' || m === 'matchAll') ? regexInfoOf(unwrapPromiseValue(effectiveArgs[0])) : tvReInfo;
      const rePattern = reInfo ? reInfo.pattern : null;
      const reFlags = reInfo ? reInfo.flags : '';
      const isMatchAll = m === 'matchAll';
      if (isMatchAll && reInfo && reFlags.indexOf('g') === -1) {
        return { state, threw: true, thrownValue: D.opaque([], 'TypeError', loc) };
      }
      if (m === 'exec' && tvReInfo !== null && (reFlags.indexOf('g') !== -1 || reFlags.indexOf('y') !== -1)) {
        if (!ctx._mutatedLastIndexRegexes) ctx._mutatedLastIndexRegexes = new Set();
        ctx._mutatedLastIndexRegexes.add(tv.value);
      }
      const reTampered = !!(reInfo && ctx._tamperedReceivers && ctx._tamperedReceivers.has(reInfo.value));
      const reLastIndexMutated = reTampered ||
        !!(reInfo && ctx._mutatedLastIndexRegexes && ctx._mutatedLastIndexRegexes.has(reInfo.value));
      // Host RegExp for concrete folding (ReDoS-gated); null when the
      // subject is not concrete or the pattern may not be run natively.
      const reNative = (reInfo && strVal && strVal.kind === D.V.CONCRETE && typeof strVal.value === 'string')
        ? nativeRegexFor(ctx, reInfo.value, strVal.value, loc)
        : null;
      // The regex may not be evaluated on this concrete subject (see
      // `nativeRegexFor`; the assumption is already raised): the match
      // result is unknown — an array, an iterator, or null.
      if (reInfo && !reNative && strVal && strVal.kind === D.V.CONCRETE && typeof strVal.value === 'string') {
        return { state, value: D.opaque(strVal.assumptionIds || [], null, loc, strVal.labels) };
      }
      // (a) Cookie-name extraction (kept first for exact cookie delivery).
      // Global `.match(/.../g)` returns full matches only, not capture groups.
      if (!isMatchAll && (m === 'exec' || reFlags.indexOf('g') === -1) &&
          strVal && strVal.labels && strVal.labels.has('cookie') && rePattern !== null) {
        const keyMatch = rePattern.match(/(?:^|\)\s*|\[\^;\]\*|\\b|\s|;)([A-Za-z0-9_.-]+)=\(/);
        if (keyMatch && keyMatch[1]) {
          const cookieKey = keyMatch[1];
          // Compute the actual 1-based capturing group index of the `(` immediately
          // following `cookieKey=`, skipping escapes, character classes, and
          // non-capturing `(?:...)` / lookaround / modifier groups.
          const openParenPos = keyMatch.index + keyMatch[0].length - 1;
          let targetGroupIdx = 0;
          let capCountBefore = 0;
          let inClass = false;
          for (let pi = 0; pi <= openParenPos; pi++) {
            const ch = rePattern[pi];
            if (ch === '\\') { pi++; continue; }
            if (inClass) { if (ch === ']') inClass = false; continue; }
            if (ch === '[') { inClass = true; continue; }
            if (ch === '(') {
              const isNonCap = rePattern[pi + 1] === '?' &&
                (rePattern[pi + 2] !== '<' || rePattern[pi + 3] === '=' || rePattern[pi + 3] === '!');
              if (!isNonCap) {
                capCountBefore++;
                if (pi === openParenPos) targetGroupIdx = capCountBefore;
              }
            }
          }
          if (targetGroupIdx >= 1) {
            const namedAfter = rePattern.slice(openParenPos).match(/^\(\?<([A-Za-z_$][A-Za-z0-9_$]*)>/);
            const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
            const capSym = allocSourceSym(
              ctx, 'cookie', loc, 'Document.cookie:' + cookieKey, 'String', 'page',
              { delivery: 'cookie', cookieKey, typeName: 'Document', prop: 'cookie' }
            );
            const capVal = D.withFormula(D.opaque(chainIds, 'String', loc, strVal.labels), capSym);
            const fullVal = D.opaque(chainIds, 'String', loc, strVal.labels);
            const elems = [fullVal];
            for (let gi = 1; gi < targetGroupIdx; gi++) {
              elems.push(D.opaque(chainIds, 'String', loc, strVal.labels));
            }
            elems.push(capVal);
            const arr = allocArrayFromValues(ctx, state, instr, 'cm', elems, elems.length, loc);
            state = arr.state;
            if (m === 'exec' || reFlags.indexOf('g') === -1) {
              state = writeHeapField(state, arr.ref.objId, 'index', D.interval(0, Infinity, loc, undefined, true));
              state = writeHeapField(state, arr.ref.objId, 'input', strVal);
            }
            if (namedAfter && namedAfter[1]) {
              const gId = siteObjId(ctx, state, instr, 'cmg');
              const gFields = Object.create(null);
              gFields[namedAfter[1]] = capVal;
              state = writeHeapCell(state, gId, Object.freeze({
                kind: 'Object', fields: Object.freeze(gFields), typeName: null, origin: loc,
              }));
              state = writeHeapField(state, arr.ref.objId, 'groups', D.objectRef(gId, null, loc));
            }
            return { state, value: D.disjunct([arr.ref, D.concrete(null, 'null', loc)], loc) };
          }
        }
      }
      // (b) Concrete folding when string & RegExp are both concrete (skip stateful/tampered).
      if (isMatchAll && reNative && reNative.global) {
        if (reLastIndexMutated) {
          const strLabels = strVal.labels || D.EMPTY_LABELS;
          const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
          let fullVal = D.opaque(chainIds, 'String', loc, strLabels);
          if (strLabels.size > 0) fullVal = D.withSanitizedFor(fullVal, TF.propagate('substring', TF.factsOfValue(strVal)));
          const arr = allocArrayFromValues(ctx, state, instr, 'rmaw', [fullVal], null, loc);
          state = arr.state;
          state = writeHeapField(state, arr.ref.objId, 'index', D.interval(0, Infinity, loc, undefined, true));
          state = writeHeapField(state, arr.ref.objId, 'input', strVal);
          return allocRegExpIterator(ctx, state, instr, 'rmallw', [arr.ref], false, loc);
        }
        const matches = Array.from(strVal.value.matchAll(reNative));
        reNative.lastIndex = 0;
        const matchRefs = [];
        for (let mi = 0; mi < matches.length; mi++) {
          const resMatch = matches[mi];
          const elems = [];
          for (let i = 0; i < resMatch.length; i++) {
            let ev = resMatch[i] === undefined
              ? D.concrete(undefined, 'undefined', loc)
              : D.concrete(resMatch[i], 'string', loc, strVal.labels);
            if (strVal.assumptionIds && strVal.assumptionIds.length > 0 && resMatch[i] !== undefined) {
              ev = D.withAssumptionIds(ev, strVal.assumptionIds);
            }
            if (strVal.sanitizedFor && resMatch[i] !== undefined) {
              ev = D.withSanitizedFor(ev, TF.propagate('substring', strVal.sanitizedFor));
            }
            elems.push(ev);
          }
          const arr = allocArrayFromValues(ctx, state, instr, 'rma' + mi, elems, elems.length, loc);
          state = attachMatchMetadata(ctx, arr.state, instr, 'rma' + mi, arr.ref, resMatch, strVal, loc);
          matchRefs.push(arr.ref);
        }
        return allocRegExpIterator(ctx, state, instr, 'rmall', matchRefs, true, loc);
      }
      if (!isMatchAll && reNative && !reTampered &&
          !(m === 'exec' && (reNative.global || reNative.sticky)) &&
          !(m === 'match' && !reNative.global && reNative.sticky)) {
        const resMatch = m === 'match' ? strVal.value.match(reNative) : reNative.exec(strVal.value);
        reNative.lastIndex = 0;
        if (resMatch === null) {
          return { state, value: D.concrete(null, 'null', loc, strVal.labels) };
        }
        const elems = [];
        for (let i = 0; i < resMatch.length; i++) {
          let ev = resMatch[i] === undefined
            ? D.concrete(undefined, 'undefined', loc)
            : D.concrete(resMatch[i], 'string', loc, strVal.labels);
          if (strVal.assumptionIds && strVal.assumptionIds.length > 0 && resMatch[i] !== undefined) {
            ev = D.withAssumptionIds(ev, strVal.assumptionIds);
          }
          if (strVal.sanitizedFor && resMatch[i] !== undefined) {
            ev = D.withSanitizedFor(ev, TF.propagate('substring', strVal.sanitizedFor));
          }
          elems.push(ev);
        }
        const arr = allocArrayFromValues(ctx, state, instr, 'rm', elems, elems.length, loc);
        state = attachMatchMetadata(ctx, arr.state, instr, 'rm', arr.ref, resMatch, strVal, loc);
        return { state, value: arr.ref };
      }
      // (b1) Finite `OneOf` string folding (ReDoS-gated; skip stateful/tampered).
      if (!isMatchAll && reInfo && !reTampered &&
          !(m === 'exec' && (reFlags.indexOf('g') !== -1 || reFlags.indexOf('y') !== -1)) &&
          !(m === 'match' && reFlags.indexOf('g') === -1 && reFlags.indexOf('y') !== -1) &&
          strVal && strVal.kind === D.V.ONE_OF && strVal.typeName === 'string' &&
          Array.isArray(strVal.values) && strVal.values.length > 0) {
        let allFolded = true;
        let anyNull = false;
        const matchedList = [];
        for (let vi = 0; vi < strVal.values.length; vi++) {
          const sv = strVal.values[vi];
          if (typeof sv !== 'string') { allFolded = false; break; }
          const reN = nativeRegexFor(ctx, reInfo.value, sv, loc);
          if (!reN) { allFolded = false; break; }
          const rm = m === 'match' ? sv.match(reN) : reN.exec(sv);
          reN.lastIndex = 0;
          if (rm === null) anyNull = true;
          else matchedList.push(rm);
        }
        if (allFolded) {
          const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
          const subSan = strVal.sanitizedFor ? TF.propagate('substring', strVal.sanitizedFor) : null;
          if (matchedList.length === 0) {
            let nv = D.concrete(null, 'null', loc, strVal.labels);
            if (chainIds.length > 0) nv = D.withAssumptionIds(nv, chainIds);
            return { state, value: nv };
          }
          const mkItemVal = (raw) => {
            if (raw === undefined) return D.concrete(undefined, 'undefined', loc);
            let ev = D.concrete(raw, 'string', loc, strVal.labels);
            if (chainIds.length > 0) ev = D.withAssumptionIds(ev, chainIds);
            if (subSan) ev = D.withSanitizedFor(ev, subSan);
            return ev;
          };
          let arrRef;
          if (reFlags.indexOf('g') === -1) {
            const len = matchedList[0].length;
            const elems = new Array(len);
            for (let i = 0; i < len; i++) {
              elems[i] = D.joinMany(matchedList.map(rm => mkItemVal(rm[i])), ctx.typeDB);
            }
            const arr = allocArrayFromValues(ctx, state, instr, 'rmo', elems, len, loc);
            state = arr.state;
            arrRef = arr.ref;
            const idxVal = D.joinMany(
              matchedList.map(rm => D.concrete(rm.index, 'number', loc)),
              ctx.typeDB
            );
            state = writeHeapField(state, arrRef.objId, 'index', idxVal);
            state = writeHeapField(state, arrRef.objId, 'input', strVal);
            if (matchedList[0].groups) {
              const gId = siteObjId(ctx, state, instr, 'rmog');
              const gFields = Object.create(null);
              for (const gn of Object.keys(matchedList[0].groups)) {
                gFields[gn] = D.joinMany(
                  matchedList.map(rm => mkItemVal(rm.groups ? rm.groups[gn] : undefined)),
                  ctx.typeDB
                );
              }
              state = writeHeapCell(state, gId, Object.freeze({
                kind: 'Object', fields: Object.freeze(gFields), typeName: null, origin: loc,
              }));
              state = writeHeapField(state, arrRef.objId, 'groups', D.objectRef(gId, null, loc));
            }
          } else {
            let minLen = matchedList[0].length;
            let maxLen = matchedList[0].length;
            for (let mi = 1; mi < matchedList.length; mi++) {
              if (matchedList[mi].length < minLen) minLen = matchedList[mi].length;
              if (matchedList[mi].length > maxLen) maxLen = matchedList[mi].length;
            }
            const elems = new Array(maxLen);
            const maybeAbsent = new Set();
            for (let i = 0; i < maxLen; i++) {
              const slotVals = [];
              for (let mi = 0; mi < matchedList.length; mi++) {
                if (i < matchedList[mi].length) slotVals.push(mkItemVal(matchedList[mi][i]));
              }
              elems[i] = D.joinMany(slotVals, ctx.typeDB);
              if (i >= minLen) maybeAbsent.add(String(i));
            }
            const opts = minLen === maxLen
              ? undefined
              : {
                  lengthVal: D.interval(minLen, maxLen, loc, undefined, true),
                  maybeAbsentFields: maybeAbsent,
                  denseBounded: true,
                };
            const arr = allocArrayFromValues(ctx, state, instr, 'rmo', elems, minLen === maxLen ? maxLen : null, loc, opts);
            state = arr.state;
            arrRef = arr.ref;
          }
          if (anyNull) {
            let nv = D.concrete(null, 'null', loc, strVal.labels);
            if (chainIds.length > 0) nv = D.withAssumptionIds(nv, chainIds);
            return { state, value: D.disjunct([arrRef, nv], loc) };
          }
          return { state, value: arrRef };
        }
      }
      // (b2) Sound prefix-locked evaluation on `Opaque('String')` carrying `strPattern.prefix`.
      if (!isMatchAll && reInfo && !reTampered &&
          strVal && strVal.kind === D.V.OPAQUE && strVal.strPattern &&
          typeof strVal.strPattern.prefix === 'string' && strVal.strPattern.prefix.length > 0) {
        const parsedSp = RX.parseValue(reInfo.value);
        if (parsedSp && parsedSp.ok && !parsedSp.flags.g && !parsedSp.flags.y && !parsedSp.flags.m) {
          if (RX.prefixTestRefuted(parsedSp, strVal.strPattern.prefix)) {
            let nv = D.concrete(null, 'null', loc, strVal.labels);
            if (strVal.assumptionIds && strVal.assumptionIds.length > 0) nv = D.withAssumptionIds(nv, strVal.assumptionIds);
            return { state, value: nv };
          }
          const locked = RX.analyzePrefixLockedExec(parsedSp, strVal.strPattern.prefix);
          if (locked && locked.matched) {
            const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
            const subSan = strVal.sanitizedFor ? TF.propagate('substring', strVal.sanitizedFor) : null;
            const elems = new Array(locked.groupCount + 1);
            for (let gi = 0; gi <= locked.groupCount; gi++) {
              const g = locked.groups[gi];
              let ev;
              if (g.kind === 'exact') {
                ev = D.concrete(g.value, 'string', loc, strVal.labels);
                if (chainIds.length > 0) ev = D.withAssumptionIds(ev, chainIds);
                if (subSan) ev = D.withSanitizedFor(ev, subSan);
              } else if (g.kind === 'undefined') {
                ev = D.concrete(undefined, 'undefined', loc);
              } else if (g.kind === 'prefix') {
                let opq = D.opaque(chainIds, 'String', loc, strVal.labels);
                if (g.prefix) opq = Object.freeze(Object.assign({}, opq, { strPattern: Object.freeze({ prefix: g.prefix, suffix: '' }) }));
                if (subSan) opq = D.withSanitizedFor(opq, subSan);
                ev = opq;
              } else if (g.kind === 'maybeString') {
                let opq = D.opaque(chainIds, 'String', loc, strVal.labels);
                if (subSan) opq = D.withSanitizedFor(opq, subSan);
                ev = D.disjunct([opq, D.concrete(undefined, 'undefined', loc)], loc);
              } else {
                let opq = D.opaque(chainIds, 'String', loc, strVal.labels);
                if (subSan) opq = D.withSanitizedFor(opq, subSan);
                ev = opq;
              }
              elems[gi] = ev;
            }
            const arr = allocArrayFromValues(ctx, state, instr, 'rmp', elems, elems.length, loc);
            state = arr.state;
            state = writeHeapField(state, arr.ref.objId, 'index', D.concrete(0, 'number', loc));
            state = writeHeapField(state, arr.ref.objId, 'input', strVal);
            if (locked.namedGroups && locked.namedGroups.length > 0) {
              const gId = siteObjId(ctx, state, instr, 'rmpg');
              const gFields = Object.create(null);
              for (let ni = 0; ni < locked.namedGroups.length; ni++) {
                const ng = locked.namedGroups[ni];
                gFields[ng.name] = elems[ng.index];
              }
              state = writeHeapCell(state, gId, Object.freeze({
                kind: 'Object', fields: Object.freeze(gFields), typeName: null, origin: loc,
              }));
              state = writeHeapField(state, arr.ref.objId, 'groups', D.objectRef(gId, null, loc));
            }
            return { state, value: arr.ref };
          }
        }
      }
      // (c) Symbolic capture-group virtual decoder (`__re_<id>`).
      if (strVal && strVal.formula && strVal.formula.expr &&
          strVal.labels && strVal.labels.size > 0 &&
          rePattern !== null &&
          (m === 'exec' || isMatchAll || reFlags.indexOf('g') === -1)) {
        const parsedRe = parseSimpleCaptureRegex(rePattern, reFlags);
        if (parsedRe && parsedRe.captureCount >= 1) {
          const reRootName = '__re_' + instr._id;
          const firstLabel = Array.from(strVal.labels)[0] || 'url';
          if (!ctx._symbolTable) ctx._symbolTable = Object.create(null);
          ctx._symbolTable[reRootName] = {
            name: reRootName,
            label: firstLabel,
            delivery: null,
            regexRoot: true,
            rePattern,
            reFlags,
            reAnchoredStart: parsedRe.anchoredStart,
            reAnchoredEnd: parsedRe.anchoredEnd,
            reSegments: parsedRe.segments,
            reSourceExpr: strVal.formula.expr,
            reSourceSorts: strVal.formula.sorts || Object.create(null),
            fnId: ctx.currentFn ? ctx.currentFn.id : null,
          };
          const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
          const elems = new Array(parsedRe.captureCount + 1);
          const capSyms = Object.create(null);
          const namedVals = Object.create(null);
          let hasNamed = false;
          let allExactForFull = true;
          let fullF = null;
          for (let si = 0; si < parsedRe.segments.length; si++) {
            const seg = parsedRe.segments[si];
            if (seg.kind === 'lit') {
              if (allExactForFull && seg.value.length > 0) {
                const lf = SMT.mkConst(seg.value);
                fullF = fullF ? SMT.mkConcat(fullF, lf) : lf;
              }
            } else if (seg.kind === 'noncap') {
              allExactForFull = false;
            } else if (seg.kind === 'cap') {
              // If this capture group is followed immediately by a literal delimiter
              // and is unconstrained/greedy, forbid that literal delimiter inside
              // the capture to prevent greedy spillover during PoC reconstruction.
              let forbidLits = null;
              if (si + 1 < parsedRe.segments.length && parsedRe.segments[si + 1].kind === 'lit') {
                const nextLit = parsedRe.segments[si + 1].value;
                if (nextLit.length > 0) {
                  const alreadyBlocked = seg.forbidChars && seg.forbidChars.some(ch => nextLit.indexOf(ch) !== -1);
                  if (!alreadyBlocked && !seg.allowedLits) {
                    forbidLits = [nextLit];
                  }
                }
              }
              const childSym = allocChildSym(
                ctx, reRootName + '.' + seg.index, reRootName, String(seg.index), 'page',
                {
                  reGroupIndex: seg.index,
                  reForbidChars: seg.forbidChars && seg.forbidChars.length > 0 ? seg.forbidChars : null,
                  reForbidLits: forbidLits,
                  reMinLen: seg.minLen,
                  reMaxLen: seg.maxLen,
                  reAllowedLits: seg.allowedLits || null,
                }
              );
              capSyms[seg.index] = childSym;
              let cv = D.withFormula(D.opaque(chainIds, 'String', loc, strVal.labels), childSym);
              // A capture is a substring of the subject AND a member of the
              // group body's language.
              cv = D.withSanitizedFor(cv, TF.unionFacts(
                seg.facts || null, TF.propagate('substring', TF.factsOfValue(strVal))
              ));
              elems[seg.index] = cv;
              if (seg.name) {
                namedVals[seg.name] = cv;
                hasNamed = true;
              }
              if (allExactForFull) {
                fullF = fullF ? SMT.mkConcat(fullF, childSym) : childSym;
              }
            }
          }
          const parsedAffixC = reInfo ? RX.parseValue(reInfo.value) : null;
          const m0AffixC = (parsedAffixC && parsedAffixC.ok && parsedAffixC.ast)
            ? RX.nodeLiteralAffixes(parsedAffixC.ast, parsedAffixC.flags)
            : null;
          const grpNodesC = (parsedAffixC && parsedAffixC.ok && parsedAffixC.ast)
            ? RX.captureGroups(parsedAffixC.ast)
            : null;
          const matchSubjReg = (m === 'exec')
            ? ((instr && Array.isArray(instr.args) && instr.args.length >= 1 &&
                !(instr.spreadIndices && instr.spreadIndices.length > 0)) ? instr.args[0] : null)
            : (instr ? instr.thisArg : null);
          const mkIndexVal = (m0Aff, parsedReObj) => {
            let idxVal = D.interval(0, Infinity, loc, undefined, true);
            const pre = (m0Aff && m0Aff.prefix) || '';
            const nmRe = (parsedReObj && parsedReObj.ok && parsedReObj.ast &&
                typeof parsedReObj.pattern === 'string' &&
                !RX.isStateful(parsedReObj) &&
                !RX.containsKind(parsedReObj.ast, 'assert') &&
                !RX.containsKind(parsedReObj.ast, 'look'))
              ? Object.freeze({ source: parsedReObj.pattern, flags: RX.flagsToString(parsedReObj.flags) })
              : null;
            if ((pre || nmRe) && matchSubjReg != null &&
                unwrapPromiseValue(D.getReg(state, matchSubjReg)) === strVal) {
              idxVal = Object.freeze(Object.assign({}, idxVal, {
                execMatchPrefix: Object.freeze({ prefix: pre, noMatchRe: nmRe, subjectReg: matchSubjReg, subjectVal: strVal }),
              }));
            }
            return idxVal;
          };
          if (grpNodesC) {
            for (let gi = 1; gi < elems.length; gi++) {
              const gn = grpNodesC[gi];
              if (gn && gn.body && elems[gi] && elems[gi].kind === D.V.OPAQUE && !elems[gi].strPattern) {
                const ga = RX.nodeLiteralAffixes(gn.body, parsedAffixC.flags);
                if (ga && (ga.prefix || ga.suffix)) {
                  elems[gi] = Object.freeze(Object.assign({}, elems[gi], {
                    strPattern: Object.freeze({ prefix: ga.prefix, suffix: ga.suffix }),
                  }));
                  if (gn.name && namedVals[gn.name]) namedVals[gn.name] = elems[gi];
                }
              }
            }
          }
          let fullVal = D.opaque(chainIds, 'String', loc, strVal.labels);
          if (allExactForFull && fullF) fullVal = D.withFormula(fullVal, fullF);
          fullVal = D.withSanitizedFor(fullVal, TF.propagate('substring', TF.factsOfValue(strVal)));
          if (m0AffixC && (m0AffixC.prefix || m0AffixC.suffix)) {
            fullVal = Object.freeze(Object.assign({}, fullVal, {
              strPattern: Object.freeze({ prefix: m0AffixC.prefix, suffix: m0AffixC.suffix }),
            }));
          }
          elems[0] = fullVal;
          const arr = allocArrayFromValues(ctx, state, instr, 're', elems, elems.length, loc);
          state = arr.state;
          state = writeHeapField(state, arr.ref.objId, 'index', mkIndexVal(m0AffixC, parsedAffixC));
          state = writeHeapField(state, arr.ref.objId, 'input', strVal);
          if (hasNamed) {
            const gId = siteObjId(ctx, state, instr, 'reg');
            state = writeHeapCell(state, gId, Object.freeze({
              kind: 'Object', fields: Object.freeze(namedVals), typeName: null, origin: loc,
            }));
            state = writeHeapField(state, arr.ref.objId, 'groups', D.objectRef(gId, null, loc));
          }
          if (isMatchAll) {
            return allocRegExpIterator(ctx, state, instr, 'remall', [arr.ref], false, loc);
          }
          return { state, value: D.join(arr.ref, D.concrete(null, 'null', loc)) };
        }
      }
      // (d) Sound structural fallback for non-concrete `String.match(re)` / `RegExp.exec(str)`
      // when no symbolic capture-group formula was attached (e.g. elements of `s.split(/.../)`).
      // ECMA-262 §22.2.5.2 / §22.2.5.8: returns `Array | null` (global `match`: `String[] | null`;
      // non-global `match` / `exec`: `[full, g1, ..., gN]` with `index` and `input`, or `null`).
      if (!isMatchAll && reInfo && !reTampered && strVal) {
        const chainIds = strVal.assumptionIds ? strVal.assumptionIds.slice() : [];
        const subSan = strVal.sanitizedFor ? TF.propagate('substring', strVal.sanitizedFor) : null;
        let baseStr = D.opaque(chainIds, 'String', loc, strVal.labels);
        if (subSan) baseStr = D.withSanitizedFor(baseStr, subSan);
        let nullVal = D.concrete(null, 'null', loc, strVal.labels);
        if (chainIds.length > 0) nullVal = D.withAssumptionIds(nullVal, chainIds);
        const parsedM = RX.parseValue(reInfo.value);
        const m0AffixD = (parsedM && parsedM.ok && parsedM.ast)
          ? RX.nodeLiteralAffixes(parsedM.ast, parsedM.flags)
          : null;
        let matchElem0 = baseStr;
        if (parsedM && parsedM.ok && parsedM.ast && strVal.labels && strVal.labels.size > 0) {
          const m0Facts = TF.unionFacts(
            TF.factsFromRegexNode(parsedM.ast, parsedM.flags) || null,
            subSan
          );
          if (m0Facts) {
            matchElem0 = D.withSanitizedFor(D.opaque(chainIds, 'String', loc, strVal.labels), m0Facts);
          }
        }
        if (m0AffixD && (m0AffixD.prefix || m0AffixD.suffix)) {
          matchElem0 = Object.freeze(Object.assign({}, matchElem0, {
            strPattern: Object.freeze({ prefix: m0AffixD.prefix, suffix: m0AffixD.suffix }),
          }));
        }
        if (m === 'match' && reFlags.indexOf('g') !== -1) {
          const arr = allocArrayFromValues(
            ctx, state, instr, 'rmg', [matchElem0], null, loc,
            { lengthVal: D.interval(1, Infinity, loc, undefined, true) }
          );
          return { state: arr.state, value: D.disjunct([arr.ref, nullVal], loc) };
        }
        if (parsedM && parsedM.ok && parsedM.ast) {
          const grpNodes = RX.captureGroups(parsedM.ast);
          const optGroups = optionalCaptureGroupIndices(parsedM.ast);
          const capCount = parsedM.groupCount || 0;
          const elems = new Array(capCount + 1);
          elems[0] = matchElem0;
          const namedFields = Object.create(null);
          let hasNamed = false;
          const undefVal = D.concrete(undefined, 'undefined', loc);
          for (let gi = 1; gi <= capCount; gi++) {
            const gNode = grpNodes[gi];
            let cv = baseStr;
            if (gNode && gNode.body && strVal.labels && strVal.labels.size > 0) {
              const gFacts = TF.unionFacts(
                TF.factsFromRegexNode(gNode.body, parsedM.flags) || null,
                subSan
              );
              if (gFacts) {
                cv = D.withSanitizedFor(D.opaque(chainIds, 'String', loc, strVal.labels), gFacts);
              }
            }
            if (gNode && gNode.body) {
              const ga = RX.nodeLiteralAffixes(gNode.body, parsedM.flags);
              if (ga && (ga.prefix || ga.suffix)) {
                cv = Object.freeze(Object.assign({}, cv, {
                  strPattern: Object.freeze({ prefix: ga.prefix, suffix: ga.suffix }),
                }));
              }
            }
            if (optGroups.has(gi)) {
              cv = D.disjunct([cv, undefVal], loc);
            }
            elems[gi] = cv;
            if (gNode && gNode.name) {
              namedFields[gNode.name] = cv;
              hasNamed = true;
            }
          }
          const arr = allocArrayFromValues(ctx, state, instr, 'rms', elems, elems.length, loc);
          state = arr.state;
          const matchSubjRegD = (m === 'exec')
            ? ((instr && Array.isArray(instr.args) && instr.args.length >= 1 &&
                !(instr.spreadIndices && instr.spreadIndices.length > 0)) ? instr.args[0] : null)
            : (instr ? instr.thisArg : null);
          let idxValD = D.interval(0, Infinity, loc, undefined, true);
          const preD = (m0AffixD && m0AffixD.prefix) || '';
          const nmReD = (typeof parsedM.pattern === 'string' && !RX.isStateful(parsedM) &&
              !RX.containsKind(parsedM.ast, 'assert') &&
              !RX.containsKind(parsedM.ast, 'look'))
            ? Object.freeze({ source: parsedM.pattern, flags: RX.flagsToString(parsedM.flags) })
            : null;
          if ((preD || nmReD) && matchSubjRegD != null &&
              unwrapPromiseValue(D.getReg(state, matchSubjRegD)) === strVal) {
            idxValD = Object.freeze(Object.assign({}, idxValD, {
              execMatchPrefix: Object.freeze({ prefix: preD, noMatchRe: nmReD, subjectReg: matchSubjRegD, subjectVal: strVal }),
            }));
          }
          state = writeHeapField(state, arr.ref.objId, 'index', idxValD);
          state = writeHeapField(state, arr.ref.objId, 'input', strVal);
          if (hasNamed) {
            const gId = siteObjId(ctx, state, instr, 'rmsg');
            state = writeHeapCell(state, gId, Object.freeze({
              kind: 'Object', fields: Object.freeze(namedFields), typeName: null, origin: loc,
            }));
            state = writeHeapField(state, arr.ref.objId, 'groups', D.objectRef(gId, null, loc));
          }
          return { state, value: D.disjunct([arr.ref, nullVal], loc) };
        }
      }
    }
    return null;
  }

  return { handle };
}

module.exports = { createStringRegexpBuiltins };

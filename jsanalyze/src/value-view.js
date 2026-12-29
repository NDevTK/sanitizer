// value-view.js — clean, exhaustive public query & projection helpers over
// abstract `Value` records on a `Trace`.
//
// Consumers should query `Value`s through `query.value` instead of manually
// switching on raw internal lattice shapes and risking missed `disjunct` or
// `top` arms.
//
// Strictly iterative, zero silent catches, zero external dependencies.

'use strict';

const SMT = require('./smt.js');
const { V: KINDS } = require('./domain/product.js');
const { freezeSet } = require('./immutable.js');

// Internal-only engine implementation fields stripped by `projectValue` so the
// public Trace contract stays decoupled from private worklist/heap plumbing.
const _INTERNAL_VALUE_KEY_LIST = Object.freeze([
  '_promiseBox',
  '_promiseResolveToken',
  '_promiseRejectToken',
  '_proxyRevokeTarget',
  '_refinementEpoch',
  '_protoCell',
  '_via',
  '_protoPath',
  '_keySourceSym',
  'fnCell',
]);
const INTERNAL_VALUE_KEYS = new Set(_INTERNAL_VALUE_KEY_LIST);
const PUBLIC_INTERNAL_VALUE_KEYS = freezeSet(_INTERNAL_VALUE_KEY_LIST);

// Iteratively flatten nested `disjunct` values into a flat array of non-bottom
// leaf variants. Returns `[]` for nullish or `bottom` values.
function variants(v) {
  if (!v || typeof v !== 'object' || v.kind === KINDS.BOTTOM) return [];
  if (v.kind !== KINDS.DISJUNCT) return [v];
  const out = [];
  const stack = [];
  const raw = Array.isArray(v.variants) ? v.variants : [];
  for (let i = raw.length - 1; i >= 0; i--) stack.push(raw[i]);
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur || typeof cur !== 'object' || cur.kind === KINDS.BOTTOM) continue;
    if (cur.kind === KINDS.DISJUNCT) {
      const inner = Array.isArray(cur.variants) ? cur.variants : [];
      for (let i = inner.length - 1; i >= 0; i--) stack.push(inner[i]);
    } else {
      out.push(cur);
    }
  }
  return out;
}

// True iff `v` is absent or any leaf variant is `top` or `opaque`.
function isUnknown(v, opts) {
  if (!v || typeof v !== 'object') return true;
  if (v.kind === KINDS.BOTTOM) return !!(opts && opts.treatBottomAsUnknown);
  const vs = variants(v);
  if (vs.length === 0) return !!(opts && opts.treatBottomAsUnknown);
  for (let i = 0; i < vs.length; i++) {
    const k = vs[i].kind;
    if (k === KINDS.TOP || k === KINDS.OPAQUE) return true;
  }
  return false;
}

// Return the single concrete primitive if `v` has exactly one concrete value,
// otherwise `undefined`.
function asConcrete(v) {
  const vs = variants(v);
  if (vs.length !== 1) return undefined;
  const x = vs[0];
  if (x.kind === KINDS.CONCRETE) return x.value;
  if (x.kind === KINDS.ONE_OF && Array.isArray(x.values) && x.values.length === 1) {
    return x.values[0];
  }
  return undefined;
}

// Extract all concrete primitives across `concrete`, `oneOf`, and `disjunct`.
// `complete` is true iff every non-bottom variant was a finite concrete set.
function concretePrimitives(v) {
  const vs = variants(v);
  if (vs.length === 0) return { values: [], complete: false };
  const values = [];
  const seen = new Set();
  let complete = true;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur.kind === KINDS.CONCRETE) {
      if (!seen.has(cur.value)) { seen.add(cur.value); values.push(cur.value); }
    } else if (cur.kind === KINDS.ONE_OF && Array.isArray(cur.values) && cur.values.length > 0) {
      for (let j = 0; j < cur.values.length; j++) {
        const val = cur.values[j];
        if (!seen.has(val)) { seen.add(val); values.push(val); }
      }
    } else {
      complete = false;
    }
  }
  return { values, complete };
}

// Extract all concrete strings across `concrete`, `oneOf`, and `disjunct`.
// `complete` is true iff every non-bottom variant consisted solely of concrete strings.
function concreteStrings(v) {
  const vs = variants(v);
  if (vs.length === 0) return { values: [], complete: false };
  const values = [];
  const seen = new Set();
  let complete = true;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur.kind === KINDS.CONCRETE && typeof cur.value === 'string') {
      if (!seen.has(cur.value)) { seen.add(cur.value); values.push(cur.value); }
    } else if (cur.kind === KINDS.ONE_OF && Array.isArray(cur.values) && cur.values.length > 0) {
      let allStr = true;
      for (let j = 0; j < cur.values.length; j++) {
        if (typeof cur.values[j] === 'string') {
          if (!seen.has(cur.values[j])) { seen.add(cur.values[j]); values.push(cur.values[j]); }
        } else {
          allStr = false;
        }
      }
      if (!allStr) complete = false;
    } else {
      complete = false;
    }
  }
  return { values, complete };
}

// Collect deduplicated taint labels iteratively across `v` and all flattened variants.
function labels(v) {
  if (!v || typeof v !== 'object') return [];
  const out = [];
  const seen = new Set();
  const addFrom = (x) => {
    if (!x || !x.labels) return;
    if (x.labels instanceof Set) {
      for (const lbl of x.labels) {
        if (typeof lbl === 'string' && !seen.has(lbl)) { seen.add(lbl); out.push(lbl); }
      }
    } else if (Array.isArray(x.labels)) {
      for (let i = 0; i < x.labels.length; i++) {
        const lbl = x.labels[i];
        if (typeof lbl === 'string' && !seen.has(lbl)) { seen.add(lbl); out.push(lbl); }
      }
    }
  };
  addFrom(v);
  const vs = variants(v);
  for (let i = 0; i < vs.length; i++) addFrom(vs[i]);
  return out;
}

function isTainted(v) {
  return labels(v).length > 0;
}

// Collect all nominal TypeDB type names across `v` (reading both covariant
// `typeNames` sets and legacy `typeName` fields across all variants).
function typeNames(v) {
  if (!v || typeof v !== 'object') return [];
  const out = [];
  const seen = new Set();
  const addFrom = (x) => {
    if (!x) return;
    if (typeof x.typeName === 'string' && x.typeName && !seen.has(x.typeName)) {
      seen.add(x.typeName);
      out.push(x.typeName);
    }
    if (x.typeNames) {
      if (x.typeNames instanceof Set || Array.isArray(x.typeNames)) {
        for (const tn of x.typeNames) {
          if (typeof tn === 'string' && tn && !seen.has(tn)) {
            seen.add(tn);
            out.push(tn);
          }
        }
      }
    }
  };
  addFrom(v);
  const vs = variants(v);
  for (let i = 0; i < vs.length; i++) addFrom(vs[i]);
  return out;
}

function hasType(v, targetType, typeDB) {
  if (!targetType) return false;
  const names = typeNames(v);
  for (let i = 0; i < names.length; i++) {
    let cur = names[i];
    if (cur === targetType) return true;
    if (typeDB && typeDB.types) {
      const seen = new Set([cur]);
      while (cur && Object.prototype.hasOwnProperty.call(typeDB.types, cur)) {
        const desc = typeDB.types[cur];
        if (!desc) break;
        if (Array.isArray(desc.interfaces)) {
          for (let j = 0; j < desc.interfaces.length; j++) {
            if (desc.interfaces[j] === targetType) return true;
          }
        }
        cur = desc.extends || desc.inherits || null;
        if (!cur) break;
        if (cur === targetType) return true;
        if (seen.has(cur)) break;
        seen.add(cur);
      }
    }
  }
  return false;
}

function formulaExpr(v) {
  if (!v || typeof v !== 'object') return null;
  if (v.formula && typeof v.formula.expr === 'string') return v.formula.expr;
  return null;
}

// Extract string concatenation pattern, preferring SMT `formula.expr` (which
// preserves all middle literal segments) over `strPattern` (`prefix`/`suffix`).
function concatPattern(v) {
  if (!v || typeof v !== 'object') return null;
  if (v.kind === KINDS.CONCRETE && typeof v.value === 'string') {
    return { parts: [v.value], literals: [v.value], prefix: v.value, suffix: v.value, complete: true, exact: true };
  }
  if (v.formula && (v.formula.ast || v.formula.expr) && typeof SMT.extractConcatParts === 'function') {
    const parsed = SMT.extractConcatParts(v.formula);
    if (parsed && Array.isArray(parsed.parts) && parsed.parts.length > 0) {
      const literals = [];
      for (let i = 0; i < parsed.parts.length; i++) {
        if (typeof parsed.parts[i] === 'string') literals.push(parsed.parts[i]);
      }
      const prefix = typeof parsed.parts[0] === 'string' ? parsed.parts[0] : '';
      const last = parsed.parts[parsed.parts.length - 1];
      const suffix = typeof last === 'string' ? last : '';
      return { parts: parsed.parts, literals, prefix, suffix, complete: !!parsed.complete, exact: true };
    }
  }
  const pat = (v.kind === KINDS.STR_PATTERN)
    ? (v.pattern && typeof v.pattern === 'object' ? v.pattern : v)
    : (v.strPattern && typeof v.strPattern === 'object' ? v.strPattern : null);
  if (pat && Array.isArray(pat.exactParts) && pat.exactParts.length > 0) {
    const literals = [];
    for (let i = 0; i < pat.exactParts.length; i++) {
      if (typeof pat.exactParts[i] === 'string') literals.push(pat.exactParts[i]);
    }
    const prefix = typeof pat.exactParts[0] === 'string' ? pat.exactParts[0] : '';
    const last = pat.exactParts[pat.exactParts.length - 1];
    const suffix = typeof last === 'string' ? last : '';
    return { parts: pat.exactParts, literals, prefix, suffix, complete: false, exact: true };
  }
  const patContains = (pat && pat.contains)
    ? (Array.isArray(pat.contains) ? pat.contains : Array.from(pat.contains)).filter(s => typeof s === 'string' && s.length > 0)
    : [];
  if (pat && ((typeof pat.prefix === 'string' && pat.prefix) || (typeof pat.suffix === 'string' && pat.suffix) || patContains.length > 0)) {
    const prefix = typeof pat.prefix === 'string' ? pat.prefix : '';
    const suffix = typeof pat.suffix === 'string' ? pat.suffix : '';
    const parts = [];
    const literals = [];
    if (prefix) { parts.push(prefix); literals.push(prefix); }
    parts.push(null);
    for (let i = 0; i < patContains.length; i++) {
      parts.push(patContains[i]);
      literals.push(patContains[i]);
      parts.push(null);
    }
    if (suffix) { parts.push(suffix); literals.push(suffix); }
    return { parts, literals, prefix, suffix, complete: false, exact: !!pat.exactWrap };
  }
  return null;
}

const SAFE_SCALAR_OPAQUE_TYPES = new Set(['Number', 'Boolean', 'BigInt', 'Null', 'Undefined', 'null', 'undefined']);
const CSS_RES_CHAR_RE = /[(@\\]/;

function hasSanToken(v, token) {
  if (!v || !v.sanitizedFor) return false;
  if (v.sanitizedFor instanceof Set) return v.sanitizedFor.has(token);
  if (Array.isArray(v.sanitizedFor)) return v.sanitizedFor.indexOf(token) >= 0;
  return false;
}

// True iff every dynamic (non-literal) slot in `v` is provably CSS-token-safe
// (numeric/boolean/CSS-safe alphabet without `(`, `@`, `\`, `:`, `/`, quotes).
function hasSafeCssHoles(v) {
  const vs = variants(v);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur.kind === KINDS.CONCRETE) {
      if (cur.value !== null && typeof cur.value === 'object') return false;
      continue;
    }
    if (cur.kind === KINDS.ONE_OF) {
      if (!Array.isArray(cur.values) || cur.values.length === 0) return false;
      for (let j = 0; j < cur.values.length; j++) {
        if (cur.values[j] !== null && typeof cur.values[j] === 'object') return false;
      }
      continue;
    }
    if (cur.kind === KINDS.INTERVAL) continue;
    if (cur.kind === KINDS.OPAQUE && cur.typeName && SAFE_SCALAR_OPAQUE_TYPES.has(cur.typeName)) {
      continue;
    }
    if (hasSanToken(cur, 'C:safe-holes') || hasSanToken(cur, 'C:no-res') ||
        (hasSanToken(cur, 'atom') && (hasSanToken(cur, 'num') || hasSanToken(cur, 'css-safe')))) {
      continue;
    }
    return false;
  }
  return true;
}

// True iff the entire string `v` (static text and dynamic slots alike) is
// provably free of `(`, `@`, and `\`, so it can never contain CSS `url(...)`,
// `image-set(...)`, `src(...)`, or `@import` resource fetches.
function hasNoCssResources(v) {
  const vs = variants(v);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur.kind === KINDS.CONCRETE) {
      if (cur.value !== null && typeof cur.value === 'object') return false;
      if (typeof cur.value === 'string' && CSS_RES_CHAR_RE.test(cur.value)) return false;
      continue;
    }
    if (cur.kind === KINDS.ONE_OF) {
      if (!Array.isArray(cur.values) || cur.values.length === 0) return false;
      for (let j = 0; j < cur.values.length; j++) {
        const val = cur.values[j];
        if (val !== null && typeof val === 'object') return false;
        if (typeof val === 'string' && CSS_RES_CHAR_RE.test(val)) return false;
      }
      continue;
    }
    if (cur.kind === KINDS.INTERVAL) continue;
    if (cur.kind === KINDS.OPAQUE && cur.typeName && SAFE_SCALAR_OPAQUE_TYPES.has(cur.typeName)) {
      continue;
    }
    if (hasSanToken(cur, 'C:no-res') ||
        (hasSanToken(cur, 'atom') && (hasSanToken(cur, 'num') || hasSanToken(cur, 'css-safe')))) {
      continue;
    }
    return false;
  }
  return true;
}

/**
 * Extract clean key/value entry snapshots (Headers, FormData, URLSearchParams, Map).
 * @param {object | null | undefined} v
 * @returns {Array<{ key: string, value: object }> | null}
 */
function entries(v) {
  const vs = variants(v);
  if (vs.length === 0) return null;
  const out = [];
  let any = false;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur.entries && Array.isArray(cur.entries)) {
      any = true;
      for (let j = 0; j < cur.entries.length; j++) out.push(cur.entries[j]);
    }
  }
  return any ? out : null;
}

/**
 * Extract the projected content Value of a live Blob / File snapshot (`blobContent`).
 * Returns a single `Value`, a flat disjunct across variants, or `null`.
 * @param {object | null | undefined} v
 * @returns {object | null}
 */
function blobContent(v) {
  const vs = variants(v);
  if (vs.length === 0) return null;
  const found = [];
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur && cur.kind === KINDS.OBJECT && cur.blobContent != null) {
      found.push(cur.blobContent);
    }
  }
  if (found.length === 0) return null;
  if (found.length === 1) return found[0];
  return Object.freeze({ kind: KINDS.DISJUNCT, variants: Object.freeze(found) });
}

/**
 * Extract dynamic entry metadata (`anyEntryKey`, `anyEntryValue`, `taintedEntries`)
 * from a live `Headers`, `FormData`, or `URLSearchParams` snapshot, or `null`
 * if all entries are statically keyed.
 * @param {object | null | undefined} v
 * @returns {{ keyValue: object | null, value: object | null, tainted: boolean } | null}
 */
function dynamicEntries(v) {
  const vs = variants(v);
  if (vs.length === 0) return null;
  const keyVals = [];
  const valVals = [];
  let tainted = false;
  let found = false;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (!cur || cur.kind !== KINDS.OBJECT) continue;
    if (cur.anyEntryKey != null) { keyVals.push(cur.anyEntryKey); found = true; }
    if (cur.anyEntryValue != null) { valVals.push(cur.anyEntryValue); found = true; }
    if (cur.taintedEntries) { tainted = true; found = true; }
  }
  if (!found) return null;
  const keyValue = keyVals.length === 0 ? null
    : (keyVals.length === 1 ? keyVals[0] : Object.freeze({ kind: KINDS.DISJUNCT, variants: Object.freeze(keyVals) }));
  const value = valVals.length === 0 ? null
    : (valVals.length === 1 ? valVals[0] : Object.freeze({ kind: KINDS.DISJUNCT, variants: Object.freeze(valVals) }));
  return Object.freeze({ keyValue, value, tainted });
}

/**
 * Collect sorted unique assumption IDs attached to `v` and its disjunct variants.
 * @param {object | null | undefined} v
 * @returns {number[]}
 */
function assumptionIds(v) {
  if (!v || typeof v !== 'object') return [];
  const seen = new Set();
  if (Array.isArray(v.assumptionIds)) {
    for (let i = 0; i < v.assumptionIds.length; i++) seen.add(v.assumptionIds[i]);
  }
  const vs = variants(v);
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur && Array.isArray(cur.assumptionIds)) {
      for (let j = 0; j < cur.assumptionIds.length; j++) seen.add(cur.assumptionIds[j]);
    }
  }
  if (seen.size === 0) return [];
  return Array.from(seen).sort((a, b) => a - b);
}

/**
 * Extract the projected widened element summary (`anyElement`) of an Array
 * call-argument snapshot (populated when an array has widened or computed
 * index writes). Returns a single `Value`, a flat disjunct across variants,
 * or `null`.
 * @param {object | null | undefined} v
 * @returns {object | null}
 */
function anyElement(v) {
  const vs = variants(v);
  if (vs.length === 0) return null;
  const found = [];
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur && cur.kind === KINDS.OBJECT && cur.anyElement != null) {
      found.push(cur.anyElement);
    }
  }
  if (found.length === 0) return null;
  if (found.length === 1) return found[0];
  return Object.freeze({ kind: KINDS.DISJUNCT, variants: Object.freeze(found) });
}

/**
 * Read a named own-property snapshot (`name`) across `object` variants of `v`.
 * Returns a single `Value` if one object variant defines `name`, a flat
 * `{ kind: 'disjunct', variants }` if multiple variants define it, or `null`
 * if absent.
 *
 * @param {object | null | undefined} v
 * @param {string} name
 * @returns {object | null}
 */
function prop(v, name) {
  if (!name || typeof name !== 'string') return null;
  const vs = variants(v);
  if (vs.length === 0) return null;
  const found = [];
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur.kind !== KINDS.OBJECT) continue;
    const bag = cur.props || cur.fields || null;
    if (bag && Object.prototype.hasOwnProperty.call(bag, name) && bag[name] != null) {
      found.push(bag[name]);
    }
  }
  if (found.length === 0) return null;
  if (found.length === 1) return found[0];
  return Object.freeze({ kind: KINDS.DISJUNCT, variants: Object.freeze(found) });
}

/**
 * Return a merged own-property snapshot dictionary (`Record<string, Value>`)
 * across all `object` variants of `v`, or `null` when no object variant carries
 * a property snapshot. Every key in the snapshot is a real page JavaScript own
 * property (analyzer metadata lives in disjoint compartments).
 *
 * @param {object | null | undefined} v
 * @returns {Record<string, object> | null}
 */
function props(v) {
  const vs = variants(v);
  if (vs.length === 0) return null;
  const buckets = Object.create(null);
  let any = false;
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (cur.kind !== KINDS.OBJECT) continue;
    const bag = cur.props || cur.fields || null;
    if (!bag || typeof bag !== 'object') continue;
    for (const k in bag) {
      if (!Object.prototype.hasOwnProperty.call(bag, k)) continue;
      const fv = bag[k];
      if (fv == null) continue;
      any = true;
      if (!buckets[k]) buckets[k] = [fv];
      else if (buckets[k].indexOf(fv) < 0) buckets[k].push(fv);
    }
  }
  if (!any) return null;
  const out = Object.create(null);
  for (const k in buckets) {
    const list = buckets[k];
    out[k] = list.length === 1
      ? list[0]
      : Object.freeze({ kind: KINDS.DISJUNCT, variants: Object.freeze(list) });
  }
  return out;
}

function isCallableVariant(v) {
  if (!v || typeof v !== 'object') return false;
  if (v.kind === KINDS.CLOSURE || v.kind === KINDS.BOUND_METHOD || v.boundCall) return true;
  if (v.typeName === 'Function' || hasType(v, 'Function')) return true;
  return false;
}

function isAlwaysCallable(v) {
  const vs = variants(v);
  if (vs.length === 0) return false;
  for (let i = 0; i < vs.length; i++) {
    if (!isCallableVariant(vs[i])) return false;
  }
  return true;
}

// Exhaustively determine whether a timer/eval argument (`setTimeout(arg0, ...)`)
// could evaluate string code at runtime across concrete, oneOf, strPattern,
// disjunct, opaque (non-callable), top, and tainted values.
// Pass `{ includeUnknown: false }` to test only definite string/tainted values
// (excluding untainted `opaque`/`top`).
function mayBeStringCode(v, opts) {
  if (!v || typeof v !== 'object') return false;
  const includeUnknown = !(opts && opts.includeUnknown === false);
  const vs = variants(v);
  for (let i = 0; i < vs.length; i++) {
    const cur = vs[i];
    if (isCallableVariant(cur)) continue;
    if (cur.kind === KINDS.CONCRETE) {
      if (typeof cur.value === 'string') return true;
    } else if (cur.kind === KINDS.STR_PATTERN) {
      return true;
    } else if (cur.kind === KINDS.ONE_OF) {
      if (Array.isArray(cur.values) && cur.values.some(x => typeof x === 'string')) return true;
    } else if (isTainted(cur)) {
      return true;
    } else if (includeUnknown && (cur.kind === KINDS.TOP || cur.kind === KINDS.OPAQUE)) {
      return true;
    }
  }
  if (isTainted(v) && !isAlwaysCallable(v)) return true;
  return false;
}

// Exhaustive discriminator over `Value.kind`. Throws loudly if a kind is
// neither handled explicitly nor covered by a `_` fallback handler.
function match(v, handlers) {
  const kind = (v && typeof v === 'object' && typeof v.kind === 'string') ? v.kind : KINDS.OPAQUE;
  if (handlers && typeof handlers[kind] === 'function') {
    return handlers[kind](v);
  }
  if (handlers && typeof handlers._ === 'function') {
    return handlers._(v);
  }
  throw new Error('ValueView.match: unhandled Value kind `' + kind + '`');
}

// Public Trace projection of an internal abstract `Value`:
// - Maps nullish / `bottom` to a minimal public `opaque` value.
// - Iteratively strips private engine implementation fields (`INTERNAL_VALUE_KEYS`)
//   across nested `disjunct.variants`, snapped object `.props`/`.entries`, and
//   `resolutionValue`/`rejectionValue` without mutating the input (cycle-safe).
const _projectedLeafCache = new WeakMap();

function hasInternalKey(obj) {
  for (const k in obj) {
    if (Object.prototype.hasOwnProperty.call(obj, k) && INTERNAL_VALUE_KEYS.has(k)) return true;
  }
  return false;
}

function remapProvenance(provs, inlineOrigin) {
  if (!inlineOrigin || !Array.isArray(provs) || provs.length === 0) return provs;
  let changed = false;
  for (let i = 0; i < provs.length; i++) {
    const p = provs[i];
    if (p && p.file && inlineOrigin[p.file]) { changed = true; break; }
  }
  if (!changed) return provs;
  const out = new Array(provs.length);
  for (let i = 0; i < provs.length; i++) {
    const p = provs[i];
    out[i] = (p && p.file && inlineOrigin[p.file])
      ? Object.freeze(Object.assign({}, p, { file: inlineOrigin[p.file] }))
      : p;
  }
  return Object.freeze(out);
}

function projectValue(v, inlineOrigin) {
  if (!v || typeof v !== 'object' || v.kind === KINDS.BOTTOM) {
    return { kind: KINDS.OPAQUE, assumptionIds: [], provenance: [] };
  }
  const hasOriginMap = !!(inlineOrigin && typeof inlineOrigin === 'object');
  if (v.kind === KINDS.TOP) {
    const remappedTopProv = hasOriginMap ? remapProvenance(v.provenance, inlineOrigin) : v.provenance;
    if (remappedTopProv === v.provenance) {
      const cachedTop = _projectedLeafCache.get(v);
      if (cachedTop !== undefined) return cachedTop;
    }
    const outTop = Object.freeze({
      kind: KINDS.OPAQUE,
      assumptionIds: Array.isArray(v.assumptionIds) ? v.assumptionIds : [],
      provenance: Array.isArray(remappedTopProv) ? remappedTopProv : [],
      labels: v.labels,
    });
    if (remappedTopProv === v.provenance && Object.isFrozen(v)) _projectedLeafCache.set(v, outTop);
    return outTop;
  }
  if (v.kind !== KINDS.DISJUNCT && !v.props && !v.entries &&
      !v.resolutionValue && !v.rejectionValue && !v.blobContent &&
      !v.anyElement && !v.anyEntryValue && !v.anyEntryKey) {
    const remappedLeafProv = hasOriginMap ? remapProvenance(v.provenance, inlineOrigin) : v.provenance;
    const provChanged = remappedLeafProv !== v.provenance;
    if (!provChanged) {
      const cachedLeaf = _projectedLeafCache.get(v);
      if (cachedLeaf !== undefined) return cachedLeaf;
    }
    let outLeaf = v;
    if (provChanged || hasInternalKey(v)) {
      const stripped = {};
      for (const k in v) {
        if (Object.prototype.hasOwnProperty.call(v, k) && !INTERNAL_VALUE_KEYS.has(k)) {
          stripped[k] = k === 'provenance' ? remappedLeafProv : v[k];
        }
      }
      outLeaf = Object.freeze(stripped);
    }
    if (!provChanged && Object.isFrozen(v)) _projectedLeafCache.set(v, outLeaf);
    return outLeaf;
  }
  const hasInternal = hasInternalKey;
  const memo = new WeakMap();
  const visiting = new WeakSet();
  const stack = [{ node: v, phase: 0 }];

  while (stack.length > 0) {
    const fr = stack[stack.length - 1];
    const cur = fr.node;
    if (!cur || typeof cur !== 'object') {
      stack.pop();
      continue;
    }
    if (memo.has(cur)) {
      stack.pop();
      continue;
    }
    if (cur.kind === KINDS.BOTTOM) {
      memo.set(cur, { kind: KINDS.OPAQUE, assumptionIds: [], provenance: [] });
      stack.pop();
      continue;
    }
    if (cur.kind === KINDS.TOP) {
      const tp = hasOriginMap ? remapProvenance(cur.provenance, inlineOrigin) : cur.provenance;
      memo.set(cur, Object.freeze({
        kind: KINDS.OPAQUE,
        assumptionIds: Array.isArray(cur.assumptionIds) ? cur.assumptionIds : [],
        provenance: Array.isArray(tp) ? tp : [],
        labels: cur.labels,
      }));
      stack.pop();
      continue;
    }
    if (fr.phase === 0) {
      fr.phase = 1;
      visiting.add(cur);
      if (cur.kind === KINDS.DISJUNCT && Array.isArray(cur.variants)) {
        for (let i = cur.variants.length - 1; i >= 0; i--) {
          const ch = cur.variants[i];
          if (ch && typeof ch === 'object' && !memo.has(ch) && !visiting.has(ch)) {
            stack.push({ node: ch, phase: 0 });
          }
        }
      }
      if (cur.props && typeof cur.props === 'object') {
        const pKeys = Object.keys(cur.props);
        for (let i = pKeys.length - 1; i >= 0; i--) {
          const ch = cur.props[pKeys[i]];
          if (ch && typeof ch === 'object' && !memo.has(ch) && !visiting.has(ch)) {
            stack.push({ node: ch, phase: 0 });
          }
        }
      }
      if (Array.isArray(cur.entries)) {
        for (let i = cur.entries.length - 1; i >= 0; i--) {
          const ent = cur.entries[i];
          const ch = ent && ent.value;
          if (ch && typeof ch === 'object' && !memo.has(ch) && !visiting.has(ch)) {
            stack.push({ node: ch, phase: 0 });
          }
        }
      }
      if (cur.resolutionValue && typeof cur.resolutionValue === 'object' &&
          !memo.has(cur.resolutionValue) && !visiting.has(cur.resolutionValue)) {
        stack.push({ node: cur.resolutionValue, phase: 0 });
      }
      if (cur.rejectionValue && typeof cur.rejectionValue === 'object' &&
          !memo.has(cur.rejectionValue) && !visiting.has(cur.rejectionValue)) {
        stack.push({ node: cur.rejectionValue, phase: 0 });
      }
      if (cur.blobContent && typeof cur.blobContent === 'object' &&
          !memo.has(cur.blobContent) && !visiting.has(cur.blobContent)) {
        stack.push({ node: cur.blobContent, phase: 0 });
      }
      if (cur.anyElement && typeof cur.anyElement === 'object' &&
          !memo.has(cur.anyElement) && !visiting.has(cur.anyElement)) {
        stack.push({ node: cur.anyElement, phase: 0 });
      }
      if (cur.anyEntryValue && typeof cur.anyEntryValue === 'object' &&
          !memo.has(cur.anyEntryValue) && !visiting.has(cur.anyEntryValue)) {
        stack.push({ node: cur.anyEntryValue, phase: 0 });
      }
      if (cur.anyEntryKey && typeof cur.anyEntryKey === 'object' &&
          !memo.has(cur.anyEntryKey) && !visiting.has(cur.anyEntryKey)) {
        stack.push({ node: cur.anyEntryKey, phase: 0 });
      }
      continue;
    }

    stack.pop();
    visiting.delete(cur);
    const nextProv = hasOriginMap ? remapProvenance(cur.provenance, inlineOrigin) : cur.provenance;
    let changed = hasInternal(cur) || nextProv !== cur.provenance;

    let nextVariants = cur.variants;
    if (cur.kind === KINDS.DISJUNCT && Array.isArray(cur.variants)) {
      const arr = new Array(cur.variants.length);
      let vChanged = false;
      for (let i = 0; i < cur.variants.length; i++) {
        const raw = cur.variants[i];
        const proj = (raw && typeof raw === 'object' && memo.has(raw)) ? memo.get(raw) : raw;
        if (proj !== raw) vChanged = true;
        arr[i] = proj;
      }
      if (vChanged) {
        nextVariants = Object.freeze(arr);
        changed = true;
      }
    }

    let nextProps = cur.props;
    if (cur.props && typeof cur.props === 'object') {
      const pKeys = Object.keys(cur.props);
      let pChanged = false;
      const np = Object.create(null);
      for (let i = 0; i < pKeys.length; i++) {
        const pk = pKeys[i];
        const raw = cur.props[pk];
        const proj = (raw && typeof raw === 'object' && memo.has(raw)) ? memo.get(raw) : raw;
        if (proj !== raw) pChanged = true;
        np[pk] = proj;
      }
      if (pChanged) {
        nextProps = Object.freeze(np);
        changed = true;
      }
    }

    let nextEntries = cur.entries;
    if (Array.isArray(cur.entries)) {
      let eChanged = false;
      const ne = new Array(cur.entries.length);
      for (let i = 0; i < cur.entries.length; i++) {
        const ent = cur.entries[i];
        const raw = ent && ent.value;
        const proj = (raw && typeof raw === 'object' && memo.has(raw)) ? memo.get(raw) : raw;
        if (ent && proj !== raw) {
          eChanged = true;
          ne[i] = Object.freeze({ key: ent.key, value: proj });
        } else {
          ne[i] = ent;
        }
      }
      if (eChanged) {
        nextEntries = Object.freeze(ne);
        changed = true;
      }
    }

    let nextRes = cur.resolutionValue;
    if (cur.resolutionValue && typeof cur.resolutionValue === 'object' && memo.has(cur.resolutionValue)) {
      const proj = memo.get(cur.resolutionValue);
      if (proj !== cur.resolutionValue) { nextRes = proj; changed = true; }
    }
    let nextRej = cur.rejectionValue;
    if (cur.rejectionValue && typeof cur.rejectionValue === 'object' && memo.has(cur.rejectionValue)) {
      const proj = memo.get(cur.rejectionValue);
      if (proj !== cur.rejectionValue) { nextRej = proj; changed = true; }
    }
    let nextBlob = cur.blobContent;
    if (cur.blobContent && typeof cur.blobContent === 'object' && memo.has(cur.blobContent)) {
      const proj = memo.get(cur.blobContent);
      if (proj !== cur.blobContent) { nextBlob = proj; changed = true; }
    }
    let nextAnyElem = cur.anyElement;
    if (cur.anyElement && typeof cur.anyElement === 'object' && memo.has(cur.anyElement)) {
      const proj = memo.get(cur.anyElement);
      if (proj !== cur.anyElement) { nextAnyElem = proj; changed = true; }
    }
    let nextAnyEntVal = cur.anyEntryValue;
    if (cur.anyEntryValue && typeof cur.anyEntryValue === 'object' && memo.has(cur.anyEntryValue)) {
      const proj = memo.get(cur.anyEntryValue);
      if (proj !== cur.anyEntryValue) { nextAnyEntVal = proj; changed = true; }
    }
    let nextAnyEntKey = cur.anyEntryKey;
    if (cur.anyEntryKey && typeof cur.anyEntryKey === 'object' && memo.has(cur.anyEntryKey)) {
      const proj = memo.get(cur.anyEntryKey);
      if (proj !== cur.anyEntryKey) { nextAnyEntKey = proj; changed = true; }
    }

    if (!changed) {
      memo.set(cur, cur);
    } else {
      const out = {};
      for (const k in cur) {
        if (!Object.prototype.hasOwnProperty.call(cur, k)) continue;
        if (INTERNAL_VALUE_KEYS.has(k)) continue;
        if (k === 'variants') out[k] = nextVariants;
        else if (k === 'props') out[k] = nextProps;
        else if (k === 'entries') out[k] = nextEntries;
        else if (k === 'provenance') out[k] = nextProv;
        else if (k === 'resolutionValue') out[k] = nextRes;
        else if (k === 'rejectionValue') out[k] = nextRej;
        else if (k === 'blobContent') out[k] = nextBlob;
        else if (k === 'anyElement') out[k] = nextAnyElem;
        else if (k === 'anyEntryValue') out[k] = nextAnyEntVal;
        else if (k === 'anyEntryKey') out[k] = nextAnyEntKey;
        else out[k] = cur[k];
      }
      memo.set(cur, Object.freeze(out));
    }
  }
  return memo.has(v) ? memo.get(v) : v;
}

// Returns true when every non-bottom variant of `v` carries a taint-facts
// proof that the URL resolves to the document's own origin (`U:same-origin`,
// established by `u.origin === location.origin`).
function isSameOriginProven(v) {
  if (!v || typeof v !== 'object') return false;
  const vs = variants(v);
  if (vs.length === 0) return false;
  let sawAny = false;
  for (let i = 0; i < vs.length; i++) {
    const u = vs[i];
    if (!u || u.kind === KINDS.BOTTOM) continue;
    sawAny = true;
    const sf = u.sanitizedFor;
    const has = sf instanceof Set
      ? sf.has('U:same-origin')
      : (Array.isArray(sf) && sf.indexOf('U:same-origin') >= 0);
    if (!has) return false;
  }
  return sawAny;
}

module.exports = Object.freeze({
  KINDS,
  INTERNAL_VALUE_KEYS: PUBLIC_INTERNAL_VALUE_KEYS,
  variants,
  isUnknown,
  asConcrete,
  concretePrimitives,
  concreteStrings,
  labels,
  assumptionIds,
  isTainted,
  typeNames,
  hasType,
  formulaExpr,
  concatPattern,
  isSameOriginProven,
  hasSafeCssHoles,
  hasNoCssResources,
  entries,
  dynamicEntries,
  blobContent,
  anyElement,
  prop,
  props,
  isAlwaysCallable,
  mayBeStringCode,
  match,
  projectValue,
});

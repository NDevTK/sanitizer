// external.js — opt-in external script / ES module resolution and fetching.
//
// Core invariant: `analyze()` NEVER performs network I/O by default.
// Unresolved `<script src="...">` tags and static ES `import` / `export ... from`
// specifiers are recorded in `trace.htmlResources.scripts` and raise a
// `REASONS.EXTERNAL_MODULE` soundness assumption.
//
// Callers may opt into fetching external scripts via:
//   * `options.fetchExternal`:
//       - `true`  → fetch `http:` / `https:` URLs using `globalThis.fetch`
//       - `{ baseUrl?, allowOrigins?, fetch?, timeoutMs?, headers?, credentials? }`
//           * `baseUrl`:      base URL for resolving relative `/app.js` / `./app.js`
//                             (defaults to `options.contextUrl` when provided)
//           * `allowOrigins`: `'same-origin'` (relative to `baseUrl`/`contextUrl`)
//                             or `string[]` of allowed origins (e.g. `['https://cdn.example']`)
//           * `fetch`:        custom fetch implementation (defaults to `globalThis.fetch`)
//           * `timeoutMs`:    per-request abort timeout in ms (default `10000`, `0` disables)
//           * `headers`:      optional request headers object
//           * `credentials`:  optional Fetch credentials mode (`'omit' | 'same-origin' | 'include'`)
//   * `options.loadExternal(specifier, info)`:
//       - custom async/sync loader returning `string`, `{ source, url? }`, or `null`
//
// Strictly catch-free (Promise `.then(onOk, onErr)` at the I/O boundary) so
// engine invariants in `no-caps.test.js` hold without exception. Every failed
// or disallowed fetch surfaces as `{ status: 'fetch-failed' | 'external', error }`
// and raises `REASONS.EXTERNAL_MODULE`.

'use strict';

const { parseJsonSafe } = require('./json-safe.js');

const HTTP_URL_RE = /^https?:\/\/[^\s"'<>]+$/i;
const PROTO_REL_RE = /^\/\/[^\s"'<>]+$/;
const ANY_SCHEME_RE = /^[a-z][a-z0-9+.-]*:/i;
const REDIRECT_STATUSES = new Set([301, 302, 303, 307, 308]);
const DEFAULT_MAX_BYTES = 20 * 1024 * 1024;
const DEFAULT_MAX_REDIRECTS = 5;

function loadNodeFsModules() {
  if (typeof process === 'undefined' || !process.versions || !process.versions.node) return null;
  if (typeof require !== 'function') return null;
  const fs = require('fs');
  const path = require('path');
  if (!fs || !fs.promises || !path || typeof path.resolve !== 'function') return null;
  return { fs, path };
}

function normalizePosixPath(p) {
  const parts = String(p || '').replace(/\\/g, '/').split('/');
  const out = [];
  for (let i = 0; i < parts.length; i++) {
    const seg = parts[i];
    if (!seg || seg === '.') continue;
    if (seg === '..') {
      if (out.length > 0) out.pop();
    } else {
      out.push(seg);
    }
  }
  return out.join('/');
}

function parseNodePackageSpecifier(spec) {
  if (typeof spec !== 'string' || !spec) return null;
  if (spec.startsWith('./') || spec.startsWith('../') || spec.startsWith('/') ||
      spec.startsWith('#') || ANY_SCHEME_RE.test(spec)) {
    return null;
  }
  const norm = spec.replace(/\\/g, '/');
  if (norm.startsWith('@')) {
    const s1 = norm.indexOf('/');
    if (s1 <= 1) return null;
    const s2 = norm.indexOf('/', s1 + 1);
    if (s2 < 0) return { pkgName: norm, subpath: '' };
    return { pkgName: norm.slice(0, s2), subpath: norm.slice(s2 + 1) };
  }
  const s1 = norm.indexOf('/');
  if (s1 < 0) return { pkgName: norm, subpath: '' };
  return { pkgName: norm.slice(0, s1), subpath: norm.slice(s1 + 1) };
}

function nodeModulesAncestorDirs(fromFile) {
  const norm = String(fromFile || '').replace(/\\/g, '/').replace(/^\/+/, '');
  const dirParts = norm.split('/').slice(0, -1).filter(Boolean);
  const dirs = [];
  for (let i = dirParts.length; i >= 0; i--) {
    if (i > 0 && dirParts[i - 1] === 'node_modules') continue;
    const prefix = dirParts.slice(0, i).join('/');
    dirs.push(prefix ? (prefix + '/node_modules') : 'node_modules');
  }
  return dirs;
}

// Resolve a Node.js `package.json` `exports` target for `subpathKey` (e.g.
// `.` or `./sub`) under `condition` (`'require'` or `'import'`). Strictly
// iterative with cycle detection. Returns a matched relative string target or null.
function resolvePackageExportsTarget(exportsField, subpathKey, condition) {
  if (exportsField == null) return null;
  const activeConds = new Set(['node', condition === 'import' ? 'import' : 'require', 'default']);

  const unwrapTarget = (entry) => {
    const stack = [entry];
    const seen = new WeakSet();
    while (stack.length > 0) {
      const cur = stack.pop();
      if (typeof cur === 'string') return cur;
      if (!cur || typeof cur !== 'object') continue;
      if (seen.has(cur)) continue;
      seen.add(cur);
      if (Array.isArray(cur)) {
        for (let i = cur.length - 1; i >= 0; i--) stack.push(cur[i]);
        continue;
      }
      const keys = Object.keys(cur);
      // Push matching conditions in reverse so the FIRST matching condition in
      // object key order wins (matching Node's package-exports spec).
      for (let i = keys.length - 1; i >= 0; i--) {
        if (activeConds.has(keys[i])) stack.push(cur[keys[i]]);
      }
    }
    return null;
  };

  if (typeof exportsField === 'string' || Array.isArray(exportsField)) {
    return subpathKey === '.' ? unwrapTarget(exportsField) : null;
  }
  if (typeof exportsField !== 'object') return null;

  const topKeys = Object.keys(exportsField);
  if (topKeys.length === 0) return null;
  const isSubpathMap = topKeys.some(k => k.startsWith('.') || k.startsWith('#'));
  if (!isSubpathMap) {
    return subpathKey === '.' ? unwrapTarget(exportsField) : null;
  }

  if (Object.prototype.hasOwnProperty.call(exportsField, subpathKey)) {
    return unwrapTarget(exportsField[subpathKey]);
  }

  // Wildcard subpath patterns (`"./*": "./dist/*.js"`, `"#internal/*": "./src/*.js"`), longest prefix match.
  let bestKey = null;
  let bestStar = -1;
  let bestMatch = null;
  for (let i = 0; i < topKeys.length; i++) {
    const pat = topKeys[i];
    const star = pat.indexOf('*');
    if (star < 0 || pat.indexOf('*', star + 1) >= 0) continue;
    const pre = pat.slice(0, star);
    const suf = pat.slice(star + 1);
    if (subpathKey.length >= pre.length + suf.length &&
        subpathKey.startsWith(pre) && subpathKey.endsWith(suf)) {
      if (bestKey === null || pre.length > bestStar ||
          (pre.length === bestStar && pat.length > bestKey.length)) {
        bestKey = pat;
        bestStar = pre.length;
        bestMatch = subpathKey.slice(pre.length, subpathKey.length - suf.length);
      }
    }
  }
  if (bestKey !== null) {
    const rawTarget = unwrapTarget(exportsField[bestKey]);
    if (typeof rawTarget === 'string') {
      return rawTarget.replace(/\*/g, bestMatch);
    }
  }
  return null;
}

function resolveCandidateFromBase(base, hasFile, allowJson) {
  if (!base) return null;
  const exts = ['', '.js', '.mjs', '.cjs'];
  if (allowJson) exts.push('.json');
  for (let i = 0; i < exts.length; i++) {
    const c = base + exts[i];
    if (hasFile(c)) return c;
  }
  const idxExts = ['/index.js', '/index.mjs', '/index.cjs'];
  if (allowJson) idxExts.push('/index.json');
  for (let i = 0; i < idxExts.length; i++) {
    const c = base + idxExts[i];
    if (hasFile(c)) return c;
  }
  return null;
}

function resolveDirectoryEntryInMemory(dirBase, hasFile, readJson, opts) {
  const allowJson = !!(opts && opts.allowJson);
  const cond = (opts && opts.condition) || 'require';
  if (readJson) {
    const pkg = readJson(dirBase + '/package.json');
    if (pkg && typeof pkg === 'object' && !Array.isArray(pkg)) {
      const fields = cond === 'import' ? ['module', 'main'] : ['main'];
      for (let fi = 0; fi < fields.length; fi++) {
        const entry = pkg[fields[fi]];
        if (typeof entry === 'string' && entry.trim()) {
          if (/\.node$/i.test(entry.trim())) return null;
          const targetBase = normalizePosixPath(dirBase + '/' + entry.trim());
          const hit = resolveCandidateFromBase(targetBase, hasFile, allowJson);
          if (hit) return hit;
        }
      }
    }
  }
  const idxExts = ['/index.js', '/index.mjs', '/index.cjs'];
  if (allowJson) idxExts.push('/index.json');
  for (let i = 0; i < idxExts.length; i++) {
    const c = dirBase + idxExts[i];
    if (hasFile(c)) return c;
  }
  return null;
}

function resolveNodePackageInMemory(fromFile, specifier, hasFile, readJson, opts) {
  const parsed = parseNodePackageSpecifier(specifier);
  if (!parsed) return null;
  const allowJson = !!(opts && opts.allowJson);
  const cond = (opts && opts.condition) || 'require';
  const nmDirs = nodeModulesAncestorDirs(fromFile);
  for (let ni = 0; ni < nmDirs.length; ni++) {
    const pkgDir = nmDirs[ni] + '/' + parsed.pkgName;
    const pkg = readJson ? readJson(pkgDir + '/package.json') : null;
    if (pkg && typeof pkg === 'object' && !Array.isArray(pkg) &&
        Object.prototype.hasOwnProperty.call(pkg, 'exports')) {
      const subKey = parsed.subpath ? ('./' + parsed.subpath) : '.';
      const expTarget = resolvePackageExportsTarget(pkg.exports, subKey, cond);
      if (typeof expTarget === 'string' && expTarget.trim() && !/\.node$/i.test(expTarget.trim())) {
        const targetBase = normalizePosixPath(pkgDir + '/' + expTarget.trim());
        const hit = resolveCandidateFromBase(targetBase, hasFile, allowJson);
        if (hit) return hit;
      }
      // Package defines `exports`: do not bypass exports encapsulation for this pkgDir.
      continue;
    }
    if (!parsed.subpath) {
      const hit = resolveDirectoryEntryInMemory(pkgDir, hasFile, readJson, opts);
      if (hit) return hit;
    } else {
      if (/\.node$/i.test(parsed.subpath)) continue;
      const targetBase = normalizePosixPath(pkgDir + '/' + parsed.subpath);
      const fileExts = ['', '.js', '.mjs', '.cjs'];
      if (allowJson) fileExts.push('.json');
      for (let i = 0; i < fileExts.length; i++) {
        if (hasFile(targetBase + fileExts[i])) return targetBase + fileExts[i];
      }
      const dirHit = resolveDirectoryEntryInMemory(targetBase, hasFile, readJson, opts);
      if (dirHit) return dirHit;
    }
  }
  return null;
}

// Resolve Node.js `package.json#imports` (`#subpath`) by walking upward from
// `fromFile` to the nearest `package.json` (per PACKAGE_IMPORTS_RESOLVE).
function resolvePackageImportsInMemory(fromFile, specifier, hasFile, readJson, opts) {
  if (typeof specifier !== 'string' || !specifier.startsWith('#') || !readJson) return null;
  const allowJson = !!(opts && opts.allowJson);
  const cond = (opts && opts.condition) || 'require';
  const norm = String(fromFile || '').replace(/\\/g, '/').replace(/^\/+/, '');
  const dirParts = norm.split('/').slice(0, -1).filter(Boolean);
  for (let i = dirParts.length; i >= 0; i--) {
    const pkgDir = dirParts.slice(0, i).join('/');
    const pkgJsonPath = pkgDir ? (pkgDir + '/package.json') : 'package.json';
    const pkg = readJson(pkgJsonPath);
    if (!pkg) continue;
    // Nearest package.json wins per Node.js spec.
    if (!pkg.imports || typeof pkg.imports !== 'object') return null;
    const target = resolvePackageExportsTarget(pkg.imports, specifier, cond);
    if (typeof target !== 'string' || !target.trim() || /\.node$/i.test(target.trim())) return null;
    const trimmed = target.trim();
    if (trimmed.startsWith('./') || trimmed.startsWith('../')) {
      const targetBase = normalizePosixPath((pkgDir ? (pkgDir + '/') : '') + trimmed);
      return resolveCandidateFromBase(targetBase, hasFile, allowJson);
    }
    return resolveNodePackageInMemory(pkgDir ? (pkgDir + '/package.json') : 'package.json', trimmed, hasFile, readJson, opts);
  }
  return null;
}

function isValidPort(port) {
  return port === '' || (/^\d{1,5}$/.test(port) && Number(port) <= 65535);
}

function isValidIPv4(addr) {
  const parts = addr.split('.');
  if (parts.length !== 4) return false;
  for (let i = 0; i < 4; i++) {
    if (!/^(?:0|[1-9]\d{0,2})$/.test(parts[i]) || Number(parts[i]) > 255) return false;
  }
  return true;
}

function isValidIPv6(addr) {
  if (!addr || !/^[0-9a-fA-F:.]+$/.test(addr)) return false;
  const halves = addr.split('::');
  if (halves.length > 2) return false;
  if (halves.length === 1) {
    if (addr.startsWith(':') || addr.endsWith(':')) return false;
  } else {
    if (halves[0].startsWith(':') || halves[0].endsWith(':') ||
        halves[1].startsWith(':') || halves[1].endsWith(':')) {
      return false;
    }
  }
  const left = halves[0] ? halves[0].split(':') : [];
  const right = halves.length === 2 && halves[1] ? halves[1].split(':') : [];
  let groups = 0;
  for (let i = 0; i < left.length; i++) {
    const seg = left[i];
    if (seg.indexOf('.') >= 0) {
      if (halves.length !== 1 || i !== left.length - 1 || !isValidIPv4(seg)) return false;
      groups += 2;
    } else if (/^[0-9a-fA-F]{1,4}$/.test(seg)) {
      groups += 1;
    } else {
      return false;
    }
  }
  for (let i = 0; i < right.length; i++) {
    const seg = right[i];
    if (seg.indexOf('.') >= 0) {
      if (i !== right.length - 1 || !isValidIPv4(seg)) return false;
      groups += 2;
    } else if (/^[0-9a-fA-F]{1,4}$/.test(seg)) {
      groups += 1;
    } else {
      return false;
    }
  }
  return halves.length === 1 ? groups === 8 : groups < 8;
}

function isSafeHttpUrlInput(s) {
  if (typeof s !== 'string' || !/^https?:\/\//i.test(s)) return false;
  if (/[\x00-\x20\x7f"'<>]/.test(s)) return false;
  const schemeEnd = s.indexOf('://') + 3;
  let authEnd = s.length;
  for (let i = schemeEnd; i < s.length; i++) {
    const ch = s.charCodeAt(i);
    if (ch === 47 || ch === 92 || ch === 63 || ch === 35) { authEnd = i; break; }
  }
  const authority = s.slice(schemeEnd, authEnd);
  if (!authority) return false;
  const atIdx = authority.lastIndexOf('@');
  const hostPort = atIdx >= 0 ? authority.slice(atIdx + 1) : authority;
  if (!hostPort) return false;
  if (hostPort.charCodeAt(0) === 91) {
    const closeIdx = hostPort.indexOf(']');
    if (closeIdx < 0) return false;
    if (!isValidIPv6(hostPort.slice(1, closeIdx))) return false;
    const rest = hostPort.slice(closeIdx + 1);
    if (rest.length === 0) return true;
    return rest.charCodeAt(0) === 58 && isValidPort(rest.slice(1));
  }
  if (hostPort.indexOf('[') >= 0 || hostPort.indexOf(']') >= 0) return false;
  const colonIdx = hostPort.indexOf(':');
  if (colonIdx >= 0) {
    if (hostPort.indexOf(':', colonIdx + 1) >= 0) return false;
    if (!isValidPort(hostPort.slice(colonIdx + 1))) return false;
  }
  const host = colonIdx >= 0 ? hostPort.slice(0, colonIdx) : hostPort;
  if (!host || !/^[A-Za-z0-9._-]+$/.test(host)) return false;
  const trimmedHost = host.endsWith('.') ? host.slice(0, -1) : host;
  if (!trimmedHost) return false;
  const labels = trimmedHost.split('.');
  for (let i = 0; i < labels.length; i++) {
    if (/^xn--/i.test(labels[i])) return false;
  }
  const lastLabel = labels[labels.length - 1];
  if (/^(?:0x[0-9a-f]*|\d+)$/i.test(lastLabel)) {
    return isValidIPv4(trimmedHost);
  }
  return true;
}

function safeParseUrl(raw, base) {
  if (typeof raw !== 'string') return null;
  const s = raw.trim();
  if (!s) return null;
  if (typeof URL === 'undefined') return null;
  if (typeof URL.canParse === 'function') {
    if (base != null) {
      return URL.canParse(s, base) ? new URL(s, base) : null;
    }
    return URL.canParse(s) ? new URL(s) : null;
  }
  // Fallback for runtimes without `URL.canParse`: validate authority,
  // bracketed IPv6, and port syntax strictly before invoking `new URL`.
  if (base != null) {
    const baseStr = String(base).trim();
    if (!isSafeHttpUrlInput(baseStr)) return null;
    if (/[\x00-\x20\x7f"'<>]/.test(s)) return null;
    if (/^[/\\]{2}/.test(s)) {
      if (!isSafeHttpUrlInput('https://' + s.slice(2))) return null;
    } else if (ANY_SCHEME_RE.test(s)) {
      if (!isSafeHttpUrlInput(s)) return null;
    }
    return new URL(s, baseStr);
  }
  if (isSafeHttpUrlInput(s)) {
    return new URL(s);
  }
  return null;
}

function isHttpUrl(s) {
  return typeof s === 'string' && HTTP_URL_RE.test(s.trim());
}

function isHttpProtocol(u) {
  return !!(u && (u.protocol === 'http:' || u.protocol === 'https:'));
}

// Resolve a `<script src>` or ES module specifier to an absolute http(s) URL
// when possible, given the referencing file (`fromFile`) and optional `baseUrl`.
// Per the HTML / ES module specs:
//   * HTML `<script src="app.js">` treats bare relative paths as URLs relative
//     to `baseUrl`.
//   * ES `import` / `export ... from` ONLY treats `./`, `../`, `/`, `//`, and
//     `http(s)://` as URLs — bare package specifiers like `'react'` or
//     `'my-ui-kit'` are NOT resolved against `baseUrl`.
function resolveExternalUrl(specifier, fromFile, baseUrl, kind) {
  if (typeof specifier !== 'string') return null;
  const raw = specifier.trim();
  if (!raw) return null;

  if (HTTP_URL_RE.test(raw)) {
    const u = safeParseUrl(raw);
    return isHttpProtocol(u) ? u.href : null;
  }
  if (PROTO_REL_RE.test(raw)) {
    const baseObj = safeParseUrl(isHttpUrl(fromFile) ? fromFile : baseUrl);
    const scheme = baseObj ? baseObj.protocol : 'https:';
    const u = safeParseUrl(scheme + raw);
    return isHttpProtocol(u) ? u.href : null;
  }
  // Reject non-http(s) explicit schemes (javascript:, data:, file:, blob:, etc.).
  if (ANY_SCHEME_RE.test(raw)) return null;

  // Bare ES/CJS module specifiers (`"react"`, `"lodash/get"`) are package names,
  // not relative URLs — do not resolve them against `baseUrl`.
  if ((kind === 'es-import' || kind === 'cjs-require') &&
      !raw.startsWith('./') && !raw.startsWith('../') && !raw.startsWith('/')) {
    return null;
  }

  // Relative / root-relative path: resolve against remote `fromFile` first,
  // then against explicit `baseUrl`.
  const effectiveBase = isHttpUrl(fromFile) ? fromFile : baseUrl;
  if (effectiveBase) {
    const u = safeParseUrl(raw, effectiveBase);
    return isHttpProtocol(u) ? u.href : null;
  }
  return null;
}

function normalizeAllowedOrigins(allowOrigins, baseUrl) {
  if (allowOrigins == null || allowOrigins === false) return null;
  if (allowOrigins === 'same-origin') {
    const baseObj = safeParseUrl(baseUrl);
    return (isHttpProtocol(baseObj) && baseObj.origin !== 'null')
      ? new Set([baseObj.origin])
      : new Set();
  }
  if (typeof allowOrigins === 'string') {
    const u = safeParseUrl(allowOrigins);
    return (isHttpProtocol(u) && u.origin !== 'null')
      ? new Set([u.origin])
      : new Set();
  }
  if (Array.isArray(allowOrigins) || allowOrigins instanceof Set) {
    const out = new Set();
    for (const item of allowOrigins) {
      const u = safeParseUrl(item);
      if (isHttpProtocol(u) && u.origin !== 'null') out.add(u.origin);
    }
    return out;
  }
  return new Set();
}

function cancelBodyQuietly(resp) {
  if (resp && resp.body && typeof resp.body.cancel === 'function') {
    Promise.resolve().then(() => resp.body.cancel()).then(null, () => {});
  }
}

function createAbortError(signal) {
  const reason = signal && signal.reason;
  if (reason instanceof Error && reason.name === 'AbortError') return reason;
  const msg = reason != null ? ('The operation was aborted: ' + String(reason)) : 'The operation was aborted';
  const err = new Error(msg);
  err.name = 'AbortError';
  err.code = 'ABORT_ERR';
  return err;
}

function checkAborted(signal) {
  if (signal && signal.aborted) {
    throw createAbortError(signal);
  }
}

function readResponseTextBounded(resp, maxBytes, signal) {
  checkAborted(signal);
  const limitActive = maxBytes > 0 && Number.isFinite(maxBytes);
  if (limitActive && resp.body && typeof resp.body.getReader === 'function' &&
      typeof TextDecoder !== 'undefined') {
    const reader = resp.body.getReader();
    const decoder = new TextDecoder('utf-8');
    let totalBytes = 0;
    let text = '';
    const pump = () => {
      if (signal && signal.aborted) {
        return Promise.resolve().then(() => reader.cancel()).then(
          () => { throw createAbortError(signal); },
          () => { throw createAbortError(signal); }
        );
      }
      return reader.read().then((chunk) => {
        if (signal && signal.aborted) {
          return Promise.resolve().then(() => reader.cancel()).then(
            () => { throw createAbortError(signal); },
            () => { throw createAbortError(signal); }
          );
        }
        if (chunk.done) {
          text += decoder.decode();
          return { tooLarge: false, text };
        }
        const val = chunk.value;
        const len = val ? (val.byteLength != null ? val.byteLength : val.length) : 0;
        totalBytes += len;
        if (totalBytes > maxBytes) {
          return Promise.resolve().then(() => reader.cancel()).then(
            () => ({ tooLarge: true, bytes: totalBytes }),
            () => ({ tooLarge: true, bytes: totalBytes })
          );
        }
        if (val) text += decoder.decode(val, { stream: true });
        return pump();
      });
    };
    return pump();
  }
  return Promise.resolve(resp.text()).then((raw) => {
    checkAborted(signal);
    const text = typeof raw === 'string' ? raw : String(raw || '');
    if (limitActive) {
      const byteLen = typeof Buffer !== 'undefined' && typeof Buffer.byteLength === 'function'
        ? Buffer.byteLength(text, 'utf8')
        : text.length;
      if (byteLen > maxBytes) return { tooLarge: true, bytes: byteLen };
    }
    return { tooLarge: false, text };
  });
}

function createExternalLoader(options, sharedCache, profiler) {
  const opts = options || {};
  const signal = opts.signal != null ? opts.signal : null;
  if (signal !== null && (typeof signal !== 'object' || typeof signal.aborted !== 'boolean')) {
    throw new TypeError('external: options.signal must be an AbortSignal');
  }
  const loadExternal = typeof opts.loadExternal === 'function' ? opts.loadExternal : null;
  const fetchCfg = opts.fetchExternal;
  const fetchEnabled = !!(fetchCfg && fetchCfg !== false);
  const fetchObj = (fetchCfg && typeof fetchCfg === 'object') ? fetchCfg : {};
  const isNodePlatform = opts.platform === 'node';
  const nodeFs = (isNodePlatform && fetchEnabled) ? loadNodeFsModules() : null;
  const nodeRootDir = nodeFs
    ? nodeFs.path.resolve(fetchObj.rootDir || opts.rootDir || process.cwd())
    : null;
  const allowOutsideRoot = !!fetchObj.allowOutsideRoot;

  const baseUrl = fetchObj.baseUrl || opts.contextUrl || null;
  const allowOrigins = normalizeAllowedOrigins(fetchObj.allowOrigins, baseUrl);
  const timeoutMs = fetchObj.timeoutMs != null ? Number(fetchObj.timeoutMs) : 10000;
  const maxBytes = fetchObj.maxBytes != null ? Number(fetchObj.maxBytes) : DEFAULT_MAX_BYTES;
  const maxRedirects = fetchObj.maxRedirects != null
    ? Math.max(0, Number(fetchObj.maxRedirects) | 0)
    : DEFAULT_MAX_REDIRECTS;
  const headers = fetchObj.headers || undefined;
  const credentials = fetchObj.credentials !== undefined ? fetchObj.credentials : 'omit';
  const customFetchFn = typeof fetchObj.fetch === 'function' ? fetchObj.fetch : null;
  const fetchImpl = customFetchFn ||
    (typeof globalThis !== 'undefined' && typeof globalThis.fetch === 'function'
      ? globalThis.fetch.bind(globalThis)
      : null);

  const enabled = !!(loadExternal || fetchEnabled);
  const cache = new Map();

  const getFnId = (fn) => {
    if (!sharedCache || typeof fn !== 'function') return 'global';
    let id = sharedCache.fnIds.get(fn);
    if (id == null) {
      id = ++sharedCache.nextFnId;
      sharedCache.fnIds.set(fn, id);
    }
    return String(id);
  };
  const allowOriginsKey = allowOrigins
    ? Array.from(allowOrigins).sort().join(',')
    : '*';
  const headersKey = headers && typeof headers === 'object'
    ? JSON.stringify(Object.keys(headers).sort().map((k) => [k, headers[k]]))
    : '';
  const fetchSharedPrefix = sharedCache
    ? ('fetch:' + getFnId(customFetchFn) + ':' + allowOriginsKey + ':' + maxBytes + ':' +
       maxRedirects + ':' + String(credentials) + ':' + headersKey + ':')
    : null;

  function fetchUrl(url) {
    checkAborted(signal);
    if (cache.has(url)) return cache.get(url);

    const parsed = safeParseUrl(url);
    if (!isHttpProtocol(parsed)) {
      const res = Promise.resolve({
        status: 'fetch-failed',
        resolvedUrl: url,
        source: null,
        error: 'disallowed URL protocol',
      });
      cache.set(url, res);
      return res;
    }
    if (allowOrigins && !allowOrigins.has(parsed.origin)) {
      const res = Promise.resolve({
        status: 'external',
        resolvedUrl: parsed.href,
        source: null,
        error: 'origin ' + parsed.origin + ' not in allowOrigins',
      });
      cache.set(url, res);
      return res;
    }
    if (!fetchImpl) {
      const res = Promise.resolve({
        status: 'fetch-failed',
        resolvedUrl: parsed.href,
        source: null,
        error: 'fetch() is not available in this runtime',
      });
      cache.set(url, res);
      return res;
    }

    const sharedKey = fetchSharedPrefix ? (fetchSharedPrefix + parsed.href) : null;
    if (sharedKey && sharedCache.map.has(sharedKey)) {
      if (profiler) profiler.cache.externalHits++;
      const hitP = Promise.resolve(sharedCache.map.get(sharedKey));
      cache.set(url, hitP);
      return hitP;
    }
    if (sharedKey && profiler) profiler.cache.externalMisses++;

    let controller = null;
    let timer = null;
    let onOuterAbort = null;
    const init = { method: 'GET', redirect: 'manual' };
    if (headers) init.headers = headers;
    if (credentials) init.credentials = credentials;
    if (timeoutMs > 0 && Number.isFinite(timeoutMs) &&
        typeof AbortController !== 'undefined' && typeof setTimeout === 'function') {
      controller = new AbortController();
      init.signal = controller.signal;
      timer = setTimeout(() => { controller.abort(); }, timeoutMs);
    }
    if (signal) {
      if (typeof AbortController !== 'undefined') {
        if (!controller) {
          controller = new AbortController();
          init.signal = controller.signal;
        }
        onOuterAbort = () => { controller.abort(signal.reason); };
        if (signal.aborted) {
          controller.abort(signal.reason);
        } else if (typeof signal.addEventListener === 'function') {
          signal.addEventListener('abort', onOuterAbort, { once: true });
        }
      } else {
        init.signal = signal;
      }
    }

    const cleanup = () => {
      if (timer != null && typeof clearTimeout === 'function') {
        clearTimeout(timer);
        timer = null;
      }
      if (signal && onOuterAbort && typeof signal.removeEventListener === 'function') {
        signal.removeEventListener('abort', onOuterAbort);
        onOuterAbort = null;
      }
    };

    const doFetchHop = (currentParsed, hops) => {
      return Promise.resolve().then(() => {
        checkAborted(signal);
        return fetchImpl(currentParsed.href, init);
      }).then(
        (resp) => {
          if (signal && signal.aborted) {
            cleanup();
            cancelBodyQuietly(resp);
            cache.delete(url);
            throw createAbortError(signal);
          }
          if (!resp) {
            cleanup();
            return {
              status: 'fetch-failed',
              resolvedUrl: currentParsed.href,
              source: null,
              error: 'invalid fetch response',
            };
          }
          if (resp.type === 'opaqueredirect') {
            cleanup();
            return {
              status: 'fetch-failed',
              resolvedUrl: currentParsed.href,
              source: null,
              error: 'opaque redirect blocked (unable to verify redirect target origin)',
            };
          }
          if (REDIRECT_STATUSES.has(resp.status)) {
            cancelBodyQuietly(resp);
            const loc = resp.headers && typeof resp.headers.get === 'function'
              ? resp.headers.get('location')
              : null;
            if (!loc) {
              cleanup();
              return {
                status: 'fetch-failed',
                resolvedUrl: currentParsed.href,
                source: null,
                error: 'HTTP ' + resp.status,
              };
            }
            if (hops >= maxRedirects) {
              cleanup();
              return {
                status: 'fetch-failed',
                resolvedUrl: currentParsed.href,
                source: null,
                error: 'too many redirects (exceeded ' + maxRedirects + ')',
              };
            }
            const nextParsed = safeParseUrl(loc, currentParsed.href);
            if (!isHttpProtocol(nextParsed)) {
              cleanup();
              return {
                status: 'fetch-failed',
                resolvedUrl: currentParsed.href,
                source: null,
                error: 'disallowed redirect URL protocol',
              };
            }
            if (allowOrigins && !allowOrigins.has(nextParsed.origin)) {
              cleanup();
              return {
                status: 'external',
                resolvedUrl: nextParsed.href,
                source: null,
                error: 'redirect origin ' + nextParsed.origin + ' not in allowOrigins',
              };
            }
            return doFetchHop(nextParsed, hops + 1);
          }

          if (!resp.ok) {
            cleanup();
            cancelBodyQuietly(resp);
            const code = resp.status != null ? ('HTTP ' + resp.status) : 'invalid fetch response';
            return { status: 'fetch-failed', resolvedUrl: currentParsed.href, source: null, error: code };
          }

          // Validate `resp.url` even when the underlying fetch followed redirects
          // internally (e.g. custom mock fetch implementations).
          let finalUrl = currentParsed.href;
          if (typeof resp.url === 'string' && resp.url.trim() !== '') {
            const respParsed = safeParseUrl(resp.url);
            if (!isHttpProtocol(respParsed)) {
              cleanup();
              cancelBodyQuietly(resp);
              return {
                status: 'fetch-failed',
                resolvedUrl: currentParsed.href,
                source: null,
                error: 'disallowed final response URL protocol',
              };
            }
            if (allowOrigins && !allowOrigins.has(respParsed.origin)) {
              cleanup();
              cancelBodyQuietly(resp);
              return {
                status: 'external',
                resolvedUrl: respParsed.href,
                source: null,
                error: 'redirect origin ' + respParsed.origin + ' not in allowOrigins',
              };
            }
            finalUrl = respParsed.href;
          }

          const ct = resp.headers && typeof resp.headers.get === 'function'
            ? resp.headers.get('content-type')
            : null;
          if (ct && /\btext\/html\b/i.test(ct)) {
            cleanup();
            cancelBodyQuietly(resp);
            return {
              status: 'fetch-failed',
              resolvedUrl: finalUrl,
              source: null,
              error: 'unexpected text/html response (likely error/SPA fallback page)',
            };
          }

          const cl = resp.headers && typeof resp.headers.get === 'function'
            ? resp.headers.get('content-length')
            : null;
          if (maxBytes > 0 && Number.isFinite(maxBytes) && cl != null) {
            const declaredBytes = Number(cl);
            if (Number.isFinite(declaredBytes) && declaredBytes > maxBytes) {
              cleanup();
              cancelBodyQuietly(resp);
              return {
                status: 'fetch-failed',
                resolvedUrl: finalUrl,
                source: null,
                error: 'response exceeds maxBytes limit (' + declaredBytes + ' > ' + maxBytes + ')',
              };
            }
          }

          return readResponseTextBounded(resp, maxBytes, signal).then(
            (bodyRes) => {
              cleanup();
              if (bodyRes.tooLarge) {
                return {
                  status: 'fetch-failed',
                  resolvedUrl: finalUrl,
                  source: null,
                  error: 'response exceeds maxBytes limit (' + bodyRes.bytes + ' > ' + maxBytes + ')',
                };
              }
              const outcome = Object.freeze({
                status: 'fetched',
                resolvedUrl: finalUrl,
                source: bodyRes.text,
                error: null,
              });
              if (sharedKey) sharedCache.map.set(sharedKey, outcome);
              return outcome;
            },
            (err) => {
              cleanup();
              if ((signal && signal.aborted) || (err && err.name === 'AbortError')) {
                cache.delete(url);
                throw (err && err.name === 'AbortError' ? err : createAbortError(signal));
              }
              return {
                status: 'fetch-failed',
                resolvedUrl: finalUrl,
                source: null,
                error: err && err.message ? err.message : String(err),
              };
            }
          );
        },
        (err) => {
          cleanup();
          if ((signal && signal.aborted) || (err && err.name === 'AbortError')) {
            cache.delete(url);
            throw (err && err.name === 'AbortError' ? err : createAbortError(signal));
          }
          return {
            status: 'fetch-failed',
            resolvedUrl: currentParsed.href,
            source: null,
            error: err && err.message ? err.message : String(err),
          };
        }
      );
    };

    const p = doFetchHop(parsed, 0);
    cache.set(url, p);
    return p;
  }

  const pkgJsonCache = new Map();

  function isPathWithinRoot(absPath) {
    if (allowOutsideRoot || !nodeFs || !nodeRootDir) return true;
    const norm = nodeFs.path.resolve(absPath);
    return norm === nodeRootDir || norm.startsWith(nodeRootDir + nodeFs.path.sep);
  }

  function toProjectKey(absPath) {
    if (!nodeFs) return absPath;
    const pathMod = nodeFs.path;
    const norm = pathMod.resolve(absPath);
    if (nodeRootDir && (norm === nodeRootDir || norm.startsWith(nodeRootDir + pathMod.sep))) {
      return pathMod.relative(nodeRootDir, norm).split(pathMod.sep).join('/');
    }
    return norm.split(pathMod.sep).join('/');
  }

  function statFileOnDisk(absPath) {
    return nodeFs.fs.promises.stat(absPath).then(
      (st) => (st && st.isFile() ? st : null),
      () => null
    );
  }

  function readPackageJsonOnDisk(pkgDirAbs) {
    if (pkgJsonCache.has(pkgDirAbs)) return pkgJsonCache.get(pkgDirAbs);
    const pkgPath = nodeFs.path.join(pkgDirAbs, 'package.json');
    const p = statFileOnDisk(pkgPath).then((st) => {
      if (!st || (maxBytes > 0 && st.size > maxBytes)) return null;
      return nodeFs.fs.promises.readFile(pkgPath, 'utf8').then(
        (raw) => {
          const parsed = parseJsonSafe(raw);
          return (parsed.ok && parsed.value && typeof parsed.value === 'object' && !Array.isArray(parsed.value))
            ? parsed.value
            : null;
        },
        () => null
      );
    });
    pkgJsonCache.set(pkgDirAbs, p);
    return p;
  }

  async function resolveDiskFileOrDir(baseAbs, allowJson, condition) {
    checkAborted(signal);
    const fileExts = ['', '.js', '.mjs', '.cjs'];
    if (allowJson) fileExts.push('.json');
    for (let i = 0; i < fileExts.length; i++) {
      const cand = baseAbs + fileExts[i];
      if (!isPathWithinRoot(cand)) continue;
      const st = await statFileOnDisk(cand);
      if (st) return { absPath: cand, stat: st, nativeAddon: /\.node$/i.test(cand) };
    }
    if (isPathWithinRoot(baseAbs)) {
      const pkg = await readPackageJsonOnDisk(baseAbs);
      if (pkg) {
        const fields = condition === 'import' ? ['module', 'main'] : ['main'];
        for (let fi = 0; fi < fields.length; fi++) {
          const entry = pkg[fields[fi]];
          if (typeof entry !== 'string' || !entry.trim()) continue;
          const entryAbs = nodeFs.path.resolve(baseAbs, entry.trim());
          if (/\.node$/i.test(entryAbs)) {
            return { absPath: entryAbs, stat: null, nativeAddon: true };
          }
          for (let ei = 0; ei < fileExts.length; ei++) {
            const c = entryAbs + fileExts[ei];
            if (!isPathWithinRoot(c)) continue;
            const st = await statFileOnDisk(c);
            if (st) return { absPath: c, stat: st, nativeAddon: false };
          }
          const subIdx = ['index.js', 'index.mjs', 'index.cjs'];
          if (allowJson) subIdx.push('index.json');
          for (let ii = 0; ii < subIdx.length; ii++) {
            const c = nodeFs.path.join(entryAbs, subIdx[ii]);
            if (!isPathWithinRoot(c)) continue;
            const st = await statFileOnDisk(c);
            if (st) return { absPath: c, stat: st, nativeAddon: false };
          }
        }
      }
      const idxNames = ['index.js', 'index.mjs', 'index.cjs'];
      if (allowJson) idxNames.push('index.json');
      for (let ii = 0; ii < idxNames.length; ii++) {
        const cand = nodeFs.path.join(baseAbs, idxNames[ii]);
        if (!isPathWithinRoot(cand)) continue;
        const st = await statFileOnDisk(cand);
        if (st) return { absPath: cand, stat: st, nativeAddon: false };
      }
    }
    return null;
  }

  function loadNodeModuleFromDisk(specifier, meta) {
    checkAborted(signal);
    const kind = (meta && meta.kind) || 'cjs-require';
    const condition = kind === 'es-import' ? 'import' : 'require';
    const allowJson = kind === 'cjs-require';
    const fromFile = (meta && meta.fromFile) || '';
    const diskKey = 'nodefs:' + condition + ':' + specifier + '@' + fromFile;
    if (cache.has(diskKey)) return cache.get(diskKey);

    const sharedDiskKey = sharedCache
      ? ('nodefs:' + nodeRootDir + ':' + (allowOutsideRoot ? '1' : '0') + ':' + maxBytes + ':' + diskKey)
      : null;
    if (sharedDiskKey && sharedCache.map.has(sharedDiskKey)) {
      if (profiler) profiler.cache.externalHits++;
      const hitP = Promise.resolve(sharedCache.map.get(sharedDiskKey));
      cache.set(diskKey, hitP);
      return hitP;
    }
    if (sharedDiskKey && profiler) profiler.cache.externalMisses++;

    const p = (async () => {
      checkAborted(signal);
      const pathMod = nodeFs.path;
      const cleanSpec = String(specifier || '').trim();
      if (!cleanSpec) {
        return { status: 'external', resolvedUrl: null, source: null, error: 'empty module specifier' };
      }
      if (/\.node$/i.test(cleanSpec)) {
        return {
          status: 'external',
          resolvedUrl: cleanSpec,
          source: null,
          error: 'native Node.js addon (.node) cannot be analyzed statically',
        };
      }
      let fromDir = nodeRootDir;
      if (fromFile && !fromFile.startsWith('<') && !isHttpUrl(fromFile)) {
        const fromAbs = pathMod.isAbsolute(fromFile)
          ? pathMod.resolve(fromFile)
          : pathMod.resolve(nodeRootDir, fromFile);
        if (isPathWithinRoot(fromAbs)) {
          fromDir = pathMod.dirname(fromAbs);
        }
      }

      let found = null;
      let effectiveSpec = cleanSpec;
      let effectiveFromDir = fromDir;
      if (effectiveSpec.startsWith('#')) {
        let curDir = fromDir;
        let importTarget = null;
        let pkgDirFound = null;
        while (true) {
          checkAborted(signal);
          if (isPathWithinRoot(curDir)) {
            const pkg = await readPackageJsonOnDisk(curDir);
            if (pkg) {
              pkgDirFound = curDir;
              if (pkg.imports && typeof pkg.imports === 'object') {
                importTarget = resolvePackageExportsTarget(pkg.imports, effectiveSpec, condition);
              }
              break;
            }
          }
          if (!allowOutsideRoot && curDir === nodeRootDir) break;
          const parent = pathMod.dirname(curDir);
          if (parent === curDir) break;
          curDir = parent;
        }
        if (typeof importTarget === 'string' && importTarget.trim()) {
          effectiveSpec = importTarget.trim();
          effectiveFromDir = pkgDirFound || fromDir;
          if (/\.node$/i.test(effectiveSpec)) {
            found = { absPath: pathMod.resolve(effectiveFromDir, effectiveSpec), stat: null, nativeAddon: true };
          }
        } else {
          effectiveSpec = '';
        }
      }

      if (!found && effectiveSpec &&
          (effectiveSpec.startsWith('./') || effectiveSpec.startsWith('../') || effectiveSpec.startsWith('/'))) {
        const targetAbs = effectiveSpec.startsWith('/')
          ? (isPathWithinRoot(effectiveSpec) ? pathMod.resolve(effectiveSpec) : pathMod.resolve(nodeRootDir, effectiveSpec.replace(/^\/+/, '')))
          : pathMod.resolve(effectiveFromDir, effectiveSpec);
        if (!isPathWithinRoot(targetAbs)) {
          return {
            status: 'external',
            resolvedUrl: null,
            source: null,
            error: 'resolved path escapes rootDir (pass fetchExternal: { allowOutsideRoot: true } to allow)',
          };
        }
        found = await resolveDiskFileOrDir(targetAbs, allowJson, condition);
      } else if (!found && effectiveSpec) {
        const parsed = parseNodePackageSpecifier(effectiveSpec);
        if (parsed) {
          let curDir = effectiveFromDir;
          while (true) {
            checkAborted(signal);
            if (pathMod.basename(curDir) !== 'node_modules') {
              const pkgDir = pathMod.join(curDir, 'node_modules', parsed.pkgName);
              if (isPathWithinRoot(pkgDir)) {
                const pkg = await readPackageJsonOnDisk(pkgDir);
                if (pkg && Object.prototype.hasOwnProperty.call(pkg, 'exports')) {
                  const subKey = parsed.subpath ? ('./' + parsed.subpath) : '.';
                  const expTarget = resolvePackageExportsTarget(pkg.exports, subKey, condition);
                  if (typeof expTarget === 'string' && expTarget.trim()) {
                    const expAbs = pathMod.resolve(pkgDir, expTarget.trim());
                    if (/\.node$/i.test(expAbs)) {
                      found = { absPath: expAbs, stat: null, nativeAddon: true };
                    } else if (isPathWithinRoot(expAbs)) {
                      found = await resolveDiskFileOrDir(expAbs, allowJson, condition);
                    }
                  }
                  if (found) break;
                } else {
                  const targetAbs = parsed.subpath ? pathMod.join(pkgDir, parsed.subpath) : pkgDir;
                  found = await resolveDiskFileOrDir(targetAbs, allowJson, condition);
                  if (found) break;
                }
              }
            }
            if (!allowOutsideRoot && curDir === nodeRootDir) break;
            const parent = pathMod.dirname(curDir);
            if (parent === curDir) break;
            curDir = parent;
          }
        }
      }

      if (!found) {
        return {
          status: 'external',
          resolvedUrl: null,
          source: null,
          error: 'module `' + cleanSpec + '` not found in project or node_modules under ' + nodeRootDir,
        };
      }
      if (found.nativeAddon) {
        return {
          status: 'external',
          resolvedUrl: toProjectKey(found.absPath),
          source: null,
          error: 'native Node.js addon (.node) cannot be analyzed statically',
        };
      }
      if (!allowOutsideRoot) {
        const realAbs = await nodeFs.fs.promises.realpath(found.absPath).then(r => r, () => null);
        if (!realAbs || !isPathWithinRoot(realAbs)) {
          return {
            status: 'external',
            resolvedUrl: null,
            source: null,
            error: 'resolved symlink escapes rootDir (pass fetchExternal: { allowOutsideRoot: true } to allow)',
          };
        }
      }
      if (maxBytes > 0 && found.stat && found.stat.size > maxBytes) {
        return {
          status: 'fetch-failed',
          resolvedUrl: toProjectKey(found.absPath),
          source: null,
          error: 'file exceeds maxBytes limit (' + found.stat.size + ' > ' + maxBytes + ')',
        };
      }
      const relKey = toProjectKey(found.absPath);
      return await nodeFs.fs.promises.readFile(found.absPath, 'utf8').then(
        (text) => {
          checkAborted(signal);
          const outcome = Object.freeze({
            status: 'fetched',
            resolvedUrl: relKey,
            source: text,
            error: null,
          });
          if (sharedDiskKey) sharedCache.map.set(sharedDiskKey, outcome);
          return outcome;
        },
        (err) => {
          if ((signal && signal.aborted) || (err && err.name === 'AbortError')) {
            cache.delete(diskKey);
            throw (err && err.name === 'AbortError' ? err : createAbortError(signal));
          }
          return {
            status: 'fetch-failed',
            resolvedUrl: relKey,
            source: null,
            error: err && err.message ? err.message : String(err),
          };
        }
      );
    })();

    cache.set(diskKey, p);
    return p;
  }

  async function resolveAndLoad(specifier, meta) {
    checkAborted(signal);
    const kind = (meta && meta.kind) || 'html-script';
    const resolvedUrl = resolveExternalUrl(specifier, meta && meta.fromFile, baseUrl, kind);
    if (!enabled) {
      return { status: 'external', resolvedUrl, source: null, error: null };
    }

    if (loadExternal) {
      const isModule = !!(meta && meta.isModule);
      const customKey = 'custom:' + kind + ':' + (isModule ? 'm' : 's') + ':' +
        (resolvedUrl || specifier) + '@' + ((meta && meta.fromFile) || '');
      let cp = cache.get(customKey);
      if (!cp) {
        const sharedCustomKey = sharedCache
          ? ('loader:' + getFnId(loadExternal) + ':' + customKey)
          : null;
        if (sharedCustomKey && sharedCache.map.has(sharedCustomKey)) {
          if (profiler) profiler.cache.externalHits++;
          cp = Promise.resolve(sharedCache.map.get(sharedCustomKey));
          cache.set(customKey, cp);
        } else {
          if (sharedCustomKey && profiler) profiler.cache.externalMisses++;
          const customInfo = Object.freeze({
            fromFile: (meta && meta.fromFile) || null,
            kind,
            isModule,
            resolvedUrl,
            integrity: (meta && meta.integrity) || null,
            crossorigin: (meta && meta.crossorigin) || null,
            signal,
          });
          cp = Promise.resolve().then(() => {
            checkAborted(signal);
            return loadExternal(specifier, customInfo);
          }).then(
            (val) => {
              checkAborted(signal);
              if (typeof val === 'string') {
                const out = Object.freeze({ status: 'fetched', resolvedUrl: resolvedUrl || specifier, source: val, error: null });
                if (sharedCustomKey) sharedCache.map.set(sharedCustomKey, out);
                return out;
              }
              if (val && typeof val === 'object' && typeof val.source === 'string') {
                const out = Object.freeze({ status: 'fetched', resolvedUrl: val.url || resolvedUrl || specifier, source: val.source, error: null });
                if (sharedCustomKey) sharedCache.map.set(sharedCustomKey, out);
                return out;
              }
              return null;
            },
            (err) => {
              if ((signal && signal.aborted) || (err && err.name === 'AbortError')) {
                cache.delete(customKey);
                throw (err && err.name === 'AbortError' ? err : createAbortError(signal));
              }
              return {
                status: 'fetch-failed',
                resolvedUrl: resolvedUrl || specifier,
                source: null,
                error: err && err.message ? err.message : String(err),
              };
            }
          );
          cache.set(customKey, cp);
        }
      }
      const customOutcome = await cp;
      checkAborted(signal);
      if (customOutcome) {
        return customOutcome;
      }
    }

    if (fetchEnabled) {
      if (isNodePlatform && (kind === 'cjs-require' || kind === 'es-import') &&
          !isHttpUrl(specifier) && !String(specifier || '').trim().startsWith('//')) {
        if (!nodeFs) {
          return {
            status: 'external',
            resolvedUrl: null,
            source: null,
            error: 'Node.js filesystem loader is unavailable in this runtime (pass loadExternal or include node_modules in input files)',
          };
        }
        return await loadNodeModuleFromDisk(specifier, meta);
      }
      if (!resolvedUrl) {
        return {
          status: 'external',
          resolvedUrl: null,
          source: null,
          error: 'cannot resolve relative external script without baseUrl/contextUrl',
        };
      }
      return await fetchUrl(resolvedUrl);
    }

    return { status: 'external', resolvedUrl, source: null, error: null };
  }

  return Object.freeze({
    enabled,
    fetchEnabled,
    baseUrl,
    resolveAndLoad,
  });
}

module.exports = Object.freeze({
  safeParseUrl,
  isHttpUrl,
  resolveExternalUrl,
  createExternalLoader,
  parseNodePackageSpecifier,
  nodeModulesAncestorDirs,
  resolvePackageExportsTarget,
  resolveDirectoryEntryInMemory,
  resolveNodePackageInMemory,
  resolvePackageImportsInMemory,
});

// Zero-dependency GitHub repo loader, local .zip extractor, and unified git
// patch generator for /analyzer/.
// Exposes window.SanGit = { parseGitHubInput, loadGitHubRepo, extractZipBuffer, buildUnifiedPatch }.
(function (root) {
  'use strict';

  var SUPPORTED_EXT_RE = /\.(html?|m?js|css)$/i;
  var SKIP_DIRS = Object.assign(Object.create(null), {
    'node_modules': 1,
    '.git': 1,
    'coverage': 1,
    '__tests__': 1,
    '__mocks__': 1,
    'test': 1,
    'tests': 1,
    '.github': 1,
    '__macosx': 1,
  });

  var OWNER_RE = /^[A-Za-z0-9](?:[A-Za-z0-9._-]{0,98}[A-Za-z0-9])?$/;
  var REPO_RE = /^[A-Za-z0-9._-]{1,100}$/;

  function hasOwn(obj, key) {
    return !!obj && Object.prototype.hasOwnProperty.call(obj, key);
  }

  function cleanSubpath(raw) {
    if (!raw) return '';
    var segs = String(raw).replace(/\\/g, '/').split('/').filter(Boolean);
    for (var i = 0; i < segs.length; i++) {
      if (segs[i] === '.' || segs[i] === '..') return null;
    }
    return segs.join('/');
  }

  function safeDecode(seg) {
    try {
      return decodeURIComponent(seg);
    } catch (e) {
      return seg;
    }
  }

  function validateOwnerRepo(owner, repo) {
    if (!owner || !repo) return false;
    if (owner === '.' || owner === '..' || repo === '.' || repo === '..') return false;
    return OWNER_RE.test(owner) && REPO_RE.test(repo);
  }

  function parseGitHubInput(raw) {
    if (typeof raw !== 'string') return null;
    var s = raw.trim();
    if (!s) return null;

    // Normalize bare github.com/... URLs without scheme
    if (/^(?:www\.)?github\.com\//i.test(s)) {
      s = 'https://' + s;
    }

    if (/^https?:\/\//i.test(s)) {
      var rawPathPart = s.replace(/^https?:\/\/[^/?#]*/i, '').split(/[?#]/)[0];
      var rawSegs = rawPathPart.split('/');
      for (var rsi = 0; rsi < rawSegs.length; rsi++) {
        var decSeg = safeDecode(rawSegs[rsi]);
        if (decSeg === '.' || decSeg === '..') return null;
      }
      var u;
      try {
        u = new URL(s);
      } catch (e) {
        return null;
      }
      var host = u.hostname.toLowerCase();
      if (host !== 'github.com' && host !== 'www.github.com') return null;
      var parts = u.pathname.split('/').filter(Boolean).map(safeDecode);
      if (parts.length < 2) return null;
      var owner = parts[0];
      var repo = parts[1].replace(/\.git$/i, '');
      if (!validateOwnerRepo(owner, repo)) return null;

      if (parts.length === 2) {
        return { owner: owner, repo: repo, ref: null, subpath: '', isSingleFile: false };
      }

      var kind = parts[2];
      if ((kind === 'tree' || kind === 'blob') && parts.length >= 4) {
        var ref = parts[3];
        if (!ref || ref === '.' || ref === '..') return null;
        var restPath = cleanSubpath(parts.slice(4).join('/'));
        if (restPath === null) return null;
        if (kind === 'blob' && !restPath) return null;
        return {
          owner: owner,
          repo: repo,
          ref: ref,
          subpath: restPath,
          isSingleFile: kind === 'blob',
        };
      }
      return null;
    }

    // Shorthand: owner/repo or owner/repo@branch
    var m = /^([^/\s@]+)\/([^/\s@]+?)(?:\.git)?(?:@([^\s]+))?$/.exec(s);
    if (!m) return null;
    var shOwner = m[1];
    var shRepo = m[2];
    var shRef = m[3] ? m[3].trim() : null;
    if (!validateOwnerRepo(shOwner, shRepo)) return null;
    if (shRef && (shRef.indexOf('..') !== -1 || /[\r\n]/.test(shRef))) return null;
    return {
      owner: shOwner,
      repo: shRepo,
      ref: shRef || null,
      subpath: '',
      isSingleFile: false,
    };
  }

  function shouldSkipRelativePath(relPath) {
    var segs = relPath.split('/');
    for (var i = 0; i < segs.length - 1; i++) {
      if (SKIP_DIRS[segs[i].toLowerCase()]) return true;
    }
    return false;
  }

  function encodePathSegments(relPath) {
    return relPath.split('/').map(encodeURIComponent).join('/');
  }

  function prioritizeScore(relPath) {
    var lower = relPath.toLowerCase();
    var depth = relPath.split('/').length - 1;
    var score = depth * 10;
    if (lower === 'index.html' || lower === 'index.htm') score -= 100;
    else if (/\.html?$/i.test(lower)) score -= 25;
    else if (/\.m?js$/i.test(lower)) score -= 10;
    if (/\.min\.(m?js|css)$/i.test(lower)) score += 35;
    if (/^(?:dist|build|vendor|lib)\//i.test(lower)) score += 15;
    return score;
  }

  function formatGitHubError(res, ctx) {
    if (res.status === 404) {
      return 'Not found on GitHub (' + ctx + '). Verify the repository, branch, and path.';
    }
    if (res.status === 401) {
      return 'GitHub rejected the access token (401 Unauthorized).';
    }
    if (res.status === 403) {
      var remaining = res.headers && typeof res.headers.get === 'function'
        ? res.headers.get('x-ratelimit-remaining')
        : null;
      if (remaining === '0') {
        return 'GitHub API rate limit exceeded (403). Supply an optional Personal Access Token or upload a local .zip archive instead.';
      }
      return 'GitHub access denied or rate limited (403). For private repos or higher limits, supply an optional token or upload a local .zip archive.';
    }
    return 'GitHub request failed (HTTP ' + res.status + ') for ' + ctx + '.';
  }

  async function fetchRepoFileText(fetchFn, owner, repo, ref, fullPath, token) {
    var encoded = encodePathSegments(fullPath);
    var rawUrl = 'https://raw.githubusercontent.com/' +
      encodeURIComponent(owner) + '/' + encodeURIComponent(repo) + '/' +
      encodeURIComponent(ref) + '/' + encoded;
    var rawRes = await fetchFn(rawUrl, { credentials: 'omit' });
    if (rawRes.ok) {
      return await rawRes.text();
    }
    if (token && (rawRes.status === 404 || rawRes.status === 403)) {
      var apiUrl = 'https://api.github.com/repos/' +
        encodeURIComponent(owner) + '/' + encodeURIComponent(repo) + '/contents/' +
        encoded + '?ref=' + encodeURIComponent(ref);
      var apiRes = await fetchFn(apiUrl, {
        credentials: 'omit',
        headers: {
          'Accept': 'application/vnd.github.raw+json',
          'Authorization': 'Bearer ' + token,
        },
      });
      if (apiRes.ok) return await apiRes.text();
      throw new Error(formatGitHubError(apiRes, fullPath));
    }
    throw new Error(formatGitHubError(rawRes, fullPath));
  }

  async function loadGitHubRepo(rawOrSpec, opts) {
    var options = opts || {};
    var spec = typeof rawOrSpec === 'string' ? parseGitHubInput(rawOrSpec) : rawOrSpec;
    if (!spec || !validateOwnerRepo(spec.owner, spec.repo)) {
      throw new Error('Enter a valid GitHub repository (e.g. owner/repo or https://github.com/owner/repo).');
    }

    var owner = spec.owner;
    var repo = spec.repo;
    var ref = (options.ref || options.branch || spec.ref || '').trim() || null;
    var subpathRaw = options.subpath != null && String(options.subpath).trim() !== ''
      ? String(options.subpath).trim()
      : (spec.subpath || '');
    var subpath = cleanSubpath(subpathRaw);
    if (subpath === null) {
      throw new Error('Invalid repository subpath (must not contain "..").');
    }
    var isSingleFile = !!spec.isSingleFile && !(options.subpath && String(options.subpath).trim() !== '');
    var token = typeof options.token === 'string' ? options.token.trim() : '';
    var maxFiles = typeof options.maxFiles === 'number' && options.maxFiles > 0 ? options.maxFiles : 60;
    var maxFileBytes = typeof options.maxFileBytes === 'number' && options.maxFileBytes > 0 ? options.maxFileBytes : 524288;
    var includeMinified = options.includeMinified !== false;
    var onProgress = typeof options.onProgress === 'function' ? options.onProgress : null;
    var fetchFn = typeof options.fetch === 'function' ? options.fetch : fetch;

    var apiHeaders = { 'Accept': 'application/vnd.github+json' };
    if (token) apiHeaders['Authorization'] = 'Bearer ' + token;

    if (!ref) {
      if (onProgress) onProgress({ phase: 'meta', loaded: 0, total: 0, message: 'Resolving default branch…' });
      var metaUrl = 'https://api.github.com/repos/' +
        encodeURIComponent(owner) + '/' + encodeURIComponent(repo);
      var metaRes = await fetchFn(metaUrl, { credentials: 'omit', headers: apiHeaders });
      if (!metaRes.ok) {
        throw new Error(formatGitHubError(metaRes, owner + '/' + repo));
      }
      var metaJson = await metaRes.json();
      ref = (metaJson && metaJson.default_branch) || 'main';
    }

    var files = Object.create(null);

    if (isSingleFile && subpath) {
      if (!SUPPORTED_EXT_RE.test(subpath)) {
        throw new Error('Only .html, .htm, .js, .mjs, and .css files are supported.');
      }
      if (onProgress) onProgress({ phase: 'fetch', loaded: 0, total: 1, message: 'Fetching ' + subpath + '…' });
      var singleText = await fetchRepoFileText(fetchFn, owner, repo, ref, subpath, token);
      if (singleText.length > maxFileBytes) {
        throw new Error('File exceeds the ' + Math.round(maxFileBytes / 1024) + ' KB limit.');
      }
      files[subpath] = singleText;
      if (onProgress) onProgress({ phase: 'done', loaded: 1, total: 1, message: 'Loaded 1 file' });
      return {
        files: files,
        label: owner + '/' + repo + '@' + ref + '/' + subpath,
        owner: owner,
        repo: repo,
        ref: ref,
        subpath: subpath,
        totalMatched: 1,
        skippedCount: 0,
        truncated: false,
      };
    }

    if (onProgress) onProgress({ phase: 'tree', loaded: 0, total: 0, message: 'Reading repository tree…' });
    var treeUrl = 'https://api.github.com/repos/' +
      encodeURIComponent(owner) + '/' + encodeURIComponent(repo) +
      '/git/trees/' + encodeURIComponent(ref) + '?recursive=1';
    var treeRes = await fetchFn(treeUrl, { credentials: 'omit', headers: apiHeaders });
    if (!treeRes.ok) {
      throw new Error(formatGitHubError(treeRes, owner + '/' + repo + '@' + ref));
    }
    var treeJson = await treeRes.json();
    var tree = (treeJson && Array.isArray(treeJson.tree)) ? treeJson.tree : [];

    var matched = [];
    var skippedCount = 0;
    var subPrefix = subpath ? subpath + '/' : '';

    for (var i = 0; i < tree.length; i++) {
      var entry = tree[i];
      if (!entry || entry.type !== 'blob' || typeof entry.path !== 'string') continue;
      var fullPath = entry.path;
      var relPath = fullPath;
      if (subpath) {
        if (fullPath === subpath) {
          relPath = fullPath.split('/').pop();
        } else if (fullPath.indexOf(subPrefix) === 0) {
          relPath = fullPath.slice(subPrefix.length);
        } else {
          continue;
        }
      }
      if (!SUPPORTED_EXT_RE.test(relPath) || /\.map$/i.test(relPath)) continue;
      if (shouldSkipRelativePath(relPath)) {
        skippedCount++;
        continue;
      }
      if (!includeMinified && /\.min\.(m?js|css)$/i.test(relPath)) {
        skippedCount++;
        continue;
      }
      if (typeof entry.size === 'number' && entry.size > maxFileBytes) {
        skippedCount++;
        continue;
      }
      matched.push({ fullPath: fullPath, relPath: relPath, size: entry.size || 0 });
    }

    if (!matched.length) {
      throw new Error('No supported .html / .js / .mjs / .css files found in ' +
        owner + '/' + repo + (subpath ? '/' + subpath : '') + ' (' + ref + ').');
    }

    matched.sort(function (a, b) {
      var diff = prioritizeScore(a.relPath) - prioritizeScore(b.relPath);
      if (diff !== 0) return diff;
      return a.relPath < b.relPath ? -1 : (a.relPath > b.relPath ? 1 : 0);
    });

    var totalMatched = matched.length;
    var truncated = totalMatched > maxFiles;
    var selected = truncated ? matched.slice(0, maxFiles) : matched;
    if (truncated) skippedCount += (totalMatched - selected.length);

    // Fetch in bounded parallel batches (concurrency 6)
    var concurrency = 6;
    var nextIdx = 0;
    var completed = 0;
    var firstErr = null;

    async function worker() {
      while (nextIdx < selected.length) {
        var idx = nextIdx++;
        var item = selected[idx];
        try {
          var text = await fetchRepoFileText(fetchFn, owner, repo, ref, item.fullPath, token);
          if (text.length <= maxFileBytes) {
            files[item.relPath] = text;
          } else {
            skippedCount++;
          }
        } catch (err) {
          if (!firstErr) firstErr = err;
          skippedCount++;
        }
        completed++;
        if (onProgress) {
          onProgress({
            phase: 'fetch',
            loaded: completed,
            total: selected.length,
            message: 'Loading files (' + completed + '/' + selected.length + ')…',
          });
        }
      }
    }

    var workers = [];
    var wCount = Math.min(concurrency, selected.length);
    for (var wi = 0; wi < wCount; wi++) workers.push(worker());
    await Promise.all(workers);

    if (!Object.keys(files).length) {
      throw firstErr || new Error('Failed to fetch any files from ' + owner + '/' + repo + '.');
    }

    return {
      files: files,
      label: owner + '/' + repo + '@' + ref + (subpath ? '/' + subpath : ''),
      owner: owner,
      repo: repo,
      ref: ref,
      subpath: subpath,
      totalMatched: totalMatched,
      skippedCount: skippedCount,
      truncated: truncated,
    };
  }

  // =========================================================================
  // Zero-Dependency PKZIP Extractor (Store + Deflate via DecompressionStream)
  // =========================================================================

  async function inflateRawBytes(compressed, maxBytes) {
    if (typeof DecompressionStream !== 'function') {
      throw new Error('This browser does not support DecompressionStream("deflate-raw") for compressed .zip files.');
    }
    var ds = new DecompressionStream('deflate-raw');
    var writer = ds.writable.getWriter();
    var writePromise = writer.write(compressed).then(function () {
      return writer.close();
    });
    var writeErr = null;
    var safeWrite = writePromise.catch(function (e) { writeErr = e; });
    var reader = ds.readable.getReader();
    var chunks = [];
    var total = 0;
    try {
      while (true) {
        var step = await reader.read();
        if (step.done) break;
        if (step.value) {
          total += step.value.byteLength;
          if (maxBytes && total > maxBytes) {
            try { await reader.cancel(); } catch (e) { /* ignore */ }
            await safeWrite;
            return null;
          }
          chunks.push(step.value);
        }
      }
      await safeWrite;
      if (writeErr) throw writeErr;
    } catch (err) {
      try { await reader.cancel(); } catch (e) { /* ignore */ }
      await safeWrite;
      throw err;
    }
    var out = new Uint8Array(total);
    var offset = 0;
    for (var i = 0; i < chunks.length; i++) {
      out.set(chunks[i], offset);
      offset += chunks[i].byteLength;
    }
    return out;
  }

  async function extractZipBuffer(arrayBuffer, opts) {
    var options = opts || {};
    var maxFiles = typeof options.maxFiles === 'number' && options.maxFiles > 0 ? options.maxFiles : 100;
    var maxFileBytes = typeof options.maxFileBytes === 'number' && options.maxFileBytes > 0 ? options.maxFileBytes : 524288;

    var bytes = arrayBuffer instanceof Uint8Array
      ? arrayBuffer
      : new Uint8Array(arrayBuffer);
    if (bytes.byteLength < 22) {
      throw new Error('Invalid .zip archive (file too small).');
    }
    var view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);

    // Find End-of-Central-Directory record (0x06054b50)
    var minPos = Math.max(0, bytes.byteLength - 65557);
    var eocdPos = -1;
    for (var pos = bytes.byteLength - 22; pos >= minPos; pos--) {
      if (view.getUint32(pos, true) === 0x06054b50) {
        var commentLen = view.getUint16(pos + 20, true);
        if (pos + 22 + commentLen === bytes.byteLength) {
          eocdPos = pos;
          break;
        }
      }
    }
    if (eocdPos === -1) {
      throw new Error('Invalid .zip archive (End of Central Directory not found).');
    }

    var totalEntries = view.getUint16(eocdPos + 10, true);
    var cdSize = view.getUint32(eocdPos + 12, true);
    var cdOffset = view.getUint32(eocdPos + 16, true);
    if (cdOffset + cdSize > bytes.byteLength) {
      throw new Error('Corrupt .zip archive (Central Directory out of bounds).');
    }

    var utf8 = new TextDecoder('utf-8', { fatal: false });
    var rawEntries = [];
    var skippedCount = 0;
    var p = cdOffset;

    for (var ei = 0; ei < totalEntries && p + 46 <= cdOffset + cdSize; ei++) {
      if (view.getUint32(p, true) !== 0x02014b50) break;
      var flags = view.getUint16(p + 8, true);
      var method = view.getUint16(p + 10, true);
      var compSize = view.getUint32(p + 20, true);
      var uncompSize = view.getUint32(p + 24, true);
      var nameLen = view.getUint16(p + 28, true);
      var extraLen = view.getUint16(p + 30, true);
      var fileCommentLen = view.getUint16(p + 32, true);
      var localHeaderOffset = view.getUint32(p + 42, true);
      var rawName = utf8.decode(bytes.subarray(p + 46, p + 46 + nameLen));
      p += 46 + nameLen + extraLen + fileCommentLen;

      if (!rawName || /\/$/.test(rawName)) continue;
      var cleaned = cleanSubpath(rawName);
      if (!cleaned) {
        skippedCount++;
        continue;
      }
      var segs = cleaned.split('/');
      var skipRoot = false;
      for (var si = 0; si < segs.length - 1; si++) {
        var sl = segs[si].toLowerCase();
        if (sl === '__macosx' || sl === '.git' || sl === 'node_modules') {
          skipRoot = true;
          break;
        }
      }
      if (skipRoot) {
        skippedCount++;
        continue;
      }
      rawEntries.push({
        path: cleaned,
        flags: flags,
        method: method,
        compSize: compSize,
        uncompSize: uncompSize,
        localHeaderOffset: localHeaderOffset,
      });
    }

    // Strip common single top-level directory (e.g. GitHub's `repo-main/` wrapper)
    var commonRoot = null;
    if (rawEntries.length > 0) {
      var firstSlash = rawEntries[0].path.indexOf('/');
      if (firstSlash > 0) {
        var candidate = rawEntries[0].path.slice(0, firstSlash + 1);
        var allShare = true;
        for (var ci = 1; ci < rawEntries.length; ci++) {
          if (rawEntries[ci].path.indexOf(candidate) !== 0) {
            allShare = false;
            break;
          }
        }
        if (allShare) commonRoot = candidate;
      }
    }

    var candidates = [];
    for (var ri = 0; ri < rawEntries.length; ri++) {
      var ent = rawEntries[ri];
      var rel = commonRoot ? ent.path.slice(commonRoot.length) : ent.path;
      if (!rel || !SUPPORTED_EXT_RE.test(rel) || /\.map$/i.test(rel)) continue;
      if (shouldSkipRelativePath(rel)) {
        skippedCount++;
        continue;
      }
      if ((ent.flags & 1) !== 0 || (ent.method !== 0 && ent.method !== 8) || ent.uncompSize > maxFileBytes) {
        skippedCount++;
        continue;
      }
      candidates.push({ rel: rel, ent: ent });
    }

    candidates.sort(function (a, b) {
      var diff = prioritizeScore(a.rel) - prioritizeScore(b.rel);
      if (diff !== 0) return diff;
      return a.rel < b.rel ? -1 : (a.rel > b.rel ? 1 : 0);
    });

    if (candidates.length > maxFiles) {
      skippedCount += (candidates.length - maxFiles);
      candidates = candidates.slice(0, maxFiles);
    }

    var files = Object.create(null);
    var extractedCount = 0;

    for (var xi = 0; xi < candidates.length; xi++) {
      var item = candidates[xi];
      var lh = item.ent.localHeaderOffset;
      if (lh + 30 > bytes.byteLength || view.getUint32(lh, true) !== 0x04034b50) {
        skippedCount++;
        continue;
      }
      var lhNameLen = view.getUint16(lh + 26, true);
      var lhExtraLen = view.getUint16(lh + 28, true);
      var dataStart = lh + 30 + lhNameLen + lhExtraLen;
      var dataEnd = dataStart + item.ent.compSize;
      if (dataEnd > bytes.byteLength) {
        skippedCount++;
        continue;
      }
      var rawSlice = bytes.subarray(dataStart, dataEnd);
      var fileBytes;
      if (item.ent.method === 0) {
        if (rawSlice.byteLength > maxFileBytes) {
          skippedCount++;
          continue;
        }
        fileBytes = rawSlice;
      } else {
        fileBytes = await inflateRawBytes(rawSlice, maxFileBytes);
        if (!fileBytes) {
          skippedCount++;
          continue;
        }
      }
      files[item.rel] = utf8.decode(fileBytes);
      extractedCount++;
    }

    return {
      files: files,
      extractedCount: extractedCount,
      skippedCount: skippedCount,
    };
  }

  // =========================================================================
  // Unified Git Patch Builder (`git apply` compatible)
  // =========================================================================

  function splitPatchLines(text) {
    if (!text) return { lines: [], hasTrailingNewline: true };
    var normalized = String(text).replace(/\r\n/g, '\n');
    var hasTrailingNewline = normalized.charCodeAt(normalized.length - 1) === 10;
    var lines = normalized.split('\n');
    if (hasTrailingNewline) lines.pop();
    return { lines: lines, hasTrailingNewline: hasTrailingNewline };
  }

  function diffLineOps(oldLines, newLines) {
    var n = oldLines.length;
    var m = newLines.length;

    // Trim shared prefix and suffix in O(N)
    var prefix = 0;
    var minLen = Math.min(n, m);
    while (prefix < minLen && oldLines[prefix] === newLines[prefix]) prefix++;

    var suffix = 0;
    while (suffix < (minLen - prefix) &&
           oldLines[n - 1 - suffix] === newLines[m - 1 - suffix]) {
      suffix++;
    }

    var ops = [];
    for (var pi = 0; pi < prefix; pi++) {
      ops.push({ type: 'eq', text: oldLines[pi] });
    }

    var midOld = oldLines.slice(prefix, n - suffix);
    var midNew = newLines.slice(prefix, m - suffix);
    var aLen = midOld.length;
    var bLen = midNew.length;

    if (aLen === 0) {
      for (var bi = 0; bi < bLen; bi++) ops.push({ type: 'add', text: midNew[bi] });
    } else if (bLen === 0) {
      for (var ai = 0; ai < aLen; ai++) ops.push({ type: 'del', text: midOld[ai] });
    } else if ((aLen + bLen) <= 3000 && (aLen * bLen) <= 2200000) {
      // Exact LCS DP on the trimmed changed region
      var cols = bLen + 1;
      var dp = new Uint32Array((aLen + 1) * cols);
      for (var r = aLen - 1; r >= 0; r--) {
        var rowOff = r * cols;
        var nextOff = (r + 1) * cols;
        var aLine = midOld[r];
        for (var c = bLen - 1; c >= 0; c--) {
          if (aLine === midNew[c]) {
            dp[rowOff + c] = dp[nextOff + c + 1] + 1;
          } else {
            var down = dp[nextOff + c];
            var right = dp[rowOff + c + 1];
            dp[rowOff + c] = down >= right ? down : right;
          }
        }
      }
      var i = 0;
      var j = 0;
      while (i < aLen && j < bLen) {
        if (midOld[i] === midNew[j]) {
          ops.push({ type: 'eq', text: midOld[i] });
          i++;
          j++;
        } else if (dp[(i + 1) * cols + j] >= dp[i * cols + (j + 1)]) {
          ops.push({ type: 'del', text: midOld[i++] });
        } else {
          ops.push({ type: 'add', text: midNew[j++] });
        }
      }
      while (i < aLen) ops.push({ type: 'del', text: midOld[i++] });
      while (j < bLen) ops.push({ type: 'add', text: midNew[j++] });
    } else {
      // Fast fallback for huge diff blocks (> 3000 changed lines)
      for (var fa = 0; fa < aLen; fa++) ops.push({ type: 'del', text: midOld[fa] });
      for (var fb = 0; fb < bLen; fb++) ops.push({ type: 'add', text: midNew[fb] });
    }

    for (var si = n - suffix; si < n; si++) {
      ops.push({ type: 'eq', text: oldLines[si] });
    }
    return ops;
  }

  function formatHunks(ops, oldNoNewline, newNoNewline, context) {
    var ctx = typeof context === 'number' ? context : 3;
    if (oldNoNewline !== newNoNewline && ops.length > 0 && ops[ops.length - 1].type === 'eq') {
      var tailText = ops[ops.length - 1].text;
      ops = ops.slice(0, ops.length - 1);
      ops.push({ type: 'del', text: tailText });
      ops.push({ type: 'add', text: tailText });
    }
    // Annotate each op with 1-based oldLine / newLine positions
    var oLine = 1;
    var nLine = 1;
    var changeIndices = [];
    for (var i = 0; i < ops.length; i++) {
      ops[i].oLine = oLine;
      ops[i].nLine = nLine;
      if (ops[i].type === 'eq') {
        oLine++;
        nLine++;
      } else if (ops[i].type === 'del') {
        changeIndices.push(i);
        oLine++;
      } else {
        changeIndices.push(i);
        nLine++;
      }
    }
    if (!changeIndices.length) return [];

    // Group nearby changes into hunks separated by > 2 * ctx equal lines
    var ranges = [];
    var start = Math.max(0, changeIndices[0] - ctx);
    var end = Math.min(ops.length - 1, changeIndices[0] + ctx);
    for (var ci = 1; ci < changeIndices.length; ci++) {
      var nextStart = Math.max(0, changeIndices[ci] - ctx);
      var nextEnd = Math.min(ops.length - 1, changeIndices[ci] + ctx);
      if (nextStart <= end + 1) {
        end = Math.max(end, nextEnd);
      } else {
        ranges.push([start, end]);
        start = nextStart;
        end = nextEnd;
      }
    }
    ranges.push([start, end]);

    var lastOldIdx = -1;
    var lastNewIdx = -1;
    for (var li = ops.length - 1; li >= 0; li--) {
      if (lastOldIdx === -1 && (ops[li].type === 'eq' || ops[li].type === 'del')) lastOldIdx = li;
      if (lastNewIdx === -1 && (ops[li].type === 'eq' || ops[li].type === 'add')) lastNewIdx = li;
      if (lastOldIdx !== -1 && lastNewIdx !== -1) break;
    }

    var hunkLines = [];
    for (var ri = 0; ri < ranges.length; ri++) {
      var s = ranges[ri][0];
      var e = ranges[ri][1];
      var oldStart = ops[s].oLine;
      var newStart = ops[s].nLine;
      var oldCount = 0;
      var newCount = 0;
      var body = [];
      for (var k = s; k <= e; k++) {
        var op = ops[k];
        if (op.type === 'eq') {
          oldCount++;
          newCount++;
          body.push(' ' + op.text);
          if (k === lastOldIdx && oldNoNewline && k === lastNewIdx && newNoNewline) {
            body.push('\\ No newline at end of file');
          }
        } else if (op.type === 'del') {
          oldCount++;
          body.push('-' + op.text);
          if (k === lastOldIdx && oldNoNewline) {
            body.push('\\ No newline at end of file');
          }
        } else {
          newCount++;
          body.push('+' + op.text);
          if (k === lastNewIdx && newNoNewline) {
            body.push('\\ No newline at end of file');
          }
        }
      }
      if (oldCount === 0) oldStart = 0;
      if (newCount === 0) newStart = 0;
      hunkLines.push('@@ -' + oldStart + ',' + oldCount + ' +' + newStart + ',' + newCount + ' @@');
      for (var bi = 0; bi < body.length; bi++) hunkLines.push(body[bi]);
    }
    return hunkLines;
  }

  function buildUnifiedPatch(origFiles, convertedFiles) {
    if (!convertedFiles || typeof convertedFiles !== 'object') return '';
    var orig = origFiles || Object.create(null);
    var paths = Object.keys(convertedFiles).sort();
    var sections = [];

    for (var i = 0; i < paths.length; i++) {
      var p = paths[i];
      var isNew = !hasOwn(orig, p) || orig[p] == null;
      var oldStr = isNew ? '' : String(orig[p]);
      var newStr = String(convertedFiles[p] == null ? '' : convertedFiles[p]);
      if (!isNew && oldStr === newStr) continue;

      var oldParsed = splitPatchLines(oldStr);
      var newParsed = splitPatchLines(newStr);
      var ops = isNew
        ? newParsed.lines.map(function (ln) { return { type: 'add', text: ln }; })
        : diffLineOps(oldParsed.lines, newParsed.lines);

      var hunks = formatHunks(
        ops,
        !isNew && oldParsed.lines.length > 0 && !oldParsed.hasTrailingNewline,
        newParsed.lines.length > 0 && !newParsed.hasTrailingNewline,
        3
      );
      if (!hunks.length) continue;

      var header = ['diff --git a/' + p + ' b/' + p];
      if (isNew) {
        header.push('new file mode 100644');
        header.push('--- /dev/null');
      } else {
        header.push('--- a/' + p);
      }
      header.push('+++ b/' + p);
      sections.push(header.concat(hunks).join('\n'));
    }

    return sections.length ? (sections.join('\n') + '\n') : '';
  }

  function wireGitHubModal(opts) {
    if (typeof document === 'undefined') return { open: function () {}, close: function () {} };
    var modal = document.getElementById('githubModal');
    var openBtn = document.getElementById('openGitHub');
    var closeBtn = document.getElementById('githubModalClose');
    var cancelBtn = document.getElementById('githubModalCancel');
    var loadBtn = document.getElementById('githubModalLoad');
    var repoIn = document.getElementById('githubRepoInput');
    var branchIn = document.getElementById('githubBranchInput');
    var subpathIn = document.getElementById('githubSubpathInput');
    var tokenIn = document.getElementById('githubTokenInput');
    var autoBeautyChk = document.getElementById('githubAutoBeautify');
    var statusEl = document.getElementById('githubModalStatus');
    if (!modal || !repoIn || !loadBtn) return { open: function () {}, close: function () {} };

    var loading = false;
    function setStatus(msg, cls) {
      if (!statusEl) return;
      statusEl.textContent = msg || '';
      statusEl.className = 'github-modal-status' + (cls ? ' ' + cls : '');
    }
    function open() {
      modal.style.display = 'flex';
      setStatus('', '');
      repoIn.focus();
      repoIn.select();
    }
    function close() {
      if (loading) return;
      modal.style.display = 'none';
    }

    async function runImport() {
      if (loading) return;
      var raw = repoIn.value.trim();
      var spec = parseGitHubInput(raw);
      if (!spec) {
        setStatus('Enter a valid GitHub repo (e.g. owner/repo or https://github.com/owner/repo/tree/main/src).', 'error');
        repoIn.focus();
        return;
      }
      loading = true;
      loadBtn.disabled = true;
      loadBtn.textContent = 'Loading…';
      setStatus('Connecting to GitHub…', 'loading');
      try {
        var res = await loadGitHubRepo(spec, {
          ref: branchIn ? branchIn.value.trim() : '',
          subpath: subpathIn ? subpathIn.value.trim() : '',
          token: tokenIn ? tokenIn.value.trim() : '',
          onProgress: function (p) {
            if (p && p.message) setStatus(p.message, 'loading');
          },
        });
        var files = res.files;
        var fmt = (typeof window !== 'undefined' && window.SanFormat) || null;
        if (autoBeautyChk && autoBeautyChk.checked && fmt) {
          var keys = Object.keys(files);
          for (var i = 0; i < keys.length; i++) {
            var k = keys[i];
            if (/\.(html?|m?js|css)$/i.test(k) && fmt.isMinified(files[k])) {
              files[k] = fmt.formatCode(k, files[k]);
            }
          }
        }
        loading = false;
        loadBtn.disabled = false;
        loadBtn.textContent = 'Load Repo';
        modal.style.display = 'none';
        var label = res.label + (res.truncated ? ' (top ' + Object.keys(files).length + '/' + res.totalMatched + ')' : '');
        if (opts && typeof opts.onLoaded === 'function') {
          await opts.onLoaded(files, label);
        }
      } catch (err) {
        loading = false;
        loadBtn.disabled = false;
        loadBtn.textContent = 'Load Repo';
        setStatus(err && err.message ? err.message : 'Failed to load GitHub repository.', 'error');
      }
    }

    if (openBtn) openBtn.addEventListener('click', open);
    if (closeBtn) closeBtn.addEventListener('click', close);
    if (cancelBtn) cancelBtn.addEventListener('click', close);
    var uploadZipBtn = document.getElementById('githubUploadZipBtn');
    if (uploadZipBtn) {
      uploadZipBtn.addEventListener('click', function () {
        if (loading) return;
        close();
        var fi = document.getElementById('fileInput');
        if (fi) fi.click();
      });
    }
    modal.addEventListener('click', function (ev) {
      if (ev.target === modal) close();
    });
    loadBtn.addEventListener('click', runImport);

    var inputs = [repoIn, branchIn, subpathIn, tokenIn];
    for (var ii = 0; ii < inputs.length; ii++) {
      if (inputs[ii]) {
        inputs[ii].addEventListener('keydown', function (ev) {
          if (ev.key === 'Enter') {
            ev.preventDefault();
            runImport();
          }
        });
      }
    }

    var exBtns = modal.querySelectorAll('[data-gh-repo]');
    for (var ei = 0; ei < exBtns.length; ei++) {
      (function (btn) {
        btn.addEventListener('click', function () {
          repoIn.value = btn.getAttribute('data-gh-repo') || '';
          if (branchIn) branchIn.value = '';
          if (subpathIn) subpathIn.value = '';
          runImport();
        });
      })(exBtns[ei]);
    }

    return { open: open, close: close };
  }

  var api = {
    parseGitHubInput: parseGitHubInput,
    loadGitHubRepo: loadGitHubRepo,
    extractZipBuffer: extractZipBuffer,
    buildUnifiedPatch: buildUnifiedPatch,
    wireGitHubModal: wireGitHubModal,
  };

  if (root && typeof root === 'object') {
    root.SanGit = api;
  }
  if (typeof module === 'object' && module && module.exports) {
    module.exports = api;
  }
})(typeof window !== 'undefined' ? window : (typeof globalThis !== 'undefined' ? globalThis : this));

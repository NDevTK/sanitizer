#!/usr/bin/env node
// test262-audit.js — ECMA-262 conformance & gap detector powered by tc39/test262.
//
// Usage:
//   node jsanalyze/scripts/test262-audit.js [options]
//
// Options:
//   --dir=<subpath>       Restrict to test/<subpath> (repeatable, e.g. --dir=language/expressions)
//   --sample=N            Stratified deterministic sample of N tests (default: 400 if no --dir/--full)
//   --full                Run every matching test without sampling
//   --timeout=MS          Per-test analysis timeoutMs budget (default: 500)
//   --steps=N             Per-test worklistSteps budget (default: 3000)
//   --include-intl        Include test/intl402 (skipped by default; ECMA-402)
//   --include-staging     Include test/staging (skipped by default; stage-3 proposals)
//   --include-parse-neg   Include negative parse/early tests (also checks parser rejection)
//   --show-unsound=N      Show up to N UNSOUND details (default: 30)
//   --show-parse=N        Show up to N PARSE_GAP details (default: 20)
//   --show-unimpl=N       Show up to N UNIMPLEMENTED details (default: 15)
//   --json=<file>         Write full JSON summary to <file>
//   --corpus=<dir>        Path to test262 checkout (default: jsanalyze/.corpus/test262)
//
// Classification buckets (every analyzed test is first V8-verified in vm.Context
// using the exact same harness + wrapper so wrapper/host mismatches never produce
// false UNSOUND alarms):
//   EXACT_PASS      — __t262_pass__ reachable AND __t262_fail__ unreachable
//   UNSOUND         — __t262_pass__ UNREACHABLE (concrete V8 execution was pruned!)
//   UNIMPLEMENTED   — both pass & fail reachable WITH unimplemented/opaque-call assumption
//   SOUND_IMPRECISE — both pass & fail reachable WITHOUT unimplemented/opaque-call assumption
//   PARSE_GAP       — V8 parsed & passed, but jsanalyze failed to parse or threw internally
//   BUDGET          — trace.partial === true (hit timeoutMs or worklistSteps)
//   SKIP_HOST       — V8 oracle did not pass wrapped test (e.g. $262 host API, stage-3, realm)

'use strict';

const fs = require('fs');
const path = require('path');
const vm = require('vm');
const api = require('../index.js');

const DEFAULT_CORPUS = path.join(__dirname, '..', '.corpus', 'test262');

const T262_TYPEDB = api.extendTypeDB({
  roots: {
    __t262_pass__: 'T262PassSentinel',
    __t262_fail__: 'T262FailSentinel',
  },
  types: {
    T262PassSentinel: { call: { returnType: 'undefined' } },
    T262FailSentinel: { call: { returnType: 'undefined' } },
  },
});

const UNIMPL_REASONS = new Set([
  'opaque-call',
  'unimplemented',
  'unsupported-syntax',
  'unmodeled-builtin',
  'unmodeled-global',
  'dynamic-eval',
  'proxy-trap',
]);

function parseArgs(argv) {
  const opts = {
    dirs: [],
    sample: null,
    full: false,
    timeoutMs: 500,
    steps: 3000,
    includeIntl: false,
    includeStaging: false,
    includeParseNeg: false,
    showUnsound: 30,
    showParse: 20,
    showUnimpl: 15,
    jsonOut: null,
    corpusDir: DEFAULT_CORPUS,
  };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a.startsWith('--dir=')) opts.dirs.push(a.slice('--dir='.length));
    else if (a === '--dir' && i + 1 < argv.length) opts.dirs.push(argv[++i]);
    else if (a.startsWith('--sample=')) opts.sample = Math.max(1, Number(a.slice('--sample='.length)) | 0);
    else if (a === '--full') opts.full = true;
    else if (a.startsWith('--timeout=')) opts.timeoutMs = Math.max(10, Number(a.slice('--timeout='.length)) | 0);
    else if (a.startsWith('--steps=')) opts.steps = Math.max(100, Number(a.slice('--steps='.length)) | 0);
    else if (a === '--include-intl') opts.includeIntl = true;
    else if (a === '--include-staging') opts.includeStaging = true;
    else if (a === '--include-parse-neg') opts.includeParseNeg = true;
    else if (a.startsWith('--show-unsound=')) opts.showUnsound = Math.max(0, Number(a.slice('--show-unsound='.length)) | 0);
    else if (a.startsWith('--show-parse=')) opts.showParse = Math.max(0, Number(a.slice('--show-parse='.length)) | 0);
    else if (a.startsWith('--show-unimpl=')) opts.showUnimpl = Math.max(0, Number(a.slice('--show-unimpl='.length)) | 0);
    else if (a.startsWith('--json=')) opts.jsonOut = a.slice('--json='.length);
    else if (a.startsWith('--corpus=')) opts.corpusDir = path.resolve(a.slice('--corpus='.length));
  }
  if (!opts.full && opts.sample == null && opts.dirs.length === 0) {
    opts.sample = 400;
  }
  return opts;
}

// Parse Test262 YAML frontmatter (`/*--- ... ---*/`) without external YAML deps.
function parseFrontmatter(src) {
  const meta = {
    flags: [],
    includes: [],
    features: [],
    negative: null,
  };
  const start = src.indexOf('/*---');
  if (start === -1) return meta;
  const end = src.indexOf('---*/', start + 5);
  if (end === -1) return meta;
  const yaml = src.slice(start + 5, end);
  const lines = yaml.split(/\r?\n/);

  const parseInlineList = (s) => {
    const inner = s.trim().slice(1, -1).trim();
    if (!inner) return [];
    return inner.split(',').map(x => x.trim().replace(/^['"]|['"]$/g, '')).filter(Boolean);
  };

  let curKey = null;
  for (let i = 0; i < lines.length; i++) {
    const line = lines[i];
    if (!line.trim() || line.trim().startsWith('#')) continue;
    const indent = line.length - line.trimStart().length;
    if (indent === 0) {
      const m = line.match(/^([a-zA-Z0-9_-]+)\s*:\s*(.*)$/);
      if (!m) { curKey = null; continue; }
      const k = m[1];
      const v = m[2].trim();
      curKey = k;
      if (k === 'flags' || k === 'includes' || k === 'features') {
        if (v.startsWith('[') && v.endsWith(']')) {
          meta[k] = parseInlineList(v);
          curKey = null;
        }
      } else if (k === 'negative') {
        meta.negative = { phase: null, type: null };
      }
    } else if (curKey === 'flags' || curKey === 'includes' || curKey === 'features') {
      const bm = line.trim().match(/^-\s+(.+)$/);
      if (bm) meta[curKey].push(bm[1].trim().replace(/^['"]|['"]$/g, ''));
    } else if (curKey === 'negative' && meta.negative) {
      const pm = line.trim().match(/^(phase|type)\s*:\s*(.+)$/);
      if (pm) meta.negative[pm[1]] = pm[2].trim().replace(/^['"]|['"]$/g, '');
    }
  }
  return meta;
}

// Iterative directory walk returning relative paths under `testRoot`.
function collectTestFiles(testRoot, opts) {
  const roots = opts.dirs.length > 0
    ? opts.dirs.map(d => path.join(testRoot, d.replace(/^test\//, '')))
    : [testRoot];
  const files = [];
  for (const r of roots) {
    if (!fs.existsSync(r)) {
      console.error('Missing directory: ' + r);
      continue;
    }
    const st = fs.statSync(r);
    if (st.isFile()) {
      if (r.endsWith('.js') && !r.endsWith('_FIXTURE.js')) {
        files.push(path.relative(testRoot, r));
      }
      continue;
    }
    const stack = [r];
    while (stack.length > 0) {
      const cur = stack.pop();
      const entries = fs.readdirSync(cur).sort();
      for (let i = entries.length - 1; i >= 0; i--) {
        const name = entries[i];
        const full = path.join(cur, name);
        const rel = path.relative(testRoot, full);
        const est = fs.statSync(full);
        if (est.isDirectory()) {
          if (opts.dirs.length === 0) {
            if (!opts.includeIntl && rel === 'intl402') continue;
            if (!opts.includeStaging && rel === 'staging') continue;
          }
          stack.push(full);
        } else if (name.endsWith('.js') && !name.endsWith('_FIXTURE.js')) {
          files.push(rel);
        }
      }
    }
  }
  files.sort();
  return files;
}

// Stratified deterministic sample spread evenly across spec subdirectories.
function selectSample(files, sampleSize) {
  if (sampleSize == null || files.length <= sampleSize) return files;
  const byBucket = new Map();
  for (const f of files) {
    const parts = f.split(path.sep);
    const key = parts.slice(0, Math.min(3, parts.length - 1)).join('/');
    let arr = byBucket.get(key);
    if (!arr) { arr = []; byBucket.set(key, arr); }
    arr.push(f);
  }
  const allBuckets = Array.from(byBucket.keys()).sort().map(k => byBucket.get(k));
  const picked = [];
  if (allBuckets.length >= sampleSize) {
    for (let i = 0; i < sampleSize; i++) {
      const bi = Math.floor((i * allBuckets.length) / sampleSize);
      const b = allBuckets[bi];
      picked.push(b[i % b.length]);
    }
    return Array.from(new Set(picked)).slice(0, sampleSize);
  }
  const cursors = new Array(allBuckets.length).fill(0);
  const perBucket = Math.ceil(sampleSize / allBuckets.length);
  const strides = allBuckets.map(b => Math.max(1, Math.floor(b.length / Math.max(1, perBucket))));
  let remaining = sampleSize;
  let round = 0;
  while (remaining > 0) {
    let progressed = false;
    for (let bi = 0; bi < allBuckets.length && remaining > 0; bi++) {
      const b = allBuckets[bi];
      if (cursors[bi] < b.length) {
        const idx = (cursors[bi] * strides[bi] + round) % b.length;
        cursors[bi]++;
        picked.push(b[idx]);
        remaining--;
        progressed = true;
      }
    }
    if (!progressed) break;
    round++;
  }
  return Array.from(new Set(picked)).slice(0, sampleSize);
}

function loadHarnessCache(harnessDir) {
  const cache = new Map();
  return (name) => {
    if (cache.has(name)) return cache.get(name);
    const full = path.join(harnessDir, name);
    const txt = fs.existsSync(full) ? fs.readFileSync(full, 'utf8') : null;
    cache.set(name, txt);
    return txt;
  };
}

function buildWrappedSource(src, meta, getHarness) {
  const flags = new Set(meta.flags);
  const isModule = flags.has('module');
  const isRaw = flags.has('raw');
  const isAsync = flags.has('async');
  const isOnlyStrict = flags.has('onlyStrict');
  const neg = meta.negative;

  // Currently skip module / raw-with-directives / async-only when unsupported by vm.Script oracle.
  if (isModule) return { skip: 'module' };
  if (isAsync) return { skip: 'async' };
  if (neg && (neg.phase === 'parse' || neg.phase === 'early' || neg.phase === 'resolution')) {
    return { parseNegative: true, isOnlyStrict, expectedType: neg.type || 'SyntaxError', src };
  }

  let harness = '';
  if (!isRaw) {
    const reqs = ['sta.js', 'assert.js'].concat(meta.includes || []);
    const seen = new Set();
    for (const inc of reqs) {
      if (seen.has(inc)) continue;
      seen.add(inc);
      const h = getHarness(inc);
      if (h == null) return { skip: 'missing-harness:' + inc };
      harness += h + '\n';
    }
  }

  const strictPrefix = isOnlyStrict ? '"use strict";\n' : '';
  let wrapped;
  if (neg && neg.phase === 'runtime') {
    const expType = neg.type || 'Error';
    wrapped =
      strictPrefix +
      harness +
      'var __t262_ok__ = false;\n' +
      'var __t262_err__ = null;\n' +
      'try {\n' +
      src +
      '\n__t262_err__ = "expected-throw:" + ' + JSON.stringify(expType) + ';\n' +
      '} catch (__t262_e__) {\n' +
      '  if (__t262_e__ && typeof __t262_e__ === "object" && __t262_e__ instanceof ' + expType + ') {\n' +
      '    __t262_ok__ = true;\n' +
      '  } else {\n' +
      '    __t262_err__ = __t262_e__;\n' +
      '  }\n' +
      '}\n' +
      'if (__t262_ok__) __t262_pass__(); else __t262_fail__(__t262_err__);\n';
  } else {
    wrapped =
      strictPrefix +
      harness +
      'var __t262_ok__ = false;\n' +
      'var __t262_err__ = null;\n' +
      'try {\n' +
      src +
      '\n__t262_ok__ = true;\n' +
      '} catch (__t262_e__) {\n' +
      '  __t262_err__ = __t262_e__;\n' +
      '}\n' +
      'if (__t262_ok__) __t262_pass__(); else __t262_fail__(__t262_err__);\n';
  }
  return { wrapped, isRuntimeNeg: !!(neg && neg.phase === 'runtime') };
}

process.on('unhandledRejection', () => {});

function verifyWithV8(code) {
  let passed = false;
  let failed = false;
  let failErr = null;
  const ctx = vm.createContext({
    __t262_pass__: () => { passed = true; },
    __t262_fail__: (e) => { failed = true; failErr = e; },
  });
  try {
    const script = new vm.Script(code, {
      importModuleDynamically: () => { throw new Error('dynamic-import-disabled'); },
    });
    script.runInContext(ctx, { timeout: 250 });
  } catch (e) {
    return { ok: false, reason: 'v8-throw:' + (e && e.name ? e.name : String(e)) };
  }
  if (passed && !failed) return { ok: true };
  const msg = failErr && failErr.message ? String(failErr.message).slice(0, 80) : String(failErr || '');
  return { ok: false, reason: failed ? ('v8-fail:' + msg) : 'v8-no-pass' };
}

function dirGroup(relPath) {
  const parts = relPath.split(path.sep);
  return parts.slice(0, Math.min(3, parts.length - 1)).join('/');
}

function summarizeFailArgs(calls) {
  const msgs = [];
  for (let i = 0; i < calls.length; i++) {
    const c = calls[i];
    if (!c || !c.callee) continue;
    if (c.callee.typeName === 'T262FailSentinel' || c.callee.calleeName === '__t262_fail__') {
      const a0 = c.args && c.args[0];
      if (!a0) continue;
      if (a0.kind === 'concrete' && a0.value != null) msgs.push(String(a0.value));
      else if (a0.kind === 'object' && a0.fields && a0.fields.message && a0.fields.message.kind === 'concrete') {
        msgs.push(String(a0.fields.message.value));
      } else if (a0.typeName) {
        msgs.push(a0.typeName);
      }
    }
  }
  return Array.from(new Set(msgs)).slice(0, 3);
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const testRoot = path.join(opts.corpusDir, 'test');
  const harnessDir = path.join(opts.corpusDir, 'harness');
  if (!fs.existsSync(testRoot) || !fs.existsSync(harnessDir)) {
    console.error('Test262 corpus not found at: ' + opts.corpusDir);
    console.error('Clone with: git clone --depth 1 --single-branch https://github.com/tc39/test262.git jsanalyze/.corpus/test262');
    process.exit(1);
  }

  const allFiles = collectTestFiles(testRoot, opts);
  const selected = selectSample(allFiles, opts.sample);
  const getHarness = loadHarnessCache(harnessDir);

  const counts = {
    EXACT_PASS: 0,
    UNSOUND: 0,
    UNIMPLEMENTED: 0,
    SOUND_IMPRECISE: 0,
    PARSE_GAP: 0,
    BUDGET: 0,
    SKIP_HOST: 0,
    PARSE_NEG_OK: 0,
    PARSE_NEG_ACCEPT: 0,
  };
  const byDir = new Map();
  const byAssumption = new Map();
  const unsoundList = [];
  const parseList = [];
  const unimplList = [];
  const tStart = Date.now();

  const bumpDir = (grp, bucket) => {
    let rec = byDir.get(grp);
    if (!rec) {
      rec = { EXACT_PASS: 0, UNSOUND: 0, UNIMPLEMENTED: 0, SOUND_IMPRECISE: 0, PARSE_GAP: 0, BUDGET: 0, total: 0 };
      byDir.set(grp, rec);
    }
    rec[bucket] = (rec[bucket] || 0) + 1;
    rec.total++;
  };

  for (let i = 0; i < selected.length; i++) {
    const rel = selected[i];
    const full = path.join(testRoot, rel);
    const src = fs.readFileSync(full, 'utf8');
    const meta = parseFrontmatter(src);
    const built = buildWrappedSource(src, meta, getHarness);

    if (built.skip) {
      counts.SKIP_HOST++;
      continue;
    }

    if (built.parseNegative) {
      if (!opts.includeParseNeg) {
        counts.SKIP_HOST++;
        continue;
      }
      const strictSrc = built.isOnlyStrict ? '"use strict";\n' + built.src : built.src;
      let v8Rejected = false;
      try { new vm.Script(strictSrc); } catch (_) { v8Rejected = true; }
      if (!v8Rejected) {
        counts.SKIP_HOST++;
        continue;
      }
      let jsaRejected = false;
      try {
        api.parse(strictSrc, { sourceType: 'script' });
      } catch (_) {
        jsaRejected = true;
      }
      if (jsaRejected) counts.PARSE_NEG_OK++;
      else counts.PARSE_NEG_ACCEPT++;
      continue;
    }

    const v8 = verifyWithV8(built.wrapped);
    if (!v8.ok) {
      counts.SKIP_HOST++;
      continue;
    }

    const grp = dirGroup(rel);
    let trace = null;
    let internalErr = null;
    try {
      trace = await api.analyze(built.wrapped, {
        z3: false,
        typeDB: T262_TYPEDB,
        budget: { timeoutMs: opts.timeoutMs, worklistSteps: opts.steps },
      });
    } catch (e) {
      internalErr = e;
    }

    if (internalErr) {
      counts.PARSE_GAP++;
      bumpDir(grp, 'PARSE_GAP');
      parseList.push({ file: rel, err: String(internalErr && internalErr.message || internalErr).slice(0, 140), features: meta.features });
      continue;
    }

    const assumptions = Array.isArray(trace.assumptions) ? trace.assumptions : [];
    const parseErr = assumptions.find(a => a && a.reason === 'parse-error');
    if (parseErr) {
      counts.PARSE_GAP++;
      bumpDir(grp, 'PARSE_GAP');
      parseList.push({ file: rel, err: String(parseErr.details || parseErr.message || 'parse-error').slice(0, 140), features: meta.features });
      continue;
    }

    if (trace.partial) {
      counts.BUDGET++;
      bumpDir(grp, 'BUDGET');
      continue;
    }

    const calls = Array.isArray(trace.calls) ? trace.calls : [];
    let passReached = false;
    let failReached = false;
    for (let ci = 0; ci < calls.length; ci++) {
      const c = calls[ci];
      if (!c || !c.callee) continue;
      if (c.callee.typeName === 'T262PassSentinel' || c.callee.calleeName === '__t262_pass__') passReached = true;
      if (c.callee.typeName === 'T262FailSentinel' || c.callee.calleeName === '__t262_fail__') failReached = true;
    }

    const reasons = new Set();
    for (let ai = 0; ai < assumptions.length; ai++) {
      const a = assumptions[ai];
      if (a && a.reason) reasons.add(a.reason);
    }

    if (!passReached) {
      counts.UNSOUND++;
      bumpDir(grp, 'UNSOUND');
      unsoundList.push({
        file: rel,
        failReached,
        failMsgs: summarizeFailArgs(calls),
        reasons: Array.from(reasons),
        features: meta.features,
        runtimeNeg: built.isRuntimeNeg,
      });
    } else if (!failReached) {
      counts.EXACT_PASS++;
      bumpDir(grp, 'EXACT_PASS');
    } else {
      let hasUnimpl = false;
      for (const r of reasons) {
        byAssumption.set(r, (byAssumption.get(r) || 0) + 1);
        if (UNIMPL_REASONS.has(r)) hasUnimpl = true;
      }
      if (hasUnimpl) {
        counts.UNIMPLEMENTED++;
        bumpDir(grp, 'UNIMPLEMENTED');
        const details = assumptions
          .filter(a => a && UNIMPL_REASONS.has(a.reason))
          .map(a => a.reason + ':' + String(a.details || '').slice(0, 70))
          .slice(0, 2);
        unimplList.push({ file: rel, details, features: meta.features });
      } else {
        counts.SOUND_IMPRECISE++;
        bumpDir(grp, 'SOUND_IMPRECISE');
      }
    }
  }

  const elapsedMs = Date.now() - tStart;
  const analyzed = counts.EXACT_PASS + counts.UNSOUND + counts.UNIMPLEMENTED +
    counts.SOUND_IMPRECISE + counts.PARSE_GAP + counts.BUDGET;
  const pct = (n) => analyzed > 0 ? ((100 * n / analyzed).toFixed(1) + '%') : '0.0%';

  console.log('\nTest262 ECMA-262 Gap Audit');
  console.log('='.repeat(68));
  console.log('Discovered: ' + allFiles.length + '  Selected: ' + selected.length +
    '  Analyzed (V8-verified): ' + analyzed + '  Skipped (host/mode): ' + counts.SKIP_HOST +
    '  Time: ' + elapsedMs + ' ms');
  console.log('-'.repeat(68));
  console.log('  EXACT_PASS      : ' + String(counts.EXACT_PASS).padStart(5) + '  (' + pct(counts.EXACT_PASS) + ')');
  console.log('  SOUND_IMPRECISE : ' + String(counts.SOUND_IMPRECISE).padStart(5) + '  (' + pct(counts.SOUND_IMPRECISE) + ')');
  console.log('  UNIMPLEMENTED   : ' + String(counts.UNIMPLEMENTED).padStart(5) + '  (' + pct(counts.UNIMPLEMENTED) + ')');
  console.log('  UNSOUND         : ' + String(counts.UNSOUND).padStart(5) + '  (' + pct(counts.UNSOUND) + ')  <-- concrete V8 path pruned!');
  console.log('  PARSE_GAP       : ' + String(counts.PARSE_GAP).padStart(5) + '  (' + pct(counts.PARSE_GAP) + ')');
  console.log('  BUDGET          : ' + String(counts.BUDGET).padStart(5) + '  (' + pct(counts.BUDGET) + ')');
  if (opts.includeParseNeg) {
    console.log('  PARSE_NEG_OK    : ' + String(counts.PARSE_NEG_OK).padStart(5) + '  PARSE_NEG_ACCEPT: ' + counts.PARSE_NEG_ACCEPT);
  }

  // Heatmap of directories ranked by UNSOUND, then PARSE_GAP, then UNIMPLEMENTED.
  const dirRows = Array.from(byDir.entries())
    .sort((a, b) => (b[1].UNSOUND - a[1].UNSOUND) || (b[1].PARSE_GAP - a[1].PARSE_GAP) || (b[1].UNIMPLEMENTED - a[1].UNIMPLEMENTED) || (b[1].total - a[1].total))
    .slice(0, 25);
  if (dirRows.length > 0) {
    console.log('\nTop Spec Directories (sorted by UNSOUND -> PARSE_GAP -> UNIMPLEMENTED):');
    console.log('  ' + 'Directory'.padEnd(36) + 'Tot  Exact Unsnd Unimp Imprc Parse  Budg');
    for (const [d, r] of dirRows) {
      console.log('  ' + d.slice(0, 35).padEnd(36) +
        String(r.total).padStart(3) + '  ' +
        String(r.EXACT_PASS).padStart(5) + ' ' +
        String(r.UNSOUND).padStart(5) + ' ' +
        String(r.UNIMPLEMENTED).padStart(5) + ' ' +
        String(r.SOUND_IMPRECISE).padStart(5) + ' ' +
        String(r.PARSE_GAP).padStart(5) + ' ' +
        String(r.BUDGET).padStart(5));
    }
  }

  if (byAssumption.size > 0) {
    console.log('\nTop Assumption Reasons on Imprecise/Unimplemented Tests:');
    const topA = Array.from(byAssumption.entries()).sort((a, b) => b[1] - a[1]).slice(0, 12);
    for (const [r, c] of topA) {
      console.log('  ' + r.padEnd(28) + c);
    }
  }

  if (unsoundList.length > 0 && opts.showUnsound > 0) {
    console.log('\nUNSOUND Cases (' + Math.min(opts.showUnsound, unsoundList.length) + ' of ' + unsoundList.length + '):');
    for (const u of unsoundList.slice(0, opts.showUnsound)) {
      console.log('  [UNSOUND' + (u.failReached ? ':PROVED_FAIL' : ':DEAD') + (u.runtimeNeg ? ':NEG' : '') + '] ' + u.file +
        (u.failMsgs.length ? '  msg=' + JSON.stringify(u.failMsgs) : '') +
        (u.reasons.length ? '  assumptions=' + u.reasons.join(',') : ''));
    }
  }

  if (parseList.length > 0 && opts.showParse > 0) {
    console.log('\nPARSE_GAP Cases (' + Math.min(opts.showParse, parseList.length) + ' of ' + parseList.length + '):');
    for (const p of parseList.slice(0, opts.showParse)) {
      console.log('  [PARSE] ' + p.file + '  ' + p.err);
    }
  }

  if (unimplList.length > 0 && opts.showUnimpl > 0) {
    console.log('\nUNIMPLEMENTED Sample (' + Math.min(opts.showUnimpl, unimplList.length) + ' of ' + unimplList.length + '):');
    for (const u of unimplList.slice(0, opts.showUnimpl)) {
      console.log('  [UNIMPL] ' + u.file + '  ' + u.details.join(' | '));
    }
  }

  if (opts.jsonOut) {
    const report = {
      elapsedMs,
      discovered: allFiles.length,
      selected: selected.length,
      analyzed,
      counts,
      byDir: Object.fromEntries(byDir),
      byAssumption: Object.fromEntries(byAssumption),
      unsound: unsoundList,
      parseGaps: parseList,
      unimplemented: unimplList,
    };
    fs.writeFileSync(opts.jsonOut, JSON.stringify(report, null, 2));
    console.log('\nWrote JSON report to ' + opts.jsonOut);
  }
}

main().catch((e) => {
  console.error(e);
  process.exit(1);
});

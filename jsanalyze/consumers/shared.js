// shared.js — shared trace-resolution, option-forwarding, and abort helpers
// for security consumers. Imports ONLY the public core API (`../src/index.js`).

'use strict';

const { analyze, defaultTypeDB: TDB } = require('../src/index.js');

const ANALYZE_OPTION_KEYS = Object.freeze([
  'accept',
  'watchers',
  'smtTimeoutMs',
  'z3',
  'solver',
  'signal',
  'sourceType',
  'inputType',
  'platform',
  'project',
  'contextUrl',
  'fetchExternal',
  'loadExternal',
  'logger',
  'onCall',
  'onFlow',
  'budget',
  'profile',
  'closedWorld',
  'probes',
]);

function assertPlainOptions(caller, options) {
  if (options !== undefined && (typeof options !== 'object' || options === null || Array.isArray(options))) {
    throw new TypeError(caller + ': options must be a plain object');
  }
}

function isTrace(value) {
  return !!(
    value &&
    typeof value === 'object' &&
    value.schemaVersion === '2' &&
    value.reachability instanceof Map &&
    Array.isArray(value.assumptions)
  );
}

function extractAnalyzeOptions(options) {
  const opts = options || {};
  const out = {};
  if (opts.typeDB !== undefined) out.typeDB = opts.typeDB;
  else if (opts.platform !== 'node') out.typeDB = TDB;
  for (let i = 0; i < ANALYZE_OPTION_KEYS.length; i++) {
    const k = ANALYZE_OPTION_KEYS[i];
    if (opts[k] !== undefined) out[k] = opts[k];
  }
  return out;
}

async function resolveTrace(inputOrTrace, options, caller) {
  assertPlainOptions(caller, options);
  if (isTrace(inputOrTrace)) return inputOrTrace;
  if (options && options.trace) return options.trace;
  return await analyze(inputOrTrace, extractAnalyzeOptions(options));
}

function checkAborted(signal) {
  if (!signal || !signal.aborted) return;
  const reason = signal.reason;
  if (reason instanceof Error && reason.name === 'AbortError') throw reason;
  const msg = (reason instanceof Error && reason.message)
    ? reason.message
    : (typeof reason === 'string' && reason.length > 0 ? reason : 'Analysis aborted');
  const err = new Error(msg);
  err.name = 'AbortError';
  err.code = 'ABORT_ERR';
  if (reason !== undefined) err.cause = reason;
  throw err;
}

module.exports = Object.freeze({
  assertPlainOptions,
  isTrace,
  extractAnalyzeOptions,
  resolveTrace,
  checkAborted,
});

// audit.js — unified single-pass security audit over one shared Trace.
//
// Runs `analyze(input, options)` ONCE (or reuses an already-computed Trace)
// and projects every requested security consumer from that shared Trace with
// per-pass fault isolation so a failure in one pass never hides the others
// and always sets `partial: true` with an error warning.

'use strict';

const { query } = require('../src/index.js');
const { assertPlainOptions, isTrace, resolveTrace, checkAborted } = require('./shared.js');
const taintReport = require('./taint-report.js');
const cspDerive = require('./csp-derive.js');
const fetchTrace = require('./fetch-trace.js');
const domConvert = require('./dom-convert.js');

function recordError(warnings, label, err) {
  warnings.push({
    severity: 'error',
    message: label + ' failed: ' + (err && err.message ? err.message : String(err)),
  });
}

async function audit(inputOrTrace, options) {
  assertPlainOptions('security.audit', options);
  options = options || {};
  checkAborted(options.signal);

  const baseTrace = await resolveTrace(inputOrTrace, options, 'security.audit');
  checkAborted(options.signal);

  const self = (this && typeof this === 'object') ? this : null;
  const trMod = (self && self.taintReport) || taintReport;
  const cspMod = (self && self.cspDerive) || cspDerive;
  const ftMod = (self && self.fetchTrace) || fetchTrace;
  const dcMod = (self && self.domConvert) || domConvert;

  const warnings = Array.isArray(baseTrace.warnings) ? baseTrace.warnings.slice() : [];
  let partial = !!baseTrace.partial;
  let enrichedTrace = baseTrace;

  let deadCode = null;
  if (options.deadCode !== false) {
    try {
      const dcOpts = (options.deadCode && typeof options.deadCode === 'object')
        ? options.deadCode
        : undefined;
      deadCode = query.deadCode(baseTrace, dcOpts);
    } catch (err) {
      if (err && err.name === 'AbortError') throw err;
      partial = true;
      recordError(warnings, 'deadCode', err);
    }
  }

  let attackerSlice = null;
  if (options.attackerSlice !== false) {
    try {
      const asOpts = (options.attackerSlice && typeof options.attackerSlice === 'object')
        ? options.attackerSlice
        : undefined;
      attackerSlice = query.attackerSlice(baseTrace, asOpts);
    } catch (err) {
      if (err && err.name === 'AbortError') throw err;
      partial = true;
      recordError(warnings, 'attackerSlice', err);
    }
  }

  let taint = null;
  if (options.taint !== false) {
    try {
      const trOpts = Object.assign({}, options, { deadCode: false, attackerSlice: false, includeTrace: true });
      taint = await trMod.analyze(baseTrace, trOpts);
      if (taint && taint.trace) enrichedTrace = taint.trace;
      if (taint && deadCode !== null) {
        taint.deadCode = deadCode;
        if (taint.counts) taint.counts.deadCode = deadCode.summary.total;
      }
      if (taint && attackerSlice !== null) {
        taint.attackerSlice = attackerSlice;
        if (taint.counts) taint.counts.attackSurface = attackerSlice.summary.statements;
      }
    } catch (err) {
      if (err && err.name === 'AbortError') throw err;
      partial = true;
      recordError(warnings, 'taintReport', err);
    }
  }

  let csp = null;
  if (options.csp !== false) {
    try {
      csp = await cspMod.fromTrace(enrichedTrace, options);
    } catch (err) {
      if (err && err.name === 'AbortError') throw err;
      partial = true;
      recordError(warnings, 'cspDerive', err);
    }
  }

  let fetches = [];
  if (options.fetches !== false) {
    try {
      fetches = await ftMod.fromTrace(enrichedTrace, options);
    } catch (err) {
      if (err && err.name === 'AbortError') throw err;
      partial = true;
      recordError(warnings, 'fetchTrace', err);
    }
  }

  let converted = null;
  if (options.convert === true) {
    try {
      checkAborted(options.signal);
      const convOpts = Object.assign({}, options, { trace: enrichedTrace });
      const convTarget = (isTrace(inputOrTrace) || typeof inputOrTrace === 'string')
        ? enrichedTrace
        : inputOrTrace;
      converted = await dcMod.convertProjectDetailed(convTarget, convOpts);
    } catch (err) {
      if (err && err.name === 'AbortError') throw err;
      partial = true;
      recordError(warnings, 'convertProject', err);
    }
  }

  return {
    schemaVersion: '2',
    trace: enrichedTrace,
    taint,
    deadCode,
    attackerSlice,
    csp,
    fetches,
    converted,
    assumptions: enrichedTrace.assumptions || [],
    rejectedAssumptions: enrichedTrace.rejectedAssumptions || [],
    externalScripts: (enrichedTrace.htmlResources && enrichedTrace.htmlResources.scripts) || [],
    partial,
    warnings,
  };
}

module.exports = Object.freeze({
  audit,
});

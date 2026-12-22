// jsanalyze/security.js — Security consumers built strictly over the public
// core API (`jsanalyze/core`).

'use strict';

module.exports = Object.freeze({
  audit: require('./consumers/audit.js').audit,
  taintReport: require('./consumers/taint-report.js'),
  cspDerive: require('./consumers/csp-derive.js'),
  domConvert: require('./consumers/dom-convert.js'),
  fetchTrace: require('./consumers/fetch-trace.js'),
  htmlTemplates: require('./consumers/html-templates.js'),
  pocOracle: require('./consumers/poc-oracle.js'),
});

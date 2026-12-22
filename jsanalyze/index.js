// jsanalyze — public package entry point
//
// Exposes the core static analysis library (`analyze`, `createAnalyzer`,
// `parse`, `ast`, `query`, `smt`, `z3`, `html`, `external`, `defaultTypeDB`,
// `extendTypeDB`, `createTypeDB`, `AssumptionTracker`, `REASONS`,
// `DEFAULT_ACCEPT`, `resetCache`) plus the `security` namespace:
//   * `security.taintReport`   (taint flows, PoC synthesis & dead-code analysis)
//   * `security.cspDerive`     (minimal CSP synthesis & taint-derived warnings)
//   * `security.domConvert`    (safe DOM source-to-source rewriter)
//   * `security.fetchTrace`    (network endpoint & parameter discovery)
//   * `security.htmlTemplates` (HTML sink template extractor)
//   * `security.pocOracle`     (HTML/JS execution context oracle)
//
// For core-engine-only imports (zero consumer modules loaded), import
// `jsanalyze/core` (`./src/index.js`).

'use strict';

const core = require('./src/index.js');
const security = require('./security.js');

module.exports = Object.freeze(Object.assign({}, core, {
  security,
}));

// domain/kinds.js — Closed abstract Value-kind enumeration (`V`).
//
// Leaf module with zero dependencies so lower-layer domain modules
// (`domain/positional-facts.js`, `domain/product.js`, `domain/value.js`)
// can share `V` without circular requires or runtime registration hooks.

'use strict';

const V = Object.freeze({
  BOTTOM:       'bottom',      // ⊥ — no value / unreachable
  CONCRETE:     'concrete',    // single primitive or ObjRef
  ONE_OF:       'oneOf',       // finite set of concretes
  INTERVAL:     'interval',    // numeric [lo, hi]
  STR_PATTERN:  'strPattern',  // string with prefix/suffix/contains refinements
  OBJECT:       'object',      // heap object reference
  CLOSURE:      'closure',     // function closure
  BOUND_METHOD: 'boundMethod', // detached/native built-in or host method reference
  KEY_LIST:     'keyList',     // immutable own-key list for exact for-in iteration
  OPAQUE:       'opaque',      // unknown; records an assumption chain
  DISJUNCT:     'disjunct',    // disjunction of incompatible-shape variants
  TOP:          'top',         // ⊤ — any value
});

module.exports = Object.freeze({ V });

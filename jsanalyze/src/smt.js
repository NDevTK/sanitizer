// smt.js — AST-first SMT-LIB v2 formula primitives.
//
// Every constructor builds an immutable structural AST node (`.ast`) and
// exposes `.expr` via a lazy, memoized enumerable getter serialized by
// `serializeSmtAst` — avoiding intermediate string concatenation during
// analysis and eliminating re-parsing in AST rewriters & evaluators.
//
// Formula shape:
//   {
//     ast:         SmtAst  -- { lit } | { int } | { bool } | { sym, piped? } | { op, args }
//     expr:        string  -- lazy cached SMT-LIB s-expression
//     sorts:       { [symName]: 'Int' | 'String' | 'Bool' }
//     isBool:      boolean
//     value?:      { kind: 'bool'|'int'|'str'|..., val }
//     symName?:    string
//     stringResult?: bool
//     incompatible?: bool
//   }
//
// All helpers are total, iterative, and catch-free.

'use strict';

const {
  quoteName, unquoteName, quoteString, mergeSorts, isStringSide, sortOf,
  astOf, astHash, astEquals, _mkFormula, mkWitnessOnly, toBoolAst, toBool,
  parseSmtStringLit, readSmtSexp, parseSmtExpr, nodeKey, serializeSmtAst, rewriteSmtAst,
} = require('./smt/ast.js');
const {
  mkSym, mkConst, mkApp, toBoolFormula, extractPathDelta, diffPathPrefix,
  mkNot, mkAnd, mkOr, mkOrMany, mkCmp, mkConcat, mkLength, mkContains,
  mkPrefixOf, mkSuffixOf, mkInRe, mkSubstr, mkAt, mkIndexOf, mkLastIndexOf,
  mkReplace, mkReplaceAll, mkToLower, mkToUpper, mkArith, mkIte, hasSym, emitDeclarations,
} = require('./smt/builders.js');
const {
  encodeBase64Latin1, decodeBase64Latin1, encodePercentUtf8, decodePercentUtf8,
  decodeJsonStringInner, evalSmtString, tryWitnessSat,
} = require('./smt/eval.js');
const {
  extractStaticPrefix, extractConcatParts, extractConcatPattern, renameSymbols,
  reduceReplaceAllNoOp, replaceAllEliminatesSubstr, pathForbidsPayloadSubstr,
} = require('./smt/transforms.js');

module.exports = Object.freeze({
  mkSym, mkConst, mkApp, toBoolFormula, extractPathDelta, diffPathPrefix, mkNot, mkAnd, mkOr, mkOrMany, mkCmp,
  mkConcat, mkLength, mkContains, mkPrefixOf, mkSuffixOf, mkInRe, mkSubstr,
  mkAt, mkIndexOf, mkLastIndexOf, mkReplace, mkReplaceAll, mkToLower, mkToUpper,
  mkArith, mkIte, mkWitnessOnly,
  hasSym, emitDeclarations,
  astOf, astEquals, astHash, parseSmtExpr, serializeSmtAst, rewriteSmtAst, renameSymbols, nodeKey, readSmtSexp, parseSmtStringLit,
  extractStaticPrefix, extractConcatParts, extractConcatPattern, evalSmtString, tryWitnessSat,
  reduceReplaceAllNoOp, replaceAllEliminatesSubstr, pathForbidsPayloadSubstr,
  encodeBase64Latin1, decodeBase64Latin1,
  encodePercentUtf8, decodePercentUtf8, decodeJsonStringInner,
  _internals: Object.freeze({ quoteName, unquoteName, quoteString, mergeSorts, toBool, toBoolAst, isStringSide, sortOf, mkFormula: _mkFormula }),
});

// regex.js — the engine's single ECMAScript regular-expression front end.
//
// Every piece of the engine that reasons about a regex taken from the
// analysed program goes through this module:
//
//   * `parseRegex(pattern, flags)` — a real parser for ECMAScript regex
//     syntax producing an AST (alternation, sequences, capturing / named /
//     non-capturing groups, lookaround, character classes with ranges,
//     negation and escapes, `\d \w \s`, `\xHH`, `\uHHHH`, `\u{…}`, `\cX`,
//     legacy octal, quantifiers incl. lazy, anchors, `\b`, backreferences,
//     dot, flags `d g i m s u v y`).
//   * semantic queries over the AST: which top-level alternatives are
//     anchored, the alphabet of a (sub)pattern, exact finite languages,
//     abstract runs of a character transducer over the pattern, capture
//     group summaries, and a structural linear/polynomial-time check that
//     gates native evaluation of program regexes.
//
// Design rule: the parser FAILS CLOSED. Anything it does not understand
// (`v`-mode class set operations, inline modifiers, Unicode property
// escapes it cannot enumerate, malformed input) yields `{ ok: false }`
// or an "unknown" character set, and every caller treats that as "no
// fact / do not evaluate". A wrong guess here turns into a silently
// dropped vulnerability, so there are no heuristics.
//
// Strictly iterative (explicit stacks), catch-free, zero dependencies.

'use strict';

const {
  NATIVE_REGEX_STEP_BUDGET,
  REGEX_VM_STEP_BUDGET,
  REGEX_FINITE_LANGUAGE_LIMIT,
} = require('./bounds.js');
const {
  csNormalize, csFromChars, csUnion, csNegate, csHas, csSize, csIntersects, csSubset,
  CS_DIGIT, CS_WORD, CS_SPACE,
} = require('./regex/charset.js');
const {
  parseRegex, parseValue, parseFlags, flagsToString, regexSourceOf,
} = require('./regex/parser.js');
const {
  atomSet, globalRemovedCharSet, topAlternatives, containsKind,
  alphabet, lengthRange, finiteLanguageBound, enumerateLanguage,
  buildNfa, runTransducer, nfaMayAccept, guardSummary, isStateful,
  captureGroups, executionProfile, estimatedSteps,
} = require('./regex/automata.js');
const {
  hasRangeClass, regexToSmtReAst, nodeLiteralAffixes,
  isSuffixInsensitive, prefixTestRefuted, concatPiecesTestRefuted,
  tokenSetTestRefuted, isAsciiWsTokenExtractRegex, analyzePrefixLockedExec,
} = require('./regex/prefix-smt.js');
const { createBoundedMatcher } = require('./regex/vm.js');

module.exports = {
  parseRegex,
  parseValue,
  parseFlags,
  flagsToString,
  regexSourceOf,
  // character sets
  csNormalize, csFromChars, csUnion, csNegate, csHas, csSize, csIntersects, csSubset,
  CS_DIGIT, CS_WORD, CS_SPACE,
  // queries
  atomSet,
  globalRemovedCharSet,
  topAlternatives,
  containsKind,
  alphabet,
  lengthRange,
  finiteLanguageBound,
  enumerateLanguage,
  hasRangeClass,
  regexToSmtReAst,
  buildNfa,
  runTransducer,
  nfaMayAccept,
  guardSummary,
  isStateful,
  captureGroups,
  nodeLiteralAffixes,
  executionProfile,
  estimatedSteps,
  isSuffixInsensitive,
  prefixTestRefuted,
  concatPiecesTestRefuted,
  tokenSetTestRefuted,
  isAsciiWsTokenExtractRegex,
  analyzePrefixLockedExec,
  createBoundedMatcher,
  NATIVE_REGEX_STEP_BUDGET,
  REGEX_VM_STEP_BUDGET,
  REGEX_FINITE_LANGUAGE_LIMIT,
};

// html-templates.js — structured HTML-template extraction
// from JS accumulator patterns (Wave 12d / D11.1).
//
// Observation: a lot of real-world code builds HTML by
// concatenating strings at runtime — `var H = '<nav>'; for
// (...) { H += '<a>'+item+'</a>'; } ...; el.innerHTML = H;`
// is the canonical shape. The value that reaches the
// innerHTML sink is not a compile-time constant, but the
// STRUCTURE of the HTML being built IS static: the engine
// can recognise the accumulator pattern and record what the
// final DOM tree will look like.
//
// This module is the engine's template-extraction pass. For
// each concrete assignment site on the trace, it walks the
// enclosing JS AST looking for one of a set of known
// accumulator patterns and returns an `HtmlTemplate` record
// describing what the assignment builds. Consumers read the
// template off the trace's innerHtmlAssignment records and
// emit code without re-parsing the source themselves.
//
// This is the knowledge half of D11.1. Emitting code from
// the template is consumer work (consumers/dom-convert.js).
//
// HtmlTemplate shape:
//
//   type HtmlTemplate =
//     | { kind: 'concrete'; html: string; nodes: HtmlNode[] }
//         -- fully static; nodes is the parsed tree.
//     | { kind: 'loop';
//         receiver: { start, end };    -- the `elem.innerHTML` LHS
//         outer: null | {               -- optional wrapper element
//           tag: string;
//           attrList: HtmlAttr[];       -- static attributes from the open literal
//         };
//         loopShape: {
//           initSrc: string;            -- verbatim init clause
//           testSrc: string;            -- verbatim test clause
//           updateSrc: string;          -- verbatim update clause
//           bodyStart: number;          -- body block start
//           bodyEnd: number;            -- body block end
//         };
//         child: {                      -- per-iteration child element
//           tag: string;
//           attrs: HtmlAttrTemplate[];
//           textExpr: { start, end } | null;  -- source range of the text expression
//         };
//         rangeStart: number;           -- source range to replace
//         rangeEnd: number;
//       }
//     | { kind: 'branch';
//         // Conditional HTML assignment:
//         //
//         //   var H; if (cond) H = '<a>'; else H = '<b>'; elem.innerHTML = H;
//         //   var H = cond ? '<a>' : '<b>'; elem.innerHTML = H;
//         //
//         // emitFromTemplate emits `receiver.replaceChildren()`
//         // followed by `if (cond) { consequent } else
//         // { alternate }` where each branch recursively
//         // emits its own HtmlTemplate.
//         receiver: { start, end };
//         testExpr: { start, end };     -- source range of the if test
//         consequent: HtmlTemplate;      -- recursive template for the if branch
//         alternate: HtmlTemplate;       -- recursive template for the else branch
//         rangeStart: number;            -- full source range to replace
//         rangeEnd: number;
//       }
//     | { kind: 'switch';
//         // Switch-built HTML assignment:
//         //
//         //   var H;
//         //   switch (x) {
//         //     case 'a': H = '<a>'; break;
//         //     case 'b': H = '<b>'; break;
//         //     default:  H = '<c>';
//         //   }
//         //   elem.innerHTML = H;
//         //
//         // Each case branch must contain a single
//         // `H = <string literal>;` assignment (optionally
//         // followed by a `break`). Fall-through between
//         // cases isn't supported yet.
//         receiver: { start, end };
//         discriminant: { start, end }; -- the switch value
//         cases: Array<{
//           testExpr: { start, end } | null;  -- null for `default`
//           template: HtmlTemplate;
//         }>;
//         rangeStart: number;
//         rangeEnd: number;
//       }
//     | { kind: 'opaque'; reason: string };
//
//   type HtmlAttrTemplate = {
//     name: string;
//     parts: Array<
//       | { kind: 'literal'; value: string }
//       | { kind: 'expr'; start: number; end: number }
//     >;
//   };
//
// `start` / `end` are absolute source positions into the JS
// source. Consumers slice the source at those positions to
// get the exact expression text to re-emit.
//
// Each file's AST is cached on ctx so the detector doesn't
// re-parse the source for every innerHtmlAssignment.

'use strict';

const scopes = require('./html-templates/scopes.js');
const astUtils = require('./html-templates/ast-utils.js');
const accumulators = require('./html-templates/accumulators.js');

module.exports = Object.freeze({
  extractTemplate: accumulators.extractTemplate,
  extractCallArgTemplate: accumulators.extractCallArgTemplate,
  findAllAssignments: astUtils.findAllAssignments,
  findAllHtmlSinkCalls: astUtils.findAllHtmlSinkCalls,
  findAllStyleSetAttrCalls: astUtils.findAllStyleSetAttrCalls,
  findAllStyleElementInjections: astUtils.findAllStyleElementInjections,
  extractSyntaxSpans: astUtils.extractSyntaxSpans,
  extractFromAccumulator: accumulators.extractFromAccumulator,
  parseAst: astUtils.parseAst,
  staticValue: scopes.staticValue,
  isPlainStatic: scopes.isPlainStatic,
  isMarkupFree: scopes.isMarkupFree,
  isPureStringLiteral: astUtils.isPureStringLiteral,
  isGuaranteedStringExpr: accumulators.isGuaranteedStringExpr,
  referencesIdentifier: astUtils.referencesIdentifier,
});

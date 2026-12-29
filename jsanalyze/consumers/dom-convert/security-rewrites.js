// dom-convert/security-rewrites.js — per-file JS security rewrites (eval,
// Function, string timers, URL guards, dynamic setAttribute, srcdoc, script
// text, Constructable Stylesheets) + HTML sink orchestration via EditTree.
//
// Uses `query.value` (public ValueView) instead of raw lattice internals and
// resolves nested edits through `EditTree.applyEditTree`.

'use strict';

const { query, ast: AST } = require('../../src/index.js');
const V = query.value;
const HtmlTemplates = require('../html-templates.js');
const EditTree = require('./edit-tree.js');
const {
  normalizeAttrName,
  isUrlAttr,
  isActiveCodeUrlSink,
  isEventAttr,
  isDangerousStaticAttrUrl,
  RUNTIME_HELPERS,
  untrustedSchemeClause,
  helperSource,
} = require('./runtime-helpers.js');
const {
  ConversionRetry,
  sliceSynExpr,
  createFileContext,
  emitStyleSetAttrReplacement,
  composeCheck,
  isSimpleRef,
  isValueUsed,
  elementInfoOf,
  SINK_LABEL,
  convertSinkSite,
  convertAccumulatorSite,
  twinInsertions,
} = require('./js-emit.js');

// --- convertJsFile -----------------------------------------------------------------

function hasLabels(v) {
  return V.isTainted(v);
}

// Does this call run while the HTML parser is still working? True for code
// at the top level of a classic script and inside functions that are invoked
// right there (`(function () { … })()`).
function runsDuringParsing(fc, node) {
  if (fc.options.scriptKind && fc.options.scriptKind !== 'classic') return false;
  if (fc.ast.sourceType === 'module') return false;
  let cur = node;
  for (;;) {
    const fn = fc.scopes.enclosingFunction(cur);
    if (!fn) return true;
    if (fn.type === 'StaticBlock' || fn.async || fn.generator) return false;
    const l = fc.scopes.link(fn);
    const call = l && l.parent;
    if (!call || call.type !== 'CallExpression' || l.key !== 'callee') return false;
    cur = call;
  }
}


// convertJsFile(jsSource, trace, filename?, options?) → string
// convertJsFileDetailed(…) → { code, diagnostics }
//
// options:
//   onDiagnostic(d)       called for every diagnostic
//   reservedNames         Set of identifiers used by other files of the project
//   pageElements          { ids: { id: { tag, ns } } } from the project's pages
//   scriptKind            'classic' | 'module' | 'defer' | 'async'
//   untrustedUrlSchemes   extra schemes accepted for untrusted URLs
function convertJsFileDetailed(jsSource, trace, filename, options) {
  if (options !== undefined && (typeof options !== 'object' || options === null || Array.isArray(options))) {
    throw new TypeError('dom-convert.convertJsFile: options must be a plain object');
  }
  options = options || {};
  const carry = { blacklist: new Set() };
  let res = null;
  for (let attempt = 0; attempt < 12 && !res; attempt++) {
    try {
      res = convertJsFileOnce(jsSource, trace || {}, filename, options, carry);
    } catch (e) {
      if (!(e instanceof ConversionRetry)) throw e;
    }
  }
  if (!res) res = { code: jsSource, diagnostics: [] };
  if (typeof options.onDiagnostic === 'function') {
    for (const d of res.diagnostics) options.onDiagnostic(d);
  }
  return res;
}

function convertJsFile(jsSource, trace, filename, options) {
  return convertJsFileDetailed(jsSource, trace, filename, options).code;
}

function isPureDomLookup(fc, node) {
  if (!node || node.type !== 'CallExpression' || !node.callee || node.callee.type !== 'MemberExpression') return false;
  const o = node.callee.object;
  if (!o || o.type !== 'Identifier' || o.name !== 'document' || fc.scopes.resolve(o) !== null) return false;
  const m = AST.memberName(node.callee);
  if (m !== 'querySelector' && m !== 'getElementById') return false;
  return node.arguments.length === 1 && HtmlTemplates.isPureStringLiteral(node.arguments[0]) !== null;
}

function isAlwaysCallableVal(v) {
  return V.isAlwaysCallable(v);
}

function hasStringOrTaintedCodeVal(v) {
  return V.mayBeStringCode(v, { includeUnknown: false });
}

function hasUncertainNonCallableVal(v) {
  if (!v) return false;
  return V.variants(v).some(x => !V.isAlwaysCallable(x) && V.isUnknown(x));
}

function isTypeofFunctionTest(rootTest, identName) {
  if (!rootTest) return false;
  const stack = [rootTest];
  while (stack.length > 0) {
    const test = stack.pop();
    if (!test) continue;
    if (test.type === 'LogicalExpression' && test.operator === '&&') {
      stack.push(test.right, test.left);
      continue;
    }
    if (test.type === 'BinaryExpression' && (test.operator === '===' || test.operator === '==')) {
      const check = (u, l) => u && u.type === 'UnaryExpression' && u.operator === 'typeof' &&
        u.argument && u.argument.type === 'Identifier' && u.argument.name === identName &&
        l && l.type === 'Literal' && l.value === 'function';
      if (check(test.left, test.right) || check(test.right, test.left)) return true;
    }
  }
  return false;
}

function isAlreadyFunctionTypeGuarded(fc, callNode) {
  if (!callNode || !callNode.arguments || !callNode.arguments[0]) return false;
  const arg0 = callNode.arguments[0];
  if (arg0.type !== 'Identifier') return false;
  const name = arg0.name;
  let cur = callNode;
  for (let i = 0; i < 6; i++) {
    const link = fc.scopes.link(cur);
    if (!link || !link.parent) break;
    const p = link.parent;
    if ((p.type === 'ConditionalExpression' || p.type === 'IfStatement') && link.key === 'consequent') {
      if (isTypeofFunctionTest(p.test, name)) return true;
    }
    if (AST.isFunctionNode(p)) break;
    cur = p;
  }
  return false;
}

function collectCandidateAttrNames(v, isNS) {
  const res = V.concreteStrings(v);
  const names = [];
  const rawNames = [];
  for (let i = 0; i < res.values.length; i++) {
    const raw = res.values[i].toLowerCase();
    const norm = isNS ? normalizeAttrName(raw) : raw;
    if (names.indexOf(norm) < 0) names.push(norm);
    if (rawNames.indexOf(raw) < 0) rawNames.push(raw);
  }
  return { names, rawNames, complete: res.complete };
}

function isDangerousAttrName(name) {
  return isEventAttr(name) || name === 'srcdoc' || name === 'style' || isUrlAttr(name);
}

const EMPTY_TRACE_ARR = Object.freeze([]);
const EMPTY_FILE_TRACE = Object.freeze({
  innerHtmlAssignments: EMPTY_TRACE_ARR,
  walkedHtmlSites: EMPTY_TRACE_ARR,
  taintFlows: EMPTY_TRACE_ARR,
  calls: EMPTY_TRACE_ARR,
  domMutations: EMPTY_TRACE_ARR,
});
const TRACE_FILE_INDEX_CACHE = new WeakMap();

function getTraceFileSlice(trace, filename) {
  if (!trace || typeof trace !== 'object') return EMPTY_FILE_TRACE;
  if (filename == null) {
    return {
      innerHtmlAssignments: trace.innerHtmlAssignments || EMPTY_TRACE_ARR,
      walkedHtmlSites: trace.walkedHtmlSites || EMPTY_TRACE_ARR,
      taintFlows: trace.taintFlows || EMPTY_TRACE_ARR,
      calls: trace.calls || EMPTY_TRACE_ARR,
      domMutations: trace.domMutations || EMPTY_TRACE_ARR,
    };
  }
  let byFile = TRACE_FILE_INDEX_CACHE.get(trace);
  if (!byFile) {
    byFile = new Map();
    const bucketOf = (file) => {
      let b = byFile.get(file);
      if (!b) {
        b = { innerHtmlAssignments: [], walkedHtmlSites: [], taintFlows: [], calls: [], domMutations: [] };
        byFile.set(file, b);
      }
      return b;
    };
    const ihs = trace.innerHtmlAssignments || EMPTY_TRACE_ARR;
    for (let i = 0; i < ihs.length; i++) {
      const f = ihs[i] && ihs[i].location && ihs[i].location.file;
      if (f != null) bucketOf(f).innerHtmlAssignments.push(ihs[i]);
    }
    const ws = trace.walkedHtmlSites || EMPTY_TRACE_ARR;
    for (let i = 0; i < ws.length; i++) {
      const f = ws[i] && ws[i].file;
      if (f != null) bucketOf(f).walkedHtmlSites.push(ws[i]);
    }
    const tfs = trace.taintFlows || EMPTY_TRACE_ARR;
    for (let i = 0; i < tfs.length; i++) {
      const f = tfs[i] && tfs[i].sink && tfs[i].sink.location && tfs[i].sink.location.file;
      if (f != null) bucketOf(f).taintFlows.push(tfs[i]);
    }
    const cs = trace.calls || EMPTY_TRACE_ARR;
    for (let i = 0; i < cs.length; i++) {
      const f = cs[i] && cs[i].site && cs[i].site.file;
      if (f != null) bucketOf(f).calls.push(cs[i]);
    }
    const dms = trace.domMutations || EMPTY_TRACE_ARR;
    for (let i = 0; i < dms.length; i++) {
      const f = dms[i] && dms[i].site && dms[i].site.file;
      if (f != null) bucketOf(f).domMutations.push(dms[i]);
    }
    TRACE_FILE_INDEX_CACHE.set(trace, byFile);
  }
  return byFile.get(filename) || EMPTY_FILE_TRACE;
}

function cssHasImportRule(cssText) {
  if (typeof cssText !== 'string' || cssText.length < 7) return false;
  return /@import\b/i.test(cssText.replace(/\/\*[\s\S]*?\*\//g, ''));
}

function convertJsFileOnce(jsSource, trace, filename, options, carry) {
  const fc = createFileContext(jsSource, filename, trace, options, carry);
  if (!fc.ast || !fc.scopes) return { code: jsSource, diagnostics: [] };
  const fileTag = fc.file;
  const astCache = fc.astCache;
  const replacements = [];
  const fileTrace = getTraceFileSlice(trace, filename);

  // Assignment / call nodes by source span + single-pass candidate collection
  // so large files are never walked 8 separate times when sinks are absent.
  const nodeBySpan = new Map();
  const withSpans = [];
  const evalFuncNodes = [];
  const docWriteNodes = [];
  const libHtmlNodes = [];
  const computedHtmlAssigns = [];
  const htmlPropAssignNodes = [];
  const htmlSinkCallNodes = [];
  const styleSetAttrCallNodes = [];
  let hasStyleCreateCall = false;
  AST.traverse(fc.ast, (node) => {
    const t = node.type;
    if (t === 'WithStatement' && node.body) {
      withSpans.push([node.body.start, node.body.end]);
      return;
    }
    if (t === 'AssignmentExpression') {
      nodeBySpan.set(node.start + ':' + node.end, node);
      const lhs = node.left;
      if (lhs && lhs.type === 'MemberExpression') {
        const m = AST.memberName(lhs);
        if (m === 'innerHTML' || m === 'outerHTML') {
          if (lhs.computed) computedHtmlAssigns.push({ node, name: m });
          else if (node.operator === '=' || node.operator === '+=') htmlPropAssignNodes.push(node);
        }
      }
      return;
    }
    if (t === 'ImportExpression') {
      nodeBySpan.set(node.start + ':' + node.end, node);
      return;
    }
    if (t === 'CallExpression' || t === 'NewExpression') {
      nodeBySpan.set(node.start + ':' + node.end, node);
      const cal = node.callee;
      if (cal && cal.type === 'Identifier' && (cal.name === 'eval' || cal.name === 'Function')) {
        evalFuncNodes.push(node);
      } else if (t === 'CallExpression' && cal && cal.type === 'MemberExpression') {
        const m = AST.memberName(cal);
        if (m === 'setAttribute' || m === 'setAttributeNS') {
          if (!cal.computed && Array.isArray(node.arguments)) {
            const attrIdx = m === 'setAttributeNS' ? 1 : 0;
            if (node.arguments.length > attrIdx + 1) {
              const attrLit = HtmlTemplates.isPureStringLiteral(node.arguments[attrIdx]);
              if (attrLit !== null) {
                const lo = attrLit.toLowerCase();
                if (lo === 'style' || (m === 'setAttributeNS' && lo.endsWith(':style'))) {
                  styleSetAttrCallNodes.push(node);
                }
              }
            }
          }
        } else if (m === 'createElement' || m === 'createElementNS') {
          if (!hasStyleCreateCall && !cal.computed && Array.isArray(node.arguments) && node.arguments.length >= 1) {
            const tagLit = HtmlTemplates.isPureStringLiteral(node.arguments[0]);
            if (tagLit !== null && tagLit.toLowerCase() === 'style') hasStyleCreateCall = true;
          }
        } else if (m === 'insertAdjacentHTML' || m === 'setHTMLUnsafe' || m === 'createContextualFragment') {
          if (!cal.computed) htmlSinkCallNodes.push(node);
        } else if (m === 'write' || m === 'writeln') docWriteNodes.push({ node, name: m });
        else if (!cal.computed && cal.property && cal.property.name === 'html' && node.arguments.length === 1 &&
            !AST.isFunctionNode(node.arguments[0])) {
          libHtmlNodes.push(node);
        }
      }
    }
  });
  const nodeAt = (pos, endPos) => nodeBySpan.get(pos + ':' + endPos) ||
    (jsSource[endPos - 1] === ';' ? nodeBySpan.get(pos + ':' + (endPos - 1)) : undefined) || null;

  // Runtime helpers a previous conversion put into this file are not
  // program code: nothing inside them is a conversion site.
  const helperRanges = [];
  const helperFns = new Set();
  // A value that already went through one of our URL checks
  // (`const u = __safeNav(x); if (u !== undefined) el.setAttribute("href", u)`).
  const isGuardedValue = (node) => {
    if (!node || node.type !== 'Identifier') return false;
    const b = fc.scopes.resolve(node);
    const init = b && b.initNode;
    if (!init || init.type !== 'CallExpression' || init.callee.type !== 'Identifier') return false;
    const hb = fc.scopes.resolve(init.callee);
    return !!(hb && hb.fnNode && helperFns.has(hb.fnNode));
  };
  for (const [name, b] of fc.scopes.rootScope.vars) {
    if (!b || b.kind !== 'function' || !b.fnNode) continue;
    const text = jsSource.slice(b.fnNode.start, b.fnNode.end);
    for (const kind of Object.keys(RUNTIME_HELPERS)) {
      if (name.indexOf(RUNTIME_HELPERS[kind].base) === 0 && text === helperSource(kind, name, options)) {
        helperRanges.push([b.fnNode.start, b.fnNode.end]);
        if (kind === 'nav' || kind === 'origin' || kind === 'protocol' || kind === 'url' || kind === 'css') helperFns.add(b.fnNode);
      }
    }
  }
  const inHelper = (pos) => helperRanges.some(r => pos >= r[0] && pos < r[1]);

  // --- innerHTML / outerHTML observations from the trace -------------------
  //
  // Aggregate ALL walked innerHtmlAssignments at the same source position so
  // multi-caller functions (`render("<b>a</b>"); render(userInput);`) NEVER
  // hardcode the site to the first caller's concrete string!
  const traceByPos = Object.create(null);
  const concreteConflict = new Set();
  for (const ih of fileTrace.innerHtmlAssignments) {
    if (!ih || !ih.location) continue;
    const k = ih.location.pos + ':' + ih.location.endPos;
    const existing = traceByPos[k];
    if (!existing) {
      traceByPos[k] = Object.assign({}, ih, { labels: (ih.labels || []).slice() });
    } else {
      if (existing.concrete !== ih.concrete || ih.concrete == null) concreteConflict.add(k);
      for (const l of ih.labels || []) if (existing.labels.indexOf(l) < 0) existing.labels.push(l);
      if (!existing.targetType && ih.targetType) existing.targetType = ih.targetType;
    }
  }
  for (const k of concreteConflict) traceByPos[k].concrete = null;

  const walkedNonDom = new Set();
  for (const w of fileTrace.walkedHtmlSites) {
    if (!w) continue;
    const k = w.pos + ':' + w.endPos;
    if (!traceByPos[k]) walkedNonDom.add(k);
  }
  const wantedSpans = new Map();
  function addWantedSpan(loc) {
    if (!loc || loc.pos == null || loc.endPos == null) return;
    let s = wantedSpans.get(loc.pos);
    if (!s) { s = new Set(); wantedSpans.set(loc.pos, s); }
    s.add(loc.endPos);
  }
  const taintedSinkSpans = new Set();
  const taintFlowsBySpan = new Map();
  for (const flow of fileTrace.taintFlows) {
    const loc = flow && flow.sink && flow.sink.location;
    if (loc) {
      addWantedSpan(loc);
      const fk = loc.pos + ':' + loc.endPos;
      taintedSinkSpans.add(fk);
      let list = taintFlowsBySpan.get(fk);
      if (!list) { list = []; taintFlowsBySpan.set(fk, list); }
      list.push(flow);
    }
  }

  // Build exact AST syntax-span table for traced taint sinks and semantic-effect
  // call sites in this file (single cached `parse()` via `HtmlTemplates`).
  const walkedNonDomCallSites = new Set();
  const walkedNonDomAttrSites = new Set();
  const htmlCallKinds = new Map();
  const callBySpan = Object.create(null);
  for (const c of fileTrace.calls) {
    if (!c || !c.site) continue;
    const eff = c.resolved && c.resolved.effect;
    const key = c.site.pos + ':' + c.site.endPos;
    if (eff && (eff.kind === 'html-write' || eff.kind === 'dom-attr-write' || eff.kind === 'code-eval')) {
      addWantedSpan(c.site);
    }
    callBySpan[key] = c;
    const isHtmlCallEff = !!(eff && eff.kind === 'html-write' &&
      (eff.method === 'insertAdjacentHTML' || eff.method === 'setHTMLUnsafe' || eff.method === 'createContextualFragment'));
    if (isHtmlCallEff) htmlCallKinds.set(key, eff.method);
    else walkedNonDomCallSites.add(key);
    if (eff && eff.kind === 'html-write' && (eff.method === 'document.write' || eff.method === 'document.writeln')) {
      htmlCallKinds.set(key, eff.newline ? 'writeln' : 'write');
    }
    if (!(eff && eff.kind === 'dom-attr-write')) walkedNonDomAttrSites.add(key);
  }
  const syntaxBySpan = wantedSpans.size > 0
    ? HtmlTemplates.extractSyntaxSpans(jsSource, fileTag, astCache, wantedSpans, nodeBySpan)
    : Object.create(null);

  const U = fc.fixed('__u');
  const E_VAR = fc.fixed('__e');
  const spanNode = (span) => nodeAt(span.start, span.end);
  const movable = (span) => {
    // Code moved into an arrow function must not contain await / yield.
    const n = spanNode(span);
    if (!n) return true;
    const u = AST.usesFunctionContext(n);
    return !(u.await || u.yield);
  };
  const exprSpanOf = (span) => {
    const n = spanNode(span);
    return n ? { start: n.start, end: n.end } : span;
  };
  const spanInSet = (set, start, end) => set.has(start + ':' + end) ||
    (jsSource[end] === ';' && set.has(start + ':' + (end + 1))) ||
    (end > start && jsSource[end - 1] === ';' && set.has(start + ':' + (end - 1)));
  const pushSecRep = (rep, mark) => {
    rep.diags = fc.diagnostics.slice(mark);
    replacements.push(rep);
    fc.addInnerEdit(rep);
  };

  // --- Stage A: Security rewrites (taint flows, eval/Function/timers, ------
  // setAttribute/setAttributeNS, and style attribute CSSOM rewrites).
  // Computed BEFORE Stage B (<style>) and Stage C (HTML sinks / accumulators /
  // helper twins), innermost-first, and fed into `fc.innerReps` so security
  // rewrites inside interpolated HTML expressions, accumulator loops, and
  // generated helper twins are NEVER silently dropped by overlap pruning.
  const handledSinkSpans = new Set();
  const guardIife = (valueExpr, action, opts) => {
    opts = opts || {};
    const helperFn = fc.helper(opts.helperKind || 'nav');
    const decls = [];
    if (opts.preDecls && opts.preDecls.length) {
      for (const d of opts.preDecls) decls.push(d);
    }
    if (opts.wantAssignValue) {
      const V = fc.fixed('__v');
      decls.push(V + '=' + valueExpr);
      decls.push(U + '=' + helperFn + '(' + V + ')');
      if (opts.postDecls && opts.postDecls.length) {
        for (const d of opts.postDecls) decls.push(d);
      }
      return '(()=>{var ' + decls.join(',') + ';if(' + U + '!==undefined)' + action(U) + ';return ' + V + '})()';
    }
    decls.push(U + '=' + helperFn + '(' + valueExpr + ')');
    if (opts.postDecls && opts.postDecls.length) {
      for (const d of opts.postDecls) decls.push(d);
    }
    if (opts.rejectedReturn) {
      return '(()=>{var ' + decls.join(',') + ';if(' + U + '!==undefined)return ' + action(U) + ';return ' + opts.rejectedReturn + '})()';
    }
    if (opts.wantCallReturn) {
      return '(()=>{var ' + decls.join(',') + ';if(' + U + '!==undefined)return ' + action(U) + '})()';
    }
    return '(()=>{var ' + decls.join(',') + ';if(' + U + '!==undefined)' + action(U) + '})()';
  };
  const guardDiag = (span, what, helperKind) => {
    if (helperKind === 'css') {
      fc.diag('css-guarded', 'untrusted-css-value', span,
        what + ': untrusted CSS value is restricted to safe token characters (no functions, escapes, quotes, or delimiters); other values are rejected with a console warning',
        { sink: what });
      return;
    }
    if (helperKind === 'protocol') {
      fc.diag('url-guarded', 'untrusted-protocol', span,
        what + ': untrusted URL protocol is restricted to http:/https:; other schemes are rejected with a console warning',
        { sink: what });
      return;
    }
    if (helperKind === 'origin') {
      fc.diag('url-guarded', 'untrusted-active-url', span,
        what + ': untrusted active-code/base URL is restricted to same-origin http:/https:; other URLs are rejected with a console warning',
        { sink: what });
      return;
    }
    fc.diag('url-guarded', 'untrusted-url', span,
      what + ': untrusted URL is only used when its scheme is http: or https:' +
      (untrustedSchemeClause(options) ? ' (or an extra scheme from options.untrustedUrlSchemes)' : '') +
      '; other URLs are rejected with a console warning',
      { sink: what });
  };

  // Build guarded setAttribute / setAttributeNS / style.setProperty call
  // preserving left-to-right evaluation order of receiver, prefix arguments,
  // value argument, and tail arguments.
  const buildGuardedSetAttr = (synSet, callNode, method, valIdx, helperKind, sliceFn) => {
    const preDecls = [];
    const postDecls = [];
    const recvNode = callNode && callNode.callee && callNode.callee.type === 'MemberExpression'
      ? callNode.callee.object : null;
    const rawArgs = (callNode && callNode.arguments) || [];
    const argTexts = synSet.args.map(a => sliceSynExpr(fc, a, sliceFn));
    const allArgsPure = rawArgs.length === synSet.args.length && rawArgs.every(a => AST.isPureExpr(a));
    let recvExpr = sliceSynExpr(fc, synSet.receiver, sliceFn);
    if (recvNode && !isSimpleRef(recvNode) && !(isPureDomLookup(fc, recvNode) && allArgsPure)) {
      const R = fc.fixed('__r');
      preDecls.push(R + '=' + recvExpr);
      recvExpr = R;
    }
    const prefixOut = [];
    for (let i = 0; i < valIdx; i++) {
      if (rawArgs[i] && !AST.isPureExpr(rawArgs[i])) {
        const P = fc.fixed('__p' + i);
        preDecls.push(P + '=' + argTexts[i]);
        prefixOut.push(P);
      } else {
        prefixOut.push(argTexts[i]);
      }
    }
    const restOut = [];
    for (let i = valIdx + 1; i < argTexts.length; i++) {
      if (rawArgs[i] && !AST.isPureExpr(rawArgs[i])) {
        const A = fc.fixed('__a' + i);
        postDecls.push(A + '=' + argTexts[i]);
        restOut.push(A);
      } else {
        restOut.push(argTexts[i]);
      }
    }
    const prefixStr = prefixOut.join(', ');
    const restStr = restOut.length ? ', ' + restOut.join(', ') : '';
    return guardIife(argTexts[valIdx], u => recvExpr + '.' + method + '(' + prefixStr + ',' + u + restStr + ')', {
      helperKind,
      preDecls,
      postDecls,
    });
  };

  // Emit runtime __jsaSetAttr guard for setAttribute / setAttributeNS with
  // dynamic/disjunct attribute names.
  const emitDynamicSetAttrGuard = (synSet, method, isNS, valIdx, targetType, elemTag, isTaintedVal, sliceFn) => {
    const recv = sliceSynExpr(fc, synSet.receiver, sliceFn);
    const nsExpr = isNS ? sliceSynExpr(fc, synSet.args[0], sliceFn) : 'null';
    const attrExpr = sliceSynExpr(fc, synSet.args[isNS ? 1 : 0], sliceFn);
    const valExpr = sliceSynExpr(fc, synSet.args[valIdx], sliceFn);
    const activeTarget = isActiveCodeUrlSink(targetType, elemTag, 'src') ||
      isActiveCodeUrlSink(targetType, elemTag, 'href') ||
      isActiveCodeUrlSink(targetType, elemTag, 'data');
    const urlHelper = isTaintedVal
      ? fc.helper(activeTarget ? 'origin' : 'nav')
      : fc.helper('url');
    return fc.helper('setAttr') + '(' + recv + ',' + nsExpr + ',' + attrExpr + ',' + valExpr + ',' +
      (isNS ? '1' : '0') + ',' + urlHelper + ',' + (isTaintedVal ? '1' : '0') + ')';
  };

  const secOps = [];

  // Priority 1: traced taintFlows (navigation / URL / setAttribute / srcdoc / script / style / CSSOM).
  for (const flow of fileTrace.taintFlows) {
    if (!flow || !flow.sink || !flow.sink.location) continue;
    if (inHelper(flow.sink.location.pos)) continue;
    const span = { start: flow.sink.location.pos, end: flow.sink.location.endPos };
    secOps.push({
      start: span.start,
      end: span.end,
      priority: 1,
      run() {
        const spanKey = span.start + ':' + span.end;
        if (handledSinkSpans.has(spanKey)) return;
        const sinkKind = flow.sink.kind;
        const sinkProp = flow.sink.prop || '';
        const isSetAttrSink = sinkProp === 'setAttribute' || sinkProp.startsWith('setAttribute(');
        const isSetAttrNSSink = sinkProp === 'setAttributeNS' || sinkProp.startsWith('setAttributeNS(');
        const isAnySetAttr = isSetAttrSink || isSetAttrNSSink;
        const isNav = sinkKind === 'navigation' ||
          (sinkKind === 'url' && (
            sinkProp === 'src' || sinkProp === 'href' ||
            sinkProp === 'action' || sinkProp === 'formaction' ||
            sinkProp === 'formAction' || sinkProp === 'data' ||
            sinkProp === 'srcset' || sinkProp === 'imagesrcset' ||
            sinkProp === 'imageSrcset' || sinkProp === 'poster' ||
            sinkProp === 'ping' || sinkProp === 'background' || isAnySetAttr
          ));
        const isActiveCodeCall = sinkKind === 'url' && flow.sink.exploit === 'url-script' &&
          /\.arg\d+$/.test(sinkProp);
        const isTaintedMetaContent = sinkKind === 'url' && sinkProp === 'content' &&
          flow.sink.targetType === 'HTMLMetaElement';
        const isTaintedExecInsertHtml = sinkKind === 'html' && sinkProp === 'execCommand(insertHTML)';
        const isEventSetAttr = sinkKind === 'code' && isAnySetAttr;
        const isTaintedSrcdoc = sinkKind === 'html' &&
          (sinkProp === 'srcdoc' || sinkProp === 'setAttribute(srcdoc)' || sinkProp === 'setAttributeNS(srcdoc)');
        const isScriptTarget = flow.sink.targetType === 'HTMLScriptElement' ||
          flow.sink.targetType === 'SVGScriptElement' || flow.sink.elementTag === 'script';
        const isStyleTarget = flow.sink.targetType === 'HTMLStyleElement' ||
          flow.sink.targetType === 'SVGStyleElement' || flow.sink.elementTag === 'style';
        const isDomInsertProp = /^(?:appendChild|append|prepend|replaceChildren|insertBefore|replaceChild|insertAdjacentText)(?:\.|$)/.test(sinkProp);
        const isTaintedScriptBody = sinkKind === 'code' && (
          sinkProp === 'textContent' || sinkProp === 'text' || sinkProp === 'innerText' ||
          (isScriptTarget && isDomInsertProp)
        );
        const isTaintedStyleBody = sinkKind === 'css' && isStyleTarget && (
          sinkProp === 'textContent' || sinkProp === 'innerText' || isDomInsertProp
        );
        const isTaintedStyleSetAttr = sinkKind === 'css' && isAnySetAttr;
        const isTaintedCssSetProperty = sinkKind === 'css' && sinkProp === 'setProperty.arg1';
        const isTaintedCssText = sinkKind === 'css' && sinkProp === 'cssText';
        const isTaintedCssSheetRule = sinkKind === 'css' && (
          sinkProp === 'insertRule.arg0' || sinkProp === 'replace.arg0' || sinkProp === 'replaceSync.arg0'
        );
        const isTaintedCssPropAssign = sinkKind === 'css' &&
          !isTaintedStyleBody && !isTaintedStyleSetAttr &&
          !isTaintedCssSetProperty && !isTaintedCssText && !isTaintedCssSheetRule &&
          flow.sink.targetType === 'CSSStyleDeclaration';
        if (!isNav && !isActiveCodeCall && !isTaintedMetaContent && !isTaintedExecInsertHtml &&
            !isEventSetAttr && !isTaintedSrcdoc && !isTaintedScriptBody &&
            !isTaintedStyleBody && !isTaintedStyleSetAttr && !isTaintedCssSetProperty &&
            !isTaintedCssText && !isTaintedCssSheetRule && !isTaintedCssPropAssign) return;

        const syn = syntaxBySpan[spanKey] || null;
        if (!syn) {
          fc.diag('unconverted', 'unsupported-sink-syntax', span,
            'untrusted data reaches ' + (sinkProp || sinkKind) + ' in a syntactic form the converter does not rewrite',
            { sink: sinkProp || sinkKind });
          return;
        }
        const isAssign = syn.kind === 'assign' && (syn.operator === '=' || syn.operator === '+=');
        const isPlusAssign = syn.kind === 'assign' && syn.operator === '+=';
        const isCall = syn.kind === 'call';
        const isNew = syn.kind === 'new';
        const isImport = syn.kind === 'import';
        const repSpan = exprSpanOf(span);
        const mark = fc.diagnostics.length;

        // Case 2a-computed: dynamic computed property assignment (`el[prop] = val`,
        // e.g. generic DOM setters like `e[t] = n`). Guard ONLY the observed sink
        // property name(s) at this span so non-sink writes (`checked`, `disabled`,
        // `value`, `className`, Symbol keys) pass through untouched.
        if (isAssign && syn.left && syn.right &&
            (isNav || isTaintedCssPropAssign || isTaintedSrcdoc || isTaintedMetaContent ||
             isTaintedScriptBody || isTaintedStyleBody || isTaintedCssText)) {
          const n = spanNode(span);
          if (n && n.left && n.left.type === 'MemberExpression' && n.left.computed &&
              HtmlTemplates.isPureStringLiteral(n.left.property) === null) {
            if (n.right && isGuardedValue(n.right)) return;
            const spanFlows = taintFlowsBySpan.get(spanKey) || [flow];
            const ACTION_RANK = { nav: 1, css: 2, protocol: 3, origin: 4, blockTag: 5, block: 6 };
            const URL_ASSIGN_PROPS = new Set([
              'src', 'href', 'action', 'formaction', 'formAction', 'data',
              'srcset', 'imagesrcset', 'imageSrcset', 'poster', 'ping', 'background', 'protocol',
            ]);
            const propActions = new Map();
            let hasWildcardProp = false;
            const recordPropAction = (p, action, tagReSrc) => {
              const prev = propActions.get(p);
              if (!prev) {
                propActions.set(p, { action, tagReSrc: tagReSrc || null });
                return;
              }
              if (ACTION_RANK[action] > ACTION_RANK[prev.action]) {
                propActions.set(p, { action, tagReSrc: tagReSrc || null });
              } else if (action === 'blockTag' && prev.action === 'blockTag' && tagReSrc && prev.tagReSrc !== tagReSrc) {
                const parts = prev.tagReSrc.split('|');
                if (parts.indexOf(tagReSrc) < 0) parts.push(tagReSrc);
                prev.tagReSrc = parts.join('|');
              }
            };
            for (let fi = 0; fi < spanFlows.length; fi++) {
              const fl = spanFlows[fi];
              if (!fl || !fl.sink) continue;
              const fk = fl.sink.kind || '';
              const fp = fl.sink.prop || '';
              if (fp === 'setAttribute' || fp.startsWith('setAttribute(') ||
                  fp === 'setAttributeNS' || fp.startsWith('setAttributeNS(') ||
                  /\.arg\d+$/.test(fp)) {
                continue;
              }
              if (!fp || fp === '*') {
                hasWildcardProp = true;
                break;
              }
              const ft = fl.sink.targetType || '';
              const fe = fl.sink.elementTag || '';
              if ((fk === 'html' && fp === 'srcdoc') || (fk === 'css' && fp === 'cssText')) {
                recordPropAction(fp, 'block', null);
              } else if (fk === 'url' && fp === 'content' && ft === 'HTMLMetaElement') {
                recordPropAction(fp, 'blockTag', 'META');
              } else if (fk === 'code' && (fp === 'textContent' || fp === 'text' || fp === 'innerText')) {
                recordPropAction(fp, 'blockTag', 'SCRIPT');
              } else if (fk === 'css' && (fp === 'textContent' || fp === 'innerText') &&
                  (ft === 'HTMLStyleElement' || ft === 'SVGStyleElement' || fe === 'style')) {
                recordPropAction(fp, 'blockTag', 'STYLE');
              } else if (fk === 'css' && ft === 'CSSStyleDeclaration') {
                recordPropAction(fp, 'css', null);
              } else if (fk === 'navigation' && fp === 'protocol') {
                recordPropAction(fp, 'protocol', null);
              } else if (fk === 'navigation' || (fk === 'url' && URL_ASSIGN_PROPS.has(fp))) {
                const hk = isActiveCodeUrlSink(ft, fe, fp) ? 'origin' : 'nav';
                recordPropAction(fp, hk, null);
              }
            }
            if (!hasWildcardProp && propActions.size > 0) {
              if (!movable(span)) {
                fc.diag('unconverted', 'await-in-expression', span,
                  'computed property assignment left unchanged: contains await/yield',
                  { sink: sliceSynExpr(fc, syn.left) });
                return;
              }
              const wantAssignValue = !!(fc.scopes.link(n) && isValueUsed(fc, n));
              const renderDynamicComputedAssign = (sliceFn) => {
                const objNode = n.left.object;
                const propNode = n.left.property;
                const rhsText = sliceSynExpr(fc, syn.right, sliceFn);
                const decls = [];
                let objExpr = fc.text(objNode, sliceFn);
                if (!isSimpleRef(objNode)) {
                  const R = fc.fixed('__r');
                  decls.push(R + '=' + objExpr);
                  objExpr = R;
                }
                const K = fc.fixed('__k');
                decls.push(K + '=' + fc.text(propNode, sliceFn));
                const V = fc.fixed('__v');
                decls.push(V + '=' + rhsText);
                const KS = fc.fixed('__ks');
                decls.push(KS + '=typeof ' + K + "==='symbol'?'':String(" + K + ')');

                const blockedProps = [];
                const blockedTagProps = [];
                const byHelper = Object.create(null);
                for (const [p, info] of propActions) {
                  if (info.action === 'block') blockedProps.push(p);
                  else if (info.action === 'blockTag') blockedTagProps.push({ prop: p, tagReSrc: info.tagReSrc });
                  else {
                    if (!byHelper[info.action]) byHelper[info.action] = [];
                    byHelper[info.action].push(p);
                  }
                }
                const branches = [];
                if (blockedProps.length > 0) {
                  const cond = blockedProps.map(p => KS + '===' + JSON.stringify(p)).join('||');
                  branches.push('if(' + cond + '){}');
                }
                for (let bi = 0; bi < blockedTagProps.length; bi++) {
                  const bt = blockedTagProps[bi];
                  const cond = KS + '===' + JSON.stringify(bt.prop) + '&&' + objExpr + '&&/^(?:' + bt.tagReSrc + ')$/i.test(' + objExpr + ".tagName||'')";
                  branches.push('if(' + cond + '){}');
                }
                const helperOrder = ['origin', 'protocol', 'css', 'nav'];
                for (let hi = 0; hi < helperOrder.length; hi++) {
                  const hk = helperOrder[hi];
                  const plist = byHelper[hk];
                  if (!plist || plist.length === 0) continue;
                  const helperFn = fc.helper(hk);
                  const cond = plist.map(p => KS + '===' + JSON.stringify(p)).join('||');
                  const inVal = isPlusAssign ? ('String(' + objExpr + '[' + K + '])+' + V) : V;
                  branches.push('if(' + cond + '){var ' + U + '=' + helperFn + '(' + inVal + ');if(' + U + '!==undefined)' + objExpr + '[' + K + ']=' + U + '}');
                }
                const passOp = isPlusAssign ? '+=' : '=';
                const passStmt = wantAssignValue
                  ? ('return ' + objExpr + '[' + K + ']' + passOp + V)
                  : (objExpr + '[' + K + ']' + passOp + V);
                const body = branches.join('else ') + 'else{' + passStmt + '}' + (wantAssignValue ? ';return ' + V : '');
                return '(()=>{var ' + decls.join(',') + ';' + body + '})()';
              };
              handledSinkSpans.add(spanKey);
              let diagHelper = null;
              for (const hk of ['origin', 'protocol', 'css', 'nav']) {
                for (const info of propActions.values()) {
                  if (info.action === hk) { diagHelper = hk; break; }
                }
                if (diagHelper) break;
              }
              if (diagHelper) {
                guardDiag(span, sliceSynExpr(fc, syn.left), diagHelper);
              } else {
                fc.diag('blocked', 'computed-sink', span, 'untrusted computed property write guarded', { sink: sliceSynExpr(fc, syn.left) });
              }
              pushSecRep({
                start: repSpan.start,
                end: repSpan.end,
                replacement: renderDynamicComputedAssign(null),
                compose: (_childEdits, sliceSpan) => renderDynamicComputedAssign(sliceSpan),
              }, mark);
              return;
            }
          }
        }

        // Case 2a-block: tainted `iframe.srcdoc`, `meta.content`, `execCommand("insertHTML", ...)`,
        // `script.textContent` / `script.append(...)`, `style.textContent` / `style.append(...)`,
        // `style.cssText`, or `sheet.insertRule(...)` / `replace(...)` / `replaceSync(...)`.
        if ((isTaintedSrcdoc && (isAssign || isCall)) ||
            (isTaintedMetaContent && isAssign) ||
            (isTaintedExecInsertHtml && isCall) ||
            (isTaintedScriptBody && (isAssign || isCall)) ||
            (isTaintedStyleBody && (isAssign || isCall)) ||
            (isTaintedCssText && isAssign) ||
            (isTaintedCssSheetRule && isCall)) {
          handledSinkSpans.add(spanKey);
          let repText;
          let code;
          let msg;
          if (isTaintedSrcdoc) {
            repText = '/* [blocked: unsafe dynamic srcdoc] */ void 0';
            code = 'srcdoc';
            msg = 'untrusted srcdoc document removed';
          } else if (isTaintedMetaContent) {
            repText = '/* [blocked: untrusted meta content] */ void 0';
            code = 'untrusted-meta-content';
            msg = 'untrusted meta content assignment removed';
          } else if (isTaintedExecInsertHtml) {
            repText = '/* [blocked: untrusted execCommand insertHTML] */ false';
            code = 'untrusted-exec-command';
            msg = 'untrusted document.execCommand("insertHTML", ...) removed';
          } else if (isTaintedStyleBody) {
            repText = '/* [blocked: untrusted dynamic style body] */ void 0';
            code = 'untrusted-style';
            msg = 'untrusted style text removed';
          } else if (isTaintedCssText) {
            repText = '/* [blocked: untrusted dynamic cssText] */ void 0';
            code = 'untrusted-style';
            msg = 'untrusted cssText assignment removed';
          } else if (isTaintedCssSheetRule) {
            repText = sinkProp === 'replace.arg0'
              ? '/* [blocked: untrusted dynamic stylesheet rule] */ Promise.resolve()'
              : '/* [blocked: untrusted dynamic stylesheet rule] */ void 0';
            code = 'untrusted-style';
            msg = 'untrusted stylesheet rule write removed';
          } else {
            repText = '/* [blocked: unsafe dynamic script body] */ void 0';
            code = 'script-body';
            msg = 'untrusted script text removed';
          }
          fc.diag('blocked', code, span, msg, { sink: sinkProp });
          pushSecRep({ start: repSpan.start, end: repSpan.end, replacement: repText, blocksAll: true }, mark);
          return;
        }

        // Case 2a-css: `el.style.setProperty(name, taintedVal[, priority])`
        if (isTaintedCssSetProperty && isCall && syn.receiver && syn.method === 'setProperty' &&
            syn.args && syn.args.length >= 2) {
          const callNode = spanNode(span);
          if (callNode && callNode.arguments && isGuardedValue(callNode.arguments[1])) return;
          if (!movable(span)) {
            fc.diag('unconverted', 'await-in-expression', span,
              'style.setProperty with untrusted CSS value left unchanged: contains await/yield', { sink: 'setProperty' });
            return;
          }
          handledSinkSpans.add(spanKey);
          guardDiag(span, 'setProperty', 'css');
          pushSecRep({
            start: repSpan.start,
            end: repSpan.end,
            replacement: buildGuardedSetAttr(syn, callNode, 'setProperty', 1, 'css'),
            compose: (_childEdits, sliceSpan) =>
              buildGuardedSetAttr(syn, callNode, 'setProperty', 1, 'css', sliceSpan),
          }, mark);
          return;
        }

        // Case 2a: `el.setAttribute(attr, val)` / `el.setAttributeNS(ns, attr, val)`
        if (isCall && syn.receiver && (syn.method === 'setAttribute' || syn.method === 'setAttributeNS')) {
          const method = syn.method;
          const isNS = method === 'setAttributeNS';
          const valIdx = isNS ? 2 : 1;
          const callNode = spanNode(span);
          const recvNode = callNode && callNode.callee && callNode.callee.type === 'MemberExpression'
            ? callNode.callee.object : null;
          const recvInfo = recvNode ? elementInfoOf(fc, recvNode) : null;
          const elemTag = flow.sink.elementTag || (recvInfo && recvInfo.tag) || '';
          const targetType = flow.sink.targetType || '';

          // If the attribute name is dynamic / multi-candidate (e.g. `cond ? "onclick" : "href"`),
          // emit the runtime __jsaSetAttr guard so every possible attribute name is enforced safely.
          const tracedCall = callBySpan[spanKey] || null;
          if (tracedCall && syn.args && syn.args.length > valIdx) {
            const attrArg = isNS ? tracedCall.args[1] : tracedCall.args[0];
            const cand = collectCandidateAttrNames(attrArg, isNS);
            if (!cand.complete || cand.names.length > 1) {
              if (cand.complete && cand.names.every(n => isEventAttr(n) || n === 'srcdoc')) {
                handledSinkSpans.add(spanKey);
                fc.diag('blocked', 'inline-handler', span, 'untrusted event/srcdoc attribute removed', { sink: method });
                pushSecRep({
                  start: repSpan.start,
                  end: repSpan.end,
                  replacement: '/* [blocked: unsafe ' + method + ' event handler] */ void 0',
                  blocksAll: true,
                }, mark);
                return;
              }
              handledSinkSpans.add(spanKey);
              fc.diag('converted', 'dynamic-set-attribute', span,
                method + ' with dynamic attribute name wrapped in runtime security guard', { sink: method });
              pushSecRep({
                start: repSpan.start,
                end: repSpan.end,
                replacement: emitDynamicSetAttrGuard(syn, method, isNS, valIdx, targetType, elemTag, true),
                compose: (_childEdits, sliceSpan) =>
                  emitDynamicSetAttrGuard(syn, method, isNS, valIdx, targetType, elemTag, true, sliceSpan),
              }, mark);
              return;
            }
          }

          if (isTaintedStyleSetAttr) {
            handledSinkSpans.add(spanKey);
            fc.diag('blocked', 'untrusted-style', span, 'untrusted ' + method + '("style", …) removed', { sink: method });
            pushSecRep({
              start: repSpan.start,
              end: repSpan.end,
              replacement: '/* [blocked: untrusted ' + method + ' style] */ void 0',
              blocksAll: true,
            }, mark);
            return;
          }
          if (!isEventSetAttr && callNode && callNode.arguments && isGuardedValue(callNode.arguments[valIdx])) return;
          if (syn.args && syn.args.length > valIdx) {
            if (isEventSetAttr) {
              handledSinkSpans.add(spanKey);
              fc.diag('blocked', 'inline-handler', span, 'untrusted event-handler attribute removed', { sink: method });
              pushSecRep({
                start: repSpan.start,
                end: repSpan.end,
                replacement: '/* [blocked: unsafe ' + method + ' event handler] */ void 0',
                blocksAll: true,
              }, mark);
              return;
            }
            if (!movable(span)) {
              fc.diag('unconverted', 'await-in-expression', span, method + ' with untrusted URL left unchanged: contains await/yield', { sink: method });
              return;
            }
            const helperKind = isActiveCodeUrlSink(targetType, elemTag, sinkProp) ? 'origin' : 'nav';
            handledSinkSpans.add(spanKey);
            guardDiag(span, method, helperKind);
            pushSecRep({
              start: repSpan.start,
              end: repSpan.end,
              replacement: buildGuardedSetAttr(syn, callNode, method, valIdx, helperKind),
              compose: (_childEdits, sliceSpan) =>
                buildGuardedSetAttr(syn, callNode, method, valIdx, helperKind, sliceSpan),
            }, mark);
            return;
          }
        }

        // Case 2b: call/new/import-based URL sinks:
        // - navigation (`location.assign(x)`, `location.replace(x)`, `navigation.navigate(x)`, `window.open(x, ...)`)
        // - active code (`new Worker(x)`, `new SharedWorker(x)`, `serviceWorker.register(x)`, `import(x)`, `importScripts(x, ...)`, `worklet.addModule(x)`)
        if (((isNav && isCall) || (isActiveCodeCall && (isCall || isNew || isImport))) &&
            (isImport || syn.callee) && syn.args && syn.args.length >= 1) {
          const callNode = spanNode(span);
          const rawArgs = isImport
            ? [callNode && callNode.source, callNode && callNode.options].filter(Boolean)
            : ((callNode && callNode.arguments) || []);
          const isImportScripts = isActiveCodeCall && sinkProp.startsWith('importScripts.');
          if (isImportScripts) {
            if (rawArgs.some(a => a && a.type === 'SpreadElement')) {
              fc.diag('unconverted', 'unsupported-sink-syntax', span,
                'importScripts with spread argument left unchanged', { sink: sinkProp });
              return;
            }
            if (rawArgs.length > 0 && rawArgs.every(a => isGuardedValue(a))) return;
            if (!movable(span)) {
              fc.diag('unconverted', 'await-in-expression', span,
                'importScripts call left unchanged: contains await/yield', { sink: sinkProp });
              return;
            }
            const renderImportScripts = (sliceFn) => {
              const helperFn = fc.helper('origin');
              const argTexts = syn.args.map(a => sliceSynExpr(fc, a, sliceFn));
              const calleeText = sliceSynExpr(fc, syn.callee, sliceFn);
              const decls = [];
              const vars = [];
              const checks = [];
              for (let i = 0; i < argTexts.length; i++) {
                const V = fc.fixed('__u' + i);
                decls.push(V + '=' + helperFn + '(' + argTexts[i] + ')');
                vars.push(V);
                checks.push(V + '!==undefined');
              }
              return '(()=>{var ' + decls.join(',') + ';if(' + checks.join('&&') + ')' + calleeText + '(' + vars.join(', ') + ')})()';
            };
            handledSinkSpans.add(spanKey);
            guardDiag(span, sliceSynExpr(fc, syn.callee), 'origin');
            pushSecRep({
              start: repSpan.start,
              end: repSpan.end,
              replacement: renderImportScripts(null),
              compose: (_childEdits, sliceSpan) => renderImportScripts(sliceSpan),
            }, mark);
            return;
          }
          if (rawArgs[0] && isGuardedValue(rawArgs[0])) return;
          if (!movable(span)) {
            fc.diag('unconverted', 'await-in-expression', span,
              (isActiveCodeCall ? 'active-code URL call' : 'navigation call') + ' left unchanged: contains await/yield',
              { sink: sinkProp });
            return;
          }
          const helperKind = isActiveCodeCall ? 'origin' : 'nav';
          const isPromiseActiveCall = isActiveCodeCall && (
            isImport || sinkProp === 'register.arg0' || sinkProp === 'addModule.arg0'
          );
          const wantCallReturn = !!(isNew || isImport || isPromiseActiveCall ||
            (callNode && fc.scopes.link(callNode) && isValueUsed(fc, callNode)));
          const rejectedReturn = isPromiseActiveCall
            ? 'Promise.reject(new TypeError("[dom-convert] blocked untrusted active URL"))'
            : null;
          const renderNavCall = (sliceFn) => {
            const preDecls = [];
            const postDecls = [];
            const argTexts = syn.args.map(a => sliceSynExpr(fc, a, sliceFn));
            let calleeText = isImport ? 'import' : sliceSynExpr(fc, syn.callee, sliceFn);
            if (!isImport && callNode && callNode.callee && callNode.callee.type === 'MemberExpression') {
              const objNode = callNode.callee.object;
              const propNode = callNode.callee.property;
              const computed = callNode.callee.computed;
              const allArgsPure = rawArgs.length === syn.args.length && rawArgs.every(a => AST.isPureExpr(a));
              let objExpr = fc.text(objNode, sliceFn);
              let hoisted = false;
              if (!isSimpleRef(objNode) && !(isPureDomLookup(fc, objNode) && allArgsPure)) {
                const R = fc.fixed('__r');
                preDecls.push(R + '=' + objExpr);
                objExpr = R;
                hoisted = true;
              }
              if (computed && !AST.isPureExpr(propNode)) {
                const K = fc.fixed('__k');
                preDecls.push(K + '=' + fc.text(propNode, sliceFn));
                calleeText = objExpr + '[' + K + ']';
              } else if (hoisted) {
                calleeText = computed ? objExpr + '[' + fc.text(propNode, sliceFn) + ']' : objExpr + '.' + propNode.name;
              }
            }
            const tailOut = [];
            for (let i = 1; i < argTexts.length; i++) {
              if (rawArgs[i] && rawArgs[i].type !== 'SpreadElement' && !AST.isPureExpr(rawArgs[i])) {
                const A = fc.fixed('__a' + i);
                postDecls.push(A + '=' + argTexts[i]);
                tailOut.push(A);
              } else {
                tailOut.push(argTexts[i]);
              }
            }
            const tailArgs = tailOut.length ? ', ' + tailOut.join(', ') : '';
            const invokePrefix = isNew ? 'new ' : '';
            return guardIife(argTexts[0], u => invokePrefix + calleeText + '(' + u + tailArgs + ')', {
              helperKind,
              wantCallReturn,
              rejectedReturn,
              preDecls,
              postDecls,
            });
          };
          handledSinkSpans.add(spanKey);
          guardDiag(span, isImport ? 'import' : (isNew ? 'new ' + sliceSynExpr(fc, syn.callee) : sliceSynExpr(fc, syn.callee)), helperKind);
          pushSecRep({
            start: repSpan.start,
            end: repSpan.end,
            replacement: renderNavCall(null),
            compose: (_childEdits, sliceSpan) => renderNavCall(sliceSpan),
          }, mark);
          return;
        }

        // Case 2c: assignment (`location.href = rhs`, `location.protocol = rhs`,
        // `document.querySelector("a").href = rhs`, `el.src = rhs`, `window.location = rhs`,
        // `script.src = rhs`, `base.href = rhs`, or direct CSS property assignment).
        if ((isNav || isTaintedCssPropAssign) && isAssign && syn.left && syn.right) {
          const target = sliceSynExpr(fc, syn.left);
          if (isNav && sinkProp !== 'protocol' && !isPlusAssign && syn.rightIsStringLiteral && !isDangerousStaticAttrUrl(sinkProp, syn.rightStringValue)) {
            return;
          }
          const n = spanNode(span);
          if (n && n.right && isGuardedValue(n.right)) return;
          if (!movable(span)) {
            fc.diag('unconverted', 'await-in-expression', span,
              (isTaintedCssPropAssign ? 'CSS assignment' : 'URL assignment') + ' left unchanged: contains await/yield',
              { sink: target });
            return;
          }
          const recvNode = n && n.left && n.left.type === 'MemberExpression' ? n.left.object : null;
          const recvInfo = recvNode ? elementInfoOf(fc, recvNode) : null;
          const elemTag = flow.sink.elementTag || (recvInfo && recvInfo.tag) || '';
          const targetType = flow.sink.targetType || '';
          const helperKind = isTaintedCssPropAssign
            ? 'css'
            : (sinkProp === 'protocol'
              ? 'protocol'
              : (isActiveCodeUrlSink(targetType, elemTag, sinkProp) ? 'origin' : 'nav'));
          const wantAssignValue = !!(n && fc.scopes.link(n) && isValueUsed(fc, n));
          const renderGuardedAssign = (sliceFn) => {
            const preDecls = [];
            let lhsText = sliceSynExpr(fc, syn.left, sliceFn);
            const rhsText = sliceSynExpr(fc, syn.right, sliceFn);
            if (n && n.left && n.left.type === 'MemberExpression') {
              const objNode = n.left.object;
              const propNode = n.left.property;
              const computed = n.left.computed;
              const rhsPure = AST.isPureExpr(n.right);
              const propImpure = computed && !AST.isPureExpr(propNode);
              let objExpr = fc.text(objNode, sliceFn);
              let hoisted = false;
              if (!isSimpleRef(objNode) && (isPlusAssign || !isPureDomLookup(fc, objNode) || !rhsPure || propImpure)) {
                const R = fc.fixed('__r');
                preDecls.push(R + '=' + objExpr);
                objExpr = R;
                hoisted = true;
              }
              if (propImpure) {
                const K = fc.fixed('__k');
                preDecls.push(K + '=' + fc.text(propNode, sliceFn));
                lhsText = objExpr + '[' + K + ']';
              } else if (hoisted) {
                lhsText = computed ? objExpr + '[' + fc.text(propNode, sliceFn) + ']' : objExpr + '.' + propNode.name;
              }
            }
            const valExpr = isPlusAssign ? ('String(' + lhsText + ')+(' + rhsText + ')') : rhsText;
            return guardIife(valExpr, u => lhsText + '=' + u, {
              helperKind,
              wantAssignValue,
              preDecls,
            });
          };
          handledSinkSpans.add(spanKey);
          guardDiag(span, target, helperKind);
          pushSecRep({
            start: repSpan.start,
            end: repSpan.end,
            replacement: renderGuardedAssign(null),
            compose: (_childEdits, sliceSpan) => renderGuardedAssign(sliceSpan),
          }, mark);
        }
      },
    });
  }

  // Priority 2: TypeDB-resolved eval / Function / timers / setAttribute / setAttributeNS.
  for (const c of fileTrace.calls) {
    if (!c || !c.site) continue;
    const eff = c.resolved && c.resolved.effect;
    if (!eff || inHelper(c.site.pos)) continue;
    const span = { start: c.site.pos, end: c.site.endPos };
    secOps.push({
      start: span.start,
      end: span.end,
      priority: 2,
      run() {
        const spanKey = span.start + ':' + span.end;
        const repSpan = exprSpanOf(span);
        const mark = fc.diagnostics.length;
        const isEval = eff.kind === 'code-eval' && eff.form === 'eval';
        const isFunctionCtor = eff.kind === 'code-eval' && eff.form === 'function-ctor';
        const timerName = (eff.kind === 'code-eval' && eff.form === 'timer') ? eff.timerName : null;
        const isSetAttr = eff.kind === 'dom-attr-write' && !eff.ns;
        const isSetAttrNS = eff.kind === 'dom-attr-write' && !!eff.ns;

        if (isEval) {
          if (handledSinkSpans.has(spanKey)) return;
          const arg0 = c.args[0];
          if (typeof V.asConcrete(arg0) === 'string') {
            fc.diag('unconverted', 'static-eval', span,
              'eval of a constant string left unchanged: it still needs \'unsafe-eval\' under a Content-Security-Policy',
              { sink: 'eval' });
            return;
          }
          handledSinkSpans.add(spanKey);
          fc.diag('blocked', 'eval', span, 'eval with a dynamic argument removed (evaluates to undefined)', { sink: 'eval' });
          pushSecRep({
            start: repSpan.start,
            end: repSpan.end,
            replacement: '/* [blocked: eval with dynamic argument] */ void 0',
            blocksAll: true,
          }, mark);
          return;
        }
        if (isFunctionCtor) {
          if (handledSinkSpans.has(spanKey)) return;
          const anyDynamic = (c.args || []).some(a => typeof V.asConcrete(a) !== 'string');
          if (!anyDynamic) {
            fc.diag('unconverted', 'static-function-constructor', span,
              'Function constructor with constant source left unchanged: it still needs \'unsafe-eval\'',
              { sink: 'Function' });
            return;
          }
          handledSinkSpans.add(spanKey);
          fc.diag('blocked', 'function-constructor', span,
            'Function constructor with a dynamic argument replaced by an empty function', { sink: 'Function' });
          pushSecRep({
            start: repSpan.start,
            end: repSpan.end,
            replacement: '/* [blocked: Function constructor with dynamic argument] */ (function(){})',
            blocksAll: true,
          }, mark);
          return;
        }
        if (timerName) {
          if (handledSinkSpans.has(spanKey)) return;
          const arg0 = c.args[0];
          if (hasStringOrTaintedCodeVal(arg0)) {
            handledSinkSpans.add(spanKey);
            fc.diag('blocked', 'timer-string', span,
              timerName + ' with a code string removed (the timer is not scheduled)', { sink: timerName });
            pushSecRep({
              start: repSpan.start,
              end: repSpan.end,
              replacement: '/* [blocked: ' + timerName + ' with string/tainted code argument] */ 0',
              blocksAll: true,
            }, mark);
            return;
          }
          if (!isAlwaysCallableVal(arg0) && hasUncertainNonCallableVal(arg0)) {
            const callNode = spanNode(span);
            if (!callNode || callNode.type !== 'CallExpression' || !callNode.arguments || callNode.arguments.length < 1) return;
            const arg0Node = callNode.arguments[0];
            if (arg0Node.type === 'SpreadElement') return;
            // Preserve uncalled helper functions whose bare parameter is only a synthetic
            // placeholder from `includeUncalledFunctions` (all provenance entries at line 0, pos 0).
            if (arg0Node.type === 'Identifier' && arg0 && V.isUnknown(arg0) && !hasLabels(arg0)) {
              const b = fc.scopes.resolve(arg0Node);
              if (b && b.kind === 'param' && Array.isArray(arg0.provenance) && arg0.provenance.length > 0 &&
                  arg0.provenance.every(p => p && p.line === 0 && p.pos === 0)) {
                return;
              }
            }
            if (isAlreadyFunctionTypeGuarded(fc, callNode) || !movable(span)) return;
            const FN = fc.fixed('__fn');
            const renderTimerGuard = (sliceFn) => {
              const decls = [];
              let calleeCall;
              if (callNode.callee.type === 'MemberExpression') {
                const objNode = callNode.callee.object;
                const propNode = callNode.callee.property;
                const computed = callNode.callee.computed;
                let objExpr = fc.text(objNode, sliceFn);
                if (!isSimpleRef(objNode)) {
                  const R = fc.fixed('__r');
                  decls.push(R + '=' + objExpr);
                  objExpr = R;
                }
                if (computed && !AST.isPureExpr(propNode)) {
                  const K = fc.fixed('__k');
                  decls.push(K + '=' + fc.text(propNode, sliceFn));
                  calleeCall = objExpr + '[' + K + ']';
                } else {
                  calleeCall = computed ? objExpr + '[' + fc.text(propNode, sliceFn) + ']' : objExpr + '.' + propNode.name;
                }
              } else if (callNode.callee.type === 'Identifier') {
                calleeCall = fc.text(callNode.callee, sliceFn);
              } else {
                const C = fc.fixed('__c');
                decls.push(C + '=' + fc.text(callNode.callee, sliceFn));
                calleeCall = C;
              }
              decls.push(FN + '=' + fc.text(arg0Node, sliceFn));
              const restOut = [];
              for (let i = 1; i < callNode.arguments.length; i++) {
                const a = callNode.arguments[i];
                if (a.type === 'SpreadElement') {
                  restOut.push(typeof sliceFn === 'function' ? sliceFn(a.start, a.end) : fc.slice(a.start, a.end));
                } else if (!AST.isPureExpr(a)) {
                  const A = fc.fixed('__a' + i);
                  decls.push(A + '=' + fc.text(a, sliceFn));
                  restOut.push(A);
                } else {
                  restOut.push(fc.text(a, sliceFn));
                }
              }
              const restStr = restOut.length ? ', ' + restOut.join(', ') : '';
              return '(()=>{var ' + decls.join(',') + ';return typeof ' + FN + '==="function"?' +
                calleeCall + '(' + FN + restStr + '):0})()';
            };
            handledSinkSpans.add(spanKey);
            fc.diag('converted', 'timer-function-guard', span,
              timerName + ' with unknown first argument wrapped in runtime typeof === "function" guard',
              { sink: timerName });
            pushSecRep({
              start: repSpan.start,
              end: repSpan.end,
              replacement: renderTimerGuard(null),
              compose: (_childEdits, sliceSpan) => renderTimerGuard(sliceSpan),
            }, mark);
          }
          return;
        }
        if (isSetAttr || isSetAttrNS) {
          const attrArg = isSetAttrNS ? c.args[1] : c.args[0];
          const valArg = isSetAttrNS ? c.args[2] : c.args[1];
          const valIdx = isSetAttrNS ? 2 : 1;
          const method = isSetAttrNS ? 'setAttributeNS' : 'setAttribute';
          if (handledSinkSpans.has(spanKey)) return;
          const callNode = spanNode(span);
          const recvNode = callNode && callNode.callee && callNode.callee.type === 'MemberExpression'
            ? callNode.callee.object : null;
          const recvInfo = recvNode ? elementInfoOf(fc, recvNode) : null;
          const elemTag = (recvInfo && recvInfo.tag) || '';
          const targetType = (c.resolved && c.resolved.targetType) || '';
          const cand = collectCandidateAttrNames(attrArg, isSetAttrNS);

          if (cand.complete && cand.names.length === 1) {
            const attrName = cand.names[0];
            if (isEventAttr(attrName) || attrName === 'srcdoc') {
              handledSinkSpans.add(spanKey);
              fc.diag('blocked', attrName === 'srcdoc' ? 'srcdoc' : 'inline-handler', span,
                method + '(' + JSON.stringify(attrName) + ', …) removed', { sink: method, attribute: attrName });
              pushSecRep({
                start: repSpan.start,
                end: repSpan.end,
                replacement: attrName === 'srcdoc'
                  ? '/* [blocked: unsafe ' + method + ' srcdoc] */ void 0'
                  : '/* [blocked: unsafe ' + method + ' event handler] */ void 0',
                blocksAll: true,
              }, mark);
              return;
            }
            if (attrName === 'style') {
              const isTaintedStyle = hasLabels(valArg) || taintedSinkSpans.has(spanKey);
              if (isTaintedStyle) {
                handledSinkSpans.add(spanKey);
                fc.diag('blocked', 'untrusted-style', span,
                  'untrusted ' + method + '("style", …) removed', { sink: method });
                pushSecRep({
                  start: repSpan.start,
                  end: repSpan.end,
                  replacement: '/* [blocked: untrusted ' + method + ' style] */ void 0',
                  blocksAll: true,
                }, mark);
                return;
              }
              const synSet = syntaxBySpan[spanKey] || null;
              if (synSet && synSet.kind === 'call' && synSet.receiver && synSet.args && synSet.args.length > valIdx &&
                  movable(span)) {
                const _valArgConc = V.asConcrete(valArg);
                const valArgNode = callNode && callNode.arguments ? callNode.arguments[valIdx] : null;
                const concreteStyle = (typeof _valArgConc === 'string' && (!valArgNode || AST.isPureExpr(valArgNode)))
                  ? _valArgConc : null;
                const renderStyleSetAttr = (sliceFn) => emitStyleSetAttrReplacement(
                  sliceSynExpr(fc, synSet.receiver, sliceFn),
                  sliceSynExpr(fc, synSet.args[valIdx], sliceFn),
                  concreteStyle,
                  E_VAR,
                  fc
                );
                handledSinkSpans.add(spanKey);
                fc.diag('converted', 'style-attribute', span,
                  method + '("style", …) converted to CSSOM calls', { sink: method });
                pushSecRep({
                  start: repSpan.start,
                  end: repSpan.end,
                  replacement: renderStyleSetAttr(null),
                  compose: (_childEdits, sliceSpan) => renderStyleSetAttr(sliceSpan),
                }, mark);
              }
              return;
            }
            const isSvgAnim = elemTag === 'animate' || elemTag === 'set' || elemTag === 'animatetransform' ||
              targetType === 'SVGAnimateElement' || targetType === 'SVGSetElement' ||
              targetType === 'SVGAnimateTransformElement';
            if (isSvgAnim && (attrName === 'attributename' || attrName === 'to' || attrName === 'values' || attrName === 'from')) {
              const _animConc = V.asConcrete(valArg);
              const isDangerousAnim = attrName === 'attributename'
                ? (typeof _animConc === 'string' ? /^\s*(?:xlink:)?href\s*$/i.test(_animConc) : hasLabels(valArg))
                : (typeof _animConc === 'string'
                  ? _animConc.split(';').some(seg => isDangerousStaticAttrUrl('href', seg))
                  : hasLabels(valArg));
              if (isDangerousAnim) {
                handledSinkSpans.add(spanKey);
                fc.diag('blocked', 'unsafe-animation', span,
                  method + '(' + JSON.stringify(attrName) + ', …) on SVG animation element removed',
                  { sink: method, attribute: attrName });
                pushSecRep({
                  start: repSpan.start,
                  end: repSpan.end,
                  replacement: '/* [blocked: unsafe ' + method + ' SVG animation] */ void 0',
                  blocksAll: true,
                }, mark);
                return;
              }
            }
            if (isUrlAttr(attrName)) {
              const _urlConc = V.asConcrete(valArg);
              if (typeof _urlConc === 'string') {
                if (isDangerousStaticAttrUrl(attrName, _urlConc)) {
                  handledSinkSpans.add(spanKey);
                  fc.diag('blocked', 'script-url', span, method + ' of a script-scheme URL removed',
                    { sink: method, attribute: attrName });
                  pushSecRep({
                    start: repSpan.start,
                    end: repSpan.end,
                    replacement: '/* [blocked: unsafe URL ' + method + '] */ void 0',
                    blocksAll: true,
                  }, mark);
                }
                return;
              }
              // Tainted URL value on an untyped or NS receiver: wrap in the scheme or same-origin guard.
              if (hasLabels(valArg) && !(callNode && callNode.arguments && isGuardedValue(callNode.arguments[valIdx]))) {
                const synSet = syntaxBySpan[spanKey] || null;
                if (synSet && synSet.kind === 'call' && synSet.receiver && synSet.args && synSet.args.length > valIdx &&
                    movable(span)) {
                  const helperKind = isActiveCodeUrlSink(targetType, elemTag, attrName) ? 'origin' : 'nav';
                  handledSinkSpans.add(spanKey);
                  guardDiag(span, method, helperKind);
                  pushSecRep({
                    start: repSpan.start,
                    end: repSpan.end,
                    replacement: buildGuardedSetAttr(synSet, callNode, method, valIdx, helperKind),
                    compose: (_childEdits, sliceSpan) =>
                      buildGuardedSetAttr(synSet, callNode, method, valIdx, helperKind, sliceSpan),
                  }, mark);
                }
              }
              return;
            }
            return;
          }

          // Multi-candidate (`disjunct`/`oneOf`) or dynamic/tainted attribute name.
          const anyDangerous = cand.names.some(isDangerousAttrName);
          const isTaintedVal = hasLabels(valArg) || taintedSinkSpans.has(spanKey);
          if ((cand.names.length > 1 && anyDangerous) ||
              (!cand.complete && (hasLabels(attrArg) || anyDangerous || isTaintedVal))) {
            if (cand.complete && cand.names.every(n => isEventAttr(n) || n === 'srcdoc')) {
              handledSinkSpans.add(spanKey);
              fc.diag('blocked', 'inline-handler', span,
                method + ' with dangerous event/srcdoc attribute name removed', { sink: method });
              pushSecRep({
                start: repSpan.start,
                end: repSpan.end,
                replacement: '/* [blocked: unsafe ' + method + ' event handler] */ void 0',
                blocksAll: true,
              }, mark);
              return;
            }
            const synSet = syntaxBySpan[spanKey] || null;
            if (synSet && synSet.kind === 'call' && synSet.receiver && synSet.args && synSet.args.length > valIdx) {
              handledSinkSpans.add(spanKey);
              fc.diag('converted', 'dynamic-set-attribute', span,
                method + ' with dynamic attribute name wrapped in runtime security guard', { sink: method });
              pushSecRep({
                start: repSpan.start,
                end: repSpan.end,
                replacement: emitDynamicSetAttrGuard(synSet, method, isSetAttrNS, valIdx, targetType, elemTag, isTaintedVal),
                compose: (_childEdits, sliceSpan) =>
                  emitDynamicSetAttrGuard(synSet, method, isSetAttrNS, valIdx, targetType, elemTag, isTaintedVal, sliceSpan),
              }, mark);
            }
          }
        }
      },
    });
  }

  // Priority 2b: Static/untainted `iframe.srcdoc = ...` property writes
  // observed in `trace.domMutations` (consistent with `setAttribute("srcdoc")`
  // and static `<iframe srcdoc="...">` stripping under strict CSP).
  for (const dm of fileTrace.domMutations) {
    if (!dm || dm.category !== 'property-set' || dm.kind !== 'srcdoc') continue;
    if (!dm.site || inHelper(dm.site.pos)) continue;
    if (dm.targetType && dm.targetType !== 'HTMLIFrameElement' && dm.targetType !== 'HTMLFrameElement') continue;
    const span = { start: dm.site.pos, end: dm.site.endPos };
    secOps.push({
      start: span.start,
      end: span.end,
      priority: 2,
      run() {
        const spanKey = span.start + ':' + span.end;
        if (handledSinkSpans.has(spanKey)) return;
        const n = spanNode(span);
        if (!n || n.type !== 'AssignmentExpression') return;
        const repSpan = exprSpanOf(span);
        const mark = fc.diagnostics.length;
        handledSinkSpans.add(spanKey);
        fc.diag('blocked', 'srcdoc', span, 'iframe.srcdoc assignment removed', { sink: 'srcdoc' });
        pushSecRep({
          start: repSpan.start,
          end: repSpan.end,
          replacement: '/* [blocked: unsafe dynamic srcdoc] */ void 0',
          blocksAll: true,
        }, mark);
      },
    });
  }

  // Priority 3: Uncalled/exported `el.setAttribute('style', ...)` fallback.
  const astStyleAttrs = styleSetAttrCallNodes.length > 0
    ? HtmlTemplates.findAllStyleSetAttrCalls(jsSource, fileTag, astCache, styleSetAttrCallNodes)
    : [];
  for (const sc of astStyleAttrs) {
    if (inHelper(sc.pos)) continue;
    secOps.push({
      start: sc.pos,
      end: sc.endPos,
      priority: 3,
      run() {
        const key = sc.pos + ':' + sc.endPos;
        if (handledSinkSpans.has(key) || walkedNonDomAttrSites.has(key)) return;
        const syn = sc.syntax;
        if (!syn || !syn.receiver || !syn.args || syn.args.length <= sc.valIdx) return;
        const span = { start: sc.pos, end: sc.endPos };
        const repSpan = exprSpanOf(span);
        const mark = fc.diagnostics.length;
        const traced = callBySpan[key] || null;
        const valArg = traced && traced.args ? traced.args[sc.valIdx] : null;
        if (taintedSinkSpans.has(key) || hasLabels(valArg)) {
          handledSinkSpans.add(key);
          fc.diag('blocked', 'untrusted-style', span, 'untrusted setAttribute("style", …) removed', { sink: 'setAttribute' });
          pushSecRep({
            start: repSpan.start,
            end: repSpan.end,
            replacement: '/* [blocked: untrusted setAttribute style] */ void 0',
            blocksAll: true,
          }, mark);
          return;
        }
        if (!movable(span)) return;
        const callNode = spanNode(span);
        const valArgNode = callNode && callNode.arguments ? callNode.arguments[sc.valIdx] : null;
        const concreteStyle = (typeof sc.valLit === 'string' && (!valArgNode || AST.isPureExpr(valArgNode)))
          ? sc.valLit : null;
        const renderStyleSetAttr = (sliceFn) => emitStyleSetAttrReplacement(
          sliceSynExpr(fc, syn.receiver, sliceFn),
          sliceSynExpr(fc, syn.args[sc.valIdx], sliceFn),
          concreteStyle,
          E_VAR,
          fc
        );
        handledSinkSpans.add(key);
        fc.diag('converted', 'style-attribute', span,
          'setAttribute("style", …) converted to CSSOM calls', { sink: 'setAttribute' });
        pushSecRep({
          start: repSpan.start,
          end: repSpan.end,
          replacement: renderStyleSetAttr(null),
          compose: (_childEdits, sliceSpan) => renderStyleSetAttr(sliceSpan),
        }, mark);
      },
    });
  }

  const inWith = (pos) => {
    for (let wi = 0; wi < withSpans.length; wi++) {
      if (pos >= withSpans[wi][0] && pos < withSpans[wi][1]) return true;
    }
    return false;
  };

  // Priority 4: Unwalked global `eval(...)` / `Function(...)` / `new Function(...)`.
  // When the callee identifier is unshadowed (`fc.scopes.resolve(cal) === null`)
  // and not inside a `with` statement, block dynamic arguments identically to
  // walked sites and classify pure-literal arguments as `static-eval` /
  // `static-function-constructor`.
  for (let ei = 0; ei < evalFuncNodes.length; ei++) {
    const node = evalFuncNodes[ei];
    if (inHelper(node.start)) continue;
    const cal = node.callee;
    if (fc.scopes.resolve(cal) !== null) continue;
    if (node.type === 'NewExpression' && cal.name !== 'Function') continue;
    const spanKey = node.start + ':' + node.end;
    if (callBySpan[spanKey]) continue;
    secOps.push({
      start: node.start,
      end: node.end,
      priority: 4,
      run() {
        if (handledSinkSpans.has(spanKey) || callBySpan[spanKey]) return;
        if (inWith(node.start)) {
          fc.diag('unconverted', 'unanalysed-code-evaluation', node,
            cal.name + ' call in code the analysis did not reach was left unchanged', { sink: cal.name });
          return;
        }
        const args = Array.isArray(node.arguments) ? node.arguments : [];
        const span = { start: node.start, end: node.end };
        const repSpan = exprSpanOf(span);
        const mark = fc.diagnostics.length;
        if (cal.name === 'eval') {
          if (args.length === 0) return;
          if (args[0] && args[0].type !== 'SpreadElement' && HtmlTemplates.isPureStringLiteral(args[0]) !== null) {
            fc.diag('unconverted', 'static-eval', span,
              'eval of a constant string left unchanged: it still needs \'unsafe-eval\' under a Content-Security-Policy',
              { sink: 'eval' });
            return;
          }
          handledSinkSpans.add(spanKey);
          fc.diag('blocked', 'eval', span, 'eval with a dynamic argument removed (evaluates to undefined)', { sink: 'eval' });
          pushSecRep({
            start: repSpan.start,
            end: repSpan.end,
            replacement: '/* [blocked: eval with dynamic argument] */ void 0',
            blocksAll: true,
          }, mark);
          return;
        }
        const allLiteral = args.every(a => a && a.type !== 'SpreadElement' && HtmlTemplates.isPureStringLiteral(a) !== null);
        if (allLiteral) {
          fc.diag('unconverted', 'static-function-constructor', span,
            'Function constructor with constant source left unchanged: it still needs \'unsafe-eval\'',
            { sink: 'Function' });
          return;
        }
        handledSinkSpans.add(spanKey);
        fc.diag('blocked', 'function-constructor', span,
          'Function constructor with a dynamic argument replaced by an empty function', { sink: 'Function' });
        pushSecRep({
          start: repSpan.start,
          end: repSpan.end,
          replacement: '/* [blocked: Function constructor with dynamic argument] */ (function(){})',
          blocksAll: true,
        }, mark);
      },
    });
  }

  // Run Stage A innermost-first so nested security rewrites compose via `fc.innerReps`.
  secOps.sort((a, b) => (b.start - a.start) || (a.end - b.end) || (a.priority - b.priority));
  for (const op of secOps) op.run();

  // --- Stage B: Self-contained `HTMLStyleElement` injections (TypeDB-driven) ---
  // Derive `styleCreateSpans`, `textNodeCreateSpans`, `domAppendSpans`, and
  // `walkedCallSpans` strictly from `trace.calls` (TypeDB returnType / effect /
  // targetType), so aliased `Document` variables (`const d = document;
  // const s = d.createElement(tag)`) are matched by type while shadowed plain
  // JS objects (`const document = { createElement() {} }`) are never touched.
  const styleCreateSpans = new Set();
  const textNodeCreateSpans = new Set();
  const domAppendSpans = new Set();
  const walkedCallSpans = new Set();
  for (const c of fileTrace.calls) {
    if (!c || !c.site || c.site.pos == null || c.site.endPos == null) continue;
    const ck = c.site.pos + ':' + c.site.endPos;
    walkedCallSpans.add(ck);
    const res = c.resolved;
    if (!res || res.isUserClosure) continue;
    const eff = res.effect;
    if (res.returnType === 'HTMLStyleElement') {
      styleCreateSpans.add(ck);
    } else if (eff && eff.kind === 'dom-element-create' && typeof eff.tagArg === 'number') {
      const ta = c.args && c.args[eff.tagArg];
      const _taConc = V.asConcrete(ta);
      if (typeof _taConc === 'string' && _taConc.toLowerCase() === 'style') {
        styleCreateSpans.add(ck);
      }
    }
    if (eff && eff.kind === 'dom-text-create') textNodeCreateSpans.add(ck);
    if (res.targetType && (res.prop === 'appendChild' || res.prop === 'append')) domAppendSpans.add(ck);
  }
  const styleInjections = (hasStyleCreateCall || styleCreateSpans.size > 0)
    ? HtmlTemplates.findAllStyleElementInjections(jsSource, fileTag, astCache, {
        styleCreateSpans,
        textNodeCreateSpans,
        domAppendSpans,
        walkedCallSpans,
      })
    : [];
  const domMutBySpan = styleInjections.length > 0 ? new Map() : null;
  if (domMutBySpan) {
    for (const dm of fileTrace.domMutations) {
      if (!dm || dm.category !== 'property-set' || !dm.site || dm.site.pos == null || dm.site.endPos == null) continue;
      const k = dm.site.pos + ':' + dm.site.endPos;
      let list = domMutBySpan.get(k);
      if (!list) { list = []; domMutBySpan.set(k, list); }
      list.push(dm);
    }
  }
  const writeHasCssImport = (w) => {
    const wk = w.start + ':' + w.end;
    const ih = traceByPos[wk] || (jsSource[w.end] === ';' ? traceByPos[w.start + ':' + (w.end + 1)] : null);
    if (ih) {
      if (cssHasImportRule(ih.concrete)) return true;
      if (ih.value && V.concreteStrings(ih.value).values.some(cssHasImportRule)) return true;
    }
    if (domMutBySpan) {
      const dms = domMutBySpan.get(wk) || (jsSource[w.end] === ';' ? domMutBySpan.get(w.start + ':' + (w.end + 1)) : null);
      if (dms) {
        for (let di = 0; di < dms.length; di++) {
          const v = dms[di] && dms[di].args && dms[di].args[0];
          if (v && V.concreteStrings(v).values.some(cssHasImportRule)) return true;
        }
      }
    }
    const wNode = nodeAt(w.start, w.end);
    let exprNode = null;
    if (w.kind === 'appendChildText') {
      const tnCallNode = wNode && wNode.type === 'CallExpression' && wNode.arguments && wNode.arguments[0];
      if (tnCallNode && tnCallNode.type === 'CallExpression') {
        const tnTraced = callBySpan[tnCallNode.start + ':' + tnCallNode.end];
        const tnVal = tnTraced && tnTraced.args && tnTraced.args[0];
        if (tnVal && V.concreteStrings(tnVal).values.some(cssHasImportRule)) return true;
        exprNode = tnCallNode.arguments && tnCallNode.arguments[0] || null;
      }
    } else if (wNode && wNode.type === 'AssignmentExpression') {
      exprNode = wNode.right;
    }
    if (exprNode) {
      const lit = HtmlTemplates.isPureStringLiteral(exprNode);
      if (lit !== null && cssHasImportRule(lit)) return true;
      let foundImport = false;
      AST.traverse(exprNode, (nd) => {
        if (foundImport) return;
        if (nd.type === 'Literal' && typeof nd.value === 'string' && cssHasImportRule(nd.value)) {
          foundImport = true;
        } else if (nd.type === 'TemplateElement' && nd.value) {
          const txt = nd.value.cooked != null ? nd.value.cooked : nd.value.raw;
          if (cssHasImportRule(txt)) foundImport = true;
        }
      });
      if (foundImport) return true;
    }
    return false;
  };
  const styleOwnedInnerHtmlSpans = new Set();
  for (const inj of styleInjections) {
    // Skip any <style> element that receives tainted/blocked CSS writes so
    // Stage A / Stage C block those untrusted writes instead of adopting them.
    const hasTaintedOrBlockedWrite = inj.writes.some(w => {
      if (spanInSet(handledSinkSpans, w.start, w.end) || spanInSet(taintedSinkSpans, w.start, w.end)) return true;
      const ih = traceByPos[w.start + ':' + w.end] ||
        (jsSource[w.end] === ';' ? traceByPos[w.start + ':' + (w.end + 1)] : null);
      return !!(ih && ih.labels && ih.labels.length > 0);
    });
    if (hasTaintedOrBlockedWrite) continue;
    // CSSOM §CSSStyleSheet.replaceSync: `@import` rules are disallowed in
    // constructed stylesheets and silently dropped. Preserve `<style>` rather
    // than silently breaking imported stylesheets.
    if (inj.writes.some(writeHasCssImport)) {
      fc.diag('unconverted', 'style-element-import', inj.createSpan,
        'injected <style> element left unchanged: CSS @import rules are disallowed in CSSStyleSheet.replaceSync()',
        { sink: 'createElement("style")' });
      continue;
    }

    const mark = fc.diagnostics.length;
    fc.diag('converted', 'style-element', inj.createSpan,
      'injected <style> element converted to a constructable stylesheet (adoptedStyleSheets)',
      { sink: 'createElement("style")' });
    pushSecRep({
      start: inj.createSpan.start,
      end: inj.createSpan.end,
      replacement: 'new CSSStyleSheet()',
    }, mark);
    for (const w of inj.writes) {
      const exprSrc = sliceSynExpr(fc, { start: w.exprStart, end: w.exprEnd, isSeq: w.exprIsSeq });
      if (w.kind === 'innerHTML') {
        styleOwnedInnerHtmlSpans.add(w.start + ':' + w.end);
        if (jsSource[w.end] === ';') {
          styleOwnedInnerHtmlSpans.add(w.start + ':' + (w.end + 1));
        }
      }
      const wMark = fc.diagnostics.length;
      pushSecRep({
        start: w.start,
        end: w.end,
        replacement: inj.varName + '.replaceSync(String(' + exprSrc + '))',
      }, wMark);
    }
    const P = fc.fixed('__p');
    const RN = fc.fixed('__rn');
    const T = fc.fixed('__t');
    for (const a of inj.appends) {
      const parentSrc = sliceSynExpr(fc, { start: a.parentStart, end: a.parentEnd, isSeq: a.parentIsSeq });
      const aMark = fc.diagnostics.length;
      pushSecRep({
        start: a.start,
        end: a.end,
        replacement: '((' + P + ')=>{var ' + RN + '=(' + P + '&&' + P + '.getRootNode)?' + P + '.getRootNode():document;' +
          'var ' + T + '=(' + RN + '&&' + RN + '.adoptedStyleSheets)?' + RN + ':document;' +
          'if(' + T + '.adoptedStyleSheets.indexOf(' + inj.varName + ')<0)' +
          T + '.adoptedStyleSheets=' + T + '.adoptedStyleSheets.concat([' + inj.varName + ']);})(' + parentSrc + ')',
      }, aMark);
    }
  }

  // --- Stage C: HTML sinks → DOM construction ------------------------------
  const sites = [];
  const siteKeys = new Set();
  const astAssignments = htmlPropAssignNodes.length > 0
    ? HtmlTemplates.findAllAssignments(jsSource, fileTag, astCache, htmlPropAssignNodes)
    : [];
  for (const s of astAssignments) {
    if (s.kind !== 'innerHTML' && s.kind !== 'outerHTML') continue;
    if (inHelper(s.pos)) continue;
    const key = s.pos + ':' + s.endPos;
    if (siteKeys.has(key)) continue;
    siteKeys.add(key);
    if (styleOwnedInnerHtmlSpans.has(key) || handledSinkSpans.has(key)) continue;
    const node = nodeAt(s.pos, s.endPos);
    if (!node || node.type !== 'AssignmentExpression') continue;
    if (walkedNonDom.has(key)) {
      // Rewriting `x.innerHTML = …` into DOM calls would break a receiver
      // that is not an element (a plain object with an innerHTML field).
      fc.diag('unconverted', 'receiver-not-dom', node,
        s.kind + ' left unchanged: the analysis reached this assignment but could not show that ' +
        JSON.stringify(jsSource.slice(node.left.object.start, node.left.object.end).slice(0, 60)) +
        ' is a DOM element', { sink: s.kind });
      continue;
    }
    const ih = traceByPos[key] || null;
    const flows = taintFlowsBySpan.get(key) || null;
    const targetType = (ih && ih.targetType) ||
      (flows && flows[0] && flows[0].sink && flows[0].sink.targetType) || null;
    sites.push({
      kind: s.kind,
      node,
      recvNode: node.left.object,
      htmlNodes: [node.right],
      op: node.operator,
      targetType,
      tainted: !!(ih && ih.labels && ih.labels.length > 0) || taintedSinkSpans.has(key),
      value: ih ? ih.value : null,
      concrete: ih && typeof ih.concrete === 'string' ? ih.concrete : null,
      accumulator: () => HtmlTemplates.extractTemplate(jsSource, s.pos, fileTag, astCache),
    });
  }

  const astHtmlSinkCalls = htmlSinkCallNodes.length > 0
    ? HtmlTemplates.findAllHtmlSinkCalls(jsSource, fileTag, astCache, htmlSinkCallNodes)
    : [];
  for (const ac of astHtmlSinkCalls) {
    const key = ac.pos + ':' + ac.endPos;
    if (htmlCallKinds.has(key) || inHelper(ac.pos)) continue;
    if (walkedNonDomCallSites.has(key)) {
      fc.diag('unconverted', 'receiver-not-dom', { start: ac.pos, end: ac.endPos },
        ac.methodName + ' left unchanged: the analysis reached this call but could not show that its receiver is a DOM node',
        { sink: ac.methodName });
      continue;
    }
    htmlCallKinds.set(key, ac.methodName);
  }
  // document.write in code the engine did not walk.
  for (let di = 0; di < docWriteNodes.length; di++) {
    const { node, name: m } = docWriteNodes[di];
    const o = node.callee.object;
    if (!o || o.type !== 'Identifier' || o.name !== 'document' || fc.scopes.resolve(o) !== null) continue;
    const key = node.start + ':' + node.end;
    if (htmlCallKinds.has(key) || walkedNonDomCallSites.has(key)) continue;
    htmlCallKinds.set(key, m);
  }
  for (const [key, kind] of htmlCallKinds) {
    if (siteKeys.has(key) || handledSinkSpans.has(key)) continue;
    siteKeys.add(key);
    const sep = key.indexOf(':');
    const pos = +key.slice(0, sep);
    if (inHelper(pos)) continue;
    const node = nodeAt(pos, +key.slice(sep + 1));
    if (!node || node.type !== 'CallExpression' || !node.callee || node.callee.type !== 'MemberExpression') continue;
    const args = node.arguments || [];
    const traced = callBySpan[key] || null;
    const flows = taintFlowsBySpan.get(key) || null;
    const targetType = (traced && traced.resolved && traced.resolved.targetType) ||
      (flows && flows[0] && flows[0].sink && flows[0].sink.targetType) || null;
    const site = { kind, node, recvNode: node.callee.object, htmlNodes: [], op: '=', targetType, tainted: false, concrete: null };
    if (args.some(a => a.type === 'SpreadElement')) {
      fc.diag('unconverted', 'spread-arguments', node,
        (SINK_LABEL[kind] || kind) + ' left unchanged: called with spread arguments', { sink: SINK_LABEL[kind] || kind });
      continue;
    }
    let argIdx = 0;
    if (kind === 'insertAdjacentHTML') {
      if (args.length < 2) continue;
      argIdx = 1;
      let position = HtmlTemplates.isPureStringLiteral(args[0]);
      const tp = traced && traced.args && traced.args[0];
      const _tpConc = V.asConcrete(tp);
      if (position === null && typeof _tpConc === 'string' &&
          AST.isPureExpr(args[0])) position = _tpConc;
      position = typeof position === 'string' ? position.toLowerCase() : null;
      site.position = ['beforebegin', 'afterbegin', 'beforeend', 'afterend'].indexOf(position) >= 0 ? position : null;
      site.htmlNodes = [args[1]];
    } else if (kind === 'write' || kind === 'writeln') {
      site.recvNode = null;
      site.htmlNodes = args.slice();
      site.duringParsing = runsDuringParsing(fc, node);
      if (args.length === 0) continue;
    } else {
      if (args.length < 1) continue;
      site.htmlNodes = [args[0]];
    }
    if (traced && traced.args) {
      for (let i = (kind === 'insertAdjacentHTML' ? 1 : 0); i < traced.args.length; i++) {
        if (hasLabels(traced.args[i])) site.tainted = true;
      }
      const ha = traced.args[argIdx];
      if (site.htmlNodes.length === 1) site.value = ha || null;
      const _haConc = V.asConcrete(ha);
      if (site.htmlNodes.length === 1 && typeof _haConc === 'string') {
        site.concrete = _haConc;
      }
    }
    if (taintedSinkSpans.has(key)) site.tainted = true;
    site.accumulator = site.htmlNodes.length === 1
      ? () => HtmlTemplates.extractCallArgTemplate(jsSource, pos, argIdx, fileTag, astCache)
      : null;
    sites.push(site);
  }

  const siteReplacements = [];
  for (const site of sites) {
    const html0 = site.htmlNodes[0];
    const accumCandidate = site.accumulator && html0 &&
      (html0.type === 'Identifier' || html0.type === 'CallExpression' ||
       html0.type === 'BinaryExpression' || html0.type === 'TemplateLiteral');
    site.tmpl = null;
    if (accumCandidate) {
      let tmpl = null;
      try { tmpl = site.accumulator(); } catch (_) { tmpl = null; }
      const multi = tmpl && (tmpl.kind === 'loop' || tmpl.kind === 'switch' ||
        (tmpl.kind === 'branch' && !tmpl.singleSite) ||
        (tmpl.kind === 'child' && tmpl.multiStmt) ||
        (tmpl.kind === 'map-loop' && (tmpl.multiStmt || tmpl.accName)));
      if (multi && tmpl.rangeStart != null) site.tmpl = tmpl;
    }
    site.order = site.tmpl ? Math.min(site.tmpl.rangeStart, site.node.start) : site.node.start;
  }
  // Innermost first: a sink inside a callback, a loop body or an
  // interpolated expression is converted before the code around it.
  sites.sort((a, b) => (b.order - a.order) || (a.node.end - b.node.end));
  const writeSites = [];
  for (const site of sites) {
    let rep = null;
    const mark = fc.diagnostics.length;
    if (site.tmpl) rep = convertAccumulatorSite(fc, site, site.tmpl);
    if (!rep) rep = convertSinkSite(fc, site);
    if (rep) {
      rep.diags = fc.diagnostics.slice(mark);
      replacements.push(rep);
      siteReplacements.push(rep);
      fc.innerReps.push(rep);
    }
    if ((site.kind === 'write' || site.kind === 'writeln') && site.duringParsing) {
      writeSites.push({ site, rep, diags: fc.diagnostics.slice(mark) });
    }
  }
  // document.write calls that run during parsing share the parser's
  // insertion point. A call left as it is may leave an element open (or run
  // a script), and content built with DOM calls would then land in the wrong
  // place — so within one script either all of them are converted or none.
  if (writeSites.some(w => !w.rep) && writeSites.some(w => w.rep)) {
    for (const w of writeSites) {
      if (!w.rep) continue;
      for (const list of [replacements, siteReplacements, fc.innerReps]) {
        const at = list.indexOf(w.rep);
        if (at >= 0) list.splice(at, 1);
      }
      for (const d of w.diags) {
        const at = fc.diagnostics.indexOf(d);
        if (at >= 0) fc.diagnostics.splice(at, 1);
      }
      fc.diag('unconverted', 'write-mixed', w.site.node,
        (SINK_LABEL[w.site.kind]) + ' left unchanged: another document.write in this script cannot be converted, ' +
        'and converting only some of them would change where their output lands',
        { sink: SINK_LABEL[w.site.kind] });
    }
    fc.dropHelper('write');
  }

  // Recognised HTML sinks this converter has no model for.
  for (let li = 0; li < libHtmlNodes.length; li++) {
    const node = libHtmlNodes[li];
    if (inHelper(node.start)) continue;
    const lit = HtmlTemplates.isPureStringLiteral(node.arguments[0]);
    if (lit !== null && !/[<&]/.test(lit)) continue;
    const traced = callBySpan[node.start + ':' + node.end] || null;
    if (traced && traced.resolved && traced.resolved.isUserClosure && !traced.resolved.effect) {
      // Every resolved callee at this call site is an analyzed in-project user
      // closure (not an opaque external library like jQuery). Any real DOM sink
      // inside that closure is already converted at its sink site; non-DOM
      // methods (e.g. a parser's `this.tokenizer.html(src)`) are not HTML sinks.
      continue;
    }
    if (traced && traced.args && traced.args.length >= 1) {
      const arg0 = traced.args[0];
      const strs = V.concreteStrings(arg0);
      if (strs.complete && strs.values.length > 0 && strs.values.every(s => !/[<&]/.test(s))) {
        continue;
      }
      const vars = V.variants(arg0);
      if (vars.length > 0 && vars.every(vr =>
        vr && vr.kind === 'concrete' &&
        (vr.value === null || vr.value === undefined || typeof vr.value === 'number' || typeof vr.value === 'boolean'))) {
        continue;
      }
    }
    fc.diag('unconverted', 'library-html-call', node,
      '.html(…) call left unchanged: library HTML sink (the receiver is not a DOM node the converter can rewrite)',
      { sink: '.html()' });
  }
  for (let ci = 0; ci < computedHtmlAssigns.length; ci++) {
    const { node, name: m } = computedHtmlAssigns[ci];
    if (inHelper(node.start)) continue;
    fc.diag('unconverted', 'computed-property', node,
      m + ' written through a computed property access was left unchanged', { sink: m });
  }

  // Composition checks that had to wait for a helper twin to be complete.
  for (const chk of fc.deferredChecks) {
    const twin = chk.twin;
    let bad = twin.state !== 'done';
    if (!bad) {
      let alts = twin.skels;
      if (chk.loop) {
        const sep = chk.sepSkel || '';
        alts = alts.slice();
        for (const a of twin.skels) {
          alts.push(a + sep + a);
          for (const b of twin.skels) if (a !== b) alts.push(a + sep + b);
        }
      }
      bad = composeCheck(chk.K, chk.skel, chk.index, alts, chk.chain) !== null;
    }
    if (bad && !carry.blacklist.has(twin.fn)) {
      carry.blacklist.add(twin.fn);
      throw new ConversionRetry('deferred helper check failed');
    }
  }

  // --- Stage D: Resolve hierarchical EditTree bottom-up, then apply ---
  const applied = EditTree.applyEditTree(jsSource, replacements, {
    onSupersededByBlock: (inner) => removeRepDiagnostics(fc, inner),
    onPruned: (inner) => dropPrunedDiagnostics(fc, inner),
    getInserts: (topEdits) => twinInsertions(fc, topEdits),
    onInsertSwallowed: (ins) => {
      // The helper's declaration lies inside a rewritten range.
      for (const [fn] of fc.twins) {
        if (fn.end <= ins.start && ins.start - fn.end < 4096) carry.blacklist.add(fn);
      }
      throw new ConversionRetry('helper declaration was rewritten');
    },
  });

  // Ensure no tainted HTML sink (e.g. DOMParser.parseFromString,
  // Document.parseHTMLUnsafe, Object.assign(el, { innerHTML })) is silently
  // left untouched without an explicit `unconverted` diagnostic.
  const reportedUnhandled = new Set();
  for (const flow of fileTrace.taintFlows) {
    if (!flow || !flow.sink || !flow.sink.location) continue;
    if (flow.sink.kind !== 'html') continue;
    if (inHelper(flow.sink.location.pos)) continue;
    const span = { start: flow.sink.location.pos, end: flow.sink.location.endPos };
    const spanKey = span.start + ':' + span.end;
    if (reportedUnhandled.has(spanKey) || handledSinkSpans.has(spanKey)) continue;
    const coveredByEdit = applied.applied.some(e => e && e.start <= span.start && e.end >= span.end);
    if (coveredByEdit) continue;
    const alreadyDiag = fc.diagnostics.some(d => d && d.start === span.start && d.end === span.end);
    if (alreadyDiag) continue;
    reportedUnhandled.add(spanKey);
    const sinkLabel = flow.sink.prop || 'html';
    fc.diag('unconverted', 'unsupported-sink-syntax', span,
      'untrusted HTML reaches ' + sinkLabel + ' in a syntactic form the converter does not rewrite',
      { sink: sinkLabel });
  }

  // Runtime helpers go after the directive prologue so `"use strict"` stays
  // a directive.
  const used = fc.usedHelpers();
  const helperKinds = Object.keys(RUNTIME_HELPERS).filter(k => used[k]);
  let prologueEnd = 0;
  for (const st of fc.ast.body || []) {
    if (st.type === 'ExpressionStatement' && st.expression && st.expression.type === 'Literal' &&
        typeof st.expression.value === 'string') {
      prologueEnd = st.end;
      continue;
    }
    break;
  }
  fc.diagnostics.sort((a, b) => (a.start - b.start) || (a.end - b.end));
  if (applied.applied.length === 0 && applied.inserts.length === 0) {
    return { code: jsSource, diagnostics: fc.diagnostics };
  }

  let result = applied.code;

  if (helperKinds.length > 0) {
    const text = helperKinds.map(k => helperSource(k, used[k], options)).join('\n');
    if (prologueEnd > 0) {
      // Offsets before the prologue end are unchanged by the edits above.
      result = result.slice(0, prologueEnd) + '\n' + text + result.slice(prologueEnd);
    } else {
      result = text + '\n' + result;
    }
  }
  return { code: result, diagnostics: fc.diagnostics };
}

function removeRepDiagnostics(fc, rep) {
  if (!rep || !Array.isArray(rep.diags) || rep.diags.length === 0) return;
  for (const d of rep.diags) {
    const idx = fc.diagnostics.indexOf(d);
    if (idx >= 0) fc.diagnostics.splice(idx, 1);
  }
}

function dropPrunedDiagnostics(fc, rep) {
  const seen = new Set();
  const downgrade = (d) => {
    if (!d || seen.has(d)) return;
    seen.add(d);
    if (d.kind === 'converted' || d.kind === 'blocked' || d.kind === 'url-guarded' ||
        d.kind === 'css-guarded' || d.kind === 'sanitized-fallback') {
      d.kind = 'unconverted';
      d.code = 'nested-in-rewritten-code';
      d.message = (d.detail && d.detail.sink ? d.detail.sink : 'sink') +
        ' left unchanged: it sits inside another expression that was rewritten';
    }
  };
  if (rep && Array.isArray(rep.diags)) {
    for (const d of rep.diags) downgrade(d);
  }
  if (rep && rep.site) {
    for (let i = fc.diagnostics.length - 1; i >= 0; i--) {
      const d = fc.diagnostics[i];
      if (d.kind === 'converted' && d.code === 'html-sink' && d.start >= rep.start && d.end <= rep.end) {
        downgrade(d);
      }
    }
  }
}



module.exports = {
  convertJsFileDetailed,
  convertJsFile,
};

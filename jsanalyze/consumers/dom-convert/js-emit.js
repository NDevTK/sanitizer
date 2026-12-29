// dom-convert/js-emit.js — DOM fragment JS code emission, event-handler
// listener rewriting, sink/accumulator conversion, helper twin insertion,
// and static fragment `emitDomCalls`.
//
// Planning, markup scanning, and file context live in `./html-plan.js`.
// Strictly iterative, public `../../src/index.js` + sibling helpers only.

'use strict';

const { html, ast: AST } = require('../../src/index.js');
const HtmlTemplates = require('../html-templates.js');
const {
  SVG_NS,
  MATHML_NS,
  isUrlAttr,
  isActiveCodeUrlSink,
  isEventAttr,
  isDangerousStaticAttrUrl,
  RUNTIME_HELPERS,
} = require('./runtime-helpers.js');
const {
  exprNeedsParens,
  parenthesizeForSlot,
  applyEditsToSpan,
} = require('./edit-tree.js');
const applyReplacements = applyEditsToSpan;
const { parseStyleDecls } = require('./html-markup.js');
const {
  elementNsFor,
  childNsFor,
  createElementCall,
  setAttrCall,
  emitAdoptedStyleSheetCall,
  emitStyleSetAttrReplacement,
  RAW_TEXT_TAGS,
  phComment,
  checkedParse,
  ConversionRetry,
  sliceSynExpr,
  createFileContext,
  createTempAllocator,
  flattenHtmlExpr,
  partsAreStatic,
  partsLiteral,
  staticMayBeEmpty,
  buildTemplate,
  TABLE_PART_HOME,
  buildTemplateAssuming,
  composeCheck,
  expandSkeletons,
  ownReturnStatements,
} = require('./html-plan.js');

function createEmitter(fc, opts) {
  return {
    fc,
    lines: [],
    depth: 0,
    temp: opts.temp || createTempAllocator(fc),
    rootCtx: opts.rootCtx || null,
    siteNode: opts.siteNode || null,
    scopeNode: opts.scopeNode || opts.siteNode || null,
    fallbackReason: opts.fallbackReason || null,
    needNormalize: false,
    sanitized: false,
    sinkName: opts.sinkName || 'innerHTML',
    push(line) { this.lines.push('  '.repeat(this.depth) + line); },
  };
}

function htmlEscaperArgSource(fc, esc) {
  const raw = fc.text(esc.arg);
  if (esc.coercion === 'nullishEmpty') {
    const inner = exprNeedsParens(esc.arg) ? '(' + raw + ')' : raw;
    return '(' + inner + ' ?? "")';
  }
  if (esc.coercion === 'falsyEmpty') {
    const inner = exprNeedsParens(esc.arg) ? '(' + raw + ')' : raw;
    return '(' + inner + ' || "")';
  }
  return raw;
}

function partExprNeedsParens(part) {
  if (part.htmlEscaper) {
    if (part.htmlEscaper.coercion === 'nullishEmpty' || part.htmlEscaper.coercion === 'falsyEmpty') {
      return false;
    }
    return exprNeedsParens(part.htmlEscaper.arg);
  }
  return exprNeedsParens(part.node);
}

function partSource(E, part) {
  if (part.pre) {
    return part.htmlEscaper ? (E.fc.helper('attr') + '(' + part.pre + ')') : part.pre;
  }
  if (part.tempOf) return part.tempOf.tempName;
  if (part.htmlEscaper) return htmlEscaperArgSource(E.fc, part.htmlEscaper);
  return E.fc.text(part.node);
}

// JS expression for a string made of literal and dynamic pieces.
function mixedValueExpr(E, tpl, parts, wrap) {
  const bits = parts.map((p) => {
    if (p.lit !== undefined) return { lit: true, text: JSON.stringify(p.lit) };
    const part = tpl.dyn[p.dyn];
    let src = partSource(E, part);
    let joinCoerced = false;
    let addedParens = false;
    if (part.coerce === 'join' && !part.pre && !nonNullProven(part)) {
      const t = part.tempOf ? src : E.temp('__t');
      if (!part.tempOf) E.push('const ' + t + ' = ' + src + ';');
      src = '(' + t + ' == null ? "" : `${' + t + '}`)';
      joinCoerced = true;
    }
    if (wrap) src = wrap(part, src, joinCoerced);
    else if (joinCoerced) { /* already string-coerced and parenthesized */ }
    else if (part.hint === 'tostring' && parts.length > 1 && !part.pre) src = 'String(' + src + ')';
    else if (part.hint === 'string' && parts.length > 1) src = '`${' + src + '}`';
    else if (!part.tempOf && !part.pre && partExprNeedsParens(part)) { src = '(' + src + ')'; addedParens = true; }
    return { lit: false, text: src, part, joinCoerced, addedParens };
  });
  if (bits.length === 1) {
    if (!bits[0].lit && bits[0].addedParens) {
      return partSource(E, bits[0].part);
    }
    return bits[0].text;
  }
  const lead = (!bits[0].lit && !bits[1].lit) ? '"" + ' : '';
  return lead + bits.map(b => b.text).join(' + ');
}

function reportCoerced(E, tpl, parts, where) {
  for (const p of parts) {
    if (p.dyn === undefined) continue;
    const part = tpl.dyn[p.dyn];
    if (part.cls !== 'untrusted' || part.reported) continue;
    part.reported = true;
    E.fc.diag('text-coerced', where === 'attr' ? 'untrusted-attribute-value' : 'untrusted-text', part.node,
      where === 'attr'
        ? 'untrusted value is written with setAttribute (character references in it are not decoded)'
        : 'untrusted value is inserted as a text node instead of being parsed as markup',
      { sink: E.sinkName, expression: E.fc.text(part.node).slice(0, 120) });
  }
}

function evalForEffect(E, tpl, parts) {
  for (const p of parts) {
    if (p.dyn === undefined) continue;
    const part = tpl.dyn[p.dyn];
    if (part.tempOf) continue;
    if (!AST.isPureExpr(part.node)) E.push('void (' + E.fc.text(part.node) + ');');
  }
}

function condAttrHasEffects(attrs, dyn) {
  if (!attrs || !dyn || dyn.length === 0) return false;
  for (let i = 0; i < attrs.length; i++) {
    const parts = attrs[i].parts || [];
    for (let j = 0; j < parts.length; j++) {
      if (parts[j].dyn === undefined) continue;
      const part = dyn[parts[j].dyn];
      if (part && !part.tempOf && !AST.isPureExpr(part.node)) return true;
    }
  }
  return false;
}

function evalNodeTreeForEffect(E, tpl, node) {
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    if (!cur) continue;
    if (cur.t === 'text' || cur.t === 'comment') {
      evalForEffect(E, tpl, cur.parts || []);
    } else if (cur.t === 'el') {
      for (const a of cur.attrs || []) {
        if (a.condAttr) {
          const consEff = condAttrHasEffects(a.consAttrs, a.consDyn);
          const altEff = condAttrHasEffects(a.altAttrs, a.altDyn);
          if (consEff || altEff) {
            E.push('if (' + E.fc.text(a.test) + ') {');
            E.depth++;
            if (consEff) {
              const cTpl = { dyn: a.consDyn, K: tpl.K };
              for (const ca of a.consAttrs) evalForEffect(E, cTpl, ca.parts || []);
            }
            E.depth--;
            if (altEff) {
              E.push('} else {');
              E.depth++;
              const aTpl = { dyn: a.altDyn, K: tpl.K };
              for (const aa of a.altAttrs) evalForEffect(E, aTpl, aa.parts || []);
              E.depth--;
            }
            E.push('}');
          } else if (!AST.isPureExpr(a.test)) {
            E.push('void (' + E.fc.text(a.test) + ');');
          }
        } else if (a.dynAttrs) {
          evalForEffect(E, tpl, [{ dyn: a.index }]);
        } else {
          evalForEffect(E, tpl, a.parts || []);
        }
      }
      for (let i = (cur.kids || []).length - 1; i >= 0; i--) stack.push(cur.kids[i]);
    }
  }
}

function emitAttr(E, tpl, v, el, attr) {
  const fc = E.fc;
  if (attr.dynAttrs) {
    const part = tpl.dyn[attr.index];
    const A = fc.helper('attrs');
    E.sanitized = true;
    const src = partSource(E, part);
    if (!part.reported) {
      part.reported = true;
      fc.diag('sanitized-fallback', 'runtime-attribute-fragment', part.node,
        'standalone dynamic attribute fragment is parsed at run time without HTML parsing; ' +
        'only allowlisted attributes, URL schemes, and safe CSSOM properties are applied',
        { sink: E.sinkName, expression: fc.text(part.node).slice(0, 120) });
    }
    if (part.coerce === 'join' && !part.tempOf && !part.pre) {
      const t = E.temp('__t');
      E.push('const ' + t + ' = ' + src + ';');
      E.push('if (' + t + ' != null) ' + A + '(' + v + ', ' + t + ');');
      return;
    }
    let value = src;
    if (!part.tempOf && !part.pre && exprNeedsParens(part.node)) value = '(' + src + ')';
    E.push(A + '(' + v + ', ' + value + ');');
    return;
  }
  if (attr.condAttr) {
    const hasCons = attr.consAttrs.length > 0;
    const hasAlt = attr.altAttrs.length > 0;
    if (!hasCons && !hasAlt) {
      if (!AST.isPureExpr(attr.test)) E.push('void (' + fc.text(attr.test) + ');');
      return;
    }
    const consTpl = (attr.consDyn && attr.consDyn.length > 0) ? { dyn: attr.consDyn, K: tpl.K } : tpl;
    const altTpl = (attr.altDyn && attr.altDyn.length > 0) ? { dyn: attr.altDyn, K: tpl.K } : tpl;
    E.push('if (' + fc.text(attr.test) + ') {');
    E.depth++;
    for (const ca of attr.consAttrs) emitAttr(E, consTpl, v, el, ca);
    E.depth--;
    if (hasAlt) {
      E.push('} else {');
      E.depth++;
      for (const aa of attr.altAttrs) emitAttr(E, altTpl, v, el, aa);
      E.depth--;
    }
    E.push('}');
    return;
  }
  const ns = el.ns;
  const isStatic = attr.parts.every(p => p.lit !== undefined);
  if (attr.dropped) { evalForEffect(E, tpl, attr.parts); return; }
  const name = attr.name;
  const staticValue = isStatic ? attr.parts.map(p => p.lit).join('') : null;
  const where = E.siteNode || { start: 0, end: 0 };
  if (isEventAttr(name)) {
    E.sanitized = true;
    if (isStatic) {
      const lines = handlerListenerLines(fc, v, name, staticValue, E);
      if (lines) {
        for (const l of lines) E.push(l);
        fc.diag('converted', 'inline-handler', where,
          'inline ' + name + ' handler in an HTML string converted to addEventListener',
          { sink: E.sinkName, attribute: name });
        return;
      }
    } else {
      evalForEffect(E, tpl, attr.parts);
    }
    E.push('/* [blocked: unsafe attribute ' + JSON.stringify(name) + '] */');
    fc.diag('blocked', 'inline-handler', where,
      isStatic ? 'inline ' + name + ' handler could not be converted and was removed'
        : 'inline ' + name + ' handler built from dynamic text was removed',
      { sink: E.sinkName, attribute: name });
    return;
  }
  if (name === 'srcdoc') {
    E.sanitized = true;
    evalForEffect(E, tpl, attr.parts);
    E.push('/* [blocked: unsafe attribute "srcdoc"] */');
    fc.diag('blocked', 'srcdoc', where, 'srcdoc attribute removed (inline document)', { sink: E.sinkName });
    return;
  }
  if (isStatic) {
    if (isUrlAttr(name) && isDangerousStaticAttrUrl(name, staticValue)) {
      E.sanitized = true;
      E.push('/* [blocked: unsafe URL attribute ' + JSON.stringify(name) + '] */');
      fc.diag('blocked', 'script-url', where, name + ' attribute with a script-scheme URL removed',
        { sink: E.sinkName, attribute: name });
      return;
    }
    if (name === 'style') {
      E.sanitized = true;
      for (const d of parseStyleDecls(staticValue)) {
        E.push(v + '.style.setProperty(' + JSON.stringify(d.prop) +
          ', ' + JSON.stringify(d.value) + (d.important ? ', "important"' : '') + ');');
      }
      return;
    }
    E.push(setAttrCall(v, name, ns, JSON.stringify(staticValue)));
    return;
  }
  // Dynamic attribute value. Never let isPlainStatic override K.tainted on style or URL attributes.
  const taintSensitive = name === 'style' || isUrlAttr(name);
  const untrusted = (taintSensitive && !!(tpl.K && tpl.K.tainted)) ||
    attr.parts.some(p => p.dyn !== undefined && tpl.dyn[p.dyn].cls === 'untrusted');
  const wrap = (part, src, joinCoerced) => {
    if (part.cls === 'markup') return fc.helper('attr') + '(' + src + ')';
    if (joinCoerced || attr.parts.length === 1) return src;
    if (part.hint === 'string') return '`${' + src + '}`';
    return (!part.tempOf && !part.pre && partExprNeedsParens(part)) ? '(' + src + ')' : src;
  };
  const valueExpr = mixedValueExpr(E, tpl, attr.parts, wrap);
  if (name === 'style') {
    E.sanitized = true;
    if (untrusted) {
      evalForEffect(E, tpl, attr.parts);
      E.push('/* [blocked: untrusted style attribute] */');
      fc.diag('blocked', 'untrusted-style', where, 'style attribute built from untrusted data removed',
        { sink: E.sinkName });
    } else {
      E.push(fc.helper('style') + '(' + v + ', ' + valueExpr + ');');
    }
    return;
  }
  reportCoerced(E, tpl, attr.parts, 'attr');
  if (isUrlAttr(name)) {
    E.sanitized = true;
    const u = E.temp('__u');
    const activeCode = untrusted && isActiveCodeUrlSink(null, el.tag, name);
    const helper = activeCode ? fc.helper('origin') : (untrusted ? fc.helper('nav') : fc.helper('url'));
    E.push('const ' + u + ' = ' + helper + '(' + valueExpr + ');');
    E.push('if (' + u + ' !== undefined) ' + setAttrCall(v, name, ns, u));
    fc.diag('url-guarded', activeCode ? 'untrusted-active-url-attribute' : (untrusted ? 'untrusted-url-attribute' : 'dynamic-url-attribute'), where,
      activeCode
        ? 'untrusted ' + name + ' value on <' + el.tag + '> is only set when it is same-origin http: or https:'
        : (untrusted
          ? 'untrusted ' + name + ' value is only set when its scheme is http: or https:'
          : 'dynamic ' + name + ' value is not set when it is a javascript:/vbscript:/unsafe data: URL'),
      { sink: E.sinkName, attribute: name });
    return;
  }
  E.push(setAttrCall(v, name, ns, valueExpr));
}

function nonNullProven(part) {
  if (part && part.htmlEscaper &&
      (part.htmlEscaper.coercion === 'nullishEmpty' ||
       part.htmlEscaper.coercion === 'falsyEmpty' ||
       part.htmlEscaper.coercion === 'string')) {
    return true;
  }
  const sv = part.sv;
  if (!sv) return false;
  if (sv.values) return sv.values.every(x => x !== null && x !== undefined);
  return !!sv.type;
}

// Emit the statements that build `tpl` under `parentVar`. `isRoot` is true
// while `parentVar` is the detached fragment of the conversion site.
function emitTemplate(E, tpl, parentVar, isRoot, rootCtxOverride) {
  const fc = E.fc;
  const ctxFor = (parent, root) => (root ? (rootCtxOverride || E.rootCtx || 'null') : parent);
  const stack = [{ nodes: tpl.plan, i: 0, parent: parentVar, root: isRoot }];
  while (stack.length > 0) {
    const fr = stack[stack.length - 1];
    if (fr.i >= fr.nodes.length) { stack.pop(); continue; }
    const n = fr.nodes[fr.i++];
    const P = fr.parent;
    if (n.t === 'text') {
      const onlyDyn = n.parts.every(p => p.dyn !== undefined);
      reportCoerced(E, tpl, n.parts, 'text');
      if (n.parts.length === 1 && onlyDyn) {
        const part = tpl.dyn[n.parts[0].dyn];
        if (staticMayBeEmpty(part.sv) || part.cls === 'untrusted') E.needNormalize = true;
        if (part.coerce && part.coerce !== 'concat' && !nonNullProven(part)) {
          if (part.tempOf || part.pre) {
            const t = partSource(E, part);
            E.push(P + '.appendChild(document.createTextNode(' + t +
              (part.coerce === 'join' ? ' == null' : ' === null') + ' ? "" : ' + t + '));');
            continue;
          }
          const t = E.temp('__t');
          E.push('const ' + t + ' = ' + partSource(E, part) + ';');
          E.push(P + '.appendChild(document.createTextNode(' + t +
            (part.coerce === 'join' ? ' == null' : ' === null') + ' ? "" : ' + t + '));');
          continue;
        }
        E.push(P + '.appendChild(document.createTextNode(' + partSource(E, part) + '));');
        continue;
      }
      if (onlyDyn) E.needNormalize = true;
      E.push(P + '.appendChild(document.createTextNode(' + mixedValueExpr(E, tpl, n.parts) + '));');
      continue;
    }
    if (n.t === 'comment') {
      E.push(P + '.appendChild(document.createComment(' +
        (n.parts.length ? mixedValueExpr(E, tpl, n.parts) : '""') + '));');
      continue;
    }
    if (n.t === 'el') {
      const tagLower = String(n.tag || '').toLowerCase();
      if (n.raw === 'script' || tagLower === 'script') {
        E.sanitized = true;
        evalNodeTreeForEffect(E, tpl, n);
        E.push(P + '.appendChild(document.createComment("[inert script removed]"));');
        fc.diag('blocked', 'inert-script', E.siteNode || { start: 0, end: 0 },
          '<script> inside an HTML string is replaced by a comment node (it would not have run either)',
          { sink: E.sinkName });
        continue;
      }
      if (tagLower === 'base') {
        E.sanitized = true;
        evalNodeTreeForEffect(E, tpl, n);
        E.push(P + '.appendChild(document.createComment("[blocked: unsafe base]"));');
        fc.diag('blocked', 'unsafe-base', E.siteNode || { start: 0, end: 0 },
          '<base> inside an HTML string is replaced by a comment node',
          { sink: E.sinkName });
        continue;
      }
      if (tagLower === 'meta') {
        const heAttr = (n.attrs || []).find(a => !a.dropped && !a.condAttr && !a.dynAttrs && String(a.name || '').toLowerCase() === 'http-equiv');
        if (heAttr) {
          const heStatic = heAttr.parts.every(p => p.lit !== undefined);
          const heVal = heStatic ? heAttr.parts.map(p => p.lit).join('') : null;
          if (!heStatic || /^\s*refresh\s*$/i.test(heVal || '')) {
            E.sanitized = true;
            evalNodeTreeForEffect(E, tpl, n);
            E.push(P + '.appendChild(document.createComment("[blocked: unsafe meta]"));');
            fc.diag('blocked', 'unsafe-meta', E.siteNode || { start: 0, end: 0 },
              '<meta http-equiv="refresh"> inside an HTML string removed',
              { sink: E.sinkName });
            continue;
          }
        }
      }
      if (tagLower === 'animate' || tagLower === 'set' || tagLower === 'animatetransform') {
        const anAttr = (n.attrs || []).find(a => !a.dropped && !a.condAttr && !a.dynAttrs && String(a.name || '').toLowerCase() === 'attributename');
        if (anAttr) {
          const anStatic = anAttr.parts.every(p => p.lit !== undefined);
          const anVal = anStatic ? anAttr.parts.map(p => p.lit).join('') : null;
          if (!anStatic || /^\s*(?:xlink:)?href\s*$/i.test(anVal || '')) {
            E.sanitized = true;
            evalNodeTreeForEffect(E, tpl, n);
            E.push(P + '.appendChild(document.createComment("[blocked: unsafe animation]"));');
            fc.diag('blocked', 'unsafe-animation', E.siteNode || { start: 0, end: 0 },
              '<' + n.tag + '> targeting href inside an HTML string removed',
              { sink: E.sinkName });
            continue;
          }
        }
      }
      if (n.raw === 'style' || tagLower === 'style') {
        E.sanitized = true;
        const css = [];
        let hasNonTextKid = false;
        let hasUntrustedCss = false;
        for (const kid of n.kids) {
          if (kid.t !== 'text') { hasNonTextKid = true; continue; }
          for (const p of kid.parts) {
            if (p.lit !== undefined) {
              if (p.lit !== '') css.push(JSON.stringify(p.lit));
            } else {
              const dp = tpl.dyn[p.dyn];
              if (dp && (dp.cls === 'untrusted' || (tpl.K && tpl.K.tainted))) hasUntrustedCss = true;
              css.push('String(' + partSource(E, dp) + ')');
            }
          }
        }
        if (hasNonTextKid || hasUntrustedCss) {
          evalNodeTreeForEffect(E, tpl, n);
          E.push(P + '.appendChild(document.createComment("[blocked: unsafe style]"));');
          fc.diag('blocked', 'untrusted-style', E.siteNode || { start: 0, end: 0 },
            '<style> inside an HTML string with untrusted or unsafe content removed',
            { sink: E.sinkName });
          continue;
        }
        for (const a of n.attrs) {
          if (a.dynAttrs) evalForEffect(E, tpl, [{ dyn: a.index }]);
          else if (!a.condAttr) evalForEffect(E, tpl, a.parts);
        }
        if (css.length > 0) {
          E.push(emitAdoptedStyleSheetCall(css.join(' + '), rootCtxOverride || E.rootCtx || P, fc.fixed ? fc : null));
          fc.diag('converted', 'style-element', E.siteNode || { start: 0, end: 0 },
            '<style> inside an HTML string is applied through adoptedStyleSheets instead of a style element',
            { sink: E.sinkName });
        }
        continue;
      }
      const v = E.temp('__n');
      E.push('const ' + v + ' = ' + createElementCall(n.tag, n.tag, n.ns) + ';');
      for (const a of n.attrs) emitAttr(E, tpl, v, n, a);
      E.push(P + '.appendChild(' + v + ');');
      // A template element keeps its children in its content fragment.
      if (n.kids.length) {
        stack.push({ nodes: n.kids, i: 0, parent: (n.tag === 'template' && !n.ns) ? v + '.content' : v, root: false });
      }
      continue;
    }
    if (n.t === 'slot') {
      E.needNormalize = true;
      emitSlot(E, tpl, n.index, P, fr.root, ctxFor(P, fr.root));
    }
  }
}

function emitSlot(E, tpl, index, P, isRoot, ctxExpr) {
  const fc = E.fc;
  const part = tpl.dyn[index];
  const sub = tpl.subs[index];
  if (part.k === 'dyn') {
    const H = fc.helper('html');
    const src = partSource(E, part);
    if (!part.reported) {
      part.reported = true;
      const detail = { sink: E.sinkName, expression: fc.text(part.node).slice(0, 120) };
      if (E.fallbackReason) detail.reason = E.fallbackReason;
      fc.diag('sanitized-fallback', part.escaped ? 'runtime-fragment-escaped' : 'runtime-fragment', part.node,
        (part.escaped
          ? 'markup is parsed at run time with every untrusted piece HTML-escaped; '
          : 'value is not statically known: it is parsed at run time in the context of its parent element; ') +
        'only safe allowlisted elements, attributes, and URL schemes are kept',
        detail);
    }
    if (part.escaped) {
      E.push(P + '.appendChild(' + H + '(' + ctxExpr + ', ' + part.escaped + '));');
      return;
    }
    if (part.pre) {
      E.push(P + '.appendChild(' + H + '(' + ctxExpr + ', ' +
        (part.coerce === 'concat' ? '"" + ' : '') + part.pre + '));');
      return;
    }
    if (part.coerce === 'join' && !part.tempOf) {
      const t = E.temp('__t');
      E.push('const ' + t + ' = ' + src + ';');
      E.push('if (' + t + ' != null) ' + P + '.appendChild(' + H + '(' + ctxExpr + ', ' + t + '));');
      return;
    }
    let value = src;
    if (part.coerce === 'concat' || part.tempOf) {
      value = part.hint === 'string' ? '`${' + src + '}`'
        : '"" + ' + ((!part.tempOf && exprNeedsParens(part.node)) ? '(' + src + ')' : src);
    }
    E.push(P + '.appendChild(' + H + '(' + ctxExpr + ', ' + value + '));');
    return;
  }
  if (part.k === 'cond') {
    if (part.mode === '||-tpl') {
      const fSub = E.temp('__f');
      E.push('const ' + fSub + ' = document.createDocumentFragment();');
      emitTemplate(E, sub.cons, fSub, true, ctxExpr);
      E.push(fSub + '.normalize();');
      E.push('if (' + fSub + '.childNodes.length > 0) {');
      E.depth++;
      E.push(P + '.appendChild(' + fSub + ');');
      E.depth--;
      if (sub.alt.plan.length > 0) {
        E.push('} else {');
        E.depth++;
        emitTemplate(E, sub.alt, P, isRoot, isRoot ? ctxExpr : null);
        E.depth--;
      }
      E.push('}');
      return;
    }
    let test;
    if (part.mode === '?:') {
      test = fc.text(part.test);
    } else {
      part.tempName = E.temp('__t');
      E.push('const ' + part.tempName + ' = ' + fc.text(part.test) + ';');
      test = part.mode === '??' ? part.tempName + ' != null' : part.tempName;
    }
    const branch = (t) => {
      E.depth++;
      emitTemplate(E, t, P, isRoot, isRoot ? ctxExpr : null);
      E.depth--;
    };
    E.push('if (' + test + ') {');
    branch(sub.cons);
    if (sub.alt.plan.length > 0) {
      E.push('} else {');
      branch(sub.alt);
    }
    E.push('}');
    return;
  }
  if (part.k === 'call') {
    const call = part.node;
    E.push(P + '.appendChild(' + sub.twin.name + fc.slice(call.callee.end, call.end) + ');');
    return;
  }
  if (part.k === 'loop') {
    const arr = fc.text(part.array);
    const recv = part.isArrayFrom
      ? ('Array.from(' + arr + ')')
      : parenthesizeForSlot(part.array, arr, 'member');
    const body = sub.body;
    const sepTpl = sub.sepTpl || null;
    const sepFlag = sepTpl ? E.temp('__s') : null;
    if (sepFlag) E.push('let ' + sepFlag + ' = false;');
    const emitSepGuard = (targetE) => {
      if (!sepFlag) return;
      targetE.push('if (' + sepFlag + ') {');
      targetE.depth++;
      emitTemplate(targetE, sepTpl, P, isRoot, isRoot ? ctxExpr : null);
      targetE.depth--;
      targetE.push('} else { ' + sepFlag + ' = true; }');
    };
    if (part.helper) {
      if (part.isArrayFrom) {
        const v = E.temp('__v');
        const i = E.temp('__i');
        if (!sepFlag) {
          E.push(recv + '.forEach((' + v + ', ' + i + ') => { ' + P + '.appendChild(' + body.name + '(' + v + ', ' + i + ')); });');
        } else {
          E.push(recv + '.forEach((' + v + ', ' + i + ') => {');
          E.depth++;
          emitSepGuard(E);
          E.push(P + '.appendChild(' + body.name + '(' + v + ', ' + i + '));');
          E.depth--;
          E.push('});');
        }
      } else {
        const a = E.temp('__a');
        if (!sepFlag) {
          E.push(recv + '.forEach((...' + a + ') => { ' + P + '.appendChild(' + body.name + '(...' + a + ')); });');
        } else {
          E.push(recv + '.forEach((...' + a + ') => {');
          E.depth++;
          emitSepGuard(E);
          E.push(P + '.appendChild(' + body.name + '(...' + a + '));');
          E.depth--;
          E.push('});');
        }
      }
      return;
    }
    const cb = part.cb;
    const lines = functionWithBuiltReturns(E, cb, body, (inner, t) => {
      inner.rootCtx = ctxExpr;
      emitSepGuard(inner);
      emitTemplate(inner, t, P, isRoot, isRoot ? ctxExpr : null);
    }, null);
    const tail = part.thisArg ? ', ' + fc.text(part.thisArg) : '';
    E.push(recv + '.forEach(' + lines[0]);
    for (let i = 1; i < lines.length - 1; i++) E.lines.push(lines[i]);
    E.push(lines[lines.length - 1] + tail + ');');
  }
}

// Source of function `fn` with every returned template replaced by code that
// builds it. `build(E2, tpl)` emits the construction; `finish` (optional)
// returns the lines that end a rewritten return (default: `return;`).
// Returns the function's text as lines; the first line ends with `{`.
function functionWithBuiltReturns(E, fn, info, build, extraReps) {
  const fc = E.fc;
  const src = fc.src;
  const sub = (tpl, tail, scopeNode) => {
    const inner = createEmitter(fc, {
      temp: E.temp,
      rootCtx: E.rootCtx,
      siteNode: E.siteNode,
      scopeNode: scopeNode || fn.body || E.scopeNode || E.siteNode,
      sinkName: E.sinkName,
    });
    inner.depth = 1;
    build(inner, tpl);
    if (inner.needNormalize) E.needNormalize = true;
    if (inner.sanitized) E.sanitized = true;
    return inner.lines.concat(tail ? ['  ' + tail] : []);
  };
  const params = (fn.params || []).map(p => fc.slice(p.start, p.end)).join(', ');
  const arrow = fn.type === 'ArrowFunctionExpression';
  if (fn.body.type !== 'BlockStatement') {
    const head = (info.keepHead ? src.slice(fn.start, src.lastIndexOf('=>', fn.body.start) + 2) : '(' + params + ') =>') + ' {';
    return [head].concat(sub(info.exprTpl, info.exprTail || null, fn.body), ['}']);
  }
  const reps = [];
  const overlapsReturn = (r) => info.returns.some(ret => r.start < ret.node.end && r.end > ret.node.start);
  for (const r of (extraReps || []).concat(fc.innerReps)) {
    if (!overlapsReturn(r) && reps.indexOf(r) < 0) reps.push(r);
  }
  for (const r of info.returns) {
    const lines = sub(r.tpl, info.returnTail || 'return;', r.node);
    // The statement's own terminator goes with it (`if (c) return a; else …`).
    let end = r.node.end;
    let k = end;
    while (k < src.length && /\s/.test(src[k])) k++;
    if (src[k] === ';') end = k + 1;
    reps.push({ start: r.node.start, end, replacement: '{\n' + lines.join('\n') + '\n}' });
  }
  let head = src.slice(fn.start, fn.body.start + 1);
  if (info.renameTo && fn.id) {
    head = src.slice(fn.start, fn.id.start) + info.renameTo + src.slice(fn.id.end, fn.body.start + 1);
  } else if (!info.keepHead) {
    head = arrow ? '(' + params + ') => {' : 'function' + (fn.id ? ' ' + fn.id.name : '') + '(' + params + ') {';
  }
  // User code is kept verbatim (one entry, never re-indented).
  return [head, applyReplacements(src, fn.body.start + 1, fn.body.end - 1, reps), '}'];
}

// Apply non-overlapping replacements that lie inside [start, end).


// --- Inline event handlers inside HTML strings --------------------------------
//
// `"<button onclick=\"save()\">"` creates an element whose handler body runs
// with the element, its form owner and the document on the scope chain. The
// converted code may be strict (modules, classes), so `with` is unavailable:
// free identifiers of the handler body are resolved instead. Names that are
// never properties of an element, a form or a document stay plain global
// references; every other free name is looked up on the scope chain first
// through the injected scope helper and falls back to the global reference.

const HANDLER_GLOBAL_NAMES = new Set(('window self globalThis document console alert confirm prompt ' +
  'setTimeout clearTimeout setInterval clearInterval requestAnimationFrame cancelAnimationFrame ' +
  'queueMicrotask fetch JSON Math Date Array Object String Number Boolean RegExp Error TypeError ' +
  'Promise Symbol Map Set WeakMap WeakSet parseInt parseFloat isNaN isFinite encodeURIComponent ' +
  'decodeURIComponent encodeURI decodeURI undefined NaN Infinity localStorage sessionStorage ' +
  'navigator history screen performance XMLHttpRequest FormData URLSearchParams CustomEvent Event ' +
  'jQuery $ eval').split(' '));

function handlerListenerLines(fc, elVar, attrName, code, E) {
  const prefix = '(function(event){\n';
  const wrapped = prefix + code + '\n})';
  let ast;
  let hs;
  try {
    ast = HtmlTemplates.parseAst(wrapped, '<handler>.js', null);
    hs = AST.analyzeScopes(ast);
  } catch (_) {
    return null;
  }
  const st = ast.body && ast.body.length === 1 ? ast.body[0] : null;
  const fn = st && st.type === 'ExpressionStatement' ? st.expression : null;
  // The handler text must be exactly one function body.
  if (!fn || fn.type !== 'FunctionExpression' || fn.end < wrapped.length - 1) return null;
  if (hs.hasWith || hs.hasDirectEval) return null;
  const module = fc.ast && fc.ast.sourceType === 'module';
  const scopeAnchor = (E && (E.scopeNode || E.siteNode)) || null;
  const units = [];
  for (const [name, refs] of hs.unresolved) {
    if (name === 'arguments') continue;
    // The fallback reference is evaluated where the listener is created; it
    // must mean the global, as it does for an inline handler. Check shadowing
    // in the actual scope where the listener is emitted (including callback/loop params).
    const local = (scopeAnchor && fc.scopes) ? fc.scopes.lookupFrom(scopeAnchor, name) : null;
    if (local && (local.scope !== fc.scopes.rootScope || module)) return null;
    if (HANDLER_GLOBAL_NAMES.has(name)) continue;
    for (const ref of refs) {
      const p = ref.parent;
      if (p && p.type === 'UpdateExpression') units.push({ node: p, kind: 'update', name });
      else if (p && p.type === 'AssignmentExpression' && ref.key === 'left') units.push({ node: p, kind: 'assign', name });
      else if (p && p.type === 'UnaryExpression' && p.operator === 'typeof') units.push({ node: p, kind: 'typeof', name });
      else if (p && p.type === 'UnaryExpression' && p.operator === 'delete') return null;
      else if (ref.write) return null;
      else if (p && p.type === 'Property' && p.shorthand && p.value === ref.node) units.push({ node: p, kind: 'shorthand', name });
      else units.push({ node: ref.node, kind: 'read', name });
    }
  }
  let scopeVar = null;
  if (units.length > 0) {
    scopeVar = '__s';
    for (let i = 1; hs.allNames.has(scopeVar) || !fc.isFree(scopeVar); i++) scopeVar = '__s' + i;
  }
  units.sort((a, b) => (a.node.start - b.node.start) || (b.node.end - a.node.end));
  const render = (rootStart, rootEnd) => {
    let result = '';
    const stack = [{
      start: rootStart,
      end: rootEnd,
      ui: 0,
      cursor: rootStart,
      out: '',
      pending: null,
      deliver: (s) => { result = s; },
    }];
    while (stack.length > 0) {
      const fr = stack[stack.length - 1];
      if (fr.pending) {
        const { u, has, at, rhs } = fr.pending;
        fr.pending = null;
        const rhsWrapped = '(' + rhs + ')';
        fr.out += '(' + has + ' ? ' + at + ' ' + u.node.operator + ' ' + rhsWrapped + ' : ' +
          u.name + ' ' + u.node.operator + ' ' + rhsWrapped + ')';
        fr.cursor = u.node.end;
      }
      let paused = false;
      while (fr.ui < units.length) {
        const u = units[fr.ui++];
        if (u.node.start < fr.cursor || u.node.end > fr.end || u.node.start < fr.start) continue;
        fr.out += wrapped.slice(fr.cursor, u.node.start);
        const q = JSON.stringify(u.name);
        const has = scopeVar + '.has(' + q + ')';
        const at = scopeVar + '.at(' + q + ').' + u.name;
        if (u.kind === 'read') {
          fr.out += '(' + has + ' ? ' + scopeVar + '.get(' + q + ') : ' + u.name + ')';
          fr.cursor = u.node.end;
        } else if (u.kind === 'typeof') {
          fr.out += '(' + has + ' ? typeof ' + scopeVar + '.get(' + q + ') : typeof ' + u.name + ')';
          fr.cursor = u.node.end;
        } else if (u.kind === 'shorthand') {
          fr.out += u.name + ': (' + has + ' ? ' + scopeVar + '.get(' + q + ') : ' + u.name + ')';
          fr.cursor = u.node.end;
        } else if (u.kind === 'update') {
          const op = u.node.operator;
          fr.out += u.node.prefix
            ? '(' + has + ' ? ' + op + at + ' : ' + op + u.name + ')'
            : '(' + has + ' ? ' + at + op + ' : ' + u.name + op + ')';
          fr.cursor = u.node.end;
        } else {
          const pending = { u, has, at, rhs: '' };
          fr.pending = pending;
          stack.push({
            start: u.node.right.start,
            end: u.node.right.end,
            ui: fr.ui,
            cursor: u.node.right.start,
            out: '',
            pending: null,
            deliver: (s) => { pending.rhs = s; },
          });
          paused = true;
          break;
        }
      }
      if (!paused) {
        stack.pop();
        fr.deliver(fr.out + wrapped.slice(fr.cursor, fr.end));
      }
    }
    return result;
  };
  const body = render(prefix.length, prefix.length + code.length);
  const returnsValue = ownReturnStatements(fn).some(r => r.argument);
  const scopeDecl = scopeVar ? 'const ' + scopeVar + ' = ' + fc.helper('scope') + '(this); ' : '';
  const ev = JSON.stringify(attrName.slice(2));
  if (!returnsValue) {
    return [elVar + '.addEventListener(' + ev + ', function(event) { ' + scopeDecl + body + '\n});'];
  }
  return [
    elVar + '.addEventListener(' + ev + ', function(event) {',
    '  if ((function(event) { ' + scopeDecl + body + '\n  }).call(this, event) === false) event.preventDefault();',
    '});',
  ];
}

// --- Conversion sites -----------------------------------------------------------

function detectLineIndent(source, pos) {
  const nl = pos > 0 ? source.lastIndexOf('\n', pos - 1) : -1;
  const lineStart = nl < 0 ? 0 : nl + 1;
  let end = lineStart;
  while (end < source.length) {
    const ch = source.charCodeAt(end);
    if (ch === 32 || ch === 9) end++;
    else break;
  }
  return source.slice(lineStart, end);
}

function isSimpleRef(node) {
  let n = node;
  for (;;) {
    if (!n) return false;
    if (n.type === 'Identifier' || n.type === 'ThisExpression') return true;
    if (n.type === 'MemberExpression' && !n.computed && !n.optional) { n = n.object; continue; }
    return false;
  }
}

// Is the value of expression `node` observed by the surrounding code?
function isValueUsed(fc, node) {
  let cur = node;
  for (;;) {
    const l = fc.scopes.link(cur);
    const p = l && l.parent;
    if (!p) return true;
    if (p.type === 'ExpressionStatement') return false;
    if (p.type === 'SequenceExpression') {
      if (l.index < p.expressions.length - 1) return false;
      cur = p;
      continue;
    }
    if (p.type === 'UnaryExpression') return p.operator !== 'void';
    if (p.type === 'LogicalExpression' && l.key === 'right') { cur = p; continue; }
    if (p.type === 'ConditionalExpression' && l.key !== 'test') { cur = p; continue; }
    if (p.type === 'ForStatement') return !(l.key === 'init' || l.key === 'update');
    return true;
  }
}

// Tag / namespace of the element an expression evaluates to, when the source
// (or the project's pages) make it certain.
const SPECIAL_SELECTOR_TAG_RE = /^(?:script|style|base|object|embed)$/i;
function elementInfoOf(fc, rootNode) {
  let node = rootNode;
  for (let depth = 0; node && node.type === 'Identifier'; depth++) {
    if (depth > 6) return null;
    const b = fc.scopes.resolve(node);
    if (b && AST.isSingleAssignment(b) && b.initNode) {
      node = b.initNode;
      continue;
    }
    return null;
  }
  if (!node) return null;
  const isDocument = (n) => n && n.type === 'Identifier' && n.name === 'document' && fc.scopes.resolve(n) === null;
  if (node.type === 'MemberExpression' && isDocument(node.object)) {
    const m = AST.memberName(node);
    if (m === 'body') return { tag: 'body', ns: null };
    if (m === 'head') return { tag: 'head', ns: null };
    if (m === 'currentScript') return { tag: 'script', ns: null };
    return null;
  }
  if (node.type === 'MemberExpression' && node.computed && node.object) {
    // document.scripts[i]
    if (node.object.type === 'MemberExpression' && isDocument(node.object.object) &&
        AST.memberName(node.object) === 'scripts') {
      return { tag: 'script', ns: null };
    }
    // document.getElementsByTagName("script"|"style"|"base"|"object"|"embed")[i]
    if (node.object.type === 'CallExpression' && node.object.callee && node.object.callee.type === 'MemberExpression' &&
        isDocument(node.object.callee.object) && AST.memberName(node.object.callee) === 'getElementsByTagName') {
      const tagLit = node.object.arguments[0] ? HtmlTemplates.isPureStringLiteral(node.object.arguments[0]) : null;
      if (tagLit !== null && SPECIAL_SELECTOR_TAG_RE.test(tagLit.trim())) {
        return { tag: tagLit.trim().toLowerCase(), ns: null };
      }
    }
  }
  if (node.type === 'CallExpression' && node.callee && node.callee.type === 'MemberExpression' &&
      isDocument(node.callee.object)) {
    const m = AST.memberName(node.callee);
    const lit = (i) => (node.arguments[i] ? HtmlTemplates.isPureStringLiteral(node.arguments[i]) : null);
    if (m === 'createElement' && lit(0) !== null) return { tag: lit(0).toLowerCase(), ns: null };
    if (m === 'createElementNS' && lit(0) !== null && lit(1) !== null) {
      if (lit(0) === SVG_NS) return { tag: lit(1).toLowerCase(), ns: SVG_NS };
      if (lit(0) === MATHML_NS) return { tag: lit(1).toLowerCase(), ns: MATHML_NS };
      if (lit(0) === 'http://www.w3.org/1999/xhtml') return { tag: lit(1).toLowerCase(), ns: null };
      return null;
    }
    if (m === 'querySelector' && lit(0) !== null && SPECIAL_SELECTOR_TAG_RE.test(lit(0).trim())) {
      return { tag: lit(0).trim().toLowerCase(), ns: null };
    }
    const ids = fc.options.pageElements && fc.options.pageElements.ids;
    if (ids) {
      let id = null;
      if (m === 'getElementById') id = lit(0);
      else if (m === 'querySelector' && lit(0) !== null && /^#[A-Za-z_][\w-]*$/.test(lit(0))) id = lit(0).slice(1);
      if (id !== null && Object.prototype.hasOwnProperty.call(ids, id) && ids[id]) return ids[id];
    }
  }
  return null;
}

function isScriptReceiver(site, recvInfo) {
  if (site && (site.targetType === 'HTMLScriptElement' || site.targetType === 'SVGScriptElement')) return true;
  return !!(recvInfo && recvInfo.tag === 'script');
}

function isStyleReceiver(site, recvInfo) {
  if (site && (site.targetType === 'HTMLStyleElement' || site.targetType === 'SVGStyleElement')) return true;
  return !!(recvInfo && recvInfo.tag === 'style');
}

function chainForElement(info) {
  if (!info) return [];
  return [{ tag: info.tag, ns: info.ns ? childNsFor(info.tag, info.ns) : elementNsFor(info.tag, null) }];
}

function wrapStatementBlock(fc, lines, at) {
  const indent = detectLineIndent(fc.src, at);
  return '{\n' + lines.map(l => indent + '  ' + l).join('\n') + '\n' + indent + '}';
}

function wrapExpressionIife(fc, lines, at) {
  const indent = detectLineIndent(fc.src, at);
  return '(() => {\n' + lines.map(l => indent + '  ' + l).join('\n') + '\n' + indent + '})()';
}

const SINK_LABEL = {
  innerHTML: 'innerHTML', outerHTML: 'outerHTML', insertAdjacentHTML: 'insertAdjacentHTML',
  setHTMLUnsafe: 'setHTMLUnsafe', createContextualFragment: 'createContextualFragment',
  write: 'document.write', writeln: 'document.writeln',
};

// Statements that write the built fragment `F` into the document.
function commitLines(site, R, F, empty) {
  const k = site.kind;
  if (k === 'innerHTML' || k === 'setHTMLUnsafe') {
    const target = site.templateContent ? R + '.content' : R;
    if (site.op === '+=') return empty ? ['void ' + R + ';'] : [target + '.appendChild(' + F + ');'];
    return [target + '.replaceChildren(' + (empty ? '' : F) + ');'];
  }
  if (k === 'outerHTML') {
    return empty ? [R + '.remove();'] : ['if (' + R + '.parentNode) ' + R + '.parentNode.replaceChild(' + F + ', ' + R + ');'];
  }
  if (k === 'insertAdjacentHTML') {
    if (site.position === 'beforeend') return [R + '.appendChild(' + F + ');'];
    if (site.position === 'afterbegin') return [R + '.insertBefore(' + F + ', ' + R + '.firstChild);'];
    if (site.position === 'beforebegin') return [R + '.parentNode.insertBefore(' + F + ', ' + R + ');'];
    return [R + '.parentNode.insertBefore(' + F + ', ' + R + '.nextSibling);'];
  }
  return [];
}

// How often does the commit code mention the receiver?
function receiverUses(site) {
  const k = site.kind;
  if (k === 'innerHTML' || k === 'setHTMLUnsafe') return 1;
  if (k === 'outerHTML') return 3;
  if (k === 'insertAdjacentHTML' && site.position === 'beforeend') return 1;
  return 2;
}

function contextExprFor(site, R) {
  const k = site.kind;
  if (k === 'outerHTML') return R + '.parentNode';
  if (k === 'insertAdjacentHTML' && (site.position === 'beforebegin' || site.position === 'afterend')) {
    return R + '.parentNode';
  }
  if (k === 'createContextualFragment') return R + '.startContainer';
  if (k === 'write' || k === 'writeln') return '(document.currentScript && document.currentScript.parentNode)';
  return R;
}

// convertSinkSite — the one place where an HTML sink becomes DOM construction.
// Returns a replacement record or null (after reporting why).
function convertSinkSite(fc, site, state) {
  const sinkName = SINK_LABEL[site.kind] || site.kind;
  const node = site.node;
  const unconverted = (code, why, extra) => {
    fc.diag('unconverted', code, node, sinkName + ' left unchanged: ' + why,
      Object.assign({ sink: sinkName }, extra || {}));
    return null;
  };
  const isCallSink = site.kind !== 'innerHTML' && site.kind !== 'outerHTML';
  const isWrite = site.kind === 'write' || site.kind === 'writeln';
  const stmtLink = fc.scopes.link(node);
  const stmt = stmtLink && stmtLink.parent && stmtLink.parent.type === 'ExpressionStatement' ? stmtLink.parent : null;
  const valueUsed = stmt ? false : (isCallSink && site.kind !== 'createContextualFragment' ? false : isValueUsed(fc, node));
  const needsValue = site.kind === 'createContextualFragment' || (!isCallSink && valueUsed);

  const tainted = !!site.tainted;
  const recvInfo = site.recvNode ? elementInfoOf(fc, site.recvNode) : null;
  if (!isWrite && site.kind !== 'createContextualFragment') {
    if (isScriptReceiver(site, recvInfo)) {
      fc.diag('blocked', 'script-body', node, sinkName + ' on <script> element blocked', { sink: sinkName });
      return {
        start: node.start,
        end: node.end,
        replacement: '/* [blocked: unsafe script ' + sinkName + '] */ void 0',
        site: true,
        blocksAll: true,
      };
    }
    if (isStyleReceiver(site, recvInfo)) {
      if (tainted) {
        fc.diag('blocked', 'untrusted-style', node, 'untrusted ' + sinkName + ' on <style> element blocked', { sink: sinkName });
        return {
          start: node.start,
          end: node.end,
          replacement: '/* [blocked: untrusted style ' + sinkName + '] */ void 0',
          site: true,
          blocksAll: true,
        };
      }
      if (site.kind !== 'outerHTML' && site.op !== '+=' &&
          site.htmlNodes && site.htmlNodes.length === 1 && site.recvNode &&
          (site.kind !== 'insertAdjacentHTML' || site.position === 'afterbegin' || site.position === 'beforeend') &&
          !AST.usesFunctionContext(site.wholeExpr || node).await &&
          !AST.usesFunctionContext(site.wholeExpr || node).yield) {
        const valExpr = fc.text(site.htmlNodes[0]);
        const recvExpr = fc.text(site.recvNode);
        let rep;
        if (needsValue) {
          const v = fc.fixed('__v');
          const adopt = emitAdoptedStyleSheetCall('String(' + v + ')', recvExpr, fc);
          rep = '(()=>{var ' + v + '=' + valExpr + ';' + adopt + 'return ' + v + ';})()';
        } else {
          rep = emitAdoptedStyleSheetCall('String(' + valExpr + ')', recvExpr, fc).replace(/;$/, '');
        }
        fc.diag('converted', 'style-sheet', node,
          sinkName + ' on <style> element converted to adoptedStyleSheets',
          { sink: sinkName, how: 'adopted-stylesheet' });
        return {
          start: node.start,
          end: node.end,
          replacement: rep,
          site: true,
        };
      }
    }
  }

  if (site.kind === 'outerHTML' && site.op === '+=') {
    return unconverted('outerhtml-append', '`outerHTML +=` re-serialises the element itself');
  }
  if (site.kind === 'insertAdjacentHTML' && !site.position) {
    return unconverted('dynamic-position', 'the position argument is not one of the four literal positions');
  }
  if (isWrite && !site.duringParsing) {
    return unconverted('write-after-parsing',
      'the call is not at the top level of a classic script, so it may run after parsing, where ' +
      'document.write replaces the document');
  }
  if (!stmt) {
    const ctxUse = AST.usesFunctionContext(site.wholeExpr || node);
    if (ctxUse.await || ctxUse.yield) {
      return unconverted('await-in-expression',
        'the sink is used as an expression and contains await/yield, which cannot move into a helper function');
    }
  }

  let chain = [];
  if (site.kind === 'innerHTML' || site.kind === 'setHTMLUnsafe' ||
      (site.kind === 'insertAdjacentHTML' && (site.position === 'afterbegin' || site.position === 'beforeend'))) {
    chain = chainForElement(recvInfo);
    if (recvInfo && recvInfo.tag === 'template' && !recvInfo.ns) {
      site.templateContent = site.kind !== 'insertAdjacentHTML';
      chain = [{ tag: 'template', ns: null }];
    }
  }
  const mode = isCallSink ? 'arg' : 'value';
  const K = {
    chain, tainted, sub: false, coerce: mode,
    scripts: isWrite ? 'live' : (site.kind === 'createContextualFragment' ? 'strip' : 'inert'),
  };
  const temp = createTempAllocator(fc);
  const F = fc.fixed('__f');
  const recvSrc = site.recvNode ? fc.text(site.recvNode) : null;

  // The HTML value: one expression, or several arguments of document.write.
  const htmlNodes = site.htmlNodes;
  const flat = (structure) => {
    let parts = [];
    for (const hn of htmlNodes) {
      parts = parts.concat(flattenHtmlExpr(fc, hn, { mode, structure }));
    }
    if (site.kind === 'writeln') parts.push({ k: 'lit', value: '\n' });
    // Adjacent literals from separate arguments form one string.
    const merged = [];
    for (const p of parts) {
      const last = merged[merged.length - 1];
      if (p.k === 'lit' && last && last.k === 'lit') last.value += p.value;
      else merged.push(p.k === 'lit' ? { k: 'lit', value: p.value } : p);
    }
    return merged;
  };

  let parts = flat(!needsValue || site.kind === 'createContextualFragment');
  // Untrusted data cannot go through the run-time parser, so for a receiver
  // of unknown type the natural parent of the written table parts is assumed.
  let tpl = buildTemplateAssuming(fc, parts, K, tainted && !isWrite && site.kind !== 'createContextualFragment');
  if (!tpl.fail && tainted && parts.length === 1 && parts[0].k === 'dyn' && parts[0].cls === 'untrusted' &&
      !valueIsPlainData(site.value)) {
    // The whole value is one expression the converter cannot take apart,
    // yet it is markup assembled elsewhere with untrusted data inside:
    // showing it as text would destroy the markup, parsing it is unsafe.
    return unconverted('untrusted-markup-mix',
      'the value is markup assembled outside this statement and contains untrusted data');
  }
  let how = null;
  let hoist = false;
  let fallbackReason = null;
  let guardConcrete = null;

  const wholeValuePart = () => {
    if (htmlNodes.length !== 1) return null;
    return [{ k: 'dyn', node: htmlNodes[0], hint: 'default', coerce: isCallSink ? 'concat' : 'value', forceSlot: true }];
  };

  if (isWrite && !tpl.fail && tpl.scan && (tpl.scan.strayEnd || tpl.scan.open.length > 0)) {
    return unconverted('unbalanced-write',
      'the written markup opens or closes elements across calls, so it cannot be built as a self-contained fragment');
  }
  if (isWrite && !tpl.fail && tpl.dyn.some(p => p.k === 'dyn' && (p.form === 'slot' || p.form === 'dyn-attrs'))) {
    return unconverted('dynamic-write',
      'the written markup contains a value that is not statically known and may itself open or close elements');
  }
  if (tpl.fail) {
    fallbackReason = tpl.fail;
    const failCode = tpl.code;
    if (isWrite) return unconverted(failCode, tpl.fail);
    if (!tainted) {
      // Whole value parsed at run time in the receiver's context: exact for
      // trusted markup, whatever its shape.
      const wp = wholeValuePart();
      const t2 = wp ? buildTemplate(fc, wp, K) : null;
      if (!t2 || t2.fail) return unconverted(failCode, tpl.fail);
      parts = wp;
      tpl = t2;
      how = 'runtime-fragment';
    } else {
      // Untrusted pieces are escaped, then the whole string is parsed at run
      // time; pieces in positions where escaping is not enough stay put.
      const esc = escapedStringExpr(fc, parts);
      if (!esc) return unconverted(failCode, tpl.fail + ' (and the value contains untrusted data)');
      if (htmlNodes.length !== 1) return unconverted(failCode, tpl.fail);
      const wp = [{ k: 'dyn', node: htmlNodes[0], hint: 'default', coerce: 'concat', escaped: esc, forceSlot: true }];
      const t2 = buildTemplate(fc, wp, Object.assign({}, K, { tainted: false }));
      if (t2.fail) return unconverted(failCode, tpl.fail);
      if (needsValue) return unconverted(failCode, tpl.fail + ' (and the value contains untrusted data)');
      parts = wp;
      tpl = t2;
      how = 'runtime-fragment-escaped';
    }
  } else if (needsValue && site.kind !== 'createContextualFragment' && !partsAreStatic(parts)) {
    hoist = true;
  }

  // A sink whose whole value is one unknown string, but which the analysis
  // saw receive exactly one concrete string: build that string statically
  // and keep the run-time path for any other value.
  if (!how && stmt && !tainted && parts.length === 1 && parts[0].k === 'dyn' && parts[0].form === 'slot' &&
      typeof site.concrete === 'string') {
    const st = buildTemplate(fc, [{ k: 'lit', value: site.concrete }], K);
    if (!st.fail) guardConcrete = st;
  }
  if (!how) {
    const runtime = tpl.dyn.some(p => p.k === 'dyn' && (p.form === 'slot' || p.form === 'dyn-attrs'));
    how = partsAreStatic(parts) ? 'static-dom' : (runtime ? 'dom-with-runtime-fragments' : 'dom');
  }

  // Receiver: evaluated once, before the value, unless neither order nor
  // repetition can be observed.
  const pure = htmlNodes.every(hn => AST.isPureExpr(hn));
  let R = recvSrc;
  const lines = [];
  if (recvSrc !== null) {
    const simple = isSimpleRef(site.recvNode);
    const uses = receiverUses(site) + (tplUsesRootContext(tpl) || guardConcrete ? 1 : 0);
    const rb = site.recvNode.type === 'Identifier' ? fc.scopes.resolve(site.recvNode) : null;
    const fixedBinding = !!rb && !rb.dynamic && (rb.kind === 'const' || (rb.writes === 0 && rb.declCount === 1 && !rb.loopStmt));
    const keep = (pure && (simple || uses === 1)) || site.recvNode.type === 'ThisExpression' || fixedBinding;
    if (!keep) {
      R = fc.fixed('__r');
      lines.push('const ' + R + ' = ' + recvSrc + ';');
    }
  }
  const E = createEmitter(fc, { temp, rootCtx: contextExprFor(site, R), siteNode: node, sinkName, fallbackReason });

  let valueExpr = null;
  if (hoist) {
    const bits = [];
    for (const p of parts) {
      if (p.k === 'lit') { bits.push(JSON.stringify(p.value)); continue; }
      const t = temp('__v');
      const src = fc.text(p.node);
      if (parts.length === 1) {
        lines.push('const ' + t + ' = ' + src + ';');
        const s = temp('__v');
        if (p.coerce === 'join') {
          lines.push('const ' + s + ' = ' + t + ' == null ? "" : `${' + t + '}`;');
          valueExpr = s;
        } else {
          valueExpr = t;
          lines.push('const ' + s + ' = ' + t + ' === null ? "" : String(' + t + ');');
        }
        p.pre = s;
      } else if (p.coerce === 'join') {
        const raw = temp('__v');
        lines.push('const ' + raw + ' = ' + src + ';');
        lines.push('const ' + t + ' = ' + raw + ' == null ? "" : `${' + raw + '}`;');
        p.pre = t;
        bits.push(t);
      } else {
        lines.push('const ' + t + ' = ' + (p.hint === 'string' ? '`${' + src + '}`' : '"" + (' + src + ')') + ';');
        p.pre = t;
        bits.push(t);
      }
    }
    if (valueExpr === null) valueExpr = bits.join(' + ');
  } else if (needsValue && site.kind !== 'createContextualFragment') {
    valueExpr = how === 'static-dom'
      ? (exprNeedsParens(htmlNodes[0]) ? '(' + fc.text(htmlNodes[0]) + ')' : fc.text(htmlNodes[0]))
      : null;
    if (valueExpr === null) {
      // Run-time fallback of the whole value: evaluate once, reuse.
      const t = temp('__v');
      lines.push('const ' + t + ' = ' + fc.text(htmlNodes[0]) + ';');
      tpl.dyn[0].pre = t;
      tpl.dyn[0].preRaw = true;
      valueExpr = t;
    }
  }

  const empty = !!tpl.empty && !guardConcrete;
  if (!empty) {
    lines.push('const ' + F + ' = document.createDocumentFragment();');
    if (guardConcrete) {
      const t = temp('__v');
      lines.push('const ' + t + ' = ' + fc.text(htmlNodes[0]) + ';');
      tpl.dyn[0].pre = t;
      tpl.dyn[0].preRaw = true;
      E.push('if (' + t + ' === ' + JSON.stringify(site.concrete) + ') {');
      E.depth++;
      emitTemplate(E, guardConcrete, F, true);
      E.depth--;
      E.push('} else {');
      E.depth++;
      emitTemplate(E, tpl, F, true);
      E.depth--;
      E.push('}');
    } else {
      emitTemplate(E, tpl, F, true);
    }
    for (const l of E.lines) lines.push(l);
    if (E.needNormalize) lines.push(F + '.normalize();');
  }

  if (tpl.wrapTbody && !empty) {
    const w = temp('__w');
    lines.push('const ' + w + ' = document.createElement("tbody");');
    lines.push(w + '.appendChild(' + F + ');');
    lines.push(F + '.appendChild(' + w + ');');
  }
  if (tpl.assumed) {
    const ctxEl = contextExprFor(site, R);
    if (tpl.assumed === 'tbody' && !empty) {
      // Rows written into a <table> get the tbody the parser would imply.
      const w = temp('__w');
      lines.push('if (' + ctxEl + '.localName === "table") { const ' + w + ' = document.createElement("tbody"); ' +
        w + '.appendChild(' + F + '); ' + F + '.appendChild(' + w + '); }');
    }
    fc.diag('converted', 'assumed-context', node,
      sinkName + ': the element type of the receiver is unknown; the markup starts with a table part, so the receiver is ' +
      'assumed to be a <' + tpl.assumed + '> (the parser would drop these tags inside any other element)',
      { sink: sinkName, assumedContext: tpl.assumed });
  }
  if (isWrite) {
    const W = fc.helper('write');
    const lit = (partsAreStatic(parts) && !E.sanitized) ? ', ' + JSON.stringify(partsLiteral(parts)) : '';
    if (empty) lines.push('void 0;');
    else lines.push(W + '(' + F + lit + ');');
  } else if (site.kind === 'createContextualFragment') {
    if (empty) lines.push('const ' + F + ' = document.createDocumentFragment();');
  } else {
    for (const l of commitLines(site, R, F, empty)) lines.push(l);
  }

  const detail = { sink: sinkName, how };
  if (fallbackReason) detail.reason = fallbackReason;
  fc.diag('converted', 'html-sink', node, sinkName + ' converted to DOM construction (' + how + ')', detail);

  if (stmt) {
    return { start: stmt.start, end: stmt.end, replacement: wrapStatementBlock(fc, lines, stmt.start), site: true };
  }
  if (site.kind === 'createContextualFragment') lines.push('return ' + F + ';');
  else if (valueExpr !== null) lines.push('return ' + valueExpr + ';');
  return { start: node.start, end: node.end, replacement: wrapExpressionIife(fc, lines, node.start), site: true };
}

// Does emitting `tpl` mention the site's context element (run-time parsing
// at the top level, or a <style> that needs the receiver's root)?
function tplUsesRootContext(tpl) {
  if (tpl.plan.some(n => n.t === 'slot')) return true;
  const stack = [tpl.plan];
  while (stack.length > 0) {
    for (const n of stack.pop()) {
      if (n.t !== 'el') continue;
      if (n.raw === 'style' || String(n.tag || '').toLowerCase() === 'style') return true;
      stack.push(n.kids);
    }
  }
  for (const sub of tpl.subs || []) {
    if (!sub) continue;
    const inner = sub.cons ? [sub.cons, sub.alt] : ((sub.body && !sub.body.name && sub.body.templates) || []);
    if (inner.some(tplUsesRootContext)) return true;
  }
  return false;
}

// Is the analysis value of a sink known to be data derived from a source
// (as opposed to a string assembled from tags and data)? Requires the
// engine's symbolic form of the value: without it the structure is unknown.
function valueIsPlainData(v) {
  if (!v || typeof v !== 'object') return false;
  const sp = v.strPattern;
  if (sp) {
    if ((sp.prefix && sp.prefix.indexOf('<') >= 0) || (sp.suffix && sp.suffix.indexOf('<') >= 0)) return false;
    if (Array.isArray(sp.contains) && sp.contains.some(c => String(c).indexOf('<') >= 0)) return false;
  }
  if (!v.formula || !v.formula.ast) return false;
  const stack = [v.formula.ast];
  let budget = 5000;
  let symbols = 0;
  while (stack.length > 0 && budget-- > 0) {
    const n = stack.pop();
    if (!n || typeof n !== 'object') continue;
    if (typeof n.lit === 'string' && n.lit.indexOf('<') >= 0) return false;
    if (n.sym) symbols++;
    if (Array.isArray(n.args)) for (const a of n.args) stack.push(a);
  }
  return symbols > 0 && budget > 0;
}

// String expression equal to the original HTML value with every untrusted
// piece HTML-escaped, or null when a piece sits where escaping cannot keep it
// inert (tag/attribute names, unquoted attribute values, raw text, URL/event/style/srcdoc attrs,
// or unknown/unanalysed branch positions).
function escapedStringExpr(fc, rootParts) {
  let finalResult = null;
  const stack = [{
    kind: 'list',
    parts: rootParts,
    idx: 0,
    out: [],
    deliver: (v) => { finalResult = v; },
  }];
  while (stack.length > 0) {
    const fr = stack[stack.length - 1];
    if (fr.kind === 'cond_finish') {
      stack.pop();
      if (!fr.a || !fr.b) return null;
      if (fr.mode === '?:') {
        fr.deliver('(' + fc.text(fr.test) + ' ? ' + fr.a + ' : ' + fr.b + ')');
      } else if (fr.mode === '||-tpl') {
        fr.deliver('((__t) => __t ? __t : (' + fr.b + '))(' + fr.a + ')');
      } else if (fr.mode === '&&') {
        fr.deliver('((__t) => __t ? (' + fr.a + ') : ' + fr.b + ')(' + fc.text(fr.test) + ')');
      } else if (fr.mode === '||') {
        fr.deliver('((__t) => __t ? ' + fr.a + ' : (' + fr.b + '))(' + fc.text(fr.test) + ')');
      } else if (fr.mode === '??') {
        fr.deliver('((__t) => __t != null ? ' + fr.a + ' : (' + fr.b + '))(' + fc.text(fr.test) + ')');
      } else {
        return null;
      }
      continue;
    }
    if (fr.idx >= fr.parts.length) {
      stack.pop();
      fr.deliver(fr.out.length ? '"" + ' + fr.out.join(' + ') : '""');
      continue;
    }
    const p = fr.parts[fr.idx++];
    if (p.k === 'lit') { fr.out.push(JSON.stringify(p.value)); continue; }
    if (p.k === 'dyn') {
      const w = p.where;
      if (!w || !(w.w === 'data' || (w.w === 'attr' && w.quoted != null))) return null;
      if (w.w === 'attr' && (isEventAttr(w.name) || w.name === 'srcdoc' || w.name === 'style' || isUrlAttr(w.name))) {
        return null;
      }
      const src = p.tempOf ? '(__t)' : '(' + fc.text(p.node) + ')';
      const sv = HtmlTemplates.staticValue(p.node, fc.staticEnv);
      if (p.coerce === 'join' && !nonNullProven(p)) {
        const inner = HtmlTemplates.isPlainStatic(sv) ? '__v' : (fc.helper('esc') + '(__v)');
        fr.out.push('((__v) => __v == null ? "" : ' + inner + ')' + src);
        continue;
      }
      if (p.falsy || HtmlTemplates.isPlainStatic(sv)) { fr.out.push(src); continue; }
      fr.out.push(fc.helper('esc') + src);
      continue;
    }
    if (p.k === 'cond' && (p.mode === '?:' || p.mode === '&&' || p.mode === '||' || p.mode === '??' || p.mode === '||-tpl')) {
      const finishFrame = {
        kind: 'cond_finish',
        mode: p.mode,
        test: p.test,
        a: null,
        b: null,
        deliver: (s) => { fr.out.push(s); },
      };
      stack.push(finishFrame);
      stack.push({
        kind: 'list',
        parts: p.alt,
        idx: 0,
        out: [],
        deliver: (s) => { finishFrame.b = s; },
      });
      stack.push({
        kind: 'list',
        parts: p.cons,
        idx: 0,
        out: [],
        deliver: (s) => { finishFrame.a = s; },
      });
      continue;
    }
    return null;
  }
  return finalResult;
}

// --- String accumulators -----------------------------------------------------
//
// `var h = "<ul>"; for (…) { h += "<li>" + x + "</li>"; } h += "</ul>";
// el.innerHTML = h;` and its if/else, switch, forEach, reduce and array-push
// relatives are recognised by html-templates.js as multi-statement templates.
// They are rebuilt in place: the accumulator disappears, every append builds
// nodes into a detached fragment, and the sink statement commits it.

function staticElementPlan(outer, parentNs) {
  const ns = elementNsFor(outer.tag, parentNs);
  const attrs = [];
  const seen = new Set();
  for (const a of outer.attrList || []) {
    if (seen.has(a.name)) continue;
    seen.add(a.name);
    attrs.push({ name: a.name, quoted: a.quoted, parts: a.value === '' ? [] : [{ lit: a.value }] });
  }
  return { t: 'el', tag: outer.tag, ns, attrs, kids: [], raw: null };
}

function rawLines(E, text) {
  const t = String(text || '').trim();
  if (t) E.lines.push('  '.repeat(E.depth) + t);
}

// Prove that pieces appended one after another under `chain` compose.
function appendsCompose(fc, tpls, chain, anyContext) {
  let alts = [];
  for (const t of tpls) {
    const ex = expandSkeletons(t);
    if (!ex) return false;
    alts = alts.concat(ex);
  }
  alts = Array.from(new Set(alts));
  const combos = alts.slice();
  for (const a of alts) {
    combos.push(a + a);
    for (const b of alts) if (a !== b) combos.push(a + b);
    if (combos.length > 64) return false;
  }
  return composeCheck({ chain, anyContext }, phComment(0), 0, combos, chain) === null;
}

function emitAccumOuter(E, outer, target, ctx) {
  if (!outer) return { parent: target, chain: ctx.chain, isRoot: ctx.isRoot };
  const tagLower = String(outer.tag || '').toLowerCase();
  if (tagLower === 'script' || tagLower === 'style' || tagLower === 'base' || RAW_TEXT_TAGS.has(tagLower)) return null;
  if (tagLower === 'meta') {
    const he = (outer.attrList || []).find(a => a && String(a.name || '').toLowerCase() === 'http-equiv');
    if (he && /^\s*refresh\s*$/i.test(he.value || '')) return null;
  }
  if (tagLower === 'animate' || tagLower === 'set' || tagLower === 'animatetransform') {
    const an = (outer.attrList || []).find(a => a && String(a.name || '').toLowerCase() === 'attributename');
    if (an && /^\s*(?:xlink:)?href\s*$/i.test(an.value || '')) return null;
  }
  const rootNs = ctx.chain.length ? (ctx.chain[ctx.chain.length - 1].ns || null) : null;
  const probe = checkedParse('<' + outer.tag + '></' + outer.tag + '>', ctx.chain);
  if (probe.hazard) {
    const home = probe.scan && probe.scan.needsContext ? TABLE_PART_HOME[probe.scan.needsContext] : null;
    if (!home || !ctx.tainted || ctx.chain.length > 0 || !ctx.isRoot) return null;
    ctx.assumed = home;
    ctx.chain = [{ tag: home, ns: null }];
    if (checkedParse('<' + outer.tag + '></' + outer.tag + '>', ctx.chain).hazard) return null;
  }
  const el = staticElementPlan(outer, rootNs);
  const v = E.temp('__p');
  E.push('const ' + v + ' = ' + createElementCall(el.tag, el.tag, el.ns) + ';');
  for (const a of el.attrs) emitAttr(E, { dyn: [] }, v, el, a);
  E.push(target + '.appendChild(' + v + ');');
  const isHtmlTemplate = el.tag === 'template' && !el.ns;
  return {
    parent: isHtmlTemplate ? (v + '.content') : v,
    chain: ctx.chain.concat([{ tag: el.tag, ns: childNsFor(el.tag, el.ns, el.attrs) }]),
    isRoot: false,
  };
}

function emitAccumLoop(E, tmpl, target, ctx) {
  const fc = E.fc;
  const o = emitAccumOuter(E, tmpl.outer, target, ctx);
  if (!o) return false;
  if (tmpl.betweenRange) rawLines(E, fc.slice(tmpl.betweenRange.start, tmpl.betweenRange.end));
  const K = { chain: o.chain, tainted: ctx.tainted, sub: true, coerce: 'concat', scripts: ctx.scripts };
  const sites = (tmpl.accumSites || []).slice().sort((a, b) => a.start - b.start);
  const tpls = [];
  for (const site of sites) {
    if (!site.exprNode) return false;
    const tpl = buildTemplateAssuming(fc, flattenHtmlExpr(fc, site.exprNode, { mode: 'concat' }), K,
      ctx.tainted && o.isRoot && !ctx.assumed);
    if (tpl.fail) return false;
    if (tpl.wrapTbody) {
      ctx.wrapTbody = true;
      K.chain = o.chain = ctx.chain = K.chain.concat([{ tag: 'tbody', ns: null }]);
    }
    if (tpl.assumed) {
      ctx.assumed = tpl.assumed;
      K.chain = o.chain = ctx.chain = [{ tag: tpl.assumed, ns: null }];
    }
    tpls.push(tpl);
  }
  if (!appendsCompose(fc, tpls, o.chain, false)) return false;
  const reps = [];
  sites.forEach((site, i) => {
    const inner = createEmitter(fc, {
      temp: E.temp,
      rootCtx: E.rootCtx,
      siteNode: E.siteNode,
      scopeNode: site.exprNode || E.scopeNode || E.siteNode,
      sinkName: E.sinkName,
    });
    emitTemplate(inner, tpls[i], o.parent, o.isRoot);
    if (inner.needNormalize) E.needNormalize = true;
    if (inner.sanitized) E.sanitized = true;
    const ind = detectLineIndent(fc.src, site.start);
    reps.push({
      start: site.start,
      end: site.end,
      replacement: '{\n' + inner.lines.map(l => ind + '  ' + l).join('\n') + '\n' + ind + '}',
    });
  });
  const sh = tmpl.loopShape;
  E.lines.push('  '.repeat(E.depth) + applyReplacements(fc.src, sh.loopStart, sh.loopEnd, reps.concat(fc.innerReps)));
  return true;
}

function emitAccumMapLoop(E, tmpl, target, ctx) {
  const fc = E.fc;
  const cb = tmpl.cbNode;
  if (!cb || !tmpl.bodyExprNode) return false;
  const o = emitAccumOuter(E, tmpl.outer, target, ctx);
  if (!o) return false;
  if (tmpl.betweenRange) rawLines(E, fc.slice(tmpl.betweenRange.start, tmpl.betweenRange.end));
  let parts = flattenHtmlExpr(fc, tmpl.bodyExprNode, { mode: 'concat' });
  if (tmpl.accName) {
    // reduce: `acc + <piece>` — the accumulator itself is the fragment.
    const first = parts[0];
    if (!first || first.k !== 'dyn' || first.node.type !== 'Identifier' || first.node.name !== tmpl.accName) return false;
    parts = parts.slice(1);
    if (parts.some(p => p.node && HtmlTemplates.referencesIdentifier(p.node, tmpl.accName))) return false;
  }
  const K = { chain: o.chain, tainted: ctx.tainted, sub: true, coerce: 'concat', scripts: ctx.scripts };
  const tpl = buildTemplateAssuming(fc, parts, K, ctx.tainted && o.isRoot && !ctx.assumed);
  if (tpl.fail) return false;
  if (tpl.wrapTbody) {
    ctx.wrapTbody = true;
    o.chain = ctx.chain = K.chain.concat([{ tag: 'tbody', ns: null }]);
  }
  if (tpl.assumed) {
    ctx.assumed = tpl.assumed;
    o.chain = ctx.chain = [{ tag: tpl.assumed, ns: null }];
  }
  if (!appendsCompose(fc, [tpl], o.chain, false)) return false;
  const rawArraySrc = sliceSynExpr(fc, tmpl.arrayExpr);
  const arraySrc = (!tmpl.arrayExpr.isSeq && tmpl.arrayExpr.node)
    ? parenthesizeForSlot(tmpl.arrayExpr.node, rawArraySrc, 'member')
    : rawArraySrc;
  const paramList = (tmpl.params || []).map(p => fc.slice(p.start, p.end)).join(', ');
  E.push(arraySrc + '.forEach(' + (tmpl.isArrow ? '(' + paramList + ') => {' : 'function(' + paramList + ') {'));
  E.depth++;
  if (tmpl.prefixRange) rawLines(E, fc.slice(tmpl.prefixRange.start, tmpl.prefixRange.end));
  const prevScope = E.scopeNode;
  E.scopeNode = tmpl.bodyExprNode;
  emitTemplate(E, tpl, o.parent, o.isRoot);
  E.scopeNode = prevScope;
  E.depth--;
  E.push('}' + (tmpl.thisArgExpr ? ', ' + sliceSynExpr(fc, tmpl.thisArgExpr) : '') + ');');
  E.needNormalize = true;
  return true;
}

// One arm of a branch / switch template: the whole value of the sink.
function emitAccumArm(E, rootT, target, ctx) {
  const fc = E.fc;
  const stack = [{ kind: 'arm', t: rootT }];
  while (stack.length > 0) {
    const fr = stack.pop();
    if (fr.kind === 'else') {
      E.depth--;
      E.push('} else {');
      E.depth++;
      continue;
    }
    if (fr.kind === 'close') {
      E.depth--;
      E.push('}');
      E.needNormalize = E.needNormalize || false;
      continue;
    }
    const t = fr.t;
    if (!t) return false;
    const K = { chain: ctx.chain, tainted: ctx.tainted, sub: false, coerce: 'value', scripts: ctx.scripts };
    if (t.kind === 'concrete' || t.kind === 'child') {
      if (t.kind === 'child' && !t.exprNode) return false;
      const parts = t.kind === 'concrete'
        ? (t.html === '' ? [] : [{ k: 'lit', value: t.html }])
        : flattenHtmlExpr(fc, t.exprNode, { mode: 'value' });
      const tpl = buildTemplateAssuming(fc, parts, K, ctx.tainted && ctx.isRoot && !ctx.assumed);
      if (tpl.fail) return false;
      if (tpl.wrapTbody) {
        ctx.wrapTbody = true;
        ctx.chain = K.chain.concat([{ tag: 'tbody', ns: null }]);
      }
      if (tpl.assumed) {
        ctx.assumed = tpl.assumed;
        ctx.chain = [{ tag: tpl.assumed, ns: null }];
      }
      const prevScope = E.scopeNode;
      if (t.kind === 'child' && t.exprNode) E.scopeNode = t.exprNode;
      emitTemplate(E, tpl, target, ctx.isRoot);
      E.scopeNode = prevScope;
      continue;
    }
    if (t.kind === 'branch') {
      const emptyAlt = t.alternate && t.alternate.kind === 'concrete' && t.alternate.html === '';
      E.push('if (' + fc.slice(t.testExpr.start, t.testExpr.end) + ') {');
      E.depth++;
      stack.push({ kind: 'close' });
      if (!emptyAlt) {
        stack.push({ kind: 'arm', t: t.alternate });
        stack.push({ kind: 'else' });
      }
      stack.push({ kind: 'arm', t: t.consequent });
      continue;
    }
    if (t.kind === 'block-loop') {
      if (t.beforeRange) rawLines(E, fc.slice(t.beforeRange.start, t.beforeRange.end));
      if (!emitAccumLoop(E, t, target, ctx)) return false;
      if (t.afterRange) rawLines(E, fc.slice(t.afterRange.start, t.afterRange.end));
      continue;
    }
    return false;
  }
  return true;
}

function emitAccumTemplate(E, tmpl, target, ctx) {
  const fc = E.fc;
  if (tmpl.kind === 'loop') return emitAccumLoop(E, tmpl, target, ctx);
  if (tmpl.kind === 'map-loop') return emitAccumMapLoop(E, tmpl, target, ctx);
  if (tmpl.kind === 'branch') return emitAccumArm(E, tmpl, target, ctx);
  if (tmpl.kind === 'child') {
    if (!tmpl.exprNode) return false;
    const probe = flattenHtmlExpr(fc, tmpl.exprNode, { mode: 'value' });
    if (probe.length === 0 || (probe.length === 1 && probe[0].k === 'dyn')) return false;
    return emitAccumArm(E, tmpl, target, ctx);
  }
  if (tmpl.kind === 'switch') {
    E.push('switch (' + fc.slice(tmpl.discriminant.start, tmpl.discriminant.end) + ') {');
    for (const c of tmpl.cases) {
      const label = c.testExpr ? 'case ' + fc.slice(c.testExpr.start, c.testExpr.end) + ':' : 'default:';
      if (c.fallthrough) { E.push('  ' + label); continue; }
      E.push('  ' + label + ' {');
      E.depth += 2;
      if (!emitAccumArm(E, c.template, target, ctx)) return false;
      E.push('break;');
      E.depth -= 2;
      E.push('  }');
    }
    E.push('}');
    return true;
  }
  return false;
}

// The statement list a node sits in, and the statement that holds the node.
function enclosingStatement(fc, node) {
  let cur = node;
  for (;;) {
    const l = fc.scopes.link(cur);
    const p = l && l.parent;
    if (!p) return null;
    if (l.index >= 0 && (l.key === 'body' || l.key === 'consequent') && Array.isArray(p[l.key]) &&
        (p.type === 'Program' || p.type === 'BlockStatement' || p.type === 'StaticBlock' || p.type === 'SwitchCase')) {
      return { stmt: cur, list: p[l.key], index: l.index };
    }
    if (AST.isFunctionNode(p)) return null;
    cur = p;
  }
}

function convertAccumulatorSite(fc, site, tmpl) {
  const sinkName = SINK_LABEL[site.kind] || site.kind;
  if (tmpl.rangeStart == null || tmpl.rangeEnd == null) return null;
  if (site.kind === 'outerHTML' && site.op === '+=') return null;
  if (site.kind === 'insertAdjacentHTML' && !site.position) return null;
  const isWrite = site.kind === 'write' || site.kind === 'writeln';
  if (isWrite && (!site.duringParsing || site.htmlNodes.length !== 1)) return null;
  const recvInfo = site.recvNode ? elementInfoOf(fc, site.recvNode) : null;
  if (!isWrite && site.kind !== 'createContextualFragment') {
    if (isScriptReceiver(site, recvInfo) || (isStyleReceiver(site, recvInfo) && site.tainted)) {
      return null;
    }
  }
  const where = enclosingStatement(fc, site.node);
  if (!where) return null;
  // The rewritten statements move into one block: nothing declared in
  // between may be needed after it, and any accumulator `var` we eliminate
  // must have ZERO references outside `[tmpl.rangeStart, tmpl.rangeEnd]`
  // (e.g. outer-block reads of a hoisted `var h`).
  for (const st of where.list) {
    if (st.start < tmpl.rangeStart || st.end > tmpl.rangeEnd || st === where.stmt) continue;
    if (st.type === 'ClassDeclaration' || st.type === 'FunctionDeclaration') return null;
    // The first statement of the range declares the accumulator itself,
    // which disappears: verify its lexical binding is never used outside.
    if (st.type === 'VariableDeclaration' && st.start === tmpl.rangeStart) {
      for (const d of st.declarations || []) {
        if (!d || !d.id || d.id.type !== 'Identifier') continue;
        const b = fc.scopes.lookupFrom(d.id, d.id.name);
        if (b) {
          if (b.declCount > 1) return null;
          if (Array.isArray(b.refs)) {
            for (const ref of b.refs) {
              if (ref && ref.node && (ref.node.start < tmpl.rangeStart || ref.node.end > tmpl.rangeEnd)) {
                return null;
              }
            }
          }
        }
      }
      continue;
    }
    if (st.type === 'VariableDeclaration' && st.kind !== 'var') return null;
  }
  // How is the call's value bound (`const frag = range.createContextualFragment(h)`)?
  let bind = null;
  const stmt = where.stmt;
  if (stmt.type === 'VariableDeclaration') {
    if (site.kind !== 'createContextualFragment' || stmt.declarations.length !== 1 ||
        stmt.declarations[0].id.type !== 'Identifier' || stmt.declarations[0].init !== site.node) return null;
    bind = { decl: stmt.kind === 'var' ? 'var' : 'let', name: stmt.declarations[0].id.name };
  } else if (stmt.type === 'ExpressionStatement' && stmt.expression !== site.node) {
    const e = stmt.expression;
    if (site.kind !== 'createContextualFragment' || e.type !== 'AssignmentExpression' || e.operator !== '=' ||
        e.right !== site.node) return null;
    bind = { target: fc.text(e.left) };
  } else if (stmt.type !== 'ExpressionStatement') {
    return null;
  }

  let chain = [];
  if (site.kind === 'innerHTML' || site.kind === 'setHTMLUnsafe' ||
      (site.kind === 'insertAdjacentHTML' && (site.position === 'afterbegin' || site.position === 'beforeend'))) {
    chain = chainForElement(recvInfo);
    if (recvInfo && recvInfo.tag === 'template' && !recvInfo.ns) {
      site.templateContent = site.kind !== 'insertAdjacentHTML';
      chain = [{ tag: 'template', ns: null }];
    }
  }
  const F = fc.fixed('__f');
  const recvSrc = site.recvNode ? fc.text(site.recvNode) : null;
  const simple = site.recvNode ? isSimpleRef(site.recvNode) : false;
  const E = createEmitter(fc, {
    rootCtx: recvSrc !== null && simple ? contextExprFor(site, recvSrc) : null,
    siteNode: site.node,
    sinkName,
  });
  const ctx = {
    chain, tainted: !!site.tainted, isRoot: true,
    scripts: isWrite ? 'live' : (site.kind === 'createContextualFragment' ? 'strip' : 'inert'),
  };
  const mark = fc.diagnostics.length;
  let ok = false;
  try {
    ok = emitAccumTemplate(E, tmpl, F, ctx);
  } catch (e) {
    if (e instanceof ConversionRetry) throw e;
    ok = false;
  }
  if (!ok) {
    fc.diagnostics.length = mark;
    return null;
  }
  const lines = ['const ' + F + ' = document.createDocumentFragment();'].concat(E.lines);
  if (E.needNormalize) lines.push(F + '.normalize();');
  if (ctx.wrapTbody) {
    const w = E.temp('__w');
    lines.push('const ' + w + ' = document.createElement("tbody");');
    lines.push(w + '.appendChild(' + F + ');');
    lines.push(F + '.appendChild(' + w + ');');
  }
  if (isWrite) {
    if (ctx.assumed) {
      fc.diag('converted', 'assumed-context', site.node,
        sinkName + ': the element type of the receiver is unknown; the markup starts with a table part, so the ' +
        'receiver is assumed to be a <' + ctx.assumed + '>',
        { sink: sinkName, assumedContext: ctx.assumed });
    }
    lines.push(fc.helper('write') + '(' + F + ');');
  } else if (site.kind === 'createContextualFragment') {
    if (ctx.assumed) {
      fc.diag('converted', 'assumed-context', site.node,
        sinkName + ': the element type of the receiver is unknown; the markup starts with a table part, so the ' +
        'receiver is assumed to be a <' + ctx.assumed + '>',
        { sink: sinkName, assumedContext: ctx.assumed });
    }
    if (bind && bind.name) lines.push(bind.name + ' = ' + F + ';');
    else if (bind) lines.push(bind.target + ' = ' + F + ';');
  } else {
    let R = recvSrc;
    const needHoistR = !simple && (receiverUses(site) > 1 || ctx.assumed === 'tbody');
    if (needHoistR) {
      R = fc.fixed('__r');
      lines.push('const ' + R + ' = ' + recvSrc + ';');
    }
    if (ctx.assumed) {
      if (ctx.assumed === 'tbody' && R !== null) {
        const w = E.temp('__w');
        lines.push('if (' + contextExprFor(site, R) + '.localName === "table") { const ' + w +
          ' = document.createElement("tbody"); ' + w + '.appendChild(' + F + '); ' + F + '.appendChild(' + w + '); }');
      }
      fc.diag('converted', 'assumed-context', site.node,
        sinkName + ': the element type of the receiver is unknown; the markup starts with a table part, so the ' +
        'receiver is assumed to be a <' + ctx.assumed + '>',
        { sink: sinkName, assumedContext: ctx.assumed });
    }
    for (const l of commitLines(site, R, F, false)) lines.push(l);
  }
  fc.diag('converted', 'html-sink', { start: tmpl.rangeStart, end: tmpl.rangeEnd },
    sinkName + ' string accumulator converted to DOM construction',
    { sink: sinkName, how: 'accumulator-' + tmpl.kind });
  // A call whose value is bound (`const frag = r.createContextualFragment(h)`,
  // `x = r.createContextualFragment(h)`) is replaced together with the
  // whole statement that binds it, not just the call expression.
  const rangeStart = bind ? Math.min(tmpl.rangeStart, stmt.start) : tmpl.rangeStart;
  const rangeEnd = bind ? Math.max(tmpl.rangeEnd, stmt.end) : tmpl.rangeEnd;
  const block = wrapStatementBlock(fc, lines, rangeStart);
  const indent = detectLineIndent(fc.src, rangeStart);
  return {
    start: rangeStart,
    end: rangeEnd,
    replacement: (bind && bind.name ? bind.decl + ' ' + bind.name + ';\n' + indent : '') + block,
    site: true,
  };
}

// --- Twins of HTML helper functions ---------------------------------------------

function twinInsertions(fc, allReplacements) {
  const out = [];
  const F = fc.fixed('__f');
  for (const [fn, perFn] of fc.twins) {
    for (const key of Object.keys(perFn)) {
      const twin = perFn[key];
      if (twin.state !== 'done' || !twin.used) continue;
      const E = createEmitter(fc, { rootCtx: null, siteNode: fn, sinkName: 'helper ' + twin.binding.name });
      const info = {
        keepHead: !twin.binding.isShorthandMethod,
        exprTpl: twin.exprTpl,
        returns: twin.returns,
        returnTail: 'return ' + F + ';',
        exprTail: 'return ' + F + ';',
        renameTo: fn.type === 'FunctionDeclaration' ? twin.name : null,
      };
      // Conversions and security rewrites inside the helper apply to its twin as well.
      const inner = allReplacements.filter(r => r.start >= fn.start && r.end <= fn.end &&
        !twin.returns.some(ret => r.start < ret.node.end && r.end > ret.node.start));
      const lines = functionWithBuiltReturns(E, fn, info, (em, tpl) => {
        em.rootCtx = null;
        em.push('const ' + F + ' = document.createDocumentFragment();');
        emitTemplate(em, tpl, F, true);
      }, inner);
      let text = lines.join('\n');
      if (fn.type !== 'FunctionDeclaration') text = twin.kind + ' ' + twin.name + ' = ' + text + ';';
      const indent = detectLineIndent(fc.src, twin.stmt.start);
      out.push({ start: twin.stmt.end, end: twin.stmt.end, replacement: '\n' + indent + text, insert: true });
      fc.diag('converted', 'html-helper', fn,
        'helper ' + twin.binding.name + '() returns HTML: fragment-building twin ' + twin.name + '() emitted',
        { helper: twin.binding.name, twin: twin.name });
    }
  }
  return out;
}


// emitDomCalls(fragment, receiverExpr) — statements that append the parsed
// static tree `fragment` (an HtmlNode from `html.parse`) to `receiverExpr`.
// Kept for callers that already hold a parsed tree; the tree is emitted as
// is, without the tree-construction checks convertJsFile applies.
function emitDomCalls(rootNode, receiverExpr) {
  if (!rootNode) return '';
  const src = html.serialize(rootNode);
  const tpl = buildTemplate({ staticEnv: null }, src === '' ? [] : [{ k: 'lit', value: src }],
    { chain: [], tainted: false, sub: false, coerce: 'value', scripts: 'inert', lenient: true });
  if (tpl.fail) return '';
  const names = new Set();
  const fake = {
    src: '', diagnostics: [], isFree: (n) => !names.has(n), fixed: (b) => b,
    helper: (k) => RUNTIME_HELPERS[k].base, diag() {}, text: () => '', scopes: null,
  };
  const E = createEmitter(fake, { rootCtx: receiverExpr, sinkName: 'innerHTML' });
  emitTemplate(E, tpl, receiverExpr, true);
  return E.lines.join('\n');
}


module.exports = {
  ConversionRetry,
  sliceSynExpr,
  createFileContext,
  createTempAllocator,
  emitStyleSetAttrReplacement,
  emitAdoptedStyleSheetCall,
  composeCheck,
  isSimpleRef,
  isValueUsed,
  elementInfoOf,
  SINK_LABEL,
  convertSinkSite,
  convertAccumulatorSite,
  twinInsertions,
  emitDomCalls,
};


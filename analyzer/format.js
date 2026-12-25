// Zero-duplicate-lexer JS / HTML / CSS beautifier for /analyzer/.
// Reuses the engine's own parser-driven ECMAScript tokenizer (`Jsanalyze.ast.tokenize`)
// and HTML5 tokenizer (`Jsanalyze.html.tokenize`, `VOID_ELEMENTS`, `isExecutableScriptAttrs`)
// so /analyzer/ never maintains a second JS lexer or HTML tag/MIME table.
// Exposes window.SanFormat = { isMinified, formatJs, formatHtml, formatCss, formatCode }.
(function (root) {
  'use strict';

  var MINIFIED_AVG_LINE_CHARS = 200;
  var MINIFIED_FILE_LINE_CHARS = 500;
  var _cachedEngine = null;

  function getEngine() {
    if (root && root.Jsanalyze && root.Jsanalyze.ast && root.Jsanalyze.html) {
      return root.Jsanalyze;
    }
    if (_cachedEngine) return _cachedEngine;
    if (typeof require === 'function') {
      try {
        _cachedEngine = require('../jsanalyze/src/index.js');
        return _cachedEngine;
      } catch (e) {
        return null;
      }
    }
    return null;
  }

  function isMinified(source) {
    if (typeof source !== 'string' || !source.length) return false;
    var lines = source.split(/\r?\n/);
    if (!lines.length) return false;
    if (source.length / lines.length > MINIFIED_AVG_LINE_CHARS) return true;
    var longLineBytes = 0;
    for (var i = 0; i < lines.length; i++) {
      if (lines[i].length > MINIFIED_FILE_LINE_CHARS) {
        longLineBytes += lines[i].length;
      }
    }
    return longLineBytes > 0 && (longLineBytes / source.length) >= 0.4;
  }

  function repeatIndent(unit, depth) {
    if (depth <= 0) return '';
    var out = '';
    for (var i = 0; i < depth; i++) out += unit;
    return out;
  }

  // =========================================================================
  // JavaScript Formatter (backed by Jsanalyze.ast.tokenize)
  // =========================================================================

  var VALUE_PRECEDING_KEYWORDS = Object.assign(Object.create(null), {
    'return': 1, 'case': 1, 'throw': 1, 'in': 1, 'instanceof': 1,
    'of': 1, 'typeof': 1, 'void': 1, 'delete': 1, 'new': 1,
    'yield': 1, 'await': 1, 'else': 1, 'do': 1, 'export': 1, 'default': 1,
  });

  var NO_LINEBREAK_AFTER_KEYWORDS = Object.assign(Object.create(null), {
    'return': 1, 'throw': 1, 'break': 1, 'continue': 1, 'yield': 1, 'async': 1,
  });

  var WORD_OPERATORS = Object.assign(Object.create(null), {
    'in': 1, 'instanceof': 1, 'of': 1,
  });

  var KEYWORD_SPACE_BEFORE_PAREN = Object.assign(Object.create(null), {
    'if': 1, 'for': 1, 'while': 1, 'switch': 1, 'catch': 1, 'with': 1,
    'return': 1, 'throw': 1, 'typeof': 1, 'void': 1, 'delete': 1, 'new': 1,
    'yield': 1, 'await': 1, 'in': 1, 'of': 1, 'instanceof': 1, 'case': 1, 'else': 1,
  });

  var BINARY_SPACED_OPS = Object.assign(Object.create(null), {
    '=': 1, '==': 1, '===': 1, '!=': 1, '!==': 1,
    '<': 1, '<=': 1, '>': 1, '>=': 1,
    '+=': 1, '-=': 1, '*=': 1, '/=': 1, '%=': 1, '**=': 1,
    '<<=': 1, '>>=': 1, '>>>=': 1, '&=': 1, '|=': 1, '^=': 1,
    '&&=': 1, '||=': 1, '??=': 1,
    '&&': 1, '||': 1, '??': 1, '=>': 1,
    '*': 1, '/': 1, '%': 1, '**': 1,
    '<<': 1, '>>': 1, '>>>': 1, '&': 1, '|': 1, '^': 1,
    '?': 1,
  });

  function adaptEngineJsTokens(source, res) {
    var srcTokens = res.tokens || [];
    var srcComments = res.comments || [];
    var raw = [];

    for (var i = 0; i < srcTokens.length; i++) {
      var tok = srcTokens[i];
      var lbl = tok.type && tok.type.label;
      if (!lbl || lbl === 'eof' || lbl === 'invalid' || lbl === '(error)') continue;

      // Recombine parser-emitted template triples:
      //   `` ` `` + `template` + (`` ` `` | `${`)  -> template_full | template_head
      //   `}`     + `template` + (`` ` `` | `${`)  -> template_tail | template_mid
      if ((lbl === '`' || lbl === '}') && i + 2 < srcTokens.length &&
          srcTokens[i + 1].type && srcTokens[i + 1].type.label === 'template') {
        var qTok = srcTokens[i + 1];
        var closeTok = srcTokens[i + 2];
        var kind = lbl === '`'
          ? (qTok.tail ? 'template_full' : 'template_head')
          : (qTok.tail ? 'template_tail' : 'template_mid');
        raw.push({
          type: kind,
          value: source.slice(tok.start, closeTok.end),
          start: tok.start,
          newlineBefore: !!tok.nl,
        });
        i += 2;
        continue;
      }

      var text = source.slice(tok.start, tok.end);
      var mappedType = 'punct';
      if (lbl === 'name' || lbl === 'privateId' || tok.type.keyword) {
        mappedType = 'ident';
      } else if (lbl === 'num') {
        mappedType = 'number';
      } else if (lbl === 'string') {
        mappedType = 'string';
      } else if (lbl === 'regexp') {
        mappedType = 'regex';
      } else if (lbl === '++/--') {
        mappedType = 'punct';
        text = tok.value || text;
      }
      raw.push({
        type: mappedType,
        value: text,
        start: tok.start,
        newlineBefore: !!tok.nl,
      });
    }

    // Merge comments into token stream in ascending source offset order
    var merged = [];
    var ti = 0;
    var ci = 0;
    while (ti < raw.length || ci < srcComments.length) {
      if (ci < srcComments.length && (ti >= raw.length || srcComments[ci].start < raw[ti].start)) {
        var c = srcComments[ci++];
        merged.push({
          type: c.kind === 'block' ? 'block_comment' : 'line_comment',
          value: source.slice(c.start, c.end),
          newlineBefore: !!c.nl,
        });
      } else {
        merged.push(raw[ti++]);
      }
    }

    // Single pass to annotate `for (...)` headers, `switch (...) {`, and unary `+`/`-`
    var parenKinds = [];
    var prevSig = null;
    var prevPrevSig = null;
    var nextBraceIsSwitch = false;
    for (var mi = 0; mi < merged.length; mi++) {
      var m = merged[mi];
      if (m.type === 'line_comment' || m.type === 'block_comment') continue;
      if (m.type === 'punct' && m.value === '(') {
        var isMember = !!(prevPrevSig && prevPrevSig.type === 'punct' &&
          (prevPrevSig.value === '.' || prevPrevSig.value === '?.'));
        var isFor = !!(prevSig && prevSig.type === 'ident' && (
          (!isMember && prevSig.value === 'for') ||
          (prevSig.value === 'await' && prevPrevSig && prevPrevSig.type === 'ident' && prevPrevSig.value === 'for')
        ));
        var isSwitch = !!(!isMember && prevSig && prevSig.type === 'ident' && prevSig.value === 'switch');
        if (isFor) {
          m.isForOpen = true;
          parenKinds.push('for');
        } else if (isSwitch) {
          parenKinds.push('switch');
        } else {
          parenKinds.push('other');
        }
        nextBraceIsSwitch = false;
      } else if (m.type === 'punct' && m.value === ')') {
        var closedKind = parenKinds.length ? parenKinds.pop() : 'other';
        if (closedKind === 'for') m.isForClose = true;
        nextBraceIsSwitch = (closedKind === 'switch');
      } else if (m.type === 'punct' && m.value === '{') {
        if (nextBraceIsSwitch) m.isSwitchBrace = true;
        nextBraceIsSwitch = false;
      } else {
        nextBraceIsSwitch = false;
        if (m.type === 'punct' && (m.value === '+' || m.value === '-')) {
          if (!prevSig) {
            m.unary = true;
          } else if (prevSig.type === 'punct') {
            m.unary = prevSig.value !== ')' && prevSig.value !== ']' &&
              prevSig.value !== '}' && prevSig.value !== '++' && prevSig.value !== '--';
          } else if (prevSig.type === 'ident') {
            m.unary = !!VALUE_PRECEDING_KEYWORDS[prevSig.value];
          }
        }
      }
      prevPrevSig = prevSig;
      prevSig = m;
    }

    return merged;
  }

  function needsSpaceBetween(prev, next) {
    if (!prev || !next) return false;
    var pt = prev.type;
    var pv = prev.value;
    var nt = next.type;
    var nv = next.value;

    // Never glue two word-like tokens together
    var prevWord = pt === 'ident' || pt === 'number' || pt === 'regex';
    var nextWord = nt === 'ident' || nt === 'number' || nt === 'regex';
    if (prevWord && nextWord) return true;

    // Prevent operator merging: `+ +` -> `++`, `- -` -> `--`, `/ /` -> `//`, `< !` -> `<!`
    if (pt === 'punct' && nt === 'punct') {
      var lastC = pv[pv.length - 1];
      var firstC = nv[0];
      if ((lastC === '+' && firstC === '+') ||
          (lastC === '-' && firstC === '-') ||
          (lastC === '/' && (firstC === '/' || firstC === '*')) ||
          (lastC === '<' && firstC === '!') ||
          (lastC === '!' && firstC === '=')) {
        return true;
      }
    }
    if (pt === 'punct' && nt === 'regex' && pv[pv.length - 1] === '/') {
      return true;
    }

    // Space after keywords before values, strings, templates, parens, braces, unary ops
    if (pt === 'ident') {
      if (nv === '(') return !!KEYWORD_SPACE_BEFORE_PAREN[pv];
      if (nv === '{') return true;
      if (nt === 'string' || nt === 'regex') return true;
      if (nt === 'template_full' || nt === 'template_head') {
        // Keep tagged templates attached (`html\`...\``), space after keywords (`return \`...\``)
        return !!VALUE_PRECEDING_KEYWORDS[pv];
      }
      if (nt === 'punct' && (nv === '[' || nv === '!' || nv === '~' || nv === '+' || nv === '-' || nv === '...')) {
        if (VALUE_PRECEDING_KEYWORDS[pv]) return true;
      }
      if (WORD_OPERATORS[pv] && nt === 'punct') return true;
    }

    if (nt === 'ident') {
      if (pt === 'punct' && (pv === ')' || pv === ']' || pv === '}')) return true;
      if (pt === 'string' || pt === 'template_full' || pt === 'template_tail') return true;
    }

    // Punctuation spacing
    if (pt === 'punct') {
      if (pv === ',' || pv === ';' || pv === ':') return true;
      if (BINARY_SPACED_OPS[pv]) return true;
      if ((pv === '+' || pv === '-') && !prev.unary) return true;
      if (pv === ')' && (nv === '{' || nt === 'string' || nt === 'number' || nt === 'regex')) return true;
      if (pv === '}' && (nt === 'ident' || (nt === 'punct' && BINARY_SPACED_OPS[nv]))) return true;
    }

    if (nt === 'punct') {
      if (BINARY_SPACED_OPS[nv]) return true;
      if ((nv === '+' || nv === '-') && !next.unary) return true;
      if (nv === '{' && pt !== 'punct') return true;
      if (nv === '{' && pt === 'punct' && (pv === ')' || pv === '=>' || pv === ',' || pv === ':' || pv === '=' || pv === '?')) {
        return true;
      }
    }

    return false;
  }

  function formatJs(source, indentStr, filename) {
    if (typeof source !== 'string') return '';
    if (!source.trim()) return source;
    var engine = getEngine();
    if (!engine || !engine.ast || typeof engine.ast.tokenize !== 'function') return source;

    var unit = typeof indentStr === 'string' && indentStr.length ? indentStr : '  ';
    var lexRes = engine.ast.tokenize(source, filename || '<format>.js');
    if (!lexRes || lexRes.error !== null) return source;
    var tokens = adaptEngineJsTokens(source, lexRes);
    if (!tokens.length) return source;

    var out = [];
    var indent = 0;
    var atLineStart = true;
    var forParenDepths = [];
    var parenDepth = 0;
    var switchStack = [];
    var caseIndentActive = [];
    var ternaryDepth = 0;
    var inCaseHeader = false;
    var prevSig = null;

    function inForHeader() {
      return forParenDepths.length > 0 &&
        forParenDepths[forParenDepths.length - 1] === parenDepth;
    }

    function effectiveIndent() {
      var extra = 0;
      for (var ci = 0; ci < caseIndentActive.length; ci++) {
        if (caseIndentActive[ci]) extra++;
      }
      return Math.max(0, indent + extra);
    }

    function emitNewline() {
      if (atLineStart) return;
      while (out.length > 0 && out[out.length - 1] === ' ') out.pop();
      out.push('\n');
      atLineStart = true;
    }

    function emitText(str) {
      if (atLineStart) {
        out.push(repeatIndent(unit, effectiveIndent()));
        atLineStart = false;
      }
      out.push(str);
    }

    function nextNonComment(idx) {
      for (var k = idx + 1; k < tokens.length; k++) {
        if (tokens[k].type !== 'line_comment' && tokens[k].type !== 'block_comment') {
          return tokens[k];
        }
      }
      return null;
    }

    for (var i = 0; i < tokens.length; i++) {
      var tok = tokens[i];
      var t = tok.type;
      var v = tok.value;

      if (t === 'line_comment') {
        if (tok.newlineBefore && !atLineStart) {
          emitNewline();
        } else if (!atLineStart) {
          out.push(' ');
        }
        emitText(v);
        emitNewline();
        continue;
      }

      if (t === 'block_comment') {
        var wasLineStart = atLineStart;
        if (tok.newlineBefore && !atLineStart) {
          emitNewline();
          wasLineStart = true;
        } else if (!atLineStart) {
          out.push(' ');
        }
        emitText(v);
        if (v.indexOf('\n') !== -1 || wasLineStart) {
          emitNewline();
        } else {
          out.push(' ');
        }
        continue;
      }

      // Preserve ASI-sensitive newlines from original input
      if (tok.newlineBefore && !atLineStart && prevSig) {
        var preserveNl = false;
        if (prevSig.type === 'ident' && NO_LINEBREAK_AFTER_KEYWORDS[prevSig.value]) {
          preserveNl = true;
        } else if (t === 'punct' && (v === '++' || v === '--')) {
          preserveNl = true;
        } else if (!inForHeader() &&
                   prevSig.type !== 'punct' &&
                   (t === 'ident' || (t === 'punct' && (v === '(' || v === '[' || v === '+' || v === '-' || v === '!')) ||
                    t === 'template_full' || t === 'template_head' || t === 'regex')) {
          if (!(prevSig.type === 'ident' && (VALUE_PRECEDING_KEYWORDS[prevSig.value] ||
              prevSig.value === 'const' || prevSig.value === 'let' || prevSig.value === 'var' ||
              prevSig.value === 'function' || prevSig.value === 'class' || prevSig.value === 'import' ||
              prevSig.value === 'export' || prevSig.value === 'async' || prevSig.value === 'from' ||
              prevSig.value === 'as' || prevSig.value === 'extends' || prevSig.value === 'static' ||
              prevSig.value === 'get' || prevSig.value === 'set'))) {
            if (!(t === 'ident' && (v === 'in' || v === 'of' || v === 'instanceof' || v === 'from' || v === 'as' || v === 'else' || v === 'catch' || v === 'finally' || v === 'while'))) {
              preserveNl = true;
            }
          }
        }
        if (preserveNl) emitNewline();
      }

      // Track `for (...)` header paren depth
      if (t === 'punct' && v === '(') {
        parenDepth++;
        if (tok.isForOpen) forParenDepths.push(parenDepth);
      } else if (t === 'punct' && v === ')') {
        if (tok.isForClose && forParenDepths.length > 0) forParenDepths.pop();
        if (parenDepth > 0) parenDepth--;
      }

      // Handle `case` / `default` inside switch
      var inTopSwitch = switchStack.length > 0 && switchStack[switchStack.length - 1] && !inForHeader();
      if (inTopSwitch && t === 'ident' && (v === 'case' || v === 'default') &&
          !(prevSig && prevSig.type === 'punct' && (prevSig.value === '.' || prevSig.value === '?.'))) {
        if (caseIndentActive.length > 0) {
          caseIndentActive[caseIndentActive.length - 1] = false;
        }
        emitNewline();
        inCaseHeader = true;
        emitText(v);
        prevSig = tok;
        continue;
      }

      // Handle `{`
      if (t === 'punct' && v === '{') {
        var peek = nextNonComment(i);
        if (peek && peek.type === 'punct' && peek.value === '}' && !peek.newlineBefore &&
            tokens[i + 1] === peek) {
          if (!atLineStart && needsSpaceBetween(prevSig, tok)) out.push(' ');
          emitText('{}');
          prevSig = peek;
          i++;
          continue;
        }
        if (!atLineStart && needsSpaceBetween(prevSig, tok)) out.push(' ');
        emitText('{');
        indent++;
        switchStack.push(!!tok.isSwitchBrace);
        if (tok.isSwitchBrace) caseIndentActive.push(false);
        emitNewline();
        prevSig = tok;
        continue;
      }

      // Handle `}`
      if (t === 'punct' && v === '}') {
        var wasSwitch = switchStack.length ? switchStack.pop() : false;
        if (wasSwitch && caseIndentActive.length) caseIndentActive.pop();
        if (indent > 0) indent--;
        emitNewline();
        emitText('}');
        var afterClose = nextNonComment(i);
        var stayInline = afterClose && (
          (afterClose.type === 'punct' && (
            afterClose.value === ';' || afterClose.value === ',' || afterClose.value === ')' ||
            afterClose.value === '(' || afterClose.value === ']' || afterClose.value === '.' ||
            afterClose.value === '?.' || afterClose.value === ':' || afterClose.value === '?' ||
            BINARY_SPACED_OPS[afterClose.value]
          )) ||
          (afterClose.type === 'ident' && (
            afterClose.value === 'else' || afterClose.value === 'catch' ||
            afterClose.value === 'finally' || afterClose.value === 'while'
          )) ||
          afterClose.type === 'template_mid' || afterClose.type === 'template_tail'
        );
        if (!stayInline && afterClose) {
          emitNewline();
        }
        prevSig = tok;
        continue;
      }

      // Handle `;`
      if (t === 'punct' && v === ';') {
        emitText(';');
        if (!inForHeader()) {
          var nextStmt = nextNonComment(i);
          if (nextStmt && !(nextStmt.type === 'punct' && nextStmt.value === '}')) {
            emitNewline();
          }
        }
        prevSig = tok;
        continue;
      }

      // Handle `?` and `:`
      if (t === 'punct' && v === '?') {
        ternaryDepth++;
      } else if (t === 'punct' && v === ':') {
        if (inCaseHeader && ternaryDepth === 0) {
          inCaseHeader = false;
          emitText(':');
          if (caseIndentActive.length > 0) {
            caseIndentActive[caseIndentActive.length - 1] = true;
          }
          emitNewline();
          prevSig = tok;
          continue;
        }
        if (ternaryDepth > 0) {
          ternaryDepth--;
          if (!atLineStart && out[out.length - 1] !== ' ') out.push(' ');
          emitText(':');
          prevSig = tok;
          continue;
        }
        emitText(':');
        prevSig = tok;
        continue;
      }

      // Preserve line breaks after commas in multi-line object literals
      if (t === 'punct' && v === ',') {
        emitText(',');
        if (parenDepth === 0 && switchStack.length > 0 && !switchStack[switchStack.length - 1]) {
          var nextAfterComma = nextNonComment(i);
          if (prevSig && nextAfterComma && !(nextAfterComma.type === 'punct' && nextAfterComma.value === '}')) {
            if (nextAfterComma.newlineBefore) emitNewline();
          }
        }
        prevSig = tok;
        continue;
      }

      if (!atLineStart && out[out.length - 1] !== ' ' && needsSpaceBetween(prevSig, tok)) {
        out.push(' ');
      }
      emitText(v);
      prevSig = tok;
    }

    return out.join('').replace(/[ \t]+\n/g, '\n').replace(/\n{3,}/g, '\n\n').trimEnd() + '\n';
  }

  // =========================================================================
  // CSS Formatter
  // =========================================================================

  function formatCss(source, indentStr) {
    if (typeof source !== 'string') return '';
    if (!source.trim()) return source;
    var unit = typeof indentStr === 'string' && indentStr.length ? indentStr : '  ';
    var out = [];
    var indent = 0;
    var parenDepth = 0;
    var len = source.length;
    var i = 0;
    var atLineStart = true;

    function nl() {
      while (out.length > 0 && (out[out.length - 1] === ' ' || out[out.length - 1] === '\t')) out.pop();
      if (!atLineStart) {
        out.push('\n');
        atLineStart = true;
      }
    }

    function write(s) {
      if (atLineStart) {
        out.push(repeatIndent(unit, indent));
        atLineStart = false;
      }
      out.push(s);
    }

    while (i < len) {
      var ch = source[i];
      if (ch === '/' && source[i + 1] === '*') {
        var endC = source.indexOf('*/', i + 2);
        endC = endC === -1 ? len : endC + 2;
        if (!atLineStart) nl();
        write(source.slice(i, endC));
        nl();
        i = endC;
        continue;
      }
      if (ch === '"' || ch === '\'') {
        var q = ch;
        var j = i + 1;
        while (j < len) {
          if (source[j] === '\\') { j += 2; continue; }
          if (source[j] === q) { j++; break; }
          j++;
        }
        write(source.slice(i, j));
        i = j;
        continue;
      }
      if (ch === ' ' || ch === '\t' || ch === '\n' || ch === '\r' || ch === '\f') {
        while (i < len && (source[i] === ' ' || source[i] === '\t' || source[i] === '\n' || source[i] === '\r' || source[i] === '\f')) i++;
        if (!atLineStart && out.length > 0 && out[out.length - 1] !== ' ' && out[out.length - 1] !== '(') {
          out.push(' ');
        }
        continue;
      }
      if (ch === '(') { parenDepth++; write('('); i++; continue; }
      if (ch === ')') { if (parenDepth > 0) parenDepth--; write(')'); i++; continue; }
      if (ch === '{') {
        while (out.length > 0 && out[out.length - 1] === ' ') out.pop();
        write(' {');
        indent++;
        nl();
        i++;
        continue;
      }
      if (ch === '}') {
        if (indent > 0) indent--;
        nl();
        write('}');
        nl();
        i++;
        continue;
      }
      if (ch === ';' && parenDepth === 0) {
        while (out.length > 0 && out[out.length - 1] === ' ') out.pop();
        write(';');
        nl();
        i++;
        continue;
      }
      if (ch === ':' && indent > 0 && parenDepth === 0 && source[i + 1] !== ':') {
        while (out.length > 0 && out[out.length - 1] === ' ') out.pop();
        write(': ');
        i++;
        while (i < len && (source[i] === ' ' || source[i] === '\t')) i++;
        continue;
      }
      if (ch === ',') {
        while (out.length > 0 && out[out.length - 1] === ' ') out.pop();
        if (parenDepth === 0 && indent === 0) {
          write(',');
          nl();
        } else {
          write(', ');
        }
        i++;
        while (i < len && (source[i] === ' ' || source[i] === '\t')) i++;
        continue;
      }
      write(ch);
      i++;
    }

    return out.join('').replace(/[ \t]+\n/g, '\n').replace(/\n{3,}/g, '\n\n').trim() + '\n';
  }

  // =========================================================================
  // HTML Formatter (backed by Jsanalyze.html.tokenize + VOID_ELEMENTS + MIME)
  // =========================================================================

  var HTML_PRESERVE_WHITESPACE = Object.assign(Object.create(null), {
    pre: 1, textarea: 1,
  });

  function indentBlock(text, prefix) {
    var trimmed = text.replace(/^\s*\n/, '').replace(/\n\s*$/, '');
    if (!trimmed) return '';
    var lines = trimmed.split(/\r?\n/);
    for (var i = 0; i < lines.length; i++) {
      lines[i] = lines[i].trim().length ? (prefix + lines[i]) : '';
    }
    return lines.join('\n');
  }

  function formatHtml(source, indentStr) {
    if (typeof source !== 'string') return '';
    if (!source.trim()) return source;
    var engine = getEngine();
    if (!engine || !engine.html || typeof engine.html.tokenize !== 'function') return source;

    var H = engine.html;
    var unit = typeof indentStr === 'string' && indentStr.length ? indentStr : '  ';
    var toks = H.tokenize(source, { context: '#document' });
    if (!toks || !toks.length) return source;

    var out = [];
    var indent = 0;
    function pushLine(line) {
      out.push(repeatIndent(unit, indent) + line);
    }

    for (var i = 0; i < toks.length; i++) {
      var tok = toks[i];
      var slice = (typeof tok.start === 'number' && typeof tok.end === 'number')
        ? source.slice(tok.start, tok.end)
        : '';

      if (tok.type === 'doctype' || tok.type === 'comment' || tok.type === 'cdata' || tok.type === 'pi') {
        var trimmedSpecial = slice.trim();
        if (trimmedSpecial) pushLine(trimmedSpecial);
        continue;
      }

      if (tok.type === 'text') {
        var collapsed = slice.replace(/\s+/g, ' ').trim();
        if (collapsed) pushLine(collapsed);
        continue;
      }

      if (tok.type === 'end') {
        if (indent > 0) indent--;
        var closeSlice = slice.trim();
        if (closeSlice) pushLine(closeSlice);
        continue;
      }

      if (tok.type === 'self' || tok.type === 'start') {
        var tagName = (tok.tagName || '').toLowerCase();
        var rawTag = slice.trim();
        if (!rawTag) continue;
        var isVoid = tok.type === 'self' ||
          (!tok.ns && H.VOID_ELEMENTS && H.VOID_ELEMENTS.has(tagName));

        if (!isVoid && HTML_PRESERVE_WHITESPACE[tagName]) {
          // Preserve verbatim whitespace and any nested tags inside <pre> / <textarea>
          var depth = 1;
          var endIdx = -1;
          for (var pj = i + 1; pj < toks.length; pj++) {
            var pt = toks[pj];
            var pTag = (pt.tagName || '').toLowerCase();
            if (pt.type === 'start' && pTag === tagName) depth++;
            else if (pt.type === 'end' && pTag === tagName) {
              depth--;
              if (depth === 0) { endIdx = pj; break; }
            }
          }
          if (endIdx !== -1) {
            pushLine(source.slice(tok.start, toks[endIdx].end));
            i = endIdx;
            continue;
          }
        }

        if (!isVoid && (tagName === 'script' || tagName === 'style')) {
          var closeIdx = -1;
          for (var sj = i + 1; sj < toks.length; sj++) {
            if (toks[sj].type === 'end' && (toks[sj].tagName || '').toLowerCase() === tagName) {
              closeIdx = sj;
              break;
            }
          }
          if (closeIdx !== -1) {
            var inner = source.slice(tok.end, toks[closeIdx].start);
            var closeTag = source.slice(toks[closeIdx].start, toks[closeIdx].end).trim();
            if (!inner.trim()) {
              pushLine(rawTag + closeTag);
            } else {
              var isJsScript = tagName === 'script' &&
                typeof H.isExecutableScriptAttrs === 'function' &&
                H.isExecutableScriptAttrs(tok.attrs || []);
              var formattedInner = tagName === 'style'
                ? formatCss(inner, unit)
                : (isJsScript ? formatJs(inner, unit) : inner);
              pushLine(rawTag);
              var indented = indentBlock(formattedInner, repeatIndent(unit, indent + 1));
              if (indented) out.push(indented);
              pushLine(closeTag);
            }
            i = closeIdx;
            continue;
          }
        }

        // Keep short leaf text elements on one line: <title>Foo</title>, <p>Hi</p>
        if (!isVoid && i + 2 < toks.length &&
            toks[i + 1].type === 'text' &&
            toks[i + 2].type === 'end' &&
            (toks[i + 2].tagName || '').toLowerCase() === tagName) {
          var leafText = source.slice(toks[i + 1].start, toks[i + 1].end);
          if (leafText.indexOf('\n') === -1 && leafText.trim().length <= 80) {
            var leafClose = source.slice(toks[i + 2].start, toks[i + 2].end).trim();
            pushLine(rawTag + leafText.trim() + leafClose);
            i += 2;
            continue;
          }
        }

        pushLine(rawTag);
        if (!isVoid) indent++;
      }
    }

    return out.join('\n').replace(/\n{3,}/g, '\n\n') + '\n';
  }

  function formatCode(filename, source, indentStr) {
    var name = String(filename || '');
    if (/\.html?$/i.test(name)) return formatHtml(source, indentStr);
    if (/\.css$/i.test(name)) return formatCss(source, indentStr);
    return formatJs(source, indentStr, name);
  }

  var api = {
    isMinified: isMinified,
    formatJs: formatJs,
    formatHtml: formatHtml,
    formatCss: formatCss,
    formatCode: formatCode,
  };

  if (root && typeof root === 'object') {
    root.SanFormat = api;
  }
  if (typeof module === 'object' && module && module.exports) {
    module.exports = api;
  }
})(typeof window !== 'undefined' ? window : (typeof globalThis !== 'undefined' ? globalThis : this));

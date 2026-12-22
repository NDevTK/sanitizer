// html/tree-builder.js — WHATWG HTML5 tree construction state machine
// (stack of open elements, active formatting elements, adoption agency,
// foster parenting, foreign content) and tokenize/parse/endState entry points.
// Strictly iterative; zero catch clauses.

'use strict';

const {
  NS_HTML, NS_SVG, NS_MATHML,
  asciiLower, NON_WS_RE, NON_WS_RE_G, NUL_RE_G,
  replaceNul, leadingWsLength,
  T_DATA, T_RCDATA, T_RAWTEXT, T_SCRIPT, T_PLAINTEXT,
} = require('./entities.js');
const {
  doctypeIsQuirky, inferContext, resolveContext,
  TOK_TEXT, TOK_COMMENT, TOK_DOCTYPE, TOK_CDATA, TOK_IGNORED,
  run,
} = require('./tokenizer.js');

// --- Tree builder: element categories --------------------------------------

const F_SPECIAL = 1;        // "special" category
const F_SCOPE = 2;          // boundary for "has an element in scope"
const F_LIST = 4;           // extra boundary for list item scope (ol, ul)
const F_BUTTON = 8;         // extra boundary for button scope
const F_TSCOPE = 16;        // boundary for table scope (html, table, template)
const F_LSTOP = 32;         // stops the li / dd / dt start-tag walk
const F_MODE = 64;          // consulted by "reset the insertion mode"
const F_IMPLIED = 128;      // popped by "generate implied end tags"
const F_IMPLIED_ALL = 256;  // … additionally popped by "thoroughly"
const F_HIP = 512;          // HTML integration point
const F_MTIP = 1024;        // MathML text integration point
const F_TABLEISH = 2048;    // table, tbody, tfoot, thead, tr (foster parenting)
const F_HEADING = 4096;     // h1 … h6

const HTML_FLAGS = new Map();
(function buildFlags() {
  function flag(names, f) {
    for (const name of names.split(' ')) HTML_FLAGS.set(name, (HTML_FLAGS.get(name) || 0) | f);
  }
  flag('address applet area article aside base basefont bgsound blockquote body br button ' +
       'caption center col colgroup dd details dir div dl dt embed fieldset figcaption figure ' +
       'footer form frame frameset h1 h2 h3 h4 h5 h6 head header hgroup hr html iframe img input ' +
       'keygen li link listing main marquee menu meta nav noembed noframes noscript object ol p ' +
       'param plaintext pre script search section select source style summary table tbody td ' +
       'template textarea tfoot th thead title tr track ul wbr xmp', F_SPECIAL);
  flag('applet caption html table td th marquee object select template', F_SCOPE);
  flag('ol ul', F_LIST);
  flag('button', F_BUTTON);
  flag('html table template', F_TSCOPE);
  flag('td th tr tbody thead tfoot caption colgroup table template head body frameset html', F_MODE);
  flag('dd dt li optgroup option p rb rp rt rtc', F_IMPLIED);
  flag('caption colgroup tbody td tfoot th thead tr', F_IMPLIED_ALL);
  flag('table tbody tfoot thead tr', F_TABLEISH);
  flag('h1 h2 h3 h4 h5 h6', F_HEADING);
  for (const [name, f] of HTML_FLAGS) {
    if ((f & F_SPECIAL) && name !== 'address' && name !== 'div' && name !== 'p') {
      HTML_FLAGS.set(name, f | F_LSTOP);
    }
  }
})();

const FOREIGN_SPECIAL = F_SPECIAL | F_SCOPE | F_LSTOP;

function foreignFlags(ns, name, attrs) {
  if (ns === NS_SVG) {
    if (name === 'foreignobject' || name === 'desc' || name === 'title') {
      return FOREIGN_SPECIAL | F_HIP;
    }
    return 0;
  }
  switch (name) {
    case 'mi': case 'mo': case 'mn': case 'ms': case 'mtext':
      return FOREIGN_SPECIAL | F_MTIP;
    case 'annotation-xml': {
      for (let k = 0; k < attrs.length; k++) {
        if (attrs[k].name !== 'encoding') continue;
        const v = asciiLower(attrs[k].value);
        if (v === 'text/html' || v === 'application/xhtml+xml') return FOREIGN_SPECIAL | F_HIP;
      }
      return FOREIGN_SPECIAL;
    }
    default:
      return 0;
  }
}

// Start tags that pop out of foreign content.
const BREAKOUT_TAGS = new Set(('b big blockquote body br center code dd div dl dt em embed ' +
  'h1 h2 h3 h4 h5 h6 head hr i img li listing menu meta nobr ol p pre ruby s small span ' +
  'strong strike sub sup table tt u ul var').split(' '));

const SVG_TAG_NAMES = new Map();
const SVG_TAG_CASE = Object.create(null);
for (const name of ('altGlyph altGlyphDef altGlyphItem animateColor animateMotion ' +
  'animateTransform clipPath feBlend feColorMatrix feComponentTransfer feComposite ' +
  'feConvolveMatrix feDiffuseLighting feDisplacementMap feDistantLight feDropShadow feFlood ' +
  'feFuncA feFuncB feFuncG feFuncR feGaussianBlur feImage feMerge feMergeNode feMorphology ' +
  'feOffset fePointLight feSpecularLighting feSpotLight feTile feTurbulence foreignObject ' +
  'glyphRef linearGradient radialGradient textPath').split(' ')) {
  const lower = name.toLowerCase();
  SVG_TAG_NAMES.set(lower, name);
  SVG_TAG_CASE[lower] = name;
}
Object.freeze(SVG_TAG_CASE);

const SVG_ATTR_NAMES = new Map();
const SVG_ATTR_CASE = Object.create(null);
for (const name of ('attributeName attributeType baseFrequency baseProfile calcMode ' +
  'clipPathUnits diffuseConstant edgeMode filterUnits glyphRef gradientTransform ' +
  'gradientUnits kernelMatrix kernelUnitLength keyPoints keySplines keyTimes lengthAdjust ' +
  'limitingConeAngle markerHeight markerUnits markerWidth maskContentUnits maskUnits ' +
  'numOctaves pathLength patternContentUnits patternTransform patternUnits pointsAtX ' +
  'pointsAtY pointsAtZ preserveAlpha preserveAspectRatio primitiveUnits refX refY ' +
  'repeatCount repeatDur requiredExtensions requiredFeatures specularConstant ' +
  'specularExponent spreadMethod startOffset stdDeviation stitchTiles surfaceScale ' +
  'systemLanguage tableValues targetX targetY textLength viewBox viewTarget ' +
  'xChannelSelector yChannelSelector zoomAndPan').split(' ')) {
  const lower = name.toLowerCase();
  SVG_ATTR_NAMES.set(lower, name);
  SVG_ATTR_CASE[lower] = name;
}
Object.freeze(SVG_ATTR_CASE);

// "in body" start tag dispatch.
const BODY_START = new Map();
const BODY_END = new Map();
(function buildDispatch() {
  function reg(map, code, names) {
    for (const name of names.split(' ')) map.set(name, code);
  }
  reg(BODY_START, 1, 'html');
  reg(BODY_START, 2, 'base basefont bgsound link meta noframes script style template title');
  reg(BODY_START, 3, 'body');
  reg(BODY_START, 4, 'frameset');
  reg(BODY_START, 5, 'address article aside blockquote center details dialog dir div dl ' +
    'fieldset figcaption figure footer header hgroup main menu nav ol p search section summary ul');
  reg(BODY_START, 6, 'h1 h2 h3 h4 h5 h6');
  reg(BODY_START, 7, 'pre listing');
  reg(BODY_START, 8, 'form');
  reg(BODY_START, 9, 'li');
  reg(BODY_START, 10, 'dd dt');
  reg(BODY_START, 11, 'plaintext');
  reg(BODY_START, 12, 'button');
  reg(BODY_START, 13, 'a');
  reg(BODY_START, 14, 'b big code em font i s small strike strong tt u');
  reg(BODY_START, 15, 'nobr');
  reg(BODY_START, 16, 'applet marquee object');
  reg(BODY_START, 17, 'table');
  reg(BODY_START, 18, 'area br embed img keygen wbr');
  reg(BODY_START, 19, 'input');
  reg(BODY_START, 20, 'param source track');
  reg(BODY_START, 21, 'hr');
  reg(BODY_START, 22, 'image');
  reg(BODY_START, 23, 'textarea');
  reg(BODY_START, 24, 'xmp');
  reg(BODY_START, 25, 'iframe');
  reg(BODY_START, 26, 'noembed noscript');
  reg(BODY_START, 27, 'select');
  reg(BODY_START, 28, 'option');
  reg(BODY_START, 29, 'optgroup');
  reg(BODY_START, 30, 'rb rtc');
  reg(BODY_START, 31, 'rp rt');
  reg(BODY_START, 32, 'math');
  reg(BODY_START, 33, 'svg');
  reg(BODY_START, 34, 'caption col colgroup frame head tbody td tfoot th thead tr');

  reg(BODY_END, 1, 'template');
  reg(BODY_END, 2, 'body');
  reg(BODY_END, 3, 'html');
  reg(BODY_END, 4, 'address article aside blockquote button center details dialog dir div dl ' +
    'fieldset figcaption figure footer header hgroup listing main menu nav ol pre search ' +
    'section select summary ul');
  reg(BODY_END, 5, 'form');
  reg(BODY_END, 6, 'p');
  reg(BODY_END, 7, 'li');
  reg(BODY_END, 8, 'dd dt');
  reg(BODY_END, 9, 'h1 h2 h3 h4 h5 h6');
  reg(BODY_END, 10, 'a b big code em font i nobr s small strike strong tt u');
  reg(BODY_END, 11, 'applet marquee object');
  reg(BODY_END, 12, 'br');
})();

const HEAD_START_TAGS = new Set(('base basefont bgsound link meta noframes script style ' +
  'template title').split(' '));
const TABLE_STRUCTURE_TAGS = new Set(('caption col colgroup tbody td tfoot th thead tr').split(' '));
const TABLE_SECTION_TAGS = new Set(['tbody', 'tfoot', 'thead']);

// Insertion modes. ("in table text" is folded into character handling;
// "in head noscript" cannot occur because scripting is enabled.)
const M_INITIAL = 0;
const M_BEFORE_HTML = 1;
const M_BEFORE_HEAD = 2;
const M_IN_HEAD = 3;
const M_AFTER_HEAD = 4;
const M_IN_BODY = 5;
const M_TEXT = 6;
const M_IN_TABLE = 7;
const M_IN_CAPTION = 8;
const M_IN_COLUMN_GROUP = 9;
const M_IN_TABLE_BODY = 10;
const M_IN_ROW = 11;
const M_IN_CELL = 12;
const M_IN_TEMPLATE = 13;
const M_AFTER_BODY = 14;
const M_IN_FRAMESET = 15;
const M_AFTER_FRAMESET = 16;
const M_AFTER_AFTER_BODY = 17;
const M_AFTER_AFTER_FRAMESET = 18;

// Parent links live under a symbol so trees stay acyclic for JSON,
// structured clone and key enumeration.
const PARENT = Symbol('jsanalyze.html.parent');

// --- Tree builder: the stack of open elements ------------------------------
//
// The standard describes the stack as a list that is searched from the
// current node upwards ("has an element in scope", "any other end
// tag", the `<li>` walk, "reset the insertion mode", the adoption
// agency's furthest-block search …). Done literally, each of those is
// linear in the nesting depth and adversarial input makes parsing
// quadratic. Here every entry is a cell in a doubly linked list
// (removal and insertion anywhere are O(1), as the adoption agency
// needs) and the searches are answered from indexes maintained on
// push / pop:
//
//   * per tag name, the open elements with that name (a second linked
//     list threaded through the cells; `nameTop` maps to the lowest);
//   * the special-category elements (a third linked list), and for
//     every cell the nearest special element above it (`spBefore`);
//   * per scope kind, the open boundary elements (a plain stack; they
//     are only ever pushed and popped), and for every cell the nearest
//     boundary above it (`sbD`, `sbL`, `sbB`, `sbT`);
//   * the elements that stop the `<li>` walk and those that decide
//     "reset the insertion mode" (stacks with lazy deletion).
//
// With these, "X is in scope" is `boundaryTop === X || boundaryTop ===
// X.sb`, and so on — constant time, same answers as the walk.

function Cell(node, tok, name, ns, flags) {
  this.node = node;
  this.tok = tok;
  this.name = name;
  this.ns = ns;
  this.flags = flags;
  this.key = ns === NS_HTML ? name : '\0' + name;
  this.prev = null;
  this.next = null;
  this.namePrev = null;
  this.nameNext = null;
  this.spPrev = null;
  this.spNext = null;
  this.spBefore = null;
  this.sbD = null;
  this.sbL = null;
  this.sbB = null;
  this.sbT = null;
  this.lastHtml = null;
  this.afe = null;
  this.alive = false;
  this.inertTemplate = false;
}

function lastOf(arr) {
  return arr.length > 0 ? arr[arr.length - 1] : null;
}

function dropBoundary(arr, cell) {
  if (arr[arr.length - 1] === cell) {
    arr.pop();
    return;
  }
  const i = arr.lastIndexOf(cell);
  if (i >= 0) arr.splice(i, 1);
}

function hasNamedAttr(tok, name) {
  const attrs = tok.attrs;
  for (let k = 0; k < attrs.length; k++) if (attrs[k].name === name) return true;
  return false;
}

function attrValue(tok, name) {
  const attrs = tok.attrs;
  for (let k = 0; k < attrs.length; k++) if (attrs[k].name === name) return attrs[k].value;
  return null;
}

function isHiddenInput(tok) {
  const type = attrValue(tok, 'type');
  return type !== null && asciiLower(type) === 'hidden';
}

function TreeBuilder(srcLength, context, options) {
  this.srcLength = srcLength;
  this.rootNode = null;
  // Fragment context ({ name, ns, flags }) or null for a document.
  this.ctx = null;
  this.doc = { type: 'fragment', children: [], loc: { start: 0, end: srcLength } };

  // Stack of open elements.
  this.top = null;
  this.bottom = null;
  this.size = 0;
  this.nameTop = new Map();
  this.spTop = null;
  this.spBottom = null;
  this.lStack = [];
  this.mStack = [];
  this.bD = [];
  this.bL = [];
  this.bB = [];
  this.bT = [];

  // List of active formatting elements: a doubly linked list plus, per
  // marker scope, indexes by tag name and by (name, attributes).
  this.afeTail = null;
  this.afeScopes = [{ names: new Map(), noah: new Map() }];

  this.mode = M_INITIAL;
  this.originalMode = M_INITIAL;
  this.templateModes = [];
  this.headNode = null;
  this.headTok = null;
  this.formCell = null;
  this.framesetOk = true;
  this.foster = false;
  this.quirks = false;
  this.allowShadowRoots = true;
  this.inertDepth = 0;
  this.skipLF = false;

  // Per-token state.
  this.curStart = 0;
  this.curEnd = 0;
  this.curIsEnd = false;
  this.curName = '';
  // Outputs read by the tokenizer after each start tag.
  this.tokState = T_DATA;
  this.ack = false;
  this.initialTokState = T_DATA;

  // The context in the form `options.context` accepts, recorded on the
  // parsed fragment so it can be serialized for the same context.
  this.contextSpec = '#document';
  if (context !== null) {
    if ((context.ns === NS_HTML && !context.insideForm) ||
        (context.ns === NS_SVG && context.name === 'svg') ||
        (context.ns === NS_MATHML && context.name === 'math')) {
      this.contextSpec = context.name;
    } else {
      const attrs = Object.create(null);
      for (const a of context.attrs) attrs[a.name] = a.value;
      this.contextSpec = { tag: context.name, namespace: context.ns, attrs, insideForm: !!context.insideForm };
    }
    this.ctx = {
      name: context.name,
      ns: context.ns,
      flags: context.ns === NS_HTML
        ? (HTML_FLAGS.get(context.name) || 0)
        : foreignFlags(context.ns, context.name, context.attrs),
    };
    this.quirks = !!(options && options.quirks);
    this.allowShadowRoots = !!(options && options.allowDeclarativeShadowRoots);
    const rootTok = this.impliedToken('html');
    const root = this.makeNode(rootTok, 'html', NS_HTML, 'html');
    this.rootNode = root;
    this.push(new Cell(root, rootTok, 'html', NS_HTML, HTML_FLAGS.get('html')));
    if (context.ns === NS_HTML) {
      const name = context.name;
      if (name === 'template') {
        this.templateModes.push(M_IN_TEMPLATE);
        // The contents of a template are inert.
        this.inertDepth = 1;
      }
      // The form element pointer starts at the context's nearest form
      // ancestor: inside a form, a nested <form> tag is ignored.
      if (name === 'form' || context.insideForm) {
        this.formCell = new Cell(null, null, 'form', NS_HTML, 0);
      }
      if (name === 'title' || name === 'textarea') this.initialTokState = T_RCDATA;
      else if (name === 'style' || name === 'xmp' || name === 'iframe' ||
               name === 'noembed' || name === 'noframes' || name === 'noscript') {
        this.initialTokState = T_RAWTEXT;
      } else if (name === 'script') this.initialTokState = T_SCRIPT;
      else if (name === 'plaintext') this.initialTokState = T_PLAINTEXT;
    }
    this.resetMode();
  } else if (options && options.allowDeclarativeShadowRoots === false) {
    this.allowShadowRoots = false;
  }
}

const TB = TreeBuilder.prototype;

TB.result = function () {
  if (this.ctx === null) {
    this.doc.context = '#document';
    return this.doc;
  }
  return {
    type: 'fragment',
    children: this.rootNode.children,
    loc: { start: 0, end: this.srcLength },
    context: this.contextSpec,
  };
};

TB.impliedToken = function (name) {
  return {
    type: 'start', start: this.curStart, end: this.curStart,
    tagName: name, tagRaw: name, attrs: [], implied: true,
  };
};

TB.makeNode = function (tok, name, ns, adjustedName) {
  const attrs = Object.create(null);
  const list = tok.attrs;
  for (let k = 0; k < list.length; k++) attrs[list[k].name] = list[k].value;
  const node = {
    type: 'element',
    tag: name,
    tagRaw: tok.tagRaw,
    attrs,
    attrList: list.slice(),
    children: [],
    loc: { start: tok.start, end: tok.end },
    [PARENT]: null,
  };
  if (ns !== NS_HTML) {
    node.namespace = ns;
    node.name = adjustedName;
  }
  if (tok.implied) node.implied = true;
  return node;
};

// --- stack primitives ---

TB.push = function (c) {
  const t = this.top;
  c.prev = t;
  c.next = null;
  if (t !== null) t.next = c; else this.bottom = c;
  this.top = c;
  this.size++;
  c.alive = true;
  c.lastHtml = c.ns === NS_HTML ? c : (t !== null ? t.lastHtml : null);
  const nt = this.nameTop.get(c.key);
  if (nt !== undefined) {
    c.namePrev = nt;
    nt.nameNext = c;
  }
  this.nameTop.set(c.key, c);
  c.spBefore = this.spTop;
  c.sbD = lastOf(this.bD);
  c.sbL = lastOf(this.bL);
  c.sbB = lastOf(this.bB);
  c.sbT = lastOf(this.bT);
  const f = c.flags;
  if (f & F_SPECIAL) {
    c.spPrev = this.spTop;
    if (this.spTop !== null) this.spTop.spNext = c; else this.spBottom = c;
    this.spTop = c;
    if (f & F_LSTOP) this.lStack.push(c);
    if (f & F_MODE) this.mStack.push(c);
    if (f & F_SCOPE) {
      this.bD.push(c);
      this.bL.push(c);
      this.bB.push(c);
    } else {
      if (f & F_LIST) this.bL.push(c);
      if (f & F_BUTTON) this.bB.push(c);
    }
    if (f & F_TSCOPE) this.bT.push(c);
  }
};

TB.unlink = function (c) {
  const p = c.prev;
  const nx = c.next;
  if (p !== null) p.next = nx; else this.bottom = nx;
  if (nx !== null) nx.prev = p; else this.top = p;
  this.size--;
  c.alive = false;
  const np = c.namePrev;
  const nn = c.nameNext;
  if (np !== null) np.nameNext = nn;
  if (nn !== null) nn.namePrev = np;
  else if (np !== null) this.nameTop.set(c.key, np);
  else this.nameTop.delete(c.key);
  const f = c.flags;
  if (f & F_SPECIAL) {
    const sp = c.spPrev;
    const sn = c.spNext;
    if (sp !== null) sp.spNext = sn; else this.spBottom = sn;
    if (sn !== null) sn.spPrev = sp; else this.spTop = sp;
    if (f & F_SCOPE) {
      dropBoundary(this.bD, c);
      dropBoundary(this.bL, c);
      dropBoundary(this.bB, c);
    } else {
      if (f & F_LIST) dropBoundary(this.bL, c);
      if (f & F_BUTTON) dropBoundary(this.bB, c);
    }
    if (f & F_TSCOPE) dropBoundary(this.bT, c);
    // Removal from the middle is cleaned up lazily by lTop / mTop.
    if ((f & F_LSTOP) && this.lStack[this.lStack.length - 1] === c) this.lStack.pop();
    if ((f & F_MODE) && this.mStack[this.mStack.length - 1] === c) this.mStack.pop();
  }
  if (c.inertTemplate) this.inertDepth--;
};

// Source offset at which an element being closed ends: the end of the
// current token when it is that element's end tag, its start otherwise.
TB.closeOffset = function (c) {
  return this.curIsEnd && this.curName === c.name ? this.curEnd : this.curStart;
};

TB.pop = function () {
  this.remove(this.top);
};

TB.remove = function (c) {
  const end = this.closeOffset(c);
  if (end > c.node.loc.end) c.node.loc.end = end;
  this.unlink(c);
};

TB.popUntilCell = function (c) {
  while (this.top !== c) this.pop();
  this.pop();
};

TB.popUntilName = function (name) {
  this.popUntilCell(this.nameTop.get(name));
};

TB.resolveSpecial = function (p) {
  while (p !== null && !p.alive) p = p.spBefore;
  return p;
};

TB.lTop = function () {
  const s = this.lStack;
  while (!s[s.length - 1].alive) s.pop();
  return s[s.length - 1];
};

TB.mTop = function () {
  const s = this.mStack;
  while (!s[s.length - 1].alive) s.pop();
  return s[s.length - 1];
};

// --- scope queries ---

TB.cellInScope = function (c) {
  if (!c.alive) return false;
  const b = lastOf(this.bD);
  return b === c || b === c.sbD;
};

TB.inScope = function (name) {
  const c = this.nameTop.get(name);
  if (c === undefined) return false;
  const b = lastOf(this.bD);
  return b === c || b === c.sbD;
};

TB.inListScope = function (name) {
  const c = this.nameTop.get(name);
  if (c === undefined) return false;
  const b = lastOf(this.bL);
  return b === c || b === c.sbL;
};

TB.inButtonScope = function (name) {
  const c = this.nameTop.get(name);
  if (c === undefined) return false;
  const b = lastOf(this.bB);
  return b === c || b === c.sbB;
};

TB.inTableScope = function (name) {
  const c = this.nameTop.get(name);
  if (c === undefined) return false;
  const b = lastOf(this.bT);
  return b === c || b === c.sbT;
};

TB.parsingTemplate = function () {
  return this.nameTop.has('template') ||
    (this.ctx !== null && this.ctx.ns === NS_HTML && this.ctx.name === 'template');
};

// --- node insertion ---

TB.detach = function (node) {
  const p = node[PARENT];
  if (p === null || p === undefined) return;
  const kids = p.children;
  const i = kids.lastIndexOf(node);
  if (i >= 0) kids.splice(i, 1);
  node[PARENT] = null;
};

// "Appropriate place for inserting a node" for the target cell: sets
// placeParent / placeRef (insert before placeRef, or append when null).
TB.findPlace = function (target) {
  let parent = target.node;
  let ref = null;
  if (this.foster && (target.flags & F_TABLEISH)) {
    const bt = lastOf(this.bT);
    if (bt.name === 'template') {
      parent = bt.node;
    } else if (bt.name === 'table') {
      const tp = bt.node[PARENT];
      if (tp !== null && tp !== undefined) {
        parent = tp;
        ref = bt.node;
      } else {
        parent = bt.prev.node;
      }
    } else {
      parent = this.bottom.node;
    }
  }
  this.placeParent = parent;
  this.placeRef = ref;
};

TB.placeNode = function (node, target) {
  this.findPlace(target);
  const parent = this.placeParent;
  const ref = this.placeRef;
  if (ref === null) {
    parent.children.push(node);
  } else {
    const kids = parent.children;
    const i = kids.lastIndexOf(ref);
    if (i < 0) kids.push(node); else kids.splice(i, 0, node);
  }
  if (node.type === 'element') node[PARENT] = parent;
};

TB.insertElement = function (tok, name) {
  const node = this.makeNode(tok, name, NS_HTML, name);
  this.placeNode(node, this.top);
  const cell = new Cell(node, tok, name, NS_HTML, HTML_FLAGS.get(name) || 0);
  this.push(cell);
  return cell;
};

TB.insertImplied = function (name) {
  return this.insertElement(this.impliedToken(name), name);
};

TB.insertForeign = function (tok, name, ns) {
  const attrs = tok.attrs;
  for (let k = 0; k < attrs.length; k++) {
    const a = attrs[k];
    if (ns === NS_SVG) {
      const adjusted = SVG_ATTR_NAMES.get(a.name);
      if (adjusted !== undefined) a.adjustedName = adjusted;
    } else if (a.name === 'definitionurl') {
      a.adjustedName = 'definitionURL';
    }
  }
  const adjustedName = ns === NS_SVG ? (SVG_TAG_NAMES.get(name) || name) : name;
  const node = this.makeNode(tok, name, ns, adjustedName);
  this.placeNode(node, this.top);
  const cell = new Cell(node, tok, name, ns, foreignFlags(ns, name, attrs));
  this.push(cell);
  tok.ns = ns;
  return cell;
};

TB.insertText = function (text, s, e) {
  if (text === '') return;
  this.findPlace(this.top);
  const kids = this.placeParent.children;
  const ref = this.placeRef;
  if (ref === null) {
    const last = kids.length > 0 ? kids[kids.length - 1] : null;
    if (last !== null && last.type === 'text') {
      last.value += text;
      last.loc.end = e;
    } else {
      kids.push({ type: 'text', value: text, loc: { start: s, end: e } });
    }
    return;
  }
  let i = kids.lastIndexOf(ref);
  if (i < 0) i = kids.length;
  const prev = i > 0 ? kids[i - 1] : null;
  if (prev !== null && prev.type === 'text') {
    prev.value += text;
    prev.loc.end = e;
  } else {
    kids.splice(i, 0, { type: 'text', value: text, loc: { start: s, end: e } });
  }
};

TB.commentNode = function (tok) {
  return { type: 'comment', value: tok.value, loc: { start: tok.start, end: tok.end } };
};

TB.insertComment = function (tok) {
  this.placeNode(this.commentNode(tok), this.top);
};

// --- list of active formatting elements ---

function noahKey(name, tok) {
  const attrs = tok.attrs;
  if (attrs.length === 0) return name;
  const parts = [];
  for (let k = 0; k < attrs.length; k++) parts.push(attrs[k].name + '\0' + attrs[k].value);
  parts.sort();
  return name + '\0' + parts.join('\0');
}

TB.afeLink = function (entry, after) {
  if (after === null) {
    // Append at the end.
    entry.prev = this.afeTail;
    entry.next = null;
    if (this.afeTail !== null) this.afeTail.next = entry;
    this.afeTail = entry;
    return;
  }
  const nx = after.next;
  entry.prev = after;
  entry.next = nx;
  after.next = entry;
  if (nx !== null) nx.prev = entry; else this.afeTail = entry;
};

TB.afeRegister = function (entry) {
  const scope = lastOf(this.afeScopes);
  const key = noahKey(entry.name, entry.tok);
  let family = scope.noah.get(key);
  if (family === undefined) {
    family = [];
    scope.noah.set(key, family);
  }
  entry.family = family;
  family.push(entry);
  let named = scope.names.get(entry.name);
  if (named === undefined) {
    named = [];
    scope.names.set(entry.name, named);
  }
  named.push(entry);
};

TB.afePush = function (cell) {
  const scope = lastOf(this.afeScopes);
  // Noah's Ark clause: at most three entries with the same name and
  // attributes after the last marker; the earliest is dropped.
  const family = scope.noah.get(noahKey(cell.name, cell.tok));
  if (family !== undefined && family.length >= 3) this.afeRemove(family[0]);
  const entry = {
    marker: false, cell, tok: cell.tok, name: cell.name,
    prev: null, next: null, inList: true, family: null,
  };
  this.afeLink(entry, null);
  this.afeRegister(entry);
  cell.afe = entry;
};

TB.afeRemove = function (entry) {
  if (!entry.inList) return;
  entry.inList = false;
  const p = entry.prev;
  const nx = entry.next;
  if (p !== null) p.next = nx;
  if (nx !== null) nx.prev = p; else this.afeTail = p;
  const family = entry.family;
  if (family !== null) {
    const i = family.indexOf(entry);
    if (i >= 0) family.splice(i, 1);
  }
};

TB.afeMarker = function () {
  const entry = { marker: true, cell: null, tok: null, name: '', prev: null, next: null, inList: true, family: null };
  this.afeLink(entry, null);
  this.afeScopes.push({ names: new Map(), noah: new Map() });
};

TB.afeClearToMarker = function () {
  let e = this.afeTail;
  while (e !== null) {
    const p = e.prev;
    e.inList = false;
    if (p !== null) p.next = null;
    this.afeTail = p;
    if (e.marker) {
      this.afeScopes.pop();
      return;
    }
    e = p;
  }
  this.afeScopes[0] = { names: new Map(), noah: new Map() };
};

// The last entry after the last marker with the given tag name.
TB.afeLastNamed = function (name) {
  const named = lastOf(this.afeScopes).names.get(name);
  if (named === undefined) return null;
  while (named.length > 0 && !named[named.length - 1].inList) named.pop();
  return named.length > 0 ? named[named.length - 1] : null;
};

TB.reconstruct = function () {
  let e = this.afeTail;
  if (e === null || e.marker || e.cell.alive) return;
  while (e.prev !== null && !e.prev.marker && !e.prev.cell.alive) e = e.prev;
  for (; e !== null; e = e.next) {
    const cell = this.insertElement(e.tok, e.name);
    e.cell = cell;
    cell.afe = e;
  }
};

// --- common tree-construction steps ---

TB.impliedEnd = function (except) {
  for (;;) {
    const t = this.top;
    if (!(t.flags & F_IMPLIED) || t.name === except) return;
    this.pop();
  }
};

TB.impliedEndThoroughly = function () {
  while (this.top.flags & (F_IMPLIED | F_IMPLIED_ALL)) this.pop();
};

TB.closeP = function () {
  this.impliedEnd('p');
  this.popUntilName('p');
};

TB.rawText = function (tok, name, state) {
  this.insertElement(tok, name);
  this.tokState = state;
  this.originalMode = this.mode;
  this.mode = M_TEXT;
};

TB.clearToTableContext = function () {
  while (!(this.top.flags & F_TSCOPE)) this.pop();
};

TB.clearToTableBodyContext = function () {
  for (;;) {
    const t = this.top;
    if (t.ns === NS_HTML && (TABLE_SECTION_TAGS.has(t.name) || t.name === 'template' || t.name === 'html')) return;
    this.pop();
  }
};

TB.clearToTableRowContext = function () {
  for (;;) {
    const t = this.top;
    if (t.ns === NS_HTML && (t.name === 'tr' || t.name === 'template' || t.name === 'html')) return;
    this.pop();
  }
};

TB.closeCell = function () {
  this.impliedEnd(null);
  while (this.top !== this.bottom) {
    const c = this.top;
    this.pop();
    if (c.ns === NS_HTML && (c.name === 'td' || c.name === 'th')) break;
  }
  this.afeClearToMarker();
  this.mode = M_IN_ROW;
};

TB.closeCaption = function () {
  this.impliedEnd(null);
  this.popUntilName('caption');
  this.afeClearToMarker();
  this.mode = M_IN_TABLE;
};

TB.endTemplate = function () {
  if (!this.nameTop.has('template')) return;
  this.impliedEndThoroughly();
  this.popUntilName('template');
  this.afeClearToMarker();
  this.templateModes.pop();
  this.resetMode();
};

TB.resetMode = function () {
  const m = this.mTop();
  let name;
  let last = false;
  if (m === this.bottom) {
    last = true;
    if (this.ctx !== null) name = this.ctx.ns === NS_HTML ? this.ctx.name : '';
    else name = 'html';
  } else {
    name = m.name;
  }
  switch (name) {
    case 'td': case 'th':
      if (!last) { this.mode = M_IN_CELL; return; }
      break;
    case 'tr': this.mode = M_IN_ROW; return;
    case 'tbody': case 'thead': case 'tfoot': this.mode = M_IN_TABLE_BODY; return;
    case 'caption': this.mode = M_IN_CAPTION; return;
    case 'colgroup': this.mode = M_IN_COLUMN_GROUP; return;
    case 'table': this.mode = M_IN_TABLE; return;
    case 'template': this.mode = lastOf(this.templateModes); return;
    case 'head':
      if (!last) { this.mode = M_IN_HEAD; return; }
      break;
    case 'body': this.mode = M_IN_BODY; return;
    case 'frameset': this.mode = M_IN_FRAMESET; return;
    case 'html': this.mode = this.headNode === null ? M_BEFORE_HEAD : M_AFTER_HEAD; return;
    default: break;
  }
  this.mode = M_IN_BODY;
};

// Merge the attributes of a repeated <html> / <body> start tag into the
// existing element: only attributes it does not have yet are added.
TB.mergeAttrs = function (tok, node) {
  tok.merged = true;
  const attrs = tok.attrs;
  for (let k = 0; k < attrs.length; k++) {
    const a = attrs[k];
    if (a.name in node.attrs) {
      a.ignored = true;
    } else {
      node.attrs[a.name] = a.value;
      node.attrList.push(a);
    }
  }
};

TB.anyOtherEnd = function (name) {
  const c = this.nameTop.get(name);
  if (c === undefined) return;
  // The walk from the current node finds `c` before any special
  // element iff no special element is open below it.
  const s = this.spTop;
  if (c.flags & F_SPECIAL) {
    if (s !== c) return;
  } else if (this.resolveSpecial(c.spBefore) !== s) {
    return;
  }
  this.impliedEnd(name);
  this.popUntilCell(c);
};

TB.adoption = function (name) {
  const cur = this.top;
  if (cur.ns === NS_HTML && cur.name === name && !(cur.afe !== null && cur.afe.inList)) {
    this.pop();
    return;
  }
  // The standard bounds this loop at eight iterations.
  for (let outer = 0; outer < 8; outer++) {
    const fe = this.afeLastNamed(name);
    if (fe === null) {
      this.anyOtherEnd(name);
      return;
    }
    const feCell = fe.cell;
    if (!feCell.alive) {
      this.afeRemove(fe);
      return;
    }
    if (!this.cellInScope(feCell)) return;
    // Furthest block: the first special element below the formatting
    // element.
    const sp = this.resolveSpecial(feCell.spBefore);
    const fb = sp !== null ? sp.spNext : this.spBottom;
    if (fb === null) {
      this.popUntilCell(feCell);
      this.afeRemove(fe);
      return;
    }
    const ca = feCell.prev;
    let bookmark = null;
    let lastNode = fb.node;
    let walk = fb.prev;
    let counter = 0;
    for (;;) {
      counter++;
      const cell = walk;
      walk = cell.prev;
      if (cell === feCell) break;
      const e = cell.afe;
      let inList = e !== null && e.inList && e.cell === cell;
      if (counter > 3 && inList) {
        this.afeRemove(e);
        inList = false;
      }
      if (!inList) {
        this.remove(cell);
        continue;
      }
      const clone = this.makeNode(cell.tok, cell.name, NS_HTML, cell.name);
      cell.node.loc.end = this.curStart;
      cell.node = clone;
      if (bookmark === null) bookmark = e;
      this.detach(lastNode);
      clone.children.push(lastNode);
      lastNode[PARENT] = clone;
      lastNode = clone;
    }
    this.detach(lastNode);
    this.placeNode(lastNode, ca);

    const newNode = this.makeNode(fe.tok, feCell.name, NS_HTML, feCell.name);
    const fbNode = fb.node;
    const kids = fbNode.children;
    newNode.children = kids;
    for (let k = 0; k < kids.length; k++) {
      if (kids[k].type === 'element') kids[k][PARENT] = newNode;
    }
    fbNode.children = [newNode];
    newNode[PARENT] = fbNode;

    const newCell = new Cell(newNode, fe.tok, feCell.name, NS_HTML, feCell.flags);
    const newEntry = {
      marker: false, cell: newCell, tok: fe.tok, name: feCell.name,
      prev: null, next: null, inList: true, family: null,
    };
    newCell.afe = newEntry;
    this.afeLink(newEntry, bookmark !== null ? bookmark : fe);
    this.afeRemove(fe);
    this.afeRegister(newEntry);

    // Replace the formatting element in the stack: the new element goes
    // immediately below the furthest block.
    const namePrev = feCell.namePrev;
    const nameNext = feCell.nameNext;
    this.remove(feCell);
    let pred = null;
    for (let c = fb.prev; c !== null && c !== ca; c = c.prev) {
      if (c.key === newCell.key) { pred = c; break; }
    }
    const nx = fb.next;
    newCell.prev = fb;
    newCell.next = nx;
    fb.next = newCell;
    if (nx !== null) nx.prev = newCell; else this.top = newCell;
    this.size++;
    newCell.alive = true;
    newCell.lastHtml = newCell;
    newCell.spBefore = fb;
    newCell.sbD = (fb.flags & F_SCOPE) ? fb : fb.sbD;
    newCell.sbL = (fb.flags & (F_SCOPE | F_LIST)) ? fb : fb.sbL;
    newCell.sbB = (fb.flags & (F_SCOPE | F_BUTTON)) ? fb : fb.sbB;
    newCell.sbT = (fb.flags & F_TSCOPE) ? fb : fb.sbT;
    let after = pred;
    let before;
    if (after === null) {
      after = namePrev;
      before = after !== null ? after.nameNext : nameNext;
    } else {
      before = after.nameNext;
    }
    newCell.namePrev = after;
    newCell.nameNext = before;
    if (after !== null) after.nameNext = newCell;
    if (before !== null) before.namePrev = newCell; else this.nameTop.set(newCell.key, newCell);
  }
};

// --- token entry points ---

TB.adjustedCurrent = function () {
  return this.ctx !== null && this.size === 1 ? this.ctx : this.top;
};

// True when character tokens are currently handled by the rules for
// foreign content (U+0000 becomes U+FFFD rather than being dropped).
TB.charsAreForeign = function () {
  const acn = this.adjustedCurrent();
  return acn !== null && acn.ns !== NS_HTML && !(acn.flags & (F_MTIP | F_HIP));
};

// True when `<![CDATA[` starts a CDATA section. The standard's wording
// is "the adjusted current node is not an element in the HTML
// namespace"; every browser engine (and parse5) additionally excludes
// HTML and MathML text integration points, so that
// `<svg><foreignObject><![CDATA[…` is a bogus comment ending at the
// first `>`. The engines' behaviour decides what executes, so it is
// what is implemented here.
TB.cdataAllowed = function () {
  return this.charsAreForeign();
};

TB.startTag = function (tok) {
  this.skipLF = false;
  this.curStart = tok.start;
  this.curEnd = tok.end;
  this.curIsEnd = false;
  this.curName = tok.tagName;
  this.ack = false;
  this.tokState = T_DATA;
  if (this.inertDepth > 0) tok.inert = true;
  const name = tok.tagName;
  const acn = this.adjustedCurrent();
  if (acn === null || acn.ns === NS_HTML ||
      ((acn.flags & F_MTIP) && name !== 'mglyph' && name !== 'malignmark') ||
      (acn.ns === NS_MATHML && acn.name === 'annotation-xml' && name === 'svg') ||
      (acn.flags & F_HIP)) {
    this.startHtml(tok, name);
  } else {
    this.startForeign(tok, name, acn);
  }
};

TB.startHtml = function (tok, name) {
  while (this.startByMode(tok, name)) { /* reprocess in the new mode */ }
};

TB.startForeign = function (tok, name, acn) {
  if (BREAKOUT_TAGS.has(name) ||
      (name === 'font' && (hasNamedAttr(tok, 'color') || hasNamedAttr(tok, 'face') || hasNamedAttr(tok, 'size')))) {
    for (;;) {
      const t = this.top;
      if (t.ns === NS_HTML || (t.flags & (F_MTIP | F_HIP))) break;
      this.pop();
    }
    this.startHtml(tok, name);
    return;
  }
  this.insertForeign(tok, name, acn.ns);
  if (tok.selfClosing) {
    this.ack = true;
    this.pop();
  }
};

TB.endTag = function (tok) {
  this.skipLF = false;
  this.curStart = tok.start;
  this.curEnd = tok.end;
  this.curIsEnd = true;
  this.curName = tok.tagName;
  const name = tok.tagName;
  const acn = this.adjustedCurrent();
  if (acn === null || acn.ns === NS_HTML) {
    this.endHtml(tok, name);
    return;
  }
  // Rules for foreign content.
  if (name === 'br' || name === 'p') {
    for (;;) {
      const t = this.top;
      if (t.ns === NS_HTML || (t.flags & (F_MTIP | F_HIP))) break;
      this.pop();
    }
    this.endHtml(tok, name);
    return;
  }
  if (this.top === this.bottom) return;
  // The walk up through the foreign elements below the nearest HTML
  // element: a match there closes it, otherwise the HTML rules apply.
  const c = this.nameTop.get('\0' + name);
  if (c !== undefined && c.lastHtml === this.top.lastHtml) {
    this.popUntilCell(c);
    return;
  }
  this.endHtml(tok, name);
};

TB.endHtml = function (tok, name) {
  while (this.endByMode(tok, name)) { /* reprocess in the new mode */ }
};

TB.comment = function (tok) {
  this.skipLF = false;
  this.curStart = tok.start;
  this.curEnd = tok.end;
  this.curIsEnd = false;
  if (this.top === null) {
    this.doc.children.push(this.commentNode(tok));
    return;
  }
  const acn = this.adjustedCurrent();
  if (acn.ns === NS_HTML) {
    switch (this.mode) {
      case M_INITIAL: case M_BEFORE_HTML: case M_AFTER_AFTER_BODY: case M_AFTER_AFTER_FRAMESET:
        this.doc.children.push(this.commentNode(tok));
        return;
      case M_AFTER_BODY:
        this.bottom.node.children.push(this.commentNode(tok));
        return;
      default:
        break;
    }
  }
  this.insertComment(tok);
};

TB.doctype = function (tok) {
  this.skipLF = false;
  this.curStart = tok.start;
  this.curEnd = tok.end;
  this.curIsEnd = false;
  if (this.mode !== M_INITIAL || this.ctx !== null) return;
  this.doc.children.push({
    type: 'doctype',
    value: tok.value,
    name: tok.name === null ? '' : tok.name,
    publicId: tok.publicId === null ? '' : tok.publicId,
    systemId: tok.systemId === null ? '' : tok.systemId,
    loc: { start: tok.start, end: tok.end },
  });
  this.quirks = doctypeIsQuirky(tok);
  this.mode = M_BEFORE_HTML;
};

// A run of character tokens (the text between two non-character
// tokens). U+0000 is still present: what happens to it depends on
// where the characters are processed.
TB.chars = function (text, s, e) {
  if (this.skipLF) {
    this.skipLF = false;
    if (text.charCodeAt(0) === 10) {
      text = text.slice(1);
      if (text === '') return;
    }
  }
  this.curStart = s;
  this.curEnd = e;
  this.curIsEnd = false;
  if (this.charsAreForeign()) {
    text = replaceNul(text);
    this.insertText(text, s, e);
    if (this.framesetOk && NON_WS_RE.test(text)) this.framesetOk = false;
    return;
  }
  for (;;) {
    switch (this.mode) {
      case M_IN_BODY: case M_IN_CAPTION: case M_IN_CELL: case M_IN_TEMPLATE:
        this.charsInBody(text, s, e);
        return;
      case M_TEXT:
        this.insertText(text, s, e);
        return;
      case M_IN_TABLE: case M_IN_TABLE_BODY: case M_IN_ROW: {
        const t = this.top;
        if (t.ns === NS_HTML && ((t.flags & F_TABLEISH) || t.name === 'template')) {
          // "In table text": the whole run is foster-parented when it
          // contains anything but whitespace.
          if (text.indexOf('\0') >= 0) {
            text = text.replace(NUL_RE_G, '');
            if (text === '') return;
          }
          if (!NON_WS_RE.test(text)) {
            this.insertText(text, s, e);
            return;
          }
        }
        this.foster = true;
        this.charsInBody(text, s, e);
        this.foster = false;
        return;
      }
      case M_INITIAL: case M_BEFORE_HTML: case M_BEFORE_HEAD: {
        const k = leadingWsLength(text);
        if (k === text.length) return;
        if (k > 0) text = text.slice(k);
        if (this.mode === M_INITIAL) {
          this.quirks = true;
          this.mode = M_BEFORE_HTML;
        } else if (this.mode === M_BEFORE_HTML) {
          this.createHtml(null);
        } else {
          this.createHead(null);
        }
        continue;
      }
      case M_IN_HEAD: case M_AFTER_HEAD: {
        const k = leadingWsLength(text);
        if (k > 0) this.insertText(text.slice(0, k), s, e);
        if (k === text.length) return;
        if (k > 0) text = text.slice(k);
        if (this.mode === M_IN_HEAD) {
          this.pop();
          this.mode = M_AFTER_HEAD;
        } else {
          this.insertImplied('body');
          this.framesetOk = true;
          this.mode = M_IN_BODY;
        }
        continue;
      }
      case M_IN_COLUMN_GROUP: {
        const k = leadingWsLength(text);
        if (k > 0) this.insertText(text.slice(0, k), s, e);
        if (k === text.length) return;
        if (k > 0) text = text.slice(k);
        if (!(this.top.ns === NS_HTML && this.top.name === 'colgroup')) {
          // Every non-whitespace character is ignored on its own.
          this.insertText(text.replace(NON_WS_RE_G, ''), s, e);
          return;
        }
        this.pop();
        this.mode = M_IN_TABLE;
        continue;
      }
      case M_AFTER_BODY: case M_AFTER_AFTER_BODY: {
        const k = leadingWsLength(text);
        if (k > 0) this.charsInBody(text.slice(0, k), s, e);
        if (k === text.length) return;
        if (k > 0) text = text.slice(k);
        this.mode = M_IN_BODY;
        continue;
      }
      case M_IN_FRAMESET: case M_AFTER_FRAMESET:
        this.insertText(text.replace(NON_WS_RE_G, ''), s, e);
        return;
      default: {
        // After after frameset: whitespace uses the "in body" rules,
        // everything else is ignored.
        const ws = text.replace(NON_WS_RE_G, '');
        if (ws !== '') this.charsInBody(ws, s, e);
        return;
      }
    }
  }
};

TB.charsInBody = function (text, s, e) {
  if (text.indexOf('\0') >= 0) {
    text = text.replace(NUL_RE_G, '');
    if (text === '') return;
  }
  this.reconstruct();
  this.insertText(text, s, e);
  if (this.framesetOk && NON_WS_RE.test(text)) this.framesetOk = false;
};

TB.createHtml = function (tok) {
  const t = tok === null ? this.impliedToken('html') : tok;
  const node = this.makeNode(t, 'html', NS_HTML, 'html');
  this.doc.children.push(node);
  node[PARENT] = this.doc;
  this.push(new Cell(node, t, 'html', NS_HTML, HTML_FLAGS.get('html')));
  this.mode = M_BEFORE_HEAD;
};

TB.createHead = function (tok) {
  const t = tok === null ? this.impliedToken('head') : tok;
  const cell = this.insertElement(t, 'head');
  this.headNode = cell.node;
  this.headTok = t;
  this.mode = M_IN_HEAD;
};

TB.eof = function (pos) {
  this.skipLF = false;
  this.curStart = pos;
  this.curEnd = pos;
  this.curIsEnd = false;
  this.curName = '';
  for (;;) {
    switch (this.mode) {
      case M_INITIAL:
        this.quirks = true;
        this.mode = M_BEFORE_HTML;
        continue;
      case M_BEFORE_HTML:
        this.createHtml(null);
        continue;
      case M_BEFORE_HEAD:
        this.createHead(null);
        continue;
      case M_IN_HEAD:
        this.pop();
        this.mode = M_AFTER_HEAD;
        continue;
      case M_AFTER_HEAD:
        this.insertImplied('body');
        this.mode = M_IN_BODY;
        continue;
      case M_TEXT:
        this.pop();
        this.mode = this.originalMode;
        continue;
      case M_IN_BODY: case M_IN_TABLE: case M_IN_CAPTION: case M_IN_COLUMN_GROUP:
      case M_IN_TABLE_BODY: case M_IN_ROW: case M_IN_CELL: case M_IN_TEMPLATE:
        if (this.templateModes.length > 0 && this.nameTop.has('template')) {
          this.popUntilName('template');
          this.afeClearToMarker();
          this.templateModes.pop();
          this.resetMode();
          continue;
        }
        break;
      default:
        break;
    }
    break;
  }
  while (this.top !== null) this.pop();
};

// --- insertion modes: start tags (return true to reprocess) ---

TB.startByMode = function (tok, name) {
  switch (this.mode) {
    case M_IN_BODY: return this.startInBody(tok, name);
    case M_INITIAL:
      this.quirks = true;
      this.mode = M_BEFORE_HTML;
      return true;
    case M_BEFORE_HTML:
      if (name === 'html') {
        this.createHtml(tok);
        return false;
      }
      this.createHtml(null);
      return true;
    case M_BEFORE_HEAD:
      if (name === 'html') return this.startInBody(tok, name);
      if (name === 'head') {
        this.createHead(tok);
        return false;
      }
      this.createHead(null);
      return true;
    case M_IN_HEAD: return this.startInHead(tok, name);
    case M_AFTER_HEAD: return this.startAfterHead(tok, name);
    case M_TEXT:
      tok.ignored = true;
      return false;
    case M_IN_TABLE: return this.startInTable(tok, name);
    case M_IN_CAPTION:
      if (TABLE_STRUCTURE_TAGS.has(name)) {
        if (!this.inTableScope('caption')) {
          tok.ignored = true;
          return false;
        }
        this.closeCaption();
        return true;
      }
      return this.startInBody(tok, name);
    case M_IN_COLUMN_GROUP:
      if (name === 'html') return this.startInBody(tok, name);
      if (name === 'col') {
        this.insertElement(tok, name);
        this.pop();
        this.ack = true;
        return false;
      }
      if (name === 'template') return this.startInHead(tok, name);
      if (!(this.top.ns === NS_HTML && this.top.name === 'colgroup')) {
        tok.ignored = true;
        return false;
      }
      this.pop();
      this.mode = M_IN_TABLE;
      return true;
    case M_IN_TABLE_BODY: return this.startInTableBody(tok, name);
    case M_IN_ROW: return this.startInRow(tok, name);
    case M_IN_CELL:
      if (TABLE_STRUCTURE_TAGS.has(name)) {
        if (!this.inTableScope('td') && !this.inTableScope('th')) {
          tok.ignored = true;
          return false;
        }
        this.closeCell();
        return true;
      }
      return this.startInBody(tok, name);
    case M_IN_TEMPLATE: {
      if (HEAD_START_TAGS.has(name)) return this.startInHead(tok, name);
      let next;
      switch (name) {
        case 'caption': case 'colgroup': case 'tbody': case 'tfoot': case 'thead':
          next = M_IN_TABLE; break;
        case 'col': next = M_IN_COLUMN_GROUP; break;
        case 'tr': next = M_IN_TABLE_BODY; break;
        case 'td': case 'th': next = M_IN_ROW; break;
        default: next = M_IN_BODY; break;
      }
      this.templateModes[this.templateModes.length - 1] = next;
      this.mode = next;
      return true;
    }
    case M_AFTER_BODY: case M_AFTER_AFTER_BODY:
      if (name === 'html') return this.startInBody(tok, name);
      this.mode = M_IN_BODY;
      return true;
    case M_IN_FRAMESET:
      if (name === 'html') return this.startInBody(tok, name);
      if (name === 'frameset') {
        this.insertElement(tok, name);
        return false;
      }
      if (name === 'frame') {
        this.insertElement(tok, name);
        this.pop();
        this.ack = true;
        return false;
      }
      if (name === 'noframes') return this.startInHead(tok, name);
      tok.ignored = true;
      return false;
    default:
      // After frameset, after after frameset.
      if (name === 'html') return this.startInBody(tok, name);
      if (name === 'noframes') return this.startInHead(tok, name);
      tok.ignored = true;
      return false;
  }
};

TB.startInHead = function (tok, name) {
  switch (name) {
    case 'html':
      return this.startInBody(tok, name);
    case 'base': case 'basefont': case 'bgsound': case 'link': case 'meta':
      this.insertElement(tok, name);
      this.pop();
      this.ack = true;
      return false;
    case 'title':
      this.rawText(tok, name, T_RCDATA);
      return false;
    case 'noscript': case 'noframes': case 'style':
      this.rawText(tok, name, T_RAWTEXT);
      return false;
    case 'script':
      this.rawText(tok, name, T_SCRIPT);
      return false;
    case 'template': {
      this.afeMarker();
      this.framesetOk = false;
      this.mode = M_IN_TEMPLATE;
      this.templateModes.push(M_IN_TEMPLATE);
      const host = this.top;
      const cell = this.insertElement(tok, name);
      // The contents of a template are inert, except when the template
      // is a declarative shadow root (its contents become the host's
      // live shadow tree) or a `for` patch (its contents replace live
      // content); both are treated as live.
      let live = hasNamedAttr(tok, 'for');
      const canHostShadowRoot = this.ctx !== null
        ? (host !== this.bottom || this.ctx.name !== 'html')
        : host !== this.bottom;
      if (!live && this.allowShadowRoots && canHostShadowRoot) {
        const mode = attrValue(tok, 'shadowrootmode');
        if (mode !== null) {
          const m = asciiLower(mode);
          live = m === 'open' || m === 'closed';
        }
      }
      if (!live) {
        cell.inertTemplate = true;
        this.inertDepth++;
      }
      return false;
    }
    case 'head':
      tok.ignored = true;
      return false;
    default:
      this.pop();
      this.mode = M_AFTER_HEAD;
      return true;
  }
};

TB.startAfterHead = function (tok, name) {
  if (name === 'html') return this.startInBody(tok, name);
  if (name === 'body') {
    this.insertElement(tok, name);
    this.framesetOk = false;
    this.mode = M_IN_BODY;
    return false;
  }
  if (name === 'frameset') {
    this.insertElement(tok, name);
    this.mode = M_IN_FRAMESET;
    return false;
  }
  if (HEAD_START_TAGS.has(name)) {
    // Processed inside the (already closed) head element.
    const headCell = new Cell(this.headNode, this.headTok, 'head', NS_HTML, HTML_FLAGS.get('head'));
    this.push(headCell);
    this.startInHead(tok, name);
    const end = this.headNode.loc.end;
    this.remove(headCell);
    this.headNode.loc.end = end;
    return false;
  }
  if (name === 'head') {
    tok.ignored = true;
    return false;
  }
  this.insertImplied('body');
  this.framesetOk = true;
  this.mode = M_IN_BODY;
  return true;
};

TB.startInBody = function (tok, name) {
  switch (BODY_START.get(name)) {
    case 1: // html
      if (this.ctx !== null || this.nameTop.has('template')) {
        tok.ignored = true;
        return false;
      }
      this.mergeAttrs(tok, this.bottom.node);
      return false;
    case 2:
      return this.startInHead(tok, name);
    case 3: { // body
      const second = this.bottom.next;
      if (second === null || second.name !== 'body' || second.ns !== NS_HTML ||
          this.nameTop.has('template')) {
        tok.ignored = true;
        return false;
      }
      this.framesetOk = false;
      this.mergeAttrs(tok, second.node);
      return false;
    }
    case 4: { // frameset
      const second = this.bottom.next;
      if (second === null || second.name !== 'body' || second.ns !== NS_HTML ||
          !this.framesetOk) {
        tok.ignored = true;
        return false;
      }
      this.detach(second.node);
      while (this.top !== this.bottom) this.pop();
      this.insertElement(tok, name);
      this.mode = M_IN_FRAMESET;
      return false;
    }
    case 5:
      if (this.inButtonScope('p')) this.closeP();
      this.insertElement(tok, name);
      return false;
    case 6:
      if (this.inButtonScope('p')) this.closeP();
      if (this.top.flags & F_HEADING) this.pop();
      this.insertElement(tok, name);
      return false;
    case 7:
      if (this.inButtonScope('p')) this.closeP();
      this.insertElement(tok, name);
      this.skipLF = true;
      this.framesetOk = false;
      return false;
    case 8: // form
      if (this.formCell !== null && !this.parsingTemplate()) {
        tok.ignored = true;
        return false;
      }
      if (this.inButtonScope('p')) this.closeP();
      {
        const cell = this.insertElement(tok, name);
        if (!this.parsingTemplate()) this.formCell = cell;
      }
      return false;
    case 9: { // li
      this.framesetOk = false;
      const l = this.lTop();
      if (l.ns === NS_HTML && l.name === 'li') {
        this.impliedEnd('li');
        this.popUntilCell(l);
      }
      if (this.inButtonScope('p')) this.closeP();
      this.insertElement(tok, name);
      return false;
    }
    case 10: { // dd, dt
      this.framesetOk = false;
      const l = this.lTop();
      if (l.ns === NS_HTML && (l.name === 'dd' || l.name === 'dt')) {
        this.impliedEnd(l.name);
        this.popUntilCell(l);
      }
      if (this.inButtonScope('p')) this.closeP();
      this.insertElement(tok, name);
      return false;
    }
    case 11:
      if (this.inButtonScope('p')) this.closeP();
      this.insertElement(tok, name);
      this.tokState = T_PLAINTEXT;
      return false;
    case 12:
      if (this.inScope('button')) {
        this.impliedEnd(null);
        this.popUntilName('button');
      }
      this.reconstruct();
      this.insertElement(tok, name);
      this.framesetOk = false;
      return false;
    case 13: { // a
      const existing = this.afeLastNamed('a');
      if (existing !== null) {
        const cell = existing.cell;
        this.adoption('a');
        if (existing.inList) this.afeRemove(existing);
        if (cell.alive) this.remove(cell);
      }
      this.reconstruct();
      this.afePush(this.insertElement(tok, name));
      return false;
    }
    case 14:
      this.reconstruct();
      this.afePush(this.insertElement(tok, name));
      return false;
    case 15:
      this.reconstruct();
      if (this.inScope('nobr')) {
        this.adoption('nobr');
        this.reconstruct();
      }
      this.afePush(this.insertElement(tok, name));
      return false;
    case 16:
      this.reconstruct();
      this.insertElement(tok, name);
      this.afeMarker();
      this.framesetOk = false;
      return false;
    case 17:
      if (!this.quirks && this.inButtonScope('p')) this.closeP();
      this.insertElement(tok, name);
      this.framesetOk = false;
      this.mode = M_IN_TABLE;
      return false;
    case 18:
      this.reconstruct();
      this.insertElement(tok, name);
      this.pop();
      this.ack = true;
      this.framesetOk = false;
      return false;
    case 19: // input
      if (this.ctx !== null && this.ctx.ns === NS_HTML && this.ctx.name === 'select') {
        tok.ignored = true;
        return false;
      }
      if (this.inScope('select')) this.popUntilName('select');
      this.reconstruct();
      this.insertElement(tok, name);
      this.pop();
      this.ack = true;
      if (!isHiddenInput(tok)) this.framesetOk = false;
      return false;
    case 20:
      this.insertElement(tok, name);
      this.pop();
      this.ack = true;
      return false;
    case 21:
      if (this.inButtonScope('p')) this.closeP();
      if (this.inScope('select')) this.impliedEnd(null);
      this.insertElement(tok, name);
      this.pop();
      this.ack = true;
      this.framesetOk = false;
      return false;
    case 22:
      return this.startInBody(tok, 'img');
    case 23:
      this.insertElement(tok, name);
      this.skipLF = true;
      this.tokState = T_RCDATA;
      this.originalMode = this.mode;
      this.framesetOk = false;
      this.mode = M_TEXT;
      return false;
    case 24:
      if (this.inButtonScope('p')) this.closeP();
      this.reconstruct();
      this.framesetOk = false;
      this.rawText(tok, name, T_RAWTEXT);
      return false;
    case 25:
      this.framesetOk = false;
      this.rawText(tok, name, T_RAWTEXT);
      return false;
    case 26:
      this.rawText(tok, name, T_RAWTEXT);
      return false;
    case 27: // select
      if (this.ctx !== null && this.ctx.ns === NS_HTML && this.ctx.name === 'select') {
        tok.ignored = true;
        return false;
      }
      if (this.inScope('select')) {
        // Acts as the missing </select>; no element is created.
        tok.ignored = true;
        this.popUntilName('select');
        return false;
      }
      this.reconstruct();
      this.insertElement(tok, name);
      this.framesetOk = false;
      return false;
    case 28: // option
      if (this.inScope('select')) {
        this.impliedEnd('optgroup');
      } else if (this.top.ns === NS_HTML && this.top.name === 'option') {
        this.pop();
      }
      this.reconstruct();
      this.insertElement(tok, name);
      return false;
    case 29: // optgroup
      if (this.inScope('select')) {
        this.impliedEnd(null);
      } else if (this.top.ns === NS_HTML && this.top.name === 'option') {
        this.pop();
      }
      this.reconstruct();
      this.insertElement(tok, name);
      return false;
    case 30:
      if (this.inScope('ruby')) this.impliedEnd(null);
      this.insertElement(tok, name);
      return false;
    case 31:
      if (this.inScope('ruby')) this.impliedEnd('rtc');
      this.insertElement(tok, name);
      return false;
    case 32: case 33:
      this.reconstruct();
      this.insertForeign(tok, name, name === 'svg' ? NS_SVG : NS_MATHML);
      if (tok.selfClosing) {
        this.pop();
        this.ack = true;
      }
      return false;
    case 34:
      tok.ignored = true;
      return false;
    default:
      this.reconstruct();
      this.insertElement(tok, name);
      return false;
  }
};

TB.startInTable = function (tok, name) {
  switch (name) {
    case 'caption':
      this.clearToTableContext();
      this.afeMarker();
      this.insertElement(tok, name);
      this.mode = M_IN_CAPTION;
      return false;
    case 'colgroup':
      this.clearToTableContext();
      this.insertElement(tok, name);
      this.mode = M_IN_COLUMN_GROUP;
      return false;
    case 'col':
      this.clearToTableContext();
      this.insertImplied('colgroup');
      this.mode = M_IN_COLUMN_GROUP;
      return true;
    case 'tbody': case 'tfoot': case 'thead':
      this.clearToTableContext();
      this.insertElement(tok, name);
      this.mode = M_IN_TABLE_BODY;
      return false;
    case 'td': case 'th': case 'tr':
      this.clearToTableContext();
      this.insertImplied('tbody');
      this.mode = M_IN_TABLE_BODY;
      return true;
    case 'table':
      if (!this.inTableScope('table')) {
        tok.ignored = true;
        return false;
      }
      this.popUntilName('table');
      this.resetMode();
      return true;
    case 'style': case 'script': case 'template':
      return this.startInHead(tok, name);
    case 'input':
      if (isHiddenInput(tok)) {
        this.insertElement(tok, name);
        this.pop();
        this.ack = true;
        return false;
      }
      break;
    case 'form':
      if (this.formCell !== null || this.parsingTemplate()) {
        tok.ignored = true;
        return false;
      }
      {
        const cell = this.insertElement(tok, name);
        this.formCell = cell;
        this.pop();
      }
      return false;
    default:
      break;
  }
  this.foster = true;
  const again = this.startInBody(tok, name);
  this.foster = false;
  return again;
};

TB.startInTableBody = function (tok, name) {
  switch (name) {
    case 'tr':
      this.clearToTableBodyContext();
      this.insertElement(tok, name);
      this.mode = M_IN_ROW;
      return false;
    case 'th': case 'td':
      this.clearToTableBodyContext();
      this.insertImplied('tr');
      this.mode = M_IN_ROW;
      return true;
    case 'caption': case 'col': case 'colgroup': case 'tbody': case 'tfoot': case 'thead':
      if (!this.inTableScope('tbody') && !this.inTableScope('thead') && !this.inTableScope('tfoot')) {
        tok.ignored = true;
        return false;
      }
      this.clearToTableBodyContext();
      this.pop();
      this.mode = M_IN_TABLE;
      return true;
    default:
      return this.startInTable(tok, name);
  }
};

TB.startInRow = function (tok, name) {
  switch (name) {
    case 'th': case 'td':
      this.clearToTableRowContext();
      this.insertElement(tok, name);
      this.mode = M_IN_CELL;
      this.afeMarker();
      return false;
    case 'caption': case 'col': case 'colgroup': case 'tbody': case 'tfoot': case 'thead': case 'tr':
      if (!this.inTableScope('tr')) {
        tok.ignored = true;
        return false;
      }
      this.clearToTableRowContext();
      this.pop();
      this.mode = M_IN_TABLE_BODY;
      return true;
    default:
      return this.startInTable(tok, name);
  }
};

// --- insertion modes: end tags (return true to reprocess) ---

TB.endByMode = function (tok, name) {
  switch (this.mode) {
    case M_IN_BODY: return this.endInBody(tok, name);
    case M_INITIAL:
      this.quirks = true;
      this.mode = M_BEFORE_HTML;
      return true;
    case M_BEFORE_HTML:
      if (name === 'head' || name === 'body' || name === 'html' || name === 'br') {
        this.createHtml(null);
        return true;
      }
      return false;
    case M_BEFORE_HEAD:
      if (name === 'head' || name === 'body' || name === 'html' || name === 'br') {
        this.createHead(null);
        return true;
      }
      return false;
    case M_IN_HEAD: return this.endInHead(tok, name);
    case M_AFTER_HEAD:
      if (name === 'template') return this.endInHead(tok, name);
      if (name === 'body' || name === 'html' || name === 'br') {
        this.insertImplied('body');
        this.framesetOk = true;
        this.mode = M_IN_BODY;
        return true;
      }
      return false;
    case M_TEXT:
      this.pop();
      this.mode = this.originalMode;
      return false;
    case M_IN_TABLE: return this.endInTable(tok, name);
    case M_IN_CAPTION:
      if (name === 'caption' || name === 'table') {
        if (!this.inTableScope('caption')) return false;
        this.closeCaption();
        return name === 'table';
      }
      switch (name) {
        case 'body': case 'col': case 'colgroup': case 'html': case 'tbody': case 'td':
        case 'tfoot': case 'th': case 'thead': case 'tr':
          return false;
        default:
          return this.endInBody(tok, name);
      }
    case M_IN_COLUMN_GROUP:
      if (name === 'col') return false;
      if (name === 'template') return this.endInHead(tok, name);
      if (!(this.top.ns === NS_HTML && this.top.name === 'colgroup')) return false;
      this.pop();
      this.mode = M_IN_TABLE;
      return name !== 'colgroup';
    case M_IN_TABLE_BODY:
      switch (name) {
        case 'tbody': case 'tfoot': case 'thead':
          if (!this.inTableScope(name)) return false;
          this.clearToTableBodyContext();
          this.pop();
          this.mode = M_IN_TABLE;
          return false;
        case 'table':
          if (!this.inTableScope('tbody') && !this.inTableScope('thead') && !this.inTableScope('tfoot')) {
            return false;
          }
          this.clearToTableBodyContext();
          this.pop();
          this.mode = M_IN_TABLE;
          return true;
        case 'body': case 'caption': case 'col': case 'colgroup': case 'html': case 'td':
        case 'th': case 'tr':
          return false;
        default:
          return this.endInTable(tok, name);
      }
    case M_IN_ROW:
      switch (name) {
        case 'tr': case 'table':
          if (!this.inTableScope('tr')) return false;
          this.clearToTableRowContext();
          this.pop();
          this.mode = M_IN_TABLE_BODY;
          return name === 'table';
        case 'tbody': case 'tfoot': case 'thead':
          if (!this.inTableScope(name) || !this.inTableScope('tr')) return false;
          this.clearToTableRowContext();
          this.pop();
          this.mode = M_IN_TABLE_BODY;
          return true;
        case 'body': case 'caption': case 'col': case 'colgroup': case 'html': case 'td':
        case 'th':
          return false;
        default:
          return this.endInTable(tok, name);
      }
    case M_IN_CELL:
      switch (name) {
        case 'td': case 'th':
          if (!this.inTableScope(name)) return false;
          this.impliedEnd(null);
          this.popUntilName(name);
          this.afeClearToMarker();
          this.mode = M_IN_ROW;
          return false;
        case 'body': case 'caption': case 'col': case 'colgroup': case 'html':
          return false;
        case 'table': case 'tbody': case 'tfoot': case 'thead': case 'tr':
          if (!this.inTableScope(name)) return false;
          this.closeCell();
          return true;
        default:
          return this.endInBody(tok, name);
      }
    case M_IN_TEMPLATE:
      if (name === 'template') return this.endInHead(tok, name);
      return false;
    case M_AFTER_BODY:
      if (name === 'html') {
        if (this.ctx === null) this.mode = M_AFTER_AFTER_BODY;
        return false;
      }
      this.mode = M_IN_BODY;
      return true;
    case M_IN_FRAMESET:
      if (name === 'frameset' && this.top !== this.bottom) {
        this.pop();
        if (this.ctx === null && !(this.top.ns === NS_HTML && this.top.name === 'frameset')) {
          this.mode = M_AFTER_FRAMESET;
        }
      }
      return false;
    case M_AFTER_FRAMESET:
      if (name === 'html') this.mode = M_AFTER_AFTER_FRAMESET;
      return false;
    case M_AFTER_AFTER_BODY:
      this.mode = M_IN_BODY;
      return true;
    default:
      return false;
  }
};

TB.endInHead = function (tok, name) {
  switch (name) {
    case 'head':
      this.pop();
      this.mode = M_AFTER_HEAD;
      return false;
    case 'body': case 'html': case 'br':
      this.pop();
      this.mode = M_AFTER_HEAD;
      return true;
    case 'template':
      this.endTemplate();
      return false;
    default:
      return false;
  }
};

TB.endInTable = function (tok, name) {
  switch (name) {
    case 'table':
      if (!this.inTableScope('table')) return false;
      this.popUntilName('table');
      this.resetMode();
      return false;
    case 'body': case 'caption': case 'col': case 'colgroup': case 'html': case 'tbody':
    case 'td': case 'tfoot': case 'th': case 'thead': case 'tr':
      return false;
    case 'template':
      return this.endInHead(tok, name);
    default: {
      this.foster = true;
      const again = this.endInBody(tok, name);
      this.foster = false;
      return again;
    }
  }
};

TB.endInBody = function (tok, name) {
  switch (BODY_END.get(name)) {
    case 1:
      this.endTemplate();
      return false;
    case 2:
      if (this.inScope('body')) this.mode = M_AFTER_BODY;
      return false;
    case 3:
      if (!this.inScope('body')) return false;
      this.mode = M_AFTER_BODY;
      return true;
    case 4:
      if (!this.inScope(name)) return false;
      this.impliedEnd(null);
      this.popUntilName(name);
      return false;
    case 5: // form
      if (!this.parsingTemplate()) {
        const cell = this.formCell;
        this.formCell = null;
        if (cell === null || !this.cellInScope(cell)) return false;
        this.impliedEnd(null);
        this.remove(cell);
      } else {
        if (!this.inScope('form')) return false;
        this.impliedEnd(null);
        this.popUntilName('form');
      }
      return false;
    case 6:
      if (!this.inButtonScope('p')) this.insertImplied('p');
      this.closeP();
      return false;
    case 7:
      if (!this.inListScope('li')) return false;
      this.impliedEnd('li');
      this.popUntilName('li');
      return false;
    case 8:
      if (!this.inScope(name)) return false;
      this.impliedEnd(name);
      this.popUntilName(name);
      return false;
    case 9:
      if (!this.inScope('h1') && !this.inScope('h2') && !this.inScope('h3') &&
          !this.inScope('h4') && !this.inScope('h5') && !this.inScope('h6')) {
        return false;
      }
      this.impliedEnd(null);
      for (;;) {
        const heading = this.top.flags & F_HEADING;
        this.pop();
        if (heading) break;
      }
      return false;
    case 10:
      this.adoption(name);
      return false;
    case 11:
      if (!this.inScope(name)) return false;
      this.impliedEnd(null);
      this.popUntilName(name);
      this.afeClearToMarker();
      return false;
    case 12: {
      // </br> is treated as <br>.
      this.reconstruct();
      const br = {
        type: 'start', start: tok.start, end: tok.end,
        tagName: 'br', tagRaw: tok.tagRaw, attrs: [],
      };
      this.insertElement(br, 'br');
      this.pop();
      this.framesetOk = false;
      return false;
    }
    default:
      this.anyOtherEnd(name);
      return false;
  }
};

function makeBuilder(src, options) {
  const context = resolveContext(options ? options.context : undefined, () => inferContext(src));
  return new TreeBuilder(src.length, context, options);
}

// tokenize(src, options?) → Token[]
function tokenize(src, options) {
  const s = String(src == null ? '' : src);
  return run(s, makeBuilder(s, options));
}

// endState(src, options?) → where a parser stands after reading `src`,
// i.e. what kind of place text appended to `src` would land in:
//
//   { kind: 'data', foreign, open }
//       between tokens. `foreign`: in SVG / MathML content (CDATA
//       sections exist, U+0000 is kept). `open` is '<' or '</' when
//       `src` ends with that — the next character decides whether a
//       tag starts.
//   { kind: 'rcdata' | 'rawtext' | 'script' | 'plaintext', tag }
//       inside a text-only element; appended text is its content until
//       its end tag.
//   { kind: 'tag', end, tagName, attrs, stoppedIn, attrName, quoted }
//       inside an unfinished start or end tag. `stoppedIn` is
//       'tag-name', 'attribute-name', 'attribute-value' or
//       'between-attributes'; in the attribute cases `attrName` names
//       the attribute and `quoted` is '"', "'" or null (unquoted, or
//       the value has not started).
//   { kind: 'comment', bogus } | { kind: 'doctype' } | { kind: 'cdata' }
//       inside an unterminated comment, DOCTYPE or CDATA section.
//
// The answer comes from the tokenizer and tree builder themselves, so
// it accounts for everything they do: foreign content and integration
// points, script-data escapes, tags the tree builder ignores, the
// parsing context.
function isClosedComment(tok) {
  const s = tok.src;
  if (typeof s !== 'string') return false;
  if (tok.bogus) return s.endsWith('>');
  return (s.length >= 5 && s.endsWith('-->')) || (s.length >= 8 && s.endsWith('--!>'));
}

function endState(src, options) {
  const s = String(src == null ? '' : src);
  const builder = makeBuilder(s, options);
  const tokens = run(s, builder);
  const last = tokens.length > 0 ? tokens[tokens.length - 1] : null;
  if (last !== null && last.type === TOK_IGNORED && last.kind === 'eof-in-tag') {
    const p = last.partial;
    return {
      kind: 'tag', end: p.end, tagName: p.tagName, attrs: p.attrs, stoppedIn: p.stoppedIn,
      attrName: p.attr !== null ? p.attr.name : null,
      quoted: p.attr !== null && p.stoppedIn === 'attribute-value' ? p.attr.quoted : null,
    };
  }
  switch (builder.finalTokState) {
    case T_RCDATA: return { kind: 'rcdata', tag: builder.finalEndName };
    case T_RAWTEXT: return { kind: 'rawtext', tag: builder.finalEndName };
    case T_SCRIPT: return { kind: 'script', tag: builder.finalEndName };
    case T_PLAINTEXT: return { kind: 'plaintext', tag: builder.finalEndName };
    default: break;
  }
  if (last !== null) {
    if (last.type === TOK_COMMENT && !isClosedComment(last)) {
      return { kind: 'comment', bogus: !!last.bogus };
    }
    if (last.type === TOK_DOCTYPE && !last.src.endsWith('>')) return { kind: 'doctype' };
    if (last.type === TOK_CDATA && !(last.src.length >= 12 && last.src.endsWith(']]>'))) return { kind: 'cdata' };
  }
  let open = null;
  if (last !== null && last.type === TOK_TEXT) {
    if (last.src.endsWith('</')) open = '</';
    else if (last.src.endsWith('<')) open = '<';
  }
  return { kind: 'data', foreign: builder.finalForeign, open };
}

// parse(src, options?) → HtmlNode (fragment root)
function parse(src, options) {
  const s = String(src == null ? '' : src);
  const builder = makeBuilder(s, options);
  run(s, builder);
  return builder.result();
}

module.exports = {
  TreeBuilder,
  tokenize,
  isClosedComment,
  endState,
  parse,
  SVG_TAG_CASE,
  SVG_ATTR_CASE,
};

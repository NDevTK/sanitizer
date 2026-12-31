// transfer/props/get-prop-opaque.js — synchronous property lookup on
// opaque/TypeDB/DOM values (extracted leaf from props/get-prop.js).
//
// Strictly iterative, zero silent catches, strictly acyclic dependencies.

'use strict';

const D = require('../../domain.js');
const GEN = require('../../generations.js');
const { REASONS } = require('../../assumptions.js');
const SMT = require('../../smt.js');
const TDB = require('../../typedb.js');
const TF = require('../../taint-facts.js');
const { applySmtCallOp } = require('../operators.js');
const { builtinCtorDefaultParent } = require('../primitives.js');
const {
  CLOSED_ERROR_OPAQUE_TYPES,
  FN_PROTO_KEYS,
  GLOBAL_TYPED_ARRAY_BPE,
  KNOWN_BUILTIN_CTOR_PROPS,
  KNOWN_ERROR_PROTO_SET,
  KNOWN_JSON_PROTO_PROPS,
  KNOWN_PRIM_PROTO_PROPS,
  PRIMITIVE_OPAQUE_TYPES,
  builtinProtoHasOpaqueMeta,
  builtinProtoHasUnknown,
  cwKeyCouldMatchProp,
  globalVarAliasGap,
  protoRefTypeName,
  readOpaqueWriteSummary,
  uniqueTagForElementType,
} = require('./helpers.js');
const {
  JSON_CALLABLE_KIND,
  jsonPropCallableKindsMask,
  jsonPropCallableMayMatchProp,
  narrowJsonOrProtoCallableVal: narrowJsonOrProtoCallableValShared,
  nextJsonDepthForRead,
  NON_CALLABLE_JSON_OR_PROTO_TYPES,
  protoCellHasNoExoticStringProto,
  protoCellStaysInJsonClosure,
  valueMayBeCallable,
} = require('./json-closure.js');
const { tagProtoPollutionRead } = require('./proto-provenance.js');
const { liveDomCollectionInfo } = require('../detached-dom.js');

// WHATWG DOM §4.9: members defined exclusively on `Element` / `HTMLElement`
// and absent from non-Element `Node` interfaces (`Document`, `DocumentFragment`,
// `ShadowRoot`, `CharacterData`, `Text`, `Comment`).
const ELEMENT_ONLY_DOM_MEMBERS = new Set([
  'hasAttribute', 'hasAttributeNS', 'hasAttributes',
  'getAttribute', 'getAttributeNS', 'getAttributeNames',
  'getAttributeNode', 'getAttributeNodeNS',
  'setAttribute', 'setAttributeNS', 'setAttributeNode', 'setAttributeNodeNS',
  'removeAttribute', 'removeAttributeNS', 'removeAttributeNode', 'toggleAttribute',
  'attributes', 'matches', 'webkitMatchesSelector', 'msMatchesSelector', 'closest',
  'insertAdjacentHTML', 'insertAdjacentElement', 'insertAdjacentText',
  'attachShadow', 'getBoundingClientRect', 'getClientRects',
  'tagName', 'localName', 'namespaceURI', 'prefix',
  'classList', 'className', 'id', 'outerHTML', 'shadowRoot', 'style', 'dataset',
]);

// HTML Living Standard §3.1.3 (`Document` `[LegacyOverrideBuiltIns]` named
// property getter): exposed `<embed>`, `<form>`, `<iframe>`, `<img>`, `<object>`
// elements with `name` — and `<object>` / named `<img>` elements with `id` —
// define named properties directly on `document`.
const DOC_NAMED_BY_NAME_TAGS = new Set(['embed', 'form', 'iframe', 'img', 'object']);
const DOC_NAMED_BY_ID_TAGS = new Set(['object', 'img']);

// WHATWG DOM §4.4 / EventTarget / ECMA-262 Object.prototype members shared by
// all `Node` subtypes (`Document`, `DocumentFragment`, `ShadowRoot`,
// `CharacterData`, `Text`, `Comment`).
const KNOWN_NODE_BASE_IDL_MEMBERS = [
  ...D.OBJECT_PROTO_KEYS,
  '__proto__',
  // EventTarget
  'addEventListener', 'removeEventListener', 'dispatchEvent', 'when',
  // Node constants & members
  'ELEMENT_NODE', 'ATTRIBUTE_NODE', 'TEXT_NODE', 'CDATA_SECTION_NODE',
  'ENTITY_REFERENCE_NODE', 'ENTITY_NODE', 'PROCESSING_INSTRUCTION_NODE',
  'COMMENT_NODE', 'DOCUMENT_NODE', 'DOCUMENT_TYPE_NODE',
  'DOCUMENT_FRAGMENT_NODE', 'NOTATION_NODE',
  'DOCUMENT_POSITION_DISCONNECTED', 'DOCUMENT_POSITION_PRECEDING',
  'DOCUMENT_POSITION_FOLLOWING', 'DOCUMENT_POSITION_CONTAINS',
  'DOCUMENT_POSITION_CONTAINED_BY', 'DOCUMENT_POSITION_IMPLEMENTATION_SPECIFIC',
  'nodeType', 'nodeName', 'baseURI', 'isConnected', 'ownerDocument',
  'parentNode', 'parentElement', 'childNodes', 'firstChild', 'lastChild',
  'previousSibling', 'nextSibling', 'nodeValue', 'textContent',
  'getRootNode', 'hasChildNodes', 'normalize', 'cloneNode', 'isEqualNode',
  'isSameNode', 'compareDocumentPosition', 'contains', 'lookupPrefix',
  'lookupNamespaceURI', 'isDefaultNamespace', 'insertBefore', 'appendChild',
  'replaceChild', 'removeChild',
];

// WHATWG DOM §4.7 (`DocumentFragment` + `ParentNode` + `NonElementParentNode`).
// Has no `[LegacyOverrideBuiltIns]` / named property getter.
const KNOWN_DOCFRAG_IDL_MEMBERS = new Set([
  ...KNOWN_NODE_BASE_IDL_MEMBERS,
  'children', 'firstElementChild', 'lastElementChild', 'childElementCount',
  'prepend', 'append', 'replaceChildren', 'moveBefore',
  'querySelector', 'querySelectorAll', 'getElementById',
]);

// WHATWG DOM §4.8 (`ShadowRoot` + `DocumentOrShadowRoot`).
const KNOWN_SHADOWROOT_IDL_MEMBERS = new Set([
  ...KNOWN_DOCFRAG_IDL_MEMBERS,
  'mode', 'delegatesFocus', 'slotAssignment', 'clonable', 'serializable',
  'host', 'onslotchange', 'innerHTML', 'setHTMLUnsafe', 'getHTML',
  'customElementRegistry', 'activeElement', 'fullscreenElement',
  'pictureInPictureElement', 'pointerLockElement', 'styleSheets',
  'adoptedStyleSheets', 'getAnimations', 'getSelection',
  'elementFromPoint', 'elementsFromPoint', 'caretPositionFromPoint',
  'caretRangeFromPoint',
]);

// WHATWG DOM §4.10–4.12 (`CharacterData`, `Text`, `Comment`, `CDATASection`,
// `ChildNode`, `NonDocumentTypeChildNode`, `Slottable`).
const KNOWN_CHARDATA_IDL_MEMBERS = new Set([
  ...KNOWN_NODE_BASE_IDL_MEMBERS,
  'before', 'after', 'replaceWith', 'remove',
  'previousElementSibling', 'nextElementSibling',
  'data', 'length', 'substringData', 'appendData', 'insertData',
  'deleteData', 'replaceData',
  'splitText', 'wholeText', 'assignedSlot',
]);

// WHATWG DOM §4.5, HTML Living Standard §3.1, CSSOM, Fullscreen, PointerLock,
// Selection, Picture-in-Picture, View Transitions, Storage Access, Editing,
// XPath, and legacy Document/HTMLDocument/XMLDocument/Node/EventTarget/Object
// WebIDL members. Any property outside this set (and outside `on*` / vendor /
// `aria*`) has no built-in Document IDL definition and can only resolve via
// own expando writes, prototype writes, or HTML §3.1.3 named elements.
const KNOWN_DOCUMENT_IDL_MEMBERS = new Set([
  ...KNOWN_NODE_BASE_IDL_MEMBERS,
  // Document / HTMLDocument / XMLDocument / DocumentOrShadowRoot / ParentNode / mixins
  'implementation', 'URL', 'documentURI', 'compatMode', 'characterSet',
  'charset', 'inputEncoding', 'contentType', 'doctype', 'documentElement',
  'location', 'domain', 'referrer', 'cookie', 'lastModified', 'readyState',
  'title', 'dir', 'body', 'head', 'images', 'embeds', 'plugins', 'links',
  'forms', 'scripts', 'currentScript', 'defaultView', 'designMode', 'hidden',
  'visibilityState', 'activeElement', 'scrollingElement', 'fullscreenElement',
  'fullscreenEnabled', 'fullscreen', 'pointerLockElement',
  'pictureInPictureElement', 'pictureInPictureEnabled', 'styleSheets',
  'adoptedStyleSheets', 'styleSheetSets', 'selectedStyleSheetSet',
  'lastStyleSheetSet', 'preferredStyleSheetSet', 'children',
  'firstElementChild', 'lastElementChild', 'childElementCount', 'fonts',
  'timeline', 'anchors', 'applets', 'all', 'bgColor', 'fgColor', 'linkColor',
  'vlinkColor', 'alinkColor', 'documentMode', 'rootElement', 'featurePolicy',
  'permissionsPolicy', 'fragmentDirective', 'prerendering', 'wasDiscarded',
  'xmlEncoding', 'xmlStandalone', 'xmlVersion', 'origin',
  'activeViewTransition', 'popup',
  // Document methods
  'getElementsByTagName', 'getElementsByTagNameNS', 'getElementsByClassName',
  'getElementsByName', 'getElementById', 'querySelector', 'querySelectorAll',
  'createElement', 'createElementNS', 'createDocumentFragment',
  'createTextNode', 'createCDATASection', 'createComment',
  'createProcessingInstruction', 'createAttribute', 'createAttributeNS',
  'createRange', 'createNodeIterator', 'createTreeWalker', 'createEvent',
  'createExpression', 'createNSResolver', 'evaluate', 'importNode',
  'adoptNode', 'open', 'close', 'write', 'writeln', 'clear',
  'captureEvents', 'releaseEvents', 'execCommand', 'queryCommandEnabled',
  'queryCommandIndeterm', 'queryCommandState', 'queryCommandSupported',
  'queryCommandValue', 'hasFocus', 'getSelection', 'elementFromPoint',
  'elementsFromPoint', 'caretPositionFromPoint', 'caretRangeFromPoint',
  'getAnimations', 'exitFullscreen', 'exitPointerLock', 'exitPictureInPicture',
  'hasStorageAccess', 'requestStorageAccess', 'requestStorageAccessFor',
  'requestStorageAccessForOrigin', 'hasUnpartitionedCookieAccess',
  'startViewTransition', 'append', 'prepend', 'replaceChildren', 'moveBefore',
  'enableStyleSheetsForSet', 'registerElement', 'parseHTML',
  'parseHTMLUnsafe', 'browsingTopics', 'hasPrivateToken',
  'hasRedemptionRecord',
]);

// WHATWG DOM §4.9 + HTML §3.2.6 + CSSOM-View + DOM Parsing + Fullscreen +
// Pointer Events + Web Animations + Popover WebIDL surface shared by standard
// HTML elements. Used only for concrete non-named-property HTMLElement subtypes
// (excluding `HTMLFormElement`, `HTMLEmbedElement`, `HTMLObjectElement`,
// `HTMLIFrameElement`, `HTMLSelectElement`, `HTMLDialogElement`, `HTMLInputElement`,
// `HTMLMediaElement`, and generic `HTMLElement`/`Element`/`Node`).
const KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS = [
  ...KNOWN_NODE_BASE_IDL_MEMBERS,
  // Element / ParentNode / ChildNode / NonDocumentTypeChildNode / Slottable
  'namespaceURI', 'prefix', 'localName', 'tagName', 'id', 'className', 'classList',
  'slot', 'part',
  'hasAttributes', 'getAttributeNames', 'getAttribute', 'getAttributeNS',
  'toggleAttribute', 'setAttribute', 'setAttributeNS', 'removeAttribute',
  'removeAttributeNS', 'hasAttribute', 'hasAttributeNS',
  'getAttributeNode', 'getAttributeNodeNS', 'setAttributeNode', 'setAttributeNodeNS',
  'removeAttributeNode', 'attachShadow', 'shadowRoot', 'customElementRegistry',
  'closest', 'matches', 'getElementsByTagName', 'getElementsByTagNameNS',
  'getElementsByClassName', 'insertAdjacentElement', 'insertAdjacentText',
  'insertAdjacentHTML',
  'children', 'firstElementChild', 'lastElementChild', 'childElementCount',
  'prepend', 'append', 'replaceChildren', 'moveBefore', 'querySelector', 'querySelectorAll',
  'before', 'after', 'replaceWith', 'remove',
  'previousElementSibling', 'nextElementSibling', 'assignedSlot',
  // DOM Parsing / CSSOM-View / Fullscreen / Pointer / Animations / Style
  'innerHTML', 'outerHTML', 'setHTMLUnsafe', 'getHTML', 'setHTML',
  'getClientRects', 'getBoundingClientRect', 'checkVisibility',
  'scrollIntoView', 'scrollIntoViewIfNeeded', 'scroll', 'scrollTo', 'scrollBy',
  'scrollTop', 'scrollLeft', 'scrollWidth', 'scrollHeight',
  'clientTop', 'clientLeft', 'clientWidth', 'clientHeight', 'currentCSSZoom',
  'requestFullscreen', 'requestPointerLock', 'setPointerCapture',
  'releasePointerCapture', 'hasPointerCapture',
  'animate', 'getAnimations', 'computedStyleMap', 'attributeStyleMap', 'style',
  'elementTiming', 'role',
  // HTMLElement / HTMLOrSVGElement / ElementContentEditable / Popover
  'title', 'lang', 'translate', 'dir', 'hidden', 'inert', 'click',
  'accessKey', 'accessKeyLabel', 'draggable', 'spellcheck', 'writingSuggestions',
  'autocapitalize', 'autocorrect', 'innerText', 'outerText',
  'attachInternals', 'showPopover', 'hidePopover', 'togglePopover', 'popover',
  'contentEditable', 'enterKeyHint', 'isContentEditable', 'inputMode',
  'virtualKeyboardPolicy', 'dataset', 'nonce', 'autofocus', 'tabIndex',
  'focus', 'blur',
  'offsetParent', 'offsetTop', 'offsetLeft', 'offsetWidth', 'offsetHeight',
  'editContext', 'anchorElement',
];

const KNOWN_HTMLELEMENT_BASE_SET = new Set(KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS);
const KNOWN_HTML_SUBTYPE_IDL_MEMBERS = Object.freeze({
  HTMLButtonElement: new Set([
    ...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS,
    'disabled', 'form', 'formAction', 'formEnctype', 'formMethod', 'formNoValidate',
    'formTarget', 'labels', 'name', 'popoverTargetAction', 'popoverTargetElement',
    'type', 'validationMessage', 'validity', 'value', 'willValidate',
    'checkValidity', 'reportValidity', 'setCustomValidity',
    'command', 'commandForElement',
  ]),
  HTMLDivElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'align']),
  HTMLSpanElement: KNOWN_HTMLELEMENT_BASE_SET,
  HTMLParagraphElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'align']),
  HTMLHeadingElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'align']),
  HTMLAnchorElement: new Set([
    ...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS,
    'target', 'download', 'ping', 'rel', 'relList', 'hreflang', 'type', 'text',
    'referrerPolicy', 'attributionSourceId', 'href', 'origin', 'protocol',
    'username', 'password', 'host', 'hostname', 'port', 'pathname', 'search',
    'hash', 'coords', 'charset', 'name', 'rev', 'shape',
  ]),
  HTMLLIElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'value', 'type']),
  HTMLLabelElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'form', 'htmlFor', 'control']),
  HTMLUListElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'compact', 'type']),
  HTMLOListElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'reversed', 'start', 'type', 'compact']),
  HTMLPreElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'width']),
  HTMLBRElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'clear']),
  HTMLHRElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'align', 'color', 'noShade', 'size', 'width']),
  HTMLBodyElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'text', 'link', 'vLink', 'aLink', 'bgColor', 'background']),
  HTMLHeadElement: KNOWN_HTMLELEMENT_BASE_SET,
  HTMLHtmlElement: new Set([...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS, 'version']),
});

// WHATWG DOM §4.2.10 / §7.1: WebIDL collections without named property getters
// (`HTMLCollection` and `NamedNodeMap` are excluded because they expose
// `[LegacyUnenumerableNamedProperties]`).
const KNOWN_NON_NAMED_COLLECTION_IDL_MEMBERS = Object.freeze({
  NodeList: new Set([...D.OBJECT_PROTO_KEYS, '__proto__', 'length', 'item', 'entries', 'forEach', 'keys', 'values']),
  DOMTokenList: new Set([
    ...D.OBJECT_PROTO_KEYS, '__proto__', 'length', 'item', 'contains', 'add',
    'remove', 'toggle', 'replace', 'supports', 'value', 'entries', 'forEach', 'keys', 'values',
  ]),
  FileList: new Set([...D.OBJECT_PROTO_KEYS, '__proto__', 'length', 'item']),
  StyleSheetList: new Set([...D.OBJECT_PROTO_KEYS, '__proto__', 'length', 'item']),
});

// WHATWG HTML Living Standard: union of WebIDL members across all standard
// `HTMLElement` subclasses (forms, controls, media, links, tables, canvas,
// iframe, script, style, dialog, template, etc.). A non-numeric, non-`on*`,
// non-vendor property outside this set has no built-in HTML element IDL
// definition and can only resolve via own expandos, prototype mutations,
// custom elements, or HTML §4.10.3 `HTMLFormElement` named properties.
const ALL_HTML_ELEMENT_IDL_MEMBERS = new Set([
  ...KNOWN_HTMLELEMENT_BASE_IDL_MEMBERS,
  // HTMLAnchorElement / HTMLAreaElement / HTMLBaseElement / HTMLLinkElement / HTMLMetaElement
  'href', 'target', 'download', 'ping', 'rel', 'relList', 'hreflang', 'type', 'text',
  'referrerPolicy', 'attributionSourceId', 'origin', 'protocol', 'username', 'password',
  'host', 'hostname', 'port', 'pathname', 'search', 'hash', 'coords', 'charset', 'name',
  'rev', 'shape', 'alt', 'noHref', 'crossOrigin', 'media', 'integrity', 'as', 'blocking',
  'disabled', 'imageSrcset', 'imageSizes', 'fetchPriority', 'sheet', 'sizes', 'httpEquiv',
  'content', 'scheme',
  // HTMLFormElement / HTMLInputElement / HTMLTextAreaElement / HTMLSelectElement /
  // HTMLOptionElement / HTMLOptGroupElement / HTMLButtonElement / HTMLFieldSetElement /
  // HTMLLabelElement / HTMLOutputElement / HTMLProgressElement / HTMLMeterElement / HTMLDataListElement / HTMLLegendElement
  'acceptCharset', 'action', 'autocomplete', 'enctype', 'encoding', 'method', 'noValidate',
  'elements', 'length', 'submit', 'requestSubmit', 'reset', 'checkValidity', 'reportValidity',
  'accept', 'align', 'alpha', 'checked', 'colorSpace', 'defaultChecked', 'defaultValue',
  'dirName', 'files', 'form', 'formAction', 'formEnctype', 'formMethod', 'formNoValidate',
  'formTarget', 'height', 'indeterminate', 'list', 'max', 'maxLength', 'min', 'minLength',
  'multiple', 'pattern', 'placeholder', 'readOnly', 'required', 'size', 'src', 'step',
  'useMap', 'value', 'valueAsDate', 'valueAsNumber', 'width', 'willValidate', 'validity',
  'validationMessage', 'labels', 'select', 'selectionStart', 'selectionEnd',
  'selectionDirection', 'setRangeText', 'setSelectionRange', 'stepUp', 'stepDown',
  'showPicker', 'webkitdirectory', 'webkitEntries', 'capture', 'cols', 'rows', 'wrap',
  'textLength', 'options', 'selectedOptions', 'selectedIndex', 'item', 'namedItem', 'add',
  'defaultSelected', 'index', 'label', 'selected', 'htmlFor', 'control', 'position',
  'high', 'low', 'optimum', 'popoverTargetAction', 'popoverTargetElement', 'command',
  'commandForElement',
  // HTMLIFrameElement / HTMLFrameElement / HTMLFrameSetElement / HTMLObjectElement / HTMLEmbedElement / HTMLParamElement
  'srcdoc', 'sandbox', 'allow', 'allowFullscreen', 'allowPaymentRequest', 'contentDocument',
  'contentWindow', 'getSVGDocument', 'frameBorder', 'longDesc', 'marginHeight', 'marginWidth',
  'scrolling', 'noResize', 'loading', 'credentialless', 'browsingTopics', 'csp', 'data',
  'archive', 'border', 'code', 'codeBase', 'codeType', 'declare', 'hspace', 'standby',
  'vspace', 'valueType',
  // HTMLImageElement / HTMLPictureElement / HTMLMapElement / HTMLSourceElement / HTMLTrackElement
  'srcset', 'currentSrc', 'isMap', 'naturalWidth', 'naturalHeight', 'complete', 'decoding',
  'x', 'y', 'decode', 'lowsrc', 'areas', 'kind', 'srclang', 'default', 'readyState', 'track',
  // HTMLMediaElement / HTMLVideoElement / HTMLAudioElement
  'error', 'networkState', 'preload', 'buffered', 'load', 'canPlayType', 'seeking',
  'currentTime', 'fastSeek', 'duration', 'getStartDate', 'paused', 'defaultPlaybackRate',
  'playbackRate', 'played', 'seekable', 'ended', 'autoplay', 'loop', 'play', 'pause',
  'controls', 'controlsList', 'volume', 'muted', 'defaultMuted', 'audioTracks', 'videoTracks',
  'textTracks', 'addTextTrack', 'mediaKeys', 'setMediaKeys', 'sinkId', 'setSinkId',
  'disableRemotePlayback', 'remote', 'preservesPitch', 'captureStream', 'videoWidth',
  'videoHeight', 'poster', 'playsInline', 'disablePictureInPicture',
  'requestPictureInPicture', 'requestVideoFrameCallback', 'cancelVideoFrameCallback',
  'getVideoPlaybackQuality',
  // HTMLCanvasElement
  'toDataURL', 'toBlob', 'getContext', 'transferControlToOffscreen',
  // HTMLScriptElement / HTMLStyleElement / HTMLTemplateElement / HTMLSlotElement
  'noModule', 'async', 'defer', 'event', 'htmlFor', 'shadowRootMode',
  'shadowRootDelegatesFocus', 'shadowRootClonable', 'shadowRootSerializable',
  'assignedNodes', 'assignedElements', 'assign',
  // HTMLTableElement / Section / Row / Cell / Col / Caption
  'caption', 'createCaption', 'deleteCaption', 'tHead', 'createTHead', 'deleteTHead',
  'tFoot', 'createTFoot', 'deleteTFoot', 'tBodies', 'createTBody', 'insertRow', 'deleteRow',
  'bgColor', 'cellPadding', 'cellSpacing', 'frame', 'rules', 'summary', 'rowIndex',
  'sectionRowIndex', 'cells', 'insertCell', 'deleteCell', 'ch', 'chOff', 'vAlign',
  'colSpan', 'rowSpan', 'headers', 'cellIndex', 'abbr', 'axis', 'noWrap', 'scope', 'span',
  // HTMLDialogElement / HTMLDetailsElement / HTMLDataElement / HTMLTimeElement / HTMLQuoteElement / HTMLModElement
  'open', 'returnValue', 'show', 'showModal', 'close', 'requestClose', 'closedBy',
  'dateTime', 'cite',
  // HTMLOListElement / HTMLUListElement / HTMLLIElement / HTMLPreElement / HTMLHRElement / HTMLBRElement /
  // HTMLBodyElement / HTMLHtmlElement / HTMLTitleElement / HTMLFontElement / HTMLMarqueeElement / HTMLDirectoryElement
  'reversed', 'start', 'compact', 'color', 'noShade', 'clear', 'link', 'vLink', 'aLink',
  'background', 'version', 'face', 'behavior', 'direction', 'loop', 'scrollAmount',
  'scrollDelay', 'trueSpeed', 'stop', 'xlink:href',
]);

// Union of HTML + SVG2 + MathML Core `Element` WebIDL surfaces so generic
// `O:Element` non-IDL property reads (e.g. IE-only `uniqueID`) resolve per
// HTML §4.10.3 (`HTMLFormElement` named properties or `undefined`) rather than
// untyped `O:?` (which could spuriously include Symbols).
// WHATWG HTML Living Standard §4: Element subtype-exclusive IDL members that
// exist ONLY on the listed tag(s) (never on Element/HTMLElement or any other
// HTML/SVG/MathML interface).
const SUBTYPE_ONLY_ELEMENT_IDL_TAGS = Object.freeze({
  show: Object.freeze(['dialog']),
  showModal: Object.freeze(['dialog']),
  close: Object.freeze(['dialog']),
  requestClose: Object.freeze(['dialog']),
  closedBy: Object.freeze(['dialog']),
  returnValue: Object.freeze(['dialog']),
  submit: Object.freeze(['form']),
  requestSubmit: Object.freeze(['form']),
  reset: Object.freeze(['form']),
  play: Object.freeze(['audio', 'video']),
  pause: Object.freeze(['audio', 'video']),
  fastSeek: Object.freeze(['audio', 'video']),
  canPlayType: Object.freeze(['audio', 'video']),
  stepUp: Object.freeze(['input']),
  stepDown: Object.freeze(['input']),
  select: Object.freeze(['input', 'textarea']),
});

const ALL_ELEMENT_IDL_MEMBERS = new Set([
  ...ALL_HTML_ELEMENT_IDL_MEMBERS,
  // SVGElement / SVGGraphicsElement / SVGGeometryElement / SVGSVGElement /
  // SVGAnimationElement / SVGFilterPrimitiveStandardAttributes / SVG* subtypes
  'ownerSVGElement', 'viewportElement', 'viewBox', 'preserveAspectRatio',
  'r', 'rx', 'ry', 'cx', 'cy', 'x1', 'y1', 'x2', 'y2', 'd', 'points',
  'animatedPoints', 'transform', 'pathLength', 'getBBox', 'getCTM',
  'getScreenCTM', 'getTotalLength', 'getPointAtLength', 'isPointInFill',
  'isPointInStroke', 'gradientUnits', 'gradientTransform', 'spreadMethod',
  'patternUnits', 'patternContentUnits', 'patternTransform', 'clipPathUnits',
  'maskUnits', 'maskContentUnits', 'filterUnits', 'primitiveUnits',
  'stdDeviationX', 'stdDeviationY', 'setStdDeviation', 'in1', 'in2', 'result',
  'mode', 'values', 'tableValues', 'slope', 'intercept', 'amplitude',
  'exponent', 'offset', 'k1', 'k2', 'k3', 'k4', 'operator', 'radius',
  'radiusX', 'radiusY', 'scale', 'xChannelSelector', 'yChannelSelector',
  'surfaceScale', 'specularConstant', 'specularExponent', 'diffuseConstant',
  'kernelMatrix', 'orderX', 'orderY', 'divisor', 'bias', 'targetX', 'targetY',
  'edgeMode', 'kernelUnitLengthX', 'kernelUnitLengthY', 'preserveAlpha',
  'baseFrequencyX', 'baseFrequencyY', 'numOctaves', 'seed', 'stitchTiles',
  'azimuth', 'elevation', 'pointsAtX', 'pointsAtY', 'pointsAtZ',
  'limitingConeAngle', 'z', 'dx', 'dy', 'rotate', 'textLength', 'lengthAdjust',
  'startOffset', 'spacing', 'xlinkHref', 'requiredExtensions', 'systemLanguage',
  'correspondingElement', 'correspondingUseElement', 'instanceRoot',
  'animatedInstanceRoot', 'orientType', 'orientAngle', 'markerUnits',
  'markerWidth', 'markerHeight', 'refX', 'refY', 'setOrientToAuto',
  'setOrientToAngle', 'viewTarget', 'zoomAndPan', 'currentScale',
  'currentTranslate', 'useCurrentView', 'currentView',
  'pixelUnitToMillimeterX', 'pixelUnitToMillimeterY',
  'screenPixelToMillimeterX', 'screenPixelToMillimeterY',
  'suspendRedraw', 'unsuspendRedraw', 'unsuspendRedrawAll', 'forceRedraw',
  'pauseAnimations', 'unpauseAnimations', 'animationsPaused', 'getCurrentTime',
  'setCurrentTime', 'getIntersectionList', 'getEnclosureList',
  'checkIntersection', 'checkEnclosure', 'deselectAll', 'createSVGNumber',
  'createSVGLength', 'createSVGAngle', 'createSVGPoint', 'createSVGMatrix',
  'createSVGRect', 'createSVGTransform', 'createSVGTransformFromMatrix',
  'getElementById', 'getNumberOfChars', 'getComputedTextLength',
  'getSubStringLength', 'getStartPositionOfChar', 'getEndPositionOfChar',
  'getExtentOfChar', 'getRotationOfChar', 'getCharNumAtPosition',
  'selectSubString', 'beginElement', 'beginElementAt', 'endElement',
  'endElementAt', 'getStartTime', 'getSimpleDuration', 'targetElement',
  'nearestViewportElement', 'farthestViewportElement', 'getTransformToElement',
  'fx', 'fy', 'fr',
]);

// Union of all `Node` subclass WebIDL surfaces (`Element`, `Document`,
// `ShadowRoot`, `DocumentFragment`, `CharacterData`, `DocumentType`,
// `ProcessingInstruction`, `Attr`). Used to resolve closed-world non-IDL
// property reads on generic `O:Node` (such as IE-only `uniqueID`) per HTML
// §4.10.3 / §3.1.3 instead of falling back to untyped `O:?`.
const ALL_NODE_IDL_MEMBERS = new Set([
  ...ALL_ELEMENT_IDL_MEMBERS,
  ...KNOWN_DOCUMENT_IDL_MEMBERS,
  ...KNOWN_SHADOWROOT_IDL_MEMBERS,
  ...KNOWN_CHARDATA_IDL_MEMBERS,
  'publicId', 'systemId', 'specified', 'ownerElement',
]);

// Members belonging exclusively to `Node` / `Element` or `Function.prototype`
// that are guaranteed absent from the WebIDL `Window` interface. On `Window`,
// they can only resolve via own/global writes, prototype mutations, or HTML
// §7.2.2 named properties (`Window | HTMLElement | HTMLCollection | undefined`).
const KNOWN_NON_WINDOW_IDL_MEMBERS = new Set([
  ...ELEMENT_ONLY_DOM_MEMBERS,
  'nodeType', 'nodeName', 'parentNode', 'parentElement', 'childNodes',
  'firstChild', 'lastChild', 'previousSibling', 'nextSibling', 'ownerDocument',
  'textContent', 'apply', 'call', 'bind',
]);

// WHATWG HTML Living Standard §8.1.7.2 (`GlobalEventHandlers`), §8.1.7.3
// (`WindowEventHandlers`), `Document`, and legacy HTML/SVG element event
// handler content attributes. Non-IDL `on*` property names (such as custom
// framework events `oninserted`, `onshown`, `onshow`, `onhide`, `onhidden`)
// do NOT reflect inline HTML content attributes onto DOM nodes.
const KNOWN_HTML_EVENT_HANDLER_ATTRS = new Set([
  // GlobalEventHandlers + CSS Animations/Transitions + Pointer/Touch/Clipboard/CSP/Selection
  'onabort', 'onauxclick', 'onbeforeinput', 'onbeforematch', 'onbeforetoggle',
  'onblur', 'oncancel', 'oncanplay', 'oncanplaythrough', 'onchange', 'onclick',
  'onclose', 'oncommand', 'oncontentvisibilityautostatechange', 'oncontextlost',
  'oncontextmenu', 'oncontextrestored', 'oncopy', 'oncuechange', 'oncut',
  'ondblclick', 'ondrag', 'ondragend', 'ondragenter', 'ondragexit', 'ondragleave',
  'ondragover', 'ondragstart', 'ondrop', 'ondurationchange', 'onemptied',
  'onended', 'onerror', 'onfocus', 'onfocusin', 'onfocusout', 'onformdata',
  'ongotpointercapture', 'oninput', 'oninvalid', 'onkeydown', 'onkeypress',
  'onkeyup', 'onload', 'onloadeddata', 'onloadedmetadata', 'onloadstart',
  'onlostpointercapture', 'onmousedown', 'onmouseenter', 'onmouseleave',
  'onmousemove', 'onmouseout', 'onmouseover', 'onmouseup', 'onmousewheel',
  'onpaste', 'onpause', 'onplay', 'onplaying', 'onpointercancel', 'onpointerdown',
  'onpointerenter', 'onpointerleave', 'onpointermove', 'onpointerout',
  'onpointerover', 'onpointerrawupdate', 'onpointerup', 'onprogress',
  'onratechange', 'onreset', 'onresize', 'onscroll', 'onscrollend',
  'onscrollsnapchange', 'onscrollsnapchanging', 'onsearch',
  'onsecuritypolicyviolation', 'onseeked', 'onseeking', 'onselect',
  'onselectionchange', 'onselectstart', 'onslotchange', 'onstalled',
  'onsubmit', 'onsuspend', 'ontimeupdate', 'ontoggle', 'ontouchcancel',
  'ontouchend', 'ontouchmove', 'ontouchstart', 'ontransitioncancel',
  'ontransitionend', 'ontransitionrun', 'ontransitionstart', 'onvolumechange',
  'onwaiting', 'onwebkitanimationend', 'onwebkitanimationiteration',
  'onwebkitanimationstart', 'onwebkittransitionend', 'onwheel',
  'onanimationcancel', 'onanimationend', 'onanimationiteration', 'onanimationstart',
  'oncompositionend', 'oncompositionstart', 'oncompositionupdate',
  // WindowEventHandlers & Document & legacy HTML/SVG element event handler attributes
  'onafterprint', 'onappinstalled', 'onbeforeinstallprompt', 'onbeforeprint',
  'onbeforeunload', 'ondevicemotion', 'ondeviceorientation',
  'ondeviceorientationabsolute', 'onfullscreenchange', 'onfullscreenerror',
  'ongamepadconnected', 'ongamepaddisconnected', 'onhashchange',
  'onlanguagechange', 'onmessage', 'onmessageerror', 'onoffline', 'ononline',
  'onpagehide', 'onpagereveal', 'onpageshow', 'onpageswap', 'onpopstate',
  'onpointerlockchange', 'onpointerlockerror', 'onprerenderingchange',
  'onfreeze', 'onresume', 'onreadystatechange', 'onrejectionhandled',
  'onstorage', 'onunhandledrejection', 'onunload', 'onvisibilitychange',
  'onbegin', 'onrepeat', 'onend', 'onbounce', 'onfinish', 'onstart',
  'onbeforecopy', 'onbeforecut', 'onbeforepaste',
]);

function createGetPropOpaque(deps, hooks) {
  const {
    allocChildSym, allocSourceSym, dbRoot, dbType, domCellKey, domCellRead,
    domStateFallbackRead, flushDetachedAnchorSubtree, formulaForValue, hasOwn,
    isLiveEmptyDomCollection, isTrackedDomSubtreeCell, iteratedElementTypeForValue, parentScopeFromSym,
    readTrackedDomSubtreeHtml, readTypeToSort, recordSourceDelivery,
    sourceLabelToReason, staticDomAttrsForDomCell,
  } = deps;
  const {
    builtinCtorValue, builtinInstanceTypeOfCtor, builtinProtoId,
    lookupFnCellCustomProto, lookupUserBuiltinProto,
    resolveComputedWriteForProp, unknownBuiltinMember,
  } = hooks;

  function lookupOpaqueProp(ctx, state, obj, instr, loc) {
    const db = ctx.typeDB;
    if (obj && typeof obj.domCell === 'string' && obj.domCell.startsWith('cel:') &&
        (instr.propName === 'outerHTML' || instr.propName === 'innerHTML' || instr.propName === 'getHTML')) {
      flushDetachedAnchorSubtree(ctx, state, obj.domCell);
    }
    if (obj.typeName === 'Symbol' && instr.propName === 'description' &&
        obj.symbolName && obj.symbolName !== 'any') {
      if (obj.symbolName.startsWith('unique:')) {
        if (obj.symbolDesc === undefined && obj.hasExactDesc) {
          let dv = D.withFormula(D.concrete(undefined, undefined, loc, obj.labels), SMT.mkConst(undefined));
          if (obj.assumptionIds && obj.assumptionIds.length > 0) dv = D.withAssumptionIds(dv, obj.assumptionIds);
          return dv;
        }
        if (typeof obj.symbolDesc === 'string') {
          let dv = D.withFormula(D.concrete(obj.symbolDesc, 'string', loc, obj.labels), SMT.mkConst(obj.symbolDesc));
          if (obj.assumptionIds && obj.assumptionIds.length > 0) dv = D.withAssumptionIds(dv, obj.assumptionIds);
          return dv;
        }
        return D.join(
          D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels),
          D.concrete(undefined, undefined, loc, obj.labels)
        );
      }
      const descStr = obj.symbolName.startsWith('for:')
        ? obj.symbolName.slice(4)
        : ('Symbol.' + obj.symbolName);
      let dv = D.withFormula(D.concrete(descStr, 'string', loc, obj.labels), SMT.mkConst(descStr));
      if (obj.assumptionIds && obj.assumptionIds.length > 0) dv = D.withAssumptionIds(dv, obj.assumptionIds);
      return dv;
    }
    if (obj.boundCall && obj.fnCell) {
      const fnHeapCell = D.overlayGetField(state.heap, obj.fnCell, instr.propName);
      if (fnHeapCell && fnHeapCell.fields && fnHeapCell.fields[instr.propName] !== undefined) {
        return fnHeapCell.fields[instr.propName];
      }
      if (fnHeapCell) {
        const cw = D.cellMeta(fnHeapCell, 'computedWrite');
        const effCw = resolveComputedWriteForProp(fnHeapCell, cw, instr.propName, loc);
        if (effCw) {
          const customP = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'fields', loc);
          return D.join(effCw, customP !== undefined ? customP : D.concrete(undefined, undefined, loc), db);
        }
        const customP = lookupFnCellCustomProto(ctx, state, fnHeapCell, instr.propName, 'fields', loc);
        if (customP !== undefined) return customP;
      }
    }
    // DOM state channel: a value analyzed code wrote through
    // this same access path wins over the opaque read. The
    // stored value carries its own labels and formula, so taint
    // and symbolic reasoning flow through the DOM unbroken.
    const tracked = domCellRead(state, obj.domCell, instr.propName);
    if (tracked) return tracked;
    if (!obj.domCell && ctx && ctx.tamper.builtinProtoTouched && db && obj.typeName) {
      const tdG = dbType(db, obj.typeName);
      if (tdG && typeof tdG.builtinName === 'string') {
        const gTracked = domCellRead(state, 'dom:global:' + tdG.builtinName, instr.propName);
        if (gTracked) return gTracked;
      }
    }
    const aliasGap = globalVarAliasGap(ctx, obj, instr.propName, loc, false);
    if (aliasGap) return D.opaque([aliasGap.id], null, loc, obj.labels);
    if (obj.refinedProps && hasOwn(obj.refinedProps, instr.propName) &&
        GEN.refinementLive(ctx, obj.refinedProps)) {
      return obj.refinedProps[instr.propName];
    }
    const viaDom = domStateFallbackRead(ctx, state, obj, instr.propName, loc);
    if (viaDom) return viaDom;
    const buildElemTypesValue = (chainIds, sym) => {
      if (!obj.elemTypes || obj.typeName !== 'Array') return null;
      const parts = obj.elemTypes.split('|');
      const nextJd = nextJsonDepthForRead(ctx, state, obj, !!instr.isOwnKey);
      const outVars = [];
      for (let pi = 0; pi < parts.length; pi++) {
        let v = D.opaque(chainIds, parts[pi], loc, obj.labels);
        if (obj.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated))) {
          v = Object.freeze(Object.assign({}, v, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true }));
        } else if ((obj.jsonDecoded || obj.jsonOrProto) && !(ctx && ctx.opaque.jsonOrProtoMutated)) {
          v = Object.freeze(Object.assign({}, v, { jsonOrProto: true }));
        }
        if (sym && parts[pi] === 'String') v = D.withFormula(v, sym);
        outVars.push(v);
      }
      return outVars.length === 1 ? outVars[0] : D.disjunct(outVars, loc);
    };
    const narrowJsonOrProtoCallableVal = (baseVal) => narrowJsonOrProtoCallableValShared(
      ctx, baseVal, loc, builtinCtorValue, jsonPropCallableKindsMask(ctx)
    );
    const opaqueOwnFallback = (ownOnly) => {
      const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
      const isArrNumProp = obj.typeName === 'Array' && /^\d+$/.test(instr.propName);
      const canPropagateJsonOrProto = () => !!(
        (obj.jsonDecoded || obj.jsonOrProto) &&
        !(ctx && ctx.opaque.jsonOrProtoMutated) &&
        instr.propKind !== 'symbol' &&
        (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array' || obj.typeName === 'Function') &&
        protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
        protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
        (obj.typeName ? true : (
          protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)))
      );
      const objNotFunction = !!(
        obj.jsonDecoded ||
        obj.typeName === 'Object' || obj.typeName === 'Array' ||
        (obj.typeNames && obj.typeNames.size > 0 &&
          !obj.typeNames.has('Function') &&
          !obj.typeNames.has('GlobalObjectCtor') && !obj.typeNames.has('GlobalArrayCtor') &&
          !obj.typeNames.has('GlobalFunctionCtor') && !obj.typeNames.has('GlobalStringCtor') &&
          !obj.typeNames.has('GlobalNumber') && !obj.typeNames.has('GlobalBoolean'))
      );
      const objPureObjOrArr = !!(
        (obj.typeName === 'Object' || obj.typeName === 'Array') &&
        !(obj.typeNames && obj.typeNames.size > 1)
      );
      const canMarkNoStringProto = () => !!(
        (obj.jsonDecoded || (obj.noStringProto && objNotFunction)) &&
        (objPureObjOrArr || instr.propName !== '__proto__') &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoExoticWritten)) &&
        protoCellHasNoExoticStringProto(state, 'builtin:Object.prototype') &&
        protoCellHasNoExoticStringProto(state, 'builtin:Array.prototype') &&
        (objPureObjOrArr && obj.jsonDecoded ? true : (
          protoCellHasNoExoticStringProto(state, 'builtin:Boolean.prototype') &&
          protoCellHasNoExoticStringProto(state, 'builtin:Number.prototype') &&
          (objPureObjOrArr ? true : protoCellHasNoExoticStringProto(state, 'builtin:String.prototype'))
        ))
      );
      const isOwnOrNonProto = !!(ownOnly || instr.isOwnKey || instr.propName === 'length' || !KNOWN_JSON_PROTO_PROPS.has(instr.propName));
      const protoCellHasNoCallableForProp = (pid) => {
        const pc = state && state.heap ? D.overlayGet(state.heap, pid) : null;
        if (!pc) return true;
        if ((pc.getters && Object.keys(pc.getters).length > 0) ||
            D.cellMeta(pc, 'hasAccessor') || D.cellMeta(pc, 'any') ||
            D.cellMeta(pc, 'widened') || D.cellMeta(pc, 'opaqueSource') ||
            pc.protoUnknown) {
          return false;
        }
        if (D.cellProtos(pc).some(p => p !== null && !(pid !== 'builtin:Object.prototype' && p === 'builtin:Object.prototype'))) {
          return false;
        }
        if (pc.fields && hasOwn(pc.fields, instr.propName) && valueMayBeCallable(state, pc.fields[instr.propName])) {
          return false;
        }
        const cw = D.cellMeta(pc, 'computedWrite');
        if (cw && cwKeyCouldMatchProp(D.cellMeta(pc, 'computedWriteKey'), instr.propName)) {
          if (!D.cellMeta(pc, 'cwCallableTracked')) return false;
          const cwCk = D.cellMeta(pc, 'cwCallableKey');
          if (cwCk && cwCk.kind !== D.V.BOTTOM && cwKeyCouldMatchProp(cwCk, instr.propName)) {
            return false;
          }
        }
        return true;
      };
      const canNarrowOwnBase = () => !!(
        isOwnOrNonProto &&
        objNotFunction &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)) &&
        (ownOnly || instr.isOwnKey || (
          protoCellHasNoCallableForProp('builtin:Object.prototype') &&
          protoCellHasNoCallableForProp('builtin:Array.prototype') &&
          ((obj.typeName === 'Object' || obj.typeName === 'Array') && !(obj.typeNames && obj.typeNames.size > 1) && obj.jsonDecoded ? true : (
            protoCellHasNoCallableForProp('builtin:String.prototype') &&
            protoCellHasNoCallableForProp('builtin:Number.prototype') &&
            protoCellHasNoCallableForProp('builtin:Boolean.prototype')
          ))
        ))
      );
      const canNarrowNonCallableOwn = () => !!(
        canNarrowOwnBase() &&
        !jsonPropCallableMayMatchProp(ctx, instr.propName)
      );
      const canNarrowBoundedCallableOwn = () => !!(
        canNarrowOwnBase() &&
        (jsonPropCallableKindsMask(ctx) & JSON_CALLABLE_KIND.Other) === 0
      );
      const typedElemType = ((isArrNumProp || (obj.typeName === 'Object' && isOwnOrNonProto && instr.propKind !== 'symbol')) &&
        obj.innerType && dbType(db, obj.innerType)) ? obj.innerType : null;
      if (obj.formula && obj.formula.symName &&
          obj.labels && obj.labels.size > 0) {
        const parentName = obj.formula.symName;
        const scope = parentScopeFromSym(ctx, parentName);
        const childName = parentName + '.' + instr.propName;
        const childMeta = obj.jsonDecoded ? { jsonEncoded: true } : undefined;
        const childSym = allocChildSym(ctx, childName, parentName, instr.propName, scope, childMeta);
        if (isArrNumProp && obj.elemTypes) {
          const etv = buildElemTypesValue(chainIds, childSym);
          if (etv) return etv;
        }
        let v = D.opaque(chainIds, typedElemType, loc, obj.labels);
        if (obj.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
            isOwnOrNonProto) {
          const nextJd = nextJsonDepthForRead(ctx, state, obj, !!(ownOnly || instr.isOwnKey));
          v = Object.freeze(Object.assign({}, v, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true }));
        } else if (canPropagateJsonOrProto()) {
          v = Object.freeze(Object.assign({}, v, canMarkNoStringProto() ? { jsonOrProto: true, noStringProto: true } : { jsonOrProto: true }));
          if (!v.typeName && !(v.typeNames && v.typeNames.size > 0)) {
            if (canNarrowNonCallableOwn()) {
              v = D.withTypeNames(v, NON_CALLABLE_JSON_OR_PROTO_TYPES);
            } else if (canNarrowBoundedCallableOwn()) {
              v = narrowJsonOrProtoCallableVal(v);
            }
          }
        }
        return D.withFormula(v, childSym);
      }
      if (isArrNumProp && obj.elemTypes) {
        const etv = buildElemTypesValue(chainIds, null);
        if (etv) return etv;
      }
      if (obj.formula) {
        const a = ctx.assumptions.raise(
          REASONS.UNSOLVABLE_MATH,
          'property `' + instr.propName + '` on ' +
          (obj.typeName || 'opaque') + ' not in TypeDB; ' +
          'receiver formula cannot be propagated',
          loc,
          { chain: chainIds.length > 0 ? chainIds : undefined }
        );
        chainIds.push(a.id);
      }
      if (typedElemType) {
        return D.opaque(chainIds, typedElemType, loc, obj.labels);
      }
      let out = D.opaque(chainIds, null, loc, obj.labels);
      if (obj.jsonDecoded && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated)) &&
          isOwnOrNonProto) {
        const nextJd = nextJsonDepthForRead(ctx, state, obj, !!(ownOnly || instr.isOwnKey));
        out = Object.freeze(Object.assign({}, out, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true }));
      } else if (canPropagateJsonOrProto()) {
        out = Object.freeze(Object.assign({}, out, canMarkNoStringProto() ? { jsonOrProto: true, noStringProto: true } : { jsonOrProto: true }));
        if (canNarrowNonCallableOwn()) {
          out = D.withTypeNames(out, NON_CALLABLE_JSON_OR_PROTO_TYPES);
        } else if (canNarrowBoundedCallableOwn()) {
          out = narrowJsonOrProtoCallableVal(out);
        }
      }
      return out;
    };
    if (db && obj.typeName) {
      if (instr.propName === '__proto__') {
        const tdG = dbType(db, obj.typeName);
        const gCellKey = (tdG && typeof tdG.builtinName === 'string') ? ('dom:global:' + tdG.builtinName) : null;
        const gc = gCellKey && state && state.heap ? D.overlayGetStruct(state.heap, gCellKey) : null;
        if (gc) {
          const gProtos = D.cellProtos(gc);
          const gPo = D.cellMeta(gc, 'protoOpaque');
          if (gProtos.length > 0 || gc.protoUnknown) {
            let gAcc = null;
            for (let gi = 0; gi < gProtos.length; gi++) {
              const pv = gProtos[gi] === null
                ? D.concrete(null, 'null', loc)
                : D.withProtoPath(D.objectRef(gProtos[gi], protoRefTypeName(state, gProtos[gi]), loc), ['__proto__']);
              gAcc = gAcc ? D.join(gAcc, pv, db) : pv;
            }
            if (gc.protoUnknown) {
              const unkP = (gPo && gPo.kind !== D.V.BOTTOM)
                ? D.withProtoPath(gPo, ['__proto__'])
                : D.opaque([], null, loc);
              gAcc = gAcc ? D.join(gAcc, unkP, db) : unkP;
            }
            return gAcc;
          }
        }
        const ctorParent = builtinCtorDefaultParent(db, obj.typeName);
        if (ctorParent) {
          const pVal = ctorParent.kind === 'opaque'
            ? D.opaque([], ctorParent.typeName, loc)
            : D.objectRef(ctorParent.objId, ctorParent.typeName, loc);
          return D.withProtoPath(pVal, ['__proto__']);
        }
      }
      if (instr.propName === 'prototype') {
        // `X.prototype` of a built-in constructor is a real heap object
        // analysed code can extend (`String.prototype.fmt = …`).
        const tdP = dbType(db, obj.typeName);
        if (tdP && tdP.noPrototype) {
          return D.concrete(undefined, undefined, loc);
        }
        const instType = builtinInstanceTypeOfCtor(db, obj);
        if (instType) {
          const viaCtor = !!((obj._protoPath && obj._protoPath.indexOf('constructor') !== -1) ||
            obj.implicitProtoKey === 'constructor');
          const ref = D.objectRef(builtinProtoId(instType), instType, loc);
          return D.withProtoPath(ref, [viaCtor ? 'constructor.prototype' : (instType + '.prototype')]);
        }
      }
      // ECMA-262 §10.4.2.4 (Array) & §10.4.3.5 (String): `length` is an own
      // non-configurable data property on every Array/String exotic object
      // and can never inherit from Array.prototype/String.prototype/Object.prototype.
      const isOwnNonConfigLength = instr.propName === 'length' && !obj.domCell &&
        (obj.typeName === 'Array' || obj.typeName === 'String');
      // ECMA-262 §10.2.9 / §10.3: built-in functions and constructors carry own
      // `name` and `length` properties (configurable, non-writable). Unless
      // deleted or redefined, prototype writes on `Object.prototype` /
      // `Function.prototype` never shadow them — let the dedicated built-in
      // constructor / Function handlers below resolve them (including any own
      // writes on `dom:global:*`).
      const isOwnBuiltinFnProp = !obj.domCell &&
        (instr.propName === 'name' || instr.propName === 'length') &&
        (obj.typeName === 'Function' || !!KNOWN_BUILTIN_CTOR_PROPS[obj.typeName]) &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropDeleted)) &&
        (() => {
          const tdFn = dbType(db, obj.typeName);
          const gcKey = (tdFn && typeof tdFn.builtinName === 'string')
            ? ('dom:global:' + tdFn.builtinName) : null;
          const gc = gcKey && state.heap ? D.overlayGetStruct(state.heap, gcKey) : null;
          return !(gc && (D.cellMeta(gc, 'hasDeletedProp') || (gc.deleted && gc.deleted.has(instr.propName))));
        })();
      // ECMA-262 §10.1.8.1 (OrdinaryGet): own properties always take
      // precedence over [[Prototype]]. Proven own keys (`Object.keys(o)`)
      // never consult built-in prototypes; Opaque receivers that may hold
      // arbitrary own properties (JSON.parse results, generic Objects,
      // indexed Strings/Arrays, or tainted non-primitive objects) must join
      // their own-property fallback with any inherited prototype value.
      const userDef = (instr.isOwnKey || isOwnNonConfigLength || isOwnBuiltinFnProp)
        ? undefined
        : lookupUserBuiltinProto(ctx, state, obj.typeName, instr.propName, undefined, loc);
      const makeStrIdxChar = () => {
        let ch = D.opaque(obj.assumptionIds ? obj.assumptionIds.slice() : [], 'String', loc, obj.labels);
        if (obj.labels && obj.labels.size > 0) {
          const subF = TF.propagate('substring', TF.factsOfValue(obj));
          if (subF) ch = D.withSanitizedFor(ch, subF);
        }
        return Object.freeze(Object.assign({}, ch, {
          strPattern: Object.freeze({ prefix: '', suffix: '', exactLength: 1 }),
        }));
      };
      const strIdxCheck = obj.typeName === 'String' && /^(0|[1-9]\d*)$/.test(instr.propName)
        ? Number(instr.propName) : -1;
      if (strIdxCheck >= 0 && strIdxCheck < 0x1fffffffffffff) {
        const sp = obj.strPattern;
        const defIn = !!(sp && ((typeof sp.exactLength === 'number' && strIdxCheck < sp.exactLength) ||
          (typeof sp.minLength === 'number' && strIdxCheck < sp.minLength)));
        const defOut = !!(sp && ((typeof sp.exactLength === 'number' && strIdxCheck >= sp.exactLength) ||
          (typeof sp.maxLength === 'number' && strIdxCheck >= sp.maxLength)));
        if (defIn) return makeStrIdxChar();
        if (defOut) {
          if (userDef !== undefined) return userDef;
          if (!builtinProtoHasOpaqueMeta(state, 'String')) {
            return D.concrete(undefined, undefined, loc);
          }
        }
        if (!defOut && userDef !== undefined) {
          return D.join(makeStrIdxChar(), userDef, db);
        }
      }
      if (userDef !== undefined) {
        const knownCtorSet = KNOWN_BUILTIN_CTOR_PROPS[obj.typeName];
        if (knownCtorSet && !knownCtorSet.has(instr.propName)) {
          const tdCtorU = dbType(db, obj.typeName);
          const gcKeyU = (tdCtorU && typeof tdCtorU.builtinName === 'string')
            ? ('dom:global:' + tdCtorU.builtinName) : null;
          const gcU = gcKeyU && state.heap ? D.overlayGetStruct(state.heap, gcKeyU) : null;
          const gcOpaqueU = !!(gcU && (D.cellMeta(gcU, 'any') || D.cellMeta(gcU, 'widened') ||
            D.cellMeta(gcU, 'opaqueSource') || D.cellMeta(gcU, 'hasAccessor') ||
            (gcU.getters && Object.keys(gcU.getters).length > 0)));
          if (!gcOpaqueU) {
            const gcCwU = gcU ? resolveComputedWriteForProp(gcU, D.cellMeta(gcU, 'computedWrite'), instr.propName, loc) : null;
            return (gcCwU && gcCwU.kind !== D.V.BOTTOM) ? D.join(gcCwU, userDef, db) : userDef;
          }
        }
        const isStrIdx = obj.typeName === 'String' && /^\d+$/.test(instr.propName);
        const isPrimOpaque = PRIMITIVE_OPAQUE_TYPES.has(obj.typeName);
        const isJsonArrNonIdx = !!(obj.typeName === 'Array' &&
          (obj.jsonDecoded || (obj.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) &&
          !(ctx && ctx.opaque.arrayNonIdxMutated) && !/^\d+$/.test(instr.propName));
        const mayHaveUnknownOwn = !isJsonArrNonIdx && !!(
          isStrIdx ||
          (obj.jsonDecoded && !isPrimOpaque) ||
          obj.typeName === 'Object' ||
          (obj.typeName === 'Array' && (/^\d+$/.test(instr.propName) || (obj.labels && obj.labels.size > 0))) ||
          (obj.labels && obj.labels.size > 0 && !isPrimOpaque)
        );
        if (!mayHaveUnknownOwn) return userDef;
        return D.join(opaqueOwnFallback(true), userDef, db);
      }
      if (isLiveEmptyDomCollection(state, obj)) {
        if (instr.propName === 'length') return D.concrete(0, 'number', loc);
        if (/^\d+$/.test(instr.propName)) return D.concrete(undefined, undefined, loc);
      } else {
        const liveColP = liveDomCollectionInfo(state, obj, db);
        const effExactLenP = typeof obj.domExactLen === 'number'
          ? obj.domExactLen
          : (liveColP ? liveColP.length : null);
        if (typeof effExactLenP === 'number') {
          if (instr.propName === 'length') return D.concrete(effExactLenP, 'number', loc);
          if (/^(?:0|[1-9]\d*)$/.test(instr.propName) && Number(instr.propName) >= effExactLenP) {
            return D.concrete(undefined, undefined, loc);
          }
        }
      }
      // WHATWG DOM §4.9: static HTML attributes for unique-id and currentScript
      // elements whose attributes have not been dynamically mutated in `state.heap`.
      if (obj.domCell && obj.typeName === 'NamedNodeMap' && obj.domCell.endsWith('.attributes')) {
        const staticAttrs = staticDomAttrsForDomCell(ctx, state, obj.domCell.slice(0, -'.attributes'.length));
        if (staticAttrs) {
          if (instr.propName === 'length') return D.concrete(staticAttrs.length, 'number', loc);
          if (/^(?:0|[1-9]\d*)$/.test(instr.propName)) {
            const idx = Number(instr.propName);
            if (idx < staticAttrs.length) {
              return D.withDomCell(
                D.opaque(obj.assumptionIds || [], 'Attr', loc, obj.labels),
                obj.domCell + '[' + idx + ']'
              );
            }
            return D.concrete(undefined, undefined, loc);
          }
        }
      } else if (obj.domCell && obj.typeName === 'Attr') {
        const am = /^(.+)\.attributes\[(\d+)\]$/.exec(obj.domCell);
        if (am) {
          const staticAttrs = staticDomAttrsForDomCell(ctx, state, am[1]);
          const idx = Number(am[2]);
          if (staticAttrs && idx < staticAttrs.length) {
            if (instr.propName === 'name' || instr.propName === 'nodeName' || instr.propName === 'localName') {
              return D.concrete(staticAttrs[idx].name, 'string', loc);
            }
            if (instr.propName === 'value' || instr.propName === 'nodeValue') {
              return D.concrete(staticAttrs[idx].value, 'string', loc);
            }
            if (instr.propName === 'specified') {
              return D.concrete(true, 'boolean', loc);
            }
          }
        } else if (obj.domCell.startsWith('celchild:celdoc:parsed-html:') &&
            obj.domCell.endsWith('.attributes[*]') && state && state.heap) {
          const baseCid = obj.domCell.slice(0, -'.attributes[*]'.length);
          D.noteAuxMetaRead(state.heap, baseCid, D.AUX_META_DOM_SUBTREE);
          const pc = D.overlayGetStruct(state.heap, baseCid);
          if (pc && pc.meta) {
            if (instr.propName === 'name' || instr.propName === 'nodeName' || instr.propName === 'localName') {
              const nv = pc.meta.domParsedAttrNames;
              if (nv && ((nv.kind === D.V.CONCRETE && typeof nv.value === 'string' && nv.value !== '') ||
                         (nv.kind === D.V.ONE_OF && nv.typeName === 'string' && nv.values.length > 0))) {
                return nv;
              }
            }
            if (instr.propName === 'value' || instr.propName === 'nodeValue') {
              const vv = pc.meta.domParsedAttrVals;
              if (vv && ((vv.kind === D.V.CONCRETE && typeof vv.value === 'string') ||
                         (vv.kind === D.V.ONE_OF && vv.typeName === 'string' && vv.values.length > 0))) {
                return vv;
              }
            }
            if (instr.propName === 'specified') {
              return D.concrete(true, 'boolean', loc);
            }
          }
        }
      }
      if ((obj.typeName === 'Text' || obj.domSelfTag === '#text') &&
          (instr.propName === 'data' || instr.propName === 'textContent' || instr.propName === 'nodeValue') &&
          obj.formula && obj.formula.value && obj.formula.value.kind === 'str' &&
          (!obj.labels || obj.labels.size === 0)) {
        return D.concrete(obj.formula.value.val, 'string', loc);
      }
      // Standard DOM Node/Element metadata derivable directly from the TypeDB
      // inheritance chain and `db.tagMap` (e.g. `HTMLButtonElement.nodeType === 1`,
      // `HTMLButtonElement.nodeName === 'BUTTON'`, `Document.nodeType === 9`).
      // Evaluated before generic TypeDB prop fallback so concrete tag/nodeType
      // values take precedence over `Node.nodeType: Number` / `Element.tagName: String`.
      if (instr.propName === 'nodeType' || instr.propName === 'nodeName' ||
          instr.propName === 'tagName' || instr.propName === 'localName' ||
          instr.propName === 'namespaceURI') {
        let curT = obj.typeName;
        let isElement = false;
        let isHtmlEl = false;
        let isSvgEl = false;
        let isMathEl = false;
        let isDocument = false;
        const seenT = new Set();
        while (curT && !seenT.has(curT)) {
          seenT.add(curT);
          if (curT === 'HTMLElement') isHtmlEl = true;
          else if (curT === 'SVGElement') isSvgEl = true;
          else if (curT === 'MathMLElement') isMathEl = true;
          if (curT === 'Element') { isElement = true; break; }
          if (curT === 'Document') { isDocument = true; break; }
          const td = dbType(db, curT);
          curT = td && td.extends ? td.extends : null;
        }
        if (instr.propName === 'namespaceURI') {
          if (isElement && (!obj.labels || obj.labels.size === 0)) {
            if (isSvgEl) return D.concrete('http://www.w3.org/2000/svg', 'string', loc);
            if (isMathEl) return D.concrete('http://www.w3.org/1998/Math/MathML', 'string', loc);
            if (isHtmlEl ||
                obj.domCell === 'dom:Document.documentElement' ||
                obj.domCell === 'dom:Document.head' ||
                obj.domCell === 'dom:Document.body') {
              return D.concrete('http://www.w3.org/1999/xhtml', 'string', loc);
            }
          } else if (isDocument ||
              obj.typeName === 'DocumentFragment' || obj.typeName === 'ShadowRoot' ||
              obj.typeName === 'Text' || obj.domSelfTag === '#text' ||
              obj.typeName === 'Comment' || obj.domSelfTag === '#comment') {
            return D.concrete(undefined, undefined, loc);
          }
        } else if (instr.propName === 'nodeType') {
          if (isElement) return D.concrete(1, 'number', loc);
          if (isDocument) return D.concrete(9, 'number', loc);
          if (obj.typeName === 'DocumentFragment' || obj.typeName === 'ShadowRoot') return D.concrete(11, 'number', loc);
          if (obj.typeName === 'Text' || obj.domSelfTag === '#text') return D.concrete(3, 'number', loc);
          if (obj.typeName === 'Comment' || obj.domSelfTag === '#comment') return D.concrete(8, 'number', loc);
          if (obj.typeName === 'Attr') return D.concrete(2, 'number', loc);
          if (obj.typeName === 'CDATASection') return D.concrete(4, 'number', loc);
          if (obj.typeName === 'ProcessingInstruction') return D.concrete(7, 'number', loc);
          if (obj.typeName === 'DocumentType') return D.concrete(10, 'number', loc);
          if (obj.typeName === 'CharacterData') return D.oneOf([3, 4, 7, 8], 'number', loc);
          if ((!obj.typeNames || obj.typeNames.size <= 1) &&
              (obj.typeName === 'Node' || D.typeChainIncludes(db, obj.typeName, 'Node'))) {
            let ntVal = D.interval(1, 12, loc, obj.labels, true);
            if (obj.assumptionIds && obj.assumptionIds.length > 0) {
              ntVal = D.withAssumptionIds(ntVal, obj.assumptionIds);
            }
            return ntVal;
          }
        } else if (obj.typeName === 'DocumentFragment' || obj.typeName === 'ShadowRoot') {
          if (instr.propName === 'nodeName') return D.concrete('#document-fragment', 'string', loc);
          return D.concrete(undefined, undefined, loc);
        } else if (obj.typeName === 'Text' || obj.domSelfTag === '#text') {
          if (instr.propName === 'nodeName') return D.concrete('#text', 'string', loc);
          return D.concrete(undefined, undefined, loc);
        } else if (obj.typeName === 'Comment' || obj.domSelfTag === '#comment') {
          if (instr.propName === 'nodeName') return D.concrete('#comment', 'string', loc);
          return D.concrete(undefined, undefined, loc);
        } else if (isElement) {
          let uniqueTag = (obj.domSelfTag && obj.domSelfTag.charCodeAt(0) !== 35)
            ? obj.domSelfTag
            : uniqueTagForElementType(db, obj.typeName);
          if (!uniqueTag && obj.domCell === 'dom:Document.documentElement') {
            uniqueTag = 'html';
          } else if (!uniqueTag && obj.domCell === 'dom:Document.head') {
            uniqueTag = 'head';
          }
          if (!uniqueTag && obj.domCell && ctx.htmlDomIndex && ctx.htmlDomIndex.byId) {
            const m = /^dom:(?:[A-Za-z]*\.?)?getElementById\(([^()]+)\)$/.exec(obj.domCell);
            if (m) {
              const tags = ctx.htmlDomIndex.byId.get(m[1]);
              if (tags && tags.size === 1) uniqueTag = tags.values().next().value;
            }
          }
          if (uniqueTag) {
            const s = instr.propName === 'localName' ? uniqueTag : uniqueTag.toUpperCase();
            return D.concrete(s, 'string', loc);
          }
          if (typeof obj.domCell === 'string' && obj.domCell.startsWith('celchild:celdoc:parsed-html:') &&
              state && state.heap) {
            D.noteAuxMetaRead(state.heap, obj.domCell, D.AUX_META_DOM_SUBTREE);
            const pc = D.overlayGetStruct(state.heap, obj.domCell);
            const pTags = pc && pc.meta ? pc.meta.domParsedTags : null;
            if (pTags && pTags.kind === D.V.CONCRETE && typeof pTags.value === 'string' && pTags.value !== '') {
              const s = instr.propName === 'localName' ? pTags.value : pTags.value.toUpperCase();
              return D.concrete(s, 'string', loc);
            }
            if (pTags && pTags.kind === D.V.ONE_OF && pTags.typeName === 'string' && pTags.values.length > 0) {
              const mapped = pTags.values.map(t => instr.propName === 'localName' ? t : t.toUpperCase());
              return D.oneOf(mapped, 'string', loc);
            }
          }
          if (obj.domHtml) {
            return Object.freeze(Object.assign({},
              D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels),
              { domHtml: obj.domHtml }));
          }
          // WHATWG DOM §4.9: in a closed-world HTML document without foreign
          // SVG/MathML tags, every HTML Element's `nodeName`/`tagName` (uppercase)
          // and `localName` (lowercase) belongs to the finite set of tags present
          // in the static HTML plus any dynamically created/inserted tags.
          if (ctx && ctx.closedWorld !== false && state && state.heap) {
            const domIdx = ctx.htmlDomIndex;
            if (domIdx && domIdx.isHtmlDocument && !domIdx.hasUnloadedExternalScripts &&
                !domIdx.hasForeignTags && domIdx.allTagsLower) {
              const dc = obj.domCell;
              const isExtCell = typeof dc === 'string' && (
                dc.startsWith('cel:ext:') || dc.startsWith('celchild:cel:ext:') ||
                dc.startsWith('celdoc:') || dc.startsWith('celchild:celdoc:')
              );
              const isExplicitLiveCell = typeof dc === 'string' && !isExtCell && (
                dc === 'dom:Document.documentElement' ||
                dc === 'dom:Document.head' ||
                dc === 'dom:Document.body' ||
                dc.startsWith('dom:getElementById(') ||
                dc.startsWith('dom:querySelector(') ||
                dc.startsWith('dom:script(') ||
                dc.startsWith('dom:customElement(')
              );
              const isMainDocEl = !isExtCell && (isExplicitLiveCell || obj.domMainDoc === true);
              if (isMainDocEl) {
                const tagStar = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:*');
                const extAdC = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted');
                const celAdC = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'celAdoptedMain');
                const anyTagStar = isExplicitLiveCell ? null : D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:*');
                const ok = !(tagStar && tagStar.fields && tagStar.fields['tag:*']) &&
                  !(extAdC && extAdC.fields && extAdC.fields.extDocAdopted) &&
                  !(celAdC && celAdC.fields && celAdC.fields.celAdoptedMain) &&
                  !(anyTagStar && anyTagStar.fields && anyTagStar.fields['anyTag:*']);
                if (ok) {
                  const tagSet = new Set(domIdx.allTagsLower);
                  const dCell = D.overlayGetStruct(state.heap, 'dom:__attrsDirty');
                  if (dCell && dCell.fields) {
                    const dKeys = Object.keys(dCell.fields);
                    for (let di = 0; di < dKeys.length; di++) {
                      const dk = dKeys[di];
                      if (dk.startsWith('tag:') && dk !== 'tag:*') {
                        tagSet.add(dk.slice(4));
                      } else if (!isExplicitLiveCell && dk.startsWith('anyTag:') && dk !== 'anyTag:*') {
                        tagSet.add(dk.slice(7));
                      }
                    }
                  }
                  if (tagSet.size > 0) {
                    const mapped = [];
                    for (const t of tagSet) {
                      mapped.push(instr.propName === 'localName' ? t : t.toUpperCase());
                    }
                    return mapped.length === 1
                      ? D.concrete(mapped[0], 'string', loc, obj.labels)
                      : D.oneOf(mapped, 'string', loc, obj.labels);
                  }
                }
              }
            }
          }
        } else if (isDocument) {
          if (instr.propName === 'nodeName') return D.concrete('#document', 'string', loc);
          if (instr.propName === 'tagName' || instr.propName === 'localName') return D.concrete(undefined, undefined, loc);
        } else if (instr.propName === 'nodeName' && obj.domHtml) {
          return Object.freeze(Object.assign({},
            D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels),
            { domHtml: obj.domHtml }));
        } else if (instr.propName === 'nodeName' && obj.typeName === 'Node' &&
            obj.domMainDoc === true && ctx && ctx.closedWorld !== false && state && state.heap) {
          // WHATWG DOM §4.4: every Node in a closed-world HTML document without
          // foreign SVG/MathML tags or dynamic ProcessingInstruction/DocumentType
          // creation has `nodeName` in `{ uppercase HTML tags } ∪ {#text, #comment,
          // #document, #document-fragment} ∪ { static doctype names }`.
          const domIdxN = ctx.htmlDomIndex;
          if (domIdxN && domIdxN.isHtmlDocument && !domIdxN.hasUnloadedExternalScripts &&
              !domIdxN.hasForeignTags && domIdxN.allTagsLower) {
            const dcN = obj.domCell;
            const isExtN = typeof dcN === 'string' && (
              dcN.startsWith('cel:ext:') || dcN.startsWith('celchild:cel:ext:') ||
              dcN.startsWith('celdoc:') || dcN.startsWith('celchild:celdoc:')
            );
            if (!isExtN) {
              const tagStarN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:*');
              const anyTagStarN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:*');
              const extAdN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted');
              const celAdN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'celAdoptedMain');
              if (!(tagStarN && tagStarN.fields && tagStarN.fields['tag:*']) &&
                  !(anyTagStarN && anyTagStarN.fields && anyTagStarN.fields['anyTag:*']) &&
                  !(extAdN && extAdN.fields && extAdN.fields.extDocAdopted) &&
                  !(celAdN && celAdN.fields && celAdN.fields.celAdoptedMain)) {
                const nameSet = new Set(['#text', '#comment', '#document', '#document-fragment']);
                for (const t of domIdxN.allTagsLower) nameSet.add(t.toUpperCase());
                if (domIdxN.doctypeNames) {
                  for (const dn of domIdxN.doctypeNames) nameSet.add(dn);
                }
                const dCellN = D.overlayGetStruct(state.heap, 'dom:__attrsDirty');
                if (dCellN && dCellN.fields) {
                  const dKeysN = Object.keys(dCellN.fields);
                  for (let di = 0; di < dKeysN.length; di++) {
                    const dk = dKeysN[di];
                    if (dk.startsWith('tag:') && dk !== 'tag:*') {
                      nameSet.add(dk.slice(4).toUpperCase());
                    } else if (dk.startsWith('anyTag:') && dk !== 'anyTag:*') {
                      nameSet.add(dk.slice(7).toUpperCase());
                    }
                  }
                }
                return D.oneOf(Array.from(nameSet), 'string', loc, obj.labels);
              }
            }
          }
        }
      }
      // WHATWG DOM §4.5: a Document is always the root of its node tree and
      // therefore has null parentNode / parentElement / ownerDocument /
      // previousSibling / nextSibling / nodeValue. Evaluated BEFORE
      // `TDB.lookupProp` because Document inherits from Node.
      if ((obj.typeName === 'Document' || D.typeChainIncludes(db, obj.typeName, 'Document')) &&
          (instr.propName === 'parentNode' || instr.propName === 'parentElement' ||
           instr.propName === 'ownerDocument' || instr.propName === 'previousSibling' ||
           instr.propName === 'nextSibling' || instr.propName === 'nodeValue')) {
        return D.concrete(null, 'null', loc);
      }
      // HTML Living Standard §3.1.4 & §4.12.1.1 (`Document.prototype.currentScript`):
      // during synchronous top-level evaluation of a classic `<script>` element
      // in an HTML document, returns that `<script>` element (preserving its
      // static attributes, `src`, `id`, and `dataset`); in ES module scripts
      // and post-top-level async callbacks / event handlers, returns `null`.
      if (obj.domCell === 'dom:global:document' && instr.propName === 'currentScript') {
        if (ctx.htmlDomIndex && ctx.htmlDomIndex.isHtmlDocument) {
          ctx.walk.currentScriptReads = (ctx.walk.currentScriptReads || 0) + 1;
          if (ctx.walk.inTopLevelWalk && ctx.walk.activeTopScriptFile && ctx.htmlDomIndex.scriptAttrsByKey) {
            const sMeta = ctx.htmlDomIndex.scriptAttrsByKey.get(ctx.walk.activeTopScriptFile);
            if (sMeta) {
              if (sMeta.isModule) {
                return D.concrete(null, 'null', loc);
              }
              const useIdCell = !!(sMeta.id && ctx.htmlDomIndex.attrsById && ctx.htmlDomIndex.attrsById.get(sMeta.id));
              const scCell = useIdCell
                ? ('dom:getElementById(' + sMeta.id + ')')
                : ('dom:script(' + ctx.walk.activeTopScriptFile + ')');
              return D.withDomCell(
                D.opaque(obj.assumptionIds || [], 'HTMLScriptElement', loc, obj.labels),
                scCell
              );
            }
          } else if (!ctx.walk.inTopLevelWalk && !ctx.htmlDomIndex.hasUnloadedExternalScripts &&
              ctx.closedWorld !== false) {
            return D.concrete(null, 'null', loc);
          }
        }
        if (ctx.walk.inTopLevelWalk) {
          const curFile = ctx.walk.activeTopScriptFile || (loc && typeof loc.file === 'string' ? loc.file : null);
          const isEsmFile = !!(curFile && ctx.module && ctx.module._esmFiles && ctx.module._esmFiles.has(curFile));
          if (isEsmFile) {
            ctx.walk.currentScriptReads = (ctx.walk.currentScriptReads || 0) + 1;
            return D.concrete(null, 'null', loc);
          }
          if (curFile && !curFile.startsWith('<') && !/\.inline\.\d+\.js$/.test(curFile)) {
            ctx.walk.currentScriptReads = (ctx.walk.currentScriptReads || 0) + 1;
            const scEl = D.withDomCell(
              D.opaque(obj.assumptionIds || [], 'HTMLScriptElement', loc, obj.labels),
              'dom:currentScript:' + curFile
            );
            return D.disjunct([scEl, D.concrete(null, 'null', loc)], loc);
          }
        }
      }
      if (obj.typeName === 'HTMLScriptElement' && instr.propName === 'src' &&
          typeof obj.domCell === 'string' && obj.domCell.startsWith('dom:currentScript:') &&
          !(obj.labels && obj.labels.size > 0)) {
        const curFile = obj.domCell.slice('dom:currentScript:'.length);
        const srcSym = allocSourceSym(ctx, null, loc, 'HTMLScriptElement.src:' + curFile, 'String', 'page', {
          typeName: 'HTMLScriptElement', prop: 'src', file: curFile,
        });
        return D.withFormula(D.opaque(obj.assumptionIds || [], 'String', loc, D.EMPTY_LABELS), srcSym);
      }
      if (obj.jsonOrProto && obj.typeName === 'Function' && instr.propName === 'name' &&
          !obj.domCell && !(obj.typeNames && obj.typeNames.size > 1) &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropDeleted || ctx.opaque.jsonOrProtoMutated)) &&
          !builtinProtoHasOpaqueMeta(state, 'Function') &&
          protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
          protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)) {
        // ECMA-262 §10.2.9 / §10.3.4 / §10.1.9.1: every built-in function has an
        // own non-writable data property `name` (`{ writable: false, configurable: true }`),
        // so neither plain `[[Set]]` writes (`dom:__untracked_writes__`) nor
        // `Function.prototype` mutations can alter or shadow it unless deleted
        // (`jsonPropDeleted`) or redefined (`metaMutated`).
        return Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'String', loc, obj.labels), {
          notMatchRe: Object.freeze({
            source: '^(?!(?:Object|Array|String|Number|Boolean|Function)$)[A-Z]',
            flags: '',
          }),
        }));
      }
      if (instr.propName === 'BYTES_PER_ELEMENT' && hasOwn(GLOBAL_TYPED_ARRAY_BPE, obj.typeName)) {
        return D.concrete(GLOBAL_TYPED_ARRAY_BPE[obj.typeName], 'number', loc);
      }
      const desc = TDB.lookupProp(db, obj.typeName, instr.propName);
      if (desc) {
        // A sub-object of a tracked element (`el.dataset`) is
        // itself tracked, keyed by the receiver's cell plus the
        // property name.
        const isDocSingleton = desc.domIdentity === 'singleton' &&
          (obj.typeName === 'Document' || D.typeChainIncludes(db, obj.typeName, 'Document'));
        const derivedCell = (desc.domIdentity && (!isDocSingleton || obj.domCell === 'dom:global:document'))
          ? domCellKey(desc.domIdentity, obj.typeName, instr.propName,
              null, obj.domCell)
          : null;
        if (derivedCell) {
          let dv = D.withDomCell(
            D.opaque(obj.assumptionIds || [], desc.readType || null, loc,
              obj.labels),
            derivedCell);
          if (isDocSingleton && obj.domCell === 'dom:global:document' &&
              ctx.htmlDomIndex && ctx.htmlDomIndex.isHtmlDocument) {
            // WHATWG HTML §3.1.1 / §3.2.1: in an HTML document,
            // documentElement is <html>, head is <head>, and body is
            // <body> unless the document uses <frameset>.
            let singletonTag = null;
            if (instr.propName === 'documentElement') singletonTag = 'html';
            else if (instr.propName === 'head') singletonTag = 'head';
            else if (instr.propName === 'body' && !ctx.htmlDomIndex.hasFrameset) singletonTag = 'body';
            if (singletonTag) {
              dv = Object.freeze(Object.assign({}, dv, { domSelfTag: singletonTag }));
            }
          }
          if (desc.nullable === true) dv = D.disjunct([dv, D.concrete(null, 'null', loc)], loc);
          return dv;
        }
        if (isDocSingleton && typeof obj.domCell === 'string' && obj.domCell.startsWith('celdoc:')) {
          let dv = D.withDomCell(
            D.opaque(obj.assumptionIds || [], desc.readType || null, loc, obj.labels),
            'celchild:' + obj.domCell + ':' + instr.propName
          );
          const isExtHtmlDoc = obj.domCell.startsWith('celdoc:html:');
          const isExtParsedHtmlDoc = obj.domCell.startsWith('celdoc:parsed-html:');
          if (isExtHtmlDoc || isExtParsedHtmlDoc) {
            let extTag = null;
            if (instr.propName === 'documentElement') extTag = 'html';
            else if (instr.propName === 'head') extTag = 'head';
            else if (instr.propName === 'body' && isExtHtmlDoc) extTag = 'body';
            if (extTag) {
              dv = Object.freeze(Object.assign({}, dv, { domSelfTag: extTag }));
            }
          }
          if (desc.nullable === true) dv = D.disjunct([dv, D.concrete(null, 'null', loc)], loc);
          return dv;
        }
        const resultType = desc.readType || null;
        const existingLabels = obj.labels || D.EMPTY_LABELS;
        if (desc.concreteValue !== undefined && !desc.source && existingLabels.size === 0 &&
            !(obj.assumptionIds && obj.assumptionIds.length > 0)) {
          return D.concrete(desc.concreteValue, typeof desc.concreteValue, loc);
        }
        let resultLabels = existingLabels;
        const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
        let resultFormula = null;
        if (desc.source) {
          const reason = sourceLabelToReason(desc.source);
          const assumption = ctx.assumptions.raise(
            reason,
            'read `' + instr.propName + '` from ' + obj.typeName +
              ' (TypeDB source: ' + desc.source + ')',
            loc,
            {
              affects: instr.propName,
              chain: chainIds.length > 0 ? chainIds : undefined,
            }
          );
          const merged = new Set(existingLabels);
          merged.add(desc.source);
          resultLabels = D.freezeSet(merged);
          chainIds.push(assumption.id);
          // Allocate an SMT symbol for this source read. The
          // discriminator combines the receiver type and prop
          // name; `location.hash` and `location.search` get
          // distinct syms. Scope decides whether two reads of
          // THE SAME property share a sym:
          //
          //   'page' (default): YES — `location.hash` is a
          //     stable per-page value, so correlation is sound.
          //   'call':           NO — `MessageEvent.data` is
          //     per-invocation, so each syntactic read site
          //     gets its own sym (two message handlers reading
          //     event.data must be independent in Z3 — they
          //     receive different postMessages).
          //
          // The source scope can be declared on the type itself
          // (`sourceScope` on the type descriptor) or on the
          // property descriptor. Property-level overrides the
          // type-level default.
          const typeDesc = dbType(db, obj.typeName);
          const scope = (desc.sourceScope != null ? desc.sourceScope :
            (typeDesc && typeDesc.sourceScope != null ? typeDesc.sourceScope : 'page'));
          let inheritedCookieKey = null;
          if (desc.delivery === 'cookie' && obj.formula && obj.formula.symName &&
              ctx.symbols.table[obj.formula.symName] &&
              ctx.symbols.table[obj.formula.symName].cookieKey) {
            inheritedCookieKey = ctx.symbols.table[obj.formula.symName].cookieKey;
          }
          const propDisc = obj.typeName + '.' + instr.propName +
            (inheritedCookieKey ? ':' + inheritedCookieKey : '');
          const propSymMeta = {
            delivery: desc.delivery || null,
            typeName: obj.typeName, prop: instr.propName,
            receiverIds: obj.assumptionIds || null,
          };
          if (inheritedCookieKey) propSymMeta.cookieKey = inheritedCookieKey;
          resultFormula = allocSourceSym(ctx, desc.source, loc,
            propDisc,
            readTypeToSort(desc.readType), scope,
            propSymMeta);
          // Record the delivery declared on this specific
          // descriptor so flow emission can attribute the
          // correct delivery mechanism to the source. For
          // Location.hash this is 'location-fragment'; for
          // MessageEvent.data it is 'postMessage:data'.
          if (desc.delivery) {
            recordSourceDelivery(ctx, desc.source, desc.delivery, assumption.id, null,
              inheritedCookieKey ? { cookieKey: inheritedCookieKey } : null);
          }
        }
        // Derived-formula propagation for non-source props (e.g.
        // `.length` on a String). When the prop descriptor names
        // an `smtOp` AND the receiver carries a formula, build a
        // formula for the read's result so `str.length > N` style
        // path conditions stay symbolic. When the op is
        // unmodelled and the receiver had a formula, raise
        // unsolvable-math so the precision drop is visible.
        if (!resultFormula && desc.smtOp) {
          const recvFormula = formulaForValue(ctx, obj, loc);
          if (recvFormula) {
            const derived = applySmtCallOp(desc.smtOp, recvFormula, []);
            if (derived) {
              resultFormula = derived;
            } else {
              const opLabel = desc.smtOp.indexOf('unmodelled:') === 0
                ? desc.smtOp.slice('unmodelled:'.length)
                : desc.smtOp;
              const a = ctx.assumptions.raise(
                REASONS.UNSOLVABLE_MATH,
                'SMT model for property `' + instr.propName +
                '` (op: ' + opLabel + ') not yet implemented; ' +
                'downstream PoC synthesis loses precision here',
                loc,
                { chain: chainIds.length > 0 ? chainIds : undefined }
              );
              chainIds.push(a.id);
            }
          }
        }
        const isNonNegIntLen = resultType === 'Number' && instr.propName === 'length' &&
          (!obj.typeNames || obj.typeNames.size <= 1) &&
          (obj.typeName === 'String' || obj.typeName === 'Array' ||
           obj.typeName === 'NodeList' || obj.typeName === 'HTMLCollection' ||
           obj.typeName === 'NamedNodeMap' || obj.typeName === 'DOMTokenList');
        let v = isNonNegIntLen
          ? D.interval(0, Infinity, loc, resultLabels, true)
          : D.opaque(chainIds, resultType, loc, resultLabels);
        if (isNonNegIntLen && chainIds.length > 0) {
          v = D.withAssumptionIds(v, chainIds);
        }
        if (resultType === 'Symbol' && TDB.builtinNameOf(db, obj) === 'Symbol') {
          v = Object.freeze(Object.assign({}, v, { symbolName: instr.propName }));
        }
        if (desc.innerType) {
          v = Object.freeze(Object.assign({}, v, { innerType: desc.innerType }));
        }
        if ((resultType === 'Number' || resultType === 'Boolean' || resultType === 'BigInt') &&
            v.labels && v.labels.size > 0) {
          v = D.withSanitizedFor(v, TF.NUM_ATOM);
        } else if (!desc.source && obj.sanitizedFor && v.labels && v.labels.size > 0) {
          v = D.withSanitizedFor(v, obj.sanitizedFor);
        }
        if (desc.source === 'url' && desc.delivery === 'location-href' &&
            (instr.propName === 'href' || instr.propName === 'origin' ||
             instr.propName === 'URL' || instr.propName === 'documentURI' ||
             instr.propName === 'baseURI') &&
            v.labels && v.labels.size > 0) {
          v = D.withSanitizedFor(v, TF.closeAtom([TF.U_PREFIX + 'W']));
        }
        if (resultFormula) v = D.withFormula(v, resultFormula);
        if ((instr.propName === 'checked' || instr.propName === 'defaultChecked') &&
            obj.typeName === 'HTMLInputElement' && typeof obj.domCell === 'string' &&
            isTrackedDomSubtreeCell(obj.domCell) && state && state.heap) {
          const ic = D.overlayGet(state.heap, obj.domCell);
          if (ic && !ic.isSummary && ic.meta &&
              !ic.meta.any && !ic.meta.widened && !ic.meta.computedWrite && !ic.meta.opaqueSource &&
              (instr.propName === 'defaultChecked' || !ic.meta.attachedToDoc)) {
            const attrCh = ic.fields && hasOwn(ic.fields, 'attr:checked') ? ic.fields['attr:checked'] : undefined;
            if (attrCh !== undefined) {
              if (attrCh.kind === D.V.CONCRETE) {
                return D.concrete(attrCh.value !== null && attrCh.value !== undefined, 'boolean', loc);
              }
            } else if (ic.meta.domExactTag && ic.meta.domExactTag.kind === D.V.CONCRETE &&
                ic.meta.domExactTag.value === 'input') {
              return D.concrete(false, 'boolean', loc);
            }
          }
        }
        const isDownwardChildProp =
          instr.propName === 'childNodes' || instr.propName === 'children' ||
          instr.propName === 'firstChild' || instr.propName === 'lastChild' ||
          instr.propName === 'firstElementChild' || instr.propName === 'lastElementChild';
        const isSiblingProp =
          instr.propName === 'nextSibling' || instr.propName === 'previousSibling' ||
          instr.propName === 'nextElementSibling' || instr.propName === 'previousElementSibling';
        if ((instr.propName === 'firstChild' || instr.propName === 'lastChild' ||
             instr.propName === 'firstElementChild' || instr.propName === 'lastElementChild') &&
            typeof obj.domCell === 'string' && isTrackedDomSubtreeCell(obj.domCell) &&
            state && state.heap) {
          D.noteAuxMetaRead(state.heap, obj.domCell, D.AUX_META_DOM_SUBTREE | D.AUX_META_IS_SUMMARY);
          const tc = D.overlayGet(state.heap, obj.domCell);
          const dec = tc && !tc.isSummary && tc.meta &&
            !tc.meta.hasForeignChild && !tc.meta.domChildCleared
            ? tc.meta.domExactChildren : null;
          if (dec && dec.kind === D.V.CONCRETE && typeof dec.value === 'string') {
            if (dec.value === '') {
              return D.concrete(null, 'null', loc);
            }
            const parts = dec.value.split('\n');
            if (parts.length > 0 && parts.every(p => p.startsWith('C:'))) {
              const pickFirst = instr.propName === 'firstChild' || instr.propName === 'firstElementChild';
              const targetCid = (pickFirst ? parts[0] : parts[parts.length - 1]).slice(2);
              const cc = D.overlayGet(state.heap, targetCid);
              const cTag = cc && cc.meta && cc.meta.domExactTag;
              if (cTag && cTag.kind === D.V.CONCRETE && typeof cTag.value === 'string') {
                const tagLower = cTag.value.toLowerCase();
                const childType = (db && db.tagMap && db.tagMap[tagLower]) || 'HTMLElement';
                const baseChild = D.withDomCell(D.opaque(chainIds, childType, loc, resultLabels), targetCid);
                return Object.freeze(Object.assign({}, baseChild, { domSelfTag: tagLower }));
              }
            }
          }
        }
        if (isDownwardChildProp || isSiblingProp) {
          let subDh = null;
          let detachedChildCell = null;
          let isExactEmptyCollection = false;
          if (isDownwardChildProp && (obj.domSelfTag === '#text' || obj.domSelfTag === '#comment')) {
            subDh = D.EMPTY_DOM_HTML;
            if (instr.propName === 'childNodes' || instr.propName === 'children') {
              isExactEmptyCollection = true;
            }
          } else if (obj.domCell) {
            if (isDownwardChildProp && obj.domCell.startsWith('cel:')) {
              if (isTrackedDomSubtreeCell(obj.domCell)) {
                subDh = readTrackedDomSubtreeHtml(state, obj);
              }
              const tc = D.overlayGetStruct(state.heap, obj.domCell);
              if (!(tc && tc.meta && (tc.meta.hasForeignChild || tc.meta.attachedToDoc))) {
                const liveColSuffix = (instr.propName === 'childNodes' || instr.propName === 'children') &&
                    isTrackedDomSubtreeCell(obj.domCell)
                  ? ('.' + instr.propName) : '';
                detachedChildCell = 'celchild:' + obj.domCell + liveColSuffix;
              }
            } else if (obj.domCell.startsWith('celchild:')) {
              if (isDownwardChildProp) subDh = readTrackedDomSubtreeHtml(state, obj);
              const rootId = obj.domCell.startsWith('celchild:cel:')
                ? obj.domCell.slice('celchild:'.length)
                : obj.domCell;
              const rtc = D.overlayGetStruct(state.heap, rootId);
              const selfC = rootId !== obj.domCell ? D.overlayGetStruct(state.heap, obj.domCell) : rtc;
              if (!(rtc && rtc.meta && (rtc.meta.hasForeignChild || rtc.meta.attachedToDoc)) &&
                  !(selfC && selfC.meta && selfC.meta.attachedToDoc)) {
                detachedChildCell = obj.domCell;
              }
            }
          } else if (isDownwardChildProp && obj.domHtml) {
            subDh = obj.domHtml;
          }
          if (subDh || isExactEmptyCollection) {
            const extra = {};
            if (subDh) extra.domHtml = subDh;
            if (isExactEmptyCollection) extra.domEmpty = true;
            v = Object.freeze(Object.assign({}, v, extra));
          }
          if (detachedChildCell) {
            v = D.withDomCell(v, detachedChildCell);
          }
        }
        if (instr.propName === 'attributes' && resultType === 'NamedNodeMap' && obj.domCell &&
            (/^dom:getElementById\([^()]+\)$/.test(obj.domCell) ||
             obj.domCell.startsWith('celchild:celdoc:parsed-html:'))) {
          return D.withDomCell(v, obj.domCell + '.attributes');
        }
        if ((instr.propName === 'style' && resultType === 'CSSStyleDeclaration') ||
            (instr.propName === 'classList' && resultType === 'DOMTokenList')) {
          if (obj.domCell) {
            return D.withDomCell(v, obj.domCell + '.' + instr.propName);
          }
        }
        if (obj.domCell === 'dom:global:document' && instr.propName === 'defaultView') {
          return D.withDomCell(D.opaque(chainIds, 'Window', loc, resultLabels), 'dom:global:window');
        }
        if (typeof obj.domCell === 'string' && obj.domCell.startsWith('celdoc:') &&
            instr.propName === 'defaultView') {
          return D.concrete(null, 'null', loc);
        }
        if (obj.domCell === 'dom:global:window' && instr.propName === 'document' && resultType === 'Document') {
          return D.withDomCell(v, 'dom:global:document');
        }
        if (obj.domCell === 'dom:global:window' &&
            (resultType === 'Window' || resultType === 'NodeGlobal') &&
            (instr.propName === 'window' || instr.propName === 'self' ||
             instr.propName === 'global' || instr.propName === 'globalThis')) {
          return D.withDomCell(v, 'dom:global:window');
        }
        const isMainDocNode = (o) => {
          if (!o || o.kind !== D.V.OPAQUE) return false;
          if (o.domMainDoc === true) return true;
          const dc = o.domCell;
          if (typeof dc !== 'string') return false;
          if (dc === 'dom:Document.body' ||
              dc === 'dom:Document.head' ||
              dc === 'dom:Document.documentElement' ||
              dc === 'celchild:detached' ||
              dc === 'celchild:clone' ||
              dc.startsWith('dom:getElementById(') ||
              dc.startsWith('dom:querySelector(')) {
            return true;
          }
          if (dc.startsWith('celchar:') ||
              (dc.startsWith('cel:') && !dc.startsWith('cel:ext:')) ||
              (dc.startsWith('celchild:cel:') && !dc.startsWith('celchild:cel:ext:'))) {
            const rootCid = dc.startsWith('celchild:') ? dc.slice('celchild:'.length) : dc;
            const rc = state && state.heap ? D.overlayGet(state.heap, rootCid) : null;
            return !(rc && rc.meta && rc.meta.adoptedToExtDoc);
          }
          return false;
        };
        const extDocAdoptedCell = state && state.heap
          ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted')
          : null;
        const extDocAdopted = !!(extDocAdoptedCell && extDocAdoptedCell.fields && extDocAdoptedCell.fields.extDocAdopted);
        if (instr.propName === 'ownerDocument' && resultType === 'Document') {
          if (obj.typeName === 'Document' || D.typeChainIncludes(db, obj.typeName, 'Document')) {
            return D.concrete(null, 'null', loc);
          }
          if (!extDocAdopted && isMainDocNode(obj)) {
            return D.withDomCell(v, 'dom:global:document');
          }
          if (typeof obj.domCell === 'string' &&
              (obj.domCell.startsWith('cel:ext:html:') ||
               obj.domCell.startsWith('celchild:cel:ext:html:') ||
               obj.domCell.startsWith('celchild:celdoc:') ||
               obj.domCell === 'celchild:ext:detached' ||
               obj.domCell === 'celchild:ext:clone')) {
            const extRootCid = obj.domCell.startsWith('celchild:cel:')
              ? obj.domCell.slice('celchild:'.length) : obj.domCell;
            const extRc = state && state.heap ? D.overlayGet(state.heap, extRootCid) : null;
            if (!(extRc && extRc.meta && extRc.meta.attachedToDoc)) {
              let extOwnerDoc = 'celdoc:html:ext';
              if (obj.domCell.startsWith('celchild:celdoc:')) {
                const rest = obj.domCell.slice('celchild:'.length);
                const lastColon = rest.lastIndexOf(':');
                if (lastColon > 0) extOwnerDoc = rest.slice(0, lastColon);
              }
              return D.withDomCell(v, extOwnerDoc);
            }
          }
        }
        // WHATWG DOM §4.2.2 / §4.4: every node reachable via tree traversal
        // from a node in `dom:global:document` shares the same node document
        // (until a cross-document adoption/insertion marks `extDocAdopted`).
        if (!extDocAdopted && instr.propName === 'parentNode' && resultType === 'Node') {
          if (obj.domCell === 'dom:Document.documentElement') {
            return D.disjunct([
              D.withDomCell(D.opaque(chainIds, 'Document', loc, resultLabels), 'dom:global:document'),
              D.concrete(null, 'null', loc),
            ], loc);
          }
          if (isMainDocNode(obj)) {
            return D.disjunct([
              Object.freeze(Object.assign({}, v, { domMainDoc: true })),
              D.withDomCell(D.opaque(chainIds, 'Document', loc, resultLabels), 'dom:global:document'),
              D.concrete(null, 'null', loc),
            ], loc);
          }
        }
        const isDocElementRefProp = instr.propName === 'activeElement' ||
          instr.propName === 'scrollingElement' ||
          instr.propName === 'fullscreenElement' ||
          instr.propName === 'pointerLockElement';
        if (!extDocAdopted && !v.domCell && (
            instr.propName === 'parentElement' || instr.propName === 'offsetParent' ||
            instr.propName === 'host' || isDownwardChildProp || isSiblingProp || isDocElementRefProp)) {
          const fromMainDoc = isMainDocNode(obj) ||
            (obj.domCell === 'dom:global:document' && (isDownwardChildProp || isDocElementRefProp));
          if (fromMainDoc) {
            v = Object.freeze(Object.assign({}, v, { domMainDoc: true }));
          }
        }
        if (desc.nullable === true) {
          v = D.disjunct([v, D.concrete(null, 'null', loc)], loc);
        }
        return v;
      }
      // Method lookup: preserve the resolved (ownerType, methodName)
      // on the returned value so computed calls (`window["eval"](h)`,
      // `document["write"](h)`) and detached aliases (`var w = document.write; w(h)`)
      // still resolve to their TypeDB method descriptor at call time.
      const mdesc = TDB.lookupMethod(db, obj.typeName, instr.propName);
      if (mdesc) {
        const td = dbType(db, obj.typeName);
        const nsName = (td && typeof td.builtinName === 'string') ? td.builtinName : null;
        if (nsName && obj.typeName.startsWith('Global') && state && state.heap) {
          const gcM = D.overlayGetStruct(state.heap, 'dom:global:' + nsName);
          if (gcM && gcM.absentOwn && gcM.absentOwn.has(instr.propName)) {
            return userDef !== undefined ? userDef : D.concrete(undefined, undefined, loc);
          }
          const bmVal = D.boundMethod(obj.typeName, instr.propName, loc, obj.labels, obj.assumptionIds, nsName);
          if (gcM && D.cellMeta(gcM, 'hasDeletedProp')) {
            return D.join(bmVal, userDef !== undefined ? userDef : D.concrete(undefined, undefined, loc), db);
          }
          return bmVal;
        }
        return D.boundMethod(obj.typeName, instr.propName, loc, obj.labels, obj.assumptionIds, nsName);
      }
      // WHATWG DOM §4.4: `Node` is an abstract interface whose concrete
      // instances include `Element` (unless `domSelfTag` proves `#text`,
      // `#comment`, or `#document-fragment`). Looking up an `Element`
      // method on an untyped `Node` yields `Element.prototype[m]` when the
      // node is an `Element` or `undefined` on non-Element `Node` subtypes.
      if (obj.typeName === 'Node' &&
          obj.domSelfTag !== '#text' && obj.domSelfTag !== '#comment' &&
          obj.domSelfTag !== '#document-fragment' &&
          !builtinProtoHasOpaqueMeta(state, 'Node') &&
          !builtinProtoHasOpaqueMeta(state, 'Element') &&
          !builtinProtoHasOpaqueMeta(state, 'Object')) {
        const elMdesc = TDB.lookupMethod(db, 'Element', instr.propName);
        if (elMdesc) {
          const parts = [
            D.boundMethod('Element', instr.propName, loc, obj.labels, obj.assumptionIds, null),
            D.concrete(undefined, undefined, loc),
          ];
          const elUserDef = lookupUserBuiltinProto(ctx, state, 'Element', instr.propName, undefined, loc);
          if (elUserDef !== undefined) parts.push(elUserDef);
          const nodeUw = readOpaqueWriteSummary(
            ctx, state, 'dom:__untracked_writes__', 'Node',
            D.concrete(instr.propName, 'string', loc), null
          );
          if (nodeUw && nodeUw.kind !== D.V.BOTTOM) parts.push(nodeUw);
          return D.disjunct(parts, loc, db);
        }
      }
      // ECMA-262 §9.3.1 / HTML Window / Node.js global: every global root
      // binding (e.g. TypeError, BigInt, Float64Array, Map, Set, WeakMap,
      // DataView, Symbol, URL, parseInt) is an own property of the realm's
      // global object (`window` / `globalThis` / `self` / Node `global`).
      if ((obj.typeName === 'Window' || obj.typeName === 'NodeGlobal') && typeof instr.propName === 'string') {
        // ECMA-262 §19.1.1–§19.1.4: `Infinity`, `NaN`, and `undefined` are
        // non-writable, non-configurable own value properties of the global object.
        if (!(obj.labels && obj.labels.size > 0)) {
          if (instr.propName === 'undefined') return D.concrete(undefined, undefined, loc);
          if (instr.propName === 'NaN') return D.concrete(NaN, 'number', loc);
          if (instr.propName === 'Infinity') return D.concrete(Infinity, 'number', loc);
        }
        const rootType = dbRoot(db, instr.propName);
        if (rootType && dbType(db, rootType)) {
          if (rootType === 'Window' || rootType === 'NodeGlobal') {
            return D.withDomCell(D.opaque(obj.assumptionIds || [], rootType, loc, obj.labels), 'dom:global:window');
          }
          if (rootType === 'Document' && instr.propName === 'document' && obj.domCell === 'dom:global:window') {
            return D.withDomCell(D.opaque(obj.assumptionIds || [], 'Document', loc, obj.labels), 'dom:global:document');
          }
          return D.opaque(obj.assumptionIds || [], rootType, loc, obj.labels);
        }
        // WHATWG HTML Window: Node.js / core-js-only runtime globals (`process`,
        // `Buffer`, `require`, `__core-js_shared__`) are not defined on browser
        // `Window` unless assigned by analyzed code (checked via `domCellRead`
        // above), declared in a custom TypeDB, exposed via a DOM `id`/`name`,
        // or potentially installed by an unloaded external script/module.
        if (obj.typeName === 'Window' &&
            (instr.propName === 'process' || instr.propName === 'Buffer' ||
             instr.propName === 'require' || instr.propName === '__core-js_shared__')) {
          const winCell = state && state.heap ? D.overlayGetStruct(state.heap, 'dom:global:window') : null;
          const winUnknown = !!(winCell && (D.cellMeta(winCell, 'any') || D.cellMeta(winCell, 'widened') ||
            D.cellMeta(winCell, 'computedWrite') || D.cellMeta(winCell, 'opaqueSource')));
          const domIdx = ctx.htmlDomIndex;
          const domHasNamed = !!(domIdx && (
            domIdx.hasUnloadedExternalScripts ||
            (domIdx.byId && domIdx.byId.has(instr.propName)) ||
            (domIdx.byName && domIdx.byName.has(instr.propName))
          ));
          const hasUnloadedExt = !!(ctx.externalScripts &&
            ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
          if (!winUnknown && !domHasNamed && !hasUnloadedExt && !builtinProtoHasUnknown(state, 'Window')) {
            return D.concrete(undefined, undefined, loc);
          }
        }
        // Symmetrically, browser-only / AMD globals are absent on NodeGlobal
        // unless written to `dom:global:window` (checked above).
        if (obj.typeName === 'NodeGlobal' &&
            (instr.propName === 'window' || instr.propName === 'self' ||
             instr.propName === 'document' || instr.propName === 'define')) {
          const winCell = state && state.heap ? D.overlayGetStruct(state.heap, 'dom:global:window') : null;
          const winUnknown = !!(winCell && (D.cellMeta(winCell, 'any') || D.cellMeta(winCell, 'widened') ||
            D.cellMeta(winCell, 'computedWrite') || D.cellMeta(winCell, 'opaqueSource')));
          if (!winUnknown && !builtinProtoHasUnknown(state, 'NodeGlobal')) {
            return D.concrete(undefined, undefined, loc);
          }
        }
      }
      // Callable TypeDB globals (`Object`, `Array`, `String`, `XMLHttpRequest`, etc.)
      // inherit `Function.prototype` methods (`call`, `apply`, `bind`, `toString`).
      const tdCallable = dbType(db, obj.typeName);
      if (tdCallable && (tdCallable.call || tdCallable.construct || tdCallable.prototypeName) && TDB.lookupMethod(db, 'Function', instr.propName)) {
        return D.boundMethod('Function', instr.propName, loc);
      }
      if (obj.typeName === 'HTMLCollection' && instr.propName !== 'length' &&
          instr.propName !== 'constructor' && instr.propName !== 'toString' &&
          instr.propName !== '__proto__') {
        if (isLiveEmptyDomCollection(state, obj)) return D.concrete(undefined, undefined, loc);
        const elemType = iteratedElementTypeForValue(ctx, obj);
        if (elemType) {
          let ev = D.opaque(obj.assumptionIds || [], elemType, loc, obj.labels);
          const colEx = {};
          let hasColEx = false;
          if (obj.domHtml) { colEx.domHtml = obj.domHtml; hasColEx = true; }
          if (obj.domMainDoc && (elemType === 'Node' || elemType === 'Element' || elemType === 'HTMLElement' ||
              D.typeChainIncludes(db, elemType, 'Node'))) {
            colEx.domMainDoc = true;
            hasColEx = true;
          }
          if (hasColEx) ev = Object.freeze(Object.assign({}, ev, colEx));
          return ev;
        }
      }
      // WHATWG DOM Living Standard (§4.4 / §4.5 / §4.9 / §4.11) + HTML §3.1.3:
      // Non-Element `Node` interfaces (`Document`, `DocumentFragment`,
      // `ShadowRoot`, `CharacterData`, `Text`, `Comment`) do not define
      // Element-only attribute/selector members (`hasAttribute`, `getAttribute`,
      // `matches`, `closest`, etc.), nor query methods absent on their interface.
      if (!builtinProtoHasUnknown(state, obj.typeName, db)) {
        const ownCellKey = obj.domCell ||
          (obj.typeName === 'Window' ? 'dom:global:window'
            : (obj.typeName === 'Document' ? 'dom:global:document' : null));
        const ownCell = ownCellKey && state && state.heap ? D.overlayGetStruct(state.heap, ownCellKey) : null;
        const ownCw = ownCell ? D.cellMeta(ownCell, 'computedWrite') : null;
        const ownCwMayMatch = !!(ownCw && ownCw.kind !== D.V.BOTTOM &&
          cwKeyCouldMatchProp(D.cellMeta(ownCell, 'computedWriteKey'), instr.propName));
        const ownCellField = (!obj.domCell && ownCellKey && state && state.heap)
          ? D.overlayGetField(state.heap, ownCellKey, instr.propName)
          : null;
        const ownCellUnknown = !!(ownCell && (D.cellMeta(ownCell, 'any') || D.cellMeta(ownCell, 'widened') ||
          ownCwMayMatch || D.cellMeta(ownCell, 'opaqueSource') ||
          D.cellMeta(ownCell, 'hasAccessor') ||
          (ownCell.getters && hasOwn(ownCell.getters, instr.propName)) ||
          (ownCellField && ownCellField.fields && hasOwn(ownCellField.fields, instr.propName))));
        const hasUntrackedDomWrite = () => {
          const uwSelf = readOpaqueWriteSummary(
            ctx, state, 'dom:__untracked_writes__', obj.typeName,
            D.concrete(instr.propName, 'string', loc), null
          );
          if (uwSelf && uwSelf.kind !== D.V.BOTTOM) return true;
          if (obj.typeName !== 'HTMLElement' && D.typeChainIncludes(db, obj.typeName, 'HTMLElement')) {
            const uwHtmlEl = readOpaqueWriteSummary(
              ctx, state, 'dom:__untracked_writes__', 'HTMLElement',
              D.concrete(instr.propName, 'string', loc), null
            );
            if (uwHtmlEl && uwHtmlEl.kind !== D.V.BOTTOM) return true;
          }
          if (obj.typeName !== 'Element' && D.typeChainIncludes(db, obj.typeName, 'Element')) {
            const uwEl = readOpaqueWriteSummary(
              ctx, state, 'dom:__untracked_writes__', 'Element',
              D.concrete(instr.propName, 'string', loc), null
            );
            if (uwEl && uwEl.kind !== D.V.BOTTOM) return true;
          }
          if (obj.typeName !== 'Node' && D.typeChainIncludes(db, obj.typeName, 'Node')) {
            const uwNode = readOpaqueWriteSummary(
              ctx, state, 'dom:__untracked_writes__', 'Node',
              D.concrete(instr.propName, 'string', loc), null
            );
            if (uwNode && uwNode.kind !== D.V.BOTTOM) return true;
          }
          return false;
        };
        const isCharData = obj.typeName === 'CharacterData' || obj.typeName === 'Text' ||
          obj.typeName === 'Comment' || obj.domSelfTag === '#text' || obj.domSelfTag === '#comment';
        const isShadowRoot = obj.typeName === 'ShadowRoot';
        const isDocFrag = obj.typeName === 'DocumentFragment' || isShadowRoot ||
          obj.domSelfTag === '#document-fragment';
        const isNonElMember = ELEMENT_ONLY_DOM_MEMBERS.has(instr.propName);
        const domIdxClosed = ctx ? ctx.htmlDomIndex : null;
        const hasUnloadedExtClosed = !!(ctx && ctx.externalScripts &&
          ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
        const isClosedNonVendorProp = !!(ctx && ctx.closedWorld !== false &&
          !hasUnloadedExtClosed && !(domIdxClosed && domIdxClosed.hasUnloadedExternalScripts) &&
          typeof instr.propName === 'string' && instr.propKind !== 'symbol' &&
          !/^on[a-zA-Z]/.test(instr.propName) &&
          !/^o[A-Z]/.test(instr.propName) &&
          !/^(?:webkit|moz|ms|aria)/i.test(instr.propName));
        if (!ownCellUnknown && isDocFrag &&
            (isNonElMember ||
             instr.propName === 'getElementsByTagName' || instr.propName === 'getElementsByTagNameNS' ||
             instr.propName === 'getElementsByClassName' ||
             (!isShadowRoot && (instr.propName === 'innerHTML' || instr.propName === 'setHTMLUnsafe')) ||
             (isClosedNonVendorProp &&
              !(isShadowRoot ? KNOWN_SHADOWROOT_IDL_MEMBERS : KNOWN_DOCFRAG_IDL_MEMBERS).has(instr.propName)))) {
          if (!hasUntrackedDomWrite()) return D.concrete(undefined, undefined, loc);
        }
        if (!ownCellUnknown && isCharData &&
            (isNonElMember ||
             instr.propName === 'getElementsByTagName' || instr.propName === 'getElementsByTagNameNS' ||
             instr.propName === 'getElementsByClassName' || instr.propName === 'querySelectorAll' ||
             instr.propName === 'querySelector' || instr.propName === 'getElementById' ||
             instr.propName === 'innerHTML' || instr.propName === 'setHTMLUnsafe' ||
             (isClosedNonVendorProp && !KNOWN_CHARDATA_IDL_MEMBERS.has(instr.propName)))) {
          if (!hasUntrackedDomWrite()) return D.concrete(undefined, undefined, loc);
        }
        const nonNamedColMembers = hasOwn(KNOWN_NON_NAMED_COLLECTION_IDL_MEMBERS, obj.typeName)
          ? KNOWN_NON_NAMED_COLLECTION_IDL_MEMBERS[obj.typeName] : null;
        if (!ownCellUnknown && nonNamedColMembers && isClosedNonVendorProp &&
            !/^\d+$/.test(instr.propName) && !nonNamedColMembers.has(instr.propName)) {
          if (!hasUntrackedDomWrite()) return D.concrete(undefined, undefined, loc);
        }
        const htmlSubtypeMembers = hasOwn(KNOWN_HTML_SUBTYPE_IDL_MEMBERS, obj.typeName)
          ? KNOWN_HTML_SUBTYPE_IDL_MEMBERS[obj.typeName] : null;
        if (!ownCellUnknown && htmlSubtypeMembers && isClosedNonVendorProp &&
            !(obj.labels && obj.labels.size > 0) &&
            !(typeof obj.domCell === 'string' && obj.domCell.startsWith('dom:customElement(')) &&
            !htmlSubtypeMembers.has(instr.propName)) {
          const hasCustomElDef = !!(ctx && ctx.events && Array.isArray(ctx.events.registeredCallbacks) &&
            ctx.events.registeredCallbacks.some(cb =>
              cb && cb.handlerContext && typeof cb.handlerContext.event === 'string' &&
              cb.handlerContext.event.startsWith('customElement:')
            ));
          if (!hasCustomElDef && !hasUntrackedDomWrite()) {
            return D.concrete(undefined, undefined, loc);
          }
        }
        // WHATWG DOM §2.2: `Event` and its subtypes (`UIEvent`, `MouseEvent`,
        // `KeyboardEvent`, `FocusEvent`, ...) do not implement `Node`, `Element`,
        // or `Document` interfaces — reading DOM tree/node members returns
        // `undefined` unless written as own expando or on the prototype.
        if (!ownCellUnknown &&
            (obj.typeName === 'Event' || (obj.typeName && D.typeChainIncludes(db, obj.typeName, 'Event'))) &&
            !(ctx && ctx.tamper && ctx.tamper.builtinProtoTouched) &&
            (isNonElMember ||
             instr.propName === 'nodeType' || instr.propName === 'nodeName' ||
             instr.propName === 'ownerDocument' || instr.propName === 'documentElement' ||
             instr.propName === 'parentNode' || instr.propName === 'parentElement' ||
             instr.propName === 'childNodes' || instr.propName === 'firstChild' ||
             instr.propName === 'lastChild' || instr.propName === 'previousSibling' ||
             instr.propName === 'nextSibling' || instr.propName === 'textContent')) {
          if (!hasUntrackedDomWrite()) return D.concrete(undefined, undefined, loc);
        }
        // WHATWG HTML Living Standard §4.10.3 (`HTMLFormElement`) & §4.10.7
        // (`HTMLSelectElement`): on any `HTMLElement` (or subtype not already
        // closed above), canonical numeric indexing can only resolve via
        // `HTMLFormElement[n]` (`HTMLElement | undefined`) or
        // `HTMLSelectElement[n]` (`HTMLOptionElement | undefined`), and a
        // non-numeric property outside `ALL_HTML_ELEMENT_IDL_MEMBERS` can only
        // resolve via `HTMLFormElement` named properties
        // (`HTMLElement | HTMLCollection | NodeList | undefined`) — never
        // untyped `O:?` or `String` when no own expando, custom element, or
        // prototype mutation exists.
        const isHtmlDomNodeOrElem = !!(
          obj.typeName === 'HTMLElement' ||
          (obj.typeName && D.typeChainIncludes(db, obj.typeName, 'HTMLElement')) ||
          ((obj.typeName === 'Node' || obj.typeName === 'Element') &&
           obj.domHtml && obj.domHtml.tags &&
           !obj.domHtml.tags.has('svg') && !obj.domHtml.tags.has('math'))
        );
        const isGenericElem = !isHtmlDomNodeOrElem && obj.typeName === 'Element';
        const isGenericNode = !isHtmlDomNodeOrElem && obj.typeName === 'Node';
        const isGenericDoc = !isHtmlDomNodeOrElem &&
          (obj.typeName === 'Document' ||
           (obj.typeName && D.typeChainIncludes(db, obj.typeName, 'Document')));
        if (!ownCellUnknown && !htmlSubtypeMembers && isClosedNonVendorProp &&
            !(obj.labels && obj.labels.size > 0) &&
            !(typeof obj.domCell === 'string' && obj.domCell.startsWith('dom:customElement(')) &&
            (isHtmlDomNodeOrElem || isGenericElem || isGenericNode || isGenericDoc) &&
            !((obj.typeName === 'HTMLElement' || obj.typeName === 'Element' ||
               obj.typeName === 'Node' || isGenericDoc) &&
              ctx && ctx.tamper && ctx.tamper.builtinProtoTouched)) {
          const isCanonIdx = /^(?:0|[1-9]\d*)$/.test(instr.propName) && Number(instr.propName) < 4294967295;
          const elemIdlSet = isHtmlDomNodeOrElem
            ? ALL_HTML_ELEMENT_IDL_MEMBERS
            : ((isGenericNode || isGenericDoc) ? ALL_NODE_IDL_MEMBERS : ALL_ELEMENT_IDL_MEMBERS);
          let isNonIdlHtmlProp = !/^\d+$/.test(instr.propName) && !elemIdlSet.has(instr.propName);
          const dcH = obj.domCell;
          const isExtH = typeof dcH === 'string' && (
            dcH.startsWith('cel:ext:') || dcH.startsWith('celchild:cel:ext:') ||
            dcH.startsWith('celdoc:') || dcH.startsWith('celchild:celdoc:')
          );
          let closedTagsReady = false;
          let closedHasTag = null;
          if (!isExtH && (obj.domMainDoc === true || dcH === 'dom:global:document') &&
              domIdxClosed && domIdxClosed.isHtmlDocument &&
              domIdxClosed.allTagsLower && state && state.heap) {
            const isExplicitDocH = dcH === 'dom:global:document';
            const tagS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:*');
            const anyTagS = !isExplicitDocH ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:*') : null;
            const extS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted');
            const celS = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'celAdoptedMain');
            if (!(tagS && tagS.fields && tagS.fields['tag:*']) &&
                !(anyTagS && anyTagS.fields && anyTagS.fields['anyTag:*']) &&
                !(extS && extS.fields && extS.fields.extDocAdopted) &&
                !(celS && celS.fields && celS.fields.celAdoptedMain)) {
              closedTagsReady = true;
              closedHasTag = (tn) => {
                if (domIdxClosed.allTagsLower.has(tn)) return true;
                const tf = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:' + tn);
                if (tf && tf.fields && tf.fields['tag:' + tn]) return true;
                if (isExplicitDocH) return false;
                const atf = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:' + tn);
                return !!(atf && atf.fields && atf.fields['anyTag:' + tn]);
              };
            }
          }
          // WHATWG HTML Living Standard §4: subtype-exclusive element IDL
          // members exist only on their defining tag(s). When the receiver
          // is an Element/HTMLElement whose closed-world tag set excludes all
          // defining tags (e.g., `el.show` when no `<dialog>` exists), the
          // member is absent just like any other non-IDL property.
          if (!isCanonIdx && !isNonIdlHtmlProp && (isHtmlDomNodeOrElem || isGenericElem) &&
              hasOwn(SUBTYPE_ONLY_ELEMENT_IDL_TAGS, instr.propName)) {
            const reqTags = SUBTYPE_ONLY_ELEMENT_IDL_TAGS[instr.propName];
            let mayHaveSubtype = true;
            if (typeof obj.domSelfTag === 'string') {
              mayHaveSubtype = reqTags.includes(obj.domSelfTag);
            } else if (obj.domHtml && obj.domHtml.tags) {
              mayHaveSubtype = reqTags.some(t => obj.domHtml.tags.has(t));
            } else if (closedTagsReady) {
              mayHaveSubtype = reqTags.some(t => closedHasTag(t));
            }
            if (!mayHaveSubtype) isNonIdlHtmlProp = true;
          }
          if (isCanonIdx || isNonIdlHtmlProp) {
            const hasCustomElDef = !!(ctx && ctx.events && Array.isArray(ctx.events.registeredCallbacks) &&
              ctx.events.registeredCallbacks.some(cb =>
                cb && cb.handlerContext && typeof cb.handlerContext.event === 'string' &&
                cb.handlerContext.event.startsWith('customElement:')
              ));
            if (!hasCustomElDef && !hasUntrackedDomWrite()) {
              let mayBeForm = false;
              let mayBeSelect = false;
              let mayBeDoc = !!(isGenericDoc || (isGenericNode && typeof obj.domSelfTag !== 'string' && !(obj.domHtml && obj.domHtml.tags)));
              if (mayBeDoc && closedTagsReady &&
                  !closedHasTag('embed') && !closedHasTag('form') &&
                  !closedHasTag('iframe') && !closedHasTag('img') && !closedHasTag('object')) {
                mayBeDoc = false;
              }
              if (obj.typeName === 'HTMLFormElement') {
                mayBeForm = true;
              } else if (obj.typeName === 'HTMLSelectElement') {
                mayBeSelect = true;
              } else if (obj.typeName === 'HTMLElement' || obj.typeName === 'Element' || obj.typeName === 'Node') {
                if (typeof obj.domSelfTag === 'string') {
                  mayBeForm = obj.domSelfTag === 'form';
                  mayBeSelect = obj.domSelfTag === 'select';
                } else if (obj.domHtml && obj.domHtml.tags) {
                  mayBeForm = obj.domHtml.tags.has('form');
                  mayBeSelect = obj.domHtml.tags.has('select');
                } else if (closedTagsReady) {
                  mayBeForm = closedHasTag('form');
                  mayBeSelect = closedHasTag('select');
                } else {
                  mayBeForm = true;
                  mayBeSelect = true;
                }
              }
              const chainIdsHtml = obj.assumptionIds ? obj.assumptionIds.slice() : [];
              if (isCanonIdx) {
                if (!mayBeForm && !mayBeSelect) {
                  return D.concrete(undefined, undefined, loc);
                }
                return D.disjunct([
                  D.opaque(chainIdsHtml, mayBeForm ? 'HTMLElement' : 'HTMLOptionElement', loc),
                  D.concrete(undefined, undefined, loc),
                ], loc, db);
              }
              // Non-IDL named property on HTMLElement / Element / Node / Document.
              if (!mayBeForm && !mayBeDoc) {
                return D.concrete(undefined, undefined, loc);
              }
              const isDetachedOrExtCell = typeof obj.domCell === 'string' && (
                obj.domCell.startsWith('cel:') || obj.domCell.startsWith('celchild:') ||
                obj.domCell.startsWith('celdoc:')
              );
              if (!isDetachedOrExtCell && domIdxClosed && domIdxClosed.isHtmlDocument) {
                const dirtyStarC = state && state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', '*') : null;
                let formClobbered = !!(dirtyStarC && dirtyStarC.fields && dirtyStarC.fields['*']);
                if (!formClobbered && state && state.heap) {
                  const dirtyNamedC = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'named:*');
                  if (dirtyNamedC && dirtyNamedC.fields && dirtyNamedC.fields['named:*']) formClobbered = true;
                }
                if (!formClobbered && state && state.heap) {
                  const dirtyStructC = D.overlayGetStruct(state.heap, 'dom:__attrsDirty');
                  const namedKeyC = dirtyStructC ? D.cellMeta(dirtyStructC, 'namedKey') : null;
                  if (namedKeyC && cwKeyCouldMatchProp(namedKeyC, instr.propName)) formClobbered = true;
                }
                if (!formClobbered && domIdxClosed.byName && domIdxClosed.byName.has(instr.propName)) formClobbered = true;
                if (!formClobbered && domIdxClosed.byId && domIdxClosed.byId.has(instr.propName)) formClobbered = true;
                if (!formClobbered) {
                  return D.concrete(undefined, undefined, loc);
                }
              }
              const npNodeParts = [
                D.opaque(chainIdsHtml, 'HTMLElement', loc),
                D.opaque(chainIdsHtml, 'HTMLCollection', loc),
                D.opaque(chainIdsHtml, 'NodeList', loc),
                D.concrete(undefined, undefined, loc),
              ];
              if (mayBeDoc) npNodeParts.push(D.opaque(chainIdsHtml, 'Window', loc));
              return D.disjunct(npNodeParts, loc, db);
            }
          }
        }
        // HTML Living Standard §7.2.2 (`Window` named properties): properties
        // belonging exclusively to `Node`/`Element` or `Function.prototype`
        // (such as `nodeType`, `apply`, `call`, `bind`, `getBoundingClientRect`)
        // are absent from the `Window` WebIDL interface and can only resolve
        // via own/global writes, prototype mutations, or named DOM elements.
        if (!ownCellUnknown && obj.typeName === 'Window' &&
            typeof instr.propName === 'string' && KNOWN_NON_WINDOW_IDL_MEMBERS.has(instr.propName) &&
            !(obj.labels && obj.labels.size > 0) &&
            ctx && ctx.closedWorld !== false) {
          const domIdxW = ctx.htmlDomIndex;
          const hasUnloadedExtW = !!(ctx.externalScripts &&
            ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
          const winGlobalsW = ctx.module ? ctx.module._globalVarNames : null;
          if (domIdxW && domIdxW.isHtmlDocument && !domIdxW.hasUnloadedExternalScripts && !hasUnloadedExtW &&
              !(winGlobalsW && winGlobalsW.has(instr.propName)) && !hasUntrackedDomWrite()) {
            const dirtyStarW = state && state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', '*') : null;
            let winClobbered = !!(dirtyStarW && dirtyStarW.fields && dirtyStarW.fields['*']);
            if (!winClobbered && state && state.heap) {
              const dirtyNamedW = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'named:*');
              if (dirtyNamedW && dirtyNamedW.fields && dirtyNamedW.fields['named:*']) winClobbered = true;
            }
            if (!winClobbered && state && state.heap) {
              const dirtyStructW = D.overlayGetStruct(state.heap, 'dom:__attrsDirty');
              const namedKeyW = dirtyStructW ? D.cellMeta(dirtyStructW, 'namedKey') : null;
              if (namedKeyW && cwKeyCouldMatchProp(namedKeyW, instr.propName)) winClobbered = true;
            }
            if (!winClobbered && domIdxW.byId && domIdxW.byId.has(instr.propName)) winClobbered = true;
            if (!winClobbered && domIdxW.byName && domIdxW.byName.has(instr.propName)) winClobbered = true;
            if (!winClobbered) {
              return D.concrete(undefined, undefined, loc);
            }
            const chainIdsW = obj.assumptionIds ? obj.assumptionIds.slice() : [];
            return D.disjunct([
              D.opaque(chainIdsW, 'Window', loc),
              D.opaque(chainIdsW, 'HTMLElement', loc),
              D.opaque(chainIdsW, 'HTMLCollection', loc),
              D.concrete(undefined, undefined, loc),
            ], loc, db);
          }
        }
        // WHATWG DOM §4.9 / CSSOM View §7: subtype-only WebIDL geometry and
        // traversal properties read on a general `Node` (or `Element`) resolve
        // to the subtype's WebIDL return type or `undefined` when the node is
        // not that subtype (never arbitrary untyped `O:?` or falsy primitives),
        // provided no own expando, untracked DOM write, or prototype override
        // shadows the property.
        if (!ownCellUnknown && (obj.typeName === 'Node' || obj.typeName === 'Element') &&
            !(obj.labels && obj.labels.size > 0) &&
            (instr.propName === 'offsetParent' ||
             instr.propName === 'offsetWidth' || instr.propName === 'offsetHeight' ||
             instr.propName === 'offsetTop' || instr.propName === 'offsetLeft' ||
             (obj.typeName === 'Node' && (
               instr.propName === 'nextElementSibling' || instr.propName === 'previousElementSibling' ||
               instr.propName === 'firstElementChild' || instr.propName === 'lastElementChild' ||
               instr.propName === 'clientWidth' || instr.propName === 'clientHeight' ||
               instr.propName === 'clientTop' || instr.propName === 'clientLeft' ||
               instr.propName === 'scrollWidth' || instr.propName === 'scrollHeight' ||
               instr.propName === 'scrollTop' || instr.propName === 'scrollLeft' ||
               instr.propName === 'host' || instr.propName === 'defaultView'
             )))) {
          const subType = instr.propName === 'host'
            ? 'ShadowRoot'
            : (instr.propName === 'defaultView' ? 'Document' : 'HTMLElement');
          const subDesc = TDB.lookupProp(db, subType, instr.propName);
          if (subDesc && subDesc.readType && !subDesc.sink && !subDesc.source &&
              !hasUntrackedDomWrite()) {
            const subProtoHit = lookupUserBuiltinProto(ctx, state, subType, instr.propName, undefined, loc);
            let sv = D.opaque(obj.assumptionIds || [], subDesc.readType, loc, obj.labels);
            const extAdCell = state && state.heap
              ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted')
              : null;
            const extAd = !!(extAdCell && extAdCell.fields && extAdCell.fields.extDocAdopted);
            if (!extAd && obj.domMainDoc === true) {
              if (instr.propName === 'defaultView') {
                sv = D.withDomCell(sv, 'dom:global:window');
              } else if (instr.propName === 'offsetParent' || instr.propName === 'host' ||
                  instr.propName === 'nextElementSibling' || instr.propName === 'previousElementSibling' ||
                  instr.propName === 'firstElementChild' || instr.propName === 'lastElementChild') {
                sv = Object.freeze(Object.assign({}, sv, { domMainDoc: true }));
              }
            }
            const parts = [sv, D.concrete(undefined, undefined, loc)];
            if (subDesc.nullable === true) parts.push(D.concrete(null, 'null', loc));
            if (subProtoHit && subProtoHit.kind !== D.V.BOTTOM) parts.push(subProtoHit);
            if (instr.propName === 'defaultView') {
              const dvProtoHit = lookupUserBuiltinProto(ctx, state, 'HTMLElement', instr.propName, undefined, loc);
              if (dvProtoHit && dvProtoHit.kind !== D.V.BOTTOM) parts.push(dvProtoHit);
              // HTML §4.10.3: if `Node` could be an `HTMLFormElement` with a
              // named/id control `"defaultView"`, include non-callable form
              // named property types soundly (still never untyped `O:?`).
              const domIdxDv = ctx ? ctx.htmlDomIndex : null;
              let dvFormClobbered = !(ctx && ctx.closedWorld !== false && domIdxDv && domIdxDv.isHtmlDocument);
              if (!dvFormClobbered && state && state.heap) {
                const ds = D.overlayGetField(state.heap, 'dom:__attrsDirty', '*');
                const dn = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'named:*');
                const dSt = D.overlayGetStruct(state.heap, 'dom:__attrsDirty');
                const nk = dSt ? D.cellMeta(dSt, 'namedKey') : null;
                dvFormClobbered = !!(
                  (ds && ds.fields && ds.fields['*']) ||
                  (dn && dn.fields && dn.fields['named:*']) ||
                  (nk && cwKeyCouldMatchProp(nk, 'defaultView')) ||
                  (domIdxDv.byName && domIdxDv.byName.has('defaultView')) ||
                  (domIdxDv.byId && domIdxDv.byId.has('defaultView'))
                );
              }
              if (dvFormClobbered) {
                const cidsDv = obj.assumptionIds ? obj.assumptionIds.slice() : [];
                parts.push(
                  D.opaque(cidsDv, 'HTMLElement', loc),
                  D.opaque(cidsDv, 'HTMLCollection', loc),
                  D.opaque(cidsDv, 'NodeList', loc)
                );
              }
            }
            return D.joinMany(parts, db);
          }
        }
        // WHATWG DOM §4.9 / §4.2.6 & HTML §4: `Element.prototype.className`,
        // read-only DOM query methods (`getAttribute`, `hasAttribute`,
        // `getAttributeNode`, `matches`, `closest`, `getElementsByTagName`,
        // `getElementsByTagNameNS`, `getElementsByClassName`, `querySelector`,
        // `querySelectorAll`, `getElementById`, `getElementsByName`), and
        // subtype-uniform `DOMString` attributes (`type`) read on a generic
        // `Node` (or `type` on `Element`/`HTMLElement`) resolve to their
        // platform member type union with `undefined` (plus `SVGAnimatedString`
        // for `className` if `<svg>` may exist, and HTML §3.1.3 / §4.10.3
        // named-property types if clobbered) rather than untyped `O:?`.
        const isNodeReadOnlyDomProp = obj.typeName === 'Node' && (
          instr.propName === 'className' ||
          instr.propName === 'type' ||
          instr.propName === 'getAttribute' ||
          instr.propName === 'hasAttribute' ||
          instr.propName === 'getAttributeNode' ||
          instr.propName === 'matches' ||
          instr.propName === 'closest' ||
          instr.propName === 'getElementsByTagName' ||
          instr.propName === 'getElementsByTagNameNS' ||
          instr.propName === 'getElementsByClassName' ||
          instr.propName === 'querySelector' ||
          instr.propName === 'querySelectorAll' ||
          instr.propName === 'getElementById' ||
          instr.propName === 'getElementsByName'
        );
        const isGenericElemUniformStrProp =
          (obj.typeName === 'Element' || obj.typeName === 'HTMLElement') &&
          instr.propName === 'type';
        if (!ownCellUnknown && (isNodeReadOnlyDomProp || isGenericElemUniformStrProp) &&
            !(typeof obj.domCell === 'string' && obj.domCell.startsWith('dom:customElement(')) &&
            !hasUntrackedDomWrite()) {
          const hasCustomElN = !!(ctx && ctx.events && Array.isArray(ctx.events.registeredCallbacks) &&
            ctx.events.registeredCallbacks.some(cb =>
              cb && cb.handlerContext && typeof cb.handlerContext.event === 'string' &&
              cb.handlerContext.event.startsWith('customElement:')
            ));
          if (!hasCustomElN) {
            const cidsN = obj.assumptionIds ? obj.assumptionIds.slice() : [];
            const domIdxN = ctx ? ctx.htmlDomIndex : null;
            const hasUnloadedExtN = !!(ctx && ctx.externalScripts &&
              ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
            const closedHtmlN = !!(ctx && ctx.closedWorld !== false && domIdxN &&
              domIdxN.isHtmlDocument && !domIdxN.hasUnloadedExternalScripts && !hasUnloadedExtN);
            let namedClobberedN = !closedHtmlN;
            if (!namedClobberedN && state && state.heap) {
              const dsN = D.overlayGetField(state.heap, 'dom:__attrsDirty', '*');
              const dnN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'named:*');
              const dStN = D.overlayGetStruct(state.heap, 'dom:__attrsDirty');
              const nkN = dStN ? D.cellMeta(dStN, 'namedKey') : null;
              namedClobberedN = !!(
                (dsN && dsN.fields && dsN.fields['*']) ||
                (dnN && dnN.fields && dnN.fields['named:*']) ||
                (nkN && cwKeyCouldMatchProp(nkN, instr.propName)) ||
                (domIdxN.byName && domIdxN.byName.has(instr.propName)) ||
                (domIdxN.byId && domIdxN.byId.has(instr.propName))
              );
            }
            const objHasLabelsN = !!(obj.labels && obj.labels.size > 0);
            const partsN = [D.concrete(undefined, undefined, loc, objHasLabelsN ? obj.labels : undefined)];
            if (instr.propName === 'className') {
              let clsVal = null;
              if (!objHasLabelsN && obj.domMainDoc === true && domStateFallbackRead) {
                const elemProbe = Object.freeze({
                  kind: D.V.OPAQUE,
                  typeName: 'Element',
                  domMainDoc: true,
                  assumptionIds: obj.assumptionIds,
                  labels: obj.labels,
                });
                clsVal = domStateFallbackRead(ctx, state, elemProbe, 'className', loc);
              }
              partsN.push(clsVal || D.opaque(cidsN, 'String', loc, obj.labels));
              let mayBeSvgN = true;
              if (closedHtmlN && obj.domMainDoc === true && !domIdxN.hasForeignTags &&
                  domIdxN.allTagsLower && state && state.heap) {
                const tsN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:*');
                const atsN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:*');
                const extN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'extDocAdopted');
                const celN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'celAdoptedMain');
                const tagSvgN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'tag:svg');
                const anySvgN = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'anyTag:svg');
                if (!(tsN && tsN.fields && tsN.fields['tag:*']) &&
                    !(atsN && atsN.fields && atsN.fields['anyTag:*']) &&
                    !(extN && extN.fields && extN.fields.extDocAdopted) &&
                    !(celN && celN.fields && celN.fields.celAdoptedMain) &&
                    !(tagSvgN && tagSvgN.fields && tagSvgN.fields['tag:svg']) &&
                    !(anySvgN && anySvgN.fields && anySvgN.fields['anyTag:svg']) &&
                    !domIdxN.allTagsLower.has('svg')) {
                  mayBeSvgN = false;
                }
              }
              if (mayBeSvgN) partsN.push(D.opaque(cidsN, 'SVGAnimatedString', loc, obj.labels));
            } else if (instr.propName === 'type') {
              partsN.push(D.opaque(cidsN, 'String', loc, obj.labels));
            } else if (instr.propName === 'getElementById' || instr.propName === 'getElementsByName') {
              const dmDesc = TDB.lookupMethod(db, 'Document', instr.propName);
              if (dmDesc) {
                partsN.push(D.boundMethod('Document', instr.propName, loc, obj.labels, obj.assumptionIds));
              }
            } else {
              const emDesc = TDB.lookupMethod(db, 'Element', instr.propName);
              if (emDesc) {
                partsN.push(D.boundMethod('Element', instr.propName, loc, obj.labels, obj.assumptionIds));
              }
            }
            const elProtoHit = lookupUserBuiltinProto(ctx, state, 'Element', instr.propName, undefined, loc);
            if (elProtoHit && elProtoHit.kind !== D.V.BOTTOM) partsN.push(elProtoHit);
            const htmlProtoHit = lookupUserBuiltinProto(ctx, state, 'HTMLElement', instr.propName, undefined, loc);
            if (htmlProtoHit && htmlProtoHit.kind !== D.V.BOTTOM) partsN.push(htmlProtoHit);
            if (obj.typeName === 'Node') {
              const docProtoHit = lookupUserBuiltinProto(ctx, state, 'Document', instr.propName, undefined, loc);
              if (docProtoHit && docProtoHit.kind !== D.V.BOTTOM) partsN.push(docProtoHit);
              const fragProtoHit = lookupUserBuiltinProto(ctx, state, 'DocumentFragment', instr.propName, undefined, loc);
              if (fragProtoHit && fragProtoHit.kind !== D.V.BOTTOM) partsN.push(fragProtoHit);
            }
            if (namedClobberedN) {
              partsN.push(
                D.opaque(cidsN, 'HTMLElement', loc, obj.labels),
                D.opaque(cidsN, 'HTMLCollection', loc, obj.labels),
                D.opaque(cidsN, 'NodeList', loc, obj.labels)
              );
              if (obj.typeName === 'Node') partsN.push(D.opaque(cidsN, 'Window', loc, obj.labels));
            }
            if (partsN.length > 1) return D.joinMany(partsN, db);
          }
        }
        // HTML §3.1.3 (`Document` `[LegacyOverrideBuiltIns]` named property getter):
        // Properties absent from the Document/Node/EventTarget/Object WebIDL
        // surface (and not `on*` / vendor / `aria*`, and not written as own
        // expandos or on the prototype chain) can ONLY resolve via named HTML
        // elements (`<embed>`/`<form>`/`<iframe>`/`<img>`/`<object>` by `name`,
        // or `<object>`/`<img>` by `id`). When the closed-world static HTML
        // document contains no matching element and no dynamic DOM mutation has
        // dirtied named elements, the read is `undefined`; when named elements
        // may exist, HTML §3.1.3 restricts the result to `HTMLElement |
        // HTMLCollection | Window | undefined` (never a callable `Function`).
        const isDocElOnlyProp = isNonElMember || instr.propName === 'innerHTML' || instr.propName === 'setHTMLUnsafe';
        const isDocNonIdlProp = typeof instr.propName === 'string' &&
          !KNOWN_DOCUMENT_IDL_MEMBERS.has(instr.propName) &&
          !/^on[a-zA-Z]/.test(instr.propName) &&
          !/^o[A-Z]/.test(instr.propName) &&
          !/^(?:webkit|moz|ms|aria)/i.test(instr.propName);
        if (!ownCellUnknown && obj.typeName === 'Document' &&
            (isDocElOnlyProp || isDocNonIdlProp) &&
            !(obj.labels && obj.labels.size > 0) &&
            !(typeof obj.domCell === 'string' && obj.domCell.startsWith('celdoc:parsed-html:')) &&
            ctx && ctx.closedWorld !== false) {
          const domIdx = ctx.htmlDomIndex;
          const hasUnloadedExt = !!(ctx.externalScripts &&
            ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
          if (domIdx && domIdx.isHtmlDocument && !domIdx.hasUnloadedExternalScripts && !hasUnloadedExt) {
            const dirtyStarCell = state && state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', '*') : null;
            const dirtyStar = !!(dirtyStarCell && dirtyStarCell.fields && dirtyStarCell.fields['*']);
            let clobbered = dirtyStar;
            if (!clobbered && state && state.heap) {
              const dirtyNamed = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'named:*');
              if (dirtyNamed && dirtyNamed.fields && dirtyNamed.fields['named:*']) clobbered = true;
            }
            if (!clobbered && state && state.heap) {
              const dirtyStruct = D.overlayGetStruct(state.heap, 'dom:__attrsDirty');
              const namedKey = dirtyStruct ? D.cellMeta(dirtyStruct, 'namedKey') : null;
              if (namedKey && cwKeyCouldMatchProp(namedKey, instr.propName)) clobbered = true;
            }
            if (!clobbered && domIdx.byName) {
              const nameTags = domIdx.byName.get(instr.propName);
              if (nameTags) {
                for (const t of nameTags) {
                  if (DOC_NAMED_BY_NAME_TAGS.has(t)) { clobbered = true; break; }
                }
              }
            }
            if (!clobbered && domIdx.byId) {
              const idTags = domIdx.byId.get(instr.propName);
              if (idTags) {
                for (const t of idTags) {
                  if (DOC_NAMED_BY_ID_TAGS.has(t)) { clobbered = true; break; }
                }
              }
            }
            if (!hasUntrackedDomWrite()) {
              if (!clobbered) {
                return D.concrete(undefined, undefined, loc);
              }
              const chainIds = obj.assumptionIds ? obj.assumptionIds.slice() : [];
              return D.disjunct([
                D.opaque(chainIds, 'HTMLElement', loc),
                D.opaque(chainIds, 'HTMLCollection', loc),
                D.opaque(chainIds, 'Window', loc),
                D.concrete(undefined, undefined, loc),
              ], loc, db);
            }
          }
        }
        // WHATWG HTML §8.1.7.2 (`GlobalEventHandlers` / `WindowEventHandlers`):
        // Only standard WebIDL event handler attributes (`KNOWN_HTML_EVENT_HANDLER_ATTRS`)
        // reflect inline HTML `on*` content attributes, returning WebIDL `EventHandler`
        // (`Function | null`, never untyped `O:?`). Non-IDL/custom `on*` names
        // (`oninserted`, `onshown`, `onshow`, `onbsTransitionEnd`) default to
        // `undefined` unless assigned via JS (`domCellRead` / prototype / untracked
        // write) or clobbered by a named element on a named-property interface.
        if (!ownCellUnknown &&
            typeof instr.propName === 'string' && /^on[a-zA-Z][a-zA-Z0-9_-]*$/.test(instr.propName) &&
            !(obj.labels && obj.labels.size > 0) &&
            ctx && ctx.closedWorld !== false &&
            !builtinProtoHasUnknown(state, 'Object') &&
            !(obj.typeName === 'HTMLElement' && ctx.tamper && ctx.tamper.builtinProtoTouched)) {
          const isOnTarget = obj.typeName === 'Window' || obj.typeName === 'Document' ||
            obj.typeName === 'Node' ||
            D.typeChainIncludes(db, obj.typeName, 'Node') ||
            D.typeChainIncludes(db, obj.typeName, 'Document');
          const domIdx = isOnTarget ? ctx.htmlDomIndex : null;
          const hasUnloadedExt = !!(isOnTarget && ctx.externalScripts &&
            ctx.externalScripts.some(es => es && es.status && es.status !== 'fetched'));
          const winGlobalVarNames = (obj.typeName === 'Window' && ctx.module) ? ctx.module._globalVarNames : null;
          if (domIdx && domIdx.isHtmlDocument && !domIdx.hasUnloadedExternalScripts && !hasUnloadedExt &&
              !(winGlobalVarNames && winGlobalVarNames.has(instr.propName))) {
            const propLower = instr.propName.toLowerCase();
            const isLowerOn = instr.propName === propLower;
            const isHtmlEventHandlerAttr = isLowerOn && (
              KNOWN_HTML_EVENT_HANDLER_ATTRS.has(propLower) ||
              !!(db && db.attrSinks && db.attrSinks[propLower] === 'code')
            );
            let mayHaveNamedProp = obj.typeName === 'Window' || obj.typeName === 'Document' ||
              obj.typeName === 'HTMLFormElement' || obj.typeName === 'HTMLEmbedElement' ||
              obj.typeName === 'HTMLObjectElement';
            if (!mayHaveNamedProp && (obj.typeName === 'Node' || obj.typeName === 'Element' || obj.typeName === 'HTMLElement')) {
              if (typeof obj.domSelfTag === 'string') {
                mayHaveNamedProp = obj.domSelfTag === 'form' || obj.domSelfTag === 'embed' || obj.domSelfTag === 'object';
              } else if (obj.domHtml && obj.domHtml.tags) {
                mayHaveNamedProp = obj.domHtml.tags.has('form') || obj.domHtml.tags.has('embed') || obj.domHtml.tags.has('object');
              } else {
                mayHaveNamedProp = true;
              }
            }
            let clobbered = false;
            if (mayHaveNamedProp) {
              const dirtyNamed = state && state.heap ? D.overlayGetField(state.heap, 'dom:__attrsDirty', 'named:*') : null;
              if (dirtyNamed && dirtyNamed.fields && dirtyNamed.fields['named:*']) clobbered = true;
              if (!clobbered && state && state.heap) {
                const dirtyStruct = D.overlayGetStruct(state.heap, 'dom:__attrsDirty');
                const namedKey = dirtyStruct ? D.cellMeta(dirtyStruct, 'namedKey') : null;
                if (namedKey && cwKeyCouldMatchProp(namedKey, instr.propName)) clobbered = true;
              }
              if (!clobbered && domIdx.byName && domIdx.byName.has(instr.propName)) {
                if (obj.typeName === 'Document') {
                  for (const t of domIdx.byName.get(instr.propName)) {
                    if (DOC_NAMED_BY_NAME_TAGS.has(t)) { clobbered = true; break; }
                  }
                } else {
                  clobbered = true;
                }
              }
              if (!clobbered && domIdx.byId && domIdx.byId.has(instr.propName)) {
                if (obj.typeName === 'Document') {
                  for (const t of domIdx.byId.get(instr.propName)) {
                    if (DOC_NAMED_BY_ID_TAGS.has(t)) { clobbered = true; break; }
                  }
                } else {
                  clobbered = true;
                }
              }
            }
            let hasInlineOn = false;
            if (isHtmlEventHandlerAttr) {
              const staticAttrs = obj.domCell ? staticDomAttrsForDomCell(ctx, state, obj.domCell) : null;
              if (staticAttrs) {
                for (let ai = 0; ai < staticAttrs.length; ai++) {
                  if (staticAttrs[ai] && staticAttrs[ai].name === propLower) {
                    hasInlineOn = true;
                    break;
                  }
                }
              } else {
                if (domIdx.allAttrNames && domIdx.allAttrNames.has(propLower)) hasInlineOn = true;
                if (!hasInlineOn && state && state.heap) {
                  const dirtyOnAll = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'onAttr:*');
                  if (dirtyOnAll && dirtyOnAll.fields && dirtyOnAll.fields['onAttr:*']) hasInlineOn = true;
                }
                if (!hasInlineOn && state && state.heap) {
                  const dirtyOnProp = D.overlayGetField(state.heap, 'dom:__attrsDirty', 'onAttr:' + propLower);
                  if (dirtyOnProp && dirtyOnProp.fields && dirtyOnProp.fields['onAttr:' + propLower]) hasInlineOn = true;
                }
              }
            }
            if (!hasUntrackedDomWrite()) {
              const chainIdsOn = obj.assumptionIds ? obj.assumptionIds.slice() : [];
              if (!hasInlineOn) {
                if (!clobbered) {
                  return isHtmlEventHandlerAttr
                    ? D.disjunct([D.concrete(null, 'null', loc), D.concrete(undefined, undefined, loc)], loc)
                    : D.concrete(undefined, undefined, loc);
                }
                const parts = [
                  D.opaque(chainIdsOn, 'HTMLElement', loc),
                  D.opaque(chainIdsOn, 'HTMLCollection', loc),
                  D.concrete(undefined, undefined, loc),
                ];
                if (obj.typeName === 'Window' || obj.typeName === 'Document') {
                  parts.push(D.opaque(chainIdsOn, 'Window', loc));
                } else {
                  parts.push(D.opaque(chainIdsOn, 'NodeList', loc));
                }
                if (isHtmlEventHandlerAttr) parts.push(D.concrete(null, 'null', loc));
                return D.disjunct(parts, loc, db);
              }
              const partsOn = [
                D.opaque(chainIdsOn, 'Function', loc),
                D.concrete(null, 'null', loc),
              ];
              if (obj.typeName === 'Node' || clobbered) {
                partsOn.push(D.concrete(undefined, undefined, loc));
              }
              if (clobbered) {
                partsOn.push(D.opaque(chainIdsOn, 'HTMLElement', loc));
                partsOn.push(D.opaque(chainIdsOn, 'HTMLCollection', loc));
                if (obj.typeName === 'Window' || obj.typeName === 'Document') {
                  partsOn.push(D.opaque(chainIdsOn, 'Window', loc));
                } else {
                  partsOn.push(D.opaque(chainIdsOn, 'NodeList', loc));
                }
              }
              return D.disjunct(partsOn, loc, db);
            }
          }
        }
        // HTML Living Standard §7.2: `.window` and `.document` are defined on
        // `Window`, not on DOM collection/node interfaces (unless added as an
        // expando or on the prototype chain, checked via `domCellRead`,
        // `lookupUserBuiltinProto`, and `readOpaqueWriteSummary`).
        // WHATWG DOM §4.2.10: `.nodeType` is defined on `Node` (and `Document`),
        // not on DOM collection interfaces (`NodeList`, `HTMLCollection`, etc.).
        const isDomCollection = obj.typeName === 'NodeList' || obj.typeName === 'HTMLCollection' ||
          obj.typeName === 'FileList' || obj.typeName === 'StyleSheetList' ||
          obj.typeName === 'DOMTokenList' || obj.typeName === 'NamedNodeMap';
        if (((instr.propName === 'window' || instr.propName === 'document') &&
             (isDomCollection || obj.typeName === 'Document' ||
              D.typeChainIncludes(db, obj.typeName, 'Document') ||
              D.typeChainIncludes(db, obj.typeName, 'Node'))) ||
            (instr.propName === 'nodeType' && isDomCollection)) {
          const winWrite = readOpaqueWriteSummary(
            ctx, state, 'dom:__untracked_writes__', obj.typeName,
            D.concrete(instr.propName, 'string', loc), null
          );
          if (!winWrite || winWrite.kind === D.V.BOTTOM) {
            return D.concrete(undefined, undefined, loc);
          }
        }
      }
      if (instr.propName === '__proto__' &&
          (KNOWN_PRIM_PROTO_PROPS[obj.typeName] ||
           (obj.typeName === 'Function' && obj.jsonOrProto && !(ctx && ctx.opaque.metaMutated)))) {
        const op = state && state.heap ? D.overlayGetField(state.heap, 'builtin:Object.prototype', '__proto__') : null;
        const ownP = state && state.heap ? D.overlayGetField(state.heap, 'builtin:' + obj.typeName + '.prototype', '__proto__') : null;
        const protoGetterSafe = !(op && (
          D.cellMeta(op, 'definedOwnProto') ||
          D.cellMeta(op, 'opaqueSource') || D.cellMeta(op, 'hasAccessor') ||
          (op.fields && hasOwn(op.fields, '__proto__')) ||
          (op.getters && hasOwn(op.getters, '__proto__'))
        )) && !(ownP && (
          D.cellMeta(ownP, 'definedOwnProto') || D.cellMeta(ownP, 'opaqueSource') ||
          D.cellMeta(ownP, 'hasAccessor') ||
          (ownP.fields && hasOwn(ownP.fields, '__proto__')) ||
          (ownP.getters && hasOwn(ownP.getters, '__proto__'))
        ));
        if (protoGetterSafe) {
          if (op && op.deleted && op.deleted.has('__proto__')) {
            return D.concrete(undefined, undefined, loc);
          }
          const protoRef = D.withProtoPath(D.objectRef('builtin:' + obj.typeName + '.prototype', obj.typeName, loc), ['__proto__']);
          if (op && D.cellMeta(op, 'hasDeletedProp')) {
            return D.join(protoRef, D.concrete(undefined, undefined, loc), db);
          }
          return protoRef;
        }
      }
      if (instr.propName === 'constructor' &&
          (KNOWN_PRIM_PROTO_PROPS[obj.typeName] || obj.typeName === 'Function')) {
        const ownP = state && state.heap ? D.overlayGetStruct(state.heap, 'builtin:' + obj.typeName + '.prototype') : null;
        const ownPOpaque = !!(ownP && (D.cellMeta(ownP, 'any') || D.cellMeta(ownP, 'widened') ||
          D.cellMeta(ownP, 'opaqueSource') || D.cellMeta(ownP, 'hasAccessor') ||
          (ownP.getters && Object.keys(ownP.getters).length > 0) ||
          (ownP.deleted && ownP.deleted.has('constructor'))));
        if (!ownPOpaque) {
          const ctorVal = builtinCtorValue(ctx, obj.typeName, loc);
          if (ctorVal) {
            const ownCw = ownP ? resolveComputedWriteForProp(ownP, D.cellMeta(ownP, 'computedWrite'), 'constructor', loc) : null;
            if (ownCw && ownCw.kind !== D.V.BOTTOM) {
              const tagged = tagProtoPollutionRead(ctx, ownCw, 'builtin:' + obj.typeName + '.prototype', 'constructor', loc);
              return D.join(tagged, ctorVal, db);
            }
            return ctorVal;
          }
        }
      }
      // ECMA-262 §25.5.1 + §23.1.3.1: JSON.parse arrays (and Array.prototype)
      // have no non-standard own `constructor`, and `Array.prototype.constructor`
      // shadows `Object.prototype.constructor`.
      if (instr.propName === 'constructor' && obj.typeName === 'Array' &&
          (obj.jsonDecoded || (obj.jsonOrProto && !(ctx && ctx.opaque.jsonOrProtoMutated))) &&
          !(ctx && (ctx.opaque.metaMutated || ctx.opaque.arrayNonIdxMutated))) {
        const ac = state && state.heap ? D.overlayGetStruct(state.heap, 'builtin:Array.prototype') : null;
        const arrProtoUnknown = !!(ac && (D.cellMeta(ac, 'any') || D.cellMeta(ac, 'widened') ||
          D.cellMeta(ac, 'opaqueSource') || D.cellMeta(ac, 'hasAccessor') ||
          (ac.getters && Object.keys(ac.getters).length > 0) ||
          (ac.deleted && ac.deleted.has('constructor'))));
        if (!arrProtoUnknown) {
          const ctorVal = builtinCtorValue(ctx, 'Array', loc);
          if (ctorVal) {
            const arrCw = ac ? resolveComputedWriteForProp(ac, D.cellMeta(ac, 'computedWrite'), 'constructor', loc) : null;
            if (arrCw && arrCw.kind !== D.V.BOTTOM) {
              const tagged = tagProtoPollutionRead(ctx, arrCw, 'builtin:Array.prototype', 'constructor', loc);
              return D.join(tagged, ctorVal, db);
            }
            return ctorVal;
          }
        }
      }
      const knownOpaquePrim = KNOWN_PRIM_PROTO_PROPS[obj.typeName] ||
        (CLOSED_ERROR_OPAQUE_TYPES.has(obj.typeName) ? KNOWN_ERROR_PROTO_SET : null);
      if (knownOpaquePrim && !knownOpaquePrim.has(instr.propName) &&
          !builtinProtoHasOpaqueMeta(state, obj.typeName) &&
          !(CLOSED_ERROR_OPAQUE_TYPES.has(obj.typeName) && builtinProtoHasOpaqueMeta(state, 'Error'))) {
        if (strIdxCheck >= 0 && strIdxCheck < 0x1fffffffffffff) {
          return D.join(makeStrIdxChar(), D.concrete(undefined, undefined, loc), db);
        }
        const isStrIdx = obj.typeName === 'String' && /^\d+$/.test(instr.propName);
        if (!isStrIdx) {
          return D.concrete(undefined, undefined, loc);
        }
      }
      if (strIdxCheck >= 0 && strIdxCheck < 0x1fffffffffffff) {
        return D.join(makeStrIdxChar(), opaqueOwnFallback(), db);
      }
      const knownCtorProps = KNOWN_BUILTIN_CTOR_PROPS[obj.typeName];
      if (knownCtorProps) {
        const tdCtor = dbType(db, obj.typeName);
        const globalCellKey = (tdCtor && typeof tdCtor.builtinName === 'string')
          ? ('dom:global:' + tdCtor.builtinName) : null;
        const globalCellVal = globalCellKey ? domCellRead(state, globalCellKey, instr.propName) : null;
        if (globalCellVal) return globalCellVal;
        const gc = globalCellKey && state.heap ? D.overlayGetStruct(state.heap, globalCellKey) : null;
        const gcHasOpaqueMeta = !!(gc && (D.cellMeta(gc, 'any') || D.cellMeta(gc, 'widened') ||
          D.cellMeta(gc, 'opaqueSource') || D.cellMeta(gc, 'hasAccessor') ||
          (gc.getters && Object.keys(gc.getters).length > 0)));
        const gcCw = gc ? resolveComputedWriteForProp(gc, D.cellMeta(gc, 'computedWrite'), instr.propName, loc) : null;
        const gcCwMatch = !!(gcCw && gcCw.kind !== D.V.BOTTOM);
        if (!gcHasOpaqueMeta && !builtinProtoHasOpaqueMeta(state, 'Function')) {
          const fnProtoHit = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
          if (!knownCtorProps.has(instr.propName)) {
            let outV = fnProtoHit !== undefined ? fnProtoHit : D.concrete(undefined, undefined, loc);
            if (gcCwMatch) outV = D.join(gcCw, outV, db);
            return outV;
          }
          if (instr.propName === 'constructor') {
            let baseCtor = fnProtoHit !== undefined ? fnProtoHit : builtinCtorValue(ctx, 'Function', loc);
            const fpc = state.heap ? D.overlayGetStruct(state.heap, 'builtin:Function.prototype') : null;
            const fpCw = fpc ? resolveComputedWriteForProp(fpc, D.cellMeta(fpc, 'computedWrite'), 'constructor', loc) : null;
            if (fpCw && fpCw.kind !== D.V.BOTTOM) {
              const tFpCw = tagProtoPollutionRead(ctx, fpCw, 'builtin:Function.prototype', 'constructor', loc);
              baseCtor = baseCtor ? D.join(tFpCw, baseCtor, db) : tFpCw;
            }
            if (baseCtor) return gcCwMatch ? D.join(gcCw, baseCtor, db) : baseCtor;
          }
          const nonWritableOwnIntact = !(ctx && ctx.opaque.metaMutated) &&
            !(gc && (D.cellMeta(gc, 'hasDeletedProp') || (gc.deleted && gc.deleted.has(instr.propName))));
          if (instr.propName === 'name' && tdCtor && typeof tdCtor.builtinName === 'string') {
            const baseName = D.concrete(tdCtor.builtinName, 'string', loc);
            return (gcCwMatch && !nonWritableOwnIntact) ? D.join(gcCw, baseName, db) : baseName;
          }
          if (instr.propName === 'length') {
            const baseLen = D.opaque([], 'Number', loc);
            return (gcCwMatch && !nonWritableOwnIntact) ? D.join(gcCw, baseLen, db) : baseLen;
          }
        }
      }
      // ECMA-262 §10.3 / §20.2.4: built-in non-constructor methods (`O:Function:JP`)
      // have only own `name` (String) and `length` (Number), `[[Prototype]] === Function.prototype`,
      // and no `.prototype` property; any absent property resolves through
      // `Function.prototype` / `Object.prototype` and `dom:__untracked_writes__['Function']`.
      if (obj.jsonOrProto && obj.typeName === 'Function' && !obj.domCell &&
          !(obj.typeNames && obj.typeNames.size > 1) &&
          !(ctx && ctx.opaque.metaMutated) &&
          !builtinProtoHasOpaqueMeta(state, 'Function')) {
        const propKeyVal = D.concrete(instr.propName, 'string', loc);
        const untrackedW = readOpaqueWriteSummary(ctx, state, 'dom:__untracked_writes__', 'Function', propKeyVal, null);
        const fnProtoHit = lookupUserBuiltinProto(ctx, state, 'Function', instr.propName, undefined, loc);
        const fnL = obj.labels;
        let outV = null;
        if (instr.propName === 'name') {
          outV = D.opaque(obj.assumptionIds || [], 'String', loc, fnL);
          if (!(ctx && (ctx.opaque.jsonPropDeleted || ctx.opaque.jsonOrProtoMutated)) &&
              protoCellStaysInJsonClosure(state, 'builtin:Object.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Array.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Function.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:String.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Number.prototype', false, true) &&
              protoCellStaysInJsonClosure(state, 'builtin:Boolean.prototype', false, true)) {
            return Object.freeze(Object.assign({}, outV, {
              notMatchRe: Object.freeze({
                source: '^(?!(?:Object|Array|String|Number|Boolean|Function)$)[A-Z]',
                flags: '',
              }),
            }));
          }
          if (!(ctx && ctx.opaque.jsonPropDeleted)) return outV;
        } else if (instr.propName === 'length') {
          outV = D.interval(0, Infinity, loc, fnL, true);
          if (!(ctx && ctx.opaque.jsonPropDeleted)) return outV;
        } else if (instr.propName === 'constructor') {
          outV = fnProtoHit !== undefined ? fnProtoHit : builtinCtorValue(ctx, 'Function', loc);
          if (outV && fnL && fnL.size > 0) outV = D.withLabels(outV, fnL);
        } else if (instr.propName === 'prototype' || !FN_PROTO_KEYS.includes(instr.propName)) {
          outV = fnProtoHit !== undefined ? fnProtoHit : D.concrete(undefined, undefined, loc, fnL);
        } else {
          outV = fnProtoHit !== undefined
            ? fnProtoHit
            : Object.freeze(Object.assign({}, D.opaque(obj.assumptionIds || [], 'Function', loc, fnL), { jsonOrProto: true }));
        }
        const fpc = state.heap ? D.overlayGetStruct(state.heap, 'builtin:Function.prototype') : null;
        const fpCw = fpc ? D.cellMeta(fpc, 'computedWrite') : null;
        if (fpCw && fpCw.kind !== D.V.BOTTOM && cwKeyCouldMatchProp(D.cellMeta(fpc, 'computedWriteKey'), instr.propName)) {
          const tFpCw = tagProtoPollutionRead(ctx, fpCw, 'builtin:Function.prototype', instr.propName, loc);
          outV = outV ? D.join(tFpCw, outV, db) : tFpCw;
        }
        if (untrackedW && untrackedW.kind !== D.V.BOTTOM) {
          outV = outV ? D.join(untrackedW, outV, db) : untrackedW;
        }
        if (outV) return outV;
      }
    }
    // No TypeDB info. If the receiver has a source formula AND
    // a source label, model this as a symbolic object-field
    // read: mint a CHILD SMT symbol representing the specific
    // property. Path conditions like `ev.data.action === 'run'`
    // and exploits like `ev.data.payload === 'alert(1)'` become
    // directly solvable; Z3's witness supplies each field's
    // value, and the PoC consumer reconstructs the object
    // shape from the parent-child relation recorded on ctx.
    //
    // This is the right model for opaque attacker-controlled
    // objects (postMessage payloads, storage values, network
    // responses). The parent sym's scope (page vs call) is
    // inherited by the child — two message handlers' children
    // of `ev.data.foo` stay independent.
    //
    // When the receiver has a formula but NO source label
    // (e.g. a typed-object value that happens to carry an SMT
    // sym from some other op), we fall back to the
    // unsolvable-math announcement — we don't know enough to
    // reason about its shape.
    // ECMA-262 §25.5.1: an untyped or `Object`-tagged `jsonDecoded` value
    // may be a JSON String, Array, plain Object, Number, Boolean, or null.
    // When reading a known prototype property (e.g. `e.split`, `e.trim`,
    // `e.flat`, `e.hasOwnProperty`), materialize the matching built-in
    // prototype methods alongside the non-callable own JSON property value
    // instead of dropping `jsonDecoded` and falling through to opaque-call.
    const objCanBeNonFnJson = !!(
      obj.jsonDecoded ||
      (obj.jsonOrProto && (
        obj.typeName === 'Object' || obj.typeName === 'Array' || obj.objectOrNull ||
        (obj.typeNames && obj.typeNames.size > 0 && !obj.typeNames.has('Function') &&
          !obj.typeNames.has('GlobalObjectCtor') && !obj.typeNames.has('GlobalArrayCtor') &&
          !obj.typeNames.has('GlobalFunctionCtor') && !obj.typeNames.has('GlobalStringCtor') &&
          !obj.typeNames.has('GlobalNumber') && !obj.typeNames.has('GlobalBoolean'))
      ))
    );
    const jsonOwnClosed = !!(objCanBeNonFnJson &&
      !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonOrProtoMutated)));
    const jsonOwnNonCallableOnly = !!(jsonOwnClosed &&
      !jsonPropCallableMayMatchProp(ctx, instr.propName));
    const jsonOwnBoundedCallable = !!(jsonOwnClosed && !jsonOwnNonCallableOnly &&
      (jsonPropCallableKindsMask(ctx) & JSON_CALLABLE_KIND.Other) === 0);
    if (db && (jsonOwnNonCallableOnly || jsonOwnBoundedCallable ||
          (obj.jsonOrProto && !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.jsonOrProtoMutated)) &&
            (obj.typeName === 'Object' || obj.typeName === 'Array' || obj.objectOrNull))) &&
        !instr.isOwnKey && (!obj.typeName || obj.typeName === 'Object' || obj.typeName === 'Array') &&
        KNOWN_JSON_PROTO_PROPS.has(instr.propName) &&
        instr.propName !== 'length') {
      let candTypes;
      if (obj.typeNames && obj.typeNames.size > 1) {
        candTypes = [];
        if (obj.typeNames.has('Object')) candTypes.push('Object');
        if (obj.typeNames.has('Array') || (obj.typeNames.has('Object') && !obj.notArray)) candTypes.push('Array');
        if (obj.typeNames.has('String')) candTypes.push('String');
        if (obj.typeNames.has('Number')) candTypes.push('Number');
        if (obj.typeNames.has('Boolean')) candTypes.push('Boolean');
      } else if (obj.typeName === 'Array') {
        candTypes = ['Array'];
      } else if (obj.typeName === 'Object' || obj.objectOrNull) {
        candTypes = obj.notArray ? ['Object'] : ['Object', 'Array'];
      } else {
        candTypes = obj.notArray ? ['String', 'Object', 'Number', 'Boolean'] : ['String', 'Array', 'Object', 'Number', 'Boolean'];
      }
      const isPropCanonArrIdx = /^(?:0|[1-9]\d*)$/.test(instr.propName) && Number(instr.propName) < 4294967295;
      const protoSafeForProp = (pid) => {
        const pc = state && state.heap ? D.overlayGetStruct(state.heap, pid) : null;
        if (!pc) return true;
        if ((D.cellMeta(pc, 'widened') && (pc.kind !== 'Array' || isPropCanonArrIdx)) ||
            D.cellMeta(pc, 'opaqueSource') ||
            D.cellMeta(pc, 'hasAccessor')) return false;
        if ((pc.getters && Object.keys(pc.getters).length > 0) ||
            (pc.symbolGetters && Object.keys(pc.symbolGetters).length > 0)) return false;
        if (pc.protoUnknown || pc.protos) return false;
        if (pid === 'builtin:Object.prototype') {
          if (pc.proto !== undefined && pc.proto !== null) return false;
        } else if (pc.proto !== undefined && pc.proto !== null && pc.proto !== 'builtin:Object.prototype') {
          return false;
        }
        return true;
      };
      const protoMembers = [];
      let bailed = !protoSafeForProp('builtin:Object.prototype');
      const ocObjProto = !bailed && state && state.heap ? D.overlayGetStruct(state.heap, 'builtin:Object.prototype') : null;
      const collectProtoCwForProp = (pid, pc) => {
        if (!pc) return;
        const anyV = D.cellMeta(pc, 'any');
        if (anyV && anyV.kind !== D.V.BOTTOM && (pc.kind !== 'Array' || isPropCanonArrIdx)) {
          protoMembers.push(tagProtoPollutionRead(ctx, anyV, pid, instr.propName, loc));
        }
        const cw = D.cellMeta(pc, 'computedWrite');
        if (cw && cw.kind !== D.V.BOTTOM) {
          const skipProtoCw = instr.propName === '__proto__' && !D.cellMeta(pc, 'definedOwnProto');
          if (!skipProtoCw) {
            const effCw = resolveComputedWriteForProp(pc, cw, instr.propName, loc);
            if (effCw) {
              protoMembers.push(tagProtoPollutionRead(ctx, effCw, pid, instr.propName, loc));
            }
          }
        }
      };
      let objProtoCwCollected = false;
      const collectObjProtoCwOnce = () => {
        if (objProtoCwCollected || !ocObjProto) return;
        objProtoCwCollected = true;
        collectProtoCwForProp('builtin:Object.prototype', ocObjProto);
      };
      const isDeletedOnProto = (pc, prop) => !!(pc && ((pc.deleted && pc.deleted.has(prop)) || D.cellMeta(pc, 'hasDeletedProp')));
      const builtinProtoNativeObj = (jt) => {
        if (jt === 'Array') return Array.prototype;
        if (jt === 'String') return String.prototype;
        if (jt === 'Number') return Number.prototype;
        if (jt === 'Boolean') return Boolean.prototype;
        return null;
      };
      for (let ci = 0; !bailed && ci < candTypes.length; ci++) {
        const jt = candTypes[ci];
        const pid = builtinProtoId(jt);
        if (pid !== 'builtin:Object.prototype' && !protoSafeForProp(pid)) {
          bailed = true;
          break;
        }
        const pCell = state && state.heap ? D.overlayGetField(state.heap, pid, instr.propName) : null;
        if (pid === 'builtin:Object.prototype') {
          collectObjProtoCwOnce();
        } else {
          if (pCell) collectProtoCwForProp(pid, pCell);
          const ownOnSubProto = !!(
            (pCell && pCell.fields && hasOwn(pCell.fields, instr.propName)) ||
            (!isDeletedOnProto(pCell, instr.propName) && (
              instr.propName === 'constructor' ||
              (builtinProtoNativeObj(jt) && hasOwn(builtinProtoNativeObj(jt), instr.propName))
            ))
          );
          if (!ownOnSubProto) collectObjProtoCwOnce();
        }
        if (pCell && pCell.fields && hasOwn(pCell.fields, instr.propName)) {
          protoMembers.push(tagProtoPollutionRead(ctx, pCell.fields[instr.propName], pid, instr.propName, loc));
          continue;
        }
        if (instr.propName === '__proto__') {
          if (ocObjProto && ocObjProto.fields && hasOwn(ocObjProto.fields, '__proto__')) {
            protoMembers.push(tagProtoPollutionRead(ctx, ocObjProto.fields['__proto__'], 'builtin:Object.prototype', '__proto__', loc));
            continue;
          }
          if (ocObjProto && ocObjProto.deleted && ocObjProto.deleted.has('__proto__')) {
            protoMembers.push(D.concrete(undefined, undefined, loc));
            continue;
          }
          if (ocObjProto && D.cellMeta(ocObjProto, 'hasDeletedProp')) {
            protoMembers.push(D.concrete(undefined, undefined, loc));
          }
          protoMembers.push(D.withProtoPath(D.objectRef(pid, jt, loc), ['__proto__']));
          continue;
        }
        if (instr.propName === 'constructor') {
          const defDelCtor = !!(pCell && pCell.deleted && pCell.deleted.has('constructor'));
          if (isDeletedOnProto(pCell, 'constructor')) {
            if (jt !== 'Object') {
              collectObjProtoCwOnce();
              if (ocObjProto && ocObjProto.fields && hasOwn(ocObjProto.fields, 'constructor')) {
                protoMembers.push(tagProtoPollutionRead(ctx, ocObjProto.fields['constructor'], 'builtin:Object.prototype', 'constructor', loc));
              } else if (isDeletedOnProto(ocObjProto, 'constructor')) {
                protoMembers.push(D.concrete(undefined, undefined, loc));
                if (!(ocObjProto && ocObjProto.deleted && ocObjProto.deleted.has('constructor'))) {
                  const objCtor = builtinCtorValue(ctx, 'Object', loc);
                  if (objCtor) protoMembers.push(D.withProtoPath(objCtor, ['constructor']));
                }
              } else {
                const objCtor = builtinCtorValue(ctx, 'Object', loc);
                if (objCtor) protoMembers.push(D.withProtoPath(objCtor, ['constructor']));
              }
            } else {
              protoMembers.push(D.concrete(undefined, undefined, loc));
            }
            if (defDelCtor) continue;
          }
          const ctorVal = builtinCtorValue(ctx, jt, loc);
          if (ctorVal) protoMembers.push(D.withProtoPath(ctorVal, ['constructor']));
          continue;
        }
        const td = dbType(db, jt);
        if (td && td.methods && hasOwn(td.methods, instr.propName)) {
          protoMembers.push(D.boundMethod(jt, instr.propName, loc, obj.labels, obj.assumptionIds));
          continue;
        }
        const isUnmodelledPrimMethod =
          (jt !== 'Object' && jt !== 'Array' &&
           KNOWN_PRIM_PROTO_PROPS[jt] && KNOWN_PRIM_PROTO_PROPS[jt].has(instr.propName) &&
           !D.OBJECT_PROTO_KEYS.includes(instr.propName) &&
           !(td && td.props && hasOwn(td.props, instr.propName))) ||
          (jt === 'Array' && hasOwn(Array.prototype, instr.propName) &&
           !D.OBJECT_PROTO_KEYS.includes(instr.propName) &&
           !(td && td.props && hasOwn(td.props, instr.propName)));
        if (isUnmodelledPrimMethod) {
          protoMembers.push(unknownBuiltinMember(obj, jt, instr.propName, loc));
        }
      }
      if (!bailed) {
        const isJsonArrNonIdx = !!(obj.typeName === 'Array' &&
          !(ctx && ctx.opaque.arrayNonIdxMutated) && !/^\d+$/.test(instr.propName));
        if (isJsonArrNonIdx) {
          return protoMembers.length > 0
            ? D.joinMany(protoMembers, db)
            : D.concrete(undefined, undefined, loc);
        }
        let ownVal = opaqueOwnFallback();
        if (ownVal && ownVal.kind === D.V.OPAQUE && !ownVal.jsonDecoded) {
          if (!(ctx && ctx.opaque.jsonPropMutated)) {
            const nextJd = nextJsonDepthForRead(ctx, state, obj, true);
            const copy = Object.assign({}, ownVal, nextJd !== null ? { jsonDecoded: true, jsonDepth: nextJd } : { jsonDecoded: true });
            if (hasOwn(copy, 'jsonOrProto')) delete copy.jsonOrProto;
            if (hasOwn(copy, 'noStringProto')) delete copy.noStringProto;
            ownVal = Object.freeze(copy);
          } else if (jsonOwnNonCallableOnly && ownVal.jsonOrProto && !ownVal.typeName && !(ownVal.typeNames && ownVal.typeNames.size > 0)) {
            // No callable value has ever been written directly to `instr.propName`
            // on a jsonDecoded/jsonOrProto object, so own `instr.propName` is
            // non-callable while keeping `jsonOrProto: true`.
            ownVal = D.withTypeNames(ownVal, NON_CALLABLE_JSON_OR_PROTO_TYPES);
          } else if (jsonOwnBoundedCallable && ownVal.jsonOrProto && !ownVal.typeName && !(ownVal.typeNames && ownVal.typeNames.size > 0)) {
            // Callable values written to `instr.propName` on jsonDecoded/jsonOrProto
            // objects belong to a known finite subset of built-in callables.
            ownVal = narrowJsonOrProtoCallableVal(ownVal);
          }
        }
        return protoMembers.length > 0 ? D.joinMany([ownVal, ...protoMembers], db) : ownVal;
      }
    }
    if (obj.jsonDecoded && obj.typeName === 'Array' &&
        !(ctx && (ctx.opaque.metaMutated || ctx.opaque.jsonPropMutated || ctx.opaque.arrayNonIdxMutated)) &&
        !/^\d+$/.test(instr.propName) && instr.propName !== 'length' &&
        !KNOWN_JSON_PROTO_PROPS.has(instr.propName) &&
        !hasOwn(Array.prototype, instr.propName) &&
        !hasOwn(Object.prototype, instr.propName) &&
        !builtinProtoHasOpaqueMeta(state, 'Array')) {
      return D.concrete(undefined, undefined, loc);
    }
    return opaqueOwnFallback();
  }

  return { lookupOpaqueProp };
}

module.exports = Object.freeze({
  createGetPropOpaque,
});

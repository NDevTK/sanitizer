// node-typedb.js — declarative TypeDB for the opt-in Node.js platform
// (`analyze(input, { platform: 'node' })`).
//
// Pure data, following the exact same descriptor vocabulary as
// `src/default-typedb.js` so the engine applies the same generic TypeDB
// lookup and taint/callback rules with zero Node-specific hardcoding.
//
// Built-in Node modules (`fs`, `node:fs`, `child_process`, `node:child_process`,
// `http`, `vm`, `path`, `url`, `os`, `crypto`, `events`, `querystring`, `util`,
// `stream`, `buffer`) are declared under `modules` and resolved generically by
// CommonJS `require()` and ES `import` lookups. Callers can extend or replace
// any entry with `extendTypeDB(nodeTypeDB, patch)`.

'use strict';

const NODE_TYPE_DB = {
  types: {
    // --- Base event & stream primitives ---
    EventTarget: {
      eventTypes: { '*': 'Event' },
      methods: {
        addEventListener:    { args: [{}, {}], callbackArgs: [1], callbackEventNameArg: 0 },
        removeEventListener: { args: [{}, {}] },
        dispatchEvent:       { args: [{}] },
      },
    },
    Event: {
      extends: 'EventTarget',
      props: {
        type: { readType: 'String' },
      },
    },
    NodeEventEmitter: {
      extends: 'EventTarget',
      methods: {
        on:                  { args: [{}, {}], callbackArgs: [1], callbackEventNameArg: 0 },
        once:                { args: [{}, {}], callbackArgs: [1], callbackEventNameArg: 0 },
        addListener:         { args: [{}, {}], callbackArgs: [1], callbackEventNameArg: 0 },
        prependListener:     { args: [{}, {}], callbackArgs: [1], callbackEventNameArg: 0 },
        prependOnceListener: { args: [{}, {}], callbackArgs: [1], callbackEventNameArg: 0 },
        off:                 { args: [{}, {}] },
        removeListener:      { args: [{}, {}] },
        removeAllListeners:  {},
        emit:                { returnType: 'Boolean' },
        listeners:           { returnType: 'Array' },
        listenerCount:       { returnType: 'Number' },
      },
    },
    NodeReadableStream: {
      extends: 'NodeEventEmitter',
      eventTypes: {
        data:  'NodeBuffer',
        error: 'Error',
        '*':   'Event',
      },
      methods: {
        read:        { returnType: 'NodeBuffer', preservesLabelsFromReceiver: true },
        pipe:        { returnType: 'NodeWritableStream' },
        setEncoding: { returnType: 'NodeReadableStream' },
        pause:       { returnType: 'NodeReadableStream' },
        resume:      { returnType: 'NodeReadableStream' },
        destroy:     { returnType: 'NodeReadableStream' },
      },
    },
    NodeWritableStream: {
      extends: 'NodeEventEmitter',
      methods: {
        write:   { returnType: 'Boolean' },
        end:     { returnType: 'NodeWritableStream' },
        destroy: { returnType: 'NodeWritableStream' },
      },
    },

    // --- Core JS / Web-standard runtime types available in Node.js ---
    String: {
      props: { length: { readType: 'Number' } },
      methods: {
        slice:            { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'slice', facts: 'substring' },
        substring:        { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'substring', facts: 'substring' },
        substr:           { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'substr', facts: 'substring' },
        trim:             { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrim', facts: 'trim' },
        trimStart:        { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimStart', facts: 'trim' },
        trimLeft:         { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimStart', facts: 'trim' },
        trimEnd:          { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimEnd', facts: 'trim' },
        trimRight:        { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimEnd', facts: 'trim' },
        toLowerCase:      { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsToLowerCase', facts: 'case' },
        toUpperCase:      { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsToUpperCase', facts: 'case' },
        replace:          { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        replaceAll:       { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        concat:           { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        split:            { returnType: 'Array',  preservesLabelsFromReceiver: true, smtOp: 'unmodelled:split', facts: 'substring' },
        match:            { returnType: 'Array',  preservesLabelsFromReceiver: true, nullable: true },
        charAt:           { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'charAt', facts: 'substring' },
        at:               { returnType: 'String', preservesLabelsFromReceiver: true, nullable: true, smtOp: 'at', facts: 'substring' },
        normalize:        { returnType: 'String', preservesLabelsFromReceiver: true },
        padStart:         { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        padEnd:           { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        repeat:           { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'unmodelled:repeat', facts: 'repeat' },
        indexOf:          { returnType: 'Number' },
        lastIndexOf:      { returnType: 'Number' },
        includes:         { returnType: 'Boolean' },
        startsWith:       { returnType: 'Boolean' },
        endsWith:         { returnType: 'Boolean' },
        search:           { returnType: 'Number' },
        toString:         { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'identity', facts: 'identity' },
        valueOf:          { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'identity', facts: 'identity' },
      },
    },
    Array: {
      props: { length: { readType: 'Number' } },
      methods: {
        join:    { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        slice:   { returnType: 'Array',  preservesLabelsFromReceiver: true },
        concat:  { returnType: 'Array',  preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        map:     { returnType: 'Array',  callbackArgs: [0] },
        filter:  { returnType: 'Array',  callbackArgs: [0] },
        forEach: { callbackArgs: [0] },
        flatMap: { returnType: 'Array',  callbackArgs: [0] },
        reduce:  { callbackArgs: [0] },
        find:    { callbackArgs: [0] },
        some:    { returnType: 'Boolean', callbackArgs: [0] },
        every:   { returnType: 'Boolean', callbackArgs: [0] },
        includes:{ returnType: 'Boolean' },
        indexOf: { returnType: 'Number' },
        toString:{ returnType: 'String', preservesLabelsFromReceiver: true },
      },
    },
    Promise: {
      methods: {
        then:    { returnType: 'Promise', callbackArgs: [0, 1], callbackResolvesReceiver: true, callbackRejectArg: 1 },
        catch:   { returnType: 'Promise', callbackArgs: [0], callbackRejectArg: 0 },
        finally: { returnType: 'Promise', callbackArgs: [0] },
      },
    },
    URL: {
      props: {
        href:         { readType: 'String', preservesLabelsFromReceiver: true },
        origin:       { readType: 'String', preservesLabelsFromReceiver: true },
        protocol:     { readType: 'String', preservesLabelsFromReceiver: true },
        username:     { readType: 'String', preservesLabelsFromReceiver: true },
        password:     { readType: 'String', preservesLabelsFromReceiver: true },
        host:         { readType: 'String', preservesLabelsFromReceiver: true },
        hostname:     { readType: 'String', preservesLabelsFromReceiver: true },
        port:         { readType: 'String', preservesLabelsFromReceiver: true },
        pathname:     { readType: 'String', preservesLabelsFromReceiver: true },
        search:       { readType: 'String', preservesLabelsFromReceiver: true },
        hash:         { readType: 'String', preservesLabelsFromReceiver: true },
        searchParams: { readType: 'URLSearchParams', preservesLabelsFromReceiver: true },
      },
      methods: {
        toString: { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        toJSON:   { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
      },
    },
    URLSearchParams: {
      methods: {
        get:      { returnType: 'String', nullable: true, preservesLabelsFromReceiver: true },
        getAll:   { returnType: 'Array',  preservesLabelsFromReceiver: true },
        has:      { returnType: 'Boolean' },
        set:      {},
        append:   {},
        delete:   {},
        toString: { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'identity', facts: 'identity' },
        forEach:  { callbackArgs: [0] },
      },
    },
    Headers: {
      methods: {
        get:     { source: 'network', returnType: 'String', nullable: true, delivery: 'http-header' },
        has:     { returnType: 'Boolean' },
        set:     {},
        append:  {},
        delete:  {},
        forEach: { callbackArgs: [0] },
      },
    },
    Response: {
      props: {
        url:     { source: 'network', readType: 'String', delivery: 'network-response' },
        status:  { readType: 'Number' },
        ok:      { readType: 'Boolean' },
        headers: { readType: 'Headers' },
        body:    { readType: 'NodeReadableStream' },
      },
      methods: {
        text:        { source: 'network', returnType: 'Promise', innerType: 'String', delivery: 'network-response' },
        json:        { source: 'network', returnType: 'Promise', innerType: 'Object', delivery: 'network-response' },
        arrayBuffer: { source: 'network', returnType: 'Promise', delivery: 'network-response' },
        bytes:       { source: 'network', returnType: 'Promise', delivery: 'network-response' },
        clone:       { returnType: 'Response' },
      },
    },
    Request: {
      props: {
        url:     { readType: 'String' },
        method:  { readType: 'String' },
        headers: { readType: 'Headers' },
      },
    },
    TextEncoder: {
      methods: {
        encode: { returnType: 'Uint8Array', preservesLabelsFromArg: 0 },
      },
    },
    TextDecoder: {
      methods: {
        decode: { returnType: 'String', preservesLabelsFromArg: 0 },
      },
    },
    Console: {
      methods: {
        log: {}, info: {}, warn: {}, error: {}, debug: {}, trace: {}, dir: {}, table: {}, time: {}, timeEnd: {}, assert: {},
      },
    },
    Crypto: {
      methods: {
        randomUUID:      { returnType: 'String' },
        getRandomValues: { returnType: 'Uint8Array' },
      },
    },

    // --- Node.js Buffer & Process globals ---
    NodeBuffer: {
      props: {
        length:     { readType: 'Number' },
        byteLength: { readType: 'Number' },
      },
      methods: {
        toString: { returnType: 'String',     preservesLabelsFromReceiver: true },
        slice:    { returnType: 'NodeBuffer', preservesLabelsFromReceiver: true },
        subarray: { returnType: 'NodeBuffer', preservesLabelsFromReceiver: true },
        toJSON:   { returnType: 'Object',     preservesLabelsFromReceiver: true },
        equals:   { returnType: 'Boolean' },
        compare:  { returnType: 'Number' },
        indexOf:  { returnType: 'Number' },
        includes: { returnType: 'Boolean' },
        write:    { returnType: 'Number' },
        copy:     { returnType: 'Number' },
      },
    },
    GlobalBufferCtor: {
      construct: { returnType: 'NodeBuffer', preservesLabelsFromArg: 0 },
      methods: {
        from:        { returnType: 'NodeBuffer', preservesLabelsFromArg: 0 },
        alloc:       { returnType: 'NodeBuffer' },
        allocUnsafe: { returnType: 'NodeBuffer' },
        concat:      { returnType: 'NodeBuffer', preservesLabelsFromArgs: true },
        isBuffer:    { returnType: 'Boolean' },
        byteLength:  { returnType: 'Number' },
        compare:     { returnType: 'Number' },
      },
    },
    NodeProcess: {
      extends: 'NodeEventEmitter',
      props: {
        argv:     { source: 'argv',  readType: 'Array',              delivery: 'node-argv'  },
        argv0:    { source: 'argv',  readType: 'String',             delivery: 'node-argv'  },
        env:      { source: 'env',   readType: 'Object',             delivery: 'node-env'   },
        stdin:    { source: 'stdin', readType: 'NodeReadableStream', delivery: 'node-stdin' },
        stdout:   { readType: 'NodeWritableStream' },
        stderr:   { readType: 'NodeWritableStream' },
        platform: { readType: 'String' },
        arch:     { readType: 'String' },
        version:  { readType: 'String' },
        versions: { readType: 'Object' },
        pid:      { readType: 'Number' },
        ppid:     { readType: 'Number' },
        exitCode: { readType: 'Number' },
      },
      methods: {
        cwd:         { returnType: 'String' },
        chdir:       { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        exit:        {},
        nextTick:    { args: [{}], callbackArgs: [0] },
        hrtime:      { returnType: 'Array' },
        memoryUsage: { returnType: 'Object' },
        uptime:      { returnType: 'Number' },
        kill:        {},
      },
    },
    NodeGlobal: {
      props: {
        process:         { readType: 'NodeProcess' },
        Buffer:          { readType: 'GlobalBufferCtor' },
        console:         { readType: 'Console' },
        global:          { readType: 'NodeGlobal' },
        globalThis:      { readType: 'NodeGlobal' },
        crypto:          { readType: 'Crypto' },
        URL:             { readType: 'GlobalURLCtor' },
        URLSearchParams: { readType: 'GlobalURLSearchParamsCtor' },
        TextEncoder:     { readType: 'GlobalTextEncoderCtor' },
        TextDecoder:     { readType: 'GlobalTextDecoderCtor' },
        fetch:           { readType: 'GlobalFetch' },
        Response:        { readType: 'GlobalResponseCtor' },
        Request:         { readType: 'GlobalRequestCtor' },
        Headers:         { readType: 'GlobalHeadersCtor' },
      },
      methods: {
        eval:               { args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }] },
        setTimeout:         { args: [{ sink: 'code', severity: 'critical', onlyIfNotFunction: true, exploit: 'js-expression' }, {}], callbackArgs: [0], callbackExtraArgsFrom: 2 },
        setInterval:        { args: [{ sink: 'code', severity: 'critical', onlyIfNotFunction: true, exploit: 'js-expression' }, {}], callbackArgs: [0], callbackExtraArgsFrom: 2 },
        setImmediate:       { args: [{}], callbackArgs: [0], callbackExtraArgsFrom: 1 },
        clearTimeout:       {},
        clearInterval:      {},
        clearImmediate:     {},
        queueMicrotask:     { args: [{}], callbackArgs: [0] },
        fetch:              { args: [{ sink: 'url', severity: 'high' }], returnType: 'Promise', innerType: 'Response', effect: { kind: 'network-request', urlArg: 0 } },
        atob:               { returnType: 'String', preservesLabelsFromArg: 0 },
        btoa:               { returnType: 'String', sanitizer: true, sanitizes: ['@base64'] },
        encodeURIComponent: { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURIComponent'] },
        decodeURIComponent: { returnType: 'String', preservesLabelsFromArg: 0 },
        encodeURI:          { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURI'] },
        decodeURI:          { returnType: 'String', preservesLabelsFromArg: 0 },
        escape:             { returnType: 'String', sanitizer: true, sanitizes: ['@escape'] },
        parseInt:           { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        parseFloat:         { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        isNaN:              { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        isFinite:           { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        structuredClone:    { preservesLabelsFromArg: 0 },
      },
    },

    // --- Global callables / constructors ---
    GlobalEval: {
      call: { args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }] },
    },
    GlobalFunctionCtor: {
      call:      { restSink: { sink: 'code', severity: 'critical', exploit: 'js-expression' }, returnType: 'Function' },
      construct: { restSink: { sink: 'code', severity: 'critical', exploit: 'js-expression' }, returnType: 'Function' },
    },
    GlobalSetTimeout: {
      call: { args: [{ sink: 'code', severity: 'critical', onlyIfNotFunction: true, exploit: 'js-expression' }, {}], callbackArgs: [0], callbackExtraArgsFrom: 2 },
    },
    GlobalSetInterval: {
      call: { args: [{ sink: 'code', severity: 'critical', onlyIfNotFunction: true, exploit: 'js-expression' }, {}], callbackArgs: [0], callbackExtraArgsFrom: 2 },
    },
    GlobalSetImmediate: {
      call: { args: [{}], callbackArgs: [0], callbackExtraArgsFrom: 1 },
    },
    GlobalQueueMicrotask: {
      call: { args: [{}], callbackArgs: [0] },
    },
    GlobalFetch: {
      call: {
        args: [{ sink: 'url', severity: 'high' }],
        returnType: 'Promise',
        innerType: 'Response',
        effect: { kind: 'network-request', urlArg: 0 },
      },
    },
    GlobalImport: {
      call: {
        args: [{ sink: 'code', severity: 'critical', exploit: 'path-traversal' }],
        returnType: 'Promise',
      },
    },
    GlobalURLCtor: {
      construct: { returnType: 'URL', preservesLabelsFromArg: 0 },
      methods: {
        canParse: { returnType: 'Boolean' },
        parse:    { returnType: 'URL', nullable: true, preservesLabelsFromArg: 0 },
      },
    },
    GlobalURLSearchParamsCtor: {
      construct: { returnType: 'URLSearchParams', preservesLabelsFromArg: 0 },
    },
    GlobalTextEncoderCtor: {
      construct: { returnType: 'TextEncoder' },
    },
    GlobalTextDecoderCtor: {
      construct: { returnType: 'TextDecoder' },
    },
    GlobalRequestCtor: {
      construct: { args: [{ sink: 'url', severity: 'high' }], returnType: 'Request', effect: { kind: 'network-request', urlArg: 0 } },
    },
    GlobalResponseCtor: {
      construct: { returnType: 'Response' },
    },
    GlobalHeadersCtor: {
      construct: { returnType: 'Headers' },
    },
    GlobalAbortControllerCtor: {
      construct: { returnType: 'Object' },
    },
    GlobalAbortSignalCtor: {
      methods: {
        abort:   { returnType: 'Object' },
        timeout: { returnType: 'Object' },
      },
    },
    GlobalAtob: {
      call: { returnType: 'String', preservesLabelsFromArg: 0 },
    },
    GlobalBtoa: {
      call: { returnType: 'String', sanitizer: true, sanitizes: ['@base64'] },
    },
    GlobalDecodeURIComponent: {
      call: { returnType: 'String', preservesLabelsFromArg: 0 },
    },
    GlobalDecodeURI: {
      call: { returnType: 'String', preservesLabelsFromArg: 0 },
    },
    GlobalEncodeURIComponent: {
      call: { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURIComponent'] },
    },
    GlobalEncodeURI: {
      call: { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURI'] },
    },
    GlobalEscape: {
      call: { returnType: 'String', sanitizer: true, sanitizes: ['@escape'] },
    },
    GlobalParseInt: {
      call: { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
    },
    GlobalParseFloat: {
      call: { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
    },
    GlobalIsNaN: {
      call: { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
    },
    GlobalIsFinite: {
      call: { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
    },
    GlobalStructuredClone: {
      call: { preservesLabelsFromArg: 0 },
    },
    GlobalNoop: {
      call: {},
    },

    // --- Node.js built-in module types (resolved via `modules` table) ---
    NodeChildProcess: {
      methods: {
        exec:         { args: [{ sink: 'command', severity: 'critical', exploit: 'shell-command' }], callbackArgs: [1, 2], returnType: 'NodeEventEmitter' },
        execSync:     { args: [{ sink: 'command', severity: 'critical', exploit: 'shell-command' }], returnType: 'NodeBuffer' },
        execFile:     { args: [{ sink: 'command', severity: 'critical', exploit: 'shell-command' }], callbackArgs: [2, 3], returnType: 'NodeEventEmitter' },
        execFileSync: { args: [{ sink: 'command', severity: 'critical', exploit: 'shell-command' }], returnType: 'NodeBuffer' },
        spawn:        { args: [{ sink: 'command', severity: 'critical', exploit: 'shell-command' }], returnType: 'NodeEventEmitter' },
        spawnSync:    { args: [{ sink: 'command', severity: 'critical', exploit: 'shell-command' }], returnType: 'Object' },
        fork:         { args: [{ sink: 'path',    severity: 'critical', exploit: 'path-traversal' }], returnType: 'NodeEventEmitter' },
      },
    },
    NodeFsPromises: {
      methods: {
        readFile:   { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise', innerType: 'NodeBuffer' },
        writeFile:  { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise' },
        appendFile: { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise' },
        unlink:     { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise' },
        rm:         { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise' },
        rmdir:      { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise' },
        mkdir:      { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise' },
        readdir:    { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise', innerType: 'Array' },
        stat:       { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise', innerType: 'Object' },
        lstat:      { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise', innerType: 'Object' },
        open:       { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise', innerType: 'Object' },
        access:     { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise' },
        realpath:   { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise', innerType: 'String' },
        rename:     { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }, { sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise' },
        copyFile:   { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }, { sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Promise' },
      },
    },
    NodeFs: {
      props: {
        promises:  { readType: 'NodeFsPromises' },
        constants: { readType: 'Object' },
      },
      methods: {
        readFile:          { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1, 2] },
        readFileSync:      { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'NodeBuffer' },
        writeFile:         { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [2, 3] },
        writeFileSync:     { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        appendFile:        { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [2, 3] },
        appendFileSync:    { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        unlink:            { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1] },
        unlinkSync:        { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        rm:                { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1, 2] },
        rmSync:            { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        rmdir:             { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1, 2] },
        rmdirSync:         { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        mkdir:             { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1, 2] },
        mkdirSync:         { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        readdir:           { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1, 2] },
        readdirSync:       { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Array' },
        stat:              { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1, 2] },
        statSync:          { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Object' },
        lstat:             { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1, 2] },
        lstatSync:         { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Object' },
        open:              { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [2, 3] },
        openSync:          { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Number' },
        createReadStream:  { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'NodeReadableStream' },
        createWriteStream: { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'NodeWritableStream' },
        rename:            { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }, { sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [2] },
        renameSync:        { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }, { sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        copyFile:          { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }, { sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [2, 3] },
        copyFileSync:      { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }, { sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        existsSync:        { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'Boolean' },
        realpath:          { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1, 2] },
        realpathSync:      { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], returnType: 'String' },
        access:            { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }], callbackArgs: [1, 2] },
        accessSync:        { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
      },
    },
    NodeVmScriptCtor: {
      construct: { args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }], returnType: 'NodeVmScript' },
    },
    NodeVmScript: {
      methods: {
        runInThisContext: {},
        runInNewContext:  {},
        runInContext:     {},
      },
    },
    NodeVm: {
      props: {
        Script: { readType: 'NodeVmScriptCtor' },
      },
      methods: {
        runInThisContext: { args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }] },
        runInNewContext:  { args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }] },
        runInContext:     { args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }] },
        compileFunction:  { args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }], returnType: 'Function' },
        createContext:    { returnType: 'Object' },
        isContext:        { returnType: 'Boolean' },
      },
    },
    NodeIncomingMessage: {
      extends: 'NodeReadableStream',
      sourceScope: 'call',
      props: {
        url:         { source: 'network', readType: 'String', delivery: 'http-url'    },
        headers:     { source: 'network', readType: 'Object', delivery: 'http-header' },
        rawHeaders:  { source: 'network', readType: 'Array',  delivery: 'http-header' },
        method:      { source: 'network', readType: 'String', delivery: 'http-method' },
        httpVersion: { readType: 'String' },
      },
    },
    NodeServerResponse: {
      extends: 'NodeWritableStream',
      props: {
        statusCode:    { readType: 'Number' },
        statusMessage: { readType: 'String' },
        headersSent:   { readType: 'Boolean' },
      },
      methods: {
        write:        { args: [{ sink: 'html', severity: 'high', exploit: 'html-document-write' }], returnType: 'Boolean' },
        end:          { args: [{ sink: 'html', severity: 'high', exploit: 'html-document-write' }], returnType: 'NodeServerResponse' },
        setHeader:    {},
        getHeader:    { returnType: 'String', nullable: true },
        removeHeader: {},
        writeHead:    { returnType: 'NodeServerResponse' },
      },
    },
    NodeHttpServer: {
      extends: 'NodeEventEmitter',
      methods: {
        listen: { callbackArgs: [1, 2, 3], returnType: 'NodeHttpServer' },
        close:  { callbackArgs: [0], returnType: 'NodeHttpServer' },
      },
    },
    NodeHttp: {
      methods: {
        createServer: {
          callbackArgs: [0, 1],
          callbackParamTypes: ['NodeIncomingMessage', 'NodeServerResponse'],
          returnType: 'NodeHttpServer',
        },
        request: {
          args: [{ sink: 'url', severity: 'high' }],
          callbackArgs: [1, 2],
          callbackParamTypes: ['NodeIncomingMessage'],
          returnType: 'NodeWritableStream',
          effect: { kind: 'network-request', urlArg: 0 },
        },
        get: {
          args: [{ sink: 'url', severity: 'high' }],
          callbackArgs: [1, 2],
          callbackParamTypes: ['NodeIncomingMessage'],
          returnType: 'NodeWritableStream',
          effect: { kind: 'network-request', urlArg: 0 },
        },
      },
    },
    NodePath: {
      props: {
        sep:       { readType: 'String' },
        delimiter: { readType: 'String' },
        posix:     { readType: 'NodePath' },
        win32:     { readType: 'NodePath' },
      },
      methods: {
        join:       { returnType: 'String', preservesLabelsFromArgs: true },
        resolve:    { returnType: 'String', preservesLabelsFromArgs: true },
        normalize:  { returnType: 'String', preservesLabelsFromArg: 0 },
        dirname:    { returnType: 'String', preservesLabelsFromArg: 0 },
        basename:   { returnType: 'String', preservesLabelsFromArg: 0 },
        extname:    { returnType: 'String', preservesLabelsFromArg: 0 },
        relative:   { returnType: 'String', preservesLabelsFromArgs: true },
        format:     { returnType: 'String', preservesLabelsFromArg: 0 },
        parse:      { returnType: 'Object', preservesLabelsFromArg: 0 },
        isAbsolute: { returnType: 'Boolean' },
      },
    },
    NodeUrl: {
      props: {
        URL:             { readType: 'GlobalURLCtor' },
        URLSearchParams: { readType: 'GlobalURLSearchParamsCtor' },
      },
      methods: {
        parse:         { returnType: 'URL',    preservesLabelsFromArg: 0 },
        format:        { returnType: 'String', preservesLabelsFromArg: 0 },
        resolve:       { returnType: 'String', preservesLabelsFromArgs: true },
        fileURLToPath: { returnType: 'String', preservesLabelsFromArg: 0 },
        pathToFileURL: { returnType: 'URL',    preservesLabelsFromArg: 0 },
      },
    },
    NodeOs: {
      props: {
        EOL: { readType: 'String' },
      },
      methods: {
        tmpdir:   { returnType: 'String' },
        homedir:  { returnType: 'String' },
        platform: { returnType: 'String' },
        arch:     { returnType: 'String' },
        hostname: { returnType: 'String' },
        release:  { returnType: 'String' },
        type:     { returnType: 'String' },
        cpus:     { returnType: 'Array' },
        freemem:  { returnType: 'Number' },
        totalmem: { returnType: 'Number' },
      },
    },
    NodeCryptoHash: {
      methods: {
        update: { returnType: 'NodeCryptoHash' },
        digest: { returnType: 'String' },
      },
    },
    NodeCrypto: {
      props: {
        webcrypto: { readType: 'Crypto' },
      },
      methods: {
        createHash:      { returnType: 'NodeCryptoHash' },
        createHmac:      { returnType: 'NodeCryptoHash' },
        randomBytes:     { returnType: 'NodeBuffer' },
        randomUUID:      { returnType: 'String' },
        randomInt:       { returnType: 'Number' },
        timingSafeEqual: { returnType: 'Boolean' },
      },
    },
    NodeEventsModule: {
      props: {
        EventEmitter: { readType: 'NodeEventEmitterCtor' },
      },
      methods: {
        once: { returnType: 'Promise' },
      },
    },
    NodeEventEmitterCtor: {
      construct: { returnType: 'NodeEventEmitter' },
    },
    NodeQueryString: {
      methods: {
        parse:     { returnType: 'Object', preservesLabelsFromArg: 0 },
        decode:    { returnType: 'Object', preservesLabelsFromArg: 0 },
        stringify: { returnType: 'String', preservesLabelsFromArg: 0 },
        encode:    { returnType: 'String', preservesLabelsFromArg: 0 },
        escape:    { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURIComponent'] },
        unescape:  { returnType: 'String', preservesLabelsFromArg: 0 },
      },
    },
    NodeUtil: {
      methods: {
        format:     { returnType: 'String', preservesLabelsFromArgs: true },
        inspect:    { returnType: 'String', preservesLabelsFromArg: 0 },
        promisify:  { returnType: 'Function' },
        deprecate:  { returnType: 'Function' },
      },
    },
    NodeStream: {
      props: {
        Readable: { readType: 'NodeReadableStream' },
        Writable: { readType: 'NodeWritableStream' },
      },
      methods: {
        pipeline: { callbackArgs: [2, 3] },
        finished: { callbackArgs: [1, 2] },
      },
    },
    NodeBufferModule: {
      props: {
        Buffer: { readType: 'GlobalBufferCtor' },
      },
    },
  },

  roots: {
    process:         'NodeProcess',
    Buffer:          'GlobalBufferCtor',
    console:         'Console',
    global:          'NodeGlobal',
    globalThis:      'NodeGlobal',
    eval:            'GlobalEval',
    Function:        'GlobalFunctionCtor',
    setTimeout:      'GlobalSetTimeout',
    setInterval:     'GlobalSetInterval',
    setImmediate:    'GlobalSetImmediate',
    clearTimeout:    'GlobalNoop',
    clearInterval:   'GlobalNoop',
    clearImmediate:  'GlobalNoop',
    queueMicrotask:  'GlobalQueueMicrotask',
    fetch:           'GlobalFetch',
    import:          'GlobalImport',
    URL:             'GlobalURLCtor',
    URLSearchParams: 'GlobalURLSearchParamsCtor',
    TextEncoder:     'GlobalTextEncoderCtor',
    TextDecoder:     'GlobalTextDecoderCtor',
    Request:         'GlobalRequestCtor',
    Response:        'GlobalResponseCtor',
    Headers:         'GlobalHeadersCtor',
    AbortController: 'GlobalAbortControllerCtor',
    AbortSignal:     'GlobalAbortSignalCtor',
    crypto:          'Crypto',
    atob:            'GlobalAtob',
    btoa:            'GlobalBtoa',
    encodeURIComponent: 'GlobalEncodeURIComponent',
    decodeURIComponent: 'GlobalDecodeURIComponent',
    encodeURI:       'GlobalEncodeURI',
    decodeURI:       'GlobalDecodeURI',
    escape:          'GlobalEscape',
    parseInt:        'GlobalParseInt',
    parseFloat:      'GlobalParseFloat',
    isNaN:           'GlobalIsNaN',
    isFinite:        'GlobalIsFinite',
    structuredClone: 'GlobalStructuredClone',
  },

  // Built-in Node.js module specifier → TypeDB type name mapping.
  // Supports both bare specifiers (`fs`) and `node:`-prefixed specifiers (`node:fs`).
  modules: {
    'fs':                  'NodeFs',
    'node:fs':             'NodeFs',
    'fs/promises':         'NodeFsPromises',
    'node:fs/promises':    'NodeFsPromises',
    'child_process':       'NodeChildProcess',
    'node:child_process':  'NodeChildProcess',
    'vm':                  'NodeVm',
    'node:vm':             'NodeVm',
    'http':                'NodeHttp',
    'node:http':           'NodeHttp',
    'https':               'NodeHttp',
    'node:https':          'NodeHttp',
    'path':                'NodePath',
    'node:path':           'NodePath',
    'path/posix':          'NodePath',
    'node:path/posix':     'NodePath',
    'path/win32':          'NodePath',
    'node:path/win32':     'NodePath',
    'url':                 'NodeUrl',
    'node:url':            'NodeUrl',
    'os':                  'NodeOs',
    'node:os':             'NodeOs',
    'crypto':              'NodeCrypto',
    'node:crypto':         'NodeCrypto',
    'events':              'NodeEventsModule',
    'node:events':         'NodeEventsModule',
    'querystring':         'NodeQueryString',
    'node:querystring':    'NodeQueryString',
    'util':                'NodeUtil',
    'node:util':           'NodeUtil',
    'stream':              'NodeStream',
    'node:stream':         'NodeStream',
    'buffer':              'NodeBufferModule',
    'node:buffer':         'NodeBufferModule',
  },

  tagMap: {},
  eventMap: {
    data:    'NodeBuffer',
    request: 'NodeIncomingMessage',
    error:   'Error',
  },
  attrSinks: {},

  exploits: {
    'shell-command': {
      attempts: [
        { name: 'shell-semicolon', trigger: 'contains', payload: '; id' },
        { name: 'shell-subshell',  trigger: 'contains', payload: '$(id)' },
        { name: 'shell-backtick',  trigger: 'contains', payload: '`id`' },
      ],
    },
    'path-traversal': {
      attempts: [
        { name: 'dotdot-passwd', trigger: 'contains', payload: '../../etc/passwd' },
        { name: 'dotdot-rel',    trigger: 'contains', payload: '../secret' },
      ],
    },
    'js-expression': {
      attempts: [
        { name: 'code-exec', trigger: 'contains', payload: 'process.exit(1)' },
      ],
    },
    'html-document-write': {
      attempts: [
        { name: 'script-tag',  trigger: 'contains', payload: '<script>alert(1)</script>' },
        { name: 'img-onerror', trigger: 'contains', payload: '<img src=x onerror=alert(1)>' },
      ],
    },
    'url-javascript-scheme': {
      attempts: [
        { name: 'ssrf-internal', trigger: 'equals', payload: 'http://169.254.169.254/latest/meta-data/' },
      ],
    },
  },
};

require('./typedb-es-builtins.js').install(NODE_TYPE_DB);
require('./typedb.js').deepFreezeTypeDB(NODE_TYPE_DB);

module.exports = NODE_TYPE_DB;

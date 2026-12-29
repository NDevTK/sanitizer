// node-typedb.js — declarative TypeDB for the opt-in Node.js platform
// (`analyze(input, { platform: 'node' })`).
//
// Composes on top of the shared ECMAScript core & cross-platform Web globals
// (`src/es-typedb.js`) via `extendTypeDB()` so Node and browser share a single
// source of truth for ECMAScript semantics with zero duplication or drift.
//
// Built-in Node modules (`fs`, `node:fs`, `child_process`, `node:child_process`,
// `http`, `vm`, `path`, `url`, `os`, `crypto`, `events`, `querystring`, `util`,
// `stream`, `buffer`) are declared under `modules` and resolved generically by
// CommonJS `require()` and ES `import` lookups. Callers can extend or replace
// any entry with `extendTypeDB(nodeTypeDB, patch)`.

'use strict';

const { extendTypeDB } = require('./typedb.js');
const { ES_CORE_TYPEDB, SHARED_WEB_TYPEDB, ES_GLOBAL_PROPS } = require('./es-typedb.js');
const DEFAULT_TYPE_DB = require('./default-typedb.js');

// Build sink-only HTML/SVG element property descriptors from `DEFAULT_TYPE_DB`
// so Node.js SSR HTML sinks (`res.end`, `res.write`) run the exact same HTML5
// attribute-context automaton (`<a href>`, `<script src>`, `<iframe srcdoc>`,
// `style`, `on*`) without exposing any browser DOM globals in `NODE_TYPE_DB.roots`.
const NODE_HTML_SINK_TYPES = Object.create(null);
if (DEFAULT_TYPE_DB && DEFAULT_TYPE_DB.tagMap && DEFAULT_TYPE_DB.types) {
  for (const tag in DEFAULT_TYPE_DB.tagMap) {
    if (!Object.prototype.hasOwnProperty.call(DEFAULT_TYPE_DB.tagMap, tag)) continue;
    const typeName = DEFAULT_TYPE_DB.tagMap[tag];
    if (!typeName || NODE_HTML_SINK_TYPES[typeName]) continue;
    const props = Object.create(null);
    const seen = new Set();
    let cur = typeName;
    while (cur && !seen.has(cur)) {
      seen.add(cur);
      const td = DEFAULT_TYPE_DB.types[cur];
      if (!td) break;
      if (td.props) {
        for (const p in td.props) {
          if (!Object.prototype.hasOwnProperty.call(td.props, p)) continue;
          if (Object.prototype.hasOwnProperty.call(props, p)) continue;
          const desc = td.props[p];
          if (desc && desc.sink) {
            props[p] = desc.exploit ? { sink: desc.sink, exploit: desc.exploit } : { sink: desc.sink };
          }
        }
      }
      cur = td.extends || null;
    }
    NODE_HTML_SINK_TYPES[typeName] = { props };
  }
}

const NODE_FUNCTION_CTOR_DESC = {
  args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }],
  restSink: { sink: 'code', severity: 'critical', exploit: 'js-expression' },
  effect: { kind: 'code-eval', form: 'function-ctor' },
  returnType: 'Function',
};

const NODE_PATCH = {
  types: {
    // --- Node EventEmitter & stream primitives ---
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
      props: {
        isTTY: { readType: 'Boolean', nullable: true },
      },
      eventTypes: {
        data:  'NodeBuffer',
        error: 'Error',
        '*':   'Event',
      },
      eventSources: {
        data: { preservesLabelsFromReceiver: true },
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
      props: {
        isTTY: { readType: 'Boolean', nullable: true },
      },
      methods: {
        write:   { returnType: 'Boolean' },
        end:     { returnType: 'NodeWritableStream' },
        destroy: { returnType: 'NodeWritableStream' },
      },
    },

    // --- Platform-specific Web API semantics on Node ---
    // Unlike browser `URL` (whose properties default to `source: 'url'`),
    // Node `new URL('https://const.example')` is not inherently attacker-controlled
    // and instead propagates labels from its constructor argument / receiver.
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
      props: {
        size: { readType: 'Number' },
      },
      methods: {
        get:      { returnType: 'String', nullable: true, preservesLabelsFromReceiver: true },
        getAll:   { returnType: 'Array',  preservesLabelsFromReceiver: true },
        has:      { returnType: 'Boolean' },
        set:      {},
        append:   {},
        delete:   {},
        sort:     {},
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
    Crypto: {
      methods: {
        randomUUID:      { returnType: 'String' },
        getRandomValues: { returnType: 'Uint8Array' },
      },
    },

    // --- Node.js Buffer & Process globals ---
    NodeBuffer: {
      extends: 'Uint8Array',
      props: {
        length:     { readType: 'Number' },
        byteLength: { readType: 'Number' },
      },
      methods: {
        toString:        { returnType: 'String',     preservesLabelsFromReceiver: true },
        slice:           { returnType: 'NodeBuffer', preservesLabelsFromReceiver: true },
        subarray:        { returnType: 'NodeBuffer', preservesLabelsFromReceiver: true },
        toJSON:          { returnType: 'Object',     preservesLabelsFromReceiver: true },
        equals:          { returnType: 'Boolean' },
        compare:         { returnType: 'Number' },
        indexOf:         { returnType: 'Number' },
        lastIndexOf:     { returnType: 'Number' },
        includes:        { returnType: 'Boolean' },
        fill:            { returnType: 'NodeBuffer', preservesLabelsFromReceiver: true, preservesLabelsFromArg: 0 },
        swap16:          { returnType: 'NodeBuffer' },
        swap32:          { returnType: 'NodeBuffer' },
        swap64:          { returnType: 'NodeBuffer' },
        write:           { returnType: 'Number' },
        copy:            { returnType: 'Number' },
        readInt8:        { returnType: 'Number' },
        readUInt8:       { returnType: 'Number' },
        readInt16LE:     { returnType: 'Number' },
        readInt16BE:     { returnType: 'Number' },
        readUInt16LE:    { returnType: 'Number' },
        readUInt16BE:    { returnType: 'Number' },
        readInt32LE:     { returnType: 'Number' },
        readInt32BE:     { returnType: 'Number' },
        readUInt32LE:    { returnType: 'Number' },
        readUInt32BE:    { returnType: 'Number' },
        readFloatLE:     { returnType: 'Number' },
        readFloatBE:     { returnType: 'Number' },
        readDoubleLE:    { returnType: 'Number' },
        readDoubleBE:    { returnType: 'Number' },
        readBigInt64LE:  { returnType: 'BigInt' },
        readBigInt64BE:  { returnType: 'BigInt' },
        readBigUInt64LE: { returnType: 'BigInt' },
        readBigUInt64BE: { returnType: 'BigInt' },
        writeInt8:       { returnType: 'Number' },
        writeUInt8:      { returnType: 'Number' },
        writeInt16LE:    { returnType: 'Number' },
        writeInt16BE:    { returnType: 'Number' },
        writeUInt16LE:   { returnType: 'Number' },
        writeUInt16BE:   { returnType: 'Number' },
        writeInt32LE:    { returnType: 'Number' },
        writeInt32BE:    { returnType: 'Number' },
        writeUInt32LE:   { returnType: 'Number' },
        writeUInt32BE:   { returnType: 'Number' },
        writeFloatLE:    { returnType: 'Number' },
        writeFloatBE:    { returnType: 'Number' },
        writeDoubleLE:   { returnType: 'Number' },
        writeDoubleBE:   { returnType: 'Number' },
        writeBigInt64LE: { returnType: 'Number' },
        writeBigInt64BE: { returnType: 'Number' },
        writeBigUInt64LE:{ returnType: 'Number' },
        writeBigUInt64BE:{ returnType: 'Number' },
      },
    },
    GlobalBufferCtor: {
      builtinName: 'Buffer',
      construct: { returnType: 'NodeBuffer', preservesLabelsFromArg: 0 },
      props: {
        poolSize: { readType: 'Number' },
      },
      methods: {
        from:            { returnType: 'NodeBuffer', preservesLabelsFromArg: 0 },
        alloc:           { returnType: 'NodeBuffer', preservesLabelsFromArg: 1 },
        allocUnsafe:     { returnType: 'NodeBuffer' },
        allocUnsafeSlow: { returnType: 'NodeBuffer' },
        concat:          { returnType: 'NodeBuffer', preservesLabelsFromArgs: true },
        isBuffer:        { returnType: 'Boolean' },
        isEncoding:      { returnType: 'Boolean' },
        byteLength:      { returnType: 'Number' },
        compare:         { returnType: 'Number' },
      },
    },
    NodeProcess: {
      extends: 'NodeEventEmitter',
      props: {
        argv:                        { source: 'argv',  readType: 'Array',  innerType: 'String', delivery: 'node-argv'  },
        argv0:                       { source: 'argv',  readType: 'String',                      delivery: 'node-argv'  },
        env:                         { source: 'env',   readType: 'Object', innerType: 'String', delivery: 'node-env'   },
        stdin:                       { source: 'stdin', readType: 'NodeReadableStream',          delivery: 'node-stdin' },
        stdout:                      { readType: 'NodeWritableStream' },
        stderr:                      { readType: 'NodeWritableStream' },
        platform:                    { readType: 'String' },
        arch:                        { readType: 'String' },
        version:                     { readType: 'String' },
        versions:                    { readType: 'Object' },
        execPath:                    { readType: 'String' },
        execArgv:                    { readType: 'Array', innerType: 'String' },
        title:                       { readType: 'String' },
        release:                     { readType: 'Object' },
        config:                      { readType: 'Object' },
        features:                    { readType: 'Object' },
        debugPort:                   { readType: 'Number' },
        allowedNodeEnvironmentFlags: { readType: 'Set' },
        connected:                   { readType: 'Boolean' },
        noDeprecation:               { readType: 'Boolean' },
        throwDeprecation:            { readType: 'Boolean' },
        traceDeprecation:            { readType: 'Boolean' },
        mainModule:                  { readType: 'Object', nullable: true },
        report:                      { readType: 'Object' },
        pid:                         { readType: 'Number' },
        ppid:                        { readType: 'Number' },
        exitCode:                    { readType: 'Number' },
      },
      methods: {
        cwd:                    { returnType: 'String' },
        chdir:                  { args: [{ sink: 'path', severity: 'high', exploit: 'path-traversal' }] },
        exit:                   {},
        reallyExit:             {},
        abort:                  {},
        nextTick:               { args: [{}], callbackArgs: [0] },
        hrtime:                 { returnType: 'Array' },
        memoryUsage:            { returnType: 'Object' },
        cpuUsage:               { returnType: 'Object' },
        resourceUsage:          { returnType: 'Object' },
        uptime:                 { returnType: 'Number' },
        umask:                  { returnType: 'Number' },
        binding:                { returnType: 'Object' },
        emitWarning:            {},
        getuid:                 { returnType: 'Number' },
        geteuid:                { returnType: 'Number' },
        getgid:                 { returnType: 'Number' },
        getegid:                { returnType: 'Number' },
        getgroups:              { returnType: 'Array' },
        send:                   { returnType: 'Boolean' },
        disconnect:             {},
        getActiveResourcesInfo: { returnType: 'Array' },
        kill:                   {},
      },
    },
    NodeGlobal: {
      props: Object.assign({}, ES_GLOBAL_PROPS, {
        Function:        { readType: 'GlobalFunctionCtor' },
        process:         { readType: 'NodeProcess' },
        Buffer:          { readType: 'GlobalBufferCtor' },
        global:          { readType: 'NodeGlobal' },
        globalThis:      { readType: 'NodeGlobal' },
        crypto:          { readType: 'Crypto' },
        URL:             { readType: 'GlobalURLCtor' },
        URLSearchParams: { readType: 'GlobalURLSearchParamsCtor' },
        fetch:           { readType: 'GlobalFetch' },
        Response:        { readType: 'GlobalResponseCtor' },
        Request:         { readType: 'GlobalRequestCtor' },
        Headers:         { readType: 'GlobalHeadersCtor' },
      }),
      methods: {
        eval:               { args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }], effect: { kind: 'code-eval', form: 'eval', codeArg: 0 } },
        setTimeout:         { args: [{ sink: 'code', severity: 'critical', onlyIfNotFunction: true, exploit: 'js-expression' }, {}], callbackArgs: [0], callbackExtraArgsFrom: 2, effect: { kind: 'code-eval', form: 'timer', timerName: 'setTimeout', codeArg: 0 } },
        setInterval:        { args: [{ sink: 'code', severity: 'critical', onlyIfNotFunction: true, exploit: 'js-expression' }, {}], callbackArgs: [0], callbackExtraArgsFrom: 2, effect: { kind: 'code-eval', form: 'timer', timerName: 'setInterval', codeArg: 0 } },
        setImmediate:       { args: [{}], callbackArgs: [0], callbackExtraArgsFrom: 1 },
        clearTimeout:       {},
        clearInterval:      {},
        clearImmediate:     {},
        queueMicrotask:     { args: [{}], callbackArgs: [0] },
        fetch:              { args: [{ sink: 'url', severity: 'high' }], returnType: 'Promise', innerType: 'Response', effect: { kind: 'network-request', transport: 'fetch', urlArg: 0, initArg: 1 } },
        atob:               { returnType: 'String', preservesLabelsFromArg: 0 },
        btoa:               { returnType: 'String', sanitizer: true, sanitizes: ['@base64'] },
        encodeURIComponent: { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURIComponent'] },
        decodeURIComponent: { returnType: 'String', preservesLabelsFromArg: 0 },
        encodeURI:          { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURI'] },
        decodeURI:          { returnType: 'String', preservesLabelsFromArg: 0 },
        escape:             { returnType: 'String', sanitizer: true, sanitizes: ['@escape'] },
        unescape:           { returnType: 'String', preservesLabelsFromArg: 0 },
        parseInt:           { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        parseFloat:         { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        isNaN:              { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        isFinite:           { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        structuredClone:    { preservesLabelsFromArg: 0 },
      },
    },

    // --- Node-severity overrides & Node-specific global callables ---
    GlobalEval: {
      call: {
        args: [{ sink: 'code', severity: 'critical', exploit: 'js-expression' }],
        effect: { kind: 'code-eval', form: 'eval', codeArg: 0 },
      },
    },
    GlobalFunctionCtor: {
      construct: NODE_FUNCTION_CTOR_DESC,
      call:      NODE_FUNCTION_CTOR_DESC,
    },
    GlobalAsyncFunctionCtor: {
      construct: NODE_FUNCTION_CTOR_DESC,
      call:      NODE_FUNCTION_CTOR_DESC,
    },
    GlobalGeneratorFunctionCtor: {
      construct: NODE_FUNCTION_CTOR_DESC,
      call:      NODE_FUNCTION_CTOR_DESC,
    },
    GlobalAsyncGeneratorFunctionCtor: {
      construct: NODE_FUNCTION_CTOR_DESC,
      call:      NODE_FUNCTION_CTOR_DESC,
    },
    GlobalSetTimeout: {
      call: { args: [{ sink: 'code', severity: 'critical', onlyIfNotFunction: true, exploit: 'js-expression' }, {}], callbackArgs: [0], callbackExtraArgsFrom: 2, effect: { kind: 'code-eval', form: 'timer', timerName: 'setTimeout', codeArg: 0 } },
    },
    GlobalSetInterval: {
      call: { args: [{ sink: 'code', severity: 'critical', onlyIfNotFunction: true, exploit: 'js-expression' }, {}], callbackArgs: [0], callbackExtraArgsFrom: 2, effect: { kind: 'code-eval', form: 'timer', timerName: 'setInterval', codeArg: 0 } },
    },
    GlobalSetImmediate: {
      call: { args: [{}], callbackArgs: [0], callbackExtraArgsFrom: 1 },
    },
    GlobalFetch: {
      call: {
        args: [{ sink: 'url', severity: 'high' }],
        returnType: 'Promise',
        innerType: 'Response',
        effect: { kind: 'network-request', transport: 'fetch', urlArg: 0, initArg: 1 },
      },
    },
    GlobalImport: {
      call: {
        args: [{ sink: 'code', severity: 'critical', exploit: 'path-traversal' }],
        returnType: 'Promise',
      },
    },
    GlobalURLCtor: {
      builtinName: 'URL',
      construct: { returnType: 'URL', preservesLabelsFromArg: 0 },
      methods: {
        canParse: { returnType: 'Boolean' },
        parse:    { returnType: 'URL', nullable: true, preservesLabelsFromArg: 0 },
      },
    },
    GlobalURLSearchParamsCtor: {
      construct: { returnType: 'URLSearchParams', preservesLabelsFromArg: 0 },
    },
    GlobalRequestCtor: {
      construct: { args: [{ sink: 'url', severity: 'high' }], returnType: 'Request', effect: { kind: 'network-request', transport: 'Request', urlArg: 0, initArg: 1 } },
    },
    GlobalResponseCtor: {
      builtinName: 'Response',
      construct: { returnType: 'Response' },
    },
    GlobalHeadersCtor: {
      construct: { returnType: 'Headers' },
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
      eventSources: {
        data: { source: 'network', delivery: 'http-body' },
      },
      props: {
        url:         { source: 'network', readType: 'String', delivery: 'http-url'    },
        headers:     { source: 'network', readType: 'Object', delivery: 'http-header' },
        rawHeaders:  { source: 'network', readType: 'Array',  delivery: 'http-header' },
        method:      { source: 'network', readType: 'String', delivery: 'http-method' },
        httpVersion: { readType: 'String' },
      },
      methods: {
        read: { returnType: 'NodeBuffer', source: 'network', delivery: 'http-body' },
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
    NodeClientRequest: {
      extends: 'NodeWritableStream',
      methods: {
        write: {
          args: [{}],
          returnType: 'Boolean',
          effect: { kind: 'network-request', transport: 'NodeClientRequest', reqOp: 'write' },
        },
        end: {
          args: [{}],
          returnType: 'NodeClientRequest',
          effect: { kind: 'network-request', transport: 'NodeClientRequest', reqOp: 'end' },
        },
        setHeader: {
          args: [{}, {}],
          effect: { kind: 'network-request', transport: 'NodeClientRequest', reqOp: 'setHeader' },
        },
        abort:   {},
        destroy: {},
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
          args: [{ sink: 'url', severity: 'high', exploit: 'ssrf' }],
          callbackArgs: [1, 2],
          callbackParamTypes: ['NodeIncomingMessage'],
          returnType: 'NodeClientRequest',
          effect: { kind: 'network-request', transport: 'http.request', urlArg: 0, initArg: 1 },
        },
        get: {
          args: [{ sink: 'url', severity: 'high', exploit: 'ssrf' }],
          callbackArgs: [1, 2],
          callbackParamTypes: ['NodeIncomingMessage'],
          returnType: 'NodeClientRequest',
          effect: { kind: 'network-request', transport: 'http.get', urlArg: 0, initArg: 1 },
        },
      },
    },
    NodeHttps: {
      methods: {
        createServer: {
          callbackArgs: [0, 1],
          callbackParamTypes: ['NodeIncomingMessage', 'NodeServerResponse'],
          returnType: 'NodeHttpServer',
        },
        request: {
          args: [{ sink: 'url', severity: 'high', exploit: 'ssrf' }],
          callbackArgs: [1, 2],
          callbackParamTypes: ['NodeIncomingMessage'],
          returnType: 'NodeClientRequest',
          effect: { kind: 'network-request', transport: 'https.request', urlArg: 0, initArg: 1 },
        },
        get: {
          args: [{ sink: 'url', severity: 'high', exploit: 'ssrf' }],
          callbackArgs: [1, 2],
          callbackParamTypes: ['NodeIncomingMessage'],
          returnType: 'NodeClientRequest',
          effect: { kind: 'network-request', transport: 'https.get', urlArg: 0, initArg: 1 },
        },
      },
    },
    NodePath: {
      props: {
        sep:       { readType: 'String', concreteValue: '/' },
        delimiter: { readType: 'String', concreteValue: ':' },
        posix:     { readType: 'NodePath' },
        win32:     { readType: 'NodePathWin32' },
      },
      methods: {
        join:       { returnType: 'String', preservesLabelsFromArgs: true, facts: 'path-join' },
        resolve:    { returnType: 'String', preservesLabelsFromArgs: true, facts: 'path-join' },
        normalize:  { returnType: 'String', preservesLabelsFromArg: 0, facts: 'path-canon' },
        dirname:    { returnType: 'String', preservesLabelsFromArg: 0, facts: 'path-dirname' },
        basename:   { returnType: 'String', preservesLabelsFromArg: 0, facts: 'path-basename' },
        extname:    { returnType: 'String', preservesLabelsFromArg: 0 },
        relative:   { returnType: 'String', preservesLabelsFromArgs: true },
        format:     { returnType: 'String', preservesLabelsFromArg: 0 },
        parse:      { returnType: 'Object', preservesLabelsFromArg: 0 },
        isAbsolute: { returnType: 'Boolean' },
      },
    },
    NodePathWin32: {
      props: {
        sep:       { readType: 'String', concreteValue: '\\' },
        delimiter: { readType: 'String', concreteValue: ';' },
        posix:     { readType: 'NodePath' },
        win32:     { readType: 'NodePathWin32' },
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
      call:      {},
      construct: { returnType: 'NodeEventEmitter' },
      props: {
        EventEmitter: { readType: 'NodeEventEmitterCtor' },
        prototype:    { readType: 'NodeEventEmitter' },
      },
      methods: {
        once: { returnType: 'Promise' },
      },
    },
    NodeEventEmitterCtor: {
      call:      {},
      construct: { returnType: 'NodeEventEmitter' },
      props: {
        prototype: { readType: 'NodeEventEmitter' },
      },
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
    NodeUtilTypes: {
      builtinName: 'util.types',
      methods: {
        isAnyArrayBuffer:         { returnType: 'Boolean' },
        isArrayBuffer:            { returnType: 'Boolean' },
        isArrayBufferView:        { returnType: 'Boolean' },
        isArgumentsObject:        { returnType: 'Boolean' },
        isAsyncFunction:          { returnType: 'Boolean' },
        isBigInt64Array:          { returnType: 'Boolean' },
        isBigIntObject:           { returnType: 'Boolean' },
        isBigUint64Array:         { returnType: 'Boolean' },
        isBooleanObject:          { returnType: 'Boolean' },
        isBoxedPrimitive:         { returnType: 'Boolean' },
        isCryptoKey:              { returnType: 'Boolean' },
        isDataView:               { returnType: 'Boolean' },
        isDate:                   { returnType: 'Boolean' },
        isExternal:               { returnType: 'Boolean' },
        isFloat32Array:           { returnType: 'Boolean' },
        isFloat64Array:           { returnType: 'Boolean' },
        isGeneratorFunction:      { returnType: 'Boolean' },
        isGeneratorObject:        { returnType: 'Boolean' },
        isInt8Array:              { returnType: 'Boolean' },
        isInt16Array:             { returnType: 'Boolean' },
        isInt32Array:             { returnType: 'Boolean' },
        isKeyObject:              { returnType: 'Boolean' },
        isMap:                    { returnType: 'Boolean' },
        isMapIterator:            { returnType: 'Boolean' },
        isModuleNamespaceObject:  { returnType: 'Boolean' },
        isNativeError:            { returnType: 'Boolean' },
        isNumberObject:           { returnType: 'Boolean' },
        isPromise:                { returnType: 'Boolean' },
        isProxy:                  { returnType: 'Boolean' },
        isRegExp:                 { returnType: 'Boolean' },
        isSet:                    { returnType: 'Boolean' },
        isSetIterator:            { returnType: 'Boolean' },
        isSharedArrayBuffer:      { returnType: 'Boolean' },
        isStringObject:           { returnType: 'Boolean' },
        isSymbolObject:           { returnType: 'Boolean' },
        isTypedArray:             { returnType: 'Boolean' },
        isUint8Array:             { returnType: 'Boolean' },
        isUint8ClampedArray:      { returnType: 'Boolean' },
        isUint16Array:            { returnType: 'Boolean' },
        isUint32Array:            { returnType: 'Boolean' },
        isWeakMap:                { returnType: 'Boolean' },
        isWeakSet:                { returnType: 'Boolean' },
      },
    },
    NodeUtil: {
      builtinName: 'util',
      props: {
        types:       { readType: 'NodeUtilTypes' },
        TextDecoder: { readType: 'Function' },
        TextEncoder: { readType: 'Function' },
      },
      methods: {
        format:                   { returnType: 'String', preservesLabelsFromArgs: true },
        inspect:                  { returnType: 'String', preservesLabelsFromArg: 0 },
        promisify:                { returnType: 'Function' },
        callbackify:              { returnType: 'Function' },
        deprecate:                { returnType: 'Function' },
        inherits:                 {},
        isDeepStrictEqual:        { returnType: 'Boolean' },
        stripVTControlCharacters: { returnType: 'String', preservesLabelsFromArg: 0 },
        parseArgs:                { returnType: 'Object' },
        getSystemErrorName:       { returnType: 'String' },
      },
    },
    NodeStream: {
      call:      {},
      construct: { returnType: 'NodeEventEmitter' },
      props: {
        Stream:      { readType: 'NodeStream' },
        Readable:    { readType: 'NodeReadableStream' },
        Writable:    { readType: 'NodeWritableStream' },
        Duplex:      { readType: 'NodeStream' },
        Transform:   { readType: 'NodeStream' },
        PassThrough: { readType: 'NodeStream' },
        prototype:   { readType: 'NodeEventEmitter' },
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
    global:          'NodeGlobal',
    globalThis:      'NodeGlobal',
    setTimeout:      'GlobalSetTimeout',
    setInterval:     'GlobalSetInterval',
    setImmediate:    'GlobalSetImmediate',
    clearTimeout:    'GlobalNoop',
    clearInterval:   'GlobalNoop',
    clearImmediate:  'GlobalNoop',
    fetch:           'GlobalFetch',
    import:          'GlobalImport',
    URL:             'GlobalURLCtor',
    URLSearchParams: 'GlobalURLSearchParamsCtor',
    Request:         'GlobalRequestCtor',
    Response:        'GlobalResponseCtor',
    Headers:         'GlobalHeadersCtor',
    crypto:          'Crypto',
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
    'https':               'NodeHttps',
    'node:https':          'NodeHttps',
    'path':                'NodePath',
    'node:path':           'NodePath',
    'path/posix':          'NodePath',
    'node:path/posix':     'NodePath',
    'path/win32':          'NodePathWin32',
    'node:path/win32':     'NodePathWin32',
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

  tagMap: (DEFAULT_TYPE_DB && DEFAULT_TYPE_DB.tagMap) ? DEFAULT_TYPE_DB.tagMap : {},
  eventMap: {
    data:    'NodeBuffer',
    request: 'NodeIncomingMessage',
    error:   'Error',
  },
  attrSinks: (DEFAULT_TYPE_DB && DEFAULT_TYPE_DB.attrSinks) ? DEFAULT_TYPE_DB.attrSinks : {},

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
    'ssrf': {
      attempts: [
        { name: 'ssrf-metadata', trigger: 'equals', payload: 'http://169.254.169.254/latest/meta-data/' },
        { name: 'ssrf-loopback', trigger: 'equals', payload: 'http://127.0.0.1/' },
      ],
    },
  },
};

const NODE_TYPE_DB = extendTypeDB(
  extendTypeDB(
    extendTypeDB(ES_CORE_TYPEDB, SHARED_WEB_TYPEDB),
    { types: NODE_HTML_SINK_TYPES }
  ),
  NODE_PATCH
);

module.exports = NODE_TYPE_DB;

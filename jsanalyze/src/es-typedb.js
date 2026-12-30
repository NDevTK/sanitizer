// es-typedb.js — shared ECMAScript core & WHATWG/WinterCG cross-platform TypeDB.
//
// Single source of truth for all standard ECMAScript built-in prototypes,
// constructors, namespaces, global functions, and cross-platform Web APIs
// shared by both `src/default-typedb.js` (browser) and `src/node-typedb.js`
// (opt-in Node.js). Platform-specific DBs compose on top of this module via
// `extendTypeDB()` so browser and Node never drift on core language semantics.
//
// Pure data with zero module dependencies (strict leaf).

'use strict';

const strR  = { returnType: 'String',  preservesLabelsFromReceiver: true };
const numR  = { returnType: 'Number',  preservesLabelsFromReceiver: true };
const boolR = { returnType: 'Boolean', preservesLabelsFromReceiver: true };
const strRA = { returnType: 'String',  preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true };
const num   = { returnType: 'Number' };
const bool  = { returnType: 'Boolean' };
const str   = { returnType: 'String' };
const none  = {};

function each(names, desc) {
  const out = {};
  for (let i = 0; i < names.length; i++) out[names[i]] = desc;
  return out;
}

const TYPED_ARRAY_METHODS = Object.assign(
  each(['at', 'find', 'findLast', 'reduce', 'reduceRight', 'forEach', 'set'], { preservesLabelsFromReceiver: true }),
  each(['copyWithin', 'fill', 'filter', 'map', 'reverse', 'slice', 'sort', 'subarray',
    'toReversed', 'toSorted', 'with'], { returnType: 'Uint8Array', preservesLabelsFromReceiver: true }),
  each(['every', 'some', 'includes'], bool),
  each(['findIndex', 'findLastIndex', 'indexOf', 'lastIndexOf'], num),
  each(['join', 'toString', 'toLocaleString', 'toBase64', 'toHex'], strR),
  each(['entries', 'keys', 'values'], { returnType: 'Iterator', preservesLabelsFromReceiver: true }),
  each(['setFromBase64', 'setFromHex'], { returnType: 'Object' })
);

const DATA_VIEW_METHODS = Object.assign(
  each(['getInt8', 'getUint8', 'getInt16', 'getUint16', 'getInt32', 'getUint32',
    'getFloat16', 'getFloat32', 'getFloat64'], numR),
  each(['getBigInt64', 'getBigUint64'], { returnType: 'BigInt', preservesLabelsFromReceiver: true }),
  each(['setInt8', 'setUint8', 'setInt16', 'setUint16', 'setInt32', 'setUint32',
    'setFloat16', 'setFloat32', 'setFloat64', 'setBigInt64', 'setBigUint64'], none)
);

const DATE_METHODS = Object.assign(
  each(['getDate', 'getDay', 'getFullYear', 'getHours', 'getMilliseconds', 'getMinutes',
    'getMonth', 'getSeconds', 'getTime', 'getTimezoneOffset', 'getUTCDate', 'getUTCDay',
    'getUTCFullYear', 'getUTCHours', 'getUTCMilliseconds', 'getUTCMinutes', 'getUTCMonth',
    'getUTCSeconds', 'getYear', 'valueOf',
    'setDate', 'setFullYear', 'setHours', 'setMilliseconds', 'setMinutes', 'setMonth',
    'setSeconds', 'setTime', 'setUTCDate', 'setUTCFullYear', 'setUTCHours',
    'setUTCMilliseconds', 'setUTCMinutes', 'setUTCMonth', 'setUTCSeconds', 'setYear'], num),
  each(['toDateString', 'toISOString', 'toJSON', 'toLocaleDateString', 'toLocaleString',
    'toLocaleTimeString', 'toString', 'toTimeString', 'toUTCString', 'toGMTString'], str)
);

const INTL_FORMATTER = {
  extends: 'Object',
  methods: Object.assign(
    each(['format', 'select', 'selectRange', 'formatRange'], { returnType: 'String', preservesLabelsFromArgs: true }),
    each(['formatToParts', 'formatRangeToParts', 'segment'], { returnType: 'Array', preservesLabelsFromArgs: true }),
    { compare: num, resolvedOptions: { returnType: 'Object' }, of: { returnType: 'String', preservesLabelsFromArgs: true } }
  ),
};

const FUNCTION_CTOR_DESC = {
  args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
  restSink: { sink: 'code', severity: 'high', exploit: 'js-expression' },
  effect: { kind: 'code-eval', form: 'function-ctor' },
  returnType: 'Function',
};

const MATH_NUM_DESC = { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] };

// --- Tier 1: Pure ECMAScript Standard Built-ins (ECMA-262 + ECMA-402 + Wasm) ---
const ES_CORE_TYPEDB = {
  types: {
    Promise: {
      methods: {
        // `.then(onFulfilled, onRejected)` — BOTH arguments are callbacks the
        // runtime invokes; `callbackResolvesReceiver` passes the promise's
        // fulfillment value as arg 0 to `onFulfilled`.
        then: {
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
      props: {
        length: { readType: 'Number' },
        name:   { readType: 'String' },
      },
      methods: {
        call:     {},
        apply:    {},
        bind:     { returnType: 'Function' },
        toString: { returnType: 'String' },
      },
    },
    AsyncFunction:          { extends: 'Function' },
    GeneratorFunction:      { extends: 'Function' },
    AsyncGeneratorFunction: { extends: 'Function' },
    Array: {
      extends: 'Object',
      props: { length: { readType: 'Number' } },
      methods: {
        slice:         { returnType: 'Array', preservesLabelsFromReceiver: true },
        push:          { returnType: 'Number', mutatesThis: true },
        pop:           { mutatesThis: true, preservesLabelsFromReceiver: true },
        shift:         { mutatesThis: true, preservesLabelsFromReceiver: true },
        unshift:       { returnType: 'Number', mutatesThis: true },
        concat:        { returnType: 'Array', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        indexOf:       { returnType: 'Number' },
        lastIndexOf:   { returnType: 'Number' },
        splice:        { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true },
        join:          { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        map:           { returnType: 'Array' },
        filter:        { returnType: 'Array' },
        forEach:       {},
        reduce:        {},
        reduceRight:   {},
        flat:          { returnType: 'Array', preservesLabelsFromReceiver: true },
        flatMap:       { returnType: 'Array' },
        includes:      { returnType: 'Boolean' },
        some:          { returnType: 'Boolean' },
        every:         { returnType: 'Boolean' },
        find:          {},
        findIndex:     { returnType: 'Number' },
        findLast:      {},
        findLastIndex: { returnType: 'Number' },
        reverse:       { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true },
        sort:          { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true },
        toReversed:    { returnType: 'Array', preservesLabelsFromReceiver: true },
        toSorted:      { returnType: 'Array', preservesLabelsFromReceiver: true },
        toSpliced:     { returnType: 'Array', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        with:          { returnType: 'Array', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        at:            { preservesLabelsFromReceiver: true },
        fill:          { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        copyWithin:    { returnType: 'Array', mutatesThis: true, preservesLabelsFromReceiver: true },
        entries:       {},
        keys:          {},
        values:        {},
      },
    },
    String: {
      props: {
        length: { readType: 'Number', smtOp: 'length' },
      },
      methods: Object.assign(
        // Annex B HTML wrappers build markup around receiver + arg.
        each(['anchor', 'big', 'blink', 'bold', 'fixed', 'fontcolor', 'fontsize', 'italics',
          'link', 'small', 'strike', 'sub', 'sup'], strRA),
        each(['toLocaleLowerCase', 'toLocaleUpperCase', 'toWellFormed', 'valueOf'], strR),
        // Code-unit reads preserve taint while tagging `@number` for direct stringification.
        each(['charCodeAt', 'codePointAt'], {
          returnType: 'Number', preservesLabelsFromReceiver: true,
          sanitizer: true, sanitizes: ['@number'],
        }),
        each(['localeCompare', 'search'], num),
        {
          isWellFormed: bool,
          match:        { preservesLabelsFromReceiver: true },
          matchAll:     { returnType: 'Iterator', preservesLabelsFromReceiver: true },
          slice:        { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'slice', facts: 'substring' },
          substring:    { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'substring', facts: 'substring' },
          substr:       { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'substr', facts: 'substring' },
          toLowerCase:  { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsToLowerCase', facts: 'case' },
          toUpperCase:  { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsToUpperCase', facts: 'case' },
          trim:         { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrim', facts: 'trim' },
          trimStart:    { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimStart', facts: 'trim' },
          trimLeft:     { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimStart', facts: 'trim' },
          trimEnd:      { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimEnd', facts: 'trim' },
          trimRight:    { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'jsTrimEnd', facts: 'trim' },
          charAt:       { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'charAt', facts: 'substring' },
          at:           { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'at', facts: 'substring' },
          concat:       { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'concat' },
          repeat:       { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'unmodelled:repeat', facts: 'repeat' },
          replace:      { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'replace' },
          replaceAll:   { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'replaceAll' },
          padStart:     { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'unmodelled:padStart' },
          padEnd:       { returnType: 'String', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true, smtOp: 'unmodelled:padEnd' },
          normalize:    { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'unmodelled:normalize' },
          split:        { returnType: 'Array',  preservesLabelsFromReceiver: true, smtOp: 'unmodelled:split', facts: 'substring' },
          indexOf:      { returnType: 'Number', smtOp: 'indexOf' },
          lastIndexOf:  { returnType: 'Number', smtOp: 'lastIndexOf' },
          includes:     { returnType: 'Boolean', smtOp: 'includes' },
          startsWith:   { returnType: 'Boolean', smtOp: 'startsWith' },
          endsWith:     { returnType: 'Boolean', smtOp: 'endsWith' },
          toString:     { returnType: 'String', preservesLabelsFromReceiver: true, smtOp: 'identity', facts: 'identity' },
        }
      ),
    },
    Boolean: {
      extends: 'Object',
      methods: {
        toString: { returnType: 'String',  preservesLabelsFromReceiver: true, facts: 'identity' },
        valueOf:  { returnType: 'Boolean', preservesLabelsFromReceiver: true, facts: 'identity' },
      },
    },
    Number: {
      extends: 'Object',
      methods: {
        toString:       { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        toLocaleString: strR,
        toFixed:        { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        toExponential:  { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        toPrecision:    { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        valueOf:        { returnType: 'Number', preservesLabelsFromReceiver: true, facts: 'identity' },
      },
    },
    BigInt: {
      extends: 'Object',
      methods: {
        toString:       { returnType: 'String', preservesLabelsFromReceiver: true, facts: 'identity' },
        toLocaleString: strR,
        valueOf:        { returnType: 'BigInt', preservesLabelsFromReceiver: true, facts: 'identity' },
      },
    },
    Symbol: {
      extends: 'Object',
      props: { description: { readType: 'String' } },
      methods: {
        toString: strR,
        valueOf:  { returnType: 'Symbol' },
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
        toString: strR,
        compile:  { returnType: 'RegExp', preservesLabelsFromReceiver: true },
      },
    },
    Date: {
      extends: 'Object',
      methods: DATE_METHODS,
    },
    Error: {
      extends: 'Object',
      props: {
        message: { readType: 'String' },
        name:    { readType: 'String' },
        stack:   { readType: 'String' },
        cause:   {},
      },
      methods: {
        toString: strR,
      },
    },
    TypeError:      { extends: 'Error' },
    RangeError:     { extends: 'Error' },
    SyntaxError:    { extends: 'Error' },
    ReferenceError: { extends: 'Error' },
    URIError:       { extends: 'Error' },
    EvalError:      { extends: 'Error' },
    AggregateError: { extends: 'Error', props: { errors: { readType: 'Array' } } },
    Map: {
      extends: 'Object',
      props: { size: { readType: 'Number' } },
      methods: {
        get:                 { preservesLabelsFromReceiver: true },
        set:                 { returnType: 'Map', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        getOrInsert:         { preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        getOrInsertComputed: { preservesLabelsFromReceiver: true, callbackArgs: [1] },
        has:                 bool,
        delete:              bool,
        clear:               none,
        forEach:             none,
        entries:             { returnType: 'Iterator', preservesLabelsFromReceiver: true },
        keys:                { returnType: 'Iterator', preservesLabelsFromReceiver: true },
        values:              { returnType: 'Iterator', preservesLabelsFromReceiver: true },
      },
    },
    Set: {
      extends: 'Object',
      props: { size: { readType: 'Number' } },
      methods: Object.assign(
        {
          add:     { returnType: 'Set', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
          has:     bool,
          delete:  bool,
          clear:   none,
          forEach: none,
          entries: { returnType: 'Iterator', preservesLabelsFromReceiver: true },
          keys:    { returnType: 'Iterator', preservesLabelsFromReceiver: true },
          values:  { returnType: 'Iterator', preservesLabelsFromReceiver: true },
        },
        each(['union', 'intersection', 'difference', 'symmetricDifference'],
          { returnType: 'Set', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true }),
        each(['isSubsetOf', 'isSupersetOf', 'isDisjointFrom'], bool)
      ),
    },
    WeakMap: {
      extends: 'Object',
      methods: {
        get:                 { preservesLabelsFromReceiver: true },
        set:                 { returnType: 'WeakMap', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        getOrInsert:         { preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        getOrInsertComputed: { preservesLabelsFromReceiver: true, callbackArgs: [1] },
        has:                 bool,
        delete:              bool,
      },
    },
    WeakSet: {
      extends: 'Object',
      methods: {
        add:    { returnType: 'WeakSet', preservesLabelsFromReceiver: true, preservesLabelsFromArgs: true },
        has:    bool,
        delete: bool,
      },
    },
    WeakRef: {
      extends: 'Object',
      methods: {
        deref: { preservesLabelsFromReceiver: true },
      },
    },
    FinalizationRegistry: {
      extends: 'Object',
      methods: {
        register:   {},
        unregister: { returnType: 'Boolean' },
      },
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
    ArrayIterator:        { extends: 'Iterator', methods: { next: { returnType: 'Object' } } },
    MapIterator:          { extends: 'Iterator', methods: { next: { returnType: 'Object' } } },
    SetIterator:          { extends: 'Iterator', methods: { next: { returnType: 'Object' } } },
    StringIterator:       { extends: 'Iterator', methods: { next: { returnType: 'Object' } } },
    RegExpStringIterator: { extends: 'Iterator', methods: { next: { returnType: 'Object' } } },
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
    ArrayBuffer: {
      extends: 'Object',
      props: Object.assign(
        each(['byteLength', 'maxByteLength'], { readType: 'Number' }),
        each(['resizable', 'detached'], { readType: 'Boolean' })
      ),
      methods: Object.assign(
        each(['slice', 'transfer', 'transferToFixedLength'], { returnType: 'ArrayBuffer', preservesLabelsFromReceiver: true }),
        { resize: none }
      ),
    },
    SharedArrayBuffer: {
      extends: 'Object',
      props: { byteLength: { readType: 'Number' } },
      methods: { slice: { returnType: 'SharedArrayBuffer' } },
    },
    DataView: {
      extends: 'Object',
      props: Object.assign(
        each(['byteLength', 'byteOffset'], { readType: 'Number' }),
        { buffer: { readType: 'ArrayBuffer' } }
      ),
      methods: DATA_VIEW_METHODS,
    },
    TypedArray: {
      extends: 'Object',
      props: {
        buffer:            { readType: 'ArrayBuffer' },
        byteLength:        { readType: 'Number' },
        byteOffset:        { readType: 'Number' },
        length:            { readType: 'Number' },
        BYTES_PER_ELEMENT: { readType: 'Number' },
      },
      methods: TYPED_ARRAY_METHODS,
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

    // --- Global ES callables, namespaces, & constructors ---
    GlobalEval: {
      call: {
        args: [{ sink: 'code', severity: 'high', exploit: 'js-expression' }],
        effect: { kind: 'code-eval', form: 'eval', codeArg: 0 },
      },
    },
    GlobalFunctionCtor: {
      builtinName: 'Function',
      construct: FUNCTION_CTOR_DESC,
      call:      FUNCTION_CTOR_DESC,
    },
    GlobalAsyncFunctionCtor: {
      builtinName: 'AsyncFunction',
      construct: FUNCTION_CTOR_DESC,
      call:      FUNCTION_CTOR_DESC,
    },
    GlobalGeneratorFunctionCtor: {
      builtinName: 'GeneratorFunction',
      construct: FUNCTION_CTOR_DESC,
      call:      FUNCTION_CTOR_DESC,
    },
    GlobalAsyncGeneratorFunctionCtor: {
      builtinName: 'AsyncGeneratorFunction',
      construct: FUNCTION_CTOR_DESC,
      call:      FUNCTION_CTOR_DESC,
    },
    GlobalDecodeURIComponent: { call: { returnType: 'String', preservesLabelsFromArg: 0 } },
    GlobalDecodeURI:          { call: { returnType: 'String', preservesLabelsFromArg: 0 } },
    GlobalEncodeURIComponent: { call: { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURIComponent'] } },
    GlobalEncodeURI:          { call: { returnType: 'String', sanitizer: true, sanitizes: ['@encodeURI'] } },
    GlobalEscape:             { call: { returnType: 'String', sanitizer: true, sanitizes: ['@escape'] } },
    GlobalUnescape:           { call: { returnType: 'String', preservesLabelsFromArg: 0 } },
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
      call:      { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
      construct: { returnType: 'Number' },
      props: each(['EPSILON', 'MAX_SAFE_INTEGER', 'MAX_VALUE', 'MIN_SAFE_INTEGER', 'MIN_VALUE',
        'NaN', 'NEGATIVE_INFINITY', 'POSITIVE_INFINITY'], { readType: 'Number' }),
      methods: {
        parseInt:      { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        parseFloat:    { returnType: 'Number', sanitizer: true, sanitizes: ['@number'] },
        isFinite:      { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        isInteger:     { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        isNaN:         { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
        isSafeInteger: { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
      },
    },
    GlobalBoolean: {
      builtinName: 'Boolean',
      call:      { returnType: 'Boolean', sanitizer: true, sanitizes: ['@number'] },
      construct: { returnType: 'Boolean' },
    },
    GlobalMath: {
      builtinName: 'Math',
      props: each(['E', 'LN10', 'LN2', 'LOG10E', 'LOG2E', 'PI', 'SQRT1_2', 'SQRT2'], { readType: 'Number' }),
      methods: each([
        'abs', 'acos', 'acosh', 'asin', 'asinh', 'atan', 'atan2', 'atanh',
        'cbrt', 'ceil', 'clz32', 'cos', 'cosh', 'exp', 'expm1', 'f16round',
        'floor', 'fround', 'hypot', 'imul', 'log', 'log1p', 'log2', 'log10',
        'max', 'min', 'pow', 'random', 'round', 'sign', 'sin', 'sinh',
        'sqrt', 'sumPrecise', 'tan', 'tanh', 'trunc',
      ], MATH_NUM_DESC),
    },
    GlobalObjectCtor: {
      builtinName: 'Object',
      call:      { returnType: 'Object' },
      construct: { returnType: 'Object' },
      methods: {
        getPrototypeOf:            { returnType: 'Object' },
        setPrototypeOf:            { returnType: 'Object', mutatesArgs: [0] },
        keys:                      { returnType: 'Array' },
        values:                    { returnType: 'Array' },
        entries:                   { returnType: 'Array' },
        assign:                    { returnType: 'Object', mutatesArgs: [0] },
        create:                    { returnType: 'Object' },
        defineProperty:            { returnType: 'Object', mutatesArgs: [0] },
        defineProperties:          { returnType: 'Object', mutatesArgs: [0] },
        freeze:                    { returnType: 'Object' },
        seal:                      { returnType: 'Object' },
        isFrozen:                  { returnType: 'Boolean' },
        isSealed:                  { returnType: 'Boolean' },
        is:                        { returnType: 'Boolean' },
        fromEntries:               { returnType: 'Object' },
        hasOwn:                    { returnType: 'Boolean' },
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
      call:      { returnType: 'Array' },
      construct: { returnType: 'Array' },
      methods: {
        isArray:   { returnType: 'Boolean' },
        from:      { returnType: 'Array' },
        fromAsync: { returnType: 'Promise', innerType: 'Array' },
        of:        { returnType: 'Array' },
      },
    },
    GlobalStringCtor: {
      builtinName: 'String',
      call:      { returnType: 'String', preservesLabelsFromArg: 0 },
      construct: { returnType: 'String', preservesLabelsFromArg: 0 },
      methods: {
        fromCharCode:  { returnType: 'String', preservesLabelsFromArgs: true },
        fromCodePoint: { returnType: 'String', preservesLabelsFromArgs: true },
        raw:           { returnType: 'String', preservesLabelsFromArgs: true },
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
      call:      { returnType: 'RegExp' },
      construct: { returnType: 'RegExp' },
      methods: {
        escape: { returnType: 'String', preservesLabelsFromArg: 0 },
      },
    },
    GlobalDateCtor: {
      builtinName: 'Date',
      call:      { returnType: 'String' },
      construct: { returnType: 'Date' },
      methods: {
        now:   { returnType: 'Number' },
        parse: { returnType: 'Number' },
        UTC:   { returnType: 'Number' },
      },
    },
    GlobalErrorCtor:          { builtinName: 'Error',          call: { returnType: 'Error' }, construct: { returnType: 'Error' }, props: { stackTraceLimit: { readType: 'Number', concreteValue: 10 } }, methods: { captureStackTrace: { args: [{}, {}] }, isError: { returnType: 'Boolean' } } },
    GlobalTypeErrorCtor:      { builtinName: 'TypeError',      call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalRangeErrorCtor:     { builtinName: 'RangeError',     call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalSyntaxErrorCtor:    { builtinName: 'SyntaxError',    call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalReferenceErrorCtor: { builtinName: 'ReferenceError', call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalURIErrorCtor:       { builtinName: 'URIError',       call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalEvalErrorCtor:      { builtinName: 'EvalError',      call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    GlobalAggregateErrorCtor: { builtinName: 'AggregateError', call: { returnType: 'Error' }, construct: { returnType: 'Error' } },
    CallSite: {
      methods: {
        getThis:          { returnType: 'Object' },
        getTypeName:      { returnType: 'String', nullable: true },
        getFunction:      { returnType: 'Function', nullable: true },
        getFunctionName:  { returnType: 'String', nullable: true },
        getMethodName:    { returnType: 'String', nullable: true },
        getFileName:      { returnType: 'String', nullable: true },
        getLineNumber:    { returnType: 'Number', nullable: true },
        getColumnNumber:  { returnType: 'Number', nullable: true },
        getEvalOrigin:    { returnType: 'String', nullable: true },
        isToplevel:       { returnType: 'Boolean' },
        isEval:           { returnType: 'Boolean' },
        isNative:         { returnType: 'Boolean' },
        isConstructor:    { returnType: 'Boolean' },
        isAsync:          { returnType: 'Boolean' },
        isPromiseAll:     { returnType: 'Boolean' },
        getPromiseIndex:  { returnType: 'Number', nullable: true },
        toString:         { returnType: 'String' },
      },
    },
    GlobalMapCtor: {
      builtinName: 'Map',
      construct: { returnType: 'Map' },
      methods: { groupBy: { returnType: 'Map' } },
    },
    GlobalSetCtor:     { builtinName: 'Set',     construct: { returnType: 'Set' } },
    GlobalWeakMapCtor: { builtinName: 'WeakMap', construct: { returnType: 'WeakMap' } },
    GlobalWeakSetCtor: { builtinName: 'WeakSet', construct: { returnType: 'WeakSet' } },
    GlobalWeakRefCtor: { builtinName: 'WeakRef', construct: { returnType: 'WeakRef' } },
    GlobalFinalizationRegistryCtor: {
      builtinName: 'FinalizationRegistry',
      construct: { returnType: 'FinalizationRegistry' },
    },
    GlobalProxyCtor: {
      builtinName: 'Proxy',
      noPrototype: true,
      construct: { returnType: 'Object' },
      methods: { revocable: { returnType: 'Object' } },
    },
    GlobalReflect: {
      builtinName: 'Reflect',
      methods: {
        get:                      {},
        set:                      { returnType: 'Boolean', mutatesArgs: [0] },
        has:                      { returnType: 'Boolean' },
        deleteProperty:           { returnType: 'Boolean' },
        apply:                    {},
        construct:                { returnType: 'Object' },
        ownKeys:                  { returnType: 'Array' },
        getPrototypeOf:           { returnType: 'Object' },
        setPrototypeOf:           { returnType: 'Boolean', mutatesArgs: [0] },
        defineProperty:           { returnType: 'Boolean', mutatesArgs: [0] },
        getOwnPropertyDescriptor: { returnType: 'Object' },
        isExtensible:             { returnType: 'Boolean' },
        preventExtensions:        { returnType: 'Boolean' },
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
    GlobalIteratorCtor: {
      builtinName: 'Iterator',
      prototypeName: 'Iterator',
      methods: { from: { returnType: 'Iterator' } },
    },
    GlobalAtomics: {
      builtinName: 'Atomics',
      noPrototype: true,
      methods: {
        add:             { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        and:             { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        compareExchange: { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        exchange:        { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        isLockFree:      { returnType: 'Boolean' },
        load:            { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        notify:          { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        or:              { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        pause:           { mayThrow: true, throws: ['TypeError'] },
        store:           { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        sub:             { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        wait:            { returnType: 'String', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        waitAsync:       { returnType: 'Object', mayThrow: true, throws: ['TypeError', 'RangeError'] },
        xor:             { returnType: 'Number', mayThrow: true, throws: ['TypeError', 'RangeError'] },
      },
    },
    GlobalArrayBufferCtor:       { builtinName: 'ArrayBuffer',       construct: { returnType: 'ArrayBuffer' }, methods: { isView: { returnType: 'Boolean' } } },
    GlobalSharedArrayBufferCtor: { builtinName: 'SharedArrayBuffer', construct: { returnType: 'ArrayBuffer' } },
    GlobalDataViewCtor:          { builtinName: 'DataView',          construct: { returnType: 'DataView' } },
    GlobalTypedArrayCtor:        { builtinName: 'TypedArray',        prototypeName: 'TypedArray', methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalUint8ArrayCtor:        { builtinName: 'Uint8Array',        construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalInt8ArrayCtor:         { builtinName: 'Int8Array',         construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalUint8ClampedArrayCtor: { builtinName: 'Uint8ClampedArray', construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalInt16ArrayCtor:        { builtinName: 'Int16Array',        construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalUint16ArrayCtor:       { builtinName: 'Uint16Array',       construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalInt32ArrayCtor:        { builtinName: 'Int32Array',        construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalUint32ArrayCtor:       { builtinName: 'Uint32Array',       construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalFloat16ArrayCtor:      { builtinName: 'Float16Array',      construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalFloat32ArrayCtor:      { builtinName: 'Float32Array',      construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalFloat64ArrayCtor:      { builtinName: 'Float64Array',      construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalBigInt64ArrayCtor:     { builtinName: 'BigInt64Array',     construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },
    GlobalBigUint64ArrayCtor:    { builtinName: 'BigUint64Array',    construct: { returnType: 'Uint8Array' }, methods: { from: { returnType: 'Uint8Array' }, of: { returnType: 'Uint8Array' } } },

    // --- ECMA-402 Intl ---
    IntlFormatter: INTL_FORMATTER,
    GlobalIntlFormatterCtor: {
      call:      { returnType: 'IntlFormatter' },
      construct: { returnType: 'IntlFormatter' },
      methods:   { supportedLocalesOf: { returnType: 'Array' } },
    },
    IntlListFormat: {
      extends: 'Object',
      methods: {
        format:          { returnType: 'String', preservesLabelsFromArg: 0 },
        formatToParts:   { returnType: 'Array',  preservesLabelsFromArg: 0 },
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
        formatToParts:      { returnType: 'Array',  preservesLabelsFromArg: 0 },
        formatRange:        { returnType: 'String', preservesLabelsFromArgs: true },
        formatRangeToParts: { returnType: 'Array',  preservesLabelsFromArgs: true },
        resolvedOptions:    { returnType: 'Object' },
      },
    },
    GlobalIntlDateTimeFormatCtor: {
      builtinName: 'DateTimeFormat',
      call:      { returnType: 'IntlDateTimeFormat' },
      construct: { returnType: 'IntlDateTimeFormat' },
      methods: { supportedLocalesOf: { returnType: 'Array' } },
    },
    IntlNumberFormat: {
      extends: 'Object',
      methods: {
        format:             { returnType: 'String', preservesLabelsFromArg: 0 },
        formatToParts:      { returnType: 'Array',  preservesLabelsFromArg: 0 },
        formatRange:        { returnType: 'String', preservesLabelsFromArgs: true },
        formatRangeToParts: { returnType: 'Array',  preservesLabelsFromArgs: true },
        resolvedOptions:    { returnType: 'Object' },
      },
    },
    GlobalIntlNumberFormatCtor: {
      builtinName: 'NumberFormat',
      call:      { returnType: 'IntlNumberFormat' },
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
      call:      { returnType: 'IntlCollator' },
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
        formatToParts:   { returnType: 'Array',  preservesLabelsFromArgs: true },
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
        DurationFormat:     { readType: 'GlobalIntlFormatterCtor' },
        PluralRules:        { readType: 'GlobalIntlPluralRulesCtor' },
        RelativeTimeFormat: { readType: 'GlobalIntlRelativeTimeFormatCtor' },
        DisplayNames:       { readType: 'GlobalIntlDisplayNamesCtor' },
        Segmenter:          { readType: 'GlobalIntlSegmenterCtor' },
      },
      methods: {
        getCanonicalLocales: { returnType: 'Array', preservesLabelsFromArgs: true },
        supportedValuesOf:   { returnType: 'Array' },
      },
    },

    // --- WebAssembly (standard in both Browser & Node) ---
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

  roots: {
    eval:                 'GlobalEval',
    Function:             'GlobalFunctionCtor',
    Object:               'GlobalObjectCtor',
    Array:                'GlobalArrayCtor',
    String:               'GlobalStringCtor',
    Number:               'GlobalNumber',
    Boolean:              'GlobalBoolean',
    BigInt:               'GlobalBigInt',
    Symbol:               'GlobalSymbolCtor',
    Math:                 'GlobalMath',
    JSON:                 'GlobalJSON',
    Intl:                 'GlobalIntl',
    Promise:              'GlobalPromiseCtor',
    RegExp:               'GlobalRegExpCtor',
    Date:                 'GlobalDateCtor',
    Error:                'GlobalErrorCtor',
    TypeError:            'GlobalTypeErrorCtor',
    RangeError:           'GlobalRangeErrorCtor',
    SyntaxError:          'GlobalSyntaxErrorCtor',
    ReferenceError:       'GlobalReferenceErrorCtor',
    URIError:             'GlobalURIErrorCtor',
    EvalError:            'GlobalEvalErrorCtor',
    AggregateError:       'GlobalAggregateErrorCtor',
    Map:                  'GlobalMapCtor',
    Set:                  'GlobalSetCtor',
    WeakMap:              'GlobalWeakMapCtor',
    WeakSet:              'GlobalWeakSetCtor',
    WeakRef:              'GlobalWeakRefCtor',
    FinalizationRegistry: 'GlobalFinalizationRegistryCtor',
    Proxy:                'GlobalProxyCtor',
    Reflect:              'GlobalReflect',
    Atomics:              'GlobalAtomics',
    Iterator:             'GlobalIteratorCtor',
    ArrayBuffer:          'GlobalArrayBufferCtor',
    SharedArrayBuffer:    'GlobalSharedArrayBufferCtor',
    DataView:             'GlobalDataViewCtor',
    Uint8Array:           'GlobalUint8ArrayCtor',
    Int8Array:            'GlobalInt8ArrayCtor',
    Uint8ClampedArray:    'GlobalUint8ClampedArrayCtor',
    Int16Array:           'GlobalInt16ArrayCtor',
    Uint16Array:          'GlobalUint16ArrayCtor',
    Int32Array:           'GlobalInt32ArrayCtor',
    Uint32Array:          'GlobalUint32ArrayCtor',
    Float16Array:         'GlobalFloat16ArrayCtor',
    Float32Array:         'GlobalFloat32ArrayCtor',
    Float64Array:         'GlobalFloat64ArrayCtor',
    BigInt64Array:        'GlobalBigInt64ArrayCtor',
    BigUint64Array:       'GlobalBigUint64ArrayCtor',
    decodeURIComponent:   'GlobalDecodeURIComponent',
    decodeURI:            'GlobalDecodeURI',
    encodeURIComponent:   'GlobalEncodeURIComponent',
    encodeURI:            'GlobalEncodeURI',
    escape:               'GlobalEscape',
    unescape:             'GlobalUnescape',
    parseInt:             'GlobalParseInt',
    parseFloat:           'GlobalParseFloat',
    isNaN:                'GlobalIsNaN',
    isFinite:             'GlobalIsFinite',
    WebAssembly:          'GlobalWebAssembly',
  },
};

// --- Tier 2: Cross-platform WHATWG / WinterCG Web Globals (Browser + Node 18+) ---
const SHARED_WEB_TYPEDB = {
  types: {
    EventTarget: {
      eventTypes: { '*': 'Event' },
      methods: {
        addEventListener:    { args: [{}, {}], callbackArgs: [1], callbackEventNameArg: 0 },
        removeEventListener: { args: [{}, {}] },
        dispatchEvent:       { args: [{}] },
      },
    },
    GlobalEventTargetCtor: {
      builtinName: 'EventTarget',
      prototypeName: 'EventTarget',
      construct: { returnType: 'EventTarget' },
    },
    Event: {
      extends: 'Object',
      props: {
        type:             { readType: 'String' },
        target:           { readType: 'EventTarget' },
        currentTarget:    { readType: 'EventTarget' },
        srcElement:       { readType: 'EventTarget' },
        eventPhase:       { readType: 'Number' },
        bubbles:          { readType: 'Boolean' },
        cancelable:       { readType: 'Boolean' },
        defaultPrevented: { readType: 'Boolean' },
        composed:         { readType: 'Boolean' },
        isTrusted:        { readType: 'Boolean' },
        timeStamp:        { readType: 'Number' },
        cancelBubble:     { readType: 'Boolean' },
        returnValue:      { readType: 'Boolean' },
      },
      methods: {
        preventDefault:           {},
        stopPropagation:          {},
        stopImmediatePropagation: {},
        composedPath:             { returnType: 'Array' },
        initEvent:                {},
      },
    },
    CustomEvent: {
      extends: 'Event',
      props: {
        detail: {},
      },
      methods: {
        initCustomEvent: {},
      },
    },
    GlobalEventCtor:       { builtinName: 'Event',       construct: { returnType: 'Event' } },
    GlobalCustomEventCtor: { builtinName: 'CustomEvent', construct: { returnType: 'CustomEvent' } },
    Console: {
      methods: {
        log: {}, warn: {}, error: {}, info: {}, debug: {}, trace: {},
        dir: {}, table: {}, group: {}, groupCollapsed: {}, groupEnd: {},
        time: {}, timeEnd: {}, assert: {}, clear: {}, count: {},
      },
    },
    GlobalQueueMicrotask:  { call: { args: [{}], callbackArgs: [0] } },
    GlobalAtob:            { call: { returnType: 'String', preservesLabelsFromArg: 0 } },
    GlobalBtoa:            { call: { returnType: 'String', sanitizer: true, sanitizes: ['@base64'] } },
    GlobalStructuredClone: { call: { preservesLabelsFromArg: 0 } },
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
    AbortSignal: {
      extends: 'EventTarget',
      props: { aborted: { readType: 'Boolean' }, reason: {} },
      methods: { throwIfAborted: {} },
    },
    AbortController: {
      extends: 'Object',
      props: { signal: { readType: 'AbortSignal' } },
      methods: { abort: {} },
    },
    GlobalAbortControllerCtor: { builtinName: 'AbortController', construct: { returnType: 'AbortController' } },
    GlobalAbortSignalCtor: {
      builtinName: 'AbortSignal',
      methods: {
        abort:   { returnType: 'AbortSignal' },
        timeout: { returnType: 'AbortSignal' },
        any:     { returnType: 'AbortSignal' },
      },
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
    WritableStream: {
      extends: 'Object',
      props: { locked: { readType: 'Boolean' } },
      methods: {
        getWriter: { returnType: 'Object' },
        abort:     { returnType: 'Promise' },
        close:     { returnType: 'Promise' },
      },
    },
    TransformStream: {
      extends: 'Object',
      props: {
        readable: { readType: 'ReadableStream' },
        writable: { readType: 'WritableStream' },
      },
    },
    GlobalReadableStreamCtor:      { builtinName: 'ReadableStream',      construct: { returnType: 'ReadableStream' } },
    GlobalWritableStreamCtor:      { builtinName: 'WritableStream',      construct: { returnType: 'WritableStream' } },
    GlobalTransformStreamCtor:     { builtinName: 'TransformStream',     construct: { returnType: 'TransformStream' } },
    GlobalTextEncoderStreamCtor:   { builtinName: 'TextEncoderStream',   construct: { returnType: 'TransformStream' } },
    GlobalTextDecoderStreamCtor:   { builtinName: 'TextDecoderStream',   construct: { returnType: 'TransformStream' } },
    GlobalCompressionStreamCtor:   { builtinName: 'CompressionStream',   construct: { returnType: 'TransformStream' } },
    GlobalDecompressionStreamCtor: { builtinName: 'DecompressionStream', construct: { returnType: 'TransformStream' } },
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
  },

  roots: {
    console:             'Console',
    queueMicrotask:      'GlobalQueueMicrotask',
    atob:                'GlobalAtob',
    btoa:                'GlobalBtoa',
    structuredClone:     'GlobalStructuredClone',
    EventTarget:         'GlobalEventTargetCtor',
    Event:               'GlobalEventCtor',
    CustomEvent:         'GlobalCustomEventCtor',
    TextEncoder:         'GlobalTextEncoderCtor',
    TextDecoder:         'GlobalTextDecoderCtor',
    AbortController:     'GlobalAbortControllerCtor',
    AbortSignal:         'GlobalAbortSignalCtor',
    ReadableStream:      'GlobalReadableStreamCtor',
    WritableStream:      'GlobalWritableStreamCtor',
    TransformStream:     'GlobalTransformStreamCtor',
    TextEncoderStream:   'GlobalTextEncoderStreamCtor',
    TextDecoderStream:   'GlobalTextDecoderStreamCtor',
    CompressionStream:   'GlobalCompressionStreamCtor',
    DecompressionStream: 'GlobalDecompressionStreamCtor',
  },
};

// Global constructor & namespace property descriptors shared on `Window.props`
// and `NodeGlobal.props` (excluding callable methods declared on global `methods`).
const GLOBAL_METHOD_SKIP = new Set([
  'eval', 'Function', 'queueMicrotask', 'atob', 'btoa', 'structuredClone',
  'encodeURIComponent', 'decodeURIComponent', 'encodeURI', 'decodeURI',
  'escape', 'unescape', 'parseInt', 'parseFloat', 'isNaN', 'isFinite',
]);

const ES_GLOBAL_PROPS = {};
for (const rootMap of [ES_CORE_TYPEDB.roots, SHARED_WEB_TYPEDB.roots]) {
  const keys = Object.keys(rootMap);
  for (let i = 0; i < keys.length; i++) {
    const k = keys[i];
    if (GLOBAL_METHOD_SKIP.has(k)) continue;
    ES_GLOBAL_PROPS[k] = { readType: rootMap[k] };
  }
}

module.exports = Object.freeze({
  ES_CORE_TYPEDB,
  SHARED_WEB_TYPEDB,
  ES_GLOBAL_PROPS,
});

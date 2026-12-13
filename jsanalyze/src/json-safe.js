// json-safe.js — Strictly iterative, catch-free RFC 8259 / ECMA-262 JSON parser.
// Shared by `src/transfer/builtins/core.js` (`JSON.parse`) and
// `src/pipeline/prepare.js` (`<script type="importmap">`). Zero catch clauses.

'use strict';

// Returns `{ ok: true, value }` or `{ ok: false }`.
function parseJsonSafe(str) {
  if (typeof str !== 'string') return { ok: false };
  const len = str.length;
  let pos = 0;
  const skipWs = () => {
    while (pos < len) {
      const c = str.charCodeAt(pos);
      if (c === 32 || c === 9 || c === 10 || c === 13) pos++;
      else break;
    }
  };
  const readString = () => {
    if (str.charCodeAt(pos) !== 34) return null; // '"'
    pos++;
    let res = '';
    while (pos < len) {
      const c = str.charCodeAt(pos++);
      if (c === 34) return { ok: true, value: res };
      if (c < 0x20) return null; // unescaped control char
      if (c === 92) { // '\\'
        if (pos >= len) return null;
        const esc = str.charCodeAt(pos++);
        if (esc === 34) res += '"';
        else if (esc === 92) res += '\\';
        else if (esc === 47) res += '/';
        else if (esc === 98) res += '\b';
        else if (esc === 102) res += '\f';
        else if (esc === 110) res += '\n';
        else if (esc === 114) res += '\r';
        else if (esc === 116) res += '\t';
        else if (esc === 117) { // \uXXXX
          if (pos + 4 > len) return null;
          const hex = str.slice(pos, pos + 4);
          if (!/^[0-9a-fA-F]{4}$/.test(hex)) return null;
          pos += 4;
          res += String.fromCharCode(parseInt(hex, 16));
        } else {
          return null;
        }
      } else {
        res += String.fromCharCode(c);
      }
    }
    return null;
  };
  const readNumber = () => {
    const start = pos;
    if (str.charCodeAt(pos) === 45) pos++; // '-'
    if (pos >= len) return null;
    if (str.charCodeAt(pos) === 48) {
      pos++;
    } else if (str.charCodeAt(pos) >= 49 && str.charCodeAt(pos) <= 57) {
      pos++;
      while (pos < len && str.charCodeAt(pos) >= 48 && str.charCodeAt(pos) <= 57) pos++;
    } else {
      return null;
    }
    if (pos < len && str.charCodeAt(pos) === 46) { // '.'
      pos++;
      if (pos >= len || str.charCodeAt(pos) < 48 || str.charCodeAt(pos) > 57) return null;
      while (pos < len && str.charCodeAt(pos) >= 48 && str.charCodeAt(pos) <= 57) pos++;
    }
    if (pos < len && (str.charCodeAt(pos) === 101 || str.charCodeAt(pos) === 69)) {
      pos++;
      if (pos < len && (str.charCodeAt(pos) === 43 || str.charCodeAt(pos) === 45)) pos++;
      if (pos >= len || str.charCodeAt(pos) < 48 || str.charCodeAt(pos) > 57) return null;
      while (pos < len && str.charCodeAt(pos) >= 48 && str.charCodeAt(pos) <= 57) pos++;
    }
    return { ok: true, value: Number(str.slice(start, pos)) };
  };

  const stack = [];
  let rootDone = false;
  let rootValue = undefined;
  const deliver = (val) => {
    if (stack.length === 0) {
      rootValue = val;
      rootDone = true;
      return;
    }
    const top = stack[stack.length - 1];
    if (top.kind === 'array') {
      top.arr.push(val);
      top.expect = 'comma_or_end';
    } else {
      top.obj[top.curKey] = val;
      top.curKey = null;
      top.expect = 'comma_or_end';
    }
  };

  while (true) {
    skipWs();
    if (stack.length > 0) {
      const top = stack[stack.length - 1];
      if (top.expect === 'comma_or_end') {
        if (pos >= len) return { ok: false };
        const ch = str.charCodeAt(pos);
        if (top.kind === 'array' && ch === 93) { // ']'
          pos++;
          stack.pop();
          deliver(top.arr);
          continue;
        }
        if (top.kind === 'object' && ch === 125) { // '}'
          pos++;
          stack.pop();
          deliver(top.obj);
          continue;
        }
        if (ch === 44) { // ','
          pos++;
          top.expect = top.kind === 'array' ? 'value' : 'key';
          continue;
        }
        return { ok: false };
      }
      if (top.kind === 'object' && top.expect === 'key_or_end') {
        if (pos < len && str.charCodeAt(pos) === 125) {
          pos++;
          stack.pop();
          deliver(top.obj);
          continue;
        }
        top.expect = 'key';
      }
      if (top.kind === 'object' && top.expect === 'key') {
        const ks = readString();
        if (!ks) return { ok: false };
        skipWs();
        if (pos >= len || str.charCodeAt(pos) !== 58) return { ok: false }; // ':'
        pos++;
        top.curKey = ks.value;
        top.expect = 'value';
        continue;
      }
      if (top.kind === 'array' && top.expect === 'value_or_end') {
        if (pos < len && str.charCodeAt(pos) === 93) {
          pos++;
          stack.pop();
          deliver(top.arr);
          continue;
        }
        top.expect = 'value';
      }
    } else if (rootDone) {
      break;
    }

    if (pos >= len) return { ok: false };
    const ch = str.charCodeAt(pos);
    if (ch === 123) { // '{'
      pos++;
      stack.push({ kind: 'object', obj: Object.create(null), curKey: null, expect: 'key_or_end' });
      continue;
    }
    if (ch === 91) { // '['
      pos++;
      stack.push({ kind: 'array', arr: [], expect: 'value_or_end' });
      continue;
    }
    if (ch === 34) { // '"'
      const s = readString();
      if (!s) return { ok: false };
      deliver(s.value);
      continue;
    }
    if (ch === 116 && str.slice(pos, pos + 4) === 'true') {
      pos += 4;
      deliver(true);
      continue;
    }
    if (ch === 102 && str.slice(pos, pos + 5) === 'false') {
      pos += 5;
      deliver(false);
      continue;
    }
    if (ch === 110 && str.slice(pos, pos + 4) === 'null') {
      pos += 4;
      deliver(null);
      continue;
    }
    if (ch === 45 || (ch >= 48 && ch <= 57)) {
      const n = readNumber();
      if (!n) return { ok: false };
      deliver(n.value);
      continue;
    }
    return { ok: false };
  }
  skipWs();
  if (pos !== len || !rootDone) return { ok: false };
  return { ok: true, value: rootValue };
}

module.exports = Object.freeze({ parseJsonSafe });

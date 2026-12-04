// Searchable's built-in scriptlets. Filter lists (uBlock filters, Adblock Warning Removal List)
// call these by uBlock-compatible names with `##+js(name, args)` to defuse ad scripts and
// anti-adblock checks. Each block starts with a `// @resource <name> <aliases...>` line.

// @resource set-constant.js set.js
function sbSetConstant(chain = '', raw = '') {
  if (!chain) return;
  const named = { 'true': true, 'false': false, 'null': null, 'undefined': undefined, "''": '', '': '',
    'noopFunc': function () {}, 'trueFunc': function () { return true; }, 'falseFunc': function () { return false; },
    'emptyObj': {}, 'emptyArr': [], 'emptyStr': '', 'yes': true, 'no': false };
  let value;
  if (Object.prototype.hasOwnProperty.call(named, raw)) value = named[raw];
  else if (/^-?\d+(\.\d+)?$/.test(raw)) value = Number(raw);
  else return;
  // The page setting a value of another type means the filter doesn't fit it: from then on the
  // page's value is let through (as in uBlock).
  let aborted = false;
  const mustAbort = (v) => {
    if (!aborted) aborted = v !== undefined && v !== null && value !== undefined && value !== null && typeof v !== typeof value;
    return aborted;
  };
  let current = value;
  // A getter/setter another filter put on the same property keeps working: it is called
  // first (chained, as in uBlock), so filters on one object don't cancel each other.
  const define = (owner, prop, configurable, get, set) => {
    const old = Object.getOwnPropertyDescriptor(owner, prop);
    const prevGet = old && typeof old.get === 'function' ? old.get : null;
    const prevSet = old && typeof old.set === 'function' ? old.set : null;
    try {
      Object.defineProperty(owner, prop, { configurable,
        get() { if (prevGet) prevGet.call(this); return get(); },
        set(v) { if (prevSet) prevSet.call(this, v); set(v); } });
    } catch (e) {}
  };
  const trap = (owner, path) => {
    const dot = path.indexOf('.');
    const prop = dot === -1 ? path : path.slice(0, dot);
    const rest = dot === -1 ? '' : path.slice(dot + 1);
    if (!rest) {
      define(owner, prop, false, () => current, (v) => { if (mustAbort(v)) current = v; });
      return;
    }
    let cur;
    try { cur = owner[prop]; } catch (e) { return; }
    if (cur instanceof Object) { trap(cur, rest); return; }
    define(owner, prop, true, () => cur, (v) => { cur = v; if (v instanceof Object) trap(v, rest); });
  };
  trap(window, chain);
}

// @resource abort-on-property-read.js aopr.js
function sbAbortOnRead(chain = '') {
  if (!chain) return;
  const fail = () => { throw new ReferenceError(Math.random().toString(36).slice(2)); };
  // A getter/setter another filter put on the same property keeps working: it is called
  // first (chained, as in uBlock), so filters on one object don't cancel each other.
  const define = (owner, prop, configurable, get, set) => {
    const old = Object.getOwnPropertyDescriptor(owner, prop);
    const prevGet = old && typeof old.get === 'function' ? old.get : null;
    const prevSet = old && typeof old.set === 'function' ? old.set : null;
    try {
      Object.defineProperty(owner, prop, { configurable,
        get() { if (prevGet) prevGet.call(this); return get(); },
        set(v) { if (prevSet) prevSet.call(this, v); set(v); } });
    } catch (e) {}
  };
  const trap = (owner, path) => {
    const dot = path.indexOf('.');
    const prop = dot === -1 ? path : path.slice(0, dot);
    const rest = dot === -1 ? '' : path.slice(dot + 1);
    if (!rest) { define(owner, prop, true, fail, () => {}); return; }
    let cur;
    try { cur = owner[prop]; } catch (e) { return; }
    if (cur instanceof Object) { trap(cur, rest); return; }
    define(owner, prop, true, () => cur, (v) => { cur = v; if (v instanceof Object) trap(v, rest); });
  };
  trap(window, chain);
}

// @resource abort-on-property-write.js aopw.js
function sbAbortOnWrite(prop = '') {
  if (!prop) return;
  let owner = window;
  const parts = prop.split('.');
  const last = parts.pop();
  for (const p of parts) { owner = owner[p]; if (!(owner instanceof Object)) return; }
  try {
    Object.defineProperty(owner, last, { configurable: true, get() { return undefined; },
      set() { throw new ReferenceError(Math.random().toString(36).slice(2)); } });
  } catch (e) {}
}

// @resource abort-current-script.js acs.js abort-current-inline-script.js acis.js
function sbAbortCurrentScript(chain = '', needle = '', context = '') {
  if (!chain) return;
  const toRe = (s) => {
    if (!s) return null;
    const m = /^\/(.+)\/([gimsu]*)$/.exec(s);
    try { return m ? new RegExp(m[1], m[2]) : new RegExp(s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')); } catch (e) { return null; }
  };
  const re = toRe(needle);
  const reContext = toRe(context);
  // A broken pattern must not turn into "every script".
  if ((needle && !re) || (context && !reContext)) return;
  const me = document.currentScript;
  // As in uBlock: the first part of the chain that doesn't exist yet is the one trapped.
  let owner = window;
  const parts = chain.split('.');
  let prop = parts.shift();
  while (parts.length && prop in owner) {
    owner = owner[prop];
    if (!(owner instanceof Object)) return;
    prop = parts.shift();
  }
  // The needle is looked for in the script's own text (inline, or a data: address), not in
  // its address: the third argument is a pattern for the address.
  const texts = new WeakMap();
  const textOf = (s) => {
    const t = s.textContent || '';
    if (t.trim()) return t;
    if (texts.has(s)) return texts.get(s);
    let out = '';
    const m = /^data:([^,]*),(.+)$/.exec((s.src || '').trim());
    if (m) { try { out = m[1].endsWith(';base64') ? atob(m[2]) : decodeURIComponent(m[2]); } catch (e) {} }
    texts.set(s, out);
    return out;
  };
  const check = () => {
    const s = document.currentScript;
    if (!(s instanceof HTMLScriptElement) || s === me) return;
    if (reContext && !reContext.test(s.src || '')) return;
    if (re && !re.test(textOf(s))) return;
    throw new ReferenceError(Math.random().toString(36).slice(2));
  };
  const desc = Object.getOwnPropertyDescriptor(owner, prop);
  const hasGet = !!desc && typeof desc.get === 'function';
  let value;
  if (!hasGet) { try { value = owner[prop]; } catch (e) {} }
  try {
    Object.defineProperty(owner, prop, { configurable: true,
      get() { check(); return hasGet ? desc.get.call(this) : value; },
      set(v) { check(); if (!hasGet) value = v; else if (desc.set) desc.set.call(this, v); } });
  } catch (e) {}
}

// @resource json-prune.js
function sbJsonPrune(rawPaths = '', rawRequired = '') {
  const paths = rawPaths.split(/\s+/).filter(Boolean);
  const required = rawRequired.split(/\s+/).filter(Boolean);
  if (!paths.length) return;
  const has = (o, path) => {
    let cur = o;
    for (const k of path.split('.')) { if (cur == null || typeof cur !== 'object' || !(k in cur)) return false; cur = cur[k]; }
    return true;
  };
  const del = (cur, keys) => {
    if (cur == null || typeof cur !== 'object' || !keys.length) return;
    const [k, ...rest] = keys;
    if (k === '[]' || k === '*') {
      for (const v of Object.values(cur)) del(v, rest);
      return;
    }
    if (!rest.length) { delete cur[k]; return; }
    del(cur[k], rest);
  };
  const prune = (o) => {
    try {
      if (o && typeof o === 'object' && required.every((r) => has(o, r))) for (const p of paths) del(o, p.split('.'));
    } catch (e) {}
    return o;
  };
  JSON.parse = new Proxy(JSON.parse, { apply(t, self, args) { return prune(Reflect.apply(t, self, args)); } });
  Response.prototype.json = new Proxy(Response.prototype.json, { apply(t, self, args) { return Reflect.apply(t, self, args).then(prune); } });
}

// @resource json-prune-fetch-response.js
function sbJsonPruneFetch(rawPaths = '', rawRequired = '', ...extra) {
  const paths = rawPaths.split(/\s+/).filter(Boolean);
  if (!paths.length) return;
  const opts = {};
  for (let i = 0; i + 1 < extra.length; i += 2) opts[extra[i]] = extra[i + 1];
  const match = opts.propsToMatch || '';
  const urlNeedle = match.replace(/^url:/, '');
  const m = /^\/(.+)\/([gimsu]*)$/.exec(urlNeedle);
  let re = null;
  try { re = urlNeedle ? (m ? new RegExp(m[1], m[2]) : new RegExp(urlNeedle.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'))) : null; } catch (e) {}
  const required = rawRequired.split(/\s+/).filter(Boolean);
  // Whether something was removed.
  const del = (cur, keys) => {
    if (cur == null || typeof cur !== 'object' || !keys.length) return false;
    const [k, ...rest] = keys;
    if (k === '[]' || k === '*') { let any = false; for (const v of Object.values(cur)) any = del(v, rest) || any; return any; }
    if (!rest.length) { if (!Object.prototype.hasOwnProperty.call(cur, k)) return false; delete cur[k]; return true; }
    return del(cur[k], rest);
  };
  const has = (o, path) => { let c = o; for (const k of path.split('.')) { if (c == null || typeof c !== 'object' || !(k in c)) return false; c = c[k]; } return true; };
  self.fetch = new Proxy(self.fetch, {
    apply(t, thisArg, args) {
      const p = Reflect.apply(t, thisArg, args);
      const req = args[0];
      const url = typeof req === 'string' ? req : (req && req.url) || String(req);
      if (re && !re.test(url)) return p;
      return p.then((resp) => !/json/i.test(resp.headers.get('content-type') || '') ? resp : resp.clone().json().then((obj) => {
        if (!obj || typeof obj !== 'object' || !required.every((r) => has(obj, r))) return resp;
        let changed = false;
        for (const path of paths) changed = del(obj, path.split('.')) || changed;
        // Untouched unless something was removed (big numbers would change on the way).
        if (!changed) return resp;
        const out = new Response(JSON.stringify(obj), { status: resp.status, statusText: resp.statusText, headers: resp.headers });
        try { Object.defineProperties(out, { url: { value: resp.url }, redirected: { value: resp.redirected }, type: { value: resp.type } }); } catch (e) {}
        return out;
      }).catch(() => resp));
    },
  });
}

// @resource json-prune-xhr-response.js
function sbJsonPruneXhr(rawPaths = '', rawRequired = '', ...extra) {
  const paths = rawPaths.split(/\s+/).filter(Boolean);
  if (!paths.length) return;
  const opts = {};
  for (let i = 0; i + 1 < extra.length; i += 2) opts[extra[i]] = extra[i + 1];
  const urlNeedle = (opts.propsToMatch || '').replace(/^url:/, '');
  const m = /^\/(.+)\/([gimsu]*)$/.exec(urlNeedle);
  let re = null;
  try { re = urlNeedle ? (m ? new RegExp(m[1], m[2]) : new RegExp(urlNeedle.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'))) : null; } catch (e) {}
  const required = rawRequired.split(/\s+/).filter(Boolean);
  // Whether something was removed.
  const del = (cur, keys) => {
    if (cur == null || typeof cur !== 'object' || !keys.length) return false;
    const [k, ...rest] = keys;
    if (k === '[]' || k === '*') { let any = false; for (const v of Object.values(cur)) any = del(v, rest) || any; return any; }
    if (!rest.length) { if (!Object.prototype.hasOwnProperty.call(cur, k)) return false; delete cur[k]; return true; }
    return del(cur[k], rest);
  };
  const has = (o, path) => { let c = o; for (const k of path.split('.')) { if (c == null || typeof c !== 'object' || !(k in c)) return false; c = c[k]; } return true; };
  const urls = new WeakMap();
  const open = XMLHttpRequest.prototype.open;
  XMLHttpRequest.prototype.open = function (method, url, ...rest) { urls.set(this, String(url)); return open.call(this, method, url, ...rest); };
  // Worked out once per answer, and the text is untouched unless something was removed.
  const cache = new WeakMap();
  const done = new WeakSet();
  const pruned = (xhr, text) => {
    const url = urls.get(xhr) || '';
    if (re && !re.test(url)) return text;
    const c = cache.get(xhr);
    if (c && c[0] === text) return c[1];
    let out = text;
    try {
      const obj = JSON.parse(text);
      if (obj && typeof obj === 'object' && required.every((r) => has(obj, r))) {
        let changed = false;
        for (const path of paths) changed = del(obj, path.split('.')) || changed;
        if (changed) out = JSON.stringify(obj);
      }
    } catch (e) {}
    cache.set(xhr, [text, out]);
    return out;
  };
  const rt = Object.getOwnPropertyDescriptor(XMLHttpRequest.prototype, 'responseText');
  const rs = Object.getOwnPropertyDescriptor(XMLHttpRequest.prototype, 'response');
  Object.defineProperty(XMLHttpRequest.prototype, 'responseText', { configurable: true, get() { const t = rt.get.call(this); return this.readyState === 4 ? pruned(this, t) : t; } });
  Object.defineProperty(XMLHttpRequest.prototype, 'response', { configurable: true, get() {
    const r = rs.get.call(this);
    if (this.readyState !== 4) return r;
    if (typeof r === 'string') return pruned(this, r);
    if (r && typeof r === 'object' && this.responseType === 'json' && !done.has(r)) {
      done.add(r);
      const url = urls.get(this) || '';
      if (!re || re.test(url)) { try { if (required.every((q) => has(r, q))) for (const path of paths) del(r, path.split('.')); } catch (e) {} }
    }
    return r;
  } });
}

// @resource no-setTimeout-if.js nostif.js prevent-setTimeout.js setTimeout-defuser.js
function sbNoSetTimeoutIf(needle = '', delay = '') {
  if (needle === '' && delay === '') return;
  const notNeedle = needle.startsWith('!'); if (notNeedle) needle = needle.slice(1);
  const notDelay = delay.startsWith('!'); if (notDelay) delay = delay.slice(1);
  const m = /^\/(.+)\/([gimsu]*)$/.exec(needle);
  let re = null;
  try { re = needle ? (m ? new RegExp(m[1], m[2]) : new RegExp(needle.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'))) : null; } catch (e) {}
  const d = delay === '' ? null : parseInt(delay, 10);
  self.setTimeout = new Proxy(self.setTimeout, {
    apply(t, thisArg, args) {
      const text = String(args[0]);
      const ms = Number(args[1]) || 0;
      let defuse = re ? (re.test(text) !== notNeedle) : !notNeedle;
      if (defuse && d !== null) defuse = (ms === d) !== notDelay;
      if (defuse) args[0] = function () {};
      return Reflect.apply(t, thisArg, args);
    },
  });
}

// @resource no-setInterval-if.js nosiif.js prevent-setInterval.js setInterval-defuser.js
function sbNoSetIntervalIf(needle = '', delay = '') {
  if (needle === '' && delay === '') return;
  const notNeedle = needle.startsWith('!'); if (notNeedle) needle = needle.slice(1);
  const notDelay = delay.startsWith('!'); if (notDelay) delay = delay.slice(1);
  const m = /^\/(.+)\/([gimsu]*)$/.exec(needle);
  let re = null;
  try { re = needle ? (m ? new RegExp(m[1], m[2]) : new RegExp(needle.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'))) : null; } catch (e) {}
  const d = delay === '' ? null : parseInt(delay, 10);
  self.setInterval = new Proxy(self.setInterval, {
    apply(t, thisArg, args) {
      const text = String(args[0]);
      const ms = Number(args[1]) || 0;
      let defuse = re ? (re.test(text) !== notNeedle) : !notNeedle;
      if (defuse && d !== null) defuse = (ms === d) !== notDelay;
      if (defuse) args[0] = function () {};
      return Reflect.apply(t, thisArg, args);
    },
  });
}

// @resource adjust-setTimeout.js nano-setTimeout-booster.js nano-stb.js
function sbAdjustSetTimeout(needle = '', delay = '1000', boost = '0.05') {
  const m = /^\/(.+)\/([gimsu]*)$/.exec(needle);
  let re = null;
  try { re = needle && needle !== '*' ? (m ? new RegExp(m[1], m[2]) : new RegExp(needle.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'))) : null; } catch (e) {}
  const d = delay === '*' ? null : parseInt(delay, 10) || 1000;
  let b = parseFloat(boost); if (!(b >= 0.001 && b <= 50)) b = 0.05;
  self.setTimeout = new Proxy(self.setTimeout, {
    apply(t, thisArg, args) {
      if ((d === null || Number(args[1]) === d) && (!re || re.test(String(args[0])))) args[1] = (Number(args[1]) || 0) * b;
      return Reflect.apply(t, thisArg, args);
    },
  });
}

// @resource adjust-setInterval.js nano-setInterval-booster.js nano-sib.js
function sbAdjustSetInterval(needle = '', delay = '1000', boost = '0.05') {
  const m = /^\/(.+)\/([gimsu]*)$/.exec(needle);
  let re = null;
  try { re = needle && needle !== '*' ? (m ? new RegExp(m[1], m[2]) : new RegExp(needle.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'))) : null; } catch (e) {}
  const d = delay === '*' ? null : parseInt(delay, 10) || 1000;
  let b = parseFloat(boost); if (!(b >= 0.001 && b <= 50)) b = 0.05;
  self.setInterval = new Proxy(self.setInterval, {
    apply(t, thisArg, args) {
      if ((d === null || Number(args[1]) === d) && (!re || re.test(String(args[0])))) args[1] = (Number(args[1]) || 0) * b;
      return Reflect.apply(t, thisArg, args);
    },
  });
}

// @resource prevent-fetch.js no-fetch-if.js
function sbPreventFetch(needle = '') {
  const parts = needle.split(/\s+/).filter(Boolean);
  const tests = parts.map((p) => {
    let key = 'url', val = p;
    const i = p.indexOf(':');
    if (i > 0 && /^[a-z]+$/.test(p.slice(0, i))) { key = p.slice(0, i); val = p.slice(i + 1); }
    const m = /^\/(.+)\/([gimsu]*)$/.exec(val);
    let re = null;
    try { re = m ? new RegExp(m[1], m[2]) : new RegExp(val.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')); } catch (e) {}
    return { key, re };
  });
  self.fetch = new Proxy(self.fetch, {
    apply(t, thisArg, args) {
      const req = args[0], init = args[1] || {};
      const props = { url: typeof req === 'string' ? req : (req && req.url) || String(req), method: init.method || (req && req.method) || 'GET' };
      const hit = tests.length > 0 && tests.every((x) => x.re && x.re.test(String(props[x.key] || '')));
      if (hit) return Promise.resolve(new Response('', { status: 200, statusText: 'OK' }));
      return Reflect.apply(t, thisArg, args);
    },
  });
}

// @resource prevent-xhr.js no-xhr-if.js
function sbPreventXhr(needle = '') {
  if (!needle) return;
  const m = /^\/(.+)\/([gimsu]*)$/.exec(needle.replace(/^url:/, ''));
  let re = null;
  try { re = needle ? (m ? new RegExp(m[1], m[2]) : new RegExp(needle.replace(/^url:/, '').replace(/[.*+?^${}()|[\]\\]/g, '\\$&'))) : null; } catch (e) {}
  const blocked = new WeakSet();
  const faked = new WeakSet();
  const open = XMLHttpRequest.prototype.open, sendFn = XMLHttpRequest.prototype.send;
  XMLHttpRequest.prototype.open = function (method, url, ...rest) {
    if (!re || re.test(String(url))) blocked.add(this); else blocked.delete(this);
    // A request object used again starts clean: the fake answer of the blocked one goes.
    if (faked.has(this)) {
      faked.delete(this);
      for (const k of ['readyState', 'status', 'statusText', 'responseText', 'response']) delete this[k];
    }
    return open.call(this, method, url, ...rest);
  };
  XMLHttpRequest.prototype.send = function (...args) {
    if (!blocked.has(this)) return sendFn.apply(this, args);
    const xhr = this;
    faked.add(xhr);
    Object.defineProperties(xhr, {
      readyState: { value: 4, configurable: true }, status: { value: 200, configurable: true },
      statusText: { value: 'OK', configurable: true }, responseText: { value: '', configurable: true }, response: { value: '', configurable: true },
    });
    setTimeout(() => {
      for (const type of ['readystatechange', 'load', 'loadend']) xhr.dispatchEvent(new Event(type));
    }, 1);
  };
}

// @resource addEventListener-defuser.js aeld.js prevent-addEventListener.js
function sbAeld(type = '', needle = '') {
  const toRe = (s) => {
    if (!s) return null;
    const m = /^\/(.+)\/([gimsu]*)$/.exec(s);
    try { return m ? new RegExp(m[1], m[2]) : new RegExp(s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')); } catch (e) { return null; }
  };
  if (!type && !needle) return;
  const typeRx = /^\/(.+)\/([gimsu]*)$/.test(type) ? toRe(type) : null;
  const fnRe = toRe(needle);
  const typeOk = (t) => !type || (typeRx ? typeRx.test(t) : t === type);
  EventTarget.prototype.addEventListener = new Proxy(EventTarget.prototype.addEventListener, {
    apply(t, thisArg, args) {
      let fnText = '';
      try { fnText = String(args[1]); } catch (e) {}
      if (typeOk(String(args[0])) && (!fnRe || fnRe.test(fnText))) return;
      return Reflect.apply(t, thisArg, args);
    },
  });
}

// @resource window.open-defuser.js nowoif.js no-window-open-if.js prevent-window-open.js
function sbNoWindowOpen(needle = '') {
  const not = needle.startsWith('!'); if (not) needle = needle.slice(1);
  const m = /^\/(.+)\/([gimsu]*)$/.exec(needle);
  let re = null;
  try { re = needle ? (m ? new RegExp(m[1], m[2]) : new RegExp(needle.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'))) : null; } catch (e) {}
  window.open = new Proxy(window.open, {
    apply(t, thisArg, args) {
      const url = String(args[0] || '');
      if ((re ? re.test(url) : true) !== not) return null;
      return Reflect.apply(t, thisArg, args);
    },
  });
}

// @resource remove-attr.js ra.js
function sbRemoveAttr(attrs = '', selector = '') {
  const list = attrs.split(/\s*\|\s*/).filter(Boolean);
  if (!list.length) return;
  const sel = selector || list.map((a) => '[' + CSS.escape(a) + ']').join(',');
  const run = () => {
    try { for (const el of document.querySelectorAll(sel)) for (const a of list) if (el.hasAttribute(a)) el.removeAttribute(a); } catch (e) {}
  };
  // Changes are handled when the page is idle (a page that puts the attribute back right away
  // must not lock up), as in uBlock.
  let queued = false;
  const later = () => {
    if (queued) return;
    queued = true;
    const go = () => { queued = false; run(); };
    if (self.requestIdleCallback) requestIdleCallback(go, { timeout: 67 }); else setTimeout(go, 16);
  };
  run();
  new MutationObserver(later).observe(document, { subtree: true, childList: true, attributes: true, attributeFilter: list });
  document.addEventListener('DOMContentLoaded', run, { once: true });
}

// @resource remove-class.js rc.js
function sbRemoveClass(classes = '', selector = '') {
  const list = classes.split(/\s*\|\s*/).filter(Boolean);
  if (!list.length) return;
  const sel = selector || list.map((c) => '.' + CSS.escape(c)).join(',');
  const run = () => {
    try {
      for (const el of document.querySelectorAll(sel)) for (const c of list) if (el.classList.contains(c)) el.classList.remove(c);
    } catch (e) {}
  };
  let queued = false;
  const later = () => {
    if (queued) return;
    queued = true;
    const go = () => { queued = false; run(); };
    if (self.requestIdleCallback) requestIdleCallback(go, { timeout: 67 }); else setTimeout(go, 16);
  };
  run();
  new MutationObserver(later).observe(document, { subtree: true, childList: true, attributes: true, attributeFilter: ['class'] });
  document.addEventListener('DOMContentLoaded', run, { once: true });
}

// @resource noeval.js silent-noeval.js noeval-silent.js
function sbNoEval() {
  window.eval = new Proxy(window.eval, { apply() { return undefined; } });
}

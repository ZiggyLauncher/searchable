// Shared helpers for Searchable's built-in pages: icons, messaging, theme, toast.
const ICONS = {
  plus: '<path d="M12 5v14M5 12h14"/>',
  minus: '<path d="M5 12h14"/>',
  close: '<path d="M7 7l10 10M17 7L7 17"/>',
  back: '<path d="M14.5 18l-6-6 6-6"/>',
  forward: '<path d="M9.5 18l6-6-6-6"/>',
  reload: '<path d="M19.5 12a7.5 7.5 0 1 1-2.2-5.3"/><path d="M19.5 4.5v4h-4"/>',
  stop: '<path d="M7 7l10 10M17 7L7 17"/>',
  star: '<path d="M12 3.8l2.5 5.1 5.6.8-4 4 .9 5.6-5-2.7-5 2.7.9-5.6-4-4 5.6-.8z"/>',
  starFill: '<path fill="currentColor" d="M12 3.8l2.5 5.1 5.6.8-4 4 .9 5.6-5-2.7-5 2.7.9-5.6-4-4 5.6-.8z"/>',
  download: '<path d="M12 4v11M7.5 10.5L12 15l4.5-4.5M5 19.5h14"/>',
  puzzle: '<path d="M9 5.5h2.2a1.8 1.8 0 1 1 3.6 0H17a1 1 0 0 1 1 1v2.7a1.8 1.8 0 1 1 0 3.6V17a1 1 0 0 1-1 1h-2.6a1.8 1.8 0 1 0-3.6 0H8a1 1 0 0 1-1-1v-2.4a1.8 1.8 0 1 0 0-3.6V6.5a1 1 0 0 1 1-1z"/>',
  menu: '<circle cx="6" cy="12" r="1.3" fill="currentColor" stroke="none"/><circle cx="12" cy="12" r="1.3" fill="currentColor" stroke="none"/><circle cx="18" cy="12" r="1.3" fill="currentColor" stroke="none"/>',
  search: '<circle cx="11" cy="11" r="6.5"/><path d="M16 16l4 4"/>',
  clock: '<circle cx="12" cy="12" r="8.5"/><path d="M12 7.5V12l3 2"/>',
  window: '<rect x="3.5" y="5" width="17" height="14" rx="3.5"/><path d="M3.5 9.5h17"/>',
  private: '<path d="M3.5 11h17M6.5 11l1.8-5.5h7.4l1.8 5.5"/><circle cx="7.5" cy="15.5" r="2.8"/><circle cx="16.5" cy="15.5" r="2.8"/><path d="M10.3 15.5h3.4"/>',
  print: '<path d="M7 9V4.5h10V9"/><rect x="4" y="9" width="16" height="7.5" rx="2.5"/><path d="M7.5 14h9v6h-9z"/>',
  shield: '<path d="M12 3.5l7 2.8v5c0 4.6-3 7.8-7 9.2-4-1.4-7-4.6-7-9.2v-5z"/>',
  shieldOff: '<path d="M12 3.5l7 2.8v5c0 4.6-3 7.8-7 9.2-4-1.4-7-4.6-7-9.2v-5z"/><path d="M4 4l16 16"/>',
  expand: '<path d="M4.5 9V4.5H9M19.5 9V4.5H15M4.5 15v4.5H9M19.5 15v4.5H15"/>',
  code: '<path d="M9 7.5L4.5 12 9 16.5M15 7.5l4.5 4.5-4.5 4.5"/>',
  gear: '<path d="M4 7.5h9M17 7.5h3M4 16.5h3M11 16.5h9"/><circle cx="15" cy="7.5" r="2"/><circle cx="9" cy="16.5" r="2"/>',
  power: '<path d="M12 3.5v8"/><path d="M6.6 7a7.5 7.5 0 1 0 10.8 0"/>',
  copy: '<rect x="8.5" y="8.5" width="11" height="11" rx="2.5"/><path d="M15.5 8.5V7a2.5 2.5 0 0 0-2.5-2.5H7A2.5 2.5 0 0 0 4.5 7v6A2.5 2.5 0 0 0 7 15.5h1.5"/>',
  sound: '<path d="M4.5 9.5h3.5l4.5-4v13l-4.5-4H4.5z"/><path d="M16 9.5a3.5 3.5 0 0 1 0 5M18.5 7a7 7 0 0 1 0 10"/>',
  mute: '<path d="M4.5 9.5h3.5l4.5-4v13l-4.5-4H4.5z"/><path d="M16.5 9.5l5 5M21.5 9.5l-5 5"/>',
  store: '<path d="M5.5 8.5h13l-1 11h-11z"/><path d="M9 8.5a3 3 0 0 1 6 0"/>',
  globe: '<circle cx="12" cy="12" r="8.5"/><path d="M3.5 12h17"/><path d="M12 3.5c2.4 2.4 3.4 5.4 3.4 8.5s-1 6.1-3.4 8.5c-2.4-2.4-3.4-5.4-3.4-8.5s1-6.1 3.4-8.5z"/>',
  lock: '<rect x="5.5" y="10.5" width="13" height="9.5" rx="2.5"/><path d="M8.5 10.5V8a3.5 3.5 0 0 1 7 0v2.5"/>',
  info: '<circle cx="12" cy="12" r="8.5"/><path d="M12 11v5M12 8h.01"/>',
  check: '<path d="M5 12.5l4.5 4.5L19 7.5"/>',
  sidebar: '<rect x="3.5" y="4.5" width="17" height="15" rx="3.5"/><path d="M9.5 4.5v15"/>',
  pause: '<path d="M9 6v12M15 6v12"/>',
  play: '<path d="M8 5.8v12.4a.8.8 0 0 0 1.2.7l9.6-6.2a.8.8 0 0 0 0-1.4L9.2 5.1A.8.8 0 0 0 8 5.8z"/>',
  trash: '<path d="M5 7h14M10 7V5h4v2M7 7l1 12.5h8L17 7"/>',
  edit: '<path d="M4.5 19.5h4l10-10-4-4-10 10z"/>',
  folder: '<path d="M3.5 7.5a2 2 0 0 1 2-2h4l2 2h7a2 2 0 0 1 2 2v7.5a2 2 0 0 1-2 2h-13a2 2 0 0 1-2-2z"/>',
  home: '<path d="M4.5 11l7.5-6.5 7.5 6.5v8.5h-5V14h-5v5.5h-5z"/>',
  bolt: '<path d="M13 3.5L5.5 13.5H12l-1 7 7.5-10H12z"/>',
  sun: '<circle cx="12" cy="12" r="4"/><path d="M12 2.5v2M12 19.5v2M2.5 12h2M19.5 12h2M5.3 5.3l1.4 1.4M17.3 17.3l1.4 1.4M5.3 18.7l1.4-1.4M17.3 6.7l1.4-1.4"/>',
  moon: '<path d="M19.5 14.5A8 8 0 0 1 9.5 4.5a8 8 0 1 0 10 10z"/>',
  key: '<circle cx="8" cy="15" r="4"/><path d="M11 12l8.5-8.5M16.5 6.5l2.5 2.5M14 9l2 2"/>',
  external: '<path d="M14 4.5h5.5V10M19.5 4.5L11 13M17 14v4.5a1 1 0 0 1-1 1H5.5a1 1 0 0 1-1-1V8a1 1 0 0 1 1-1H10"/>',
  upload: '<path d="M12 15V4M7.5 8.5L12 4l4.5 4.5M5 19.5h14"/>',
};

function icon(name, size = 16, sw = 1.7) {
  return `<svg class="i" width="${size}" height="${size}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="${sw}" stroke-linecap="round" stroke-linejoin="round">${ICONS[name] || ''}</svg>`;
}

const HOST = window.chrome && window.chrome.webview;
function send(msg) { if (HOST) HOST.postMessage(msg); }
function onMessage(fn) { if (HOST) HOST.addEventListener('message', (e) => fn(e.data || {})); }
// Tells the browser this page is ready, repeating until it confirms (early messages can be lost
// while the engine is still starting up).
let readyAcked = false;
onMessage((m) => { if (m.t === 'ack') readyAcked = true; });
function sendReady() {
  let tries = 0;
  send({ c: 'ready' });
  const t = setInterval(() => {
    if (readyAcked || ++tries > 25) { clearInterval(t); return; }
    send({ c: 'ready' });
  }, 300);
}
function setTheme(dark) { document.documentElement.dataset.theme = dark ? 'dark' : 'light'; }
function esc(s) {
  return String(s == null ? '' : s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
}
function hostOf(url) {
  try { return new URL(url).hostname.replace(/^www\./, ''); } catch (_) { return ''; }
}
function originOf(url) {
  try { const u = new URL(url); return u.protocol.startsWith('http') ? u.origin : ''; } catch (_) { return ''; }
}
// Account avatar: chosen picture, else Google photo, else initial on the account color.
function acctAvatar(a, size) {
  const letter = esc((Array.from(((a && (a.name || a.email)) || '?').trim())[0] || '?').toUpperCase());
  const src = a && (a.picture || a.photo);
  const color = (a && /^#[0-9a-f]{6}$/i.test(a.color || '')) ? a.color : '#6e6e73';
  const img = src ? '<img src="' + esc(src) + '" referrerpolicy="no-referrer" alt="" onerror="this.remove()">' : '';
  return '<span class="acct-av" style="width:' + size + 'px;height:' + size + 'px;font-size:' + Math.round(size * 0.44) + 'px;background:' + color + '"><span>' + letter + '</span>' + img + '</span>';
}
function avatar(url, title, icon) {
  const letter = esc(Array.from((hostOf(url) || title || '?').trim())[0] || '?');
  const o = originOf(url);
  const src = icon || (o ? o + '/favicon.ico' : '');
  const img = src ? `<img src="${esc(src)}" alt="" onerror="this.remove()" onload="this.parentNode.classList.add('has-img')">` : '';
  return `<div class="avatar"><span>${letter}</span>${img}</div>`;
}
let toastTimer = 0;
function toast(text) {
  let t = document.getElementById('toast');
  if (!t) { t = document.createElement('div'); t.id = 'toast'; document.body.appendChild(t); }
  t.textContent = text;
  t.classList.add('show');
  clearTimeout(toastTimer);
  toastTimer = setTimeout(() => t.classList.remove('show'), 3200);
}
document.addEventListener('DOMContentLoaded', () => {
  document.querySelectorAll('[data-icon]').forEach((el) => {
    el.insertAdjacentHTML('afterbegin', icon(el.dataset.icon, +(el.dataset.size || 16)));
  });
});
// Custom tooltips: native "title" tooltips are replaced by themed ones. The toolbar renders them
// in a popup window below itself (window.TIP_HOST), other pages draw them in place.
(function () {
  const conv = (el) => {
    const t = el.getAttribute('title');
    if (t === null) return;
    // Screen readers keep the name the tooltip had (icon-only buttons have no other).
    if (t && !el.hasAttribute('aria-label')) el.setAttribute('aria-label', t);
    el.removeAttribute('title');
    if ((el.dataset.tip || '') === t) return;
    if (t) el.dataset.tip = t; else delete el.dataset.tip;
    if (el === cur && shown) show(el);
  };
  const scan = (n) => {
    if (n.nodeType !== 1) return;
    if (n.hasAttribute('title')) conv(n);
    n.querySelectorAll('[title]').forEach(conv);
  };
  let cur = null, timer = 0, shown = false, lastHide = 0, box = null, blocked = null;
  new MutationObserver((ms) => {
    for (const m of ms) {
      if (m.type === 'attributes') conv(m.target);
      else m.addedNodes.forEach(scan);
    }
  }).observe(document.documentElement, { subtree: true, childList: true, attributes: true, attributeFilter: ['title'] });
  scan(document.documentElement);
  document.addEventListener('DOMContentLoaded', () => scan(document.documentElement));
  function show(el) {
    const text = el.dataset.tip;
    // (None while something is being dragged.)
    if (!text || !el.isConnected || (window.noTips && window.noTips())) { hide(); return; }
    const r = el.getBoundingClientRect();
    shown = true;
    if (window.TIP_HOST) {
      const side = el.closest('[data-tip-side]');
      const s = side ? side.dataset.tipSide : '';
      if (s === 'right') send({ c: 'tip', text, x: r.right + 8, y: r.top + r.height / 2, align: 'right' });
      else if (s === 'left') send({ c: 'tip', text, x: r.left - 8, y: r.top + r.height / 2, align: 'left' });
      else send({ c: 'tip', text, x: r.left + r.width / 2, y: r.bottom + 6 });
      return;
    }
    if (!box) { box = document.createElement('div'); box.id = 'sb-tip'; }
    if (!box.isConnected) document.body.appendChild(box);
    box.textContent = text;
    box.classList.remove('show');
    const bw = box.offsetWidth, bh = box.offsetHeight;
    let x = Math.round(r.left + r.width / 2 - bw / 2), y = Math.round(r.bottom + 8);
    x = Math.max(6, Math.min(x, innerWidth - bw - 6));
    if (y + bh > innerHeight - 6) y = Math.max(6, Math.round(r.top - bh - 8));
    box.style.left = x + 'px'; box.style.top = y + 'px';
    void box.offsetWidth;
    box.classList.add('show');
  }
  function hide() {
    clearTimeout(timer);
    if (!shown) return;
    shown = false; lastHide = performance.now();
    if (window.TIP_HOST) send({ c: 'tipHide' });
    else if (box) box.classList.remove('show');
  }
  document.addEventListener('mouseover', (e) => {
    const el = e.target.closest ? e.target.closest('[data-tip]') : null;
    if (el === cur) return;
    cur = el;
    if (el !== blocked) blocked = null;
    clearTimeout(timer);
    if (!el || el === blocked) { hide(); return; }
    const warm = shown || performance.now() - lastHide < 500;
    if (shown) hide();
    timer = setTimeout(() => { if (cur === el) show(el); }, warm ? 40 : 600);
  }, true);
  const off = () => { blocked = cur; hide(); };
  document.addEventListener('mousedown', off, true);
  document.addEventListener('wheel', off, { capture: true, passive: true });
  document.addEventListener('keydown', off, true);
  document.documentElement.addEventListener('mouseleave', () => { cur = null; hide(); });
  window.addEventListener('blur', () => { cur = null; hide(); });
})();
onMessage((m) => {
  if (m.t === 'theme') setTheme(m.dark);
  else if (m.t === 'toast') toast(m.text);
});

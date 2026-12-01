//! Browser state and logic. Everything runs on the UI thread. WebView2 and Win32 callbacks only
//! enqueue events via `dispatch`; events are processed one at a time with exclusive access to
//! `App`, which keeps re-entrancy simple and safe.

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet, VecDeque};
use std::path::PathBuf;
use std::rc::Rc;
use std::sync::mpsc::Receiver;
use std::time::{Duration, Instant};

use serde_json::{Value, json};
use webview2_com::Microsoft::Web::WebView2::Win32::*;
use webview2_com::*;
use windows::Win32::Foundation::{HWND, LPARAM, POINT, RECT, WPARAM};
use windows::Win32::Graphics::Gdi::{
    ClientToScreen, GetMonitorInfoW, InvalidateRect, MONITOR_DEFAULTTONEAREST, MONITORINFO, MonitorFromPoint,
    MonitorFromWindow,
};
use windows::Win32::UI::Input::KeyboardAndMouse::{
    GetAsyncKeyState, GetKeyState, ReleaseCapture, VK_CONTROL, VK_LBUTTON, VK_MBUTTON, VK_MENU, VK_RBUTTON, VK_SHIFT,
};
use windows::Win32::UI::WindowsAndMessaging::*;
use windows::core::{BOOL, HSTRING, Interface, w};

use crate::bg::BgMsg;
use crate::store::{Bookmarks, History, SessTab, SessWindow, Settings};
use crate::util::*;
use crate::{blocker, ext, import, store, sys, win, wv};

/// Height of the browser toolbar (tabs row + navigation row) in CSS pixels.
const UI_BASE: f64 = 82.0;
/// Height of the bookmarks bar row.
const BAR_H: f64 = 30.0;
/// Width of the bookmarks sidebar (CSS px).
const SIDE_W: f64 = 48.0;
const ZOOMS: &[f64] = &[0.25, 0.33, 0.5, 0.67, 0.75, 0.8, 0.9, 1.0, 1.1, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0, 4.0, 5.0];

/// Injected into every web page: tells the browser when a link is opened with middle-click or
/// Ctrl+click so the new tab opens in the background (like other browsers).
const TAB_JS: &str = r#"(()=>{try{const w=window.chrome&&chrome.webview;if(!w||window.top!==window)return;
const h=e=>{if(!e.isTrusted)return;const a=e.target&&e.target.closest&&e.target.closest('a[href]');if(!a)return;
if(e.button===1||((e.ctrlKey||e.metaKey)&&e.button===0))w.postMessage({hint:'bg'});};
addEventListener('auxclick',h,true);addEventListener('click',h,true);
let typed=false;addEventListener('input',e=>{if(typed)return;const t=e.target;if(t&&(t.isContentEditable||/^(TEXTAREA|SELECT)$/.test(t.tagName)||(t.tagName==='INPUT'&&!/^(password|search|checkbox|radio|range|color|button|submit)$/i.test(t.type||'')))){typed=true;w.postMessage({dirty:true});}},true);
addEventListener('click',e=>{if(!e.isTrusted||!e.altKey||e.ctrlKey||e.shiftKey||e.metaKey||e.button!==0)return;const a=e.target&&e.target.closest&&e.target.closest('a[href]');
if(!a||!/^https?:/i.test(a.href))return;e.preventDefault();e.stopImmediatePropagation();w.postMessage({glance:a.href});},true);
const sn=()=>{try{const q=s=>{const e=document.querySelector(s);return e&&(e.content||'').replace(/\s+/g,' ').trim();};
let n=q('meta[name="apple-mobile-web-app-title"]')||q('meta[name="application-name"]')||q('meta[property="og:site_name"]')||q('meta[name="og:site_name"]');
if(n)n=n.replace(/\s*\([^)]*\)\s*$/,'').trim();
if(n&&n.length<=24)w.postMessage({site:n});}catch(_){}};
if(document.readyState==='loading')document.addEventListener('DOMContentLoaded',sn,{once:true});else sn();
if(HTMLScriptElement.supports&&HTMLScriptElement.supports('speculationrules')){const add=()=>{try{const s=document.createElement('script');s.type='speculationrules';
s.textContent=JSON.stringify({prefetch:[{source:'document',where:{and:[{href_matches:'/*'},{not:{selector_matches:'[href*="logout" i],[href*="logoff" i],[href*="signout" i],[href*="sign-out" i],[href*="log-out" i],[href*="delete" i],[href*="remove" i],[href*="unsubscribe" i],[rel~="nofollow"],[download]'}}]},eagerness:'moderate'}]});
(document.head||document.documentElement).appendChild(s);}catch(_){}};if(document.readyState==='loading')document.addEventListener('DOMContentLoaded',add,{once:true});else add();}
}catch(_){}})();"#;

/// Chrome Web Store / Edge Add-ons pages: their own install buttons only work in Chrome/Edge, so
/// they are relabelled and wired to Searchable's installer (the host checks the page's origin).
const STORE_JS: &str = r#"(()=>{try{const w=window.chrome&&chrome.webview;if(!w||window.top!==window)return;
const h=location.hostname,cws=h==='chromewebstore.google.com',edge=h==='microsoftedge.microsoft.com';if(!cws&&!edge)return;
const idOf=s=>{const m=String(s||'').match(/(?:^|[^a-z])([a-p]{32})(?![a-z])/);return m?m[1]:null;};
const relabel=b=>{const tw=document.createTreeWalker(b,NodeFilter.SHOW_TEXT);let n;while((n=tw.nextNode())){n.nodeValue=n.nodeValue.replace(/Chrome|Microsoft Edge/g,'Searchable').replace(/^\s*Get\s*$/,'Add to Searchable');}};
const wire=(b,getId)=>{if(b.dataset.sbStore)return;b.dataset.sbStore='1';relabel(b);b.disabled=false;b.removeAttribute('disabled');b.removeAttribute('aria-disabled');
b.addEventListener('click',e=>{e.preventDefault();e.stopImmediatePropagation();const id=getId();if(id)w.postMessage({storeInstall:id});},true);};
const scan=()=>{for(const b of document.querySelectorAll('button,a[role=button]')){if(b.dataset.sbStore)continue;const t=b.textContent.trim();
if(cws&&/^(Add to Chrome|Remove from Chrome)$/.test(t)){wire(b,()=>idOf(location.pathname));}
else if(cws&&t==='Install Chrome'){let e=b;for(let i=0;i<6&&e.parentElement;i++){e=e.parentElement;if(/Switch to Chrome/.test(e.textContent)){e.style.display='none';break;}}b.dataset.sbStore='1';}
else if(edge&&/^(Get|Remove)$/.test(t)){wire(b,()=>{let e=b;if(idOf(b.id))return idOf(b.id);for(let i=0;i<8&&e;i++,e=e.parentElement){const a=e.querySelector&&e.querySelector('a[href*="/addons/detail/"]');if(a)return idOf(a.getAttribute('href').split(/[?#]/)[0]);}return idOf(location.pathname.split('/').pop());});}}};
new MutationObserver(scan).observe(document,{childList:true,subtree:true});if(document.readyState!=='loading')scan();else document.addEventListener('DOMContentLoaded',scan,{once:true});
}catch(_){}})();"#;

/// Runs after TAB_JS and STORE_JS have kept their own reference: websites don't see the
/// engine's `chrome.webview` object (real Chromium browsers have none, and bot checks look for
/// it). Searchable's own pages and its error pages keep it.
const HIDE_JS: &str = r#"(()=>{try{const p=location.protocol;if(p==='searchable:'||p==='chrome-error:'||((p==='about:'||p==='data:')&&window.top===window))return;
const c=window.chrome;if(c&&Object.prototype.hasOwnProperty.call(c,'webview'))delete c.webview;}catch(_){}})();"#;

/// Websites' hover boxes ("title" tooltips) drawn in Searchable's style instead of the native
/// ones. The attribute is taken off only while the pointer is on the element, then put back.
const TIP_JS: &str = r#"(()=>{try{if(location.protocol==='searchable:')return;
let cur=null,saved=null,timer=0,host=null,box=null,shown=false,lastHide=0,mx=0,my=0;
const mk=()=>{host=document.createElement('sb-tooltip');host.style.cssText='all:initial;position:fixed;left:0;top:0;width:0;height:0;z-index:2147483647;pointer-events:none;';
const sr=host.attachShadow({mode:'closed'});sr.innerHTML='<style>div{position:fixed;left:0;top:0;box-sizing:border-box;max-width:320px;padding:6px 10px;border-radius:9px;font:12px/1.35 "Segoe UI Variable Text","Segoe UI",system-ui,sans-serif;letter-spacing:normal;text-align:left;white-space:pre-line;overflow-wrap:anywhere;background:#fff;color:#1d1d1f;box-shadow:0 0 0 1px rgba(0,0,0,.1),0 8px 24px rgba(0,0,0,.18);opacity:0;transform:translateY(-3px);transition:opacity .12s,transform .14s cubic-bezier(.2,.8,.3,1)}div.s{opacity:1;transform:none}@media (prefers-color-scheme:dark){div{background:#1c1c1e;color:#f5f5f7;box-shadow:0 0 0 1px rgba(255,255,255,.13),0 8px 24px rgba(0,0,0,.5)}}</style><div></div>';box=sr.lastChild;};
const hide=()=>{clearTimeout(timer);if(shown){shown=false;lastHide=performance.now();box.className='';const h=host;setTimeout(()=>{if(!shown&&h.isConnected)h.remove();},160);}};
const show=t=>{if(!host)mk();if(!host.isConnected)document.documentElement.appendChild(host);box.textContent=t.length>600?t.slice(0,600)+'…':t;box.className='';
const w=box.offsetWidth,h=box.offsetHeight,vw=document.documentElement.clientWidth||innerWidth,vh=document.documentElement.clientHeight||innerHeight;
let x=mx+2,y=my+22;if(x+w>vw-4)x=Math.max(4,vw-w-4);if(y+h>vh-4)y=Math.max(4,my-h-10);box.style.left=x+'px';box.style.top=y+'px';void box.offsetWidth;box.className='s';shown=true;};
const leave=()=>{clearTimeout(timer);if(cur&&saved!==null&&!cur.hasAttribute('title'))cur.setAttribute('title',saved);cur=null;saved=null;hide();};
addEventListener('mousemove',e=>{mx=e.clientX;my=e.clientY;},{capture:true,passive:true});
addEventListener('mouseover',e=>{const t=e.target;if(!t||!t.closest)return;mx=e.clientX;my=e.clientY;const el=t.closest('[title]');
if(cur&&cur.contains(t)&&(!el||el===cur||!cur.contains(el)))return;leave();if(!el||/^(IFRAME|FRAME|OBJECT|EMBED)$/.test(el.tagName))return;const v=el.getAttribute('title');if(!v||!v.trim())return;
cur=el;saved=v;el.removeAttribute('title');const warm=performance.now()-lastHide<500;timer=setTimeout(()=>{if(cur===el)show(v);},warm?40:600);},true);
addEventListener('mouseout',e=>{if(!e.relatedTarget)leave();},true);
const off=()=>{clearTimeout(timer);hide();};
addEventListener('mousedown',off,true);addEventListener('keydown',off,true);addEventListener('wheel',off,{capture:true,passive:true});addEventListener('scroll',off,{capture:true,passive:true});
addEventListener('blur',leave);addEventListener('pagehide',leave);
}catch(_){}})();"#;

// ---------------------------------------------------------------------------------------------
// Event queue
// ---------------------------------------------------------------------------------------------

pub enum Ev {
    Start(Vec<String>),
    Layout(HWND),
    Moved(HWND),
    Activated(HWND, bool, HWND),
    FocusWin(HWND),
    CloseWindow(HWND),
    PopupDeactivated(HWND),
    SystemTheme,
    Timer(usize),
    Bg,
    Remote(Vec<String>),
    EnvReady(Option<ICoreWebView2Environment>),
    UiCreated(u64, Option<ICoreWebView2Controller>),
    PopupCreated(u64, Option<ICoreWebView2Controller>),
    ExtPopupCreated(u64, Option<ICoreWebView2Controller>, String),
    ExtPopupSize(u64, String),
    ExtPopupClose(u64),
    /// (window, tab, creation number, controller)
    TabCreated(u64, u64, u32, Option<ICoreWebView2Controller>),
    UiMsg(u64, String),
    PopupMsg(u64, String),
    TabMsg(u64, u64, String, String),
    NavStarting(u64, u64, String),
    NavCompleted(u64, u64, bool),
    TabChanged(u64, u64),
    Fullscreen(u64, u64),
    NewWindow(u64, u64, ICoreWebView2NewWindowRequestedEventArgs, ICoreWebView2Deferral, String),
    CloseRequested(u64),
    ProcessFailed(u64, u64, i32),
    Command(u64, Cmd),
    TabCommand(u64, Cmd),
    TabFocus(u64),
    UiFocus(u64),
    ExtList(Option<ICoreWebView2BrowserExtensionList>),
    ExtAdded(std::result::Result<String, String>, PathBuf),
    ExtChanged(String),
    ExtFolder(Option<PathBuf>),
    AcctHelper(String, Option<ICoreWebView2Controller>),
    AcctInfo(String, String),
    Suspended(u64, u64, bool),
    DownloadStarted(u64, u64, ICoreWebView2DownloadOperation),
    /// The engine tried to show its own downloads screen (closed already) in this window/tab.
    EngineDownloads(u64, u64),
    /// The real Chromium version under the engine ("" if it couldn't be read).
    ChromiumVersion(String),
    /// A page's icon picture: window, tab, host, icon address, data URL ("" if none), keep it.
    IconData(u64, u64, String, String, String, bool),
    DownloadChanged(u64, bool),
    ContextMenu(u64, u64, ICoreWebView2ContextMenuRequestedEventArgs, ICoreWebView2Deferral),
    StatusText(u64, String),
    FindCount(u64),
    /// Glance header/backdrop action: 0 close, 1 open as tab, 2 copy link, 9 resized.
    Glance(u8),
    GlanceCreated(u64, Option<ICoreWebView2Controller>),
    /// Windows is shutting down or signing out: save everything now.
    EndSession,
    ScriptDialog(u64, ICoreWebView2ScriptDialogOpeningEventArgs, ICoreWebView2Deferral),
    Permission(u64, ICoreWebView2PermissionRequestedEventArgs, ICoreWebView2Deferral),
    BasicAuth(u64, ICoreWebView2BasicAuthenticationRequestedEventArgs, ICoreWebView2Deferral),
    ExternalUri(u64, ICoreWebView2LaunchingExternalUriSchemeEventArgs, ICoreWebView2Deferral),
    PrintPdf(u64, Value, Option<PathBuf>),
    PrintDone(String),
}

/// A page request waiting for the user's answer in a Searchable box (the page waits on the
/// deferral until it is answered).
enum Pending {
    Dialog(u64, ICoreWebView2ScriptDialogOpeningEventArgs, ICoreWebView2Deferral),
    Permission(u64, ICoreWebView2PermissionRequestedEventArgs, ICoreWebView2Deferral),
    Auth(u64, ICoreWebView2BasicAuthenticationRequestedEventArgs, ICoreWebView2Deferral),
    External(u64, ICoreWebView2LaunchingExternalUriSchemeEventArgs, ICoreWebView2Deferral),
    /// Closing Searchable (a window, or everything) while downloads are running.
    Quit { win: u64, all: bool, count: usize },
    /// A page stopped responding: wait or reload.
    Unresponsive(u64),
}

impl Pending {
    /// The tab asking (0 for Searchable's own questions, which belong to no tab).
    fn tab(&self) -> u64 {
        match self {
            Pending::Dialog(t, ..) | Pending::Permission(t, ..) | Pending::Auth(t, ..) | Pending::External(t, ..) => *t,
            Pending::Quit { .. } => 0,
            Pending::Unresponsive(t) => *t,
        }
    }
    /// Answers the request: `accept` with the box's field values, or a cancel/deny.
    fn resolve(self, accept: bool, values: &Value) {
        unsafe {
            match self {
                Pending::Dialog(_, a, d) => {
                    if accept {
                        if let Some(v) = values["text"].as_str() {
                            let _ = a.SetResultText(&HSTRING::from(v));
                        }
                        let _ = a.Accept();
                    }
                    let _ = d.Complete();
                }
                Pending::Permission(_, a, d) => {
                    if let Ok(a3) = a.cast::<ICoreWebView2PermissionRequestedEventArgs3>() {
                        // Remember real answers; a dismissed box asks again next time.
                        let _ = a3.SetSavesInProfile(values["save"].as_bool().unwrap_or(true));
                    }
                    if let Ok(a2) = a.cast::<ICoreWebView2PermissionRequestedEventArgs2>() {
                        let _ = a2.SetHandled(true);
                    }
                    let _ = a.SetState(if accept { COREWEBVIEW2_PERMISSION_STATE_ALLOW } else { COREWEBVIEW2_PERMISSION_STATE_DENY });
                    let _ = d.Complete();
                }
                Pending::Auth(_, a, d) => {
                    if accept {
                        if let Ok(r) = a.Response() {
                            let _ = r.SetUserName(&HSTRING::from(values["user"].as_str().unwrap_or("")));
                            let _ = r.SetPassword(&HSTRING::from(values["pass"].as_str().unwrap_or("")));
                        }
                    } else {
                        let _ = a.SetCancel(true);
                    }
                    let _ = d.Complete();
                }
                Pending::External(_, a, d) => {
                    let uri = get_str(|p| a.Uri(p));
                    let _ = a.SetCancel(true);
                    let _ = d.Complete();
                    if accept {
                        sys::open_external(&uri);
                    }
                }
                // Handled by the "boxBtn" message (they need the app).
                Pending::Quit { .. } | Pending::Unresponsive(_) => {}
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum GlanceAnim {
    Open,
    Close,
    /// Growing into the page area before becoming a tab.
    Expand,
}

/// A link previewed over the page (Alt+click), see win::create_glance.
struct Glance {
    win: u64,
    hwnd: HWND,
    dim: HWND,
    tab: Tab,
    private: bool,
}

/// A right-click menu waiting for the user's choice (the page waits on the deferral).
struct CtxPending {
    args: ICoreWebView2ContextMenuRequestedEventArgs,
    deferral: ICoreWebView2Deferral,
    tab: u64,
    link: String,
    selection: String,
}

thread_local! {
    static APP: RefCell<Option<App>> = const { RefCell::new(None) };
    static QUEUE: RefCell<VecDeque<Ev>> = RefCell::new(VecDeque::new());
    static DEFERRED: RefCell<Vec<Box<dyn FnOnce()>>> = RefCell::new(Vec::new());
    static DARK: Cell<bool> = const { Cell::new(true) };
    static FS_WINS: RefCell<HashSet<u64>> = RefCell::new(HashSet::new());
    /// Hosts whose invalid certificate the user chose to accept (this session only).
    static CERT_ALLOW: RefCell<HashSet<String>> = RefCell::new(HashSet::new());
    /// Pages whose Esc key is Searchable's: the front page of a window with an open menu or in
    /// F11 full screen, and the Glance.
    static ESC_TABS: RefCell<HashSet<u64>> = RefCell::new(HashSet::new());
}

pub fn install(app: App) {
    APP.with(|a| *a.borrow_mut() = Some(app));
}

pub fn uninstall() -> Option<App> {
    APP.with(|a| a.borrow_mut().take())
}

pub fn is_dark() -> bool {
    DARK.with(|d| d.get())
}

/// Queues an event and processes the queue if the app isn't already busy.
pub fn dispatch(ev: Ev) {
    QUEUE.with(|q| q.borrow_mut().push_back(ev));
    pump();
}

/// Runs `f` after the current event finishes (used for modal OS loops like window dragging).
fn defer(f: impl FnOnce() + 'static) {
    DEFERRED.with(|d| d.borrow_mut().push(Box::new(f)));
}

pub fn pump() {
    loop {
        let busy = APP.with(|a| {
            let Ok(mut guard) = a.try_borrow_mut() else { return true };
            let Some(app) = guard.as_mut() else { return true };
            loop {
                let ev = QUEUE.with(|q| q.borrow_mut().pop_front());
                match ev {
                    Some(ev) => app.handle(ev),
                    None => break,
                }
            }
            app.flush();
            false
        });
        if busy {
            return;
        }
        let deferred: Vec<Box<dyn FnOnce()>> = DEFERRED.with(|d| std::mem::take(&mut *d.borrow_mut()));
        if deferred.is_empty() {
            if QUEUE.with(|q| q.borrow().is_empty()) {
                return;
            }
            continue;
        }
        for f in deferred {
            f();
        }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Cmd {
    NewTab,
    CloseTab,
    ReopenTab,
    NextTab,
    PrevTab,
    TabIndex(usize),
    LastTab,
    FocusAddress,
    NewWindow,
    NewPrivate,
    Bookmark,
    History,
    Downloads,
    Bookmarks,
    Settings,
    Fullscreen,
    Reload,
    Back,
    Forward,
    Find,
    Print,
    ZoomIn,
    ZoomOut,
    ZoomReset,
    Escape,
    DevTools,
    /// Show the next waiting page box (internal).
    NextPending,
    /// Show or hide the bookmarks (Ctrl+Shift+B).
    ToggleBookmarks,
}

fn accel_cmd(win: u64, vk: u32, ctrl: bool, shift: bool, alt: bool, from_ui: bool) -> Option<Cmd> {
    use Cmd::*;
    let key = |c: char| vk == c as u32;
    if ctrl && !alt {
        if key('B') && shift {
            return Some(ToggleBookmarks);
        }
        if key('T') {
            return Some(if shift { ReopenTab } else { NewTab });
        }
        if key('W') || vk == 0x73 {
            return Some(CloseTab);
        }
        if key('N') {
            return Some(if shift { NewPrivate } else { NewWindow });
        }
        if vk == 0x09 {
            return Some(if shift { PrevTab } else { NextTab });
        }
        if vk == 0x22 {
            return Some(NextTab);
        }
        if vk == 0x21 {
            return Some(PrevTab);
        }
        if (0x31..=0x38).contains(&vk) && !shift {
            return Some(TabIndex((vk - 0x31) as usize));
        }
        if vk == 0x39 && !shift {
            return Some(LastTab);
        }
        if key('L') || key('K') || key('E') {
            return Some(FocusAddress);
        }
        if key('D') && !shift {
            return Some(Bookmark);
        }
        if key('H') {
            return Some(History);
        }
        if key('J') {
            return Some(Downloads);
        }
        if key('O') && shift {
            return Some(Bookmarks);
        }
        if vk == 0xBC {
            return Some(Settings);
        }
        if key('F') && !shift {
            return Some(Find);
        }
        if key('P') && !shift {
            return Some(Print);
        }
        if from_ui {
            if key('R') {
                return Some(Reload);
            }
            if vk == 0xBB || vk == 0x6B {
                return Some(ZoomIn);
            }
            if vk == 0xBD || vk == 0x6D {
                return Some(ZoomOut);
            }
            if key('0') || vk == 0x60 {
                return Some(ZoomReset);
            }
        }
        return None;
    }
    if alt && !ctrl {
        if key('D') {
            return Some(FocusAddress);
        }
        if from_ui && vk == 0x25 {
            return Some(Back);
        }
        if from_ui && vk == 0x27 {
            return Some(Forward);
        }
        return None;
    }
    if !ctrl && !alt {
        match vk {
            0x75 => return Some(FocusAddress), // F6
            0x7A => return Some(Fullscreen),   // F11
            0x74 if from_ui => return Some(Reload),
            0x7B if from_ui => return Some(DevTools),
            0x1B if FS_WINS.with(|f| f.borrow().contains(&win)) => return Some(Escape),
            _ => {}
        }
    }
    None
}

/// `id` is the window id for the toolbar, the tab id for page content.
fn accel_handler(id: u64, from_ui: bool) -> ICoreWebView2AcceleratorKeyPressedEventHandler {
    AcceleratorKeyPressedEventHandler::create(Box::new(move |_, args| {
        let Some(args) = args else { return Ok(()) };
        unsafe {
            let mut kind = COREWEBVIEW2_KEY_EVENT_KIND::default();
            args.KeyEventKind(&mut kind)?;
            if kind != COREWEBVIEW2_KEY_EVENT_KIND_KEY_DOWN && kind != COREWEBVIEW2_KEY_EVENT_KIND_SYSTEM_KEY_DOWN {
                return Ok(());
            }
            let mut vk = 0u32;
            args.VirtualKey(&mut vk)?;
            let ctrl = GetKeyState(VK_CONTROL.0 as i32) < 0;
            let shift = GetKeyState(VK_SHIFT.0 as i32) < 0;
            let alt = GetKeyState(VK_MENU.0 as i32) < 0;
            let esc_ours = !from_ui && ESC_TABS.with(|e| e.borrow().contains(&id));
            let cmd = if from_ui { accel_cmd(id, vk, ctrl, shift, alt, true) } else if vk == 0x1B && esc_ours && !ctrl && !alt {
                Some(Cmd::Escape)
            } else {
                accel_cmd(0, vk, ctrl, shift, alt, false)
            };
            if let Some(cmd) = cmd {
                args.SetHandled(true)?;
                let mut status = COREWEBVIEW2_PHYSICAL_KEY_STATUS::default();
                let _ = args.PhysicalKeyStatus(&mut status);
                let repeat = status.WasKeyDown.as_bool();
                let repeatable = matches!(cmd, Cmd::NextTab | Cmd::PrevTab | Cmd::ZoomIn | Cmd::ZoomOut);
                if !repeat || repeatable {
                    dispatch(if from_ui { Ev::Command(id, cmd) } else { Ev::TabCommand(id, cmd) });
                }
            }
        }
        Ok(())
    }))
}

// ---------------------------------------------------------------------------------------------
// State
// ---------------------------------------------------------------------------------------------

#[derive(Clone)]
pub struct Wv {
    pub ctrl: ICoreWebView2Controller,
    pub wv: ICoreWebView2,
}

impl Wv {
    fn close(&self) {
        unsafe {
            let _ = self.ctrl.Close();
        }
    }
}

pub struct Tab {
    id: u64,
    view: Option<Wv>,
    creating: bool,
    url: String,
    title: String,
    favicon: String,
    loading: bool,
    back: bool,
    fwd: bool,
    audible: bool,
    muted: bool,
    suspended: bool,
    crashed: bool,
    last_active: Instant,
    pending_url: Option<String>,
    new_window: Option<(ICoreWebView2NewWindowRequestedEventArgs, ICoreWebView2Deferral)>,
    top_url: Rc<RefCell<String>>,
    blocked: Rc<Cell<u32>>,
    bg_hint: Option<Instant>,
    opener: Option<u64>,
    recorded: String,
    /// Ids of per-page scripts (ad blocker scriptlets/CSS) registered for the current navigation.
    scripts: Rc<RefCell<Vec<String>>>,
    nav_start: Option<Instant>,
    /// Opened from the new tab page: Back returns there (the engine drops that entry).
    from_newtab: bool,
    /// After going Back to the new tab page that way: where Forward leads.
    newtab_fwd: Option<String>,
    /// Account (WebView2 profile) of this tab.
    profile: String,
    /// Number of the last view creation started for this tab (older results are dropped).
    view_no: u32,
    /// The page has text typed into it (it is not unloaded in the background).
    form_dirty: bool,
    /// Icon the engine reported when this tab started loading another site: it keeps reporting
    /// it for pages without an icon of their own, so it is ignored until a different one comes.
    stale_icon: String,
    /// The site `stale_icon` belongs to (on that site it is the page's own icon).
    stale_site: String,
    /// The site of the icon the tab shows.
    icon_site: String,
    /// When the page was last reloaded after its renderer crashed.
    crash_reload: Option<Instant>,
    /// The icon address whose picture `favicon` holds.
    icon_uri: String,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum PopupKind {
    None,
    Menu,
    Accounts,
    BookmarkBox,
    AccountEdit,
    Ghost,
    /// Tooltip for a toolbar control.
    Tip,
    Downloads,
    Context,
    /// Page dialog / permission / sign-in / open-app box.
    Box,
    Find,
    Print,
    TabMenu(u64),
    Ext,
    Suggest,
}

struct Popup {
    /// Currently a focusable popup (text fields), so it must hand focus back when it closes.
    active: bool,
    hwnd: HWND,
    view: Option<Wv>,
    ready: bool,
    kind: PopupKind,
    visible: bool,
    anchor: (i32, i32),
    align_right: bool,
    /// Tooltips: 0 centered below the anchor, 1 to its right, 2 to its left.
    tip_side: u8,
    /// Last content size (CSS px), to re-place the popup when the window moves.
    size: (f64, f64),
    /// Outside clicks are being watched for what is shown (set once per shown content).
    watched: bool,
    /// Number of the toolbar request this popup answers (0: not opened by the toolbar).
    ui_seq: u64,
    /// A page's question shown without taking keyboard focus (the user may be typing).
    passive: bool,
}

struct ExtPopup {
    hwnd: HWND,
    view: Option<Wv>,
}

struct Fs {
    style: i32,
    placement: WINDOWPLACEMENT,
    html: bool,
}

pub struct Win {
    id: u64,
    hwnd: HWND,
    private: bool,
    /// Account (WebView2 profile) of this window.
    profile: String,
    ui: Option<Wv>,
    ui_ready: bool,
    ui_creating: bool,
    popup: Popup,
    ext_popup: Option<ExtPopup>,
    ext_anchor: (i32, i32),
    /// Container of the toolbar webview (see win::create_ui_host).
    ui_host: HWND,
    /// Link-address bubble (see win::create_status).
    status: HWND,
    ctx: Option<CtxPending>,
    pending: Option<Pending>,
    pending_queue: VecDeque<Pending>,
    /// Number of the toolbar request being handled right now (0 outside of toolbar messages).
    ui_seq_now: u64,
    find_text: String,
    /// Tab the find box is searching in.
    find_tab: u64,
    tabs: Vec<Tab>,
    active: u64,
    closed: Vec<(String, String)>,
    fs: Option<Fs>,
    suggestions: Vec<String>,
    suggest_text: String,
    suggest_items: Vec<Value>,
    suggest_auto: Option<String>,
    focus_ui: bool,
    pending_focus_address: bool,
    /// A hidden, fully loaded new tab page kept ready so Ctrl+T is instant.
    spare: Option<Tab>,
    /// URLs behind the rows of the bookmark menu currently shown.
    menu_urls: Vec<String>,
    /// Page being loaded invisibly while the user types its address (opened instantly on Enter).
    prerender: Option<Tab>,
    /// Rounded page-card corner overlays and what they were last painted with.
    corners: [HWND; 4],
    corner_key: (i32, u32),
}

#[derive(Clone, Debug)]
struct ExtEntry {
    id: String,
    name: String,
    enabled: bool,
    popup: Option<String>,
    options: Option<String>,
    icon: Option<String>,
    path: Option<String>,
}

pub struct App {
    env: Option<ICoreWebView2Environment>,
    windows: Vec<Win>,
    next_id: u64,
    settings: Settings,
    history: History,
    bookmarks: Bookmarks,
    dirty: HashSet<u64>,
    session_dirty: bool,
    browser_version: String,
    /// The real Chromium version under the engine is known (or being read).
    chromium_known: bool,
    /// Host -> the icon address its stored picture was made from (this session).
    icon_src: HashMap<String, String>,
    /// Icon pictures being read from the engine ("host address").
    icon_asked: HashSet<String>,
    exts: Vec<(ICoreWebView2BrowserExtension, ExtEntry)>,
    ext_registry: HashMap<String, String>,
    lists_updated: u64,
    lists_error: String,
    bg_rx: Receiver<BgMsg>,
    msg_hwnd: HWND,
    quitting: bool,
    ext_installing: bool,
    ext_queue: VecDeque<(String, &'static str)>,
    ext_queue_total: usize,
    downloads: Vec<store::Download>,
    dl_ops: HashMap<u64, ICoreWebView2DownloadOperation>,
    dl_started: HashMap<u64, (Instant, i64)>,
    dl_pushed: Instant,
    /// Pages kept alive (hidden) while a download they started is running, because closing the
    /// page would cancel it: (window id, tab).
    dl_hosts: Vec<(u64, Tab)>,
    /// Tab that started each running download.
    dl_tabs: HashMap<u64, u64>,
    /// The user agreed to close Searchable although downloads were running.
    quit_ok: bool,
    /// Downloads the engine holds for a decision (complete, but "can harm your computer").
    dl_held: HashSet<u64>,
    /// Since when a download has looked held (it counts as held after 5 seconds).
    dl_held_since: HashMap<u64, Instant>,
    /// Held downloads the user chose to keep: (id, safe copy, final path, when).
    dl_keep: Vec<(u64, PathBuf, PathBuf, Instant)>,
    find_hooked: HashMap<u64, ICoreWebView2Find>,
    glance: Option<Glance>,
    glance_anim: Option<(Instant, GlanceAnim)>,
    /// Mouse buttons held at the last outside-click check (see check_outside_click).
    mouse_down: bool,
    sources: Vec<import::Source>,
    first_run: bool,
    profiles: Vec<store::Profile>,
    acct_helpers: HashMap<String, Wv>,
    acct_checked: HashMap<String, Instant>,
    favicons: HashMap<String, String>,
    favicons_dirty: bool,
    site_names: HashMap<String, String>,
    site_names_dirty: bool,
    /// Hosts whose icon was looked up this session.
    icon_tried: HashSet<String>,
    bar_rev: u64,
    prerender_pending: Option<(u64, String)>,
    /// Engine profile objects by name, learned from webviews as they are created.
    wv_profiles: HashMap<String, ICoreWebView2Profile7>,
    save_ticks: u32,
    /// The bookmarks bar has something to show (an empty bar takes no space).
    bar_nonempty: bool,
}

fn new_tab_state(id: u64, url: &str, title: &str) -> Tab {
    Tab {
        id,
        view: None,
        creating: false,
        url: url.to_string(),
        title: title.to_string(),
        favicon: String::new(),
        loading: false,
        back: false,
        fwd: false,
        audible: false,
        muted: false,
        suspended: false,
        crashed: false,
        last_active: Instant::now(),
        pending_url: Some(url.to_string()),
        new_window: None,
        top_url: Rc::new(RefCell::new(String::new())),
        blocked: Rc::new(Cell::new(0)),
        bg_hint: None,
        opener: None,
        recorded: String::new(),
        scripts: Rc::new(RefCell::new(Vec::new())),
        nav_start: None,
        from_newtab: false,
        newtab_fwd: None,
        profile: String::new(),
        view_no: 0,
        form_dirty: false,
        stale_icon: String::new(),
        stale_site: String::new(),
        icon_site: String::new(),
        crash_reload: None,
        icon_uri: String::new(),
    }
}

fn strip_fragment(u: &str) -> String {
    u.split('#').next().unwrap_or("").to_string()
}

fn rtype(ctx: COREWEBVIEW2_WEB_RESOURCE_CONTEXT) -> &'static str {
    match ctx {
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_DOCUMENT => "sub_frame",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_STYLESHEET => "stylesheet",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_IMAGE => "image",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_MEDIA => "media",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_FONT => "font",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_SCRIPT => "script",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_XML_HTTP_REQUEST => "xmlhttprequest",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_FETCH => "xmlhttprequest",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_WEBSOCKET => "websocket",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_PING => "ping",
        COREWEBVIEW2_WEB_RESOURCE_CONTEXT_CSP_VIOLATION_REPORT => "csp_report",
        _ => "other",
    }
}

/// Converts command line arguments into URLs to open.
pub fn args_to_urls(args: &[String], engine: &str) -> Vec<String> {
    args.iter()
        .filter(|a| !a.starts_with("--") && !a.is_empty())
        .map(|a| {
            let p = std::path::Path::new(a);
            if p.is_absolute() && p.exists() {
                file_url(a)
            } else {
                resolve_input(a, engine)
            }
        })
        .collect()
}

impl App {
    pub fn new(settings: Settings, bg_rx: Receiver<BgMsg>, msg_hwnd: HWND, first_run: bool) -> Self {
        App {
            env: None,
            windows: Vec::new(),
            next_id: 0,
            settings,
            history: History::default(),
            bookmarks: Bookmarks::default(),
            dirty: HashSet::new(),
            session_dirty: false,
            browser_version: String::new(),
            chromium_known: false,
            icon_src: HashMap::new(),
            icon_asked: HashSet::new(),
            exts: Vec::new(),
            ext_registry: store::load_ext_registry(),
            lists_updated: 0,
            lists_error: String::new(),
            bg_rx,
            msg_hwnd,
            quitting: false,
            ext_installing: false,
            ext_queue: VecDeque::new(),
            ext_queue_total: 0,
            downloads: store::load_downloads()
                .into_iter()
                .map(|mut d| {
                    // Still "running" from the last session: finished if the whole file is there,
                    // otherwise it was cut off when Searchable closed.
                    if d.state == "progress" || d.state == "paused" {
                        let len = std::fs::metadata(&d.path).map(|m| m.len() as i64).ok();
                        match len {
                            Some(l) if l > 0 && (d.total <= 0 || l == d.total) => {
                                d.state = "done".into();
                                d.received = l;
                                d.total = l;
                            }
                            _ => {
                                d.state = "failed".into();
                                d.reason = "Stopped when Searchable closed".into();
                            }
                        }
                    }
                    d
                })
                .collect(),
            dl_ops: HashMap::new(),
            dl_started: HashMap::new(),
            dl_pushed: Instant::now(),
            dl_hosts: Vec::new(),
            dl_tabs: HashMap::new(),
            quit_ok: false,
            dl_held: HashSet::new(),
            dl_held_since: HashMap::new(),
            dl_keep: Vec::new(),
            find_hooked: HashMap::new(),
            glance: None,
            glance_anim: None,
            mouse_down: false,
            sources: Vec::new(),
            first_run,
            profiles: store::load_profiles(),
            acct_helpers: HashMap::new(),
            acct_checked: HashMap::new(),
            favicons: store::load_favicons(),
            favicons_dirty: false,
            site_names: store::load_site_names(),
            site_names_dirty: false,
            icon_tried: HashSet::new(),
            bar_rev: u64::MAX,
            prerender_pending: None,
            wv_profiles: HashMap::new(),
            save_ticks: 0,
            bar_nonempty: false,
        }
    }

    fn next_id(&mut self) -> u64 {
        self.next_id += 1;
        self.next_id
    }

    fn wi(&self, id: u64) -> Option<usize> {
        self.windows.iter().position(|w| w.id == id)
    }

    fn wi_hwnd(&self, h: HWND) -> Option<usize> {
        self.windows.iter().position(|w| w.hwnd == h)
    }

    fn ti(&self, wi: usize, id: u64) -> Option<usize> {
        self.windows[wi].tabs.iter().position(|t| t.id == id)
    }

    fn find(&self, _win: u64, tab: u64) -> Option<(usize, usize)> {
        self.windows.iter().enumerate().find_map(|(wi, w)| w.tabs.iter().position(|t| t.id == tab).map(|ti| (wi, ti)))
    }

    fn active_ti(&self, wi: usize) -> Option<usize> {
        let w = &self.windows[wi];
        w.tabs.iter().position(|t| t.id == w.active)
    }

    fn active_view(&self, wi: usize) -> Option<Wv> {
        self.active_ti(wi).and_then(|ti| self.windows[wi].tabs[ti].view.clone())
    }

    fn effective_dark(&self) -> bool {
        match self.settings.theme.as_str() {
            "light" => false,
            "dark" => true,
            _ => system_dark(),
        }
    }

    fn mark(&mut self, wi: usize) {
        let id = self.windows[wi].id;
        self.dirty.insert(id);
    }

    // -----------------------------------------------------------------------------------------
    // Event handling
    // -----------------------------------------------------------------------------------------

    fn handle(&mut self, ev: Ev) {
        match ev {
            Ev::Start(args) => self.start(args),
            Ev::Layout(h) => {
                if let Some(wi) = self.wi_hwnd(h) {
                    self.layout(wi);
                    self.place_glance(wi);
                    let kind = self.windows[wi].popup.kind;
                    if matches!(kind, PopupKind::Box | PopupKind::Find | PopupKind::Print) {
                        if self.windows[wi].popup.visible {
                            let (sw, sh) = self.windows[wi].popup.size;
                            self.windows[wi].popup.anchor = self.box_anchor(wi, if kind == PopupKind::Find { kind } else { PopupKind::Box }, sw);
                            self.place_popup(wi, sw, sh);
                        }
                    } else {
                        self.hide_popup(wi);
                    }
                    self.mark(wi);
                }
            }
            Ev::Moved(h) => {
                if let Some(wi) = self.wi_hwnd(h) {
                    self.place_glance(wi);
                    if matches!(self.windows[wi].popup.kind, PopupKind::Box | PopupKind::Find | PopupKind::Print) && self.windows[wi].popup.visible {
                        let kind = self.windows[wi].popup.kind;
                        let (sw, sh) = self.windows[wi].popup.size;
                        self.windows[wi].popup.anchor = self.box_anchor(wi, if kind == PopupKind::Find { kind } else { PopupKind::Box }, sw);
                        self.place_popup(wi, sw, sh);
                    } else {
                        self.hide_popup(wi);
                    }
                    self.close_ext_popup(wi);
                    let w = &self.windows[wi];
                    unsafe {
                        if let Some(ui) = &w.ui {
                            let _ = ui.ctrl.NotifyParentWindowPositionChanged();
                        }
                        for t in &w.tabs {
                            if let Some(v) = &t.view {
                                if t.id == w.active {
                                    let _ = v.ctrl.NotifyParentWindowPositionChanged();
                                }
                            }
                        }
                    }
                }
            }
            Ev::Activated(h, active, other) => {
                if let Some(wi) = self.wi_hwnd(h) {
                    let w = &self.windows[wi];
                    let ours = other == w.popup.hwnd || w.ext_popup.as_ref().map(|p| p.hwnd == other).unwrap_or(false);
                    if !active && !ours && !matches!(w.popup.kind, PopupKind::Box | PopupKind::Find | PopupKind::Print) {
                        self.hide_popup(wi);
                    }
                    // Keep the most recently used window last so new tabs go there.
                    if active && wi != self.windows.len() - 1 {
                        let w = self.windows.remove(wi);
                        self.windows.push(w);
                    }
                }
            }
            Ev::FocusWin(h) => {
                if let Some(wi) = self.wi_hwnd(h) {
                    self.restore_focus(wi);
                }
            }
            Ev::CloseWindow(h) => {
                if let Some(wi) = self.wi_hwnd(h).filter(|&wi| self.confirm_close(wi, false)) {
                    self.close_window(wi);
                }
            }
            Ev::PopupDeactivated(h) => {
                if let Some(wi) = self.windows.iter().position(|w| w.ext_popup.as_ref().map(|p| p.hwnd == h).unwrap_or(false)) {
                    self.close_ext_popup(wi);
                } else if let Some(wi) = self.windows.iter().position(|w| w.popup.hwnd == h) {
                    // The find bar and page dialogs stay open when the user clicks elsewhere.
                    if !matches!(self.windows[wi].popup.kind, PopupKind::Find | PopupKind::Box) {
                        self.hide_popup(wi);
                    }
                }
            }
            Ev::SystemTheme => {
                if self.settings.theme == "system" {
                    self.apply_theme();
                }
            }
            Ev::Timer(id) => {
                if id == win::TIMER_TICK {
                    self.tick();
                } else if id == win::TIMER_DL {
                    self.poll_downloads();
                } else if id == win::TIMER_POPUP {
                    self.check_outside_click();
                } else if id == win::TIMER_ANIM {
                    self.glance_anim_tick();
                } else if id == win::TIMER_PRERENDER {
                    unsafe {
                        let _ = KillTimer(Some(self.msg_hwnd), win::TIMER_PRERENDER);
                    }
                    if let Some((win, url)) = self.prerender_pending.take() {
                        if let Some(wi) = self.wi(win) {
                            let still = self.windows[wi].suggest_items.first().and_then(|i| i["url"].as_str()) == Some(url.as_str());
                            if still {
                                self.start_prerender(wi, url);
                            }
                        }
                    }
                } else if id == win::TIMER_SPARE {
                    unsafe {
                        let _ = KillTimer(Some(self.msg_hwnd), win::TIMER_SPARE);
                    }
                    for wi in 0..self.windows.len() {
                        self.ensure_spare(wi);
                        self.check_account(wi, false);
                    }
                } else if id == win::TIMER_SAVE {
                    self.save_ticks = self.save_ticks.wrapping_add(1);
                    if self.save_ticks % 8 == 0 {
                        self.history.save_if_dirty();
                    }
                    if self.site_names_dirty {
                        self.site_names_dirty = false;
                        store::save_site_names(&self.site_names);
                    }
                    if self.favicons_dirty {
                        self.favicons_dirty = false;
                        store::save_favicons(&self.favicons);
                    }
                    if self.session_dirty {
                        self.session_dirty = false;
                        self.save_session();
                    }
                }
            }
            Ev::Bg => self.on_bg(),
            Ev::Remote(args) => self.on_remote(args),
            Ev::EnvReady(env) => self.on_env(env),
            Ev::UiCreated(win, ctrl) => self.on_ui_created(win, ctrl),
            Ev::PopupCreated(win, ctrl) => self.on_popup_created(win, ctrl),
            Ev::ExtPopupCreated(win, ctrl, url) => self.on_ext_popup_created(win, ctrl, url),
            Ev::ExtPopupSize(win, s) => self.on_ext_popup_size(win, s),
            Ev::ExtPopupClose(win) => {
                if let Some(wi) = self.wi(win) {
                    self.close_ext_popup(wi);
                }
            }
            Ev::TabCreated(win, tab, view_no, ctrl) => self.on_tab_created(win, tab, view_no, ctrl),
            Ev::UiMsg(win, json) => {
                if let (Some(wi), Ok(v)) = (self.wi(win), serde_json::from_str::<Value>(&json)) {
                    self.on_ui_msg(wi, v);
                }
            }
            Ev::PopupMsg(win, json) => {
                if let (Some(wi), Ok(v)) = (self.wi(win), serde_json::from_str::<Value>(&json)) {
                    self.on_popup_msg(wi, v);
                }
            }
            Ev::TabMsg(win, tab, json, source) => {
                if let (Some((wi, ti)), Ok(v)) = (self.find(win, tab), serde_json::from_str::<Value>(&json)) {
                    self.on_tab_msg(wi, ti, v, source);
                }
            }
            Ev::NavStarting(win, tab, uri) => {
                if let Some((wi, ti)) = self.find(win, tab) {
                    let internal = is_internal(&uri);
                    let t = &mut self.windows[wi].tabs[ti];
                    t.loading = true;
                    t.crashed = false;
                    if uri != NEWTAB_URL {
                        t.newtab_fwd = None;
                    }
                    if !(uri.starts_with("data:") || uri == "about:blank") {
                        // The page on screen (t.url may already hold the new address).
                        let shown = t.view.as_ref().map(|v| wv::source(&v.wv)).filter(|u| !u.is_empty()).unwrap_or_else(|| t.url.clone());
                        // Only a web page replaces the page (mailto:, tel: and app links don't).
                        let web = uri.starts_with("https://") || uri.starts_with("http://");
                        if web && site_root(&host_of(&uri)) != site_root(&host_of(&shown)) {
                            t.favicon.clear();
                            // The engine may keep reporting the icon it has now on the next page:
                            // that icon, and the site it belongs to.
                            t.stale_icon = t
                                .view
                                .as_ref()
                                .and_then(|v| v.wv.cast::<ICoreWebView2_15>().ok())
                                .map(|w15| get_str(|p| unsafe { w15.FaviconUri(p) }))
                                .unwrap_or_default();
                            t.stale_site = t.icon_site.clone();
                        }
                        t.url = uri;
                    }
                    t.nav_start = Some(Instant::now());
                    if let Some(v) = &t.view {
                        if let Ok(c2) = v.ctrl.cast::<ICoreWebView2Controller2>() {
                            let bg = if internal { if is_dark() { 0xFF0B0B0B } else { 0xFFF7F7F7 } } else { 0xFFFFFFFF };
                            unsafe {
                                let _ = c2.SetDefaultBackgroundColor(wv::color(bg));
                            }
                        }
                    }
                    if self.windows[wi].active == tab {
                        if matches!(self.windows[wi].popup.kind, PopupKind::Suggest | PopupKind::Context) {
                            self.hide_popup(wi);
                        }
                    }
                    self.mark(wi);
                }
            }
            Ev::NavCompleted(win, tab, ok) => {
                if let Some((wi, ti)) = self.find(win, tab) {
                    self.windows[wi].tabs[ti].loading = false;
                    self.refresh_tab(wi, ti);
                    if let Some(start) = self.windows[wi].tabs[ti].nav_start.take() {
                        let t = &self.windows[wi].tabs[ti];
                        log(&format!("load {}ms ok={} blocked={} {}", start.elapsed().as_millis(), ok, t.blocked.get(), t.url));
                    }
                    if ok {
                        // A new page replaced the one with typed text (a download, Stop or a
                        // 204 answer leave the page - and its text - as it was).
                        self.windows[wi].tabs[ti].form_dirty = false;
                        self.record_history(wi, ti);
                        let host = host_of(&self.windows[wi].tabs[ti].url);
                        if host == "google.com" || host.ends_with(".google.com") || host == "accounts.youtube.com" {
                            let prof = self.windows[wi].tabs[ti].profile.clone();
                            self.check_account_of(wi, &prof, true);
                        }
                    }
                    self.session_dirty = true;
                    self.mark(wi);
                }
            }
            Ev::DownloadStarted(win, tab, op) => self.on_download_started(win, tab, op),
            Ev::IconData(win, tab, host, src, data, keep) => {
                // A picture the engine couldn't give stays "asked" (not asked again this session).
                if data.is_empty() {
                    return;
                }
                self.icon_asked.remove(&format!("{host} {src}"));
                if let Some((wi, ti)) = self.find(win, tab) {
                    let t = &mut self.windows[wi].tabs[ti];
                    if host_of(&t.url) == host && !t.favicon.is_empty() {
                        t.favicon = data.clone();
                        t.icon_uri = src.clone();
                        self.mark(wi);
                    }
                }
                // The site's stored icon is learned once a session: sites that keep changing
                // their icon (unread counts) don't rewrite it, or redraw the bookmarks, each time.
                let stored = self.favicons.get(&host).map(|d| d.starts_with("data:")).unwrap_or(false);
                if keep && (!stored || !self.icon_src.contains_key(&host)) {
                    let changed = self.favicons.get(&host) != Some(&data);
                    self.favicons.insert(host.clone(), data);
                    self.icon_src.insert(host.clone(), src);
                    if changed {
                        self.favicons_dirty = true;
                        if self.bookmarks.items.iter().any(|b| host_of(&b.url) == host) {
                            for wi in 0..self.windows.len() {
                                self.send_bar(wi);
                            }
                        }
                    }
                }
            }
            Ev::ChromiumVersion(v) => {
                let major = wv::major_version(&self.browser_version);
                log(&format!("engine chromium version: {v:?}"));
                if !wv::is_chromium_version(&v, major) || !wv::identity_active() {
                    return;
                }
                let entry = format!("{} {v}", self.browser_version);
                if self.settings.engine_chromium != entry {
                    self.settings.engine_chromium = entry;
                    self.settings.save();
                }
                wv::init_identity(&self.browser_version, &v);
                for view in self.page_views() {
                    wv::refresh_identity(&view);
                }
            }
            Ev::EngineDownloads(win, tab) => {
                log("engine downloads screen closed; showing Searchable's");
                let glance_win = self.glance.as_ref().filter(|g| g.tab.id == tab).map(|g| g.win);
                let wi = self.find(win, tab).map(|(wi, _)| wi).or_else(|| self.wi(glance_win.unwrap_or(win)));
                if let Some(wi) = wi {
                    let fg = unsafe { GetForegroundWindow() } == self.windows[wi].hwnd;
                    if fg && matches!(self.windows[wi].popup.kind, PopupKind::None | PopupKind::Tip) {
                        self.ui_post(wi, &json!({"t": "openDownloads", "open": true}));
                    } else {
                        self.push_downloads();
                    }
                }
            }
            Ev::DownloadChanged(id, state) => self.on_download_changed(id, state),
            Ev::ContextMenu(win, tab, args, deferral) => self.on_context_menu(win, tab, args, deferral),
            Ev::StatusText(tab, text) => self.on_status_text(tab, text),
            Ev::FindCount(tab) => self.on_find_count(tab),
            Ev::Glance(cmd) => self.glance_cmd(cmd),
            Ev::EndSession => {
                self.save_session();
                self.session_dirty = false;
                self.save_downloads();
                self.save_all();
            }
            Ev::PrintPdf(win, opts, path) => {
                if let (Some(wi), Some(path)) = (self.wi(win), path) {
                    self.print_now(wi, &opts, Some(path));
                }
            }
            Ev::PrintDone(msg) => self.toast(&msg),
            Ev::GlanceCreated(id, ctrl) => self.on_glance_created(id, ctrl),
            Ev::ScriptDialog(tab, a, d) => self.queue_pending(Pending::Dialog(tab, a, d)),
            Ev::Permission(tab, a, d) => self.queue_pending(Pending::Permission(tab, a, d)),
            Ev::BasicAuth(tab, a, d) => self.queue_pending(Pending::Auth(tab, a, d)),
            Ev::ExternalUri(tab, a, d) => self.queue_pending(Pending::External(tab, a, d)),
            Ev::TabChanged(_, tab) if self.glance.as_ref().map(|g| g.tab.id == tab).unwrap_or(false) => self.glance_title(),
            Ev::TabChanged(win, tab) => {
                if let Some((wi, ti)) = self.find(win, tab) {
                    self.refresh_tab(wi, ti);
                    if !self.windows[wi].tabs[ti].loading {
                        self.record_history(wi, ti);
                    }
                    let t = &self.windows[wi].tabs[ti];
                    if !self.windows[wi].private && !t.title.is_empty() {
                        let (u, ti_) = (t.url.clone(), t.title.clone());
                        self.history.set_title(&u, &ti_);
                    }
                    self.session_dirty = true;
                    self.mark(wi);
                }
            }
            Ev::Fullscreen(win, tab) => {
                if let Some((wi, ti)) = self.find(win, tab) {
                    let Some(v) = self.windows[wi].tabs[ti].view.clone() else { return };
                    let on = get_bool(|b| unsafe { v.wv.ContainsFullScreenElement(b) });
                    if self.windows[wi].active != tab {
                        return;
                    }
                    if on && self.windows[wi].fs.is_none() {
                        self.enter_fs(wi, true);
                    } else if !on && self.windows[wi].fs.as_ref().map(|f| f.html).unwrap_or(false) {
                        self.exit_fs(wi);
                    }
                }
            }
            Ev::NewWindow(win, tab, args, deferral, uri) => self.on_new_window(win, tab, args, deferral, uri),
            Ev::CloseRequested(tab) => {
                if let Some((wi, _)) = self.find(0, tab) {
                    self.close_tab(wi, tab);
                }
            }
            Ev::ProcessFailed(win, tab, kind) => self.on_process_failed(win, tab, kind),
            Ev::Command(win, cmd) => {
                if let Some(wi) = self.wi(win) {
                    self.run_cmd(wi, cmd);
                }
            }
            Ev::TabCommand(tab, cmd) if self.glance.as_ref().map(|g| g.tab.id == tab).unwrap_or(false) => {
                let gv = self.glance.as_ref().and_then(|g| g.tab.view.clone());
                let gw = self.glance.as_ref().and_then(|g| self.wi(g.win));
                match cmd {
                    Cmd::Escape => {
                        // First close a menu shown over the Glance, then the Glance.
                        if let Some(wi) = gw.filter(|&wi| self.windows[wi].popup.visible && self.windows[wi].popup.kind == PopupKind::Context) {
                            self.hide_popup(wi);
                        } else {
                            self.close_glance();
                        }
                    }
                    Cmd::CloseTab => self.close_glance(),
                    Cmd::Reload | Cmd::Back | Cmd::Forward | Cmd::DevTools => {
                        if let Some(v) = gv {
                            unsafe {
                                let _ = match cmd {
                                    Cmd::Reload => v.wv.Reload(),
                                    Cmd::Back => v.wv.GoBack(),
                                    Cmd::Forward => v.wv.GoForward(),
                                    _ => v.wv.OpenDevToolsWindow(),
                                };
                            }
                        }
                    }
                    Cmd::ZoomIn | Cmd::ZoomOut | Cmd::ZoomReset | Cmd::Find | Cmd::Print | Cmd::Fullscreen | Cmd::Bookmark | Cmd::FocusAddress | Cmd::NextPending
                    | Cmd::ToggleBookmarks => {}
                    other => {
                        let win = self.glance.as_ref().map(|g| g.win).unwrap_or(0);
                        self.close_glance();
                        if let Some(wi) = self.wi(win) {
                            self.run_cmd(wi, other);
                        }
                    }
                }
            }
            Ev::TabCommand(tab, cmd) => {
                if let Some((wi, _)) = self.find(0, tab) {
                    self.run_cmd(wi, cmd);
                }
            }
            Ev::TabFocus(tab) => {
                if let Some((wi, _)) = self.find(0, tab) {
                    self.windows[wi].focus_ui = false;
                    if !matches!(self.windows[wi].popup.kind, PopupKind::Box | PopupKind::Find | PopupKind::Print) {
                        self.hide_popup(wi);
                    }
                }
            }
            Ev::UiFocus(win) => {
                if let Some(wi) = self.wi(win) {
                    self.windows[wi].focus_ui = true;
                }
            }
            Ev::ExtList(list) => self.on_ext_list(list),
            Ev::ExtAdded(r, path) => {
                self.ext_installing = false;
                match r {
                    Ok(id) => {
                        self.ext_registry.insert(id, path.to_string_lossy().to_string());
                        store::save_ext_registry(&self.ext_registry);
                        for (name, p7) in &self.wv_profiles {
                            if name != "main" {
                                unsafe {
                                    let _ = p7.AddBrowserExtension(
                                        &HSTRING::from(path.as_os_str()),
                                        &ProfileAddBrowserExtensionCompletedHandler::create(Box::new(|_, _| Ok(()))),
                                    );
                                }
                            }
                        }
                        if self.ext_queue.is_empty() {
                            self.toast("Extension added");
                        }
                        self.refresh_extensions();
                    }
                    Err(e) => self.toast(&format!("Could not add extension: {e}")),
                }
                self.next_ext();
            }
            Ev::ExtChanged(msg) => {
                if !msg.is_empty() {
                    self.toast(&msg);
                }
                self.refresh_extensions();
            }
            Ev::AcctHelper(profile, ctrl) => self.on_acct_helper(profile, ctrl),
            Ev::AcctInfo(profile, raw) => self.on_acct_info(profile, raw),
            Ev::ExtFolder(path) => {
                if let Some(p) = path {
                    if p.join("manifest.json").exists() {
                        self.add_extension(p);
                    } else {
                        self.toast("That folder has no manifest.json");
                    }
                }
            }
            Ev::Suspended(win, tab, ok) => {
                if let Some((wi, ti)) = self.find(win, tab) {
                    if self.windows[wi].active != tab {
                        self.windows[wi].tabs[ti].suspended = ok;
                        self.mark(wi);
                    }
                }
            }
        }
    }

    fn flush(&mut self) {
        if self.bookmarks.rev.get() != self.bar_rev {
            self.bar_rev = self.bookmarks.rev.get();
            self.fetch_missing_icons();
            let nonempty = !self.bar_items().is_empty();
            let changed = nonempty != self.bar_nonempty;
            self.bar_nonempty = nonempty;
            for wi in 0..self.windows.len() {
                self.send_bar(wi);
                if changed {
                    self.layout(wi);
                }
            }
        }
        let ids: Vec<u64> = self.dirty.drain().collect();
        for id in ids {
            if let Some(wi) = self.wi(id) {
                self.send_state(wi);
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Startup & environment
    // -----------------------------------------------------------------------------------------

    fn start(&mut self, args: Vec<String>) {
        let dark = self.effective_dark();
        DARK.with(|d| d.set(dark));
        win::set_colors(toolbar_colorref(dark), surface_colorref(dark));
        blocker::configure(self.settings.adblock, &self.settings.adblock_off_sites);

        let urls = args_to_urls(&args, &self.settings.search);
        let private = args.iter().any(|a| a == "--private");
        let session = if self.settings.startup == "restore" && !private { store::load_session() } else { Vec::new() };
        let session: Vec<SessWindow> = session.into_iter().filter(|w| !w.tabs.is_empty()).collect();
        if !session.is_empty() {
            let n = session.len();
            for (i, sw) in session.into_iter().enumerate() {
                let mut tabs = sw.tabs;
                let mut active = sw.active.min(tabs.len() - 1);
                if i == n - 1 && !urls.is_empty() {
                    for u in &urls {
                        tabs.push(SessTab { url: u.clone(), title: String::new(), ..Default::default() });
                    }
                    active = tabs.len() - 1;
                }
                let profile = if self.profiles.iter().any(|p| p.id == sw.profile) { sw.profile.clone() } else { "main".to_string() };
                self.new_window(false, &profile, tabs, active, sw.rect, sw.maximized);
            }
        } else {
            let first = if self.first_run { "searchable://welcome/" } else { NEWTAB_URL };
            if self.first_run {
                self.settings.save();
            }
            let tabs: Vec<SessTab> = if urls.is_empty() {
                vec![SessTab { url: first.into(), title: String::new(), ..Default::default() }]
            } else {
                urls.iter().map(|u| SessTab { url: u.clone(), title: String::new(), ..Default::default() }).collect()
            };
            let n = tabs.len();
            self.new_window(private, "main", tabs, n - 1, None, false);
        }

        let profile_dir = data_dir().join("Profile");
        let removed = store::load_removed_profiles();
        if !removed.is_empty() {
            for id in &removed {
                if !id.is_empty() && id != "main" && !id.contains(['/', '\\', '.']) {
                    let _ = std::fs::remove_dir_all(profile_dir.join("EBWebView").join(id));
                }
            }
            store::save_removed_profiles(&[]);
        }
        let r = wv::create_environment(&profile_dir, |env| dispatch(Ev::EnvReady(env)));
        log(&format!("create_environment: {:?}", r));
        if r.is_err() {
            self.fatal("Searchable needs the Microsoft Edge WebView2 Runtime, which is part of Windows 11.\n\nPlease install it from https://go.microsoft.com/fwlink/p/?LinkId=2124703 and try again.");
            return;
        }

        // Loaded here, while the engine starts in parallel, so nothing can save before it is loaded.
        let t0 = Instant::now();
        self.history = History::load();
        self.bookmarks = Bookmarks::load();
        self.bar_nonempty = !self.bar_items().is_empty();
        self.bar_rev = self.bookmarks.rev.get();
        for wi in 0..self.windows.len() {
            self.layout(wi);
        }
        log(&format!("data loaded in {}ms ({} history, {} bookmarks)", t0.elapsed().as_millis(), self.history.items.len(), self.bookmarks.items.len()));
        blocker::spawn_loader(false);
        unsafe {
            SetTimer(Some(self.msg_hwnd), win::TIMER_TICK, 30_000, None);
            SetTimer(Some(self.msg_hwnd), win::TIMER_SAVE, 4_000, None);
        }
    }

    fn fatal(&mut self, msg: &str) {
        let text = HSTRING::from(msg);
        defer(move || unsafe {
            MessageBoxW(None, &text, w!("Searchable"), MB_OK | MB_ICONERROR);
            PostQuitMessage(1);
        });
    }

    fn on_env(&mut self, env: Option<ICoreWebView2Environment>) {
        log(&format!("env ready: {}", env.is_some()));
        let Some(env) = env else {
            self.fatal("The browser engine (WebView2) could not start.");
            return;
        };
        self.browser_version = get_str(|p| unsafe { env.BrowserVersionString(p) });
        // Debug builds can skip the identity fix to compare behaviour.
        if !(cfg!(debug_assertions) && std::env::var_os("SEARCHABLE_NO_IDENTITY").is_some()) {
            // The real Chromium version, if it was learned before for this engine version.
            let known = self.settings.engine_chromium.split_once(' ').filter(|(e, _)| *e == self.browser_version).map(|(_, c)| c.to_string());
            self.chromium_known = known.is_some();
            wv::init_identity(&self.browser_version, known.as_deref().unwrap_or(""));
        }
        self.env = Some(env);
        for wi in 0..self.windows.len() {
            self.init_window_views(wi);
        }
        self.fetch_missing_icons();
    }

    fn init_window_views(&mut self, wi: usize) {
        let Some(env) = self.env.clone() else { return };
        let (id, hwnd, popup_hwnd, private, active, profile) = {
            let w = &mut self.windows[wi];
            if w.ui.is_some() || w.ui_creating {
                return;
            }
            w.ui_creating = true;
            (w.id, w.ui_host, w.popup.hwnd, w.private, w.active, w.profile.clone())
        };
        // The toolbar and menus never need account cookies: they always use the main profile, which
        // also keeps the profile that owns the extensions loaded.
        let _ = profile;
        let _ = wv::create_controller(&env, hwnd, "main", private, move |c| dispatch(Ev::UiCreated(id, c)));
        self.ensure_tab_view(wi, active);
        let _ = wv::create_controller(&env, popup_hwnd, "main", private, move |c| dispatch(Ev::PopupCreated(id, c)));
    }

    fn on_process_failed(&mut self, win: u64, tab: u64, kind: i32) {
        if kind == COREWEBVIEW2_PROCESS_FAILED_KIND_BROWSER_PROCESS_EXITED.0 {
            if self.env.is_none() {
                return;
            }
            // The engine died: drop every view and start it again; tabs reload lazily.
            self.env = None;
            for w in &mut self.windows {
                if let Some(ui) = w.ui.take() {
                    ui.close();
                }
                if let Some(p) = w.popup.view.take() {
                    p.close();
                }
                w.ui_ready = false;
                w.ui_creating = false;
                w.popup.ready = false;
                if let Some(v) = w.spare.take().and_then(|t| t.view) {
                    v.close();
                }
                for t in &mut w.tabs {
                    if let Some(v) = t.view.take() {
                        v.close();
                    }
                    t.creating = false;
                    t.view_no = t.view_no.wrapping_add(1);
                    t.pending_url = Some(t.url.clone());
                }
                if let Some(v) = w.prerender.take().and_then(|t| t.view) {
                    v.close();
                }
                // Questions from pages that no longer exist.
                w.pending = None;
                w.pending_queue.retain(|p| p.tab() == 0);
                w.ctx = None;
                w.popup.kind = PopupKind::None;
                w.popup.visible = false;
                unsafe {
                    let _ = ShowWindow(w.popup.hwnd, SW_HIDE);
                }
            }
            for wi in 0..self.windows.len() {
                self.close_ext_popup(wi);
            }
            self.close_glance_now();
            for (_, t) in self.dl_hosts.drain(..) {
                if let Some(v) = t.view {
                    v.close();
                }
            }
            // Running downloads ended with the engine.
            let live: Vec<u64> = self.dl_ops.drain().map(|(id, _)| id).collect();
            for d in self.downloads.iter_mut().filter(|d| live.contains(&d.id)) {
                d.state = "failed".into();
                d.reason = "Interrupted".into();
            }
            self.dl_tabs.clear();
            self.dl_held.clear();
            self.find_hooked.clear();
            self.save_downloads();
            let _ = wv::create_environment(&data_dir().join("Profile"), |env| dispatch(Ev::EnvReady(env)));
            return;
        }
        if kind == COREWEBVIEW2_PROCESS_FAILED_KIND_RENDER_PROCESS_UNRESPONSIVE.0 {
            // A busy page may still finish (and reloading would lose its work): ask.
            if let Some((wi, _)) = self.find(win, tab) {
                let w = &self.windows[wi];
                let asked = matches!(&w.pending, Some(Pending::Unresponsive(t)) if *t == tab)
                    || w.pending_queue.iter().any(|p| matches!(p, Pending::Unresponsive(t) if *t == tab));
                if !asked {
                    self.windows[wi].pending_queue.push_back(Pending::Unresponsive(tab));
                    self.next_pending(wi);
                }
            }
            return;
        }
        if kind == COREWEBVIEW2_PROCESS_FAILED_KIND_RENDER_PROCESS_EXITED.0 {
            if let Some((wi, ti)) = self.find(win, tab) {
                let active = self.windows[wi].active == tab;
                let t = &mut self.windows[wi].tabs[ti];
                // Reloaded once at once; a page that crashes again right away is left as it is
                // (Reload, or showing the tab again, tries again) instead of looping.
                let again = t.crash_reload.map(|r| r.elapsed() < Duration::from_secs(10)).unwrap_or(false);
                if active && !again {
                    t.crash_reload = Some(Instant::now());
                    if let Some(v) = &t.view {
                        unsafe {
                            let _ = v.wv.Reload();
                        }
                    }
                } else {
                    t.crashed = true;
                }
                self.mark(wi);
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Windows
    // -----------------------------------------------------------------------------------------

    fn new_window(&mut self, private: bool, profile: &str, tabs: Vec<SessTab>, active: usize, rect: Option<(i32, i32, i32, i32)>, maximized: bool) -> usize {
        self.open_window(private, profile, tabs, None, active, rect, maximized)
    }

    /// Creates a window from saved tabs and/or one live tab moved in from another window.
    #[allow(clippy::too_many_arguments)]
    fn open_window(&mut self, private: bool, profile: &str, tabs: Vec<SessTab>, adopt: Option<Tab>, active: usize, rect: Option<(i32, i32, i32, i32)>, maximized: bool) -> usize {
        let profile = if private { "private".to_string() } else if profile.is_empty() { "main".to_string() } else { profile.to_string() };
        let dark = is_dark();
        // Saved windows have workspace coordinates; a tab dragged out has screen coordinates.
        let hwnd = win::create_main(rect, private, adopt.is_none());
        win::apply_dwm_theme(hwnd, dark);
        let popup_hwnd = win::create_popup(hwnd, false);
        win::apply_dwm_theme(popup_hwnd, dark);
        let id = self.next_id();
        let mut w = Win {
            id,
            hwnd,
            private,
            profile,
            ui: None,
            ui_ready: false,
            ui_creating: false,
            popup: Popup { active: false, hwnd: popup_hwnd, view: None, ready: false, kind: PopupKind::None, visible: false, anchor: (0, 0), align_right: false, tip_side: 0, size: (0.0, 0.0), watched: false, ui_seq: 0, passive: false },
            ext_popup: None,
            ext_anchor: (0, 0),
            tabs: Vec::new(),
            active: 0,
            closed: Vec::new(),
            fs: None,
            suggestions: Vec::new(),
            suggest_text: String::new(),
            suggest_items: Vec::new(),
            suggest_auto: None,
            focus_ui: false,
            pending_focus_address: false,
            spare: None,
            menu_urls: Vec::new(),
            prerender: None,
            corners: [0, 1, 2, 3].map(|_| win::create_corner(hwnd)),
            ui_host: win::create_ui_host(hwnd),
            status: win::create_status(hwnd),
            ctx: None,
            pending: None,
            pending_queue: VecDeque::new(),
            ui_seq_now: 0,
            find_text: String::new(),
            find_tab: 0,
            corner_key: (0, 0),
        };
        for t in &tabs {
            let tid = self.next_id();
            let mut nt = new_tab_state(tid, &t.url, &t.title);
            nt.profile = if private {
                "private".into()
            } else if !t.profile.is_empty() && self.profiles.iter().any(|p| p.id == t.profile) {
                t.profile.clone()
            } else {
                w.profile.clone()
            };
            // Icon pictures aren't kept in the session: the site's stored one is used.
            nt.favicon = if t.favicon.is_empty() && !private {
                Some(self.favicon_for(&t.url)).filter(|f| f.starts_with("data:")).unwrap_or_default()
            } else {
                t.favicon.clone()
            };
            w.tabs.push(nt);
        }
        if let Some(t) = adopt {
            w.tabs.push(t);
        }
        if w.tabs.is_empty() {
            let tid = self.next_id();
            let mut nt = new_tab_state(tid, NEWTAB_URL, "");
            nt.profile = w.profile.clone();
            w.tabs.push(nt);
        }
        let active = active.min(w.tabs.len() - 1);
        w.active = w.tabs[active].id;
        if w.tabs[active].url == NEWTAB_URL {
            w.pending_focus_address = true;
            w.focus_ui = true;
        }
        // A moved-in page now lives in this window.
        for t in &w.tabs {
            if let Some(v) = &t.view {
                unsafe {
                    let _ = v.ctrl.SetParentWindow(hwnd);
                }
            }
        }
        self.windows.push(w);
        let wi = self.windows.len() - 1;
        unsafe {
            let _ = ShowWindow(hwnd, if maximized { SW_SHOWMAXIMIZED } else { SW_SHOWNORMAL });
            let _ = SetForegroundWindow(hwnd);
        }
        if self.env.is_some() {
            self.init_window_views(wi);
        }
        self.layout(wi);
        self.mark(wi);
        self.session_dirty = true;
        wi
    }

    fn close_window(&mut self, wi: usize) {
        if self.glance.as_ref().map(|g| g.win == self.windows[wi].id).unwrap_or(false) {
            self.close_glance_now();
        }
        // The last window, or the last normal one (only private windows stay open): this is the
        // session to restore next time, so it is saved now, while the window still exists.
        let last_normal = !self.windows[wi].private && self.windows.iter().filter(|w| !w.private).count() == 1;
        if (self.windows.len() == 1 || last_normal) && !self.quitting {
            self.save_session();
            self.session_dirty = false;
        }
        if self.windows.len() == 1 {
            self.quitting = true;
        }
        // Hidden pages running downloads live on in another window (their window is going away).
        let gone = self.windows[wi].id;
        let other = self.windows.iter().find(|w| w.id != gone).map(|w| (w.id, w.hwnd));
        if let Some((oid, oh)) = other {
            for (win, t) in self.dl_hosts.iter_mut().filter(|(win, _)| *win == gone) {
                if let Some(v) = &t.view {
                    unsafe {
                        let _ = v.ctrl.SetParentWindow(oh);
                    }
                }
                *win = oid;
            }
        }
        let w = self.windows.remove(wi);
        FS_WINS.with(|f| f.borrow_mut().remove(&w.id));
        for mut t in w.tabs {
            if let Some((_, d)) = t.new_window.take() {
                unsafe {
                    let _ = d.Complete();
                }
            }
            // Closing a page cancels the download it is running (as for a closed tab): such a
            // page lives on hidden in another window until its download ends.
            let downloading = self.dl_ops.keys().any(|id| self.dl_tabs.get(id) == Some(&t.id));
            if let (true, Some((oid, oh)), Some(v)) = (downloading, other, t.view.as_ref()) {
                unsafe {
                    let _ = v.ctrl.SetIsVisible(false);
                    let _ = v.ctrl.SetParentWindow(oh);
                }
                self.dl_hosts.push((oid, t));
                continue;
            }
            if let Some(v) = t.view {
                v.close();
            }
        }
        if let Some(ui) = w.ui {
            ui.close();
        }
        if let Some(v) = w.spare.and_then(|t| t.view) {
            v.close();
        }
        if let Some(v) = w.prerender.and_then(|t| t.view) {
            v.close();
        }
        if let Some(p) = w.popup.view {
            p.close();
        }
        if let Some(p) = w.ext_popup {
            if let Some(v) = p.view {
                v.close();
            }
            unsafe {
                let _ = DestroyWindow(p.hwnd);
            }
        }
        unsafe {
            let _ = DestroyWindow(w.popup.hwnd);
            let _ = DestroyWindow(w.hwnd);
        }
        if self.windows.is_empty() {
            self.save_all();
            unsafe { PostQuitMessage(0) };
        } else {
            self.session_dirty = true;
        }
    }

    pub fn save_all(&mut self) {
        self.history.save_if_dirty();
        if std::mem::take(&mut self.site_names_dirty) {
            store::save_site_names(&self.site_names);
        }
        if std::mem::take(&mut self.favicons_dirty) {
            store::save_favicons(&self.favicons);
        }
        if !self.quitting {
            self.save_session();
        }
        store::flush_all();
    }

    fn quit(&mut self) {
        self.quitting = true;
        self.save_session();
        while !self.windows.is_empty() {
            let last = self.windows.len() - 1;
            self.close_window(last);
        }
    }

    /// Saves the open windows for next time - only while a normal window is open, so private
    /// windows can never replace the last session with an empty one.
    fn save_session(&self) {
        if self.windows.iter().any(|w| !w.private) {
            store::save_session(&self.session());
        }
    }

    /// Saves the download list (downloads from private windows are never written to disk).
    fn save_downloads(&self) {
        let list: Vec<store::Download> = self.downloads.iter().filter(|d| !d.private).cloned().collect();
        store::save_downloads(&list);
    }

    fn session(&self) -> Vec<SessWindow> {
        self.windows
            .iter()
            .filter(|w| !w.private)
            .map(|w| {
                let kept: Vec<&Tab> = w.tabs.iter().filter(|t| !t.url.is_empty() && !t.url.starts_with("chrome-extension://")).collect();
                let tabs: Vec<SessTab> = kept
                    .iter()
                    .map(|t| SessTab {
                        url: t.url.clone(),
                        title: t.title.clone(),
                        profile: t.profile.clone(),
                        // Pictures stay out of the session file (it is rewritten often); restored
                        // tabs take the site's stored picture.
                        favicon: if t.favicon.starts_with("data:") { String::new() } else { t.favicon.clone() },
                    })
                    .collect();
                let active = kept.iter().position(|t| t.id == w.active).unwrap_or(0).min(tabs.len().saturating_sub(1));
                let mut wp = WINDOWPLACEMENT { length: std::mem::size_of::<WINDOWPLACEMENT>() as u32, ..Default::default() };
                let (rect, maximized) = unsafe {
                    if GetWindowPlacement(w.hwnd, &mut wp).is_ok() {
                        // In full screen, the window as it was before; minimized, how it comes back.
                        let p = w.fs.as_ref().map(|f| f.placement).unwrap_or(wp);
                        let r = p.rcNormalPosition;
                        let max = p.showCmd == SW_SHOWMAXIMIZED.0 as u32
                            || (p.showCmd == SW_SHOWMINIMIZED.0 as u32 && (p.flags.0 & WPF_RESTORETOMAXIMIZED.0) != 0);
                        (Some((r.left, r.top, r.right - r.left, r.bottom - r.top)), max)
                    } else {
                        (None, false)
                    }
                };
                SessWindow { tabs, active, maximized, rect, profile: w.profile.clone() }
            })
            .filter(|w| !w.tabs.is_empty())
            .collect()
    }

    fn ui_height(&self) -> f64 {
        let top_bar = self.settings.bookmarks_bar && self.settings.bookmarks_side == "top" && self.bar_nonempty;
        UI_BASE + if top_bar { BAR_H } else { 0.0 }
    }

    /// The bookmarks sidebar of a window: Some(true) on the left, Some(false) on the right.
    fn side(&self, wi: usize) -> Option<bool> {
        if !self.settings.bookmarks_bar || self.windows[wi].fs.is_some() {
            return None;
        }
        match self.settings.bookmarks_side.as_str() {
            "left" => Some(true),
            "right" => Some(false),
            _ => None,
        }
    }

    /// (toolbar rect, page rect, card margin) in client pixels.
    fn geometry(&self, wi: usize) -> (RECT, RECT, bool) {
        let w = &self.windows[wi];
        let r = win::client_rect(w.hwnd);
        let scale = win::dpi_scale(w.hwnd);
        let fs = w.fs.is_some();
        let strip = if fs { 0 } else { win::top_strip(w.hwnd) };
        let ui_h = if fs { 0 } else { (self.ui_height() * scale).round() as i32 };
        let side = self.side(wi);
        // With a sidebar the toolbar webview also covers the side column (the page sits on top).
        let ui_bottom = if side.is_some() { r.bottom.max(strip + ui_h) } else { strip + ui_h };
        let ui_rect = RECT { left: 0, top: strip, right: r.right, bottom: ui_bottom };
        let card = self.settings.rounded_pages && !fs;
        let m = if card { (6.0 * scale).round() as i32 } else { 0 };
        let sw = (SIDE_W * scale).round() as i32;
        let top = strip + ui_h;
        let (l, rr) = match side {
            Some(true) => (sw, r.right - m),
            Some(false) => (m, r.right - sw),
            None => (m, r.right - m),
        };
        let content = RECT { left: l, top, right: rr.max(l), bottom: (r.bottom - m).max(top) };
        (ui_rect, content, card)
    }

    fn layout(&mut self, wi: usize) {
        let (ui_rect, content, card) = self.geometry(wi);
        let scale = win::dpi_scale(self.windows[wi].hwnd);
        let radius = (10.0 * scale).round() as i32;
        let color = rgb_from_colorref(toolbar_colorref(is_dark()));
        let fits = content.right - content.left > radius * 3 && content.bottom - content.top > radius * 3;
        let w = &mut self.windows[wi];
        let fs = w.fs.is_some();
        unsafe {
            if card && fits {
                if w.corner_key != (radius, color) {
                    for (i, h) in w.corners.iter().enumerate() {
                        win::paint_corner(*h, radius, i as u8, color);
                    }
                    w.corner_key = (radius, color);
                }
                let pos = [
                    (content.left, content.top),
                    (content.right - radius, content.top),
                    (content.left, content.bottom - radius),
                    (content.right - radius, content.bottom - radius),
                ];
                for (h, (x, y)) in w.corners.iter().zip(pos) {
                    let _ = SetWindowPos(*h, Some(HWND_TOP), x, y, radius, radius, SWP_NOACTIVATE | SWP_SHOWWINDOW);
                }
            } else {
                for h in &w.corners {
                    let _ = ShowWindow(*h, SW_HIDE);
                }
            }
        }
        let w = &self.windows[wi];
        unsafe {
            let _ = SetWindowPos(
                w.ui_host,
                Some(HWND_BOTTOM),
                ui_rect.left,
                ui_rect.top,
                ui_rect.right - ui_rect.left,
                (ui_rect.bottom - ui_rect.top).max(1),
                SWP_NOACTIVATE | if fs { SWP_HIDEWINDOW } else { SWP_SHOWWINDOW },
            );
            if let Some(ui) = &w.ui {
                let _ = ui.ctrl.SetBounds(RECT { left: 0, top: 0, right: ui_rect.right - ui_rect.left, bottom: ui_rect.bottom - ui_rect.top });
                let _ = ui.ctrl.SetIsVisible(!fs);
            }
            for t in &w.tabs {
                if let Some(v) = &t.view {
                    if t.id == w.active {
                        let _ = v.ctrl.SetBounds(content);
                        let _ = v.ctrl.SetIsVisible(true);
                    } else {
                        let _ = v.ctrl.SetIsVisible(false);
                    }
                }
            }
        }
    }

    fn enter_fs(&mut self, wi: usize, html: bool) {
        let hwnd = self.windows[wi].hwnd;
        unsafe {
            let style = GetWindowLongW(hwnd, GWL_STYLE);
            let mut wp = WINDOWPLACEMENT { length: std::mem::size_of::<WINDOWPLACEMENT>() as u32, ..Default::default() };
            let _ = GetWindowPlacement(hwnd, &mut wp);
            let mon = MonitorFromWindow(hwnd, MONITOR_DEFAULTTONEAREST);
            let mut mi = MONITORINFO { cbSize: std::mem::size_of::<MONITORINFO>() as u32, ..Default::default() };
            let _ = GetMonitorInfoW(mon, &mut mi);
            self.windows[wi].fs = Some(Fs { style, placement: wp, html });
            if !html {
                let id = self.windows[wi].id;
                FS_WINS.with(|f| f.borrow_mut().insert(id));
            }
            SetWindowLongW(hwnd, GWL_STYLE, style & !(WS_OVERLAPPEDWINDOW.0 as i32));
            let m = mi.rcMonitor;
            let _ = SetWindowPos(hwnd, Some(HWND_TOP), m.left, m.top, m.right - m.left, m.bottom - m.top, SWP_NOOWNERZORDER | SWP_FRAMECHANGED);
        }
        self.hide_popup(wi);
        self.layout(wi);
        self.mark(wi);
        self.update_esc();
    }

    fn exit_fs(&mut self, wi: usize) {
        let Some(fs) = self.windows[wi].fs.take() else { return };
        let hwnd = self.windows[wi].hwnd;
        let id = self.windows[wi].id;
        FS_WINS.with(|f| f.borrow_mut().remove(&id));
        unsafe {
            SetWindowLongW(hwnd, GWL_STYLE, fs.style);
            let _ = SetWindowPlacement(hwnd, &fs.placement);
            let _ = SetWindowPos(hwnd, None, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOOWNERZORDER | SWP_FRAMECHANGED);
        }
        if !fs.html {
            if let Some(v) = self.active_view(wi) {
                if get_bool(|b| unsafe { v.wv.ContainsFullScreenElement(b) }) {
                    unsafe {
                        let _ = v.wv.ExecuteScript(w!("document.exitFullscreen&&document.exitFullscreen()"), None);
                    }
                }
            }
        }
        self.layout(wi);
        self.mark(wi);
        self.update_esc();
    }

    fn restore_focus(&mut self, wi: usize) {
        let w = &self.windows[wi];
        unsafe {
            if w.focus_ui || w.tabs.iter().find(|t| t.id == w.active).map(|t| t.view.is_none()).unwrap_or(true) {
                if let Some(ui) = &w.ui {
                    let _ = ui.ctrl.MoveFocus(COREWEBVIEW2_MOVE_FOCUS_REASON_PROGRAMMATIC);
                }
            } else if let Some(v) = self.active_view(wi) {
                let _ = v.ctrl.MoveFocus(COREWEBVIEW2_MOVE_FOCUS_REASON_PROGRAMMATIC);
            }
        }
    }

    fn focus_address(&mut self, wi: usize) {
        let w = &mut self.windows[wi];
        w.focus_ui = true;
        if !w.ui_ready {
            w.pending_focus_address = true;
            return;
        }
        if let Some(ui) = &w.ui {
            unsafe {
                let _ = ui.ctrl.MoveFocus(COREWEBVIEW2_MOVE_FOCUS_REASON_PROGRAMMATIC);
            }
            wv::post_json(&ui.wv, r#"{"t":"focusAddress"}"#);
        }
    }

    fn focus_content(&mut self, wi: usize) {
        self.windows[wi].focus_ui = false;
        if let Some(v) = self.active_view(wi) {
            unsafe {
                let _ = v.ctrl.MoveFocus(COREWEBVIEW2_MOVE_FOCUS_REASON_PROGRAMMATIC);
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Chrome UI webview
    // -----------------------------------------------------------------------------------------

    fn on_ui_created(&mut self, win: u64, ctrl: Option<ICoreWebView2Controller>) {
        let Some(wi) = self.wi(win) else {
            if let Some(c) = ctrl {
                unsafe {
                    let _ = c.Close();
                }
            }
            return;
        };
        self.windows[wi].ui_creating = false;
        log(&format!("ui created: {}", ctrl.is_some()));
        let Some(ctrl) = ctrl else { return };
        let Ok(webview) = (unsafe { ctrl.CoreWebView2() }) else { return };
        let Some(env) = self.env.clone() else { return };
        let dark = is_dark();
        unsafe {
            if let Ok(c2) = ctrl.cast::<ICoreWebView2Controller2>() {
                let _ = c2.SetDefaultBackgroundColor(wv::color(0xFF000000 | rgb_from_colorref(toolbar_colorref(dark))));
            }
            let _ = setup_chrome_webview(&webview, &ctrl, &env, win, "searchable://chrome/", true);
            let mut tok = 0i64;
            let _ = webview.add_WebMessageReceived(
                &WebMessageReceivedEventHandler::create(Box::new(move |_, args| {
                    if let Some(args) = args {
                        let json = get_str(|p| args.WebMessageAsJson(p));
                        dispatch(Ev::UiMsg(win, json));
                    }
                    Ok(())
                })),
                &mut tok,
            );
            let _ = ctrl.add_GotFocus(
                &FocusChangedEventHandler::create(Box::new(move |_, _| {
                    dispatch(Ev::UiFocus(win));
                    Ok(())
                })),
                &mut tok,
            );
            let _ = ctrl.SetIsVisible(true);
            wv::navigate(&webview, "searchable://chrome/");
        }
        self.remember_profile(&webview);
        self.windows[wi].ui = Some(Wv { ctrl, wv: webview });
        self.layout(wi);
        if !self.windows[wi].private && self.exts.is_empty() {
            self.refresh_extensions();
        }
        self.apply_profile_theme();
    }

    fn on_popup_created(&mut self, win: u64, ctrl: Option<ICoreWebView2Controller>) {
        let Some(wi) = self.wi(win) else {
            if let Some(c) = ctrl {
                unsafe {
                    let _ = c.Close();
                }
            }
            return;
        };
        log(&format!("popup created: {}", ctrl.is_some()));
        let Some(ctrl) = ctrl else { return };
        let Ok(webview) = (unsafe { ctrl.CoreWebView2() }) else { return };
        let Some(env) = self.env.clone() else { return };
        let dark = is_dark();
        unsafe {
            if let Ok(c2) = ctrl.cast::<ICoreWebView2Controller2>() {
                let _ = c2.SetDefaultBackgroundColor(wv::color(0xFF000000 | rgb_from_colorref(surface_colorref(dark))));
            }
            let r = setup_chrome_webview(&webview, &ctrl, &env, win, "searchable://popup/", false);
            log(&format!("popup setup: {r:?}"));
            let mut t2 = 0i64;
            let _ = webview.add_NavigationCompleted(
                &NavigationCompletedEventHandler::create(Box::new(move |s, a| {
                    let ok = a.map(|a| get_bool(|b| a.IsSuccess(b))).unwrap_or(false);
                    let src = s.map(|s| wv::source(&s)).unwrap_or_default();
                    log(&format!("popup nav completed ok={ok} {src}"));
                    Ok(())
                })),
                &mut t2,
            );
            let mut tok = 0i64;
            let _ = webview.add_WebMessageReceived(
                &WebMessageReceivedEventHandler::create(Box::new(move |_, args| {
                    if let Some(args) = args {
                        let json = get_str(|p| args.WebMessageAsJson(p));
                        dispatch(Ev::PopupMsg(win, json));
                    }
                    Ok(())
                })),
                &mut tok,
            );
            let _ = ctrl.SetBounds(RECT { left: 0, top: 0, right: 300, bottom: 300 });
            let _ = ctrl.SetIsVisible(true);
            wv::navigate(&webview, "searchable://popup/");
        }
        self.windows[wi].popup.view = Some(Wv { ctrl, wv: webview });
    }

    fn ui_post(&self, wi: usize, v: &Value) {
        if let Some(ui) = &self.windows[wi].ui {
            if self.windows[wi].ui_ready {
                wv::post_json(&ui.wv, &v.to_string());
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Downloads (Searchable's own panel)
    // -----------------------------------------------------------------------------------------

    fn on_download_started(&mut self, win: u64, tab: u64, op: ICoreWebView2DownloadOperation) {
        let id = self.downloads.iter().map(|d| d.id).max().unwrap_or(0) + 1;
        let (url, path, total) = unsafe {
            let mut total = 0i64;
            let _ = op.TotalBytesToReceive(&mut total);
            (get_str(|p| op.Uri(p)), get_str(|p| op.ResultFilePath(p)), total)
        };
        // A navigation that turned into a download leaves the tab where it was (and a tab opened
        // only for the download goes away, its page kept alive hidden until the download ends),
        // so restoring the session never downloads it again.
        if let Some((wi, ti)) = self.find(win, tab) {
            let t = &self.windows[wi].tabs[ti];
            if strip_fragment(&t.url) == strip_fragment(&url) {
                let src = t.view.as_ref().map(|v| wv::source(&v.wv)).unwrap_or_default();
                if src.is_empty() || src == "about:blank" || strip_fragment(&src) == strip_fragment(&url) {
                    if self.windows[wi].tabs.len() > 1 {
                        let wid = self.windows[wi].id;
                        if let Some(t) = self.take_tab_out(wi, tab) {
                            self.dl_hosts.push((wid, t));
                        }
                        self.session_dirty = true;
                    } else {
                        self.navigate(wi, tab, NEWTAB_URL);
                    }
                } else {
                    let t = &mut self.windows[wi].tabs[ti];
                    t.url = src;
                    t.loading = false;
                    self.session_dirty = true;
                    self.mark(wi);
                }
            }
        }
        let private = self.wi(win).map(|wi| self.windows[wi].private).unwrap_or(false);
        self.downloads.insert(0, store::Download { id, url, path, total, received: 0, state: "progress".into(), ts: now_ms(), reason: String::new(), private });
        self.downloads.truncate(200);
        self.save_downloads();
        self.dl_started.insert(id, (Instant::now(), 0));
        self.dl_tabs.insert(id, tab);
        unsafe {
            let mut tok = 0i64;
            let _ = op.add_BytesReceivedChanged(
                &BytesReceivedChangedEventHandler::create(Box::new(move |_, _| {
                    dispatch(Ev::DownloadChanged(id, false));
                    Ok(())
                })),
                &mut tok,
            );
            let _ = op.add_StateChanged(
                &StateChangedEventHandler::create(Box::new(move |_, _| {
                    dispatch(Ev::DownloadChanged(id, true));
                    Ok(())
                })),
                &mut tok,
            );
            // Polled too, in case an event is missed.
            SetTimer(Some(self.msg_hwnd), win::TIMER_DL, 1000, None);
        }
        self.dl_ops.insert(id, op);
        // Small files are often finished before the listeners above were attached.
        self.on_download_changed(id, true);
        // Like other browsers: the panel opens to show the new download.
        if let Some(wi) = self.wi(win) {
            let fg = unsafe { GetForegroundWindow() } == self.windows[wi].hwnd;
            if fg && matches!(self.windows[wi].popup.kind, PopupKind::None | PopupKind::Tip) {
                self.ui_post(wi, &json!({"t": "openDownloads", "open": true}));
            } else if self.windows[wi].popup.kind == PopupKind::Downloads {
                // Already open: just updated (opening it again would leave the button stuck).
                self.push_downloads();
            }
        }
    }

    /// Reads a download's state from the engine. `event` is true for engine state changes; any
    /// change of state found here (also while polling) is saved and shown.
    fn on_download_changed(&mut self, id: u64, event: bool) {
        let Some(op) = self.dl_ops.get(&id).cloned() else { return };
        let Some(d) = self.downloads.iter_mut().find(|d| d.id == id) else {
            self.dl_ops.remove(&id);
            return;
        };
        let before = d.state.clone();
        unsafe {
            let mut v = 0i64;
            if op.BytesReceived(&mut v).is_ok() && v >= 0 {
                d.received = v;
            }
            if op.TotalBytesToReceive(&mut v).is_ok() && v > 0 {
                d.total = v;
            }
            let path = get_str(|p| op.ResultFilePath(p));
            if !path.is_empty() {
                d.path = path;
            }
            let mut st = COREWEBVIEW2_DOWNLOAD_STATE::default();
            let _ = op.State(&mut st);
            if st == COREWEBVIEW2_DOWNLOAD_STATE_COMPLETED {
                d.state = "done".into();
                d.reason.clear();
                if d.total <= 0 || d.received > d.total {
                    d.total = d.received;
                }
            } else if st == COREWEBVIEW2_DOWNLOAD_STATE_INTERRUPTED {
                let mut r = COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON::default();
                let _ = op.InterruptReason(&mut r);
                if r == COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_USER_CANCELED && self.dl_keep.iter().any(|k| k.0 == id) {
                    // Cancelled to keep the held file (see download_action "dlkeep").
                    d.state = "done".into();
                    d.reason.clear();
                } else if r == COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_USER_CANCELED {
                    d.state = "cancelled".into();
                } else if r == COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_USER_PAUSED || (d.state == "paused" && get_bool(|b| op.CanResume(b))) {
                    d.state = "paused".into();
                } else {
                    d.state = "failed".into();
                    d.reason = download_reason(r).to_string();
                }
            } else if d.state != "paused" {
                d.state = "progress".into();
            }
        }
        // All bytes are in and the file already has its final name, yet the engine still says
        // "in progress": it is holding the file for a keep-or-delete decision. Every finished
        // download looks like that for a moment (while Windows scans it), so only a state that
        // lasts 5 seconds counts - a held file stays held until someone decides.
        let looks_held = d.state == "progress"
            && d.received > 0
            && std::fs::metadata(&d.path).map(|m| m.is_file() && m.len() as i64 == d.received).unwrap_or(false);
        let held = if looks_held {
            self.dl_held_since.entry(id).or_insert_with(Instant::now).elapsed() >= Duration::from_secs(5)
        } else {
            self.dl_held_since.remove(&id);
            false
        };
        let held_changed = if held { self.dl_held.insert(id) } else { self.dl_held.remove(&id) };
        let changed = d.state != before || held_changed;
        if changed {
            log(&format!("download {id}: {} {}/{} {}", d.state, d.received, d.total, d.reason));
        }
        if matches!(d.state.as_str(), "done" | "cancelled" | "failed") {
            self.dl_ops.remove(&id);
            self.dl_started.remove(&id);
            self.dl_tabs.remove(&id);
            self.dl_held.remove(&id);
            self.dl_held_since.remove(&id);
            self.release_dl_hosts();
        }
        // Saved when its state changes (not for every byte); shown at most 4 times a second.
        if changed {
            self.save_downloads();
            self.mark_all();
            self.push_downloads();
        } else if event || self.dl_pushed.elapsed() >= Duration::from_millis(250) {
            self.mark_all();
            self.push_downloads();
        }
    }

    fn poll_downloads(&mut self) {
        let ids: Vec<u64> = self.dl_ops.keys().copied().collect();
        if ids.is_empty() && self.dl_keep.is_empty() {
            unsafe {
                let _ = KillTimer(Some(self.msg_hwnd), win::TIMER_DL);
            }
            return;
        }
        for id in ids {
            self.on_download_changed(id, false);
        }
        self.finish_kept();
    }

    /// Kept files: once the engine has removed its (cancelled) copy, the safe copy takes the
    /// file's name. If the engine leaves its file in place, that file is the kept one.
    fn finish_kept(&mut self) {
        let mut i = 0;
        while i < self.dl_keep.len() {
            let (id, keep, fin, since) = self.dl_keep[i].clone();
            if self.dl_ops.contains_key(&id) && since.elapsed() < Duration::from_secs(10) {
                i += 1;
                continue;
            }
            let ok = if !fin.exists() {
                std::fs::rename(&keep, &fin).is_ok()
            } else if since.elapsed() >= Duration::from_secs(3) {
                let _ = std::fs::remove_file(&keep);
                true
            } else {
                i += 1;
                continue;
            };
            self.dl_keep.remove(i);
            if let Some(d) = self.downloads.iter_mut().find(|d| d.id == id) {
                if ok {
                    d.state = "done".into();
                    d.reason.clear();
                    if let Ok(m) = std::fs::metadata(&fin) {
                        d.received = m.len() as i64;
                        d.total = d.received;
                    }
                } else {
                    d.state = "failed".into();
                    d.reason = "Couldn\u{2019}t keep the file".into();
                }
            }
            self.save_downloads();
            self.mark_all();
            self.push_downloads();
        }
    }

    /// Closes the hidden pages whose downloads have all ended.
    fn release_dl_hosts(&mut self) {
        let live: HashSet<u64> = self.dl_ops.keys().filter_map(|id| self.dl_tabs.get(id).copied()).collect();
        let mut i = 0;
        while i < self.dl_hosts.len() {
            if live.contains(&self.dl_hosts[i].1.id) {
                i += 1;
                continue;
            }
            let (_, t) = self.dl_hosts.remove(i);
            if let Some(v) = t.view {
                v.close();
            }
        }
    }

    /// Downloads still running (they stop if Searchable closes).
    fn live_downloads(&self) -> usize {
        self.downloads.iter().filter(|d| self.dl_ops.contains_key(&d.id) && (d.state == "progress" || d.state == "paused")).count()
    }

    /// Before Searchable closes (last window, or Quit) with downloads running: asks first.
    /// Returns true when closing can go ahead now.
    fn confirm_close(&mut self, wi: usize, all: bool) -> bool {
        let live = self.live_downloads();
        if live == 0 || self.quit_ok || !(all || self.windows.len() == 1) {
            return true;
        }
        let w = &self.windows[wi];
        let asking = matches!(w.pending, Some(Pending::Quit { .. })) || w.pending_queue.iter().any(|p| matches!(p, Pending::Quit { .. }));
        if !asking {
            let win = w.id;
            self.windows[wi].pending_queue.push_back(Pending::Quit { win, all, count: live });
            // A menu or panel makes way for the question (a page's own question goes first).
            if !matches!(self.windows[wi].popup.kind, PopupKind::None | PopupKind::Tip | PopupKind::Box) {
                self.hide_popup(wi);
            }
            self.next_pending(wi);
        }
        false
    }

    /// The download list as a window shows it (private downloads only in private windows).
    fn download_json(&self, private: bool) -> Vec<Value> {
        self.downloads
            .iter()
            .filter(|d| private || !d.private)
            .take(40)
            .map(|d| {
                let name = std::path::Path::new(&d.path)
                    .file_name()
                    .map(|n| n.to_string_lossy().to_string())
                    .unwrap_or_else(|| d.url.rsplit('/').next().unwrap_or("download").to_string());
                let eta = match (self.dl_started.get(&d.id), d.state.as_str()) {
                    (Some((t, _)), "progress") if d.total > 0 && d.received > 0 => {
                        let rate = d.received as f64 / t.elapsed().as_secs_f64().max(0.5);
                        ((d.total - d.received) as f64 / rate.max(1.0)).round() as i64
                    }
                    _ => -1,
                };
                let exists = d.state == "done" && std::path::Path::new(&d.path).exists();
                json!({"id": d.id, "name": name, "state": d.state, "received": d.received, "total": d.total,
                       "host": host_of(&d.url), "eta": eta, "exists": exists, "ts": d.ts, "reason": d.reason, "held": self.dl_held.contains(&d.id)})
            })
            .collect()
    }

    /// Toolbar button: number of running downloads and their overall progress (-1: unknown).
    fn download_badge(&self, private: bool) -> Value {
        let live: Vec<&store::Download> =
            self.downloads.iter().filter(|d| (private || !d.private) && (d.state == "progress" || d.state == "paused")).collect();
        if live.is_empty() {
            return Value::Null;
        }
        let (r, t): (i64, i64) = live.iter().fold((0, 0), |a, d| (a.0 + d.received, a.1 + d.total.max(0)));
        let known = live.iter().all(|d| d.total > 0);
        json!({"n": live.len(), "p": if known && t > 0 { r as f64 / t as f64 } else { -1.0 }})
    }

    fn show_downloads(&mut self, wi: usize, anchor: (i32, i32)) {
        let list = self.download_json(self.windows[wi].private);
        self.show_popup(wi, PopupKind::Downloads, json!({"width": 360, "dl": list}), anchor, true);
    }

    fn push_downloads(&mut self) {
        self.dl_pushed = Instant::now();
        for w in &self.windows {
            if w.popup.kind == PopupKind::Downloads {
                if let Some(p) = &w.popup.view {
                    let list = self.download_json(w.private);
                    wv::post_json(&p.wv, &json!({"t": "update", "dl": list}).to_string());
                }
            }
        }
    }

    fn download_action(&mut self, wi: usize, id: &str) {
        let (act, num) = id.split_once(':').unwrap_or((id, ""));
        let num: u64 = num.parse().unwrap_or(0);
        let path = self.downloads.iter().find(|d| d.id == num).map(|d| d.path.clone()).unwrap_or_default();
        match act {
            "dlopen" => {
                if std::path::Path::new(&path).exists() {
                    self.hide_popup(wi);
                    sys::shell_open(&path);
                }
                return;
            }
            "dlshow" => {
                self.hide_popup(wi);
                sys::show_in_folder(&path);
                return;
            }
            "dlfolder" => {
                self.hide_popup(wi);
                sys::shell_open(&sys::downloads_dir().to_string_lossy());
                return;
            }
            "dlkeep" => {
                // The held file is complete at its final name; a second name for it survives the
                // engine deleting its copy when the held download is cancelled.
                let Some(fin) = self.downloads.iter().find(|d| d.id == num).map(|d| PathBuf::from(&d.path)) else { return };
                let Some(name) = fin.file_name().map(|n| n.to_string_lossy().to_string()) else { return };
                let keep = fin.with_file_name(format!(".{name}.searchable-keep"));
                let _ = std::fs::remove_file(&keep);
                let saved = std::fs::hard_link(&fin, &keep).is_ok() || std::fs::copy(&fin, &keep).is_ok();
                if !saved || !self.dl_held.contains(&num) {
                    let _ = std::fs::remove_file(&keep);
                    self.toast("Couldn\u{2019}t keep the file");
                    return;
                }
                self.dl_keep.push((num, keep, fin, Instant::now()));
                if let Some(op) = self.dl_ops.get(&num) {
                    unsafe {
                        let _ = op.Cancel();
                    }
                }
                unsafe {
                    SetTimer(Some(self.msg_hwnd), win::TIMER_DL, 1000, None);
                }
            }
            "dlcancel" => {
                if let Some(op) = self.dl_ops.get(&num) {
                    unsafe {
                        let _ = op.Cancel();
                    }
                }
            }
            "dlpause" => {
                if let Some(op) = self.dl_ops.get(&num) {
                    unsafe {
                        let _ = op.Pause();
                    }
                    if let Some(d) = self.downloads.iter_mut().find(|d| d.id == num) {
                        d.state = "paused".into();
                    }
                }
            }
            "dlresume" => {
                if let Some(op) = self.dl_ops.get(&num) {
                    unsafe {
                        let _ = op.Resume();
                    }
                    if let Some(d) = self.downloads.iter_mut().find(|d| d.id == num) {
                        d.state = "progress".into();
                    }
                }
            }
            "dlretry" => {
                let url = self.downloads.iter().find(|d| d.id == num).map(|d| d.url.clone()).unwrap_or_default();
                self.downloads.retain(|d| d.id != num);
                if url.starts_with("http") {
                    if let Some(v) = self.active_view(wi) {
                        // Starting the address again in the current page triggers a new download.
                        wv::navigate(&v.wv, &url);
                    }
                }
            }
            "dlremove" => {
                if let Some(op) = self.dl_ops.remove(&num) {
                    unsafe {
                        let _ = op.Cancel();
                    }
                }
                self.downloads.retain(|d| d.id != num);
            }
            "dlclear" => {
                let live: HashSet<u64> = self.dl_ops.keys().copied().collect();
                self.downloads.retain(|d| live.contains(&d.id));
            }
            _ => return,
        }
        self.save_downloads();
        self.mark_all();
        self.push_downloads();
    }

    // -----------------------------------------------------------------------------------------
    // Right-click menu (engine items, Searchable's menu)
    // -----------------------------------------------------------------------------------------

    fn on_context_menu(&mut self, win: u64, tab: u64, args: ICoreWebView2ContextMenuRequestedEventArgs, deferral: ICoreWebView2Deferral) {
        // A Glance's page uses the menu of the window it floats over.
        let glance_wi = self.glance.as_ref().filter(|g| g.tab.id == tab).and_then(|g| self.wi(g.win));
        let Some((wi, _)) = self.find(win, tab).or(glance_wi.map(|w| (w, 0))) else {
            log("context menu: tab not found");
            unsafe {
                let _ = deferral.Complete();
            }
            return;
        };
        log("context menu requested");
        self.ctx_cancel(wi);
        let (mut link, mut selection, mut editable, mut src) = (String::new(), String::new(), false, String::new());
        let mut kind = COREWEBVIEW2_CONTEXT_MENU_TARGET_KIND::default();
        unsafe {
            if let Ok(t) = args.ContextMenuTarget() {
                let _ = t.Kind(&mut kind);
                editable = get_bool(|b| t.IsEditable(b));
                if get_bool(|b| t.HasLinkUri(b)) {
                    link = get_str(|p| t.LinkUri(p));
                }
                if get_bool(|b| t.HasSelection(b)) {
                    selection = get_str(|p| t.SelectionText(p));
                }
                if get_bool(|b| t.HasSourceUri(b)) {
                    src = get_str(|p| t.SourceUri(p));
                }
            }
        }
        let _ = src;
        let mut items: Vec<Value> = Vec::new();
        let web_link = link.starts_with("http://") || link.starts_with("https://");
        if web_link {
            items.push(json!({"type":"item","id":"ctxx:tab","label":"Open link in new tab","icon":"plus"}));
            items.push(json!({"type":"item","id":"ctxx:win","label":"Open link in new window","icon":"window"}));
            if !self.windows[wi].private {
                items.push(json!({"type":"item","id":"ctxx:private","label":"Open link in private window","icon":"private"}));
                let cur = self.windows[wi].tabs.iter().find(|t| t.id == tab).map(|t| t.profile.clone()).unwrap_or_default();
                for p in self.profiles.iter().filter(|p| p.id != cur).take(4) {
                    let name = if p.name.is_empty() { p.email.clone() } else { p.name.clone() };
                    items.push(json!({"type":"item","id":format!("ctxx:as:{}", p.id),"label":format!("Open link as {name}"),"icon":"plus"}));
                }
            }
            items.push(json!({"type":"sep"}));
        }
        // The engine's own items (copy, paste, save, inspect, spelling...), minus the ones
        // Searchable replaces or that only make sense in Edge.
        const HIDE: &[&str] = &[
            "openLinkInNewWindow", "openLinkInNewTab", "webCapture", "share", "readAloud", "addToCollections",
            "openLinkInSplitScreen", "searchWebFor", "translate", "visualSearch", "sendTabToDevices", "copyLinkToHighlight",
        ];
        fn icon_for(name: &str) -> &'static str {
            match name {
                "back" => "back",
                "forward" => "forward",
                "reload" => "reload",
                "saveAs" | "saveLinkAs" | "saveImageAs" | "saveMediaAs" | "saveFrameAs" => "download",
                "print" => "print",
                "copy" | "copyLinkLocation" | "copyImage" | "copyImageLocation" | "copyMediaLocation" | "copyLinkText" => "copy",
                "paste" | "pasteAndMatchStyle" | "pasteAsPlainText" => "copy",
                "cut" => "edit",
                "inspectElement" | "viewPageSource" | "viewFrameSource" => "code",
                "openImageInNewTab" | "openMediaInNewTab" => "external",
                "loop" | "showAllControls" => "check",
                "mute" | "unmute" => "sound",
                _ => "blank",
            }
        }
        fn add(items: &mut Vec<Value>, list: &ICoreWebView2ContextMenuItemCollection, depth: u32) {
            unsafe {
                let mut n = 0u32;
                let _ = list.Count(&mut n);
                for i in 0..n {
                    let Ok(it) = list.GetValueAtIndex(i) else { continue };
                    let name = get_str(|p| it.Name(p));
                    if HIDE.contains(&name.as_str()) {
                        continue;
                    }
                    let mut k = COREWEBVIEW2_CONTEXT_MENU_ITEM_KIND::default();
                    let _ = it.Kind(&mut k);
                    if k == COREWEBVIEW2_CONTEXT_MENU_ITEM_KIND_SEPARATOR {
                        if items.last().map(|l| l["type"] != "sep").unwrap_or(false) {
                            items.push(json!({"type":"sep"}));
                        }
                        continue;
                    }
                    let label = get_str(|p| it.Label(p)).replace("&&", "\u{1}").replace('&', "").replace('\u{1}', "&");
                    if k == COREWEBVIEW2_CONTEXT_MENU_ITEM_KIND_SUBMENU {
                        if depth < 2 {
                            if let Ok(children) = it.Children() {
                                if items.last().map(|l| l["type"] != "sep").unwrap_or(false) {
                                    items.push(json!({"type":"sep"}));
                                }
                                let _ = &label;
                                add(items, &children, depth + 1);
                                items.push(json!({"type":"sep"}));
                            }
                        }
                        continue;
                    }
                    let mut cmd = 0i32;
                    let _ = it.CommandId(&mut cmd);
                    let enabled = get_bool(|b| it.IsEnabled(b));
                    let checked = (k == COREWEBVIEW2_CONTEXT_MENU_ITEM_KIND_CHECK_BOX || k == COREWEBVIEW2_CONTEXT_MENU_ITEM_KIND_RADIO)
                        && get_bool(|b| it.IsChecked(b));
                    let kbd = get_str(|p| it.ShortcutKeyDescription(p));
                    let ico = if checked { "check" } else { icon_for(&name) };
                    items.push(json!({"type":"item","id":format!("ctx:{cmd}"),"label":label,"icon":ico,"kbd":kbd,"disabled":!enabled}));
                }
            }
        }
        if let Ok(list) = unsafe { args.MenuItems() } {
            add(&mut items, &list, 0);
        }
        let sel_trim: String = selection.split_whitespace().collect::<Vec<_>>().join(" ");
        if !sel_trim.is_empty() && !editable {
            let shown: String = if sel_trim.chars().count() > 28 { sel_trim.chars().take(28).collect::<String>() + "\u{2026}" } else { sel_trim.clone() };
            let name = engine(&self.settings.search).name;
            let pos = items.iter().position(|i| i["type"] == "sep").map(|p| p + 1).unwrap_or(items.len());
            items.insert(pos.min(items.len()), json!({"type":"item","id":"ctxx:search","label":format!("Search {name} for \u{201c}{shown}\u{201d}"),"icon":"search"}));
        }
        items.dedup_by(|a, b| a["type"] == "sep" && b["type"] == "sep");
        while items.last().map(|l| l["type"] == "sep" || l["type"] == "label").unwrap_or(false) {
            items.pop();
        }
        while items.first().map(|l| l["type"] == "sep").unwrap_or(false) {
            items.remove(0);
        }
        if items.is_empty() {
            unsafe {
                let _ = deferral.Complete();
            }
            return;
        }
        let mut pt = POINT::default();
        unsafe {
            let _ = GetCursorPos(&mut pt);
        }
        self.windows[wi].ctx = Some(CtxPending { args, deferral, tab, link, selection: sel_trim });
        self.show_popup(wi, PopupKind::Context, json!({"items": items, "width": 270}), (pt.x + 2, pt.y + 2), false);
    }

    /// Completes a waiting right-click menu without a choice.
    fn ctx_cancel(&mut self, wi: usize) {
        if let Some(c) = self.windows[wi].ctx.take() {
            unsafe {
                let _ = c.deferral.Complete();
            }
        }
    }

    fn ctx_pick(&mut self, wi: usize, id: &str) {
        let Some(c) = self.windows[wi].ctx.take() else {
            self.hide_popup(wi);
            return;
        };
        if let Some(cmd) = id.strip_prefix("ctx:").and_then(|n| n.parse::<i32>().ok()) {
            unsafe {
                let _ = c.args.SetSelectedCommandId(cmd);
                let _ = c.deferral.Complete();
            }
            self.hide_popup(wi);
            return;
        }
        unsafe {
            let _ = c.deferral.Complete();
        }
        self.hide_popup(wi);
        let profile = self.windows[wi].tabs.iter().find(|t| t.id == c.tab).map(|t| t.profile.clone()).unwrap_or_default();
        let private = self.windows[wi].private;
        let after = self.windows[wi].tabs.iter().position(|t| t.id == c.tab).map(|i| i + 1);
        match id {
            "ctxx:tab" => {
                self.open_tab(wi, &c.link, false, after);
            }
            "ctxx:win" => {
                let prof = if profile.is_empty() { self.windows[wi].profile.clone() } else { profile };
                self.new_window(private, &prof, vec![SessTab { url: c.link, title: String::new(), ..Default::default() }], 0, None, false);
            }
            "ctxx:private" => {
                self.new_window(true, "main", vec![SessTab { url: c.link, title: String::new(), ..Default::default() }], 0, None, false);
            }
            "ctxx:search" => {
                // Always a search, even for text that looks like an address.
                let url = crate::util::search_url(&self.settings.search, &c.selection);
                self.open_tab(wi, &url, true, after);
            }
            _ => {
                if let Some(pid) = id.strip_prefix("ctxx:as:") {
                    let pid = pid.to_string();
                    self.open_tab_as(wi, &c.link, &pid);
                }
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Page boxes (dialogs, permissions, sign-in, open app) and the find bar
    // -----------------------------------------------------------------------------------------

    /// Where a page box or the find bar goes: top-center (boxes) or top-right (find) of the page.
    fn box_anchor(&self, wi: usize, kind: PopupKind, w_css: f64) -> (i32, i32) {
        let (_, content, _) = self.geometry(wi);
        let w = &self.windows[wi];
        let scale = win::dpi_scale(w.hwnd);
        let mut pt = if kind == PopupKind::Find {
            POINT { x: content.right - (10.0 * scale) as i32, y: content.top + (10.0 * scale) as i32 }
        } else {
            POINT { x: (content.left + content.right) / 2 - ((w_css * scale) / 2.0) as i32, y: content.top + (14.0 * scale) as i32 }
        };
        unsafe {
            let _ = windows::Win32::Graphics::Gdi::ClientToScreen(w.hwnd, &mut pt);
        }
        (pt.x, pt.y)
    }

    fn queue_pending(&mut self, p: Pending) {
        let Some((wi, _)) = self.find(0, p.tab()) else {
            // A page preloaded while typing can't ask anything (and refused, it would be shown
            // with e.g. a failed sign-in): it is dropped, and Enter loads the address normally.
            let tab = p.tab();
            if let Some(pw) = self.windows.iter().position(|w| w.prerender.as_ref().map(|t| t.id == tab).unwrap_or(false)) {
                self.drop_prerender(pw);
            }
            p.resolve(false, &json!({"save": false}));
            return;
        };
        self.windows[wi].pending_queue.push_back(p);
        if self.windows[wi].pending.is_none() {
            self.next_pending(wi);
        }
    }

    fn next_pending(&mut self, wi: usize) {
        if self.windows[wi].pending.is_some() {
            return;
        }
        // Requests from closed tabs are refused; background tabs wait until they are shown.
        let mut i = 0;
        while i < self.windows[wi].pending_queue.len() {
            let t = self.windows[wi].pending_queue[i].tab();
            if t != 0 && self.ti(wi, t).is_none() {
                if let Some(p) = self.windows[wi].pending_queue.remove(i) {
                    p.resolve(false, &json!({"save": false}));
                }
            } else {
                i += 1;
            }
        }
        let active = self.windows[wi].active;
        // The find bar and print box stay open until closed: a question from the page in front
        // takes their place (else the page would wait, looking frozen, behind them).
        if matches!(self.windows[wi].popup.kind, PopupKind::Find | PopupKind::Print)
            && self.windows[wi].pending_queue.iter().any(|p| p.tab() == active || p.tab() == 0)
        {
            self.hide_popup(wi);
            if self.windows[wi].pending.is_some() {
                return;
            }
        }
        if !matches!(self.windows[wi].popup.kind, PopupKind::None | PopupKind::Tip) || !self.windows[wi].popup.ready || self.windows[wi].popup.view.is_none() {
            return;
        }
        let Some(pos) = self.windows[wi].pending_queue.iter().position(|p| p.tab() == active || p.tab() == 0) else { return };
        let Some(p) = self.windows[wi].pending_queue.remove(pos) else { return };
        let tab = p.tab();
        let page_host = |u: &str| {
            let h = host_of(u);
            if h.is_empty() { "This page".to_string() } else { h.trim_start_matches("www.").to_string() }
        };
        let tab_url = self.windows[wi].tabs.iter().find(|t| t.id == tab).map(|t| t.url.clone()).unwrap_or_default();
        let b = unsafe {
            match &p {
                Pending::Dialog(_, a, _) => {
                    let mut k = COREWEBVIEW2_SCRIPT_DIALOG_KIND::default();
                    let _ = a.Kind(&mut k);
                    let msg = get_str(|s| a.Message(s));
                    let who = page_host(&get_str(|s| a.Uri(s)));
                    match k {
                        COREWEBVIEW2_SCRIPT_DIALOG_KIND_ALERT => json!({"title": format!("{who} says"), "text": msg,
                            "buttons": [{"id":"ok","label":"OK","primary":true,"accept":true}]}),
                        COREWEBVIEW2_SCRIPT_DIALOG_KIND_CONFIRM => json!({"title": format!("{who} says"), "text": msg,
                            "buttons": [{"id":"cancel","label":"Cancel"},{"id":"ok","label":"OK","primary":true,"accept":true}]}),
                        COREWEBVIEW2_SCRIPT_DIALOG_KIND_PROMPT => json!({"title": format!("{who} says"), "text": msg,
                            "inputs": [{"id":"text","value": get_str(|s| a.DefaultText(s))}],
                            "buttons": [{"id":"cancel","label":"Cancel"},{"id":"ok","label":"OK","primary":true,"accept":true}]}),
                        _ => json!({"icon":"info","title":"Leave this site?","text":"Changes you made may not be saved.",
                            "buttons": [{"id":"cancel","label":"Stay"},{"id":"ok","label":"Leave","primary":true,"accept":true}]}),
                    }
                }
                Pending::Permission(_, a, _) => {
                    let mut k = COREWEBVIEW2_PERMISSION_KIND::default();
                    let _ = a.PermissionKind(&mut k);
                    let (icon, what) = match k {
                        COREWEBVIEW2_PERMISSION_KIND_MICROPHONE => ("sound", "Use your microphone"),
                        COREWEBVIEW2_PERMISSION_KIND_CAMERA => ("info", "Use your camera"),
                        COREWEBVIEW2_PERMISSION_KIND_GEOLOCATION => ("globe", "Know your location"),
                        COREWEBVIEW2_PERMISSION_KIND_NOTIFICATIONS => ("info", "Show notifications"),
                        COREWEBVIEW2_PERMISSION_KIND_OTHER_SENSORS => ("info", "Use your device's motion sensors"),
                        COREWEBVIEW2_PERMISSION_KIND_CLIPBOARD_READ => ("copy", "See text and images you copy"),
                        COREWEBVIEW2_PERMISSION_KIND_MULTIPLE_AUTOMATIC_DOWNLOADS => ("download", "Download multiple files"),
                        COREWEBVIEW2_PERMISSION_KIND_FILE_READ_WRITE => ("folder", "Edit files on your computer"),
                        COREWEBVIEW2_PERMISSION_KIND_LOCAL_FONTS => ("edit", "Use the fonts on your computer"),
                        COREWEBVIEW2_PERMISSION_KIND_MIDI_SYSTEM_EXCLUSIVE_MESSAGES => ("sound", "Control your MIDI devices"),
                        COREWEBVIEW2_PERMISSION_KIND_WINDOW_MANAGEMENT => ("window", "Manage windows on all your displays"),
                        _ => ("info", "Use a feature of your device"),
                    };
                    let who = page_host(&get_str(|s| a.Uri(s)));
                    json!({"title": format!("{who} wants to"), "line": {"icon": icon, "text": what},
                        "buttons": [{"id":"block","label":"Block"},{"id":"allow","label":"Allow","primary":true,"accept":true}]})
                }
                Pending::Auth(_, a, _) => {
                    let who = page_host(&get_str(|s| a.Uri(s)));
                    json!({"icon":"lock","title":"Sign in","text": format!("{who} asks for a username and password. Your connection to this site is {}.",
                            if get_str(|s| a.Uri(s)).starts_with("https://") { "private" } else { "not private" }),
                        "inputs": [{"id":"user","placeholder":"Username"},{"id":"pass","placeholder":"Password","password":true}],
                        "buttons": [{"id":"cancel","label":"Cancel"},{"id":"ok","label":"Sign in","primary":true,"accept":true}]})
                }
                Pending::Unresponsive(_) => {
                    let who = page_host(&tab_url);
                    json!({"icon":"info","title":"This page isn\u{2019}t responding","text": format!("{who} is busy or stuck. You can wait for it, or reload it (unsaved changes on it may be lost)."),
                        "buttons": [{"id":"cancel","label":"Wait"},{"id":"ok","label":"Reload","primary":true,"accept":true}]})
                }
                Pending::Quit { count, .. } => {
                    let what = if *count == 1 { "A download is".to_string() } else { format!("{count} downloads are") };
                    json!({"icon":"download","title":"Close Searchable?","text": format!("{what} still running and will be canceled if you close Searchable now."),
                        "buttons": [{"id":"cancel","label":"Keep downloading"},{"id":"ok","label":"Close anyway","primary":true,"accept":true}]})
                }
                Pending::External(_, a, _) => {
                    let uri = get_str(|s| a.Uri(s));
                    let scheme = uri.split(':').next().unwrap_or("").to_string();
                    let origin = get_str(|s| a.InitiatingOrigin(s));
                    let who = if origin.is_empty() { page_host(&tab_url) } else { page_host(&origin) };
                    json!({"icon":"external","title":"Open app?","text": format!("{who} wants to open a \u{201c}{scheme}\u{201d} link with an app on your computer."),
                        "buttons": [{"id":"cancel","label":"Cancel"},{"id":"ok","label":"Open app","primary":true,"accept":true}]})
                }
            }
        };
        let passive = matches!(p, Pending::Permission(..) | Pending::External(..));
        let mut b = b;
        b["passive"] = json!(passive);
        b["defaultCancel"] = json!(matches!(p, Pending::Quit { .. }));
        self.windows[wi].pending = Some(p);
        let width = 400.0;
        let anchor = self.box_anchor(wi, PopupKind::Box, width);
        self.show_popup(wi, PopupKind::Box, json!({"width": width, "box": b}), anchor, false);
        self.windows[wi].popup.passive = passive;
    }

    /// Called whenever the popup is about to show something else or hide: unanswered page boxes
    /// are cancelled/denied and the find highlight is cleared.
    fn popup_closing(&mut self, wi: usize) {
        match self.windows[wi].popup.kind {
            PopupKind::Box => {
                if let Some(p) = self.windows[wi].pending.take() {
                    p.resolve(false, &json!({"save": false}));
                }
                // Further requests are shown once the popup is free again (see hide_popup).
            }
            PopupKind::Find => {
                let tab = self.windows[wi].find_tab;
                if let Some(f) = self.find_of(tab) {
                    unsafe {
                        let _ = f.Stop();
                    }
                }
            }
            _ => {}
        }
    }

    /// Searchable's print box (instead of the engine's print preview).
    fn show_print(&mut self, wi: usize) {
        let Some(ti) = self.active_ti(wi) else { return };
        if self.windows[wi].tabs[ti].view.is_none() {
            return;
        }
        let (printers, default) = sys::printers();
        let width = 380.0;
        let anchor = self.box_anchor(wi, PopupKind::Box, width);
        let title = tab_title(&self.windows[wi].tabs[ti]);
        self.show_popup(wi, PopupKind::Print, json!({"width": width, "print": {"printers": printers, "default": default, "title": title}}), anchor, false);
    }

    fn print_now(&mut self, wi: usize, o: &Value, pdf: Option<PathBuf>) {
        let (Some(v), Some(env)) = (self.active_view(wi), self.env.clone()) else { return };
        let Ok(env6) = env.cast::<ICoreWebView2Environment6>() else { return };
        unsafe {
            let Ok(ps) = env6.CreatePrintSettings() else { return };
            let _ = ps.SetOrientation(if o["landscape"].as_bool().unwrap_or(false) {
                COREWEBVIEW2_PRINT_ORIENTATION_LANDSCAPE
            } else {
                COREWEBVIEW2_PRINT_ORIENTATION_PORTRAIT
            });
            let _ = ps.SetShouldPrintHeaderAndFooter(o["headers"].as_bool().unwrap_or(false));
            let _ = ps.SetShouldPrintBackgrounds(o["backgrounds"].as_bool().unwrap_or(false));
            if let Ok(ps2) = ps.cast::<ICoreWebView2PrintSettings2>() {
                let pages = o["pages"].as_str().unwrap_or("").trim().to_string();
                if !pages.is_empty() {
                    let _ = ps2.SetPageRanges(&HSTRING::from(pages));
                }
                let _ = ps2.SetCopies(o["copies"].as_i64().unwrap_or(1).clamp(1, 99) as i32);
                let _ = ps2.SetColorMode(if o["color"].as_bool().unwrap_or(true) {
                    COREWEBVIEW2_PRINT_COLOR_MODE_COLOR
                } else {
                    COREWEBVIEW2_PRINT_COLOR_MODE_GRAYSCALE
                });
                if pdf.is_none() {
                    if let Some(name) = o["printer"].as_str().filter(|n| !n.is_empty()) {
                        let _ = ps2.SetPrinterName(&HSTRING::from(name));
                    }
                }
            }
            match pdf {
                Some(path) => {
                    if let Ok(w7) = v.wv.cast::<ICoreWebView2_7>() {
                        let _ = w7.PrintToPdf(
                            &HSTRING::from(path.as_os_str()),
                            &ps,
                            &PrintToPdfCompletedHandler::create(Box::new(|hr, ok| {
                                dispatch(Ev::PrintDone(if hr.is_ok() && ok { "Saved as PDF".into() } else { "Could not save the PDF".into() }));
                                Ok(())
                            })),
                        );
                    }
                }
                None => {
                    if let Ok(w16) = v.wv.cast::<ICoreWebView2_16>() {
                        self.toast("Printing\u{2026}");
                        let _ = w16.Print(
                            &ps,
                            &PrintCompletedHandler::create(Box::new(|hr, status| {
                                let msg = if hr.is_ok() && status == COREWEBVIEW2_PRINT_STATUS_SUCCEEDED {
                                    "Sent to the printer"
                                } else if status == COREWEBVIEW2_PRINT_STATUS_PRINTER_UNAVAILABLE {
                                    "That printer isn\u{2019}t available"
                                } else {
                                    "Could not print this page"
                                };
                                dispatch(Ev::PrintDone(msg.into()));
                                Ok(())
                            })),
                        );
                    }
                }
            }
        }
    }

    fn find_of(&self, tab: u64) -> Option<ICoreWebView2Find> {
        let (wi, ti) = self.find(0, tab)?;
        let v = self.windows[wi].tabs[ti].view.as_ref()?;
        unsafe { v.wv.cast::<ICoreWebView2_28>().ok()?.Find().ok() }
    }

    fn active_find(&self, wi: usize) -> Option<ICoreWebView2Find> {
        self.find_of(self.windows[wi].active)
    }

    fn show_find(&mut self, wi: usize) {
        if self.windows[wi].popup.kind == PopupKind::Find && self.windows[wi].find_tab == self.windows[wi].active {
            if let Some(p) = &self.windows[wi].popup.view {
                wv::post_json(&p.wv, r#"{"t":"findFocus"}"#);
            }
            let hwnd = self.windows[wi].popup.hwnd;
            unsafe {
                let _ = SetForegroundWindow(hwnd);
            }
            return;
        }
        if self.active_view(wi).is_none() {
            return;
        }
        let tab = self.windows[wi].active;
        // Find events are hooked once per page view.
        let current = self.find_of(tab);
        let hooked = match (&current, self.find_hooked.get(&tab)) {
            (Some(c), Some(h)) => c.as_raw() == h.as_raw(),
            _ => false,
        };
        if !hooked {
            if let Some(f) = current {
                unsafe {
                    let mut tok = 0i64;
                    let _ = f.add_MatchCountChanged(&FindMatchCountChangedEventHandler::create(Box::new(move |_, _| { dispatch(Ev::FindCount(tab)); Ok(()) })), &mut tok);
                    let _ = f.add_ActiveMatchIndexChanged(&FindActiveMatchIndexChangedEventHandler::create(Box::new(move |_, _| { dispatch(Ev::FindCount(tab)); Ok(()) })), &mut tok);
                }
                self.find_hooked.insert(tab, f);
            }
        }
        // A selection on the page becomes the search text.
        self.windows[wi].find_tab = tab;
        let text = self.windows[wi].find_text.clone();
        let width = 360.0;
        let anchor = self.box_anchor(wi, PopupKind::Find, width);
        self.show_popup(wi, PopupKind::Find, json!({"width": width, "find": {"text": text}}), anchor, true);
        if !text.is_empty() {
            self.find_start(wi, &text);
        }
    }

    fn find_start(&mut self, wi: usize, text: &str) {
        let Some(f) = self.active_find(wi) else { return };
        let Some(env15) = self.env.as_ref().and_then(|e| e.cast::<ICoreWebView2Environment15>().ok()) else { return };
        unsafe {
            if text.is_empty() {
                let _ = f.Stop();
                if let Some(p) = &self.windows[wi].popup.view {
                    wv::post_json(&p.wv, &json!({"t": "findCount", "i": 0, "n": 0}).to_string());
                }
                return;
            }
            if let Ok(opts) = env15.CreateFindOptions() {
                let _ = opts.SetFindTerm(&HSTRING::from(text));
                let _ = opts.SetSuppressDefaultFindDialog(true);
                let _ = opts.SetShouldHighlightAllMatches(true);
                let _ = opts.SetIsCaseSensitive(false);
                let _ = f.Start(&opts, &FindStartCompletedHandler::create(Box::new(|_| Ok(()))));
            }
        }
    }

    fn on_find_count(&mut self, tab: u64) {
        let Some((wi, _)) = self.find(0, tab) else { return };
        if self.windows[wi].popup.kind != PopupKind::Find || self.windows[wi].find_tab != tab {
            return;
        }
        let Some(f) = self.find_of(tab) else { return };
        let (mut n, mut i) = (0i32, 0i32);
        unsafe {
            let _ = f.MatchCount(&mut n);
            let _ = f.ActiveMatchIndex(&mut i);
        }
        if let Some(p) = &self.windows[wi].popup.view {
            wv::post_json(&p.wv, &json!({"t": "findCount", "i": i, "n": n}).to_string());
        }
    }

    // -----------------------------------------------------------------------------------------
    // Glance (Alt+click a link: preview it over the page)
    // -----------------------------------------------------------------------------------------

    /// Screen rects of the backdrop (the page area) and the Glance card inside it.
    fn glance_rects(&self, wi: usize) -> (RECT, RECT) {
        let (_, content, _) = self.geometry(wi);
        let hwnd = self.windows[wi].hwnd;
        let mut tl = POINT { x: content.left, y: content.top };
        let mut br = POINT { x: content.right, y: content.bottom };
        unsafe {
            let _ = windows::Win32::Graphics::Gdi::ClientToScreen(hwnd, &mut tl);
            let _ = windows::Win32::Graphics::Gdi::ClientToScreen(hwnd, &mut br);
        }
        let page = RECT { left: tl.x, top: tl.y, right: br.x, bottom: br.y };
        let (w, h) = (page.right - page.left, page.bottom - page.top);
        let s = win::dpi_scale(hwnd);
        let mx = ((w as f64 * 0.07) as i32).max((28.0 * s) as i32);
        let my = ((h as f64 * 0.045) as i32).max((18.0 * s) as i32);
        (page, RECT { left: page.left + mx, top: page.top + my, right: page.right - mx, bottom: page.bottom - my })
    }

    fn open_glance(&mut self, wi: usize, ti: usize, url: &str) {
        self.close_glance_now();
        let Some(env) = self.env.clone() else { return };
        self.hide_popup(wi);
        let owner = self.windows[wi].hwnd;
        let private = self.windows[wi].private;
        let profile = {
            let p = self.windows[wi].tabs[ti].profile.clone();
            if private { "private".to_string() } else if p.is_empty() { self.windows[wi].profile.clone() } else { p }
        };
        let (page, card) = self.glance_rects(wi);
        let dim = win::create_dim(owner);
        let hwnd = win::create_glance(owner, is_dark());
        win::set_glance_title(hwnd, &display_url(url));
        let start = scale_rect(card, 0.92);
        unsafe {
            let _ = SetLayeredWindowAttributes(dim, windows::Win32::Foundation::COLORREF(0), 0, LWA_ALPHA);
            let _ = SetWindowPos(dim, Some(HWND_TOP), page.left, page.top, page.right - page.left, page.bottom - page.top, SWP_NOACTIVATE | SWP_SHOWWINDOW);
            let _ = SetWindowPos(hwnd, Some(HWND_TOP), start.left, start.top, start.right - start.left, start.bottom - start.top, SWP_SHOWWINDOW);
            let _ = SetForegroundWindow(hwnd);
        }
        let id = self.next_id();
        let mut tab = new_tab_state(id, url, "");
        tab.profile = profile.clone();
        tab.opener = Some(self.windows[wi].tabs[ti].id);
        let win_id = self.windows[wi].id;
        self.glance = Some(Glance { win: win_id, hwnd, dim, tab, private });
        self.update_esc();
        self.glance_anim_start(GlanceAnim::Open);
        let _ = wv::create_controller(&env, hwnd, &profile, private, move |c| dispatch(Ev::GlanceCreated(id, c)));
    }

    fn on_glance_created(&mut self, id: u64, ctrl: Option<ICoreWebView2Controller>) {
        let Some(ctrl) = ctrl else {
            // Only if it is the preview still being made (not an earlier one's late failure).
            if self.glance.as_ref().map(|g| g.tab.id == id).unwrap_or(false) {
                self.close_glance();
            }
            return;
        };
        let ok = self.glance.as_ref().map(|g| g.tab.id == id && g.tab.view.is_none()).unwrap_or(false);
        let (Some(env), true) = (self.env.clone(), ok) else {
            unsafe {
                let _ = ctrl.Close();
            }
            return;
        };
        let Ok(webview) = (unsafe { ctrl.CoreWebView2() }) else { return };
        let settings = self.settings.clone();
        let g = self.glance.as_mut().unwrap();
        let _ = setup_tab_webview(&webview, &ctrl, &env, g.win, &g.tab, &settings, g.private);
        let url = g.tab.url.clone();
        g.tab.pending_url = None;
        g.tab.view = Some(Wv { ctrl: ctrl.clone(), wv: webview.clone() });
        let hwnd = g.hwnd;
        self.glance_layout();
        unsafe {
            let _ = ctrl.SetIsVisible(true);
            let _ = ctrl.MoveFocus(COREWEBVIEW2_MOVE_FOCUS_REASON_PROGRAMMATIC);
            let _ = SetForegroundWindow(hwnd);
        }
        let page = webview.clone();
        wv::after_identity(&webview, move || wv::navigate(&page, &url));
    }

    /// Sizes the Glance page under its header.
    fn glance_layout(&self) {
        let Some(g) = &self.glance else { return };
        let Some(v) = &g.tab.view else { return };
        let r = win::client_rect(g.hwnd);
        let head = (win::GLANCE_HEADER * win::dpi_scale(g.hwnd)) as i32;
        unsafe {
            let _ = v.ctrl.SetBounds(RECT { left: 0, top: head, right: r.right, bottom: r.bottom.max(head) });
        }
    }

    fn place_glance(&mut self, wi: usize) {
        if !self.glance.as_ref().map(|g| g.win == self.windows[wi].id).unwrap_or(false) || self.glance_anim.is_some() {
            return;
        }
        let (page, card) = self.glance_rects(wi);
        let g = self.glance.as_ref().unwrap();
        unsafe {
            let _ = SetWindowPos(g.dim, None, page.left, page.top, page.right - page.left, page.bottom - page.top, SWP_NOACTIVATE | SWP_NOZORDER);
            let _ = SetWindowPos(g.hwnd, None, card.left, card.top, card.right - card.left, card.bottom - card.top, SWP_NOACTIVATE | SWP_NOZORDER);
            if let Some(v) = &g.tab.view {
                let _ = v.ctrl.NotifyParentWindowPositionChanged();
            }
        }
        self.glance_layout();
    }

    fn glance_title(&mut self) {
        let Some(g) = &mut self.glance else { return };
        let Some(v) = g.tab.view.clone() else { return };
        let title = wv::title(&v.wv);
        let url = wv::source(&v.wv);
        if !url.is_empty() && url != "about:blank" {
            g.tab.url = url.clone();
        }
        g.tab.title = title.clone();
        let shown = if title.is_empty() || title == url { display_url(&g.tab.url) } else { title };
        win::set_glance_title(g.hwnd, &shown);
    }

    /// Closes the Glance with its animation (backdrop fades, card shrinks a little).
    fn close_glance(&mut self) {
        if self.glance.is_none() || matches!(self.glance_anim, Some((_, GlanceAnim::Close | GlanceAnim::Expand))) {
            return;
        }
        self.glance_anim_start(GlanceAnim::Close);
    }

    fn glance_anim_start(&mut self, kind: GlanceAnim) {
        self.glance_anim = Some((Instant::now(), kind));
        unsafe {
            SetTimer(Some(self.msg_hwnd), win::TIMER_ANIM, 15, None);
        }
        self.glance_anim_tick();
    }

    fn glance_anim_tick(&mut self) {
        let stop = |app: &mut App| {
            app.glance_anim = None;
            unsafe {
                let _ = KillTimer(Some(app.msg_hwnd), win::TIMER_ANIM);
            }
        };
        let Some((start, kind)) = self.glance_anim else {
            stop(self);
            return;
        };
        let Some(wi) = self.glance.as_ref().and_then(|g| self.wi(g.win)) else {
            stop(self);
            self.close_glance_now();
            return;
        };
        let dur = match kind {
            GlanceAnim::Open => 210.0,
            GlanceAnim::Close => 140.0,
            GlanceAnim::Expand => 190.0,
        };
        let t = (start.elapsed().as_secs_f64() * 1000.0 / dur).min(1.0);
        let e = 1.0 - (1.0 - t).powi(3);
        let (page, card) = self.glance_rects(wi);
        let (rect, alpha) = match kind {
            GlanceAnim::Open => (scale_rect(card, 0.92 + 0.08 * e), 120.0 * e),
            GlanceAnim::Close => (scale_rect(card, 1.0 - 0.05 * e), 120.0 * (1.0 - e)),
            GlanceAnim::Expand => (lerp_rect(card, page, e), 120.0 * (1.0 - e)),
        };
        if let Some(g) = &self.glance {
            unsafe {
                let _ = SetWindowPos(g.hwnd, None, rect.left, rect.top, rect.right - rect.left, rect.bottom - rect.top, SWP_NOACTIVATE | SWP_NOZORDER);
                let _ = SetLayeredWindowAttributes(g.dim, windows::Win32::Foundation::COLORREF(0), alpha.round() as u8, LWA_ALPHA);
                if let Some(v) = &g.tab.view {
                    let _ = v.ctrl.NotifyParentWindowPositionChanged();
                }
            }
        }
        self.glance_layout();
        if t >= 1.0 {
            stop(self);
            match kind {
                GlanceAnim::Close => self.close_glance_now(),
                GlanceAnim::Expand => self.promote_glance(),
                GlanceAnim::Open => {}
            }
        }
    }

    /// The Glance becomes a normal tab right after the page it came from, already loaded.
    fn promote_glance(&mut self) {
        let Some(mut g) = self.glance.take() else { return };
        self.update_esc();
        let Some(wi) = self.wi(g.win) else {
            self.glance = Some(g);
            self.close_glance_now();
            return;
        };
        let hwnd = self.windows[wi].hwnd;
        if let Some(v) = &g.tab.view {
            unsafe {
                let _ = v.ctrl.SetParentWindow(hwnd);
            }
        }
        let idx = g.tab.opener.and_then(|o| self.ti(wi, o)).map(|i| i + 1).unwrap_or(self.windows[wi].tabs.len());
        let id = g.tab.id;
        g.tab.last_active = Instant::now();
        let tab = std::mem::replace(&mut g.tab, new_tab_state(0, "", ""));
        let at = idx.min(self.windows[wi].tabs.len());
        self.windows[wi].tabs.insert(at, tab);
        unsafe {
            let _ = DestroyWindow(g.hwnd);
            let _ = DestroyWindow(g.dim);
        }
        self.activate_tab(wi, id);
        if let Some(ti) = self.ti(wi, id) {
            self.refresh_tab(wi, ti);
        }
        self.layout(wi);
        unsafe {
            let _ = SetForegroundWindow(hwnd);
        }
        self.focus_content(wi);
        self.session_dirty = true;
        self.mark(wi);
    }

    fn close_glance_now(&mut self) {
        if self.glance_anim.is_some() {
            self.glance_anim = None;
            unsafe {
                let _ = KillTimer(Some(self.msg_hwnd), win::TIMER_ANIM);
            }
        }
        let Some(g) = self.glance.take() else { return };
        self.update_esc();
        unsafe {
            if let Some(v) = &g.tab.view {
                let _ = v.ctrl.Close();
            }
            let _ = DestroyWindow(g.hwnd);
            let _ = DestroyWindow(g.dim);
        }
        if let Some(wi) = self.wi(g.win) {
            let hwnd = self.windows[wi].hwnd;
            unsafe {
                let _ = SetForegroundWindow(hwnd);
            }
            self.focus_content(wi);
        }
    }

    fn glance_cmd(&mut self, cmd: u8) {
        match cmd {
            0 => self.close_glance(),
            1 => {
                if self.glance.is_some() && !matches!(self.glance_anim, Some((_, GlanceAnim::Close | GlanceAnim::Expand))) {
                    self.glance_anim_start(GlanceAnim::Expand);
                }
            }
            2 => {
                let Some(g) = &self.glance else { return };
                let url = g.tab.view.as_ref().map(|v| wv::source(&v.wv)).filter(|u| !u.is_empty()).unwrap_or_else(|| g.tab.url.clone());
                if win::copy_text(g.hwnd, &url) {
                    win::set_glance_title(g.hwnd, "Link copied");
                    unsafe {
                        SetTimer(Some(g.hwnd), 7, 1300, None);
                    }
                }
            }
            9 => self.glance_layout(),
            10 => self.glance_title(),
            _ => {}
        }
    }

    // -----------------------------------------------------------------------------------------
    // Link-address bubble
    // -----------------------------------------------------------------------------------------

    fn on_status_text(&mut self, tab: u64, text: String) {
        let Some((wi, _)) = self.find(0, tab) else { return };
        let w = &self.windows[wi];
        if w.active != tab {
            return;
        }
        let text = if text.is_empty() { text } else { display_status(&text) };
        let (_, content, _) = self.geometry(wi);
        let scale = win::dpi_scale(w.hwnd);
        let m = (6.0 * scale).round() as i32;
        let mut pt = POINT { x: content.left + m, y: content.bottom - m };
        unsafe {
            let _ = windows::Win32::Graphics::Gdi::ClientToScreen(w.hwnd, &mut pt);
        }
        let max_w = ((content.right - content.left) as f64 * 0.6) as i32;
        win::set_status(w.status, &text, pt.x, pt.y, max_w, scale, is_dark());
    }

    /// Bookmarks for the bookmarks page, with their site icons.
    fn bookmarks_json(&self) -> Vec<Value> {
        self.bookmarks
            .items
            .iter()
            .map(|b| json!({"url": b.url, "title": b.title, "ts": b.ts, "folder": b.folder, "icon": self.favicon_for(&b.url)}))
            .collect()
    }

    /// The short name of the site an address belongs to ("Reddit").
    fn site_label_url(&self, url: &str) -> String {
        let host = host_of(url);
        let host = host.trim_start_matches("www.");
        if let Some(n) = self.site_names.get(host) {
            return n.clone();
        }
        let s = site_from_host(host);
        if s.is_empty() { url.to_string() } else { s }
    }

    /// Short, stable tab name: the site's own short name when it declares one, else its domain.
    fn tab_label(&self, t: &Tab) -> String {
        if !(t.url.starts_with("https://") || t.url.starts_with("http://")) {
            return tab_title(t);
        }
        let host = host_of(&t.url);
        let host = host.trim_start_matches("www.");
        if let Some(n) = self.site_names.get(host) {
            return n.clone();
        }
        let s = site_from_host(host);
        if s.is_empty() { tab_title(t) } else { s }
    }

    fn send_state(&mut self, wi: usize) {
        let dark = is_dark();
        let w = &self.windows[wi];
        if !w.ui_ready {
            return;
        }
        let tabs: Vec<Value> = w
            .tabs
            .iter()
            .map(|t| {
                json!({
                    "id": t.id,
                    "title": if self.settings.tab_site_names { self.tab_label(t) } else { tab_title(t) },
                    "full": tab_title(t),
                    "favicon": if t.favicon.is_empty() && !w.private { self.favicons.get(&host_of(&t.url)).cloned().unwrap_or_default() } else { t.favicon.clone() },
                    "loading": t.loading,
                    "audible": t.audible,
                    "muted": t.muted,
                    "sleeping": t.suspended || (t.view.is_none() && !t.creating),
                    "internal": is_internal(&t.url),
                    "acct": if w.private || t.profile.is_empty() || t.profile == "main" { Value::Null } else { json!(self.profile_color(&t.profile)) },
                })
            })
            .collect();
        let nav = match w.tabs.iter().find(|t| t.id == w.active) {
            Some(t) => {
                let web = t.url.starts_with("http://") || t.url.starts_with("https://");
                json!({
                    "url": display_url(&t.url),
                    "raw": t.url,
                    "back": t.back || t.from_newtab,
                    "fwd": t.fwd || (t.url == NEWTAB_URL && t.newtab_fwd.is_some()),
                    "loading": t.loading,
                    // No lock for a site whose invalid certificate the user chose to accept.
                    "secure": t.url.starts_with("https://") && !CERT_ALLOW.with(|c| c.borrow().contains(&host_of(&t.url))),
                    "web": web,
                    "internal": is_internal(&t.url),
                    "bookmarked": self.bookmarks.contains(&t.url),
                    "blocked": t.blocked.get(),
                    "shield": web && self.settings.adblock && blocker::site_enabled(&t.url),
                    "adblock": self.settings.adblock,
                    "store": if w.private { None } else { ext::is_store_page(&t.url) },
                })
            }
            None => json!({}),
        };
        let ext_ok = !w.private;
        let exts = if ext_ok { self.exts.iter().filter(|(_, e)| e.enabled).count() } else { 0 };
        let acct = self.profiles.iter().find(|p| p.id == w.profile).map(|p| self.profile_json(p));
        let state = json!({
            "t": "state",
            "dark": dark,
            "private": w.private,
            "max": win::is_maximized(w.hwnd),
            "tabs": tabs,
            "active": w.active,
            "nav": nav,
            "exts": exts,
            "extOk": ext_ok,
            "card": self.settings.rounded_pages,
            "acct": acct,
            "uiH": self.ui_height(),
            "dl": self.download_badge(w.private),
            "side": match self.side(wi) { Some(true) => "left", Some(false) => "right", None => "" },
        });
        self.ui_post(wi, &state);
    }

    fn on_ui_msg(&mut self, wi: usize, v: Value) {
        // Popups shown while handling this message answer the toolbar request numbered `seq`.
        let id = self.windows[wi].id;
        self.windows[wi].ui_seq_now = v["seq"].as_u64().unwrap_or(0);
        self.on_ui_msg_inner(wi, v);
        if let Some(wi) = self.wi(id) {
            self.windows[wi].ui_seq_now = 0;
        }
    }

    fn on_ui_msg_inner(&mut self, wi: usize, v: Value) {
        let c = v["c"].as_str().unwrap_or("");
        let hwnd = self.windows[wi].hwnd;
        match c {
            "ready" => {
                if let Some(ui) = &self.windows[wi].ui {
                    wv::post_json(&ui.wv, r#"{"t":"ack"}"#);
                }
                if self.windows[wi].ui_ready {
                    // A repeated "ready" (the page retries until acknowledged): nothing else to do.
                    return;
                }
                log("ui ready");
                self.windows[wi].ui_ready = true;
                self.mark(wi);
                self.send_bar(wi);
                // The toolbar keeps the engine's own identity: learn the real Chromium version
                // from it once (pages report it in their detailed client hints).
                if !self.chromium_known && wv::identity_active() {
                    if let Some(ui) = &self.windows[wi].ui {
                        self.chromium_known = true;
                        wv::read_chromium_version(&ui.wv, |v| dispatch(Ev::ChromiumVersion(v)));
                    }
                }
                // Prepare the spare new tab once the first page has had time to load.
                unsafe {
                    SetTimer(Some(self.msg_hwnd), win::TIMER_SPARE, 2500, None);
                }
                if self.windows[wi].pending_focus_address {
                    self.windows[wi].pending_focus_address = false;
                    self.focus_address(wi);
                } else {
                    self.focus_content(wi);
                }
            }
            "nav" => {
                let text = v["text"].as_str().unwrap_or("");
                let url = resolve_input(text, &self.settings.search);
                self.hide_popup(wi);
                if !v["newTab"].as_bool().unwrap_or(false) && self.swap_prerender(wi, &url) {
                    self.focus_content(wi);
                    return;
                }
                if v["newTab"].as_bool().unwrap_or(false) {
                    // Alt+Enter: a page preloaded for this window's address bar is of no use.
                    self.drop_prerender(wi);
                    self.open_tab(wi, &url, true, None);
                } else {
                    let active = self.windows[wi].active;
                    self.navigate(wi, active, &url);
                }
                self.focus_content(wi);
            }
            "newTab" => self.run_cmd(wi, Cmd::NewTab),
            "closeTab" => {
                if let Some(id) = v["id"].as_u64() {
                    self.close_tab(wi, id);
                }
            }
            "activate" => {
                if let Some(id) = v["id"].as_u64() {
                    self.activate_tab(wi, id);
                }
            }
            "moveTab" => {
                if let (Some(id), Some(to)) = (v["id"].as_u64(), v["index"].as_u64()) {
                    if let Some(from) = self.ti(wi, id) {
                        let t = self.windows[wi].tabs.remove(from);
                        let to = (to as usize).min(self.windows[wi].tabs.len());
                        self.windows[wi].tabs.insert(to, t);
                        self.session_dirty = true;
                        self.mark(wi);
                    }
                }
            }
            "mute" => {
                if let Some(id) = v["id"].as_u64() {
                    self.toggle_mute(wi, id);
                }
            }
            "back" => self.run_cmd(wi, Cmd::Back),
            "fwd" => self.run_cmd(wi, Cmd::Forward),
            "reload" => self.run_cmd(wi, Cmd::Reload),
            "stop" => {
                if let Some(v) = self.active_view(wi) {
                    unsafe {
                        let _ = v.wv.Stop();
                    }
                }
            }
            "home" => {
                let active = self.windows[wi].active;
                self.navigate(wi, active, NEWTAB_URL);
            }
            "bookmark" => {
                let x = v["x"].as_f64().unwrap_or(0.0);
                let y = v["y"].as_f64().unwrap_or(0.0);
                let anchor = self.ui_to_screen(wi, x, y);
                self.bookmark_box(wi, anchor, None);
            }
            "openUrl" => {
                let url = v["url"].as_str().unwrap_or("").to_string();
                if url.is_empty() {
                    return;
                }
                if v["newTab"].as_bool().unwrap_or(false) {
                    let idx = self.active_ti(wi).map(|i| i + 1);
                    self.open_tab(wi, &url, !v["bg"].as_bool().unwrap_or(false), idx);
                } else {
                    let active = self.windows[wi].active;
                    self.navigate(wi, active, &url);
                    self.focus_content(wi);
                }
            }
            "barFolder" => {
                let name = v["name"].as_str().unwrap_or("").to_string();
                let anchor = self.ui_to_screen(wi, v["x"].as_f64().unwrap_or(0.0), v["y"].as_f64().unwrap_or(0.0));
                self.folder_menu(wi, &name, anchor, v["right"].as_bool().unwrap_or(false));
            }
            "sideAdd" => {
                let anchor = self.ui_to_screen(wi, v["x"].as_f64().unwrap_or(0.0), v["y"].as_f64().unwrap_or(0.0));
                self.bookmark_box(wi, anchor, None);
            }
            "sideMenu" => {
                let anchor = self.ui_to_screen(wi, v["x"].as_f64().unwrap_or(0.0), v["y"].as_f64().unwrap_or(0.0));
                let cur = self.settings.bookmarks_side.clone();
                let check = |k: &str| if cur == k { "check" } else { "blank" };
                let items = json!([
                    {"type":"item","id":"bmside:left","label":"Sidebar on the left","icon":check("left")},
                    {"type":"item","id":"bmside:right","label":"Sidebar on the right","icon":check("right")},
                    {"type":"item","id":"bmside:top","label":"Bar under the address bar","icon":check("top")},
                    {"type":"sep"},
                    {"type":"item","id":"bookmarks","label":"Manage bookmarks","icon":"star"},
                    {"type":"item","id":"bmhide","label":"Hide bookmarks","icon":"close","kbd":"Ctrl+Shift+B"},
                ]);
                let right = v["right"].as_bool().unwrap_or(false);
                self.show_popup(wi, PopupKind::Menu, json!({"items": items, "width": 260}), anchor, right);
            }
            "bmMove" => {
                // Drag-reorder in the bar/sidebar: put `url` before `before` (or at the end).
                let url = v["url"].as_str().unwrap_or("").to_string();
                // Before a folder: before that folder's first bookmark (folders sit where their
                // first bookmark is).
                let before = v["before"].as_str().map(String::from).or_else(|| {
                    let f = format!("Bookmarks bar / {}", v["beforeFolder"].as_str()?);
                    let deeper = format!("{f} / ");
                    self.bookmarks.items.iter().find(|b| b.folder == f || b.folder.starts_with(&deeper)).map(|b| format!("\u{0}folder:{}", b.url))
                });
                if let Some(from) = self.bookmarks.items.iter().position(|b| b.url == url && (b.folder.is_empty() || b.folder == "Bookmarks bar")) {
                    let item = self.bookmarks.items.remove(from);
                    let to = before
                        .and_then(|b| match b.strip_prefix("\u{0}folder:") {
                            Some(fu) => self.bookmarks.items.iter().position(|x| x.url == fu && x.folder.starts_with("Bookmarks bar / ")),
                            None => self.bookmarks.items.iter().position(|x| x.url == b && (x.folder.is_empty() || x.folder == "Bookmarks bar")),
                        })
                        .unwrap_or_else(|| {
                            self.bookmarks.items.iter().rposition(|x| x.folder.is_empty() || x.folder == "Bookmarks bar").map(|i| i + 1).unwrap_or(self.bookmarks.items.len())
                        });
                    self.bookmarks.items.insert(to.min(self.bookmarks.items.len()), item);
                    self.bookmarks.save();
                    self.mark_all();
                }
            }
            "barMore" => {
                let anchor = self.ui_to_screen(wi, v["x"].as_f64().unwrap_or(0.0), v["y"].as_f64().unwrap_or(0.0));
                let all = self.bar_items();
                let idx: Vec<usize> = v["items"].as_array().map(|a| a.iter().filter_map(|i| i.as_u64().map(|n| n as usize)).collect()).unwrap_or_default();
                let mut urls = Vec::new();
                let mut items = Vec::new();
                for i in idx {
                    let Some(it) = all.get(i) else { continue };
                    match it["kind"].as_str() {
                        Some("url") => {
                            items.push(json!({"type":"item","id":format!("bm:{}", urls.len()),"label":it["title"],"img":it["icon"],"icon":"globe"}));
                            urls.push(it["url"].as_str().unwrap_or("").to_string());
                        }
                        Some("folder") => items.push(json!({"type":"item","id":format!("bmfolder:{}", it["title"].as_str().unwrap_or("")),"label":it["title"],"icon":"folder"})),
                        _ => items.push(json!({"type":"item","id":"bookmarks","label":"All bookmarks","icon":"star"})),
                    }
                }
                self.windows[wi].menu_urls = urls;
                self.show_popup(wi, PopupKind::Menu, json!({"items": items, "width": 280}), anchor, true);
            }
            "barCtx" => {
                let url = v["url"].as_str().unwrap_or("").to_string();
                let anchor = self.ui_to_screen(wi, v["x"].as_f64().unwrap_or(0.0), v["y"].as_f64().unwrap_or(0.0));
                self.windows[wi].menu_urls = vec![url];
                let items = json!([
                    {"type":"item","id":"bmnew:0","label":"Open in new tab","icon":"plus"},
                    {"type":"item","id":"bmwin:0","label":"Open in new window","icon":"window"},
                    {"type":"item","id":"bmedit:0","label":"Edit…","icon":"edit"},
                    {"type":"sep"},
                    {"type":"item","id":"bmdel:0","label":"Delete","icon":"trash"},
                ]);
                self.show_popup(wi, PopupKind::Menu, json!({"items": items, "width": 220}), anchor, false);
            }
            "downloads" => {
                if self.windows[wi].popup.kind == PopupKind::Downloads && v["open"] == true {
                    self.push_downloads();
                } else if self.windows[wi].popup.kind == PopupKind::Downloads {
                    self.hide_popup(wi);
                } else {
                    let anchor = self.ui_to_screen(wi, v["x"].as_f64().unwrap_or(0.0), v["y"].as_f64().unwrap_or(0.0));
                    self.show_downloads(wi, anchor);
                }
            }
            "shield" => self.toggle_site_shield(wi),
            "installExt" => {
                if let Some(id) = v["id"].as_str() {
                    self.install_store_ext(id.to_string());
                }
            }
            "accounts" => {
                let x = v["x"].as_f64().unwrap_or(0.0);
                let y = v["y"].as_f64().unwrap_or(0.0);
                let anchor = self.ui_to_screen(wi, x, y);
                let items = self.accounts_menu(wi);
                self.show_popup(wi, PopupKind::Accounts, json!({"items": items, "width": 300}), anchor, true);
                self.check_account(wi, false);
            }
            "menu" | "tabMenu" | "extMenu" => {
                let x = v["x"].as_f64().unwrap_or(0.0);
                let y = v["y"].as_f64().unwrap_or(0.0);
                let anchor = self.ui_to_screen(wi, x, y);
                if self.windows[wi].popup.visible && v["toggle"].as_bool().unwrap_or(false) {
                    self.hide_popup(wi);
                    return;
                }
                match c {
                    "menu" => {
                        let items = self.main_menu(wi);
                        self.show_popup(wi, PopupKind::Menu, json!({"items": items, "width": 264}), anchor, true);
                    }
                    "tabMenu" => {
                        let id = v["id"].as_u64().unwrap_or(0);
                        let items = self.tab_menu(wi, id);
                        self.show_popup(wi, PopupKind::TabMenu(id), json!({"items": items, "width": 232}), anchor, false);
                    }
                    _ => {
                        self.windows[wi].ext_anchor = anchor;
                        let items = self.ext_menu();
                        self.show_popup(wi, PopupKind::Ext, json!({"items": items, "width": 280}), anchor, true);
                    }
                }
            }
            "suggest" => {
                let text = v["text"].as_str().unwrap_or("").to_string();
                let x = v["x"].as_f64().unwrap_or(0.0);
                let y = v["y"].as_f64().unwrap_or(0.0);
                let width = v["w"].as_f64().unwrap_or(400.0);
                let t0 = Instant::now();
                let (items, auto) = self.suggestions(&text, v["noAuto"].as_bool().unwrap_or(false));
                log(&format!("suggest {:?} in {}us", text, t0.elapsed().as_micros()));
                let anchor = self.ui_to_screen(wi, x, y);
                {
                    let w = &mut self.windows[wi];
                    w.suggest_text = text.clone();
                    w.suggest_items = items;
                    w.suggest_auto = auto;
                }
                self.push_suggestions(wi, true, Some((anchor.0, anchor.1, width)));
                let target = if self.windows[wi].suggest_auto.is_some() {
                    self.windows[wi].suggest_items.first().and_then(|i| i["url"].as_str()).map(String::from)
                } else {
                    None
                };
                self.plan_prerender(wi, target);
                let t = text.trim();
                let looks_like_url = search_query_of(&resolve_input(t, &self.settings.search)).is_none();
                if self.settings.search_suggest && !t.is_empty() && t.len() < 120 && !looks_like_url {
                    crate::omni::spawn_remote(&self.settings.search, text, self.windows[wi].id);
                }
            }
            "suggestSel" => {
                if self.windows[wi].popup.kind == PopupKind::Suggest {
                    if let Some(p) = &self.windows[wi].popup.view {
                        wv::post_json(&p.wv, &json!({"t": "sel", "i": v["i"]}).to_string());
                    }
                }
            }
            "popupHide" => {
                self.hide_popup(wi);
                self.drop_prerender(wi);
            }
            "tip" => {
                // Only when no menu or box is open.
                let p = &self.windows[wi].popup;
                if p.kind == PopupKind::Tip || (p.kind == PopupKind::None && !p.visible) {
                    let text: String = v["text"].as_str().unwrap_or("").chars().take(400).collect();
                    if !text.trim().is_empty() {
                        let anchor = self.ui_to_screen(wi, v["x"].as_f64().unwrap_or(0.0), v["y"].as_f64().unwrap_or(0.0));
                        self.windows[wi].popup.tip_side = match v["align"].as_str() { Some("right") => 1, Some("left") => 2, _ => 0 };
                        self.show_popup(wi, PopupKind::Tip, json!({"width": 0, "tip": text}), anchor, false);
                    }
                }
            }
            "tipHide" => {
                if self.windows[wi].popup.kind == PopupKind::Tip {
                    self.hide_popup(wi);
                }
            }
            "dragOut" => {
                let mut pt = POINT::default();
                unsafe {
                    let _ = GetCursorPos(&mut pt);
                }
                let payload = json!({"width": 240, "ghost": {"title": v["title"], "favicon": v["favicon"]}});
                self.show_popup(wi, PopupKind::Ghost, payload, (pt.x + 14, pt.y + 10), false);
            }
            "dragMove" => {
                if self.windows[wi].popup.kind == PopupKind::Ghost {
                    let mut pt = POINT::default();
                    unsafe {
                        let _ = GetCursorPos(&mut pt);
                        self.windows[wi].popup.anchor = (pt.x + 14, pt.y + 10);
                        let _ = SetWindowPos(self.windows[wi].popup.hwnd, None, pt.x + 14, pt.y + 10, 0, 0, SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE);
                    }
                }
            }
            "dragIn" => {
                if self.windows[wi].popup.kind == PopupKind::Ghost {
                    self.hide_popup(wi);
                }
            }
            "dropOut" => {
                if self.windows[wi].popup.kind == PopupKind::Ghost {
                    self.hide_popup(wi);
                }
                if let Some(id) = v["id"].as_u64() {
                    self.drop_tab(wi, id);
                }
            }
            "warm" => {
                if let Some(id) = v["id"].as_u64() {
                    self.warm_tab(wi, id);
                }
            }
            "focusContent" => self.focus_content(wi),
            "drag" => {
                // A page's question, the find bar and the print box stay (and move with the
                // window); hiding the question would answer it "no".
                if !matches!(self.windows[wi].popup.kind, PopupKind::Box | PopupKind::Find | PopupKind::Print) {
                    self.hide_popup(wi);
                }
                defer(move || unsafe {
                    let _ = ReleaseCapture();
                    let _ = SendMessageW(hwnd, WM_NCLBUTTONDOWN, Some(WPARAM(HTCAPTION as usize)), Some(LPARAM(0)));
                });
            }
            "min" => unsafe {
                let _ = ShowWindow(hwnd, SW_MINIMIZE);
            },
            "max" => unsafe {
                if self.windows[wi].fs.is_some() {
                    self.exit_fs(wi);
                } else if win::is_maximized(hwnd) {
                    let _ = ShowWindow(hwnd, SW_RESTORE);
                } else {
                    let _ = ShowWindow(hwnd, SW_MAXIMIZE);
                }
            },
            "close" => {
                if self.confirm_close(wi, false) {
                    self.close_window(wi);
                }
            }
            _ => {}
        }
    }

    fn ui_to_screen(&self, wi: usize, x: f64, y: f64) -> (i32, i32) {
        let hwnd = self.windows[wi].hwnd;
        let scale = win::dpi_scale(hwnd);
        let mut pt = POINT { x: (x * scale).round() as i32, y: (y * scale).round() as i32 + win::top_strip(hwnd) };
        unsafe {
            let _ = ClientToScreen(hwnd, &mut pt);
        }
        (pt.x, pt.y)
    }

    // -----------------------------------------------------------------------------------------
    // Popups (menus & suggestions)
    // -----------------------------------------------------------------------------------------

    fn show_popup(&mut self, wi: usize, kind: PopupKind, mut payload: Value, anchor: (i32, i32), align_right: bool) {
        if kind != PopupKind::Context {
            self.ctx_cancel(wi);
        }
        if kind != self.windows[wi].popup.kind {
            self.popup_closing(wi);
            self.windows[wi].popup.watched = false;
        }
        {
            // Keep the toolbar's idea of the open menu right: a menu it opened that is replaced
            // by something it did not ask for (find bar, page dialog...) counts as closed.
            let seq_now = self.windows[wi].ui_seq_now;
            let p = &self.windows[wi].popup;
            let continuing = seq_now == 0 && kind == p.kind && p.visible;
            let old = p.ui_seq;
            let new_seq = if seq_now != 0 { seq_now } else if continuing { old } else { 0 };
            if old != 0 && new_seq == 0 && p.visible {
                self.ui_post(wi, &json!({"t": "popupClosed", "kind": "menu", "seq": old}));
            }
            self.windows[wi].popup.ui_seq = new_seq;
            self.windows[wi].popup.passive = false;
        }
        let dark = is_dark();
        let scale = win::dpi_scale(self.windows[wi].hwnd);
        let p = &mut self.windows[wi].popup;
        let Some(view) = p.view.clone() else { return };
        if !p.ready {
            return;
        }
        // Render at the browser window's scale, wherever the popup HWND currently is.
        if let Ok(c3) = view.ctrl.cast::<ICoreWebView2Controller3>() {
            unsafe {
                let _ = c3.SetShouldDetectMonitorScaleChanges(false);
                let _ = c3.SetRasterizationScale(scale);
            }
        }
        p.kind = kind;
        p.anchor = anchor;
        p.align_right = align_right;
        let k = match kind {
            PopupKind::Suggest => "suggest",
            PopupKind::BookmarkBox => "bookmark",
            PopupKind::AccountEdit => "acctEdit",
            PopupKind::Ghost => "ghost",
            PopupKind::Tip => "tip",
            PopupKind::Downloads => "downloads",
            PopupKind::Box => "box",
            PopupKind::Find => "find",
            PopupKind::Print => "print",
            _ => "menu",
        };
        payload["t"] = json!("show");
        payload["kind"] = json!(k);
        payload["dark"] = json!(dark);
        wv::post_json(&view.wv, &payload.to_string());
    }

    fn place_popup(&mut self, wi: usize, w_css: f64, h_css: f64) {
        let hwnd = self.windows[wi].hwnd;
        let scale = win::dpi_scale(hwnd);
        let p = &mut self.windows[wi].popup;
        if p.kind == PopupKind::None {
            return;
        }
        let Some(view) = p.view.clone() else { return };
        let w = (w_css * scale).round() as i32;
        let h = (h_css * scale).round() as i32;
        let (ax, ay) = p.anchor;
        let (mut x, mut y) = match (p.kind, p.tip_side) {
            (PopupKind::Tip, 1) => (ax, ay - h / 2),
            (PopupKind::Tip, 2) => (ax - w, ay - h / 2),
            (PopupKind::Tip, _) => (ax - w / 2, ay),
            _ => (if p.align_right { ax - w } else { ax }, ay),
        };
        unsafe {
            let mon = MonitorFromPoint(POINT { x: ax, y: ay }, MONITOR_DEFAULTTONEAREST);
            let mut mi = MONITORINFO { cbSize: std::mem::size_of::<MONITORINFO>() as u32, ..Default::default() };
            if GetMonitorInfoW(mon, &mut mi).as_bool() {
                let r = mi.rcWork;
                x = x.min(r.right - w).max(r.left);
                if y + h > r.bottom {
                    y = (r.bottom - h).max(r.top);
                }
            }
            // Boxes with text fields take keyboard focus; menus and suggestions never steal it.
            let activate = matches!(p.kind, PopupKind::BookmarkBox | PopupKind::AccountEdit | PopupKind::Find | PopupKind::Print)
                || (p.kind == PopupKind::Box && !p.passive);
            let ex = GetWindowLongW(p.hwnd, GWL_EXSTYLE) as u32;
            let want = if activate { ex & !WS_EX_NOACTIVATE.0 } else { ex | WS_EX_NOACTIVATE.0 };
            if want != ex {
                SetWindowLongW(p.hwnd, GWL_EXSTYLE, want as i32);
            }
            let flags = if activate { SWP_SHOWWINDOW } else { SWP_NOACTIVATE | SWP_SHOWWINDOW };
            let _ = SetWindowPos(p.hwnd, Some(HWND_TOP), x, y, w, h, flags);
            let _ = view.ctrl.SetBounds(RECT { left: 0, top: 0, right: w, bottom: h });
            let _ = view.ctrl.NotifyParentWindowPositionChanged();
            if activate {
                let _ = SetForegroundWindow(p.hwnd);
                let _ = view.ctrl.MoveFocus(COREWEBVIEW2_MOVE_FOCUS_REASON_PROGRAMMATIC);
            }
            p.active = activate;
        }
        p.visible = true;
        let first = !std::mem::replace(&mut p.watched, true);
        if first && matches!(p.kind, PopupKind::Menu | PopupKind::Context | PopupKind::Downloads | PopupKind::TabMenu(_) | PopupKind::Accounts) {
            // These menus never take focus, so clicks elsewhere are watched for to close them.
            self.mouse_down = unsafe { (GetAsyncKeyState(VK_LBUTTON.0 as i32) as u16 & 0x8000) != 0 || (GetAsyncKeyState(VK_RBUTTON.0 as i32) as u16 & 0x8000) != 0 };
            unsafe {
                SetTimer(Some(self.msg_hwnd), win::TIMER_POPUP, 30, None);
            }
        }
        self.update_esc();
    }

    fn hide_popup(&mut self, wi: usize) {
        self.ctx_cancel(wi);
        self.popup_closing(wi);
        let p = &mut self.windows[wi].popup;
        if p.kind == PopupKind::None && !p.visible {
            return;
        }
        let was = p.kind;
        p.kind = PopupKind::None;
        if p.visible {
            p.visible = false;
            unsafe {
                let _ = ShowWindow(p.hwnd, SW_HIDE);
            }
        }
        if let Some(v) = &p.view {
            wv::post_json(&v.wv, r#"{"t":"hide"}"#);
        }
        let kind = match was {
            PopupKind::Suggest => "suggest",
            _ => "menu",
        };
        // A tooltip going away is not a menu closing (the toolbar may have just opened one).
        let seq = std::mem::take(&mut self.windows[wi].popup.ui_seq);
        if was != PopupKind::Tip {
            self.ui_post(wi, &json!({"t": "popupClosed", "kind": kind, "seq": seq}));
        }
        if std::mem::take(&mut self.windows[wi].popup.active) {
            let hwnd = self.windows[wi].hwnd;
            unsafe {
                let _ = SetForegroundWindow(hwnd);
            }
            self.restore_focus(wi);
        }
        self.windows[wi].popup.watched = false;
        self.update_esc();
        let active = self.windows[wi].active;
        if self.windows[wi].pending.is_none() && self.windows[wi].pending_queue.iter().any(|p| p.tab() == active || p.tab() == 0) {
            let id = self.windows[wi].id;
            defer(move || dispatch(Ev::Command(id, Cmd::NextPending)));
        }
    }

    /// Esc in a page goes to Searchable while that page's window shows one of its menus or is
    /// in F11 full screen, and in the Glance.
    fn update_esc(&self) {
        let mut set = HashSet::new();
        for w in &self.windows {
            let menu = w.popup.visible
                && matches!(w.popup.kind, PopupKind::Menu | PopupKind::Context | PopupKind::Downloads | PopupKind::TabMenu(_) | PopupKind::Accounts);
            let fs = w.fs.as_ref().map(|f| !f.html).unwrap_or(false);
            if menu || fs {
                set.insert(w.active);
            }
        }
        if let Some(g) = &self.glance {
            set.insert(g.tab.id);
        }
        ESC_TABS.with(|e| *e.borrow_mut() = set);
    }

    fn on_popup_msg(&mut self, wi: usize, v: Value) {
        match v["c"].as_str().unwrap_or("") {
            "ready" => {
                if let Some(p) = &self.windows[wi].popup.view {
                    wv::post_json(&p.wv, r#"{"t":"ack"}"#);
                }
                if !self.windows[wi].popup.ready {
                    log("popup ready");
                    self.windows[wi].popup.ready = true;
                    self.next_pending(wi);
                }
            }
            "size" => {
                let w = v["w"].as_f64().unwrap_or(200.0);
                let h = v["h"].as_f64().unwrap_or(100.0);
                self.windows[wi].popup.size = (w, h);
                self.place_popup(wi, w, h);
            }
            "boxBtn" => {
                let accept = v["accept"].as_bool().unwrap_or(false);
                let values = v["values"].clone();
                let p = self.windows[wi].pending.take();
                let quit = match &p {
                    Some(Pending::Quit { win, all, .. }) => Some((*win, *all)),
                    _ => None,
                };
                let reload = match &p {
                    Some(Pending::Unresponsive(t)) if accept => Some(*t),
                    _ => None,
                };
                if let Some(t) = reload {
                    if let Some(v) = self.find(0, t).and_then(|(w, i)| self.windows[w].tabs[i].view.clone()) {
                        unsafe {
                            let _ = v.wv.Reload();
                        }
                    }
                }
                if let Some(p) = p {
                    p.resolve(accept, &values);
                }
                // The next waiting request (if any) is shown by hide_popup.
                self.hide_popup(wi);
                self.focus_content(wi);
                if let (Some((win, all)), true) = (quit, accept) {
                    // Running downloads end with Searchable: record that before closing.
                    self.quit_ok = true;
                    let live: Vec<u64> = self.dl_ops.keys().copied().collect();
                    for d in self.downloads.iter_mut().filter(|d| live.contains(&d.id)) {
                        d.state = "cancelled".into();
                        d.reason = "Stopped when Searchable closed".into();
                    }
                    self.save_downloads();
                    if all {
                        self.quit();
                    } else if let Some(wi) = self.wi(win) {
                        self.close_window(wi);
                    }
                    return;
                }
            }
            "findText" => {
                let text = v["text"].as_str().unwrap_or("").to_string();
                self.windows[wi].find_text = text.clone();
                self.find_start(wi, &text);
            }
            "findNext" | "findPrev" => {
                if let Some(f) = self.active_find(wi) {
                    unsafe {
                        let _ = if v["c"] == "findNext" { f.FindNext() } else { f.FindPrevious() };
                    }
                }
            }
            "printGo" => {
                self.hide_popup(wi);
                if v["pdf"].as_bool().unwrap_or(false) {
                    let owner = self.windows[wi].hwnd;
                    let win = self.windows[wi].id;
                    let name = self.active_ti(wi).map(|ti| tab_title(&self.windows[wi].tabs[ti])).unwrap_or_default();
                    let name: String = name.chars().map(|c| if "\\/:*?\"<>|".contains(c) { ' ' } else { c }).collect::<String>().trim().chars().take(80).collect();
                    let opts = v.clone();
                    defer(move || {
                        let p = sys::save_pdf_dialog(owner, &format!("{}.pdf", if name.is_empty() { "Page" } else { &name }));
                        dispatch(Ev::PrintPdf(win, opts, p));
                    });
                } else {
                    self.print_now(wi, &v, None);
                }
            }
            "findClose" => {
                self.hide_popup(wi);
                self.focus_content(wi);
            }
            "hide" => {
                self.hide_popup(wi);
                self.restore_focus(wi);
            }
            "pick" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                let keep = v["keep"].as_bool().unwrap_or(false);
                let kind = self.windows[wi].popup.kind;
                if kind == PopupKind::Context {
                    self.ctx_pick(wi, &id);
                    return;
                }
                if id.starts_with("dl") {
                    self.download_action(wi, &id);
                    return;
                }
                // A folder opens in place of the menu it was picked from.
                if !keep && !id.starts_with("bmfolder:") {
                    self.hide_popup(wi);
                }
                self.run_menu(wi, &id, kind);
                if keep && self.windows[wi].popup.kind == PopupKind::Menu {
                    let items = self.main_menu(wi);
                    if let Some(p) = &self.windows[wi].popup.view {
                        wv::post_json(&p.wv, &json!({"t": "update", "items": items}).to_string());
                    }
                }
            }
            "acctSave" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                let name = v["name"].as_str().unwrap_or("").trim().to_string();
                let color = v["color"].as_str().unwrap_or("").to_string();
                if let Some(p) = self.profiles.iter_mut().find(|p| p.id == id) {
                    if !name.is_empty() && name != p.name {
                        p.name = name;
                        p.custom_name = true;
                    }
                    if store::ACCOUNT_COLORS.contains(&color.as_str()) {
                        p.color = color;
                    }
                }
                store::save_profiles(&self.profiles);
                self.hide_popup(wi);
                self.pages(&json!({"t": "profiles", "profiles": self.profiles_json()}));
                self.mark_all();
            }
            "bmSave" => {
                let url = v["url"].as_str().unwrap_or("").to_string();
                let title = v["title"].as_str().unwrap_or("").trim().to_string();
                let folder = v["folder"].as_str().unwrap_or("Bookmarks bar").to_string();
                if let Some(b) = self.bookmarks.items.iter_mut().find(|b| b.url == url) {
                    if !title.is_empty() {
                        b.title = title;
                    }
                    b.folder = folder;
                }
                self.bookmarks.save();
                self.hide_popup(wi);
                self.mark_all();
            }
            "bmRemove" => {
                let url = v["url"].as_str().unwrap_or("").to_string();
                self.bookmarks.items.retain(|b| b.url != url);
                self.bookmarks.save();
                self.hide_popup(wi);
                self.mark_all();
            }
            "suggestPick" => {
                let i = v["i"].as_u64().unwrap_or(0) as usize;
                if let Some(url) = self.windows[wi].suggestions.get(i).cloned() {
                    self.hide_popup(wi);
                    if !self.swap_prerender(wi, &url) {
                        let active = self.windows[wi].active;
                        self.navigate(wi, active, &url);
                    }
                    self.focus_content(wi);
                }
            }
            _ => {}
        }
    }

    fn main_menu(&self, wi: usize) -> Value {
        let zoom = self
            .active_view(wi)
            .map(|v| {
                let mut z = 1.0f64;
                unsafe {
                    let _ = v.ctrl.ZoomFactor(&mut z);
                }
                (z * 100.0).round() as i64
            })
            .unwrap_or(100);
        let url = self.active_ti(wi).map(|ti| self.windows[wi].tabs[ti].url.clone()).unwrap_or_default();
        let web = url.starts_with("http://") || url.starts_with("https://");
        let mut items = vec![
            json!({"type":"item","id":"newTab","label":"New tab","kbd":"Ctrl+T","icon":"plus"}),
            json!({"type":"item","id":"newWindow","label":"New window","kbd":"Ctrl+N","icon":"window"}),
            json!({"type":"item","id":"newPrivate","label":"New private window","kbd":"Ctrl+Shift+N","icon":"private"}),
            json!({"type":"sep"}),
            json!({"type":"item","id":"history","label":"History","kbd":"Ctrl+H","icon":"clock"}),
            json!({"type":"item","id":"bookmarks","label":"Bookmarks","kbd":"Ctrl+Shift+O","icon":"star"}),
            json!({"type":"item","id":"downloads","label":"Downloads","kbd":"Ctrl+J","icon":"download"}),
            json!({"type":"item","id":"extensions","label":"Extensions","icon":"puzzle"}),
            json!({"type":"sep"}),
            json!({"type":"zoom","value":zoom}),
            json!({"type":"seg","id":"theme","value":self.settings.theme,"options":[["system","Auto"],["light","Light"],["dark","Dark"]]}),
            json!({"type":"sep"}),
            json!({"type":"item","id":"find","label":"Find on page","kbd":"Ctrl+F","icon":"search"}),
            json!({"type":"item","id":"print","label":"Print…","kbd":"Ctrl+P","icon":"print"}),
        ];
        if web && self.settings.adblock {
            let on = blocker::site_enabled(&url);
            items.push(json!({"type":"item","id":"shield","label": if on { "Allow ads on this site" } else { "Block ads on this site" },"icon":"shield"}));
        }
        items.extend([
            json!({"type":"item","id":"fullscreen","label":"Full screen","kbd":"F11","icon":"expand"}),
            json!({"type":"item","id":"devtools","label":"Developer tools","kbd":"F12","icon":"code"}),
            json!({"type":"sep"}),
            json!({"type":"item","id":"settings","label":"Settings","kbd":"Ctrl+,","icon":"gear"}),
            json!({"type":"item","id":"exit","label":"Quit Searchable","icon":"power"}),
        ]);
        Value::Array(items)
    }

    fn tab_menu(&self, wi: usize, id: u64) -> Value {
        let Some(ti) = self.ti(wi, id) else { return json!([]) };
        let t = &self.windows[wi].tabs[ti];
        let n = self.windows[wi].tabs.len();
        json!([
            {"type":"item","id":format!("tab:reload:{id}"),"label":"Reload","icon":"reload"},
            {"type":"item","id":format!("tab:dup:{id}"),"label":"Duplicate","icon":"copy"},
            {"type":"item","id":format!("tab:mute:{id}"),"label": if t.muted { "Unmute site" } else { "Mute site" },"icon": if t.muted { "sound" } else { "mute" }},
            {"type":"item","id":format!("tab:bookmark:{id}"),"label": if self.bookmarks.contains(&t.url) { "Remove bookmark" } else { "Bookmark" },"icon":"star"},
            {"type":"sep"},
            {"type":"item","id":format!("tab:close:{id}"),"label":"Close tab","kbd":"Ctrl+W","icon":"close"},
            {"type":"item","id":format!("tab:others:{id}"),"label":"Close other tabs","icon":"close","disabled": n < 2},
            {"type":"item","id":format!("tab:right:{id}"),"label":"Close tabs to the right","icon":"close","disabled": ti + 1 >= n},
        ])
    }

    fn ext_menu(&self) -> Value {
        let mut items: Vec<Value> = self
            .exts
            .iter()
            .filter(|(_, e)| e.enabled)
            .map(|(_, e)| json!({"type":"item","id":format!("ext:{}", e.id),"label":e.name,"img":e.icon,"icon":"puzzle"}))
            .collect();
        if items.is_empty() {
            items.push(json!({"type":"note","label":"No extensions yet"}));
        }
        items.push(json!({"type":"sep"}));
        items.push(json!({"type":"item","id":"getExtensions","label":"Get extensions","icon":"store"}));
        items.push(json!({"type":"item","id":"extensions","label":"Manage extensions","icon":"gear"}));
        Value::Array(items)
    }

    fn run_menu(&mut self, wi: usize, id: &str, _kind: PopupKind) {
        if let Some(rest) = id.strip_prefix("tab:") {
            let mut parts = rest.splitn(2, ':');
            let action = parts.next().unwrap_or("");
            let tid: u64 = parts.next().and_then(|s| s.parse().ok()).unwrap_or(0);
            let Some(ti) = self.ti(wi, tid) else { return };
            match action {
                "reload" => {
                    if let Some(v) = &self.windows[wi].tabs[ti].view {
                        unsafe {
                            let _ = v.wv.Reload();
                        }
                    }
                }
                "dup" => {
                    let url = self.windows[wi].tabs[ti].url.clone();
                    self.open_tab(wi, &url, true, Some(ti + 1));
                }
                "mute" => self.toggle_mute(wi, tid),
                "bookmark" => {
                    let t = &self.windows[wi].tabs[ti];
                    let (u, tt) = (t.url.clone(), tab_title(t));
                    self.bookmarks.toggle(&u, &tt);
                    self.mark(wi);
                }
                "close" => self.close_tab(wi, tid),
                "others" => {
                    let ids: Vec<u64> = self.windows[wi].tabs.iter().map(|t| t.id).filter(|&i| i != tid).collect();
                    self.activate_tab(wi, tid);
                    for i in ids {
                        self.close_tab(wi, i);
                    }
                }
                "right" => {
                    let ids: Vec<u64> = self.windows[wi].tabs[ti + 1..].iter().map(|t| t.id).collect();
                    for i in ids {
                        self.close_tab(wi, i);
                    }
                }
                _ => {}
            }
            return;
        }
        if let Some(ext_id) = id.strip_prefix("ext:") {
            self.open_extension(wi, ext_id.to_string());
            return;
        }
        if let Some(name) = id.strip_prefix("bmfolder:") {
            let anchor = self.windows[wi].popup.anchor;
            let right = self.windows[wi].popup.align_right;
            self.folder_menu(wi, name, anchor, right);
            return;
        }
        if let Some((action, idx)) = id.split_once(':') {
            if let (Some(url), true) = (
                idx.parse::<usize>().ok().and_then(|i| self.windows[wi].menu_urls.get(i).cloned()),
                matches!(action, "bm" | "bmnew" | "bmwin" | "bmedit" | "bmdel"),
            ) {
                match action {
                    "bm" => {
                        let active = self.windows[wi].active;
                        self.navigate(wi, active, &url);
                        self.focus_content(wi);
                    }
                    "bmnew" => {
                        let at = self.active_ti(wi).map(|i| i + 1);
                        self.open_tab(wi, &url, false, at);
                    }
                    "bmwin" => {
                        let profile = self.windows[wi].profile.clone();
                        let private = self.windows[wi].private;
                        self.new_window(private, &profile, vec![SessTab { url, title: String::new(), ..Default::default() }], 0, None, false);
                    }
                    "bmedit" => {
                        let anchor = self.windows[wi].popup.anchor;
                        self.bookmark_box(wi, anchor, Some(url));
                    }
                    _ => {
                        self.bookmarks.items.retain(|b| b.url != url);
                        self.bookmarks.save();
                        self.mark_all();
                    }
                }
                return;
            }
        }
        if let Some(pid) = id.strip_prefix("acct:") {
            self.switch_tab_account(wi, pid.to_string());
            return;
        }
        if let Some(pid) = id.strip_prefix("acctTab:") {
            let pid = pid.to_string();
            self.open_tab_as(wi, NEWTAB_URL, &pid);
            return;
        }
        if let Some(side) = id.strip_prefix("bmside:") {
            self.apply_setting("bookmarks_side", &json!(side));
            let p = self.settings_payload();
            self.pages(&p);
            return;
        }
        if id == "bmhide" {
            self.apply_setting("bookmarks_bar", &json!(false));
            let p = self.settings_payload();
            self.pages(&p);
            return;
        }
        if let Some(theme) = id.strip_prefix("theme:") {
            self.settings.theme = theme.to_string();
            self.settings.save();
            self.apply_theme();
            let p = self.settings_payload();
            self.pages(&p);
            return;
        }
        match id {
            "newTab" => self.run_cmd(wi, Cmd::NewTab),
            "newWindow" => self.run_cmd(wi, Cmd::NewWindow),
            "newPrivate" => self.run_cmd(wi, Cmd::NewPrivate),
            "history" => self.run_cmd(wi, Cmd::History),
            "bookmarks" => self.run_cmd(wi, Cmd::Bookmarks),
            "downloads" => self.run_cmd(wi, Cmd::Downloads),
            "extensions" => self.open_internal(wi, "settings", "#extensions"),
            "getExtensions" => {
                self.open_tab(wi, "https://chromewebstore.google.com/", true, None);
            }
            "zoomIn" => self.run_cmd(wi, Cmd::ZoomIn),
            "zoomOut" => self.run_cmd(wi, Cmd::ZoomOut),
            "zoomReset" => self.run_cmd(wi, Cmd::ZoomReset),
            "find" => self.run_cmd(wi, Cmd::Find),
            "print" => self.run_cmd(wi, Cmd::Print),
            "shield" => self.toggle_site_shield(wi),
            "fullscreen" => self.run_cmd(wi, Cmd::Fullscreen),
            "devtools" => self.run_cmd(wi, Cmd::DevTools),
            "settings" => self.run_cmd(wi, Cmd::Settings),
            "acctAdd" => self.add_profile(wi),
            "acctEdit" => self.account_edit(wi),
            "acctSignIn" => {
                let p = self.windows[wi].profile.clone();
                self.open_tab_as(wi, "https://accounts.google.com/ServiceLogin?continue=https%3A%2F%2Fwww.google.com%2F", &p);
            }
            "acctManage" => self.open_internal(wi, "settings", "#accounts"),
            "exit" => {
                if self.confirm_close(wi, true) {
                    self.quit();
                }
            }
            _ => {}
        }
    }

    /// Address bar suggestions: (items, inline autocompletion).
    /// Address bar suggestions. With `no_auto` (the user deleted text or edits in the middle),
    /// nothing is completed, so the first row is what was typed.
    fn suggestions(&self, text: &str, no_auto: bool) -> (Vec<Value>, Option<String>) {
        let t = text.trim();
        if t.is_empty() {
            return (Vec::new(), None);
        }
        let engine = engine(&self.settings.search);
        let resolved = resolve_input(t, &self.settings.search);
        let is_search = search_query_of(&resolved).is_some();
        let ranked = crate::omni::rank(&self.history, &self.bookmarks, t, self.settings.suggest_history, 7);
        let item = |m: &crate::omni::Match| {
            let title = if m.title.is_empty() { display_url(&m.url) } else { m.title.clone() };
            json!({"kind": m.kind, "title": title, "sub": display_url(&m.url), "url": m.url})
        };
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        let autocomplete = if no_auto { None } else { ranked.autocomplete.clone() };
        let auto = autocomplete.clone();
        match &autocomplete {
            // The page the autocompletion leads to comes first, so Enter opens it.
            Some((_, url)) => {
                let top = ranked.matches.iter().find(|m| &m.url == url);
                let title = top.map(|m| m.title.clone()).filter(|s| !s.is_empty()).unwrap_or_else(|| display_url(url));
                let kind = top.map(|m| m.kind).unwrap_or("history");
                out.push(json!({"kind": kind, "title": title, "sub": display_url(url), "url": url}));
                seen.insert(url.clone());
            }
            None if is_search => {
                out.push(json!({"kind":"search","title":t,"sub":format!("Search {}", engine.name),"url":resolved}));
                seen.insert(resolved.clone());
            }
            None => {
                out.push(json!({"kind":"url","title":display_url(&resolved),"sub":"Open","url":resolved}));
                seen.insert(resolved.clone());
            }
        }
        for m in &ranked.matches {
            if out.len() >= 5 {
                break;
            }
            if seen.insert(m.url.clone()) {
                out.push(item(m));
            }
        }
        let s = search_url(&self.settings.search, t);
        if seen.insert(s.clone()) {
            out.push(json!({"kind":"search","title":t,"sub":format!("Search {}", engine.name),"url":s}));
        }
        (out, auto.map(|(c, _)| c))
    }

    /// Sends the current suggestions to the toolbar and the popup.
    fn push_suggestions(&mut self, wi: usize, fresh: bool, anchor: Option<(i32, i32, f64)>) {
        let w = &self.windows[wi];
        let items = w.suggest_items.clone();
        let text = w.suggest_text.clone();
        let auto = w.suggest_auto.clone();
        self.windows[wi].suggestions = items.iter().map(|i| i["url"].as_str().unwrap_or("").to_string()).collect();
        self.ui_post(wi, &json!({"t": "suggestions", "items": items, "text": text, "autocomplete": auto, "fresh": fresh}));
        if items.is_empty() {
            self.hide_popup(wi);
            return;
        }
        match anchor {
            Some((x, y, width)) => {
                self.show_popup(wi, PopupKind::Suggest, json!({"items": items, "width": width, "sel": 0}), (x, y), false);
            }
            None => {
                if self.windows[wi].popup.kind == PopupKind::Suggest {
                    if let Some(p) = &self.windows[wi].popup.view {
                        wv::post_json(&p.wv, &json!({"t": "update", "items": items}).to_string());
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Tabs
    // -----------------------------------------------------------------------------------------

    fn open_tab(&mut self, wi: usize, url: &str, activate: bool, index: Option<usize>) -> u64 {
        let want = self.windows[wi].profile.clone();
        if self.windows[wi].spare.as_ref().map(|s| s.profile != want).unwrap_or(false) {
            // The preloaded tab belongs to another account: replace it.
            if let Some(v) = self.windows[wi].spare.take().and_then(|t| t.view) {
                v.close();
            }
            unsafe {
                SetTimer(Some(self.msg_hwnd), win::TIMER_SPARE, 1500, None);
            }
        }
        let spare = if url == NEWTAB_URL { self.take_spare(wi) } else { None };
        let tab = match spare {
            Some(t) => t,
            None => {
                let id = self.next_id();
                let mut t = new_tab_state(id, url, "");
                t.profile = want;
                t
            }
        };
        let id = tab.id;
        let w = &mut self.windows[wi];
        let idx = index.unwrap_or(w.tabs.len()).min(w.tabs.len());
        w.tabs.insert(idx, tab);
        if activate {
            self.activate_tab(wi, id);
        } else {
            self.ensure_tab_view(wi, id);
        }
        self.session_dirty = true;
        self.mark(wi);
        id
    }

    fn open_internal(&mut self, wi: usize, name: &str, hash: &str) {
        let base = format!("{INTERNAL_SCHEME}{name}/");
        if let Some(t) = self.windows[wi].tabs.iter().find(|t| t.url.starts_with(&base)) {
            let id = t.id;
            self.activate_tab(wi, id);
            if !hash.is_empty() {
                self.navigate(wi, id, &format!("{base}{hash}"));
            }
            return;
        }
        let url = format!("{base}{hash}");
        let active = self.windows[wi].active;
        // Reuse an empty new tab page instead of opening another tab.
        if let Some(t) = self.windows[wi].tabs.iter().find(|t| t.id == active) {
            if t.url == NEWTAB_URL {
                self.navigate(wi, active, &url);
                return;
            }
        }
        let idx = self.active_ti(wi).map(|i| i + 1);
        self.open_tab(wi, &url, true, idx);
    }

    fn ensure_tab_view(&mut self, wi: usize, tab: u64) {
        let Some(env) = self.env.clone() else { return };
        let Some(ti) = self.ti(wi, tab) else { return };
        let (win, hwnd, private) = (self.windows[wi].id, self.windows[wi].hwnd, self.windows[wi].private);
        let wprofile = self.windows[wi].profile.clone();
        let t = &mut self.windows[wi].tabs[ti];
        if t.view.is_some() || t.creating {
            return;
        }
        if t.profile.is_empty() {
            t.profile = wprofile;
        }
        let profile = t.profile.clone();
        t.creating = true;
        t.view_no = t.view_no.wrapping_add(1);
        let view_no = t.view_no;
        let _ = wv::create_controller(&env, hwnd, &profile, private, move |c| dispatch(Ev::TabCreated(win, tab, view_no, c)));
    }

    /// Content area (below the toolbar) in client pixels.
    fn content_rect(&self, wi: usize) -> RECT {
        self.geometry(wi).1
    }

    /// Pre-creates a hidden new tab page for the window (makes Ctrl+T instant).
    fn ensure_spare(&mut self, wi: usize) {
        let Some(env) = self.env.clone() else { return };
        let w = &self.windows[wi];
        if w.spare.is_some() || !w.ui_ready {
            return;
        }
        let (win, hwnd, private) = (w.id, w.hwnd, w.private);
        let profile = w.profile.clone();
        let id = self.next_id();
        let mut t = new_tab_state(id, NEWTAB_URL, "");
        t.creating = true;
        t.profile = profile.clone();
        self.windows[wi].spare = Some(t);
        let _ = wv::create_controller(&env, hwnd, &profile, private, move |c| dispatch(Ev::TabCreated(win, id, 0, c)));
    }

    fn on_spare_created(&mut self, wi: usize, ctrl: Option<ICoreWebView2Controller>) {
        let Some(ctrl) = ctrl else {
            self.windows[wi].spare = None;
            return;
        };
        let (Ok(webview), Some(env)) = (unsafe { ctrl.CoreWebView2() }, self.env.clone()) else {
            self.windows[wi].spare = None;
            return;
        };
        let win = self.windows[wi].id;
        let private = self.windows[wi].private;
        if let Some(t) = &self.windows[wi].spare {
            let _ = setup_tab_webview(&webview, &ctrl, &env, win, t, &self.settings, private);
        }
        let rect = self.content_rect(wi);
        unsafe {
            let _ = ctrl.SetBounds(rect);
            let _ = ctrl.SetIsVisible(false);
        }
        wv::navigate(&webview, NEWTAB_URL);
        if let Some(t) = &mut self.windows[wi].spare {
            t.view = Some(Wv { ctrl, wv: webview });
            t.creating = false;
            t.pending_url = None;
        }
    }

    /// Preloads the page the address bar is about to open, but only from a new tab page
    /// (swapping it in there loses no back/forward history).
    fn plan_prerender(&mut self, wi: usize, target: Option<String>) {
        let w = &self.windows[wi];
        let on_newtab = self.active_ti(wi).map(|ti| w.tabs[ti].url == NEWTAB_URL).unwrap_or(false);
        match target {
            Some(url) if !w.private && on_newtab && url.starts_with("http") => {
                if w.prerender.as_ref().map(|t| t.url == url).unwrap_or(false) {
                    return;
                }
                self.drop_prerender(wi);
                self.prerender_pending = Some((self.windows[wi].id, url));
                unsafe {
                    SetTimer(Some(self.msg_hwnd), win::TIMER_PRERENDER, 180, None);
                }
            }
            _ => {
                self.prerender_pending = None;
                self.drop_prerender(wi);
            }
        }
    }

    fn start_prerender(&mut self, wi: usize, url: String) {
        let Some(env) = self.env.clone() else { return };
        self.drop_prerender(wi);
        let (win, hwnd, profile) = (self.windows[wi].id, self.windows[wi].hwnd, self.windows[wi].profile.clone());
        let id = self.next_id();
        let mut t = new_tab_state(id, &url, "");
        t.creating = true;
        t.profile = profile.clone();
        self.windows[wi].prerender = Some(t);
        let _ = wv::create_controller(&env, hwnd, &profile, false, move |c| dispatch(Ev::TabCreated(win, id, 0, c)));
    }

    fn on_prerender_created(&mut self, wi: usize, ctrl: Option<ICoreWebView2Controller>) {
        let Some(ctrl) = ctrl else {
            self.windows[wi].prerender = None;
            return;
        };
        let (Ok(webview), Some(env)) = (unsafe { ctrl.CoreWebView2() }, self.env.clone()) else {
            self.windows[wi].prerender = None;
            return;
        };
        let win = self.windows[wi].id;
        let url = match &self.windows[wi].prerender {
            Some(t) => {
                let _ = setup_tab_webview(&webview, &ctrl, &env, win, t, &self.settings, false);
                t.url.clone()
            }
            None => return,
        };
        let rect = self.content_rect(wi);
        unsafe {
            let _ = ctrl.SetBounds(rect);
            let _ = ctrl.SetIsVisible(false);
            if let Ok(w8) = webview.cast::<ICoreWebView2_8>() {
                let _ = w8.SetIsMuted(true);
            }
        }
        let page = webview.clone();
        wv::after_identity(&webview, move || wv::navigate(&page, &url));
        if let Some(t) = &mut self.windows[wi].prerender {
            t.view = Some(Wv { ctrl, wv: webview });
            t.creating = false;
            t.pending_url = None;
        }
    }

    fn drop_prerender(&mut self, wi: usize) {
        if let Some(t) = self.windows[wi].prerender.take() {
            if let Some(v) = t.view {
                v.close();
            }
        }
    }

    /// If the page being opened was preloaded, shows it instantly in place of the new tab page.
    /// Otherwise the preloaded page is of no use any more and is closed (it would keep running
    /// hidden).
    fn swap_prerender(&mut self, wi: usize, url: &str) -> bool {
        let swapped = self.try_swap_prerender(wi, url);
        if !swapped {
            self.drop_prerender(wi);
        }
        swapped
    }

    fn try_swap_prerender(&mut self, wi: usize, url: &str) -> bool {
        let norm = |u: &str| u.trim_end_matches('/').to_ascii_lowercase();
        let ready = self.windows[wi].prerender.as_ref().map(|t| t.view.is_some() && norm(&t.url) == norm(url)).unwrap_or(false);
        let Some(ti) = self.active_ti(wi) else { return false };
        if !ready || self.windows[wi].tabs[ti].url != NEWTAB_URL {
            return false;
        }
        let Some(mut pre) = self.windows[wi].prerender.take() else { return false };
        pre.last_active = Instant::now();
        pre.from_newtab = true;
        if let Some(v) = &pre.view {
            if let Ok(w8) = v.wv.cast::<ICoreWebView2_8>() {
                unsafe {
                    let _ = w8.SetIsMuted(false);
                }
            }
        }
        let new_id = pre.id;
        let old = std::mem::replace(&mut self.windows[wi].tabs[ti], pre);
        if let Some(v) = old.view {
            v.close();
        }
        self.windows[wi].active = new_id;
        self.layout(wi);
        self.refresh_tab(wi, ti);
        self.record_history(wi, ti);
        self.session_dirty = true;
        self.mark(wi);
        true
    }

    /// Takes the ready spare tab, if any, and schedules a replacement.
    fn take_spare(&mut self, wi: usize) -> Option<Tab> {
        if !self.windows[wi].spare.as_ref().map(|t| t.view.is_some()).unwrap_or(false) {
            return None;
        }
        let mut t = self.windows[wi].spare.take()?;
        t.last_active = Instant::now();
        t.url = NEWTAB_URL.to_string();
        t.title = "New Tab".into();
        if let Some(v) = &t.view {
            wv::post_json(&v.wv, r#"{"t":"reload"}"#);
        }
        unsafe {
            SetTimer(Some(self.msg_hwnd), win::TIMER_SPARE, 1500, None);
        }
        Some(t)
    }

    fn warm_tab(&mut self, wi: usize, id: u64) {
        let Some(ti) = self.ti(wi, id) else { return };
        let t = &mut self.windows[wi].tabs[ti];
        if let Some(v) = &t.view {
            if t.suspended {
                t.suspended = false;
                unsafe {
                    if let Ok(w3) = v.wv.cast::<ICoreWebView2_3>() {
                        let _ = w3.Resume();
                    }
                    if let Ok(w19) = v.wv.cast::<ICoreWebView2_19>() {
                        let _ = w19.SetMemoryUsageTargetLevel(COREWEBVIEW2_MEMORY_USAGE_TARGET_LEVEL_NORMAL);
                    }
                }
                self.mark(wi);
            }
        } else {
            self.ensure_tab_view(wi, id);
        }
    }

    fn on_tab_created(&mut self, win: u64, tab: u64, view_no: u32, ctrl: Option<ICoreWebView2Controller>) {
        if let Some(wi) = self.wi(win) {
            if self.windows[wi].spare.as_ref().map(|t| t.id == tab).unwrap_or(false) {
                self.on_spare_created(wi, ctrl);
                return;
            }
            if self.windows[wi].prerender.as_ref().map(|t| t.id == tab).unwrap_or(false) {
                self.on_prerender_created(wi, ctrl);
                return;
            }
        }
        let Some((wi, ti)) = self.find(win, tab) else {
            if let Some(c) = ctrl {
                unsafe {
                    let _ = c.Close();
                }
            }
            return;
        };
        // A view asked for before an account switch/removal (or that lost a race) is not this
        // tab's any more.
        if self.windows[wi].tabs[ti].view_no != view_no || self.windows[wi].tabs[ti].view.is_some() {
            if let Some(c) = ctrl {
                unsafe {
                    let _ = c.Close();
                }
            }
            return;
        }
        self.windows[wi].tabs[ti].creating = false;
        log(&format!("tab created: {}", ctrl.is_some()));
        let Some(ctrl) = ctrl else { return };
        // The tab moved to another window while its view was being made.
        let win = self.windows[wi].id;
        unsafe {
            let _ = ctrl.SetParentWindow(self.windows[wi].hwnd);
        }
        let Ok(webview) = (unsafe { ctrl.CoreWebView2() }) else { return };
        let Some(env) = self.env.clone() else { return };
        let private = self.windows[wi].private;
        {
            let t = &self.windows[wi].tabs[ti];
            let _ = setup_tab_webview(&webview, &ctrl, &env, win, t, &self.settings, private);
        }
        if !private {
            self.remember_profile(&webview);
        }
        let view = Wv { ctrl, wv: webview.clone() };
        let t = &mut self.windows[wi].tabs[ti];
        // A muted tab stays muted when its page is made again (unloaded, account switch...).
        if t.muted {
            if let Ok(w8) = webview.cast::<ICoreWebView2_8>() {
                unsafe {
                    let _ = w8.SetIsMuted(true);
                }
            }
        }
        t.view = Some(view);
        let is_active = self.windows[wi].active == tab;
        if let Some((args, deferral)) = self.windows[wi].tabs[ti].new_window.take() {
            unsafe {
                let _ = args.SetNewWindow(&webview);
                let _ = args.SetHandled(true);
            }
            // The engine loads the new window's page once the request completes.
            wv::after_identity(&webview, move || unsafe {
                let _ = deferral.Complete();
            });
            let opener = self.windows[wi].tabs[ti].opener;
            let bg = opener
                .and_then(|o| self.ti(wi, o))
                .and_then(|oi| self.windows[wi].tabs[oi].bg_hint)
                .map(|h| h.elapsed() < Duration::from_millis(1500))
                .unwrap_or(false);
            if let Some(oi) = opener.and_then(|o| self.ti(wi, o)) {
                self.windows[wi].tabs[oi].bg_hint = None;
            }
            if !bg {
                self.activate_tab(wi, tab);
            }
        } else if let Some(url) = self.windows[wi].tabs[ti].pending_url.take() {
            let page = webview.clone();
            wv::after_identity(&webview, move || wv::navigate(&page, &url));
        }
        self.layout(wi);
        if is_active && !self.windows[wi].focus_ui {
            self.focus_content(wi);
        }
        self.mark(wi);
    }

    fn activate_tab(&mut self, wi: usize, tab: u64) {
        let Some(ti) = self.ti(wi, tab) else { return };
        let prev = self.windows[wi].active;
        if prev != tab && self.windows[wi].fs.as_ref().map(|f| f.html).unwrap_or(false) {
            // The page in front was showing a video (etc.) full screen.
            if let Some(v) = self.windows[wi].tabs.iter().find(|t| t.id == prev).and_then(|t| t.view.as_ref()) {
                unsafe {
                    let _ = v.wv.ExecuteScript(w!("document.exitFullscreen&&document.fullscreenElement&&document.exitFullscreen()"), None);
                }
            }
            self.exit_fs(wi);
        }
        if prev != tab && self.glance.as_ref().map(|g| g.win == self.windows[wi].id).unwrap_or(false) {
            self.close_glance();
        }
        if prev != tab {
            // A question from the page being left waits for it; the find bar belongs to it too.
            let kind = self.windows[wi].popup.kind;
            if kind == PopupKind::Box {
                if let Some(p) = self.windows[wi].pending.take() {
                    self.windows[wi].pending_queue.push_front(p);
                }
                self.hide_popup(wi);
            } else if kind == PopupKind::Find {
                self.hide_popup(wi);
            }
        }
        if prev != tab && self.windows[wi].pending_queue.iter().any(|p| p.tab() == tab) {
            // This page asked something while in the background: ask now that it is in front.
            let id = self.windows[wi].id;
            defer(move || dispatch(Ev::Command(id, Cmd::NextPending)));
        }
        let now = Instant::now();
        if prev != tab {
            if let Some(pi) = self.ti(wi, prev) {
                let p = &mut self.windows[wi].tabs[pi];
                p.last_active = now;
            }
        }
        self.windows[wi].active = tab;
        if !self.windows[wi].private {
            let p = self.windows[wi].tabs[ti].profile.clone();
            if !p.is_empty() {
                self.windows[wi].profile = p;
            }
        }
        let is_newtab;
        {
            let t = &mut self.windows[wi].tabs[ti];
            t.last_active = now;
            t.suspended = false;
            is_newtab = t.url == NEWTAB_URL;
            if let Some(v) = &t.view {
                unsafe {
                    if let Ok(w19) = v.wv.cast::<ICoreWebView2_19>() {
                        let _ = w19.SetMemoryUsageTargetLevel(COREWEBVIEW2_MEMORY_USAGE_TARGET_LEVEL_NORMAL);
                    }
                    if t.crashed {
                        t.crashed = false;
                        let _ = v.wv.Reload();
                    }
                }
            }
        }
        self.ensure_tab_view(wi, tab);
        self.layout(wi);
        // Choosing the tab already in front (Ctrl+1, Ctrl+Tab in a one-tab window...) keeps
        // its page's open question or find bar - hiding it would answer the question "no".
        let keep = prev == tab && matches!(self.windows[wi].popup.kind, PopupKind::Box | PopupKind::Find);
        if !keep {
            self.hide_popup(wi);
            if is_newtab {
                self.focus_address(wi);
            } else {
                self.focus_content(wi);
            }
        }
        self.session_dirty = true;
        self.mark(wi);
        self.update_esc();
    }

    fn close_tab(&mut self, wi: usize, tab: u64) {
        let Some(ti) = self.ti(wi, tab) else { return };
        if self.windows[wi].active == tab && self.windows[wi].fs.as_ref().map(|f| f.html).unwrap_or(false) {
            self.exit_fs(wi);
        }
        if self.windows[wi].tabs.len() == 1 && !self.confirm_close(wi, false) {
            return;
        }
        // Questions from this page go away with it.
        if self.windows[wi].pending.as_ref().map(|p| p.tab() == tab).unwrap_or(false) {
            self.hide_popup(wi);
        }
        self.find_hooked.remove(&tab);
        let mut k = 0;
        while k < self.windows[wi].pending_queue.len() {
            if self.windows[wi].pending_queue[k].tab() == tab {
                if let Some(p) = self.windows[wi].pending_queue.remove(k) {
                    p.resolve(false, &json!({"save": false}));
                }
            } else {
                k += 1;
            }
        }
        let t = self.windows[wi].tabs.remove(ti);
        if !self.windows[wi].private && t.url != NEWTAB_URL && !t.url.is_empty() {
            let closed = &mut self.windows[wi].closed;
            closed.push((t.url.clone(), t.title.clone()));
            if closed.len() > 25 {
                closed.remove(0);
            }
        }
        if let Some((_, d)) = &t.new_window {
            unsafe {
                let _ = d.Complete();
            }
        }
        let opener = t.opener;
        // Closing the page would cancel a download it is running: it stays alive, hidden.
        let downloading = self.dl_ops.keys().any(|id| self.dl_tabs.get(id) == Some(&tab));
        if downloading && t.view.is_some() {
            if let Some(v) = &t.view {
                unsafe {
                    let _ = v.ctrl.SetIsVisible(false);
                }
            }
            let wid = self.windows[wi].id;
            self.dl_hosts.push((wid, t));
        } else if let Some(v) = &t.view {
            v.close();
        }
        if self.windows[wi].tabs.is_empty() {
            self.close_window(wi);
            return;
        }
        if self.windows[wi].active == tab {
            let next = opener
                .and_then(|o| self.ti(wi, o))
                .unwrap_or_else(|| ti.min(self.windows[wi].tabs.len() - 1));
            let id = self.windows[wi].tabs[next].id;
            self.windows[wi].active = 0;
            self.activate_tab(wi, id);
        }
        self.session_dirty = true;
        self.mark(wi);
    }

    fn navigate(&mut self, wi: usize, tab: u64, url: &str) {
        let Some(ti) = self.ti(wi, tab) else {
            self.open_tab(wi, url, true, None);
            return;
        };
        let t = &mut self.windows[wi].tabs[ti];
        t.from_newtab = t.url == NEWTAB_URL && url != NEWTAB_URL;
        t.url = url.to_string();
        if let Some(v) = &t.view {
            let (page, url) = (v.wv.clone(), url.to_string());
            wv::after_identity(&v.wv, move || wv::navigate(&page, &url));
        } else {
            t.pending_url = Some(url.to_string());
            self.ensure_tab_view(wi, tab);
        }
        self.mark(wi);
    }

    fn refresh_tab(&mut self, wi: usize, ti: usize) {
        let Some(v) = self.windows[wi].tabs[ti].view.clone() else { return };
        let url = wv::source(&v.wv);
        let title = wv::title(&v.wv);
        let back = get_bool(|b| unsafe { v.wv.CanGoBack(b) });
        let fwd = get_bool(|b| unsafe { v.wv.CanGoForward(b) });
        let favicon = v.wv.cast::<ICoreWebView2_15>().ok().map(|w15| get_str(|p| unsafe { w15.FaviconUri(p) })).unwrap_or_default();
        let (audible, muted) = match v.wv.cast::<ICoreWebView2_8>() {
            Ok(w8) => (get_bool(|b| unsafe { w8.IsDocumentPlayingAudio(b) }), get_bool(|b| unsafe { w8.IsMuted(b) })),
            Err(_) => (false, false),
        };
        let host = host_of(&url);
        // The previous site's icon, still reported on another site's page.
        let stale = {
            let t = &self.windows[wi].tabs[ti];
            !t.stale_icon.is_empty() && favicon == t.stale_icon && site_root(&host) != t.stale_site
        };
        let private = self.windows[wi].private;
        if stale {
            // Remembered from such a page before this check existed: forget it.
            if self.favicons.get(&host) == Some(&favicon) || self.icon_src.get(&host) == Some(&favicon) {
                self.favicons.remove(&host);
                self.icon_src.remove(&host);
                self.favicons_dirty = true;
            }
        }
        // What the tab shows: the icon's picture as the engine shows it (kept as data, since many
        // sites refuse their icon to other pages such as Searchable's toolbar).
        let mut shown = String::new();
        let usable = !favicon.is_empty() && !stale && !is_internal(&url) && !host.is_empty();
        if usable && favicon.starts_with("http") {
            let t = &self.windows[wi].tabs[ti];
            if t.icon_uri == favicon && t.favicon.starts_with("data:") {
                // The tab already has this very icon's picture.
                shown = t.favicon.clone();
            } else {
                let have = self.favicons.get(&host).filter(|d| d.starts_with("data:")).cloned();
                if self.icon_src.get(&host) != Some(&favicon) || have.is_none() {
                    if self.icon_asked.insert(format!("{host} {favicon}")) {
                        let (win, tab, h, src) = (self.windows[wi].id, t.id, host.clone(), favicon.clone());
                        wv::favicon_data(&v.wv, move |data| dispatch(Ev::IconData(win, tab, h, src, data, !private)));
                    }
                    if have.is_none() && !private && self.favicons.get(&host) != Some(&favicon) {
                        // Until the picture arrives (and for pages that do allow it).
                        self.favicons.insert(host.clone(), favicon.clone());
                        self.favicons_dirty = true;
                    }
                }
                shown = have.unwrap_or_else(|| favicon.clone());
            }
        } else if usable && favicon.starts_with("data:") {
            shown = favicon.clone();
        }
        let t = &mut self.windows[wi].tabs[ti];
        if !url.is_empty() && url != "about:blank" {
            t.url = url;
        }
        t.title = title;
        t.back = back;
        t.fwd = fwd;
        // The engine keeps reporting the previous site's icon on Searchable's own pages and on
        // pages without an icon (sometimes after briefly reporting none): only a different icon
        // ends that.
        if !stale && !favicon.is_empty() {
            t.stale_icon.clear();
        }
        if !shown.is_empty() {
            t.icon_site = site_root(&host).to_string();
        }
        t.favicon = shown;
        t.audible = audible;
        t.muted = muted;
    }

    fn record_history(&mut self, wi: usize, ti: usize) {
        if self.windows[wi].private {
            return;
        }
        let t = &mut self.windows[wi].tabs[ti];
        let url = t.url.clone();
        if url == t.recorded || !(url.starts_with("http://") || url.starts_with("https://") || url.starts_with("file:")) {
            return;
        }
        t.recorded = url.clone();
        let title = t.title.clone();
        self.history.visit(&url, &title);
    }

    fn toggle_mute(&mut self, wi: usize, tab: u64) {
        let Some(ti) = self.ti(wi, tab) else { return };
        if let Some(v) = &self.windows[wi].tabs[ti].view {
            if let Ok(w8) = v.wv.cast::<ICoreWebView2_8>() {
                let muted = get_bool(|b| unsafe { w8.IsMuted(b) });
                unsafe {
                    let _ = w8.SetIsMuted(!muted);
                }
            }
        }
    }

    fn toggle_site_shield(&mut self, wi: usize) {
        let Some(ti) = self.active_ti(wi) else { return };
        let host = host_of(&self.windows[wi].tabs[ti].url);
        if host.is_empty() {
            return;
        }
        if let Some(pos) = self.settings.adblock_off_sites.iter().position(|h| *h == host) {
            self.settings.adblock_off_sites.remove(pos);
        } else {
            self.settings.adblock_off_sites.push(host);
        }
        self.settings.save();
        blocker::configure(self.settings.adblock, &self.settings.adblock_off_sites);
        if let Some(v) = &self.windows[wi].tabs[ti].view {
            unsafe {
                let _ = v.wv.Reload();
            }
        }
        // Open Settings pages must not keep (and later save back) the old list.
        let p = self.settings_payload();
        self.pages(&p);
        self.mark(wi);
    }

    fn on_new_window(&mut self, win: u64, tab: u64, args: ICoreWebView2NewWindowRequestedEventArgs, deferral: ICoreWebView2Deferral, uri: String) {
        if let Some(g) = self.glance.as_ref().filter(|g| g.tab.id == tab) {
            // Links opened from a Glance become normal tabs.
            let gw = g.win;
            unsafe {
                let _ = args.SetHandled(true);
                let _ = deferral.Complete();
            }
            if let Some(wi) = self.wi(gw) {
                if uri.starts_with("http://") || uri.starts_with("https://") {
                    self.close_glance();
                    self.open_tab(wi, &uri, true, None);
                }
            }
            return;
        }
        let Some((wi, ti)) = self.find(win, tab) else {
            unsafe {
                let _ = args.SetHandled(true);
                let _ = deferral.Complete();
            }
            return;
        };
        let ctrl_down = unsafe { GetKeyState(VK_CONTROL.0 as i32) < 0 };
        if ctrl_down {
            self.windows[wi].tabs[ti].bg_hint = Some(Instant::now());
        }
        let id = self.next_id();
        let mut t = new_tab_state(id, &uri, "");
        t.pending_url = None;
        t.new_window = Some((args, deferral));
        t.opener = Some(tab);
        t.profile = self.windows[wi].tabs[ti].profile.clone();
        // Place after the opener and any tabs it already opened.
        let mut idx = ti + 1;
        while idx < self.windows[wi].tabs.len() && self.windows[wi].tabs[idx].opener == Some(tab) {
            idx += 1;
        }
        self.windows[wi].tabs.insert(idx, t);
        self.ensure_tab_view(wi, id);
        self.mark(wi);
    }

    fn tick(&mut self) {
        let sleep = Duration::from_secs(self.settings.sleep_minutes as u64 * 60);
        let discard = Duration::from_secs(self.settings.discard_minutes as u64 * 60);
        // Unloading would lose something: a running download, a question the page is waiting
        // on, or text typed into the page.
        let busy: HashSet<u64> = self
            .dl_ops
            .keys()
            .filter_map(|id| self.dl_tabs.get(id).copied())
            .chain(self.windows.iter().flat_map(|w| w.pending.iter().chain(w.pending_queue.iter()).map(|p| p.tab())))
            .collect();
        for wi in 0..self.windows.len() {
            let win = self.windows[wi].id;
            let active = self.windows[wi].active;
            let mut changed = false;
            for t in self.windows[wi].tabs.iter_mut() {
                if t.id == active || t.audible || t.new_window.is_some() {
                    continue;
                }
                let idle = t.last_active.elapsed();
                let Some(v) = t.view.clone() else { continue };
                if self.settings.discard_minutes > 0 && idle >= discard && !busy.contains(&t.id) && !t.form_dirty {
                    // Fully unload; the page reloads when the tab is opened again.
                    v.close();
                    t.view = None;
                    t.pending_url = Some(t.url.clone());
                    t.suspended = false;
                    changed = true;
                } else if self.settings.sleep_minutes > 0 && idle >= sleep && !t.suspended {
                    // Recently used tabs keep their rendering for instant switching; only
                    // sleeping tabs give memory back.
                    if let Ok(w19) = v.wv.cast::<ICoreWebView2_19>() {
                        unsafe {
                            let _ = w19.SetMemoryUsageTargetLevel(COREWEBVIEW2_MEMORY_USAGE_TARGET_LEVEL_LOW);
                        }
                    }
                    if let Ok(w3) = v.wv.cast::<ICoreWebView2_3>() {
                        let tid = t.id;
                        unsafe {
                            let _ = w3.TrySuspend(&TrySuspendCompletedHandler::create(Box::new(move |hr, ok| {
                                dispatch(Ev::Suspended(win, tid, hr.is_ok() && ok));
                                Ok(())
                            })));
                        }
                        t.suspended = true;
                    }
                }
            }
            if changed {
                self.mark(wi);
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Commands
    // -----------------------------------------------------------------------------------------

    fn run_cmd(&mut self, wi: usize, cmd: Cmd) {
        let n = self.windows[wi].tabs.len();
        let cur = self.active_ti(wi).unwrap_or(0);
        match cmd {
            Cmd::NewTab => {
                self.open_tab(wi, NEWTAB_URL, true, None);
            }
            Cmd::CloseTab => {
                let id = self.windows[wi].active;
                self.close_tab(wi, id);
            }
            Cmd::ReopenTab => {
                if let Some((url, _)) = self.windows[wi].closed.pop() {
                    self.open_tab(wi, &url, true, Some(cur + 1));
                }
            }
            Cmd::NextTab | Cmd::PrevTab | Cmd::TabIndex(_) | Cmd::LastTab => {
                if n == 0 {
                    return;
                }
                let i = match cmd {
                    Cmd::NextTab => (cur + 1) % n,
                    Cmd::PrevTab => (cur + n - 1) % n,
                    Cmd::TabIndex(i) => i.min(n - 1),
                    _ => n - 1,
                };
                let id = self.windows[wi].tabs[i].id;
                self.activate_tab(wi, id);
            }
            Cmd::FocusAddress => self.focus_address(wi),
            Cmd::NewWindow | Cmd::NewPrivate => {
                let private = cmd == Cmd::NewPrivate;
                let profile = if self.windows[wi].private { "main".to_string() } else { self.windows[wi].profile.clone() };
                self.new_window(private, &profile, vec![SessTab { url: NEWTAB_URL.into(), title: String::new(), ..Default::default() }], 0, None, false);
            }
            Cmd::Bookmark => {
                // The toolbar answers with the star's position, then the bookmark box opens there.
                self.ui_post(wi, &json!({"t": "star"}));
            }
            Cmd::History => self.open_internal(wi, "history", ""),
            Cmd::Bookmarks => self.open_internal(wi, "bookmarks", ""),
            Cmd::Settings => self.open_internal(wi, "settings", ""),
            Cmd::Downloads => {
                if self.windows[wi].popup.kind == PopupKind::Downloads {
                    self.hide_popup(wi);
                } else {
                    self.ui_post(wi, &json!({"t": "openDownloads"}));
                }
            }
            Cmd::Fullscreen => {
                if self.windows[wi].fs.is_some() {
                    self.exit_fs(wi);
                } else {
                    self.enter_fs(wi, false);
                }
            }
            Cmd::Escape => {
                let p = &self.windows[wi].popup;
                if p.visible && matches!(p.kind, PopupKind::Menu | PopupKind::Context | PopupKind::Downloads | PopupKind::TabMenu(_) | PopupKind::Accounts | PopupKind::Find) {
                    self.hide_popup(wi);
                    return;
                }
                if self.windows[wi].fs.as_ref().map(|f| !f.html).unwrap_or(false) {
                    self.exit_fs(wi);
                }
            }
            Cmd::Reload => {
                if let Some(v) = self.active_view(wi) {
                    unsafe {
                        let _ = v.wv.Reload();
                    }
                }
            }
            Cmd::Back => {
                if let Some(ti) = self.active_ti(wi) {
                    let t = &mut self.windows[wi].tabs[ti];
                    if t.back {
                        if let Some(v) = &t.view {
                            unsafe {
                                let _ = v.wv.GoBack();
                            }
                        }
                    } else if t.from_newtab {
                        t.from_newtab = false;
                        let (id, here) = (t.id, t.url.clone());
                        self.navigate(wi, id, NEWTAB_URL);
                        if let Some(ti) = self.ti(wi, id) {
                            self.windows[wi].tabs[ti].newtab_fwd = Some(here);
                        }
                    }
                }
            }
            Cmd::Forward => {
                if let Some(ti) = self.active_ti(wi) {
                    let t = &mut self.windows[wi].tabs[ti];
                    if t.fwd {
                        if let Some(v) = &t.view {
                            unsafe {
                                let _ = v.wv.GoForward();
                            }
                        }
                    } else if t.url == NEWTAB_URL {
                        if let Some(url) = t.newtab_fwd.take() {
                            let id = t.id;
                            self.navigate(wi, id, &url);
                        }
                    }
                }
            }
            Cmd::Find => self.show_find(wi),
            Cmd::NextPending => self.next_pending(wi),
            Cmd::ToggleBookmarks => {
                let on = !self.settings.bookmarks_bar;
                self.apply_setting("bookmarks_bar", &json!(on));
                let p = self.settings_payload();
                self.pages(&p);
            }
            Cmd::Print => self.show_print(wi),
            Cmd::ZoomIn | Cmd::ZoomOut | Cmd::ZoomReset => {
                if let Some(v) = self.active_view(wi) {
                    unsafe {
                        let mut z = 1.0f64;
                        let _ = v.ctrl.ZoomFactor(&mut z);
                        let nz = match cmd {
                            Cmd::ZoomIn => ZOOMS.iter().copied().find(|&s| s > z + 0.001).unwrap_or(5.0),
                            Cmd::ZoomOut => ZOOMS.iter().rev().copied().find(|&s| s < z - 0.001).unwrap_or(0.25),
                            _ => 1.0,
                        };
                        let _ = v.ctrl.SetZoomFactor(nz);
                    }
                }
            }
            Cmd::DevTools => {
                if let Some(v) = self.active_view(wi) {
                    unsafe {
                        let _ = v.wv.OpenDevToolsWindow();
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Internal pages
    // -----------------------------------------------------------------------------------------

    fn tab_post(&self, wi: usize, ti: usize, v: &Value) {
        if let Some(view) = &self.windows[wi].tabs[ti].view {
            wv::post_json(&view.wv, &v.to_string());
        }
    }

    /// Sends a message to every open internal page whose URL starts with `prefix`.
    fn broadcast(&self, prefix: &str, v: &Value) {
        let s = v.to_string();
        for w in &self.windows {
            for t in &w.tabs {
                if t.url.starts_with(prefix) {
                    if let Some(view) = &t.view {
                        wv::post_json(&view.wv, &s);
                    }
                }
            }
        }
    }

    /// Settings and setup pages.
    fn pages(&self, v: &Value) {
        self.broadcast("searchable://settings", v);
        self.broadcast("searchable://welcome", v);
    }

    /// Shows a short notice: on the settings/welcome page when one is in front, otherwise in the
    /// toolbar of the window the user is looking at.
    fn toast(&self, text: &str) {
        let v = json!({"t": "toast", "text": text});
        self.pages(&v);
        let fg = unsafe { GetForegroundWindow() };
        let wi = self.windows.iter().position(|w| w.hwnd == fg).or_else(|| self.windows.iter().rposition(|w| !w.private));
        if let Some(wi) = wi {
            let on_page = self.active_ti(wi).map(|ti| {
                let u = &self.windows[wi].tabs[ti].url;
                u.starts_with("searchable://settings") || u.starts_with("searchable://welcome")
            });
            if on_page != Some(true) {
                self.ui_post(wi, &v);
            }
        }
    }

    fn settings_payload(&self) -> Value {
        let engines: Vec<Value> = ENGINES.iter().map(|e| json!({"id": e.id, "name": e.name})).collect();
        json!({
            "t": "settings",
            "settings": self.settings,
            "engines": engines,
            "extensions": self.ext_list_json(),
            "version": env!("CARGO_PKG_VERSION"),
            "engine": self.browser_version,
            "listsUpdated": self.lists_updated,
            "listsError": self.lists_error,
            "dataDir": data_dir().to_string_lossy(),
            "installing": self.ext_installing,
            "profiles": self.profiles_json(),
        })
    }

    fn ext_list_json(&self) -> Vec<Value> {
        self.exts
            .iter()
            .map(|(_, e)| {
                json!({"id": e.id, "name": e.name, "enabled": e.enabled, "icon": e.icon,
                       "options": e.options.is_some(), "popup": e.popup.is_some(), "path": e.path})
            })
            .collect()
    }

    fn on_tab_msg(&mut self, wi: usize, ti: usize, v: Value, source: String) {
        if !is_internal(&source) {
            // Untrusted page: only the background-tab hint and (from the extension stores
            // themselves) install requests are accepted.
            if v["hint"].as_str() == Some("bg") {
                self.windows[wi].tabs[ti].bg_hint = Some(Instant::now());
            }
            // Only from Searchable's error page (an engine error document, or the page shown in its
            // place): a real website must not be able to accept certificates for itself.
            if v["errorPage"].is_string() && (source.starts_with("chrome-error:") || source.starts_with("about:") || source.starts_with("data:")) {
                let url = self.windows[wi].tabs[ti].url.clone();
                match v["errorPage"].as_str() {
                    Some("retry") => {}
                    Some("proceed") => {
                        let h = host_of(&url);
                        CERT_ALLOW.with(|c| c.borrow_mut().insert(h));
                    }
                    Some("back") => {
                        if let Some(view) = &self.windows[wi].tabs[ti].view {
                            unsafe {
                                if get_bool(|b| view.wv.CanGoBack(b)) {
                                    let _ = view.wv.GoBack();
                                    return;
                                }
                            }
                        }
                        let id = self.windows[wi].tabs[ti].id;
                        self.navigate(wi, id, NEWTAB_URL);
                        return;
                    }
                    _ => return,
                }
                let id = self.windows[wi].tabs[ti].id;
                self.navigate(wi, id, &url);
                return;
            }
            if v["dirty"] == true {
                self.windows[wi].tabs[ti].form_dirty = true;
                return;
            }
            if let Some(u) = v["glance"].as_str() {
                let active = self.windows[wi].active == self.windows[wi].tabs[ti].id;
                if self.settings.glance && active && (u.starts_with("https://") || u.starts_with("http://")) {
                    let u = u.to_string();
                    self.open_glance(wi, ti, &u);
                }
                return;
            }
            if let Some(name) = v["site"].as_str() {
                let name: String = name.chars().filter(|c| !c.is_control()).take(24).collect::<String>().trim().to_string();
                let host = host_of(&source).trim_start_matches("www.").to_string();
                let web = source.starts_with("https://") || source.starts_with("http://");
                if web && !name.is_empty() && !host.is_empty() && !self.windows[wi].private && self.site_names.get(&host) != Some(&name) {
                    if self.site_names.len() > 5000 {
                        self.site_names.clear();
                    }
                    self.site_names.insert(host, name);
                    self.site_names_dirty = true;
                    self.mark(wi);
                }
            }
            if let Some(id) = v["storeInstall"].as_str().and_then(ext::parse_store_id) {
                let src = source.to_ascii_lowercase();
                if src.starts_with("https://chromewebstore.google.com/") {
                    self.install_store_ext(id);
                } else if src.starts_with("https://microsoftedge.microsoft.com/addons/") {
                    self.install_store_ext(format!("edge:{id}"));
                }
            }
            return;
        }
        let tab_id = self.windows[wi].tabs[ti].id;
        match v["c"].as_str().unwrap_or("") {
            "newtab" => {
                let mut tiles: Vec<Value> = self
                    .bookmarks
                    .items
                    .iter()
                    .take(8)
                    .map(|b| json!({"url": b.url, "title": self.site_label_url(&b.url), "icon": self.favicon_for(&b.url)}))
                    .collect();
                if tiles.len() < 8 && !self.windows[wi].private {
                    for (url, title) in self.history.top_sites(16) {
                        if tiles.len() >= 8 {
                            break;
                        }
                        if !tiles.iter().any(|t| host_of(t["url"].as_str().unwrap_or("")) == host_of(&url)) {
                            let _ = title;
                            tiles.push(json!({"url": url, "title": self.site_label_url(&url), "icon": self.favicon_for(&url)}));
                        }
                    }
                }
                let e = engine(&self.settings.search);
                self.tab_post(wi, ti, &json!({"t": "newtab", "tiles": tiles, "engine": e.name, "private": self.windows[wi].private}));
            }
            "search" => {
                let text = v["text"].as_str().unwrap_or("");
                let url = resolve_input(text, &self.settings.search);
                self.navigate(wi, tab_id, &url);
            }
            "open" => {
                if let Some(url) = v["url"].as_str() {
                    if v["newTab"].as_bool().unwrap_or(false) {
                        self.open_tab(wi, url, false, Some(ti + 1));
                    } else {
                        self.navigate(wi, tab_id, url);
                    }
                }
            }
            "focusAddress" => self.focus_address(wi),
            "history" => {
                let q = v["q"].as_str().unwrap_or("");
                let before = v["before"].as_u64().unwrap_or(0);
                let items: Vec<Value> = self
                    .history
                    .query(q, 150, before)
                    .into_iter()
                    .map(|h| json!({"url": h.url, "title": h.title, "ts": h.ts, "icon": self.favicons.get(&host_of(&h.url)).cloned().unwrap_or_default()}))
                    .collect();
                self.tab_post(wi, ti, &json!({"t": "history", "items": items, "q": q, "before": before}));
            }
            "historyDelete" => {
                let urls: Vec<String> = v["urls"].as_array().map(|a| a.iter().filter_map(|u| u.as_str().map(String::from)).collect()).unwrap_or_default();
                self.history.delete(&urls);
                self.history.save_if_dirty();
            }
            "historyClear" => {
                self.history.clear();
                self.history.save_if_dirty();
                self.tab_post(wi, ti, &json!({"t": "history", "items": [], "q": "", "before": 0}));
            }
            "bookmarks" => {
                self.tab_post(wi, ti, &json!({"t": "bookmarks", "items": self.bookmarks_json()}));
            }
            "bookmarkDelete" => {
                let url = v["url"].as_str().unwrap_or("");
                self.bookmarks.items.retain(|b| b.url != url);
                self.bookmarks.save();
                self.tab_post(wi, ti, &json!({"t": "bookmarks", "items": self.bookmarks_json()}));
                self.mark_all();
            }
            "bookmarkUpdate" => {
                let url = v["url"].as_str().unwrap_or("");
                let title = v["title"].as_str().unwrap_or("");
                let new_url = resolve_input(v["newUrl"].as_str().unwrap_or(url), &self.settings.search);
                if let Some(b) = self.bookmarks.items.iter_mut().find(|b| b.url == url) {
                    b.title = title.to_string();
                    b.url = new_url;
                }
                self.bookmarks.save();
                self.tab_post(wi, ti, &json!({"t": "bookmarks", "items": self.bookmarks_json()}));
                self.mark_all();
            }
            "bookmarkAdd" => {
                let url = resolve_input(v["url"].as_str().unwrap_or(""), &self.settings.search);
                let title = v["title"].as_str().unwrap_or("").to_string();
                if !self.bookmarks.contains(&url) {
                    self.bookmarks.toggle(&url, &title);
                }
                self.tab_post(wi, ti, &json!({"t": "bookmarks", "items": self.bookmarks_json()}));
                self.mark_all();
            }
            "bookmarkImport" => {
                if let Some(arr) = v["items"].as_array() {
                    for it in arr.iter().rev() {
                        let url = it["url"].as_str().unwrap_or("");
                        if url.is_empty() || self.bookmarks.contains(url) {
                            continue;
                        }
                        self.bookmarks.items.insert(
                            0,
                            store::Bookmark { url: url.into(), title: it["title"].as_str().unwrap_or("").into(), ts: now_ms(), folder: String::new() },
                        );
                    }
                    self.bookmarks.save();
                }
                self.tab_post(wi, ti, &json!({"t": "bookmarks", "items": self.bookmarks_json()}));
                self.mark_all();
            }
            "getSettings" => {
                let p = self.settings_payload();
                self.tab_post(wi, ti, &p);
            }
            "set" => {
                let key = v["key"].as_str().unwrap_or("").to_string();
                self.apply_setting(&key, &v["value"]);
                let p = self.settings_payload();
                self.pages(&p);
            }
            "clearData" => self.clear_data(wi, &v),
            "extInstall" => {
                let text = v["text"].as_str().unwrap_or("");
                match ext::parse_store_id(text) {
                    Some(id) => self.install_store_ext(id),
                    None => self.toast("Paste a Chrome Web Store link or a 32-letter extension ID"),
                }
            }
            "extLoad" => {
                let hwnd = self.windows[wi].hwnd;
                defer(move || {
                    let p = ext::pick_folder(hwnd);
                    dispatch(Ev::ExtFolder(p));
                });
            }
            "extRemove" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                self.ext_other_profiles(&id, None);
                if let Some((e, _)) = self.exts.iter().find(|(_, x)| x.id == id) {
                    let path = self.ext_registry.remove(&id);
                    store::save_ext_registry(&self.ext_registry);
                    unsafe {
                        let _ = e.Remove(&BrowserExtensionRemoveCompletedHandler::create(Box::new(move |hr| {
                            if let Some(p) = &path {
                                let p = PathBuf::from(p);
                                if p.starts_with(ext::ext_root()) {
                                    let _ = std::fs::remove_dir_all(p);
                                }
                            }
                            dispatch(Ev::ExtChanged(if hr.is_ok() { "Extension removed".into() } else { "Could not remove extension".into() }));
                            Ok(())
                        })));
                    }
                }
            }
            "extToggle" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                let on = v["on"].as_bool().unwrap_or(true);
                self.ext_other_profiles(&id, Some(on));
                if let Some((e, _)) = self.exts.iter().find(|(_, x)| x.id == id) {
                    unsafe {
                        let _ = e.Enable(on, &BrowserExtensionEnableCompletedHandler::create(Box::new(|_| {
                            dispatch(Ev::ExtChanged(String::new()));
                            Ok(())
                        })));
                    }
                }
            }
            "extOptions" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                if let Some((_, e)) = self.exts.iter().find(|(_, x)| x.id == id) {
                    if let Some(o) = &e.options {
                        let url = format!("chrome-extension://{}/{}", e.id, o);
                        self.open_tab(wi, &url, true, Some(ti + 1));
                    }
                }
            }
            "updateLists" => {
                self.lists_error.clear();
                blocker::spawn_loader(true);
                self.toast("Updating filter lists…");
            }
            "makeDefault" => {
                let ok = sys::register_as_browser();
                self.toast(if ok { "Choose Searchable in the Windows settings that just opened" } else { "Could not register Searchable" });
            }
            "openDataDir" => sys::open_external(&data_dir().to_string_lossy()),
            "profileAdd" => self.add_profile(wi),
            "profileOpen" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                self.open_tab_as(wi, NEWTAB_URL, &id);
            }
            "profileSignIn" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                self.open_tab_as(wi, "https://accounts.google.com/ServiceLogin?continue=https%3A%2F%2Fwww.google.com%2F", &id);
            }
            "profileSignOut" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                self.open_tab_as(wi, "https://accounts.google.com/Logout?continue=https%3A%2F%2Fwww.google.com%2F", &id);
            }
            "profileColor" => {
                let id = v["id"].as_str().unwrap_or("");
                let color = v["color"].as_str().unwrap_or("");
                if store::ACCOUNT_COLORS.contains(&color) {
                    if let Some(p) = self.profiles.iter_mut().find(|p| p.id == id) {
                        p.color = color.to_string();
                    }
                    store::save_profiles(&self.profiles);
                    self.pages(&json!({"t": "profiles", "profiles": self.profiles_json()}));
                    self.mark_all();
                }
            }
            "profilePicture" => {
                let id = v["id"].as_str().unwrap_or("");
                let data = v["data"].as_str().unwrap_or("");
                if data.is_empty() || (data.starts_with("data:image/") && data.len() < 400_000) {
                    if let Some(p) = self.profiles.iter_mut().find(|p| p.id == id) {
                        p.picture = data.to_string();
                    }
                    store::save_profiles(&self.profiles);
                    self.pages(&json!({"t": "profiles", "profiles": self.profiles_json()}));
                    self.mark_all();
                }
            }
            "profileRemove" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                self.remove_profile(&id);
            }
            "profileRename" => {
                let id = v["id"].as_str().unwrap_or("");
                let name = v["name"].as_str().unwrap_or("").trim().to_string();
                if !name.is_empty() {
                    if let Some(p) = self.profiles.iter_mut().find(|p| p.id == id) {
                        p.name = name;
                        p.custom_name = true;
                    }
                    store::save_profiles(&self.profiles);
                    self.mark_all();
                }
            }
            "importScan" => {
                let v = json!({"t": "sources", "sources": self.sources});
                self.tab_post(wi, ti, &v);
                std::thread::spawn(|| crate::bg::send(BgMsg::Sources(import::detect())));
            }
            "importPick" => {
                let hwnd = self.windows[wi].hwnd;
                defer(move || {
                    if let Some(p) = ext::pick_folder(hwnd) {
                        std::thread::spawn(move || crate::bg::send(BgMsg::Sources(import::detect_dir(&p))));
                    }
                });
            }
            "importRun" => {
                let id = v["id"].as_str().unwrap_or("").to_string();
                let Some(src) = self.sources.iter().find(|s| s.id == id).cloned() else { return };
                let b = v["bookmarks"].as_bool().unwrap_or(true);
                let h = v["history"].as_bool().unwrap_or(true);
                let e = v["extensions"].as_bool().unwrap_or(true);
                std::thread::spawn(move || {
                    let r = import::run(std::path::Path::new(&src.id), src.kind, b, h, e);
                    crate::bg::send(BgMsg::Imported(r));
                });
            }
            "finish" => {
                self.navigate(wi, tab_id, NEWTAB_URL);
                self.focus_address(wi);
            }
            _ => {}
        }
    }

    fn mark_all(&mut self) {
        for wi in 0..self.windows.len() {
            self.mark(wi);
        }
    }

    /// Every web page view that exists: tabs, the spare new tab and preloaded page of each
    /// window, the Glance preview, and closed tabs kept alive for their downloads.
    fn page_views(&self) -> Vec<ICoreWebView2> {
        let mut out = Vec::new();
        for w in &self.windows {
            for t in w.tabs.iter().chain(w.spare.iter()).chain(w.prerender.iter()) {
                out.extend(t.view.as_ref().map(|v| v.wv.clone()));
            }
        }
        out.extend(self.glance.as_ref().and_then(|g| g.tab.view.as_ref()).map(|v| v.wv.clone()));
        out.extend(self.dl_hosts.iter().filter_map(|(_, t)| t.view.as_ref()).map(|v| v.wv.clone()));
        out
    }

    fn apply_setting(&mut self, key: &str, value: &Value) {
        let s = &mut self.settings;
        match key {
            "theme" => s.theme = value.as_str().unwrap_or("system").into(),
            "search" => s.search = value.as_str().unwrap_or("google").into(),
            "startup" => s.startup = value.as_str().unwrap_or("restore").into(),
            "adblock" => s.adblock = value.as_bool().unwrap_or(true),
            "sleep_minutes" => s.sleep_minutes = value.as_u64().unwrap_or(5) as u32,
            "discard_minutes" => s.discard_minutes = value.as_u64().unwrap_or(60) as u32,
            "passwords" => s.passwords = value.as_bool().unwrap_or(true),
            "autofill" => s.autofill = value.as_bool().unwrap_or(true),
            "tracking" => s.tracking = value.as_str().unwrap_or("balanced").into(),
            "suggest_history" => s.suggest_history = value.as_bool().unwrap_or(true),
            "search_suggest" => s.search_suggest = value.as_bool().unwrap_or(true),
            "bookmarks_bar" => s.bookmarks_bar = value.as_bool().unwrap_or(true),
            "rounded_pages" => s.rounded_pages = value.as_bool().unwrap_or(true),
            "tab_site_names" => s.tab_site_names = value.as_bool().unwrap_or(true),
            "glance" => s.glance = value.as_bool().unwrap_or(true),
            "smartscreen" => s.smartscreen = value.as_bool().unwrap_or(true),
            "bookmarks_side" => {
                let v = value.as_str().unwrap_or("left");
                s.bookmarks_side = if matches!(v, "left" | "right" | "top") { v.into() } else { "left".into() };
            }
            "adblock_off_sites" => {
                s.adblock_off_sites = value.as_array().map(|a| a.iter().filter_map(|x| x.as_str().map(String::from)).collect()).unwrap_or_default()
            }
            _ => return,
        }
        self.settings.save();
        match key {
            "theme" => self.apply_theme(),
            "adblock" | "adblock_off_sites" => {
                blocker::configure(self.settings.adblock, &self.settings.adblock_off_sites);
                if key == "adblock" {
                    let on = self.settings.adblock;
                    for w in &self.windows {
                        let views = w.tabs.iter().chain(w.spare.iter()).filter_map(|t| t.view.as_ref());
                        for v in views {
                            unsafe {
                                if on {
                                    let _ = v.wv.AddWebResourceRequestedFilter(w!("*"), COREWEBVIEW2_WEB_RESOURCE_CONTEXT_ALL);
                                } else {
                                    let _ = v.wv.RemoveWebResourceRequestedFilter(w!("*"), COREWEBVIEW2_WEB_RESOURCE_CONTEXT_ALL);
                                }
                            }
                        }
                    }
                }
                self.mark_all();
            }
            "tab_site_names" => self.mark_all(),
            "passwords" | "autofill" => {
                for w in &self.windows {
                    for t in w.tabs.iter().chain(w.spare.iter()).chain(w.prerender.iter()) {
                        if let Some(v) = &t.view {
                            unsafe {
                                if let Ok(s4) = v.wv.Settings().and_then(|s| s.cast::<ICoreWebView2Settings4>()) {
                                    let _ = s4.SetIsPasswordAutosaveEnabled(self.settings.passwords);
                                    let _ = s4.SetIsGeneralAutofillEnabled(self.settings.autofill);
                                }
                            }
                        }
                    }
                }
            }
            "tracking" => self.apply_profile_theme(),
            "smartscreen" => {
                let on = self.settings.smartscreen;
                for view in self.page_views() {
                    if let Some(s8) = unsafe { view.Settings() }.ok().and_then(|s| s.cast::<ICoreWebView2Settings8>().ok()) {
                        unsafe {
                            let _ = s8.SetIsReputationCheckingRequired(on);
                        }
                    }
                }
            }
            "bookmarks_bar" | "rounded_pages" | "bookmarks_side" => {
                for wi in 0..self.windows.len() {
                    self.layout(wi);
                    self.send_bar(wi);
                }
                self.mark_all();
            }
            _ => {}
        }
    }

    fn clear_data(&mut self, wi: usize, v: &Value) {
        let mut kinds = 0i32;
        let on = |k: &str| v[k].as_bool().unwrap_or(false);
        if on("history") {
            self.history.clear();
            self.history.save_if_dirty();
            store::forget_backup("history.json");
            kinds |= COREWEBVIEW2_BROWSING_DATA_KINDS_BROWSING_HISTORY.0;
        }
        if on("cookies") {
            kinds |= COREWEBVIEW2_BROWSING_DATA_KINDS_ALL_SITE.0;
        }
        if on("cache") {
            kinds |= COREWEBVIEW2_BROWSING_DATA_KINDS_DISK_CACHE.0 | COREWEBVIEW2_BROWSING_DATA_KINDS_CACHE_STORAGE.0;
        }
        if on("downloads") {
            kinds |= COREWEBVIEW2_BROWSING_DATA_KINDS_DOWNLOAD_HISTORY.0;
            // Searchable's own list too (running downloads stay).
            let live: HashSet<u64> = self.dl_ops.keys().copied().collect();
            self.downloads.retain(|d| live.contains(&d.id));
            self.save_downloads();
            self.push_downloads();
        }
        if on("passwords") {
            kinds |= COREWEBVIEW2_BROWSING_DATA_KINDS_PASSWORD_AUTOSAVE.0;
        }
        if on("autofill") {
            kinds |= COREWEBVIEW2_BROWSING_DATA_KINDS_GENERAL_AUTOFILL.0;
        }
        if kinds == 0 {
            self.toast("Cleared");
            return;
        }
        let profile = self.windows[wi].ui.as_ref().and_then(|v| unsafe { v.wv.cast::<ICoreWebView2_13>().ok()?.Profile().ok() });
        if let Some(p2) = profile.and_then(|p| p.cast::<ICoreWebView2Profile2>().ok()) {
            unsafe {
                let _ = p2.ClearBrowsingData(
                    COREWEBVIEW2_BROWSING_DATA_KINDS(kinds),
                    &ClearBrowsingDataCompletedHandler::create(Box::new(|_| {
                        dispatch(Ev::ExtChanged("Browsing data cleared".into()));
                        Ok(())
                    })),
                );
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Theme
    // -----------------------------------------------------------------------------------------

    fn apply_theme(&mut self) {
        let dark = self.effective_dark();
        DARK.with(|d| d.set(dark));
        win::set_colors(toolbar_colorref(dark), surface_colorref(dark));
        for w in &self.windows {
            win::apply_dwm_theme(w.hwnd, dark);
            win::apply_dwm_theme(w.popup.hwnd, dark);
            unsafe {
                let _ = InvalidateRect(Some(w.hwnd), None, true);
                if let Some(ui) = &w.ui {
                    if let Ok(c2) = ui.ctrl.cast::<ICoreWebView2Controller2>() {
                        let _ = c2.SetDefaultBackgroundColor(wv::color(0xFF000000 | rgb_from_colorref(toolbar_colorref(dark))));
                    }
                }
                if let Some(p) = &w.popup.view {
                    if let Ok(c2) = p.ctrl.cast::<ICoreWebView2Controller2>() {
                        let _ = c2.SetDefaultBackgroundColor(wv::color(0xFF000000 | rgb_from_colorref(surface_colorref(dark))));
                    }
                }
            }
        }
        for wi in 0..self.windows.len() {
            self.layout(wi);
        }
        self.broadcast(INTERNAL_SCHEME, &json!({"t": "theme", "dark": dark}));
        for w in &self.windows {
            let views = w.spare.as_ref().and_then(|t| t.view.as_ref()).into_iter().chain(w.popup.view.as_ref());
            for v in views {
                wv::post_json(&v.wv, &json!({"t": "theme", "dark": dark}).to_string());
            }
        }
        self.apply_profile_theme();
        self.mark_all();
    }

    /// Color scheme for websites and tracking prevention, for every profile in use.
    fn apply_profile_theme(&self) {
        let scheme = match self.settings.theme.as_str() {
            "light" => COREWEBVIEW2_PREFERRED_COLOR_SCHEME_LIGHT,
            "dark" => COREWEBVIEW2_PREFERRED_COLOR_SCHEME_DARK,
            _ => COREWEBVIEW2_PREFERRED_COLOR_SCHEME_AUTO,
        };
        let tracking = match self.settings.tracking.as_str() {
            "basic" => COREWEBVIEW2_TRACKING_PREVENTION_LEVEL_BASIC,
            "strict" => COREWEBVIEW2_TRACKING_PREVENTION_LEVEL_STRICT,
            _ => COREWEBVIEW2_TRACKING_PREVENTION_LEVEL_BALANCED,
        };
        for w in &self.windows {
            let Some(ui) = &w.ui else { continue };
            unsafe {
                if let Ok(p) = ui.wv.cast::<ICoreWebView2_13>().and_then(|w13| w13.Profile()) {
                    let _ = p.SetPreferredColorScheme(scheme);
                    if let Ok(p3) = p.cast::<ICoreWebView2Profile3>() {
                        let _ = p3.SetPreferredTrackingPreventionLevel(tracking);
                    }
                }
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Extensions
    // -----------------------------------------------------------------------------------------

    /// While a menu is open: a mouse press outside it (on the page, the window edge, another
    /// app) closes it. Presses on the toolbar are left to the toolbar, which toggles its menus.
    fn check_outside_click(&mut self) {
        let open: Vec<usize> = (0..self.windows.len())
            .filter(|&wi| {
                let p = &self.windows[wi].popup;
                p.visible && matches!(p.kind, PopupKind::Menu | PopupKind::Context | PopupKind::Downloads | PopupKind::TabMenu(_) | PopupKind::Accounts)
            })
            .collect();
        if open.is_empty() {
            unsafe {
                let _ = KillTimer(Some(self.msg_hwnd), win::TIMER_POPUP);
            }
            return;
        }
        let down = unsafe {
            (GetAsyncKeyState(VK_LBUTTON.0 as i32) as u16 & 0x8000) != 0
                || (GetAsyncKeyState(VK_RBUTTON.0 as i32) as u16 & 0x8000) != 0
                || (GetAsyncKeyState(VK_MBUTTON.0 as i32) as u16 & 0x8000) != 0
        };
        let pressed = down && !self.mouse_down;
        self.mouse_down = down;
        if !pressed {
            return;
        }
        let mut pt = POINT::default();
        unsafe {
            let _ = GetCursorPos(&mut pt);
        }
        let under = unsafe { WindowFromPoint(pt) };
        for wi in open {
            let (popup, ui_host) = (self.windows[wi].popup.hwnd, self.windows[wi].ui_host);
            let inside = |h: HWND| unsafe { h == popup || IsChild(popup, h).as_bool() };
            if inside(under) {
                continue;
            }
            // Toolbar (and sidebar) clicks: the toolbar closes or toggles its menus itself.
            let on_toolbar = unsafe { under == ui_host || IsChild(ui_host, under).as_bool() };
            if on_toolbar && self.windows[wi].popup.kind != PopupKind::Context {
                continue;
            }
            log(&format!("outside click closes {:?} (at {},{})", self.windows[wi].popup.kind, pt.x, pt.y));
            self.hide_popup(wi);
        }
    }

    /// Looks up real icons for bookmarked sites that have none yet (bar items first).
    fn fetch_missing_icons(&mut self) {
        if self.browser_version.is_empty() {
            return;
        }
        // Hosts without a picture yet; one known only by its icon's address tries that first
        // (the toolbar itself may not be allowed to load it).
        let mut hosts: Vec<(String, Option<String>)> = Vec::new();
        let bar_first = self.bookmarks.items.iter().filter(|b| b.folder.is_empty() || b.folder == "Bookmarks bar");
        let rest = self.bookmarks.items.iter().filter(|b| !(b.folder.is_empty() || b.folder == "Bookmarks bar"));
        for b in bar_first.chain(rest) {
            if !(b.url.starts_with("https://") || b.url.starts_with("http://")) {
                continue;
            }
            let h = host_of(&b.url);
            let known = self.favicons.get(&h);
            if h.is_empty() || known.map(|f| f.starts_with("data:")).unwrap_or(false) || self.icon_tried.contains(&h) || hosts.iter().any(|x| x.0 == h) {
                continue;
            }
            hosts.push((h.clone(), known.filter(|f| f.starts_with("https://") || f.starts_with("http://")).cloned()));
            if self.icon_tried.len() + hosts.len() >= 300 {
                break;
            }
        }
        if hosts.is_empty() {
            return;
        }
        self.icon_tried.extend(hosts.iter().map(|x| x.0.clone()));
        let major = wv::major_version(&self.browser_version);
        crate::favicon::spawn_fetch(hosts, wv::user_agent(if major == 0 { 158 } else { major }));
    }

    fn favicon_for(&self, url: &str) -> String {
        let host = host_of(url);
        if host.is_empty() {
            return String::new();
        }
        // The same site with or without "www." (a bookmark of whatsapp.com, visited as
        // www.whatsapp.com) - a picture is preferred to an address the toolbar may not load.
        let alt = match host.strip_prefix("www.") {
            Some(bare) => bare.to_string(),
            None => format!("www.{host}"),
        };
        let found = [self.favicons.get(&host), self.favicons.get(&alt)];
        if let Some(f) = found.iter().flatten().find(|f| f.starts_with("data:")).or(found.iter().flatten().next()) {
            return (*f).clone();
        }
        let scheme = if url.starts_with("http://") { "http" } else { "https" };
        format!("{scheme}://{host}/favicon.ico")
    }

    /// Bookmarks bar contents, in bookmark order: pages, first-level folders, then "All bookmarks".
    fn bar_items(&self) -> Vec<Value> {
        let mut out: Vec<Value> = Vec::new();
        let mut folders: HashSet<String> = HashSet::new();
        let mut other = false;
        for b in &self.bookmarks.items {
            let f = b.folder.as_str();
            if f.is_empty() || f == "Bookmarks bar" {
                let title = if b.title.is_empty() { host_of(&b.url).trim_start_matches("www.").to_string() } else { b.title.clone() };
                out.push(json!({"kind": "url", "title": title, "url": b.url, "icon": self.favicon_for(&b.url)}));
            } else if let Some(rest) = f.strip_prefix("Bookmarks bar / ") {
                let name = rest.split(" / ").next().unwrap_or(rest).to_string();
                if folders.insert(name.clone()) {
                    out.push(json!({"kind": "folder", "title": name}));
                }
            } else {
                other = true;
            }
        }
        if other {
            out.push(json!({"kind": "other", "title": "All bookmarks"}));
        }
        out
    }

    fn send_bar(&self, wi: usize) {
        let items = if self.settings.bookmarks_bar { self.bar_items() } else { Vec::new() };
        let top = self.settings.bookmarks_side == "top";
        let side = match self.side(wi) { Some(true) => "left", Some(false) => "right", None => "" };
        self.ui_post(wi, &json!({"t": "bar", "show": self.settings.bookmarks_bar && top && !items.is_empty(), "side": side, "items": items}));
    }

    fn folder_menu(&mut self, wi: usize, name: &str, anchor: (i32, i32), align_right: bool) {
        let prefix = format!("Bookmarks bar / {name}");
        let deeper = format!("{prefix} / ");
        let mut urls = Vec::new();
        let mut items = Vec::new();
        for b in &self.bookmarks.items {
            if b.folder == prefix || b.folder.starts_with(&deeper) {
                let label = if b.title.is_empty() { display_url(&b.url) } else { b.title.clone() };
                items.push(json!({"type":"item","id":format!("bm:{}", urls.len()),"label":label,"img":self.favicon_for(&b.url),"icon":"globe"}));
                urls.push(b.url.clone());
            }
        }
        if items.is_empty() {
            items.push(json!({"type":"note","label":"This folder is empty"}));
        }
        self.windows[wi].menu_urls = urls;
        self.show_popup(wi, PopupKind::Menu, json!({"items": items, "width": 300}), anchor, align_right);
    }

    fn bookmark_folders(&self) -> Vec<String> {
        let mut v: Vec<String> = vec!["Bookmarks bar".into(), "Other bookmarks".into()];
        for b in &self.bookmarks.items {
            if !b.folder.is_empty() && !v.contains(&b.folder) {
                v.push(b.folder.clone());
            }
        }
        v
    }

    /// The "Bookmark added" box: adds the page (if needed) and lets the user rename, move or remove it.
    fn bookmark_box(&mut self, wi: usize, anchor: (i32, i32), url: Option<String>) {
        let url = match url {
            Some(u) => u,
            None => {
                let Some(ti) = self.active_ti(wi) else { return };
                let t = &self.windows[wi].tabs[ti];
                if !(t.url.starts_with("http") || t.url.starts_with("file:")) {
                    self.toast("Open a website to bookmark it");
                    return;
                }
                let (u, title) = (t.url.clone(), tab_title(t));
                if !self.bookmarks.contains(&u) {
                    self.bookmarks.items.push(store::Bookmark { url: u.clone(), title, ts: now_ms(), folder: "Bookmarks bar".into() });
                    self.bookmarks.save();
                    self.mark(wi);
                    let folders = self.bookmark_folders();
                    let b = self.bookmarks.items.last().cloned().unwrap_or_default();
                    self.show_popup(wi, PopupKind::BookmarkBox, json!({"width": 330, "bm": {"url": b.url, "title": b.title, "folder": b.folder, "folders": folders, "isNew": true}}), anchor, true);
                    return;
                }
                u
            }
        };
        let Some(b) = self.bookmarks.items.iter().find(|b| b.url == url).cloned() else { return };
        let folders = self.bookmark_folders();
        let folder = if b.folder.is_empty() { "Bookmarks bar".to_string() } else { b.folder.clone() };
        self.show_popup(wi, PopupKind::BookmarkBox, json!({"width": 330, "bm": {"url": b.url, "title": b.title, "folder": folder, "folders": folders, "isNew": false}}), anchor, true);
    }

    fn profile_color(&self, id: &str) -> String {
        self.profiles.iter().find(|p| p.id == id).map(|p| p.color.clone()).unwrap_or_else(|| store::ACCOUNT_COLORS[0].to_string())
    }

    fn profile_json(&self, p: &store::Profile) -> Value {
        json!({"id": p.id, "name": p.name, "email": p.email, "photo": p.photo, "picture": p.picture, "color": p.color})
    }

    fn profiles_json(&self) -> Value {
        Value::Array(self.profiles.iter().map(|p| self.profile_json(p)).collect())
    }

    fn accounts_menu(&self, wi: usize) -> Value {
        let cur = self.windows[wi].profile.clone();
        let mut items = Vec::new();
        if let Some(p) = self.profiles.iter().find(|p| p.id == cur) {
            let mut h = self.profile_json(p);
            h["type"] = json!("acctHeader");
            items.push(h);
        }
        let others: Vec<Value> = self
            .profiles
            .iter()
            .filter(|p| p.id != cur)
            .map(|p| {
                let mut r = self.profile_json(p);
                r["type"] = json!("account");
                r["tabId"] = json!(format!("acctTab:{}", p.id));
                r["id"] = json!(format!("acct:{}", p.id));
                r
            })
            .collect();
        if !others.is_empty() {
            items.push(json!({"type": "label", "label": "Switch this tab to"}));
            items.extend(others);
        }
        items.push(json!({"type": "sep"}));
        items.push(json!({"type":"item","id":"acctAdd","label":"Add account","icon":"plus"}));
        items.push(json!({"type":"item","id":"newPrivate","label":"Private window","kbd":"Ctrl+Shift+N","icon":"private"}));
        items.push(json!({"type":"item","id":"acctManage","label":"Manage accounts","icon":"gear"}));
        Value::Array(items)
    }

    /// Re-renders the accounts popup if it is open (after account info changes).
    fn refresh_accounts_popup(&mut self) {
        for wi in 0..self.windows.len() {
            if self.windows[wi].popup.kind == PopupKind::Accounts {
                let items = self.accounts_menu(wi);
                if let Some(p) = &self.windows[wi].popup.view {
                    wv::post_json(&p.wv, &json!({"t": "update", "items": items}).to_string());
                }
            }
        }
    }

    /// Switches the active tab to another account: it reloads the same page signed in as that
    /// account. New tabs in this window then use it too. No new window is opened.
    fn switch_tab_account(&mut self, wi: usize, id: String) {
        if self.windows[wi].private || !self.profiles.iter().any(|p| p.id == id) {
            return;
        }
        self.windows[wi].profile = id.clone();
        if let Some(ti) = self.active_ti(wi) {
            let t = &mut self.windows[wi].tabs[ti];
            if t.profile != id {
                let url = if t.url.is_empty() { NEWTAB_URL.to_string() } else { t.url.clone() };
                if let Some(v) = t.view.take() {
                    v.close();
                }
                if let Some((_, d)) = t.new_window.take() {
                    unsafe {
                        let _ = d.Complete();
                    }
                }
                t.creating = false;
                t.view_no = t.view_no.wrapping_add(1);
                t.profile = id.clone();
                t.pending_url = Some(url);
                t.suspended = false;
                t.back = false;
                t.fwd = false;
                t.from_newtab = false;
                t.newtab_fwd = None;
                let tid = t.id;
                self.ensure_tab_view(wi, tid);
                self.layout(wi);
            }
        }
        if let Some(v) = self.windows[wi].spare.take().and_then(|t| t.view) {
            v.close();
        }
        unsafe {
            SetTimer(Some(self.msg_hwnd), win::TIMER_SPARE, 1500, None);
        }
        self.check_account(wi, false);
        self.session_dirty = true;
        self.mark(wi);
    }

    /// Opens a tab signed in as the given account.
    fn open_tab_as(&mut self, wi: usize, url: &str, profile: &str) {
        if self.windows[wi].private || !self.profiles.iter().any(|p| p.id == profile) {
            return;
        }
        self.windows[wi].profile = profile.to_string();
        let idx = self.active_ti(wi).map(|i| i + 1);
        self.open_tab(wi, url, true, idx);
    }

    fn add_profile(&mut self, wi: usize) {
        let id = format!("p{}", now_ms());
        let name = format!("Account {}", self.profiles.len() + 1);
        let color = store::ACCOUNT_COLORS[self.profiles.len() % store::ACCOUNT_COLORS.len()].to_string();
        self.profiles.push(store::Profile { id: id.clone(), name, color, ..Default::default() });
        store::save_profiles(&self.profiles);
        let signin = "https://accounts.google.com/ServiceLogin?continue=https%3A%2F%2Fwww.google.com%2F";
        let wi = if self.windows[wi].private { self.windows.iter().rposition(|w| !w.private).unwrap_or(wi) } else { wi };
        if self.windows[wi].private {
            return;
        }
        self.open_tab_as(wi, signin, &id);
        self.pages(&json!({"t": "profiles", "profiles": self.profiles_json()}));
    }

    fn remove_profile(&mut self, id: &str) {
        if id == "main" || !self.profiles.iter().any(|p| p.id == id) {
            return;
        }
        // Its tabs stay open and reload in the main account.
        for wi in 0..self.windows.len() {
            if self.windows[wi].profile == id {
                self.windows[wi].profile = "main".into();
            }
            let active = self.windows[wi].active;
            let mut reload = Vec::new();
            for t in self.windows[wi].tabs.iter_mut().filter(|t| t.profile == id) {
                if let Some(v) = t.view.take() {
                    v.close();
                }
                t.creating = false;
                t.view_no = t.view_no.wrapping_add(1);
                t.profile = "main".into();
                t.pending_url = Some(if t.url.is_empty() { NEWTAB_URL.to_string() } else { t.url.clone() });
                if t.id == active {
                    reload.push(t.id);
                }
            }
            for tid in reload {
                self.ensure_tab_view(wi, tid);
            }
            if let Some(v) = self.windows[wi].spare.take().and_then(|t| t.view) {
                v.close();
            }
            self.layout(wi);
        }
        if let Some(h) = self.acct_helpers.remove(id) {
            h.close();
        }
        self.profiles.retain(|p| p.id != id);
        store::save_profiles(&self.profiles);
        let mut removed = store::load_removed_profiles();
        removed.push(id.to_string());
        store::save_removed_profiles(&removed);
        self.pages(&json!({"t": "profiles", "profiles": self.profiles_json()}));
        self.session_dirty = true;
        self.mark_all();
    }

    /// A tab dragged out of its strip and released: move it to the Searchable window under the
    /// cursor, or give it a window of its own. The page keeps running (no reload).
    fn drop_tab(&mut self, from: usize, tab: u64) {
        let mut pt = POINT::default();
        unsafe {
            let _ = GetCursorPos(&mut pt);
        }
        let target_hwnd = unsafe { GetAncestor(WindowFromPoint(pt), GA_ROOT) };
        let target = self.windows.iter().position(|w| w.hwnd == target_hwnd);
        match target {
            Some(to) if to == from => {}
            Some(to) => self.move_tab(from, tab, to),
            None => self.detach_tab(from, tab, pt),
        }
    }

    fn take_tab_out(&mut self, wi: usize, tab: u64) -> Option<Tab> {
        let ti = self.ti(wi, tab)?;
        let was_active = self.windows[wi].active == tab;
        if was_active && self.windows[wi].fs.as_ref().map(|f| f.html).unwrap_or(false) {
            self.exit_fs(wi);
        }
        let mut t = self.windows[wi].tabs.remove(ti);
        t.opener = None;
        if let Some(v) = &t.view {
            unsafe {
                let _ = v.ctrl.SetIsVisible(false);
            }
        }
        if was_active && !self.windows[wi].tabs.is_empty() {
            let next = ti.min(self.windows[wi].tabs.len() - 1);
            let id = self.windows[wi].tabs[next].id;
            self.windows[wi].active = 0;
            self.activate_tab(wi, id);
        }
        self.mark(wi);
        Some(t)
    }

    fn move_tab(&mut self, from: usize, tab: u64, to: usize) {
        if self.windows[from].private != self.windows[to].private {
            return;
        }
        let (from_id, to_id) = (self.windows[from].id, self.windows[to].id);
        let Some(t) = self.take_tab_out(from, tab) else { return };
        let Some(to) = self.wi(to_id) else { return };
        let target = self.windows[to].hwnd;
        if let Some(v) = &t.view {
            unsafe {
                let _ = v.ctrl.SetParentWindow(target);
            }
        }
        self.windows[to].tabs.push(t);
        self.activate_tab(to, tab);
        self.layout(to);
        unsafe {
            let _ = SetForegroundWindow(target);
        }
        if let Some(from) = self.wi(from_id) {
            if self.windows[from].tabs.is_empty() {
                self.close_window(from);
            }
        }
        self.session_dirty = true;
    }

    fn detach_tab(&mut self, from: usize, tab: u64, pt: POINT) {
        let src = self.windows[from].hwnd;
        let mut r = RECT::default();
        unsafe {
            let _ = GetWindowRect(src, &mut r);
        }
        if self.windows[from].tabs.len() <= 1 {
            // The only tab: just move its window to where it was dropped.
            unsafe {
                if !win::is_maximized(src) {
                    let _ = SetWindowPos(src, None, pt.x - 160, pt.y - 16, 0, 0, SWP_NOSIZE | SWP_NOZORDER);
                }
            }
            return;
        }
        let private = self.windows[from].private;
        let Some(t) = self.take_tab_out(from, tab) else { return };
        let profile = if t.profile.is_empty() { self.windows[from].profile.clone() } else { t.profile.clone() };
        let (w, h) = ((r.right - r.left).max(640), (r.bottom - r.top).max(480));
        self.open_window(private, &profile, Vec::new(), Some(t), 0, Some((pt.x - 160, pt.y - 16, w, h)), false);
        self.session_dirty = true;
    }

    /// Learns the engine profile behind a webview. Extensions live in the main profile and are
    /// mirrored into every account profile the first time it is seen.
    fn remember_profile(&mut self, webview: &ICoreWebView2) {
        let Some(prof) = webview.cast::<ICoreWebView2_13>().ok().and_then(|w| unsafe { w.Profile() }.ok()) else { return };
        if get_bool(|b| unsafe { prof.IsInPrivateModeEnabled(b) }) {
            return;
        }
        let name = get_str(|p| unsafe { prof.ProfileName(p) });
        if name.is_empty() || self.wv_profiles.contains_key(&name) {
            return;
        }
        let Ok(p7) = prof.cast::<ICoreWebView2Profile7>() else { return };
        self.wv_profiles.insert(name.clone(), p7.clone());
        if custom_data_dir() {
            // Test instances (separate data folder) keep their downloads to themselves.
            let dir = data_dir().join("Downloads");
            let _ = std::fs::create_dir_all(&dir);
            unsafe {
                let _ = prof.SetDefaultDownloadFolderPath(&HSTRING::from(dir.as_os_str()));
            }
        }
        if name == "main" {
            // Store extensions installed by older versions get the active-tab shim once; adding
            // the folder again reloads the extension (its data is kept).
            for path in self.ext_registry.values() {
                let dir = PathBuf::from(path);
                if dir.starts_with(ext::ext_root()) && ext::ensure_shim(&dir) {
                    unsafe {
                        let _ = p7.AddBrowserExtension(
                            &HSTRING::from(dir.as_os_str()),
                            &ProfileAddBrowserExtensionCompletedHandler::create(Box::new(|_, _| Ok(()))),
                        );
                    }
                }
            }
            return;
        }
        for (id, path) in &self.ext_registry {
            let enabled = self.exts.iter().find(|(_, e)| &e.id == id).map(|(_, e)| e.enabled).unwrap_or(true);
            unsafe {
                let _ = p7.AddBrowserExtension(
                    &HSTRING::from(path.as_str()),
                    &ProfileAddBrowserExtensionCompletedHandler::create(Box::new(move |_, e| {
                        if let (false, Some(e)) = (enabled, e) {
                            let _ = e.Enable(false, &BrowserExtensionEnableCompletedHandler::create(Box::new(|_| Ok(()))));
                        }
                        Ok(())
                    })),
                );
            }
        }
    }

    /// Applies an extension change (enable/disable, or remove when `op` is None) to every
    /// account profile besides main.
    fn ext_other_profiles(&self, id: &str, op: Option<bool>) {
        for (name, p7) in &self.wv_profiles {
            if name == "main" {
                continue;
            }
            let id = id.to_string();
            unsafe {
                let _ = p7.GetBrowserExtensions(&ProfileGetBrowserExtensionsCompletedHandler::create(Box::new(move |_, list| {
                    let Some(list) = list else { return Ok(()) };
                    let mut n = 0u32;
                    let _ = list.Count(&mut n);
                    for i in 0..n {
                        let Ok(e) = list.GetValueAtIndex(i) else { continue };
                        if get_str(|p| e.Id(p)) != id {
                            continue;
                        }
                        match op {
                            Some(on) => {
                                let _ = e.Enable(on, &BrowserExtensionEnableCompletedHandler::create(Box::new(|_| Ok(()))));
                            }
                            None => {
                                let _ = e.Remove(&BrowserExtensionRemoveCompletedHandler::create(Box::new(|_| Ok(()))));
                            }
                        }
                    }
                    Ok(())
                })));
            }
        }
    }

    fn account_edit(&mut self, wi: usize) {
        let cur = self.windows[wi].profile.clone();
        let Some(p) = self.profiles.iter().find(|p| p.id == cur) else { return };
        let mut a = self.profile_json(p);
        a["palette"] = json!(store::ACCOUNT_COLORS);
        let anchor = self.windows[wi].popup.anchor;
        self.show_popup(wi, PopupKind::AccountEdit, json!({"width": 320, "acct": a}), anchor, true);
    }

    /// Reads which Google account is signed in for the window's account (name, email, photo),
    /// using Google's own account list, the way Chrome does.
    fn check_account(&mut self, wi: usize, force: bool) {
        let p = self.windows[wi].profile.clone();
        self.check_account_of(wi, &p, force);
    }

    fn check_account_of(&mut self, wi: usize, profile: &str, force: bool) {
        let w = &self.windows[wi];
        if w.private || profile.is_empty() || profile == "private" {
            return;
        }
        let profile = profile.to_string();
        if self.acct_helpers.contains_key(&profile) {
            return;
        }
        if let Some(t) = self.acct_checked.get(&profile) {
            if t.elapsed() < Duration::from_secs(if force { 2 } else { 20 }) {
                return;
            }
        }
        let Some(env) = self.env.clone() else { return };
        self.acct_checked.insert(profile.clone(), Instant::now());
        let p2 = profile.clone();
        let hwnd = w.hwnd;
        let _ = wv::create_controller(&env, hwnd, &profile, false, move |c| dispatch(Ev::AcctHelper(p2, c)));
    }

    fn on_acct_helper(&mut self, profile: String, ctrl: Option<ICoreWebView2Controller>) {
        let Some(ctrl) = ctrl else { return };
        let Ok(webview) = (unsafe { ctrl.CoreWebView2() }) else { return };
        unsafe {
            let _ = ctrl.SetIsVisible(false);
            let _ = ctrl.SetBounds(RECT { left: 0, top: 0, right: 1, bottom: 1 });
            let mut tok = 0i64;
            // From a page on Google's sign-in domain, ask for the signed-in accounts the way
            // Chrome does (a POST to ListAccounts); the page posts the answer back to us.
            let _ = webview.add_NavigationCompleted(
                &NavigationCompletedEventHandler::create(Box::new(move |sender, _| {
                    if let Some(s) = sender {
                        let _ = s.ExecuteScript(
                            w!("fetch('/ListAccounts?gpsia=1&source=ChromiumBrowser&json=standard',{method:'POST',body:' ',credentials:'include',headers:{'Content-Type':'application/x-www-form-urlencoded'}}).then(r=>r.text()).then(t=>chrome.webview.postMessage({acct:t})).catch(e=>chrome.webview.postMessage({acct:'',error:String(e)}))"),
                            None::<&ICoreWebView2ExecuteScriptCompletedHandler>,
                        );
                    }
                    Ok(())
                })),
                &mut tok,
            );
            let p = profile.clone();
            let _ = webview.add_WebMessageReceived(
                &WebMessageReceivedEventHandler::create(Box::new(move |_, args| {
                    if let Some(args) = args {
                        let json = get_str(|x| args.WebMessageAsJson(x));
                        let v: Value = serde_json::from_str(&json).unwrap_or(Value::Null);
                        let text = v["acct"].as_str().unwrap_or("").to_string();
                        // Re-encode as a JSON string, the format on_acct_info expects.
                        dispatch(Ev::AcctInfo(p.clone(), serde_json::to_string(&text).unwrap_or_default()));
                    }
                    Ok(())
                })),
                &mut tok,
            );
        }
        wv::navigate(&webview, "https://accounts.google.com/robots.txt");
        self.acct_helpers.insert(profile, Wv { ctrl, wv: webview });
    }

    fn on_acct_info(&mut self, profile: String, raw: String) {
        if let Some(h) = self.acct_helpers.remove(&profile) {
            h.close();
        }
        // ExecuteScript returns the text as a JSON string; the text itself is JSON.
        let text: String = serde_json::from_str(&raw).unwrap_or_default();
        log(&format!("account list for {profile}: {}", text.chars().take(300).collect::<String>()));
        let body = text.trim().trim_start_matches(")]}'").trim();
        let Ok(v) = serde_json::from_str::<Value>(body) else { return };
        let first = v[1].as_array().and_then(|a| a.iter().find(|acc| acc[3].as_str().map(|e| e.contains('@')).unwrap_or(false)));
        let (name, email, photo) = match first {
            Some(a) => (
                a[2].as_str().unwrap_or("").to_string(),
                a[3].as_str().unwrap_or("").to_string(),
                a[4].as_str().unwrap_or("").to_string(),
            ),
            None => (String::new(), String::new(), String::new()),
        };
        let Some(p) = self.profiles.iter_mut().find(|p| p.id == profile) else { return };
        let changed = p.email != email || p.photo != photo || (!p.custom_name && !name.is_empty() && p.name != name);
        p.email = email;
        p.photo = photo;
        if !p.custom_name && !name.is_empty() {
            p.name = name;
        }
        if changed {
            store::save_profiles(&self.profiles);
            self.pages(&json!({"t": "profiles", "profiles": self.profiles_json()}));
            self.refresh_accounts_popup();
            self.mark_all();
        }
    }

    fn main_profile7(&self) -> Option<ICoreWebView2Profile7> {
        self.wv_profiles.get("main").cloned()
    }

    fn refresh_extensions(&mut self) {
        let Some(p7) = self.main_profile7() else { return };
        unsafe {
            let _ = p7.GetBrowserExtensions(&ProfileGetBrowserExtensionsCompletedHandler::create(Box::new(|hr, list| {
                dispatch(Ev::ExtList(if hr.is_ok() { list } else { None }));
                Ok(())
            })));
        }
    }

    fn on_ext_list(&mut self, list: Option<ICoreWebView2BrowserExtensionList>) {
        let Some(list) = list else { return };
        let mut out = Vec::new();
        unsafe {
            let mut n = 0u32;
            let _ = list.Count(&mut n);
            for i in 0..n {
                let Ok(e) = list.GetValueAtIndex(i) else { continue };
                let id = get_str(|p| e.Id(p));
                // Built-in parts of the engine (PDF viewer, clipboard helper): not user extensions.
                const COMPONENTS: &[&str] = &["mhjfbmdgcfjbbpaeojofohoefgiehjai", "dgiklkfkllikcanfonkcabmbdfmgleag"];
                if COMPONENTS.contains(&id.as_str()) {
                    continue;
                }
                let name = get_str(|p| e.Name(p));
                let enabled = get_bool(|b| e.IsEnabled(b));
                let path = self.ext_registry.get(&id).cloned();
                let info = path.as_ref().map(|p| ext::read_info(std::path::Path::new(p))).unwrap_or_default();
                let entry = ExtEntry {
                    id: id.clone(),
                    name: if !info.name.is_empty() { info.name } else { name },
                    enabled,
                    popup: info.popup,
                    options: info.options,
                    icon: info.icon,
                    path,
                };
                out.push((e, entry));
            }
        }
        out.sort_by(|a, b| a.1.name.to_lowercase().cmp(&b.1.name.to_lowercase()));
        self.exts = out;
        let payload = json!({"t": "extensions", "extensions": self.ext_list_json(), "installing": self.ext_installing});
        self.pages(&payload);
        self.mark_all();
    }

    fn install_store_ext(&mut self, id: String) {
        let (store, id) = match id.strip_prefix("edge:") {
            Some(rest) => ("edge", rest.to_string()),
            None => ("chrome", id),
        };
        if let Some((_, e)) = self.exts.iter().find(|(_, e)| e.id == id) {
            let msg = format!("{} is already installed", e.name);
            self.toast(&msg);
            return;
        }
        if self.ext_queue.iter().any(|(q, _)| *q == id) {
            self.toast("Already downloading this extension");
            return;
        }
        self.queue_extensions(vec![(id, store)]);
    }

    /// Installs extensions one after another (downloads run in the background).
    fn queue_extensions(&mut self, list: Vec<(String, &'static str)>) {
        for (id, store) in list {
            let have = self.exts.iter().any(|(_, e)| e.id == id) || self.ext_queue.iter().any(|(q, _)| *q == id);
            if !have {
                self.ext_queue.push_back((id, store));
                self.ext_queue_total += 1;
            }
        }
        self.next_ext();
    }

    fn next_ext(&mut self) {
        if self.ext_installing {
            return;
        }
        let Some((id, store)) = self.ext_queue.pop_front() else {
            self.ext_queue_total = 0;
            self.pages(&json!({"t": "extProgress", "left": 0, "total": 0}));
            return;
        };
        self.ext_installing = true;
        let total = self.ext_queue_total;
        let left = self.ext_queue.len() + 1;
        self.pages(&json!({"t": "extProgress", "left": left, "total": total}));
        if total <= 1 {
            self.toast("Downloading extension…");
        }
        ext::spawn_store_install(id, self.browser_version.clone(), store);
    }

    fn add_extension(&mut self, path: PathBuf) {
        let Some(p7) = self.main_profile7() else {
            self.ext_installing = false;
            self.toast("Open a normal (non-private) window to add extensions");
            return;
        };
        self.ext_installing = true;
        let p = path.clone();
        unsafe {
            let r = p7.AddBrowserExtension(
                &HSTRING::from(path.as_os_str()),
                &ProfileAddBrowserExtensionCompletedHandler::create(Box::new(move |hr, e| {
                    let r = match (hr, e) {
                        (Ok(()), Some(e)) => Ok(get_str(|s| e.Id(s))),
                        (Err(err), _) => Err(err.message().to_string()),
                        _ => Err("unknown error".to_string()),
                    };
                    dispatch(Ev::ExtAdded(r, p));
                    Ok(())
                })),
            );
            if let Err(e) = r {
                self.ext_installing = false;
                self.toast(&format!("Could not add extension: {}", e.message()));
            }
        }
    }

    fn open_extension(&mut self, wi: usize, id: String) {
        let Some((_, e)) = self.exts.iter().find(|(_, x)| x.id == id) else { return };
        let e = e.clone();
        if let Some(popup) = &e.popup {
            let url = format!("chrome-extension://{}/{}", e.id, popup);
            self.open_ext_popup(wi, url);
        } else if let Some(o) = &e.options {
            let url = format!("chrome-extension://{}/{}", e.id, o);
            let idx = self.active_ti(wi).map(|i| i + 1);
            self.open_tab(wi, &url, true, idx);
        } else {
            self.open_internal(wi, "settings", "#extensions");
        }
    }

    fn open_ext_popup(&mut self, wi: usize, url: String) {
        self.close_ext_popup(wi);
        let Some(env) = self.env.clone() else { return };
        let owner = self.windows[wi].hwnd;
        let hwnd = win::create_popup(owner, true);
        win::apply_dwm_theme(hwnd, is_dark());
        let id = self.windows[wi].id;
        self.windows[wi].ext_popup = Some(ExtPopup { hwnd, view: None });
        // Same profile as the page it acts on, so the extension instance sees that tab.
        let profile = match self.active_ti(wi).map(|ti| self.windows[wi].tabs[ti].profile.clone()) {
            Some(p) if !p.is_empty() && !self.windows[wi].private => p,
            _ => "main".to_string(),
        };
        let _ = wv::create_controller(&env, hwnd, &profile, false, move |c| dispatch(Ev::ExtPopupCreated(id, c, url)));
    }

    fn on_ext_popup_created(&mut self, win: u64, ctrl: Option<ICoreWebView2Controller>, url: String) {
        let Some(ctrl) = ctrl else { return };
        let Some(wi) = self.wi(win) else {
            unsafe {
                let _ = ctrl.Close();
            }
            return;
        };
        if self.windows[wi].ext_popup.as_ref().map(|p| p.view.is_some()).unwrap_or(true) {
            unsafe {
                let _ = ctrl.Close();
            }
            return;
        }
        let Ok(webview) = (unsafe { ctrl.CoreWebView2() }) else { return };
        hook_downloads(&webview, win, 0);
        if let Ok(c3) = ctrl.cast::<ICoreWebView2Controller3>() {
            unsafe {
                let _ = c3.SetShouldDetectMonitorScaleChanges(false);
                let _ = c3.SetRasterizationScale(win::dpi_scale(self.windows[wi].hwnd));
            }
        }
        unsafe {
            let mut tok = 0i64;
            let _ = webview.add_NavigationCompleted(
                &NavigationCompletedEventHandler::create(Box::new(move |sender, _| {
                    if let Some(s) = sender {
                        let _ = s.ExecuteScript(
                            w!("(()=>{const d=document.documentElement,b=document.body||d;return [Math.max(d.scrollWidth,b.scrollWidth),Math.max(d.scrollHeight,b.scrollHeight)]})()"),
                            &ExecuteScriptCompletedHandler::create(Box::new(move |_, r| {
                                dispatch(Ev::ExtPopupSize(win, r));
                                Ok(())
                            })),
                        );
                    }
                    Ok(())
                })),
                &mut tok,
            );
            let _ = webview.add_WindowCloseRequested(
                &WindowCloseRequestedEventHandler::create(Box::new(move |_, _| {
                    dispatch(Ev::ExtPopupClose(win));
                    Ok(())
                })),
                &mut tok,
            );
            let _ = ctrl.SetBounds(RECT { left: 0, top: 0, right: 10, bottom: 10 });
            let _ = ctrl.SetIsVisible(true);
        }
        // Tell the popup which page it is acting on (see ext::TABS_SHIM), then load it.
        let (hurl, htitle) = self.active_ti(wi).map(|ti| {
            let t = &self.windows[wi].tabs[ti];
            (t.url.clone(), t.title.clone())
        }).unwrap_or_default();
        let script = format!("globalThis.__sbActiveHint={};\n{}", json!({"url": hurl, "title": htitle}), ext::TABS_SHIM);
        let (nav, nav_url) = (webview.clone(), url.clone());
        unsafe {
            let r = webview.AddScriptToExecuteOnDocumentCreated(
                &HSTRING::from(script),
                &AddScriptToExecuteOnDocumentCreatedCompletedHandler::create(Box::new(move |_, _| {
                    wv::navigate(&nav, &nav_url);
                    Ok(())
                })),
            );
            if r.is_err() {
                wv::navigate(&webview, &url);
            }
        }
        if let Some(p) = &mut self.windows[wi].ext_popup {
            p.view = Some(Wv { ctrl, wv: webview });
        }
    }

    fn on_ext_popup_size(&mut self, win: u64, s: String) {
        let Some(wi) = self.wi(win) else { return };
        let dims: Vec<f64> = serde_json::from_str(&s).unwrap_or_else(|_| vec![360.0, 480.0]);
        let scale = win::dpi_scale(self.windows[wi].hwnd);
        let wcss = dims.first().copied().unwrap_or(360.0).clamp(80.0, 800.0);
        let hcss = dims.get(1).copied().unwrap_or(480.0).clamp(40.0, 600.0);
        let (w, h) = ((wcss * scale) as i32, (hcss * scale) as i32);
        let (ax, ay) = self.windows[wi].ext_anchor;
        let Some(p) = &self.windows[wi].ext_popup else { return };
        let Some(view) = &p.view else { return };
        unsafe {
            let _ = SetWindowPos(p.hwnd, Some(HWND_TOP), ax - w, ay, w, h, SWP_SHOWWINDOW);
            let _ = SetForegroundWindow(p.hwnd);
            let _ = view.ctrl.SetBounds(RECT { left: 0, top: 0, right: w, bottom: h });
            let _ = view.ctrl.MoveFocus(COREWEBVIEW2_MOVE_FOCUS_REASON_PROGRAMMATIC);
        }
    }

    fn close_ext_popup(&mut self, wi: usize) {
        if let Some(p) = self.windows[wi].ext_popup.take() {
            if let Some(v) = p.view {
                v.close();
            }
            unsafe {
                let _ = DestroyWindow(p.hwnd);
            }
        }
    }

    // -----------------------------------------------------------------------------------------
    // Background results & second instances
    // -----------------------------------------------------------------------------------------

    fn on_bg(&mut self) {
        while let Ok(msg) = self.bg_rx.try_recv() {
            match msg {
                BgMsg::Engine { engine, updated } => {
                    blocker::set_engine(*engine);
                    self.lists_updated = updated;
                    let p = self.settings_payload();
                    self.pages(&p);
                }
                BgMsg::ListsFailed(e) => {
                    self.lists_error = e;
                    let p = self.settings_payload();
                    self.pages(&p);
                }
                BgMsg::ExtDownloaded(r) => match r {
                    Ok(path) => self.add_extension(path),
                    Err(e) => {
                        self.ext_installing = false;
                        self.toast(&e);
                        self.next_ext();
                    }
                },
                BgMsg::Favicon { host, icon } => {
                    // No icon found: the toolbar still tries the site's /favicon.ico, then a letter.
                    // A picture already stored is never replaced by a mere address, and the
                    // bookmarks are redrawn only when an icon actually changed.
                    let stored = self.favicons.get(&host).map(|d| d.starts_with("data:")).unwrap_or(false);
                    if let Some(i) = icon.filter(|i| i.starts_with("data:") || !stored) {
                        if self.favicons.get(&host) != Some(&i) {
                            self.favicons.insert(host, i);
                            self.favicons_dirty = true;
                            for wi in 0..self.windows.len() {
                                self.send_bar(wi);
                            }
                        }
                    }
                }
                BgMsg::Remote { win, query, list } => {
                    let Some(wi) = self.wi(win) else { continue };
                    if self.windows[wi].suggest_text != query || self.windows[wi].popup.kind != PopupKind::Suggest {
                        continue;
                    }
                    let q = query.trim().to_lowercase();
                    let engine_name = engine(&self.settings.search).name;
                    let mut items = std::mem::take(&mut self.windows[wi].suggest_items);
                    // Keep the first row and local matches, then the engine suggestions.
                    items.retain(|i| !(i["kind"] == "search" && i["remote"] == true));
                    let mut added = 0;
                    for s in list {
                        if s.trim().to_lowercase() == q || added >= 3 {
                            continue;
                        }
                        let url = search_url(&self.settings.search, &s);
                        if items.iter().any(|i| i["url"] == url.as_str()) {
                            continue;
                        }
                        // Insert before the trailing "Search for <query>" row.
                        let pos = items.len().saturating_sub(if items.last().map(|l| l["kind"] == "search").unwrap_or(false) { 1 } else { 0 });
                        items.insert(pos.max(1), json!({"kind":"search","title":s,"sub":format!("{engine_name} suggestion"),"url":url,"remote":true}));
                        added += 1;
                    }
                    self.windows[wi].suggest_items = items;
                    self.push_suggestions(wi, false, None);
                }
                BgMsg::Sources(list) => {
                    for s in list {
                        if !self.sources.iter().any(|o| o.id == s.id) {
                            self.sources.push(s);
                        }
                    }
                    let v = json!({"t": "sources", "sources": self.sources});
                    self.broadcast("searchable://welcome", &v);
                }
                BgMsg::Imported(r) => {
                    let mut nb = 0;
                    for b in r.bookmarks.into_iter().rev() {
                        if !self.bookmarks.contains(&b.url) {
                            self.bookmarks.items.insert(0, b);
                            nb += 1;
                        }
                    }
                    if nb > 0 {
                        self.bookmarks.save();
                    }
                    let nh = self.history.merge(r.history);
                    self.history.save_if_dirty();
                    let ne = r.extensions.len();
                    self.pages(&json!({"t": "imported", "bookmarks": nb, "history": nh, "extensions": ne, "errors": r.errors}));
                    self.queue_extensions(r.extensions);
                    self.mark_all();
                }
            }
        }
    }

    fn on_remote(&mut self, args: Vec<String>) {
        // Graceful shutdown requested by another process (e.g. an updater): saves every window.
        if args.iter().any(|a| a == "--quit") {
            self.quit();
            return;
        }
        // Debug builds only: drive the toolbar from the command line for automated testing.
        if cfg!(debug_assertions) {
            if let Some(j) = args.iter().find_map(|a| a.strip_prefix("--ui=")) {
                if let (Some(wi), Ok(v)) = (self.windows.len().checked_sub(1), serde_json::from_str::<Value>(&j.replace('\'', "\""))) {
                    self.on_ui_msg(wi, v);
                }
                return;
            }
            if let Some(spec) = args.iter().find_map(|a| a.strip_prefix("--cdp=")) {
                // [Session|]Method|params-json|output-file: runs a DevTools call on the active tab
                // (or on an attached session such as an extension service worker).
                let parts: Vec<&str> = spec.split('|').collect();
                let (sess, m, p, out) = if parts.len() >= 4 {
                    (parts[0], parts[1], parts[2], parts[3])
                } else {
                    ("", parts[0], parts.get(1).copied().unwrap_or("{}"), parts.get(2).copied().unwrap_or(""))
                };
                let (sess, m, p, out) = (sess.to_string(), m.to_string(), p.replace('\'', "\""), out.to_string());
                if let Some(v) = self.windows.len().checked_sub(1).and_then(|wi| self.active_view(wi)) {
                    unsafe {
                        let h = CallDevToolsProtocolMethodCompletedHandler::create(Box::new(move |hr, r| {
                            let _ = std::fs::write(&out, format!("{hr:?}\n{r}"));
                            Ok(())
                        }));
                        if sess.is_empty() {
                            let _ = v.wv.CallDevToolsProtocolMethod(&HSTRING::from(m), &HSTRING::from(p), &h);
                        } else if let Ok(w11) = v.wv.cast::<ICoreWebView2_11>() {
                            let _ = w11.CallDevToolsProtocolMethodForSession(&HSTRING::from(sess), &HSTRING::from(m), &HSTRING::from(p), &h);
                        }
                    }
                }
                return;
            }
            if args.iter().any(|a| a == "--enginedownloads") {
                if let Some(v) = self.windows.len().checked_sub(1).and_then(|wi| self.active_view(wi)) {
                    if let Ok(w9) = v.wv.cast::<ICoreWebView2_9>() {
                        unsafe {
                            let _ = w9.OpenDefaultDownloadDialog();
                        }
                    }
                }
                return;
            }
            if let Some(spec) = args.iter().find_map(|a| a.strip_prefix("--pagescript=")) {
                // url|output-file: what the blocker injects into that page.
                if let Some((url, out)) = spec.split_once('|') {
                    let _ = std::fs::write(out, blocker::page_script(url).unwrap_or_default());
                }
                return;
            }
            if let Some(path) = args.iter().find_map(|a| a.strip_prefix("--pdf=")) {
                if let Some(wi) = self.windows.len().checked_sub(1) {
                    self.print_now(wi, &json!({"backgrounds": true}), Some(PathBuf::from(path)));
                }
                return;
            }
            if let Some(n) = args.iter().find_map(|a| a.strip_prefix("--glance=")) {
                self.glance_cmd(n.parse().unwrap_or(0));
                return;
            }
            if let Some(url) = args.iter().find_map(|a| a.strip_prefix("--open=")) {
                // Opens a tab without bringing the window to the front (tests).
                if let Some(wi) = self.windows.iter().rposition(|w| !w.private) {
                    let url = url.to_string();
                    self.open_tab(wi, &url, true, None);
                }
                return;
            }
            if let Some(path) = args.iter().find_map(|a| a.strip_prefix("--extload=")) {
                self.add_extension(PathBuf::from(path));
                return;
            }
            if let Some(j) = args.iter().find_map(|a| a.strip_prefix("--move=")) {
                // {'tab':id,'to':windowId|0}: move a tab to another window, or (0) into a new one.
                if let Ok(v) = serde_json::from_str::<Value>(&j.replace('\'', "\"")) {
                    let (tab, to) = (v["tab"].as_u64().unwrap_or(0), v["to"].as_u64().unwrap_or(0));
                    if let Some((from, _)) = self.find(0, tab) {
                        match self.wi(to) {
                            Some(t) if t != from => self.move_tab(from, tab, t),
                            _ => self.detach_tab(from, tab, POINT { x: 300, y: 200 }),
                        }
                    }
                }
                return;
            }
            if let Some(path) = args.iter().find_map(|a| a.strip_prefix("--dump=")) {
                let wins: Vec<Value> = self
                    .windows
                    .iter()
                    .map(|w| {
                        json!({
                            "id": w.id, "profile": w.profile, "private": w.private, "active": w.active, "hwnd": w.hwnd.0 as isize,
                            "popup": format!("{:?}", w.popup.kind), "popupVisible": w.popup.visible,
                            "fs": w.fs.is_some(), "max": win::is_maximized(w.hwnd),
                            "spare": w.spare.as_ref().map(|t| t.view.is_some()),
                            "prerender": w.prerender.as_ref().map(|t| t.url.clone()),
                            "closed": w.closed.len(),
                            "tabs": w.tabs.iter().map(|t| json!({
                                "id": t.id, "url": t.url, "title": t.title, "loading": t.loading, "view": t.view.is_some(), "profile": t.profile,
                                "suspended": t.suspended, "muted": t.muted, "back": t.back, "fwd": t.fwd, "audible": t.audible, "blocked": t.blocked.get(),
                                "zoom": t.view.as_ref().map(|v| { let mut z = 0.0f64; unsafe { let _ = v.ctrl.ZoomFactor(&mut z); } z }),
                            })).collect::<Vec<_>>(),
                        })
                    })
                    .collect();
                let dump = json!({
                    "windows": wins, "history": self.history.items.len(), "bookmarks": self.bookmarks.items.len(),
                    "settings": self.settings, "profiles": self.profiles, "exts": self.ext_list_json(),
                    "extQueue": self.ext_queue.len(), "extInstalling": self.ext_installing, "dark": is_dark(),
                    "downloads": self.download_json(true),
                    "glance": self.glance.as_ref().map(|g| json!({"url": g.tab.url, "view": g.tab.view.is_some()})),
                    "engineDownloadDialog": self.windows.iter().flat_map(|w| w.tabs.iter()).filter_map(|t| t.view.as_ref())
                        .filter_map(|v| v.wv.cast::<ICoreWebView2_9>().ok())
                        .any(|w9| get_bool(|b| unsafe { w9.IsDefaultDownloadDialogOpen(b) })),
                });
                let _ = std::fs::write(path, serde_json::to_vec_pretty(&dump).unwrap_or_default());
                return;
            }
            if let Some(js) = args.iter().find_map(|a| a.strip_prefix("--uieval=")) {
                if let Some(ui) = self.windows.last().and_then(|w| w.ui.clone()) {
                    unsafe {
                        let _ = ui.wv.ExecuteScript(&HSTRING::from(js), None);
                    }
                }
                return;
            }
            if let Some(js) = args.iter().find_map(|a| a.strip_prefix("--eval=")) {
                if let Some(v) = self.windows.len().checked_sub(1).and_then(|wi| self.active_view(wi)) {
                    unsafe {
                        let _ = v.wv.ExecuteScript(&HSTRING::from(js), None);
                    }
                }
                return;
            }
            if let Some(j) = args.iter().find_map(|a| a.strip_prefix("--popup=")) {
                if let (Some(wi), Ok(v)) = (self.windows.len().checked_sub(1), serde_json::from_str::<Value>(&j.replace('\'', "\""))) {
                    self.on_popup_msg(wi, v);
                }
                return;
            }
        }
        let urls = args_to_urls(&args, &self.settings.search);
        let private = args.iter().any(|a| a == "--private");
        // Links from other apps never go into a private window: with none other open, they get
        // a new normal one.
        let normal = self.windows.iter().rposition(|w| !w.private);
        if private || normal.is_none() {
            let tabs = if urls.is_empty() { vec![NEWTAB_URL.to_string()] } else { urls };
            let n = tabs.len();
            self.new_window(private, "main", tabs.into_iter().map(|u| SessTab { url: u, title: String::new(), ..Default::default() }).collect(), n - 1, None, false);
            return;
        }
        let wi = normal.unwrap_or(0);
        let urls = if urls.is_empty() { vec![NEWTAB_URL.to_string()] } else { urls };
        for u in urls {
            self.open_tab(wi, &u, true, None);
        }
        let hwnd = self.windows[wi].hwnd;
        unsafe {
            if IsIconic(hwnd).as_bool() {
                let _ = ShowWindow(hwnd, SW_RESTORE);
            }
            let _ = SetForegroundWindow(hwnd);
        }
    }
}

/// Searchable's error page for a failed load, as a script that fills the engine's empty error
/// document. None for failures that are not errors (stopped, turned into a download, auth).
fn error_page_script(st: COREWEBVIEW2_WEB_ERROR_STATUS, url: &str) -> Option<String> {
    let html = error_page_html(st, url)?;
    Some(format!(
        "(()=>{{if(!(location.protocol==='chrome-error:'||(location.href==='about:blank'&&!(document.body&&document.body.children.length))))return;document.open();document.write({});document.close();}})()",
        serde_json::to_string(&html).unwrap_or_default()
    ))
}

/// The error page itself (see [`error_page_script`]).
fn error_page_html(st: COREWEBVIEW2_WEB_ERROR_STATUS, url: &str) -> Option<String> {
    if !(url.starts_with("http://") || url.starts_with("https://")) {
        return None;
    }
    let host = host_of(url);
    let host = host.trim_start_matches("www.");
    let cert = matches!(
        st,
        COREWEBVIEW2_WEB_ERROR_STATUS_CERTIFICATE_COMMON_NAME_IS_INCORRECT
            | COREWEBVIEW2_WEB_ERROR_STATUS_CERTIFICATE_EXPIRED
            | COREWEBVIEW2_WEB_ERROR_STATUS_CLIENT_CERTIFICATE_CONTAINS_ERRORS
            | COREWEBVIEW2_WEB_ERROR_STATUS_CERTIFICATE_REVOKED
            | COREWEBVIEW2_WEB_ERROR_STATUS_CERTIFICATE_IS_INVALID
    );
    let (title, text, code) = match st {
        COREWEBVIEW2_WEB_ERROR_STATUS_OPERATION_CANCELED
        | COREWEBVIEW2_WEB_ERROR_STATUS_VALID_AUTHENTICATION_CREDENTIALS_REQUIRED
        | COREWEBVIEW2_WEB_ERROR_STATUS_VALID_PROXY_AUTHENTICATION_REQUIRED => return None,
        COREWEBVIEW2_WEB_ERROR_STATUS_HOST_NAME_NOT_RESOLVED => (
            "This site can\u{2019}t be found".to_string(),
            format!("The address of {host} couldn\u{2019}t be found. Check it for typos, or search for the site instead."),
            "NAME_NOT_RESOLVED",
        ),
        COREWEBVIEW2_WEB_ERROR_STATUS_DISCONNECTED => (
            "You\u{2019}re offline".to_string(),
            "Check your internet connection, then try again.".to_string(),
            "INTERNET_DISCONNECTED",
        ),
        COREWEBVIEW2_WEB_ERROR_STATUS_TIMEOUT => (
            "This site took too long to respond".to_string(),
            format!("{host} didn\u{2019}t answer in time. It may be busy or down."),
            "TIMED_OUT",
        ),
        COREWEBVIEW2_WEB_ERROR_STATUS_REDIRECT_FAILED => (
            "This page isn\u{2019}t working".to_string(),
            format!("{host} redirected you too many times. Clearing this site\u{2019}s cookies may help."),
            "TOO_MANY_REDIRECTS",
        ),
        COREWEBVIEW2_WEB_ERROR_STATUS_CANNOT_CONNECT
        | COREWEBVIEW2_WEB_ERROR_STATUS_SERVER_UNREACHABLE
        | COREWEBVIEW2_WEB_ERROR_STATUS_CONNECTION_ABORTED
        | COREWEBVIEW2_WEB_ERROR_STATUS_CONNECTION_RESET => (
            "Can\u{2019}t reach this site".to_string(),
            format!("{host} isn\u{2019}t responding, or its address may be wrong."),
            "CONNECTION_FAILED",
        ),
        _ if cert => (
            "Your connection isn\u{2019}t private".to_string(),
            format!("The security certificate of {host} isn\u{2019}t valid, so someone could be pretending to be this site to steal your information."),
            "CERT_INVALID",
        ),
        _ => (
            "This page isn\u{2019}t working".to_string(),
            format!("{host} sent an answer Searchable couldn\u{2019}t use."),
            "UNEXPECTED",
        ),
    };
    let data = json!({"title": title, "text": text, "code": code, "host": host, "cert": cert});
    let esc = |s: &str| s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;");
    let buttons = if cert {
        r#"<button id="back" class="p">Go back</button><button id="go">Continue to site (unsafe)</button>"#
    } else {
        r#"<button id="retry" class="p">Try again</button>"#
    };
    let _ = &data;
    Some(format!(
        r#"<!doctype html><meta charset="utf-8"><meta name="color-scheme" content="light dark"><title>{host_e}</title><style>{css}</style><main><div class="ic">{icon}</div><h1>{title_e}</h1><p class="t">{text_e}</p><p class="c">{code}</p><div class="b">{buttons}</div></main><script>
const send=m=>{{try{{chrome.webview.postMessage({{errorPage:m}})}}catch(_){{location.reload()}}}};
const b=id=>document.getElementById(id);if(b('retry'))b('retry').onclick=()=>send('retry');if(b('back'))b('back').onclick=()=>send('back');if(b('go'))b('go').onclick=()=>send('proceed');</script>"#,
        host_e = esc(host),
        title_e = esc(&title),
        text_e = esc(&text),
        icon = if cert { "LOCKICON" } else { "GLOBEICON" },
        css = "html{background:#f6f6f6;color:#1d1d1f}@media (prefers-color-scheme:dark){html{background:#141414;color:#f2f2f2}button{background:#2a2a2a!important;color:#f2f2f2!important}button.p{background:#f2f2f2!important;color:#141414!important}.c,.t{color:#a1a1a6!important}.ic{background:#232323!important}}body{margin:0;font:15px/1.55 \"Segoe UI Variable Text\",\"Segoe UI\",system-ui,sans-serif;min-height:100vh;display:flex;align-items:center;justify-content:center}main{max-width:520px;padding:32px}.ic{width:56px;height:56px;border-radius:18px;background:#e9e9eb;display:flex;align-items:center;justify-content:center;margin-bottom:22px}h1{font-size:26px;font-weight:650;margin:0 0 10px;letter-spacing:-.01em}.t{color:#6e6e73;margin:0 0 6px}.c{color:#8e8e93;font-size:12px;letter-spacing:.04em;margin:0 0 26px}.b{display:flex;gap:10px;flex-wrap:wrap}button{font:inherit;font-size:14px;font-weight:600;height:38px;padding:0 18px;border-radius:999px;border:none;background:#e9e9eb;color:#1d1d1f;cursor:pointer}button.p{background:#1d1d1f;color:#fff}button:active{transform:scale(.97)}",
    )
    .replace("LOCKICON", "<svg width=26 height=26 viewBox=\"0 0 24 24\" fill=none stroke=currentColor stroke-width=1.7 stroke-linecap=round stroke-linejoin=round><rect x=5 y=11 width=14 height=10 rx=2.5></rect><path d=\"M8 11V8a4 4 0 0 1 8 0v3\"></path></svg>")
    .replace("GLOBEICON", "<svg width=26 height=26 viewBox=\"0 0 24 24\" fill=none stroke=currentColor stroke-width=1.7 stroke-linecap=round stroke-linejoin=round><circle cx=12 cy=12 r=9></circle><path d=\"M3 12h18M12 3a14 14 0 0 1 0 18M12 3a14 14 0 0 0 0 18\"></path></svg>"))
}

fn scale_rect(r: RECT, k: f64) -> RECT {
    let (cx, cy) = ((r.left + r.right) as f64 / 2.0, (r.top + r.bottom) as f64 / 2.0);
    let (hw, hh) = ((r.right - r.left) as f64 * k / 2.0, (r.bottom - r.top) as f64 * k / 2.0);
    RECT { left: (cx - hw).round() as i32, top: (cy - hh).round() as i32, right: (cx + hw).round() as i32, bottom: (cy + hh).round() as i32 }
}

fn lerp_rect(a: RECT, b: RECT, t: f64) -> RECT {
    let l = |x: i32, y: i32| (x as f64 + (y - x) as f64 * t).round() as i32;
    RECT { left: l(a.left, b.left), top: l(a.top, b.top), right: l(a.right, b.right), bottom: l(a.bottom, b.bottom) }
}

/// The registrable part of a host ("www.bbc.co.uk" -> "bbc.co.uk"), for same-site checks.
fn site_root(host: &str) -> &str {
    let labels: Vec<&str> = host.split('.').collect();
    let n = labels.len();
    if n < 2 || host.parse::<std::net::IpAddr>().is_ok() {
        return host;
    }
    const SECOND: &[&str] = &["co", "com", "net", "org", "ac", "gov", "edu", "ne", "or", "go"];
    let keep = if n >= 3 && SECOND.contains(&labels[n - 2]) && labels[n - 1].len() == 2 { 3 } else { 2 };
    let skip: usize = labels[..n - keep].iter().map(|l| l.len() + 1).sum();
    &host[skip..]
}

/// A failed download's reason, in words.
fn download_reason(r: COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON) -> &'static str {
    match r {
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_FILE_MALICIOUS
        | COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_FILE_SECURITY_CHECK_FAILED
        | COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_FILE_BLOCKED_BY_POLICY => "Blocked by Windows security",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_FILE_NO_SPACE => "Not enough disk space",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_FILE_ACCESS_DENIED => "No permission to save here",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_FILE_NAME_TOO_LONG => "File name too long",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_FILE_TOO_LARGE => "File too large",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_NETWORK_DISCONNECTED => "No internet connection",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_NETWORK_TIMEOUT => "Network timeout",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_NETWORK_FAILED
        | COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_NETWORK_SERVER_DOWN
        | COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_NETWORK_INVALID_REQUEST => "Network error",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_SERVER_UNAUTHORIZED | COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_SERVER_FORBIDDEN => {
            "The site refused it"
        }
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_USER_SHUTDOWN => "Stopped when Searchable closed",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_DOWNLOAD_PROCESS_CRASHED => "Interrupted",
        COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_NONE => "",
        r if (COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_SERVER_FAILED.0..=COREWEBVIEW2_DOWNLOAD_INTERRUPT_REASON_SERVER_CROSS_ORIGIN_REDIRECT.0).contains(&r.0) => {
            "The site had a problem"
        }
        _ => "Couldn\u{2019}t save the file",
    }
}

/// Link addresses in the status bubble: without "https://", decoded where readable.
fn display_status(s: &str) -> String {
    let t = s.strip_prefix("https://").unwrap_or(s);
    let t = t.strip_prefix("www.").unwrap_or(t);
    let t = t.strip_suffix('/').unwrap_or(t);
    t.chars().take(300).collect()
}

/// The name a site goes by, from its address: "discord.com" -> "Discord", "bbc.co.uk" -> "Bbc".
fn site_from_host(host: &str) -> String {
    let h = host.trim_start_matches("www.");
    if h.is_empty() || h.parse::<std::net::IpAddr>().is_ok() || h.starts_with('[') || !h.contains('.') {
        return h.to_string();
    }
    let labels: Vec<&str> = h.split('.').collect();
    const SECOND: &[&str] = &["co", "com", "net", "org", "ac", "gov", "edu", "ne", "or", "go"];
    let n = labels.len();
    let idx = if n >= 3 && SECOND.contains(&labels[n - 2]) && labels[n - 1].len() == 2 { n - 3 } else { n - 2 };
    let name = labels[idx];
    // Well-known names whose spelling the address does not show.
    const KNOWN: &[(&str, &str)] = &[
        ("youtube", "YouTube"), ("github", "GitHub"), ("gitlab", "GitLab"), ("linkedin", "LinkedIn"), ("tiktok", "TikTok"),
        ("paypal", "PayPal"), ("whatsapp", "WhatsApp"), ("chatgpt", "ChatGPT"), ("openai", "OpenAI"), ("duckduckgo", "DuckDuckGo"),
        ("stackoverflow", "Stack Overflow"), ("imdb", "IMDb"), ("ebay", "eBay"), ("icloud", "iCloud"), ("soundcloud", "SoundCloud"),
        ("deviantart", "DeviantArt"), ("wordpress", "WordPress"), ("dropbox", "Dropbox"), ("netflix", "Netflix"), ("twitch", "Twitch"),
        ("x", "X"), ("chess", "Chess.com"), ("aliexpress", "AliExpress"), ("onedrive", "OneDrive"), ("bilibili", "Bilibili"),
    ];
    if let Some((_, k)) = KNOWN.iter().find(|(d, _)| *d == name) {
        return k.to_string();
    }
    if name.len() <= 3 {
        return name.to_uppercase();
    }
    let mut c = name.chars();
    match c.next() {
        Some(f) => f.to_uppercase().collect::<String>() + c.as_str(),
        None => h.to_string(),
    }
}

fn tab_title(t: &Tab) -> String {
    if !t.title.is_empty() && t.title != t.url && !t.title.starts_with("searchable://") {
        return t.title.clone();
    }
    if t.url == NEWTAB_URL {
        return "New Tab".into();
    }
    if let Some(name) = t.url.strip_prefix(INTERNAL_SCHEME) {
        let n = name.split(['/', '#', '?']).next().unwrap_or("");
        let mut c = n.chars();
        return match c.next() {
            Some(f) => f.to_uppercase().collect::<String>() + c.as_str(),
            None => "Searchable".into(),
        };
    }
    let h = host_of(&t.url);
    if h.is_empty() { t.url.clone() } else { h.trim_start_matches("www.").to_string() }
}

/// COLORREF (0x00BBGGRR) -> 0x00RRGGBB.
fn rgb_from_colorref(c: u32) -> u32 {
    ((c & 0xff) << 16) | (c & 0xff00) | ((c >> 16) & 0xff)
}

/// Downloads go to Searchable's own panel, and the engine's own downloads screen never shows:
/// it is placed far outside the page, and closed the moment the engine opens it anyway (e.g.
/// when its download protection blocks a file), with Searchable's panel shown instead.
fn hook_downloads(webview: &ICoreWebView2, win: u64, tab: u64) {
    unsafe {
        let mut tok = 0i64;
        if let Ok(w4) = webview.cast::<ICoreWebView2_4>() {
            let _ = w4.add_DownloadStarting(
                &DownloadStartingEventHandler::create(Box::new(move |_, args| {
                    if let Some(args) = args {
                        let _ = args.SetHandled(true);
                        if let Ok(op) = args.DownloadOperation() {
                            dispatch(Ev::DownloadStarted(win, tab, op));
                        }
                    }
                    Ok(())
                })),
                &mut tok,
            );
        }
        if let Ok(w9) = webview.cast::<ICoreWebView2_9>() {
            let _ = w9.SetDefaultDownloadDialogCornerAlignment(COREWEBVIEW2_DEFAULT_DOWNLOAD_DIALOG_CORNER_ALIGNMENT_TOP_RIGHT);
            let _ = w9.SetDefaultDownloadDialogMargin(POINT { x: -20000, y: -20000 });
            let _ = w9.add_IsDefaultDownloadDialogOpenChanged(
                &IsDefaultDownloadDialogOpenChangedEventHandler::create(Box::new(move |sender, _| {
                    if let Some(s) = sender.and_then(|s| s.cast::<ICoreWebView2_9>().ok()) {
                        if get_bool(|b| s.IsDefaultDownloadDialogOpen(b)) {
                            let _ = s.CloseDefaultDownloadDialog();
                            dispatch(Ev::EngineDownloads(win, tab));
                        }
                    }
                    Ok(())
                })),
                &mut tok,
            );
        }
    }
}

/// Settings + handlers shared by the toolbar and popup webviews (trusted internal UI).
unsafe fn setup_chrome_webview(
    webview: &ICoreWebView2,
    ctrl: &ICoreWebView2Controller,
    env: &ICoreWebView2Environment,
    win: u64,
    home: &'static str,
    is_toolbar: bool,
) -> windows::core::Result<()> {
    unsafe {
        let s = webview.Settings()?;
        s.SetAreDefaultContextMenusEnabled(false)?;
        s.SetIsZoomControlEnabled(false)?;
        s.SetIsStatusBarEnabled(false)?;
        s.SetAreDevToolsEnabled(cfg!(debug_assertions))?;
        s.SetIsBuiltInErrorPageEnabled(false)?;
        if let Ok(s3) = s.cast::<ICoreWebView2Settings3>() {
            s3.SetAreBrowserAcceleratorKeysEnabled(false)?;
        }
        if let Ok(s4) = s.cast::<ICoreWebView2Settings4>() {
            let _ = s4.SetIsPasswordAutosaveEnabled(false);
            let _ = s4.SetIsGeneralAutofillEnabled(false);
        }
        if let Ok(s5) = s.cast::<ICoreWebView2Settings5>() {
            let _ = s5.SetIsPinchZoomEnabled(false);
        }
        if let Ok(s6) = s.cast::<ICoreWebView2Settings6>() {
            let _ = s6.SetIsSwipeNavigationEnabled(false);
        }
        webview.AddWebResourceRequestedFilter(w!("searchable://*"), COREWEBVIEW2_WEB_RESOURCE_CONTEXT_ALL)?;
        let env2 = env.clone();
        let mut tok = 0i64;
        webview.add_WebResourceRequested(
            &WebResourceRequestedEventHandler::create(Box::new(move |_, args| {
                if let Some(args) = args {
                    let uri = args.Request().map(|r| get_str(|p| r.Uri(p))).unwrap_or_default();
                    if is_internal(&uri) {
                        wv::serve_internal(&env2, &args, &uri, is_dark());
                    }
                }
                Ok(())
            })),
            &mut tok,
        )?;
        // The internal UI never navigates anywhere else.
        webview.add_NavigationStarting(
            &NavigationStartingEventHandler::create(Box::new(move |_, args| {
                if let Some(args) = args {
                    let uri = get_str(|p| args.Uri(p));
                    if !uri.starts_with(home) {
                        args.SetCancel(true)?;
                    }
                }
                Ok(())
            })),
            &mut tok,
        )?;
        webview.add_NewWindowRequested(
            &NewWindowRequestedEventHandler::create(Box::new(|_, args| {
                if let Some(args) = args {
                    args.SetHandled(true)?;
                }
                Ok(())
            })),
            &mut tok,
        )?;
        if is_toolbar {
            ctrl.add_AcceleratorKeyPressed(&accel_handler(win, true), &mut tok)?;
        } else {
            ctrl.add_AcceleratorKeyPressed(
                &AcceleratorKeyPressedEventHandler::create(Box::new(move |_, args| {
                    if let Some(args) = args {
                        let mut vk = 0u32;
                        args.VirtualKey(&mut vk)?;
                        if vk == 0x1B {
                            args.SetHandled(true)?;
                            // Only a fresh press: the key's release (or auto-repeat) must not
                            // also dismiss the box that the press revealed next.
                            let mut kind = COREWEBVIEW2_KEY_EVENT_KIND::default();
                            args.KeyEventKind(&mut kind)?;
                            let mut status = COREWEBVIEW2_PHYSICAL_KEY_STATUS::default();
                            args.PhysicalKeyStatus(&mut status)?;
                            let down = kind == COREWEBVIEW2_KEY_EVENT_KIND_KEY_DOWN || kind == COREWEBVIEW2_KEY_EVENT_KIND_SYSTEM_KEY_DOWN;
                            if down && !status.WasKeyDown.as_bool() {
                                dispatch(Ev::PopupMsg(win, r#"{"c":"hide"}"#.into()));
                            }
                        }
                    }
                    Ok(())
                })),
                &mut tok,
            )?;
        }
    }
    Ok(())
}

/// Settings + handlers for a web page tab.
fn setup_tab_webview(
    webview: &ICoreWebView2,
    ctrl: &ICoreWebView2Controller,
    env: &ICoreWebView2Environment,
    win: u64,
    tab: &Tab,
    settings: &Settings,
    _private: bool,
) -> windows::core::Result<()> {
    let tid = tab.id;
    wv::apply_identity(webview);
    unsafe {
        let s = webview.Settings()?;
        // The link-address bubble is drawn by Searchable (StatusBarTextChanged below).
        s.SetIsStatusBarEnabled(false)?;
        s.SetAreDevToolsEnabled(true)?;
        s.SetIsZoomControlEnabled(true)?;
        s.SetAreDefaultContextMenusEnabled(true)?;
        s.SetIsWebMessageEnabled(true)?;
        if let Ok(s4) = s.cast::<ICoreWebView2Settings4>() {
            let _ = s4.SetIsPasswordAutosaveEnabled(settings.passwords);
            let _ = s4.SetIsGeneralAutofillEnabled(settings.autofill);
        }
        if let Ok(s6) = s.cast::<ICoreWebView2Settings6>() {
            let _ = s6.SetIsSwipeNavigationEnabled(true);
        }
        if let Ok(s8) = s.cast::<ICoreWebView2Settings8>() {
            let _ = s8.SetIsReputationCheckingRequired(settings.smartscreen);
        }
        hook_downloads(webview, win, tid);
        // Internal pages are always served by us; every other request only passes through the app
        // when the ad blocker is on (zero overhead otherwise).
        webview.AddWebResourceRequestedFilter(w!("searchable://*"), COREWEBVIEW2_WEB_RESOURCE_CONTEXT_ALL)?;
        if settings.adblock {
            webview.AddWebResourceRequestedFilter(w!("*"), COREWEBVIEW2_WEB_RESOURCE_CONTEXT_ALL)?;
        }
        // One script, so the hiding step always runs after the two that keep a reference.
        let page_js = format!("{TAB_JS}\n{STORE_JS}\n{HIDE_JS}");
        let _ = webview.AddScriptToExecuteOnDocumentCreated(&HSTRING::from(page_js), None);
        let _ = webview.AddScriptToExecuteOnDocumentCreated(&HSTRING::from(TIP_JS), None);

        let mut tok = 0i64;
        let changed = move || {
            dispatch(Ev::TabChanged(win, tid));
        };

        let top = tab.top_url.clone();
        let blocked = tab.blocked.clone();
        let scripts = tab.scripts.clone();
        webview.add_NavigationStarting(
            &NavigationStartingEventHandler::create(Box::new(move |sender, args| {
                if let Some(args) = args {
                    let uri = get_str(|p| args.Uri(p));
                    *top.borrow_mut() = strip_fragment(&uri);
                    blocked.set(0);
                    // Swap in this page's anti-adblock scriptlets + hiding CSS before it starts.
                    if let Some(s) = sender {
                        for id in scripts.borrow_mut().drain(..) {
                            let _ = s.RemoveScriptToExecuteOnDocumentCreated(&HSTRING::from(id));
                        }
                        if let Some(js) = blocker::page_script(&uri) {
                            let sc = scripts.clone();
                            let _ = s.AddScriptToExecuteOnDocumentCreated(
                                &HSTRING::from(js),
                                &AddScriptToExecuteOnDocumentCreatedCompletedHandler::create(Box::new(move |hr, id| {
                                    if hr.is_ok() {
                                        sc.borrow_mut().push(id);
                                    }
                                    Ok(())
                                })),
                            );
                        }
                    }
                    dispatch(Ev::NavStarting(win, tid, uri));
                }
                Ok(())
            })),
            &mut tok,
        )?;
        // Failed loads show Searchable's own error page (drawn into the engine's empty error
        // document, so history and Reload behave as usual).
        let _ = s.SetIsBuiltInErrorPageEnabled(false);
        let top4 = tab.top_url.clone();
        // Certificate error of this tab's current top-level load (0: none).
        let cert_err: Rc<Cell<i32>> = Rc::new(Cell::new(0));
        let cert_err2 = cert_err.clone();
        webview.add_NavigationCompleted(
            &NavigationCompletedEventHandler::create(Box::new(move |sender, args| {
                let ok = args.as_ref().map(|a| get_bool(|b| a.IsSuccess(b))).unwrap_or(false);
                if !ok {
                    if let (Some(s), Some(a)) = (sender.as_ref(), args.as_ref()) {
                        let mut st = COREWEBVIEW2_WEB_ERROR_STATUS::default();
                        let _ = a.WebErrorStatus(&mut st);
                        let src = wv::source(s);
                        let attempted = top4.borrow().clone();
                        // A load that didn't replace the page (a download, a 204, Stop, mailto:):
                        // requests from the page on screen are judged by its own address again.
                        if !src.is_empty() && strip_fragment(&src) != attempted && (src.starts_with("http") || src.starts_with("about:")) {
                            *top4.borrow_mut() = strip_fragment(&src);
                        }
                        // The server answered (e.g. its own 404 page, or a page that stopped itself):
                        // that is the page to show.
                        let mut http = 0i32;
                        if let Ok(a2) = a.cast::<ICoreWebView2NavigationCompletedEventArgs2>() {
                            let _ = a2.HttpStatusCode(&mut http);
                        }
                        let cert = cert_err2.replace(0);
                        if cert != 0 {
                            // Refused certificate: nothing was loaded, so the page is shown as a
                            // document of its own (the address bar keeps the site's address).
                            if let Some(html) = error_page_html(COREWEBVIEW2_WEB_ERROR_STATUS(cert), &attempted) {
                                let _ = s.NavigateToString(&HSTRING::from(html));
                            }
                        } else if http == 0 && strip_fragment(&src) == strip_fragment(&attempted) {
                            // Only a load that left the engine's (empty) error document in place;
                            // a link that became a download also "fails" but keeps the old page.
                            if let Some(js) = error_page_script(st, &src) {
                                let _ = s.ExecuteScript(&HSTRING::from(js), None);
                            }
                        }
                    }
                }
                dispatch(Ev::NavCompleted(win, tid, ok));
                Ok(())
            })),
            &mut tok,
        )?;
        let top5 = tab.top_url.clone();
        if let Ok(w14) = webview.cast::<ICoreWebView2_14>() {
            // Certificate errors fail (showing the error page) unless the user chose to continue.
            let _ = w14.add_ServerCertificateErrorDetected(
                &ServerCertificateErrorDetectedEventHandler::create(Box::new(move |_, args| {
                    if let Some(a) = args {
                        let uri = get_str(|p| a.RequestUri(p));
                        let host = host_of(&uri);
                        let allowed = CERT_ALLOW.with(|c| c.borrow().contains(&host));
                        // Only the page's own address gets the error page (not its images etc.).
                        if !allowed && strip_fragment(&uri) == *top5.borrow() {
                            let mut st = COREWEBVIEW2_WEB_ERROR_STATUS::default();
                            let _ = a.ErrorStatus(&mut st);
                            let st = if st.0 == 0 { COREWEBVIEW2_WEB_ERROR_STATUS_CERTIFICATE_IS_INVALID } else { st };
                            cert_err.set(st.0);
                        }
                        let _ = a.SetAction(if allowed {
                            COREWEBVIEW2_SERVER_CERTIFICATE_ERROR_ACTION_ALWAYS_ALLOW
                        } else {
                            COREWEBVIEW2_SERVER_CERTIFICATE_ERROR_ACTION_CANCEL
                        });
                    }
                    Ok(())
                })),
                &mut tok,
            );
        }
        let top2 = tab.top_url.clone();
        webview.add_SourceChanged(
            &SourceChangedEventHandler::create(Box::new(move |sender, _| {
                if let Some(s) = sender {
                    *top2.borrow_mut() = strip_fragment(&wv::source(&s));
                }
                changed();
                Ok(())
            })),
            &mut tok,
        )?;
        webview.add_HistoryChanged(&HistoryChangedEventHandler::create(Box::new(move |_, _| { changed(); Ok(()) })), &mut tok)?;
        webview.add_DocumentTitleChanged(&DocumentTitleChangedEventHandler::create(Box::new(move |_, _| { changed(); Ok(()) })), &mut tok)?;
        if let Ok(w15) = webview.cast::<ICoreWebView2_15>() {
            let _ = w15.add_FaviconChanged(&FaviconChangedEventHandler::create(Box::new(move |_, _| { changed(); Ok(()) })), &mut tok);
        }
        if let Ok(w8) = webview.cast::<ICoreWebView2_8>() {
            let _ = w8.add_IsDocumentPlayingAudioChanged(&IsDocumentPlayingAudioChangedEventHandler::create(Box::new(move |_, _| { changed(); Ok(()) })), &mut tok);
            let _ = w8.add_IsMutedChanged(&IsMutedChangedEventHandler::create(Box::new(move |_, _| { changed(); Ok(()) })), &mut tok);
        }
        webview.add_ContainsFullScreenElementChanged(
            &ContainsFullScreenElementChangedEventHandler::create(Box::new(move |_, _| {
                dispatch(Ev::Fullscreen(win, tid));
                Ok(())
            })),
            &mut tok,
        )?;
        webview.add_NewWindowRequested(
            &NewWindowRequestedEventHandler::create(Box::new(move |_, args| {
                if let Some(args) = args {
                    let uri = get_str(|p| args.Uri(p));
                    let deferral = args.GetDeferral()?;
                    dispatch(Ev::NewWindow(win, tid, args, deferral, uri));
                }
                Ok(())
            })),
            &mut tok,
        )?;
        webview.add_WindowCloseRequested(
            &WindowCloseRequestedEventHandler::create(Box::new(move |_, _| {
                dispatch(Ev::CloseRequested(tid));
                Ok(())
            })),
            &mut tok,
        )?;
        webview.add_ProcessFailed(
            &ProcessFailedEventHandler::create(Box::new(move |_, args| {
                if let Some(args) = args {
                    let mut kind = COREWEBVIEW2_PROCESS_FAILED_KIND::default();
                    args.ProcessFailedKind(&mut kind)?;
                    dispatch(Ev::ProcessFailed(win, tid, kind.0));
                }
                Ok(())
            })),
            &mut tok,
        )?;
        webview.add_WebMessageReceived(
            &WebMessageReceivedEventHandler::create(Box::new(move |_, args| {
                if let Some(args) = args {
                    let json = get_str(|p| args.WebMessageAsJson(p));
                    let source = get_str(|p| args.Source(p));
                    dispatch(Ev::TabMsg(win, tid, json, source));
                }
                Ok(())
            })),
            &mut tok,
        )?;
        let env2 = env.clone();
        let top3 = tab.top_url.clone();
        let blocked2 = tab.blocked.clone();
        webview.add_WebResourceRequested(
            &WebResourceRequestedEventHandler::create(Box::new(move |_, args| {
                let Some(args) = args else { return Ok(()) };
                let req = args.Request()?;
                let uri = get_str(|p| req.Uri(p));
                if is_internal(&uri) {
                    wv::serve_internal(&env2, &args, &uri, is_dark());
                    return Ok(());
                }
                let mut ctx = COREWEBVIEW2_WEB_RESOURCE_CONTEXT::default();
                args.ResourceContext(&mut ctx)?;
                let top_url = top3.borrow().clone();
                if ctx == COREWEBVIEW2_WEB_RESOURCE_CONTEXT_DOCUMENT && strip_fragment(&uri) == top_url {
                    return Ok(());
                }
                let origin = {
                    let h = host_of(&top_url);
                    let scheme = if top_url.starts_with("https:") { "https" } else { "http" };
                    format!("{scheme}://{h}")
                };
                let verdict = blocker::check(&uri, &top_url, rtype(ctx));
                if cfg!(debug_assertions) && !matches!(verdict, blocker::Verdict::Allow) {
                    log(&format!("blocked {} (on {top_url})", uri.chars().take(200).collect::<String>()));
                }
                match verdict {
                    blocker::Verdict::Allow => {}
                    blocker::Verdict::Redirect(body, mime) => {
                        wv::respond(&env2, &args, 200, &mime, &body, &origin);
                        blocked2.set(blocked2.get() + 1);
                    }
                    blocker::Verdict::Block => {
                        // A quiet, successful empty answer: pages that test whether their ads
                        // failed to load see nothing unusual.
                        const GIF: &[u8] = b"GIF89a\x01\x00\x01\x00\x80\x00\x00\x00\x00\x00\xff\xff\xff\x21\xf9\x04\x01\x00\x00\x00\x00\x2c\x00\x00\x00\x00\x01\x00\x01\x00\x00\x02\x01\x44\x00\x3b";
                        match ctx {
                            COREWEBVIEW2_WEB_RESOURCE_CONTEXT_WEBSOCKET => wv::block_response(&env2, &args),
                            COREWEBVIEW2_WEB_RESOURCE_CONTEXT_SCRIPT => wv::respond(&env2, &args, 200, "application/javascript", b"", &origin),
                            COREWEBVIEW2_WEB_RESOURCE_CONTEXT_STYLESHEET => wv::respond(&env2, &args, 200, "text/css", b"", &origin),
                            COREWEBVIEW2_WEB_RESOURCE_CONTEXT_IMAGE => wv::respond(&env2, &args, 200, "image/gif", GIF, &origin),
                            COREWEBVIEW2_WEB_RESOURCE_CONTEXT_DOCUMENT => wv::respond(
                                &env2,
                                &args,
                                200,
                                "text/html",
                                b"<!DOCTYPE html><html><head></head><body></body></html>",
                                &origin,
                            ),
                            COREWEBVIEW2_WEB_RESOURCE_CONTEXT_PING | COREWEBVIEW2_WEB_RESOURCE_CONTEXT_CSP_VIOLATION_REPORT => {
                                wv::respond(&env2, &args, 204, "text/plain", b"", &origin)
                            }
                            _ => wv::respond(&env2, &args, 200, "text/plain", b"", &origin),
                        }
                        blocked2.set(blocked2.get() + 1);
                    }
                }
                Ok(())
            })),
            &mut tok,
        )?;
        // Page dialogs (alert/confirm/prompt/leave-site), permission, sign-in and open-app
        // prompts are Searchable boxes.
        let _ = s.SetAreDefaultScriptDialogsEnabled(false);
        let _ = webview.add_ScriptDialogOpening(
            &ScriptDialogOpeningEventHandler::create(Box::new(move |_, args| {
                if let Some(args) = args {
                    let d = args.GetDeferral()?;
                    dispatch(Ev::ScriptDialog(tid, args, d));
                }
                Ok(())
            })),
            &mut tok,
        );
        let _ = webview.add_PermissionRequested(
            &PermissionRequestedEventHandler::create(Box::new(move |_, args| {
                if let Some(args) = args {
                    let mut k = COREWEBVIEW2_PERMISSION_KIND::default();
                    let _ = args.PermissionKind(&mut k);
                    if k == COREWEBVIEW2_PERMISSION_KIND_AUTOPLAY {
                        // Autoplay follows the engine's own media rules without a prompt.
                        return Ok(());
                    }
                    if let Ok(a2) = args.cast::<ICoreWebView2PermissionRequestedEventArgs2>() {
                        let _ = a2.SetHandled(true);
                    }
                    let d = args.GetDeferral()?;
                    dispatch(Ev::Permission(tid, args, d));
                }
                Ok(())
            })),
            &mut tok,
        );
        if let Ok(w10) = webview.cast::<ICoreWebView2_10>() {
            let _ = w10.add_BasicAuthenticationRequested(
                &BasicAuthenticationRequestedEventHandler::create(Box::new(move |_, args| {
                    if let Some(args) = args {
                        let d = args.GetDeferral()?;
                        dispatch(Ev::BasicAuth(tid, args, d));
                    }
                    Ok(())
                })),
                &mut tok,
            );
        }
        if let Ok(w18) = webview.cast::<ICoreWebView2_18>() {
            let _ = w18.add_LaunchingExternalUriScheme(
                &LaunchingExternalUriSchemeEventHandler::create(Box::new(move |_, args| {
                    if let Some(args) = args {
                        let d = args.GetDeferral()?;
                        dispatch(Ev::ExternalUri(tid, args, d));
                    }
                    Ok(())
                })),
                &mut tok,
            );
        }
        if let Ok(w11) = webview.cast::<ICoreWebView2_11>() {
            // Right-click menus use the engine's items in Searchable's own menu.
            let _ = w11.add_ContextMenuRequested(
                &ContextMenuRequestedEventHandler::create(Box::new(move |_, args| {
                    if let Some(args) = args {
                        let deferral = args.GetDeferral()?;
                        let _ = args.SetHandled(true);
                        dispatch(Ev::ContextMenu(win, tid, args, deferral));
                    }
                    Ok(())
                })),
                &mut tok,
            );
        }
        if let Ok(w12) = webview.cast::<ICoreWebView2_12>() {
            let _ = w12.add_StatusBarTextChanged(
                &StatusBarTextChangedEventHandler::create(Box::new(move |sender, _| {
                    if let Some(s) = sender.and_then(|s| s.cast::<ICoreWebView2_12>().ok()) {
                        let text = get_str(|p| s.StatusBarText(p));
                        dispatch(Ev::StatusText(tid, text));
                    }
                    Ok(())
                })),
                &mut tok,
            );
        }
        ctrl.add_AcceleratorKeyPressed(&accel_handler(tid, false), &mut tok)?;
        ctrl.add_GotFocus(
            &FocusChangedEventHandler::create(Box::new(move |_, _| {
                dispatch(Ev::TabFocus(tid));
                Ok(())
            })),
            &mut tok,
        )?;
        let _ = BOOL::default();
    }
    Ok(())
}

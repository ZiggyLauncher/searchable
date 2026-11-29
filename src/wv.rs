//! Thin helpers over the WebView2 COM API.

use std::path::Path;

use webview2_com::Microsoft::Web::WebView2::Win32::*;
use webview2_com::{
    CallDevToolsProtocolMethodCompletedHandler, CoreWebView2CustomSchemeRegistration, CoreWebView2EnvironmentOptions,
    CreateCoreWebView2ControllerCompletedHandler, CreateCoreWebView2EnvironmentCompletedHandler,
    DevToolsProtocolEventReceivedEventHandler,
};
use windows::Win32::Foundation::HWND;
use windows::Win32::System::Com::IStream;
use windows::Win32::UI::Shell::SHCreateMemStream;
use windows::core::{HSTRING, Interface, PCWSTR, w};

use crate::util::{get_bool, get_str};

pub fn stream(bytes: &[u8]) -> Option<IStream> {
    unsafe { SHCreateMemStream(Some(bytes)) }
}

/// Starts creating the shared browser environment (one browser process for all windows).
pub fn create_environment(
    user_data: &Path,
    done: impl FnOnce(Option<ICoreWebView2Environment>) + 'static,
) -> windows::core::Result<()> {
    let options = CoreWebView2EnvironmentOptions::default();
    unsafe {
        options.set_are_browser_extensions_enabled(true);
        options.set_scroll_bar_style(COREWEBVIEW2_SCROLLBAR_STYLE_FLUENT_OVERLAY);
        options.set_enable_tracking_prevention(true);
        // Same-site pages share one renderer process (sites stay isolated from each other).
        options.set_additional_browser_arguments("--process-per-site".to_string());
        let scheme = CoreWebView2CustomSchemeRegistration::new("searchable".to_string());
        scheme.set_treat_as_secure(true);
        scheme.set_has_authority_component(true);
        scheme.set_allowed_origins(vec!["searchable://*".to_string()]);
        let scheme: ICoreWebView2CustomSchemeRegistration = scheme.into();
        options.set_scheme_registrations(vec![Some(scheme)]);
    }
    let options: ICoreWebView2EnvironmentOptions = options.into();
    let folder = HSTRING::from(user_data.as_os_str());
    let handler = CreateCoreWebView2EnvironmentCompletedHandler::create(Box::new(move |hr, env| {
        done(if hr.is_ok() { env } else { None });
        Ok(())
    }));
    unsafe { CreateCoreWebView2EnvironmentWithOptions(PCWSTR::null(), &folder, &options, &handler) }
}

/// Creates a webview controller hosted in `hwnd`, in the given profile.
pub fn create_controller(
    env: &ICoreWebView2Environment,
    hwnd: HWND,
    profile: &str,
    private: bool,
    done: impl FnOnce(Option<ICoreWebView2Controller>) + 'static,
) -> windows::core::Result<()> {
    let handler = CreateCoreWebView2ControllerCompletedHandler::create(Box::new(move |hr, ctrl| {
        done(if hr.is_ok() { ctrl } else { None });
        Ok(())
    }));
    unsafe {
        let env10: ICoreWebView2Environment10 = env.cast()?;
        let opts = env10.CreateCoreWebView2ControllerOptions()?;
        let name = if private { "private" } else if profile.is_empty() { "main" } else { profile };
        opts.SetProfileName(&HSTRING::from(name))?;
        opts.SetIsInPrivateModeEnabled(private)?;
        env10.CreateCoreWebView2ControllerWithOptions(hwnd, &opts, &handler)
    }
}

thread_local! {
    static UA_OVERRIDE: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Windows "platform version" as browsers report it (UA client hints).
fn platform_version() -> &'static str {
    use windows::Win32::System::Registry::{HKEY_LOCAL_MACHINE, RRF_RT_REG_SZ, RegGetValueW};
    let mut buf = [0u16; 32];
    let mut size = (buf.len() * 2) as u32;
    let ok = unsafe {
        RegGetValueW(
            HKEY_LOCAL_MACHINE,
            w!("SOFTWARE\\Microsoft\\Windows NT\\CurrentVersion"),
            w!("CurrentBuild"),
            RRF_RT_REG_SZ,
            None,
            Some(buf.as_mut_ptr() as *mut _),
            Some(&mut size),
        )
        .is_ok()
    };
    let build: u32 = if ok {
        String::from_utf16_lossy(&buf[..(size as usize / 2).saturating_sub(1)]).trim().parse().unwrap_or(0)
    } else {
        0
    };
    match build {
        b if b >= 26100 => "19.0.0",
        b if b >= 22621 => "15.0.0",
        b if b >= 22000 => "14.0.0",
        _ => "10.0.0",
    }
}

/// Major version of an engine version string ("158.0.4370.45" -> 158).
pub fn major_version(version: &str) -> u32 {
    version.split(['.', ' ']).next().and_then(|m| m.parse().ok()).unwrap_or(0)
}

/// The user agent sent to websites: Chrome's (reduced) user agent, without the "Edg/" token.
pub fn user_agent(major: u32) -> String {
    format!("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/{major}.0.0.0 Safari/537.36")
}

/// The client-hint brand list of a Chromium browser called `brand` on `version`, built exactly
/// like Chromium builds its own (components/embedder_support/user_agent_utils.cc): a GREASE
/// brand, "Chromium" and the browser's brand, in an order seeded by the major version. Sites
/// that check these lists against real browsers then find nothing unusual.
fn brand_list(seed: u32, brand: &str, version: &str, full: bool) -> Vec<(String, String)> {
    const CHARS: [&str; 11] = [" ", "(", ":", "-", ".", "/", ")", ";", "=", "?", "_"];
    const VERSIONS: [&str; 3] = ["8", "99", "24"];
    const ORDERS: [[usize; 3]; 6] = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let s = seed as usize;
    let grease = format!("Not{}A{}Brand", CHARS[s % CHARS.len()], CHARS[(s + 1) % CHARS.len()]);
    let gv = VERSIONS[s % VERSIONS.len()];
    let gv = if full { format!("{gv}.0.0.0") } else { gv.to_string() };
    let list = [(grease, gv), ("Chromium".to_string(), version.to_string()), (brand.to_string(), version.to_string())];
    let order = ORDERS[s % ORDERS.len()];
    let mut out = vec![(String::new(), String::new()); 3];
    for (i, bv) in list.into_iter().enumerate() {
        out[order[i]] = bv;
    }
    out
}

/// Whether `v` is a full Chromium version ("158.0.8127.89") of the given major version.
pub fn is_chromium_version(v: &str, major: u32) -> bool {
    let parts: Vec<&str> = v.split('.').collect();
    parts.len() == 4 && parts.iter().all(|p| !p.is_empty() && p.len() <= 6 && p.bytes().all(|b| b.is_ascii_digit())) && major_version(v) == major
}

/// The DevTools parameters of the identity (Emulation.setUserAgentOverride).
fn identity_params(major: u32, chromium: &str, platform_version: &str) -> String {
    let to_json = |l: Vec<(String, String)>| l.into_iter().map(|(b, v)| serde_json::json!({"brand": b, "version": v})).collect::<Vec<_>>();
    serde_json::json!({
        "userAgent": user_agent(major),
        "userAgentMetadata": {
            "brands": to_json(brand_list(major, "Searchable", &major.to_string(), false)),
            "fullVersionList": to_json(brand_list(major, "Searchable", chromium, true)),
            "fullVersion": chromium,
            "platform": "Windows",
            "platformVersion": platform_version,
            "architecture": "x86",
            "model": "",
            "mobile": false,
            "bitness": "64",
            "wow64": false
        }
    })
    .to_string()
}

/// Prepares the identity sent to websites: a plain Chromium user agent with Searchable's own
/// brand in the client hints - no "Edg/" token and no Microsoft Edge / WebView2 brands (the
/// WebView2 brand also makes Google refuse sign-in). `chromium` is the real Chromium version
/// under the engine (see `read_chromium_version`); until it is known the engine's own version
/// number stands in.
pub fn init_identity(browser_version: &str, chromium: &str) {
    let engine = browser_version.split_whitespace().next().unwrap_or("");
    let major = major_version(engine);
    if major == 0 {
        return;
    }
    let full = if is_chromium_version(chromium, major) { chromium } else { engine };
    UA_OVERRIDE.with(|u| *u.borrow_mut() = Some(identity_params(major, full, platform_version())));
}

/// Whether websites get Searchable's identity (debug builds can turn it off).
pub fn identity_active() -> bool {
    UA_OVERRIDE.with(|u| u.borrow().is_some())
}

/// Auto-attach to the page's frames that run in their own process (cross-site frames, such as
/// Cloudflare's check box) and to its prerendered pages. Each one starts paused until it has
/// been given the identity; workers are left alone (they take their frame's identity).
const AUTO_ATTACH: &str =
    r#"{"autoAttach":true,"waitForDebuggerOnStart":true,"flatten":true,"filter":[{"type":"iframe"},{"type":"page"},{"exclude":true}]}"#;

/// Runs a DevTools method on the page (`session` empty) or on one of its attached targets.
fn devtools(webview: &ICoreWebView2, session: &str, method: &str, params: &str) {
    unsafe {
        if session.is_empty() {
            let _ = webview.CallDevToolsProtocolMethod(
                &HSTRING::from(method),
                &HSTRING::from(params),
                None::<&ICoreWebView2CallDevToolsProtocolMethodCompletedHandler>,
            );
        } else if let Ok(w11) = webview.cast::<ICoreWebView2_11>() {
            let _ = w11.CallDevToolsProtocolMethodForSession(
                &HSTRING::from(session),
                &HSTRING::from(method),
                &HSTRING::from(params),
                None::<&ICoreWebView2CallDevToolsProtocolMethodCompletedHandler>,
            );
        }
    }
}

/// Applies the identity to a page webview (before its first navigation): to the page itself and
/// to every frame of it that runs in a separate process, so all frames, their workers and their
/// requests tell websites the same thing (bot checks such as Cloudflare's compare them).
pub fn apply_identity(webview: &ICoreWebView2) {
    let Some(params) = UA_OVERRIDE.with(|u| u.borrow().clone()) else { return };
    // The identity reaches the page asynchronously: a web address the page is sent to before it
    // is in place is held and loaded right after (else that page's first scripts would still
    // see the engine's own identity).
    let ready = std::rc::Rc::new(std::cell::Cell::new(false));
    let held: std::rc::Rc<std::cell::RefCell<Option<String>>> = Default::default();
    unsafe {
        let (r, h) = (ready.clone(), held.clone());
        let mut tok = 0i64;
        let _ = webview.add_NavigationStarting(
            &webview2_com::NavigationStartingEventHandler::create(Box::new(move |_, args| {
                if let (false, Some(args)) = (r.get(), args) {
                    let uri = get_str(|p| args.Uri(p));
                    if uri.starts_with("http://") || uri.starts_with("https://") {
                        let _ = args.SetCancel(true);
                        *h.borrow_mut() = Some(uri);
                    }
                }
                Ok(())
            })),
            &mut tok,
        );
    }
    unsafe {
        if let Ok(receiver) = webview.GetDevToolsProtocolEventReceiver(w!("Target.attachedToTarget")) {
            let mut tok = 0i64;
            let _ = receiver.add_DevToolsProtocolEventReceived(
                &DevToolsProtocolEventReceivedEventHandler::create(Box::new(|sender, args| {
                    if let (Some(webview), Some(args)) = (sender, args) {
                        let json = get_str(|p| args.ParameterObjectAsJson(p));
                        on_target_attached(&webview, &json);
                    }
                    Ok(())
                })),
                &mut tok,
            );
        }
    }
    // Auto-attach first (handled at once by the engine); the identity's answer comes back once
    // the page's renderer has it, and then any held address is loaded.
    devtools(webview, "", "Target.setAutoAttach", AUTO_ATTACH);
    let page = webview.clone();
    let done = CallDevToolsProtocolMethodCompletedHandler::create(Box::new(move |_, _| {
        ready.set(true);
        if let Some(uri) = held.borrow_mut().take() {
            navigate(&page, &uri);
        }
        Ok(())
    }));
    unsafe {
        let _ = webview.CallDevToolsProtocolMethod(w!("Emulation.setUserAgentOverride"), &HSTRING::from(params), &done);
    }
}

/// A frame (or prerendered page) was attached, usually paused before its first script: give it
/// the identity, attach to its own sub-frames the same way, and let it run. It is always
/// resumed, whatever else fails, so a frame can never stay stuck.
fn on_target_attached(webview: &ICoreWebView2, json: &str) {
    let v: serde_json::Value = serde_json::from_str(json).unwrap_or_default();
    let Some(session) = v["sessionId"].as_str().filter(|s| !s.is_empty()) else { return };
    let info = &v["targetInfo"];
    let frame = match info["type"].as_str() {
        Some("iframe") => true,
        Some("page") => info["subtype"].as_str() == Some("prerender"),
        _ => false,
    };
    if frame {
        if let Some(params) = UA_OVERRIDE.with(|u| u.borrow().clone()) {
            devtools(webview, session, "Emulation.setUserAgentOverride", &params);
        }
        devtools(webview, session, "Target.setAutoAttach", AUTO_ATTACH);
    }
    devtools(webview, session, "Runtime.runIfWaitingForDebugger", "{}");
}

/// Re-sends the (updated) identity to a page that already has one; its frames that start from
/// now on get the new one when they are attached.
pub fn refresh_identity(webview: &ICoreWebView2) {
    if let Some(params) = UA_OVERRIDE.with(|u| u.borrow().clone()) {
        devtools(webview, "", "Emulation.setUserAgentOverride", &params);
    }
}

/// Reads the real Chromium version under the engine (WebView2 itself only reports its own
/// build number) from a page that keeps the engine's own identity, such as Searchable's
/// toolbar. `done` gets "" when it can't be read.
pub fn read_chromium_version(webview: &ICoreWebView2, done: impl FnOnce(String) + 'static) {
    let params = r#"{"expression":"navigator.userAgentData.getHighEntropyValues(['fullVersionList']).then(v=>((v.fullVersionList||[]).find(b=>b.brand==='Chromium')||{}).version||'')","awaitPromise":true,"returnByValue":true}"#;
    let handler = CallDevToolsProtocolMethodCompletedHandler::create(Box::new(move |hr, result| {
        let v: serde_json::Value = serde_json::from_str(&result).unwrap_or_default();
        let version = if hr.is_ok() { v["result"]["value"].as_str().unwrap_or("").to_string() } else { String::new() };
        done(version);
        Ok(())
    }));
    unsafe {
        let _ = webview.CallDevToolsProtocolMethod(w!("Runtime.evaluate"), &HSTRING::from(params), &handler);
    }
}

#[cfg(test)]
mod identity_tests {
    use super::*;

    fn names(l: &[(String, String)]) -> Vec<String> {
        l.iter().map(|(b, v)| format!("{b}/{v}")).collect()
    }

    #[test]
    fn brand_lists_match_chromium() {
        // Real Chrome headers of those versions.
        assert_eq!(names(&brand_list(120, "Google Chrome", "120", false)), ["Not_A Brand/8", "Chromium/120", "Google Chrome/120"]);
        assert_eq!(names(&brand_list(124, "Google Chrome", "124", false)), ["Chromium/124", "Google Chrome/124", "Not-A.Brand/99"]);
        assert_eq!(names(&brand_list(131, "Google Chrome", "131", false)), ["Google Chrome/131", "Chromium/131", "Not_A Brand/24"]);
        // The engine's own GREASE for 158 is "Not.A/Brand" 24.
        assert_eq!(names(&brand_list(158, "Searchable", "158", false)), ["Chromium/158", "Not.A/Brand/24", "Searchable/158"]);
        assert_eq!(
            names(&brand_list(158, "Searchable", "158.0.8127.89", true)),
            ["Chromium/158.0.8127.89", "Not.A/Brand/24.0.0.0", "Searchable/158.0.8127.89"]
        );
    }

    #[test]
    fn identity_is_plain_chromium() {
        let p: serde_json::Value = serde_json::from_str(&identity_params(158, "158.0.8127.89", "19.0.0")).unwrap();
        let ua = p["userAgent"].as_str().unwrap();
        assert!(ua.ends_with("Chrome/158.0.0.0 Safari/537.36") && !ua.contains("Edg"));
        let s = p.to_string();
        assert!(!s.contains("Edge") && !s.contains("WebView2"));
        assert_eq!(p["userAgentMetadata"]["fullVersion"], "158.0.8127.89");
    }

    #[test]
    fn chromium_versions() {
        assert!(is_chromium_version("158.0.8127.89", 158));
        assert!(!is_chromium_version("157.0.8127.89", 158));
        assert!(!is_chromium_version("158.0.8127", 158));
        assert!(!is_chromium_version("158.0.x.89", 158));
        assert!(!is_chromium_version("", 158));
        assert_eq!(major_version("158.0.4370.45 beta"), 158);
    }
}

pub fn source(wv: &ICoreWebView2) -> String {
    get_str(|p| unsafe { wv.Source(p) })
}

pub fn title(wv: &ICoreWebView2) -> String {
    get_str(|p| unsafe { wv.DocumentTitle(p) })
}

pub fn post_json(wv: &ICoreWebView2, json: &str) {
    unsafe {
        let _ = wv.PostWebMessageAsJson(&HSTRING::from(json));
    }
}

pub fn navigate(wv: &ICoreWebView2, url: &str) {
    unsafe {
        let _ = wv.Navigate(&HSTRING::from(url));
    }
}

pub fn color(argb: u32) -> COREWEBVIEW2_COLOR {
    COREWEBVIEW2_COLOR {
        A: (argb >> 24) as u8,
        R: (argb >> 16) as u8,
        G: (argb >> 8) as u8,
        B: argb as u8,
    }
}

/// Serves a `searchable://` request from memory.
pub fn serve_internal(
    env: &ICoreWebView2Environment,
    args: &ICoreWebView2WebResourceRequestedEventArgs,
    uri: &str,
    dark: bool,
) {
    let Some((body, mime)) = crate::assets::serve(uri, dark) else { return };
    let headers = format!("Content-Type: {mime}\r\nCache-Control: no-store");
    unsafe {
        let s = stream(&body);
        if let Ok(resp) = env.CreateWebResourceResponse(s.as_ref(), 200, w!("OK"), &HSTRING::from(headers)) {
            let _ = args.SetResponse(&resp);
        }
    }
}

/// Answers a request with a synthetic response (used for stealthy ad blocking).
pub fn respond(
    env: &ICoreWebView2Environment,
    args: &ICoreWebView2WebResourceRequestedEventArgs,
    status: i32,
    mime: &str,
    body: &[u8],
    allow_origin: &str,
) {
    // CORS: the request's own Origin (frames and ports differ from the top page's).
    let origin = unsafe {
        args.Request()
            .and_then(|r| r.Headers())
            .ok()
            .filter(|h| get_bool(|b| h.Contains(w!("Origin"), b)))
            .map(|h| get_str(|p| h.GetHeader(w!("Origin"), p)))
            .filter(|s| !s.is_empty() && s != "null")
    };
    let allow = origin.as_deref().unwrap_or(allow_origin);
    let mut headers = format!("Content-Type: {mime}\r\nCache-Control: no-cache");
    if !allow.is_empty() {
        headers.push_str(&format!("\r\nAccess-Control-Allow-Origin: {allow}\r\nAccess-Control-Allow-Credentials: true"));
    }
    unsafe {
        let s = stream(body);
        let reason = if status == 200 { w!("OK") } else { w!("No Content") };
        if let Ok(resp) = env.CreateWebResourceResponse(s.as_ref(), status, reason, &HSTRING::from(headers)) {
            let _ = args.SetResponse(&resp);
        }
    }
}

pub fn block_response(env: &ICoreWebView2Environment, args: &ICoreWebView2WebResourceRequestedEventArgs) {
    unsafe {
        let s = stream(&[]);
        if let Ok(resp) = env.CreateWebResourceResponse(s.as_ref(), 403, w!("Blocked"), w!("")) {
            let _ = args.SetResponse(&resp);
        }
    }
}

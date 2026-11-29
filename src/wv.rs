//! Thin helpers over the WebView2 COM API.

use std::path::Path;

use webview2_com::Microsoft::Web::WebView2::Win32::*;
use webview2_com::{
    CoreWebView2CustomSchemeRegistration, CoreWebView2EnvironmentOptions,
    CreateCoreWebView2ControllerCompletedHandler, CreateCoreWebView2EnvironmentCompletedHandler,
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

/// Prepares the identity sent to websites: a plain Chromium user agent with Searchable's own
/// brand in the client hints - no "Edg/" token and no Microsoft Edge / WebView2 brands (the
/// WebView2 brand also makes Google refuse sign-in).
pub fn init_identity(browser_version: &str) {
    let full = browser_version.split_whitespace().next().unwrap_or("158.0.0.0").to_string();
    let major = full.split('.').next().unwrap_or("158").to_string();
    let ua = format!("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/{major}.0.0.0 Safari/537.36");
    let ver = env!("CARGO_PKG_VERSION");
    let params = serde_json::json!({
        "userAgent": ua,
        "userAgentMetadata": {
            "brands": [
                {"brand": "Chromium", "version": major},
                {"brand": "Searchable", "version": ver.split('.').next().unwrap_or("1")},
                {"brand": "Not.A/Brand", "version": "99"}
            ],
            "fullVersionList": [
                {"brand": "Chromium", "version": full},
                {"brand": "Searchable", "version": ver},
                {"brand": "Not.A/Brand", "version": "99.0.0.0"}
            ],
            "fullVersion": full,
            "platform": "Windows",
            "platformVersion": platform_version(),
            "architecture": "x86",
            "model": "",
            "mobile": false,
            "bitness": "64",
            "wow64": false
        }
    });
    UA_OVERRIDE.with(|u| *u.borrow_mut() = Some(params.to_string()));
}

/// Applies the identity to a page webview (before its first navigation).
pub fn apply_identity(webview: &ICoreWebView2) {
    UA_OVERRIDE.with(|u| {
        if let Some(p) = u.borrow().as_ref() {
            unsafe {
                let _ = webview.CallDevToolsProtocolMethod(
                    w!("Emulation.setUserAgentOverride"),
                    &HSTRING::from(p.as_str()),
                    None::<&ICoreWebView2CallDevToolsProtocolMethodCompletedHandler>,
                );
            }
        }
    });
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

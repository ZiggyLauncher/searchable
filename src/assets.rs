//! Built-in pages served from memory on the `searchable://` scheme (no files on disk, no network).

use std::borrow::Cow;

const COMMON_CSS: &str = include_str!("../ui/common.css");
const COMMON_JS: &str = include_str!("../ui/common.js");
const CHROME: &str = include_str!("../ui/chrome.html");
const POPUP: &str = include_str!("../ui/popup.html");
const NEWTAB: &str = include_str!("../ui/newtab.html");
const HISTORY: &str = include_str!("../ui/history.html");
const BOOKMARKS: &str = include_str!("../ui/bookmarks.html");
const SETTINGS: &str = include_str!("../ui/settings.html");
const WELCOME: &str = include_str!("../ui/welcome.html");
const ICON: &[u8] = include_bytes!("../ui/icon.png");

const NOT_FOUND: &str = r#"<!doctype html><html data-theme=""><head><meta charset="utf-8"><title>Not found</title>
<style>/*COMMON_CSS*/</style></head><body class="page"><main class="narrow center"><h1>Page not found</h1>
<p class="muted">This internal page does not exist.</p><p><a class="btn" href="searchable://newtab/">Open new tab</a></p></main></body></html>"#;

/// Returns (body, mime) for an internal URL.
pub fn serve(url: &str, dark: bool) -> Option<(Cow<'static, [u8]>, &'static str)> {
    let rest = url.strip_prefix(crate::util::INTERNAL_SCHEME)?;
    let end = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let host = &rest[..end];
    let path = rest[end..].split(['?', '#']).next().unwrap_or("");
    if path.ends_with("/icon.png") {
        return Some((Cow::Borrowed(ICON), "image/png"));
    }
    let page = match host {
        "chrome" if path.starts_with("/popup") => POPUP,
        "chrome" => CHROME,
        "popup" => POPUP,
        "newtab" => NEWTAB,
        "history" => HISTORY,
        "bookmarks" => BOOKMARKS,
        "settings" => SETTINGS,
        "welcome" => WELCOME,
        _ => NOT_FOUND,
    };
    let theme = if dark { "dark" } else { "light" };
    let html = page
        .replacen("/*COMMON_CSS*/", COMMON_CSS, 1)
        .replacen("/*COMMON_JS*/", COMMON_JS, 1)
        .replacen("data-theme=\"\"", &format!("data-theme=\"{theme}\""), 1);
    Some((Cow::Owned(html.into_bytes()), "text/html; charset=utf-8"))
}

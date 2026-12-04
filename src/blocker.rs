//! Built-in ad & tracker blocking (Brave's adblock-rust engine).
//!
//! Anti-adblock resistance, the same techniques uBlock Origin uses:
//! - blocked requests get a harmless *successful* empty response (or a stand-in library from
//!   `resources.rs`) instead of a network error that "ad blocker detected" scripts look for;
//! - uBlock filters + the Adblock Warning Removal List add rules that defuse anti-adblock scripts
//!   via scriptlets, injected before the page's own scripts run;
//! - only site-specific cosmetic rules are applied (no generic hiding of "bait" elements).
//!
//! Lists are cached on disk, compiled once, and refreshed every few days in the background.

use std::cell::RefCell;
use std::collections::HashSet;
use std::time::Duration;

use adblock::Engine;
use adblock::lists::{FilterSet, ParseOptions};
use adblock::request::Request;
use base64::Engine as _;

use crate::bg::{self, BgMsg};
use crate::util::{data_dir, host_of, now_ms};

const LISTS: &[&str] = &[
    "https://easylist.to/easylist/easylist.txt",
    "https://easylist.to/easylist/easyprivacy.txt",
    "https://ublockorigin.github.io/uAssets/filters/filters.txt",
    "https://ublockorigin.github.io/uAssets/filters/privacy.txt",
    "https://ublockorigin.github.io/uAssets/filters/quick-fixes.txt",
    "https://ublockorigin.github.io/uAssets/filters/unbreak.txt",
    "https://easylist-downloads.adblockplus.org/antiadblockfilters.txt",
];
const REFRESH_MS: u64 = 4 * 24 * 3600 * 1000;
/// Bump when the way lists are processed changes (forces a rebuild; saved lists are redone).
const PROCESSING: &str = "preprocess-2";
/// One loader at a time; when the last one started; an update asked for while one ran.
static LOADING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
static LAST_TRY: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static FORCE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

struct State {
    engine: Option<Engine>,
    enabled: bool,
    off_sites: HashSet<String>,
}

thread_local! {
    static STATE: RefCell<State> = RefCell::new(State { engine: None, enabled: true, off_sites: HashSet::new() });
}

pub fn set_engine(e: Engine) {
    STATE.with(|s| s.borrow_mut().engine = Some(e));
}

pub fn configure(enabled: bool, off_sites: &[String]) {
    STATE.with(|s| {
        let mut s = s.borrow_mut();
        s.enabled = enabled;
        s.off_sites = off_sites.iter().cloned().collect();
    });
}

pub fn site_enabled(url: &str) -> bool {
    STATE.with(|s| {
        let s = s.borrow();
        s.enabled && !s.off_sites.contains(&host_of(url))
    })
}

/// What to do with a request the engine matched.
pub enum Verdict {
    Allow,
    Block,
    /// Serve this stand-in instead: (body, mime).
    Redirect(Vec<u8>, String),
}

fn decode_data_url(data: &str) -> Option<(Vec<u8>, String)> {
    let rest = data.strip_prefix("data:")?;
    let (header, payload) = rest.split_once(',')?;
    let mime = header.trim_end_matches(";base64").to_string();
    let body = if header.ends_with(";base64") {
        base64::engine::general_purpose::STANDARD.decode(payload).ok()?
    } else {
        payload.as_bytes().to_vec()
    };
    Some((body, mime))
}

/// Checks a subresource request. `rtype` uses adblock request type names.
/// Sign-in pages are never filtered: a blocked request there can break logging in.
const SIGN_IN_HOSTS: &[&str] = &[
    "accounts.google.com",
    "accounts.youtube.com",
    "myaccount.google.com",
    "login.live.com",
    "login.microsoftonline.com",
    "account.live.com",
    "appleid.apple.com",
    "idmsa.apple.com",
];

fn is_sign_in(url: &str) -> bool {
    let h = host_of(url);
    SIGN_IN_HOSTS.contains(&h.as_str())
}

pub fn check(url: &str, source_url: &str, rtype: &str) -> Verdict {
    if is_sign_in(source_url) {
        return Verdict::Allow;
    }
    if !(url.starts_with("http://") || url.starts_with("https://") || url.starts_with("ws")) {
        return Verdict::Allow;
    }
    if !(source_url.starts_with("http://") || source_url.starts_with("https://")) {
        return Verdict::Allow;
    }
    STATE.with(|s| {
        let s = s.borrow();
        if !s.enabled || s.off_sites.contains(&host_of(source_url)) {
            return Verdict::Allow;
        }
        let Some(engine) = s.engine.as_ref() else { return Verdict::Allow };
        let Ok(req) = Request::new(url, source_url, rtype, "get") else { return Verdict::Allow };
        let r = engine.check_network_request(&req);
        if !r.should_block() {
            // The engine also reports redirect resources for requests it does not block
            // (redirect-rule filters, exceptions): those must load normally.
            return Verdict::Allow;
        }
        match r.redirect.as_deref().and_then(decode_data_url) {
            Some(d) => Verdict::Redirect(d.0, d.1),
            None => Verdict::Block,
        }
    })
}

/// Script injected at document start for `url`: site-specific hiding CSS + anti-adblock scriptlets.
pub fn page_script(url: &str) -> Option<String> {
    if !(url.starts_with("http://") || url.starts_with("https://")) || is_sign_in(url) {
        return None;
    }
    STATE.with(|s| {
        let s = s.borrow();
        if !s.enabled || s.off_sites.contains(&host_of(url)) {
            return None;
        }
        let engine = s.engine.as_ref()?;
        let res = engine.url_cosmetic_resources(url);
        // One rule per selector: a selector the browser can't parse then only drops itself
        // (in one combined rule it would disable all hiding on the page). uBlock-only
        // "procedural" selectors are left out.
        const PROCEDURAL: &[&str] = &[
            ":has-text(", ":upward(", ":matches-css", ":matches-path(", ":matches-attr(", ":matches-prop(", ":xpath(",
            ":remove(", ":style(", ":min-text-length(", ":watch-attr(", ":others(", ":remove-attr(", ":remove-class(", ":-abp-",
        ];
        let css: Vec<&str> = res
            .hide_selectors
            .iter()
            .map(|x| x.as_str())
            .filter(|s| !s.contains(['{', '}']) && !PROCEDURAL.iter().any(|p| s.contains(p)))
            .collect();
        if css.is_empty() && res.injected_script.is_empty() {
            return None;
        }
        let host = host_of(url);
        let css_text: String = css.iter().map(|s| format!("{s}{{display:none!important}}\n")).collect();
        let css_json = serde_json::to_string(&css_text).unwrap_or_else(|_| "\"\"".into());
        let host_json = serde_json::to_string(&host).unwrap_or_else(|_| "\"\"".into());
        Some(format!(
            "(function(){{if(location.hostname!=={host_json})return;\n{scr}\nconst css={css_json};if(css){{const add=function(){{const p=document.head||document.documentElement;if(!p)return false;const st=document.createElement('style');st.textContent=css;p.appendChild(st);return true;}};if(!add()){{const mo=new MutationObserver(function(){{if(add())mo.disconnect();}});mo.observe(document,{{childList:true,subtree:true}});}}}}}})();",
            scr = res.injected_script
        ))
    })
}

fn dir() -> std::path::PathBuf {
    let d = data_dir().join("adblock");
    let _ = std::fs::create_dir_all(&d);
    d
}

fn read_updated() -> u64 {
    std::fs::read_to_string(dir().join("updated.txt"))
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(0)
}

fn fetch(agent: &ureq::Agent, url: &str) -> Result<String, String> {
    let mut resp = agent.get(url).call().map_err(|e| format!("{url}: {e}"))?;
    resp.body_mut()
        .with_config()
        .limit(20 * 1024 * 1024)
        .read_to_string()
        .map_err(|e| format!("{url}: {e}"))
}

/// Where a list's last good download is kept (processed); its age is the list's age.
fn saved_list(url: &str) -> std::path::PathBuf {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in PROCESSING.bytes().chain(std::iter::once(b'|')).chain(url.bytes()) {
        h ^= b as u64;
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    dir().join(format!("list-{h:016x}.txt"))
}

/// When a saved list was downloaded (ms), if it is saved.
fn saved_at(url: &str) -> Option<u64> {
    let t = std::fs::metadata(saved_list(url)).and_then(|m| m.modified()).ok()?;
    Some(t.duration_since(std::time::UNIX_EPOCH).ok()?.as_millis() as u64)
}

/// The list was never downloaded, or is old (or dated in the future: the clock was wrong).
fn list_due(url: &str) -> bool {
    match saved_at(url) {
        Some(t) => now_ms().checked_sub(t).map(|age| age > REFRESH_MS).unwrap_or(true),
        None => true,
    }
}

/// When the lists were last updated, for Settings: the oldest saved list.
fn lists_time() -> u64 {
    LISTS.iter().filter_map(|u| saved_at(u)).min().unwrap_or_else(read_updated)
}

/// A web page (a captive portal or an error page) instead of a list.
fn web_page(text: &str) -> bool {
    text.trim_start_matches('\u{feff}').trim_start().starts_with('<')
}

/// Not a usable list: a web page, or (nearly) empty. (An included part may be tiny.)
fn not_a_list(text: &str) -> bool {
    text.len() <= 200 || web_page(text)
}

/// The lists to build the engine from.
struct Lists {
    texts: Vec<String>,
    /// Some list was downloaded now.
    changed: bool,
    errors: Vec<String>,
}

/// Downloads the lists that are due (all of them if `force`), following uBlock-style
/// `!#include` lines. The others, and any that fail, are used as last downloaded: dropping a
/// list would lose its filters until the next update.
fn gather_lists(force: bool) -> Lists {
    let agent: ureq::Agent = ureq::Agent::config_builder()
        .timeout_global(Some(Duration::from_secs(60)))
        .user_agent("Searchable/0.1")
        .build()
        .into();
    let mut out = Lists { texts: Vec::new(), changed: false, errors: Vec::new() };
    for url in LISTS {
        let saved = saved_list(url);
        if !force && !list_due(url) {
            if let Ok(text) = std::fs::read_to_string(&saved) {
                out.texts.push(text);
                continue;
            }
        }
        match fetch(&agent, url) {
            Ok(text) if !not_a_list(&text) => {
                let base = &url[..url.rfind('/').map(|i| i + 1).unwrap_or(url.len())];
                let mut missing = false;
                let full = preprocess(&text, &mut |inc| {
                    let body = fetch(&agent, &format!("{base}{inc}")).ok().filter(|t| !web_page(t)).map(|t| preprocess(&t, &mut |_| None));
                    missing |= body.is_none();
                    body
                });
                if !missing {
                    let _ = crate::util::write_atomic(&saved, full.as_bytes());
                    out.texts.push(full);
                    out.changed = true;
                    continue;
                }
                out.errors.push(format!("{url}: a part of the list failed to download"));
                // Better than nothing if it was never downloaded (not saved: tried again later).
                if !saved.exists() {
                    out.texts.push(full);
                    out.changed = true;
                    continue;
                }
            }
            Ok(_) => out.errors.push(format!("{url}: not a filter list")),
            Err(e) => out.errors.push(e),
        }
        if let Ok(text) = std::fs::read_to_string(&saved) {
            out.texts.push(text);
        }
    }
    out
}

/// Applies a list's `!#if <condition>` / `!#else` / `!#endif` blocks for Searchable (a desktop
/// Chromium browser using uBlock syntax), and inlines `!#include` files that are in effect.
fn preprocess(text: &str, include: &mut dyn FnMut(&str) -> Option<String>) -> String {
    let mut out = String::with_capacity(text.len());
    // Per open !#if: (this branch is active, the enclosing blocks are active).
    let mut stack: Vec<(bool, bool)> = Vec::new();
    let active = |stack: &Vec<(bool, bool)>| stack.last().map(|(a, outer)| *a && *outer).unwrap_or(true);
    for line in text.lines() {
        let t = line.trim_start();
        if let Some(cond) = t.strip_prefix("!#if ") {
            let outer = active(&stack);
            stack.push((eval_condition(cond.trim()), outer));
            continue;
        }
        if t.starts_with("!#else") {
            if let Some(top) = stack.last_mut() {
                top.0 = !top.0;
            }
            continue;
        }
        if t.starts_with("!#endif") {
            stack.pop();
            continue;
        }
        if !active(&stack) {
            continue;
        }
        if let Some(inc) = t.strip_prefix("!#include ") {
            if let Some(body) = include(inc.trim()) {
                out.push_str(&body);
                out.push('\n');
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

/// Evaluates a list condition such as `env_chromium && !env_mobile || (ext_ublock)`.
fn eval_condition(cond: &str) -> bool {
    const TRUE: &[&str] = &["env_chromium", "ext_ublock", "cap_user_stylesheet"];
    let tokens: Vec<String> = {
        let mut v = Vec::new();
        let mut word = String::new();
        let mut chars = cond.chars().peekable();
        while let Some(c) = chars.next() {
            match c {
                '(' | ')' | '!' => {
                    if !word.is_empty() {
                        v.push(std::mem::take(&mut word));
                    }
                    v.push(c.to_string());
                }
                '&' | '|' => {
                    if !word.is_empty() {
                        v.push(std::mem::take(&mut word));
                    }
                    if chars.peek() == Some(&c) {
                        chars.next();
                    }
                    v.push(if c == '&' { "&&".into() } else { "||".into() });
                }
                c if c.is_whitespace() => {
                    if !word.is_empty() {
                        v.push(std::mem::take(&mut word));
                    }
                }
                c => word.push(c),
            }
        }
        if !word.is_empty() {
            v.push(word);
        }
        v
    };
    fn or(t: &[String], i: &mut usize, truth: &dyn Fn(&str) -> bool) -> bool {
        let mut v = and(t, i, truth);
        while t.get(*i).map(|s| s == "||").unwrap_or(false) {
            *i += 1;
            let r = and(t, i, truth);
            v = v || r;
        }
        v
    }
    fn and(t: &[String], i: &mut usize, truth: &dyn Fn(&str) -> bool) -> bool {
        let mut v = unary(t, i, truth);
        while t.get(*i).map(|s| s == "&&").unwrap_or(false) {
            *i += 1;
            let r = unary(t, i, truth);
            v = v && r;
        }
        v
    }
    fn unary(t: &[String], i: &mut usize, truth: &dyn Fn(&str) -> bool) -> bool {
        match t.get(*i).map(|s| s.as_str()) {
            Some("!") => {
                *i += 1;
                !unary(t, i, truth)
            }
            Some("(") => {
                *i += 1;
                let v = or(t, i, truth);
                if t.get(*i).map(|s| s == ")").unwrap_or(false) {
                    *i += 1;
                }
                v
            }
            Some(w) => {
                *i += 1;
                truth(w)
            }
            None => false,
        }
    }
    let truth = |w: &str| TRUE.contains(&w);
    let mut i = 0;
    or(&tokens, &mut i, &truth)
}

fn build(lists: Vec<String>) -> Engine {
    let mut set = FilterSet::new(false);
    for text in lists {
        set.add_filter_list(text, ParseOptions::default());
    }
    Engine::new_with_filter_set(set)
}

fn signature() -> String {
    format!("{PROCESSING}\n{}", LISTS.join("\n"))
}

fn same_lists() -> bool {
    std::fs::read_to_string(dir().join("lists.txt")).map(|s| s == signature()).unwrap_or(false)
}

/// Some list is old or missing, or the engine must be built.
fn update_due() -> bool {
    !same_lists() || !dir().join("engine.dat").exists() || LISTS.iter().any(|u| list_due(u))
}

/// Loads the saved engine quickly, then updates the lists that are due (all of them if `force`).
pub fn spawn_loader(force: bool) {
    spawn(!force, force);
}

/// While the browser stays open: lists that are due are updated (tried at most hourly).
pub fn refresh_if_due() {
    use std::sync::atomic::Ordering;
    if !LOADING.load(Ordering::SeqCst) && now_ms().saturating_sub(LAST_TRY.load(Ordering::SeqCst)) >= 3_600_000 && update_due() {
        spawn(false, false);
    }
}

/// One loader at a time: an update asked for while one runs is done by it before it stops.
fn spawn(startup: bool, force: bool) {
    use std::sync::atomic::Ordering;
    if force {
        FORCE.store(true, Ordering::SeqCst);
    }
    std::thread::spawn(move || {
        if LOADING.swap(true, Ordering::SeqCst) {
            return;
        }
        LAST_TRY.store(now_ms(), Ordering::SeqCst);
        if startup {
            let dat_path = dir().join("engine.dat");
            if let Ok(dat) = std::fs::read(&dat_path) {
                let mut e = Engine::default();
                if e.deserialize(&dat).is_ok() {
                    e.use_resources(crate::resources::all());
                    bg::send(BgMsg::Engine { engine: Box::new(e), updated: lists_time() });
                } else {
                    let _ = std::fs::remove_file(&dat_path);
                }
            }
        }
        let mut check = true;
        loop {
            let force = FORCE.swap(false, Ordering::SeqCst);
            if force || (check && update_due()) {
                update_lists(force);
            }
            check = false;
            LOADING.store(false, Ordering::SeqCst);
            if !FORCE.load(Ordering::SeqCst) || LOADING.swap(true, Ordering::SeqCst) {
                break;
            }
        }
    });
}

/// Downloads the lists that are due and builds the engine if anything changed.
fn update_lists(force: bool) {
    let dat_path = dir().join("engine.dat");
    let lists = gather_lists(force);
    let errors = lists.errors.join("; ");
    if !lists.texts.is_empty() && (lists.changed || !same_lists() || !dat_path.exists()) {
        let mut engine = build(lists.texts);
        let _ = crate::util::write_atomic(&dat_path, &engine.serialize());
        let _ = std::fs::write(dir().join("lists.txt"), signature());
        engine.use_resources(crate::resources::all());
        bg::send(BgMsg::Engine { engine: Box::new(engine), updated: lists_time() });
    }
    if !errors.is_empty() {
        bg::send(BgMsg::ListsFailed(errors));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conditions() {
        assert!(eval_condition("env_chromium"));
        assert!(!eval_condition("env_mobile"));
        assert!(eval_condition("!env_mobile"));
        assert!(eval_condition("env_firefox || env_chromium"));
        assert!(!eval_condition("env_chromium && env_mobile"));
        assert!(eval_condition("(env_safari || env_chromium) && !env_mv3"));
        assert!(!eval_condition("false"));
        assert!(!eval_condition("adguard"));
    }

    #[test]
    fn list_checks() {
        assert!(web_page("<!DOCTYPE html><html><body>Sign in to the network</body></html>"));
        assert!(web_page("\u{feff}  <html>"));
        assert!(!web_page("! Title: uBlock filters\n||ads.example^\n"));
        assert!(!web_page(""), "an empty included part is not a web page");
        assert!(not_a_list("[Adblock Plus 2.0]\n"), "too short for a whole list");
        assert!(!not_a_list(&format!("[Adblock Plus 2.0]\n{}", "||ads.example^\n".repeat(20))));
    }

    #[test]
    fn preprocessing() {
        let text = "a\n!#if env_mobile\nmobile\n!#include filters-mobile.txt\n!#else\ndesktop\n!#endif\n!#if !env_mobile\n!#if env_firefox\nff\n!#endif\nchrome\n!#endif\nb\n";
        let mut asked = Vec::new();
        let out = preprocess(text, &mut |inc| {
            asked.push(inc.to_string());
            Some("x".into())
        });
        assert_eq!(out, "a\ndesktop\nchrome\nb\n");
        assert!(asked.is_empty(), "includes inside inactive blocks are not fetched");
        let out = preprocess("!#include more.txt\nz\n", &mut |_| Some("y".into()));
        assert_eq!(out, "y\nz\n");
    }
}

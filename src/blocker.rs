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
        if let Some(d) = r.redirect.as_deref().and_then(decode_data_url) {
            return Verdict::Redirect(d.0, d.1);
        }
        if r.should_block() { Verdict::Block } else { Verdict::Allow }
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
        let css: Vec<&str> = res.hide_selectors.iter().map(|x| x.as_str()).collect();
        if css.is_empty() && res.injected_script.is_empty() {
            return None;
        }
        let host = host_of(url);
        let css_text = if css.is_empty() { String::new() } else { format!("{}{{display:none!important}}", css.join(",")) };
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

/// Downloads every list (following uBlock-style `!#include` lines). Fails only if all fail.
fn download_lists() -> Result<Vec<String>, String> {
    let agent: ureq::Agent = ureq::Agent::config_builder()
        .timeout_global(Some(Duration::from_secs(60)))
        .user_agent("Searchable/0.1")
        .build()
        .into();
    let mut out = Vec::new();
    let mut errors = Vec::new();
    for url in LISTS {
        match fetch(&agent, url) {
            Ok(text) if text.len() > 200 => {
                let base = &url[..url.rfind('/').map(|i| i + 1).unwrap_or(url.len())];
                let mut full = String::with_capacity(text.len());
                for line in text.lines() {
                    if let Some(inc) = line.strip_prefix("!#include ") {
                        if let Ok(t) = fetch(&agent, &format!("{base}{}", inc.trim())) {
                            full.push_str(&t);
                            full.push('\n');
                        }
                    } else {
                        full.push_str(line);
                        full.push('\n');
                    }
                }
                out.push(full);
            }
            Ok(_) => errors.push(format!("{url}: empty")),
            Err(e) => errors.push(e),
        }
    }
    if out.is_empty() { Err(errors.join("; ")) } else { Ok(out) }
}

fn build(lists: Vec<String>) -> Engine {
    let mut set = FilterSet::new(false);
    for text in lists {
        set.add_filter_list(text, ParseOptions::default());
    }
    Engine::new_with_filter_set(set)
}

/// Loads the cached engine quickly, then refreshes the lists if they are old (or `force`).
pub fn spawn_loader(force: bool) {
    std::thread::spawn(move || {
        let dat_path = dir().join("engine.dat");
        let sig_path = dir().join("lists.txt");
        let signature = LISTS.join("\n");
        let same_lists = std::fs::read_to_string(&sig_path).map(|s| s == signature).unwrap_or(false);
        let updated = read_updated();
        if !force {
            if let Ok(dat) = std::fs::read(&dat_path) {
                let mut e = Engine::default();
                if e.deserialize(&dat).is_ok() {
                    e.use_resources(crate::resources::all());
                    bg::send(BgMsg::Engine { engine: Box::new(e), updated });
                } else {
                    let _ = std::fs::remove_file(&dat_path);
                }
            }
        }
        let stale = force || !same_lists || !dat_path.exists() || now_ms().saturating_sub(updated) > REFRESH_MS;
        if !stale {
            return;
        }
        match download_lists() {
            Ok(lists) => {
                let mut engine = build(lists);
                let _ = crate::util::write_atomic(&dat_path, &engine.serialize());
                let _ = std::fs::write(&sig_path, &signature);
                let ts = now_ms();
                let _ = std::fs::write(dir().join("updated.txt"), ts.to_string());
                engine.use_resources(crate::resources::all());
                bg::send(BgMsg::Engine { engine: Box::new(engine), updated: ts });
            }
            Err(e) => bg::send(BgMsg::ListsFailed(e)),
        }
    });
}

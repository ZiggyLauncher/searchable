//! Address bar matching: ranks history and bookmarks, suggests whole sites, picks an inline
//! autocompletion, and fetches live search suggestions from the chosen search engine.

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;
use std::time::Duration;

use crate::bg::{self, BgMsg};
use crate::store::{Bookmarks, History};
use crate::util::{host_of, now_ms, url_encode};

pub struct Match {
    pub url: String,
    pub title: String,
    pub kind: &'static str, // "history" | "bookmark"
    score: f64,
}

pub struct Ranked {
    pub matches: Vec<Match>,
    /// (text to complete the typed input to, URL to open)
    pub autocomplete: Option<(String, String)>,
}

/// URL without scheme and leading "www.", lowercase input expected.
fn strip(url: &str) -> &str {
    let s = url.strip_prefix("https://").or_else(|| url.strip_prefix("http://")).unwrap_or(url);
    s.strip_prefix("www.").unwrap_or(s)
}

/// Whether `term` appears at the start of a word in `hay`.
fn word_start(hay: &str, term: &str) -> bool {
    hay.match_indices(term).any(|(i, _)| {
        i == 0 || hay[..i].chars().next_back().map(|c| !c.is_alphanumeric()).unwrap_or(true)
    })
}

fn match_score(q: &str, terms: &[&str], url_l: &str, title_l: &str) -> Option<f64> {
    let s = strip(url_l);
    if !terms.iter().all(|t| s.contains(t) || title_l.contains(t)) {
        return None;
    }
    Some(if s.starts_with(q) {
        // Typed the start of the address: strongest, and shorter (closer to the root) is better.
        let rest = (s.len() - q.len()) as f64;
        10.0 + 4.0 / (1.0 + rest / 8.0)
    } else if terms.iter().all(|t| word_start(title_l, t) || word_start(s, t)) {
        4.0
    } else {
        1.0
    })
}

fn frecency(visits: u32, ts: u64, now: u64) -> f64 {
    let age_days = now.saturating_sub(ts) as f64 / 86_400_000.0;
    2.5 * (visits as f64).ln_1p() + 4.0 / (1.0 + age_days / 7.0)
}

/// Host and port of a lowercase URL as a slice (no allocation): "localhost:3000".
fn host_slice(url_l: &str) -> &str {
    let rest = url_l.split_once("://").map(|(_, r)| r).unwrap_or("");
    let end = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let auth = &rest[..end];
    auth.rsplit_once('@').map(|(_, h)| h).unwrap_or(auth)
}

pub fn rank(history: &History, bookmarks: &Bookmarks, text: &str, use_history: bool, limit: usize) -> Ranked {
    let raw = text.trim().to_lowercase();
    // Stored addresses are compared without "https://" and "www.", so the typed text is too
    // ("www.git" finds github.com); the part removed is put back in front of the completion.
    let q = strip(&raw).to_string();
    let prefix = raw[..raw.len() - q.len()].to_string();
    let mut out = Ranked { matches: Vec::new(), autocomplete: None };
    if q.is_empty() {
        return out;
    }
    let terms: Vec<&str> = q.split_whitespace().collect();
    let has_space = terms.len() > 1;
    let now = now_ms();
    let marked: HashSet<&str> = bookmarks.items.iter().map(|b| b.url.as_str()).collect();
    let mut by_url: HashMap<String, Match> = HashMap::new();
    // Sites whose name starts with what was typed, with their total visits.
    let mut hosts: HashMap<&str, (u32, bool)> = HashMap::new();

    if use_history {
        // Score everything without copying text, then keep only the best few.
        let mut scored: Vec<(f64, usize)> = Vec::new();
        for (i, (url_l, title_l)) in history.lc.iter().enumerate() {
            let Some(m) = match_score(&q, &terms, url_l, title_l) else { continue };
            let it = &history.items[i];
            if !has_space {
                let host = host_slice(url_l);
                let bare = host.strip_prefix("www.").unwrap_or(host);
                if bare.starts_with(q.as_str()) {
                    let e = hosts.entry(host).or_insert((0, false));
                    e.0 = e.0.saturating_add(it.visits.max(1));
                    e.1 |= url_l.starts_with("https://");
                }
            }
            let mut score = m + frecency(it.visits, it.ts, now);
            if marked.contains(it.url.as_str()) {
                score += 3.0;
            }
            scored.push((score, i));
        }
        let keep = (limit * 3).max(16);
        if scored.len() > keep {
            scored.select_nth_unstable_by(keep - 1, |a, b| b.0.partial_cmp(&a.0).unwrap_or(std::cmp::Ordering::Equal));
            scored.truncate(keep);
        }
        for (score, i) in scored {
            let it = &history.items[i];
            by_url.insert(it.url.clone(), Match { url: it.url.clone(), title: it.title.clone(), kind: "history", score });
        }
    }
    for b in &bookmarks.items {
        let url_l = b.url.to_lowercase();
        let title_l = b.title.to_lowercase();
        let Some(m) = match_score(&q, &terms, &url_l, &title_l) else { continue };
        let entry = by_url.entry(b.url.clone()).or_insert(Match {
            url: b.url.clone(),
            title: b.title.clone(),
            kind: "bookmark",
            score: m + frecency(1, b.ts, now) + 3.0,
        });
        entry.kind = "bookmark";
        if entry.title.is_empty() {
            entry.title = b.title.clone();
        }
    }
    // The site itself ("github.com") for sites visited often, like other browsers do.
    let mut top_hosts: Vec<(String, (u32, bool))> = hosts.into_iter().map(|(h, v)| (h.to_string(), v)).collect();
    top_hosts.sort_by(|a, b| b.1.0.cmp(&a.1.0));
    for (host, (visits, https)) in top_hosts.into_iter().take(2) {
        let root = format!("{}://{}/", if https { "https" } else { "http" }, host);
        let score = 12.0 + 2.5 * (visits as f64).ln_1p();
        match by_url.get_mut(&root) {
            Some(m) => m.score = m.score.max(score),
            None => {
                let title = host.strip_prefix("www.").unwrap_or(&host).to_string();
                by_url.insert(root.clone(), Match { url: root, title, kind: "history", score });
            }
        }
    }
    let mut v: Vec<Match> = by_url.into_values().collect();
    v.sort_by(|a, b| b.score.partial_cmp(&a.score).unwrap_or(std::cmp::Ordering::Equal));
    // One row per page: http/https, "www." and a trailing slash are the same place.
    let mut seen: HashSet<String> = HashSet::new();
    v.retain(|m| seen.insert(strip(&m.url.to_lowercase()).trim_end_matches('/').to_string()));
    v.truncate(limit);

    // Inline autocomplete: only when the best match starts with exactly what was typed (and is
    // on the scheme typed, if one was).
    if !has_space {
        if let Some(top) = v.first() {
            let s = strip(&top.url.to_lowercase()).to_string();
            let scheme_ok = match prefix.find("://") {
                Some(i) => top.url.to_lowercase().starts_with(&prefix[..i + 3]),
                None => true,
            };
            if scheme_ok && s.starts_with(q.as_str()) {
                let host_end = s.find('/').unwrap_or(s.len());
                let completion = if q.contains('/') || host_end <= q.len() {
                    s.trim_end_matches('/').to_string()
                } else {
                    s[..host_end].to_string()
                };
                if completion.len() > q.len() || completion == q {
                    let url = if completion.contains('/') { top.url.clone() } else {
                        // Scheme + host + port of the page (e.g. http://localhost:3000/).
                        let scheme = if top.url.starts_with("http://") { "http" } else { "https" };
                        let rest = top.url.split_once("://").map(|(_, r)| r).unwrap_or("");
                        let auth = &rest[..rest.find(['/', '?', '#']).unwrap_or(rest.len())];
                        let auth = auth.rsplit_once('@').map(|(_, h)| h).unwrap_or(auth);
                        let auth = if auth.is_empty() { host_of(&top.url) } else { auth.to_string() };
                        format!("{scheme}://{auth}/")
                    };
                    out.autocomplete = Some((format!("{prefix}{completion}"), url));
                }
            }
        }
    }
    out.matches = v;
    out
}

fn agent() -> &'static ureq::Agent {
    static A: OnceLock<ureq::Agent> = OnceLock::new();
    A.get_or_init(|| {
        ureq::Agent::config_builder()
            .timeout_global(Some(Duration::from_millis(2500)))
            .build()
            .into()
    })
}

/// Fetches search suggestions in the background; results arrive as `BgMsg::Remote`.
pub fn spawn_remote(engine_id: &str, query: String, win: u64) {
    let base = match engine_id {
        "google" => "https://suggestqueries.google.com/complete/search?client=firefox&ie=utf-8&oe=utf-8&q=",
        "duckduckgo" => "https://duckduckgo.com/ac/?type=list&q=",
        "bing" => "https://api.bing.com/osjson.aspx?query=",
        "brave" => "https://search.brave.com/api/suggest?q=",
        _ => return,
    };
    let url = format!("{base}{}", url_encode(&query));
    std::thread::spawn(move || {
        let Ok(mut resp) = agent().get(&url).call() else { return };
        let Ok(text) = resp.body_mut().with_config().limit(256 * 1024).read_to_string() else { return };
        let Ok(v) = serde_json::from_str::<serde_json::Value>(&text) else { return };
        let list: Vec<String> = v[1]
            .as_array()
            .map(|a| a.iter().filter_map(|s| s.as_str().map(String::from)).take(6).collect())
            .unwrap_or_default();
        bg::send(BgMsg::Remote { win, query, list });
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hist(urls: &[(&str, u32)]) -> History {
        let mut h = History::default();
        for (u, n) in urls {
            for _ in 0..*n {
                h.visit(u, "");
            }
        }
        h
    }

    fn none() -> Bookmarks {
        Bookmarks { items: Vec::new(), rev: Default::default() }
    }

    #[test]
    fn typed_scheme_and_www_still_match() {
        let h = hist(&[("https://github.com/rust-lang/rust", 3), ("https://www.github.com/", 1)]);
        for typed in ["git", "www.git", "https://git", "https://www.git", "WWW.Git"] {
            let r = rank(&h, &none(), typed, true, 7);
            assert!(!r.matches.is_empty(), "{typed}: no matches");
            let (c, url) = r.autocomplete.expect(typed);
            assert!(c.starts_with(&typed.to_lowercase()), "{typed}: completion {c}");
            assert!(url.starts_with("https://"), "{typed}: {url}");
        }
        // A typed scheme the page isn't on gives no completion.
        assert!(rank(&h, &none(), "http://git", true, 7).autocomplete.is_none());
        // Only a scheme or "www." matches nothing.
        assert!(rank(&h, &none(), "https://", true, 7).matches.is_empty());
    }

    #[test]
    fn ports_are_kept() {
        let h = hist(&[("http://localhost:3000/app/one", 5), ("http://localhost:3000/app/two", 5)]);
        let r = rank(&h, &none(), "loc", true, 7);
        let (c, url) = r.autocomplete.expect("completion");
        assert_eq!(c, "localhost:3000");
        assert_eq!(url, "http://localhost:3000/");
        assert!(r.matches.iter().all(|m| m.url.starts_with("http://localhost:3000/")), "a row lost the port");
        let top = h.top_sites(4);
        assert_eq!(top[0].0, "http://localhost:3000/");
        assert_eq!(top[0].1, "localhost:3000");
    }
}
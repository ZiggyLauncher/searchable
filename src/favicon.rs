//! Site icons for bookmarks of sites not visited in Searchable yet (e.g. imported ones): reads
//! the site's home page for its declared icons and keeps the best one as a small data URL.
//! Requests go only to the bookmarked sites themselves, without cookies.

use std::time::Duration;

use base64::Engine as _;

use crate::bg::{self, BgMsg};

/// Fetches icons one host at a time on a background thread; each result arrives as
/// `BgMsg::Favicon` (None when the site has no usable icon). A host may come with the address
/// of its icon, already known from a visit: that is tried first.
pub fn spawn_fetch(hosts: Vec<(String, Option<String>)>, user_agent: String) {
    if hosts.is_empty() {
        return;
    }
    std::thread::spawn(move || {
        let agent: ureq::Agent = ureq::Agent::config_builder()
            .timeout_global(Some(Duration::from_secs(8)))
            .user_agent(user_agent)
            .build()
            .into();
        for (host, known) in hosts {
            let icon = known.as_deref().and_then(|u| image(&agent, u)).filter(|d| d.starts_with("data:")).or_else(|| fetch(&agent, &host));
            bg::send(BgMsg::Favicon { host, icon });
        }
    });
}

fn fetch(agent: &ureq::Agent, host: &str) -> Option<String> {
    let home = format!("https://{host}/");
    let mut base = home.clone();
    let mut candidates: Vec<(i32, String)> = Vec::new();
    // Asked like a browser opening the page (some sites refuse anything else).
    let req = agent
        .get(&home)
        .header("Accept", "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8")
        .header("Accept-Language", "en-US,en;q=0.9")
        .header("Sec-Fetch-Dest", "document")
        .header("Sec-Fetch-Mode", "navigate")
        .header("Sec-Fetch-Site", "none")
        .header("Sec-Fetch-User", "?1")
        .header("Upgrade-Insecure-Requests", "1");
    if let Ok(mut resp) = req.call() {
        base = ureq::ResponseExt::get_uri(&resp).to_string();
        // The icons are declared in the head: the first 512 KB are plenty, whatever the
        // page's size or text encoding.
        use std::io::Read;
        let mut bytes = Vec::new();
        if resp.body_mut().as_reader().take(512 * 1024).read_to_end(&mut bytes).is_ok() || !bytes.is_empty() {
            candidates = icon_links(&String::from_utf8_lossy(&bytes));
        }
    }
    candidates.sort_by(|a, b| b.0.cmp(&a.0));
    let mut urls: Vec<String> = candidates.into_iter().map(|(_, h)| join(&base, &h)).collect();
    urls.push(join(&base, "/favicon.ico"));
    urls.dedup();
    for u in urls.into_iter().take(4) {
        if let Some(d) = image(agent, &u) {
            return Some(d);
        }
    }
    None
}

/// `<link rel="...icon..." href=... sizes=...>` entries with a preference score.
fn icon_links(html: &str) -> Vec<(i32, String)> {
    let lower = html.to_ascii_lowercase();
    let head_end = lower.find("</head>").unwrap_or(lower.len());
    let mut out = Vec::new();
    let mut pos = 0;
    while pos < head_end {
        let Some(i) = lower[pos..head_end].find("<link") else { break };
        let start = pos + i;
        // The tag must end inside the head (a broken tag can't run on into the body).
        let Some(len) = lower[start..head_end].find('>') else { break };
        let tag = &html[start..start + len];
        let tag_l = &lower[start..start + len];
        pos = start + len + 1;
        let rel = attr(tag, tag_l, "rel").to_ascii_lowercase();
        if !rel.split_whitespace().any(|r| r == "icon" || r == "apple-touch-icon" || r == "apple-touch-icon-precomposed") {
            continue;
        }
        let href = attr(tag, tag_l, "href").replace("&amp;", "&");
        if href.is_empty() || href.starts_with("data:") && href.len() > 30_000 {
            continue;
        }
        let sizes = attr(tag, tag_l, "sizes").to_ascii_lowercase();
        let ty = attr(tag, tag_l, "type").to_ascii_lowercase();
        let px: i32 = sizes.split_whitespace().filter_map(|s| s.split('x').next()?.parse().ok()).max().unwrap_or(0);
        let svg = ty.contains("svg") || href.to_ascii_lowercase().split(['?', '#']).next().unwrap_or("").ends_with(".svg");
        let score = if rel.contains("apple-touch") {
            60
        } else if svg {
            90
        } else if (32..=96).contains(&px) {
            100 - (px - 32).abs() / 8
        } else if px > 96 {
            75
        } else if px > 0 {
            55
        } else {
            70
        };
        out.push((score, href));
    }
    out
}

fn attr(tag: &str, tag_l: &str, name: &str) -> String {
    let mut from = 0;
    while let Some(i) = tag_l[from..].find(name) {
        let at = from + i;
        from = at + name.len();
        // Must be a whole attribute name followed by "=".
        let before_ok = at == 0 || tag_l.as_bytes()[at - 1].is_ascii_whitespace();
        let rest = tag_l[from..].trim_start();
        if !before_ok || !rest.starts_with('=') {
            continue;
        }
        let vstart = tag_l.len() - rest.len() + 1;
        let raw = &tag[vstart..];
        let raw_t = raw.trim_start();
        let off = raw.len() - raw_t.len();
        let (q, body) = match raw_t.chars().next() {
            Some(c @ ('"' | '\'')) => (Some(c), &raw_t[1..]),
            _ => (None, raw_t),
        };
        let end = match q {
            Some(c) => body.find(c).unwrap_or(body.len()),
            // Unquoted: up to a space (paths like /favicon.ico keep their slashes).
            None => body.find(|c: char| c.is_whitespace() || c == '>').unwrap_or(body.len()),
        };
        let _ = off;
        let mut v = body[..end].trim();
        // `href=x/>`: the slash closing the tag is not part of the value.
        if q.is_none() && end == body.len() && v.len() > 1 && v.ends_with('/') {
            v = &v[..v.len() - 1];
        }
        return v.to_string();
    }
    String::new()
}

fn join(base: &str, href: &str) -> String {
    if href.starts_with("http://") || href.starts_with("https://") || href.starts_with("data:") {
        return href.to_string();
    }
    let scheme = if base.starts_with("http://") { "http:" } else { "https:" };
    if let Some(rest) = href.strip_prefix("//") {
        return format!("{scheme}//{rest}");
    }
    let after = base.split_once("://").map(|x| x.1).unwrap_or(base);
    let host = after.split(['/', '?', '#']).next().unwrap_or("");
    let origin = format!("{scheme}//{host}");
    if href.starts_with('/') {
        return format!("{origin}{href}");
    }
    let path = base.split(['?', '#']).next().unwrap_or(base);
    let dir = match path.rfind('/') {
        Some(i) if i + 1 > origin.len() => &path[..=i],
        _ => return format!("{origin}/{href}"),
    };
    format!("{dir}{href}")
}

/// Downloads an icon and returns it as a data URL (or its address when it is very large).
fn image(agent: &ureq::Agent, url: &str) -> Option<String> {
    if let Some(d) = url.strip_prefix("data:") {
        return if d.starts_with("image/") { Some(url.to_string()) } else { None };
    }
    let mut resp = agent.get(url).header("Accept", "image/*").call().ok()?;
    let ct = resp.headers().get("content-type").and_then(|v| v.to_str().ok()).unwrap_or("").to_ascii_lowercase();
    let bytes = resp.body_mut().with_config().limit(400_000).read_to_vec().ok()?;
    let mime = sniff(&bytes).or_else(|| if ct.starts_with("image/") { Some(ct.split(';').next().unwrap_or("").trim().to_string()) } else { None })?;
    if bytes.len() < 60 {
        return None;
    }
    if bytes.len() > 48_000 {
        return Some(url.to_string());
    }
    Some(format!("data:{mime};base64,{}", base64::engine::general_purpose::STANDARD.encode(&bytes)))
}

fn sniff(b: &[u8]) -> Option<String> {
    let m = if b.starts_with(b"\x89PNG") {
        "image/png"
    } else if b.starts_with(&[0, 0, 1, 0]) {
        "image/x-icon"
    } else if b.starts_with(b"GIF8") {
        "image/gif"
    } else if b.starts_with(&[0xFF, 0xD8]) {
        "image/jpeg"
    } else if b.len() > 12 && &b[0..4] == b"RIFF" && &b[8..12] == b"WEBP" {
        "image/webp"
    } else {
        let head = String::from_utf8_lossy(&b[..b.len().min(512)]).to_ascii_lowercase();
        if head.contains("<svg") { "image/svg+xml" } else { return None }
    };
    Some(m.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_icons() {
        let html = r#"<html><head><link rel="stylesheet" href="a.css"><link rel="icon" type="image/png" sizes="32x32" href="/i32.png"><LINK REL='shortcut icon' href=fav.ico><link rel="apple-touch-icon" href="/apple.png"></head><body><link rel=icon href=late.png></body>"#;
        let mut v = icon_links(html);
        v.sort_by(|a, b| b.0.cmp(&a.0));
        assert_eq!(v[0].1, "/i32.png");
        assert!(v.iter().any(|x| x.1 == "fav.ico"));
        assert!(!v.iter().any(|x| x.1 == "late.png"));
    }

    #[test]
    fn broken_tags_are_safe() {
        // A <link> without its ">" before </head> must not crash the parser.
        assert!(icon_links("<html><head><link rel=icon href=/a.ico</head><body>").is_empty());
        assert!(icon_links("<link rel=icon href=x").is_empty());
        assert_eq!(icon_links("<head><link rel=icon href=/b.png></head>")[0].1, "/b.png");
        // Non-ASCII text before the tags.
        assert_eq!(icon_links("<head><title>Ünïcødé – ✓</title><link rel=icon href=/c.png></head>")[0].1, "/c.png");
    }

    #[test]
    fn joins_urls() {
        assert_eq!(join("https://a.com/x/y", "/f.png"), "https://a.com/f.png");
        assert_eq!(join("https://a.com/x/y", "f.png"), "https://a.com/x/f.png");
        assert_eq!(join("https://a.com", "f.png"), "https://a.com/f.png");
        assert_eq!(join("https://a.com/", "//cdn.b.com/f.png"), "https://cdn.b.com/f.png");
    }
}

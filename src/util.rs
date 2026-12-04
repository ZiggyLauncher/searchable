//! Small shared helpers: paths, strings, URL handling, theme detection.

use std::path::PathBuf;
use std::time::{SystemTime, UNIX_EPOCH};

use windows::Win32::System::Registry::{HKEY_CURRENT_USER, RRF_RT_REG_DWORD, RegGetValueW};
use windows::core::{BOOL, PWSTR, w};

pub const APP_NAME: &str = "Searchable";
pub const INTERNAL_SCHEME: &str = "searchable://";
pub const NEWTAB_URL: &str = "searchable://newtab/";

/// `%LOCALAPPDATA%\Searchable` (or `SEARCHABLE_DATA` if set, for testing), created on demand.
pub fn data_dir() -> PathBuf {
    static DIR: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    DIR.get_or_init(|| {
        let dir = match std::env::var_os("SEARCHABLE_DATA") {
            Some(d) => PathBuf::from(d),
            None => std::env::var_os("LOCALAPPDATA")
                .map(PathBuf::from)
                .unwrap_or_else(std::env::temp_dir)
                .join(APP_NAME),
        };
        let _ = std::fs::create_dir_all(&dir);
        dir
    })
    .clone()
}

/// True when running against a non-default data folder (tests): such instances stay separate.
pub fn custom_data_dir() -> bool {
    std::env::var_os("SEARCHABLE_DATA").is_some()
}

pub fn now_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0)
}

/// Reads a CoTaskMem string out-param from a WebView2 getter.
pub fn get_str(f: impl FnOnce(*mut PWSTR) -> windows::core::Result<()>) -> String {
    let mut p = PWSTR::null();
    if f(&mut p).is_ok() && !p.is_null() {
        webview2_com::take_pwstr(p)
    } else {
        String::new()
    }
}

pub fn get_bool(f: impl FnOnce(*mut BOOL) -> windows::core::Result<()>) -> bool {
    let mut b = BOOL::default();
    f(&mut b).is_ok() && b.as_bool()
}

/// Whether Windows apps are set to dark mode.
pub fn system_dark() -> bool {
    let mut value: u32 = 1;
    let mut size = std::mem::size_of::<u32>() as u32;
    let r = unsafe {
        RegGetValueW(
            HKEY_CURRENT_USER,
            w!("Software\\Microsoft\\Windows\\CurrentVersion\\Themes\\Personalize"),
            w!("AppsUseLightTheme"),
            RRF_RT_REG_DWORD,
            None,
            Some(&mut value as *mut u32 as *mut _),
            Some(&mut size),
        )
    };
    r.is_ok() && value == 0
}

pub fn is_internal(url: &str) -> bool {
    url.starts_with(INTERNAL_SCHEME)
}

/// Host part of a URL (without port), lowercase.
pub fn host_of(url: &str) -> String {
    let rest = match url.find("://") {
        Some(i) => &url[i + 3..],
        None => return String::new(),
    };
    let end = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let auth = &rest[..end];
    let auth = auth.rsplit_once('@').map(|(_, h)| h).unwrap_or(auth);
    let host = if auth.starts_with('[') {
        auth.split(']').next().map(|h| format!("{h}]")).unwrap_or_default()
    } else {
        auth.split(':').next().unwrap_or("").to_string()
    };
    host.to_ascii_lowercase()
}

/// Host and port of a URL ("localhost:3000"), lowercase, without any user name.
pub fn authority_of(url: &str) -> String {
    let rest = match url.find("://") {
        Some(i) => &url[i + 3..],
        None => return String::new(),
    };
    let end = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let auth = &rest[..end];
    auth.rsplit_once('@').map(|(_, h)| h).unwrap_or(auth).to_ascii_lowercase()
}

pub fn url_encode(s: &str) -> String {
    let mut out = String::with_capacity(s.len() * 3);
    for b in s.bytes() {
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'-' | b'_' | b'.' | b'~' => out.push(b as char),
            b' ' => out.push('+'),
            _ => out.push_str(&format!("%{b:02X}")),
        }
    }
    out
}

pub struct Engine {
    pub id: &'static str,
    pub name: &'static str,
    pub url: &'static str,
}

pub const ENGINES: &[Engine] = &[
    Engine { id: "google", name: "Google", url: "https://www.google.com/search?q=" },
    Engine { id: "duckduckgo", name: "DuckDuckGo", url: "https://duckduckgo.com/?q=" },
    Engine { id: "bing", name: "Bing", url: "https://www.bing.com/search?q=" },
    Engine { id: "brave", name: "Brave Search", url: "https://search.brave.com/search?q=" },
    Engine { id: "startpage", name: "Startpage", url: "https://www.startpage.com/do/search?q=" },
    Engine { id: "ecosia", name: "Ecosia", url: "https://www.ecosia.org/search?q=" },
];

pub fn engine(id: &str) -> &'static Engine {
    ENGINES.iter().find(|e| e.id == id).unwrap_or(&ENGINES[0])
}

pub fn search_url(engine_id: &str, q: &str) -> String {
    format!("{}{}", engine(engine_id).url, url_encode(q))
}

fn looks_like_host(host: &str) -> bool {
    if host.is_empty() || host.starts_with('.') || host.ends_with('.') {
        return false;
    }
    if host == "localhost" {
        return true;
    }
    if host.parse::<std::net::Ipv4Addr>().is_ok() {
        return true;
    }
    if host.starts_with('[') && host.ends_with(']') {
        return true;
    }
    if !host.contains('.') {
        return false;
    }
    if !host.chars().all(|c| c.is_alphanumeric() || c == '-' || c == '.') {
        return false;
    }
    let tld = host.rsplit('.').next().unwrap_or("");
    tld.len() >= 2 && tld.chars().any(|c| c.is_alphabetic())
}

/// `C:\x` or `C:/x`.
fn is_drive_path(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() > 2 && b[0].is_ascii_alphabetic() && b[1] == b':' && (b[2] == b'\\' || b[2] == b'/')
}

/// A Windows path (drive or network `\\server\share`) as a file:// address: quotes from
/// "Copy as path" removed, and characters that mean something in addresses escaped.
pub fn file_url(path: &str) -> String {
    let p = path.trim().trim_matches('"');
    let (mut out, rest) = match p.strip_prefix("\\\\") {
        Some(unc) => (String::from("file://"), unc),
        None => (String::from("file:///"), p),
    };
    for c in rest.chars() {
        match c {
            '\\' => out.push('/'),
            '%' => out.push_str("%25"),
            '#' => out.push_str("%23"),
            '?' => out.push_str("%3F"),
            ' ' => out.push_str("%20"),
            c => out.push(c),
        }
    }
    out
}

/// "node.js", "index.html", "report.pdf": a file name, not a site (these endings are not
/// top-level domains), so it is searched for.
fn looks_like_file_name(host: &str) -> bool {
    const EXT: &[&str] = &[
        "js", "mjs", "cjs", "ts", "tsx", "jsx", "html", "htm", "css", "scss", "json", "txt", "log", "exe", "dll", "msi", "bat",
        "cmd", "ps1", "jpg", "jpeg", "png", "gif", "bmp", "webp", "svg", "ico", "mp3", "wav", "flac", "mp4", "mkv", "avi", "webm",
        "pdf", "doc", "docx", "xls", "xlsx", "ppt", "pptx", "csv", "xml", "yml", "yaml", "toml", "ini", "cfg", "conf", "lock",
        "tar", "gz", "tgz", "rar", "7z", "iso", "apk", "dmg", "jar", "java", "cpp", "hpp", "cs", "rb", "php", "sql",
    ];
    host.rsplit('.').next().map(|tld| EXT.contains(&tld)).unwrap_or(false)
}

/// Turns whatever the user typed into a URL to load.
pub fn resolve_input(text: &str, engine_id: &str) -> String {
    let t = text.trim();
    if t.is_empty() {
        return NEWTAB_URL.to_string();
    }
    // Paths, also in quotes as Explorer's "Copy as path" gives them.
    let unquoted = t.trim_matches('"');
    if is_drive_path(unquoted) || (unquoted.starts_with("\\\\") && unquoted.len() > 2) {
        return file_url(unquoted);
    }
    let lower = t.to_ascii_lowercase();
    if lower.starts_with(INTERNAL_SCHEME) {
        let mut u = lower;
        if !u[INTERNAL_SCHEME.len()..].contains('/') {
            u.push('/');
        }
        return u;
    }
    for scheme in ["http://", "https://", "file://", "about:", "chrome-extension://", "view-source:", "data:", "edge://", "mailto:"] {
        if lower.starts_with(scheme) {
            return t.to_string();
        }
    }
    if !t.contains(char::is_whitespace) {
        let host_port = t.split(['/', '?', '#']).next().unwrap_or("");
        let (host, port) = match host_port.rsplit_once(':') {
            Some((h, p)) if p.chars().all(|c| c.is_ascii_digit()) && !p.is_empty() => (h, true),
            _ => (host_port, false),
        };
        let host = host.to_ascii_lowercase();
        let bare = !port && host_port.len() == t.len();
        if looks_like_host(&host) && !(bare && looks_like_file_name(&host)) {
            // Local servers rarely have certificates.
            let plain = host == "localhost"
                || host.ends_with(".localhost")
                || host.parse::<std::net::Ipv4Addr>().is_ok()
                || host.starts_with('[');
            return format!("{}{}", if plain { "http://" } else { "https://" }, t);
        }
    }
    search_url(engine_id, t)
}

/// Text to show in the address bar for a URL.
pub fn display_url(url: &str) -> String {
    if url == NEWTAB_URL || url == "about:blank" {
        return String::new();
    }
    if let Some(rest) = url.strip_prefix(INTERNAL_SCHEME) {
        return format!("{INTERNAL_SCHEME}{}", rest.trim_end_matches('/'));
    }
    url.to_string()
}

/// Reverse of the search URL: if `url` is a search results page of the engine, returns the query.
pub fn search_query_of(url: &str) -> Option<String> {
    for e in ENGINES {
        if let Some(rest) = url.strip_prefix(e.url) {
            let q = rest.split('&').next().unwrap_or("");
            return Some(url_decode(q));
        }
    }
    None
}

pub fn url_decode(s: &str) -> String {
    let bytes = s.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        match bytes[i] {
            b'+' => out.push(b' '),
            b'%' if i + 2 < bytes.len() => {
                if let Ok(v) = std::str::from_utf8(&bytes[i + 1..i + 3])
                    .ok()
                    .and_then(|h| u8::from_str_radix(h, 16).ok())
                    .ok_or(())
                {
                    out.push(v);
                    i += 2;
                } else {
                    out.push(b'%');
                }
            }
            b => out.push(b),
        }
        i += 1;
    }
    String::from_utf8_lossy(&out).into_owned()
}

/// Window background colors (COLORREF 0x00BBGGRR) per theme, matching the toolbar.
pub fn toolbar_colorref(dark: bool) -> u32 {
    if dark { 0x000d0d0d } else { 0x00f4f4f4 }
}

pub fn surface_colorref(dark: bool) -> u32 {
    if dark { 0x00181818 } else { 0x00ffffff }
}

/// Writes a file atomically: unique temp file, flushed to disk, then renamed over the target.
/// Retries the rename because antivirus scanners can briefly lock freshly written files.
pub fn write_atomic(path: &std::path::Path, data: &[u8]) -> std::io::Result<()> {
    use std::io::Write;
    static SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = SEQ.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let tmp = path.with_extension(format!("tmp-{}-{n}", std::process::id()));
    let written = (|| {
        let mut f = std::fs::File::create(&tmp)?;
        f.write_all(data)?;
        f.sync_all()
    })();
    if let Err(e) = written {
        // E.g. a full disk: no half-written temp file is left behind.
        let _ = std::fs::remove_file(&tmp);
        return Err(e);
    }
    let mut last = Ok(());
    for i in 0..12 {
        match std::fs::rename(&tmp, path) {
            Ok(()) => return Ok(()),
            Err(e) => {
                last = Err(e);
                std::thread::sleep(std::time::Duration::from_millis(15 * (i + 1)));
            }
        }
    }
    let _ = std::fs::remove_file(&tmp);
    last
}

/// Debug-build-only log file at %LOCALAPPDATA%\Searchable\debug.log.
pub fn log(s: &str) {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *ON.get_or_init(|| cfg!(debug_assertions) || std::env::var_os("SEARCHABLE_LOG").is_some()) {
        use std::io::Write;
        if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(data_dir().join("debug.log")) {
            let _ = writeln!(f, "{} {}", now_ms() % 100_000_000, s);
        }
    }
}

#[cfg(test)]
mod resolve_tests {
    use super::*;

    #[test]
    fn inputs() {
        assert_eq!(resolve_input("localhost:3000", "google"), "http://localhost:3000");
        assert_eq!(resolve_input("Localhost:3000", "google"), "http://Localhost:3000");
        assert_eq!(resolve_input("app.localhost:5173", "google"), "http://app.localhost:5173");
        assert_eq!(resolve_input("192.168.1.1", "google"), "http://192.168.1.1");
        assert_eq!(resolve_input("example.com", "google"), "https://example.com");
        assert_eq!(resolve_input("example.com/a.html", "google"), "https://example.com/a.html");
        assert!(resolve_input("node.js", "google").contains("search"));
        assert!(resolve_input("index.html", "google").contains("search"));
        assert_eq!(resolve_input("readme.md", "google"), "https://readme.md");
        assert_eq!(resolve_input(r"C:\Docs\C# notes.html", "google"), "file:///C:/Docs/C%23%20notes.html");
        assert_eq!(resolve_input(r#""C:\a b\x.pdf""#, "google"), "file:///C:/a%20b/x.pdf");
        assert_eq!(resolve_input(r"\\nas\share\f.txt", "google"), "file://nas/share/f.txt");
        assert!(resolve_input("\"exact phrase\"", "google").contains("search"));
    }
}

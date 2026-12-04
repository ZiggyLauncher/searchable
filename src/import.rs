//! Import from other browsers installed on this PC: bookmarks, history and the list of
//! installed extensions (re-installed from their store). Only those files are read —
//! never saved passwords or cookies.

use std::path::{Path, PathBuf};

use serde::Serialize;

use crate::store::{Bookmark, HistItem};
use crate::util::{data_dir, now_ms};

#[derive(Serialize, Clone, Debug)]
pub struct Source {
    pub id: String,
    pub browser: String,
    pub profile: String,
    pub kind: &'static str, // "chromium" | "firefox"
    pub bookmarks: bool,
    pub history: bool,
    pub extensions: usize,
}

#[derive(Default, Debug)]
pub struct Imported {
    pub bookmarks: Vec<Bookmark>,
    pub history: Vec<HistItem>,
    /// (extension id, store: "chrome" | "edge")
    pub extensions: Vec<(String, &'static str)>,
    pub errors: Vec<String>,
}

/// Chromium-based browsers: (name, folder under %LOCALAPPDATA% or %APPDATA%, roaming?)
const CHROMIUM: &[(&str, &str, bool)] = &[
    ("Google Chrome", r"Google\Chrome\User Data", false),
    ("Chrome Beta", r"Google\Chrome Beta\User Data", false),
    ("Chrome Dev", r"Google\Chrome Dev\User Data", false),
    ("Chrome Canary", r"Google\Chrome SxS\User Data", false),
    ("Helium", r"imput\Helium\User Data", false),
    ("Helium", r"Helium\User Data", false),
    ("Microsoft Edge", r"Microsoft\Edge\User Data", false),
    ("Brave", r"BraveSoftware\Brave-Browser\User Data", false),
    ("Vivaldi", r"Vivaldi\User Data", false),
    ("Chromium", r"Chromium\User Data", false),
    ("Thorium", r"Thorium\User Data", false),
    ("Yandex", r"Yandex\YandexBrowser\User Data", false),
    ("Opera", r"Opera Software\Opera Stable", true),
    ("Opera GX", r"Opera Software\Opera GX Stable", true),
];

/// Firefox-based browsers: (name, folder under %APPDATA% containing Profiles)
const FIREFOX: &[(&str, &str)] = &[
    ("Firefox", r"Mozilla\Firefox\Profiles"),
    ("Zen", r"zen\Profiles"),
    ("LibreWolf", r"librewolf\Profiles"),
    ("Waterfox", r"Waterfox\Profiles"),
    ("Floorp", r"Floorp\Profiles"),
];

fn env_dir(var: &str) -> Option<PathBuf> {
    std::env::var_os(var).map(PathBuf::from)
}

fn is_ext_id(s: &str) -> bool {
    s.len() == 32 && s.bytes().all(|b| (b'a'..=b'p').contains(&b))
}

fn count_extensions(profile: &Path) -> usize {
    std::fs::read_dir(profile.join("Extensions"))
        .map(|rd| rd.flatten().filter(|e| is_ext_id(&e.file_name().to_string_lossy())).count())
        .unwrap_or(0)
}

/// "Name — account" (or folder name), so several profiles of one browser can be told apart.
fn chromium_profile_name(profile: &Path) -> String {
    let dir = profile.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
    let prefs = std::fs::read(profile.join("Preferences"))
        .ok()
        .and_then(|b| serde_json::from_slice::<serde_json::Value>(&b).ok());
    let Some(p) = prefs else { return dir };
    let name = p["profile"]["name"].as_str().unwrap_or("").to_string();
    let account = p["account_info"][0]["email"].as_str().unwrap_or("").to_string();
    let detail = if account.is_empty() { dir } else { account };
    if name.is_empty() { detail } else { format!("{name} — {detail}") }
}

fn chromium_source(browser: &str, profile: &Path) -> Option<Source> {
    let bookmarks = profile.join("Bookmarks").exists();
    let history = profile.join("History").exists();
    if !bookmarks && !history {
        return None;
    }
    Some(Source {
        id: profile.to_string_lossy().to_string(),
        browser: browser.to_string(),
        profile: chromium_profile_name(profile),
        kind: "chromium",
        bookmarks,
        history,
        extensions: count_extensions(profile),
    })
}

/// Profiles inside a Chromium "User Data" folder (or a profile folder itself).
fn chromium_profiles(browser: &str, root: &Path) -> Vec<Source> {
    if let Some(s) = chromium_source(browser, root) {
        return vec![s];
    }
    let mut out = Vec::new();
    if let Ok(rd) = std::fs::read_dir(root) {
        for e in rd.flatten() {
            let name = e.file_name().to_string_lossy().to_string();
            if name == "Default" || name.starts_with("Profile ") {
                if let Some(s) = chromium_source(browser, &e.path()) {
                    out.push(s);
                }
            }
        }
    }
    out.sort_by(|a, b| a.id.cmp(&b.id));
    out
}

fn firefox_profiles(browser: &str, root: &Path) -> Vec<Source> {
    let mut out = Vec::new();
    let mut push = |p: PathBuf| {
        if p.join("places.sqlite").exists() {
            let dir = p.file_name().map(|s| s.to_string_lossy().to_string()).unwrap_or_default();
            let profile = dir.split_once('.').map(|(_, n)| n.to_string()).unwrap_or(dir);
            out.push(Source {
                id: p.to_string_lossy().to_string(),
                browser: browser.to_string(),
                profile,
                kind: "firefox",
                bookmarks: true,
                history: true,
                extensions: 0,
            });
        }
    };
    if root.join("places.sqlite").exists() {
        push(root.to_path_buf());
    } else if let Ok(rd) = std::fs::read_dir(root) {
        for e in rd.flatten() {
            push(e.path());
        }
    }
    out
}

/// Finds browsers installed for this user.
pub fn detect() -> Vec<Source> {
    let local = env_dir("LOCALAPPDATA");
    let roaming = env_dir("APPDATA");
    let mut out: Vec<Source> = Vec::new();
    for (name, rel, is_roaming) in CHROMIUM {
        let base = if *is_roaming { &roaming } else { &local };
        if let Some(base) = base {
            let root = base.join(rel);
            if root.exists() {
                for s in chromium_profiles(name, &root) {
                    if !out.iter().any(|o| o.id == s.id) {
                        out.push(s);
                    }
                }
            }
        }
    }
    if let Some(roaming) = &roaming {
        for (name, rel) in FIREFOX {
            let root = roaming.join(rel);
            if root.exists() {
                out.extend(firefox_profiles(name, &root));
            }
        }
    }
    out
}

/// Recognizes a folder the user picked by hand.
pub fn detect_dir(path: &Path) -> Vec<Source> {
    let mut v = firefox_profiles("Firefox-based browser", path);
    if v.is_empty() {
        v = chromium_profiles("Chromium-based browser", path);
    }
    v
}

/// Copies a database (and its journal files) so it can be read while the browser is open.
fn copy_db(src: &Path, name: &str) -> Result<PathBuf, String> {
    let tmp = data_dir().join("import-tmp");
    let _ = std::fs::create_dir_all(&tmp);
    let dst = tmp.join(name);
    std::fs::copy(src, &dst).map_err(|e| format!("could not read {} ({e}). Close that browser and try again.", src.display()))?;
    for suffix in ["-wal", "-journal"] {
        let s = PathBuf::from(format!("{}{suffix}", src.display()));
        let d = PathBuf::from(format!("{}{suffix}", dst.display()));
        let _ = std::fs::remove_file(&d);
        if s.exists() {
            let _ = std::fs::copy(&s, &d);
        }
    }
    Ok(dst)
}

fn cleanup_tmp() {
    let _ = std::fs::remove_dir_all(data_dir().join("import-tmp"));
}

/// Chromium time (microseconds since 1601) -> unix ms.
fn chrome_time(us: i64) -> u64 {
    let ms = us / 1000 - 11_644_473_600_000;
    if ms > 0 { ms as u64 } else { 0 }
}

fn chromium_bookmarks(profile: &Path, out: &mut Vec<Bookmark>) -> Result<(), String> {
    let bytes = std::fs::read(profile.join("Bookmarks")).map_err(|e| format!("bookmarks: {e}"))?;
    let v: serde_json::Value = serde_json::from_slice(&bytes).map_err(|e| format!("bookmarks: {e}"))?;
    fn walk(node: &serde_json::Value, folder: &str, out: &mut Vec<Bookmark>) {
        match node["type"].as_str() {
            Some("url") => {
                let url = node["url"].as_str().unwrap_or("");
                if url.starts_with("http") || url.starts_with("file:") {
                    let ts = node["date_added"].as_str().and_then(|s| s.parse::<i64>().ok()).map(chrome_time).filter(|t| *t > 0).unwrap_or_else(now_ms);
                    out.push(Bookmark {
                        url: url.to_string(),
                        title: node["name"].as_str().unwrap_or("").to_string(),
                        ts,
                        folder: folder.to_string(),
                    });
                }
            }
            _ => {
                let name = node["name"].as_str().unwrap_or("");
                let path = if folder.is_empty() { name.to_string() } else { format!("{folder} / {name}") };
                if let Some(children) = node["children"].as_array() {
                    for c in children {
                        walk(c, &path, out);
                    }
                }
            }
        }
    }
    for (key, label) in [("bookmark_bar", "Bookmarks bar"), ("other", "Other bookmarks"), ("synced", "Mobile bookmarks")] {
        let root = &v["roots"][key];
        if let Some(children) = root["children"].as_array() {
            for c in children {
                walk(c, label, out);
            }
        }
    }
    Ok(())
}

fn chromium_history(profile: &Path, out: &mut Vec<HistItem>) -> Result<(), String> {
    let db = copy_db(&profile.join("History"), "History")?;
    let conn = rusqlite::Connection::open_with_flags(&db, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY)
        .map_err(|e| format!("history: {e}"))?;
    let mut stmt = conn
        .prepare("SELECT url, title, visit_count, last_visit_time FROM urls WHERE hidden = 0 AND last_visit_time > 0 ORDER BY last_visit_time DESC LIMIT 25000")
        .map_err(|e| format!("history: {e}"))?;
    let rows = stmt
        .query_map([], |r| {
            Ok(HistItem {
                url: r.get::<_, String>(0)?,
                title: r.get::<_, Option<String>>(1)?.unwrap_or_default(),
                visits: r.get::<_, i64>(2)?.max(1) as u32,
                ts: chrome_time(r.get::<_, i64>(3)?),
            })
        })
        .map_err(|e| format!("history: {e}"))?;
    out.extend(rows.flatten().filter(|h| h.url.starts_with("http") && h.ts > 0));
    Ok(())
}

fn chromium_extensions(profile: &Path, out: &mut Vec<(String, &'static str)>) {
    let Ok(rd) = std::fs::read_dir(profile.join("Extensions")) else { return };
    for e in rd.flatten() {
        let id = e.file_name().to_string_lossy().to_string();
        if !is_ext_id(&id) {
            continue;
        }
        // Newest version folder holds the manifest; its update_url tells us the store.
        let Some(version) = std::fs::read_dir(e.path()).ok().and_then(|v| v.flatten().map(|d| d.path()).max()) else { continue };
        let Some(m) = std::fs::read_to_string(version.join("manifest.json"))
            .ok()
            .and_then(|t| serde_json::from_str::<serde_json::Value>(t.trim_start_matches('\u{feff}')).ok())
        else {
            continue;
        };
        let update = m["update_url"].as_str().unwrap_or("");
        let store = if update.contains("edge.microsoft.com") {
            "edge"
        } else if update.contains("google.com") {
            "chrome"
        } else {
            continue; // built-in or self-hosted extension
        };
        out.push((id, store));
    }
}

fn firefox_data(profile: &Path, bookmarks: bool, history: bool, out: &mut Imported) -> Result<(), String> {
    let db = copy_db(&profile.join("places.sqlite"), "places.sqlite")?;
    let conn = rusqlite::Connection::open_with_flags(&db, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY)
        .map_err(|e| format!("places: {e}"))?;
    let us_to_ms = |us: i64| if us > 0 { (us / 1000) as u64 } else { now_ms() };
    if bookmarks {
        // Firefox keeps each tag as a folder under its tags root holding untitled copies of the
        // tagged bookmarks: those copies aren't bookmarks.
        let mut stmt = conn
            .prepare(
                "SELECT p.url, b.title, b.dateAdded, (SELECT f.title FROM moz_bookmarks f WHERE f.id = b.parent)
                 FROM moz_bookmarks b JOIN moz_places p ON p.id = b.fk WHERE b.type = 1
                 AND b.parent NOT IN (SELECT id FROM moz_bookmarks WHERE parent = (SELECT id FROM moz_bookmarks WHERE guid = 'tags________'))",
            )
            .map_err(|e| format!("bookmarks: {e}"))?;
        let rows = stmt
            .query_map([], |r| {
                Ok(Bookmark {
                    url: r.get::<_, String>(0)?,
                    title: r.get::<_, Option<String>>(1)?.unwrap_or_default(),
                    ts: us_to_ms(r.get::<_, Option<i64>>(2)?.unwrap_or(0)),
                    folder: r.get::<_, Option<String>>(3)?.unwrap_or_default(),
                })
            })
            .map_err(|e| format!("bookmarks: {e}"))?;
        out.bookmarks.extend(rows.flatten().filter(|b| b.url.starts_with("http")));
    }
    if history {
        let mut stmt = conn
            .prepare(
                "SELECT url, title, visit_count, last_visit_date FROM moz_places
                 WHERE last_visit_date IS NOT NULL AND hidden = 0 ORDER BY last_visit_date DESC LIMIT 25000",
            )
            .map_err(|e| format!("history: {e}"))?;
        let rows = stmt
            .query_map([], |r| {
                Ok(HistItem {
                    url: r.get::<_, String>(0)?,
                    title: r.get::<_, Option<String>>(1)?.unwrap_or_default(),
                    visits: r.get::<_, i64>(2)?.max(1) as u32,
                    ts: us_to_ms(r.get::<_, i64>(3)?),
                })
            })
            .map_err(|e| format!("history: {e}"))?;
        out.history.extend(rows.flatten().filter(|h| h.url.starts_with("http")));
    }
    Ok(())
}

/// Reads the chosen data from a profile folder. Runs on a background thread.
pub fn run(profile: &Path, kind: &str, bookmarks: bool, history: bool, extensions: bool) -> Imported {
    let mut out = Imported::default();
    if kind == "firefox" {
        if let Err(e) = firefox_data(profile, bookmarks, history, &mut out) {
            out.errors.push(e);
        }
    } else {
        if bookmarks && profile.join("Bookmarks").exists() {
            if let Err(e) = chromium_bookmarks(profile, &mut out.bookmarks) {
                out.errors.push(e);
            }
        }
        if history && profile.join("History").exists() {
            if let Err(e) = chromium_history(profile, &mut out.history) {
                out.errors.push(e);
            }
        }
        if extensions {
            chromium_extensions(profile, &mut out.extensions);
        }
    }
    cleanup_tmp();
    out
}

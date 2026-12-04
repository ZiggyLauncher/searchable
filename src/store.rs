//! On-disk state: settings, history, bookmarks, session, extension registry.

use std::collections::HashMap;
use std::path::PathBuf;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Mutex, OnceLock};
use std::time::Duration;

use serde::{Deserialize, Serialize};

use crate::util::{authority_of, data_dir, log, now_ms, write_atomic};

fn path(name: &str) -> PathBuf {
    data_dir().join(name)
}

fn backup_path(name: &str) -> PathBuf {
    data_dir().join(format!("{name}.bak"))
}

/// Files that keep a `.bak` copy of the previous good version.
const BACKED_UP: &[&str] = &["history.json", "bookmarks.json", "session.json"];

/// Loads a JSON file. A file that exists but cannot be parsed is set aside (never silently
/// replaced), and the backup is used instead.
fn load<T: for<'de> Deserialize<'de> + Default>(name: &str) -> T {
    let p = path(name);
    if let Ok(bytes) = std::fs::read(&p) {
        match serde_json::from_slice(&bytes) {
            Ok(v) => return v,
            Err(e) => {
                log(&format!("could not read {name}: {e}; keeping it as a .broken file"));
                let _ = std::fs::rename(&p, data_dir().join(format!("{name}.broken-{}", now_ms())));
            }
        }
    }
    std::fs::read(backup_path(name))
        .ok()
        .and_then(|b| serde_json::from_slice(&b).ok())
        .unwrap_or_default()
}

type Producer = Box<dyn FnOnce() -> Option<Vec<u8>> + Send>;

enum Job {
    Write(String, Producer),
    /// Deletes a file's `.bak` copy (after the writes queued before it).
    ForgetBackup(String),
    Flush(Sender<()>),
}

/// One background writer: saves never overlap, repeated saves of a file are coalesced,
/// and the UI thread never waits on the disk.
fn writer() -> &'static Mutex<Sender<Job>> {
    static W: OnceLock<Mutex<Sender<Job>>> = OnceLock::new();
    W.get_or_init(|| {
        let (tx, rx) = channel();
        std::thread::spawn(move || writer_loop(rx));
        Mutex::new(tx)
    })
}

fn writer_loop(rx: Receiver<Job>) {
    while let Ok(first) = rx.recv() {
        let mut jobs = vec![first];
        while let Ok(j) = rx.try_recv() {
            jobs.push(j);
        }
        let mut latest: Vec<(String, Producer)> = Vec::new();
        let mut forget: Vec<String> = Vec::new();
        let mut flushes = Vec::new();
        for j in jobs {
            match j {
                Job::Write(name, f) => {
                    latest.retain(|(n, _)| *n != name);
                    latest.push((name, f));
                }
                Job::ForgetBackup(name) => forget.push(name),
                Job::Flush(done) => flushes.push(done),
            }
        }
        for (name, produce) in latest {
            let Some(bytes) = produce() else { continue };
            let p = path(&name);
            // A file whose backup is to be forgotten (cleared data) gets no new backup either.
            if BACKED_UP.contains(&name.as_str()) && p.exists() && !forget.contains(&name) {
                let _ = std::fs::copy(&p, backup_path(&name));
            }
            if let Err(e) = write_atomic(&p, &bytes) {
                log(&format!("could not save {name}: {e}"));
            }
        }
        for name in forget {
            let _ = std::fs::remove_file(backup_path(&name));
        }
        for done in flushes {
            let _ = done.send(());
        }
    }
}

fn save<T: Serialize + Send + 'static>(name: &str, value: T) {
    let job = Job::Write(name.to_string(), Box::new(move || serde_json::to_vec(&value).ok()));
    if let Ok(w) = writer().lock() {
        let _ = w.send(job);
    }
}

/// Removes a file's backup copy once everything queued before is written (used after the user
/// clears data, so the old contents don't stay behind in the `.bak`).
pub fn forget_backup(name: &str) {
    if let Ok(w) = writer().lock() {
        let _ = w.send(Job::ForgetBackup(name.to_string()));
    }
}

/// Waits until everything queued so far is on disk (used on exit).
pub fn flush_all() {
    let (tx, rx) = channel();
    if let Ok(w) = writer().lock() {
        let _ = w.send(Job::Flush(tx));
    }
    let _ = rx.recv_timeout(Duration::from_secs(5));
}

#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(default)]
pub struct Settings {
    /// "system" | "light" | "dark"
    pub theme: String,
    pub search: String,
    /// "restore" | "newtab"
    pub startup: String,
    pub adblock: bool,
    pub adblock_off_sites: Vec<String>,
    /// Minutes before a background tab is put to sleep (0 = never).
    pub sleep_minutes: u32,
    /// Minutes before a background tab is fully unloaded (0 = never).
    pub discard_minutes: u32,
    pub passwords: bool,
    pub autofill: bool,
    /// "basic" | "balanced" | "strict"
    pub tracking: String,
    pub suggest_history: bool,
    /// Live suggestions from the search engine while typing.
    pub search_suggest: bool,
    pub bookmarks_bar: bool,
    /// Rounded "card" page area with a small margin.
    pub rounded_pages: bool,
    /// Tabs show the site's short name ("Discord") instead of the page title.
    pub tab_site_names: bool,
    /// Where bookmarks live when shown: "left" / "right" sidebar or "top" bar.
    pub bookmarks_side: String,
    /// Alt+click on a link previews it in a floating window (Glance).
    pub glance: bool,
    /// Microsoft SmartScreen checks of sites and downloads (holds uncommon downloads for review).
    pub smartscreen: bool,
    /// The real Chromium version under the browser engine, as learned from the engine:
    /// "<engine version> <Chromium version>" (kept so the next start knows it right away).
    pub engine_chromium: String,
}

impl Default for Settings {
    fn default() -> Self {
        Self {
            theme: "system".into(),
            search: "google".into(),
            startup: "restore".into(),
            adblock: true,
            adblock_off_sites: Vec::new(),
            sleep_minutes: 5,
            discard_minutes: 60,
            passwords: true,
            autofill: true,
            tracking: "balanced".into(),
            suggest_history: true,
            search_suggest: true,
            bookmarks_bar: true,
            rounded_pages: true,
            tab_site_names: true,
            bookmarks_side: "left".into(),
            glance: true,
            smartscreen: true,
            engine_chromium: String::new(),
        }
    }
}

impl Settings {
    pub fn load() -> Self {
        load("settings.json")
    }
    pub fn save(&self) {
        save("settings.json", self.clone())
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct HistItem {
    pub url: String,
    pub title: String,
    pub ts: u64,
    pub visits: u32,
}

const HISTORY_MAX: usize = 25_000;

#[derive(Default)]
pub struct History {
    pub items: Vec<HistItem>,
    index: HashMap<String, usize>,
    /// Lowercase (url, title) per item, kept in step with `items` for fast address bar matching.
    pub lc: Vec<(String, String)>,
    pub dirty: bool,
}

impl History {
    pub fn load() -> Self {
        let items: Vec<HistItem> = load("history.json");
        let mut h = History { items, ..Default::default() };
        h.reindex();
        h
    }

    fn reindex(&mut self) {
        self.index = self.items.iter().enumerate().map(|(i, it)| (it.url.clone(), i)).collect();
        self.lc = self.items.iter().map(|it| (it.url.to_lowercase(), it.title.to_lowercase())).collect();
    }

    /// Queues a save on the background writer (the UI thread never waits on disk).
    pub fn save_if_dirty(&mut self) {
        if self.dirty {
            self.dirty = false;
            save("history.json", self.items.clone());
        }
    }

    pub fn visit(&mut self, url: &str, title: &str) {
        let ts = now_ms();
        if let Some(&i) = self.index.get(url) {
            let it = &mut self.items[i];
            it.ts = ts;
            it.visits = it.visits.saturating_add(1);
            if !title.is_empty() && it.title != title {
                it.title = title.to_string();
                self.lc[i].1 = title.to_lowercase();
            }
        } else {
            self.index.insert(url.to_string(), self.items.len());
            self.lc.push((url.to_lowercase(), title.to_lowercase()));
            self.items.push(HistItem { url: url.to_string(), title: title.to_string(), ts, visits: 1 });
            if self.items.len() > HISTORY_MAX + 1000 {
                self.items.sort_by(|a, b| b.ts.cmp(&a.ts));
                self.items.truncate(HISTORY_MAX);
                self.reindex();
            }
        }
        self.dirty = true;
    }

    pub fn set_title(&mut self, url: &str, title: &str) {
        if let Some(&i) = self.index.get(url) {
            if self.items[i].title != title && !title.is_empty() {
                self.items[i].title = title.to_string();
                self.lc[i].1 = title.to_lowercase();
                self.dirty = true;
            }
        }
    }

    pub fn delete(&mut self, urls: &[String]) {
        self.items.retain(|it| !urls.contains(&it.url));
        self.reindex();
        self.dirty = true;
    }

    /// Adds imported entries (keeps the newest visit time and adds visit counts).
    pub fn merge(&mut self, items: Vec<HistItem>) -> usize {
        let mut added = 0;
        for it in items {
            if let Some(&i) = self.index.get(&it.url) {
                let e = &mut self.items[i];
                e.ts = e.ts.max(it.ts);
                e.visits = e.visits.saturating_add(it.visits);
                if e.title.is_empty() {
                    self.lc[i].1 = it.title.to_lowercase();
                    e.title = it.title;
                }
            } else {
                self.index.insert(it.url.clone(), self.items.len());
                self.lc.push((it.url.to_lowercase(), it.title.to_lowercase()));
                self.items.push(it);
                added += 1;
            }
        }
        if self.items.len() > HISTORY_MAX {
            self.items.sort_by(|a, b| b.ts.cmp(&a.ts));
            self.items.truncate(HISTORY_MAX);
            self.reindex();
        }
        self.dirty = true;
        added
    }

    pub fn clear(&mut self) {
        self.items.clear();
        self.index.clear();
        self.lc.clear();
        self.dirty = true;
    }

    /// Most recent first, optionally filtered.
    pub fn query(&self, q: &str, limit: usize, before: u64) -> Vec<&HistItem> {
        let q = q.to_lowercase();
        let terms: Vec<&str> = q.split_whitespace().collect();
        let mut v: Vec<&HistItem> = self
            .items
            .iter()
            .filter(|it| before == 0 || it.ts < before)
            .filter(|it| {
                terms.is_empty() || {
                    let hay = format!("{} {}", it.url.to_lowercase(), it.title.to_lowercase());
                    terms.iter().all(|t| hay.contains(t))
                }
            })
            .collect();
        v.sort_by(|a, b| b.ts.cmp(&a.ts));
        v.truncate(limit);
        v
    }

    /// Most visited sites (one entry per host) for the new tab page.
    pub fn top_sites(&self, n: usize) -> Vec<(String, String)> {
        let mut by_host: HashMap<String, (u32, &HistItem)> = HashMap::new();
        for it in &self.items {
            if !(it.url.starts_with("http://") || it.url.starts_with("https://")) {
                continue;
            }
            // One tile per site and port (localhost:3000 and localhost:8080 are different sites).
            let host = authority_of(&it.url);
            let e = by_host.entry(host).or_insert((0, it));
            e.0 += it.visits;
            if it.url.len() < e.1.url.len() {
                e.1 = it;
            }
        }
        let mut v: Vec<(u32, &HistItem)> = by_host.into_values().collect();
        v.sort_by(|a, b| b.0.cmp(&a.0));
        v.into_iter()
            .take(n)
            .map(|(_, it)| {
                let host = authority_of(&it.url);
                let origin = format!("{}://{}/", if it.url.starts_with("https") { "https" } else { "http" }, host);
                let name = host.strip_prefix("www.").unwrap_or(&host).to_string();
                (origin, name)
            })
            .collect()
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct Bookmark {
    pub url: String,
    pub title: String,
    pub ts: u64,
    #[serde(default)]
    pub folder: String,
}

#[derive(Default)]
pub struct Bookmarks {
    pub items: Vec<Bookmark>,
    /// Bumped on every change (used to refresh the bookmarks bar).
    pub rev: std::cell::Cell<u64>,
}

impl Bookmarks {
    pub fn load() -> Self {
        Bookmarks { items: load("bookmarks.json"), rev: Default::default() }
    }
    pub fn save(&self) {
        self.rev.set(self.rev.get() + 1);
        save("bookmarks.json", self.items.clone())
    }
    pub fn contains(&self, url: &str) -> bool {
        self.items.iter().any(|b| b.url == url)
    }
    /// Puts the imported bookmarks with new addresses on top, in their order (of repeats, the
    /// last one is kept); returns how many. One pass: a large collection must not freeze the
    /// window. Not saved.
    pub fn add_imported(&mut self, imported: Vec<Bookmark>) -> usize {
        let mut seen: std::collections::HashSet<String> = self.items.iter().map(|b| b.url.clone()).collect();
        let mut new: Vec<Bookmark> = imported.into_iter().rev().filter(|b| seen.insert(b.url.clone())).collect();
        new.reverse();
        let n = new.len();
        new.append(&mut self.items);
        self.items = new;
        n
    }
    /// Adds or removes; returns the new state.
    pub fn toggle(&mut self, url: &str, title: &str) -> bool {
        if self.contains(url) {
            self.items.retain(|b| b.url != url);
            self.save();
            false
        } else {
            self.items.push(Bookmark { url: url.into(), title: title.into(), ts: now_ms(), folder: "Bookmarks bar".into() });
            self.save();
            true
        }
    }
}

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct SessTab {
    pub url: String,
    pub title: String,
    /// Account the tab belongs to (empty: the window's).
    #[serde(default)]
    pub profile: String,
    #[serde(default)]
    pub favicon: String,
}

#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct SessWindow {
    pub tabs: Vec<SessTab>,
    pub active: usize,
    #[serde(default)]
    pub maximized: bool,
    #[serde(default)]
    pub rect: Option<(i32, i32, i32, i32)>,
    /// Account (browser profile) the window belongs to; empty means the main one.
    #[serde(default)]
    pub profile: String,
}

/// An account: its own Google sign-in, cookies, passwords and extensions.
#[derive(Serialize, Deserialize, Clone, Debug, Default)]
pub struct Profile {
    pub id: String,
    pub name: String,
    #[serde(default)]
    pub email: String,
    #[serde(default)]
    pub photo: String,
    /// Name chosen by the user (not replaced by the Google account name).
    #[serde(default)]
    pub custom_name: bool,
    /// Accent color of the account (avatar background, tab dot).
    #[serde(default)]
    pub color: String,
    /// Picture chosen by the user (data URL); shown instead of the Google photo.
    #[serde(default)]
    pub picture: String,
}

pub const ACCOUNT_COLORS: &[&str] = &["#6e6e73", "#e5484d", "#f76b15", "#e2a336", "#30a46c", "#0090ff", "#8e4ec6", "#d6409f"];

pub fn load_profiles() -> Vec<Profile> {
    let mut v: Vec<Profile> = load("profiles.json");
    if !v.iter().any(|p| p.id == "main") {
        v.insert(0, Profile { id: "main".into(), name: "You".into(), ..Default::default() });
    }
    for (i, p) in v.iter_mut().enumerate() {
        if p.color.is_empty() {
            p.color = ACCOUNT_COLORS[i % ACCOUNT_COLORS.len()].to_string();
        }
    }
    v
}

pub fn save_profiles(v: &[Profile]) {
    save("profiles.json", v.to_vec())
}

/// A file downloaded by the user (the list shown in the downloads panel).
#[derive(Serialize, Deserialize, Clone, Debug, Default)]
#[serde(default)]
pub struct Download {
    pub id: u64,
    pub url: String,
    pub path: String,
    pub total: i64,
    pub received: i64,
    /// "progress" | "paused" | "done" | "failed" | "cancelled"
    pub state: String,
    pub ts: u64,
    /// Why it failed, in words ("Network error"); empty otherwise.
    pub reason: String,
    /// From a private window: shown there, never saved.
    #[serde(skip)]
    pub private: bool,
}

pub fn load_downloads() -> Vec<Download> {
    load("downloads.json")
}

pub fn save_downloads(v: &[Download]) {
    save("downloads.json", v.to_vec())
}

/// Accounts removed by the user; their data folders are deleted at the next start.
/// Site icon URL per host, remembered from visited pages.
pub fn load_favicons() -> HashMap<String, String> {
    load("favicons.json")
}

pub fn save_favicons(v: &HashMap<String, String>) {
    save("favicons.json", v.clone())
}

/// Short site names learned from pages (host -> "Discord").
pub fn load_site_names() -> HashMap<String, String> {
    load("sites.json")
}

pub fn save_site_names(v: &HashMap<String, String>) {
    save("sites.json", v.clone())
}

pub fn load_removed_profiles() -> Vec<String> {
    load("profiles-removed.json")
}

pub fn save_removed_profiles(v: &[String]) {
    save("profiles-removed.json", v.to_vec())
}

pub fn load_session() -> Vec<SessWindow> {
    load("session.json")
}

pub fn save_session(s: &[SessWindow]) {
    save("session.json", s.to_vec())
}

/// Browsing data cleared while an account wasn't open: account id -> what to clear (engine
/// data kinds), done the next time that account's data is opened.
pub fn load_pending_clear() -> HashMap<String, i32> {
    load("pending-clear.json")
}

pub fn save_pending_clear(v: &HashMap<String, i32>) {
    save("pending-clear.json", v.clone())
}

/// Extensions we installed ourselves: id -> folder.
pub fn load_ext_registry() -> HashMap<String, String> {
    load("extensions.json")
}

pub fn save_ext_registry(r: &HashMap<String, String>) {
    save("extensions.json", r.clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bm(url: &str, title: &str) -> Bookmark {
        Bookmark { url: url.into(), title: title.into(), ts: 0, folder: String::new() }
    }

    #[test]
    fn import_merge_keeps_the_old_order() {
        let existing = vec![bm("https://e/1", "e1"), bm("https://x/dup", "existing")];
        let imported = vec![bm("https://a/", "a1"), bm("https://x/dup", "imp"), bm("https://b/", "b"), bm("https://a/", "a2"), bm("https://c/", "c")];
        // The way it was done before: one at a time, each checked against everything.
        let mut old = Bookmarks { items: existing.clone(), rev: Default::default() };
        let mut n_old = 0;
        for b in imported.clone().into_iter().rev() {
            if !old.contains(&b.url) {
                old.items.insert(0, b);
                n_old += 1;
            }
        }
        let mut new = Bookmarks { items: existing, rev: Default::default() };
        let n_new = new.add_imported(imported);
        let titles = |b: &Bookmarks| b.items.iter().map(|x| x.title.clone()).collect::<Vec<_>>();
        assert_eq!(n_new, n_old);
        assert_eq!(titles(&new), titles(&old));
        assert_eq!(titles(&new), ["b", "a2", "c", "e1", "existing"]);
    }
}

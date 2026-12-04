//! Chrome extension support helpers: install from the Chrome Web Store (CRX), read manifests,
//! pick unpacked folders. Loading into the engine is done by WebView2 (AddBrowserExtension).

use std::io::{Cursor, Read};
use std::path::{Path, PathBuf};
use std::time::Duration;

use base64::Engine as _;
use sha2::{Digest, Sha256};
use windows::Win32::Foundation::HWND;
use windows::Win32::System::Com::{CLSCTX_INPROC_SERVER, CoCreateInstance, CoTaskMemFree};
use windows::Win32::UI::Shell::{
    FOS_FORCEFILESYSTEM, FOS_PICKFOLDERS, FileOpenDialog, IFileOpenDialog, SIGDN_FILESYSPATH,
};
use windows::core::w;

use crate::bg::{self, BgMsg};
use crate::util::data_dir;

/// In the engine every page view is its own one-tab window, so an extension's "active tab in the
/// current window" is its own popup. This shim (run in the extension's background worker and in
/// its popup) answers such queries with the page the user is actually looking at: the popup knows
/// it from Searchable (`__sbActiveHint`), and the background worker asks the open popup.
pub const TABS_SHIM: &str = r#"(()=>{try{if(globalThis.__sbTabsShim)return;globalThis.__sbTabsShim=1;
const C=globalThis.chrome,T=C&&C.tabs;if(!T||!T.query||!C.runtime)return;const q0=T.query.bind(T);
const orig=q=>new Promise((res,rej)=>{try{q0(q,r=>{const e=C.runtime.lastError;if(e)rej(e);else res(r||[]);});}catch(x){rej(x);}});
let popupUrl=null;try{const mf=C.runtime.getManifest(),pp=(mf.action||mf.browser_action||{}).default_popup;if(pp)popupUrl=C.runtime.getURL(pp).split(/[?#]/)[0];}catch(_){}
const base=u=>String(u||'').split(/[?#]/)[0];
const isPage=typeof document!=='undefined';let selfId=null;
const own=t=>(selfId!==null&&t.id===selfId)||(!!t.url&&base(t.url)===popupUrl);
async function real(q){let hint=globalThis.__sbActiveHint;
if(!hint&&!isPage){try{hint=await C.runtime.sendMessage({__sbActiveTab:1});}catch(_){}}
const rest=Object.assign({},q);for(const k of ['active','currentWindow','lastFocusedWindow','windowId','windowType','index','highlighted'])delete rest[k];
const raw=await orig(rest);if(!raw.some(t=>t.url))return null;const all=raw.filter(t=>!own(t));
if(hint&&hint.url){const m=all.filter(t=>t.url===hint.url);if(m.length)return m.sort((a,b)=>(b.lastAccessed||0)-(a.lastAccessed||0))[0];
const n=all.filter(t=>hint.title&&t.title===hint.title);return n[0]||'none';}
return all.sort((a,b)=>(b.lastAccessed||0)-(a.lastAccessed||0))[0]||null;}
T.query=function(q,cb){const p=(async()=>{if(isPage&&selfId===null&&T.getCurrent){try{const c=await T.getCurrent();if(c)selfId=c.id;}catch(_){}}
const r=await orig(q||{});
if(q&&q.active&&(r.length===0||r.every(own))){const t=await real(q);if(t==='none')return [];return t?[t]:r;}return r;})();
if(typeof cb==='function'){p.then(cb,()=>cb([]));return;}return p;};
if(isPage&&globalThis.__sbActiveHint&&C.runtime.onMessage)C.runtime.onMessage.addListener((m,_s,reply)=>{if(m&&m.__sbActiveTab){reply(globalThis.__sbActiveHint);}});
}catch(_){}})();"#;

const SHIM_MARK: &str = "/*searchable:tabs-shim:3*/";
/// Markers of earlier shim versions (replaced by the current one).
const OLD_MARKS: &[&str] = &["/*searchable:tabs-shim:1*/", "/*searchable:tabs-shim:2*/"];

/// Adds [`TABS_SHIM`] to the start of an installed extension's background script. Returns true
/// when files were changed (the extension then needs to be reloaded once).
pub fn ensure_shim(dir: &Path) -> bool {
    let mp = dir.join("manifest.json");
    let Ok(text) = std::fs::read_to_string(&mp) else { return false };
    let Ok(mut m) = serde_json::from_str::<serde_json::Value>(text.trim_start_matches('\u{feff}')) else { return false };
    let shim = format!("{SHIM_MARK}\n{TABS_SHIM}\n");
    if let Some(sw) = m["background"]["service_worker"].as_str() {
        let rel = sw.trim_start_matches('/');
        if rel.contains("..") || rel.contains(':') {
            return false;
        }
        let path = dir.join(rel);
        let Ok(bytes) = std::fs::read(&path) else { return false };
        let text = String::from_utf8_lossy(&bytes);
        let mut orig = text.trim_start_matches('\u{feff}');
        let body = orig.strip_prefix("\"use strict\";\n").unwrap_or(orig);
        if body.starts_with(SHIM_MARK) {
            return false;
        }
        // An older shim is taken out (it ends at its first "}catch(_){}})();" line).
        if OLD_MARKS.iter().any(|m| body.starts_with(m)) {
            match body.find("}catch(_){}})();\n") {
                Some(i) => orig = &body[i + "}catch(_){}})();\n".len()..],
                None => return false,
            }
        }
        // Keep a leading "use strict" directive effective for the original code.
        let t = orig.trim_start();
        let strict = t.starts_with("\"use strict\"") || t.starts_with("'use strict'");
        let out = format!("{}{shim}{orig}", if strict { "\"use strict\";\n" } else { "" });
        return std::fs::write(&path, out).is_ok();
    }
    if let Some(list) = m["background"]["scripts"].as_array() {
        if list.iter().any(|v| v.as_str() == Some("__searchable_shim.js")) {
            // Already listed: just keep the file current.
            let path = dir.join("__searchable_shim.js");
            if std::fs::read_to_string(&path).map(|t| t == shim).unwrap_or(false) {
                return false;
            }
            return std::fs::write(path, &shim).is_ok();
        }
        if std::fs::write(dir.join("__searchable_shim.js"), &shim).is_err() {
            return false;
        }
        let mut list = list.clone();
        list.insert(0, "__searchable_shim.js".into());
        m["background"]["scripts"] = list.into();
        return std::fs::write(&mp, serde_json::to_vec_pretty(&m).unwrap_or_default()).is_ok();
    }
    false
}

pub fn ext_root() -> PathBuf {
    let d = data_dir().join("extensions");
    let _ = std::fs::create_dir_all(&d);
    d
}

/// Finds a Chrome Web Store extension id (32 chars a-p) in a URL or text.
pub fn parse_store_id(text: &str) -> Option<String> {
    let b = text.as_bytes();
    let mut run = 0usize;
    for (i, c) in b.iter().enumerate() {
        if (b'a'..=b'p').contains(c) {
            run += 1;
            if run == 32 {
                let start = i + 1 - 32;
                let after_ok = b.get(i + 1).map(|n| !(b'a'..=b'z').contains(n)).unwrap_or(true);
                let before_ok = start == 0 || !(b'a'..=b'z').contains(&b[start - 1]);
                if after_ok && before_ok {
                    return Some(text[start..=i].to_string());
                }
            }
        } else {
            run = 0;
        }
    }
    None
}

pub fn is_store_page(url: &str) -> Option<String> {
    let u = url.to_ascii_lowercase();
    if u.starts_with("https://microsoftedge.microsoft.com/addons/detail/") {
        let path = u.split(['?', '#']).next().unwrap_or("");
        return path.rsplit('/').find(|s| !s.is_empty()).and_then(parse_store_id).map(|id| format!("edge:{id}"));
    }
    if u.starts_with("https://chromewebstore.google.com/detail/")
        || u.starts_with("https://chrome.google.com/webstore/detail/")
    {
        let path = u.split(['?', '#']).next().unwrap_or("");
        return path.rsplit('/').find(|s| !s.is_empty()).and_then(parse_store_id);
    }
    None
}

pub fn spawn_store_install(id: String, prodversion: String, store: &'static str) {
    std::thread::spawn(move || {
        let r = download_and_unpack(&id, &prodversion, store);
        bg::send(BgMsg::ExtDownloaded(r));
    });
}

fn download_and_unpack(id: &str, prodversion: &str, store: &str) -> Result<PathBuf, String> {
    let ver = if prodversion.is_empty() { "130.0.0.0" } else { prodversion };
    let url = if store == "edge" {
        format!("https://edge.microsoft.com/extensionwebstorebase/v1/crx?response=redirect&prodversion={ver}&x=id%3D{id}%26installsource%3Dondemand%26uc")
    } else {
        format!("https://clients2.google.com/service/update2/crx?response=redirect&prodversion={ver}&acceptformat=crx2,crx3&x=id%3D{id}%26uc")
    };
    let agent: ureq::Agent = ureq::Agent::config_builder()
        .timeout_global(Some(Duration::from_secs(120)))
        .build()
        .into();
    let mut resp = agent.get(&url).call().map_err(|e| format!("Download failed: {e}"))?;
    let bytes = resp
        .body_mut()
        .with_config()
        .limit(200 * 1024 * 1024)
        .read_to_vec()
        .map_err(|e| format!("Download failed: {e}"))?;
    install_crx(id, &bytes)
}

fn read_varint(b: &[u8], i: &mut usize) -> Option<u64> {
    let mut v = 0u64;
    let mut shift = 0;
    while *i < b.len() && shift < 64 {
        let byte = b[*i];
        *i += 1;
        v |= ((byte & 0x7f) as u64) << shift;
        if byte & 0x80 == 0 {
            return Some(v);
        }
        shift += 7;
    }
    None
}

/// Length-delimited protobuf fields as (field number, bytes).
fn pb_fields(b: &[u8]) -> Vec<(u64, &[u8])> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let Some(key) = read_varint(b, &mut i) else { break };
        let (field, wt) = (key >> 3, key & 7);
        match wt {
            0 => {
                if read_varint(b, &mut i).is_none() {
                    break;
                }
            }
            1 => i += 8,
            2 => {
                let Some(len) = read_varint(b, &mut i) else { break };
                let end = i.saturating_add(len as usize);
                if end > b.len() {
                    break;
                }
                out.push((field, &b[i..end]));
                i = end;
            }
            5 => i += 4,
            _ => break,
        }
    }
    out
}

fn id_from_key(key: &[u8]) -> String {
    let hash = Sha256::digest(key);
    hash[..16]
        .iter()
        .flat_map(|b| [b >> 4, b & 0xf])
        .map(|n| (b'a' + n) as char)
        .collect()
}

/// Returns (zip bytes, public key matching the id).
fn split_crx<'a>(id: &str, b: &'a [u8]) -> Result<(&'a [u8], Option<Vec<u8>>), String> {
    if b.len() < 16 || &b[0..4] != b"Cr24" {
        // Some mirrors serve a plain zip.
        if b.starts_with(b"PK") {
            return Ok((b, None));
        }
        return Err("Not a valid extension package".into());
    }
    let version = u32::from_le_bytes(b[4..8].try_into().unwrap());
    match version {
        3 => {
            let hlen = u32::from_le_bytes(b[8..12].try_into().unwrap()) as usize;
            let header = b.get(12..12 + hlen).ok_or("Corrupt package header")?;
            let mut key = None;
            for (field, proof) in pb_fields(header) {
                if field == 2 || field == 3 {
                    for (f, pk) in pb_fields(proof) {
                        if f == 1 && id_from_key(pk) == id {
                            key = Some(pk.to_vec());
                        }
                    }
                }
            }
            Ok((&b[12 + hlen..], key))
        }
        2 => {
            let klen = u32::from_le_bytes(b[8..12].try_into().unwrap()) as usize;
            let slen = u32::from_le_bytes(b[12..16].try_into().unwrap()) as usize;
            let key = b.get(16..16 + klen).ok_or("Corrupt package")?.to_vec();
            let start = 16 + klen + slen;
            Ok((b.get(start..).ok_or("Corrupt package")?, Some(key)))
        }
        _ => Err(format!("Unsupported package version {version}")),
    }
}

fn install_crx(id: &str, bytes: &[u8]) -> Result<PathBuf, String> {
    let (zip_bytes, key) = split_crx(id, bytes)?;
    let target = ext_root().join(id);
    let _ = std::fs::remove_dir_all(&target);
    std::fs::create_dir_all(&target).map_err(|e| e.to_string())?;
    let mut zip = zip::ZipArchive::new(Cursor::new(zip_bytes)).map_err(|e| format!("Bad package: {e}"))?;
    for i in 0..zip.len() {
        let mut f = zip.by_index(i).map_err(|e| e.to_string())?;
        // Reject absolute paths / ".." (zip-slip).
        let Some(rel) = f.enclosed_name() else { continue };
        let out = target.join(rel);
        if f.is_dir() {
            let _ = std::fs::create_dir_all(&out);
            continue;
        }
        if let Some(parent) = out.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        let mut buf = Vec::with_capacity(f.size() as usize);
        f.read_to_end(&mut buf).map_err(|e| e.to_string())?;
        std::fs::write(&out, &buf).map_err(|e| e.to_string())?;
    }
    // Keep the Web Store id by embedding the public key into the manifest.
    let manifest_path = target.join("manifest.json");
    let text = std::fs::read_to_string(&manifest_path).map_err(|_| "Package has no manifest.json".to_string())?;
    let mut manifest: serde_json::Value =
        serde_json::from_str(text.trim_start_matches('\u{feff}')).map_err(|e| format!("Bad manifest: {e}"))?;
    if let (Some(key), Some(obj)) = (key, manifest.as_object_mut()) {
        if !obj.contains_key("key") {
            obj.insert("key".into(), base64::engine::general_purpose::STANDARD.encode(key).into());
            let _ = std::fs::write(&manifest_path, serde_json::to_vec_pretty(&manifest).unwrap_or_default());
        }
    }
    // Chrome ignores _metadata; WebView2 may reject it - remove it.
    let _ = std::fs::remove_dir_all(target.join("_metadata"));
    ensure_shim(&target);
    Ok(target)
}

#[derive(Default, Clone, Debug)]
pub struct ExtInfo {
    pub name: String,
    pub popup: Option<String>,
    pub options: Option<String>,
    pub icon: Option<String>,
}

fn localize(dir: &Path, manifest: &serde_json::Value, s: &str) -> String {
    let Some(key) = s.strip_prefix("__MSG_").and_then(|k| k.strip_suffix("__")) else {
        return s.to_string();
    };
    let key = key.to_lowercase();
    let default = manifest["default_locale"].as_str().unwrap_or("en");
    for loc in [default, "en", "en_US"] {
        let p = dir.join("_locales").join(loc).join("messages.json");
        if let Ok(t) = std::fs::read_to_string(&p) {
            if let Ok(v) = serde_json::from_str::<serde_json::Value>(t.trim_start_matches('\u{feff}')) {
                if let Some(obj) = v.as_object() {
                    for (k, m) in obj {
                        if k.to_lowercase() == key {
                            if let Some(msg) = m["message"].as_str() {
                                return msg.to_string();
                            }
                        }
                    }
                }
            }
        }
    }
    s.to_string()
}

fn pick_icon(v: &serde_json::Value) -> Option<String> {
    match v {
        serde_json::Value::String(s) => Some(s.clone()),
        serde_json::Value::Object(m) => {
            let mut best: Option<(u32, String)> = None;
            for (k, p) in m {
                let size: u32 = k.parse().unwrap_or(0);
                let Some(p) = p.as_str() else { continue };
                let score = if size >= 32 { 1000 - size.min(999) } else { size };
                if best.as_ref().map(|(s, _)| score > *s).unwrap_or(true) {
                    best = Some((score, p.to_string()));
                }
            }
            best.map(|(_, p)| p)
        }
        _ => None,
    }
}

pub fn read_info(dir: &Path) -> ExtInfo {
    let Ok(text) = std::fs::read_to_string(dir.join("manifest.json")) else {
        return ExtInfo::default();
    };
    let Ok(m) = serde_json::from_str::<serde_json::Value>(text.trim_start_matches('\u{feff}')) else {
        return ExtInfo::default();
    };
    let name = localize(dir, &m, m["name"].as_str().unwrap_or(""));
    let action = if m["action"].is_object() {
        &m["action"]
    } else if m["browser_action"].is_object() {
        &m["browser_action"]
    } else {
        &m["page_action"]
    };
    let popup = action["default_popup"].as_str().filter(|s| !s.is_empty()).map(|s| s.trim_start_matches('/').to_string());
    let options = m["options_ui"]["page"]
        .as_str()
        .or(m["options_page"].as_str())
        .map(|s| s.trim_start_matches('/').to_string());
    let icon_rel = pick_icon(&m["icons"]).or_else(|| pick_icon(&action["default_icon"]));
    let icon = icon_rel.and_then(|rel| {
        let p = dir.join(rel.trim_start_matches('/'));
        let bytes = std::fs::read(&p).ok()?;
        if bytes.len() > 512 * 1024 {
            return None;
        }
        let mime = if rel.ends_with(".svg") { "image/svg+xml" } else { "image/png" };
        Some(format!("data:{mime};base64,{}", base64::engine::general_purpose::STANDARD.encode(bytes)))
    });
    ExtInfo { name, popup, options, icon }
}

/// Native folder picker (modal). Must be called outside of app state borrows.
pub fn pick_folder(owner: HWND) -> Option<PathBuf> {
    unsafe {
        let dlg: IFileOpenDialog = CoCreateInstance(&FileOpenDialog, None, CLSCTX_INPROC_SERVER).ok()?;
        let opts = dlg.GetOptions().ok()?;
        dlg.SetOptions(opts | FOS_PICKFOLDERS | FOS_FORCEFILESYSTEM).ok()?;
        let _ = dlg.SetTitle(w!("Choose an unpacked extension folder (contains manifest.json)"));
        dlg.Show(Some(owner)).ok()?;
        let item = dlg.GetResult().ok()?;
        let p = item.GetDisplayName(SIGDN_FILESYSPATH).ok()?;
        let s = p.to_string().ok();
        CoTaskMemFree(Some(p.0 as *const _));
        s.map(PathBuf::from)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shim_upgrade_replaces_the_old_one() {
        let dir = std::env::temp_dir().join(format!("searchable-shim-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("manifest.json"), r#"{"manifest_version":3,"background":{"service_worker":"sw.js"}}"#).unwrap();
        // An extension carrying the previous shim before its own (strict) code, as installed.
        let old = "/*searchable:tabs-shim:2*/\n(()=>{try{old();}catch(_){}})();\n";
        std::fs::write(dir.join("sw.js"), format!("\"use strict\";\n{old}\"use strict\";\noriginal();\n")).unwrap();
        assert!(ensure_shim(&dir), "the old shim is replaced");
        let out = std::fs::read_to_string(dir.join("sw.js")).unwrap();
        assert_eq!(out, format!("\"use strict\";\n{SHIM_MARK}\n{TABS_SHIM}\n\"use strict\";\noriginal();\n"));
        assert!(!ensure_shim(&dir), "nothing to do once current");
        // Code that isn't strict stays so.
        std::fs::write(dir.join("sw.js"), format!("{old}original();\n")).unwrap();
        assert!(ensure_shim(&dir));
        let out = std::fs::read_to_string(dir.join("sw.js")).unwrap();
        assert_eq!(out, format!("{SHIM_MARK}\n{TABS_SHIM}\noriginal();\n"));
        // The shim's only line ending like the end of a shim is its last one (what an upgrade cuts at).
        assert_eq!(format!("{TABS_SHIM}\n").matches("}catch(_){}})();\n").count(), 1);
        let _ = std::fs::remove_dir_all(&dir);
    }
}

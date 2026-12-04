//! Windows integration: registering as a browser the user can pick as default.
//! Only writes per-user keys (HKCU) and only when the user asks for it.

use windows::Win32::System::Registry::{
    HKEY, HKEY_CURRENT_USER, KEY_WRITE, REG_OPTION_NON_VOLATILE, REG_SZ, RegCloseKey, RegCreateKeyExW,
    RegSetValueExW,
};
use windows::Win32::UI::Shell::{SHCNE_ASSOCCHANGED, SHCNF_IDLIST, SHChangeNotify, ShellExecuteW};
use windows::Win32::UI::WindowsAndMessaging::SW_SHOWNORMAL;
use windows::core::{HSTRING, PCWSTR, w};

fn set(path: &str, name: Option<&str>, value: &str) -> bool {
    unsafe {
        let mut key = HKEY::default();
        if RegCreateKeyExW(
            HKEY_CURRENT_USER,
            &HSTRING::from(path),
            None,
            PCWSTR::null(),
            REG_OPTION_NON_VOLATILE,
            KEY_WRITE,
            None,
            &mut key,
            None,
        )
        .is_err()
        {
            return false;
        }
        let wide: Vec<u16> = value.encode_utf16().chain(std::iter::once(0)).collect();
        let bytes = std::slice::from_raw_parts(wide.as_ptr() as *const u8, wide.len() * 2);
        let name_h = name.map(HSTRING::from);
        let ok = RegSetValueExW(
            key,
            name_h.as_ref().map(|h| PCWSTR(h.as_ptr())).unwrap_or(PCWSTR::null()),
            None,
            REG_SZ,
            Some(bytes),
        )
        .is_ok();
        let _ = RegCloseKey(key);
        ok
    }
}

/// Registers Searchable under "Default apps" and opens that settings page.
pub fn register_as_browser() -> bool {
    let Ok(exe) = std::env::current_exe() else { return false };
    let exe = exe.to_string_lossy().to_string();
    // Everything after --single-argument is one address (a link with a quote in it can't add
    // switches of its own), as Chrome does.
    let cmd = format!("\"{exe}\" --single-argument %1");
    let icon = format!("\"{exe}\",0");
    let base = "Software\\Clients\\StartMenuInternet\\Searchable";
    let mut ok = true;
    ok &= set("Software\\Classes\\SearchableHTML", None, "Searchable HTML Document");
    ok &= set("Software\\Classes\\SearchableHTML\\DefaultIcon", None, &icon);
    ok &= set("Software\\Classes\\SearchableHTML\\shell\\open\\command", None, &cmd);
    ok &= set("Software\\Classes\\SearchableHTML\\Application", Some("ApplicationName"), "Searchable");
    ok &= set(base, None, "Searchable");
    ok &= set(&format!("{base}\\DefaultIcon"), None, &icon);
    ok &= set(&format!("{base}\\shell\\open\\command"), None, &format!("\"{exe}\""));
    ok &= set(&format!("{base}\\Capabilities"), Some("ApplicationName"), "Searchable");
    ok &= set(&format!("{base}\\Capabilities"), Some("ApplicationDescription"), "A fast, lightweight web browser");
    ok &= set(&format!("{base}\\Capabilities"), Some("ApplicationIcon"), &icon);
    for scheme in ["http", "https"] {
        ok &= set(&format!("{base}\\Capabilities\\URLAssociations"), Some(scheme), "SearchableHTML");
    }
    for ext in [".htm", ".html", ".xhtml", ".svg", ".pdf"] {
        ok &= set(&format!("{base}\\Capabilities\\FileAssociations"), Some(ext), "SearchableHTML");
    }
    ok &= set("Software\\RegisteredApplications", Some("Searchable"), &format!("{base}\\Capabilities"));
    unsafe {
        SHChangeNotify(SHCNE_ASSOCCHANGED, SHCNF_IDLIST, None, None);
        ShellExecuteW(
            None,
            w!("open"),
            w!("ms-settings:defaultapps?registeredAppUser=Searchable"),
            PCWSTR::null(),
            PCWSTR::null(),
            SW_SHOWNORMAL,
        );
    }
    ok
}

pub fn open_external(url: &str) {
    unsafe {
        ShellExecuteW(None, w!("open"), &HSTRING::from(url), PCWSTR::null(), PCWSTR::null(), SW_SHOWNORMAL);
    }
}

/// Opens a file (or address) with its program. On its own thread: Windows may show a security
/// prompt for a downloaded file inside the call, which must not freeze the browser.
pub fn shell_open(path: &str) {
    let path = path.to_string();
    std::thread::spawn(move || unsafe {
        use windows::Win32::System::Com::{COINIT_APARTMENTTHREADED, COINIT_DISABLE_OLE1DDE, CoInitializeEx, CoUninitialize};
        let com = CoInitializeEx(None, COINIT_APARTMENTTHREADED | COINIT_DISABLE_OLE1DDE).is_ok();
        ShellExecuteW(None, w!("open"), &HSTRING::from(path), PCWSTR::null(), PCWSTR::null(), SW_SHOWNORMAL);
        if com {
            CoUninitialize();
        }
    });
}

/// Opens Explorer with the file selected (or its folder if it no longer exists).
pub fn show_in_folder(path: &str) {
    let p = std::path::Path::new(path);
    unsafe {
        if p.exists() {
            let args = format!("/select,\"{}\"", path);
            ShellExecuteW(None, w!("open"), w!("explorer.exe"), &HSTRING::from(args), PCWSTR::null(), SW_SHOWNORMAL);
        } else if let Some(dir) = p.parent().filter(|d| d.exists()) {
            ShellExecuteW(None, w!("open"), &HSTRING::from(dir.as_os_str()), PCWSTR::null(), PCWSTR::null(), SW_SHOWNORMAL);
        } else {
            ShellExecuteW(None, w!("open"), &HSTRING::from(downloads_dir().as_os_str()), PCWSTR::null(), PCWSTR::null(), SW_SHOWNORMAL);
        }
    }
}

/// The user's Downloads folder.
pub fn downloads_dir() -> std::path::PathBuf {
    use windows::Win32::System::Com::CoTaskMemFree;
    use windows::Win32::UI::Shell::{FOLDERID_Downloads, KF_FLAG_DEFAULT, SHGetKnownFolderPath};
    unsafe {
        if let Ok(p) = SHGetKnownFolderPath(&FOLDERID_Downloads, KF_FLAG_DEFAULT, None) {
            let s = p.to_string().unwrap_or_default();
            CoTaskMemFree(Some(p.0 as _));
            if !s.is_empty() {
                return std::path::PathBuf::from(s);
            }
        }
    }
    std::env::var_os("USERPROFILE").map(|h| std::path::PathBuf::from(h).join("Downloads")).unwrap_or_default()
}

/// Installed printers and the default one.
pub fn printers() -> (Vec<String>, String) {
    use windows::Win32::Graphics::Printing::{
        EnumPrintersW, GetDefaultPrinterW, PRINTER_ENUM_CONNECTIONS, PRINTER_ENUM_LOCAL, PRINTER_INFO_4W,
    };
    let mut list = Vec::new();
    unsafe {
        let flags = PRINTER_ENUM_LOCAL | PRINTER_ENUM_CONNECTIONS;
        let (mut needed, mut count) = (0u32, 0u32);
        let _ = EnumPrintersW(flags, PCWSTR::null(), 4, None, &mut needed, &mut count);
        if needed > 0 {
            let mut buf = vec![0u8; needed as usize];
            if EnumPrintersW(flags, PCWSTR::null(), 4, Some(&mut buf), &mut needed, &mut count).is_ok() {
                let infos = std::slice::from_raw_parts(buf.as_ptr() as *const PRINTER_INFO_4W, count as usize);
                for i in infos {
                    if let Ok(n) = i.pPrinterName.to_string() {
                        if !n.is_empty() {
                            list.push(n);
                        }
                    }
                }
            }
        }
        let mut len = 0u32;
        let _ = GetDefaultPrinterW(None, &mut len);
        let mut def = String::new();
        if len > 0 {
            let mut b = vec![0u16; len as usize];
            if GetDefaultPrinterW(Some(windows::core::PWSTR(b.as_mut_ptr())), &mut len).as_bool() {
                def = String::from_utf16_lossy(&b[..(len as usize).saturating_sub(1)]);
            }
        }
        (list, def)
    }
}

/// "Save as" dialog for a PDF file.
pub fn save_pdf_dialog(owner: windows::Win32::Foundation::HWND, name: &str) -> Option<std::path::PathBuf> {
    use windows::Win32::System::Com::{CLSCTX_INPROC_SERVER, CoCreateInstance, CoTaskMemFree};
    use windows::Win32::UI::Shell::Common::COMDLG_FILTERSPEC;
    use windows::Win32::UI::Shell::{FOS_OVERWRITEPROMPT, FileSaveDialog, IFileSaveDialog, SIGDN_FILESYSPATH};
    unsafe {
        let dlg: IFileSaveDialog = CoCreateInstance(&FileSaveDialog, None, CLSCTX_INPROC_SERVER).ok()?;
        let opts = dlg.GetOptions().ok()?;
        let _ = dlg.SetOptions(opts | FOS_OVERWRITEPROMPT);
        let filter = [COMDLG_FILTERSPEC { pszName: w!("PDF document"), pszSpec: w!("*.pdf") }];
        let _ = dlg.SetFileTypes(&filter);
        let _ = dlg.SetDefaultExtension(w!("pdf"));
        let _ = dlg.SetFileName(&HSTRING::from(name));
        dlg.Show(Some(owner)).ok()?;
        let item = dlg.GetResult().ok()?;
        let p = item.GetDisplayName(SIGDN_FILESYSPATH).ok()?;
        let s = p.to_string().ok();
        CoTaskMemFree(Some(p.0 as *const _));
        s.map(std::path::PathBuf::from)
    }
}

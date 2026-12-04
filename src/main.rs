#![windows_subsystem = "windows"]
//! Searchable — a fast, lightweight browser for Windows built on the system WebView2 engine.

mod app;
mod assets;
mod bg;
mod blocker;
mod ext;
mod favicon;
mod import;
mod omni;
mod resources;
mod store;
mod sys;
mod util;
mod win;
mod wv;

use windows::Win32::System::Com::{COINIT_APARTMENTTHREADED, CoInitializeEx, CoUninitialize};
use windows::Win32::UI::WindowsAndMessaging::{
    DispatchMessageW, GetMessageW, MB_ICONINFORMATION, MB_OK, MSG, MessageBoxW, TranslateMessage,
};
use windows::core::w;

/// The command line as Searchable reads it:
/// - after `--single-argument` (how Windows hands over links) everything is one address,
///   whatever it contains;
/// - a relative path to an existing file is made absolute (the running copy may have another
///   working folder).
fn read_args(raw: Vec<String>) -> Vec<String> {
    if let Some(i) = raw.iter().position(|a| a == "--single-argument") {
        let rest = raw[i + 1..].join(" ");
        return if rest.trim().is_empty() { Vec::new() } else { vec![rest] };
    }
    raw.into_iter()
        .map(|a| {
            if a.starts_with('-') || a.contains("://") {
                return a;
            }
            let p = std::path::Path::new(&a);
            if p.is_relative() && p.exists() {
                if let Ok(abs) = std::path::absolute(p) {
                    return abs.to_string_lossy().into_owned();
                }
            }
            a
        })
        .collect()
}

fn main() {
    let args: Vec<String> = read_args(std::env::args().skip(1).collect());
    unsafe {
        let _ = CoInitializeEx(None, COINIT_APARTMENTTHREADED);
    }
    win::register_classes();

    // Single instance: hand the arguments to the running browser and exit.
    let payload = serde_json::to_string(&args).unwrap_or_else(|_| "[]".into());
    match win::claim_instance(&payload) {
        win::Instance::First => {}
        win::Instance::HandedOff => return,
        win::Instance::Busy => {
            unsafe {
                MessageBoxW(
                    None,
                    w!("Searchable is busy and could not open this. Try again in a moment."),
                    w!("Searchable"),
                    MB_OK | MB_ICONINFORMATION,
                );
            }
            return;
        }
    }

    let msg_hwnd = win::create_msg_window();
    let rx = bg::init(msg_hwnd);
    let first_run = !util::data_dir().join("settings.json").exists();
    let settings = store::Settings::load();
    app::install(app::App::new(settings, rx, msg_hwnd, first_run));
    app::dispatch(app::Ev::Start(args));

    let mut msg = MSG::default();
    unsafe {
        while GetMessageW(&mut msg, None, 0, 0).as_bool() {
            let _ = TranslateMessage(&msg);
            DispatchMessageW(&msg);
        }
    }
    if let Some(mut app) = app::uninstall() {
        app.save_all();
        drop(app);
    }
    unsafe { CoUninitialize() };
}

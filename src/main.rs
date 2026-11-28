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

use windows::Win32::Foundation::{LPARAM, WPARAM};
use windows::Win32::System::Com::{COINIT_APARTMENTTHREADED, CoInitializeEx, CoUninitialize};
use windows::Win32::System::DataExchange::COPYDATASTRUCT;
use windows::Win32::UI::WindowsAndMessaging::{
    ASFW_ANY, AllowSetForegroundWindow, DispatchMessageW, GetMessageW, MSG, SendMessageW, TranslateMessage,
    WM_COPYDATA,
};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    unsafe {
        let _ = CoInitializeEx(None, COINIT_APARTMENTTHREADED);
    }
    win::register_classes();

    // Single instance: hand the arguments to the running browser and exit.
    if let Some(existing) = win::find_existing_instance() {
        let payload = serde_json::to_string(&args).unwrap_or_else(|_| "[]".into());
        let cds = COPYDATASTRUCT { dwData: 1, cbData: payload.len() as u32, lpData: payload.as_ptr() as *mut _ };
        unsafe {
            let _ = AllowSetForegroundWindow(ASFW_ANY);
            SendMessageW(existing, WM_COPYDATA, Some(WPARAM(0)), Some(LPARAM(&cds as *const _ as isize)));
        }
        return;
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

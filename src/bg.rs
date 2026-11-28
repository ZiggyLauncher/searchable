//! Background-thread -> UI-thread messages.

use std::sync::atomic::{AtomicIsize, Ordering};
use std::sync::mpsc::{Receiver, Sender, channel};
use std::sync::{Mutex, OnceLock};

use windows::Win32::Foundation::{HWND, LPARAM, WPARAM};
use windows::Win32::UI::WindowsAndMessaging::PostMessageW;


pub const WM_APP_BG: u32 = 0x8000 + 1;

pub enum BgMsg {
    Engine { engine: Box<adblock::Engine>, updated: u64 },
    ListsFailed(String),
    ExtDownloaded(Result<std::path::PathBuf, String>),
    Sources(Vec<crate::import::Source>),
    Imported(crate::import::Imported),
    Remote { win: u64, query: String, list: Vec<String> },
    Favicon { host: String, icon: Option<String> },
}

static TX: OnceLock<Mutex<Sender<BgMsg>>> = OnceLock::new();
static HWND_MSG: AtomicIsize = AtomicIsize::new(0);

pub fn init(hwnd: HWND) -> Receiver<BgMsg> {
    let (tx, rx) = channel();
    let _ = TX.set(Mutex::new(tx));
    HWND_MSG.store(hwnd.0 as isize, Ordering::SeqCst);
    rx
}

pub fn send(msg: BgMsg) {
    if let Some(tx) = TX.get() {
        if let Ok(tx) = tx.lock() {
            let _ = tx.send(msg);
        }
    }
    let h = HWND_MSG.load(Ordering::SeqCst);
    if h != 0 {
        unsafe {
            let _ = PostMessageW(Some(HWND(h as *mut _)), WM_APP_BG, WPARAM(0), LPARAM(0));
        }
    }
}

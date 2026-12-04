//! Native windows: the frameless main window (rounded by DWM, keeps snap/resize/shadow),
//! popup windows for menus & suggestions, and a hidden message window.

use std::cell::Cell;

use windows::Win32::Foundation::{COLORREF, HWND, LPARAM, LRESULT, POINT, RECT, WPARAM};
use windows::Win32::Graphics::Dwm::{
    DWMWA_BORDER_COLOR, DWMWA_USE_IMMERSIVE_DARK_MODE, DWMWA_WINDOW_CORNER_PREFERENCE,
    DWMWCP_ROUND, DwmExtendFrameIntoClientArea, DwmSetWindowAttribute,
};
use windows::Win32::Graphics::Gdi::{
    BeginPaint, CreateSolidBrush, DeleteObject, EndPaint, FillRect, HDC, PAINTSTRUCT, ScreenToClient,
};
use windows::Win32::System::DataExchange::COPYDATASTRUCT;
use windows::Win32::System::LibraryLoader::GetModuleHandleW;
use windows::Win32::UI::Controls::MARGINS;
use windows::Win32::UI::HiDpi::{GetDpiForWindow, GetSystemMetricsForDpi};
use windows::Win32::UI::WindowsAndMessaging::*;
use windows::core::{PCWSTR, w};

use crate::app::{Ev, dispatch};

pub const MAIN_CLASS: PCWSTR = w!("SearchableWindow");
pub const POPUP_CLASS: PCWSTR = w!("SearchablePopup");
pub const CORNER_CLASS: PCWSTR = w!("SearchableCorner");
pub const UIHOST_CLASS: PCWSTR = w!("SearchableUiHost");
pub const STATUS_CLASS: PCWSTR = w!("SearchableStatus");
pub const GLANCE_CLASS: PCWSTR = w!("SearchableGlance");
pub const DIM_CLASS: PCWSTR = w!("SearchableDim");
/// A name shared by every Searchable process of one data folder.
fn instance_name(base: &str) -> windows::core::HSTRING {
    if crate::util::custom_data_dir() {
        // One instance per data folder. The name must be the same in every process, so a
        // fixed hash (FNV-1a) of the folder is used: std's hasher may differ between runs.
        // Windows paths ignore case.
        let path = crate::util::data_dir().to_string_lossy().to_lowercase();
        let h = path.bytes().fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x0100_0000_01b3));
        windows::core::HSTRING::from(format!("{base}-{h:016x}"))
    } else {
        windows::core::HSTRING::from(base)
    }
}

fn msg_class() -> PCWSTR {
    static NAME: std::sync::OnceLock<windows::core::HSTRING> = std::sync::OnceLock::new();
    PCWSTR(NAME.get_or_init(|| instance_name("SearchableMsg")).as_ptr())
}

/// Set once the app has decided to exit: launches handed over after that are refused, so the
/// new process waits for this one to finish and then starts by itself.
static QUITTING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn mark_quitting() {
    QUITTING.store(true, std::sync::atomic::Ordering::SeqCst);
}

pub fn post_quit(code: i32) {
    mark_quitting();
    unsafe { PostQuitMessage(code) };
}

pub enum Instance {
    /// No other copy runs on this data folder: this process is the browser.
    First,
    /// The running copy took the arguments.
    HandedOff,
    /// Another copy runs but neither took the arguments nor exited in time.
    Busy,
}

/// Makes this process the one browser for its data folder, or hands `payload` (the arguments)
/// to the copy that already is. A named lock held for the whole life of the browser process
/// closes the gaps a window search alone leaves: two copies starting at once, and a copy that
/// is closing (it refuses the hand-over, and this one waits for it to exit).
pub fn claim_instance(payload: &str) -> Instance {
    use windows::Win32::Foundation::{WAIT_ABANDONED, WAIT_OBJECT_0};
    use windows::Win32::System::Threading::{CreateMutexW, ReleaseMutex, WaitForSingleObject};
    let hand_off = || unsafe {
        let Some(existing) = find_existing_instance() else { return false };
        let cds = COPYDATASTRUCT { dwData: 1, cbData: payload.len() as u32, lpData: payload.as_ptr() as *mut _ };
        let _ = AllowSetForegroundWindow(ASFW_ANY);
        let mut result = 0usize;
        let ok = SendMessageTimeoutW(
            existing,
            WM_COPYDATA,
            WPARAM(0),
            LPARAM(&cds as *const _ as isize),
            SMTO_ABORTIFHUNG | SMTO_ERRORONEXIT,
            5000,
            Some(&mut result),
        );
        ok.0 != 0 && result == 1
    };
    unsafe {
        let Ok(lock) = CreateMutexW(None, false, &instance_name("SearchableInstance")) else {
            // No lock available: the window search alone decides, as before.
            return if hand_off() { Instance::HandedOff } else { Instance::First };
        };
        let owned = |r: windows::Win32::Foundation::WAIT_EVENT| r == WAIT_OBJECT_0 || r == WAIT_ABANDONED;
        let deadline = std::time::Instant::now() + std::time::Duration::from_secs(20);
        loop {
            if owned(WaitForSingleObject(lock, 0)) {
                // A copy from before this lock existed may still be running.
                if hand_off() {
                    let _ = ReleaseMutex(lock);
                    return Instance::HandedOff;
                }
                // The lock is kept (the handle stays open) until the process exits.
                return Instance::First;
            }
            if hand_off() {
                return Instance::HandedOff;
            }
            // The other copy is still starting (no window yet) or is closing: wait for it.
            if std::time::Instant::now() >= deadline {
                return Instance::Busy;
            }
            if owned(WaitForSingleObject(lock, 250)) {
                return Instance::First;
            }
        }
    }
}

pub const TIMER_TICK: usize = 1;
pub const TIMER_SAVE: usize = 2;
pub const TIMER_SPARE: usize = 3;
pub const TIMER_PRERENDER: usize = 4;
pub const TIMER_ANIM: usize = 5;
pub const TIMER_POPUP: usize = 6;
pub const TIMER_DL: usize = 7;
pub const TIMER_CLOSE: usize = 8;
pub const TIMER_EXT_POPUP: usize = 9;
pub const TIMER_TAB_DRAG: usize = 10;

/// A window's class name (for the log).
pub fn class_of(h: HWND) -> String {
    if h.is_invalid() {
        return String::new();
    }
    let mut buf = [0u16; 128];
    let n = unsafe { GetClassNameW(h, &mut buf) };
    String::from_utf16_lossy(&buf[..n.max(0) as usize])
}

thread_local! {
    /// Edges of each screen (by monitor handle) with an auto-hiding taskbar: bit 0 left, 1 top,
    /// 2 right, 3 bottom. Asked once per screen; forgotten when the taskbar or screens change.
    static AUTOHIDE: std::cell::RefCell<std::collections::HashMap<isize, u32>> = std::cell::RefCell::new(std::collections::HashMap::new());
    static IN_APPBAR: Cell<bool> = const { Cell::new(false) };
    static BG: Cell<u32> = const { Cell::new(0x000d0d0d) };
    static SURFACE: Cell<u32> = const { Cell::new(0x00181818) };
    static STATUS_TEXT: std::cell::RefCell<Vec<u16>> = const { std::cell::RefCell::new(Vec::new()) };
}

pub fn set_colors(bg: u32, surface: u32) {
    BG.with(|c| c.set(bg));
    SURFACE.with(|c| c.set(surface));
}

fn hinstance() -> windows::Win32::Foundation::HINSTANCE {
    unsafe { GetModuleHandleW(None).map(|h| h.into()).unwrap_or_default() }
}

pub fn register_classes() {
    unsafe {
        let hinst = hinstance();
        let icon = LoadIconW(Some(hinst), PCWSTR(1 as _)).unwrap_or_default();
        let cursor = LoadCursorW(None, IDC_ARROW).unwrap_or_default();
        let main = WNDCLASSEXW {
            cbSize: std::mem::size_of::<WNDCLASSEXW>() as u32,
            style: CS_HREDRAW | CS_VREDRAW,
            lpfnWndProc: Some(main_proc),
            hInstance: hinst,
            hIcon: icon,
            hIconSm: icon,
            hCursor: cursor,
            lpszClassName: MAIN_CLASS,
            ..Default::default()
        };
        RegisterClassExW(&main);
        let popup = WNDCLASSEXW {
            cbSize: std::mem::size_of::<WNDCLASSEXW>() as u32,
            lpfnWndProc: Some(popup_proc),
            hInstance: hinst,
            hCursor: cursor,
            lpszClassName: POPUP_CLASS,
            ..Default::default()
        };
        RegisterClassExW(&popup);
        let corner = WNDCLASSEXW {
            cbSize: std::mem::size_of::<WNDCLASSEXW>() as u32,
            lpfnWndProc: Some(corner_proc),
            hInstance: hinst,
            hCursor: cursor,
            lpszClassName: CORNER_CLASS,
            ..Default::default()
        };
        RegisterClassExW(&corner);
        let host = WNDCLASSEXW {
            cbSize: std::mem::size_of::<WNDCLASSEXW>() as u32,
            lpfnWndProc: Some(uihost_proc),
            hInstance: hinst,
            hCursor: cursor,
            lpszClassName: UIHOST_CLASS,
            ..Default::default()
        };
        RegisterClassExW(&host);
        let status = WNDCLASSEXW {
            cbSize: std::mem::size_of::<WNDCLASSEXW>() as u32,
            lpfnWndProc: Some(status_proc),
            hInstance: hinst,
            hCursor: cursor,
            lpszClassName: STATUS_CLASS,
            ..Default::default()
        };
        RegisterClassExW(&status);
        let glance = WNDCLASSEXW {
            cbSize: std::mem::size_of::<WNDCLASSEXW>() as u32,
            lpfnWndProc: Some(glance_proc),
            hInstance: hinst,
            hCursor: cursor,
            lpszClassName: GLANCE_CLASS,
            ..Default::default()
        };
        RegisterClassExW(&glance);
        let dim = WNDCLASSEXW {
            cbSize: std::mem::size_of::<WNDCLASSEXW>() as u32,
            lpfnWndProc: Some(dim_proc),
            hInstance: hinst,
            hCursor: cursor,
            lpszClassName: DIM_CLASS,
            ..Default::default()
        };
        RegisterClassExW(&dim);
        let msg = WNDCLASSEXW {
            cbSize: std::mem::size_of::<WNDCLASSEXW>() as u32,
            lpfnWndProc: Some(msg_proc),
            hInstance: hinst,
            lpszClassName: msg_class(),
            ..Default::default()
        };
        RegisterClassExW(&msg);
    }
}

pub fn find_existing_instance() -> Option<HWND> {
    unsafe { FindWindowExW(Some(HWND_MESSAGE), None, msg_class(), PCWSTR::null()).ok() }
}

pub fn create_msg_window() -> HWND {
    unsafe {
        CreateWindowExW(
            WINDOW_EX_STYLE(0),
            msg_class(),
            w!("Searchable"),
            WINDOW_STYLE(0),
            0,
            0,
            0,
            0,
            Some(HWND_MESSAGE),
            None,
            Some(hinstance()),
            None,
        )
        .unwrap_or_default()
    }
}

/// Creates the main browser window (hidden until shown by the caller).
/// Creates a browser window. `rect` is a saved position (`workspace`: from the last session,
/// restored like Windows does, moved onto a screen if that monitor is gone) or a screen position.
/// Work area and full area of the monitor a window is on (or the main monitor).
pub fn monitor_of(hwnd: Option<HWND>) -> (RECT, RECT) {
    use windows::Win32::Graphics::Gdi::{GetMonitorInfoW, MONITOR_DEFAULTTONEAREST, MONITORINFO, MonitorFromWindow};
    unsafe {
        if let Some(h) = hwnd.filter(|h| IsWindow(Some(*h)).as_bool()) {
            let mut mi = MONITORINFO { cbSize: std::mem::size_of::<MONITORINFO>() as u32, ..Default::default() };
            if GetMonitorInfoW(MonitorFromWindow(h, MONITOR_DEFAULTTONEAREST), &mut mi).as_bool() {
                return (mi.rcWork, mi.rcMonitor);
            }
        }
        let mut work = RECT::default();
        let _ = SystemParametersInfoW(SPI_GETWORKAREA, 0, Some(&mut work as *mut _ as *mut _), SYSTEM_PARAMETERS_INFO_UPDATE_FLAGS(0));
        let full = RECT { left: 0, top: 0, right: GetSystemMetrics(SM_CXSCREEN), bottom: GetSystemMetrics(SM_CYSCREEN) };
        (work, full)
    }
}

/// The edges of a window's screen that have an auto-hiding taskbar (see AUTOHIDE).
fn autohide_edges(hwnd: HWND) -> u32 {
    use windows::Win32::Graphics::Gdi::{MONITOR_DEFAULTTONEAREST, MonitorFromWindow};
    use windows::Win32::UI::Shell::{
        ABE_BOTTOM, ABE_LEFT, ABE_RIGHT, ABE_TOP, ABM_GETAUTOHIDEBAREX, ABM_GETSTATE, ABS_AUTOHIDE, APPBARDATA, SHAppBarMessage,
    };
    unsafe {
        let key = MonitorFromWindow(hwnd, MONITOR_DEFAULTTONEAREST).0 as isize;
        if let Some(e) = AUTOHIDE.with(|m| m.borrow().get(&key).copied()) {
            return e;
        }
        // Asking the taskbar can bring a nested frame calculation here: that one goes without.
        if IN_APPBAR.with(|c| c.replace(true)) {
            return 0;
        }
        let (_, full) = monitor_of(Some(hwnd));
        let size = std::mem::size_of::<APPBARDATA>() as u32;
        let mut edges = 0;
        let mut abd = APPBARDATA { cbSize: size, ..Default::default() };
        if SHAppBarMessage(ABM_GETSTATE, &mut abd) as u32 & ABS_AUTOHIDE != 0 {
            for (bit, edge) in [ABE_LEFT, ABE_TOP, ABE_RIGHT, ABE_BOTTOM].into_iter().enumerate() {
                let mut abd = APPBARDATA { cbSize: size, uEdge: edge, rc: full, ..Default::default() };
                if SHAppBarMessage(ABM_GETAUTOHIDEBAREX, &mut abd) != 0 {
                    edges |= 1 << bit;
                }
            }
        }
        IN_APPBAR.with(|c| c.set(false));
        AUTOHIDE.with(|m| m.borrow_mut().insert(key, edges));
        edges
    }
}

/// Where a new window goes (screen coordinates): a step down and right of the window it was
/// opened from, on that window's screen, like other browsers; centered on that screen when
/// that window is maximized or minimized (or on the main screen without one).
fn new_window_rect(near: Option<HWND>) -> (i32, i32, i32, i32) {
    unsafe {
        let near = near.filter(|h| IsWindow(Some(*h)).as_bool());
        let (work, _) = monitor_of(near);
        let (ww, wh) = (work.right - work.left, work.bottom - work.top);
        let (dw, dh) = ((ww as f64 * 0.78) as i32, (wh as f64 * 0.84) as i32);
        let centered = (work.left + (ww - dw) / 2, work.top + (wh - dh) / 2, dw, dh);
        let Some(src) = near else { return centered };
        let mut r = RECT::default();
        if IsZoomed(src).as_bool() || IsIconic(src).as_bool() || GetWindowRect(src, &mut r).is_err() {
            return centered;
        }
        let step = (32.0 * dpi_scale(src)) as i32;
        let (w, h) = ((r.right - r.left).clamp(200, ww.max(200)), (r.bottom - r.top).clamp(200, wh.max(200)));
        let (mut x, mut y) = (r.left + step, r.top + step);
        if x + w > work.right || y + h > work.bottom {
            // Past the edge of the screen: start again from its top left corner.
            x = work.left + step;
            y = work.top + step;
        }
        (x.min(work.right - w).max(work.left), y.min(work.bottom - h).max(work.top), w, h)
    }
}

pub fn create_main(rect: Option<(i32, i32, i32, i32)>, private: bool, workspace: bool, near: Option<HWND>) -> HWND {
    unsafe {
        let valid = |r: &Option<(i32, i32, i32, i32)>| matches!(r, Some((_, _, w, h)) if *w > 200 && *h > 200);
        let on_screen = |x: i32, y: i32, w: i32, h: i32| {
            let r = RECT { left: x, top: y, right: x + w, bottom: y + h };
            !windows::Win32::Graphics::Gdi::MonitorFromRect(&r, windows::Win32::Graphics::Gdi::MONITOR_DEFAULTTONULL).is_invalid()
        };
        let (x, y, w, h) = match rect {
            Some((x, y, w, h)) if valid(&rect) && !workspace && on_screen(x, y, w, h) => (x, y, w, h),
            _ => new_window_rect(near),
        };
        let title = if private { w!("Searchable (Private)") } else { w!("Searchable") };
        let hwnd = CreateWindowExW(
            WINDOW_EX_STYLE(0),
            MAIN_CLASS,
            title,
            WS_OVERLAPPEDWINDOW | WS_CLIPCHILDREN,
            x,
            y,
            w,
            h,
            None,
            None,
            Some(hinstance()),
            None,
        )
        .unwrap_or_default();
        if let (true, true, Some((sx, sy, sw, sh))) = (workspace, valid(&rect), rect) {
            // Workspace coordinates, and off-screen positions pulled back, as Windows does it.
            let mut wp = WINDOWPLACEMENT { length: std::mem::size_of::<WINDOWPLACEMENT>() as u32, ..Default::default() };
            wp.showCmd = SW_HIDE.0 as u32;
            wp.rcNormalPosition = RECT { left: sx, top: sy, right: sx + sw, bottom: sy + sh };
            let _ = SetWindowPlacement(hwnd, &wp);
            // Moving onto a screen with another scale rescales the size on the way (and the
            // error would grow at every start): the second call sets the exact size there.
            let _ = SetWindowPlacement(hwnd, &wp);
        }
        let pref = DWMWCP_ROUND;
        let _ = DwmSetWindowAttribute(hwnd, DWMWA_WINDOW_CORNER_PREFERENCE, &pref as *const _ as *const _, 4);
        // Make Windows recompute the frame with our WM_NCCALCSIZE (removes the title bar).
        let _ = SetWindowPos(hwnd, None, 0, 0, 0, 0, SWP_FRAMECHANGED | SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE);
        hwnd
    }
}

/// Owned borderless popup (menus, suggestions, extension popups).
pub fn create_popup(owner: HWND, activatable: bool) -> HWND {
    unsafe {
        let ex = if activatable { WS_EX_TOOLWINDOW } else { WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE };
        let hwnd = CreateWindowExW(
            ex,
            POPUP_CLASS,
            w!(""),
            WS_POPUP | WS_CLIPCHILDREN,
            0,
            0,
            10,
            10,
            Some(owner),
            None,
            Some(hinstance()),
            None,
        )
        .unwrap_or_default();
        let pref = DWMWCP_ROUND;
        let _ = DwmSetWindowAttribute(hwnd, DWMWA_WINDOW_CORNER_PREFERENCE, &pref as *const _ as *const _, 4);
        // A 1px extended frame gives borderless popups the native DWM shadow.
        let m = MARGINS { cxLeftWidth: 1, cxRightWidth: 1, cyTopHeight: 1, cyBottomHeight: 1 };
        let _ = DwmExtendFrameIntoClientArea(hwnd, &m);
        hwnd
    }
}

/// Holds the toolbar webview. Kept at the bottom of the z-order so that, when the toolbar also
/// draws the bookmarks sidebar (and so extends down the window), the page stays on top of it.
pub fn create_ui_host(parent: HWND) -> HWND {
    unsafe {
        CreateWindowExW(
            WINDOW_EX_STYLE(0),
            UIHOST_CLASS,
            w!(""),
            WS_CHILD | WS_VISIBLE | WS_CLIPSIBLINGS | WS_CLIPCHILDREN,
            0,
            0,
            1,
            1,
            Some(parent),
            None,
            Some(hinstance()),
            None,
        )
        .unwrap_or_default()
    }
}

unsafe extern "system" fn uihost_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    unsafe {
        if msg == WM_ERASEBKGND {
            let hdc = HDC(wparam.0 as _);
            let mut r = RECT::default();
            let _ = GetClientRect(hwnd, &mut r);
            let brush = CreateSolidBrush(COLORREF(BG.with(|c| c.get())));
            FillRect(hdc, &r, brush);
            let _ = DeleteObject(brush.into());
            return LRESULT(1);
        }
        DefWindowProcW(hwnd, msg, wparam, lparam)
    }
}

/// The link-address bubble shown at the bottom-left of the page (instead of the engine's own):
/// a small rounded, click-through window painted in the theme colors.
pub fn create_status(owner: HWND) -> HWND {
    unsafe {
        let h = CreateWindowExW(
            WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW | WS_EX_LAYERED | WS_EX_TRANSPARENT,
            STATUS_CLASS,
            w!(""),
            WS_POPUP,
            0,
            0,
            1,
            1,
            Some(owner),
            None,
            Some(hinstance()),
            None,
        )
        .unwrap_or_default();
        let _ = SetLayeredWindowAttributes(h, COLORREF(0), 255, LWA_ALPHA);
        let pref = windows::Win32::Graphics::Dwm::DWMWCP_ROUNDSMALL;
        let _ = DwmSetWindowAttribute(h, DWMWA_WINDOW_CORNER_PREFERENCE, &pref as *const _ as *const _, 4);
        h
    }
}

fn status_font(scale: f64) -> windows::Win32::Graphics::Gdi::HFONT {
    use windows::Win32::Graphics::Gdi::*;
    unsafe {
        CreateFontW(
            -((12.0 * scale).round() as i32),
            0, 0, 0, 400, 0, 0, 0,
            DEFAULT_CHARSET,
            OUT_DEFAULT_PRECIS,
            CLIP_DEFAULT_PRECIS,
            CLEARTYPE_QUALITY,
            0,
            ui_face(),
        )
    }
}

/// Shows `text` in the status bubble with its bottom-left corner at (x, bottom) in screen
/// coordinates, or hides it when the text is empty.
pub fn set_status(hwnd: HWND, text: &str, x: i32, bottom: i32, max_w: i32, scale: f64, dark: bool) {
    use windows::Win32::Graphics::Gdi::*;
    unsafe {
        if text.is_empty() {
            let _ = ShowWindow(hwnd, SW_HIDE);
            return;
        }
        let wide: Vec<u16> = text.encode_utf16().collect();
        STATUS_TEXT.with(|t| *t.borrow_mut() = wide.clone());
        let hdc = GetDC(Some(hwnd));
        let font = status_font(scale);
        let old = SelectObject(hdc, font.into());
        let mut sz = windows::Win32::Foundation::SIZE::default();
        let _ = GetTextExtentPoint32W(hdc, &wide, &mut sz);
        SelectObject(hdc, old);
        let _ = DeleteObject(font.into());
        ReleaseDC(Some(hwnd), hdc);
        let pad = (10.0 * scale).round() as i32;
        let h = (24.0 * scale).round() as i32;
        let w = (sz.cx + pad * 2).min(max_w.max(pad * 4));
        let border: u32 = if dark { 0x00333333 } else { 0x00d9d9d9 };
        let _ = DwmSetWindowAttribute(hwnd, DWMWA_BORDER_COLOR, &border as *const _ as *const _, 4);
        STATUS_DARK.with(|d| d.set(dark));
        STATUS_SCALE.with(|s| s.set(scale));
        let _ = SetWindowPos(hwnd, Some(HWND_TOP), x, bottom - h, w, h, SWP_NOACTIVATE | SWP_SHOWWINDOW);
        let _ = InvalidateRect(Some(hwnd), None, true);
    }
}

thread_local! {
    static STATUS_DARK: Cell<bool> = const { Cell::new(true) };
    static STATUS_SCALE: Cell<f64> = const { Cell::new(1.0) };
}

unsafe extern "system" fn status_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    use windows::Win32::Graphics::Gdi::*;
    unsafe {
        match msg {
            WM_NCHITTEST => return LRESULT(HTTRANSPARENT as isize),
            WM_ERASEBKGND => return LRESULT(1),
            WM_PAINT => {
                let mut ps = PAINTSTRUCT::default();
                let hdc = BeginPaint(hwnd, &mut ps);
                let mut r = RECT::default();
                let _ = GetClientRect(hwnd, &mut r);
                let dark = STATUS_DARK.with(|d| d.get());
                let (bg, fg) = if dark { (0x001c1c1c, 0x00e8e8e8) } else { (0x00ffffff, 0x001f1f1f) };
                let brush = CreateSolidBrush(COLORREF(bg));
                FillRect(hdc, &r, brush);
                let _ = DeleteObject(brush.into());
                let scale = STATUS_SCALE.with(|s| s.get());
                let font = status_font(scale);
                let old = SelectObject(hdc, font.into());
                SetBkMode(hdc, TRANSPARENT);
                SetTextColor(hdc, COLORREF(fg));
                let pad = (10.0 * scale).round() as i32;
                let mut tr = RECT { left: r.left + pad, top: r.top, right: r.right - pad, bottom: r.bottom };
                STATUS_TEXT.with(|t| {
                    // Never hand the API an empty buffer (its pointer is not a real string).
                    let mut t = t.borrow().clone();
                    if !t.is_empty() {
                        DrawTextW(hdc, &mut t, &mut tr, DT_SINGLELINE | DT_VCENTER | DT_LEFT | DT_END_ELLIPSIS | DT_NOPREFIX);
                    }
                });
                SelectObject(hdc, old);
                let _ = DeleteObject(font.into());
                let _ = EndPaint(hwnd, &ps);
                return LRESULT(0);
            }
            _ => {}
        }
        DefWindowProcW(hwnd, msg, wparam, lparam)
    }
}

// ---------------------------------------------------------------------------------------------
// Glance: a link previewed in a floating rounded window over a dimmed page
// ---------------------------------------------------------------------------------------------

thread_local! {
    static GLANCE_TITLE: std::cell::RefCell<Vec<u16>> = const { std::cell::RefCell::new(Vec::new()) };
    static GLANCE_HOVER: Cell<i32> = const { Cell::new(-1) };
    static GLANCE_DARK: Cell<bool> = const { Cell::new(true) };
}

/// Height of the Glance header (CSS px).
pub const GLANCE_HEADER: f64 = 40.0;

/// The dimmed backdrop behind a Glance; clicking it closes the Glance.
pub fn create_dim(owner: HWND) -> HWND {
    unsafe {
        let h = CreateWindowExW(
            WS_EX_LAYERED | WS_EX_TOOLWINDOW | WS_EX_NOACTIVATE,
            DIM_CLASS,
            w!(""),
            WS_POPUP,
            0,
            0,
            1,
            1,
            Some(owner),
            None,
            Some(hinstance()),
            None,
        )
        .unwrap_or_default();
        let _ = SetLayeredWindowAttributes(h, COLORREF(0), 120, LWA_ALPHA);
        h
    }
}

unsafe extern "system" fn dim_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    use windows::Win32::Graphics::Gdi::*;
    unsafe {
        match msg {
            WM_MOUSEACTIVATE => return LRESULT(MA_NOACTIVATE as isize),
            WM_LBUTTONDOWN | WM_RBUTTONDOWN | WM_MBUTTONDOWN => {
                dispatch(Ev::Glance(0));
                return LRESULT(0);
            }
            WM_ERASEBKGND => {
                let mut r = RECT::default();
                let _ = GetClientRect(hwnd, &mut r);
                let brush = CreateSolidBrush(COLORREF(0));
                FillRect(HDC(wparam.0 as _), &r, brush);
                let _ = DeleteObject(brush.into());
                return LRESULT(1);
            }
            _ => {}
        }
        DefWindowProcW(hwnd, msg, wparam, lparam)
    }
}

/// The Glance window: a rounded popup with a small header (title, copy link, open as tab, close);
/// the page webview fills the rest.
pub fn create_glance(owner: HWND, dark: bool) -> HWND {
    unsafe {
        let h = CreateWindowExW(
            WS_EX_TOOLWINDOW,
            GLANCE_CLASS,
            w!("Glance"),
            WS_POPUP | WS_CLIPCHILDREN,
            0,
            0,
            1,
            1,
            Some(owner),
            None,
            Some(hinstance()),
            None,
        )
        .unwrap_or_default();
        let pref = DWMWCP_ROUND;
        let _ = DwmSetWindowAttribute(h, DWMWA_WINDOW_CORNER_PREFERENCE, &pref as *const _ as *const _, 4);
        apply_dwm_theme(h, dark);
        GLANCE_DARK.with(|d| d.set(dark));
        GLANCE_HOVER.with(|v| v.set(-1));
        h
    }
}

/// Light or dark header for an open Glance (the theme changed).
pub fn set_glance_dark(hwnd: HWND, dark: bool) {
    GLANCE_DARK.with(|d| d.set(dark));
    apply_dwm_theme(hwnd, dark);
    unsafe {
        let _ = windows::Win32::Graphics::Gdi::InvalidateRect(Some(hwnd), None, false);
    }
}

/// Whether the Windows 11 fonts are installed ("Segoe UI Variable", "Segoe Fluent Icons").
/// Without them GDI quietly draws another font, which has no icon glyphs.
fn win11_fonts() -> bool {
    use windows::Win32::Graphics::Gdi::*;
    static HAS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *HAS.get_or_init(|| unsafe {
        let hdc = GetDC(None);
        let f = CreateFontW(-12, 0, 0, 0, 400, 0, 0, 0, DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY, 0, w!("Segoe Fluent Icons"));
        let old = SelectObject(hdc, f.into());
        let mut buf = [0u16; 64];
        let n = GetTextFaceW(hdc, Some(&mut buf)).clamp(0, 64) as usize;
        SelectObject(hdc, old);
        let _ = DeleteObject(f.into());
        ReleaseDC(None, hdc);
        let end = buf[..n].iter().position(|&c| c == 0).unwrap_or(n);
        String::from_utf16_lossy(&buf[..end]).eq_ignore_ascii_case("Segoe Fluent Icons")
    })
}

/// Text font for native parts (Windows 10: Segoe UI).
fn ui_face() -> PCWSTR {
    if win11_fonts() { w!("Segoe UI Variable Text") } else { w!("Segoe UI") }
}

/// Icon font for native parts (Windows 10: Segoe MDL2 Assets, same code points).
fn icon_face() -> PCWSTR {
    if win11_fonts() { w!("Segoe Fluent Icons") } else { w!("Segoe MDL2 Assets") }
}

pub fn set_glance_title(hwnd: HWND, title: &str) {
    GLANCE_TITLE.with(|t| *t.borrow_mut() = title.encode_utf16().collect());
    unsafe {
        let _ = windows::Win32::Graphics::Gdi::InvalidateRect(Some(hwnd), None, false);
    }
}

/// Header buttons, right to left: 0 close, 1 open as a tab, 2 copy link.
fn glance_buttons(hwnd: HWND) -> [RECT; 3] {
    let s = dpi_scale(hwnd);
    let r = client_rect(hwnd);
    let (bw, bh, gap, pad) = ((34.0 * s) as i32, (28.0 * s) as i32, (4.0 * s) as i32, (8.0 * s) as i32);
    let top = (((GLANCE_HEADER * s) as i32) - bh) / 2;
    let mut out = [RECT::default(); 3];
    let mut right = r.right - pad;
    for b in out.iter_mut() {
        *b = RECT { left: right - bw, top, right, bottom: top + bh };
        right -= bw + gap;
    }
    out
}

unsafe extern "system" fn glance_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    use windows::Win32::Graphics::Gdi::*;
    use windows::Win32::UI::Input::KeyboardAndMouse::{TME_LEAVE, TRACKMOUSEEVENT, TrackMouseEvent};
    unsafe {
        match msg {
            WM_ERASEBKGND => return LRESULT(1),
            WM_PAINT => {
                let mut ps = PAINTSTRUCT::default();
                let hdc = BeginPaint(hwnd, &mut ps);
                let s = dpi_scale(hwnd);
                let r = client_rect(hwnd);
                let dark = GLANCE_DARK.with(|d| d.get());
                let (bg, fg, sub, hover) = if dark {
                    (0x00181818u32, 0x00f2f2f2u32, 0x00a0a0a0u32, 0x002c2c2cu32)
                } else {
                    (0x00ffffffu32, 0x001d1d1du32, 0x00707070u32, 0x00ececec)
                };
                let brush = CreateSolidBrush(COLORREF(bg));
                FillRect(hdc, &r, brush);
                let _ = DeleteObject(brush.into());
                SetBkMode(hdc, TRANSPARENT);
                let head = (GLANCE_HEADER * s) as i32;
                // Title
                let font = CreateFontW(-((13.0 * s) as i32), 0, 0, 0, 600, 0, 0, 0, DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY, 0, ui_face());
                let old = SelectObject(hdc, font.into());
                SetTextColor(hdc, COLORREF(fg));
                let btns = glance_buttons(hwnd);
                let mut tr = RECT { left: (16.0 * s) as i32, top: 0, right: btns[2].left - (12.0 * s) as i32, bottom: head };
                GLANCE_TITLE.with(|t| {
                    let mut t = t.borrow().clone();
                    if !t.is_empty() {
                        DrawTextW(hdc, &mut t, &mut tr, DT_SINGLELINE | DT_VCENTER | DT_LEFT | DT_END_ELLIPSIS | DT_NOPREFIX);
                    }
                });
                SelectObject(hdc, old);
                let _ = DeleteObject(font.into());
                // Buttons (icon font glyphs)
                let hov = GLANCE_HOVER.with(|v| v.get());
                let ifont = CreateFontW(-((14.0 * s) as i32), 0, 0, 0, 400, 0, 0, 0, DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS, CLEARTYPE_QUALITY, 0, icon_face());
                let old = SelectObject(hdc, ifont.into());
                let glyphs: [u16; 3] = [0xE8BB, 0xE8A7, 0xE71B];
                for (i, b) in btns.iter().enumerate() {
                    if hov == i as i32 {
                        let hb = CreateSolidBrush(COLORREF(hover));
                        let rgn = CreateRoundRectRgn(b.left, b.top, b.right + 1, b.bottom + 1, (9.0 * s) as i32 * 2, (9.0 * s) as i32 * 2);
                        let _ = FillRgn(hdc, rgn, hb);
                        let _ = DeleteObject(rgn.into());
                        let _ = DeleteObject(hb.into());
                    }
                    SetTextColor(hdc, COLORREF(if hov == i as i32 { fg } else { sub }));
                    let mut g = [glyphs[i]];
                    let mut br = *b;
                    DrawTextW(hdc, &mut g, &mut br, DT_SINGLELINE | DT_VCENTER | DT_CENTER | DT_NOPREFIX);
                }
                SelectObject(hdc, old);
                let _ = DeleteObject(ifont.into());
                let _ = EndPaint(hwnd, &ps);
                return LRESULT(0);
            }
            WM_MOUSEMOVE => {
                let pt = POINT { x: (lparam.0 & 0xffff) as i16 as i32, y: ((lparam.0 >> 16) & 0xffff) as i16 as i32 };
                let idx = glance_buttons(hwnd)
                    .iter()
                    .position(|b| pt.x >= b.left && pt.x < b.right && pt.y >= b.top && pt.y < b.bottom)
                    .map(|i| i as i32)
                    .unwrap_or(-1);
                if GLANCE_HOVER.with(|v| v.replace(idx)) != idx {
                    let _ = InvalidateRect(Some(hwnd), None, false);
                }
                let mut tme = TRACKMOUSEEVENT { cbSize: std::mem::size_of::<TRACKMOUSEEVENT>() as u32, dwFlags: TME_LEAVE, hwndTrack: hwnd, dwHoverTime: 0 };
                let _ = TrackMouseEvent(&mut tme);
                return LRESULT(0);
            }
            0x02A3 => {
                // WM_MOUSELEAVE
                if GLANCE_HOVER.with(|v| v.replace(-1)) != -1 {
                    let _ = InvalidateRect(Some(hwnd), None, false);
                }
                return LRESULT(0);
            }
            WM_LBUTTONUP => {
                let h = GLANCE_HOVER.with(|v| v.get());
                if h >= 0 {
                    dispatch(Ev::Glance(h as u8));
                }
                return LRESULT(0);
            }
            WM_CLOSE => {
                dispatch(Ev::Glance(0));
                return LRESULT(0);
            }
            WM_SETFOCUS => {
                // Clicking the header activates the Glance window itself: the keyboard goes on
                // to its page (Esc, scrolling keys).
                dispatch(Ev::Glance(11));
                return LRESULT(0);
            }
            WM_KEYDOWN if wparam.0 == windows::Win32::UI::Input::KeyboardAndMouse::VK_ESCAPE.0 as usize => {
                dispatch(Ev::Glance(0));
                return LRESULT(0);
            }
            WM_SIZE => {
                dispatch(Ev::Glance(9));
            }
            WM_TIMER if wparam.0 == 7 => {
                let _ = KillTimer(Some(hwnd), 7);
                dispatch(Ev::Glance(10));
                return LRESULT(0);
            }
            _ => {}
        }
        DefWindowProcW(hwnd, msg, wparam, lparam)
    }
}

/// Puts text on the clipboard.
pub fn copy_text(owner: HWND, text: &str) -> bool {
    use windows::Win32::System::DataExchange::{CloseClipboard, EmptyClipboard, OpenClipboard, SetClipboardData};
    use windows::Win32::System::Memory::{GMEM_MOVEABLE, GlobalAlloc, GlobalLock, GlobalUnlock};
    let wide: Vec<u16> = text.encode_utf16().chain(std::iter::once(0)).collect();
    unsafe {
        if OpenClipboard(Some(owner)).is_err() {
            return false;
        }
        let _ = EmptyClipboard();
        let ok = match GlobalAlloc(GMEM_MOVEABLE, wide.len() * 2) {
            Ok(h) => {
                let p = GlobalLock(h) as *mut u16;
                if !p.is_null() {
                    std::ptr::copy_nonoverlapping(wide.as_ptr(), p, wide.len());
                    let _ = GlobalUnlock(h);
                    SetClipboardData(13, Some(windows::Win32::Foundation::HANDLE(h.0))).is_ok()
                } else {
                    false
                }
            }
            Err(_) => false,
        };
        let _ = CloseClipboard();
        ok
    }
}

/// A tiny per-pixel-alpha child window that paints one rounded corner of the page area.
/// Fully transparent pixels let clicks through to the page underneath.
pub fn create_corner(parent: HWND) -> HWND {
    unsafe {
        CreateWindowExW(
            WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_NOACTIVATE,
            CORNER_CLASS,
            w!(""),
            WS_CHILD,
            0,
            0,
            1,
            1,
            Some(parent),
            None,
            Some(hinstance()),
            None,
        )
        .unwrap_or_default()
    }
}

/// Paints corner `which` (0 top-left, 1 top-right, 2 bottom-left, 3 bottom-right) of radius `r`
/// in color `rgb` (0xRRGGBB), antialiased.
pub fn paint_corner(hwnd: HWND, r: i32, which: u8, rgb: u32) {
    use windows::Win32::Graphics::Gdi::{
        AC_SRC_ALPHA, AC_SRC_OVER, BI_RGB, BITMAPINFO, BITMAPINFOHEADER, BLENDFUNCTION, CreateCompatibleDC,
        CreateDIBSection, DIB_RGB_COLORS, DeleteDC, GetDC, ReleaseDC, SelectObject,
    };
    if r <= 0 {
        return;
    }
    unsafe {
        let bmi = BITMAPINFO {
            bmiHeader: BITMAPINFOHEADER {
                biSize: std::mem::size_of::<BITMAPINFOHEADER>() as u32,
                biWidth: r,
                biHeight: -r,
                biPlanes: 1,
                biBitCount: 32,
                biCompression: BI_RGB.0,
                ..Default::default()
            },
            ..Default::default()
        };
        let screen = GetDC(None);
        let mem = CreateCompatibleDC(Some(screen));
        let mut bits: *mut core::ffi::c_void = std::ptr::null_mut();
        let Ok(bmp) = CreateDIBSection(Some(mem), &bmi, DIB_RGB_COLORS, &mut bits, None, 0) else {
            let _ = DeleteDC(mem);
            ReleaseDC(None, screen);
            return;
        };
        let old = SelectObject(mem, bmp.into());
        let px = std::slice::from_raw_parts_mut(bits as *mut u32, (r * r) as usize);
        let (cx, cy) = match which {
            0 => (r as f32, r as f32),
            1 => (0.0, r as f32),
            2 => (r as f32, 0.0),
            _ => (0.0, 0.0),
        };
        let (cr, cg, cb) = ((rgb >> 16) & 0xff, (rgb >> 8) & 0xff, rgb & 0xff);
        const SS: i32 = 4;
        for y in 0..r {
            for x in 0..r {
                let mut outside = 0;
                for sy in 0..SS {
                    for sx in 0..SS {
                        let fx = x as f32 + (sx as f32 + 0.5) / SS as f32 - cx;
                        let fy = y as f32 + (sy as f32 + 0.5) / SS as f32 - cy;
                        if fx * fx + fy * fy > (r * r) as f32 {
                            outside += 1;
                        }
                    }
                }
                let a = (outside * 255 / (SS * SS)) as u32;
                px[(y * r + x) as usize] = (a << 24) | ((cr * a / 255) << 16) | ((cg * a / 255) << 8) | (cb * a / 255);
            }
        }
        let size = windows::Win32::Foundation::SIZE { cx: r, cy: r };
        let src = POINT { x: 0, y: 0 };
        let blend = BLENDFUNCTION { BlendOp: AC_SRC_OVER as u8, BlendFlags: 0, SourceConstantAlpha: 255, AlphaFormat: AC_SRC_ALPHA as u8 };
        let _ = UpdateLayeredWindow(hwnd, None, None, Some(&size), Some(mem), Some(&src), COLORREF(0), Some(&blend), ULW_ALPHA);
        SelectObject(mem, old);
        let _ = DeleteObject(bmp.into());
        let _ = DeleteDC(mem);
        ReleaseDC(None, screen);
    }
}

unsafe extern "system" fn corner_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    unsafe {
        if msg == WM_NCHITTEST {
            return LRESULT(HTTRANSPARENT as isize);
        }
        DefWindowProcW(hwnd, msg, wparam, lparam)
    }
}

pub fn apply_dwm_theme(hwnd: HWND, dark: bool) {
    unsafe {
        let v: i32 = dark as i32;
        let _ = DwmSetWindowAttribute(hwnd, DWMWA_USE_IMMERSIVE_DARK_MODE, &v as *const _ as *const _, 4);
        let border: u32 = if dark { 0x00262626 } else { 0x00d6d6d6 };
        let _ = DwmSetWindowAttribute(hwnd, DWMWA_BORDER_COLOR, &border as *const _ as *const _, 4);
    }
}

pub fn dpi_scale(hwnd: HWND) -> f64 {
    let dpi = unsafe { GetDpiForWindow(hwnd) };
    if dpi == 0 { 1.0 } else { dpi as f64 / 96.0 }
}

/// Width of the invisible resize border left of a (not maximized) window's client area.
pub fn side_frame(hwnd: HWND) -> i32 {
    unsafe {
        let dpi = GetDpiForWindow(hwnd);
        let dpi = if dpi == 0 { 96 } else { dpi };
        GetSystemMetricsForDpi(SM_CXFRAME, dpi) + GetSystemMetricsForDpi(SM_CXPADDEDBORDER, dpi)
    }
}

pub fn is_maximized(hwnd: HWND) -> bool {
    unsafe { IsZoomed(hwnd).as_bool() }
}

pub fn is_fullscreen_style(hwnd: HWND) -> bool {
    unsafe { (GetWindowLongW(hwnd, GWL_STYLE) as u32 & WS_THICKFRAME.0) == 0 }
}

/// Height in physical pixels of the strip at the top of the client area used for resizing.
pub fn top_strip(hwnd: HWND) -> i32 {
    if is_maximized(hwnd) || is_fullscreen_style(hwnd) {
        0
    } else {
        (4.0 * dpi_scale(hwnd)).round() as i32
    }
}

pub fn client_rect(hwnd: HWND) -> RECT {
    let mut r = RECT::default();
    unsafe {
        let _ = GetClientRect(hwnd, &mut r);
    }
    r
}

fn fill(hwnd: HWND, hdc: HDC, color: u32) {
    unsafe {
        let r = client_rect(hwnd);
        let brush = CreateSolidBrush(COLORREF(color));
        FillRect(hdc, &r, brush);
        let _ = DeleteObject(brush.into());
    }
}

fn loword(v: usize) -> u32 {
    (v & 0xffff) as u32
}

unsafe extern "system" fn main_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    unsafe {
        match msg {
            WM_NCCALCSIZE if wparam.0 != 0 => {
                if is_fullscreen_style(hwnd) {
                    return LRESULT(0);
                }
                let params = &mut *(lparam.0 as *mut NCCALCSIZE_PARAMS);
                let top = params.rgrc[0].top;
                let r = DefWindowProcW(hwnd, msg, wparam, lparam);
                params.rgrc[0].top = top;
                if IsZoomed(hwnd).as_bool() {
                    let dpi = GetDpiForWindow(hwnd);
                    let frame = GetSystemMetricsForDpi(SM_CYFRAME, dpi) + GetSystemMetricsForDpi(SM_CXPADDEDBORDER, dpi);
                    params.rgrc[0].top += frame;
                    // With an auto-hiding taskbar the work area is the whole screen; a window
                    // covering all of it counts as full screen and the taskbar would no longer
                    // slide in. A sliver is left free on the taskbar's edge, as Chromium does.
                    let edges = autohide_edges(hwnd);
                    let rc = &mut params.rgrc[0];
                    if edges & 1 != 0 {
                        rc.left += 2;
                    }
                    if edges & 2 != 0 {
                        rc.top += 2;
                    }
                    if edges & 4 != 0 {
                        rc.right -= 2;
                    }
                    if edges & 8 != 0 {
                        rc.bottom -= 2;
                    }
                }
                r
            }
            WM_DISPLAYCHANGE => {
                AUTOHIDE.with(|m| m.borrow_mut().clear());
                DefWindowProcW(hwnd, msg, wparam, lparam)
            }
            WM_NCHITTEST => {
                let hit = DefWindowProcW(hwnd, msg, wparam, lparam);
                if hit.0 != HTCLIENT as isize {
                    return hit;
                }
                let strip = top_strip(hwnd);
                if strip > 0 {
                    let mut pt = POINT { x: (lparam.0 & 0xffff) as i16 as i32, y: ((lparam.0 >> 16) & 0xffff) as i16 as i32 };
                    let _ = ScreenToClient(hwnd, &mut pt);
                    if pt.y < strip {
                        let r = client_rect(hwnd);
                        let corner = strip * 4;
                        return LRESULT(if pt.x < corner {
                            HTTOPLEFT
                        } else if pt.x > r.right - corner {
                            HTTOPRIGHT
                        } else {
                            HTTOP
                        } as isize);
                    }
                }
                hit
            }
            WM_ERASEBKGND => {
                fill(hwnd, HDC(wparam.0 as _), BG.with(|c| c.get()));
                LRESULT(1)
            }
            WM_PAINT => {
                let mut ps = PAINTSTRUCT::default();
                let hdc = BeginPaint(hwnd, &mut ps);
                fill(hwnd, hdc, BG.with(|c| c.get()));
                let _ = EndPaint(hwnd, &ps);
                LRESULT(0)
            }
            WM_SIZE => {
                dispatch(Ev::Layout(hwnd));
                LRESULT(0)
            }
            WM_MOVE => {
                dispatch(Ev::Moved(hwnd));
                LRESULT(0)
            }
            WM_ACTIVATE => {
                let active = loword(wparam.0) != WA_INACTIVE;
                dispatch(Ev::Activated(hwnd, active, HWND(lparam.0 as _)));
                DefWindowProcW(hwnd, msg, wparam, lparam)
            }
            WM_SETFOCUS => {
                dispatch(Ev::FocusWin(hwnd));
                LRESULT(0)
            }
            WM_GETMINMAXINFO => {
                let mmi = &mut *(lparam.0 as *mut MINMAXINFO);
                let s = dpi_scale(hwnd);
                mmi.ptMinTrackSize = POINT { x: (520.0 * s) as i32, y: (360.0 * s) as i32 };
                LRESULT(0)
            }
            WM_DPICHANGED => {
                let r = &*(lparam.0 as *const RECT);
                let _ = SetWindowPos(hwnd, None, r.left, r.top, r.right - r.left, r.bottom - r.top, SWP_NOZORDER | SWP_NOACTIVATE);
                LRESULT(0)
            }
            WM_SETTINGCHANGE => {
                if lparam.0 != 0 {
                    let s = PCWSTR(lparam.0 as *const u16).to_string().unwrap_or_default();
                    if s == "ImmersiveColorSet" {
                        dispatch(Ev::SystemTheme);
                    }
                }
                if wparam.0 == SPI_SETWORKAREA.0 as usize {
                    // The taskbar moved or started/stopped hiding itself.
                    AUTOHIDE.with(|m| m.borrow_mut().clear());
                    if IsZoomed(hwnd).as_bool() {
                        let _ = SetWindowPos(hwnd, None, 0, 0, 0, 0, SWP_FRAMECHANGED | SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOACTIVATE);
                    }
                }
                DefWindowProcW(hwnd, msg, wparam, lparam)
            }
            WM_CLOSE => {
                dispatch(Ev::CloseWindow(hwnd));
                LRESULT(0)
            }
            WM_QUERYENDSESSION => LRESULT(1),
            WM_ENDSESSION => {
                if wparam.0 != 0 {
                    dispatch(Ev::EndSession);
                }
                LRESULT(0)
            }
            _ => DefWindowProcW(hwnd, msg, wparam, lparam),
        }
    }
}

unsafe extern "system" fn popup_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    unsafe {
        match msg {
            WM_MOUSEACTIVATE => {
                if GetWindowLongW(hwnd, GWL_EXSTYLE) as u32 & WS_EX_NOACTIVATE.0 != 0 {
                    LRESULT(MA_NOACTIVATE as isize)
                } else {
                    DefWindowProcW(hwnd, msg, wparam, lparam)
                }
            }
            WM_ACTIVATE => {
                if loword(wparam.0) == WA_INACTIVE {
                    dispatch(Ev::PopupDeactivated(hwnd, HWND(lparam.0 as _)));
                }
                DefWindowProcW(hwnd, msg, wparam, lparam)
            }
            WM_ERASEBKGND => {
                fill(hwnd, HDC(wparam.0 as _), SURFACE.with(|c| c.get()));
                LRESULT(1)
            }
            WM_CLOSE => {
                // "Deactivated in favour of itself": asked to close.
                dispatch(Ev::PopupDeactivated(hwnd, hwnd));
                LRESULT(0)
            }
            _ => DefWindowProcW(hwnd, msg, wparam, lparam),
        }
    }
}

unsafe extern "system" fn msg_proc(hwnd: HWND, msg: u32, wparam: WPARAM, lparam: LPARAM) -> LRESULT {
    unsafe {
        match msg {
            crate::bg::WM_APP_BG => {
                dispatch(Ev::Bg);
                LRESULT(0)
            }
            WM_TIMER => {
                dispatch(Ev::Timer(wparam.0));
                LRESULT(0)
            }
            WM_COPYDATA => {
                // Refused while closing (the sender waits for this process to exit, then starts
                // by itself) and while an event is being handled (it could be the one that
                // closes the last window; the sender tries again a moment later).
                if QUITTING.load(std::sync::atomic::Ordering::SeqCst) || crate::app::is_busy() {
                    return LRESULT(0);
                }
                let cds = &*(lparam.0 as *const COPYDATASTRUCT);
                if !cds.lpData.is_null() && cds.cbData > 0 && cds.cbData < 64 * 1024 {
                    let bytes = std::slice::from_raw_parts(cds.lpData as *const u8, cds.cbData as usize);
                    let text = String::from_utf8_lossy(bytes).into_owned();
                    let args: Vec<String> = serde_json::from_str(&text).unwrap_or_default();
                    dispatch(Ev::Remote(args));
                }
                LRESULT(1)
            }
            _ => DefWindowProcW(hwnd, msg, wparam, lparam),
        }
    }
}

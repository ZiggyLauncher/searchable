# Searchable

A fast, lightweight, monochrome browser for Windows 10/11, written in Rust on top of the
Microsoft Edge WebView2 engine that ships with Windows (same rendering engine as Chrome and Edge).

## Build & run

Requirements: Rust (stable, MSVC toolchain) and the Visual Studio Build Tools (C++ + Windows SDK).

```
cargo build --release
target\release\searchable.exe
```

The result is a single ~7 MB `searchable.exe`. User data lives in `%LOCALAPPDATA%\Searchable`.

## Features

- Rounded, monochrome UI (Auto / Light / Dark), Windows-sized rounded window buttons, rounded page cards, smooth animations
- Accounts: separate Google sign-ins (cookies, passwords, extensions) per account, switched from the avatar at the top right
- Tabs: short, stable site names ("Discord", "YouTube") with the full title on hover; drag to reorder, middle-click to close,
  mute, duplicate, reopen closed (Ctrl+Shift+T), sleeping/unloading of background tabs
- Glance: Alt+click a link to preview it in a floating window over the page; open it as a tab or press Esc to close
- Instant new tabs (pre-loaded), pages preloaded while you type their address, hover-preloading of links, hover-to-wake for sleeping tabs
- Address bar: simple address shown, full address on click, inline autocomplete, ranked history/bookmark suggestions,
  live search suggestions, unfinished typing kept per tab
- Bookmarks as icons in an always-visible sidebar (left or right) or a bar under the address bar; drag to reorder,
  right-click to edit; "Bookmark added" box, bookmarks manager with folders, HTML import/export
- Everything drawn by Searchable in its own style: downloads panel, right-click menus, find bar, print box (printer or PDF),
  page dialogs (alert/confirm/prompt/leave site), permission, sign-in and "open app" prompts, error pages,
  link status bubble and tooltips
- History with search, zoom, full screen, DevTools, private windows, session restore
- Built-in ad & tracker blocker (EasyList, EasyPrivacy, uBlock filters, Adblock Warning Removal List) with stealth
  blocking, stand-in ad libraries and anti-adblock scriptlets
- Chrome extensions from the Chrome Web Store or Edge Add-ons (the store's own button becomes "Add to Searchable"),
  or unpacked; extensions work in every account
- Identifies as Chromium + Searchable to websites (not as Microsoft Edge)
- First-run setup; import of bookmarks, history and extensions from Chrome, Edge, Brave, Helium, Vivaldi, Opera,
  Chromium and Firefox-based browsers
- Crash-safe storage: one background writer, atomic writes with retries, `.bak` copies

## Keyboard shortcuts

Ctrl+T new tab · Ctrl+W close · Ctrl+Shift+T reopen · Ctrl+Tab / Ctrl+1..9 switch · Ctrl+L address bar ·
Ctrl+D bookmark · Ctrl+F find · Ctrl+P print · Ctrl+H history · Ctrl+J downloads · Ctrl+Shift+O bookmarks · Ctrl+, settings ·
Ctrl+N / Ctrl+Shift+N new / private window · F11 full screen · F12 DevTools

## Known limits

- Saved passwords and cookies can't be imported from other browsers (they're encrypted so only
  the original browser can read them).
- Extensions run on WebView2's extension support: content extensions work; ones relying on
  Chrome-only browser UI may not.
- No ad blocker is undetectable; filter lists update automatically every 4 days.
- The engine's own password-save and autofill bubbles can't be restyled.

## Debugging

Set `SEARCHABLE_LOG=1` to write `debug.log` in the data folder (page load and suggestion timings).
Set `SEARCHABLE_DATA=<folder>` to run with a separate data folder (e.g. for testing).

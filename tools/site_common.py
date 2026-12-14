#!/usr/bin/env python3
"""Shared constants, stylesheet, navigation bar, and redirect stub helpers for the generated web site."""
from __future__ import annotations

import html
import json
import os
import re
import subprocess

SITE_BASE_URL = "https://physics.misera.org"
LEGACY_BASE_URL = "https://modemuser.github.io/physics"
REPO_URL = "https://github.com/modemuser/physics"
SITE_TITLE = "Generating the Effective Theories of Physics from Counts and Reflections"
SITE_SUBTITLE = "From quarks to water: Einstein, Dirac, Schrödinger and Bell on one ladder"
MATHJAX_HEAD = (
    "<script>window.MathJax = { tex: { inlineMath: [['$', '$'], ['\\\\(', '\\\\)']] } };</script>\n"
    "<script id='MathJax-script' async src='https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js'></script>\n"
)

SITE_CSS = """\
:root {
  --bg: #fbfaf7;
  --fg: #1c1b19;
  --muted: #6b675f;
  --line: #dcd8cf;
  --panel: #f3f0e9;
  --lean: #1f7a4d;
  --acc: #7a4b1f;
  --link: #8f4f12;
  --warn: #9a3412;
  --warnbg: #fff4ec;
  --ok: #166534;
  --okbg: #dcfce7;
  --code: #f0ede5;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --bg: #16161a;
    --fg: #e8e6e1;
    --muted: #9a968d;
    --line: #33333b;
    --panel: #1e1e24;
    --lean: #5fd39a;
    --acc: #e0a66b;
    --link: #e6ad72;
    --warn: #f0946d;
    --warnbg: #2a1d17;
    --ok: #6ee7b7;
    --okbg: #142a1f;
    --code: #23232b;
  }
}
:root[data-theme="dark"] {
  --bg: #16161a;
  --fg: #e8e6e1;
  --muted: #9a968d;
  --line: #33333b;
  --panel: #1e1e24;
  --lean: #5fd39a;
  --acc: #e0a66b;
  --link: #e6ad72;
  --warn: #f0946d;
  --warnbg: #2a1d17;
  --ok: #6ee7b7;
  --okbg: #142a1f;
  --code: #23232b;
}
* { box-sizing: border-box; }
html { scroll-behavior: smooth; }
body {
  margin: 0;
  background: var(--bg);
  color: var(--fg);
  font: 17px/1.6 Georgia, "Iowan Old Style", "Times New Roman", serif;
}
a, a:visited { color: var(--link); text-decoration: none; }
a:hover { text-decoration: underline; }
code, pre {
  font: 13px/1.45 ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
}
code {
  background: var(--code);
  padding: 0.08rem 0.28rem;
  border-radius: 4px;
}
pre {
  background: var(--code);
  padding: 0.75rem 0.95rem;
  border-radius: 6px;
  overflow-x: auto;
}
.site-wrap {
  max-width: 72rem;
  margin: 0 auto;
  padding: 0 1.2rem 5rem;
}
.site-narrow {
  max-width: 54rem;
}
.hero {
  padding: 0.4rem 0 1.4rem;
  border-bottom: 1px solid var(--line);
  margin-bottom: 1.8rem;
}
.hero h1 {
  font-size: 2.15rem;
  line-height: 1.18;
  margin: 0.2rem 0 0.5rem;
  letter-spacing: -0.01em;
}
.hero .lead {
  font-size: 1.12rem;
  margin: 0.4rem 0 0.7rem;
  max-width: 52rem;
}
.meta-line {
  font: 13px/1.45 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
}
p.meta-line { margin: 0.5rem 0; }
.doors {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(15.5rem, 1fr));
  gap: 1rem;
  margin: 1.2rem 0 2rem;
}
.doors-five {
  grid-template-columns: 1fr;
}
@media (min-width: 46rem) {
  .doors-five {
    grid-template-columns: repeat(6, minmax(0, 1fr));
  }
  .doors-five > .door:nth-child(-n+3) {
    grid-column: span 2;
  }
  .doors-five > .door:nth-child(n+4) {
    grid-column: span 3;
  }
}
.door {
  display: flex;
  flex-direction: column;
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 10px;
  padding: 1rem 1.1rem;
}
.door h2 {
  font: 600 1.05rem/1.3 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  margin: 0 0 0.35rem;
}
.door p { margin: 0 0 0.7rem; font-size: 0.95rem; }
.door .links {
  margin-top: auto;
  font: 13px/1.5 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  display: flex;
  flex-wrap: wrap;
  gap: 0.35rem 0.75rem;
}
.panel {
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 10px;
  padding: 0.95rem 1.1rem;
  margin: 1rem 0;
}
.kpis {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(12rem, 1fr));
  gap: 0.85rem;
  margin: 1rem 0 1.4rem;
}
.kpi {
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 10px;
  padding: 0.8rem 1rem;
}
.kpi .label {
  font: 600 11px/1.3 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  text-transform: uppercase;
  letter-spacing: 0.06em;
  color: var(--muted);
}
.kpi .val {
  font: 700 1.55rem/1.25 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  margin: 0.25rem 0 0.15rem;
}
.kpi .sub {
  font: 13px/1.4 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
}
.badge {
  display: inline-block;
  font: 600 12px/1.2 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  padding: 0.15rem 0.5rem;
  border-radius: 999px;
  border: 1px solid var(--line);
  background: var(--panel);
  color: var(--muted);
}
.badge-ok { background: var(--okbg); color: var(--ok); border-color: transparent; }
.badge-warn { background: var(--warnbg); color: var(--warn); border-color: transparent; }
.badge-lean { color: var(--lean); border-color: var(--lean); }
table.data {
  width: 100%;
  border-collapse: collapse;
  margin: 0.9rem 0 1.4rem;
  font: 14px/1.45 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
}
table.data th, table.data td {
  text-align: left;
  padding: 0.42rem 0.65rem;
  border-bottom: 1px solid var(--line);
  vertical-align: top;
}
table.data th {
  font-size: 12px;
  text-transform: uppercase;
  letter-spacing: 0.04em;
  color: var(--muted);
  border-bottom: 1.5px solid var(--muted);
}
table.data td.num, table.data th.num {
  text-align: right;
  font-variant-numeric: tabular-nums;
}
.chart-box {
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 10px;
  padding: 0.9rem 1rem;
  margin: 1rem 0 1.4rem;
  overflow-x: auto;
}
.chart-box svg, .chart-box canvas { max-width: 100%; display: block; }
.tooltip {
  font: 13px/1.45 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  margin-top: 0.5rem;
  min-height: 1.4em;
  color: var(--muted);
}
.sheet-scroll {
  overflow-x: auto;
  border: 1px solid var(--line);
  border-radius: 8px;
  background: var(--bg);
}
table.sheet {
  border-collapse: collapse;
  font-size: 13px;
  line-height: 1.38;
  min-width: 100%;
}
table.sheet th, table.sheet td {
  border: 1px solid var(--line);
  padding: 0.35rem 0.48rem;
  vertical-align: top;
  min-width: 8.5rem;
}
table.sheet th.rowhead, table.sheet td.rowhead {
  font-weight: 600;
  background: var(--panel);
  min-width: 9rem;
  position: sticky;
  left: 0;
  z-index: 1;
}
table.sheet tr.band th {
  background: var(--panel);
  color: var(--muted);
  font: italic 600 12px/1.3 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  text-align: left;
}
table.sheet td.open { background: color-mix(in srgb, var(--line) 42%, transparent); }
table.sheet td.na { color: var(--muted); text-align: center; }
table.sheet .consts {
  display: block;
  margin-top: 0.25rem;
  color: var(--link);
  font-size: 12px;
}
table.sheet .src {
  display: block;
  margin-top: 0.25rem;
  color: var(--muted);
  font: 11px/1.3 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
}
.anchor-alias {
  display: block;
  position: relative;
  top: -1rem;
  visibility: hidden;
  height: 0;
}
.home-lead {
  font-size: 1.03rem;
  line-height: 1.62;
  max-width: 58rem;
  margin: 0.7rem 0 0.9rem;
}
.quick-links {
  font: 13px/1.55 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
  display: flex;
  flex-wrap: wrap;
  gap: 0.25rem 0.65rem;
  margin-top: 0.5rem;
}
.sec-note {
  font: 14px/1.5 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
  margin: 0.25rem 0 0.9rem;
}
.cards {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(21rem, 1fr));
  gap: 0.9rem;
  margin: 0.85rem 0 2rem;
}
.card {
  display: flex;
  flex-direction: column;
  gap: 0.42rem;
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 10px;
  padding: 0.9rem 1.05rem;
  min-width: 0;
  max-width: 100%;
  overflow: hidden;
}
.card-miss {
  border-left: 3px solid var(--warn);
}
.card-head {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.3rem 0.5rem;
}
.card-id {
  font: 600 12px/1.2 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
}
.card-claim {
  font: 600 1rem/1.38 Georgia, "Iowan Old Style", "Times New Roman", serif;
  margin: 0;
}
.card-formula {
  font-size: 0.94rem;
  min-width: 0;
  max-width: 100%;
  overflow-x: auto;
  overflow-y: hidden;
  padding: 0.1rem 0;
}
.card-formula mjx-container {
  max-width: 100%;
  overflow-x: auto;
  overflow-y: hidden;
  vertical-align: middle;
}
.card-metric {
  font: 600 13px/1.45 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--fg);
  margin: 0;
}
.card-doc {
  font: 13px/1.48 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
  margin: 0;
}
.card-links {
  margin-top: auto;
  padding-top: 0.3rem;
  border-top: 1px solid var(--line);
  font: 12.5px/1.5 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  display: flex;
  flex-wrap: wrap;
  gap: 0.25rem 0.65rem;
}
.method-strip {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(15rem, 1fr));
  gap: 0.8rem;
  margin: 0.85rem 0 1rem;
}
.method-item {
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 8px;
  padding: 0.75rem 0.95rem;
  font: 14px/1.48 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  min-width: 0;
}
.method-item h3 {
  font: 600 14px/1.3 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  margin: 0 0 0.3rem;
}
.method-item p { margin: 0; color: var(--muted); font-size: 13px; }
.counts-foot {
  margin-top: 2rem;
  padding: 0.75rem 1rem;
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 8px;
  font: 13px/1.55 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
  overflow-wrap: anywhere;
}
.counts-foot strong { color: var(--fg); }
.card-claim, .card-metric, .card-doc, .card-links, .card-links a, .card-links code, .home-lead {
  overflow-wrap: anywhere;
}
@media (max-width: 640px) {
  .site-wrap { padding: 0 0.85rem 3.5rem; }
  .hero h1 { font-size: 1.55rem; }
  .cards { grid-template-columns: minmax(0, 1fr); gap: 0.75rem; }
  .method-strip { grid-template-columns: minmax(0, 1fr); }
  .card { padding: 0.8rem 0.85rem; }
}
footer.site-foot {
  margin-top: 2.5rem;
  padding-top: 0.9rem;
  border-top: 1px solid var(--line);
  font: 13px/1.45 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
}
"""

# The one site menu (14 Dec: "the menu kind of jumps all over the place"): every page of the site carries this bar,
# made by site_nav(), with the same items in the same order, at the top of the page, full width, one fixed height
# (it never wraps: on a narrow screen it scrolls sideways). Its colours are its own (--sn-*), following the site's
# theme (data-theme on <html>, else the system's), so it looks the same on pages whose own palettes differ.
# A page's own sub-links go in a line of class "subnav" under the page's title, never in a second bar.
SITE_NAV_HEIGHT_PX = 44
SITE_NAV_CSS = """\
:root {
  --sn-bg: #fbfaf7; --sn-fg: #1c1b19; --sn-muted: #6b675f; --sn-line: #dcd8cf; --sn-panel: #f3f0e9; --sn-acc: #7a4b1f;
  --sn-link: #8f4f12; --sn-h: %(h)dpx;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --sn-bg: #16161a; --sn-fg: #e8e6e1; --sn-muted: #9a968d; --sn-line: #33333b; --sn-panel: #1e1e24; --sn-acc: #e0a66b;
    --sn-link: #e6ad72;
  }
}
:root[data-theme="dark"] {
  --sn-bg: #16161a; --sn-fg: #e8e6e1; --sn-muted: #9a968d; --sn-line: #33333b; --sn-panel: #1e1e24; --sn-acc: #e0a66b;
  --sn-link: #e6ad72;
}
header.sitebar {
  box-sizing: border-box;
  display: block;
  position: relative;
  z-index: 40;
  margin: 0;
  padding: 0;
  height: var(--sn-h);
  background: var(--sn-bg);
  border-bottom: 1px solid var(--sn-line);
}
header.sitebar.fixed { position: fixed; top: 0; left: 0; right: 0; }
.sitenav {
  box-sizing: border-box;
  max-width: 1152px;   /* px, not rem: some pages set their own root size; = 72rem of the site pages */
  height: calc(var(--sn-h) - 1px);
  margin: 0 auto;
  padding: 0 19.2px;
  display: flex;
  flex-wrap: nowrap;
  align-items: center;
  gap: 0 16px;
  overflow-x: auto;
  overflow-y: hidden;
  white-space: nowrap;
  scrollbar-width: none;
  font: 13px/1.4 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  letter-spacing: normal;
  text-transform: none;
}
.sitenav::-webkit-scrollbar { display: none; }
.sitenav a, .sitenav a:visited {
  display: inline;
  flex: none;
  margin: 0;
  padding: 0;
  border: 0;
  color: var(--sn-acc);
  background: none;
  text-decoration: none;
  font: inherit;
}
.sitenav a:hover { text-decoration: underline; }
.sitenav a.home, .sitenav a.home:visited { color: var(--sn-fg); font-weight: 600; margin-right: 5px; }
.sitenav a[aria-current] {
  color: var(--sn-fg);
  text-decoration: underline;
  text-decoration-thickness: 2px;
  text-underline-offset: 5px;
  text-decoration-color: var(--sn-acc);
}
.sitenav a.home[aria-current] { text-decoration: none; }
.sitenav .sep { flex: none; color: var(--sn-line); }
.sitenav a.repo .gh-ico { display: none; width: 14px; height: 14px; }
.sitenav .wbtheme {
  flex: none;
  margin: 0 0 0 auto;
  min-width: 5.6em;
  font: 12px/1 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--sn-muted);
  background: var(--sn-panel);
  border: 1px solid var(--sn-line);
  border-radius: 6px;
  padding: 4px 9px;
  cursor: pointer;
}
.sitenav .wbtheme:hover { color: var(--sn-fg); border-color: var(--sn-muted); }
@media (max-width: 640px) {
  .sitenav { gap: 0 10px; padding: 0 12px; }
  .sitenav a.home { margin-right: 0; }
  .sitenav .sep { display: none; }
  .sitenav a.repo { display: inline-flex; align-items: center; }
  .sitenav a.repo .gh-ico { display: block; }
  .sitenav a.repo .gh-lbl { display: none; }
  .sitenav .wbtheme { min-width: 0; padding: 4px 7px; }
  .sitenav .wbtheme .wbt { display: none; }
}
@media (max-width: 480px) {
  .sitenav { font-size: 12px; gap: 0 6px; padding: 0 8px; }
  .sitenav .wbtheme { padding: 3px 6px; }
}
@media print { header.sitebar { display: none; } }
.subnav {
  font: 13px/1.5 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--sn-muted);
  margin: 0.3rem 0 1.2rem;
}
.subnav a, .subnav a:visited { color: var(--sn-link); text-decoration: none; }
.subnav a:hover { text-decoration: underline; }
.subnav a[aria-current] { color: var(--sn-fg); font-weight: 600; }
""" % {"h": SITE_NAV_HEIGHT_PX}
SITE_CSS = SITE_CSS + SITE_NAV_CSS

# The menu's items, in order: (key, label, address from the site's root). The check (tools/check_site_nav.py) reads
# this list; a page that shows another list, or another order, fails it.
SITE_NAV_ITEMS = (
    ("home", "physics", "index.html"),
    ("read", "Read", "note.html"),
    ("see", "See", "holodeck/index.html"),
    ("sheets", "Sheets", "sheets/index.html"),
    ("status", "Status", "status/index.html"),
    ("map", "Map", "one-map.html"),
    ("claims", "Claims", "claims/index.html"),
)
SITE_NAV_EXTERNAL = (("repo", "GitHub", REPO_URL),)

# Which menu item a page belongs to, by its address in site/ (first match wins).
_SECTION_RULES = (
    ("claims/", "claims"), ("sheets/", "sheets"), ("status/", "status"), ("holodeck/", "see"), ("sims/", "see"),
    ("paper/", "read"), ("s/", "map"),
    ("index.html", "home"),
    ("note.html", "read"), ("letter.html", "read"), ("article.html", "read"), ("article-illustrated.html", "read"),
    ("book.html", "read"), ("questions.html", "read"), ("method.html", "read"), ("how-it-was-made.html", "read"),
    ("two_stars.html", "see"),
    ("one-map.html", "map"), ("crystal.html", "map"), ("crystal-old.html", "map"),
)


def nav_section_for(rel_path: str) -> str:
    """The menu item a page marks as its own, from its address relative to site/ ('' when none)."""
    rel = rel_path.replace(os.sep, "/").lstrip("./")
    for pat, key in _SECTION_RULES:
        if pat.endswith("/") and rel.startswith(pat):
            return key
        if rel == pat:
            return key
    return ""


def nav_prefix_for(rel_path: str) -> str:
    """'../' once per folder between the page and site/'s root."""
    return "../" * rel_path.replace(os.sep, "/").strip("/").count("/")


def site_nav_style() -> str:
    """The menu's stylesheet, for a page that does not link site.css."""
    return "<style id='sitenav-css'>\n" + SITE_NAV_CSS + "</style>"


def site_version(root: str) -> str:
    vf = os.path.join(root, "paper", "version.tex")
    if os.path.isfile(vf):
        try:
            txt = open(vf, encoding="utf-8").read()
            m = re.search(r"\\paperversion\}\{([^}]*)\}", txt)
            if m and m.group(1).strip():
                return m.group(1).strip()
        except OSError:
            pass
    try:
        out = subprocess.run(
            ["git", "-C", root, "describe", "--tags", "--always"],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        if out:
            return out
    except Exception:
        pass
    return "draft"


def theme_init_script() -> str:
    return (
        "<script>try { var t = localStorage.getItem('eu-theme'); "
        "if (t) document.documentElement.setAttribute('data-theme', t); } catch (e) {}</script>"
    )


def theme_toggle_script() -> str:
    """The menu's theme button: sets data-theme on <html>, keeps it in localStorage ('eu-theme') and tells the page by
    an 'eu-theme' event on document (pages with their own colours, the map and the crystal, listen for it)."""
    return (
        "<script>(function () { var b = document.getElementById('wbtheme'), r = document.documentElement;\n"
        "  if (!b) return;\n"
        "  function now() { return r.getAttribute('data-theme') || "
        "(matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light'); }\n"
        "  function say() { b.innerHTML = now() === 'dark' ? '\\u2600<span class=\"wbt\"> light</span>' "
        ": '\\u263E<span class=\"wbt\"> dark</span>'; }\n"
        "  b.onclick = function () { var t = now() === 'dark' ? 'light' : 'dark'; "
        "r.setAttribute('data-theme', t); try { localStorage.setItem('eu-theme', t); } catch (e) {} say(); "
        "try { document.dispatchEvent(new CustomEvent('eu-theme', { detail: t })); } catch (e) {} };\n"
        "  say(); })();</script>"
    )


GH_ICON_SVG = (
    "<svg class='gh-ico' viewBox='0 0 16 16' width='14' height='14' aria-hidden='true' fill='currentColor'>"
    "<path d='M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 "
    "0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53"
    ".63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 "
    "0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 "
    "1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 "
    "3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 0 0 "
    "16 8c0-4.42-3.58-8-8-8Z'/></svg>"
)


def site_nav(active: str = "", prefix: str = "") -> str:
    """The one site menu: a full-width bar with SITE_NAV_ITEMS in their order, the item of the page's section marked
    with aria-current (still a link), GitHub, and the theme button. prefix is '../' once per folder below site/."""
    parts = []
    for key, label, href in SITE_NAV_ITEMS:
        cls = " class='home'" if key == "home" else ""
        cur = " aria-current='page'" if key == active else ""
        text = f"&#8962; {html.escape(label)}" if key == "home" else html.escape(label)
        parts.append(f"<a{cls} href='{html.escape(prefix + href)}'{cur}>{text}</a>")
    for _key, label, href in SITE_NAV_EXTERNAL:
        parts.append(
            f"<span class='sep'>·</span><a class='repo' href='{html.escape(href)}' "
            f"aria-label='{html.escape(label)}' title='{html.escape(label)}'>"
            f"{GH_ICON_SVG}<span class='gh-lbl'>{html.escape(label)}</span></a>"
        )
    parts.append(
        "<button class='wbtheme' id='wbtheme' type='button' "
        "aria-label='switch between the light and the dark theme' "
        "title='switch between the light and the dark theme'></button>"
    )
    return ("<header class='sitebar'><nav class='sitenav' aria-label='Site'>" + "".join(parts) + "</nav></header>")


def subnav(links: list[tuple[str, str]], current: str = "") -> str:
    """A page's own sub-links, as one secondary line (under the page's title): [(label, href)], the current one marked."""
    out = []
    for label, href in links:
        cur = " aria-current='page'" if label == current else ""
        out.append(f"<a href='{html.escape(href)}'{cur}>{html.escape(label)}</a>")
    return "<p class='subnav'>" + " · ".join(out) + "</p>"


def insert_site_nav(raw: str, active: str, prefix: str, fixed: bool = False, extra_css: str = "") -> str:
    """Put the site's menu into a page made elsewhere (self-contained, its own styles): the theme script and the menu's
    stylesheet into <head>, the menu right after <body>, the theme button's script before </body>. With fixed, the
    bar is fixed at the top (for full-window pages that do not scroll); extra_css moves the page's own fixed parts."""
    head = theme_init_script() + "\n" + site_nav_style() + ("\n<style>" + extra_css + "</style>" if extra_css else "")
    if "</head>" in raw:
        raw = raw.replace("</head>", head + "\n</head>", 1)
    elif "<body" in raw:
        k = raw.index("<body")
        raw = raw[:k] + head + "\n" + raw[k:]
    else:
        raw = head + "\n" + raw
    nav = site_nav(active=active, prefix=prefix)
    if fixed:
        nav = nav.replace("<header class='sitebar'>", "<header class='sitebar fixed'>", 1)
    m = re.search(r"<body[^>]*>", raw)
    if m:
        raw = raw[:m.end()] + "\n" + nav + raw[m.end():]
    else:
        raw = raw.replace("</style>", "</style>\n<body>\n" + nav, 1) if "</style>" in raw else nav + raw
    if "</body>" in raw:
        raw = raw.replace("</body>", theme_toggle_script() + "\n</body>", 1)
    else:
        raw = raw + "\n" + theme_toggle_script() + "\n"
    return raw


def redirect_stub_html(target_rel: str, canonical_url: str, title: str, label: str) -> str:
    """Minimal redirect page preserving #anchor when present."""
    t_esc = html.escape(target_rel, quote=True)
    c_esc = html.escape(canonical_url, quote=True)
    # Split off any default fragment on target_rel so window.location.hash overrides if given
    if "#" in target_rel:
        base, frag = target_rel.split("#", 1)
        js_target = f"{json.dumps(base)} + (location.hash || {json.dumps('#' + frag)})"
    else:
        js_target = f"{json.dumps(target_rel)} + (location.hash || '')"
    return (
        "<!DOCTYPE html>\n"
        "<html lang='en'>\n"
        "<head>\n"
        "<meta charset='utf-8'>\n"
        f"<title>{html.escape(title)}</title>\n"
        f"<link rel='canonical' href='{c_esc}'>\n"
        f"<meta http-equiv='refresh' content='0; url={t_esc}'>\n"
        f"<script>location.replace({js_target});</script>\n"
        "</head>\n"
        "<body>\n"
        f"<p>Moved to <a href='{t_esc}'>{html.escape(label)}</a>.</p>\n"
        "</body>\n"
        "</html>\n"
    )

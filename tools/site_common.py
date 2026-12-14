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
SITE_SUBTITLE = "Einstein, Dirac, Schrödinger and Bell on one ladder, from quarks to water"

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
.sitenav {
  font: 13px/1.4 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.45rem 1rem;
  padding: 0.75rem 0;
  border-bottom: 1px solid var(--line);
  margin-bottom: 1.4rem;
}
.sitenav a, .sitenav a:visited { color: var(--acc); text-decoration: none; }
.sitenav a:hover { text-decoration: underline; }
.sitenav a.home, .sitenav a.home:visited { color: var(--fg); font-weight: 600; margin-right: 0.35rem; }
.sitenav b { color: var(--fg); }
.sitenav .sep { color: var(--line); }
.sitenav .wbtheme {
  margin-left: auto;
  font: 12px/1 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 6px;
  padding: 4px 9px;
  cursor: pointer;
}
.sitenav .wbtheme:hover { color: var(--fg); border-color: var(--muted); }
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
footer.site-foot {
  margin-top: 2.5rem;
  padding-top: 0.9rem;
  border-top: 1px solid var(--line);
  font: 13px/1.45 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  color: var(--muted);
}
"""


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
    return (
        "<script>(function () { var b = document.getElementById('wbtheme'), r = document.documentElement;\n"
        "  if (!b) return;\n"
        "  function now() { return r.getAttribute('data-theme') || "
        "(matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light'); }\n"
        "  function say() { b.textContent = now() === 'dark' ? '\\u2600 light' : '\\u263E dark'; }\n"
        "  b.onclick = function () { var t = now() === 'dark' ? 'light' : 'dark'; "
        "r.setAttribute('data-theme', t); try { localStorage.setItem('eu-theme', t); } catch (e) {} say(); };\n"
        "  say(); })();</script>"
    )


def site_nav(active: str = "", prefix: str = "") -> str:
    links = [
        ("home", "physics", f"{prefix}index.html"),
        ("read", "Read", f"{prefix}note.html"),
        ("see", "See", f"{prefix}holodeck/index.html"),
        ("sheets", "Sheets", f"{prefix}sheets/index.html"),
        ("status", "Status", f"{prefix}status/index.html"),
        ("map", "Map", f"{prefix}one-map.html"),
        ("claims", "Claims", f"{prefix}claims/index.html"),
    ]
    parts = []
    for key, label, href in links:
        if key == "home":
            if active == "home":
                parts.append(f"<b class='home'>&#8962; {html.escape(label)}</b>")
            else:
                parts.append(f"<a class='home' href='{html.escape(href)}'>&#8962; {html.escape(label)}</a>")
        elif key == active:
            parts.append(f"<b>{html.escape(label)}</b>")
        else:
            parts.append(f"<a href='{html.escape(href)}'>{html.escape(label)}</a>")
    parts.append(f"<span class='sep'>·</span><a href='{REPO_URL}'>GitHub</a>")
    parts.append(
        "<button class='wbtheme' id='wbtheme' type='button' "
        "title='switch between the light and the dark theme'></button>"
    )
    return "<nav class='sitenav' aria-label='Site'>" + "".join(parts) + "</nav>"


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

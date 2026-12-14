#!/usr/bin/env python3
"""Check that every page of the built site carries the one site menu (tools/site_common.site_nav).

For each HTML page in site/ (redirect stubs and the holodeck's embedded scene files aside):
  - exactly one menu (<header class='sitebar'> holding <nav class='sitenav'>), right after <body>, and no older bar
    (the web book's "wbnav", the claim pages' "nav.top");
  - its items are SITE_NAV_ITEMS and the GitHub link, in that order, with the prefix of the page's depth;
  - the item of the page's section (site_common.nav_section_for) and no other is marked aria-current;
  - every link of the menu resolves to a file in site/;
  - the menu's stylesheet is there (site.css or claims.css linked, or the inline <style id='sitenav-css'>), and the
    theme button's script.

    python3 tools/check_site_nav.py [--site site]      exit 1 and a list of problems if any page fails
"""
from __future__ import annotations

import argparse
import html
import os
import re
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from site_common import (  # noqa: E402
    SITE_NAV_EXTERNAL,
    SITE_NAV_ITEMS,
    nav_prefix_for,
    nav_section_for,
)

# embedded parts of other pages (the holodeck's scenes and their libraries), not pages one browses to
EXEMPT_PREFIXES = ("holodeck/scenes/", "holodeck/lib/", "holodeck/data/")
REDIRECT_RE = re.compile(r"http-equiv=['\"]refresh['\"]", re.I)
BAR_RE = re.compile(r"<header class='sitebar(?: fixed)?'><nav class='sitenav' aria-label='Site'>(.*?)</nav></header>", re.S)
A_RE = re.compile(r"<a\b([^>]*)>(.*?)</a>", re.S)
OLD_BARS = ("class=\"wbnav\"", "<nav class='top'>")


def _attr(attrs: str, name: str) -> str | None:
    m = re.search(name + r"\s*=\s*(['\"])(.*?)\1", attrs)
    return html.unescape(m.group(2)) if m else None


def expected_items(rel: str) -> list[tuple[str, str]]:
    prefix = nav_prefix_for(rel)
    out = [(("⌂ " + label) if key == "home" else label, prefix + href) for key, label, href in SITE_NAV_ITEMS]
    out += [(label, href) for _k, label, href in SITE_NAV_EXTERNAL]
    return out


def check_page(site_dir: str, rel: str, text: str, css_cache: dict[str, str]) -> list[str]:
    probs: list[str] = []
    bars = BAR_RE.findall(text)
    if len(bars) != 1:
        return [f"{rel}: {len(bars)} site menus (want exactly 1)"]
    m_body = re.search(r"<body[^>]*>\s*", text)
    if not m_body or not text[m_body.end():].startswith("<header class='sitebar"):
        probs.append(f"{rel}: the menu is not the first thing after <body>")
    if text.count("class='sitenav'") + text.count('class="sitenav"') != 1:
        probs.append(f"{rel}: more than one element of class sitenav")
    for old in OLD_BARS:
        if old in text:
            probs.append(f"{rel}: an older menu is still there ({old})")
    got = []
    current = []
    for attrs, inner in A_RE.findall(bars[0]):
        label = html.unescape(re.sub(r"<[^>]+>", "", inner)).strip()
        href = _attr(attrs, "href") or ""
        got.append((label, href))
        if _attr(attrs, "aria-current") is not None:
            current.append(label)
    want = expected_items(rel)
    if got != want:
        probs.append(f"{rel}: menu items {got} differ from {want}")
    section = nav_section_for(rel)
    want_cur = [lab for (key, _l, _h), (lab, _h2) in zip(SITE_NAV_ITEMS, want) if key == section]
    if current != want_cur:
        probs.append(f"{rel}: marked {current}, want {want_cur} (section {section or 'none'})")
    page_dir = os.path.dirname(os.path.join(site_dir, rel))
    for label, href in got:
        if re.match(r"^[a-z]+:", href):
            continue
        target = os.path.normpath(os.path.join(page_dir, href.split("#", 1)[0].split("?", 1)[0]))
        if not os.path.isfile(target):
            probs.append(f"{rel}: menu link {label!r} -> {href} does not resolve to a file in site/")
    styled = "id='sitenav-css'" in text
    if not styled:
        for href in re.findall(r"<link rel='stylesheet' href='([^']+)'", text) + re.findall(r'<link rel="stylesheet" href="([^"]+)"', text):
            path = os.path.normpath(os.path.join(page_dir, href))
            if path not in css_cache:
                css_cache[path] = open(path, encoding="utf-8").read() if os.path.isfile(path) else ""
            if "header.sitebar" in css_cache[path]:
                styled = True
    if not styled:
        probs.append(f"{rel}: the menu's stylesheet is missing")
    if "id='wbtheme'" not in bars[0] or "localStorage.setItem('eu-theme'" not in text:
        probs.append(f"{rel}: the theme button or its script is missing")
    return probs


def check_site_nav(site_dir: str) -> tuple[int, list[str]]:
    """(pages checked, problems)."""
    probs: list[str] = []
    css_cache: dict[str, str] = {}
    n = 0
    for dp, dns, fns in os.walk(site_dir):
        dns.sort()
        for fn in sorted(fns):
            if not fn.endswith(".html"):
                continue
            rel = os.path.relpath(os.path.join(dp, fn), site_dir).replace(os.sep, "/")
            if rel.startswith(EXEMPT_PREFIXES):
                continue
            text = open(os.path.join(dp, fn), encoding="utf-8", errors="replace").read()
            if REDIRECT_RE.search(text[:2000]):
                continue
            n += 1
            probs += check_page(site_dir, rel, text, css_cache)
    return n, probs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    a = ap.parse_args(argv)
    n, probs = check_site_nav(a.site)
    if n == 0:
        print("check_site_nav: no pages found; build the site first (tools/build_site.sh)")
        return 1
    if probs:
        print(f"check_site_nav: {len(probs)} problem(s) in {n} pages:")
        for p in probs[:200]:
            print("  " + p)
        return 1
    print(f"check_site_nav: {n} pages carry the one menu, same items and order, the right item marked, every link resolves.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Check that every page of the built site obeys docs/SITE-NAV.md.

Enforces Rules 1-9 against SITE_HOME, SITE_SECTIONS and SITE_NAV_EXTERNAL in tools/site_common.py:
  1. Exactly one <nav> (<nav class='sitenav'> inside <header class='sitebar'> right after <body>), no older bars.
  2. Top bar matches SITE_HOME + SITE_SECTIONS + SITE_NAV_EXTERNAL, right section marked aria-current.
  3. Section pages carry an identical <p class='subnav'> matching SITE_SECTIONS, right page marked aria-current.
  4. Item pages carry <p class='breadcrumb'> (Section > ... > This page), every part but the last a link.
  5. BFS from index.html reaches every non-redirect page within 2 clicks (section/index) or 3 clicks (item).
  7. Only GitHub leaves the site in bar/lines (class 'external', rel='noopener', mark); CSS marks external body links.
  9. At most 7 sections in the bar and 9 pages in a section line.
With the browser, also: the bars' geometry at 1280x800 and 390x844, and every anchor jump (a load with a fragment,
a click on an in-page link) lands its target just below the sticky bars, not under them.

    python3 tools/check_site_nav.py [--site site]      exit 1 and a list of problems if any check fails
"""
from __future__ import annotations

import argparse
import base64
import collections
import contextlib
import functools
import html
from html.parser import HTMLParser
import http.server
import json
import os
import posixpath
import re
import socket
import socketserver
import struct
import subprocess
import sys
import tempfile
import time
import urllib.parse
import urllib.request

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from site_common import (  # noqa: E402
    ANALYTICS_HEAD,
    SITE_HOME,
    SITE_NAV_EXTERNAL,
    SITE_SECTIONS,
    nav_prefix_for,
    nav_section_for,
    section_by_key,
    section_page_for,
)

# embedded parts of other pages (the holodeck's scenes and their libraries; Visuals' pieces, each a frame of
# visuals/index.html with its own small way back), not pages one browses to
EXEMPT_PREFIXES = ("holodeck/scenes/", "holodeck/lib/", "holodeck/data/")
EMBEDDED_RE = re.compile(r"visuals/[^/]+/")
# pages the host serves on its own: 404.html stands at any missing address, so its links are absolute ('/index.html')
# and nothing links to it (tools/test_site_meta.py checks it)
HOST_PAGES = ("404.html",)
REDIRECT_RE = re.compile(r"http-equiv=['\"]refresh['\"]", re.I)
META_REFRESH_URL_RE = re.compile(
    r"<meta[^>]+http-equiv=['\"]?refresh['\"]?[^>]+content=['\"][^'\"]*url=([^'\">\s]+)",
    re.I,
)
BAR_RE = re.compile(
    r"<header class=['\"]sitebar(?: fixed)?['\"]><nav class=['\"]sitenav['\"] aria-label=['\"]Site['\"]>(.*?)</nav></header>",
    re.S,
)
SUBBAR_AFTER_BAR_RE = re.compile(
    r"^\s*<div class=['\"]subbar(?: fixed)?['\"]><div class=['\"]subbar-in['\"]><p class=['\"]subnav['\"]>",
    re.S,
)
NAV_TAG_RE = re.compile(r"<nav\b", re.I)
SUBNAV_RE = re.compile(r"<p\b[^>]*class=['\"][^'\"]*\bsubnav\b[^'\"]*['\"][^>]*>(.*?)</p>", re.S)
BREADCRUMB_RE = re.compile(r"<p\b[^>]*class=['\"][^'\"]*\bbreadcrumb\b[^'\"]*['\"][^>]*>(.*?)</p>", re.S)
A_RE = re.compile(r"<a\b([^>]*)>(.*?)</a>", re.S)
HREF_RE = re.compile(r"<a\b[^>]*\bhref\s*=\s*(?:\"([^\"]*)\"|'([^']*)')", re.S | re.I)
OLD_BARS = ('class="wbnav"', "<nav class='top'>", 'class="pages"')


def _attr(attrs: str, name: str) -> str | None:
    m = re.search(name + r"\s*=\s*(['\"])(.*?)\1", attrs)
    return html.unescape(m.group(2)) if m else None


def _clean_text(fragment: str) -> str:
    txt = html.unescape(re.sub(r"<[^>]+>", "", fragment))
    return " ".join(txt.split())


def _nav_targets() -> set[str]:
    targets = {SITE_HOME[2]}
    for _key, _label, idx_href, pages in SITE_SECTIONS:
        targets.add(idx_href)
        for _pk, _pl, href in pages:
            targets.add(href)
    return targets


_CONTAINER_BLOCKS = {"p", "ul", "ol", "div"}
_CHILD_BLOCKS = {"p", "ul", "ol", "div", "section", "article", "table", "header", "footer", "h1", "h2", "h3", "h4", "h5", "h6"}


class _RepeatedNavScanner(HTMLParser):
    """Detect Rule 1 violations: paragraphs/lists/leaf-divs of 5+ links repeating top-bar or section-line targets."""

    def __init__(self, site_dir: str, rel: str, nav_targets: set[str]) -> None:
        super().__init__(convert_charrefs=True)
        self.site_dir = site_dir
        self.rel = rel
        self.nav_targets = nav_targets
        self.in_sitebar = 0
        self.stack: list[dict] = []
        self.probs: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        t = tag.lower()
        ad = {k.lower(): (v or "") for k, v in attrs}
        cls = ad.get("class", "").split()
        if t == "header" and "sitebar" in cls:
            self.in_sitebar += 1
            return
        if self.in_sitebar:
            return
        if t in _CHILD_BLOCKS and self.stack:
            self.stack[-1]["child_blocks"] += 1
        if t in _CONTAINER_BLOCKS:
            skip = ("subnav" in cls) or ("breadcrumb" in cls)
            self.stack.append({
                "tag": t,
                "cls": " ".join(cls),
                "skip": skip,
                "direct_links": [],
                "all_links": [],
                "child_blocks": 0,
            })
        elif t == "a" and self.stack:
            href = ad.get("href", "")
            self.stack[-1]["direct_links"].append(href)
            for frame in self.stack:
                frame["all_links"].append(href)

    def handle_endtag(self, tag: str) -> None:
        t = tag.lower()
        if t == "header" and self.in_sitebar:
            self.in_sitebar -= 1
            return
        if self.in_sitebar:
            return
        if t in _CONTAINER_BLOCKS and self.stack and self.stack[-1]["tag"] == t:
            fr = self.stack.pop()
            if fr["skip"]:
                return
            if t == "div" and fr["child_blocks"] > 0:
                return
            links = fr["direct_links"] if t == "div" else fr["all_links"]
            if len(links) < 5:
                return
            nav_hits: list[str] = []
            other: list[str] = []
            all_html_are_nav = True
            for href in links:
                if _is_external_href(href) or href.startswith("#"):
                    other.append(href)
                    continue
                frag = "#" + href.split("#", 1)[1] if "#" in href else ""
                resolved = _resolve_internal(self.site_dir, self.rel, href)
                full = (resolved + frag) if resolved else ""
                if full in self.nav_targets:
                    nav_hits.append(full)
                else:
                    other.append(full or href)
                    if resolved and resolved.endswith(".html"):
                        all_html_are_nav = False
            if (len(nav_hits) >= 5 and len(other) == 0 and len(set(nav_hits)) >= 2) or (
                len(set(nav_hits)) >= 5 and all_html_are_nav and len(nav_hits) / len(links) >= 0.75
            ):
                cls_note = f" class={fr['cls']!r}" if fr["cls"] else ""
                self.probs.append(
                    f"{self.rel}: <{t}{cls_note}> has {len(nav_hits)}/{len(links)} top-bar/section-line links (Rule 1 forbids extra navigation blocks)"
                )


def expected_bar_items(rel: str) -> list[tuple[str, str]]:
    prefix = nav_prefix_for(rel)
    out = [("⌂ " + SITE_HOME[1], prefix + SITE_HOME[2])]
    out += [(label, prefix + idx_href) for _key, label, idx_href, _pages in SITE_SECTIONS]
    out += [(label + " ↗", href) for _k, label, href in SITE_NAV_EXTERNAL]
    return out


def expected_section(rel: str) -> str:
    sp = section_page_for(rel)
    if sp is not None:
        return sp[0]
    return nav_section_for(rel)


def _is_external_href(href: str) -> bool:
    return bool(re.match(r"^[a-zA-Z][a-zA-Z0-9+.-]*:", href))


def _resolve_internal(site_dir: str, from_rel: str, href: str) -> str | None:
    """Resolve an internal href from from_rel to a site-relative POSIX path, or None if missing."""
    base = href.split("#", 1)[0].split("?", 1)[0]
    if not base:
        return from_rel
    from_dir = posixpath.dirname(from_rel)
    target_rel = posixpath.normpath(posixpath.join(from_dir, base) if from_dir else base).lstrip("/")
    full = os.path.normpath(os.path.join(site_dir, target_rel))
    if not (full == site_dir or full.startswith(site_dir + os.sep)):
        return None
    if os.path.isdir(full):
        idx = os.path.join(full, "index.html")
        if os.path.isfile(idx):
            return posixpath.normpath(posixpath.join(target_rel, "index.html"))
        return None
    if os.path.isfile(full):
        return target_rel
    return None


def check_rules_config() -> list[str]:
    probs: list[str] = []
    if len(SITE_SECTIONS) > 7:
        probs.append(f"SITE_SECTIONS has {len(SITE_SECTIONS)} sections (max 7)")
    for sec_key, _label, _idx, pages in SITE_SECTIONS:
        if len(pages) > 9:
            probs.append(f"section {sec_key!r} has {len(pages)} pages (max 9)")
    return probs


def check_page(
    site_dir: str,
    rel: str,
    text: str,
    css_cache: dict[str, str],
) -> list[str]:
    probs: list[str] = []
    bars = BAR_RE.findall(text)
    if len(bars) != 1:
        return [f"{rel}: {len(bars)} site menus (want exactly 1)"]
    # the skip link to the content (tools/site_meta.py) comes first, hidden until focused; then the menu
    m_body = re.search(r"<body[^>]*>\s*(?:<a class='skip-link' href='#[\w-]+'>[^<]*</a>\s*)?", text)
    if not m_body or not text[m_body.end():].startswith("<header class='sitebar"):
        probs.append(f"{rel}: the menu is not the first thing after <body>")
    if text.count("class='sitenav'") + text.count('class="sitenav"') != 1:
        probs.append(f"{rel}: more than one element of class sitenav")
    nav_count = len(NAV_TAG_RE.findall(text))
    if nav_count != 1:
        probs.append(f"{rel}: {nav_count} <nav> elements (rule 1 allows only the site bar)")
    for old in OLD_BARS:
        if old in text:
            probs.append(f"{rel}: an older menu is still there ({old})")

    # Rule 2 & 7: top bar items, active mark, external mark on GitHub only
    got: list[tuple[str, str]] = []
    current: list[str] = []
    ext_labels = {label + " ↗" for _k, label, _h in SITE_NAV_EXTERNAL}
    for attrs, inner in A_RE.findall(bars[0]):
        label = _clean_text(inner)
        href = _attr(attrs, "href") or ""
        got.append((label, href))
        if _attr(attrs, "aria-current") is not None:
            current.append(label)
        if _is_external_href(href):
            if label not in ext_labels:
                probs.append(f"{rel}: unexpected external link in top bar: {label!r} -> {href}")
            cls = (_attr(attrs, "class") or "").split()
            rel_attr = (_attr(attrs, "rel") or "").split()
            if "external" not in cls:
                probs.append(f"{rel}: external bar link {label!r} missing class 'external'")
            if "noopener" not in rel_attr:
                probs.append(f"{rel}: external bar link {label!r} missing rel='noopener'")
            if "↗" not in label:
                probs.append(f"{rel}: external bar link {label!r} missing ↗ mark")
            if "gh-ico" not in inner:
                probs.append(f"{rel}: GitHub bar link missing icon")
        else:
            if label in ext_labels:
                probs.append(f"{rel}: GitHub link should be external, got {href}")
            elif _resolve_internal(site_dir, rel, href) is None:
                probs.append(f"{rel}: menu link {label!r} -> {href} does not resolve to a file in site/")

    want = expected_bar_items(rel)
    if got != want:
        probs.append(f"{rel}: menu items {got} differ from {want}")

    section = expected_section(rel)
    want_cur: list[str] = []
    if section == SITE_HOME[0]:
        want_cur = ["⌂ " + SITE_HOME[1]]
    else:
        sec_row = section_by_key(section)
        if sec_row is not None:
            want_cur = [sec_row[1]]
    if current != want_cur:
        probs.append(f"{rel}: marked {current}, want {want_cur} (section {section or 'none'})")

    # Rule 3 & 4: level 2 section line vs breadcrumb
    subnavs = SUBNAV_RE.findall(text)
    crumbs = BREADCRUMB_RE.findall(text)
    if subnavs and crumbs:
        probs.append(f"{rel}: has both subnav and breadcrumb")

    is_book_chapter = rel.startswith("book/") and rel.endswith(".html")
    sp = ("read", "book") if is_book_chapter else section_page_for(rel)
    sec_row = section_by_key(section) if section else None
    is_home = rel == SITE_HOME[2]
    is_empty_section_index = sec_row is not None and len(sec_row[3]) == 0 and rel == sec_row[2]

    m_bar = BAR_RE.search(text)
    if is_home or is_empty_section_index:
        if subnavs:
            probs.append(f"{rel}: should not have a section line (found {len(subnavs)})")
        if crumbs:
            probs.append(f"{rel}: should not have a breadcrumb (found {len(crumbs)})")
    elif sp is not None:
        sec_key, page_key = sp
        sec_row = section_by_key(sec_key)
        assert sec_row is not None
        if crumbs:
            probs.append(f"{rel}: section page should not have a breadcrumb")
        if m_bar is None or not SUBBAR_AFTER_BAR_RE.match(text[m_bar.end():]):
            probs.append(f"{rel}: section line is not a second bar (.subbar) directly after </header>")
        if len(subnavs) != 1:
            probs.append(f"{rel}: section page needs exactly 1 subnav (found {len(subnavs)})")
        else:
            prefix = nav_prefix_for(rel)
            sub_got: list[tuple[str, str]] = []
            sub_cur: list[str] = []
            for attrs, inner in A_RE.findall(subnavs[0]):
                lab = _clean_text(inner)
                href = _attr(attrs, "href") or ""
                sub_got.append((lab, href))
                if _attr(attrs, "aria-current") is not None:
                    sub_cur.append(lab)
                if _is_external_href(href):
                    probs.append(f"{rel}: external link not allowed in section line: {lab!r} -> {href}")
                elif _resolve_internal(site_dir, rel, href) is None:
                    probs.append(f"{rel}: section line link {lab!r} -> {href} does not resolve in site/")
            sub_want = [(lab, prefix + href) for _pk, lab, href in sec_row[3]]
            if sub_got != sub_want:
                probs.append(f"{rel}: section line {sub_got} differs from {sub_want}")
            want_sub_cur = [lab for pk, lab, _h in sec_row[3] if pk == page_key]
            if sub_cur != want_sub_cur:
                probs.append(f"{rel}: section line marked {sub_cur}, want {want_sub_cur}")
    else:
        # Item page: must belong to a section and carry a breadcrumb
        if subnavs:
            probs.append(f"{rel}: item page should have a breadcrumb, not a section line")
        if not sec_row:
            probs.append(f"{rel}: item page has no section in site_common")
        if len(crumbs) != 1:
            probs.append(f"{rel}: item page needs exactly 1 breadcrumb (found {len(crumbs)})")
        else:
            parts = [p.strip() for p in re.split(r"(?:&#8250;|&rsaquo;|›)", crumbs[0]) if p.strip()]
            if len(parts) < 2:
                probs.append(f"{rel}: breadcrumb needs at least 2 parts, got {parts!r}")
            else:
                for idx, part in enumerate(parts[:-1]):
                    links = A_RE.findall(part)
                    if len(links) != 1:
                        probs.append(f"{rel}: breadcrumb part {idx + 1} must be a single link, got {part!r}")
                        continue
                    attrs, inner = links[0]
                    lab = _clean_text(inner)
                    href = _attr(attrs, "href") or ""
                    if _is_external_href(href):
                        probs.append(f"{rel}: external link in breadcrumb: {href}")
                    else:
                        resolved = _resolve_internal(site_dir, rel, href)
                        if resolved is None:
                            probs.append(f"{rel}: breadcrumb link {lab!r} -> {href} does not resolve in site/")
                        elif idx == 0 and sec_row is not None:
                            if lab != sec_row[1] or resolved != sec_row[2]:
                                probs.append(
                                    f"{rel}: breadcrumb first link ({lab!r} -> {resolved}) "
                                    f"should be ({sec_row[1]!r} -> {sec_row[2]})"
                                )
                if A_RE.search(parts[-1]):
                    probs.append(f"{rel}: breadcrumb last part must not be a link: {parts[-1]!r}")

    # Stylesheet & theme toggle checks (Rule 7 external CSS rule + menu CSS)
    page_dir = os.path.dirname(os.path.join(site_dir, rel))
    css_texts: list[str] = []
    m_inline = re.search(r"<style id=['\"]sitenav-css['\"]>(.*?)</style>", text, re.S)
    if m_inline:
        css_texts.append(m_inline.group(1))
    for href in re.findall(r"<link rel='stylesheet' href='([^']+)'", text) + re.findall(
        r'<link rel="stylesheet" href="([^"]+)"', text
    ):
        path = os.path.normpath(os.path.join(page_dir, href))
        if path not in css_cache:
            css_cache[path] = open(path, encoding="utf-8").read() if os.path.isfile(path) else ""
        if css_cache[path]:
            css_texts.append(css_cache[path])
    combined_css = "\n".join(css_texts)
    if "header.sitebar" not in combined_css:
        probs.append(f"{rel}: the menu's stylesheet is missing")
    elif 'a[href^="http"]' not in combined_css or ("\\2197" not in combined_css and "↗" not in combined_css):
        probs.append(f"{rel}: stylesheet missing Rule 7 external link ↗ rule")
    if "id='wbtheme'" not in bars[0] or "localStorage.setItem('eu-theme'" not in text:
        probs.append(f"{rel}: the theme button or its script is missing")

    m_head = re.search(r"<head\b[^>]*>(.*?)</head>", text, re.S | re.I)
    head_html = m_head.group(1) if m_head else re.split(r"<body\b", text, maxsplit=1, flags=re.I)[0]
    if head_html.count(ANALYTICS_HEAD) != 1 or text.count("static.cloudflareinsights.com/beacon.min.js") != 1:
        probs.append(
            f"{rel}: analytics beacon missing or duplicated in <head> "
            f"(head={head_html.count(ANALYTICS_HEAD)}, total={text.count('static.cloudflareinsights.com/beacon.min.js')})"
        )
    if "location.hostname === 'physics.misera.org'" not in head_html or re.search(
        r"<script\b[^>]*\bsrc\s*=\s*['\"]https://static\.cloudflareinsights\.com/beacon\.min\.js['\"]",
        text,
        re.I,
    ):
        probs.append(f"{rel}: analytics beacon is not guarded to physics.misera.org")

    scanner = _RepeatedNavScanner(site_dir, rel, _nav_targets())
    scanner.feed(text)
    scanner.close()
    probs.extend(scanner.probs)
    return probs


def check_reachability(
    site_dir: str,
    pages: dict[str, str],
    redirects: dict[str, str],
) -> list[str]:
    """Rule 5: BFS from index.html reaches every non-redirect page within 2 (section) or 3 (item) clicks."""
    probs: list[str] = []
    home = SITE_HOME[2]
    if home not in pages:
        return [f"missing homepage {home}"]

    def follow_target(from_rel: str, href: str) -> str | None:
        if not href or href.startswith("#") or _is_external_href(href):
            return None
        res = _resolve_internal(site_dir, from_rel, href)
        if res is None or not res.endswith(".html"):
            return None
        seen: set[str] = set()
        cur = res
        while cur in redirects:
            if cur in seen:
                return None
            seen.add(cur)
            nxt = _resolve_internal(site_dir, cur, redirects[cur])
            if nxt is None or not nxt.endswith(".html"):
                return None
            cur = nxt
        return cur if cur in pages else None

    adj: dict[str, set[str]] = {}
    for rel, text in pages.items():
        targets: set[str] = set()
        for m in HREF_RE.finditer(text):
            href = html.unescape(m.group(1) if m.group(1) is not None else m.group(2))
            tgt = follow_target(rel, href)
            if tgt and tgt != rel:
                targets.add(tgt)
        adj[rel] = targets

    dist: dict[str, int] = {home: 0}
    q: collections.deque[str] = collections.deque([home])
    while q:
        u = q.popleft()
        d = dist[u]
        for v in adj.get(u, ()):
            if v not in dist:
                dist[v] = d + 1
                q.append(v)

    section_idx_pages = {idx_href for _k, _l, idx_href, _p in SITE_SECTIONS}
    for rel in sorted(pages):
        if rel not in dist:
            probs.append(f"{rel}: unreachable from {home} (orphan page)")
            continue
        is_sec = rel == home or rel in section_idx_pages or section_page_for(rel) is not None
        limit = 2 if is_sec else 3
        if dist[rel] > limit:
            probs.append(f"{rel}: {dist[rel]} clicks from {home} (max {limit})")
    return probs


def promised_keys_and_ids(root: str = ROOT) -> tuple[list[str], list[str]]:
    """(every section's key, every record's id) from the registry: what the rule of addresses promises
    (tools/check_urls.AddressRule: a section by its key, a result by its id; no list of sent links is kept)."""
    import glob
    keys = [h["key"] for h in json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8")) if h.get("key")]
    ids = [json.loads(line)["id"] for f in sorted(glob.glob(os.path.join(root, "registry", "results", "*.jsonl")))
           for line in open(f, encoding="utf-8") if line.strip()]
    return keys, ids


def check_promised_addresses(site_dir: str, keys: list[str] | None = None, ids: list[str] | None = None) -> list[str]:
    """The rule of addresses on the built site: book.html is a full page (no redirect stub) that holds an element
    with id=<key> for every section's key, and claims/<id>.html exists for every record's id."""
    probs: list[str] = []
    if keys is None or ids is None:
        k0, i0 = promised_keys_and_ids()
        keys, ids = (k0 if keys is None else keys), (i0 if ids is None else ids)
    site_abs = os.path.abspath(site_dir)
    book = os.path.join(site_abs, "book.html")
    if not os.path.isfile(book):
        probs.append("promised address missing: book.html")
    else:
        text = open(book, encoding="utf-8", errors="replace").read()
        if REDIRECT_RE.search(text[:2000]):
            probs.append("promised address book.html resolves to a redirect stub instead of a full page")
        else:
            have = set(re.findall(r"""\bid\s*=\s*["']([^"']+)["']""", text))
            probs += [f"promised address book.html#{k} is missing element id={k!r}" for k in keys if k not in have]
    probs += [f"promised address missing: claims/{i}.html" for i in ids
              if not os.path.isfile(os.path.join(site_abs, "claims", f"{i}.html"))]
    return probs


def check_site_nav(site_dir: str) -> tuple[int, list[str]]:
    """(pages checked, problems)."""
    probs: list[str] = check_rules_config()
    probs += check_promised_addresses(site_dir)
    css_cache: dict[str, str] = {}
    pages: dict[str, str] = {}
    redirects: dict[str, str] = {}

    for dp, dns, fns in os.walk(site_dir):
        dns.sort()
        for fn in sorted(fns):
            if not fn.endswith(".html"):
                continue
            rel = os.path.relpath(os.path.join(dp, fn), site_dir).replace(os.sep, "/")
            if rel.startswith(EXEMPT_PREFIXES) or EMBEDDED_RE.match(rel) or rel in HOST_PAGES:
                continue
            text = open(os.path.join(dp, fn), encoding="utf-8", errors="replace").read()
            if REDIRECT_RE.search(text[:2000]):
                m = META_REFRESH_URL_RE.search(text[:2048])
                if m:
                    redirects[rel] = html.unescape(m.group(1))
                continue
            pages[rel] = text
            probs += check_page(site_dir, rel, text, css_cache)

    if pages:
        probs += check_reachability(site_dir, pages, redirects)
    return len(pages), probs


CHROME_BIN = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"


def _section_page_list(site_dir: str) -> list[str]:
    out: list[str] = []
    for _sk, _sl, _idx, pages in SITE_SECTIONS:
        for _pk, _pl, href in pages:
            p = href.split("#", 1)[0]
            if os.path.isfile(os.path.join(site_dir, p)) and p not in out:
                out.append(p)
    return out


def _same_row(a: dict, b: dict) -> bool:
    """Two boxes of the bar sit on one row (the bar wraps on a phone)."""
    return abs(a["top"] - b["top"]) < min(a["height"], b["height"]) * 0.5


def measure_second_bar_browser(site_dir: str) -> tuple[dict[str, dict], list[str]]:
    """Measure header.sitebar and .subbar geometry at 1280x800 and 390x844 in headless Chrome."""
    if not os.path.isfile(CHROME_BIN):
        return {}, [f"Chrome not found at {CHROME_BIN}"]
    sec_pages = _section_page_list(site_dir)
    if not sec_pages:
        return {}, ["no section pages found in site/"]
    sec_page_set = set(sec_pages)
    pages = (["index.html"] if os.path.isfile(os.path.join(site_dir, "index.html")) else []) + sec_pages
    measured: dict[str, dict] = {}
    heights_by_vp: dict[str, list[float]] = {"1280x800": [], "390x844": []}
    probs: list[str] = []
    viewports = (
        ("1280x800", {"width": 1280, "height": 800, "deviceScaleFactor": 2, "mobile": False}),
        ("390x844", {"width": 390, "height": 844, "deviceScaleFactor": 2, "mobile": True}),
    )
    with _cdp_session(site_dir) as (cdp, base):
        if cdp is None:
            return {}, [base]
        expr = (
            "(function(){"
            "var b=document.querySelector('header.sitebar');"
            "var nav=b?b.querySelector('nav.sitenav'):null;"
            "var sb=document.querySelector('.subbar');"
            "var sn=document.querySelector('.subbar p.subnav')||document.querySelector('.subnav');"
            "var rb=b?b.getBoundingClientRect():null;"
            "var rsb=sb?sb.getBoundingClientRect():null;"
            "var rsn=sn?sn.getBoundingClientRect():null;"
            "function box(el){var r=el.getBoundingClientRect();"
            "return {top:r.top,bottom:r.bottom,left:r.left,right:r.right,height:r.height,width:r.width};}"
            "var navFontSize=nav?parseFloat(getComputedStyle(nav).fontSize):0;"
            "var navItems=nav?Array.from(nav.querySelectorAll('a, #wbtheme')).map(function(el){"
            "var bx=box(el);bx.tag=el.tagName.toLowerCase();bx.id=el.id||'';"
            "bx.isRepo=el.classList.contains('repo');bx.label=(el.textContent||el.getAttribute('aria-label')||'').trim();"
            "return bx;}):[];"
            "var subFontSize=sn?parseFloat(getComputedStyle(sn).fontSize):0;"
            "var subLinks=sn?Array.from(sn.querySelectorAll('a')).map(function(el){"
            "var bx=box(el);bx.label=(el.textContent||'').trim();return bx;}):[];"
            "var sbIn=sb?sb.querySelector('.subbar-in'):null;"
            "return {"
            "innerWidth:window.innerWidth,"
            "navScroll:nav?{sw:nav.scrollWidth,cw:nav.clientWidth}:null,"
            "subScroll:sbIn?{sw:sbIn.scrollWidth,cw:sbIn.clientWidth}:null,"
            "docScroll:{sw:document.documentElement.scrollWidth,cw:document.documentElement.clientWidth},"
            "hasSubbar:Boolean(sb),"
            "sitebar:rb?{top:rb.top,bottom:rb.bottom,height:rb.height,left:rb.left,width:rb.width}:null,"
            "subbar:rsb?{top:rsb.top,bottom:rsb.bottom,height:rsb.height,left:rsb.left,width:rsb.width}:null,"
            "subnav:rsn?{top:rsn.top,bottom:rsn.bottom,height:rsn.height,left:rsn.left,width:rsn.width}:null,"
            "navFontSize:navFontSize,"
            "navItems:navItems,"
            "subFontSize:subFontSize,"
            "subLinks:subLinks"
            "};})()"
        )
        for rel in pages:
            url = f"{base}/{rel}"
            cdp.call("Page.navigate", {"url": url})
            t_end = time.time() + 8.0
            while time.time() < t_end:
                st = cdp.call("Runtime.evaluate", {"expression": "document.readyState", "returnByValue": True}).get("result", {}).get("value")
                if st == "complete":
                    break
                time.sleep(0.05)
            for vp_name, metrics in viewports:
                cdp.call("Emulation.setDeviceMetricsOverride", metrics)
                time.sleep(0.08)
                m = cdp.call("Runtime.evaluate", {"expression": expr, "returnByValue": True}).get("result", {}).get("value", {})
                if vp_name == "1280x800" and rel in sec_page_set:
                    measured[rel] = m
                sb = m.get("sitebar")
                if not sb:
                    probs.append(f"{rel} [{vp_name}]: missing header.sitebar")
                    continue

                nav_items = m.get("navItems") or []
                nav_fs = float(m.get("navFontSize") or 0.0)
                links = [it for it in nav_items if it.get("tag") == "a"]
                gh_list = [it for it in nav_items if it.get("isRepo")]
                th_list = [it for it in nav_items if it.get("id") == "wbtheme"]
                # On a phone the bar wraps: every item, GitHub and the theme button included, lies inside the
                # viewport, and the bar does not scroll sideways (16 Dec).
                if vp_name == "390x844":
                    vw = float(m.get("innerWidth") or 0.0)
                    for it in nav_items:
                        if it["right"] > vw + 0.5 or it["left"] < -0.5:
                            probs.append(
                                f"{rel} [{vp_name}]: .sitenav item {it['label']!r} spans {it['left']:.1f}..{it['right']:.1f}, "
                                f"outside the viewport 0..{vw:.0f}"
                            )
                    for name, sc in (("header.sitebar nav", m.get("navScroll")), (".subbar-in", m.get("subScroll"))):
                        if sc and sc["sw"] > sc["cw"]:
                            probs.append(f"{rel} [{vp_name}]: {name} scrolls sideways (scrollWidth {sc['sw']} > clientWidth {sc['cw']})")
                    for sl in m.get("subLinks") or []:
                        if sl["right"] > vw + 0.5 or sl["left"] < -0.5:
                            probs.append(
                                f"{rel} [{vp_name}]: .subbar link {sl['label']!r} spans {sl['left']:.1f}..{sl['right']:.1f}, "
                                f"outside the viewport 0..{vw:.0f}"
                            )
                if len(links) < 2 or len(gh_list) != 1 or len(th_list) != 1:
                    probs.append(f"{rel} [{vp_name}]: .sitenav missing expected links, a.repo, or #wbtheme")
                else:
                    gh = gh_list[0]
                    theme = th_list[0]
                    if not (nav_items[-2].get("isRepo") and nav_items[-1].get("id") == "wbtheme"):
                        probs.append(f"{rel} [{vp_name}]: a.repo is not the last <a> immediately before #wbtheme")
                    if _same_row(gh, theme) and theme["left"] < gh["right"]:
                        probs.append(
                            f"{rel} [{vp_name}]: #wbtheme left ({theme['left']:.1f}) < a.repo right ({gh['right']:.1f})"
                        )
                    if vp_name == "1280x800":
                        if not all(_same_row(nav_items[0], it) for it in nav_items):
                            probs.append(f"{rel} [{vp_name}]: .sitenav is not one row on a wide screen")
                        prev_link = links[-2]
                        gap_before_gh = gh["left"] - prev_link["right"]
                        gap_gh_theme = theme["left"] - gh["right"]
                        if gap_before_gh <= gap_gh_theme:
                            probs.append(
                                f"{rel} [{vp_name}]: GitHub not pushed right beside #wbtheme "
                                f"(before={gap_before_gh:.1f}px <= after={gap_gh_theme:.1f}px)"
                            )
                        if gap_before_gh < 2.0 * nav_fs:
                            probs.append(
                                f"{rel} [{vp_name}]: gap before GitHub ({gap_before_gh:.1f}px) < 2 * fontSize ({2.0 * nav_fs:.1f}px)"
                            )
                if nav_fs > 0:
                    for prev, nxt in zip(nav_items, nav_items[1:]):
                        if not _same_row(prev, nxt):
                            continue
                        gap = nxt["left"] - prev["right"]
                        if gap < 1.0 * nav_fs - 0.5:
                            probs.append(
                                f"{rel} [{vp_name}]: .sitenav gap {prev['label']!r} -> {nxt['label']!r} "
                                f"is {gap:.1f}px (< {nav_fs - 0.5:.1f}px, fontSize={nav_fs:.1f})"
                            )

                if rel not in sec_page_set:
                    continue
                sub = m.get("subbar")
                sn = m.get("subnav")
                if not m.get("hasSubbar") or not sub:
                    sn_info = f" (subnav top={sn['top']:.1f} height={sn['height']:.1f})" if sn else " (no .subnav)"
                    probs.append(f"{rel} [{vp_name}]: missing .subbar second bar{sn_info}")
                    continue
                if vp_name == "1280x800":   # on a phone the second bar may wrap to two rows on some pages
                    heights_by_vp[vp_name].append(round(sub["height"], 2))
                if abs(sub["top"] - sb["bottom"]) > 1.0:
                    probs.append(f"{rel} [{vp_name}]: .subbar top {sub['top']:.1f} != header.sitebar bottom {sb['bottom']:.1f}")
                if abs(sub["left"] - sb["left"]) > 1.0 or abs(sub["width"] - sb["width"]) > 1.0:
                    probs.append(
                        f"{rel} [{vp_name}]: .subbar box ({sub['left']:.1f}, w={sub['width']:.1f}) != "
                        f"sitebar ({sb['left']:.1f}, w={sb['width']:.1f})"
                    )
                sub_links = m.get("subLinks") or []
                sub_fs = float(m.get("subFontSize") or 0.0)
                if sub_fs > 0:
                    for prev, nxt in zip(sub_links, sub_links[1:]):
                        same_row = abs(nxt["top"] - prev["top"]) < min(prev["height"], nxt["height"]) * 0.5
                        if same_row:
                            gap = nxt["left"] - prev["right"]
                            if gap < 1.0 * sub_fs - 0.5:
                                probs.append(
                                    f"{rel} [{vp_name}]: .subbar gap {prev['label']!r} -> {nxt['label']!r} "
                                    f"is {gap:.1f}px (< {sub_fs - 0.5:.1f}px, fontSize={sub_fs:.1f})"
                                )

    for vp_name, heights in heights_by_vp.items():
        if heights and (max(heights) - min(heights) > 1.0):
            probs.append(f"inconsistent .subbar heights [{vp_name}] across section pages: min={min(heights)} max={max(heights)}")
    return measured, probs


@contextlib.contextmanager
def _cdp_session(site_dir: str):
    """Serve site_dir over HTTP and open headless Chrome on it; yields (cdp, base URL), or (None, problem)."""
    from site_shots import _CDPClient, _QuietHandler, _ThreadingHTTPServer

    def _free_port() -> int:
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
            s.bind(("127.0.0.1", 0))
            return int(s.getsockname()[1])

    handler = functools.partial(_QuietHandler, directory=os.path.abspath(site_dir))
    srv = _ThreadingHTTPServer(("127.0.0.1", 0), handler)
    import threading
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    debug_port = _free_port()
    user_dir = tempfile.mkdtemp(prefix="site-nav-cdp-")
    cmd = [
        CHROME_BIN, "--headless=new", "--disable-gpu", "--no-sandbox", "--no-first-run",
        "--no-default-browser-check", f"--remote-debugging-port={debug_port}",
        f"--user-data-dir={user_dir}", "about:blank",
    ]
    proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    cdp = None
    try:
        deadline = time.time() + 15.0
        ws_url = ""
        while time.time() < deadline:
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{debug_port}/json", timeout=1) as resp:
                    targets = json.loads(resp.read().decode("utf-8"))
                    page_targets = [t for t in targets if t.get("type") == "page" and t.get("webSocketDebuggerUrl")]
                    if page_targets:
                        ws_url = page_targets[0]["webSocketDebuggerUrl"]
                        break
            except Exception:
                time.sleep(0.1)
        if not ws_url:
            yield None, "timed out connecting to headless Chrome CDP"
            return
        cdp = _CDPClient(ws_url)
        cdp.call("Page.enable")
        yield cdp, f"http://127.0.0.1:{srv.server_address[1]}"
    finally:
        if cdp is not None:
            cdp.close()
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
        srv.shutdown()
        srv.server_close()
        import shutil
        shutil.rmtree(user_dir, ignore_errors=True)


# An anchor jump lands below the sticky bars (16 Dec, the owner: "clicking on the content scrolls then to the wrong
# position. It's cut off a bit."): after a load with a fragment, and after a click on an in-page link, the target's
# top sits between the bottom of the lowest sticky bar and that bottom plus ANCHOR_SLACK_PX.
ANCHOR_SLACK_PX = 24.0
ANCHOR_VIEWPORTS = (
    ("1280x800", {"width": 1280, "height": 800, "deviceScaleFactor": 1, "mobile": False}),
    ("390x844", {"width": 390, "height": 844, "deviceScaleFactor": 2, "mobile": True}),
)
# A heading deep in the page, with a viewport's worth of page below it, so the browser can bring it to the top.
_PICK_ID_JS = (
    "(function(sel){var vh=window.innerHeight,H=document.documentElement.scrollHeight;"
    "var c=Array.from(document.querySelectorAll(sel)).filter(function(e){if(!e.id)return false;"
    "var y=e.getBoundingClientRect().top+window.scrollY;return y>vh&&H-y>vh*1.2&&e.offsetParent!==null;});"
    "return c.length?c[Math.floor(c.length/2)].id:'';})(%s)"
)
_MEASURE_JS = (
    "(function(id){var t=document.getElementById(id);if(!t)return {missing:true};"
    "var bars=[document.querySelector('header.sitebar'),document.querySelector('div.subbar')].filter(Boolean);"
    "var bottom=0;bars.forEach(function(b){var cs=getComputedStyle(b);"
    "if(cs.position==='sticky'||cs.position==='fixed'){var r=b.getBoundingClientRect();"
    "if(r.bottom>bottom)bottom=r.bottom;}});"
    "var d=document.documentElement,v=window.visualViewport;"
    "return {top:t.getBoundingClientRect().top,barBottom:bottom,scrollY:window.scrollY,"
    "sw:d.scrollWidth,cw:d.clientWidth,vvTop:v?v.offsetTop:0};})(%s)"
)
# The in-page link to click: an entry of the table of contents (details.wbtoc), to a heading deep in the page.
_PICK_LINK_JS = (
    "(function(){var vh=window.innerHeight,H=document.documentElement.scrollHeight;"
    "var as=Array.from(document.querySelectorAll('details.wbtoc a[href^=\"#\"]'));"
    "as=as.filter(function(a){var e=document.getElementById(decodeURIComponent(a.getAttribute('href').slice(1)));"
    "if(!e)return false;var y=e.getBoundingClientRect().top+window.scrollY;return y>vh&&H-y>vh*1.2;});"
    "if(!as.length)return '';var a=as[Math.floor(as.length/2)];a.setAttribute('data-anchor-probe','1');"
    "return decodeURIComponent(a.getAttribute('href').slice(1));})()"
)


def _anchor_cases(site_dir: str) -> list[tuple[str, str, str]]:
    """(page, fragment or '', selector to pick a heading when the fragment is ''), for the pages the owner reads most."""
    cases: list[tuple[str, str, str]] = [("book.html", "bell", "")]
    book_dir = os.path.join(site_dir, "book")
    if os.path.isdir(book_dir):
        chapters = sorted(f for f in os.listdir(book_dir) if f.endswith(".html"))
        if chapters:
            cases.append(("book/" + chapters[len(chapters) // 2], "", "h2[id], h3[id]"))
    cases.append(("article.html", "", "h2[id], h3[id]"))
    # (the claim pages have no inner anchors: nothing to jump to there)
    cases.append(("status/pdg.html", "", "article.pdg-row[id]"))
    return [c for c in cases if os.path.isfile(os.path.join(site_dir, c[0]))]


def _wait_ready(cdp, settle: float = 0.6) -> None:
    t_end = time.time() + 8.0
    while time.time() < t_end:
        st = cdp.call("Runtime.evaluate", {"expression": "document.readyState", "returnByValue": True}).get("result", {}).get("value")
        if st == "complete":
            break
        time.sleep(0.05)
    _wait_still(cdp, settle)


def _wait_still(cdp, settle: float) -> None:
    """Wait until the page has stopped scrolling (smooth scrolling, late layout), at most 3 s."""
    last, still_since, t_end = None, time.time(), time.time() + 3.0
    while time.time() < t_end:
        y = cdp.call("Runtime.evaluate", {"expression": "window.scrollY", "returnByValue": True}).get("result", {}).get("value")
        if y != last:
            last, still_since = y, time.time()
        elif time.time() - still_since >= settle:
            return
        time.sleep(0.05)


def _eval(cdp, expr: str):
    return cdp.call("Runtime.evaluate", {"expression": expr, "returnByValue": True}).get("result", {}).get("value")


def _anchor_verdict(label: str, m: dict | None) -> tuple[str, str | None]:
    """(line, problem or None). A page wider than the phone is a different defect: its layout viewport grows taller
    than the screen, the screen pans inside it and the sticky bars leave the screen; a miss there is an expected
    failure that names the overflow, and it turns green when the overflow is fixed."""
    if not m or m.get("missing"):
        return f"{label}: target not found", f"{label}: target not found"
    top, bb = float(m["top"]), float(m["barBottom"])
    line = f"{label}: target top {top:.1f}, bars end {bb:.1f} (offset {top - bb:+.1f} px)"
    if bb - 1.0 <= top <= bb + ANCHOR_SLACK_PX:
        return line, None
    miss = " -> under the bars, cut off" if top < bb - 1.0 else f" -> more than {ANCHOR_SLACK_PX:.0f} px below the bars"
    if m.get("sw", 0) > m.get("cw", 0) + 1:
        return line + miss + (
            f" EXPECTED FAILURE: the page is wider than the window (scrollWidth {m['sw']} > {m['cw']}), the screen "
            f"panned {m.get('vvTop', 0):.0f} px inside the layout viewport and the bars left the screen; fix the overflow"
        ), None
    return line, line + miss


def measure_anchor_jumps_browser(site_dir: str) -> tuple[list[str], list[str]]:
    """Load pages with a fragment, and click one in-page link, at 1280x800 and 390x844, light and dark: the target's
    top lies between the bottom of the lowest sticky bar and that bottom plus ANCHOR_SLACK_PX. Returns (lines, problems)."""
    if not os.path.isfile(CHROME_BIN):
        return [], [f"Chrome not found at {CHROME_BIN}"]
    cases = _anchor_cases(site_dir)
    if not cases:
        return [], ["no pages for the anchor check in site/"]
    lines: list[str] = []
    probs: list[str] = []
    with _cdp_session(site_dir) as (cdp, base):
        if cdp is None:
            return [], [base]
        for scheme in ("light", "dark"):
            cdp.call("Emulation.setEmulatedMedia", {"features": [{"name": "prefers-color-scheme", "value": scheme}]})
            for vp_name, metrics in ANCHOR_VIEWPORTS:
                cdp.call("Emulation.setDeviceMetricsOverride", metrics)
                for rel, frag, sel in cases:
                    if not frag:
                        cdp.call("Page.navigate", {"url": f"{base}/{rel}"})
                        _wait_ready(cdp, 0.2)
                        frag = _eval(cdp, _PICK_ID_JS % json.dumps(sel)) or ""
                        if not frag:
                            probs.append(f"{rel} [{vp_name} {scheme}]: no heading deep enough to test ({sel})")
                            continue
                    cdp.call("Page.navigate", {"url": "about:blank"})
                    cdp.call("Page.navigate", {"url": f"{base}/{rel}#{urllib.parse.quote(frag)}"})
                    _wait_ready(cdp)
                    line, prob = _anchor_verdict(f"{rel}#{frag} [{vp_name} {scheme}] load", _eval(cdp, _MEASURE_JS % json.dumps(frag)))
                    lines.append(line)
                    if prob:
                        probs.append(prob)
                # one click on a table-of-contents entry of the article
                cdp.call("Page.navigate", {"url": "about:blank"})
                cdp.call("Page.navigate", {"url": f"{base}/article.html"})
                _wait_ready(cdp, 0.2)
                tid = _eval(cdp, _PICK_LINK_JS) or ""
                if not tid:
                    probs.append(f"article.html [{vp_name} {scheme}]: no table-of-contents link to click")
                    continue
                _eval(cdp, "document.querySelector('a[data-anchor-probe]').click()")
                _wait_still(cdp, 0.6)
                line, prob = _anchor_verdict(f"article.html click #{tid} [{vp_name} {scheme}]", _eval(cdp, _MEASURE_JS % json.dumps(tid)))
                lines.append(line)
                if prob:
                    probs.append(prob)
    return lines, probs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--site", default=os.path.join(ROOT, "site"))
    ap.add_argument("--no-browser", action="store_true", help="Skip headless Chrome second-bar geometry measurement")
    ap.add_argument("--verbose", action="store_true", help="Print every anchor jump measured")
    a = ap.parse_args(argv)
    n, probs = check_site_nav(a.site)
    if n == 0:
        print("check_site_nav: no pages found; build the site first (tools/build_site.sh)")
        return 1
    browser_summary = ""
    if not a.no_browser and os.path.isfile(CHROME_BIN):
        measured, bprobs = measure_second_bar_browser(a.site)
        probs.extend(bprobs)
        heights = sorted({round(v["subbar"]["height"], 1) for v in measured.values() if v.get("subbar")})
        browser_summary = f" Browser check: {len(measured)} section pages, .subbar height={heights}."
        anchor_lines, aprobs = measure_anchor_jumps_browser(a.site)
        xfails = [ln for ln in anchor_lines if "EXPECTED FAILURE" in ln]
        for ln in anchor_lines:
            if a.verbose or ln in xfails:
                print("  anchor " + ln)
        probs.extend(aprobs)
        browser_summary += (
            f" Anchor jumps: {len(anchor_lines) - len(aprobs) - len(xfails)} of {len(anchor_lines)} land just below "
            f"the bars, {len(xfails)} expected failure(s)."
        )
    if probs:
        print(f"check_site_nav: {len(probs)} problem(s) in {n} pages:")
        for p in probs[:80]:
            print("  " + p)
        if len(probs) > 80:
            print(f"  ... and {len(probs) - 80} more")
        return 1
    print(
        f"check_site_nav: {n} pages pass Rules 1-9 "
        "(one bar, uniform second bar, breadcrumbs on items, external marks, reachable from index)."
        + browser_summary
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())

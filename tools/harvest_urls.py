#!/usr/bin/env python3
"""Harvest site addresses into registry/urls.json.

Scans README.md, CITATION.cff, AGENTS.md, paper/*.tex, paper/book/**/*.tex,
and any extra folders passed via --folder (e.g., correspondence), extracting
ONLY site URLs (never surrounding text). Merges with addresses built in site/
when --from-site exists, and preserves every previously listed URL so
published addresses never die.
"""
from __future__ import annotations

import argparse
import base64
import glob
import gzip
import html
import json
import os
import re
import sys
import urllib.request

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from site_common import LEGACY_BASE_URL, SITE_BASE_URL  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# Seeded from SITE-PLAN.md (the two addresses cited in correspondence)
SEEDED_URLS = (
    f"{SITE_BASE_URL}/claims/CRY-2094.html",
    f"{LEGACY_BASE_URL}/claims/CRY-2094.html",
    f"{SITE_BASE_URL}/book.html#bell",
    f"{LEGACY_BASE_URL}/book.html#bell",
)

URL_RE = re.compile(
    r"https?://(?:"
    + re.escape(SITE_BASE_URL.split("://", 1)[1])
    + r"|"
    + re.escape(LEGACY_BASE_URL.split("://", 1)[1])
    + r")(?:/[^\s\"'<>)}\]\\]*)?",
    re.I,
)
SKIP_EXTS = {
    ".png", ".jpg", ".jpeg", ".gif", ".ico", ".pdf", ".woff", ".woff2",
    ".pyc", ".olean", ".ilean", ".gz", ".zip", ".tar", ".bin", ".ds_store",
}
LIVE_PAGES = (
    "index.html",
    "note.html",
    "letter.html",
    "article.html",
    "book.html",
    "questions.html",
    "answers.html",
    "how-it-was-made.html",
    "progress.html",
    "proofs.html",
    "proofs-old.html",
    "two_stars.html",
    "sims/run1893/two_stars.html",
    "paper/index.html",
    "claims/index.html",
    "README.md",
)
ID_ATTR_ONLY_RE = re.compile(r'\bid\s*=\s*(?:"([^"]+)"|\'([^\']+)\')', re.I)
CLAIM_HREF_RE = re.compile(r'href\s*=\s*["\']([A-Z]{2,4}-\d+\.html)["\']')


def norm_exact_url(u: str) -> str:
    if u.startswith("http://"):
        u = "https://" + u[len("http://"):]
    if u in ("https://physics.misera.org", "https://modemuser.github.io/physics"):
        u += "/"
    return u


def clean_url(u: str) -> str:
    return norm_exact_url(u.rstrip(".,;:)]}>'\"\\"))


def is_legacy(u: str) -> bool:
    return u.lower().startswith(LEGACY_BASE_URL.lower())


def to_canonical(u: str) -> str:
    if is_legacy(u):
        rest = u[len(LEGACY_BASE_URL):]
        if not rest.startswith("/"):
            rest = "/" + rest
        return SITE_BASE_URL + rest
    return u


def default_scan_files(root: str) -> list[str]:
    files = []
    for name in ("README.md", "CITATION.cff", "AGENTS.md"):
        p = os.path.join(root, name)
        if os.path.isfile(p):
            files.append(p)
    for pat in ("paper/*.tex", "paper/book/**/*.tex"):
        files.extend(sorted(glob.glob(os.path.join(root, pat), recursive=True)))
    return files


def scan_folder_urls(folder: str) -> set[str]:
    found: set[str] = set()
    for rdir, dirs, fns in os.walk(folder):
        dirs.sort()
        for fn in sorted(fns):
            ext = os.path.splitext(fn)[1].lower()
            if ext in SKIP_EXTS or fn == ".DS_Store":
                continue
            fp = os.path.join(rdir, fn)
            try:
                txt = open(fp, encoding="utf-8", errors="replace").read()
            except OSError:
                continue
            for m in URL_RE.finditer(txt):
                found.add(clean_url(m.group(0)))
    return found


def scan_files_urls(paths: list[str]) -> set[str]:
    found: set[str] = set()
    for fp in paths:
        try:
            txt = open(fp, encoding="utf-8", errors="replace").read()
        except OSError:
            continue
        for m in URL_RE.finditer(txt):
            found.add(clean_url(m.group(0)))
    return found


def _one_map_ids_from_raw(raw: str) -> list[str]:
    for m in re.finditer(r"[A-Za-z0-9+/=]{4000,}", raw):
        try:
            data = json.loads(gzip.decompress(base64.b64decode(m.group(0))).decode("utf-8"))
            if isinstance(data, dict) and isinstance(data.get("ids"), list):
                return [str(x) for x in data["ids"]]
        except Exception:
            continue
    return []


def one_map_ids(site_dir: str) -> list[str]:
    for fn in ("progress.html", "one-map.html"):
        fp = os.path.join(site_dir, fn)
        if os.path.isfile(fp):
            raw = open(fp, encoding="utf-8", errors="replace").read()
            if "http-equiv='refresh'" not in raw[:512] and 'http-equiv="refresh"' not in raw[:512]:
                return _one_map_ids_from_raw(raw)
    return []


def collect_live_urls(base_url: str) -> set[str]:
    base = base_url.rstrip("/")
    out: set[str] = set()
    for page in LIVE_PAGES:
        url = f"{base}/{page}"
        req = urllib.request.Request(url, headers={"User-Agent": "physics-url-harvester/1.0"})
        with urllib.request.urlopen(req, timeout=30) as resp:
            raw = resp.read().decode("utf-8", errors="replace")
        out.add(f"{SITE_BASE_URL}/{page}")
        if page == "index.html":
            out.add(f"{SITE_BASE_URL}/")
        elif page.endswith("/index.html"):
            out.add(f"{SITE_BASE_URL}/{page[:-len('index.html')]}")
        if page.endswith((".html", ".htm")):
            for m in ID_ATTR_ONLY_RE.finditer(raw):
                aid = html.unescape(m.group(1) or m.group(2) or "")
                if aid:
                    out.add(f"{SITE_BASE_URL}/{page}#{aid}")
            if page in ("one-map.html", "progress.html"):
                for rid in _one_map_ids_from_raw(raw):
                    if not rid.startswith("CRY-NEW-"):
                        out.add(f"{SITE_BASE_URL}/progress.html#{rid}")
            if page == "claims/index.html":
                for m in CLAIM_HREF_RE.finditer(raw):
                    out.add(f"{SITE_BASE_URL}/claims/{m.group(1)}")
    return out


def collect_site_urls(root: str, site_dir: str) -> set[str]:
    out: set[str] = set()
    if not os.path.isdir(site_dir):
        return out
    for rdir, dirs, fns in os.walk(site_dir):
        dirs.sort()
        for fn in sorted(fns):
            ext = os.path.splitext(fn)[1].lower()
            if ext not in (".html", ".pdf"):
                continue
            fp = os.path.join(rdir, fn)
            rel = os.path.relpath(fp, site_dir).replace(os.sep, "/")
            out.add(f"{SITE_BASE_URL}/{rel}")
            if fn == "index.html":
                parent = os.path.dirname(rel)
                out.add(f"{SITE_BASE_URL}/" if not parent else f"{SITE_BASE_URL}/{parent}/")
            if ext == ".html" and not rel.startswith("s/") and not (rel.startswith("claims/") and rel != "claims/index.html"):
                raw = open(fp, encoding="utf-8", errors="replace").read()
                for m in ID_ATTR_ONLY_RE.finditer(raw):
                    aid = html.unescape(m.group(1) or m.group(2) or "")
                    if aid:
                        out.add(f"{SITE_BASE_URL}/{rel}#{aid}")

    if os.path.isfile(os.path.join(site_dir, "book.html")):
        hp = os.path.join(root, "registry", "headlines.json")
        if os.path.isfile(hp):
            for h in json.load(open(hp, encoding="utf-8")):
                key = h.get("key")
                if key:
                    out.add(f"{SITE_BASE_URL}/book.html#{key}")
        cp = os.path.join(root, "registry", "chapters.json")
        if os.path.isfile(cp):
            for old_k, new_k in json.load(open(cp, encoding="utf-8")).items():
                if old_k:
                    out.add(f"{SITE_BASE_URL}/book.html#{old_k}")
                if new_k:
                    out.add(f"{SITE_BASE_URL}/book.html#{new_k}")

    if os.path.isfile(os.path.join(site_dir, "progress.html")) or os.path.isfile(os.path.join(site_dir, "one-map.html")):
        for rid in one_map_ids(site_dir):
            if not rid.startswith("CRY-NEW-"):
                out.add(f"{SITE_BASE_URL}/progress.html#{rid}")
    return out


def merge_urls(urls_path: str, discovered: set[str], replace: bool = False) -> dict:
    existing_urls: set[str] = set()
    existing_legacy: set[str] = set()
    if not replace and os.path.isfile(urls_path):
        try:
            old = json.load(open(urls_path, encoding="utf-8"))
            existing_urls.update(old.get("urls") or [])
            existing_legacy.update(old.get("legacy_redirects") or [])
        except (OSError, ValueError):
            pass

    all_urls = set(existing_urls)
    all_legacy = set(existing_legacy)
    for u in list(SEEDED_URLS) + sorted(discovered):
        cu = norm_exact_url(u)
        if is_legacy(cu):
            all_legacy.add(cu)
            all_urls.add(to_canonical(cu))
        else:
            all_urls.add(cu)

    return {
        "base_url": SITE_BASE_URL,
        "legacy_base_url": LEGACY_BASE_URL,
        "urls": sorted(all_urls),
        "legacy_redirects": sorted(all_legacy),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--folder", action="append", default=[], help="Extra folder to scan for site URLs (only URLs kept)")
    ap.add_argument("--from-site", default=None, help="Built site directory to harvest pages and anchors from")
    ap.add_argument("--from-live", default=None, help="Live site base URL to harvest pages and anchors from")
    ap.add_argument("--replace", action="store_true", help="Re-seed urls.json from discovered URLs instead of merging old entries")
    ap.add_argument("--urls", default=None, help="Output registry/urls.json path")
    ap.add_argument("--dry-run", action="store_true", help="Print counts without writing")
    a = ap.parse_args(argv)

    root = os.path.abspath(a.root)
    urls_path = os.path.abspath(a.urls or os.path.join(root, "registry", "urls.json"))
    site_dir = os.path.abspath(a.from_site) if a.from_site else os.path.join(root, "site")

    discovered = scan_files_urls(default_scan_files(root))
    for fld in a.folder:
        if not os.path.isdir(fld):
            ap.error(f"folder not found: {fld}")
        discovered |= scan_folder_urls(os.path.abspath(fld))
    if a.from_live:
        discovered |= collect_live_urls(a.from_live)
    if os.path.isdir(site_dir):
        discovered |= collect_site_urls(root, site_dir)

    data = merge_urls(urls_path, discovered, replace=a.replace)
    if a.dry_run:
        print(f"harvest_urls (dry-run): {len(data['urls'])} canonical, {len(data['legacy_redirects'])} legacy")
        return 0

    os.makedirs(os.path.dirname(urls_path), exist_ok=True)
    with open(urls_path, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
        f.write("\n")
    print(f"wrote {urls_path}: {len(data['urls'])} canonical, {len(data['legacy_redirects'])} legacy")
    return 0


if __name__ == "__main__":
    sys.exit(main())

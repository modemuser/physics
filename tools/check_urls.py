#!/usr/bin/env python3
"""Check that every address and #anchor in registry/urls.json resolves in site/.

Supports both physics.misera.org URLs and legacy modemuser.github.io/physics
redirect URLs, registry/redirects.json rules, HTML redirect stubs (<meta
http-equiv="refresh">), HTML element id/name anchors, and one-map.html record
anchors inside its embedded gzip+base64 payload.
"""
from __future__ import annotations

import argparse
import base64
import gzip
import html
import json
import os
import posixpath
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from site_common import LEGACY_BASE_URL, SITE_BASE_URL  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
META_REFRESH_RE = re.compile(
    r'<meta[^>]+http-equiv=["\']?refresh["\']?[^>]+content=["\'][^"\']*url=([^"\'>\s]+)',
    re.I,
)
ID_ATTR_RE = re.compile(r'\b(?:id|name)\s*=\s*(?:"([^"]+)"|\'([^\']+)\')', re.I)


def split_url(u: str) -> tuple[str, str | None]:
    """Return (site-relative POSIX path starting with '/', optional anchor)."""
    if "#" in u:
        base, anchor = u.split("#", 1)
    else:
        base, anchor = u, None
    low = base.lower()
    for prefix in (
        SITE_BASE_URL.lower(),
        SITE_BASE_URL.lower().replace("https://", "http://"),
        LEGACY_BASE_URL.lower(),
        LEGACY_BASE_URL.lower().replace("https://", "http://"),
    ):
        if low.startswith(prefix):
            base = base[len(prefix):]
            break
    if not base.startswith("/"):
        base = "/" + base
    base = posixpath.normpath(base) if base != "/" else "/"
    if u.split("#", 1)[0].endswith("/") and not base.endswith("/"):
        base += "/"
    return base, (anchor or None)


def parse_ids(raw: str) -> set[str]:
    out: set[str] = set()
    for m in ID_ATTR_RE.finditer(raw):
        val = html.unescape(m.group(1) or m.group(2) or "")
        if val:
            out.add(val)
    return out


def parse_one_map_ids(raw: str) -> set[str]:
    for m in re.finditer(r"[A-Za-z0-9+/=]{4000,}", raw):
        try:
            data = json.loads(gzip.decompress(base64.b64decode(m.group(0))).decode("utf-8"))
            if isinstance(data, dict) and isinstance(data.get("ids"), list):
                return {str(x) for x in data["ids"]}
        except Exception:
            continue
    return set()


class UrlChecker:
    def __init__(self, site_dir: str, redirects: dict[str, str]) -> None:
        self.site_dir = os.path.abspath(site_dir)
        self.path_redirects: dict[str, str] = {}
        self.anchor_redirects: dict[tuple[str, str], str] = {}
        for k, v in redirects.items():
            kp, ka = split_url(k)
            if ka is not None:
                self.anchor_redirects[(self._norm_page_key(kp), ka)] = v
            else:
                self.path_redirects[kp] = v
        self.redirects = self.path_redirects
        self._html_cache: dict[str, str] = {}
        self._ids_cache: dict[str, set[str]] = {}
        self._map_ids_cache: dict[str, set[str]] = {}

    @staticmethod
    def _norm_page_key(p: str) -> str:
        if p == "/":
            return "/index.html"
        if p.endswith("/"):
            return p + "index.html"
        return p

    @staticmethod
    def _norm_key(p: str) -> str:
        path, _ = split_url(p)
        return path

    def _read_html(self, fs_path: str) -> str:
        if fs_path not in self._html_cache:
            self._html_cache[fs_path] = open(fs_path, encoding="utf-8", errors="replace").read()
        return self._html_cache[fs_path]

    def _file_for_rel(self, rel_path: str) -> str | None:
        clean = rel_path.lstrip("/")
        if not clean or rel_path.endswith("/"):
            clean = clean + "index.html"
        cand = os.path.normpath(os.path.join(self.site_dir, clean))
        if not (cand == self.site_dir or cand.startswith(self.site_dir + os.sep)):
            return None
        if os.path.isfile(cand):
            return cand
        if os.path.isdir(cand):
            idx = os.path.join(cand, "index.html")
            if os.path.isfile(idx):
                return idx
        return None

    def _has_anchor(self, fs_path: str, anchor: str) -> bool:
        if os.path.basename(fs_path) in ("one-map.html", "progress.html"):
            if fs_path not in self._map_ids_cache:
                self._map_ids_cache[fs_path] = parse_one_map_ids(self._read_html(fs_path))
            if anchor in self._map_ids_cache[fs_path]:
                return True
        if fs_path not in self._ids_cache:
            self._ids_cache[fs_path] = parse_ids(self._read_html(fs_path))
        return anchor in self._ids_cache[fs_path]

    def check(self, url: str) -> str | None:
        """Return None if URL (and #anchor) resolves cleanly, else an error message."""
        rel_path, anchor = split_url(url)
        visited: set[tuple[str, str | None]] = set()
        for _ in range(12):
            state = (rel_path, anchor)
            if state in visited:
                return f"redirect loop at {rel_path}"
            visited.add(state)

            if anchor is not None and (self._norm_page_key(rel_path), anchor) in self.anchor_redirects:
                target = self.anchor_redirects[(self._norm_page_key(rel_path), anchor)]
                t_path, t_anchor = split_url(target)
                if not t_path.startswith("/"):
                    t_path = posixpath.normpath(posixpath.join(posixpath.dirname(rel_path), t_path))
                rel_path = t_path
                anchor = t_anchor
                continue

            if rel_path in self.path_redirects:
                target = self.path_redirects[rel_path]
                t_path, t_anchor = split_url(target)
                if not t_path.startswith("/"):
                    t_path = posixpath.normpath(posixpath.join(posixpath.dirname(rel_path), t_path))
                rel_path = t_path
                if t_anchor is not None:
                    anchor = t_anchor
                continue

            fs_path = self._file_for_rel(rel_path)
            if fs_path is None:
                return f"missing target for {rel_path}"

            if os.path.splitext(fs_path)[1].lower() in (".html", ".htm"):
                raw = self._read_html(fs_path)
                m = META_REFRESH_RE.search(raw[:2048])
                if m:
                    ref = html.unescape(m.group(1))
                    if ref.lower().startswith(("http://", "https://")):
                        t_path, t_anchor = split_url(ref)
                    else:
                        if "#" in ref:
                            ref_base, t_anchor = ref.split("#", 1)
                            t_anchor = t_anchor or None
                        else:
                            ref_base, t_anchor = ref, None
                        cur_rel = "/" + os.path.relpath(fs_path, self.site_dir).replace(os.sep, "/")
                        t_path = posixpath.normpath(posixpath.join(posixpath.dirname(cur_rel), ref_base))
                        if ref_base.endswith("/") and not t_path.endswith("/"):
                            t_path += "/"
                    rel_path = t_path
                    if t_anchor is not None and anchor is None:
                        anchor = t_anchor
                    continue
                if anchor is not None and not self._has_anchor(fs_path, anchor):
                    return f"missing anchor #{anchor} in {os.path.relpath(fs_path, self.site_dir)}"
            elif anchor is not None:
                return f"anchor #{anchor} on non-HTML file {os.path.relpath(fs_path, self.site_dir)}"
            return None

        return f"too many redirects resolving {url}"


def run_check(site_dir: str, urls_path: str, redirects_path: str) -> tuple[int, list[tuple[str, str]]]:
    urls_data = json.load(open(urls_path, encoding="utf-8"))
    redirects = json.load(open(redirects_path, encoding="utf-8")) if os.path.isfile(redirects_path) else {}
    entries: list[str] = []
    for key in ("urls", "legacy_redirects", "external_seeded"):
        entries.extend(urls_data.get(key) or [])
    checker = UrlChecker(site_dir, redirects)
    failures: list[tuple[str, str]] = []
    for u in entries:
        err = checker.check(u)
        if err:
            failures.append((u, err))
    return len(entries), failures


# While we build (until cloud merges into main), only the addresses given in correspondence must stay alive; every other
# address and anchor may change, and a broken one is listed, not a failure (the owner, 16 Dec). From that merge on, every
# published address never dies again: then every failure counts.
GIVEN_IN_CORRESPONDENCE = (
    "https://physics.misera.org/book.html#bell",
    "https://physics.misera.org/claims/CRY-2094.html",
)


def split_failures(failures: list[tuple[str, str]]) -> tuple[list[tuple[str, str]], list[tuple[str, str]]]:
    """(the broken addresses given in correspondence, the other broken addresses)"""
    holy = [(u, e) for u, e in failures if u in GIVEN_IN_CORRESPONDENCE]
    return holy, [(u, e) for u, e in failures if u not in GIVEN_IN_CORRESPONDENCE]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--site", default=None)
    ap.add_argument("--urls", default=None)
    ap.add_argument("--redirects", default=None)
    a = ap.parse_args(argv)

    root = os.path.abspath(a.root)
    site_dir = os.path.abspath(a.site or os.path.join(root, "site"))
    urls_path = os.path.abspath(a.urls or os.path.join(root, "registry", "urls.json"))
    redirects_path = os.path.abspath(a.redirects or os.path.join(root, "registry", "redirects.json"))

    if not os.path.isdir(site_dir):
        print(f"ERROR: site directory not found: {site_dir}", file=sys.stderr)
        return 2
    if not os.path.isfile(urls_path):
        print(f"ERROR: urls registry not found: {urls_path}", file=sys.stderr)
        return 2

    total, failures = run_check(site_dir, urls_path, redirects_path)
    holy, free = split_failures(failures)
    if free:
        print(f"URL check: {len(free)} of {total} addresses moved (free while we build), e.g.:")
        for u, err in free[:10]:
            print(f"  moved {u} -> {err}")
    if holy:
        print(f"URL check FAILED: an address given in correspondence is broken:")
        for u, err in holy:
            print(f"  BROKEN {u} -> {err}")
        return 1
    print(f"URL check passed: the {len(GIVEN_IN_CORRESPONDENCE)} addresses given in correspondence resolve; {total - len(free)} of {total} in all.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Addresses hang on keys and ids (the owner, 18 Dec).

(a) a section's key in registry/headlines.json is its identity and never changes; title, chapter and order are free;
(b) the address given out for a section is /s/<key>.html, a forwarding page to where the section lives now, whose
    anchor #<key> is the key too;
(c) a section merged or removed keeps its forwarding page, pointing to its successor (registry/retired-sections.json:
    key, moved_to, date);
(d) anchors inside a section are never promised;
(e) a result is cited by id (claims/CRY-n.html), an observation by H-n, a rule by #rule-n.
No list of sent links is kept: the rule says which addresses must stay alive.

    python3 tools/test_addresses.py        needs site/ (tools/build_site.sh) for the tests on the built pages
"""
from __future__ import annotations

import glob
import html
import json
import os
import re
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

import build_site_pages as BSP  # noqa: E402
import check_urls as CU  # noqa: E402
from physics.tests.targets import run_module  # noqa: E402
from site_common import SITE_BASE_URL  # noqa: E402

SITE = os.path.join(ROOT, "site")
# a label with a prefix names a chapter, an equation, a table, a figure: not a section
NOT_A_SECTION = re.compile(r"(ch|part|eq|tab|fig|fn|cite):|ref-")
SECTION_PAGE = re.compile(r"(book(/[^/]+)?|article(-illustrated)?)\.html$")
# The home page's abstract and summary link passages of the article by its own anchors ('% link: phrase | page' in
# paper/abstract.tex and paper/summary.tex): not promised addresses, and tools/test_site_data.py holds that each
# anchor stands on the built page, so a renamed passage fails the build.
HOME_LINK_LINE = re.compile(r"(?m)^%\s*link:.*$")


def _home_links() -> set:
    out = set()
    for name in ("abstract.tex", "summary.tex"):
        raw = open(os.path.join(ROOT, "paper", name), encoding="utf-8").read()
        out |= {m.group(1) for m in re.finditer(r"(?m)^%\s*link:.*\|\s*(\S+)\s*$", raw)}
    return out


HREF = re.compile(r"""href=(?:"([^"]*)"|'([^']*)')""")


def _keys() -> list[str]:
    return [h["key"] for h in json.load(open(os.path.join(ROOT, "registry", "headlines.json"), encoding="utf-8"))
            if h.get("key")]


def _need_site() -> None:
    assert os.path.isfile(os.path.join(SITE, "book", "anchors.json")), "site/ not built: tools/build_site.sh first"


class _one_page_book:
    """Inside a fixture the book is one page: where a section lives is not read from the built site."""

    def __enter__(self) -> None:
        self.was = BSP.book_href
        BSP.book_href = lambda anchor, prefix="": f"{prefix}book.html#{anchor}"

    def __exit__(self, *exc: object) -> None:
        BSP.book_href = self.was


def _write(path: str, text: str) -> None:
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def test_every_key_has_a_forwarding_page_to_where_its_section_lives() -> None:
    """(b): site/s/<key>.html exists for every key and forwards to a page that exists and holds id=<key>."""
    _need_site()
    checker = CU.UrlChecker(SITE, {})
    bad = []
    for key in _keys():
        stub = os.path.join(SITE, "s", f"{key}.html")
        if not os.path.isfile(stub):
            bad.append(f"{key}: no s/{key}.html")
            continue
        m = CU.META_REFRESH_RE.search(open(stub, encoding="utf-8").read()[:2048])
        if not m or not html.unescape(m.group(1)).endswith(f"#{key}"):
            bad.append(f"{key}: s/{key}.html does not forward to #{key}")
            continue
        err = checker.check(f"/s/{key}.html")
        if err:
            bad.append(f"{key}: {err}")
    assert bad == [], bad


def test_a_retired_key_keeps_its_forwarding_page_to_its_successor() -> None:
    """(c): a key in registry/retired-sections.json gets s/<key>.html forwarding to moved_to's page; a fixture."""
    with tempfile.TemporaryDirectory() as td, _one_page_book():
        root, site = os.path.join(td, "root"), os.path.join(td, "site")
        _write(os.path.join(root, "registry", "headlines.json"),
               json.dumps([{"key": "bell", "short": "Bell", "title": "Bell", "part": "Quantum"}]))
        _write(os.path.join(root, "registry", "retired-sections.json"),
               json.dumps([{"key": "chsh", "moved_to": "older-bell", "date": "2026-12-18"},
                           {"key": "older-bell", "moved_to": "bell", "date": "2026-12-18"}]))
        _write(os.path.join(site, "book.html"), "<html><body><h2 id='bell'>Bell</h2></body></html>")
        n = BSP.build_section_stubs(root, site)
        assert n == 3, n
        checker = CU.UrlChecker(site, {})
        for key in ("bell", "chsh", "older-bell"):
            raw = open(os.path.join(site, "s", f"{key}.html"), encoding="utf-8").read()
            m = CU.META_REFRESH_RE.search(raw[:2048])
            assert m and html.unescape(m.group(1)).endswith("#bell"), (key, m and m.group(1))
            assert checker.check(f"/s/{key}.html") is None, key
        # the rule knows a retired key's address as promised
        rule = CU.AddressRule.read(root)
        assert rule.kind(f"{SITE_BASE_URL}/s/chsh.html") == "section"
        # a retired key that is also a live key, or one that leads nowhere, is refused
        for wrong in ([{"key": "bell", "moved_to": "bell", "date": "2026-12-18"}],
                      [{"key": "chsh", "moved_to": "gone", "date": "2026-12-18"}],
                      [{"key": "a", "moved_to": "b", "date": "2026-12-18"}, {"key": "b", "moved_to": "a", "date": "2026-12-18"}]):
            _write(os.path.join(root, "registry", "retired-sections.json"), json.dumps(wrong))
            try:
                BSP.build_section_stubs(root, site)
            except ValueError:
                continue
            raise AssertionError(f"accepted: {wrong}")


def test_the_registry_of_retired_keys_is_sound() -> None:
    """Every retired key has key, moved_to and date, is not a live key, and leads to a live key."""
    succ = BSP.retired_sections(ROOT)      # raises ValueError when not sound
    keys = set(_keys())
    assert all(k not in keys and v in keys for k, v in succ.items()), succ


def _source_violations() -> list[str]:
    """Links to a book or article section, written in a generator or in the site's words, whose anchor is no key."""
    keys = set(_keys())
    bad = []
    files = sorted(glob.glob(os.path.join(ROOT, "tools", "*.py")) + glob.glob(os.path.join(ROOT, "scripts", "*.py")))
    files.append(os.path.join(ROOT, "paper", "site-words.tex"))
    # test files hold fixtures; site_shots.py photographs places on a page and gives no address out;
    # check_urls.py and harvest_urls.py read addresses, they write none
    skip = ("site_shots.py", "check_urls.py", "harvest_urls.py")
    pats = (re.compile(r"""book_href\(\s*['"]([^'"]+)['"]"""),
            re.compile(r"""(?:book(?:/[a-z0-9-]+)?|article(?:-illustrated)?)\.html\\?#([A-Za-z0-9_:.\-]+)"""))
    for f in files:
        name = os.path.basename(f)
        if name.startswith("test_") or name in skip:
            continue
        for i, line in enumerate(open(f, encoding="utf-8").read().splitlines(), 1):
            if line.lstrip().startswith("#"):
                continue
            for pat in pats:
                for m in pat.finditer(line):
                    frag = m.group(1)
                    if frag not in keys and not NOT_A_SECTION.match(frag):
                        bad.append(f"{os.path.relpath(f, ROOT)}:{i}: #{frag}")
    return bad


def test_the_generators_link_a_section_only_by_its_key() -> None:
    """A generator of the site, and the site's words, name a book or article section only by a key that exists."""
    bad = _source_violations()
    assert bad == [], bad


def _document(rel: str) -> str:
    """The document a page of the site belongs to: the book is one (book.html and book/<chapter>.html), so is the
    article with its illustrated twin; every other page is its own."""
    if rel == "book.html" or rel.startswith("book/"):
        return "book"
    if rel in ("article.html", "article-illustrated.html"):
        return "article"
    return rel


def test_the_sites_pages_link_a_section_only_by_its_key() -> None:
    """On the built site a link from one document into a section of the book or the article is an address given
    out: it lands at #<key> (or at a chapter, an equation, a table: a label with its prefix), never at an anchor made
    from a title. A link inside one document (a \\ref, resolved by TeX in the PDF; the book's own pages among each
    other) is no address: anchors inside a document are free (d)."""
    _need_site()
    keys = set(_keys())
    home = _home_links()
    bad = set()
    for f in glob.glob(os.path.join(SITE, "**", "*.html"), recursive=True):
        rel = os.path.relpath(f, SITE).replace(os.sep, "/")
        for m in HREF.finditer(open(f, encoding="utf-8", errors="replace").read()):
            h = html.unescape(m.group(1) or m.group(2) or "")
            if "#" not in h or re.match(r"[a-z]+:", h):
                continue
            base, frag = h.split("#", 1)
            tgt = os.path.normpath(os.path.join(os.path.dirname(rel), base)).replace(os.sep, "/") if base else rel
            if _document(tgt) == _document(rel):
                continue
            if rel == "index.html" and h in home:
                continue
            if SECTION_PAGE.match(tgt) and frag and frag not in keys and not NOT_A_SECTION.match(frag):
                bad.add(f"{rel} -> {tgt}#{frag}")
    assert bad == set(), sorted(bad)[:20]


def _paper_violations() -> list[str]:
    """In the papers' LaTeX, what becomes a URL given out: a \\site, \\href or \\url to the site that names a
    section of the book or the article at an anchor that is no key. A \\ref is resolved by TeX inside one document
    and is no address."""
    keys = set(_keys())
    files = [f for f in glob.glob(os.path.join(ROOT, "paper", "**", "*.tex"), recursive=True)
             if os.path.basename(f) not in ("spine.tex", "site-words.tex")]
    bad = []
    for f in sorted(files):
        rel = os.path.relpath(f, ROOT)
        bad += [f"{rel}: {m.group(0)}"
                for m in re.finditer(r"(?:book(?:/[a-z0-9-]+)?|article(?:-illustrated)?)\.html\\?#([A-Za-z0-9_:.\-]+)",
                                     HOME_LINK_LINE.sub("", open(f, encoding="utf-8").read()))
                if m.group(1) not in keys and not NOT_A_SECTION.match(m.group(1))]
    return bad


def test_the_papers_link_a_section_only_by_its_key() -> None:
    """paper/*.tex and paper/book/**: every link to the site that names a section names a key that exists."""
    bad = _paper_violations()
    assert bad == [], bad


def test_the_rule_says_which_addresses_are_promised() -> None:
    """(b) and (e) are promised, everything else is free; book.html#bell and claims/CRY-2094.html are instances."""
    assert not hasattr(CU, "GIVEN_IN_CORRESPONDENCE")
    rule = CU.AddressRule.read(ROOT)
    assert "bell" in rule.keys
    promised = {
        f"{SITE_BASE_URL}/s/bell.html": "section",
        f"{SITE_BASE_URL}/s/bell.html#bell": "section",
        f"{SITE_BASE_URL}/book.html#bell": "section",
        "https://modemuser.github.io/physics/book.html#bell": "section",
        f"{SITE_BASE_URL}/claims/CRY-2094.html": "result",
        f"{SITE_BASE_URL}/status/observations.html#H-130": "observation",
        f"{SITE_BASE_URL}/method.html#rule-3": "rule",
    }
    for u, kind in promised.items():
        assert rule.kind(u) == kind, (u, rule.kind(u))
    free = (f"{SITE_BASE_URL}/book/quantum.html#bell--the-algebra", f"{SITE_BASE_URL}/book.html#no-such-key",
            f"{SITE_BASE_URL}/s/no-such-key.html", f"{SITE_BASE_URL}/s/", f"{SITE_BASE_URL}/method.html#old",
            f"{SITE_BASE_URL}/claims/", f"{SITE_BASE_URL}/claims/index.html", f"{SITE_BASE_URL}/status/pdg.html#H-1")
    for u in free:
        assert rule.kind(u) is None, (u, rule.kind(u))
    holy, moved = CU.split_failures([(f"{SITE_BASE_URL}/book.html#bell", "missing anchor"),
                                     (f"{SITE_BASE_URL}/claims/CRY-2094.html", "missing target"),
                                     (f"{SITE_BASE_URL}/method.html#old", "missing anchor")], rule)
    assert [u for u, _ in holy] == [f"{SITE_BASE_URL}/book.html#bell", f"{SITE_BASE_URL}/claims/CRY-2094.html"]
    assert [u for u, _ in moved] == [f"{SITE_BASE_URL}/method.html#old"]


def test_a_promised_address_that_fails_fails_the_build() -> None:
    """check_urls exits 1 when a promised address is broken, 0 when only a free one is; a fixture."""
    with tempfile.TemporaryDirectory() as td, _one_page_book():
        root, site = os.path.join(td, "root"), os.path.join(td, "site")
        _write(os.path.join(root, "registry", "headlines.json"), json.dumps([{"key": "bell", "short": "Bell"}]))
        _write(os.path.join(root, "registry", "redirects.json"), "{}")
        _write(os.path.join(site, "book.html"), "<html><body><h2 id='bell'>Bell</h2></body></html>")
        _write(os.path.join(site, "claims", "CRY-2094.html"), "<html><body>CRY-2094</body></html>")
        BSP.build_section_stubs(root, site)
        urls = os.path.join(root, "registry", "urls.json")

        def run(us: list[str]) -> int:
            _write(urls, json.dumps({"urls": us}))
            return CU.main(["--root", root, "--site", site])

        ok = [f"{SITE_BASE_URL}/s/bell.html", f"{SITE_BASE_URL}/book.html#bell", f"{SITE_BASE_URL}/claims/CRY-2094.html"]
        assert run(ok) == 0
        assert run(ok + [f"{SITE_BASE_URL}/book.html#bell--the-algebra"]) == 0        # (d): free
        assert run(ok + [f"{SITE_BASE_URL}/claims/CRY-7.html"]) == 1                   # (e): a result's id
        os.remove(os.path.join(site, "s", "bell.html"))
        assert run(ok) == 1                                                            # (b): a section's address


def test_the_promised_addresses_resolve_on_the_built_site() -> None:
    """Every promised address in registry/urls.json resolves; so do every key's two forms and the two instances, and
    check_promised_addresses detects missing claim pages or section anchors."""
    from check_site_nav import check_promised_addresses, promised_keys_and_ids

    _need_site()
    keys, ids = promised_keys_and_ids()
    rule = CU.AddressRule.read(ROOT)
    assert "bell" in keys and rule.kind(f"{SITE_BASE_URL}/book.html#bell") == "section"
    assert "CRY-2094" in ids and rule.kind(f"{SITE_BASE_URL}/claims/CRY-2094.html") == "result"
    urls_path = os.path.join(ROOT, "registry", "urls.json")
    urls_set = set(json.load(open(urls_path, encoding="utf-8")).get("urls") or [])
    for u, kind in ((f"{SITE_BASE_URL}/book.html#bell", "section"), (f"{SITE_BASE_URL}/claims/CRY-2094.html", "result")):
        assert u in urls_set and rule.kind(u) == kind, u
    total, failures = CU.run_check(SITE, urls_path, os.path.join(ROOT, "registry", "redirects.json"))
    assert total > 0, "urls.json is empty"
    holy, _ = CU.split_failures(failures, rule)
    assert holy == [], holy[:10]
    assert check_promised_addresses(SITE) == []
    redirects = json.load(open(os.path.join(ROOT, "registry", "redirects.json"), encoding="utf-8"))
    checker = CU.UrlChecker(SITE, redirects)
    bad = [(u, e) for u in ["/book.html#bell", "/claims/CRY-2094.html"]
           + [f"/s/{k}.html" for k in sorted(rule.keys)] + [f"/s/{k}.html#{k}" for k in sorted(rule.keys)]
           for e in [checker.check(u)] if e]
    assert bad == [], bad[:10]

    with tempfile.TemporaryDirectory() as td:
        os.makedirs(os.path.join(td, "claims"), exist_ok=True)
        _write(os.path.join(td, "book.html"), "<html><body><h3 id='bell'>Bell</h3></body></html>")
        _write(os.path.join(td, "claims", "CRY-2094.html"), "<html><body>CRY-2094</body></html>")
        assert check_promised_addresses(td, ["bell"], ["CRY-2094"]) == []

        os.remove(os.path.join(td, "claims", "CRY-2094.html"))
        assert any("claims/CRY-2094.html" in p for p in check_promised_addresses(td, ["bell"], ["CRY-2094"]))

        _write(os.path.join(td, "claims", "CRY-2094.html"), "<html><body>CRY-2094</body></html>")
        _write(os.path.join(td, "book.html"), "<html><body><h3>Bell</h3></body></html>")
        assert any("book.html#bell" in p for p in check_promised_addresses(td, ["bell"], ["CRY-2094"]))


if __name__ == "__main__":
    sys.exit(run_module(globals()))

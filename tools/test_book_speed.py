"""The book reads fast (the owner, 16 Dec: "It's a massive book on one page ... loading the page takes forever. Scrolling in it
is jerky. And when I click anything in the menu, it just took 10 seconds to go to another page").

Measured on 16 Dec: site/book.html is 4.15 MB, one page, with 23 669 inline and 961 display formulas typeset in the
reader's browser by MathJax at every load. The targets: the formulas are rendered once, at build (pandoc's MathML, which
browsers draw natively, no script); the book is a page per chapter with a contents page; a long page lets the browser
skip what is off screen (content-visibility).

    python tools/test_book_speed.py      (reads the built site/)
"""
from __future__ import annotations

import pathlib
import re
import sys

SITE = pathlib.Path(__file__).resolve().parents[1] / "site"
PAGE_BUDGET = 1_000_000            # bytes a book page may weigh


def _book_pages() -> list[pathlib.Path]:
    pages = [SITE / "book.html"] + sorted((SITE / "book").glob("*.html")) if (SITE / "book").is_dir() else [SITE / "book.html"]
    return [p for p in pages if p.exists()]


def test_no_formula_is_typeset_in_the_browser() -> None:
    for p in _book_pages():
        s = p.read_text(encoding="utf-8")
        assert "mathjax" not in s.lower(), f"{p.name} loads MathJax"
        assert not re.search(r"\\\(|\\\[", s), f"{p.name} still carries TeX for the browser to typeset"


def test_a_page_per_chapter() -> None:
    assert (SITE / "book").is_dir() and len(list((SITE / "book").glob("*.html"))) >= 10, "one page per chapter"
    for p in _book_pages():
        assert p.stat().st_size <= PAGE_BUDGET, f"{p.name} is {p.stat().st_size} bytes"


def test_off_screen_sections_are_skipped() -> None:
    css = (SITE / "site.css").read_text(encoding="utf-8")
    assert "content-visibility" in css


def test_every_formula_is_drawn() -> None:
    """No formula left as TeX: pandoc's MathML could read every one (a formula it cannot read shows as raw TeX)."""
    for p in _book_pages():
        s = p.read_text(encoding="utf-8")
        raw = re.findall(r"<span class=[\"']math (?:inline|display)[\"']>(?!\s*<math)(.{0,80})", s)
        assert not raw, f"{p.name}: {len(raw)} formulas left as TeX, the first {raw[0]!r}"


def test_every_link_into_the_book_lands() -> None:
    """Cross-references, the contents and the side contents go to the page that holds their anchor."""
    ids = {p: set(re.findall(r'\bid="([^"]+)"', p.read_text(encoding="utf-8"))) for p in _book_pages()}
    bad = []
    for p in ids:
        s = p.read_text(encoding="utf-8")
        for url in re.findall(r'\bhref="([^"]*#[^"]*)"', s):
            page, anchor = url.split("#", 1)
            if not anchor or anchor == "wbmk" or re.match(r"[a-z]+:", page):
                continue
            target = (p.parent / page).resolve() if page else p
            if target in ids and anchor not in ids[target]:
                bad.append(f"{p.name} -> {url}")
    assert not bad, f"{len(bad)} links land nowhere, the first {bad[:5]}"


def test_the_cited_address_stays() -> None:
    """book.html#bell is a section's address by its key (tools/check_urls.AddressRule): it must still open."""
    s = (SITE / "book.html").read_text(encoding="utf-8")
    assert 'id="bell"' in s


def main() -> int:
    bad = 0
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn(); print("ok", name)
            except AssertionError as e:
                bad += 1; print("FAIL", name, "--", e)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
